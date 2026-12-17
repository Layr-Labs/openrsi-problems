"""Run the model-free Problems verification loop and retain replay evidence."""
import argparse
import contextlib
import gzip
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
import check_contract
import pinned_source
import problem
import problem_check
import problem_delivery

ROOT = problem.ROOT
ADDITION_CHAIN = ROOT / "examples/addition-chain"
ECHO = ROOT / "beta/echo.42"
PROTECTED = ROOT / "examples/protected-stages"
SPRINT = ROOT / "problems/ecdsa-sprint"
INVALID_ACCEPTANCE_ANCHOR = 'Path("/output/result.json").write_text'
INVALID_ACCEPTANCE_PATCH = 'if not valid:\n    result = {"status": "evaluated", "score": 5}\n' + INVALID_ACCEPTANCE_ANCHOR
GRADE_DRIFT_ANCHOR = "1 if correct else 0"
GRADE_DRIFT_PATCH = '__import__("time").monotonic_ns() // 1000 if correct else 0'
ARCHIVE_NAMES = ("package.tar", "reference.tar.gz", "dependencies.tar.gz")
PYTHON = sys.executable
ARCH = {"aarch64": "arm64", "arm64": "arm64", "x86_64": "amd64"}
MIN_CONTAINERD_DOCKER = (29, 1)
# Prevent clean-tree checks from running a host fsmonitor daemon.
GIT_SAFE = ["git", "-c", "core.fsmonitor=false"]
RUN_ERRORS = (OSError, ValueError, subprocess.SubprocessError)
CONSENSUS_SKIP_TEST = "test_consensus_fast_draft.ConsensusFastDraftTests.test_offline_draft_checks"
CONSENSUS_SKIP_REASON = "Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare."


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def parse_suite_log(log, upstream_present):
    summary = re.search(r"(?:^|\n)Ran (\d+) tests? in \d+(?:\.\d+)?s\n+OK(?: \(skipped=(\d+)\))?\n*\Z", log, re.ASCII)
    skipped = re.findall(r"^(\w+) \(([^)\n]+)\) \.\.\. skipped (.+)$", log, re.M | re.ASCII)
    require(summary and int(summary[1]) > 0 and int(summary[2] or 0) == len(skipped),
            "Expected unittest success with all skips identified.")
    skips = {}
    for method, identity, explanation in skipped:
        identity = identity if identity.endswith("." + method) else identity + "." + method
        require(identity == CONSENSUS_SKIP_TEST and explanation == repr(CONSENSUS_SKIP_REASON)
                and not upstream_present, f"Unexpected skipped test: {identity}: {explanation}")
        require(identity not in skips, f"Duplicate skipped test: {identity}")
        skips[identity] = CONSENSUS_SKIP_REASON
    return int(summary[1]), skips


def native_architecture():
    return ARCH.get(platform.machine())


def grade_rows(report):
    return {case["name"]: case["attempts"] for case in report["checks"]}


# Kept in verify/ to avoid changing tools_hash() across script/*.py; consolidate next time script/ changes.
def _validate_definition_metadata(path, rel):
    require(not path.is_symlink(), f"{rel}/definition.json must not be a symbolic link.")
    try:
        definition = problem.json_read(path)
    except (OSError, ValueError) as exc:
        raise VerificationError(f"{rel}/definition.json: {exc}") from exc
    if not isinstance(definition, dict) or set(definition) != {"id", "release", "title", "description", "evaluator"}:
        raise VerificationError(f"{rel}/definition.json must contain id, release, title, description and evaluator.")
    for key in ("id", "release"):
        if not isinstance(definition[key], str) or not problem.IDENTIFIER.fullmatch(definition[key]):
            raise VerificationError(f"{rel}/definition.json has invalid {key}.")
    for key, maximum in (("title", 512), ("description", 16384)):
        if not isinstance(definition[key], str) or not 0 < len(definition[key].encode()) <= maximum:
            raise VerificationError(f"{rel}/definition.json has invalid {key}.")
    evaluator = definition["evaluator"]
    if (not isinstance(evaluator, dict) or not {"candidate_path", "build", "score"} <= set(evaluator)
            or set(evaluator) - {"candidate_path", "build", "score", "research"}):
        raise VerificationError(f"{rel}/definition.json has unsupported evaluator definition.")
    try:
        problem.relative(evaluator["candidate_path"])
        for key in ("build", "score", *(("research",) if "research" in evaluator else ())):
            problem.command_args(evaluator[key])
    except ValueError as exc:
        raise VerificationError(f"{rel}/definition.json: {exc}") from exc
    return definition["id"]


def check_catalog_invariants(root=ROOT):
    """Enforce catalog metadata validity, unique IDs, and source_digest isolation."""
    checked = 0
    seen_ids = {}
    for group in ("problems", "beta"):
        parent = root / group
        require(not parent.is_symlink(), f"{group} must not be a symbolic link.")
        if not parent.is_dir():
            continue
        folders = sorted(
            p for p in parent.iterdir()
            if p.is_dir() and (p.name not in problem.IGNORED
                               or (p / "definition.json").exists() or (p / "track.json").exists())
        )
        for folder in folders:
            rel = folder.relative_to(root).as_posix()
            require(not folder.is_symlink(), f"{rel} must not be a symbolic link.")
            def_path = folder / "definition.json"
            track_path = folder / "track.json"
            has_def = def_path.is_file() or def_path.is_symlink()
            has_track = track_path.is_file() or track_path.is_symlink()
            require(has_def != has_track, f"{rel} must define exactly one of definition.json or track.json.")
            if has_def:
                entry_id = _validate_definition_metadata(def_path, rel)
                presentation = folder / "content/problem/presentation.json"
                require(not presentation.is_symlink(),
                        f"{rel}/content/problem/presentation.json must not be a symbolic link.")
                if group == "problems":
                    require(presentation.is_file(),
                            f"{rel} must define content/problem/presentation.json for data-driven catalog sync.")
                if presentation.exists():
                    try:
                        problem.validate_presentation(folder)
                    except (OSError, ValueError) as exc:
                        raise VerificationError(f"{rel}/content/problem/presentation.json: {exc}") from exc
            else:
                require(not track_path.is_symlink(), f"{rel}/track.json must not be a symbolic link.")
                try:
                    track = problem.json_read(track_path)
                except (OSError, ValueError) as exc:
                    raise VerificationError(f"{rel}/track.json: {exc}") from exc
                entry_id = track.get("id") if isinstance(track, dict) else None
                if (not isinstance(track, dict) or track.get("kind") != "research-track"
                        or not isinstance(entry_id, str) or not problem.IDENTIFIER.fullmatch(entry_id)):
                    raise VerificationError(f"{rel}/track.json must declare kind 'research-track' and a valid id.")
            if entry_id in seen_ids:
                raise VerificationError(
                    f"Duplicate catalog id {entry_id!r} in {rel} (already defined in {seen_ids[entry_id]}).")
            seen_ids[entry_id] = rel
            for directory, dirs, names in os.walk(folder, followlinks=False):
                current = Path(directory)
                dirs[:] = sorted(d for d in dirs if d not in problem.IGNORED)
                bad_paths = [
                    *(current / d for d in dirs if d == "baselines"),
                    *(current / name for name in sorted(names) if name.endswith(".baseline.json")),
                ]
                if bad_paths:
                    bad = bad_paths[0].relative_to(root).as_posix()
                    raise VerificationError(
                        f"Non-execution baseline data belongs under top-level baselines/<problem-id>/, not inside {rel}: {bad}")
            checked += 1
    return checked


def fixture_base_image():
    bases = set()
    for source in (ADDITION_CHAIN, ECHO, PROTECTED):
        _, spec, _ = problem.validate(source)
        env = check_contract.environment(source, problem)
        dependency = env["dependencies"]
        reference = source / spec["reference"]["path"]
        harness = problem.json_read(reference / "harness.json")
        recipes = [source / spec["dockerfile"], reference / harness["execution"]["dockerfile"]]
        if dependency:
            recipes.append(source / dependency["dockerfile"])
            require(not dependency["downloads"], f"{source.name} declares downloads. Seed and verify dependency bytes before running this fixture.")
        for recipe in recipes:
            check_contract.check_dockerfile(recipe, dependencies=dependency is not None)
            bases.update(re.findall(r"(?im)^\s*FROM\s+(\S+)", recipe.read_text()))
    bases.difference_update(("scratch", "${OPENRSI_DEPENDENCIES}", "$OPENRSI_DEPENDENCIES"))
    require(len(bases) == 1, "Verification fixtures must share one pinned base image.")
    base, = bases
    require(check_contract.IMAGE.fullmatch(base), "The verification base image must be pinned by digest.")
    return base


class Verification:
    def __init__(self, directory, *, cwd=None):
        self.directory = directory
        self.cwd = ROOT if cwd is None else cwd
        self.start_head = None
        # Prevent inherited GIT_DIR or GIT_WORK_TREE from redirecting verification to another repository.
        self.env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        self.env.update(UV_OFFLINE="1", UV_PYTHON_DOWNLOADS="never",
                        OPENRSI_VERIFY_IMAGE_SCOPE=uuid.uuid4().hex)
        self.evidence = {"version": 1, "passed": False, "commands": [], "checks": {},
                         "skips": {}, "faults": {}, "counts": {"fixtures": 0, "grades": 0}}

    def relative(self, path):
        return str(path.relative_to(ROOT))

    def run(self, name, argv, *, env=None):
        argv = list(map(str, argv))
        log = self.directory / f"{name}.log"
        record = {"argv": argv, "log": self.relative(log)}
        if env:
            record["environment"] = {key: str(value) for key, value in env.items()}
        self.evidence["commands"].append(record)
        print(f"Running {name}", flush=True)
        started = time.monotonic()
        with log.open("wb") as stream:
            result = subprocess.run(argv, cwd=self.cwd, env={**self.env, **record.get("environment", {})},
                                    stdout=stream, stderr=subprocess.STDOUT)
        record.update(exit_code=result.returncode, wall_seconds=round(time.monotonic() - started, 3))
        return result.returncode, log.read_text(errors="replace")

    def must_run(self, name, argv, *, env=None):
        code, output = self.run(name, argv, env=env)
        require(code == 0, f"{name} failed (exit {code}). {output[-1800:].strip()}")
        return output

    def clean_tree(self, phase):
        toplevel = self.must_run(f"git-toplevel-{phase}", [*GIT_SAFE, "rev-parse", "--show-toplevel"]).removesuffix("\n")
        require(Path(toplevel).resolve() == self.cwd.resolve(),
                f"Verification requires the checkout root ({phase}). Git found {toplevel}, expected {self.cwd}.")
        status = self.must_run(f"git-status-{phase}", [*GIT_SAFE, "status", "--porcelain", "--untracked-files=all"])
        require(not status, f"Verification requires a clean checkout ({phase}).\n{status.rstrip()}")
        head = self.must_run(f"git-head-{phase}", [*GIT_SAFE, "rev-parse", "--verify", "HEAD^{commit}"]).strip()
        if phase == "start":
            self.start_head = head
        else:
            require(self.start_head is not None, f"Verification has no starting HEAD ({phase}).")
            require(head == self.start_head,
                    f"HEAD changed during verification ({phase}) from {self.start_head} to {head}.")

    def doctor(self, scratch):
        arch = native_architecture()
        require((platform.system(), arch) in {("Darwin", "arm64"), ("Linux", "amd64")},
                "Use Apple Silicon macOS or x86-64 Linux.")
        cache_image = fixture_base_image()
        upstream = problem.json_read(problem_delivery.UPSTREAM / "UPSTREAM.json")
        for path, digest in upstream["files"].items():
            require(problem_delivery.file_hash(problem_delivery.UPSTREAM / path) == digest,
                    f"Pinned Enchantment reader or publisher changed: {path}")
        env = check_contract.environment(ECHO, problem)
        env["requirements"]["architecture"] = arch
        runtime = problem_check.docker_runtime(problem, env, scratch)
        require(runtime["daemon_architecture"] == arch and runtime["os"] == "linux",
                "Verification requires a local Linux Docker engine on the host architecture.")
        self.evidence["pins"] = {
            "problems_commit": self.start_head or self.must_run(
                "git-head", [*GIT_SAFE, "rev-parse", "--verify", "HEAD^{commit}"]).strip(),
            "working_tree": "",
            "authoring_tools_sha256": problem_delivery.tools_hash(),
            "uv_lock_sha256": problem_delivery.file_hash(ROOT / "uv.lock"),
            "enchantment": upstream["commit"], "enchantment_files": upstream["files"],
            "python": platform.python_version(),
            "uv": self.must_run("uv-version", ["uv", "--version"]).strip(),
            "docker": runtime["engine_version"], "base_image": cache_image,
        }
        self.evidence["host"] = {"os": platform.system(), "architecture": arch, "docker": runtime}
        driver_status = json.loads(self.must_run(
            "docker-driver-status", ["docker", "info", "--format", "{{json .DriverStatus}}"]
        ))
        self.evidence["host"]["docker_driver_status"] = driver_status
        self.containerd_store = ["driver-type", "io.containerd.snapshotter.v1"] in (driver_status or [])
        if self.containerd_store:
            version = runtime["engine_version"]
            release = re.match(r"(\d+)\.(\d+)(?:[.+-]|$)", version)
            minimum = ".".join(map(str, MIN_CONTAINERD_DOCKER))
            require(release and (int(release[1]), int(release[2])) >= MIN_CONTAINERD_DOCKER,
                    f"The containerd image store requires Docker Engine {minimum} or newer for repeat-build referrers. "
                    f"Found {version}.")
        else:
            self.evidence["skips"]["containerd-referrer"] = "The classic Docker image store does not export referrers."
        self.evidence["docker_image_scope"] = self.env["OPENRSI_VERIFY_IMAGE_SCOPE"]
        (scratch / "probe").write_text("ok")
        for target in dict.fromkeys((arch, "arm64")):
            self.must_run(
                f"docker-{target}-preflight",
                ["docker", "run", "--rm", "--pull", "never", "--network", "none",
                 "--platform", f"linux/{target}", "--mount", f"type=bind,src={scratch},dst=/probe,readonly",
                 cache_image, "python", "-c",
                 f"import pathlib, platform; assert platform.machine() in {tuple(k for k in ARCH if ARCH[k] == target)!r}; "
                 "assert pathlib.Path('/probe/probe').read_text() == 'ok'"],
            )
        return arch

    def check(self, name, source, *, target=None, prepared=None, expected_exit=0):
        output = self.directory / name
        args = [PYTHON, "script/problem.py", "check", source.relative_to(ROOT), "--runtime", "docker",
                "--no-register", "--output", output]
        if target:
            args += ["--local-only", "--target-architecture", target]
        if prepared:
            args += ["--prepared", prepared]
        # Delivery/replay exercises the ARM64 v1 package format; local checks
        # explicitly select their target above.
        code, log = self.run(name, args, env={"TMPDIR": self.scratch,
                                            "DOCKER_DEFAULT_PLATFORM": "linux/" + (target or "arm64")})
        require(code == expected_exit, f"{name}: expected exit {expected_exit}, got {code}. {log[-1800:].strip()}")
        report = problem.json_read(output / "report.json", 4 * 1024**2)
        require(report["passed"] == (expected_exit == 0), f"{name} report disagrees with the exit code.")
        require(not report.get("cleanup_error"), f"{name} report has a cleanup error: {report.get('cleanup_error')}")
        self.evidence["checks"][name] = {
            "report": self.relative(output / "report.json"), "logs": self.relative(output / "logs"),
            **{key: report.get(key) for key in ("runtime", "checks", "files", "failure_kind", "error")},
        }
        if expected_exit == 0:
            intended = target or "arm64"
            runtime = report["runtime"]
            mode = "native" if intended == native_architecture() else "emulated"
            require(runtime["architecture"] == intended and runtime["execution_mode"] == mode,
                    f"{name} ran on an unexpected Docker architecture.")
            self.evidence["counts"]["fixtures"] += len(report["checks"])
            self.evidence["counts"]["grades"] += sum(len(case["attempts"]) for case in report["checks"])
        self.sweep_scoped_images(name)
        return report

    def ecdsa_process_tests(self, arch):
        self.must_run("ecdsa-process-isolation", [
            "docker", "run", "--rm", "--init", "--pull", "never", "--network", "none",
            "--platform", f"linux/{arch}", "--user", "0:0", "--memory", "2g", "--pids-limit", "128",
            "--read-only", "--tmpfs", "/tmp:rw,nosuid,size=128m",
            "--env", "OPENRSI_ECDSA_PROCESS_TEST=1", "--env", "PYTHONDONTWRITEBYTECODE=1",
            "--mount", f"type=bind,src={self.cwd},dst=/source,readonly",
            self.evidence["pins"]["base_image"], "python", "/source/verify/ecdsa_process_tests.py", "-v",
        ])
        self.evidence["checks"]["ecdsa-process-isolation"] = {
            "kind": "synthetic-process-isolation", "architecture": arch,
            "files": {}, "log": self.relative(self.directory / "ecdsa-process-isolation.log"),
        }

    def suite(self, protected):
        log = self.must_run("make-check", ["make", "--no-print-directory", "check", "TEST_ARGS=-v"],
                            env={"OPENRSI_STAGE_TEST_DELIVERY": protected, "PYTHONUNBUFFERED": "1"})
        unit_tests, skips = parse_suite_log(
            log, upstream_present=(ROOT / "beta/consensus-fast-full/content/problem/resources/upstream").is_dir())
        self.evidence["skips"].update(skips)
        self.evidence["counts"].update(unit_tests=unit_tests, unit_tests_skipped=len(skips))

    def sign_and_read(self, scratch, echo_delivery):
        store, key, source = scratch / "catalog", scratch / "test.key", scratch / "source.json"
        self.must_run("catalog-init", [PYTHON, "script/publish-problem.py", "init", "--key", key,
                                       "--source", source, "--url", "http://127.0.0.1/catalog.json"])
        try:
            signed = json.loads(self.must_run("catalog-sign", [
                PYTHON, "script/publish-problem.py", "release-prepared", "--key", key,
                "--store", store, "--delivery", echo_delivery, "--problem", ECHO]))
        finally:
            key.unlink(missing_ok=True)
        args = [PYTHON, "script/publish-problem.py", "verify", "--source", source]
        read = json.loads(self.must_run("catalog-verify", [*args, "--store", store]))
        require(read == {"verified_packages": 1}, "The disposable catalog must contain the checked release.")
        archive = store / f"{signed['package_sha256']}.tar"
        require(problem_delivery.file_hash(archive) == problem_delivery.file_hash(echo_delivery / "package.tar")
                and signed["problem_sha256"] == problem_delivery.file_hash(echo_delivery / "manifest.json"),
                "The signed manifest or published archive differs from the checked delivery.")
        for path in (source, store / "catalog.json"):
            shutil.copyfile(path, self.directory / ("catalog-" + path.name))
        self.evidence["catalog"] = signed
        return args, store, archive.name

    def prove_corrupt_gzip_manifest(self, scratch):
        name = "corrupt-gzip-manifest"
        source = scratch / name
        shutil.copytree(ADDITION_CHAIN, source)
        manifest = source / "dependencies.json.gz"
        compressed = gzip.compress(b"[]", mtime=0)
        # Set the first DEFLATE byte to reserved block type 3.
        manifest.write_bytes(compressed[:10] + b"\x07" + compressed[11:])
        environment = source / "environment.json"
        value = problem.json_read(environment)
        value["dependencies"]["downloads"] = [{"manifest": manifest.name}]
        problem.write_json(environment, value)
        output = self.directory / f"fault-{name}"
        code, log = self.run(
            f"fault-{name}",
            [PYTHON, "script/problem.py", "check", source.relative_to(ROOT),
             "--runtime", "docker", "--no-register", "--local-only", "--output", output],
            env={"PATH": "", "TMPDIR": scratch})
        report = problem.json_read(output / "report.json", 4 * 1024**2) \
            if (output / "report.json").is_file() else {}
        error = report.get("error") or ""
        self.proof(name, code != 0 and report.get("passed") is False
                   and error.startswith("Invalid dependency manifest ") and "Traceback" not in log,
                   "The child check reported the corrupt dependency manifest cleanly.")

    def prove_commit_golf(self, scratch):
        faults = [
            ("score-ceiling", "verifier/scoring.py", "if max(size, cycles, score) > MAX_SCORE:",
             "if max(size, cycles) > MAX_SCORE:", "test_score_ceiling",
             ("score ceiling accepted an out-of-range product", "'score': 9007199254740992")),
            ("fast-cache-invalidation", "check_fast.py", "ctx.store.forget(dirty)", "pass",
             "test_check_fast_parallel_failure_invalidates_cache", ("stale A key during",)),
        ]
        for fault, path, before, after, method, errors in faults:
            name = f"commit-golf-{fault}"
            source = scratch / name
            shutil.copytree(ROOT / "beta/commit.golf", source, ignore=shutil.ignore_patterns("__pycache__"))
            target = source / path
            original = target.read_text()
            require(original.count(before) == 1, f"Expected one {name} fault anchor in {path}.")
            target.write_text(original.replace(before, after))
            test = f"EvaluatorTests.{method}"
            code, log = self.run(f"fault-{name}", [PYTHON, "-B", "tests/test_commit_golf.py", test],
                                 env={"OPENRSI_COMMIT_GOLF_DIR": source})
            self.proof(name, code == 1 and f"FAIL: {method} (__main__.{test})" in log
                       and all(message in log for message in errors) and "FAILED (failures=1)" in log,
                       f"{test} detected the missing {fault} check.")

    def prove_republish_retired(self, scratch, echo_delivery):
        name = "republish-retired-release"
        directory = scratch / "republish-retired"
        directory.mkdir()
        store, key, source = directory / "catalog", directory / "test.key", directory / "source.json"
        publisher = [PYTHON, "script/publish-problem.py"]
        release = [*publisher, "release-prepared", "--key", key, "--store", store, "--problem", ECHO, "--delivery"]
        try:
            self.must_run(f"fault-{name}-init", [*publisher, "init", "--key", key, "--source", source,
                                                 "--url", "http://127.0.0.1/catalog.json"])
            signed = json.loads(self.must_run(f"fault-{name}-publish", [*release, echo_delivery]))
            self.must_run(f"fault-{name}-retire", [*publisher, "retire", "--store", store, "--source", source,
                                                   "--id", signed["id"], "--release", signed["release"]])
            history = (store / "history.json").read_bytes()
            rows = json.loads(history)["packages"]
            manifest = problem.json_read(echo_delivery / "manifest.json", 128 * 1024)
            require(problem.json_read(store / "catalog.json")["packages"] == [] and len(rows) == 1
                    and problem_delivery.package_api().verify(rows[0], problem.json_read(source)["public_key"])
                    == manifest, "Retirement must empty the catalog and keep the signed release in history.json.")
            # Same id and release, other bytes: the package gains one empty file. The manifest and the
            # report name the new archive, so the delivery checks pass and only the history can refuse it.
            changed = directory / "delivery"
            shutil.copytree(echo_delivery, changed)
            package = changed / "package.tar"
            with tarfile.open(package, "a", format=tarfile.USTAR_FORMAT) as archive:
                archive.addfile(tarfile.TarInfo("problem/republished"))
            digest = problem_delivery.file_hash(package)
            manifest["archive"] = {"sha256": digest, "bytes": package.stat().st_size}
            (changed / "manifest.json").write_bytes(check_contract.canonical(manifest))
            report = problem.json_read(changed / "report.json", 4 * 1024**2)
            report["payload_sha256"] = report["files"]["package.tar"] = digest
            report["files"]["manifest.json"] = problem_delivery.file_hash(changed / "manifest.json")
            problem.write_json(changed / "report.json", report)
            code, log = self.run(f"fault-{name}", [*release, changed])
        finally:
            key.unlink(missing_ok=True)
        refusal = "ValueError: Release was already published with different contents; choose a new release identifier."
        self.proof(name, code == 1 and log.rstrip().endswith(refusal)
                   and problem.json_read(store / "catalog.json")["packages"] == []
                   and (store / "history.json").read_bytes() == history
                   and [path.name for path in store.glob("*.tar")] == [signed["package_sha256"] + ".tar"],
                   "The publisher refused other bytes for a retired release and left its history as signed.")

    def prove_head_drift(self, scratch):
        name = "head-drift-during-verify"
        repo = scratch / name
        repo.mkdir()
        logs = self.directory / f"fault-{name}"
        logs.mkdir()
        probe = Verification(logs, cwd=repo)
        probe.env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                         GIT_CEILING_DIRECTORIES=str(scratch))
        commit = ["git", "-c", "user.name=Verification Probe", "-c", "user.email=verify@example.invalid",
                  "-c", "core.hooksPath=/dev/null", "commit", "--quiet", "--no-gpg-sign", "--allow-empty", "-m"]
        error = ""
        try:
            probe.must_run("git-init", ["git", "init", "--quiet", "--template="])
            probe.must_run("git-commit-start", [*commit, "Start verification"])
            probe.clean_tree("start")
            probe.must_run("git-commit-end", [*commit, "Advance HEAD during verification"])
            head = probe.must_run("git-head-advanced", [*GIT_SAFE, "rev-parse", "--verify", "HEAD^{commit}"]).strip()
            try:
                probe.clean_tree("end")
            except VerificationError as failure:
                error = str(failure)
        finally:
            self.evidence["commands"].extend(probe.evidence["commands"])
        self.proof(name, error == f"HEAD changed during verification (end) from {probe.start_head} to {head}.",
                   "Verification rejected the clean checkout and named both commits.")

    def prove_duplicate_authorized_skip(self):
        name = "duplicate-authorized-skip"
        test_class, method = CONSENSUS_SKIP_TEST.rsplit(".", 1)
        log = (
            f"{method} ({CONSENSUS_SKIP_TEST}) ... skipped {CONSENSUS_SKIP_REASON!r}\n"
            f"{method} ({test_class}) ... skipped {CONSENSUS_SKIP_REASON!r}\n"
            "\nRan 2 tests in 0.000s\n\nOK (skipped=2)\n"
        )
        error = ""
        try:
            parse_suite_log(log, upstream_present=False)
        except VerificationError as failure:
            error = str(failure)
        self.proof(name, error == f"Duplicate skipped test: {CONSENSUS_SKIP_TEST}",
                   "Verification rejected the repeated Consensus skip and named the test.")

    def prove_final_sweep_failure(self, scratch):
        name = "final-sweep-failure"
        directory = scratch / name
        directory.mkdir()
        archive = directory / "package.tar"
        original = b"diagnostic archive"
        archive.write_bytes(original)
        probe = Verification(directory)
        probe.evidence["checks"][name] = {"report": str(directory / "report.json"), "files": {archive.name: {}}}
        message = "Simulated final image sweep failure."

        def fail_sweep():
            raise VerificationError(message)

        probe.sweep_scoped_images = fail_sweep
        with contextlib.redirect_stderr(io.StringIO()):
            probe.finish_run(checks_passed=True)
        self.proof(name, probe.evidence["passed"] is False
                   and probe.evidence.get("image_sweep_error") == message
                   and probe.evidence.get("error") == message
                   and "discarded_archives" not in probe.evidence
                   and archive.is_file() and archive.read_bytes() == original,
                   "A failed final image sweep marked the run failed and kept diagnostic archives intact.")

    def prove_sprint_track_contract_mismatch(self, scratch):
        name = "sprint-track-contract-mismatch"
        source = scratch / name
        shutil.copytree(SPRINT, source)
        track_path = source / "track.json"
        track = problem.json_read(track_path)
        original = track["problem"]["contract_sha256"]
        track["problem"]["contract_sha256"] = ("1" if original.startswith("0") else "0") + original[1:]
        problem.write_json(track_path, track)
        code, log = self.run(f"fault-{name}", [PYTHON, "script/problem.py", "validate", source])
        self.proof(name, code == 1
                   and "Track differs from the pinned package contract." in log
                   and "Traceback" not in log,
                   "Track validation rejected the mismatched Sprint contract digest.")

    def prove_pinned_source(self, scratch):
        work = scratch / "pinned-source"
        problem_root = work / "problem"
        problem_root.mkdir(parents=True)
        checkout = work / "upstream"
        fixture = checkout / "workspace/answer/answer.txt"
        fixture.parent.mkdir(parents=True)
        fixture.write_bytes(b"42\n")
        expected = problem.digest(pinned_source.local_files(checkout))
        git_env = {**self.env, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
                   "GIT_CEILING_DIRECTORIES": str(scratch)}

        def git(*args):
            return subprocess.check_output(
                ["git", "-C", str(checkout), "-c", "user.name=Verification Probe",
                 "-c", "user.email=verify@example.invalid", "-c", "commit.gpgsign=false",
                 "-c", "core.hooksPath=/dev/null", *args],
                env=git_env, text=True, stderr=subprocess.PIPE)

        git("init", "--quiet", "--template=")
        git("add", ".")
        git("commit", "--quiet", "--no-gpg-sign", "-m", "Pinned source fixture")
        revision = git("rev-parse", "HEAD").strip()
        pin = {"repository": "https://example.invalid/echo-fixture", "revision": revision,
               "excluded": [], "tree_sha256": ("1" if expected.startswith("0") else "0") + expected[1:]}
        lock = problem_root / "upstream.lock.json"
        problem.write_json(lock, pin)
        target = problem_root / "content/problem/resources/upstream"
        manifest = target.parent / "SOURCES.json"
        expected_error = "Upstream tree differs from the pinned checksum; existing files were preserved."

        def run_prepare():
            saved_git = {key: os.environ.pop(key) for key in list(os.environ) if key.startswith("GIT_")}
            try:
                pinned_source.prepare(problem_root, checkout, target, manifest)
            except ValueError as failure:
                return str(failure)
            finally:
                os.environ.update(saved_git)
            return ""

        mismatch_error = run_prepare()
        self.proof("pinned-source-checksum-mismatch",
                   mismatch_error == expected_error and not target.exists() and not manifest.exists(),
                   "Pinned source preparation rejected the mismatched checksum without writing files.")

        pin["tree_sha256"] = expected
        problem.write_json(lock, pin)
        prepare_error = run_prepare()
        require(prepare_error == "", f"Valid pinned source fixture failed to prepare: {prepare_error}")
        manifest_before = manifest.read_bytes()
        edited = target / "workspace/answer/answer.txt"
        marker = b"local edit\n"
        edited.write_bytes(marker)
        edit_error = run_prepare()
        self.proof("pinned-source-preserve-edits",
                   edit_error == expected_error
                   and edited.read_bytes() == marker
                   and manifest.read_bytes() == manifest_before,
                   "Pinned source preparation rejected the modified tree and preserved local edits.")

    def catalog_invariants(self):
        checked = check_catalog_invariants(self.cwd)
        require(checked > 0, "No catalog entries found under problems/ or beta/.")
        self.evidence["checks"]["catalog-invariants"] = {
            "kind": "structural-invariants", "entries": checked, "files": {},
        }

    def prove_source_digest_isolation(self, scratch):
        name = "source-digest-isolation"
        repo = scratch / name
        target = repo / "beta/echo.42"
        shutil.copytree(ECHO, target)
        require(check_catalog_invariants(repo) == 1, "Clean Echo copy failed catalog invariant check.")
        errors = []
        for bad in (target / "baselines/stock.json", target / "stock.baseline.json"):
            bad.parent.mkdir(parents=True, exist_ok=True)
            bad.write_text("{}\n")
            try:
                check_catalog_invariants(repo)
            except VerificationError as failure:
                errors.append(str(failure))
            else:
                errors.append("")
            if bad.parent.name == "baselines":
                shutil.rmtree(bad.parent)
            else:
                bad.unlink()
        self.proof(name, all("baselines/<problem-id>/" in err for err in errors),
                   "Catalog check rejected baseline data placed inside a problem folder.")

    def prove(self, scratch, arch, catalog, echo_delivery):
        self.prove_head_drift(scratch)
        self.prove_duplicate_authorized_skip()
        self.prove_final_sweep_failure(scratch)
        self.prove_corrupt_gzip_manifest(scratch)
        self.prove_sprint_track_contract_mismatch(scratch)
        self.prove_pinned_source(scratch)
        self.prove_source_digest_isolation(scratch)
        self.prove_republish_retired(scratch, echo_delivery)
        self.prove_commit_golf(scratch)
        bin_dir = scratch / "docker-probe-bin"
        bin_dir.mkdir()
        fake = bin_dir / "docker"
        fake.write_text(
            "#!/bin/sh\n"
            "printf '%s\\n' 'Cannot connect to the Docker daemon at unix:///verify-probe/docker.sock. "
            "Is the docker daemon running?'\n"
            "printf '%s\\n' '{\"Architecture\":\"\",\"OSType\":\"\",\"ServerVersion\":\"\","
            "\"MemTotal\":0,\"NCPU\":0}'\n")
        fake.chmod(0o755)
        output = self.directory / "fault-docker-info"
        code, _log = self.run(
            "fault-docker-info",
            [PYTHON, "script/problem.py", "check", ECHO.relative_to(ROOT),
             "--runtime", "docker", "--no-register", "--output", output,
             "--local-only", "--target-architecture", arch],
            env={"PATH": f"{bin_dir}{os.pathsep}{self.env['PATH']}",
                 "DOCKER_HOST": "unix:///verify-probe/docker.sock", "TMPDIR": scratch})
        report = problem.json_read(output / "report.json", 4 * 1024**2) \
            if (output / "report.json").is_file() else {}
        error = report.get("error") or ""
        self.proof("docker-info-reason", code == 1
                   and error.startswith("Docker info --format failed:")
                   and "Cannot connect to the Docker daemon" in error,
                   "The child check kept Docker's cannot-connect reason instead of a JSON decode error.")

        args, store, archive_name = catalog
        with (store / archive_name).open("r+b") as stream:
            first = stream.read(1)
            stream.seek(0)
            stream.write(bytes([first[0] ^ 1]))
        code, log = self.run("fault-tampered-archive", [*args, "--store", store])
        self.proof("tampered-archive", code == 1 and "Problem package digest mismatch." in log,
                   "Pinned consumer rejected the archive digest.")

        source = scratch / "invalid-acceptance"
        shutil.copytree(ADDITION_CHAIN, source)
        scorer = source / "score.py"
        original = scorer.read_text()
        require(INVALID_ACCEPTANCE_ANCHOR in original, "Seeded fault anchor missing in addition-chain score.py.")
        scorer.write_text(original.replace(INVALID_ACCEPTANCE_ANCHOR, INVALID_ACCEPTANCE_PATCH, 1))
        report = self.check("fault-invalid-acceptance", source, target=arch, expected_exit=1)
        cases = {case["name"]: case for case in report["checks"]}
        self.proof("invalid-acceptance", report["failure_kind"] == "expectation_mismatch"
                   and report["repeatability"]["passed"] and not cases["invalid-chain"]["passed"]
                   and all(row["status"] == "evaluated" for row in cases["invalid-chain"]["attempts"]),
                   "An invalid candidate scored in both runs.")

        source = scratch / "grade-drift"
        shutil.copytree(ECHO, source)
        scorer = source / "score.py"
        original = scorer.read_text()
        require(GRADE_DRIFT_ANCHOR in original, "Seeded fault anchor missing in echo.42 score.py.")
        scorer.write_text(original.replace(GRADE_DRIFT_ANCHOR, GRADE_DRIFT_PATCH, 1))
        report = self.check("fault-grade-drift", source, target=arch, expected_exit=1)
        grades = grade_rows(report).get("correct", [])
        self.proof("grade-drift", report["failure_kind"] == "repeatability_mismatch"
                   and not report["repeatability"]["passed"] and len(grades) == 2
                   and all(row["status"] == "evaluated" for row in grades)
                   and grades[0]["score"] != grades[1]["score"],
                   "Two runs evaluated the same candidate with different scores.")

        source = scratch / "grader-network"
        shutil.copytree(ECHO, source)
        (source / "score.py").write_text("""import errno
import socket

with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
    try:
        probe.connect(("192.0.2.1", 9))
    except OSError as error:
        if error.errno != errno.ENETUNREACH:
            raise
        print("Verification probe: scorer has no network route.")
        raise SystemExit(23)
raise SystemExit(24)
""")
        report = self.check("fault-grader-network", source, target=arch, expected_exit=1)
        logs = self.directory / "fault-grader-network/logs"
        probe_message = "Verification probe: scorer has no network route."
        self.proof("grader-network", report["error"].startswith("Trusted scorer failed (exit 23)")
                   and probe_message in report["error"]
                   and any(probe_message in p.read_text(errors="replace")
                           for p in logs.glob("*-scorer.log")), "The grader could not open a network route.")

    def proof(self, name, detected, reason):
        self.evidence["faults"][name] = {"turned_red": detected, "evidence": reason if detected else None}
        require(detected, f"{name} did not turn red for the expected reason.")

    def check_rebuilt_echo(self):
        _, checks, files = problem.validate(ECHO)
        source = self.scratch / "echo-first-source"
        problem.copy_files(files, source)
        output = self.directory / "echo-first-build"
        output.mkdir()
        env = check_contract.environment(ECHO, problem)
        env["requirements"]["architecture"] = "arm64"
        engine = problem_check.DockerChecks(problem, env, output)
        engine.verify_scope = self.env["OPENRSI_VERIFY_IMAGE_SCOPE"]
        build = self.evidence["echo_first_build"] = {"logs": self.relative(engine.logs)}
        print("Running echo-first-build", flush=True)
        try:
            evaluator = engine.build(source, checks["dockerfile"])
            archive = self.scratch / "echo-first-image.tar.gz"
            config = problem_delivery.export_image(evaluator, archive)
            # Loading registers the attestation, and the build tag keeps it alive for the second export.
            build.update(evaluator_image=config, loaded_evaluator_image=engine.load(archive, config))
            prepared = self.check("echo-delivery", ECHO)
            require(config == prepared["runtime"]["evaluator_image"],
                    "Repeated Echo builds produced different evaluator images.")
            return prepared
        finally:
            primary_error = sys.exception()
            try:
                engine.close()
            except RUN_ERRORS as error:
                if primary_error is None:
                    raise
                build["cleanup_error"] = str(error)
                print(f"Echo build cleanup failed: {error}", file=sys.stderr)

    def drive(self, scratch, arch, prove):
        if arch == "arm64":
            self.evidence["skips"]["linux-amd64-native"] = "Requires a native Linux x86-64 runner."
            self.evidence["skips"]["linux-arm64-qemu"] = "Linux-only replay. This Mac runs ARM64 natively."
        self.evidence["skips"]["ecdsa-case-selection"] = (
            "The loop runs ECDSA process-isolation tests in Docker and validates ECDSA Sprint track binding "
            "in unit tests and prove mode, but does not execute the pinned ECDSA scorer or qualify its "
            "submission-derived case selection.")
        self.catalog_invariants()
        protected = self.directory / "protected-delivery"
        self.check("protected-delivery", PROTECTED)
        self.suite(protected)
        self.ecdsa_process_tests(arch)
        addition = self.check("addition-chain-native", ADDITION_CHAIN, target=arch)
        echo = self.check("echo.42-native", ECHO, target=arch)
        if arch == "amd64":
            arm_addition = self.check("addition-chain-arm64", ADDITION_CHAIN, target="arm64")
            require(grade_rows(addition) == grade_rows(arm_addition), "AMD64 and ARM64 Addition Chain grades differ.")
        echo_delivery = self.directory / "echo-delivery"
        prepared = self.check_rebuilt_echo()
        if self.containerd_store:
            with (tarfile.open(echo_delivery / "package.tar") as package,
                  tarfile.open(fileobj=package.extractfile("evaluator.tar.gz"), mode="r:gz") as image):
                index = json.load(image.extractfile("index.json"))
            self.evidence["echo_rebuild_index"] = index
            require(any("io.containerd.manifest.subject" in descriptor.get("annotations", {})
                        for descriptor in index["manifests"]),
                    "The rebuilt Echo delivery lacks a top-level containerd referrer.")
        replayed = self.check("echo-replay", ECHO, prepared=echo_delivery)
        require(prepared["files"] == replayed["files"] and grade_rows(prepared) == grade_rows(replayed),
                "Prepared replay changed the delivery bytes or grades.")
        require(grade_rows(prepared) == grade_rows(echo), "Native and package Echo grades differ.")
        catalog = self.sign_and_read(scratch, echo_delivery)
        if prove:
            self.prove(scratch, arch, catalog, echo_delivery)

    def sweep_scoped_images(self, sweep_name="final"):
        label = f"{problem_check.DockerChecks.VERIFY_IMAGE_LABEL}={self.env['OPENRSI_VERIFY_IMAGE_SCOPE']}"
        output = self.must_run(f"docker-scoped-image-list-{sweep_name}",
                               ["docker", "image", "ls", "-q", "--no-trunc", "--filter", f"label={label}",
                                "--filter", "dangling=true"])
        images = output.split()
        require(all(re.fullmatch(r"sha256:[0-9a-f]{64}", image) for image in images),
                f"docker-scoped-image-list-{sweep_name} returned an unexpected image ID: {output.strip()}")
        if images:
            self.must_run(f"docker-scoped-image-remove-{sweep_name}",
                          ["docker", "image", "rm", "--no-prune", *images])

    def discard_archives(self):
        run_root = self.directory.resolve(strict=True)
        archives = {}
        for check in self.evidence["checks"].values():
            files = check.get("files")
            require(isinstance(files, dict), "Archive cleanup requires a report file map.")
            names = [name for name in ARCHIVE_NAMES if name in files]
            if not names:
                continue
            require(isinstance(check.get("report"), str), "Archive cleanup requires a report path.")
            report = ROOT / check["report"]
            require(report.name == "report.json", f"Unexpected archive report path: {report}")
            try:
                parent = report.parent.resolve(strict=True)
            except OSError as error:
                raise VerificationError(f"Cannot resolve archive directory for {report}: {error}") from error
            require(parent.is_relative_to(run_root), f"Archive report is outside this verification run: {report}")
            for name in names:
                resolved = parent / name
                try:
                    info = os.lstat(resolved)
                except OSError as error:
                    raise VerificationError(f"Cannot inspect archive {resolved}: {error}") from error
                require(not stat.S_ISLNK(info.st_mode), f"Refusing to discard a symlinked archive: {resolved}")
                require(stat.S_ISREG(info.st_mode), f"Archive is not a regular file: {resolved}")
                require(resolved not in archives, f"Duplicate archive target: {resolved}")
                try:
                    label = self.relative(self.directory / resolved.relative_to(run_root))
                except ValueError as error:
                    raise VerificationError(f"Archive path is outside repository root: {resolved}") from error
                archives[resolved] = label
        discarded = self.evidence["discarded_archives"] = []
        for path, label in archives.items():
            path.unlink()
            discarded.append(label)

    def finish_run(self, checks_passed):
        try:
            self.sweep_scoped_images()
        except RUN_ERRORS as error:
            self.evidence["image_sweep_error"] = str(error)
            if checks_passed:
                self.evidence["error"] = str(error)
            print(f"Scoped image sweep failed: {error}", file=sys.stderr)
            return
        if checks_passed:
            self.discard_archives()
            self.evidence["passed"] = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prove", action="store_true")
    mode.add_argument("--doctor", action="store_true")
    mode.add_argument("--base-image", action="store_true", help="Print the pinned image to preload.")
    options = parser.parse_args()
    if options.base_image:
        try:
            print(fixture_base_image())
        except (OSError, ValueError) as error:
            parser.exit(1, f"FAIL {error}\n")
        return 0
    started = time.monotonic()
    runs = ROOT / ".verify/runs"
    runs.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="doctor-" if options.doctor else "run-", dir=runs))
    verify = Verification(directory)
    verify.evidence["mode"] = "doctor" if options.doctor else "prove" if options.prove else "verify"
    checks_passed = False
    try:
        try:
            verify.clean_tree("start")
            temporary = tempfile.TemporaryDirectory(prefix="scratch-", dir=directory)
            try:
                scratch = Path(temporary.name)
                verify.scratch = scratch
                arch = verify.doctor(scratch)
                if not options.doctor:
                    verify.drive(scratch, arch, options.prove)
            finally:
                primary_error = sys.exception()
                try:
                    temporary.cleanup()
                except OSError as error:
                    if primary_error is None:
                        raise
                    verify.evidence["cleanup_error"] = str(error)
                    print(f"Scratch cleanup failed: {error}", file=sys.stderr)
            verify.clean_tree("end")
            if options.doctor:
                verify.evidence["passed"] = True
            else:
                checks_passed = True
        finally:
            if not options.doctor:
                verify.finish_run(checks_passed)
    except RUN_ERRORS as error:
        verify.evidence.setdefault("error", str(error))
        print(f"FAIL {error}", file=sys.stderr)
    except BaseException as error:
        message = str(error)
        kind = type(error).__name__
        verify.evidence.setdefault("error", f"{kind}: {message}" if message else kind)
        raise
    finally:
        verify.evidence["wall_seconds"] = round(time.monotonic() - started, 3)
        evidence = directory / "evidence.json"
        problem.write_json(evidence, verify.evidence)
        if not options.doctor:
            problem.write_json(runs.parent / "evidence.json", verify.evidence)
    if verify.evidence["passed"]:
        pins = verify.evidence["pins"]
        print(f"PASS commit={pins['problems_commit']} input={pins['base_image']} reader={pins['enchantment']} "
              f"python={pins['python']} {pins['uv']} docker={pins['docker']} "
              f"wall={verify.evidence['wall_seconds']}s evidence={evidence.relative_to(ROOT)}")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
