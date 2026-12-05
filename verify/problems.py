"""Run the model-free Problems verification loop and retain replay evidence."""
import argparse
import gzip
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
import check_contract
import problem
import problem_check
import problem_delivery

ROOT = problem.ROOT
ADDITION_CHAIN = ROOT / "examples/addition-chain"
ECHO = ROOT / "beta/echo.42"
PROTECTED = ROOT / "examples/protected-stages"
PYTHON = sys.executable
ARCH = {"aarch64": "arm64", "arm64": "arm64", "x86_64": "amd64"}
MIN_CONTAINERD_DOCKER = (29, 1)


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def native_architecture():
    return ARCH.get(platform.machine())


def grade_rows(report):
    return {case["name"]: case["attempts"] for case in report["checks"]}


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
    def __init__(self, directory):
        self.directory = directory
        self.env = dict(os.environ, UV_OFFLINE="1", UV_PYTHON_DOWNLOADS="never",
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
            result = subprocess.run(argv, cwd=ROOT, env={**self.env, **record.get("environment", {})},
                                    stdout=stream, stderr=subprocess.STDOUT)
        record.update(exit_code=result.returncode, wall_seconds=round(time.monotonic() - started, 3))
        return result.returncode, log.read_text(errors="replace")

    def must_run(self, name, argv, *, env=None):
        code, output = self.run(name, argv, env=env)
        require(code == 0, f"{name} failed (exit {code}). {output[-1800:].strip()}")
        return output

    def clean_tree(self, phase):
        status = self.must_run(f"git-status-{phase}", ["git", "status", "--porcelain", "--untracked-files=all"])
        require(not status, f"Verification requires a clean checkout ({phase}).\n{status.rstrip()}")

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
            "problems_commit": self.must_run("git-head", ["git", "rev-parse", "HEAD"]).strip(),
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

    def suite(self, protected):
        log = self.must_run("make-check", ["make", "check", "TEST_ARGS=-v"],
                            env={"OPENRSI_STAGE_TEST_DELIVERY": protected})
        count = re.search(r"Ran (\d+) tests? in [\d.]+s", log)
        success = re.search(r"^OK(?: \(skipped=(\d+)\))?$", log, re.M)
        skipped = re.findall(r"^(\w+) \(([^)]+)\) \.\.\. skipped (.+)$", log, re.M)
        require(count and success and int(success[1] or 0) == len(skipped),
                "Expected unittest success with all skips identified.")
        optional = "test_consensus_fast_draft.ConsensusFastDraftTests.test_offline_draft_checks"
        reason = "Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare."
        for method, identity, explanation in skipped:
            identity = identity if identity.endswith("." + method) else identity + "." + method
            require(identity == optional and explanation == repr(reason)
                    and not (ROOT / "beta/consensus-fast-full/content/problem/resources/upstream").is_dir(),
                    f"Unexpected skipped test: {identity}: {explanation}")
            self.evidence["skips"][identity] = reason
        self.evidence["counts"]["unit_tests"] = int(count[1])
        self.evidence["counts"]["unit_tests_skipped"] = len(skipped)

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

    def prove(self, scratch, arch, catalog, echo_delivery):
        self.prove_corrupt_gzip_manifest(scratch)
        self.prove_republish_retired(scratch, echo_delivery)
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
        write = 'Path("/output/result.json").write_text'
        scorer.write_text(original.replace(write, 'if not valid:\n    result = {"status": "evaluated", "score": 5}\n' + write))
        report = self.check("fault-invalid-acceptance", source, target=arch, expected_exit=1)
        cases = {case["name"]: case for case in report["checks"]}
        self.proof("invalid-acceptance", report["failure_kind"] == "expectation_mismatch"
                   and report["repeatability"]["passed"] and not cases["invalid-chain"]["passed"]
                   and all(row["status"] == "evaluated" for row in cases["invalid-chain"]["attempts"]),
                   "An invalid candidate scored in both runs.")

        source = scratch / "grade-drift"
        shutil.copytree(ECHO, source)
        scorer = source / "score.py"
        scorer.write_text(scorer.read_text().replace("1 if correct else 0",
                          '__import__("time").monotonic_ns() // 1000 if correct else 0'))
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
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                if primary_error is None:
                    raise
                build["cleanup_error"] = str(error)
                print(f"Echo build cleanup failed: {error}", file=sys.stderr)

    def drive(self, scratch, arch, prove):
        if arch == "arm64":
            self.evidence["skips"]["linux-amd64-native"] = "Requires a native Linux x86-64 runner."
            self.evidence["skips"]["linux-arm64-qemu"] = "Linux-only replay. This Mac runs ARM64 natively."
        self.evidence["skips"]["ecdsa-case-selection"] = (
            "The pinned scorer derives test cases from the submission. This loop does not test ECDSA.")
        protected = self.directory / "protected-delivery"
        self.check("protected-delivery", PROTECTED)
        self.suite(protected)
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
        removed = self.evidence["discarded_archives"] = []
        for check in self.evidence["checks"].values():
            directory = (ROOT / check["report"]).parent
            for name in ("package.tar", "reference.tar.gz", "dependencies.tar.gz"):
                if name in check["files"]:
                    path = directory / name
                    path.unlink()
                    removed.append(self.relative(path))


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
        if not options.doctor:
            verify.discard_archives()
        verify.evidence["passed"] = True
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        verify.evidence["error"] = str(error)
        print(f"FAIL {error}", file=sys.stderr)
    finally:
        if not options.doctor:
            try:
                verify.sweep_scoped_images()
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                verify.evidence["image_sweep_error"] = str(error)
                if verify.evidence["passed"]:
                    verify.evidence.update(passed=False, error=str(error))
                print(f"Scoped image sweep failed: {error}", file=sys.stderr)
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
