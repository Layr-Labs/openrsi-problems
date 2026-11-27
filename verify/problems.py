"""Run the model-free Problems verification loop and retain replay evidence."""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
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

sys.path[:0] = [str(Path(__file__).resolve().parents[1] / path) for path in ("script", ".")]
import check_contract
import display_metadata
import problem
import problem_check
import problem_delivery
from verify import kissing

ROOT = problem.ROOT
ADDITION_CHAIN = ROOT / "examples/addition-chain"
ECHO = ROOT / "problems/echo.42"
PROTECTED = ROOT / "examples/protected-stages"
PYTHON = sys.executable
ARCH = {"aarch64": "arm64", "arm64": "arm64", "x86_64": "amd64"}
MIN_CONTAINERD_DOCKER = (29, 1)


@dataclass(frozen=True)
class ReleaseLeg:
    source: Path
    name: str
    rebuild: bool = False
    display_required: bool = False


RELEASES = (
    ReleaseLeg(ECHO, "echo", rebuild=True),
    ReleaseLeg(kissing.SOURCE, kissing.SOURCE.name, display_required=True),
)


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def native_architecture():
    return ARCH.get(platform.machine())


def grade_rows(report):
    return {case["name"]: case["attempts"] for case in report["checks"]}


def release_entries():
    entries = display_metadata.load_catalog(ROOT / "catalog/display-metadata.json")
    by_source = {}
    for leg in RELEASES:
        definition = problem.json_read(leg.source / "definition.json")
        key = definition["id"], definition["release"]
        entry = entries.get(key)
        require(entry is not None or not leg.display_required, f"{key[0]} release is missing its display metadata.")
        by_source[leg.source] = entry
    return by_source


def fixture_base_image(override):
    bases = set()
    for source in (ADDITION_CHAIN, PROTECTED, *(leg.source for leg in RELEASES)):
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
    require(override is None or override == base, "OPENRSI_VERIFY_BASE_IMAGE must match the fixture Dockerfiles.")
    return base if override is None else override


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
        cache_image = fixture_base_image(self.env.get("OPENRSI_VERIFY_BASE_IMAGE"))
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
        code, log = self.run(name, args, env={"TMPDIR": self.scratch})
        require(code == expected_exit, f"{name}: expected exit {expected_exit}, got {code}. {log[-1800:].strip()}")
        report = problem.json_read(output / "report.json", 4 * 1024**2)
        require(report["passed"] == (expected_exit == 0), f"{name} report disagrees with the exit code.")
        self.evidence["checks"][name] = {
            "report": self.relative(output / "report.json"), "logs": self.relative(output / "logs"),
            **{key: report.get(key) for key in ("source_sha256", "tools_sha256", "runtime", "checks",
                                               "repeatability", "payload_sha256", "files", "failure_kind", "error",
                                               "target_architecture")},
        }
        if expected_exit == 0:
            intended = target or "arm64"
            runtime = report["runtime"]
            mode = "native" if intended == native_architecture() else "emulated"
            require(runtime["architecture"] == intended and runtime["execution_mode"] == mode,
                    f"{name} ran on an unexpected Docker architecture.")
            self.evidence["counts"]["fixtures"] += len(report["checks"])
            self.evidence["counts"]["grades"] += sum(len(case["attempts"]) for case in report["checks"])
        return report

    def suite(self, protected):
        log = self.must_run("make-check", ["make", "check"], env={"OPENRSI_STAGE_TEST_DELIVERY": protected})
        count = re.search(r"Ran (\d+) tests? in ([\d.]+)s", log)
        require(count and re.search(r"^OK$", log, re.M), "Expected unittest success with zero skipped tests.")
        self.evidence["counts"]["unit_tests"] = int(count[1])
        self.evidence["unit_test_seconds"] = float(count[2])

    def sign_and_read(self, scratch, deliveries):
        store, key, source = scratch / "catalog", scratch / "test.key", scratch / "source.json"
        self.must_run("catalog-init", [PYTHON, "script/publish-problem.py", "init", "--key", key,
                                       "--source", source, "--url", "http://127.0.0.1/catalog.json"])
        releases = {}
        try:
            for folder, delivery in deliveries.items():
                signed = json.loads(self.must_run(f"catalog-sign-{folder.name}", [
                    PYTHON, "script/publish-problem.py", "release-prepared", "--key", key,
                    "--store", store, "--delivery", delivery, "--problem", folder]))
                archive = store / f"{signed['package_sha256']}.tar"
                require(problem_delivery.file_hash(archive) == problem_delivery.file_hash(delivery / "package.tar")
                        and signed["problem_sha256"] == problem_delivery.file_hash(delivery / "manifest.json"),
                        f"{folder.name}: the signed manifest or archive differs from the checked delivery.")
                releases[folder.name] = signed
        finally:
            key.unlink(missing_ok=True)
        args = [PYTHON, "script/publish-problem.py", "verify", "--source", source]
        read = json.loads(self.must_run("catalog-verify", [*args, "--store", store]))
        require(read == {"verified_packages": len(deliveries)}, "The disposable catalog must contain the checked releases.")
        for path in (source, store / "catalog.json"):
            shutil.copyfile(path, self.directory / ("catalog-" + path.name))
        self.evidence["catalog"] = releases
        first = next(iter(releases.values()))
        return args, store, f"{first['package_sha256']}.tar"

    def fault_scorer(self, name, source, mutation):
        folder = self.scratch / name
        shutil.copytree(source, folder)
        scorer = folder / "score.py"
        scorer.rename(folder / "original_score.py")
        with (folder / "Dockerfile").open("a") as recipe:
            recipe.write("\nCOPY original_score.py /opt/problem/\n")
        scorer.write_text(mutation)
        return folder

    def prove(self, scratch, arch, catalog):
        args, store, archive_name = catalog
        tampered = scratch / "tampered-catalog"
        shutil.copytree(store, tampered)
        with (tampered / archive_name).open("r+b") as stream:
            first = stream.read(1)
            stream.seek(0)
            stream.write(bytes([first[0] ^ 1]))
        code, log = self.run("fault-tampered-archive", [*args, "--store", tampered])
        self.proof("tampered-archive", code == 1 and "Problem package digest mismatch." in log,
                   "Pinned consumer rejected the archive digest.")

        source = self.fault_scorer("invalid-acceptance", ADDITION_CHAIN, """import json
from pathlib import Path
from runpy import run_path

run_path("/opt/problem/original_score.py")
result = Path("/output/result.json")
if json.loads(result.read_bytes())["status"] == "invalid":
    result.write_text(json.dumps({"status": "evaluated", "score": 5}))
""")
        report = self.check("fault-invalid-acceptance", source, target=arch, expected_exit=1)
        cases = {case["name"]: case for case in report["checks"]}
        self.proof("invalid-acceptance", report["failure_kind"] == "expectation_mismatch"
                   and report["repeatability"]["passed"] and not cases["invalid-chain"]["passed"]
                   and all(row["status"] == "evaluated" for row in cases["invalid-chain"]["attempts"]),
                   "An invalid candidate scored in both runs.")

        source = self.fault_scorer("grade-drift", ECHO, """import json
from pathlib import Path
from runpy import run_path
from time import monotonic_ns

run_path("/opt/problem/original_score.py")
result = Path("/output/result.json")
grade = json.loads(result.read_bytes())
if grade["score"] == 1:
    grade["score"] = monotonic_ns() // 1000
    result.write_text(json.dumps(grade))
""")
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

    def check_rebuilt(self, leg, delivery):
        _, checks, files = problem.validate(leg.source)
        source = self.scratch / f"{leg.name}-first-source"
        problem.copy_files(files, source)
        build = self.evidence[f"{leg.name}_first_build"] = {}
        with self.evaluator_engine(f"{leg.name}-first-build", leg.source, build) as engine:
            evaluator = engine.build(source, checks["dockerfile"])
            archive = self.scratch / f"{leg.name}-first-image.tar.gz"
            config = problem_delivery.export_image(evaluator, archive)
            build.update(evaluator_image=config, loaded_evaluator_image=engine.load(archive, config))
            prepared = self.check(delivery.name, leg.source)
            require(config == prepared["runtime"]["evaluator_image"],
                    f"Repeated {leg.name} builds produced different evaluator images.")
        if self.containerd_store:
            with (tarfile.open(delivery / "package.tar") as package,
                  tarfile.open(fileobj=package.extractfile("evaluator.tar.gz"), mode="r:gz") as image):
                index = json.load(image.extractfile("index.json"))
            self.evidence[f"{leg.name}_rebuild_index"] = index
            require(any("io.containerd.manifest.subject" in descriptor.get("annotations", {})
                        for descriptor in index["manifests"]),
                    f"The rebuilt {leg.name} delivery lacks a top-level containerd referrer.")
        return prepared

    def check_release(self, leg, arch, entry):
        native = self.check(f"{leg.source.name}-native", leg.source, target=arch)
        delivery = self.directory / f"{leg.name}-delivery"
        prepared = self.check_rebuilt(leg, delivery) if leg.rebuild else self.check(delivery.name, leg.source)
        replay = self.check(f"{leg.name}-replay", leg.source, prepared=delivery)
        require(prepared["files"] == replay["files"] and grade_rows(prepared) == grade_rows(replay),
                f"{leg.name} package replay changed the delivery bytes or complete grades.")
        require(grade_rows(native) == grade_rows(prepared),
                f"{leg.name} native and package grades differ.")

        if entry is not None:
            for attempts in grade_rows(prepared).values():
                for grade in attempts:
                    display_metadata.check_grade(entry, grade)
        self.evidence.setdefault("release_architectures", {})[leg.name] = {
            "native": arch, "delivery": "arm64", "complete_results_equal": True,
        }
        if arch != "amd64":
            self.evidence["skips"][f"{leg.name}-x86-64-comparison"] = (
                "The native and delivery runs are both ARM64. The x86-64 comparison requires a native Linux x86-64 runner.")
        return delivery

    @contextmanager
    def evaluator_engine(self, name, source, evidence, arch=None):
        output = self.directory / name
        output.mkdir()
        env = check_contract.environment(source, problem)
        if arch:
            env["requirements"]["architecture"] = arch
        engine = problem_check.DockerChecks(problem, env, output)
        engine.verify_scope = self.env["OPENRSI_VERIFY_IMAGE_SCOPE"]
        evidence["logs"] = self.relative(engine.logs)
        print(f"Running {name}", flush=True)
        try:
            yield engine
        finally:
            primary_error = sys.exception()
            try:
                engine.close()
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                if primary_error is None:
                    raise
                evidence["cleanup_error"] = str(error)
                print(f"{name} cleanup failed: {error}", file=sys.stderr)

    def drive(self, scratch, arch, prove, entries):
        if arch == "arm64":
            self.evidence["skips"]["linux-amd64-native"] = "Requires a native Linux x86-64 runner."
            self.evidence["skips"]["linux-arm64-qemu"] = "Linux-only replay. This Mac runs ARM64 natively."
        self.evidence["skips"]["ecdsa-case-selection"] = (
            "The pinned scorer derives test cases from the submission. This loop does not test ECDSA.")
        protected = self.directory / "protected-delivery"
        self.check("protected-delivery", PROTECTED)
        self.suite(protected)
        addition = self.check("addition-chain-native", ADDITION_CHAIN, target=arch)
        if arch == "amd64":
            arm_addition = self.check("addition-chain-arm64", ADDITION_CHAIN, target="arm64")
            require(grade_rows(addition) == grade_rows(arm_addition), "AMD64 and ARM64 Addition Chain grades differ.")
        deliveries = {leg.source: self.check_release(leg, arch, entries[leg.source]) for leg in RELEASES}
        entry = entries[kissing.SOURCE]
        kissing.time_grader(self, arch, {machine for machine, target in ARCH.items() if target == arch}, entry, prove)
        catalog = self.sign_and_read(scratch, deliveries)
        if prove:
            self.prove(scratch, arch, catalog)
            kissing.prove(self, arch, entry)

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
            print(fixture_base_image(os.environ.get("OPENRSI_VERIFY_BASE_IMAGE")))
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
        entries = release_entries()
        temporary = tempfile.TemporaryDirectory(prefix="scratch-", dir=directory)
        try:
            scratch = Path(temporary.name)
            verify.scratch = scratch
            arch = verify.doctor(scratch)
            if not options.doctor:
                verify.drive(scratch, arch, options.prove, entries)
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
        verify.evidence["wall_seconds"] = round(time.monotonic() - started, 3)
        evidence = directory / "evidence.json"
        problem.write_json(evidence, verify.evidence)
        if not options.doctor:
            with tempfile.NamedTemporaryFile(dir=runs.parent, delete=False) as stream:
                temporary = Path(stream.name)
            try:
                shutil.copyfile(evidence, temporary)
                temporary.replace(runs.parent / "evidence.json")
            finally:
                temporary.unlink(missing_ok=True)
    if verify.evidence["passed"]:
        pins = verify.evidence["pins"]
        print(f"PASS commit={pins['problems_commit']} input={pins['base_image']} reader={pins['enchantment']} "
              f"python={pins['python']} {pins['uv']} docker={pins['docker']} "
              f"wall={verify.evidence['wall_seconds']}s evidence={evidence.relative_to(ROOT)}")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
