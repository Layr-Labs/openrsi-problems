#!/usr/bin/env python3
"""Author, check and prepare review evidence for an unpublished OpenRSI problem."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import selectors
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
IDENTIFIER = re.compile(r"[a-z0-9][a-z0-9._-]{0,127}\Z")
IGNORED = {".git", ".venv", "__pycache__", ".DS_Store"}
MAX_FILE = 32 * 1024**2
MAX_SOURCE = 512 * 1024**2


class CheckError(ValueError):
    pass


def read_file(path, limit=MAX_FILE):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            raise CheckError(f"Expected a regular file of at most {limit} bytes: {path.name}")
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise CheckError(f"File grew beyond its limit: {path.name}")
    return raw


def json_read(path, limit=64 * 1024):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise CheckError(f"Duplicate JSON key: {key}")
            result[key] = value
        return result
    return json.loads(read_file(path, limit), object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(CheckError(f"Invalid number: {value}")))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + "." + uuid.uuid4().hex)
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")
    temporary.replace(path)


def relative(value):
    if (not isinstance(value, str) or not value or value.startswith("/")
            or any(part in {"", ".", ".."} for part in value.split("/"))
            or any(c in value for c in "\\\0\n\r,")):
        raise CheckError(f"Expected a relative path without traversal: {value!r}")
    return Path(value)


def command_args(value):
    if (not isinstance(value, list) or not 1 <= len(value) <= 64
            or any(not isinstance(v, str) or not v or "\0" in v or len(v) > 4096 for v in value)):
        raise CheckError("Commands must be nonempty argument arrays (no shell strings).")


def source_files(folder):
    """Hash/copy the same bounded regular source files; never follow links."""
    total, files = 0, {}
    for directory, dirs, names in os.walk(folder, followlinks=False):
        parent = Path(directory)
        dirs[:] = sorted(d for d in dirs if d not in IGNORED)
        if any((parent / d).is_symlink() for d in dirs):
            raise CheckError("Source directory symlinks are not supported.")
        for name in sorted(names):
            if name in IGNORED:
                continue
            path = parent / name
            rel = path.relative_to(folder).as_posix()
            relative(rel)
            if name == ".env" or name.startswith(".env.") or name.endswith((".key", ".pem")):
                raise CheckError(f"Keep credentials and private keys outside the problem folder: {rel}")
            raw = read_file(path)
            total += len(raw)
            if total > MAX_SOURCE or len(files) >= 10000:
                raise CheckError("Draft source exceeds 512 MiB or 10,000 files.")
            files[rel] = (raw, bool(path.stat().st_mode & 0o111))
    return files


def digest(files):
    inventory = [{"path": name, "sha256": hashlib.sha256(raw).hexdigest(), "executable": executable}
                 for name, (raw, executable) in sorted(files.items())]
    return hashlib.sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def copy_files(files, target):
    target.mkdir(parents=True, exist_ok=True)
    for name, (raw, executable) in files.items():
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o755 if executable else 0o644)


def expectation(value):
    if not isinstance(value, dict) or value.get("status") not in {"evaluated", "invalid"}:
        raise CheckError("Expected result must have status evaluated or invalid.")
    if set(value) != ({"status", "score"} if value["status"] == "evaluated" else {"status"}):
        raise CheckError("Expected evaluated results need exactly status and score; invalid needs status only.")
    if value["status"] == "evaluated":
        score = value["score"]
        if type(score) not in (int, float) or not math.isfinite(score) or score < 0:
            raise CheckError("Scores must be finite, nonnegative numbers; lower is better.")


def validate(folder):
    files = source_files(folder)
    definition, checks = json_read(folder / "definition.json"), json_read(folder / "checks.json")
    if not isinstance(definition, dict) or set(definition) != {"id", "release", "title", "description", "evaluator"}:
        raise CheckError("definition.json must contain id, release, title, description and evaluator.")
    for key in ("id", "release"):
        if not isinstance(definition[key], str) or not IDENTIFIER.fullmatch(definition[key]):
            raise CheckError(f"Invalid {key}.")
    for key, maximum in (("title", 512), ("description", 16384)):
        if not isinstance(definition[key], str) or not 0 < len(definition[key].encode()) <= maximum:
            raise CheckError(f"Invalid {key}.")
    evaluator = definition["evaluator"]
    if (not isinstance(evaluator, dict) or not {"candidate_path", "build", "score"} <= set(evaluator)
            or set(evaluator) - {"candidate_path", "build", "score", "research"}):
        raise CheckError("Unsupported evaluator definition.")
    relative(evaluator["candidate_path"])
    for key in ("build", "score", *(("research",) if "research" in evaluator else ())):
        command_args(evaluator[key])
    if "content/problem/description.md" not in files:
        raise CheckError("Missing content/problem/description.md.")
    for name in files:
        if name.startswith("content/") and not name.startswith(("content/problem/", "content/workspace/")):
            raise CheckError(f"Unsupported published content path: {name}")
    if (not isinstance(checks, dict) or set(checks) != {"version", "dockerfile", "tests", "reference"}
            or type(checks["version"]) is not int or checks["version"] != 1):
        raise CheckError("checks.json needs version 1, dockerfile, tests and reference.")
    if relative(checks["dockerfile"]).as_posix() not in files:
        raise CheckError("Missing evaluator Dockerfile.")
    tests = checks["tests"]
    if not isinstance(tests, list) or not 2 <= len(tests) <= 50:
        raise CheckError("Supply 2–50 tests, including valid and invalid candidates.")
    seen, statuses = {"reference-harness"}, set()
    for test in tests:
        if not isinstance(test, dict) or set(test) != {"name", "candidate", "expected"}:
            raise CheckError("Each test needs name, candidate and expected.")
        name = test["name"]
        if not isinstance(name, str) or not IDENTIFIER.fullmatch(name) or name in seen:
            raise CheckError("Test names must be unique identifiers.")
        seen.add(name)
        candidate = folder / relative(test["candidate"])
        if not candidate.is_dir():
            raise CheckError(f"Missing candidate fixture: {test['candidate']}")
        expectation(test["expected"])
        statuses.add(test["expected"]["status"])
    if statuses != {"evaluated", "invalid"}:
        raise CheckError("Include at least one evaluated and one invalid candidate test.")
    reference = checks["reference"]
    if not isinstance(reference, dict) or set(reference) != {"path", "expected"}:
        raise CheckError("Reference needs path and expected.")
    expectation(reference["expected"])
    if reference["expected"]["status"] != "evaluated":
        raise CheckError("The reference harness must produce a valid score.")
    harness = folder / relative(reference["path"])
    manifest = json_read(harness / "harness.json")
    execution = manifest.get("execution", {}) if isinstance(manifest, dict) else {}
    if (not isinstance(manifest, dict) or not isinstance(execution, dict)
            or manifest.get("kind") != "harness" or execution.get("interface") != "openrsi-exec-v1"
            or set(execution) - {"interface", "dockerfile", "entrypoint", "build_limits"}):
        raise CheckError("Reference must use the openrsi-exec-v1 harness contract.")
    command_args(execution.get("entrypoint"))
    if not (harness / relative(execution.get("dockerfile"))).is_file():
        raise CheckError("Missing reference harness Dockerfile.")
    return definition, checks, files


def run_command(argv, timeout=60):
    """Drain output continuously, retain a bounded tail, and always reap the process."""
    process = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = bytearray()
    deadline = time.monotonic() + timeout
    try:
        os.set_blocking(process.stdout.fileno(), False)
        with selectors.DefaultSelector() as ready:
            ready.register(process.stdout, selectors.EVENT_READ)
            while ready.get_map():
                if time.monotonic() >= deadline:
                    raise CheckError(f"Timed out after {timeout}s: {' '.join(argv[:2])}")
                for key, _ in ready.select(.1):
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        ready.unregister(key.fileobj)
                    else:
                        output.extend(chunk)
                        del output[:-65536]
        return process.wait(timeout=max(.1, deadline - time.monotonic())), output.decode(errors="replace")
    finally:
        if process.poll() is None:
            process.kill()
        process.wait()
        process.stdout.close()


def docker(*args, timeout=60):
    status, output = run_command(["docker", *map(str, args)], timeout)
    if status:
        raise CheckError(f"Docker {' '.join(map(str, args[:2]))} failed:\n{output[-4000:]}")
    return output


class LocalDocker:
    def __init__(self, seconds):
        self.seconds, self.tags = seconds, []

    def build(self, folder, recipe):
        tag = "openrsi-draft-" + uuid.uuid4().hex
        self.tags.append(tag)
        print(f"Building Linux ARM64 image from {recipe}", file=sys.stderr, flush=True)
        docker("build", "--platform", "linux/arm64", "--network", "none",
               "-t", tag, "-f", folder / recipe, folder, timeout=600)
        image = json.loads(docker("image", "inspect", tag))[0]
        if (image.get("Os") != "linux" or image.get("Architecture") != "arm64"
                or image.get("Config", {}).get("Volumes")):
            raise CheckError("Images must be Linux ARM64 and must not declare VOLUME.")
        return image["Id"]

    def run(self, image, argv, mounts, workdir, env=None, user="10000:10000"):
        name = "openrsi-draft-" + uuid.uuid4().hex
        args = ["create", "--name", name, "--platform", "linux/arm64", "--network", "none",
                "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
                "--pids-limit", "128", "--memory", "512m", "--memory-swap", "512m",
                "--cpus", "1", "--user", user, "--log-driver", "none",
                "--tmpfs", "/tmp:rw,nosuid,nodev,size=64m", "--workdir", workdir]
        for source, destination, writable in mounts:
            if "," in str(source):
                raise CheckError("Docker mount paths must not contain commas.")
            args += ["--mount", f"type=bind,src={source},dst={destination}" + ("" if writable else ",readonly")]
        for key, value in {"HOME": "/tmp", **(env or {})}.items():
            args += ["--env", f"{key}={value}"]
        try:
            docker(*args, "--entrypoint", argv[0], image, *argv[1:])
            status, output = run_command(["docker", "start", "-a", name], self.seconds)
            # docker start's exit code is not always the container exit code.
            state = json.loads(docker("inspect", "--format", "{{json .State}}", name))
            if state.get("OOMKilled"):
                raise CheckError(f"Container exceeded 512 MiB memory.\n{output[-2000:]}")
            if state.get("Running") or state.get("Error") or (status and not state.get("ExitCode")):
                raise CheckError(f"Container did not finish normally.\n{output[-2000:]}")
            return state["ExitCode"], output
        finally:
            docker("rm", "-f", name)

    def close(self):
        for tag in self.tags:
            run_command(["docker", "image", "rm", tag])


def writable(path):
    path.mkdir(parents=True, exist_ok=True)
    path.chmod(0o777)
    return path


def score_candidate(engine, image, policy, candidate, stage):
    frozen = stage / "candidate"
    files = source_files(candidate)
    if len(files) > 2000 or sum(len(v[0]) for v in files.values()) > 64 * 1024**2:
        raise CheckError("Candidate exceeds runtime limits.")
    if any(len(v[0]) > 8 * 1024**2 for v in files.values()):
        raise CheckError("Candidate file exceeds runtime 8 MiB limit.")
    copy_files(files, frozen)
    work, output, sealed = (writable(stage / name) for name in ("work", "output", "input"))
    status, log = engine.run(image, policy["build"], [(frozen, "/candidate", False), (work, "/work", True)], "/work")
    if status:
        return {"status": "invalid", "reason": "candidate_build_failed", "exit_code": status}, log
    artifact = read_file(work / "submission", 64 * 1024**2)
    (sealed / "submission").write_bytes(artifact)
    status, scoring_log = engine.run(image, policy["score"], [(sealed, "/input", False), (output, "/output", True)],
                                    "/output", user="20001:20001")
    if status:
        raise CheckError(f"Trusted evaluator failed (exit {status}).\n{scoring_log[-2000:]}")
    result = json_read(output / "result.json")
    if not isinstance(result, dict) or set(result) - {"status", "score", "reason", "metrics"}:
        raise CheckError("Invalid evaluator result object.")
    expectation({k: v for k, v in result.items() if k in {"status", "score"}})
    return result, log + scoring_log


def reference_candidate(engine, folder, definition, reference, stage):
    harness = folder / reference["path"]
    execution = json_read(harness / "harness.json")["execution"]
    image = engine.build(harness, execution["dockerfile"])
    workspace = writable(stage / "workspace")
    if (folder / "content/workspace").exists():
        copy_files(source_files(folder / "content/workspace"), workspace)
        for path in workspace.rglob("*"):
            path.chmod(0o777 if path.is_dir() else 0o666)
    task = stage / "task.json"
    policy = definition["evaluator"]
    write_json(task, {"problem": {"id": definition["id"], "release": definition["release"], "files": "/problem"},
                     "workspace": "/workspace/repo", "candidate_paths": [policy["candidate_path"]],
                     "gateway": None, "model": "none", "reasoning_effort": "none",
                     "evaluation": {"interactive": False, "command": None},
                     "budget": {"max_tokens": None, "max_cost_microusd": 0, "max_elapsed_ms": engine.seconds * 1000}})
    status, log = engine.run(image, execution["entrypoint"],
                            [(workspace, "/workspace/repo", True), (task, "/run/task.json", False),
                             (folder / "content/problem", "/problem", False)], "/workspace/repo",
                            {"OPENRSI_TASK": "/run/task.json", "OPENRSI_WORKSPACE": "/workspace/repo",
                             "CANDIDATE_PATH": "/workspace/repo/" + policy["candidate_path"]})
    if status:
        raise CheckError(f"Reference harness exited with {status}.\n{log[-2000:]}")
    candidate = workspace / policy["candidate_path"]
    # Detect links anywhere in harness output before following the candidate path.
    source_files(workspace)
    if not candidate.is_dir():
        raise CheckError("Reference harness did not create its candidate folder.")
    return candidate, image, log


def test_problem(folder, report_path, seconds=60):
    definition, checks, files = validate(folder)
    report = {"version": 1, "kind": "local-draft-checks", "attested": False, "passed": False,
              "problem_id": definition["id"], "release": definition["release"],
              "source_sha256": digest(files), "tool_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "stage_timeout_seconds": seconds, "checks": [], "images": {}}
    engine = LocalDocker(seconds)
    try:
        with tempfile.TemporaryDirectory(prefix="openrsi-draft-") as temp:
            root = Path(temp).resolve()
            snapshot = root / "source"
            copy_files(files, snapshot)
            image = engine.build(snapshot, checks["dockerfile"])
            report["images"]["evaluator"] = image
            candidates = [(test["name"], snapshot / test["candidate"], test["expected"]) for test in checks["tests"]]
            reference, harness_image, log = reference_candidate(
                engine, snapshot, definition, checks["reference"], root / "reference")
            report["images"]["reference"] = harness_image
            report["reference_log"] = log[-4000:]
            candidates.append(("reference-harness", reference, checks["reference"]["expected"]))
            for index, (name, candidate, expected) in enumerate(candidates):
                print(f"Checking {name} twice in fresh containers", file=sys.stderr, flush=True)
                results, logs = [], []
                for repeat in range(2):
                    result, log = score_candidate(engine, image, definition["evaluator"], candidate,
                                                  root / f"check-{index}-{repeat}")
                    results.append(result)
                    logs.append(log[-2000:])
                passed = results[0] == results[1] and all(results[0].get(k) == v for k, v in expected.items())
                report["checks"].append({"name": name, "expected": expected, "results": results,
                                         "passed": passed, "logs": logs})
            if digest(source_files(folder)) != report["source_sha256"]:
                raise CheckError("Source changed while checks ran; rerun against the current files.")
            report["passed"] = all(item["passed"] for item in report["checks"])
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
    finally:
        try:
            engine.close()
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            report["passed"] = False
            report["cleanup_error"] = str(error)
        write_json(report_path, report)
    return report


def review(folder, report_path):
    definition, _, files = validate(folder)
    report = json_read(report_path, 4 * 1024**2)
    if (report.get("kind") != "local-draft-checks" or report.get("passed") is not True
            or not report.get("checks") or any(c.get("passed") is not True for c in report["checks"])
            or report.get("source_sha256") != digest(files)
            or report.get("tool_sha256") != hashlib.sha256(Path(__file__).read_bytes()).hexdigest()):
        raise CheckError("Review requires passing checks for the current source and current authoring tool. Rerun test.")
    return f"""## Problem: {definition['title']}

Propose `{definition['id']}` / `{definition['release']}` for review in OpenRSI Problems.

Describe the research question, licenses, scoring rule and any harness-author constraints here.

## Local validation

- Source SHA-256: `{report['source_sha256']}`
- Evaluator image: `{report['images']['evaluator']}`
- Reference image: `{report['images']['reference']}`
- {len(report['checks'])} cases passed, each repeated in fresh offline Linux ARM64 containers.
- Includes valid/invalid candidates and an offline reference harness.

Attach the JSON check report and reproduce with:
```sh
python3 script/problem.py test problems/{definition['id']} --report local/{definition['id']}-checks.json
```

These are local author checks, not an execution attestation or publication approval.
Reviewers must inspect and rerun the source. Model gateway and interactive research
evaluation are not exercised by this offline check. Publication requires the
operator's signed release workflow and separate attested-run approval.
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    init = sub.add_parser("init", help="Create a draft from the offline math example.")
    init.add_argument("folder", type=Path)
    init.add_argument("--id", required=True)
    init.add_argument("--title", required=True)
    for name in ("validate", "test", "review"):
        command = sub.add_parser(name)
        command.add_argument("folder", type=Path)
        if name in {"test", "review"}:
            command.add_argument("--report", type=Path, required=True)
        if name == "test":
            command.add_argument("--timeout", type=int, default=60, help="Seconds per stage, 1–1200 (default 60).")
    args = parser.parse_args()
    try:
        if args.command == "init":
            if not IDENTIFIER.fullmatch(args.id) or not 0 < len(args.title.encode()) <= 512:
                raise CheckError("Supply a valid problem id and title.")
            if args.folder.exists():
                raise CheckError("Destination exists; choose a new folder to preserve existing work.")
            shutil.copytree(ROOT / "examples/addition-chain", args.folder)
            definition = json_read(args.folder / "definition.json")
            definition.update(id=args.id, title=args.title)
            write_json(args.folder / "definition.json", definition)
            print(f"Created draft at {args.folder}. Replace the example statement, evaluator and tests together.")
            return 0
        folder = args.folder.resolve(strict=True)
        if not folder.is_dir():
            raise CheckError("Expected a problem folder.")
        if hasattr(args, "report") and args.report.resolve().is_relative_to(folder):
            raise CheckError("Keep generated check reports outside the problem source folder.")
        if args.command == "validate":
            definition, _, files = validate(folder)
            print(json.dumps({"valid": True, "problem_id": definition["id"], "source_sha256": digest(files)}))
        elif args.command == "review":
            print(review(folder, args.report))
        else:
            if not 1 <= args.timeout <= 1200:
                raise CheckError("Timeout must be 1–1200 seconds.")
            report = test_problem(folder, args.report, args.timeout)
            print(json.dumps({"passed": report["passed"], "report": str(args.report), "error": report.get("error")}))
            return 0 if report["passed"] else 1
        return 0
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"Problem check failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
