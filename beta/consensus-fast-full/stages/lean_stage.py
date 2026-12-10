"""Fixed protected-stage operations. Never imported by the trusted simulator."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, "/opt/problem")
from submission_io import MAX_ARTIFACT, decode, regular_bytes

DEPENDENCIES = Path("/opt/consensus-dependencies")
UPSTREAM = Path("/opt/consensus-upstream")
TEMPLATE = Path("/opt/consensus-template")
WORK = Path("/work")


def run(command, cwd, deadline):
    if not shutil.which(command[0]):
        raise FileNotFoundError(f"required tool is missing: {command[0]}")
    # No unbounded in-memory build output. A bounded tail is printed on failure.
    log = WORK / "stage.log"
    with log.open("ab") as stream:
        try:
            status = subprocess.run(command, cwd=cwd, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=deadline).returncode
        except subprocess.TimeoutExpired:
            status = 124
    if status:
        with log.open("rb") as stream:
            stream.seek(max(0, log.stat().st_size - 16384))
            tail = stream.read()
        print(tail.decode("utf-8", errors="replace"), file=sys.stderr)
        # A recipe/setup failure must not satisfy an invalid candidate fixture.
        if any(marker in tail for marker in
               (b"Read-only file system", b"read-only file system", b"No such file or directory",
                b"permission denied (error code: 13)")):
            return 125
        return 1
    return 0


def project():
    target = WORK / "project"
    shutil.copytree(TEMPLATE, target)
    for path in target.rglob("*"):
        if path.is_symlink():
            raise ValueError("unexpected link in prepared project")
        path.chmod(0o700 if path.is_dir() else 0o600)
    decode(regular_bytes(Path("/input/source.json"), MAX_ARTIFACT), target / "submission")
    return target


def inventory(root):
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*.lean")}


def proof():
    root = project()
    before = inventory(root)
    sys.path[:0] = [str(UPSTREAM / "verifier")]
    import stage_artifacts
    modules = stage_artifacts.candidate_modules(root / "submission")
    status = run(["lake", "build", *modules], root, 1800)
    if status:
        return status
    if inventory(root) != before:
        return 1
    imports = WORK / "imports"
    built = root / ".lake/build/lib/lean"
    for required in ("Solution.olean", "ConsensusCandidate/Protocol.olean"):
        if not (built / required).is_file():
            raise FileNotFoundError(f"missing proof root output {required}")
    for module in modules:
        stem = module.replace(".", "/")
        if not (built / (stem + ".olean")).is_file():
            return 1
        # Replay.lean reads only .olean/.olean.server/.olean.private as raw data.
        for suffix in (".olean", ".olean.private", ".olean.server"):
            relative = Path(stem + suffix)
            source = built / relative
            if not source.exists():
                continue
            if source.is_symlink():
                return 1
            destination = imports / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
    return 0


def audit():
    # Declaration-only kernel replay and fresh code generation. Candidate .olean
    # files in /input/imports are read as data only and are NOT on LEAN_PATH.
    paths = json.loads((TEMPLATE / "audit-path.json").read_text())
    os.environ["LEAN_PATH"] = ":".join(paths)
    replay_json = WORK / "replay.json"
    adapter_c = WORK / "Adapter.c"
    status = run(
        ["lean", "--trust=0", "-M", "8192", "--run",
         str(UPSTREAM / "verifier/Replay.lean"),
         "/input/modules.txt", "/input/imports",
         str(TEMPLATE / "trusted-modules.txt"),
         str(replay_json), str(adapter_c)],
        WORK, 900)
    if status:
        return status
    sys.path[:0] = [str(UPSTREAM / "scripts"), str(UPSTREAM / "verifier"), str(UPSTREAM / "simulator")]
    import verify
    verify.require_audit_reports(WORK / "stage.log")
    for artifact in (replay_json, adapter_c):
        if artifact.is_symlink() or not artifact.is_file():
            raise ValueError(f"missing replay output: {artifact.name}")
    return 0


def extract():
    # Package only immutable organizer/dependency C plus the kernel-replayed Adapter.c.
    # Candidate build trees and candidate .lean sources are never visible here.
    output = WORK / "extracted"
    status = run(
        ["python", str(UPSTREAM / "simulator/extraction/extract_c.py"),
         "--workspace", str(TEMPLATE), "--root", "ConsensusSim.Adapter",
         "--out", str(output), "--no-build",
         "--module-inventory", "/input/extraction-modules.json",
         "--regenerated-root", "/input/Adapter.c",
         "--lean-prefix", "/opt/lean", "--timeout", "1200"],
        WORK, 1250)
    if status:
        return status
    sys.path[:0] = [str(UPSTREAM / "scripts"), str(UPSTREAM / "verifier"), str(UPSTREAM / "simulator")]
    import protocol_package
    provenance_raw = regular_bytes(Path("/input/provenance.json"), protocol_package.MAX_METADATA_BYTES)
    (output / "PROVENANCE.json").write_bytes(provenance_raw)
    (output / "extract.log").unlink(missing_ok=True)
    protocol_package.validate(output, protocol_package.strict_json(provenance_raw.decode("utf-8")),
                              trusted=DEPENDENCIES)
    return 0


def compile_native():
    cache = WORK / "cache"
    profile = json.loads((UPSTREAM / "profiles/dev/profile.json").read_text())
    memoize = profile.get("memoize") or []
    command = [str(UPSTREAM / "simulator/src/build/sim"), "build",
               "--protocol_c", "/input/package", "--lean_prefix", "/opt/lean",
               "--cache", str(cache), "--jobs", "4"]
    if memoize:
        command += ["--memoize", ",".join(memoize)]
    status = run(command, WORK, 1200)
    if status:
        return status
    sys.path[:0] = [str(UPSTREAM / "scripts"), str(UPSTREAM / "verifier"), str(UPSTREAM / "simulator")]
    import evaluate
    library = evaluate.built_library(WORK)
    shutil.copyfile(library, WORK / "libprotocol.so")
    return 0


def main(operation):
    try:
        if operation not in {"proof", "audit", "extract", "compile"}:
            return 125
        return {"proof": proof, "audit": audit, "extract": extract,
                "compile": compile_native}[operation]()
    except (FileNotFoundError, PermissionError) as error:
        print(f"dependency/adapter setup failure: {error}", file=sys.stderr)
        return 125
    except (ValueError, UnicodeError) as error:
        print(str(error), file=sys.stderr)
        return 1
    finally:
        # Only explicit outputs survive a completed stage. They never overlay
        # the independent immutable auditor or dependency image.
        for name in ("project", "cache"):
            shutil.rmtree(WORK / name, ignore_errors=True)
        log = WORK / "stage.log"
        if log.exists() and log.stat().st_size > 65536:
            with log.open("rb") as stream:
                stream.seek(-65536, 2)
                tail = stream.read()
            log.write_bytes(tail)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) == 2 else ""))
