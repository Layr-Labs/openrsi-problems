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
    status = run(["lake", "build", "Solution", "ConsensusSim.Adapter"], root, 1800)
    if status:
        return status
    if inventory(root) != before:
        return 1
    imports = WORK / "imports"
    modules = [p.relative_to(root / "submission").with_suffix("")
               for p in (root / "submission").rglob("*.lean")]
    modules += [p.relative_to(root / "simulator/adapter").with_suffix("")
                for p in (root / "simulator/adapter").rglob("*.lean")]
    built = root / ".lake/build/lib/lean"
    for required in ("Solution.olean", "ConsensusSim/Adapter.olean"):
        if not (built / required).is_file():
            raise FileNotFoundError(f"missing proof root output {required}")
    for module in modules:
        # Lake builds the roots and their imports, not unused source files.
        # Preserve that closure without requiring unrelated helpers to compile.
        if not (built / Path(str(module) + ".olean")).exists():
            continue
        for suffix in (".olean", ".olean.private", ".olean.server", ".ilean", ".ir"):
            relative = Path(str(module) + suffix)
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
    # A separate stage sees immutable framework/auditor artifacts first.
    # Candidate imports never replace this tree. Imported .olean assurance
    # remains a documented upstream limitation, not an independent replay claim.
    paths = json.loads((TEMPLATE / "audit-path.json").read_text())
    os.environ["LEAN_PATH"] = ":".join([*paths, "/input/imports"])
    return run(["lean", "--trust=0", "-M", "8192", str(TEMPLATE / "Challenge.lean")],
               WORK, 600)


def extract():
    root = project()
    before = inventory(root)
    output = WORK / "extracted"
    status = run(
        ["python", str(UPSTREAM / "simulator/extraction/extract_c.py"),
         "--workspace", str(root), "--root", "ConsensusSim.Adapter",
         "--out", str(output), "--lean-prefix", "/opt/lean", "--timeout", "1200"],
        root, 1250)
    if status:
        return status
    if inventory(root) != before:
        return 1
    # This metadata is explanatory. The scorer independently derives and
    # supplies the source binding; no stage receipt grants verification.
    sys.path[:0] = [str(UPSTREAM / "scripts"), str(UPSTREAM / "simulator")]
    from common import contract_digest, digest_paths
    import protocol_package
    provenance = {"schema_version": 1, "protocol": "ConsensusCandidate.protocol",
                  "submission_sha256": digest_paths(root / "submission"),
                  "contract_sha256": contract_digest(UPSTREAM)}
    (output / "PROVENANCE.json").write_bytes(protocol_package.canonical_json(provenance))
    (output / "extract.log").unlink(missing_ok=True)
    protocol_package.validate(output, provenance)
    return 0


def compile_native():
    cache = WORK / "cache"
    status = run([str(UPSTREAM / "simulator/src/build/sim"), "build",
                  "--protocol_c", "/input/package", "--lean_prefix", "/opt/lean",
                  "--cache", str(cache), "--jobs", "4"], WORK, 1200)
    if status:
        return status
    libraries = list((cache / "lib").glob("*/libprotocol.so"))
    if len(libraries) != 1 or libraries[0].is_symlink():
        raise ValueError("compiler did not produce one regular protocol library")
    shutil.copyfile(libraries[0], WORK / "libprotocol.so")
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
