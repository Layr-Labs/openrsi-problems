"""Compile the candidate in its own container and stream a CGP1 submission."""
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys

import contract
from envelope import write_prefix

WORK = Path("/work")
CANDIDATE = Path("/candidate")
SOURCES = Path("/opt/commit-golf-dependencies/sources")
PROJECT_FILES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "CommitGolf.lean")


def probe():
    import check_submission
    from artifact import parse_artifact

    template = contract.TEMPLATE
    for name in (*PROJECT_FILES, ".lake/build/lib/lean/CommitGolf.olean", "verifier/Challenge.lean.in"):
        if not (template / name).is_file():
            raise RuntimeError(f"missing prepared dependency: {name}")
    if not SOURCES.is_dir():
        raise RuntimeError("missing prepared Lake packages")
    for tool in ("lean", "lake", "lean4export", "commit-golf-verify"):
        if not shutil.which(tool):
            raise RuntimeError(f"missing prepared executable: {tool}")
    env = {**contract.lean_env(), "LEAN_PATH": os.pathsep.join(contract.trusted_paths())}
    subprocess.run(["lean", "--version"], env=env, check=True)
    subprocess.run(["lake", "--version"], env=env, check=True)
    subprocess.run(["lean", "--stdin"], input=b"import CommitGolf\n", env=env, cwd=template, check=True)
    contract.settings()["artifact"]["max_bytes"]
    return contract.targets()


def remove_read_only(function, filename, error):
    exc = error[1] if isinstance(error, tuple) else error
    if not isinstance(exc, PermissionError) or function not in (os.unlink, os.rmdir):
        raise exc
    Path(filename).parent.chmod(0o755)
    function(filename)


def build(targets):
    from artifact import parse_artifact
    from check_submission import check

    policy = check(CANDIDATE)
    if not policy["ok"]:
        raise ValueError("candidate source policy rejected the submission")
    claim = (CANDIDATE / "claim.json").read_bytes()
    programs = (CANDIDATE / "programs.json").read_bytes()
    artifact = parse_artifact(programs)
    if artifact.digest != policy["artifactDigest"]:
        raise ValueError("artifact digest differs from the validated source")

    project = WORK / "project"
    project.mkdir()
    try:
        for name in PROJECT_FILES:
            shutil.copy2(contract.TEMPLATE / name, project / name)
        shutil.copytree(contract.TEMPLATE / "CommitGolf", project / "CommitGolf")
        shutil.copytree(contract.TEMPLATE / ".lake/build", project / ".lake/build")
        contract.generate_modules(project, artifact, policy["claim"])
        with (project / "lakefile.lean").open("a", encoding="utf-8") as lakefile:
            lakefile.write("\nlean_lib Solution\n")
        candidates = CANDIDATE / "CommitGolfCandidate"
        if candidates.is_dir():
            copied = project / candidates.name
            shutil.copytree(candidates, copied)
            for root, _, files in os.walk(copied):
                folder = Path(root)
                folder.chmod(0o755)
                for name in files:
                    (folder / name).chmod(0o644)
        solution = project / "Solution.lean"
        shutil.copy2(CANDIDATE / solution.name, solution)
        solution.chmod(0o644)
        env = contract.lean_env()
        subprocess.run(["lake", "build", "Solution"], cwd=project, env=env, check=True)
        max_bytes = contract.settings()["artifact"]["max_bytes"]
        with (WORK / "submission").open("xb") as out:
            export_offset = write_prefix(out, claim, programs)
            subprocess.run(["lake", "env", "lean4export", "Solution", "--", *targets],
                           cwd=project, env=env, stdout=out, check=True,
                           preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (max_bytes, max_bytes)))
            if not export_offset < os.fstat(out.fileno()).st_size <= max_bytes:
                raise ValueError("missing or oversized solution export")
    finally:
        if sys.version_info >= (3, 12):
            shutil.rmtree(project, onexc=remove_read_only)
        else:
            shutil.rmtree(project, onerror=remove_read_only)


def main() -> int:
    try:
        targets = probe()
    except Exception as error:
        print(f"build setup failed: {error}", file=sys.stderr)
        return 125
    try:
        build(targets)
    except Exception as error:
        print(f"candidate build failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
