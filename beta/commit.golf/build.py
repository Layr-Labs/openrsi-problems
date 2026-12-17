"""Compile the candidate in its own container and stream a CGP1 submission."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import contract
from envelope import write_prefix

WORK = Path("/work")
CANDIDATE = Path("/candidate")
SOURCES = Path("/opt/commit-golf-dependencies/sources")
PROJECT_FILES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "CommitGolf.lean")


def probe():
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
    return contract.targets()


def build(targets):
    from check_submission import load_submission

    policy, submission = load_submission(CANDIDATE)
    if not policy["ok"] or submission is None:
        raise ValueError("candidate source policy rejected the submission")

    with tempfile.TemporaryDirectory(dir=WORK, prefix="project-") as directory:
        project = Path(directory)
        for name in PROJECT_FILES:
            shutil.copy2(contract.TEMPLATE / name, project / name)
        shutil.copytree(contract.TEMPLATE / "CommitGolf", project / "CommitGolf")
        shutil.copytree(contract.TEMPLATE / ".lake/build", project / ".lake/build")
        contract.generate_modules(project, submission.artifact, submission.claim)
        with (project / "lakefile.lean").open("a", encoding="utf-8") as lakefile:
            lakefile.write("\nlean_lib Solution\n")
        for mod, raw in sorted(submission.candidate_modules.items()):
            folder = project
            parts = mod.split(".")
            for part in parts[:-1]:
                folder = folder / part
                if not folder.exists():
                    folder.mkdir()
                    folder.chmod(0o755)
            dest = folder / f"{parts[-1]}.lean"
            dest.write_bytes(raw)
            dest.chmod(0o644)
        solution = project / "Solution.lean"
        solution.write_bytes(submission.solution_bytes)
        solution.chmod(0o644)
        env = contract.lean_env()
        subprocess.run(["lake", "build", "Solution"], cwd=project, env=env, check=True)
        max_bytes = contract.settings()["artifact"]["max_bytes"]
        with (WORK / "submission").open("xb") as out:
            export_offset = write_prefix(out, submission.raw_claim, submission.raw_programs)
            subprocess.run(["lake", "env", "lean4export", "Solution", "--", *targets],
                           cwd=project, env=env, stdout=out, check=True,
                           preexec_fn=contract.bound_fsize(max_bytes))
            if not export_offset < os.fstat(out.fileno()).st_size <= max_bytes:
                raise ValueError("missing or oversized solution export")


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
