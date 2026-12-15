"""Assemble the approved dev source and its matching tools for offline distribution."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PROBLEMS = "6b98ea4d66cffb941391a6d78cc7f918abe42f9b"
SOURCE_SHA = "dfcc2b2d327d836e11274eb984bcef48a426578e945f95e4b40464b56c0230f4"
TOOLS_SHA = "33b931053d93c93d104f3decd2cd5607a701673a4c43c47d80257d840f557a3f"


def checkout(root, name, revision):
    path = root / name
    subprocess.run(["git", "init", "-q", path], check=True)
    subprocess.run(["git", "-C", path, "fetch", "-q", "--depth=1",
                    f"https://github.com/Layr-Labs/{name}.git", revision], check=True)
    subprocess.run(["git", "-C", path, "checkout", "-q", "--detach", revision], check=True)
    return path


def assemble(root):
    tools = checkout(root, "openrsi-problems", PROBLEMS)
    prepare = tools / "script/prepare-ecdsa-package.py"
    pins = runpy.run_path(str(prepare))
    evaluator = checkout(root, "ecdsafail-challenge", pins["EVALUATOR_REVISION"])
    scaffold = checkout(root, "dungeness", pins["DUNGENESS_REVISION"])
    package = root / "ecdsa.fail"
    subprocess.run([sys.executable, "-B", prepare, package, "--evaluator", evaluator,
                    "--dungeness", scaffold], check=True)

    # The package runner uses isolated build and score stages for every evaluation.
    manifest = package / "definition.json"
    definition = json.loads(manifest.read_text())
    definition["release"] = HERE.name
    del definition["evaluator"]["research"]
    manifest.write_text(json.dumps(definition, indent=2) + "\n")
    dockerfile = package / "Dockerfile"
    wrapper = dockerfile.read_text()
    dockerfile.write_text((package / "Trusted.Dockerfile").read_text()
                          + "\n" + wrapper[wrapper.index("COPY build.sh"):])
    shutil.copytree(HERE / "files", package, dirs_exist_ok=True)
    for target in ("tests/reference", "reference/candidate"):
        shutil.copytree(evaluator / "src/point_add", package / target)
    shutil.copytree(package / "content/workspace/src/point_add", package / "tests/invalid")

    sys.path.insert(0, str(tools / "script"))
    import problem
    import problem_delivery

    _, _, files = problem.validate(package)
    if problem.digest(files) != SOURCE_SHA or problem_delivery.tools_hash() != TOOLS_SHA:
        raise SystemExit("Package or tools differ from the approved dev release.")
    payload = {f"ecdsa.fail/{name}": value for name, value in files.items()}
    for pattern in ("script/*.py", "tools/problem-publisher/shared/*.py",
                    "tools/problem-publisher/publisher/publish.py"):
        for path in tools.glob(pattern):
            payload[path.relative_to(tools).as_posix()] = (path.read_bytes(), False)
    return payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        files = assemble(Path(temp))
    # Normalize order, modes, owners and timestamps so independent builds match.
    with tarfile.open(args.output, "x", format=tarfile.USTAR_FORMAT) as archive:
        for name, (data, executable) in sorted(files.items()):
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            entry.mode = 0o755 if executable else 0o644
            archive.addfile(entry, io.BytesIO(data))
    print(hashlib.sha256(args.output.read_bytes()).hexdigest(), args.output.name)


if __name__ == "__main__":
    main()
