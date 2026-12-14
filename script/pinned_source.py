"""Materialize a committed upstream tree without running its code."""
import argparse
import io
import json
from pathlib import Path
import re
import shlex
import stat
import subprocess
import sys
import tarfile
import tempfile

from problem import ROOT, copy_files, digest, inventory, relative


def local_files(folder):
    files = {}
    for path in sorted(folder.rglob("*")):
        name = path.relative_to(folder)
        if {"__pycache__", ".DS_Store"}.intersection(name.parts):
            continue
        mode = path.lstat().st_mode
        if stat.S_ISREG(mode):
            files[name.as_posix()] = (path.read_bytes(), bool(mode & 0o111))
        elif not stat.S_ISDIR(mode):
            raise ValueError(f"Non-regular upstream file: {path}")
    return files


def committed_files(checkout, pin):
    archive = subprocess.check_output(
        ["git", "-C", str(checkout), "archive", "--format=tar", pin["revision"]])
    files = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as bundle:
        for item in bundle:
            name = item.name.rstrip("/")
            relative(name, forbidden="\0")
            if any(name == excluded.rstrip("/") or
                   (excluded.endswith("/") and name.startswith(excluded))
                   for excluded in pin["excluded"]):
                continue
            if item.isdir():
                continue
            if not item.isfile() or name in files:
                raise ValueError(f"Non-regular or duplicate upstream archive entry: {name}")
            files[name] = (bundle.extractfile(item).read(), bool(item.mode & 0o111))
    return files


def check_directory(root, target):
    for path in (target, *target.parents):
        if path == root:
            break
        if path.is_symlink() or (path.exists() and not path.is_dir()):
            raise ValueError(f"Refusing non-directory output: {path}")


def prepare(root, checkout, target, manifest):
    pin = json.loads((root / "upstream.lock.json").read_text())
    expected = pin.pop("tree_sha256")
    if not re.fullmatch(r"[0-9a-f]{40}", pin["revision"]) or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError("Upstream requires a full Git revision and SHA-256 tree checksum.")
    check_directory(root, target)
    check_directory(root, manifest.parent)
    if target.exists():
        files = local_files(target)
    elif checkout is not None:
        files = committed_files(checkout, pin)
    else:
        raise ValueError(
            f"Upstream source is not prepared. Supply a checkout of {pin['repository']} "
            f"containing commit {pin['revision']}: "
            f"python3 {shlex.quote(str(root / 'develop.py'))} --upstream /path/to/checkout prepare")
    if digest(files) != expected:
        raise ValueError("Upstream tree differs from the pinned checksum; existing files were preserved.")
    raw = (json.dumps({**pin, "files": inventory(files)}, indent=2) + "\n").encode()
    if manifest.is_symlink() or (manifest.exists() and
                                (not manifest.is_file() or manifest.read_bytes() != raw)):
        raise ValueError(f"Preserving unexpected or edited generated inventory: {manifest}")
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent, prefix=".upstream-") as temporary:
            staged = Path(temporary) / target.name
            copy_files(files, staged, exclusive=True)
            staged.rename(target)
    if not manifest.exists():
        manifest.parent.mkdir(parents=True, exist_ok=True)
        with manifest.open("xb") as stream:
            stream.write(raw)


def write_trees(root, trees):
    """Check every destination before filling missing files, preserving local edits."""
    pending = []
    for destination, expected in trees.items():
        target = root / destination
        check_directory(root, target)
        directories = {parent for name in expected for parent in name.parents}
        if target.exists():
            for path in target.rglob("*"):
                name, mode = path.relative_to(target), path.lstat().st_mode
                if stat.S_ISDIR(mode) and name in directories:
                    continue
                if (stat.S_ISREG(mode) and name in expected
                        and path.read_bytes() == expected[name]):
                    continue
                raise ValueError(f"Preserving unexpected or edited generated path: {path}")
        pending.extend((target / name, data) for name, data in expected.items()
                       if not (target / name).exists())
    for path, data in pending:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        path.chmod(0o644)


def main(root, prepare_problem):
    parser = argparse.ArgumentParser(
        description="Materialize baseline copies, then call the repository's authoring CLI.")
    parser.add_argument("--upstream", type=Path,
                        help="Local Git checkout containing the revision in upstream.lock.json.")
    parser.add_argument("command", choices=[
        "prepare", "validate", "test", "check", "run-draft", "review", "register", "attach-check",
    ])
    parser.add_argument("arguments", nargs=argparse.REMAINDER, help="authoring CLI options")
    args = parser.parse_args()
    if args.command == "prepare" and args.arguments:
        parser.error("prepare takes no additional arguments")
    try:
        prepare_problem(root, args.upstream)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Preparation failed: {error}", file=sys.stderr)
        return 2
    if args.command == "prepare":
        return 0
    return subprocess.call(
        [sys.executable, "-B", str(ROOT / "script/problem.py"),
         args.command, str(root), *args.arguments],
        cwd=ROOT,
    )
