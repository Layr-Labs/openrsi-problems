"""Materialize a committed upstream tree without running its code."""
import hashlib
import io
import json
from pathlib import Path
import re
import shlex
import stat
import subprocess
import tarfile
import tempfile


def inventory(files):
    return [{"path": name, "sha256": hashlib.sha256(data).hexdigest(), "executable": executable}
            for name, (data, executable) in sorted(files.items())]


def tree_hash(records):
    return hashlib.sha256(json.dumps(records, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def local_files(folder):
    files = {}
    for path in sorted(folder.rglob("*")):
        relative = path.relative_to(folder)
        if {"__pycache__", ".DS_Store"}.intersection(relative.parts):
            continue  # Same generated metadata exclusions as the authoring CLI.
        mode = path.lstat().st_mode
        if stat.S_ISREG(mode):
            files[relative.as_posix()] = (path.read_bytes(), bool(mode & 0o111))
        elif not stat.S_ISDIR(mode):
            raise ValueError(f"Non-regular upstream file: {path}")
    return files


def committed_files(checkout, pin):
    # Read immutable Git objects, not the worktree; preserve all local edits.
    archive = subprocess.check_output(
        ["git", "-C", str(checkout), "archive", "--format=tar", pin["revision"]])
    files = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as bundle:
        for item in bundle:
            name = item.name.rstrip("/")
            path = Path(name)
            if path.is_absolute() or any(part in {"", ".", ".."} for part in name.split("/")):
                raise ValueError(f"Unsafe upstream archive path: {name}")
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


def prepare(root, checkout=None):
    pin = json.loads((root / "upstream.lock.json").read_text())
    expected = pin.pop("tree_sha256")
    if not re.fullmatch(r"[0-9a-f]{40}", pin["revision"]) or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError("Upstream requires a full Git revision and SHA-256 tree checksum.")
    resources = root / "content/problem/resources"
    target, manifest = resources / "upstream", resources / "SOURCES.json"
    for path in (target, resources, resources.parent, resources.parent.parent):
        if path.is_symlink() or (path.exists() and not path.is_dir()):
            raise ValueError(f"Refusing non-directory output: {path}")
    if target.exists():
        files = local_files(target)
    elif checkout is not None:
        files = committed_files(checkout, pin)
    else:
        raise ValueError(
            f"Upstream source is not prepared. Supply a checkout of {pin['repository']} "
            f"containing commit {pin['revision']}: "
            f"python3 {shlex.quote(str(root / 'develop.py'))} --upstream /path/to/checkout prepare")
    records = inventory(files)
    if tree_hash(records) != expected:
        raise ValueError("Upstream tree differs from the pinned checksum; existing files were preserved.")
    raw = (json.dumps({**pin, "files": records}, indent=2) + "\n").encode()
    if manifest.is_symlink() or (manifest.exists() and
                                (not manifest.is_file() or manifest.read_bytes() != raw)):
        raise ValueError(f"Preserving unexpected or edited generated inventory: {manifest}")
    if not target.exists():
        resources.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=resources, prefix=".upstream-") as temporary:
            staged = Path(temporary) / "upstream"
            staged.mkdir()
            for name, (data, executable) in files.items():
                path = staged / name
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as stream:
                    stream.write(data)
                path.chmod(0o755 if executable else 0o644)
            staged.rename(target)
    if not manifest.exists():
        with manifest.open("xb") as stream:
            stream.write(raw)
