"""Install pinned dependency bytes inside the dependency build container only.

This stages Lean and Lake package sources. The separate prepare_libraries.py
step compiles the immutable libraries and auditor; neither step runs candidate
source or implements a replacement sandbox.
"""
import hashlib
import gzip
import json
import platform
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import tempfile
import zipfile

RECIPE = Path("/opt/dependency-recipe")
DOWNLOADS = Path("/opt/openrsi-downloads")
DESTINATION = Path("/opt/consensus-dependencies")


def relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or any(p in ("", ".", "..") for p in name.split("/")):
        raise ValueError(f"Unsafe dependency path: {name}")
    return path


def install_lean(archive, destination, release):
    """Preserve executable modes and internal links in the official Lean ZIP."""
    with tempfile.TemporaryDirectory(dir="/opt") as temporary:
        root = Path(temporary)
        with zipfile.ZipFile(archive) as bundle:
            pending_links = []
            for item in bundle.infolist():
                path = relative(item.filename.rstrip("/"))
                target = root / path
                mode = item.external_attr >> 16
                if item.is_dir():
                    target.mkdir(parents=True, exist_ok=True)
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                if stat.S_ISLNK(mode):
                    link = bundle.read(item).decode("utf-8")
                    resolved = (target.parent / link).resolve()
                    if Path(link).is_absolute() or not resolved.is_relative_to(root):
                        raise ValueError("Lean archive contains an external link")
                    pending_links.append((target, link))
                    continue
                if stat.S_IFMT(mode) not in (0, stat.S_IFREG):
                    raise ValueError("Lean archive contains a special file")
                with bundle.open(item) as source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)
                target.chmod(0o755 if mode & 0o111 else 0o644)
            for target, link in pending_links:
                target.symlink_to(link)
        top, = root.iterdir()
        if top.name != release:
            raise ValueError("Unexpected Lean release root")
        shutil.move(str(top), destination)


def install_sources(archive, destination):
    # These are checksum-pinned upstream source archives, never candidate data.
    # Extraction happens only in the offline dependency build container.
    with tempfile.TemporaryDirectory(dir="/opt") as temporary:
        with tarfile.open(archive, "r:gz") as bundle:
            bundle.extractall(temporary, filter="data")
        top, = Path(temporary).iterdir()
        if not top.is_dir():
            raise ValueError("Dependency archive must contain one directory")
        shutil.move(str(top), destination)


def main():
    env = json.loads((RECIPE / "dependency-lock.json").read_text())
    machine = platform.machine()
    architecture = {"aarch64": "arm64", "x86_64": "amd64"}[machine]
    entries = []
    for item in env["dependencies"]["downloads"]:
        if "manifest" in item:
            with gzip.open(RECIPE / item["manifest"], "rt") as stream:
                entries.extend(json.load(stream))
        else:
            entries.append(item)
    for item in entries:
        if architecture not in item.get("architectures", [architecture]):
            continue
        path = DOWNLOADS / relative(item["path"])
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != item["sha256"]:
            raise ValueError(f"Dependency checksum mismatch: {item['path']}")
    DESTINATION.mkdir()
    release = "lean-4.35.0-linux" + ("_aarch64" if architecture == "arm64" else "")
    install_lean(DOWNLOADS / (release + ".zip"), "/opt/lean", release)
    lock = json.loads((RECIPE / "upstream-lake-manifest.json").read_text())
    sources = DESTINATION / "sources"
    sources.mkdir()
    for package in lock["packages"]:
        install_sources(DOWNLOADS / (package["name"] + ".tar.gz"), sources / package["name"])
    shutil.copyfile(RECIPE / "upstream-lake-manifest.json", DESTINATION / "lake-manifest.json")
    shutil.copyfile(RECIPE / "dependency-lock.json", DESTINATION / "dependency-lock.json")
    # Precompiled proof objects and generated C are shared by the two targets.
    # The Lean distribution and subsequent native compilation match the target.
    packages = sources / "mathlib/.lake/packages"
    packages.mkdir(parents=True)
    for package in lock["packages"]:
        if package["name"] != "mathlib":
            (packages / package["name"]).symlink_to(sources / package["name"])
    cached = sorted((DOWNLOADS / "mathlib-cache").glob("*.ltar"))
    if len(cached) != 9031:
        raise ValueError("Pinned Mathlib cache inventory is incomplete")
    subprocess.run(["/opt/lean/bin/leantar", "-x", "-f", "--jobs", "4", "-"],
                   input="\n".join(map(str, cached)) + "\n", text=True,
                   cwd=sources / "mathlib", check=True)
    # Cache traces can be owner-only. Normalize them in the SAME Docker layer
    # that restores the cache, avoiding a copy of the library just for chmod.
    for path in sources.rglob("*"):
        if not path.is_symlink():
            mode = path.stat().st_mode & 0o777
            readable = mode | 0o444 | (0o111 if path.is_dir() else 0)
            if mode != readable:
                path.chmod(readable)
    shutil.rmtree(DOWNLOADS)
    print(f"Pinned {architecture} Lean and 9031 official cache artifacts installed; "
          "only the Consensus framework and auditor remain to build.")


if __name__ == "__main__":
    main()
