"""Install pinned dependency bytes inside the dependency build container only.

This stages Lean and Lake package sources. The separate prepare_libraries.py
step compiles the immutable libraries and auditor; neither step runs candidate
source or implements a replacement sandbox.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import stat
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


def install_lean(archive, destination):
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
        if top.name != "lean-4.35.0-linux_aarch64":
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
    for item in env["dependencies"]["downloads"]:
        path = DOWNLOADS / relative(item["path"])
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != item["sha256"]:
            raise ValueError(f"Dependency checksum mismatch: {item['path']}")
    DESTINATION.mkdir()
    install_lean(DOWNLOADS / "lean-4.35.0-linux_aarch64.zip", "/opt/lean")
    lock = json.loads((RECIPE / "upstream-lake-manifest.json").read_text())
    sources = DESTINATION / "sources"
    sources.mkdir()
    for package in lock["packages"]:
        install_sources(DOWNLOADS / (package["name"] + ".tar.gz"), sources / package["name"])
    shutil.copyfile(RECIPE / "upstream-lake-manifest.json", DESTINATION / "lake-manifest.json")
    shutil.copyfile(RECIPE / "dependency-lock.json", DESTINATION / "dependency-lock.json")
    shutil.rmtree(DOWNLOADS)
    print("Pinned Lean toolchain and nine source packages installed; "
          "the next image-build step prepares libraries and the auditor.")


if __name__ == "__main__":
    main()
