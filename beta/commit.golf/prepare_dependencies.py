"""Install the checksum-pinned Linux toolchain, Lake sources and Mathlib cache."""
import gzip
import hashlib
import json
import platform
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
RECIPE = Path("/opt/dependency-recipe")
DOWNLOADS = Path("/opt/openrsi-downloads")
DESTINATION = Path("/opt/commit-golf-dependencies")


def pruned_packages(root=HERE):
    return set(json.loads((root / "upstream.lock.json").read_text())["pruned_packages"])


def relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or any(p in ("", ".", "..") for p in name.split("/")):
        raise ValueError(f"Unsafe dependency path: {name}")
    return path


def install_lean(archive, destination, release):
    with tempfile.TemporaryDirectory(dir="/opt") as temporary:
        root = Path(temporary)
        release_root = root.resolve() / release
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
                    if Path(link).is_absolute():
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
            for target, _ in pending_links:
                if not target.resolve().is_relative_to(release_root):
                    raise ValueError("Lean archive contains an external link")
        top, = root.iterdir()
        if top.name != release:
            raise ValueError("Unexpected Lean release root")
        shutil.move(str(top), destination)


def install_sources(archive, destination):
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
    architecture = {"x86_64": "amd64"}[machine]
    entries = []
    for item in env["dependencies"]["downloads"]:
        if "manifest" in item:
            with gzip.open(RECIPE / item["manifest"], "rt") as stream:
                entries.extend(json.load(stream))
        else:
            entries.append(item)
    pruned = pruned_packages()
    for forbidden in pruned:
        if forbidden in env["dependencies"]["identities"] or any(
                item["path"] == f"sources/{forbidden}.tar.gz" for item in entries):
            raise ValueError(f"Unlicensed pruned dependency must not be locked: {forbidden}")
    for item in entries:
        if architecture not in item.get("architectures", [architecture]):
            continue
        path = DOWNLOADS / relative(item["path"])
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != item["sha256"]:
            raise ValueError(f"Dependency checksum mismatch: {item['path']}")
    zip_releases = [Path(item["path"]).stem for item in entries if item["path"].endswith(".zip")]
    if len(zip_releases) != 1:
        raise ValueError("Expected exactly one pinned Lean release archive")
    release = zip_releases[0]
    DESTINATION.mkdir()
    install_lean(DOWNLOADS / (release + ".zip"), "/opt/lean", release)
    lock = json.loads((RECIPE / "upstream-lake-manifest.json").read_text())
    sources = DESTINATION / "sources"
    sources.mkdir()
    versions = {p["name"].strip("«»"): (p["rev"], p["url"].removesuffix(".git"))
                for p in lock["packages"]
                if p["name"].strip('"«»') not in pruned}
    for name in ("comparator", "lean4export"):
        versions[name] = (env["dependencies"]["identities"][name], f"https://github.com/leanprover/{name}")
    downloads = {item["path"]: item for item in entries}
    for name, (rev, repo) in versions.items():
        archive = f"sources/{name}.tar.gz"
        expected = f"https://codeload.github.com/{repo.removeprefix('https://github.com/')}/tar.gz/{rev}"
        if env["dependencies"]["identities"][name] != rev or downloads[archive]["url"] != expected:
            raise ValueError(f"Dependency pin mismatch: {name}")
        install_sources(DOWNLOADS / archive, sources / name)
    shutil.copyfile(RECIPE / "dependency-lock.json", DESTINATION / "dependency-lock.json")
    mathlib = sources / "mathlib"
    packages = mathlib / ".lake/packages"
    packages.mkdir(parents=True)
    for package in json.loads((mathlib / "lake-manifest.json").read_text())["packages"]:
        name = package["name"]
        if versions[name][0] != package["rev"]:
            raise ValueError(f"Mathlib cache dependency mismatch: {name}")
        (packages / name).symlink_to(sources / name)
    cached = sorted(DOWNLOADS / relative(p) for p in downloads if p.startswith("mathlib-cache/"))
    if not cached or set(cached) != set((DOWNLOADS / "mathlib-cache").glob("*.ltar")):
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
    print(f"Installed {architecture} Lean, {len(versions)} package sources and {len(cached)} cache artifacts.")


if __name__ == "__main__":
    main()
