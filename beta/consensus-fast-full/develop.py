"""Materialize baseline copies, then call the repository's authoring CLI."""
import hashlib
import json
from pathlib import Path
import stat
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "script"))
import pinned_source

GENERATED = {
    "content/workspace/submission": None,
    "tests/valid": None,
    "tests/invalid-proof": "invalid-proof",
    "tests/invalid-certificate": "invalid-certificate",
    "tests/unexpected-file": "unexpected-file",
}


def read_tree(folder):
    """Read regular files only; no upstream code is executed."""
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"Expected a regular directory: {folder}")
    files = {}
    for path in sorted(folder.rglob("*")):
        mode = path.lstat().st_mode
        if stat.S_ISREG(mode):
            files[path.relative_to(folder)] = path.read_bytes()
        elif not stat.S_ISDIR(mode):
            raise ValueError(f"Non-regular input: {path}")
    return files


def prepare(root=ROOT, upstream=None):
    resources = root / "content/problem/resources"
    pinned_source.prepare(root, upstream, resources / "upstream", resources / "SOURCES.json")
    baseline = read_tree(resources / "upstream/submission")
    inventory = json.loads((resources / "SOURCES.json").read_text())["files"]
    pinned = {Path(item["path"]).relative_to("submission"): item["sha256"]
              for item in inventory if item["path"].startswith("submission/")}
    if {name: hashlib.sha256(data).hexdigest() for name, data in baseline.items()} != pinned:
        raise ValueError("Upstream baseline differs from the pinned SOURCES.json inventory.")

    pinned_source.write_trees(root, {
        relative: baseline | (read_tree(root / "fixtures" / overlay) if overlay else {})
        for relative, overlay in GENERATED.items()
    })


if __name__ == "__main__":
    sys.exit(pinned_source.main(ROOT, prepare))
