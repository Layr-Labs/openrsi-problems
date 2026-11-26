"""Materialize baseline copies, then call the repository's authoring CLI."""
import argparse
import hashlib
import json
from pathlib import Path
import stat
import subprocess
import sys
import pinned_source

ROOT = Path(__file__).resolve().parent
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
    pinned_source.prepare(root, upstream)
    resources = root / "content/problem/resources"
    baseline = read_tree(resources / "upstream/submission")
    inventory = json.loads((resources / "SOURCES.json").read_text())["files"]
    pinned = {Path(item["path"]).relative_to("submission"): item["sha256"]
              for item in inventory if item["path"].startswith("submission/")}
    if {name: hashlib.sha256(data).hexdigest() for name, data in baseline.items()} != pinned:
        raise ValueError("Upstream baseline differs from the pinned SOURCES.json inventory.")

    # Inspect every destination before writing anything. Existing edits are never
    # overwritten; interrupted preparation may safely fill missing files.
    pending = []
    for relative, overlay in GENERATED.items():
        target = root / relative
        expected = baseline | (read_tree(root / "fixtures" / overlay) if overlay else {})
        directories = {parent for name in expected for parent in name.parents}
        for parent in (target, *target.parents):
            if parent == root:
                break
            if parent.is_symlink() or (parent.exists() and not parent.is_dir()):
                raise ValueError(f"Refusing non-directory output: {parent}")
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


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path,
                        help="Local Git checkout containing the revision in upstream.lock.json.")
    parser.add_argument("command", choices=[
        "prepare", "validate", "test", "check", "run-draft", "review", "register", "attach-check",
    ])
    parser.add_argument("arguments", nargs=argparse.REMAINDER, help="authoring CLI options")
    args = parser.parse_args(argv)
    if args.command == "prepare" and args.arguments:
        parser.error("prepare takes no additional arguments")
    try:
        prepare(upstream=args.upstream)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Preparation failed: {error}", file=sys.stderr)
        return 2
    if args.command == "prepare":
        return 0
    repo = ROOT.parents[1]
    return subprocess.call(
        [sys.executable, "-B", str(repo / "script/problem.py"),
         args.command, str(ROOT), *args.arguments],
        cwd=repo,
    )


if __name__ == "__main__":
    sys.exit(main())
