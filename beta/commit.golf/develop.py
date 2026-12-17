"""Materialize workspace and baseline test copies, then run the authoring CLI."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "script"))
import pinned_source


def overlay_files(folder):
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"Expected a regular directory: {folder}")
    return {Path(name): data for name, (data, _) in pinned_source.local_files(folder).items()}


UNMODIFIED_VERIFIER_FILES = frozenset({"Challenge.lean.in", "artifact.py", "comparator.json", "scoring.py"})


def prepare(root=ROOT, upstream=None):
    files = pinned_source.prepare(root, upstream, root / "upstream", root / "SOURCES.json")
    pruned = json.loads((root / "upstream.lock.json").read_text())["pruned_packages"]
    baseline = {name.relative_to("submission"): data
                for name, data in files.items() if name.parts[0] == "submission"}
    if not baseline:
        raise ValueError("Upstream archive is missing submission/ baseline files.")
    workspace = {}
    for name, data in files.items():
        if name.parts[0] == "verifier":
            tracked = root / name
            if name.name in UNMODIFIED_VERIFIER_FILES and tracked.is_file() and tracked.read_bytes() != data:
                raise ValueError(f"Tracked verifier helper differs from upstream: {tracked}")
            continue
        if name == Path("CommitGolfTests.lean"):
            continue
        if name == Path("lake-manifest.json"):
            manifest = json.loads(data)
            manifest["packages"] = [pkg for pkg in manifest["packages"] if pkg["name"].strip('"«»') not in pruned]
            data = (json.dumps(manifest, indent=2) + "\n").encode()
        workspace[name] = data
    inputs = {Path(name): baseline[Path(name)] for name in ("claim.json", "programs.json")}
    trees = {"content/workspace": workspace, "tests/baseline": baseline}
    for name, base in (("artifact-mismatch", baseline), ("score-over-limit", baseline),
                       ("disallowed-axiom", inputs), ("unchecked-declaration", inputs)):
        trees[f"tests/{name}"] = base | overlay_files(root / "fixtures" / name)
    pinned_source.write_trees(root, trees, ignore=pinned_source.METADATA)


if __name__ == "__main__":
    sys.exit(pinned_source.main(ROOT, prepare))
