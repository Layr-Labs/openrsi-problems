#!/usr/bin/env python3
"""Prepare the complete ECDSA publisher build context from committed sources."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
EVALUATOR_REVISION = "62ae3d00d1e01d7bc640b5163cfea8dabffd8392"
DUNGENESS_REVISION = "dbe7ee52974d25ddb109b5759491086d22bcf8f9"


def clean_checkout(path, expected_revision=None):
    root = path.resolve()
    top = Path(subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "--show-toplevel"], text=True).strip()).resolve()
    if top != root:
        raise ValueError("Supply the source repository root.")
    commit = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if expected_revision is not None and commit != expected_revision:
        raise ValueError(f"Source must be at revision {expected_revision}: {root}")
    if subprocess.check_output(
            ["git", "-C", str(root), "status", "--porcelain", "--untracked-files=all"]):
        raise ValueError(f"Source must be a clean, committed checkout: {root}")
    return root, commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--problems", type=Path, default=ROOT,
                        help="Clean openrsi-problems source checkout (default: this repository).")
    parser.add_argument("--evaluator", type=Path, required=True)
    parser.add_argument("--dungeness", type=Path, required=True,
                        help=f"Clean Dungeness checkout at {DUNGENESS_REVISION}.")
    args = parser.parse_args()
    source, source_revision = clean_checkout(args.problems)
    evaluator, evaluator_revision = clean_checkout(args.evaluator, EVALUATOR_REVISION)
    dungeness, dungeness_revision = clean_checkout(
        args.dungeness, DUNGENESS_REVISION)
    # Reuse the runtime's declarative selection, patches and scaffold helpers.
    # Keep no parallel evaluator file allowlist here.
    sys.path.insert(0, str(dungeness / "src"))
    from dungeness.compiler import copy_selected, apply_evaluator_patches
    from dungeness.scaffolds import (
        resolve_scaffold, apply_scaffold_trusted_files, materialize_scaffold_candidate,
    )
    import yaml

    adapter = source / "problems/ecdsa.fail"
    problem = adapter / "content/problem"
    verifier = problem / "verifiers/benchmark-sh"
    lock = yaml.safe_load((verifier / "evaluator.lock.yaml").read_text())
    scaffold = resolve_scaffold(problem, "scaffolds/ecdsa-point-add-sdk-v1/scaffold.yaml")
    args.output.mkdir(parents=True, exist_ok=False)
    target = args.output / "evaluator"
    target.mkdir()
    copy_selected(evaluator, target, lock["include_paths"])
    apply_evaluator_patches(target, verifier, lock, evaluator_revision)
    apply_scaffold_trusted_files(scaffold, target)
    (target / "src/point_add").mkdir()
    (target / "src/point_add/mod.rs").write_text("pub fn build() -> Vec<crate::circuit::Op> { Vec::new() }\n")

    content = args.output / "content"
    shutil.copytree(problem, content / "problem")
    workspace = content / "workspace"
    copy_selected(evaluator, workspace, scaffold["workspace_paths"])
    apply_scaffold_trusted_files(scaffold, workspace)
    materialize_scaffold_candidate(scaffold, workspace)
    research = args.output / "research"
    research.mkdir()
    for name in ("serve.py", "grade.py"):
        shutil.copyfile(verifier / name, research / name)
    for name in ("build.sh", "score.py", "Dockerfile", "Trusted.Dockerfile", "definition.json"):
        shutil.copyfile(adapter / name, args.output / name)
    (args.output / "source.json").write_text(json.dumps({
        "problems_commit": source_revision,
        "dungeness_commit": dungeness_revision,
        "evaluator_commit": evaluator_revision,
    }, sort_keys=True) + "\n")
    print(args.output)


if __name__ == "__main__":
    main()
