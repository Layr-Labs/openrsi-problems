"""Build immutable libraries and auditor offline, without candidate source."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

SOURCES = Path("/opt/consensus-dependencies/sources")
UPSTREAM = Path("/opt/consensus-upstream")
TEMPLATE = Path("/opt/consensus-template")


def local_manifest(path, identities):
    value = json.loads(path.read_text())
    for package in value.get("packages", []):
        name = package["name"]
        if name not in identities:
            raise ValueError(f"undeclared dependency: {name}")
        config = "lakefile.lean" if (SOURCES / name / "lakefile.lean").is_file() else "lakefile.toml"
        package.clear()
        package.update(type="path", name=name, dir=str(SOURCES / name),
                       configFile=config, manifestFile="lake-manifest.json",
                       inherited=False, scope="", copy=False)
    path.write_text(json.dumps(value, indent=2) + "\n")


def local_config(folder, identities):
    lean = folder / "lakefile.lean"
    toml = folder / "lakefile.toml"
    if lean.exists():
        text = lean.read_text()
        pattern = r'^require "(?:leanprover-community|leanprover)" / "([^"]+)" @ git "[^"]+"'
        def replace(match):
            name = match.group(1)
            if name not in identities:
                raise ValueError(f"undeclared dependency {name}")
            return f'require {name} from "{SOURCES / name}"'
        lean.write_text(re.sub(pattern, replace, text, flags=re.M))
    elif toml.exists():
        text = toml.read_text()
        def replace(match):
            block = match.group()
            name = re.search(r'^name = "([^"]+)"', block, flags=re.M).group(1)
            if name not in identities:
                raise ValueError(f"undeclared dependency {name}")
            return f'[[require]]\nname = "{name}"\npath = "{SOURCES / name}"\n\n'
        toml.write_text(re.sub(r"\[\[require\]\]\n.*?(?=\n\[|\Z)",
                              replace, text, flags=re.S))
    else:
        raise ValueError(f"missing Lake configuration: {folder}")


def setup():
    lock = json.loads((UPSTREAM / "lake-manifest.json").read_text())
    names = {package["name"] for package in lock["packages"]}
    for name in names:
        folder = SOURCES / name
        local_config(folder, names)
        manifest = folder / "lake-manifest.json"
        if manifest.exists():
            local_manifest(manifest, names)
    TEMPLATE.mkdir()
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                 "Consensus.lean", "ConsensusTests.lean"):
        shutil.copyfile(UPSTREAM / name, TEMPLATE / name)
    shutil.copytree(UPSTREAM / "Consensus", TEMPLATE / "Consensus")
    shutil.copytree(UPSTREAM / "simulator/adapter", TEMPLATE / "simulator/adapter")
    original = (TEMPLATE / "lakefile.lean").read_text()
    expected = ('require mathlib from git\n'
                '  "https://github.com/leanprover-community/mathlib4" @ '
                '"56a005855ea17e0b0958f73ec801ae140b0a1679"')
    if original.count(expected) != 1:
        raise ValueError("pinned root Lake dependency changed")
    (TEMPLATE / "lakefile.lean").write_text(
        original.replace(expected, f'require mathlib from "{SOURCES / "mathlib"}"'))
    local_manifest(TEMPLATE / "lake-manifest.json", names)


def batch(index):
    # Keep successful compilation in bounded Docker layers. A later failed
    # build can reuse completed batches instead of discarding an hour of work.
    # Lake resolves prerequisites; all Mathlib modules remain available.
    modules = sorted(p.relative_to(SOURCES / "mathlib").with_suffix("").as_posix().replace("/", ".")
                     for p in (SOURCES / "mathlib/Mathlib").rglob("*.lean"))
    if len(modules) != 8624 or not 0 <= index < 68:
        raise ValueError("pinned Mathlib module inventory or batch index changed")
    selected = modules[index * 128:(index + 1) * 128]
    print(f"Mathlib batch {index + 1}/68: {len(selected)} roots", flush=True)
    subprocess.run(["lake", "build", *("+" + name for name in selected)],
                   cwd=TEMPLATE, check=True)


def finish():
    # Check the complete library and original C facet after all cached batches.
    subprocess.run(["lake", "build", "Mathlib", "+Mathlib:c"], cwd=TEMPLATE, check=True)
    subprocess.run(["lake", "build", "Consensus", "ConsensusTests", "Consensus.Verifier.Audit"],
                   cwd=TEMPLATE, check=True)
    shutil.copyfile(UPSTREAM / "verifier/Challenge.lean.in", TEMPLATE / "Challenge.lean")
    # Record the actual Lake search path while it still refers only to trusted
    # build products. Audit puts this before narrowly selected candidate imports.
    env = subprocess.check_output(
        ["lake", "env", "python", "-c", "import os;print(os.environ.get('LEAN_PATH',''))"],
        cwd=TEMPLATE, text=True).strip()
    paths = [str((TEMPLATE / p).resolve()) if not Path(p).is_absolute() else p
             for p in env.split(":") if p]
    if str(TEMPLATE / ".lake/build/lib/lean") not in paths:
        raise ValueError("prepared Lake path omits trusted framework")
    (TEMPLATE / "audit-path.json").write_text(json.dumps(paths) + "\n")


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] in ("setup", "finish"):
        {"setup": setup, "finish": finish}[sys.argv[1]]()
    elif len(sys.argv) == 3 and sys.argv[1] == "batch":
        batch(int(sys.argv[2]))
    else:
        raise SystemExit("usage: prepare_libraries.py setup | batch INDEX | finish")
