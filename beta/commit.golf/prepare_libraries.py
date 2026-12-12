"""Prepare the immutable Lean project and independently compiled export verifier."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

SOURCES = Path("/opt/commit-golf-dependencies/sources")
UPSTREAM = Path("/opt/commit-golf-upstream")
TEMPLATE = Path("/opt/commit-golf-template")
WRAPPER = Path("/opt/dependency-recipe/lean_wrapper")


def localize(folder, dirs):
    manifest = folder / "lake-manifest.json"
    if manifest.exists():
        value = json.loads(manifest.read_text())
        for package in value["packages"]:
            directory = dirs[package["name"].strip("«»")]
            for key in ("url", "rev", "inputRev", "subDir"):
                package.pop(key, None)
            package.update(type="path", dir=str(directory))
        manifest.write_text(json.dumps(value, indent=2) + "\n")

    lean = folder / "lakefile.lean"
    if lean.is_file():
        def from_path(match):
            name = match["name"].strip('"«»')
            directory = dirs[name]
            return f'require «{name}» from "{directory}"'
        source = lean.read_text()
        pattern = (r'^require (?:"[^"\n]+"\s*/\s*)?(?P<name>[^\s]+)'
                   r'(?:\s+from git\s+"[^"\n]+"\s+@|\s+@ git)\s+"[^"\n]+"')
        localized, count = re.subn(pattern, from_path, source, flags=re.M)
        if count != len(re.findall(r"^require\s+", source, flags=re.M)):
            raise ValueError(f"Unrecognized Lake dependency in {lean}")
        lean.write_text(localized)
    else:
        toml = folder / "lakefile.toml"
        def from_path(match):
            name = tomllib.loads(match[0])["require"][0]["name"]
            directory = dirs[name.strip("«»")]
            # Path requirements replace the Git and registry source selectors.
            return f'[[require]]\nname = "{name}"\npath = "{directory}"\n\n'
        source = toml.read_text()
        localized, count = re.subn(r"^\[\[require\]\].*?(?=^\[|\Z)", from_path,
                                   source, flags=re.M | re.S)
        if count != len(tomllib.loads(source).get("require", [])):
            raise ValueError(f"Unrecognized Lake dependency in {toml}")
        toml.write_text(localized)


def bake():
    toolchain = WRAPPER / "lean-toolchain"
    if not toolchain.is_file() or toolchain.read_bytes() != (UPSTREAM / "lean-toolchain").read_bytes():
        raise ValueError("Wrapper lean-toolchain must match upstream/lean-toolchain")

    dirs = {folder.name: folder for folder in SOURCES.iterdir()}
    for folder in dirs.values():
        localize(folder, dirs)

    TEMPLATE.mkdir()
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "CommitGolf.lean", "CommitGolfTests.lean"):
        shutil.copyfile(UPSTREAM / name, TEMPLATE / name)
    shutil.copytree(UPSTREAM / "CommitGolf", TEMPLATE / "CommitGolf")
    (TEMPLATE / "verifier").mkdir()
    shutil.copyfile(UPSTREAM / "verifier/Challenge.lean.in", TEMPLATE / "verifier/Challenge.lean.in")
    localize(TEMPLATE, dirs)

    subprocess.run(["lake", "--no-build", "build", "Mathlib"], cwd=TEMPLATE, check=True)
    subprocess.run(["lake", "--no-cache", "build", "ToMathlib", "VCVio", "CompPoly", "ArkLib",
                    "RiscvZkvm.Rv64", "RiscvZkvm.Rv64.Logic", "RiscvZkvm.Interpreter",
                    "CommitGolf", "CommitGolfTests"], cwd=TEMPLATE, check=True)
    subprocess.run(["lake", "build", "lean4export"], cwd=dirs["lean4export"], check=True)
    subprocess.run(["lake", "build", "Comparator"], cwd=dirs["comparator"], check=True)
    wrapper_env = {**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS") or "1"}
    subprocess.run(["lake", "build", "commit-golf-verify"], cwd=WRAPPER, env=wrapper_env, check=True)
    for directory, name in ((dirs["lean4export"], "lean4export"), (WRAPPER, "commit-golf-verify")):
        shutil.copy2(directory / ".lake/build/bin" / name, Path("/usr/local/bin") / name)

    raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=TEMPLATE, text=True).strip()
    paths = [(TEMPLATE / p).resolve() for p in raw.split(os.pathsep) if p]
    if TEMPLATE / ".lake/build/lib/lean" not in paths:
        raise ValueError("Trusted Lake search path omits the precompiled contract")
    for folder in [*paths, TEMPLATE / ".lake/build/ir"]:
        for pattern in ("CommitGolf/Artifact.*", "CommitGolf/Challenge.*", "Solution*", "CommitGolfCandidate*"):
            if next(folder.glob(pattern), None) is not None:
                raise ValueError(f"Stale module {pattern} in trusted Lake path {folder}")
    (TEMPLATE / "lean-path.json").write_text(json.dumps(list(map(str, paths))) + "\n")

    targets = subprocess.check_output(["commit-golf-verify", "targets"], text=True).splitlines()
    config = json.loads((UPSTREAM / "verifier/comparator.json").read_text())
    if (len(targets) != 36 or len(set(targets)) != 36 or config.get("enable_nanoda") is not False
            or config.get("external_kernels") or targets[4:6] != config["theorem_names"]
            or targets[6:9] != config["permitted_axioms"] or targets[-1:] != config["definition_names"]):
        raise ValueError("Wrapper target set differs from pinned comparator configuration")


if __name__ == "__main__":
    bake()
