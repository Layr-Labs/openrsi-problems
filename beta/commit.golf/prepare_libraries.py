"""Prepare the immutable Lean project and independently compiled export verifier."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

from prepare_dependencies import pruned_packages

HERE = Path(__file__).resolve().parent
SOURCES = Path("/opt/commit-golf-dependencies/sources")
UPSTREAM = Path("/opt/commit-golf-upstream")
TEMPLATE = Path("/opt/commit-golf-template")
WRAPPER = HERE / "lean_wrapper"
BIN_DIR = Path("/usr/local/bin")
PRUNED_RISCV_LIBS = frozenset({"RiscvZkvm.Sail", "RiscvZkvm.Rv64.SailEquiv"})


def prune_riscv_sail(folder):
    toml = folder / "lakefile.toml"
    source = toml.read_text()
    for target in PRUNED_RISCV_LIBS:
        source = re.sub(rf'^\s*"{re.escape(target)}",?\s*\n', "", source, flags=re.M)

    def keep_lib(match):
        name = tomllib.loads(match[0])["lean_lib"][0]["name"]
        return "" if name in PRUNED_RISCV_LIBS else match[0]

    source = re.sub(r"^\[\[lean_lib\]\].*?(?=^\[|\Z)", keep_lib, source, flags=re.M | re.S)
    source = re.sub(r"^#.*lean-sail.*\n?", "", source, flags=re.M | re.I)
    parsed = tomllib.loads(source)
    remaining_libs = {lib["name"] for lib in parsed.get("lean_lib", [])}
    if not PRUNED_RISCV_LIBS.isdisjoint(remaining_libs):
        raise ValueError(f"Failed to prune Sail libraries from {toml}")
    if not PRUNED_RISCV_LIBS.isdisjoint(parsed.get("defaultTargets", [])):
        raise ValueError(f"Failed to prune Sail defaultTargets from {toml}")
    toml.write_text(source)
    for rel in (
        "RiscvZkvm/Sail.lean",
        "RiscvZkvm/Sail",
        "RiscvZkvm/Rv64/SailEquiv.lean",
        "RiscvZkvm/Rv64/SailEquiv",
        "sail-import",
    ):
        target = folder / rel
        if target.is_dir():
            shutil.rmtree(target)
        elif target.exists():
            target.unlink()


def localize(folder, dirs, pruned):
    manifest = folder / "lake-manifest.json"
    if manifest.exists():
        value = json.loads(manifest.read_text())
        kept = []
        for package in value["packages"]:
            if package["name"].strip("«»") in pruned:
                continue
            directory = dirs[package["name"].strip("«»")]
            for key in ("url", "rev", "inputRev", "subDir"):
                package.pop(key, None)
            package.update(type="path", dir=str(directory))
            kept.append(package)
        value["packages"] = kept
        manifest.write_text(json.dumps(value, indent=2) + "\n")

    lean = folder / "lakefile.lean"
    if lean.is_file():
        def from_path(match):
            name = match["name"].strip('"«»')
            if name in pruned:
                return ""
            return f'require «{name}» from "{dirs[name]}"'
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
            if name.strip("«»") in pruned:
                return ""
            return f'[[require]]\nname = "{name}"\npath = "{dirs[name.strip("«»")]}"\n\n'
        source = toml.read_text()
        localized, count = re.subn(r"^\[\[require\]\].*?(?=^\[|\Z)", from_path,
                                   source, flags=re.M | re.S)
        if count != len(tomllib.loads(source).get("require", [])):
            raise ValueError(f"Unrecognized Lake dependency in {toml}")
        toml.write_text(localized)


def wrapper_builtin_targets(wrapper=WRAPPER):
    return re.findall(r"``([A-Za-z0-9_.]+)", (wrapper / "Verify.lean").read_text(encoding="utf-8"))


def verify_targets(targets, config, wrapper=WRAPPER):
    target_set = set(targets)
    expected = {
        *config["theorem_names"],
        *config["permitted_axioms"],
        *config["definition_names"],
        *wrapper_builtin_targets(wrapper),
    }
    if (len(target_set) != len(targets)
            or config.get("enable_nanoda") is not False or config.get("external_kernels")
            or target_set != expected):
        raise ValueError("Wrapper target set differs from pinned comparator configuration")


def bake():
    toolchain = WRAPPER / "lean-toolchain"
    if not toolchain.is_file() or toolchain.read_bytes() != (UPSTREAM / "lean-toolchain").read_bytes():
        raise ValueError("Wrapper lean-toolchain must match upstream/lean-toolchain")

    dirs = {folder.name: folder for folder in SOURCES.iterdir()}
    pruned = pruned_packages()
    prune_riscv_sail(dirs["riscv-zkvm"])
    for folder in dirs.values():
        localize(folder, dirs, pruned)

    TEMPLATE.mkdir()
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "CommitGolf.lean", "CommitGolfTests.lean"):
        shutil.copyfile(UPSTREAM / name, TEMPLATE / name)
    shutil.copytree(UPSTREAM / "CommitGolf", TEMPLATE / "CommitGolf")
    (TEMPLATE / "verifier").mkdir()
    shutil.copyfile(UPSTREAM / "verifier/Challenge.lean.in", TEMPLATE / "verifier/Challenge.lean.in")
    localize(TEMPLATE, dirs, pruned)

    subprocess.run(["lake", "--no-build", "build", "Mathlib"], cwd=TEMPLATE, check=True)
    subprocess.run(["lake", "--no-cache", "build", "ToMathlib", "VCVio", "CompPoly", "ArkLib",
                    "RiscvZkvm.Rv64", "RiscvZkvm.Rv64.Logic", "RiscvZkvm.Interpreter",
                    "CommitGolf", "CommitGolfTests"], cwd=TEMPLATE, check=True)
    subprocess.run(["lake", "build", "lean4export"], cwd=dirs["lean4export"], check=True)
    subprocess.run(["lake", "build", "Comparator"], cwd=dirs["comparator"], check=True)
    wrapper_env = {**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS") or "1"}
    subprocess.run(["lake", "build", "commit-golf-verify"], cwd=WRAPPER, env=wrapper_env, check=True)
    subprocess.run(["lake", "build", "commit-golf-fastcheck"], cwd=WRAPPER, env=wrapper_env, check=True)
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    for directory, name in (
        (dirs["lean4export"], "lean4export"),
        (WRAPPER, "commit-golf-verify"),
        (WRAPPER, "commit-golf-fastcheck"),
    ):
        shutil.copy2(directory / ".lake/build/bin" / name, BIN_DIR / name)

    raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=TEMPLATE, text=True).strip()
    paths = [(TEMPLATE / p).resolve() for p in raw.split(os.pathsep) if p]
    if TEMPLATE / ".lake/build/lib/lean" not in paths:
        raise ValueError("Trusted Lake search path omits the precompiled contract")
    for folder in [*paths, TEMPLATE / ".lake/build/ir"]:
        for pattern in ("CommitGolf/Artifact.*", "CommitGolf/Challenge.*", "Solution*", "CommitGolfCandidate*"):
            if next(folder.glob(pattern), None) is not None:
                raise ValueError(f"Stale module {pattern} in trusted Lake path {folder}")
    (TEMPLATE / "lean-path.json").write_text(json.dumps(list(map(str, paths))) + "\n")

    targets = subprocess.check_output([str(BIN_DIR / "commit-golf-verify"), "targets"], text=True).splitlines()
    verify_targets(targets, json.loads((UPSTREAM / "verifier/comparator.json").read_text()))


if __name__ == "__main__":
    bake()
