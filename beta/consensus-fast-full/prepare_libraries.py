"""Build immutable libraries and auditor offline, without candidate source."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

DEPENDENCIES = Path("/opt/consensus-dependencies")
SOURCES = DEPENDENCIES / "sources"
UPSTREAM = Path("/opt/consensus-upstream")
TEMPLATE = Path("/opt/consensus-template")
LEAN = Path("/opt/lean")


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


def organizer_modules(folder):
    modules = ["Consensus"] + sorted(
        ".".join(path.relative_to(folder).with_suffix("").parts)
        for path in (folder / "Consensus").rglob("*.lean"))
    return modules + ["ConsensusSim.Parameters", "ConsensusSim.Runtime"]


def trusted_module_owners(lean_prefix, trusted_build, upstream, dependencies_root):
    """Index immutable toolchain, organizer, and reviewed dependency modules."""
    sys.path[:0] = [str(upstream / "verifier"), str(upstream / "simulator")]
    import dependencies
    import protocol_package
    import stage_artifacts

    owners = {}

    def add(library, owner, *, package=False):
        if library.is_symlink() or not library.is_dir():
            raise ValueError(f"missing or linked trusted module directory: {library}")
        for path in sorted(library.rglob("*.olean")):
            relative = path.relative_to(library)
            if package and dependencies.built_on_this_host(owner, "lib/lean/" + relative.as_posix()):
                continue
            if any(p.is_symlink() for p in (path, *path.parents) if p == library or library in p.parents):
                raise ValueError(f"symlink in trusted module inventory: {path}")
            if not path.is_file():
                raise ValueError(f"nonregular trusted module artifact: {path}")
            module = ".".join(relative.with_suffix("").parts)
            if not protocol_package.MODULE.fullmatch(module):
                raise ValueError(f"invalid trusted module name: {module}")
            if module in owners:
                raise ValueError(f"duplicate trusted module ownership: {module}")
            owners[module] = owner

    add(lean_prefix / "lib/lean", stage_artifacts.CORE_OWNER)
    add(trusted_build / "lib/lean", protocol_package.ROOT_PACKAGE)
    reviewed = dependencies.read_reviewed(upstream)["packages"]
    for package, directory in protocol_package.dependency_directories(dependencies_root).items():
        if reviewed[package]["entries"] != 0:
            add(directory / ".lake/build/lib/lean", package, package=True)
    return dict(sorted(owners.items()))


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
    # Adapter.lean imports candidate code; Replay.lean regenerates it from kernel declarations.
    (TEMPLATE / "simulator/adapter/ConsensusSim/Adapter.lean").unlink()
    original = (TEMPLATE / "lakefile.lean").read_text()
    expected = ('require mathlib from git\n'
                '  "https://github.com/leanprover-community/mathlib4" @ '
                '"56a005855ea17e0b0958f73ec801ae140b0a1679"')
    if original.count(expected) != 1:
        raise ValueError("pinned root Lake dependency changed")
    (TEMPLATE / "lakefile.lean").write_text(
        original.replace(expected, f'require mathlib from "{SOURCES / "mathlib"}"'))
    local_manifest(TEMPLATE / "lake-manifest.json", names)


def finish():
    # Lake validates the restored cache; never silently replace a cache miss
    # with a full-library rebuild.
    cached = SOURCES / "mathlib/.lake/build/lib/lean"
    if not (cached / "Mathlib.olean").is_file():
        raise ValueError("Pinned Mathlib cache is missing its root module")
    subprocess.run(["lake", "--no-build", "build", "Mathlib", "+Mathlib:c"], cwd=TEMPLATE, check=True)
    modules = organizer_modules(TEMPLATE)
    subprocess.run(["lake", "build", *("+" + module + ":c" for module in modules)],
                   cwd=TEMPLATE, check=True)
    sys.path[:0] = [str(UPSTREAM / "verifier"), str(UPSTREAM / "simulator")]
    import protocol_package

    pins = protocol_package.organizer_pins(UPSTREAM)
    for module in modules:
        emitted = TEMPLATE / ".lake/build/ir" / (module.replace(".", "/") + ".c")
        if emitted.is_symlink() or not emitted.is_file():
            raise ValueError(f"missing organizer C for {module}")
        if protocol_package.sha256_file(emitted) != pins.get(module):
            raise ValueError(f"organizer C mismatch against pinned ORGANIZER_C.json: {module}")

    # Expose a symlink-free trusted origin tree for upstream protocol_package.check_origins.
    upstream_manifest = json.loads((UPSTREAM / "lake-manifest.json").read_text())
    upstream_manifest["packagesDir"] = "sources"
    (DEPENDENCIES / "lake-manifest.json").write_text(json.dumps(upstream_manifest, indent=2) + "\n")
    (DEPENDENCIES / "simulator").mkdir(exist_ok=True)
    shutil.copyfile(UPSTREAM / "simulator/ORGANIZER_C.json",
                    DEPENDENCIES / "simulator/ORGANIZER_C.json")

    owners = trusted_module_owners(LEAN, TEMPLATE / ".lake/build", UPSTREAM, DEPENDENCIES)
    (TEMPLATE / "trusted-owners.json").write_text(json.dumps(owners, indent=2, sort_keys=True) + "\n")
    (TEMPLATE / "trusted-modules.txt").write_text("".join(module + "\n" for module in owners))

    # Record the actual Lake search path while it still refers only to trusted
    # build products. Replay/audit uses this path without any candidate modules.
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
    else:
        raise SystemExit("usage: prepare_libraries.py setup | finish")
