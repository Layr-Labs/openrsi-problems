"""Trusted CommitGolf sources, search paths and compilation inputs used by both stages."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CONFIG = ROOT / "environment.json"
VERIFIER = ROOT / "verifier"
TEMPLATE = Path("/opt/commit-golf-template")
EXCLUDED_CONTRACT_MODULES = frozenset({"Artifact", "Challenge"})
if str(VERIFIER) not in sys.path:
    sys.path.insert(0, str(VERIFIER))


def settings():
    return json.loads(CONFIG.read_text(encoding="utf-8"))


def lean_env():
    return {**os.environ, "HOME": "/tmp", "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "2")}


def trusted_paths():
    paths = json.loads((TEMPLATE / "lean-path.json").read_text(encoding="utf-8"))
    if not isinstance(paths, list) or str(TEMPLATE / ".lake/build/lib/lean") not in paths:
        raise RuntimeError("prepared Lean path omits the contract")
    if not all(isinstance(path, str) and Path(path).is_absolute() for path in paths):
        raise RuntimeError("prepared Lean paths must be absolute")
    return paths


def prepared_contract_files() -> list[tuple[Path, Path]]:
    prepared = TEMPLATE / ".lake/build/lib/lean"
    entries = [(Path(path.name), path) for path in sorted(prepared.glob("CommitGolf.*"))]
    entries.extend(
        (Path("CommitGolf") / path.name, path)
        for path in sorted((prepared / "CommitGolf").iterdir())
        if path.name.split(".", 1)[0] not in EXCLUDED_CONTRACT_MODULES
    )
    return entries


def link_contract_lib(lib_dir: Path) -> list[str]:
    (lib_dir / "CommitGolf").mkdir(parents=True, exist_ok=True)
    # Lean resolves an entire module namespace at its first search-path root.
    for rel, path in prepared_contract_files():
        link = lib_dir / rel
        if not link.is_symlink() or link.resolve() != path.resolve():
            link.unlink(missing_ok=True)
            link.symlink_to(path)
    return [str(lib_dir), *trusted_paths()]


def lean_command(src_dir: Path, source: Path, output: Path) -> list[str]:
    output.parent.mkdir(parents=True, exist_ok=True)
    return ["lean", "-R", str(src_dir), "-D", "autoImplicit=false", "-o", str(output), str(source)]


def targets():
    result = subprocess.check_output(["commit-golf-verify", "targets"], env=lean_env(), text=True)
    names = result.splitlines()
    if not names or any(not name or len(name.split()) != 1 for name in names):
        raise RuntimeError("verifier target list is missing or malformed")
    return names


def bound_fsize(max_bytes: int):
    def apply() -> None:
        soft, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
        limit = max_bytes if hard == resource.RLIM_INFINITY else min(max_bytes, hard)
        soft_limit = limit if soft == resource.RLIM_INFINITY else min(limit, soft)
        resource.setrlimit(resource.RLIMIT_FSIZE, (soft_limit, limit))
    return apply


def generate_modules(project, artifact, claim):
    from artifact import write_artifact_module

    write_artifact_module(artifact, project)
    challenge = (TEMPLATE / "verifier/Challenge.lean.in").read_text(encoding="utf-8")
    for key, value in claim.items():
        challenge = challenge.replace("{{" + key + "}}", str(value))
    (project / "CommitGolf/Challenge.lean").write_text(challenge, encoding="utf-8")
