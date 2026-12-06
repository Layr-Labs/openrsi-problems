"""Trusted CommitGolf sources, search paths and compilation inputs used by both stages."""
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CONFIG = ROOT / "environment.json"
TEMPLATE = Path("/opt/commit-golf-template")
UPSTREAM = ROOT / "upstream"
if not UPSTREAM.is_dir():
    UPSTREAM = Path("/opt/commit-golf-upstream")
sys.path.insert(0, str(UPSTREAM / "verifier"))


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


def targets():
    result = subprocess.check_output(["commit-golf-verify", "targets"], env=lean_env(), text=True)
    names = result.splitlines()
    if not names or any(not name or len(name.split()) != 1 for name in names):
        raise RuntimeError("verifier target list is missing or malformed")
    return names


def generate_modules(project, artifact, claim):
    from artifact import write_artifact_module

    write_artifact_module(artifact, project)
    challenge = (TEMPLATE / "verifier/Challenge.lean.in").read_text(encoding="utf-8")
    for key, value in claim.items():
        challenge = challenge.replace("{{" + key + "}}", str(value))
    (project / "CommitGolf/Challenge.lean").write_text(challenge, encoding="utf-8")
