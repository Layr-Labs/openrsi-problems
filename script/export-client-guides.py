#!/usr/bin/env python3
"""Export help for exact historical package snapshots that predate authoring.json."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/Layr-Labs/openrsi-problems"


def export(repository, revision):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repository), *args])

    commit = git("rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}").decode().strip()
    hashes = {}

    def read(path):
        raw = git("show", f"{commit}:{path}")
        hashes[path] = hashlib.sha256(raw).hexdigest()
        return json.loads(raw)

    bindings = read("catalog/legacy-guides.json")
    if bindings["schema_version"] != 1:
        raise ValueError("Unsupported guide bindings.")
    entries = []
    identities = set()
    for binding in bindings["packages"]:
        if (set(binding) != {"id", "release", "snapshot", "source"}
                or not re.fullmatch(r"[0-9a-f]{64}", binding["snapshot"])
                or binding["snapshot"] in identities
                or not re.fullmatch(r"(?:problems|beta)/[A-Za-z0-9._-]+/content/problem/authoring.json", binding["source"])):
            raise ValueError("Invalid historical guide binding.")
        identities.add(binding["snapshot"])
        entries.append({**{k: binding[k] for k in ("id", "release", "snapshot")},
                        "authoring": read(binding["source"])})
    return {"schema_version": 1, "repository": REPOSITORY, "commit": commit,
            "files": hashes, "packages": entries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(export(ROOT, args.revision), ensure_ascii=False, indent=2) + "\n")
