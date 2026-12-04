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
    blobs = {}

    with subprocess.Popen(["git", "-C", str(repository), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as batch:
        def read_blob(path):
            name = f"{commit}:{path}"
            request = name.encode()
            batch.stdin.write(request + b"\n")
            batch.stdin.flush()
            header = batch.stdout.readline()
            fields = re.fullmatch(rb"(?:[0-9a-f]{40}|[0-9a-f]{64}) (blob|tree|commit|tag) ([0-9]+)\n", header)
            if header == request + b" missing\n" or (fields and fields[1] != b"blob"):
                # Preserve git show's diagnostic and exception on invalid paths.
                json.loads(git("show", name))
            if not fields or fields[1] != b"blob":
                raise ValueError("Invalid Git blob response.")
            size = int(fields[2])
            raw = batch.stdout.read(size)
            if len(raw) != size or batch.stdout.read(1) != b"\n":
                raise ValueError("Invalid Git blob response.")
            return raw

        def read(path):
            if path not in blobs:
                raw = blobs[path] = read_blob(path)
                hashes[path] = hashlib.sha256(raw).hexdigest()
            return json.loads(blobs[path])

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
        batch.stdin.close()
        if batch.stdout.read(1) or batch.wait():
            raise ValueError("Invalid Git blob response.")
    return {"schema_version": 1, "repository": REPOSITORY, "commit": commit,
            "files": hashes, "packages": entries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(export(ROOT, args.revision), ensure_ascii=False, indent=2) + "\n")
