#!/usr/bin/env python3
"""Export a frozen historical client snapshot from committed problem sources."""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "problems/ecdsa.fail/content/problem"
REPOSITORY = "https://github.com/Layr-Labs/openrsi-problems"


def export(repository, revision, output):
    repository, output = Path(repository), Path(output)
    if output.exists():
        raise ValueError("Output already exists; historical snapshots are not replaced implicitly.")
    commit = subprocess.check_output([
        "git", "-C", str(repository), "rev-parse", "--verify", "--end-of-options",
        f"{revision}^{{commit}}",
    ], text=True).strip()
    archive = subprocess.check_output([
        "git", "-C", str(repository), "archive", "--format=tar", commit, "--", SOURCE,
    ])
    output.parent.mkdir(parents=True, exist_ok=True)
    hashes = {}
    with tempfile.TemporaryDirectory(dir=output.parent) as temporary:
        stage = Path(temporary) / "snapshot"
        stage.mkdir()
        with tarfile.open(fileobj=io.BytesIO(archive)) as bundle:
            for member in bundle:
                if member.isdir():
                    continue
                name = PurePosixPath(member.name)
                if (not member.isfile() or not name.is_relative_to(SOURCE)
                        or ".." in name.parts or not 0 <= member.size <= 32 * 1024**2):
                    raise ValueError("Unsupported problem source member.")
                relative = PurePosixPath("ecdsa-fail") / name.relative_to(SOURCE)
                raw = bundle.extractfile(member).read()
                if raw.startswith(b"version https://git-lfs.github.com/spec/"):
                    raise ValueError("Materialize problem content before exporting it.")
                destination = stage / str(relative)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(raw)
                destination.chmod(0o755 if member.mode & 0o111 else 0o644)
                hashes[str(relative)] = hashlib.sha256(raw).hexdigest()
        if not {"ecdsa-fail/releases/v1.json", "ecdsa-fail/runtime-assets.json"} <= hashes.keys():
            raise ValueError("Missing historical ECDSA contract.")
        (stage / "README.md").write_text(
            "# Frozen ECDSA v1 compatibility data\n\n"
            "Generated from openrsi-problems. Do not edit these files here.\n"
            "SOURCE.json records the source revision and file hashes. New problem\n"
            "authoring and releases belong in https://github.com/Layr-Labs/openrsi-problems.\n"
        )
        record = {"schema_version": 1, "repository": REPOSITORY,
                  "commit": commit, "source": SOURCE, "files": hashes}
        (stage / "SOURCE.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
        stage.rename(output)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    record = export(ROOT, args.revision, args.output)
    print(json.dumps({"commit": record["commit"], "files": len(record["files"])}))


if __name__ == "__main__":
    main()
