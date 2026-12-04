#!/usr/bin/env python3
"""Create signed, static problem releases. Private signing keys never enter packages."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared"))
from openrsi_contract import canonical, strict_json, safe_name, read_regular
from problem_package import DOMAIN, verify, extract
from release_history import claimed, locked, save
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives import serialization


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(canonical(value) + b"\n")
    temporary.replace(path)


def exported_image_id(path):
    """Use the saved config digest: OCI index IDs are not guest Docker IDs."""
    with tarfile.open(path, "r:gz") as archive:
        def read(name):
            safe_name(name)
            entry = archive.getmember(name)
            if not entry.isfile() or entry.size > 1024 * 1024:
                raise ValueError("Invalid Docker export metadata.")
            return archive.extractfile(entry).read()

        manifests = strict_json(read("manifest.json"))
        if not isinstance(manifests, list) or len(manifests) != 1:
            raise ValueError("Export exactly one Linux arm64 evaluator image.")
        name = manifests[0]["Config"]
        raw = read(name)
        digest = hashlib.sha256(raw).hexdigest()
        if name not in (digest + ".json", "blobs/sha256/" + digest):
            raise ValueError("Docker config name does not match its digest.")
        config = strict_json(raw)
        if config.get("os") != "linux" or config.get("architecture") != "arm64":
            raise ValueError("Exported evaluator must be a Linux arm64 image.")
        return "sha256:" + digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    init = sub.add_parser("init")
    init.add_argument("--key", type=Path, required=True)
    init.add_argument("--source", type=Path, required=True)
    init.add_argument("--url", required=True)
    publish = sub.add_parser("release")
    for name in ("key", "definition", "content", "store"):
        publish.add_argument("--" + name, type=Path, required=True)
    publish.add_argument("--image", required=True)
    args = parser.parse_args()
    if args.command == "init":
        key = Ed25519PrivateKey.generate()
        args.key.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(args.key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "wb") as output:
            output.write(key.private_bytes(serialization.Encoding.Raw, serialization.PrivateFormat.Raw,
                                           serialization.NoEncryption()))
        write(args.source, {"url": args.url, "public_key": key.public_key().public_bytes(
            serialization.Encoding.Raw, serialization.PublicFormat.Raw).hex()})
        return
    key = Ed25519PrivateKey.from_private_bytes(read_regular(args.key, 32))
    public = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw).hex()
    definition = strict_json(args.definition.read_bytes())
    image = json.loads(subprocess.check_output(["docker", "image", "inspect", args.image]))[0]
    if image["Os"] != "linux" or image["Architecture"] != "arm64":
        raise ValueError("Evaluator must be a Linux arm64 image.")
    args.store.mkdir(parents=True, exist_ok=True)
    catalog_path = args.store / "catalog.json"
    with locked(args.store):
        catalog = strict_json(catalog_path.read_bytes()) if catalog_path.exists() else {"version": 1, "packages": []}
        existing = [verify(item, public) for item in catalog["packages"]]
        if any((v["id"], v["release"]) == (definition["id"], definition["release"]) for v in existing):
            raise ValueError("Release already exists; publish a new release identifier.")
        if len(existing) >= 100 or (catalog_path.exists() and catalog_path.stat().st_size > 4 * 1024**2 - 128 * 1024):
            raise ValueError("App v1 catalog limit reached; retain archives and retire old catalog entries explicitly.")
        with tempfile.TemporaryDirectory(dir=args.store) as temporary:
            stage = Path(temporary)
            image_path = stage / "evaluator.tar.gz"
            with image_path.open("wb") as output, gzip.GzipFile(fileobj=output, mode="wb", mtime=0, filename="", compresslevel=1) as compressed:
                process = subprocess.Popen(["docker", "image", "save", image["Id"]], stdout=subprocess.PIPE)
                try:
                    shutil.copyfileobj(process.stdout, compressed, 1024**2)
                    if process.wait():
                        raise ValueError("Could not export evaluator image.")
                finally:
                    process.stdout.close()
                    if process.poll() is None:
                        process.kill()
                        process.wait()
            # Docker's containerd store reports an OCI index/manifest in inspect.Id.
            # The guest's classic store addresses the loaded image by config digest.
            loaded_image_id = exported_image_id(image_path)
            archive = stage / "package.tar"
            with tarfile.open(archive, "w", format=tarfile.USTAR_FORMAT) as bundle:
                files = [("evaluator.tar.gz", image_path)]
                for path in sorted(args.content.rglob("*")):
                    if path.is_symlink():
                        raise ValueError("Links are forbidden in publisher content.")
                    if path.is_file():
                        name = path.relative_to(args.content).as_posix()
                        safe_name(name)
                        if not name.startswith(("problem/", "workspace/")):
                            raise ValueError("Content must be under problem/ or workspace/.")
                        files.append((name, path))
                for name, path in files:
                    item = tarfile.TarInfo(name)
                    item.size = path.stat().st_size
                    item.mode = 0o644
                    with path.open("rb") as source:
                        bundle.addfile(item, source)
            with archive.open("rb") as source:
                digest = hashlib.file_digest(source, "sha256").hexdigest()
            manifest = {**definition, "version": 1, "interface": "openrsi-problem-v1",
                        "archive": {"sha256": digest, "bytes": archive.stat().st_size},
                        "evaluator": {**definition["evaluator"], "image": loaded_image_id}}
            raw = canonical(manifest)
            envelope = {"document": base64.b64encode(raw).decode(), "signature": key.sign(DOMAIN + raw).hex()}
            verify(envelope, public)
            extract(archive, stage / "check", manifest)
            published = claimed(args.store, public, catalog["packages"], envelope)
            target = args.store / (digest + ".tar")
            if not target.exists():
                archive.replace(target)
            catalog["packages"].append(envelope)
            save(args.store, published)  # First, so a release the catalog lists is always on record.
            write(catalog_path, catalog)  # Content becomes visible only after the complete archive exists.
            print(json.dumps({"id": manifest["id"], "release": manifest["release"], "package_sha256": digest,
                              "bytes": manifest["archive"]["bytes"], "problem_sha256": hashlib.sha256(raw).hexdigest()}))


if __name__ == "__main__":
    main()
