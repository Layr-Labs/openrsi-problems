"""Immutable payload preparation and publication; signatures stay outside the payload."""
import base64
from contextlib import contextmanager
import gzip
import hashlib
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib

from check_contract import MIB, canonical

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / "tools/problem-publisher"
MAX_PACKAGE = 2 * 1024**3
MAX_IMAGE_EXPORT = 32 * 1024**3
MAX_DOCKER_METADATA = 4 * MIB
MAX_INDEX_DESCRIPTORS = 64
OCI_DOCUMENT_KEYS = {"schemaVersion", "mediaType", "artifactType", "annotations", "subject"}
OCI_DESCRIPTOR_KEYS = {"mediaType", "digest", "size", "urls", "annotations", "data", "platform", "artifactType"}
OCI_PLATFORM_KEYS = {"architecture", "os", "os.version", "os.features", "variant"}
DOCKER_MANIFEST_KEYS = {"Config", "RepoTags", "Layers", "Parent", "LayerSources"}
DOCKER_METADATA_BLOB = re.compile(r"(?:blobs/sha256/[0-9a-f]{64}|[0-9a-f]{64}\.json)")


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


class _HashingWriter:
    def __init__(self, stream):
        self.stream = stream
        self.digest = hashlib.sha256()
        self.size = 0

    def tell(self):
        return self.size

    def write(self, data):
        written = self.stream.write(data)
        self.digest.update(memoryview(data)[:written])
        self.size += written
        return written


def tools_hash():
    paths = [*sorted((ROOT / "script").glob("*.py")),
             *sorted((UPSTREAM / "shared").glob("*.py")), UPSTREAM / "publisher/publish.py"]
    return hashlib.sha256(canonical({p.relative_to(ROOT).as_posix(): file_hash(p) for p in paths})).hexdigest()


def package_api():
    # Use exactly the pinned package validator used by the existing publisher.
    sys.path.insert(0, str(UPSTREAM / "shared"))
    import problem_package
    return problem_package


class DockerExportMember(tarfile.TarInfo):
    @classmethod
    def fromtarfile(cls, archive):
        header = archive.fileobj.read(tarfile.BLOCKSIZE)
        member = cls.frombuf(header, archive.encoding, archive.errors)
        # Extension headers are hidden by tarfile, and one trailing slash marks a directory.
        if (member.type not in (tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.DIRTYPE)
                or (member.isdir() and header[:100].split(b"\0", 1)[0].endswith(b"//"))):
            raise ValueError("Unsupported Docker export member.")
        member.offset = archive.fileobj.tell() - tarfile.BLOCKSIZE
        return member._proc_member(archive)


@contextmanager
def docker_export_metadata(path):
    seen = set()
    metadata = {}
    try:
        with tempfile.SpooledTemporaryFile(max_size=MIB) as cache:
            with gzip.open(path, "rb") as source:
                with tarfile.open(fileobj=source, mode="r|", tarinfo=DockerExportMember) as archive:
                    for member in archive:
                        name = member.name
                        if (name.startswith("/") or name == "." or ".." in name.split("/")
                                or name != posixpath.normpath(name) or member.size < 0):
                            raise ValueError("Unsupported Docker export member.")
                        if name in seen:
                            raise ValueError("Duplicate Docker export member.")
                        seen.add(name)
                        if name in {"oci-layout", "index.json", "manifest.json"} and member.isdir():
                            raise ValueError("Invalid Docker export metadata.")
                        is_blob = DOCKER_METADATA_BLOB.fullmatch(name)
                        if name in {"index.json", "manifest.json"} or is_blob:
                            metadata[name] = None
                            if not member.isdir() and member.size <= MIB:
                                with archive.extractfile(member) as content:
                                    prefix = b""
                                    if is_blob:
                                        prefix = content.read(tarfile.BLOCKSIZE)
                                        # An uncompressed layer's first filename can start with a brace.
                                        if b"\0" in prefix:
                                            continue
                                        if not prefix.lstrip(b" \t\r\n"):
                                            prefix += content.read()
                                        if not prefix.lstrip(b" \t\r\n").startswith(b"{"):
                                            continue
                                    offset = cache.tell()
                                    if offset + member.size > MAX_DOCKER_METADATA:
                                        raise ValueError("Docker export metadata exceeds the total size limit.")
                                    raw = prefix + content.read()
                                if len(raw) != member.size:
                                    raise ValueError("Docker export metadata member size does not match its contents.")
                                metadata[name] = (offset, member.size)
                                cache.write(raw)
                # Tar ends before gzip validates its trailer.
                while source.read(MIB):
                    pass
            if "oci-layout" in seen and "index.json" not in seen:
                raise ValueError("Docker export OCI layout is missing index.json.")
            if "manifest.json" not in seen:
                raise ValueError("Docker export is missing manifest.json.")

            def read(name):
                location = metadata[name]
                if location is None:
                    raise ValueError("Invalid Docker export metadata.")
                offset, size = location
                cache.seek(offset)
                return cache.read(size)

            yield read
    except (tarfile.TarError, OSError, EOFError, zlib.error) as error:
        raise ValueError("Could not read Docker export archive.") from error
    except (KeyError, TypeError, AttributeError) as error:
        raise ValueError("Invalid Docker export metadata.") from error


def exported_image_id(path):
    """Use the saved config digest for both Docker image stores."""
    package = package_api()
    with docker_export_metadata(path) as read:
        manifests = package.strict_json(read("manifest.json"))
        if not isinstance(manifests, list) or len(manifests) != 1:
            raise ValueError("Export exactly one Linux arm64 evaluator image.")
        name = manifests[0]["Config"]
        package.safe_name(name)
        raw = read(name)
        digest = hashlib.sha256(raw).hexdigest()
        if name not in (digest + ".json", "blobs/sha256/" + digest):
            raise ValueError("Docker config name does not match its digest.")
        config = package.strict_json(raw)
        if config.get("os") != "linux" or config.get("architecture") != "arm64":
            raise ValueError("Exported evaluator must be a Linux arm64 image.")
        return "sha256:" + digest


def exported_image_load_ids(path, config_digest):
    """Resolve the single runnable OCI image without trusting Docker's output."""
    strict_json = package_api().strict_json
    with docker_export_metadata(path) as read:
        def object_value(raw):
            value = strict_json(raw)
            if not isinstance(value, dict):
                raise ValueError("Invalid Docker export metadata.")
            return value

        def check_keys(value, allowed, kind):
            if not isinstance(value, dict):
                raise ValueError(f"Invalid Docker export {kind}.")
            # Go folds key case when decoding structs, so accept only the exported spellings.
            if value.keys() - allowed:
                raise ValueError(f"Unknown key in Docker export {kind}.")

        def check_descriptor(descriptor):
            check_keys(descriptor, OCI_DESCRIPTOR_KEYS, "descriptor")
            if descriptor.get("platform") is not None:
                check_keys(descriptor["platform"], OCI_PLATFORM_KEYS, "platform")

        def check_document(value, fields, kind):
            check_keys(value, OCI_DOCUMENT_KEYS | fields, kind)
            if value.get("subject") is not None:
                check_descriptor(value["subject"])

        def manifest_config(manifest):
            check_document(manifest, {"config", "layers"}, "manifest")
            layers = manifest.get("layers")
            if layers is not None:
                if not isinstance(layers, list):
                    raise ValueError("Invalid Docker export layers.")
                for layer in layers:
                    check_descriptor(layer)
            config = manifest.get("config")
            if config is not None:
                check_descriptor(config)
            return config

        def blob(digest):
            if not isinstance(digest, str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
                raise ValueError("Invalid Docker export descriptor digest.")
            raw = read("blobs/sha256/" + digest.removeprefix("sha256:"))
            if "sha256:" + hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError("Docker export descriptor does not match its digest.")
            return object_value(raw)

        def resolve(index, depth=0):
            check_document(index, {"manifests"}, "index")
            manifests = index.get("manifests")
            if depth >= 8 or not isinstance(manifests, list):
                raise ValueError("Invalid Docker export index.")
            if len(manifests) > MAX_INDEX_DESCRIPTORS:
                raise ValueError("Too many descriptors in Docker export index.")
            images, attestations = [], []
            for descriptor in manifests:
                check_descriptor(descriptor)
                unknown = descriptor.get("platform") == {"os": "unknown", "architecture": "unknown"}
                annotations = descriptor.get("annotations")
                annotations = annotations if isinstance(annotations, dict) else {}
                if {"io.containerd.image.name", "org.opencontainers.image.ref.name"}.intersection(annotations):
                    raise ValueError("Docker export must not contain image tags.")
                digest = descriptor.get("digest")
                if (depth == 0 and ("platform" not in descriptor or unknown)
                        and "io.containerd.manifest.subject" in annotations):
                    attestations.append((digest, annotations["io.containerd.manifest.subject"]))
                elif depth > 0 and unknown and "vnd.docker.reference.type" in annotations:
                    attestations.append((digest, annotations.get("vnd.docker.reference.digest")))
                else:
                    images.append(digest)
            if len(images) != 1:
                raise ValueError("Docker export index must describe one runnable image.")
            digest = images[0]
            manifest = blob(digest)
            if "manifests" in manifest:
                ids = {digest, *resolve(manifest, depth + 1)}
            else:
                config = manifest_config(manifest)
                if not isinstance(config, dict) or config.get("digest") != config_digest:
                    raise ValueError("Docker export manifest does not match the expected config digest.")
                ids = {digest, config_digest}
            for attestation, subject in attestations:
                config = manifest_config(blob(attestation))
                if not isinstance(subject, str) or subject not in ids or not isinstance(config, dict):
                    raise ValueError("Invalid Docker export attestation.")
                metadata = blob(config.get("digest"))
                if ((metadata.get("os"), metadata.get("architecture")) != ("unknown", "unknown")
                        or any(key.casefold() in {"os", "architecture", "variant"} and key != key.casefold()
                               for key in metadata)):
                    raise ValueError("Invalid Docker export attestation platform.")
            return ids

        images = strict_json(read("manifest.json"))
        if not isinstance(images, list):
            raise ValueError("Invalid Docker export metadata.")
        for image in images:
            check_keys(image, DOCKER_MANIFEST_KEYS, "legacy manifest")
            if image.get("RepoTags") is not None:
                raise ValueError("Docker export must not contain image tags.")
            sources = image.get("LayerSources")
            if sources is not None:
                if not isinstance(sources, dict):
                    raise ValueError("Invalid Docker export layer sources.")
                for descriptor in sources.values():
                    check_descriptor(descriptor)
        try:
            index = read("index.json")
        except KeyError:
            return {config_digest}
        try:
            return resolve(object_value(index))
        except KeyError as error:
            raise ValueError("Docker export index refers to a missing blob.") from error


def export_image(image, target, timeout=600):
    """Bound disk growth and deadline while Docker exports; never retain partial output."""
    with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
        raw = Path(temporary) / "image.tar"
        with raw.open("wb") as output, tempfile.TemporaryFile() as errors:
            process = subprocess.Popen(["docker", "image", "save", image], stdout=output, stderr=errors)
            deadline = time.monotonic() + timeout
            try:
                while process.poll() is None:
                    size = raw.stat().st_size
                    if size > MAX_IMAGE_EXPORT:
                        raise ValueError(f"Raw Docker image export reached {size / 1024**3:.2f} GiB, "
                                         f"exceeding the {MAX_IMAGE_EXPORT / 1024**3:g} GiB staging limit.")
                    if time.monotonic() >= deadline:
                        raise ValueError(f"Docker image export timed out after {timeout:g} seconds "
                                         f"({size / 1024**3:.2f} GiB exported).")
                    time.sleep(.1)
                if process.returncode:
                    raise ValueError("Docker image export failed.")
            finally:
                if process.poll() is None:
                    process.kill()
                process.wait()
        if raw.stat().st_size > MAX_IMAGE_EXPORT:
            raise ValueError(f"Raw Docker image export reached {raw.stat().st_size / 1024**3:.2f} GiB, "
                             f"exceeding the {MAX_IMAGE_EXPORT / 1024**3:g} GiB staging limit.")
        try:
            with raw.open("rb") as source, target.open("xb") as output:
                with gzip.GzipFile(fileobj=output, mode="wb", filename="", mtime=0, compresslevel=1) as compressed:
                    while chunk := source.read(1024**2):
                        compressed.write(chunk)
                        if output.tell() > MAX_PACKAGE:
                            raise ValueError("Compressed image exceeds the 2 GiB package limit.")
            if target.stat().st_size > MAX_PACKAGE:
                raise ValueError("Compressed image exceeds the 2 GiB package limit.")
            return exported_image_id(target)
        except BaseException:
            target.unlink(missing_ok=True)
            raise


def prepare(author, folder, definition, image, directory):
    evaluator = directory / "evaluator.tar.gz"
    image_id = export_image(image, evaluator)
    package = directory / "package.tar"
    content = author.source_files(folder / "content")
    total = evaluator.stat().st_size + sum(len(raw) for raw, _ in content.values())
    if total + (len(content) + 1) * 1024 + 10240 > MAX_PACKAGE:
        raise ValueError("Published package exceeds 2 GiB.")
    with package.open("wb") as output:
        writer = _HashingWriter(output)
        with tarfile.open(fileobj=writer, mode="w", format=tarfile.USTAR_FORMAT, copybufsize=MIB) as archive:
            for name, path in [("evaluator.tar.gz", evaluator), *[
                    (name, folder / "content" / name) for name in sorted(content)]]:
                entry = tarfile.TarInfo(name)
                entry.mode, entry.size = 0o644, path.stat().st_size
                with path.open("rb") as source:
                    archive.addfile(entry, source)
    manifest = {**definition, "version": 1, "interface": "openrsi-problem-v1",
                "archive": {"sha256": writer.digest.hexdigest(), "bytes": writer.size},
                "evaluator": {**definition["evaluator"], "image": image_id}}
    (directory / "manifest.json").write_bytes(canonical(manifest))
    evaluator.unlink()  # The one immutable copy is now in package.tar.
    return manifest


def extract(directory, destination, author):
    manifest = author.json_read(directory / "manifest.json", 128 * 1024)
    package_api().extract(directory / "package.tar", destination, manifest)
    if exported_image_id(destination / "evaluator.tar.gz") != manifest["evaluator"]["image"]:
        raise ValueError("Package evaluator image differs from its manifest.")
    return manifest


def verified_delivery(directory, folder, author):
    """Reports are reproducible author evidence, not authenticated remote attestations."""
    report = author.json_read(directory / "report.json", 4 * 1024**2)
    if (not isinstance(report, dict) or report.get("version") != 2 or report.get("kind") != "problem-check"
            or report.get("passed") is not True or report.get("compatibility", {}).get("passed") is not True
            or report.get("repeatability", {}).get("passed") is not True):
        raise ValueError("Delivery has no passing preparation-and-test report.")
    checks = report.get("checks")
    if (not isinstance(checks, list) or not checks or any(item.get("passed") is not True for item in checks)
            or not {"reference-harness", "missing-candidate"} <= {item.get("name") for item in checks}):
        raise ValueError("Delivery lacks successful reference-harness and missing-candidate checks.")
    if report.get("tools_sha256") != tools_hash():
        raise ValueError("Authoring tools changed; rerun check.")
    if report.get("environment", {}).get("protected_stages"):
        evidence = report.get("stage_evidence")
        if not isinstance(evidence, list) or not evidence:
            raise ValueError("Protected-stage check lacks execution evidence.")
        for item in evidence:
            name = author.relative(item["path"])
            if name.parts[0] != "logs" or len(name.parts) != 2:
                raise ValueError("Invalid stage evidence path.")
            path = directory / name
            if path.is_symlink() or file_hash(path) != item["sha256"]:
                raise ValueError("Protected-stage evidence changed or is missing.")
    definition, _, files = author.validate(folder)
    if report.get("source_sha256") != author.digest(files):
        raise ValueError("Source changed; rerun check before review or publication.")
    inventory = report.get("files", {})
    if (not isinstance(inventory, dict) or not {"package.tar", "manifest.json", "reference.tar.gz"} <= inventory.keys()
            or inventory.keys() - {"package.tar", "manifest.json", "reference.tar.gz", "dependencies.tar.gz"}):
        raise ValueError("Delivery is missing immutable artifacts.")
    for name, expected in inventory.items():
        author.relative(name)
        path = directory / name
        if path.is_symlink() or not path.is_file() or file_hash(path) != expected:
            raise ValueError(f"Delivery file changed or is missing: {name}")
    manifest = author.json_read(directory / "manifest.json", 128 * 1024)
    if {key: manifest.get(key) for key in definition if key != "evaluator"} != {
            key: value for key, value in definition.items() if key != "evaluator"}:
        raise ValueError("Delivery manifest differs from the checked problem.")
    if {k: v for k, v in manifest["evaluator"].items() if k != "image"} != definition["evaluator"]:
        raise ValueError("Delivery evaluator differs from the source.")
    if (report.get("payload_sha256") != inventory["package.tar"]
            or manifest["archive"]["sha256"] != inventory["package.tar"]):
        raise ValueError("Report does not identify this exact package.")
    return manifest, report


def _checked_catalog(store, manifest, public, author, api):
    path = store / "catalog.json"
    catalog = author.json_read(path, 4 * 1024**2) if path.exists() else {"version": 1, "packages": []}
    if catalog.get("version") != 1 or not isinstance(catalog.get("packages"), list) or len(catalog["packages"]) >= 100:
        raise ValueError("Invalid or full v1 catalog.")
    for item in catalog["packages"]:
        previous = api.verify(item, public)
        if (previous["id"], previous["release"]) == (manifest["id"], manifest["release"]):
            raise ValueError("Release already exists; choose a new release identifier.")
    return catalog


def publish(directory, folder, key_path, store, author):
    """Operator action: sign verified bytes without Docker, builds, or repackaging."""
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
    manifest, report = verified_delivery(directory, folder, author)
    if report.get("verification_gaps") != []:
        raise ValueError("Resolve the recorded verification gaps and rerun check before publishing.")
    info = key_path.lstat()
    if key_path.is_symlink() or info.st_mode & 0o077 or info.st_nlink != 1:
        raise ValueError("Signing key must be a private regular file (chmod 600), without links.")
    key = Ed25519PrivateKey.from_private_bytes(author.read_file(key_path, 32))
    public = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
    raw = canonical(manifest)
    api = package_api()
    import release_history  # Beside problem_package, which package_api() made importable.
    envelope = {"document": base64.b64encode(raw).decode(), "signature": key.sign(api.DOMAIN + raw).hex()}
    api.verify(envelope, public)
    if store.resolve() == directory.resolve() or store.resolve().is_relative_to(folder.resolve()):
        raise ValueError("Keep the publication store separate from delivery and source.")
    store.mkdir(parents=True, exist_ok=True)
    with release_history.locked(store):
        catalog = _checked_catalog(store, manifest, public, author, api)
        release_history.claimed(store, public, catalog["packages"], envelope)
    with tempfile.TemporaryDirectory(dir=store) as temporary:
        stage = Path(temporary)
        shutil.copyfile(directory / "package.tar", stage / "package.tar")
        api.extract(stage / "package.tar", stage / "check", manifest)
        with release_history.locked(store):
            catalog = _checked_catalog(store, manifest, public, author, api)
            published = release_history.claimed(store, public, catalog["packages"], envelope)
            target = store / (manifest["archive"]["sha256"] + ".tar")
            if target.exists():
                if target.is_symlink() or file_hash(target) != manifest["archive"]["sha256"]:
                    raise ValueError("Existing content-addressed archive is corrupt.")
            else:
                os.replace(stage / "package.tar", target)
            catalog["packages"].append(envelope)
            if len(canonical(catalog)) > 4 * 1024**2:
                raise ValueError("Catalog exceeds the v1 size limit.")
            release_history.save(store, published)  # First, so a release the catalog lists is always on record.
            author.write_json(store / "catalog.json", catalog)
    return {"id": manifest["id"], "release": manifest["release"], "package_sha256": manifest["archive"]["sha256"],
            "problem_sha256": hashlib.sha256(raw).hexdigest(), "publisher_public_key": public,
            "qualification_backend": report["runtime"]["backend"]}
