"""Publisher signatures and bounded, inert problem-package extraction."""
import base64
import hashlib
from pathlib import Path
import re
import tarfile

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from openrsi_contract import Rejected, canonical, safe_name, strict_json, IDENTIFIER

DOMAIN = b"openrsi.problem-package.v1\0"
MAX_PACKAGE = 2 * 1024**3
HASH = re.compile(r"[0-9a-f]{64}\Z")


def verify(envelope, public_key):
    try:
        if set(envelope) != {"document", "signature"}:
            raise ValueError()
        raw = base64.b64decode(envelope["document"], validate=True)
        if len(raw) > 128 * 1024:
            raise ValueError()
        Ed25519PublicKey.from_public_bytes(bytes.fromhex(public_key)).verify(
            bytes.fromhex(envelope["signature"]), DOMAIN + raw)
        value = strict_json(raw)
        if canonical(value) != raw or set(value) != {
            "version", "interface", "id", "release", "title", "description", "archive", "evaluator"
        } or type(value["version"]) is not int or value["version"] != 1:
            raise ValueError()
        if value["interface"] != "openrsi-problem-v1":
            raise ValueError()
        for field in ("id", "release"):
            if not isinstance(value[field], str) or not IDENTIFIER.fullmatch(value[field]):
                raise ValueError()
        if any(not isinstance(value[k], str) or len(value[k].encode()) > n
               for k, n in (("title", 512), ("description", 16384))):
            raise ValueError()
        archive = value["archive"]
        if (set(archive) != {"sha256", "bytes"} or not HASH.fullmatch(archive["sha256"])
                or type(archive["bytes"]) is not int or not 0 < archive["bytes"] <= MAX_PACKAGE):
            raise ValueError()
        evaluator = value["evaluator"]
        if (not {"image", "candidate_path", "build", "score"} <= set(evaluator)
                or set(evaluator) - {"image", "candidate_path", "build", "score", "research"}):
            raise ValueError()
        if not re.fullmatch(r"sha256:[0-9a-f]{64}", evaluator["image"]):
            raise ValueError()
        safe_name(evaluator["candidate_path"])
        for name in ("build", "score") + (("research",) if "research" in evaluator else ()):
            argv = evaluator[name]
            if (not isinstance(argv, list) or not 1 <= len(argv) <= 64
                    or any(not isinstance(s, str) or not s or "\0" in s or len(s) > 4096 for s in argv)):
                raise ValueError()
        return value
    except Exception as error:
        raise Rejected("Problem publisher signature or manifest is invalid.") from error


def extract(archive, destination, manifest):
    """Copy regular members only; never use tar extraction or execute package code."""
    with archive.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != manifest["archive"]["sha256"]:
            raise Rejected("Problem package digest mismatch.")
    if archive.stat().st_size != manifest["archive"]["bytes"]:
        raise Rejected("Problem package size mismatch.")
    seen = set()
    total = 0
    with tarfile.open(archive, "r:") as bundle:
        for member in bundle:
            name = safe_name(member.name).as_posix()
            if (not member.isfile() or member.issparse() or member.pax_headers
                    or name in seen or len(seen) >= 4096
                    or not (name.startswith("problem/") or name.startswith("workspace/") or name == "evaluator.tar.gz")
                    or any(n.startswith(name + "/") or name.startswith(n + "/") for n in seen)):
                raise Rejected("Unsupported problem package entry.")
            total += member.size
            if member.size < 0 or total > MAX_PACKAGE:
                raise Rejected("Problem package exceeds limits.")
            if name != "evaluator.tar.gz" and member.size > 32 * 1024**2:
                raise Rejected("Problem content file exceeds limits.")
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.extractfile(member) as source, target.open("xb") as output:
                remaining = member.size
                while remaining:
                    raw = source.read(min(remaining, 1024**2))
                    if not raw:
                        raise Rejected("Incomplete problem package.")
                    output.write(raw)
                    remaining -= len(raw)
            target.chmod(0o444)
            seen.add(name)
    if not {"problem/description.md", "evaluator.tar.gz"} <= seen:
        raise Rejected("Problem package is missing its statement or evaluator.")
    for path in destination.rglob("*"):
        if path.is_dir():
            path.chmod(0o755)
