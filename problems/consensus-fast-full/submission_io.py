"""Bounded data transport. Never imports or executes participant Lean source."""
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys

ROOT = Path(__file__).resolve().parent
POLICY = ROOT / "policy"
if not POLICY.exists():
    POLICY = ROOT / "content/problem/resources/upstream/verifier"
sys.path.insert(0, str(POLICY))
import check_submission
import executable_policy

MAX_ARTIFACT = 64 * 1024**2


def regular_bytes(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            raise ValueError("expected a bounded regular file")
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError("file grew beyond its limit")
    return data


def validate_source(directory):
    problems = check_submission.check(directory)
    if not problems:
        problems = executable_policy.check(directory)
    if problems:
        raise ValueError("; ".join(problems[:8]))


def encode(directory):
    validate_source(directory)
    files = {}
    for path in sorted(directory.rglob("*")):
        if path.is_file():
            files[path.relative_to(directory).as_posix()] = regular_bytes(
                path, check_submission.MAX_FILE_BYTES).decode("utf-8")
    raw = json.dumps({"version": 1, "files": files}, ensure_ascii=False,
                     sort_keys=True, separators=(",", ":")).encode("utf-8")
    if len(raw) > MAX_ARTIFACT:
        raise ValueError("serialized source exceeds the OpenRSI 64 MiB artifact limit")
    return raw


def unique(pairs):
    value = {}
    for key, item in pairs:
        if key in value:
            raise ValueError("duplicate JSON key")
        value[key] = item
    return value


def decode(raw, destination):
    if len(raw) > MAX_ARTIFACT:
        raise ValueError("oversized artifact")
    try:
        value = json.loads(raw, object_pairs_hook=unique)
    except RecursionError as error:
        raise ValueError("source envelope exceeds JSON nesting limits") from error
    if (not isinstance(value, dict) or set(value) != {"version", "files"}
            or type(value["version"]) is not int or value["version"] != 1
            or not isinstance(value["files"], dict)):
        raise ValueError("unsupported source envelope")
    files = value["files"]
    if len(files) > check_submission.MAX_ENTRIES:
        raise ValueError("too many source files")
    total = 0
    validated = []
    for name, text in files.items():
        if not isinstance(text, str) or not name or "\0" in name or "\\" in name:
            raise ValueError("invalid source entry")
        path = PurePosixPath(name)
        if path.is_absolute() or any(part in ("", ".", "..") for part in name.split("/")):
            raise ValueError("invalid source path")
        if name != "Solution.lean" and not (
                len(path.parts) >= 2 and path.parts[0] == "ConsensusCandidate"
                and path.suffix == ".lean"):
            raise ValueError("unexpected source path")
        if any(not check_submission.MODULE_NAME.fullmatch(part)
               for part in path.with_suffix("").parts):
            raise ValueError("invalid module name")
        data = text.encode("utf-8")
        total += len(data)
        if len(data) > check_submission.MAX_FILE_BYTES or total > check_submission.MAX_TOTAL_BYTES:
            raise ValueError("source exceeds upstream byte limits")
        validated.append((path, data))
    # Destination must be fresh, preventing symlink traversal or stale files.
    destination.mkdir(parents=True, exist_ok=False)
    for path, data in validated:
        target = destination / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    validate_source(destination)
    return destination
