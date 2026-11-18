"""Shared host/guest validation of package bytes, paths and run inputs.

No application imports, subprocesses or network access. A valid document is
well-formed and consistent, not authenticated or authorized to run.
"""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import PurePosixPath
import re
import stat
import unicodedata
import zipfile

MAX_BUNDLE = 512 * 1024 * 1024
MAX_FILES = 10000
IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
RESERVED_INPUTS = {"evaluation.json", "verification.json", "problem.json", "run.json"}


class Rejected(ValueError):
    """A fixed, credential-free diagnostic suitable for the native app."""


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def validate_submission(value):
    if (not isinstance(value, dict) or set(value) != {"bytes", "sha256"}
            or type(value["bytes"]) is not int or not 0 < value["bytes"] <= MAX_BUNDLE
            or not isinstance(value["sha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", value["sha256"])):
        raise Rejected("Invalid harness transfer.")
    return value


def _pairs(pairs):
    value = {}
    for key, item in pairs:
        if key in value:
            raise Rejected("Duplicate JSON key.")
        value[key] = item
    return value


def strict_json(raw):
    try:
        return json.loads(raw, object_pairs_hook=_pairs,
                          parse_constant=lambda _: (_ for _ in ()).throw(Rejected("Nonfinite JSON.")))
    except (ValueError, UnicodeError, RecursionError) as error:
        raise Rejected("Invalid JSON document.") from error


def read_regular(path, limit):
    """Bound the actual read and refuse links/devices before opening them."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open(path, flags)
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode) or before.st_size > limit:
            raise Rejected("Expected a bounded regular file.")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(limit + 1)
        after = os.fstat(fd)
        if (len(raw) > limit or len(raw) != before.st_size
                or (before.st_size, before.st_mtime_ns, before.st_ctime_ns)
                != (after.st_size, after.st_mtime_ns, after.st_ctime_ns)):
            raise Rejected("Input changed while being read.")
        return raw
    finally:
        os.close(fd)


def safe_name(name):
    if not isinstance(name, str):
        raise Rejected("Unsafe package path.")
    path = PurePosixPath(name)
    if (not name or not path.parts or len(name.encode()) > 1024
            or path.is_absolute() or name != path.as_posix()
            or any(p in {"", ".", ".."} for p in path.parts)
            or "\\" in name or ":" in name or any(ord(c) < 32 for c in name)):
        raise Rejected("Unsafe package path.")
    return path


def inspect_bundle(raw):
    """Validate the complete ZIP before upstream extraction or Docker execution."""
    if len(raw) > MAX_BUNDLE:
        raise Rejected("Submission exceeds 512 MiB.")
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            entries = archive.infolist()
            if not entries or len(entries) > MAX_FILES:
                raise Rejected("Submission has too many files.")
            names, folded, spellings, files, total = set(), set(), {}, {}, 0
            for item in entries:
                path = safe_name(item.filename)
                mode = item.external_attr >> 16
                if (item.is_dir() or stat.S_IFMT(mode) not in (0, stat.S_IFREG)
                        or item.flag_bits & 1 or item.file_size > MAX_BUNDLE):
                    raise Rejected("Submission contains unsupported file entries.")
                normalized = unicodedata.normalize("NFC", item.filename).casefold()
                if item.filename in names or normalized in folded:
                    raise Rejected("Duplicate or case-colliding package path.")
                for prefix in (path, *path.parents):
                    if prefix == PurePosixPath("."):
                        continue
                    spelling = prefix.as_posix()
                    key = unicodedata.normalize("NFC", spelling).casefold()
                    if key in spellings and spellings[key] != spelling:
                        raise Rejected("Package paths alias on a case-insensitive filesystem.")
                    spellings[key] = spelling
                if any(parent.as_posix() in names for parent in path.parents):
                    raise Rejected("Package file and directory overlap.")
                if any(n.startswith(item.filename + "/") for n in names):
                    raise Rejected("Package file and directory overlap.")
                if item.filename in RESERVED_INPUTS:
                    raise Rejected("Task policy and result files cannot be submitted as harness code.")
                if any(p.startswith(".env") or p in {
                    ".git", ".openrsi", ".catalyst", ".venv", "__pycache__",
                    ".codex", ".claude", ".aws", ".ssh",
                } for p in path.parts):
                    raise Rejected("Submission contains private state or credentials.")
                total += item.file_size
                if total > MAX_BUNDLE:
                    raise Rejected("Expanded submission exceeds 512 MiB.")
                with archive.open(item) as stream:
                    data = stream.read(item.file_size + 1)
                if len(data) != item.file_size:
                    raise Rejected("Submission size disagrees with archive.")
                names.add(item.filename)
                folded.add(normalized)
                files[item.filename] = data
            if "harness.json" not in files:
                raise Rejected("Submission has no harness.json.")
            manifest = strict_json(files["harness.json"])
            if (not isinstance(manifest, dict) or manifest.get("kind") != "harness"
                    or "execution" not in manifest or "agent" in manifest or "agent_options" in manifest):
                raise Rejected("Only executable OpenRSI harnesses are supported.")
            return files
    except (zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError) as error:
        raise Rejected("Invalid submission archive.") from error


def validate_inputs(raw, runtime_digest):
    inputs = strict_json(raw)
    expected = {"schema_version", "task_id", "problem_release", "runtime_sha256",
                "model", "max_tokens", "max_cost_microusd", "max_elapsed_ms", "max_score", "problem_sha256"}
    if not isinstance(inputs, dict) or set(inputs) != expected:
        raise Rejected("Unsupported run-input schema.")
    if type(inputs["schema_version"]) is not int or inputs["schema_version"] != 2:
        raise Rejected("Unsupported run-input version.")
    if any(not isinstance(inputs[k], str) or not IDENTIFIER.fullmatch(inputs[k])
           for k in ("task_id", "problem_release")):
        raise Rejected("Invalid problem identity.")
    if not isinstance(inputs["problem_sha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", inputs["problem_sha256"]):
        raise Rejected("Invalid problem package binding.")
    if inputs["runtime_sha256"] != runtime_digest:
        raise Rejected("Inputs require a different runtime.")
    model = inputs["model"]
    if (not isinstance(model, dict) or set(model) != {"provider", "name", "reasoning_effort"}
            or any(not isinstance(model[k], str) or not IDENTIFIER.fullmatch(model[k])
                   for k in ("provider", "name"))
            or model["reasoning_effort"] not in {"low", "medium", "high", "xhigh", "max", "ultra"}):
        raise Rejected("Invalid operator model policy.")
    bounds = {"max_tokens": 1_000_000_000, "max_cost_microusd": 1_000_000_000,
              "max_elapsed_ms": 86_400_000, "max_score": 2**53 - 1}
    for name, maximum in bounds.items():
        if name == "max_tokens" and inputs[name] is None:
            continue  # No aggregate token ceiling; cost and time still apply.
        if type(inputs[name]) is not int or not 0 < inputs[name] <= maximum:
            raise Rejected("Invalid operator run limit.")
    if inputs["max_elapsed_ms"] % 1000:
        raise Rejected("Dungeness time limits must be whole seconds.")
    return inputs
