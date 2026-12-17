#!/usr/bin/env python3
"""Validate a frozen submission tree before any candidate Lean is compiled."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import stat

from artifact import Artifact, parse_artifact, reject_constant, unique_object
from scoring import score_claim

MAX_CLAIM_BYTES = 512
MAX_FILES = 1000
MAX_DEPTH = 32
MAX_FILE_BYTES = 8 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024
MODULE_PART = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
ALLOWED_LIBRARIES = ("Mathlib", "ToMathlib", "VCVio", "Batteries", "Lean", "Init", "Std", "RiscvZkvm", "ArkLib", "CompPoly")
ALLOWED_CONTRACT = {"CommitGolf", "CommitGolf.Parameters", "CommitGolf.Oracle", "CommitGolf.Scheme",
                    "CommitGolf.Honest", "CommitGolf.Binding", "CommitGolf.Hiding", "CommitGolf.Statements",
                    "CommitGolf.Riscv", "CommitGolf.Programs", "CommitGolf.Artifact",
                    "CommitGolf.ArtifactEncoding"}

HEADER_MODIFIERS = frozenset({"public", "private", "meta"})
HEADER_FOLLOWERS = HEADER_MODIFIERS | frozenset({"all", "import"})
HEADER_ALT_RE = re.compile(r"(?:prelude|module)\b")
HEADER_MOD_RE = re.compile(r"(public|private|meta)\b")
HEADER_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
HEADER_IMPORT_RE = re.compile(r"import\b")
ADMITTED_ROOT_FILES = frozenset({"Solution.lean", "claim.json", "programs.json", "README.md"})
ADMISSION_ERROR = "only Solution.lean, claim.json, programs.json, README.md, and CommitGolfCandidate modules are admitted"


def _skip_block_comment(text: str, i: int) -> int:
    depth = 1
    i += 2
    n = len(text)
    while i < n and depth:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            i += 1
    if depth:
        raise ValueError("unclosed block comment")
    return i


def _skip_ws_and_comments(text: str, i: int) -> int:
    n = len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end == -1 else end + 1
        elif text.startswith("/-", i):
            i = _skip_block_comment(text, i)
        else:
            break
    return i


def _header_lines(source: str) -> list[str]:
    """Extract leading import statements, skipping comments/whitespace and stopping at the first body token."""
    text = source.lstrip("\ufeff")
    lines: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        i = _skip_ws_and_comments(text, i)
        if i >= n:
            break
        if HEADER_ALT_RE.match(text, i):
            raise ValueError("alternate module headers are not allowed")
        mod_match = HEADER_MOD_RE.match(text, i)
        if mod_match:
            nxt = _skip_ws_and_comments(text, mod_match.end())
            word_match = HEADER_WORD_RE.match(text, nxt)
            if word_match and word_match.group(0) in HEADER_FOLLOWERS:
                raise ValueError("alternate module headers are not allowed")
            break
        if not HEADER_IMPORT_RE.match(text, i):
            break
        stmt: list[str] = []
        while i < n and text[i] != "\n":
            if text.startswith("--", i):
                end = text.find("\n", i)
                i = n if end == -1 else end
                break
            if text.startswith("/-", i):
                stmt.append(" ")
                i = _skip_block_comment(text, i)
            else:
                stmt.append(text[i])
                i += 1
        lines.append("".join(stmt).strip())
        if i < n and text[i] == "\n":
            i += 1
    return lines


def imports(source: str) -> list[str]:
    found = []
    for line in _header_lines(source):
        parts = line.split()
        if len(parts) != 2 or not MODULE.fullmatch(parts[1]):
            raise ValueError("each import must name one ordinary ASCII module")
        found.append(parts[1])
    return found


@dataclass(frozen=True)
class ValidatedSubmission:
    claim: dict[str, int]
    score: int
    raw_claim: bytes
    raw_programs: bytes
    artifact: Artifact
    solution_bytes: bytes
    solution_imports: tuple[str, ...]
    candidate_modules: dict[str, bytes]
    module_imports: dict[str, tuple[str, ...]]


def _read_bounded(path: str | Path, cap: int, label: str, *, dir_fd: int | None = None) -> bytes:
    flags = os.O_RDONLY | os.O_NONBLOCK | getattr(os, "O_NOFOLLOW", 0)
    target = max(0, cap) + 1
    fd = os.open(path, flags, dir_fd=dir_fd)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError(f"{label} must be a regular file")
        chunks = bytearray()
        while len(chunks) < target:
            piece = os.read(fd, target - len(chunks))
            if not piece:
                break
            chunks.extend(piece)
        return bytes(chunks)
    finally:
        os.close(fd)


def parse_claim(raw: bytes) -> dict[str, int]:
    if len(raw) > MAX_CLAIM_BYTES:
        raise ValueError("claim.json exceeds 512 bytes")
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_constant=reject_constant)
    score_claim(value)
    return value


def _open_dir_nofollow(path: str | Path, *, dir_fd: int | None = None) -> int:
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NONBLOCK | getattr(os, "O_NOFOLLOW", 0)
    return os.open(path, flags, dir_fd=dir_fd)


def _open_rel_dir_nofollow(root_fd: int, rel: Path) -> int:
    cur_fd = root_fd
    opened: list[int] = []
    try:
        for part in rel.parts:
            nxt = _open_dir_nofollow(part, dir_fd=cur_fd)
            opened.append(nxt)
            cur_fd = nxt
        return opened.pop()
    finally:
        for fd in opened:
            os.close(fd)


def _is_admitted_file(rel: Path) -> bool:
    if rel.as_posix() in ADMITTED_ROOT_FILES:
        return True
    return (
        rel.parts[0] == "CommitGolfCandidate"
        and rel.suffix == ".lean"
        and all(MODULE_PART.fullmatch(part) for part in rel.with_suffix("").parts)
    )


def _format_read_error(rel: Path, rel_posix: str, exc: Exception) -> str:
    if rel_posix == "claim.json":
        return f"invalid claim.json: {exc}"
    if rel_posix == "programs.json":
        return f"invalid programs.json: {exc}"
    return f"{rel}: {exc}"


def _format_size_error(rel: Path, rel_posix: str) -> str:
    if rel_posix == "claim.json":
        return "invalid claim.json: claim.json exceeds 512 bytes"
    return f"{rel}: file exceeds 8 MiB"


def _collect_submission_files(root_fd: int) -> tuple[dict[str, bytes], int, int, list[str]]:
    errors: list[str] = []
    raw_files: dict[str, bytes] = {}
    entry_count = 0
    read_total = 0
    budget_exceeded = False
    file_limit_exceeded = False

    def mark_budget_exceeded() -> None:
        nonlocal budget_exceeded
        if not budget_exceeded:
            errors.append("submission exceeds 32 MiB")
            budget_exceeded = True

    def inspect_entry(dir_fd: int, rel: Path, name: str, subdirs: list[Path]) -> None:
        nonlocal read_total
        rel_posix = rel.as_posix()
        try:
            info = os.lstat(name, dir_fd=dir_fd)
        except OSError as exc:
            errors.append(f"{rel}: cannot inspect entry: {exc}")
            return
        mode = info.st_mode
        if stat.S_ISLNK(mode) or not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            errors.append(f"{rel}: symlinks and special files are forbidden")
            return
        if stat.S_ISDIR(mode):
            if rel.parts[0] != "CommitGolfCandidate":
                errors.append(f"{rel}: only CommitGolfCandidate/ may contain modules")
            elif not all(MODULE_PART.fullmatch(part) for part in rel.parts):
                errors.append(f"{rel}: {ADMISSION_ERROR}")
            elif len(rel.parts) > MAX_DEPTH:
                errors.append(f"{rel}: directory nesting exceeds {MAX_DEPTH}")
            else:
                subdirs.append(rel)
            return
        if not _is_admitted_file(rel):
            errors.append(f"{rel}: {ADMISSION_ERROR}")
            return
        file_limit = MAX_CLAIM_BYTES if rel_posix == "claim.json" else MAX_FILE_BYTES
        if info.st_size > file_limit:
            errors.append(_format_size_error(rel, rel_posix))
            return
        if budget_exceeded or read_total + info.st_size > MAX_TOTAL_BYTES:
            mark_budget_exceeded()
            return
        cap = min(file_limit, MAX_TOTAL_BYTES - read_total)
        try:
            data = _read_bounded(name, cap, rel_posix, dir_fd=dir_fd)
        except (OSError, ValueError) as exc:
            errors.append(_format_read_error(rel, rel_posix, exc))
            return
        read_total += len(data)
        if read_total > MAX_TOTAL_BYTES:
            mark_budget_exceeded()
        if len(data) > file_limit:
            errors.append(_format_size_error(rel, rel_posix))
            return
        if read_total > MAX_TOTAL_BYTES:
            return
        raw_files[rel_posix] = data

    stack: list[Path] = [Path()]
    while stack and not file_limit_exceeded:
        prefix = stack.pop()
        if prefix.parts:
            try:
                dir_fd = _open_rel_dir_nofollow(root_fd, prefix)
            except OSError:
                errors.append(f"{prefix}: symlinks and special files are forbidden")
                continue
        else:
            dir_fd = root_fd

        subdirs: list[Path] = []
        try:
            with os.scandir(dir_fd) as entries:
                for entry in entries:
                    entry_count += 1
                    if entry_count > MAX_FILES:
                        errors.append(f"more than {MAX_FILES} entries")
                        file_limit_exceeded = True
                        break
                    rel = prefix / entry.name if prefix.parts else Path(entry.name)
                    inspect_entry(dir_fd, rel, entry.name, subdirs)
        finally:
            if dir_fd != root_fd:
                os.close(dir_fd)
        if not file_limit_exceeded and subdirs:
            stack.extend(reversed(sorted(subdirs)))

    return raw_files, entry_count, read_total, errors


def _validate_submission_files(
    raw_files: dict[str, bytes],
    entry_count: int,
    read_total: int,
    errors: list[str],
) -> tuple[dict, ValidatedSubmission | None]:
    if "Solution.lean" not in raw_files and not any(
        err.startswith("Solution.lean:") for err in errors
    ):
        errors.append("Solution.lean is required")
    if errors:
        return {"ok": False, "claim": None, "artifactDigest": None, "score": None,
                "files": entry_count, "bytes": read_total, "errors": errors}, None

    raw_claim = raw_files.get("claim.json")
    values = None
    if raw_claim is None:
        errors.append("invalid claim.json: missing claim.json")
    else:
        try:
            values = parse_claim(raw_claim)
        except (UnicodeError, json.JSONDecodeError, ValueError) as exc:
            errors.append(f"invalid claim.json: {exc}")

    raw_programs = raw_files.get("programs.json")
    artifact = None
    if raw_programs is None:
        errors.append("invalid programs.json: missing programs.json")
    else:
        try:
            artifact = parse_artifact(raw_programs)
        except (UnicodeError, json.JSONDecodeError, ValueError) as exc:
            errors.append(f"invalid programs.json: {exc}")

    lean_raw = {rel: data for rel, data in raw_files.items() if rel.endswith(".lean")}
    modules = {
        ".".join(Path(rel).with_suffix("").parts)
        for rel in lean_raw
        if rel != "Solution.lean"
    }
    solution_bytes = b""
    solution_imports: tuple[str, ...] = ()
    candidate_modules: dict[str, bytes] = {}
    module_imports: dict[str, tuple[str, ...]] = {}
    for rel, raw in sorted(lean_raw.items()):
        try:
            parsed_imports = tuple(imports(raw.decode("utf-8")))
            for module in parsed_imports:
                if module in ALLOWED_CONTRACT or module in modules or any(
                    module == library or module.startswith(library + ".") for library in ALLOWED_LIBRARIES):
                    continue
                errors.append(f"{rel}: import {module} is outside the allowed modules")
            if rel == "Solution.lean":
                solution_bytes = raw
                solution_imports = parsed_imports
            else:
                mod = ".".join(Path(rel).with_suffix("").parts)
                candidate_modules[mod] = raw
                module_imports[mod] = parsed_imports
        except (UnicodeError, ValueError) as exc:
            errors.append(f"{rel}: invalid Lean source: {exc}")

    score_value = score_claim(values) if values is not None else None
    report = {
        "ok": not errors,
        "claim": values,
        "artifactDigest": artifact.digest if artifact is not None else None,
        "score": score_value,
        "files": entry_count,
        "bytes": read_total,
        "errors": errors,
    }
    if errors or values is None or artifact is None or score_value is None or raw_claim is None or raw_programs is None:
        return report, None
    return report, ValidatedSubmission(
        claim=values,
        score=score_value,
        raw_claim=raw_claim,
        raw_programs=raw_programs,
        artifact=artifact,
        solution_bytes=solution_bytes,
        solution_imports=solution_imports,
        candidate_modules=candidate_modules,
        module_imports=module_imports,
    )


def load_submission(root: Path) -> tuple[dict, ValidatedSubmission | None]:
    if root.is_symlink():
        return {"ok": False, "errors": ["submission root is not a directory"]}, None
    try:
        root_fd = _open_dir_nofollow(root)
    except OSError:
        return {"ok": False, "errors": ["submission root is not a directory"]}, None
    try:
        raw_files, entry_count, read_total, errors = _collect_submission_files(root_fd)
    finally:
        os.close(root_fd)
    return _validate_submission_files(raw_files, entry_count, read_total, errors)


def check(root: Path) -> dict:
    report, _ = load_submission(root)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    result = check(args.root)
    print(json.dumps(result, sort_keys=True))
    raise SystemExit(0 if result["ok"] else 1)
