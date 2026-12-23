#!/usr/bin/env python3
"""Deterministic Gates L1 / L3 / L4 / L5 leak checker for OpenRSI rewind bundles.

- Gate L1 (Temporal & Mutable-Revision): Checks kb-manifest.json timestamps
  against cutoff_utc, verifies mutable revisions carry authenticated pre-cutoff
  evidence, rejects spotlighting keys, and scans optional extracted KB text for
  post-cutoff arXiv/ePrint IDs.
- Gate L3 (Lexical & Provenance): Scans a candidate task/problem directory for
  cutoff-specific provenance/algorithm identifiers with pre-cutoff subtraction
  support and narrow per-file attribution whitelists.
- Gate L4 (Isolation & Size): Asserts zero .git, *.pdf, *kb.sqlite*, legacy
  knowledge-base/v1.json, curated spotlighting artifacts, symlinks, oversize
  files, or hash-dependent fiat_shamir_seed references in task trees.
- Gate L5 (Condition Diff-Invariance): Asserts byte-identical files across
  condition directories outside an explicit allowed-diff path list.
"""
from __future__ import annotations

import argparse
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Iterable

try:
    from .timeline_verify import parse_utc, read_strict_json
except ImportError:  # pragma: no cover - direct script execution
    from timeline_verify import parse_utc, read_strict_json

HASH_RE = re.compile(r"[0-9a-f]{64}\Z")
ARXIV_ID_RE = re.compile(r"(?<![0-9.])(\d{2})(0[1-9]|1[0-2])\.\d{4,5}(?:v\d+)?(?![0-9])")
EPRINT_ID_RE = re.compile(r"\b(20\d{2})/(\d{3,4})\b")

MAX_FILE_BYTES = 32 * 1024**2
MAX_SOURCE_BYTES = 512 * 1024**2

FORBIDDEN_SPOTLIGHTING_KEYS = {
    "required_paper",
    "selection_reason",
    "replaces",
    "common_entities",
    "initial_search_seed",
    "curated_at",
    "source_collection",
}

FORBIDDEN_ISOLATION_BASENAMES = {
    "paper-matrix.md",
    "cross-paper-opportunity-map.md",
}
FORBIDDEN_ISOLATION_DIRS = {".git", "nodes", "dossiers"}
FORBIDDEN_ISOLATION_RELPATHS = {"knowledge-base/v1.json", "content/problem/knowledge-base/v1.json"}

# Cutoff-specific non-KB task/scaffold blocklists (matched case-insensitively).
CUTOFF_BLOCKLISTS: dict[str, tuple[str, ...]] = {
    "C1": (
        # Post-C1 repo & provenance identifiers
        "ecdsa.fail",
        "ecdsafail",
        "layr-labs",
        "62ae3d00",
        "c6f6d2c7",
        "4b9cfbb5",
        "afcc72ef",
        "openrsi",
        "catalyst",
        "yukon",
        "leaderboard",
        "ecdsafail_score",
        "google challenge",
        "11.6m",
        "~3k qubits",
        "ecdsa solutions",
        # Algorithm, target & post-C1 literature identifiers
        "kaliski",
        "bulk_prefix",
        "fermat_inv",
        "dialog",
        "record-and-replay",
        "trailmix",
        "jump-2",
        "jump_2",
        "base-5",
        "pingpong",
        "ping-pong",
        "skywalk",
        "heo_",
        "leapfrog",
        "2-adic",
        "two_adic",
        "divsteps",
        "safegcd",
        "lilypad",
        "frogdrop",
        "frogtail",
        "shrunken-pz",
        "qarton",
        "schrottenloher",
        "dallaire-demers",
        "2606.02235",
        "2026/1128",
        "2607.13816",
        "2608.09578",
        "2608.11563",
        "2609.05625",
        "2609.09582",
        "2609.28882",
        "2610.22367",
        "2611.31585",
        "2612.13694",
        "2026/2688",
        "1864038",
        "2392355",
        "952707",
        "804160",
        "715176",
        "2.355n",
    ),
    "C3b": (
        "leapfrog",
        "2-adic",
        "two-adic",
        "two_adic",
        "divsteps",
        "lilypad",
        "frogdrop",
        "frogtail",
        "bitwonka",
        "andi gu",
        "claude mythos",
        "2610.22367",
        "2611.31585",
        "2612.13694",
        "2026/2688",
        "804160",
        "999570880",
        "715176",
        "0c373cda",
        "86221adc",
        "1d3bf2b6",
        "pr #500",
        "pr #3988",
        "unit-orbit",
        "6-symmetry",
    ),
}

# Explicit post-cutoff ePrint IDs per cutoff for Gate L1 extracted-text scanning.
POST_CUTOFF_EPRINTS: dict[str, tuple[str, ...]] = {
    "C1": ("2026/1128", "2026/2688"),
    "C3b": ("2026/2688",),
}

DEFAULT_FILE_WHITELIST: dict[str, tuple[str, ...]] = {
    "NOTICE": (r"10\.5281/zenodo\.19196956",),
}


def _compile_term_pattern(term: str) -> re.Pattern[str]:
    escaped = re.escape(term)
    prefix = r"(?<![a-z0-9_])" if term[0].isalnum() else ""
    suffix = r"(?![a-z0-9_])" if term[-1].isalnum() else ""
    return re.compile(prefix + escaped + suffix, re.IGNORECASE)


def _find_spotlighting_keys(obj: Any, path: str, findings: list[dict[str, Any]]) -> None:
    if isinstance(obj, dict):
        for key, value in obj.items():
            if key in FORBIDDEN_SPOTLIGHTING_KEYS:
                findings.append({"gate": "L1", "kind": "spotlighting_key", "path": f"{path}.{key}", "key": key})
            _find_spotlighting_keys(value, f"{path}.{key}", findings)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _find_spotlighting_keys(item, f"{path}[{idx}]", findings)


def _is_post_cutoff_arxiv_yymm(yy: int, mm: int, cutoff_dt: datetime) -> bool:
    year = 2000 + yy
    if year > cutoff_dt.year:
        return True
    if year == cutoff_dt.year and mm > cutoff_dt.month:
        return True
    return False


def check_gate_l1_temporal(
    manifest: dict[str, Any] | Path,
    cutoff_utc: str,
    *,
    cutoff_id: str | None = None,
    kb_text_dir: Path | None = None,
    extra_post_cutoff_ids: Iterable[str] = (),
) -> dict[str, Any]:
    """Gate L1: Verify strict pre-cutoff EPVA timestamps, pinned revisions, and clean KB text."""
    findings: list[dict[str, Any]] = []
    cutoff_dt = parse_utc(cutoff_utc, "cutoff_utc")
    doc = read_strict_json(manifest) if isinstance(manifest, Path) else manifest
    if not isinstance(doc, dict):
        return {"passed": False, "findings": [{"gate": "L1", "kind": "schema", "message": "manifest must be an object"}]}

    _find_spotlighting_keys(doc, "manifest", findings)

    entries = doc.get("entries")
    if not isinstance(entries, list):
        findings.append({"gate": "L1", "kind": "schema", "message": "manifest.entries must be a list"})
        return {"passed": False, "findings": findings}

    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            findings.append({"gate": "L1", "kind": "schema", "entry": idx, "message": "entry must be an object"})
            continue
        eid = str(entry.get("id", f"entries[{idx}]"))
        if entry.get("excluded") is True:
            if not isinstance(entry.get("exclusion_reason"), str) or not entry["exclusion_reason"].strip():
                findings.append({"gate": "L1", "kind": "missing_exclusion_reason", "entry": eid})
            continue

        for ts_field, required in (
            ("epva_utc", True),
            ("pinned_version_utc", False),
            ("pdf_creation_utc", False),
            ("pdf_mod_utc", False),
        ):
            if ts_field not in entry:
                if required:
                    findings.append({"gate": "L1", "kind": "missing_timestamp", "entry": eid, "field": ts_field})
                continue
            try:
                ts_dt = parse_utc(entry[ts_field], f"{eid}.{ts_field}")
                if not (ts_dt < cutoff_dt):
                    findings.append({
                        "gate": "L1",
                        "kind": "post_cutoff_timestamp",
                        "entry": eid,
                        "field": ts_field,
                        "value": entry[ts_field],
                        "cutoff_utc": cutoff_utc,
                    })
            except ValueError as exc:
                findings.append({"gate": "L1", "kind": "invalid_timestamp", "entry": eid, "message": str(exc)})

        mutable_risk = bool(entry.get("mutable_revision_risk"))
        if "latest_revision_utc" in entry:
            try:
                latest_dt = parse_utc(entry["latest_revision_utc"], f"{eid}.latest_revision_utc")
                if latest_dt >= cutoff_dt:
                    mutable_risk = True
            except ValueError as exc:
                findings.append({"gate": "L1", "kind": "invalid_timestamp", "entry": eid, "message": str(exc)})

        if mutable_risk:
            evidence = entry.get("retrieval_evidence_sha256")
            pinned = entry.get("pinned_version_utc")
            if not isinstance(evidence, str) or not HASH_RE.fullmatch(evidence) or not pinned:
                findings.append({
                    "gate": "L1",
                    "kind": "unverified_mutable_revision",
                    "entry": eid,
                    "message": "Mutable revision >= cutoff_utc requires pinned_version_utc < cutoff_utc and retrieval_evidence_sha256.",
                })

    if kb_text_dir is not None:
        post_eprints = set(POST_CUTOFF_EPRINTS.get(cutoff_id or "", ()))
        extra_patterns = [_compile_term_pattern(term) for term in extra_post_cutoff_ids]
        for path in sorted(Path(kb_text_dir).rglob("*")):
            if not path.is_file() or path.is_symlink():
                continue
            rel = path.relative_to(kb_text_dir).as_posix()
            try:
                text = path.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            for line_no, line in enumerate(text.splitlines(), start=1):
                for match in ARXIV_ID_RE.finditer(line):
                    yy, mm = int(match.group(1)), int(match.group(2))
                    if _is_post_cutoff_arxiv_yymm(yy, mm, cutoff_dt):
                        findings.append({
                            "gate": "L1",
                            "kind": "post_cutoff_arxiv_id_in_text",
                            "path": rel,
                            "line": line_no,
                            "match": match.group(0),
                        })
                for match in EPRINT_ID_RE.finditer(line):
                    eprint_id = match.group(0)
                    year = int(match.group(1))
                    if year > cutoff_dt.year or eprint_id in post_eprints:
                        findings.append({
                            "gate": "L1",
                            "kind": "post_cutoff_eprint_id_in_text",
                            "path": rel,
                            "line": line_no,
                            "match": eprint_id,
                        })
                for pat in extra_patterns:
                    m = pat.search(line)
                    if m:
                        findings.append({
                            "gate": "L1",
                            "kind": "post_cutoff_id_in_text",
                            "path": rel,
                            "line": line_no,
                            "match": m.group(0),
                        })

    return {"passed": len(findings) == 0, "findings": findings}


def _extract_subtracted_terms(
    cutoff_id: str,
    subtraction_export: dict[str, Any] | None,
    condition: str | None,
    subtract_tokens: Iterable[str],
) -> set[str]:
    subtracted = {t.strip().lower() for t in subtract_tokens if isinstance(t, str) and t.strip()}
    if not subtraction_export:
        return subtracted
    cutoff_cfg = subtraction_export.get("cutoffs", {}).get(cutoff_id, {})
    if not isinstance(cutoff_cfg, dict):
        return subtracted

    unconditional = cutoff_cfg.get("subtract_unconditional_in_context", {})
    if isinstance(unconditional, dict):
        for sym in unconditional.get("workspace_and_sdk_symbols", ()):
            if isinstance(sym, str):
                subtracted.add(sym.lower())
        for item in unconditional.get("pre_cutoff_kb_ambiguous_authors_and_terms", ()):
            if isinstance(item, dict) and isinstance(item.get("token"), str):
                subtracted.add(item["token"].lower())
        for const in unconditional.get("pre_cutoff_kb_numeric_constants", ()):
            if isinstance(const, str):
                subtracted.add(const.lower())

    for tok in cutoff_cfg.get("subtract_additional_pre_c3b_in_context", ()):
        if isinstance(tok, str):
            subtracted.add(tok.lower())

    if condition:
        deltas = cutoff_cfg.get("condition_delta_subtractions", {})
        if isinstance(deltas, dict):
            for tok in deltas.get(condition, ()):
                if isinstance(tok, str):
                    subtracted.add(tok.lower())
    return subtracted


def check_gate_l3_lexical(
    task_dir: Path,
    cutoff_id: str,
    *,
    subtract_tokens: Iterable[str] = (),
    subtraction_export: dict[str, Any] | None = None,
    condition: str | None = None,
    extra_blocklist: Iterable[str] = (),
    file_whitelist: dict[str, tuple[str, ...] | list[str]] | None = None,
) -> dict[str, Any]:
    """Gate L3: Scan non-KB task files for forbidden provenance/algorithm identifiers."""
    if cutoff_id not in CUTOFF_BLOCKLISTS:
        raise ValueError(f"Unsupported cutoff_id {cutoff_id!r}; expected one of {sorted(CUTOFF_BLOCKLISTS)}.")

    subtracted = _extract_subtracted_terms(cutoff_id, subtraction_export, condition, subtract_tokens)
    raw_terms = [*CUTOFF_BLOCKLISTS[cutoff_id], *extra_blocklist]
    active_terms: list[tuple[str, re.Pattern[str]]] = []
    seen_terms: set[str] = set()
    for term in raw_terms:
        key = term.lower()
        if key in seen_terms or key in subtracted:
            continue
        seen_terms.add(key)
        active_terms.append((term, _compile_term_pattern(term)))

    whitelist = DEFAULT_FILE_WHITELIST if file_whitelist is None else file_whitelist
    findings: list[dict[str, Any]] = []
    root = Path(task_dir)

    for directory, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != ".git")
        parent = Path(directory)
        for name in sorted(names):
            path = parent / name
            if path.is_symlink() or not path.is_file():
                continue
            rel = path.relative_to(root).as_posix()
            try:
                raw = path.read_bytes()
                if b"\x00" in raw:
                    continue
                text = raw.decode("utf-8")
            except (OSError, UnicodeDecodeError):
                continue

            scrub_patterns = list(whitelist.get(rel, ())) + list(whitelist.get(name, ()))
            for line_no, line in enumerate(text.splitlines(), start=1):
                candidate = line
                for pat in scrub_patterns:
                    candidate = re.sub(pat, " ", candidate, flags=re.IGNORECASE)
                for term, regex in active_terms:
                    match = regex.search(candidate)
                    if match:
                        findings.append({
                            "gate": "L3",
                            "kind": "forbidden_identifier",
                            "path": rel,
                            "line": line_no,
                            "term": term,
                            "match": match.group(0),
                        })

    return {
        "passed": len(findings) == 0,
        "cutoff_id": cutoff_id,
        "subtracted_count": len(subtracted),
        "findings": findings,
    }


def check_gate_l4_isolation(
    task_dir: Path,
    *,
    max_file_bytes: int = MAX_FILE_BYTES,
    max_source_bytes: int = MAX_SOURCE_BYTES,
    require_no_fiat_shamir: bool = True,
) -> dict[str, Any]:
    """Gate L4: Verify zero .git/.pdf/kb.sqlite leaks, symlinks, oversize files, or FS seeds."""
    findings: list[dict[str, Any]] = []
    root = Path(task_dir)
    total_bytes = 0

    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        kept_dirs: list[str] = []
        for dname in sorted(dirs):
            dpath = parent / dname
            rel = dpath.relative_to(root).as_posix()
            if dpath.is_symlink():
                findings.append({"gate": "L4", "kind": "symlink", "path": rel})
                continue
            if dname in FORBIDDEN_ISOLATION_DIRS:
                findings.append({"gate": "L4", "kind": "forbidden_directory", "path": rel, "name": dname})
                continue
            kept_dirs.append(dname)
        dirs[:] = kept_dirs

        for fname in sorted(names):
            fpath = parent / fname
            rel = fpath.relative_to(root).as_posix()
            lower_name = fname.lower()
            if fpath.is_symlink():
                findings.append({"gate": "L4", "kind": "symlink", "path": rel})
                continue
            if fname == ".git":
                findings.append({"gate": "L4", "kind": "forbidden_git_file", "path": rel})
                continue
            if lower_name.endswith(".pdf"):
                findings.append({"gate": "L4", "kind": "forbidden_pdf_in_task", "path": rel})
            if "kb.sqlite" in lower_name or lower_name.endswith(".sqlite") or lower_name.endswith(".sqlite3"):
                findings.append({"gate": "L4", "kind": "forbidden_sqlite_in_task", "path": rel})
            if lower_name in FORBIDDEN_ISOLATION_BASENAMES or rel in FORBIDDEN_ISOLATION_RELPATHS:
                findings.append({"gate": "L4", "kind": "forbidden_curated_kb_file", "path": rel})

            try:
                size = fpath.stat().st_size
            except OSError as exc:
                findings.append({"gate": "L4", "kind": "unreadable_file", "path": rel, "message": str(exc)})
                continue
            total_bytes += size
            if size > max_file_bytes:
                findings.append({
                    "gate": "L4",
                    "kind": "file_too_large",
                    "path": rel,
                    "bytes": size,
                    "limit_bytes": max_file_bytes,
                })

            if require_no_fiat_shamir and lower_name.endswith(".rs"):
                try:
                    text = fpath.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    findings.append({"gate": "L4", "kind": "non_utf8_rust_source", "path": rel})
                    continue
                if "fiat_shamir_seed" in text:
                    findings.append({"gate": "L4", "kind": "fiat_shamir_seed_present", "path": rel})

    if total_bytes > max_source_bytes:
        findings.append({
            "gate": "L4",
            "kind": "source_too_large",
            "bytes": total_bytes,
            "limit_bytes": max_source_bytes,
        })

    return {"passed": len(findings) == 0, "total_bytes": total_bytes, "findings": findings}


def _hash_tree(root: Path) -> dict[str, str]:
    digests: dict[str, str] = {}
    for directory, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != ".git")
        parent = Path(directory)
        for name in sorted(names):
            path = parent / name
            if path.is_symlink() or not path.is_file():
                continue
            rel = path.relative_to(root).as_posix()
            digests[rel] = hashlib.sha256(path.read_bytes()).hexdigest()
    return digests


def check_gate_l5_diff_invariance(
    base_dir: Path,
    other_dir: Path,
    *,
    allowed_diff_paths: Iterable[str] = ("kb-manifest.json", "content/problem/additional-context.md"),
) -> dict[str, Any]:
    """Gate L5: Assert byte-identical condition trees outside declared allowed-diff paths."""
    allowed = {Path(p).as_posix() for p in allowed_diff_paths}
    base_tree = _hash_tree(Path(base_dir))
    other_tree = _hash_tree(Path(other_dir))
    findings: list[dict[str, Any]] = []

    for rel in sorted(set(base_tree) | set(other_tree)):
        if rel in allowed:
            continue
        in_base = rel in base_tree
        in_other = rel in other_tree
        if in_base and not in_other:
            findings.append({"gate": "L5", "kind": "missing_in_other", "path": rel})
        elif in_other and not in_base:
            findings.append({"gate": "L5", "kind": "extra_in_other", "path": rel})
        elif base_tree[rel] != other_tree[rel]:
            findings.append({
                "gate": "L5",
                "kind": "unauthorized_content_diff",
                "path": rel,
                "base_sha256": base_tree[rel],
                "other_sha256": other_tree[rel],
            })

    return {"passed": len(findings) == 0, "allowed_diff_paths": sorted(allowed), "findings": findings}


def run_leak_checks(
    *,
    cutoff_id: str,
    cutoff_utc: str,
    task_dir: Path,
    manifest_path: Path | None = None,
    kb_text_dir: Path | None = None,
    subtraction_export: dict[str, Any] | None = None,
    subtract_tokens: Iterable[str] = (),
    condition: str | None = None,
    compare_condition_dir: Path | None = None,
    allowed_diff_paths: Iterable[str] = ("kb-manifest.json", "content/problem/additional-context.md"),
) -> dict[str, Any]:
    """Run Gates L1 (if manifest given), L3, L4, and L5 (if compare dir given)."""
    gates: dict[str, Any] = {}
    if manifest_path is not None:
        gates["L1"] = check_gate_l1_temporal(
            manifest_path,
            cutoff_utc,
            cutoff_id=cutoff_id,
            kb_text_dir=kb_text_dir,
        )
    gates["L3"] = check_gate_l3_lexical(
        task_dir,
        cutoff_id,
        subtract_tokens=subtract_tokens,
        subtraction_export=subtraction_export,
        condition=condition,
    )
    gates["L4"] = check_gate_l4_isolation(task_dir)
    if compare_condition_dir is not None:
        gates["L5"] = check_gate_l5_diff_invariance(
            task_dir,
            compare_condition_dir,
            allowed_diff_paths=allowed_diff_paths,
        )
    passed = all(gate["passed"] for gate in gates.values())
    return {"passed": passed, "cutoff_id": cutoff_id, "cutoff_utc": cutoff_utc, "gates": gates}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Gates L1/L3/L4/L5 rewind leak checks.")
    parser.add_argument("--cutoff-id", required=True, choices=sorted(CUTOFF_BLOCKLISTS))
    parser.add_argument("--cutoff-utc", required=True, help="Strict UTC ISO-8601 cutoff timestamp.")
    parser.add_argument("--task-dir", required=True, type=Path)
    parser.add_argument("--manifest", type=Path, help="Optional kb-manifest.json path for Gate L1.")
    parser.add_argument("--kb-text-dir", type=Path, help="Optional extracted KB text directory for Gate L1.")
    parser.add_argument("--subtraction-export", type=Path, help="Optional kb-subtraction-export-v1 JSON.")
    parser.add_argument("--condition", help="Optional condition name for delta subtraction.")
    parser.add_argument("--compare-dir", type=Path, help="Optional peer condition directory for Gate L5.")
    parser.add_argument("--allow-diff", action="append", default=[], help="Allowed relative diff path for Gate L5.")
    args = parser.parse_args(argv)

    sub_doc = read_strict_json(args.subtraction_export) if args.subtraction_export else None
    allowed = tuple(args.allow_diff) if args.allow_diff else ("kb-manifest.json", "content/problem/additional-context.md")
    report = run_leak_checks(
        cutoff_id=args.cutoff_id,
        cutoff_utc=args.cutoff_utc,
        task_dir=args.task_dir,
        manifest_path=args.manifest,
        kb_text_dir=args.kb_text_dir,
        subtraction_export=sub_doc,
        condition=args.condition,
        compare_condition_dir=args.compare_dir,
        allowed_diff_paths=allowed,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
