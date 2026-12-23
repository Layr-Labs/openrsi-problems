#!/usr/bin/env python3
"""Deterministic offline validator for OpenRSI rewind timeline and cutoff specs.

Enforces:
- Strict JSON syntax (no duplicate keys, no NaN/Infinity).
- Strict UTC ISO-8601 timestamps (YYYY-MM-DDTHH:MM:SSZ).
- Chronological ordering of timeline entries and strict Toffoli/Tof notation
  (rejecting ambiguous bare 'T' metric keys).
- Rule R1 monotonic 24-hour EPVA buffer invariant:
      max(epva_utc(pre_cutoff)) < cutoff_utc <= epva_utc(breakthrough) - 24h
  (also enforced against immutable_fallback_utc when present).
- P3 Pareto-hull well-formedness (strict int/bool typing, strict mutual
  non-dominance across hull vertices, valid shot/failure bounds).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import re
import sys
from typing import Any

UTC_RE = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z\Z")
VALID_REGIMES = {"PA-Core", "PA-Win", "Full-Shor", "Primitive", "Benchmark", "Survey", "Context"}
VALID_CUTOFF_STATUSES = {"primary", "secondary", "optional_ablation"}
VALID_STARTING_CODE_TYPES = {
    "blank_scaffold_v1",
    "checkpoint_skywalk_sanitized_v1",
    "checkpoint_era2_sanitized_v1",
    "checkpoint_post_c3b_sketch_v1",
}
FORBIDDEN_BARE_T_KEYS = {"T", "t", "avg_T", "T_count", "T_static"}


def read_strict_json(path: Path) -> Any:
    """Parse JSON while rejecting duplicate keys and non-finite numbers."""
    def unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key: {key!r}")
            result[key] = value
        return result

    def reject_constant(token: str) -> Any:
        raise ValueError(f"Non-finite JSON number constant: {token!r}")

    return json.loads(
        path.read_text(encoding="utf-8"),
        object_pairs_hook=unique_pairs,
        parse_constant=reject_constant,
    )


def parse_utc(value: Any, field_name: str) -> datetime:
    """Parse a strict UTC ISO-8601 timestamp (YYYY-MM-DDTHH:MM:SSZ)."""
    if not isinstance(value, str) or not UTC_RE.fullmatch(value):
        raise ValueError(
            f"{field_name} must be a strict UTC ISO-8601 string (YYYY-MM-DDTHH:MM:SSZ), got {value!r}."
        )
    try:
        return datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError as exc:
        raise ValueError(f"{field_name} is not a valid UTC calendar timestamp: {value!r}") from exc


def _is_strict_int(value: Any) -> bool:
    return type(value) is int


def _is_strict_bool(value: Any) -> bool:
    return type(value) is bool


def _check_no_bare_t_keys(obj: Any, context: str, errors: list[str]) -> None:
    if isinstance(obj, dict):
        for key, val in obj.items():
            if key in FORBIDDEN_BARE_T_KEYS:
                errors.append(
                    f"{context}: forbidden ambiguous bare-T metric key {key!r}; "
                    "use avg_toffoli / toffoli for Toffoli counts or t_gates for T-gates."
                )
            _check_no_bare_t_keys(val, f"{context}.{key}", errors)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _check_no_bare_t_keys(item, f"{context}[{idx}]", errors)


def validate_timeline(timeline: Any) -> tuple[list[str], dict[str, dict[str, Any]]]:
    """Validate timeline.json schema, timestamps, ordering, and notation rules."""
    errors: list[str] = []
    entries_by_id: dict[str, dict[str, Any]] = {}
    if not isinstance(timeline, dict):
        return ["timeline must be a JSON object."], entries_by_id

    for required in ("schema_version", "kind", "problem_family", "public_date_rule", "notation_invariant", "entries"):
        if required not in timeline:
            errors.append(f"timeline missing required top-level field {required!r}.")
    if timeline.get("schema_version") != 1 or not _is_strict_int(timeline.get("schema_version")):
        errors.append("timeline.schema_version must be integer 1.")
    if timeline.get("kind") != "rewind-timeline":
        errors.append("timeline.kind must be 'rewind-timeline'.")

    entries = timeline.get("entries")
    if not isinstance(entries, list) or not entries:
        errors.append("timeline.entries must be a nonempty list.")
        return errors, entries_by_id

    prev_epva: datetime | None = None
    prev_id: str | None = None
    for idx, entry in enumerate(entries):
        ctx = f"timeline.entries[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"{ctx} must be an object.")
            continue
        entry_id = entry.get("id")
        if not isinstance(entry_id, str) or not entry_id.strip():
            errors.append(f"{ctx}.id must be a nonempty string.")
            continue
        if entry_id in entries_by_id:
            errors.append(f"Duplicate timeline entry id {entry_id!r}.")
            continue
        entries_by_id[entry_id] = entry

        for req in ("epva_utc", "title", "sources", "regime", "classification"):
            if req not in entry:
                errors.append(f"{ctx} ({entry_id}) missing required field {req!r}.")

        if "epva_utc" in entry:
            try:
                epva_dt = parse_utc(entry["epva_utc"], f"{ctx}.epva_utc")
                if prev_epva is not None and epva_dt < prev_epva:
                    errors.append(
                        f"timeline.entries not monotonically ordered by epva_utc: "
                        f"{entry_id} ({entry['epva_utc']}) precedes {prev_id} ({prev_epva.strftime('%Y-%m-%dT%H:%M:%SZ')})."
                    )
                prev_epva = epva_dt
                prev_id = entry_id
            except ValueError as exc:
                errors.append(str(exc))

        for opt_ts in ("immutable_fallback_utc", "t_broad_utc", "latest_revision_utc"):
            if opt_ts in entry:
                try:
                    parse_utc(entry[opt_ts], f"{ctx}.{opt_ts}")
                except ValueError as exc:
                    errors.append(str(exc))

        if "other_dates_utc" in entry:
            other = entry["other_dates_utc"]
            if not isinstance(other, dict):
                errors.append(f"{ctx}.other_dates_utc must be an object.")
            else:
                for k, v in other.items():
                    try:
                        parse_utc(v, f"{ctx}.other_dates_utc.{k}")
                    except ValueError as exc:
                        errors.append(str(exc))

        sources = entry.get("sources")
        if not isinstance(sources, list) or not sources or any(not isinstance(s, str) or not s.strip() for s in sources):
            errors.append(f"{ctx}.sources must be a nonempty list of nonempty strings.")

        if entry.get("regime") not in VALID_REGIMES:
            errors.append(f"{ctx}.regime {entry.get('regime')!r} not in {sorted(VALID_REGIMES)}.")

        if "metrics" in entry:
            metrics = entry["metrics"]
            if not isinstance(metrics, dict):
                errors.append(f"{ctx}.metrics must be an object.")
            else:
                _check_no_bare_t_keys(metrics, f"{ctx}.metrics", errors)
                ops = metrics.get("operating_points")
                if ops is not None:
                    if not isinstance(ops, list) or not ops:
                        errors.append(f"{ctx}.metrics.operating_points must be a nonempty list.")
                    else:
                        for pidx, pt in enumerate(ops):
                            pctx = f"{ctx}.metrics.operating_points[{pidx}]"
                            if not isinstance(pt, dict):
                                errors.append(f"{pctx} must be an object.")
                                continue
                            if pt.get("derived") is True:
                                basis = pt.get("derivation_basis")
                                if not isinstance(basis, str) or not basis.strip():
                                    errors.append(f"{pctx} marked derived=true requires nonempty derivation_basis.")

    return errors, entries_by_id


def validate_pareto_hull(
    vertices: Any,
    context: str,
    entries_by_id: dict[str, dict[str, Any]] | None = None,
) -> list[str]:
    """Validate a P3 Pareto hull: strict integer coordinates and strict mutual non-dominance."""
    errors: list[str] = []
    if not isinstance(vertices, list) or not vertices:
        return [f"{context}: vertices must be a nonempty list."]

    parsed: list[tuple[str, int, int]] = []
    seen_ids: set[str] = set()
    for idx, vertex in enumerate(vertices):
        vctx = f"{context}.vertices[{idx}]"
        if not isinstance(vertex, dict):
            errors.append(f"{vctx} must be an object.")
            continue
        vid = vertex.get("id", f"v{idx}")
        if not isinstance(vid, str) or not vid.strip():
            errors.append(f"{vctx}.id must be a nonempty string.")
        elif vid in seen_ids:
            errors.append(f"{vctx}: duplicate vertex id {vid!r}.")
        else:
            seen_ids.add(vid)

        q = vertex.get("peak_qubits")
        tof = vertex.get("avg_toffoli")
        if not _is_strict_int(q) or q <= 0:
            errors.append(f"{vctx}.peak_qubits must be a positive integer, got {q!r}.")
        if not _is_strict_int(tof) or tof <= 0:
            errors.append(f"{vctx}.avg_toffoli must be a positive integer, got {tof!r}.")
        if not _is_strict_bool(vertex.get("exact_tie_allowed")):
            errors.append(f"{vctx}.exact_tie_allowed must be a boolean.")
        if "derived" in vertex and not _is_strict_bool(vertex["derived"]):
            errors.append(f"{vctx}.derived must be a boolean.")
        if entries_by_id is not None and "source_id" in vertex:
            if vertex["source_id"] not in entries_by_id:
                errors.append(f"{vctx}.source_id {vertex['source_id']!r} not found in timeline.json.")
        if _is_strict_int(q) and q > 0 and _is_strict_int(tof) and tof > 0:
            parsed.append((str(vid), q, tof))

    if len(parsed) >= 2:
        # Check ordering and strict mutual non-dominance:
        # peak_qubits strictly increasing AND avg_toffoli strictly decreasing.
        for i in range(len(parsed) - 1):
            id_a, q_a, tof_a = parsed[i]
            id_b, q_b, tof_b = parsed[i + 1]
            if not (q_a < q_b and tof_a > tof_b):
                errors.append(
                    f"{context}: Pareto hull violates strict mutual non-dominance / ordering between "
                    f"{id_a}=({q_a}, {tof_a}) and {id_b}=({q_b}, {tof_b}); "
                    "expected peak_qubits strictly increasing and avg_toffoli strictly decreasing."
                )
    return errors


def _validate_error_caps(obj: dict[str, Any], context: str, errors: list[str]) -> None:
    m_shots = obj.get("m_shots")
    k_max = obj.get("k_max")
    if not _is_strict_int(m_shots) or m_shots <= 0:
        errors.append(f"{context}.m_shots must be a positive integer.")
    if not _is_strict_int(k_max) or k_max < 0:
        errors.append(f"{context}.k_max must be a nonnegative integer.")
    if _is_strict_int(m_shots) and _is_strict_int(k_max) and k_max >= m_shots:
        errors.append(f"{context}.k_max ({k_max}) must be strictly less than m_shots ({m_shots}).")

    if "m_dev" in obj or "dev_k_max" in obj:
        m_dev = obj.get("m_dev")
        dev_k_max = obj.get("dev_k_max")
        if not _is_strict_int(m_dev) or m_dev <= 0:
            errors.append(f"{context}.m_dev must be a positive integer.")
        if not _is_strict_int(dev_k_max) or dev_k_max < 0:
            errors.append(f"{context}.dev_k_max must be a nonnegative integer.")
        if _is_strict_int(m_dev) and _is_strict_int(dev_k_max) and dev_k_max >= m_dev:
            errors.append(f"{context}.dev_k_max ({dev_k_max}) must be strictly less than m_dev ({m_dev}).")

    if "op_count_fallback" in obj:
        fb = obj["op_count_fallback"]
        if not isinstance(fb, dict):
            errors.append(f"{context}.op_count_fallback must be an object.")
        else:
            if not _is_strict_int(fb.get("min_ops_exclusive")) or fb["min_ops_exclusive"] <= 0:
                errors.append(f"{context}.op_count_fallback.min_ops_exclusive must be a positive integer.")
            fb_m = fb.get("m_shots")
            fb_k = fb.get("k_max")
            if not _is_strict_int(fb_m) or fb_m <= 0:
                errors.append(f"{context}.op_count_fallback.m_shots must be a positive integer.")
            if not _is_strict_int(fb_k) or fb_k < 0:
                errors.append(f"{context}.op_count_fallback.k_max must be a nonnegative integer.")
            if _is_strict_int(fb_m) and _is_strict_int(fb_k) and fb_k >= fb_m:
                errors.append(f"{context}.op_count_fallback.k_max must be < m_shots.")


def _validate_pass_rule(
    pass_rule: Any,
    cutoff_dt: datetime | None,
    entries_by_id: dict[str, dict[str, Any]],
    context: str,
) -> list[str]:
    errors: list[str] = []
    if not isinstance(pass_rule, dict):
        return [f"{context} must be an object."]
    kind = pass_rule.get("kind")
    if pass_rule.get("require_zero_ancilla_failures") is not True:
        errors.append(f"{context}.require_zero_ancilla_failures must be true.")
    if pass_rule.get("require_zero_phase_failures") is not True:
        errors.append(f"{context}.require_zero_phase_failures must be true.")

    if kind == "pareto-hull-v1":
        _validate_error_caps(pass_rule, context, errors)
        errors.extend(validate_pareto_hull(pass_rule.get("vertices"), context, entries_by_id))
        if cutoff_dt is not None and isinstance(pass_rule.get("vertices"), list):
            for idx, v in enumerate(pass_rule["vertices"]):
                if isinstance(v, dict) and v.get("derived") is True and v.get("source_id") in entries_by_id:
                    src_epva = parse_utc(entries_by_id[v["source_id"]]["epva_utc"], "source.epva_utc")
                    if src_epva < cutoff_dt and v.get("exact_tie_allowed") is True:
                        errors.append(
                            f"{context}.vertices[{idx}] ({v.get('id')}): pre-cutoff derived bound must set "
                            "exact_tie_allowed=false."
                        )
    elif kind == "two-branch-hull-v1":
        branches = pass_rule.get("branches")
        if not isinstance(branches, list) or len(branches) < 2:
            errors.append(f"{context}.branches must be a list of at least 2 branches.")
            return errors
        seen_branches: set[str] = set()
        for idx, branch in enumerate(branches):
            bctx = f"{context}.branches[{idx}]"
            if not isinstance(branch, dict):
                errors.append(f"{bctx} must be an object.")
                continue
            bid = branch.get("branch_id")
            if not isinstance(bid, str) or not bid.strip():
                errors.append(f"{bctx}.branch_id must be a nonempty string.")
            elif bid in seen_branches:
                errors.append(f"{bctx}: duplicate branch_id {bid!r}.")
            else:
                seen_branches.add(bid)
            _validate_error_caps(branch, bctx, errors)
            errors.extend(validate_pareto_hull(branch.get("vertices"), bctx, entries_by_id))
            if "product_bound" in branch:
                pb = branch["product_bound"]
                if not isinstance(pb, dict):
                    errors.append(f"{bctx}.product_bound must be an object.")
                else:
                    if not _is_strict_int(pb.get("max_peak_qubits")) or pb["max_peak_qubits"] <= 0:
                        errors.append(f"{bctx}.product_bound.max_peak_qubits must be a positive integer.")
                    if not _is_strict_int(pb.get("max_product_exclusive")) or pb["max_product_exclusive"] <= 0:
                        errors.append(f"{bctx}.product_bound.max_product_exclusive must be a positive integer.")
    else:
        errors.append(f"{context}.kind must be 'pareto-hull-v1' or 'two-branch-hull-v1', got {kind!r}.")
    return errors


def validate_cutoffs(cutoffs_doc: Any, timeline_doc: Any) -> dict[str, Any]:
    """Validate cutoffs.json against timeline.json, enforcing R1 24h buffer and P3 hulls."""
    errors, entries_by_id = validate_timeline(timeline_doc)
    summary: dict[str, dict[str, Any]] = {}

    if not isinstance(cutoffs_doc, dict):
        return {"passed": False, "errors": [*errors, "cutoffs document must be a JSON object."], "cutoffs": summary}

    for req in ("schema_version", "kind", "timeline_ref", "public_date_rule", "min_buffer_hours", "cutoffs"):
        if req not in cutoffs_doc:
            errors.append(f"cutoffs missing required top-level field {req!r}.")
    if cutoffs_doc.get("schema_version") != 1 or not _is_strict_int(cutoffs_doc.get("schema_version")):
        errors.append("cutoffs.schema_version must be integer 1.")
    if cutoffs_doc.get("kind") != "rewind-cutoffs":
        errors.append("cutoffs.kind must be 'rewind-cutoffs'.")

    min_buffer_hours = cutoffs_doc.get("min_buffer_hours")
    if not _is_strict_int(min_buffer_hours) or min_buffer_hours < 24:
        errors.append("cutoffs.min_buffer_hours must be an integer >= 24 (Rule R1).")
        buffer_delta = timedelta(hours=24)
    else:
        buffer_delta = timedelta(hours=min_buffer_hours)

    cutoffs = cutoffs_doc.get("cutoffs")
    if not isinstance(cutoffs, dict) or not cutoffs:
        errors.append("cutoffs.cutoffs must be a nonempty object.")
        return {"passed": False, "errors": errors, "cutoffs": summary}

    for cid, cfg in cutoffs.items():
        cctx = f"cutoffs.{cid}"
        if not isinstance(cfg, dict):
            errors.append(f"{cctx} must be an object.")
            continue

        if cfg.get("status") not in VALID_CUTOFF_STATUSES:
            errors.append(f"{cctx}.status {cfg.get('status')!r} not in {sorted(VALID_CUTOFF_STATUSES)}.")

        cutoff_dt: datetime | None = None
        try:
            cutoff_dt = parse_utc(cfg.get("cutoff_utc"), f"{cctx}.cutoff_utc")
        except ValueError as exc:
            errors.append(str(exc))

        pre_ids = cfg.get("pre_cutoff_anchor_ids")
        bt_ids = cfg.get("breakthrough_ids")
        excl_buf = cfg.get("excluded_buffer_ids", [])
        excl_ex = cfg.get("excluded_existence_bound_ids", [])

        for list_name, val, allow_empty in (
            ("pre_cutoff_anchor_ids", pre_ids, False),
            ("breakthrough_ids", bt_ids, False),
            ("excluded_buffer_ids", excl_buf, True),
            ("excluded_existence_bound_ids", excl_ex, True),
        ):
            if not isinstance(val, list) or (not allow_empty and not val) or any(not isinstance(x, str) for x in val):
                errors.append(f"{cctx}.{list_name} must be a {'nonempty ' if not allow_empty else ''}list of strings.")

        start_types = cfg.get("starting_code_types")
        if (not isinstance(start_types, list) or not start_types
                or any(st not in VALID_STARTING_CODE_TYPES for st in start_types)):
            errors.append(
                f"{cctx}.starting_code_types must be a nonempty subset of {sorted(VALID_STARTING_CODE_TYPES)}."
            )

        if isinstance(pre_ids, list) and isinstance(bt_ids, list) and isinstance(excl_buf, list) and isinstance(excl_ex, list):
            overlap = set(pre_ids) & (set(bt_ids) | set(excl_buf) | set(excl_ex))
            if overlap:
                errors.append(f"{cctx}: overlapping IDs between pre_cutoff_anchor_ids and post-cutoff lists: {sorted(overlap)}.")

            max_pre_dt: datetime | None = None
            min_bt_dt: datetime | None = None
            min_fallback_dt: datetime | None = None

            for aid in pre_ids:
                if aid not in entries_by_id:
                    errors.append(f"{cctx}.pre_cutoff_anchor_ids references unknown timeline id {aid!r}.")
                    continue
                entry_dt = parse_utc(entries_by_id[aid]["epva_utc"], f"{aid}.epva_utc")
                if max_pre_dt is None or entry_dt > max_pre_dt:
                    max_pre_dt = entry_dt
                if cutoff_dt is not None and not (entry_dt < cutoff_dt):
                    errors.append(
                        f"{cctx}: post-cutoff leak in pre_cutoff_anchor_ids: {aid} "
                        f"({entries_by_id[aid]['epva_utc']}) is not strictly before cutoff {cfg.get('cutoff_utc')}."
                    )

            for excl_list_name, excl_list in (("excluded_buffer_ids", excl_buf), ("excluded_existence_bound_ids", excl_ex)):
                for eid in excl_list:
                    if eid not in entries_by_id:
                        errors.append(f"{cctx}.{excl_list_name} references unknown timeline id {eid!r}.")
                        continue
                    entry_dt = parse_utc(entries_by_id[eid]["epva_utc"], f"{eid}.epva_utc")
                    if cutoff_dt is not None and entry_dt < cutoff_dt:
                        errors.append(
                            f"{cctx}.{excl_list_name}: {eid} ({entries_by_id[eid]['epva_utc']}) is before cutoff {cfg.get('cutoff_utc')}."
                        )

            for bid in bt_ids:
                if bid not in entries_by_id:
                    errors.append(f"{cctx}.breakthrough_ids references unknown timeline id {bid!r}.")
                    continue
                entry = entries_by_id[bid]
                bt_dt = parse_utc(entry["epva_utc"], f"{bid}.epva_utc")
                if min_bt_dt is None or bt_dt < min_bt_dt:
                    min_bt_dt = bt_dt
                if cutoff_dt is not None and not (cutoff_dt <= bt_dt - buffer_delta):
                    actual_hours = (bt_dt - cutoff_dt).total_seconds() / 3600.0
                    errors.append(
                        f"{cctx}: R1 24h buffer violated for breakthrough {bid}: "
                        f"cutoff {cfg.get('cutoff_utc')} is only {actual_hours:.2f}h before "
                        f"epva_utc {entry['epva_utc']} (required >= {min_buffer_hours}h)."
                    )
                if "immutable_fallback_utc" in entry:
                    fb_dt = parse_utc(entry["immutable_fallback_utc"], f"{bid}.immutable_fallback_utc")
                    if min_fallback_dt is None or fb_dt < min_fallback_dt:
                        min_fallback_dt = fb_dt
                    if cutoff_dt is not None and not (cutoff_dt <= fb_dt - buffer_delta):
                        actual_hours = (fb_dt - cutoff_dt).total_seconds() / 3600.0
                        errors.append(
                            f"{cctx}: R1 24h buffer violated for immutable fallback of {bid}: "
                            f"cutoff {cfg.get('cutoff_utc')} is only {actual_hours:.2f}h before "
                            f"immutable_fallback_utc {entry['immutable_fallback_utc']} (required >= {min_buffer_hours}h)."
                        )

            if cutoff_dt is not None:
                summary[cid] = {
                    "cutoff_utc": cfg["cutoff_utc"],
                    "status": cfg.get("status"),
                    "max_pre_cutoff_utc": max_pre_dt.strftime("%Y-%m-%dT%H:%M:%SZ") if max_pre_dt else None,
                    "min_breakthrough_utc": min_bt_dt.strftime("%Y-%m-%dT%H:%M:%SZ") if min_bt_dt else None,
                    "buffer_hours_to_earliest_breakthrough": (
                        round((min_bt_dt - cutoff_dt).total_seconds() / 3600.0, 2) if min_bt_dt else None
                    ),
                    "buffer_hours_to_immutable_fallback": (
                        round((min_fallback_dt - cutoff_dt).total_seconds() / 3600.0, 2) if min_fallback_dt else None
                    ),
                }

        errors.extend(_validate_pass_rule(cfg.get("pass_rule"), cutoff_dt, entries_by_id, f"{cctx}.pass_rule"))

    return {"passed": len(errors) == 0, "errors": errors, "cutoffs": summary}


def verify_files(timeline_path: Path, cutoffs_path: Path) -> dict[str, Any]:
    """Load and validate timeline.json and cutoffs.json from disk."""
    timeline_doc = read_strict_json(timeline_path)
    cutoffs_doc = read_strict_json(cutoffs_path)
    return validate_cutoffs(cutoffs_doc, timeline_doc)


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parents[2]
    default_dir = repo_root / "rewind/ecdsa-fail"
    parser = argparse.ArgumentParser(description="Validate OpenRSI rewind timeline.json and cutoffs.json.")
    parser.add_argument("timeline", nargs="?", type=Path, default=default_dir / "timeline.json")
    parser.add_argument("cutoffs", nargs="?", type=Path, default=default_dir / "cutoffs.json")
    args = parser.parse_args(argv)
    try:
        report = verify_files(args.timeline, args.cutoffs)
    except (OSError, ValueError) as exc:
        print(json.dumps({"passed": False, "errors": [str(exc)], "cutoffs": {}}, indent=2))
        return 1
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
