"""Offline validation and structural profiling tools for OpenRSI rewind tracks."""

from .kb_leak_check import (
    check_gate_l1_temporal,
    check_gate_l3_lexical,
    check_gate_l4_isolation,
    check_gate_l5_diff_invariance,
    run_leak_checks,
)
from .opstream_profiler import (
    StreamingOpProfiler,
    classify_profile,
    profile_and_classify_bin,
    profile_kmx,
    profile_ops_bin,
    profile_ops_iter,
)
from .timeline_verify import (
    parse_utc,
    validate_cutoffs,
    validate_pareto_hull,
    validate_timeline,
    verify_files,
)

__all__ = [
    "StreamingOpProfiler",
    "check_gate_l1_temporal",
    "check_gate_l3_lexical",
    "check_gate_l4_isolation",
    "check_gate_l5_diff_invariance",
    "classify_profile",
    "parse_utc",
    "profile_and_classify_bin",
    "profile_kmx",
    "profile_ops_bin",
    "profile_ops_iter",
    "run_leak_checks",
    "validate_cutoffs",
    "validate_pareto_hull",
    "validate_timeline",
    "verify_files",
]
