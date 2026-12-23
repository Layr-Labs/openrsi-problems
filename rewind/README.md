# OpenRSI Rewind Timeline & Cutoff Metadata

This directory stores versioned, machine-readable historical timelines and frozen
cutoff specifications for OpenRSI rewind evaluations.

## Why `rewind/` Lives Outside `problems/<id>/` and `beta/<id>/`

Problem source validation (`script/problem.py`) digests every file inside a
problem directory (`problems/<id>/` or `beta/<id>/`) into `source_sha256`.
Keeping rewind timelines, cutoff anchor specifications, and post-cutoff reference
records under top-level `rewind/`:

1. Preserves existing problem source digests and pinned execution package
   contracts (`packages/ecdsa.fail/package-dev-v1`) byte-for-byte.
2. Prevents post-cutoff literature, commit hashes, or target pass thresholds from
   ever entering a mounted problem bundle.

## Public-Date Rule (`R1` — EPVA UTC + 24h Buffer)

Every literature or leaderboard artifact is dated by its **Earliest Public
Verifiable Artifact (EPVA)** timestamp in UTC:

```text
t_EPVA = min(
  t_arXiv_v1,
  t_ePrint_v1,
  t_public_repo_commit,
  t_public_PR_or_leaderboard,
  t_public_talk_or_blog,
)
```

Every frozen cutoff `t_c` MUST satisfy the monotonic 24-hour buffer invariant:

```text
max_{x in pre_cutoff_KB} t_EPVA(x) < t_c <= t_EPVA(breakthrough) - 24h
```

Where mutable hosts (for example, a Git repository created before an arXiv
submission) establish `t_EPVA`, timeline entries also record an immutable
fallback timestamp (such as `arXiv` v1 submission UTC) and verify that `t_c`
satisfies the 24-hour buffer against **both** anchors. Contamination audits
additionally track `t_broad_utc` (daily announcement / broad dissemination).

## Metric Regimes & Notation Invariant

Quantum elliptic-curve discrete logarithm (ECDLP) literature reports numbers
across distinct resource regimes that MUST NOT be mixed directly:

- **`PA-Core`**: Single mixed affine secp256k1 point-addition arithmetic core
  (classical `(offset_x, offset_y)`, quantum `(target_x, target_y)`), measured by
  `avg_toffoli` (mean executed `CCX` + `CCZ` gates) and `peak_qubits` (`Q`).
- **`PA-Win (w=16)`**: Single quantum-addressed windowed point addition, adding
  `+16` qubits and `+3 * 2^16 = 196,608` lookup Toffolis over `PA-Core`.
- **`Full-Shor`**: Complete 256-bit ECDLP scalar-multiplication estimate.
- **`Primitive` / `Benchmark` / `Survey`**: Subroutines, challenge ladders, or
  survey/ablation papers.

**Strict notation invariant:** Toffoli / `CCX` / `CCZ` / Gidney `AND` counts are
always written as `Tof` or `avg_toffoli` (never bare `T`, which is reserved
strictly for single-qubit `T`-gates such as in Häner et al., `ePrint 2020/077`).
Google's per-PA core bounds from `arXiv:2603.28846v2` are explicitly labeled
`DERIVED` (computed from full-Shor bounds via Appendix A `w = 16` subtraction).

## Frozen Cutoffs (`rewind/ecdsa-fail/cutoffs.json`)

| Cutoff | UTC Timestamp | Role | Prior SOTA Anchor | Breakthrough(s) Tested | Pass Rule |
| --- | --- | --- | --- | --- | --- |
| `C1` | `2026-05-29T00:00:00Z` | Primary | Open lit (`Litinski 2306.08585`, `CFS 2026/280`, `Luo-1 2604.02311`) + undisclosed Google `arXiv:2603.28846v2` DERIVED bounds (`<= 1,175q / 2.70M Tof`, `<= 1,425q / 2.10M Tof`) | Schrottenloher Dialog-EEA (`arXiv:2606.02235v1`, Inria GitLab `2026-05-31T10:45:38Z`) | 4-vertex `pareto-hull-v1` (`k_max=31 / 100,000`, `dev_k_max=2 / 1,024`) |
| `C3b` | `2026-10-06T00:00:00Z` | Secondary | `GCD Skywalk` PR #493/#494 (`1,172q x 945,335 Tof = 1.108B`) | Branch 1: `Leapfrog` PR #500 (`1,243q x 804,160 Tof`); Branch 2: `Divsteps` `arXiv:2610.22367v1` (`935q x 4.0M Tof`) | 2-branch `two-branch-hull-v1` (Branch 1 `k_max=190`, `dev_k_max=5`; Branch 2 `k_max=31`, `dev_k_max=2`) |
| `C0` | `2026-03-29T23:59:59Z` | Optional Ablation | Open lit only (excludes Google `arXiv:2603.28846v1`) | Schrottenloher Dialog-EEA (measures `2603.28846` existence-bound lift) | Same 4-vertex `C1` hull |

## Offline Verification Tools (`tools/rewind/`)

Rewind validation utilities live under `tools/rewind/` (outside top-level
`script/*.py` so adding standalone utilities does not churn existing authoring
tool hashes):

- `tools/rewind/timeline_verify.py`: Verifies `timeline.json` and `cutoffs.json`
  schemas, UTC ISO-8601 timestamps, the R1 24-hour EPVA buffer invariant, and
  P3 Pareto-hull well-formedness.
- `tools/rewind/kb_leak_check.py`: Deterministic Gates L1/L3/L4/L5 leak checker
  for dated KB manifests, candidate task directories, filesystem isolation, and
  cross-condition diff-invariance.
- `tools/rewind/opstream_profiler.py`: Single-pass streaming `O(Q)` structural
  `Op`-stream profiler and `ecdsa-taxonomy-v1.0` classifier (`B1`–`B9` + hybrids).
