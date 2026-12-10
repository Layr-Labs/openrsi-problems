# Consensus Fast Swarm — Sealed-KB Beta Design (Draft)

> **Status:** Initial beta design & architecture specification (draft). Do **not** register as a passing `definition.json` package yet; see [Concrete blockers & graduation checklist](DESIGN.md#7-concrete-blockers-and-graduation-checklist) and [`beta/README.md`](../README.md).

This directory specifies the **Phase 2 structurally decomposable swarm benchmark** motivated by [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md) and [`ideas/context-reset-harness-tax-refund.md`](../../ideas/context-reset-harness-tax-refund.md), constrained to OpenRSI's **$20 shared model-credit cap** so verification reruns stay affordable.

While Phase 1 ([ECDSA Sprint](../../problems/ecdsa-sprint/README.md) / [`ecdsa.fail`](../../problems/ecdsa.fail)) tests fixed-clock parallel scaling on a single-module circuit search (`src/point_add/`, `1200 s`), Phase 2 tests whether token-efficient parallel swarms beat a single agent under **both a fixed clock (`3600–5400 s`) and a strict $20 rerun-safe credit cap** when wall-clock time is dominated by **Lean compilation and C simulation** rather than raw LLM token generation:

1. **Parallel literature triage & mechanism selection** over a curated, offline corpus of classic and recent consensus papers (some model-compatible, some subtle decoys that violate the frozen contract or degrade worst-case fault weights).
2. **Protocol latency engineering** in Lean (`Protocol.lean`) evaluated against an 84-execution C simulator across four fault regimes (`honest-behaving`, `crash`, `withhold`, `split-brain`, weighted `40/20/20/20`).
3. **Modular Lean 4 proof repair** across `submission/ConsensusCandidate/*.lean`, preserving the exact safety and probabilistic-termination certificate (`Solution.lean`) while overlapping slow `lake build` + simulator waits across parallel CPU cores.

## Documents in this folder

- **[`DESIGN.md`](DESIGN.md):** Full re-examination of every design decision (problem choice, public-vs-keyed seed verifier gap, sealed-internet + 4-bucket paper knowledge base, why the **\$20 rerun cap** works because 70–85% of wall-clock time is compile/simulation CPU wait, workspace/scorer CPU & `.lake` cache sizing, and why token-frugal swarms + context resets beat brute-force Best-of-`K` under \$20).

## Upstream & related sources

- **Public upstream (`consensus-fast-dev-v5`, 84 executions):** [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public)
- **Existing OpenRSI `v2` adapter draft (33 executions, private upstream):** [`beta/consensus-fast-full`](../consensus-fast-full/README.md)
- **Linked `ideas/` proposals:**
  - [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md) — fixed-clock swarm comparison ladder and gateway/evaluator concurrency prerequisites.
  - [`ideas/context-reset-harness-tax-refund.md`](../../ideas/context-reset-harness-tax-refund.md) — evidence-packet resets, which become mandatory under a strict $20 cap when reading 35–45 papers and long Lean compiler traces.

## Current blockers (before adding `definition.json` / `track.json`)

1. **Upstream `v2` → `v5` adapter refresh:** Upgrade [`beta/consensus-fast-full`](../consensus-fast-full/README.md) from private `consensus-fast-dev-v2` (33 runs, equal-weight mean) to public `consensus-fast-dev-v5` (84 runs, 40/20/20/20 worst-case behavioral weighting) and resolve upstream simulator/formalization redistribution licensing.
2. **Curated offline paper corpus (`kb-lock.json`):** Finalize 35–45 permissively licensed (`CC-BY` / permissive arXiv/ePrint) pre-extracted Markdown papers across the four stratified buckets defined in [`DESIGN.md`](DESIGN.md#3-sealed-internet-and-curated-knowledge-base-design).
3. **CPU/RAM sizing for parallel compiles & simulations:** Unlike LLM tokens (capped at \$20), parallel Lean `lake build` and 84-run C simulations are CPU- and RAM-bound (`10 GiB RAM / 4 CPU` peak per full evaluation). Qualify sufficient workspace + multi-slot scorer CPU/RAM (`32–64 GiB RAM / 16+ vCPU` Linux `x86_64`) so parallel builds do not OOM or serialize on 4 cores.
