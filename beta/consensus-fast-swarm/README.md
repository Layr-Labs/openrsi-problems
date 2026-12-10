# Consensus Fast Swarm — Sealed-KB Beta Design (Draft)

> **Status:** Initial beta design & architecture specification (draft). Do **not** register as a passing `definition.json` package yet; see [Concrete blockers & graduation checklist](DESIGN.md#7-concrete-blockers-and-graduation-checklist) and [`beta/README.md`](../README.md).

This directory specifies the **Phase 2 structurally decomposable swarm benchmark** motivated by [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md) (and paired with [`ideas/context-reset-harness-tax-refund.md`](../../ideas/context-reset-harness-tax-refund.md)).

While Phase 1 ([ECDSA Sprint](../../problems/ecdsa-sprint/README.md) / [`ecdsa.fail`](../../problems/ecdsa.fail)) tests fixed-clock parallel scaling on a fast, single-module circuit search (`src/point_add/`, `1200 s`), Phase 2 tests whether parallel agent organizations outperform single agents and independent Best-of-`K` when a problem requires **three distinct, decomposable forms of research work under sealed network access**:

1. **Parallel literature triage & mechanism selection** over a curated, offline corpus of classic and recent consensus papers (some model-compatible, some subtle decoys that violate the frozen contract or degrade worst-case fault weights).
2. **Protocol latency engineering** in Lean (`Protocol.lean`) evaluated against an 84-execution C simulator across four fault regimes (`honest-behaving`, `crash`, `withhold`, `split-brain`, weighted `40/20/20/20`).
3. **Modular Lean 4 proof repair** across `submission/ConsensusCandidate/*.lean`, preserving the exact safety and probabilistic-termination certificate (`Solution.lean`).

## Documents in this folder

- **[`DESIGN.md`](DESIGN.md):** Full re-examination of every design decision (problem choice, public-vs-keyed seed verifier gap, sealed-internet + 4-bucket paper knowledge base, clock/budget sizing, `10 GiB`/slot parallel evaluator architecture, 4-arm swarm protocol, and context-reset synergy).

## Upstream & related sources

- **Public upstream (`consensus-fast-dev-v5`, 84 executions):** [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public)
- **Existing OpenRSI `v2` adapter draft (33 executions, private upstream):** [`beta/consensus-fast-full`](../consensus-fast-full/README.md)
- **Linked `ideas/` proposals:**
  - [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md) — 4-arm comparison ladder (`1 agent` → `Best-of-K` → `Parallel Small Teams` → `Coordinated Swarm`) and gateway/evaluator concurrency prerequisites.
  - [`ideas/context-reset-harness-tax-refund.md`](../../ideas/context-reset-harness-tax-refund.md) — evidence-packet resets after high-context paper triage and failed Lean proof branches.

## Current blockers (before adding `definition.json` / `track.json`)

1. **Upstream `v2` → `v5` adapter refresh:** Upgrade [`beta/consensus-fast-full`](../consensus-fast-full/README.md) from private `consensus-fast-dev-v2` (33 runs, equal-weight mean) to public `consensus-fast-dev-v5` (84 runs, 40/20/20/20 worst-case behavioral weighting) and resolve upstream simulator/formalization redistribution licensing.
2. **Curated offline paper corpus (`kb-lock.json`):** Finalize 30–50 permissively licensed (`CC-BY` / permissive arXiv/ePrint) pre-extracted Markdown papers across the four stratified buckets defined in [`DESIGN.md`](DESIGN.md#3-sealed-internet-and-curated-knowledge-base-design).
3. **High-memory parallel scorer host:** Provision and qualify a `32–64 GiB RAM / 16–32 vCPU` Linux `x86_64` (or qualified native `arm64`) execution host capable of running `3–4` concurrent `10 GiB` protected-stage evaluations alongside `max_parallel_requests >= 16` and `queue_wait_ms` telemetry.
