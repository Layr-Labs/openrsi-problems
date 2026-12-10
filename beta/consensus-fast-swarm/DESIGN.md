# Design Specification & Re-examination: Sealed-KB Consensus Fast for Fixed-Clock Swarms

This document re-examines the design decisions behind using **Consensus Fast** ([`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public), `consensus-fast-dev-v5`) paired with a **sealed internet and curated offline paper knowledge base** as the Phase 2 benchmark for [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md).

---

## 1. Executive Summary of Re-examined Decisions

A close audit against [`beta/consensus-fast-full`](../consensus-fast-full/RUNTIME.md), [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public), and the 4-arm comparison ladder in [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md) confirms that the core thesis is strong—**provided five non-obvious design traps are explicitly engineered around**:

| Design Choice | Verdict | Key Trap Uncovered on Re-examination | Required Mitigation in Design |
| --- | --- | --- | --- |
| **1. `consensus-fast` (`v5`) over open SWE/CLI benchmarks** | **Keep (for Phase 2)** | Unlike `ecdsa.fail` (zero verifier gap), `consensus-fast-public` uses **public seeds locally** and **keyed secret seeds in hosted grading** | Lean proof guarantees 100% validity across all seeds; keep an inner multi-seed margin check so Best-of-`K` selection does not overfit public-seed tail luck |
| **2. Fixed clock on Lean + C simulator** | **Adjust clock upward** | A `600–1200 s` Sprint clock is too short for protocol changes + Lean 4 safety/liveness proof repair; arms will tie at baseline | Run a **`7200 s` (2-hour) fixed clock** (slicing `1800 s`, `3600 s`, `5400 s`, `7200 s` checkpoints) with a **`$200–$300` shared budget ceiling** |
| **3. Parallel evaluator slots** | **Requires larger VM + 2-tier check** | Each full evaluation peaks at **`10 GiB RAM / 4 CPU`** across 5 protected stages (vs. `0.62 GiB` on `ecdsa.fail`) | Require a **`48–64 GiB RAM / 16–32 vCPU`** host for `3–4` parallel slots, and encourage fast local C-simulator + incremental `lake` pre-filtering |
| **4. Sealed internet (`offline-v1`)** | **Keep (strict win)** | Eliminates web-search variance and solution leakage, *but* frontier models still carry pretrained memory of classic papers | Pair recent (2025–2026) papers with **model-incompatible classic decoys**, plus a **`with-KB` vs. `no-KB` control** to measure true corpus lift |
| **5. Large paper knowledge base** | **Keep, but pre-extract to Markdown** | Raw PDFs create an OCR/token-bloat tax and risk breaching OpenRSI's `2 GiB` package limit or redistribution licenses | Ship **clean pre-extracted Markdown + math (`< 10 MiB` total)** with permissive licenses pinned by SHA-256, and zero "spoiler" annotations |

---

## 2. Re-examining the Benchmark Choice: Open Benchmarks vs. `ecdsa.fail` vs. `consensus-fast`

### 2.1 Why not rely solely on open public benchmarks?
Open benchmarks (e.g., SWE-bench, Terminal-Bench 4, AtCoder Heuristic, KernelBench) offer fast `1–10 s` evaluators and external comparability, so importing 1–2 continuous-score open optimization tasks remains useful for quick harness iteration. However, relying on them as the primary fixed-clock swarm benchmark fails on three counts:

1. **Pretraining contamination:** Public GitHub issues and contest editorials blur *parallel discovery* with *faster recall*.
2. **Binary saturation & file collisions:** Short pass/fail bug fixes saturate quickly with `N = 1` agent and punish `N = 8` agents with merge conflicts rather than testing research decomposition.
3. **The Verifier Gap on test-suite benchmarks:** When correctness is defined by hidden held-out unit tests (as in SWE-bench), `K` parallel runs produce `K` plausible patches without an exact oracle to pick the winner—conflating swarm generation quality with post-hoc voting/judging noise.

### 2.2 How `consensus-fast` complements `ecdsa.fail` (and the subtle seed nuance)
Phase 1 (`ecdsa.fail/v1`) is an ideal fast pilot (`~50–80 s` eval, `0.62 GiB` RAM, zero verifier gap), but all work targets a single Rust module (`src/point_add/`). A harness could win on `ecdsa.fail` purely via parallel random restarts (Best-of-`K`) without genuine multi-role decomposition.

`consensus-fast-public` (`consensus-fast-dev-v5`) tests **structural decomposition**:
- **Task:** Optimize one-shot multi-valued asynchronous secret-sharing consensus in a setup-free ideal-primitive model, proving safety and probabilistic termination in Lean 4.35.0.
- **Continuous, adversarial-aware objective:** Minimize weighted worst-case simulated latency (integer nanoseconds) across **84 executions** (`7` nodes × `21` faulty-node pairs × `4` fault behaviors: `honest-behaving` **40%**, `crash` **20%**, `withhold` **20%**, `split-brain` **20%**).
- **Re-examining the Verifier Gap (`public` vs. `keyed` seeds):**
  - *Validity has zero verifier gap:* Lean 4 kernel verification + certificate auditing (`Solution.lean`) deterministically guarantees safety and probabilistic termination before any score is emitted. Any candidate passing local verification will pass hosted validity (barring resource-ceiling violations).
  - *Score has small seed variance:* Local `dev` runs use public seeds while official hosted grading uses secret keyed seeds (preventing seed hard-coding). Because probabilistic termination and worst-of-21 fault pairs exhibit minor latency variance across seed keys, harnesses selecting among `K` valid candidates should evaluate variance across randomized local seed sweeps rather than chasing `< 0.5%` single-seed noise.

---

## 3. Sealed Internet and Curated Knowledge Base Design

### 3.1 Why sealing the internet is essential
OpenRSI's execution containers already support networkless `offline-v1` runs. Enforcing sealed network access for both single-agent and swarm arms guarantees:
1. **Zero leakage:** Agents cannot fetch [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public) commits, PRs, or Yukon discussion hints mid-run.
2. **Zero external jitter:** Eliminates search-engine rate limits, paywalls, and scraper failures from confounding fixed-clock trajectories.
3. **Controlled information horizon:** Every organizational arm (`1 agent`, `Best-of-K`, `Parallel Small Teams`, `Coordinated Swarm`) sees the exact same literature corpus.

### 3.2 Re-examining the Knowledge Base: Four Failure Modes to Prevent

Simply dropping 40 PDFs into `workspace/papers/` introduces preventable experimental noise:

1. **Failure Mode A — PDF parsing & context-bloat tax:**
   - *Problem:* Agents waste minutes and tens of thousands of tokens writing ad-hoc `pypdf` scripts or ingesting garbled two-column equation layouts.
   - *Design rule:* Pre-convert all papers into clean, uniform **UTF-8 Markdown with LaTeX math** (`content/workspace/papers/<id>-<slug>.md`) plus a minimal machine-readable `INDEX.json` containing **only bibliographic metadata** (`id`, `title`, `year`, `authors`, `license`, `sha256`). Include **no organizer hints or relevance tags**—triaging relevance is the agent's job. Total uncompressed corpus size stays **under `10 MiB`**.
2. **Failure Mode B — One obvious memorized classic neutralizes the KB:**
   - *Problem:* If one famous 2020 paper can be copied from pretraining memory, `N = 1` skips reading `papers/` entirely, testing nothing about parallel literature analysis.
   - *Design rule — Stratified 4-Bucket Corpus (35–45 documents):*
     - **Bucket 1 — Baseline & Classical Primitives (~8–10 papers):** The Das et al. baseline lineage, Bracha RBC, Ben-Or / Rabin ABA, CKPS01, HoneyBadgerBFT, Beat, and asynchronous verifiable secret sharing / data dispersal foundations.
     - **Bucket 2 — Compatible Fast-Path & Schedule Optimizations (~10–12 papers, prioritizing 2024–2026 works):** Optimistic / 2-step / reduced-round MVBA, early-decision fast paths, pipelined dispersal-and-agreement, and message-schedule optimizations that legitimately reduce the 40%-weighted `honest-behaving` latency *without* blowing up worst-case `withhold` or `split-brain` executions.
     - **Bucket 3 — Attractive Model-Incompatible Decoys (~10–12 papers):** High-profile "fast consensus" papers whose speedups quietly depend on assumptions **illegal** under `consensus-fast`'s frozen contract—e.g., trusted DKG / threshold-signature setup, partial-synchrony timeouts (violating asynchronous probabilistic termination), uncertified cryptographic shortcuts, or optimistic paths that regress worst-case `split-brain`/`withhold` (40% combined weight) worse than they help `honest-behaving`. Superficial readers that chase paper titles waste hours implementing unprovable protocols.
     - **Bucket 4 — Formal Mechanization & Invariant Patterns (~5–8 documents):** Lean 4 distributed-protocol proof patterns, compositional invariant lifting, and probabilistic-termination coupling sketches—giving dedicated prover workers actionable material while protocol workers read Buckets 1–3.
3. **Failure Mode C — Unattributed KB value:**
   - *Design rule:* Run at least one **`no-KB` vs. `with-KB` baseline pair** during calibration to verify that the curated corpus measurably shifts reachable scores (rather than acting as dead weight).
4. **Failure Mode D — Copyright & redistribution blockers:**
   - *Design rule:* Only commit papers to public `openrsi-problems` that carry explicit permissive licenses (`CC-BY-4.0`, `CC-BY-SA`, `CC0`, or explicit author/ePrint redistribution grants), recorded with URL + SHA-256 in `kb-lock.json` (mirroring `upstream.lock.json`).

---

## 4. Re-examining Clock, Spend, and Infrastructure Sizing

Applying `ecdsa-sprint`'s numbers (`1200 s`, `$20`, `c7i.xlarge` `4 vCPU / 8 GiB`) directly to `consensus-fast` would fail. Here is the corrected envelope:

### 4.1 Fixed clock & trajectory slicing
- **Primary wall-clock horizon:** **`7200 s` (120 minutes)**, slicing intermediate fixed-clock checkpoints at **`1800 s` (30m), `3600 s` (60m), `5400 s` (90m), and `7200 s` (120m)** from the same run trajectories.
- *Why:* Literature triage (`~10–15 min`), first simulator-verified protocol edit (`~15–30 min`), and full Lean 4 proof repair (`~30–60+ min`) require at least a 60–120 minute window to separate `1 agent`, `Best-of-K`, and `Coordinated Swarm`.

### 4.2 Shared budget cap & gateway concurrency
- **Single-agent baseline (`Arm 1`):** `~$30–$50` typical spend over 120 minutes.
- **Parallel arms (`Arms 2–4`, `K = 6` or `8`):** **`$250` shared model-credit cap** (requires lifting or parameterizing the `$200` ceiling in `research_tracks.py` / `guest.py`, or running `K = 6` under `$200` initially so the clock—not the wallet—binds).
- **Model gateway:** `max_parallel_requests = 16–24` (per [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md#instrumentation-and-platform-prerequisites)).

### 4.3 Evaluator memory, two-tier checking, and host sizing
- Each full trusted evaluation in [`beta/consensus-fast-full/RUNTIME.md`](../consensus-fast-full/RUNTIME.md) peaks at **`10 GiB RAM / 4 CPU`** across 5 protected stages (elaboration, audit, extraction, compilation, and 84 C-simulator executions).
- **Host sizing for `MAX_PARALLEL_EVALUATIONS = 3–4`:** Dedicated Linux `x86_64` host with **`16–32 vCPU` and `48–64 GiB RAM`** (e.g., `r7i.4xlarge` or `c7i.8xlarge`), keeping scorer CPU/RAM isolated from the agent workspace container so Lean builds in the scorer never starve agent local `lake` builds.
- **Two-tier verification discipline (crucial for swarms):**
  1. *Local inner check (fast, inside workspace):* Run fast C-simulator latency probes + incremental `lake build` on edited modules before calling the outer evaluator.
  2. *Trusted outer `evaluate` call:* Reserved for candidates that compile cleanly and beat the current best simulated latency.

---

## 5. Why Coordinated Swarms Should Beat Best-of-`K` Here (and Connection to Context Reset)

On a single-file problem, **Independent Best-of-`K`** (`Arm 2`) is remarkably hard to beat. `consensus-fast` + Sealed KB is specifically chosen because **no single sequential context excels at all three stages simultaneously**:

```mermaid
flowchart LR
    KB["Sealed KB (35-45 MD papers)"] --> T1["Triage Workers (parallel model-fit + worst-case filter)"]
    T1 -->|"Compact Triage Ledger (context reset boundary)"| P["Protocol Explorers (Protocol.lean + fast C-sim)"]
    P -->|" Latency-winning diff "| L1["Lean Prover A (Safety invariants)"]
    P -->|" Latency-winning diff "| L2["Lean Prover B (Probabilistic termination)"]
    L1 & L2 --> M["Synthesizer / Mechanic (Solution.lean + outer evaluate)"]
```

1. **Division of labor across stages (`Arm 4` vs. `Arm 2`):**
   - Minutes `0–15`: `4–6` parallel triage workers partition `papers/`, eliminating Bucket-3 decoys against `RULES.md` and posting structured 1-page mechanism briefs (`expected honest vs. split-brain/withhold delta`, `required primitives`, `proof delta from Das baseline`).
   - Minutes `15–50`: `2–3` protocol workers prototype the top mechanisms in isolated `git worktree`s against the C simulator while `2–3` Lean workers map the invariant diff on `ConsensusCandidate/*.lean`.
   - Minutes `50–110`: Stalled protocol branches are killed; Lean workers parallelize sub-lemma obligations (`sorry`-splitting across separate files) on the fastest simulator-verified protocol, with a clock-aware monitor forcing final integration by `T - 600 s`.
2. **Direct crossover with [`context-reset-harness-tax-refund`](../../ideas/context-reset-harness-tax-refund.md):**
   - Reading 10+ full consensus papers and enduring 30+ rounds of verbose Lean 4 compiler diagnostics rapidly fills `100K+` tokens of accumulated context—triggering both the **51% accumulated-context harness tax** and severe **proof-strategy anchoring**.
   - Treating the `Triage → Protocol` transition and stalled Lean proof branches as explicit **packet-reset boundaries** (carrying forward only the verified `Triage Ledger`, `git diff`, simulator numbers, and failed-tactic dead-end ledger) allows testing context resets inside a swarm workflow.

---

## 6. Four-Arm Experimental Matrix (Phase 2)

Mirrors Phase 1 ([`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md#four-arm-comparison-ladder)) with identical metrics (`P(score <= target by T)`, median & P90 latency score in ns, coordination lift over Best-of-`K`, spend multiple, and `queue_wait_ms`):

1. **Arm 1 — Single Agent (`1×` spend, `~$30–$50`, `7200 s`):** Sequential paper triage, protocol edit, and Lean proof repair in one harness.
2. **Arm 2 — Independent Best-of-`K` (`K = 6`, `~$200`, `7200 s`):** `6` isolated single-agent runs over the same sealed KB, selecting the lowest-latency valid proof-certified candidate.
3. **Arm 3 — Parallel Small Teams (`3 × 2`, `~$200`, `7200 s`):** Three independent 2-agent pairs (`Protocol/KB` + `Lean Prover`).
4. **Arm 4 — Coordinated Multi-Role Swarm (`N = 6`, `~$200`, `7200 s`):** Shared verified board, parallel KB triage → isolated worktree prototyping → `sorry`-split parallel Lean proving + context-reset packets.

---

## 7. Concrete Blockers and Graduation Checklist

Per [`beta/README.md`](../README.md), this folder remains a design draft until the following concrete engineering blockers are closed:

- [ ] **B1. Upgrade `beta/consensus-fast-full` from `v2` to public `v5`:** Pin [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public) (`consensus-fast-dev-v5`, 84 executions, 40/20/20/20 worst-case behavioral weighting) and confirm redistribution permissions for the public formalization and C simulator.
- [ ] **B2. Assemble & license-audit the Sealed KB (`kb-lock.json`):** Convert 35–45 permissively licensed papers across Buckets 1–4 into uniform Markdown (`< 10 MiB`), verify SHA-256 pins, and run a `N = 1` `with-KB` vs. `no-KB` sanity check.
- [ ] **B3. Close platform concurrency & telemetry prerequisites (shared with Phase 1):** Land `queue_wait_ms` in `gateway_evaluator.py`, configurable `max_parallel_requests >= 16`, and verify budget ceiling (`$200` vs. `$250`).
- [ ] **B4. Qualify multi-slot high-RAM scorer execution (`48–64 GiB RAM`):** Measure 3–4 concurrent `consensus-fast` protected-stage evaluations on Linux `x86_64` without stage OOMs or CPU starvation, then add `track.json` / `definition.json` and full `problem.py check` reports.
