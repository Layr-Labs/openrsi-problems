# Design Specification & Re-examination: Sealed-KB Consensus Fast Under a \$20 Rerun-Safe Cap

This document re-examines the design decisions behind using **Consensus Fast** ([`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public), `consensus-fast-dev-v5`) paired with a **sealed internet and curated offline paper knowledge base** as a Phase 2 fixed-clock swarm benchmark—specifically subject to OpenRSI's operational constraint that **every run must stay within a \$20 shared model-credit cap** so verification reruns remain affordable.

---

## 1. Executive Summary of Re-examined Decisions

Auditing [`beta/consensus-fast-full`](../consensus-fast-full/RUNTIME.md), [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public), [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md), and [`ideas/context-reset-harness-tax-refund.md`](../../ideas/context-reset-harness-tax-refund.md) surfaces **six critical design insights**:

| Design Choice | Verdict | Key Finding on Re-examination | Resulting Design Decision |
| --- | --- | --- | --- |
| **1. Keep the \$20 shared credit cap (rerun ceiling)** | **Feasible — and actually sharpens the test** | In `consensus-fast`, **70–85% of wall-clock time is Lean compilation (`lake build`) and C simulation (\$0/min LLM spend)**, not back-to-back LLM calls | Keep `max_model_credits: 20` unchanged. `N = 1` spends only ~\$4–\$8 in 60–90 min (CPU-wait-bound), leaving ~2.5–4× spend headroom inside \$20 for a token-frugal swarm |
| **2. Real bottleneck: Workspace/Scorer CPU & RAM, not LLM dollars** | **Shift budget from LLM credits to VM cores/RAM** | Spawning 4 agents that run `lake build` + C simulations concurrently inside a `4 CPU / 4 GiB` container will OOM or thrash 4× slower | Allocate higher CPU/RAM to workspace & scorer (`16+ vCPU / 32–64 GiB RAM` Linux `x86_64`) and share incremental `.lake/build` caches across worktrees |
| **3. Fixed clock horizon** | **Set to `3600–5400 s` (60–90 min)** | `1200 s` (20 min) is too short for protocol edits + Lean 4 safety/liveness proof repair (`1` vs. `N` would tie at baseline), while 60–90 min fits easily inside \$20 due to compile waits | Run a **`5400 s` (90 min) or `3600 s` (60 min) fixed clock**, slicing `15 / 30 / 45 / 60 / 90 min` checkpoints from the same trajectories |
| **4. `consensus-fast` (`v5`) vs. open SWE/CLI benchmarks** | **Keep (for Phase 2)** | `consensus-fast-public` uses **public seeds locally** and **keyed secret seeds in hosted grading** | Lean 4 kernel checking guarantees **zero validity gap**; multi-seed local sweeps prevent overfitting single-seed latency noise |
| **5. Sealed internet (`offline-v1`)** | **Keep (strict win)** | Eliminates web jitter and solution leakage, *but* frontier models carry pretrained memory of older papers | Mix **2024–2026 fast-path papers** with **attractive model-incompatible classic decoys**, plus a `with-KB` vs. `no-KB` calibration check |
| **6. Large paper knowledge base under a \$20 cap** | **Pre-extract to Markdown (`< 10 MiB`)** | Raw PDFs waste dollars on OCR/layout noise, and dragging 40 papers in context blows the \$20 cap via accumulated-context tax | Ship clean **UTF-8 Markdown + math**, incentivizing **tiered cheap-model triage + context-reset handoff packets** |

---

## 2. Why the \$20 Cap Works Here (Compile/Simulation Duty-Cycle Math)

In fast-feedback text/coding loops, a single frontier agent can fire 3–5 turns per minute (`~$0.50–$1.50/min`), exhausting \$20 in 15–25 minutes if multiplied across a swarm. **`consensus-fast` has a fundamentally different duty cycle:**

1. **Wall-clock time is dominated by Lean elaboration and C simulation (`$0` LLM spend):**
   - After an agent edits 30–80 lines of `Protocol.lean` or a proof module under `ConsensusCandidate/`, it waits **1–3+ minutes** on `lake build`, C extraction/compilation, and 84 C-simulator executions.
   - Over a 60–90 minute run, a single sequential agent typically executes only **25–45 LLM turns** (~`$4–$8` total with prompt caching)—leaving more than half of the \$20 cap unspent when the clock expires because it was blocked waiting on serial compiles and simulations.
2. **Upfront KB triage is cheap if done cleanly:**
   - 35–45 pre-extracted Markdown papers total roughly `400K–600K` tokens across the entire corpus.
   - Reading the entire corpus **once** across parallel triage workers costs `~$1.50–$2.50` with a frontier model—or **`< $0.40` total** if the harness routes initial paper screening to a fast/lightweight tier model!
3. **Why \$20 makes the swarm comparison *more* interesting, not less:**
   - Under an unconstrained \$200 budget, dumb brute-force **Best-of-`8`** (running 8 bloated frontier sessions in parallel) can win by sheer spend.
   - Under a **strict \$20 shared cap + fixed clock**, naive Best-of-`8` burns through \$20 early and stalls—rewarding **genuine swarm engineering**:
     - **Asynchronous CPU pipelining:** While Worker A's Lean proof compiles (spending \$0), Worker B tests a protocol schedule tweak in the C simulator and Worker C drafts a helper lemma.
     - **Tiered model routing:** Cheap/fast workers handle initial KB filtering and routine Lean syntax/import fixes; frontier-model credits are reserved for protocol architecture and hard safety/liveness lemmas.
     - **Context-reset discipline ([`context-reset-harness-tax-refund`](../../ideas/context-reset-harness-tax-refund.md)):** Dropping raw paper text and stale compiler logs via compact handoff packets prevents the 51% accumulated-context tax from eating the \$20 budget.

---

## 3. Sealed Internet and Curated Knowledge Base Design

### 3.1 Why sealing the internet is essential
OpenRSI's execution containers already enforce networkless `offline-v1` runs. Sealing the internet guarantees:
- **Zero leakage** of [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public) commits, PRs, or Yukon discussions.
- **Zero web-search jitter** confounding fixed-clock latency curves.
- **Identical information horizon** across single-agent and swarm runs.

### 3.2 Preventing the Four Knowledge-Base Failure Modes

1. **No PDF-parsing tax:**
   Convert all papers ahead of time into uniform **UTF-8 Markdown with LaTeX math** (`content/workspace/papers/<id>-<slug>.md`, `< 10 MiB` total) plus a flat `INDEX.json` (`id`, `title`, `year`, `authors`, `license`, `sha256`—**no relevance tags or organizer hints**).
2. **Stratified 4-Bucket Corpus (35–45 papers) to defeat pretraining recall:**
   - **Bucket 1 — Baseline & Classical Foundations (~8–10 papers):** The Das et al. starter lineage, Bracha RBC, Ben-Or / Rabin ABA, CKPS01, HoneyBadgerBFT, Beat, and asynchronous secret-sharing / dispersal primitives.
   - **Bucket 2 — Compatible Fast-Path & Schedule Optimizations (~10–12 papers, emphasizing 2024–2026 works):** Optimistic / 2-step MVBA, early-decision fast lanes, and pipelined dispersal/agreement tricks that cut the 40%-weighted `honest-behaving` latency *without* blowing up worst-case `withhold` or `split-brain` latency.
   - **Bucket 3 — Attractive Model-Incompatible Decoys (~10–12 papers):** Well-known "low-latency BFT" papers whose speedups quietly rely on **forbidden assumptions** under `consensus-fast`'s frozen contract—e.g., trusted DKG / threshold-signature setup, partial-synchrony timeouts (violating asynchronous probabilistic termination), or optimistic shortcuts that degrade worst-case `withhold` / `split-brain` (`20% + 20% = 40%` score weight) more than they save on `honest-behaving`.
   - **Bucket 4 — Lean 4 Mechanization & Invariant Patterns (~5–8 notes/papers):** Compositional distributed-invariant patterns and probabilistic-termination proof idioms in Lean 4, giving prover workers targeted material while protocol workers triage Buckets 1–3.
3. **Calibration control (`with-KB` vs. `no-KB`):**
   Verify during problem calibration that access to the KB measurably improves reachable latency scores within `3600–5400 s` and `$20`.
4. **Permissive licensing gate (`kb-lock.json`):**
   Include only papers with explicit redistribution rights (`CC-BY-4.0`, `CC-BY-SA`, `CC0`, or explicit ePrint/author grants), pinned by URL and SHA-256.

---

## 4. Re-examining the Real Bottleneck: Compile/Simulation Compute & Cache Sharing

Because wall-clock time is dominated by **Lean 4 compilation and 84-scenario C simulation**, hardware sizing—not LLM credits—determines whether parallel agents actually run in parallel:

### 4.1 Avoiding workspace CPU/RAM collapse
- OpenRSI's default Sprint agent container (`4 CPU / 4 GiB`) cannot run 3–4 concurrent `lake build` processes (a single full Consensus + Mathlib stage peaks up to `10 GiB RAM / 4 CPU`, per [`beta/consensus-fast-full/RUNTIME.md`](../consensus-fast-full/RUNTIME.md)).
- **Workspace container requirement:** Allocate **`12–16 vCPU` and `24–32 GiB RAM`** to the participant workspace container so 3–4 parallel agent worktrees can run incremental `lake build` and local C-simulator smoke checks concurrently without OOMing or serializing on CPU.
- **Shared `.lake` build cache recommendation:** Harnesses creating `git worktree`s should share prebuilt dependency `.olean` caches (rebuilding only modified `ConsensusCandidate/*.lean` modules) and run **fast single-scenario C-simulator checks** before triggering all 84 scenarios.

### 4.2 Multi-slot trusted evaluator sizing
- **Outer scorer host:** Provision `MAX_PARALLEL_EVALUATIONS = 3` (each protected stage capped at `10 GiB RAM / 4 CPU`) on a dedicated Linux `x86_64` host (`32–48 GiB+ RAM`, `16+ vCPU` isolated from the workspace container), with `queue_wait_ms` logged on `evaluation.completed` per [`ideas/fixed-clock-swarms.md`](../../ideas/fixed-clock-swarms.md).

### 4.3 Public vs. Keyed Seeds (Verifier-Gap Check)
- Unlike SWE-bench (hidden unit tests), **Lean 4 kernel verification has zero validity gap**: any submission passing local `Solution.lean` certificate audit is guaranteed safe and live.
- Local `dev` runs use public seeds while hosted runs use secret keyed seeds across the 84 fault executions (`40/20/20/20` worst-case weights). Harnesses picking the best among parallel candidates should test across local seed sweeps rather than chasing `< 0.5%` single-seed jitter.

---

## 5. Swarm Architecture Under a Fixed Clock + \$20 Shared Cap

```mermaid
flowchart LR
    KB["Sealed KB (35-45 MD papers)"] --> T1["Fast/Cheap Triage Workers (parallel model-fit filter, <$0.50)"]
    T1 -->|"1-page Triage Ledger (Context Reset)"| P["Protocol Explorers (Protocol.lean + fast C-sim)"]
    P -->|"Latency-winning diff"| L1["Lean Prover A (Safety lemmas, async lake build)"]
    P -->|"Latency-winning diff"| L2["Lean Prover B (Liveness lemmas, async lake build)"]
    L1 & L2 --> M["Mechanic / Synthesizer (Solution.lean + outer evaluate)"]
```

### Four-Arm Comparison Under Equal Limits (`5400 s` clock, `$20` shared cap)

Unlike Phase 1's variable-spend pilot (`$20` vs. `$100`), holding **both** the deadline (`5400 s`, sliced at `1800 / 3600 / 5400 s`) **and** the rerun-safe budget (`$20`) fixed across all arms tests a sharper question: **can parallel organization convert idle compile/simulation wall-clock wait into better verified results within the exact same \$20 ceiling?**

| Arm | Budget Cap | Clock | Organization | Expected Behavior Under Compile-Heavy Duty Cycle |
| --- | --- | --- | --- | --- |
| **1. Single Agent** | `$20` | `5400 s` | `N = 1` sequential frontier agent | Spends only ~`$5–$10` before timeout because 75%+ of wall clock is blocked waiting synchronously on serial `lake build` and C-sim runs |
| **2. Independent Best-of-`K`** | `$20` shared | `5400 s` | `K = 3` isolated agents (`~$6.60` sub-budget each) | Parallelizes across CPU cores, but duplicates KB reading `3×` and risks individual branches hitting their `$6.60` sub-cap if context bloats |
| **3. Parallel Small Teams** | `$20` shared | `5400 s` | `2` independent 2-agent pairs (`Protocol` + `Prover`, `$10` per pair) | Overlaps protocol simulation with Lean proof repair inside each pair while preserving 2 independent trajectories |
| **4. Coordinated Frugal Swarm** | `$20` shared | `5400 s` | Shared KB triage once (`<$1`) → context-reset packet → `3–4` specialized protocol/prover workers overlapping `lake` builds across shared `.olean` caches | Eliminates duplicate KB reading, avoids accumulated-context tax via packet resets, and keeps multiple CPU cores busy compiling/simulating concurrently |

---

## 6. Primary Measurements

- **Deadline & checkpoint latency scores (`ns`, minimized):** Best proof-certified score by `1800 s`, `3600 s`, and `5400 s` (median and P90 tail reliability across repeated runs).
- **CPU vs. token utilization efficiency:** Fraction of the `5400 s` clock spent in active compilation/simulation vs. LLM inference vs. queue wait, alongside cumulative spend out of `$20`.
- **Frugal coordination lift:** Score improvement of Arm 4 (Coordinated Frugal Swarm) over Arm 1 (Single Agent) and Arm 2 (`K = 3` Best-of-`K`) under the **identical `$20` cap** (rerun-eligible without special high-budget exceptions).

---

## 7. Concrete Blockers and Graduation Checklist

Per [`beta/README.md`](../README.md), this folder remains a design draft until the following engineering blockers are resolved:

- [ ] **B1. Upgrade `beta/consensus-fast-full` from `v2` to public `v5`:** Pin [`Layr-Labs/consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public) (`consensus-fast-dev-v5`, 84 executions, 40/20/20/20 worst-case behavioral weighting) and confirm redistribution permissions for the public formalization and C simulator.
- [ ] **B2. Assemble & license-audit the Sealed KB (`kb-lock.json`):** Convert 35–45 permissively licensed papers across Buckets 1–4 into uniform Markdown (`< 10 MiB`), verify SHA-256 pins, and run a `with-KB` vs. `no-KB` baseline check under `$20`.
- [ ] **B3. Qualify workspace & multi-slot scorer CPU/RAM (`32–64 GiB RAM`):** Verify that workspace containers (`12–16 vCPU / 24–32 GiB RAM`) and 3 concurrent protected-stage scorer slots (`10 GiB RAM / 4 CPU` each) run parallel `lake build` + 84-scenario C simulations without OOMs or CPU starvation.
- [ ] **B4. Land gateway `queue_wait_ms` & concurrency config:** Expose `queue_wait_ms` on `evaluation.completed` and `max_parallel_requests >= 12–16`, then add `track.json` / `definition.json` (`max_model_credits: 20`, `max_seconds: 5400`) and full `problem.py check` reports.
