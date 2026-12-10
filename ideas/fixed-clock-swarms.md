# Fixed-Clock Swarms: Buying High-Confidence Results Faster With More Spend

## What is the problem that needs to be fixed?

The main promise of parallel agents and agent swarms is **reliably trading money for wall-clock speed**: spending more compute in 10–20 minutes to reach a strong verified result with high confidence, even if total token efficiency drops (for example, 8–12 agents spending 5–8× more to reach a target score in a fraction of the time, with far fewer stalled or unlucky runs). Today, OpenRSI cannot cleanly test or unlock that trade:

- **Spend-only leaderboards penalize buying speed.** The original [ECDSA Fail](../problems/ecdsa.fail) leaderboard compares runs by cumulative credit spend, which penalizes spending faster to finish sooner and hides who is ahead at minute 10 or minute 20.
- **Sprint's $20 cap is too tight to test real parallel scaling.** A single frontier coding agent typically spends $0.50–$1.50/min ($10–$15 over 20 minutes). That leaves room for 1–2 agents under [ECDSA Sprint](../problems/ecdsa-sprint/README.md)'s $20 cap, but 4 agents exhaust $20 in ~6–10 minutes and an 8–12 agent swarm exhausts it in minutes—capping swarms to ~1.5×–2× single-agent spend instead of letting the clock be the binding limit.
- **Platform concurrency bottlenecks turn swarms back into serial queues.** Even when a harness spawns `N` agents, three runtime limits serialize them today:
  1. **Model gateway concurrency:** `model_access.max_parallel_requests` is hardcoded to `4` (16 waiters, 30 s queue timeout), so any swarm with `N > 4` queues behind 4 model slots and risks HTTP `429`.
  2. **Evaluator concurrency and shared VM cores:** Hosted `MAX_PARALLEL_EVALUATIONS` defaults to `1` (~49–90 s/eval, or ~7–12 checks in 10 minutes), and the current `c7i.xlarge` execution VM shares `4 vCPU / 8 GiB` across both `main` and `dev-scorer` (3 concurrent evaluations take ~82 s vs. 49 s for 1, ~1.8× throughput, while competing with `main`'s agents for the same 4 cores).
  3. **Missing evaluator queue-wait telemetry:** Dungeness's `gateway_evaluator.py` starts `duration_ms` *after* acquiring an evaluation slot, so `evaluation.completed` does not yet record `queue_wait_ms`.
- **Existing comparisons are confounded and lack a Best-of-`K` baseline.** Earlier public runs differed by author, prompt, date, and harness on a serial evaluator, and comparing `1` agent only against `1` coordinated swarm skips **independent Best-of-`K`**—the simplest, zero-coordination baseline for buying reliability with money.

The concrete question is: **on the same problem, with the same deadline held fixed and concurrency unblocked, what parallel organization (Best-of-`K`, parallel small teams, or a coordinated swarm) gives the highest-confidence verified result by minute 10 or 20, and at what spend multiple?**

## Why can this idea / problem challenge fix that?

A controlled fixed-clock evaluation built on the existing **`ecdsa.fail` / `v1`** contract answers that question directly—without inventing a new scoring rule, weakening [ECDSA Sprint](../problems/ecdsa-sprint/README.md)'s accessible $20 track, or waiting on a brand-new problem package:

- **Exact, zero-verifier-gap scoring.** Unlike SWE-bench-style task suites (where hidden held-out tests create a "verifier gap" requiring noisy judges or voting to pick among `K` parallel patches), `ecdsa.fail` derives its 9,024 verification shots from each candidate's own op stream and runs the exact same benchmark in `evaluate` and final verification. A circuit cannot memorize fixed test inputs, and parallel runs always select the true best verified circuit with 100% certainty.
- **No need to break Sprint—pilot on Original first, then optionally add a high-budget track.** The existing Original `ecdsa.fail` track already supports `--max-seconds 1200 --budget 100` (up to $200, matching `guest.py` and `research_tracks.py`'s existing ceiling). We can run the pilot there with zero new track configuration; only if spending $60–$100+ in 20 minutes reliably beats $20 Sprint runs should we publish a dedicated second track over `ecdsa.fail/v1` (e.g., `20 min / $100–$200`) alongside untouched Sprint (`20 min / $20`).
- **Timing and spend telemetry are mostly built already.** `openrsi-space-verifier#83` and `yukon#1773` already publish `research_duration_seconds` plus per-passing-checkpoint `elapsed_seconds` and `normalized_model_usd` on `/public/runs`, and retained `traces.zip` / `model-events.jsonl` already record every `model.request`, `model.accounting`, and `evaluation.completed` (passing and failing) with gateway `recorded_at`, `duration_ms`, and cumulative `usage`. Only `queue_wait_ms` (plus optional per-agent attribution) remains to add.
- **Direct apples-to-apples comparison across budget tiers.** Because Original, Sprint ($20), and any future high-budget track share the exact same `ecdsa.fail/v1` verifier and score, trajectories at 1×, 4×, and 10× spend are directly comparable on one axis.

### What already exists vs. what this proposal adds

This proposal is **not a new `beta/` problem package**—it is a **controlled experimental protocol, small concurrency/telemetry unblock, and swarm-harness benchmark** over `ecdsa.fail/v1`:

| Dimension | Already in OpenRSI (`dungeness#71`, `problems#30`, `verifier#83/#84`) | Added by this proposal |
| --- | --- | --- |
| **Fixed clock & spend ceiling** | Enforces `--max-seconds` (1..21600 s) and `--budget` (up to $200); Sprint pins `1200 s / $20` | Keep Sprint untouched; run high-spend pilot arms at `$100` (or `$200`) under `1200 s` so the clock—not the wallet—binds |
| **Model & evaluator concurrency** | Gateway supports up to `24` active model requests and `1..16` parallel eval slots; client/verifier hardcode `max_parallel_requests = 4` and `1` eval slot on `4 vCPU` | Raise `max_parallel_requests` (e.g., `16–24`), run `3–6` parallel eval slots on an `8–16 vCPU` VM (`c7i.2xlarge`/`4xlarge`), and ablate `1` vs. `3–6` slots |
| **Run telemetry** | Public feed exposes `research_duration_seconds`, per-passing-checkpoint `elapsed_seconds` and `normalized_model_usd`; `model-events.jsonl` logs all calls/evals | Add `queue_wait_ms` to `evaluation.completed` (~5 lines in `gateway_evaluator.py`) and optional harness-side per-agent spend/check attribution |
| **Comparison ladder & metrics** | Open leaderboard ranked by best verified score | 4-arm ladder (`1 agent` → `Best-of-K` → `Parallel Small Teams` → `Coordinated Swarm`) measuring **tail confidence** (`P90`, `P(score <= target by T)`) and spend multiple |

---

## Proposed experiment

### Four-arm comparison ladder

To test whether coordination adds value *beyond* parallel luck—and to find the highest-confidence way to buy speed—compare four arms under the same problem, clock, and unlocked concurrency:

| Arm | Spend envelope | Organization | Role in experiment |
| --- | --- | --- | --- |
| **1. Single agent** | `1×` (~$10–$20) | `N = 1` sequential agent | Baseline speed and run-to-run variance |
| **2. Independent Best-of-`K`** | `K×` (e.g., $80–$120) | `K` isolated single-agent runs (same model, plus an optional multi-model portfolio) taking `min(score)` | **High-confidence floor:** if 1 agent hits a target with probability `p = 0.25`, `K = 8` independent runs hit it with `1 - 0.75^8 = 90%` probability, with zero coordination overhead or groupthink risk |
| **3. Parallel Small Teams** | `K×` | `M` independent small teams of 2–3 agents (e.g., `4 × 2`) taking the best verified result | Tests the *Parallel Agent Teams* (`arXiv:2611.09798`) regime balancing team depth with independent variance |
| **4. Coordinated Swarm** | `K×` | `N = K` agents in an Antigravity-style swarm (isolated worktrees, shared verified-score board, coordinator/synthesizer, clock-aware monitor) | Tests whether cross-pollinating verified wins beats Best-of-`K` and Parallel Small Teams at the same clock and spend |

### Reference coordinated-swarm design (Antigravity Swarm pattern)

Naive multi-agent loops often underperform Best-of-`K` due to file collisions, shared-transcript groupthink, or hung workers. The coordinated-swarm arm should adopt five concrete primitives:

1. **Isolated workspaces (`git worktree` / private copies):** Every explorer edits its own `src/point_add/` copy and submits to `evaluate` independently; only verified improvements merge into the canonical best branch.
2. **Fresh disjoint briefs + compact shared board (Parallel-Distill-Refine):** Explorers start fresh with distinct algorithmic mandates (windowed lookups, modular arithmetic, ancilla reuse, layout) and post short **verified receipts** (`score`, `avg_toffoli`, `peak_qubits`, bottlenecks, dead ends) to a shared board rather than sharing raw conversation histories.
3. **Role & model specialization:** Use diverse frontier models across explorers to decorrelate failure modes, a **coordinator/synthesizer** to merge orthogonal verified wins from two explorers, and a fast/cheap **mechanic** to clear Rust compile errors before spending a 50–80 s `evaluate` slot.
4. **Two-phase fixed-clock schedule (`fresh` → `fork` + `kill`):** Spend minutes `0–7` on wide fresh exploration (preserving Best-of-`K` diversity), then `kill` stalled branches and branch/refine directly from the top 1–2 verified circuits during minutes `7–18`.
5. **Clock-aware monitor:** A lightweight watchdog tracks remaining wall clock, spend, and board activity—killing stuck builds/workers and forcing a final verify wave by `T - 120 s` so improvements are never stranded unsubmitted.

### Factors held fixed vs. varied

| Factor | Held fixed | Varied |
| --- | --- | --- |
| **Problem** | `ecdsa.fail` v1 contract ([track.json](../problems/ecdsa-sprint/track.json)), blank scaffold, paper library | — |
| **Model and settings** | Same primary model and reasoning effort across matched arms (multi-model portfolio is a separate explicit arm) | — |
| **Clock** | `1200 s` wall-clock runs; slice `600 s` (and `120 s`, `240 s`, …) directly from the same trajectories | Separate `600 s` arm *only* if testing deadline-aware prompt/schedule changes |
| **Budget** | Shared run cap high enough that the clock binds (e.g., `$100` for `K = 8`, vs. `$20` for single-agent baseline) | Spend tier (`$20` vs. `$100`) |
| **Concurrency** | `max_parallel_requests >= max(4, 2 * N)` (e.g., `16–24`) on an `8–16 vCPU` VM | `max_parallel_evaluations`: `1` (serial) vs. `3–6` (parallel ablation) |

### Runs and statistical discipline

- **Slice shorter clocks from `1200 s` runs to halve cost.** Running a `2 × 2 × 2` grid separately at `600 s` and `1200 s` doubles spend unnecessarily unless the harness adapts its behavior to the shorter deadline.
- **Interleave arms in time.** `ecdsa.fail` is deterministic and hosted model APIs do not expose deterministic seeds; pair arms by randomized back-to-back start times to cancel provider latency and rate-limit drift.
- **Treat `n = 5` as a pilot, not a final verdict.** With 5 pairs, even a 4/5 win rate has a ~38%–96% 95% confidence interval. Use `n = 5` per arm to catch glaring bottlenecks (model/eval queueing, premature budget exhaustion) and size effects, then expand repetitions on the winning pair.
- **Keep every run**, including failed, timed-out, budget-exhausted, and zero-valid-score runs.

### Primary measurements

Because the goal is **high-confidence** fast results, prioritize tail reliability alongside central tendency:

- **Confidence / tail reliability:** Probability of beating predeclared verified score thresholds by `T = 600 s` and `1200 s`, plus **median and P90 (worst-case) score** across repetitions.
- **Time-to-score trajectories:** Best valid score so far vs. `elapsed_seconds` and `normalized_model_usd`, shown per run and as paired summaries.
- **Coordination lift over Best-of-`K`:** Does Arm 3 (Parallel Small Teams) or Arm 4 (Coordinated Swarm) beat Arm 2 (Independent Best-of-`K`) at the same wall-clock time and same total spend?
- **Price of speed-up:** Total spend, model-call volume, spend multiple over `N = 1`, and fraction of runs hitting the budget cap before the deadline.
- **Bottleneck accounting:** Total evaluator `queue_wait_ms`, evaluator `duration_ms`, and model-gateway `429` / queue wait by arm and slot count.

---

## Hypotheses

1. **Infrastructure gating:** Under today's `max_parallel_requests = 4` and `1`-slot serial evaluator, `N >= 4` swarms lose or tie `N = 1` at `600 s` because both model calls and candidate checks queue.
2. **High-confidence floor (Best-of-`K`):** With concurrency unlocked (`max_parallel_requests = 16`, `3–6` eval slots on `8–16 vCPU`) and a `$100` cap, independent Best-of-`K` (and especially a diverse multi-model portfolio) substantially improves P90 / threshold-hit probability at both `600 s` and `1200 s`, at a spend multiple greater than its speed-up.
3. **Coordination bar:** A coordinated Antigravity-style swarm (or Parallel Small Teams) beats Best-of-`K` at `1200 s` *only* when its synthesizer successfully combines orthogonal verified improvements from separate explorers; at `600 s`, Best-of-`K` may match or beat it because there is only time for ~1–2 waves.
4. **Evaluator cost-efficiency:** Filtering compile errors with a fast mechanic before calling `evaluate` reduces evaluator queue wait and improves score-per-minute more than adding raw explorer count.

---

## Instrumentation and platform prerequisites

Before running the full pilot:

1. **Record `queue_wait_ms` on `evaluation.completed`:** Capture `queued_at = time.monotonic()` before `self._acquire_slot(request)` in Dungeness `services/gateway/gateway_evaluator.py` and log `queue_wait_ms` alongside `duration_ms`.
2. **Make `max_parallel_requests` configurable above `4`:** Expose an operator/run setting up to `16–24` (matching Dungeness gateway's `MAX_ACTIVE_REQUESTS = 24`) instead of hardcoding `4` in `openrsi-space` and `openrsi-space-verifier`.
3. **Provision an `8–16 vCPU` execution VM for the parallel-evaluator arm:** Run `MAX_PARALLEL_EVALUATIONS = 3–6` on `c7i.2xlarge` / `c7i.4xlarge` (16–32 GiB RAM) so Rust compilation in `dev-scorer` does not starve `main`'s agents.
4. **Retained-trace analysis script:** Parse `traces.zip` / `model-events.jsonl` (which already contains every model call, passing/failing evaluation, `recorded_at`, `duration_ms`, and cumulative `usage`) so failed checks and queue waits are included alongside `/public/runs` curve points.

---

## Related work and evaluation context

- **Parallel teams & swarms:** *Test-Time Compute Scales Better with Parallel Agent Teams* ([arXiv:2611.09798](https://arxiv.org/abs/2611.09798)) finds that single-agent Best-of-`N` saturates and single large teams hit coordination overhead, while multiple parallel small teams scale best. *$s^3$: Simple Scaling of Swarms via Cooperative Multi-agent RL* ([arXiv:2611.08615](https://arxiv.org/abs/2611.08615)) shows asynchronous sharing cuts redundant work ~50% and beats Best-of-`N`.
- **Parallel vs. sequential coding agents:** *Scaling Test-Time Compute for Agentic Coding* ([arXiv:2604.16529](https://arxiv.org/abs/2604.16529)) introduces Parallel-Distill-Refine (compact structured trajectory summaries between parallel waves), and *Large Language Monkeys* ([arXiv:2407.21787](https://arxiv.org/abs/2407.21787)) establishes repeated-sampling reliability when a strong verifier is available.
- **Evolutionary parallel-eval discovery:** *AlphaEvolve* ([arXiv:2506.13131](https://arxiv.org/abs/2506.13131)) and *ShinkaEvolve* ([arXiv:2509.19349](https://arxiv.org/abs/2509.19349)) pair parallel programmatic verification with model ensembles and archive sampling—matching `ecdsa.fail`'s continuous verified objective, while `ecdsa.fail` adds real wall-clock compile/verify latency (~50–80 s/eval) and explicit dollar accounting.

---

## Scope and follow-up

- **Single problem ≠ general proof of harness quality.** Although `ecdsa.fail` prevents *circuit* overfitting via op-stream-derived random shots, a *harness* can still overfit to `ecdsa.fail` (which is a single-module problem, `src/point_add/`). Phase 2 should repeat the winning swarm architecture on a **structurally decomposable problem** (see the sealed-KB Phase 2 beta design in [`beta/consensus-fast-swarm`](../beta/consensus-fast-swarm/README.md), built on [Consensus Fast](../beta/consensus-fast-full/README.md) / [`consensus-fast-public`](https://github.com/Layr-Labs/consensus-fast-public), or a multi-module/unseen problem delivered via `problem-service`) where workers can own independent components in parallel.
- **Track decision after the pilot:** Keep [ECDSA Sprint](../problems/ecdsa-sprint/README.md) (`1200 s / $20`) unchanged. If the pilot confirms that `$100` in `1200 s` reliably beats `$20`, publish a second high-budget track on `ecdsa.fail/v1` (BYOK / gated funding) rather than raising Sprint's cap.
- **No scoring change is proposed.** Time and spend remain execution caps and analysis axes alongside the unchanged verified ECDSA score.

---

## Relation to other ideas

[context-reset-harness-tax-refund](context-reset-harness-tax-refund.md) holds one agent fixed and varies when it resets its context; this proposal holds the problem and clock fixed and compares single-agent, independent Best-of-`K`, parallel small teams, and coordinated swarms across budget and concurrency tiers. Both benefit from per-call gateway spend and queue-wait telemetry.

---

## Open questions

- Should the parallel-evaluation + `max_parallel_requests = 16` pilot run on a dedicated staging/experiment execution VM (`c7i.2xlarge`/`4xlarge`) before deciding whether to raise production concurrency defaults?
- Should the gateway accept an optional non-trusted `X-Agent-Id` header (logged to private `model-events.jsonl` only) so swarm runs can report per-worker spend and idle time?
- In the multi-model Best-of-`K` arm, how much of the P90 confidence gain comes from *model diversity* (Claude + GPT + Gemini) versus simply increasing `K` on one model?
