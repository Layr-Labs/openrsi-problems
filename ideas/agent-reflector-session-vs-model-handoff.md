# Agent Reflector and Trajectory Refactor Tool: New Session vs. Model/Harness Handoff

## What is the problem that needs to be fixed?

In real research and engineering work, users rarely have the time or visibility to benchmark multiple harnesses and models upfront. You pick one harness/model and start working.

Two compounding problems follow when that harness or model performs poorly or degrades mid-run:

1. **Silent quality decay wastes hours:** It is hard to tell early whether low-quality progress is temporary friction, context pollution, or a fundamental limitation of the current model/harness—so a huge amount of time gets sunk into a bad trajectory before the failure becomes obvious.
2. **Accumulated context creates harness lock-in:** Even once you suspect the current harness or model is bad, the session has already accumulated deep context (codebase state, constraints, partial discoveries, failed attempts). Manually transferring all of that context to another harness or model is painful enough that users stay stuck in the underperforming session rather than switching.

## Why can this idea / problem challenge fix that?

An **Agent Reflector** paired with a **Trajectory Refactor Tool** breaks both late detection and context lock-in:

1. **Early degradation detection lets you act before wasting hours:** The Reflector monitors trajectory quality signals continuously and surfaces low-quality execution early—distinguishing *local/context degradation* (context rot, drift, anchoring) from *model/harness mismatch* (capability ceiling, recurring blind spots).
2. **Frictionless action—fix locally or hand off across models/harnesses without losing state:** When degradation is detected, the Refactor Tool recommends and packages the right move:
   - **Local fix / New Session (same model or harness):** When the underlying setup is capable and quality dropped due to bloated or anchored context, distill verified facts + dead ends and reset locally.
   - **Handoff Node (switch to another model or harness):** When the current model or harness itself is the bottleneck, package the accumulated workspace state, verified progress, and negative ledger into a portable handoff node—eliminating the switching tax that normally traps users in a bad harness.
3. **Why frame this as an OpenRSI challenge:** Evaluating candidate Reflector + Refactor policies on real counterfactual trajectories turns "when to reset locally vs. when and how to hand off across models/harnesses" from guesswork into a measurable optimization target.

---

## Architecture

```mermaid
flowchart LR
    A["Active Session (Harness / Model M1)"] --> B["Tier-1 Telemetry Watchdog (Zero-LLM Signals)"]
    B -->|"Healthy"| A
    B -->|"Quality Drop / Anomaly"| C["Agent Reflector (Diagnostic Critic)"]
    C --> D["Refactor Tool (Decision Policy & Portable Packet Builder)"]
    D -->|"Mild Local Issue"| E["Local Fix / Context Prune"]
    D -->|"Context Rot or Anchoring"| F["New Session (Same Harness/Model + De-Anchored Packet)"]
    D -->|"Model or Harness Bottleneck"| G["Handoff Node (Different Model/Harness M2 + Portable State Packet)"]
```

### 1. Two-Tier Agent Reflector (Early Quality Detection)

Running a heavy LLM critic on every turn adds prohibitive cost and latency. A two-tier design keeps steady-state overhead near zero while catching quality drops early:

- **Tier-1 Telemetry Watchdog (Deterministic, Per-Turn):**
  - *Diff / state churn:* High edit-revert ratio on the same files or AST nodes with near-zero net validation progress.
  - *Action-loop repetition:* High command/plan similarity across consecutive steps or repeated non-zero exit codes.
  - *Context dilution ratio:* Growing context window with a shrinking fraction of retrieved outputs actually used in edits.
  - *Metric plateau:* `N` consecutive experiment or evaluation iterations without measurable improvement.
- **Tier-2 Diagnostic Reflector (Triggered Critic):**
  - Invoked when Tier-1 flags an anomaly (or at phase checkpoints).
  - Diagnoses whether low quality stems from `local_context_rot`, `hypothesis_anchoring`, `model_capability_bottleneck`, `harness_mismatch`, or `environment_blocker`.

### 2. Trajectory Refactor Tool (Recommendation & Context-Preserving Handoff)

Given the Reflector's diagnosis, sunk context, and estimated **switching / warm-up cost**, the Refactor Tool recommends the action and builds a portable state packet so accumulated context is preserved rather than lost:

| Failure Mode | Discriminating Signal | Recommended Action | State Packet Strategy |
| --- | --- | --- | --- |
| **Mild Local Drift** | Recoverable local mistake or single stale assumption | **Local Adjustment / Prune** | Targeted correction in place without tearing down the session |
| **Context Rot / Dilution** | Constraints followed early in the session are violated late in a bloated context | **New Session (Same Model/Harness)** | Distilled workspace state + objective + verified facts |
| **Sunk-Cost Anchoring** | Patch-on-patch bloat; iterating minor variations of one failed idea | **New Session (Same Model/Harness)** | **De-anchoring packet:** pass verified diffs, failing test outputs, and dead-end ledger; *omit* raw reasoning trace |
| **Cross-Session Prior Trap** | A fresh session in the current setup re-converges to the same low-quality approach | **Lateral Handoff Node (`M1 -> M2`)** | Portable context packet + cross-session negative ledger handed to a different model family or harness |
| **Capability / Harness Bottleneck** | Low quality appears early even in a *clean* context on a hard bottleneck | **Handoff Node (`M1 -> M2` / New Harness)** | Portable handoff contract (scoped subroutine unblock or full takeover) carrying accumulated repo discoveries |

---

## Core Research Hypotheses

1. **Breaking Harness Lock-In via Evidence-Grounded Handoff Packets:**
   - Manually switching harnesses fails because accumulated context sits trapped inside raw chat history, while letting a degraded agent summarize its own work leaks its flawed assumptions ("poisoned handoff").
   - Separating **verified ground truth** (diffs, test results, discovered repo invariants, dead-end ledger) from **unverified agent hypotheses** lets another model or harness pick up mid-flight with minimal warm-up cost.
2. **Asymmetric Packet Design (Same-Setup Reset vs. Cross-Model/Harness Handoff):**
   - Same-model **New Session** resets require *de-anchored packets* (stripping prior chain-of-thought so identical weights do not deterministically regenerate the same flawed plan).
   - Cross-model or cross-harness **Handoff Nodes** benefit from *richer conceptual summaries* because different model priors and harness scaffolds naturally break symmetry.
3. **Early-Context vs. Late-Context Degradation Disentanglement:**
   - Quality drops late in context predict high recovery from a local `new_session`, whereas early-context low quality (or recurrence after one clean reset) signals a model/harness bottleneck where switching via a `handoff_node` saves substantial wall-clock time.
4. **Switching-Cost Hysteresis (Avoiding Thrash):**
   - Gating switches on `E[time/cost wasted continuing] > switching_tax` ensures the Refactor Tool intervenes decisively when a harness/model is failing without ping-ponging on normal exploration noise.

---

## Potential Formulation as an OpenRSI Problem (`beta/` Seed)

This proposal can also be packaged as an executable OpenRSI benchmark problem (`participant harness -> candidate artifact -> trusted evaluator`):

- **Candidate artifact:** A Reflector + Refactor policy and portable handoff-packet builder operating over execution-trace checkpoints across multiple model/harness profiles.
- **Trusted evaluator:** Scores the candidate on held-out trajectories where agents degrade or start in a mismatched harness/model, replaying or evaluating counterfactual outcomes under `{continue_locally, local_new_session, handoff_node(M_i)}` inside an isolated evaluation stage.
- **Scoring (`maximize`):** Net time- and cost-normalized task utility (quality achieved minus wasted degradation steps and switching overhead, mapped to a finite nonnegative scalar).
- **Generalization check:** Held-out runs span diverse task domains (SWE debugging, kernel/infra optimization, formal proof/circuit tasks) and unseen harness/model pairings.

---

## Open Design Questions

- **Supervisor placement:** Out-of-band watchdog (alerting the user / interrupting externally so a bad harness or anchored model cannot mask its own low quality) vs. in-band agent tool.
- **Portable handoff standard:** Minimal schema for cross-harness handoff packets so state transfers cleanly between different agent harnesses (not just swapping model IDs inside one harness).
- **Handoff topology:** Scoped call-and-return subroutine nodes vs. permanent baton pass to the new model/harness.
