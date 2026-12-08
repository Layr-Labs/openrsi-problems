# Agent Reflector and Trajectory Refactor Tool: New Session vs. Model Handoff

## Summary

Long-horizon Recursive Self-Improvement (OpenRSI) runs suffer from nonlinear agent degradation over extended trajectories. Current harnesses largely handle degradation uniformly—either via passive context compaction (`/compact`) or static retry loops.

This idea proposes separating **degradation detection** (**Agent Reflector**) from **structural trajectory intervention** (**Refactor Tool**), explicitly distinguishing between two root causes that require opposite fixes:

1. **State / Context Degradation** (context rot, attention dilution, sunk-cost anchoring on a flawed framing) -> Starting a **New Session** with the *same* model and a de-anchored handoff packet resets context pollution without carrying poisoned framing into another model.
2. **Model / Prior Degradation** (capability ceiling, reasoning blind spot, or model-family inductive bias on a specific bottleneck) -> Starting a new session with the *same* model deterministically re-converges to the same dead end; instead, creating a **Handoff Node** routes execution to a *different* model (vertical tier escalation or lateral cross-family shift).

---

## Architecture

```mermaid
flowchart LR
    A["Active Agent Session (Model M1)"] --> B["Tier-1 Telemetry Watchdog (Zero-LLM Signals)"]
    B -->|"Healthy"| A
    B -->|"Anomaly Trigger"| C["Agent Reflector (Diagnostic Critic)"]
    C --> D["Refactor Tool (Policy & Packet Builder)"]
    D -->|"Mild Drift"| E["In-Place Nudge / Context Prune"]
    D -->|"Context Rot or Anchoring"| F["New Session (Same Model M1 + De-Anchored Packet)"]
    D -->|"Capability Ceiling or Prior Trap"| G["Handoff Node (Model M2: Scoped Subroutine or Takeover)"]
```

### 1. Two-Tier Agent Reflector (Detection)

Running an LLM critic on every turn adds prohibitive cost and latency. A two-tier design keeps steady-state overhead near zero:

- **Tier-1 Telemetry Watchdog (Deterministic, Per-Turn):**
  - *Diff / state churn:* High edit-revert ratio on the same files or AST nodes with near-zero net validation movement.
  - *Action-loop repetition:* High command/plan similarity across consecutive steps or repeated non-zero exit codes.
  - *Context dilution ratio:* Growing context window with a shrinking fraction of retrieved outputs referenced in subsequent edits.
  - *Metric plateau:* `N` consecutive experiment or evaluation iterations without benchmark score improvement.
- **Tier-2 Diagnostic Reflector (Triggered Critic):**
  - Invoked only when Tier-1 flags an anomaly (or at phase checkpoints).
  - Classifies the stall mode (`context_rot`, `hypothesis_anchoring`, `capability_bottleneck`, `prior_trap`, or `environment_blocker`).

### 2. Trajectory Refactor Tool (Recommendation & Context Surgery)

Given the Reflector's diagnosis, remaining budget, and estimated **warm-up tax** (cost for a fresh session or different model to rebuild repo context), the Refactor Tool recommends the intervention and builds the handoff payload:

| Failure Mode | Discriminating Signal | Recommended Refactor | Handoff Packet Strategy |
| --- | --- | --- | --- |
| **Context Rot / Dilution** | Earlier constraints/invariants were followed initially but violated late in a long context | **New Session (Same Model)** | Distilled workspace state + objective + verified facts |
| **Sunk-Cost Anchoring** | Patch-on-patch bloat; iterating minor variations of one failed approach in a long session | **New Session (Same Model)** | **De-anchoring packet:** pass verified diffs, failing test outputs, and dead-end ledger; *omit* raw reasoning trace |
| **Cross-Session Prior Trap** | A fresh session with Model `M1` already re-converged to the same failing hypothesis | **Lateral Handoff Node (`M1 -> M2`)** | Full problem specification + cross-session negative ledger to a different model family |
| **Capability / Complexity Spike** | Stagnation occurs early in a *clean* context on a hard algorithmic, proof, or kernel bottleneck | **Vertical Handoff Node (`M_fast -> M_frontier`)** | Scoped subroutine contract (unblock bottleneck, verify, return) or full baton pass |

---

## Core Research Hypotheses

1. **Asymmetric Handoff Packets (De-Anchoring vs. Rich Framing):**
   - When a degraded model writes its own handoff summary, its misconceptions leak forward ("poisoned handoff").
   - Same-model **New Session** resets benefit from *evidence-only de-anchored packets* (git diff + test results + banned dead-end signatures, stripping prior chain-of-thought) so identical model weights do not deterministically regenerate the same flawed plan.
   - Cross-model **Handoff Nodes** can consume *richer conceptual framing* because heterogeneous model priors naturally break symmetry.
2. **Token-Age Disentanglement:**
   - Stagnation onset late in context predicts high lift from `new_session`, whereas early-context stagnation (or second-session recurrence) predicts near-zero lift from `new_session` and high lift from `handoff_node`.
3. **Scoped Subroutine Handoffs vs. Permanent Escalation:**
   - Treating a model handoff as a bounded DAG node with a return contract (`M2` resolves and verifies the localized bottleneck, then hands control back to `M1`) outperforms permanent model escalation on cost-normalized solve rate.
4. **Switching-Cost Hysteresis (Avoiding Warm-Up Thrash):**
   - Every session reset or model switch pays a warm-up tax (re-reading files and reconstructing codebase invariants). Gating switches on `E[wasted continuation cost] > warm_up_tax + switch_overhead` prevents ping-pong thrashing.

---

## Potential Formulation as an OpenRSI Problem (`beta/` Seed)

Beyond serving as harness infrastructure, this idea can be packaged as a verifiable OpenRSI benchmark problem (`participant harness -> candidate artifact -> trusted evaluator`):

- **Candidate artifact:** A self-contained Reflector + Refactor policy module (plus packet builder) operating over standardized execution-trace checkpoints and a fixed model/cost simulator or replay harness.
- **Trusted evaluator:** Evaluates the candidate policy on held-out counterfactual trajectory checkpoints (where ground-truth continuation outcomes under `{continue, new_session, handoff_node(M_i)}` and token/dollar costs are measured or replayed inside an isolated evaluation stage).
- **Scoring (`maximize`):** Net cost-normalized capability lift (e.g., solved-task utility minus token and warm-up switching costs, clamped to a finite nonnegative scalar score).
- **Generalization check:** Held-out trajectories span distinct domains (systems/SWE debugging, kernel optimization, formal proof/circuit tasks) so policies cannot overfit to domain-specific keywords and must rely on structural trajectory health signals.

---

## Open Design Questions

- **Supervisor placement:** Out-of-band harness watchdog (interrupting externally so an anchored agent cannot ignore its own degradation) vs. in-band agent-callable tool.
- **Handoff topology:** Scoped call-and-return subroutine nodes vs. permanent baton pass, and when the Refactor Tool should choose each.
- **Integration with `ideas/`:** Allowing the Refactor Tool to pull untested human/agent seeds from a problem workspace's `ideas/` inbox when resetting out of a local minimum.
