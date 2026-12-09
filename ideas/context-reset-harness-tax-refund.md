# Context Reset as a Harness-Tax Refund: When Should an Agent Pay to Start Over?

## What is the problem that needs to be fixed?

In a long agent run, most of each model call's input is accumulated context: tool outputs, earlier responses, reasoning and subagent reports, re-sent on every call. That context costs money on every call and degrades the agent (context rot, anchoring on a failed idea). Harnesses either never reset it, or compact at a fixed token threshold chosen without evidence. Users rarely notice until the budget is gone.

On a budgeted track such as [ECDSA Sprint](../problems/ecdsa-sprint/README.md) ($20 of model usage, 20 minutes), every dollar spent re-sending stale context is a dollar not spent on new candidate evaluations. Nobody currently measures how much of a run's budget goes to this, or whether resetting at the right moment would buy a better score.

## Why can this idea / problem challenge fix that?

The argument reuses the findings of HarnessTax (Pan et al., *How Much Does the Harness Matter for Coding Agents?*, [arXiv:2612.05657](https://arxiv.org/abs/2612.05657) · [site](https://harnesstax.github.io/)), which evaluated Claude Code, Codex and Pi across eight models on SWE-bench Lite and Terminal-Bench:

- **For a fixed model, the harness moves cost much more than success.** Success varied with a standard deviation of about 1.8 points across harnesses, against 15.9 points across models. Cost gaps were detectable in 51 of 72 comparisons; success gaps in 2 of 72, and none after Holm correction. The paper calls the extra cost the *harness tax* (median 1.33×, maximum 5.1×). Under a fixed dollar cap, cost is not a side metric: it converts directly into fewer research iterations, and so into score.
- **On long tasks the tax is mostly accumulated context—even with prompt caching.** Pricing cached tokens at public API rates, accumulated context still accounts for 51% of Claude Code's extra cost over Pi on Terminal-Bench 4.0, and new output for 25%. On short tasks the fixed prefix dominates instead (Claude Code's first call is about 32K input tokens against about 600 for the task). A reset is the only move that removes accumulated context; nothing removes it once it is re-sent.
- **Context management is the one harness knob in the paper that moved success.** In the compaction ablation (Claude Code, Opus 5.5, 15 TB4 tasks), a 100.8K threshold raised cost 1.47–1.70×, and a 64.8K threshold cut success 13–24%. So *when* to reset matters on both axes: too late wastes money, too early loses progress. It is consequential and currently set by guesswork.
- **The paper already supplies the measurement and local tooling.** Its cost split attributes each call's input to prefix, accumulated context, output and subagents (implemented locally with zero LLM calls in [`HarnessTax/harnesstax`](https://github.com/HarnessTax/harnesstax)), and marks the first call at which accumulated context has cost more than the prefix (Appendix C.3). That gives a zero-LLM trigger signal and a way to attribute any gain: did a reset win because calls got cheaper, or because the agent stopped repeating dead ends?

A challenge built on this turns *"when should the agent pay to start over, and what should it carry across?"* into a measured target on problems OpenRSI already has, scored by their existing trusted evaluators.

---

## The mechanism

```mermaid
flowchart LR
    A["Session: prefix + growing accumulated context"] --> B{"Reset policy (candidate)"}
    B -->|"continue"| A
    B -->|"reset"| C["Packet: verified state + dead-end ledger"]
    C --> D["New session: static prefix + packet"]
    D --> B
```

A reset trades a one-time switching cost (building the packet, cache-writing the packet, and any warm-up calls) for ending two recurring costs: re-sending accumulated context, and the quality loss from rot and anchoring. The candidate decides *when* to pay it and *what* the packet holds.

Prompt-caching hygiene matters here: if the reference harness keeps its static prefix byte-identical across sessions (no per-session timestamps, UUIDs or temp paths in the system prompt), a new session still cache-hits the ~32K prefix within the provider's cache TTL and only pays uncached/cache-write tokens on the packet. Conversely, resetting immediately after a long verification or build step that already exceeded the ~5-minute ephemeral cache TTL makes the cache-miss portion of the reset effectively free, since continuing would have paid uncached re-ingestion on the entire bloated history anyway.

---

## Problem shapes

- **A. Reset policy at fixed budget (no new evaluator).** A controlled experiment or track on an existing problem such as [ECDSA Sprint](../problems/ecdsa-sprint/README.md) or [ECDSA Fail](../problems/ecdsa.fail). Every run uses the same reference harness and the same model; the only varied part is a reset policy (when to reset) and a packet builder (what to carry). Any tokens or wall-clock time spent building the packet count against the same shared run cap ($20 / 1200s on Sprint). Score is the problem's own score at the track's budget. Fixing the harness and model isolates the policy, which the open harness track cannot do.
- **B. Packet only (checkpoint replay benchmark).** From fixed checkpoints of real degraded trajectories (seeded from OpenRSI runs or the public 11,887-run [HarnessTax traces dataset](https://huggingface.co/datasets/melissapan/harnesstax)), the candidate submits only the handoff packet, as a file, paired with a pinned clean git/candidate snapshot so state cannot be smuggled through untracked scratch files on disk. A runner executes one pinned receiving harness and model `N` times on a fixed budget and scores the task result reached. This isolates the question of *what* to carry, and the receiver's first-request size measures the packet's cost exactly. *(Note: because OpenRSI trusted evaluators under [`beta/`](../beta/README.md) run offline in Docker without live LLM access, Shape B runs either as an offline benchmark study first or via a locked run-stage receiver wrapper that hands the final artifact to the unchanged deterministic evaluator.)*

Shape A tests the whole policy end-to-end with existing evaluators; Shape B isolates packet quality on repeatable checkpoints.

---

## Metrics, reused from the paper

| HarnessTax metric | Use here | Change |
| --- | --- | --- |
| Cost per run from usage logs | Budget accounting | None; Sprint already normalizes model credits |
| Cost split (`prefix` / `accumulated context` / `output` / `subagents`) | Attribute where a policy saved money | Reuse [`harnesstax`](https://github.com/HarnessTax/harnesstax) for Claude Code, Codex, Pi and Cursor CLI; add adapter/proxy logs for custom harnesses |
| Context-growth point (Appendix C.3) | Baseline trigger: reset when accumulated context exceeds prefix | None |
| Cost–score Pareto frontier | Compare policies | None; the existing optimization chart already plots best-so-far score against model cost |
| Paired sign-flip test, Holm, TOST equivalence | Significance; "reset did not lose progress" | Pair over repeated seeds, since one problem replaces the paper's 30–70 tasks |
| Success rate | Replaced | The problem's native continuous score (for ECDSA, `average executed Toffoli count × peak qubits`, minimized; log-ratio against baseline for cross-problem analysis) |
| Harness tax (cost ratio at similar success) | Replaced | Under a fixed cap: score at matched budget, or cost to reach a target score |

---

## Hypotheses

1. A reset policy beats both "never reset" and fixed-threshold compaction at equal budget, because it ends the accumulated-context tax without discarding verified progress.
2. Most of the gain comes from avoided re-sends early in a run, and from avoided dead ends late in a run. The cost split separates the two.
3. A packet of verified facts and a dead-end ledger beats a self-written summary from the degraded agent, which carries its anchored assumptions forward.
4. The context-growth point (Appendix C.3) — optionally paired with post-evaluation cache-TTL expiry — is a strong zero-LLM baseline trigger; an LLM critic has to beat it net of its own token cost to justify running.

---

## Caveats

- **Sprint is the paper's short-task regime.** Twenty minutes may be too short for severe context rot to set in, so resets could look like pure overhead there. Use the uncapped [ECDSA Fail](../problems/ecdsa.fail) track or a longer-budget variant to test degradation, and keep [ECDSA Sprint](../problems/ecdsa-sprint/README.md) as the "a reset at least does not hurt" equivalence check.
- **One problem gives no generalization.** Repeat seeds for statistics, and add a second problem (for example [Consensus Fast](../beta/consensus-fast-full/README.md)) before drawing general conclusions.
- **Log formats and prefix stability.** The cost split needs per-call usage (including cache-read and cache-write token fields); custom harnesses need an adapter or model-proxy log, and the reference harness must avoid injecting dynamic per-session strings into its static prefix.

---

## Relation to other ideas

This is a narrower, measurable piece of [agent-reflector-session-vs-model-handoff](agent-reflector-session-vs-model-handoff.md): it covers the same-setup "new session" branch with the packet strategy, and uses the HarnessTax cost split as a concrete Tier-1 signal. The cross-model handoff branch can follow once this shows resets pay off.

---

## Open questions

- Should the trigger be allowed to read the live dollar/cache cost split directly, or only raw trajectory events?
- Is the packet a free-form file, or a fixed schema (verified diffs, evaluator results, dead-end ledger) that keeps it portable across harnesses?
- How large must the budget (and wall-clock duration relative to prompt-cache TTL) be before resets help rather than cost?
