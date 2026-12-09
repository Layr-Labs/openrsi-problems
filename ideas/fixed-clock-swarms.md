# Fixed-Clock Swarms: Does Parallel Agent Work Buy a Better Result by the Deadline?

## What is the problem that needs to be fixed?

The main thing a swarm offers is speed bought with money. If one agent makes progress at a certain rate, the only way to go several times faster may be to run many agents in parallel and accept that they waste some of their combined effort: for example, 20 agents giving 5× the effective throughput at a 4× efficiency loss. Whether that trade pays off is the central question for agent-swarm research, and OpenRSI cannot answer it today.

- **Results are compared by spend, not by time.** OpenRSI verifies the best score a harness reaches under a model-credit budget. A spend-only comparison penalizes exactly what a swarm is designed to do (spend faster to finish sooner) and says nothing about who is ahead at a given moment.
- **Public runs carry no in-run timing.** As of 6 December 2026, none of the public runs on the original [ECDSA Fail](../problems/ecdsa.fail) track published the research time of their verified checks, and every run artifact we sampled exposed the harness only, without traces. Any time-to-score figure has to be estimated by assuming a run spent its credits at a steady rate, which is least reliable in the first minutes.
- **The existing comparisons are confounded.** Under that estimate, runs with several agents at once reached their first verified score later than single-researcher runs (median about 30 minutes vs. about 15, from 8 and 39 runs), and four same-author, same-model swarm/single pairs gave one win (whose source also changed between runs), one loss and two ties at matched time. These are runs by different people, with different prompts and dates, on a serial evaluator, so they cannot separate agent organization from everything else.
- **Short clocks are unmeasured.** The shortest public run had about 21 minutes of research. Whether swarms have a parallelization advantage at much shorter timescales has no data at all.

The open question is: on the same problem, with the same model and the deadline held fixed, does parallel agent work reach a better verified result by the deadline than one agent, and how much more does it spend to get there?

## Why can this idea / problem challenge fix that?

A paired, fixed-clock experiment on [ECDSA Sprint](../problems/ecdsa-sprint/README.md) isolates agent organization and measures both sides of the trade directly. Sprint already has what the comparison needs:

- **A fixed research clock the platform enforces.** 1200 seconds, starting when the prepared harness begins; queueing, image building and provisioning do not count. Smaller caps are allowed, so the same track gives a second, shorter clock (600 seconds, which earlier ten-minute runs used) without any new policy.
- **One shared spend cap, not one per agent.** All agents share \$20 of normalized model usage and one 4 CPU / 4 GiB allocation, so adding agents cannot multiply the budget or the hardware. A single agent is unlikely to spend \$20 in 20 minutes, so the cap leaves room for a swarm to spend more, which is the trade being tested.
- **The unchanged trusted evaluator and score.** Average executed Toffoli count × peak qubits, minimized among valid circuits. Time is an execution cap and an analysis axis, not a new score or tie-breaker.
- **Comparisons under the same limits are its stated purpose.** The track exists to *"compare research loops, parallel agents and agent swarms under the same limits"*.

What Sprint lacks is the experiment itself: matched one-agent and swarm runs of the same harness, repeated, with the research time and cumulative spend recorded at every verified check. Running that design turns *"do swarms win on a fixed clock?"* from estimates over unrelated runs into a measured, paired result, with no new evaluator or problem release.

### What ECDSA Sprint already provides vs. what this proposal adds

Because [ECDSA Sprint](../problems/ecdsa-sprint/README.md) already exists, this proposal is **not a new `beta/` problem package**—it is a **controlled experimental protocol and runner-telemetry spec** built on top of Sprint:

| Dimension | Already in ECDSA Sprint (`track.json` + PR #30) | Added by this proposal |
| --- | --- | --- |
| **Execution limits** | Enforces shared \$20 credit cap, `1200 s` (or smaller) wall-clock cap, and `4 CPU / 4 GiB` container | Paired arms holding harness, model, and limits identical across `1` vs. `N` agents at `600 s` and `1200 s` |
| **Evaluator concurrency** | Supports stateless bounded-parallel checks (`max_parallel_evaluations` on `/status`), hosted default is `1` serial slot | Explicit `1`-slot vs. bounded-parallel (`3`-slot) ablation to separate swarm quality from queue wait |
| **Run telemetry** | Records final verified score and total run cap compliance in `/public/runs?track=ecdsa-sprint` | Per-check `research_clock_elapsed_seconds`, `queue_wait_seconds`, and `cumulative_spend` for time-to-score curves |
| **Comparison & analysis** | Open leaderboard ranked by final score (different authors, harnesses, models, and prompts) | Repeated paired runs reporting checkpoint win rates, time-to-threshold, and spend multiple for any speed-up |

---

## Proposed experiment

### Arms

| Factor | Held fixed | Varied |
| --- | --- | --- |
| **Problem** | `ecdsa.fail` v1 contract pinned in [track.json](../problems/ecdsa-sprint/track.json), blank scaffold, paper library | — |
| **Model and settings** | Same model, reasoning effort and model access in every arm | — |
| **Harness** | Same harness version, system instructions and tools | Number of agents: `1` vs. `N` (start with `N = 4`; add `8` or more if the 4-agent arm is not limited by the evaluator) |
| **Limits** | $20 shared cap, 4 CPU / 4 GiB shared allocation | Clock: `600 s` and `1200 s` |
| **Evaluator** | Same trusted evaluator | Active evaluation slots, reported and controlled (see below) |

The swarm arm runs `N` agents inside one harness under the run's single cap; the one-agent arm is the same harness with `N = 1`. Coordination design (independent agents vs. a shared board vs. roles) is a later factor: the first study uses one design and records which.

### Evaluator capacity is a factor, not a footnote

By default the Sprint evaluator serves one active evaluation at a time, and extra `evaluate` calls queue while the research clock keeps running. Earlier checks on the original track took roughly 70–90 seconds each, which would allow only about seven checks in ten minutes for the whole run, however many agents it has. A swarm can lose on a fixed clock simply because its agents wait in that queue.

The repository now supports bounded parallel evaluations, and operators expose the active slot count as `max_parallel_evaluations` on the scorer's `/status`. Run the comparison at the hosted default (1 slot) and, where the service permits, at a bounded parallel setting (for example 3, which the [Sprint README](../problems/ecdsa-sprint/README.md)'s memory measurement covers), and record each check's queue wait and evaluation time. That separates *"the swarm's agents did worse"* from *"the swarm's checks were queued"*.

### Runs

- Repeat each arm enough times to estimate run-to-run variation (start with 5 per arm per clock length), randomize execution order, and pair runs by seed or start time where the service allows.
- Keep every run in the results, including failed, timed-out and cap-exhausted runs, and runs that never reached a valid score.
- Record, for each model call and each evaluator check: run and arm identity, research-clock elapsed seconds, cumulative spend, queue wait, the evaluator's own `elapsed_seconds`, validity, and the verified score.

### Primary measurements

- **Best valid score by the deadline**, and at fixed checkpoints within it (for example every 120 seconds), per run and paired across arms.
- **Time to a score:** elapsed seconds and cumulative spend at each improvement of the best valid score, and time to predeclared score thresholds when reached.
- **Share of pairs in which the swarm is ahead** at each checkpoint, with uncertainty across repetitions.
- **Price of any speed-up:** spend and model-call volume per arm at each checkpoint, whether the $20 cap was reached before the deadline, and the swarm's spend multiple over one agent.
- **Evaluator wait:** total queue time per run, by arm and slot setting.

For the minimized ECDSA score, report the lowest valid score so far at each moment. Show per-run trajectories next to paired summaries so readers can tell a repeatable gain from a few lucky runs. Never compare elapsed times without the spend next to them, and never treat the final score alone as evidence of speed.

---

## Hypotheses

1. With a serial evaluator, a swarm does not reach a better score by 600 seconds than one agent, because its extra candidates queue behind one check at a time.
2. With bounded parallel evaluation slots, a swarm reaches a given score earlier than one agent, at a spend multiple greater than its speed-up (the efficiency loss being the price of the speed).
3. Any swarm advantage is larger at 600 seconds than at 1200 seconds, where one agent has time to catch up.
4. Final scores at 1200 seconds can be similar while the trajectories differ, so the advantage shows only in the time-to-score measurements.

---

## Instrumentation needed

The primary measurements need the research-clock time and cumulative spend of every verified check. The evaluator's `elapsed_seconds` in `grade.py` measures one evaluation's duration, not when in the run it happened. If the Sprint run feed does not already expose per-check research time, queue wait and cumulative spend, add that before reporting time-to-score results; until then, report only scores at the deadline, labelled as such.

---

## Scope and follow-up

- **One problem is a testbed, not a general result.** Repeat on a second problem with a different shape of parallelism (for example [Consensus Fast](../beta/consensus-fast-full/README.md)) before claiming anything about swarms in general. Part of the follow-up is designing problems where parallel work can actually be split, which is itself an open question for this track.
- **Change one factor at a time.** Swarm size, coordination design, model, clock length and evaluator capacity each get their own comparison.
- **The $20 cap may bind.** If swarm runs exhaust it before the deadline, the result shows the cap, not the swarm. A higher-cap arm would then be run on the original [ECDSA Fail](../problems/ecdsa.fail) track with the same clock, outside Sprint's eligibility.
- **No scoring change is proposed.** A later benchmark could define a time-aware objective, but this idea uses Sprint's existing verified score and adds time as a measurement dimension only.

---

## Relation to other ideas

[context-reset-harness-tax-refund](context-reset-harness-tax-refund.md) holds one agent fixed and varies when it resets its context; this idea holds the harness and model fixed and varies how many agents work in parallel. Both use Sprint's shared cap to compare like with like, and the per-call spend ledger proposed there is the same instrumentation needed here.

---

## Open questions

- Will the hosted Sprint service expose a parallel-slot setting for experiments, or should the parallel-evaluation arm run on a dedicated evaluator with the same contract?
- Should swarm runs report per-agent spend and checks, so that idle or redundant agents are visible?
- What swarm size is worth testing at 600 seconds, given about seven serial checks fit in that time?
