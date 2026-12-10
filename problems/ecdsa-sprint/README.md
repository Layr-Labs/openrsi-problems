# ECDSA Sprint

Develop the best valid ECDSA circuit within **20 minutes** and **$20 of model
usage**, shared across the whole harness. Compare research loops, parallel agents
and agent swarms under the same limits.

This is a research track using the existing ECDSA problem, including its
paper library, blank scaffold, candidate interface and trusted evaluator.
It does not introduce another evaluator or VM. The exact published contract is
pinned in [track.json](track.json). Check the selected evaluator's
`/public/problems` endpoint for the deployed track and contract.
Do not substitute an unpublished source revision for that contract.

## Rules

- Start from the assigned blank scaffold and use the supplied papers during the
  run. Submit a general-purpose harness; do not preload ECDSA solutions,
  problem-specific strategies, selected papers or notes from previous runs.
- All agents share one **$20 normalized model-usage cap**, one **1200-second
  research period**, and the existing **4 CPU / 4 GiB** agent allocation.
  Parallel agents do not receive additional budgets or resources.
- The trusted evaluator runs with an **8 GiB / 4 CPU** container envelope on the
  standard `c7i.xlarge` (`8 GiB / 4 vCPU`, no-swap) execution VM, serving **1**
  active evaluation at a time by default (additional concurrent `evaluate` calls
  queue while the research clock runs). Measured on an `11.6M`-op production
  circuit, 1 evaluation peaked at `0.62 GiB` anonymous (`1.54 GiB` including
  file cache) and 3 concurrent evaluations peaked at `1.83 GiB` anonymous
  (`3.78 GiB` including file cache). Operators configuring parallel slots expose
  the active slot count via `max_parallel_evaluations` on
  `GET $DEV_SCORER_URL/status`.
- The clock starts when the prepared harness begins execution. Model calls,
  tools and requested evaluations count. Queueing, source review, image building
  and provisioning do not count.
- At the deadline the runner stops research and preserves the candidate and
  evaluation evidence. Independent final verification may finish afterward;
  it does not give the harness more research time.
- The score remains **average executed Toffoli count × peak qubits**, minimized
  among valid circuits. Time is an execution cap, not a new score or tie-breaker.
  Keep the best valid candidate after each successful evaluation.

## Run

Use the normal ECDSA local-run and remote-submission workflow, selecting the
advertised `ecdsa.fail` / `v1` contract. Set:

```json
{
  "max_model_credits": 20,
  "limits": {"max_seconds": 1200, "max_model_tokens": null}
}
```

These fields belong in the evaluation configuration alongside the selected model
and model access. Smaller caps are allowed. Local evidence must match the harness
and cover the requested remote budget. Authenticate with the selected service
and confirm it advertises Sprint before submitting.

The original ECDSA track keeps its rules and full history. Sprint is a separate
comparison track: `/public/runs?track=ecdsa-sprint` on the selected evaluator
includes only runs against the exact contract requested within both caps. A
larger-cap run that stopped early cannot qualify. Eligible runs can appear on
both boards. The server derives eligibility from the recorded request; no
harness-supplied track label is needed. The original feed remains at
`/public/runs`.

`track.json` is an operator deployment policy that reuses a published problem.
It is not a standalone `definition.json` package or a second source for the
ECDSA evaluator. A track may optionally declare a `runtime` block (`workspace`,
`evaluation`, `vm_tier`) as documented in the
[preparation and delivery contract](../../docs/check-contract.md#hosted-runtime-and-research-track-resources),
and can be validated with `python3 script/problem.py validate problems/ecdsa-sprint`.

## Deployment

Promotion out of `beta/` changes source maturity, not server availability.
Operators must pin the merged repository commit and
`problems/ecdsa-sprint/track.json` in the service's track configuration, then
verify the track in `/public/problems` and its filtered run feed before enabling
the dashboard. Existing dev deployments pinned to the old commit and beta path
remain valid until updated together.

The track now allows 1200 seconds instead of 600; its $20 cap, ID and ECDSA v1
contract remain unchanged. Previously qualifying ten-minute runs still qualify.
Update the service's track configuration and expected release inventory together;
a repository merge alone does not change an already deployed limit. This requires
no new evaluator package, problem release, or changes to existing receipts.
