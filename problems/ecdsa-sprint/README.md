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
  research period**, and the same workspace. Parallel agents share these limits.
- The package declares the large VM tier. Read the assigned task for the
  active evaluation concurrency. Waiting for a candidate evaluation counts
  toward research time.
- The clock starts when the prepared harness begins execution. Model calls,
  tools and requested evaluations count. Admission queues, source review, image building
  and provisioning do not count.
- At the deadline the runner stops research and preserves the candidate and
  evaluation evidence. Independent final verification may finish afterward;
  it does not give the harness more research time.
- The score remains **average executed Toffoli count × peak qubits**, minimized
  among valid circuits. Time is an execution cap, not a new score or tie-breaker.
  Keep the best valid candidate after each successful evaluation.

## Run

Use the [shared ECDSA package](../../README.md#ecdsa-execution-package)
for a local test with interactive evaluation. Select an evaluator advertising
the same `ecdsa.fail` / `package-dev-v1` contract and add these flags to your
funded submission.

```sh
--problem ecdsa.fail --track ecdsa-sprint --max-seconds 1200 --budget 20
```

Smaller caps are allowed. Local evidence must cover the requested remote
budget and match the harness, model and package. Legacy Compose records cannot
be relabeled as package evidence.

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

Pin the reviewed repository revision and compare the prepared worker's
`problem-set.json` with the [registered contract](../../packages/ecdsa.fail/package-dev-v1/problem-set.json).
The digest covers the complete single-element array, including the exact
evaluator image. Use the qualified hosted image. Stop if the digest differs.

Register the package once and point Sprint at it using `track.json`. Keep the
previous v1 worker configuration for rollback. Check the advertised binding and
filtered run feed before switching traffic. The old v1 history and receipts keep
their original identity. They do not qualify as package runs.
