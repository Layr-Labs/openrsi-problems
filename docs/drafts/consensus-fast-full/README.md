# Consensus Fast development draft

This draft PR is the development record for importing **Consensus Fast — Full
Development Track** into OpenRSI. Continue on branch `problem/consensus-fast-full`
and in [`problems/consensus-fast-full`](../../../problems/consensus-fast-full).
Update the same PR with source changes, check evidence and remaining work.
The manager is an optional local view, not a prerequisite for development.

**Current status: complete local Docker checks passed.** Native ARM64 and
emulated AMD64 each passed all seven cases twice. The valid baseline and both
fresh reference-harness runs measured **61,459,150 ns**, with identical results
across architectures. This remains a development source-review PR; Mac
attestation, native x86 hardware and publication are unqualified.

Personal checkout paths in the retained evidence use `/CHECKOUT/` placeholders,
and archive owner fields are normalized. Test outcomes, scores and source/tool
identities are unchanged; inventory hashes describe these redacted copies.

The branch was reconciled with `main` at `e09ea39` on 2026-11-30. Only import
lists conflicted; the problem source hash is unchanged. The shared Docker
verification loop passed **135 regression tests with zero test skips, 26 fixture
checks / 52 grades, package replay and four seeded fault checks** in 96.767
seconds. See the [reconciliation evidence](evidence/reconcile-20261130/summary.json)
and compressed logs. The report records the tested commit and its signed
equivalent with the same Git tree. The full Consensus reports below retain their original
tool hash; they were not rerun with the reconciled tools. Verification still
excludes native Linux x86, ECDSA case selection and containerd referrers on this
Mac's classic image store.

The [latest Astra attempt](evidence/astra-20261130/summary.json) completed actual
model execution: stock Codex 0.167.1, `us.openai.gpt-6-astra`, high reasoning,
25 requests and $2.033976 normalized usage. The gateway stopped further requests
after the final call crossed the $2 soft budget. Astra edited message compression,
but the trusted evaluator rejected its saved candidate at Lean compilation/proof
checking; **no candidate score or improvement was obtained**. The native ARM64
Docker run used a local Dungeness Bedrock adapter outside this PR. Provider billed
cost is unknown. Its unmodified report and proof-error excerpts are retained.

## Task and evaluation

Participants submit harnesses. The initial workspace supplies the pinned Lean
baseline; a harness writes `submission/Solution.lean` and
`submission/ConsensusCandidate/` sources. The trusted evaluator checks the
certificate, extracts and compiles the protocol, and grades it in the local
simulator. A candidate's claimed score is not accepted.

The profile is `consensus-fast-dev-v2`: 11 scenarios, three execution indices
each. Required honest nodes must complete, and upstream correctness and resource
checks must pass. Each execution's latency is the last required honest commit
timestamp plus 10,000 ns. The score is the ceiling of the equal-weight mean of
scenario means, computed with exact arithmetic. Lower is better; run budgets
are execution limits, not the score.

The upstream documented baseline and both locally measured cached-build
baselines are **61,459,150 ns**.

The adapter declares five protected stages: proof compilation, certificate
audit, extraction, native compilation and protocol execution. Only the protected
worker loads the candidate native library. The separate trusted simulator
validates callback responses and computes the score.

## Complete local checks

The [summary](evidence/full-cached-20261125/summary.json), unmodified
[ARM64 report](evidence/full-cached-20261125/arm64-report.json) and
[AMD64 report](evidence/full-cached-20261125/amd64-report.json) bind source
`bd6ac60ca3f99e04c5af7008ea1eb93bd27148a6260e760252cdb866acedf750`
and tools `354e3412e734c8b37b22196dd7a0b83e9ba87da0d1b598da3d7eb62af630e372`.

| Case | Both attempts, on both architectures |
| --- | --- |
| Valid baseline | Evaluated: 61,459,150 ns |
| Invalid proof, invalid certificate, unexpected file | Rejected without a score |
| Empty submission, absent candidate directory | Rejected without a score |
| Fresh reference harness | Evaluated: 61,459,150 ns |

Each architecture completed 132 real simulations: four graded candidates with
33 executions each. Each recorded 78,672 callback exchanges, with a largest
encoded callback of 1,133 bytes. All outcomes, including individual scenario
latencies and rejection reasons, were identical across repetitions and targets.
The reference harness copies the supplied baseline; it makes no model calls.

The [agent CLI review](evidence/full-cached-20261125/cli-review.json) records
three validation/error-reporting fixes in commit `a9a5f1e`. The
[regressions](evidence/full-cached-20261125/regression.log) passed: 73 tests run,
five skipped, including all 38 prepared problem tests. This is an agent code
review, not independent GitHub approval. CLI review receipts were generated
successfully for both full reports.

The [inventory](evidence/full-cached-20261125/inventory.json) hashes the reports,
review receipts and compressed complete logs. Completed baseline-trial scratch
was reclaimed during disk pressure only after results and stage evidence were
saved and no container used it; the
[cleanup record](evidence/full-cached-20261125/scratch-cleanup.json) records those
paths. Active trials and frozen inputs were preserved. No images were published.

A separate [stock Codex 0.167.1 / `gpt-6-astra` high experiment](evidence/full-cached-20261125/stock-codex-attempt.json) failed at the
Dungeness gateway before any upstream model call (`conversation_history_rejected`,
`input[0].type`). The runner then graded its unchanged starting baseline at
61,459,150 ns. Its report's `passed: true` describes that candidate's grading,
not successful model execution: harness exit code was 2, model requests/tokens
and cost were zero. A proposed direct CLI retry did not start because permission
for execution without the gateway's cost cap remained blocked.

## Earlier cached-build evidence

The [summary and hashes](evidence/cached-20261125/summary.json) and unmodified
[ARM64](evidence/cached-20261125/arm64-report.json) /
[AMD64](evidence/cached-20261125/amd64-report.json) reports bind source
`bd6ac60ca3f99e04c5af7008ea1eb93bd27148a6260e760252cdb866acedf750`
and tools `01eae7e2cd2b881772e8874fc40cd09b5e545ffec0dfd25ba371f60f406fb97a`.
Each run built the dependencies/evaluator/reference harness, generated the
baseline, passed the real proof/audit/extraction/native compilation stages and
completed trusted simulation.

| Docker target | Execution | Simulations | Score (ns) | Total run time |
| --- | --- | --- | --- | --- |
| Linux ARM64 | Native | 33 | 61,459,150 | 1,106.86 s |
| Linux AMD64 | Emulated on ARM64 | 33 | 61,459,150 | 1,470.21 s |

These elapsed times include preparation and grading. No native x86 machine was
tested. The runs use Docker 29.9.3 on a daemon with 14 CPUs and 40,041 MiB RAM;
individual stages retain their declared limits. There were no model calls or
image uploads.

The recipe replaces full Mathlib compilation with 9,031 official cache objects
(455 MB downloaded), pinned in a 500 KB compressed checksum manifest. It selects
the matching Lean 4.35.0 archive for each architecture, verifies the restored
library with `lake --no-build`, and compiles only the Consensus framework,
auditor and candidate-specific code. Missing cache objects fail explicitly.
Permission normalization happens in the extraction layer to avoid a second copy
of the library.

The authoring CLI adds bounded checksum-manifest expansion, concurrent verified
downloads and explicit selection among declared architectures. Isolation and
scoring are unchanged. [Repository regressions](evidence/cached-20261125/regression.log)
passed: 70 tests run, five skipped. All [38 problem unit tests](evidence/cached-20261125/problem-tests.log)
passed. These logs contain intentional failure cases; they do not substitute for
the complete Docker checks recorded above.

## Historical evidence

The [unaltered historical report](evidence/20261123-interrupted/report.json) binds
the source **before the baseline deduplication**, SHA-256:

```text
348598886933114212647591b287b931c10f92d2d88118cccd6947e3de2d371e
```

It records native Linux ARM64 Docker 29.9.3, 14 CPUs and 40,041 MiB RAM. The
dependency, evaluator and reference images built successfully. The protected
proof, audit, extraction and native compilation stages exited zero.

The [scorer log](evidence/20261123-interrupted/logs/005-scorer.log) contains 21
completed simulations across seven scenarios, then starts
`honest-behaving-n10`, index 0. The [protected-stage evidence](evidence/20261123-interrupted/logs/protected-10e2e6e5d7c34ca4b75da005d2d426b2.json)
records the final protocol session as cancelled. The report retains
`passed: false`, an empty `checks` list and no final score. Cancellation does
not establish a candidate failure or an architecture blocker.

The completed samples recorded 3,948 callback exchanges and a largest encoded
callback of 1,133 bytes. These measurements cover only those samples; they do
not establish that every scenario or candidate fits the declared limits.

The [inventory](evidence/20261123-interrupted/inventory.json) hashes the exact
retained report and selected logs. These are historical development evidence,
not an exported package suitable for `--prepared` replay. Large images, caches
and generated candidate artifacts remain outside Git.

The [2026-11-25 validation](evidence/validation-20261125.json) confirmed the
same source hash. All 26 adapter unit tests passed. Repository regression checks
passed 67 tests with five Docker integration tests skipped; the
[regression log](evidence/regression-20261125.log) includes synthetic failure cases. Those tests cover parsing, policy, aggregation, transfers and
synthetic stage outcomes; they do not replace real Lean/simulator grading.

The [deduplication check](evidence/deduplication-20261125.json) verified that one
baseline and three overlays recreate the five original fixture/workspace copies.
The subsequent [pinning check](evidence/pinning-20261125.json) removes upstream
source and its generated inventory from Git: a revision and tree checksum now
materialize the same bytes during preparation. Active evaluator/build inputs are
unchanged. These packaging changes alter the source hash; the historical Docker
report does not qualify the current source.

## Terminal workflow

From the canonical repository root, use the problem's preparation helper. It
materializes the workspace/fixtures, then calls the existing authoring CLI:

```sh
# Once per fresh checkout; reuse an existing upstream repository if available.
git clone git@github.com:Layr-Labs/consensus-fast-dev.git local/consensus-fast-upstream
python3 problems/consensus-fast-full/develop.py \
  --upstream local/consensus-fast-upstream prepare

python3 problems/consensus-fast-full/develop.py validate
python3 -B -m unittest discover -s problems/consensus-fast-full/unit_tests -v

# Full offline fixtures and repeated reference-harness evaluation.
# Omit --output to allocate a fresh evidence directory automatically.
python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register

# One offline harness experiment, using the reference harness by default.
# Supply --harness /absolute/path/to/harness for another harness.
python3 problems/consensus-fast-full/develop.py run-draft \
  --output /absolute/path/to/new-run-output
```

Run with the repository's locked Python dependencies installed. On this Mac,
`UV_NO_CONFIG=1` avoids a global uv package-age setting conflicting with the
lockfile, and `TMPDIR=/private/tmp` avoids symlinked temporary paths. These are
per-command environment settings; no security checks or lockfile are changed.

Preparation requires access to the pinned upstream repository once. Its checkout
need not be clean or at that revision: only the pinned committed objects are read.
Generated sources, inventories and fixtures are ignored only by Git; the
authoring CLI includes their complete bytes in snapshots and reports.
Repository CI without upstream access runs the dependency-free pinning tests and
explicitly skips upstream adapter tests. Local prepared-source tests still cover
the full adapter. See the pinning report for both modes.

`--local-only` uses Docker build caches and skips publication image exports.
It does not skip evaluator stages or convert an incomplete check into a pass.
Do not run duplicate full checks concurrently or change source/tools during a
check. Inspect and retain existing caches before requesting another costly
dependency build.

To also update the existing local manager draft, replace `--no-register` with:

```sh
--manager http://127.0.0.1:8000 \
--project-id 38e48c8f3c9047dbb54eb9edc225e67b
```

That project remains attached to the existing source folder:
`/CHECKOUT/openrsi-problems/problems/consensus-fast-full`.
The original local delivery is
`local/checks/consensus-fast-full-20261123-10`.
The supplied authoring checkout is
`/CHECKOUT/problem-check-delivery`; it can still
accept this source folder by absolute path. The canonical branch now contains
the merged protected-stage and local-check tools. Record the actual tool hash
on every new check rather than assuming equality with historical tooling.

## Next work in this PR

- [x] Complete real baseline evaluation with official caches on native ARM64 and
      emulated AMD64; compare all 33 outcomes without changing scoring semantics.
- [x] Reject invalid and missing candidates through the actual evaluator.
- [x] Complete both reference-harness runs and repeated candidate scoring in
      fresh containers; retain the new source-bound report and diagnostics.
- [x] Execute all baseline scenarios within the declared protected-stage limits.
      This does not qualify arbitrary candidates or resolve callback timing gaps.
- [x] Generate the CLI review receipt after the complete fixture check passes.

## Sources and remaining qualification gaps

- [Challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full)
- [Pinned upstream source](https://github.com/Layr-Labs/consensus-fast-dev/tree/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b)
- [Rules](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/RULES.md)
- [Evaluation specification](https://github.com/Layr-Labs/consensus-fast-dev/blob/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b/docs/performance-evaluation.md)
- [Upstream revision, tree checksum and license provenance](../../../problems/consensus-fast-full/upstream.lock.json);
  preparation generates the per-file inventory at `content/problem/resources/SOURCES.json`.
- Formalization provenance: `CharlieQiu2017/async_lean` at
  `5048ccab8a8914f4761a75a2a08fe76076e672da`.
- Simulator provenance: `ChunjiangChe/BFT_simulator` at
  `dc2a8e0154c0b6ed590e2b19f733ac02d595653e`.

Both the destination and upstream repositories report **internal** visibility
as checked before this source PR. Upstream has no resolved redistribution
license; the imported formalization/simulator permissions also remain unresolved.
Internal source review does not grant permission for wider distribution.

The released Mac attested VM lacks protected stages and an unsigned-draft
execution interface. Docker results do not qualify it. Publication archive size
is unqualified: prepared dependency images occupy about 12 GiB uncompressed
including layers, while the current compressed publication limit is 2 GiB.
No fitting release archive has been demonstrated. No release archive, signature,
catalog entry or verifier approval is created by this PR.

Upstream imported-proof-object trust, compiler/runtime/ABI behavior,
proof-to-executable correspondence and the worker's per-callback time checks
remain assurance gaps. Separate containers and successful samples do not close
them. See the report's `verification_gaps` and
[`stages/README.md`](../../../problems/consensus-fast-full/stages/README.md).
