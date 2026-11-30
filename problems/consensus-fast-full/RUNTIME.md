# Runtime requirements

The evaluator requires Linux Docker with
`isolated-candidate-subprocess-v1`, initial workspace support and offline
candidate preparation/scoring. It supports ARM64 and AMD64 toolchains.
[Retained check reports](../../docs/drafts/consensus-fast-full/README.md)
distinguish native and emulated execution and identify the tested source.

`build.py` seals bounded Lean source into JSON. `score.py` orchestrates five
[protected stages](stages/README.md). Candidate native code runs in the protocol
worker; trusted simulator state and scoring remain outside it. Prepared
dependencies are immutable to candidate stages. Evaluation installs no packages.

## Limits

[`environment.json`](environment.json) is authoritative. The largest protected
stage allocation is 10 GiB RAM and four CPUs. The trusted scorer has a
12,000-second deadline; individual proof, audit, extraction, compilation and
protocol stages have separate limits. The 16 GiB free-disk preflight is an
allowance, not an enforced scratch quota.

Protocol sessions allow 8 MiB JSON messages, 1,000,000 exchanges and 1 GiB total
output. Baseline measurements do not establish that every candidate fits these
additional runtime ceilings. Transport consumes wall time but contributes no
simulated latency.

## Qualification gaps

- Docker authoring checks do not qualify Mac attested execution. The Mac runtime
  assessed during development lacked this protected-stage API; a selected VM
  needs its own integration and resource checks.
- AMD64 has been exercised under emulation on ARM64, not on native x86 hardware.
- Publication export and the 2 GiB compressed-package limit are unqualified.
  Use `--local-only` during development to avoid exporting large images.
- Imported-proof-object trust, compiler/runtime/ABI behavior and
  proof-to-executable correspondence retain upstream assurance gaps.
  The worker's per-callback watchdog is not independently trusted; the platform
  enforces the outer stage deadline. See the adapter's timing explanation.
- Upstream and imported formalization/simulator redistribution permissions
  remain unresolved. Successful tests do not authorize publication.
