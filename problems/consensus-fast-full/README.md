# Consensus Fast — full development track

Harnesses produce Lean consensus protocols and correctness certificates. The
trusted evaluator checks the certificate and minimizes simulated latency on the
pinned `consensus-fast-dev-v2` profile. See the [task statement](content/problem/description.md)
and [protected-stage adapter](stages/README.md).

**Development draft:** the original native ARM64 baseline run measured
**61,459,150 ns**, matching upstream. This does not establish a repeated full
fixture pass or qualify the newly cached dependencies on both architectures.
[Development evidence and remaining work](../../docs/drafts/consensus-fast-full/README.md)
are maintained on the same source PR.

## Develop

From the repository root:

```sh
# Once: use an existing upstream checkout, or clone it into local/.
git clone git@github.com:Layr-Labs/consensus-fast-dev.git local/consensus-fast-upstream
python3 problems/consensus-fast-full/develop.py \
  --upstream local/consensus-fast-upstream prepare

python3 problems/consensus-fast-full/develop.py validate
python3 -B -m unittest discover -s problems/consensus-fast-full/unit_tests -v

# Full offline evaluation; requires Docker and can take substantial time.
python3 problems/consensus-fast-full/develop.py check \
  --runtime docker --local-only --no-register

# Override the native Docker target explicitly, for example on an ARM Mac:
DOCKER_DEFAULT_PLATFORM=linux/amd64 \
  python3 problems/consensus-fast-full/develop.py run-draft \
  --output local/consensus-fast-amd64
```

[`upstream.lock.json`](upstream.lock.json) pins the upstream Git revision, tree
checksum, exclusions and license provenance. Preparation reads that committed
tree from the supplied checkout, preserving its local edits. The upstream source
and per-file `SOURCES.json` inventory are generated locally, not committed here.
Existing prepared copies are verified and reused offline; no upstream code runs
during materialization. Missing source access produces an actionable error.

`develop.py` recreates the starting workspace and test candidates from that baseline.
[Three small overlays](fixtures) define invalid cases; `expected-trees.json`
records hashes of the original complete fixtures. Preparation executes no
upstream code and refuses to overwrite edited or unexpected generated files.

Commands forward to `script/problem.py` after preparation; CLI options are
unchanged. Prepare before calling the authoring CLI directly or registering a
fresh checkout. Generated sources are Git-ignored but included in checker
snapshots and source hashes. Harnesses and evaluators receive the complete files.

The dependency recipe downloads the matching **Linux ARM64 or AMD64 Lean 4.35.0**
release and restores the same 9,031 official Mathlib cache objects for either
target. `mathlib-cache.json.gz` is a compressed list of download URLs and SHA-256
checksums, not a vendored library or binary cache. Its objects total about
455 MB; downloads are retained in the authoring CLI's local dependency cache.
Only the Consensus framework, auditor and candidate-specific native code need
compilation. A missing or incompatible Mathlib cache fails the build instead of
silently compiling the whole library. The baseline workspace is unchanged.

The cache inventory was obtained with the pinned Mathlib revision's
`lake exe cache get- --repo=leanprover-community/mathlib4 --cache-from=master`,
using its original `lakefile.lean`, manifest and toolchain **before** any offline
path rewrites. Each resulting `.ltar` was SHA-256 pinned. Decode the manifest
with `gzip -dc problems/consensus-fast-full/mathlib-cache.json.gz` for review.
Mathlib retains its upstream Apache-2.0 license; this does not resolve the
separate Consensus upstream redistribution question.

Without prepared upstream sources, repository CI tests pinning with a tiny local
Git fixture and explicitly skips the upstream-dependent adapter suite. Prepare
first to run all problem unit tests. Neither path replaces full Docker grading.

## Sources and limits

- [Challenge](https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full);
  [upstream pin](https://github.com/Layr-Labs/consensus-fast-dev/tree/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b).
- [Source pin, exclusions and license status](upstream.lock.json).
  The upstream baseline, grader, simulator and formalization are materialized
  unchanged. Redistribution permissions are unresolved; internal source review
  does not authorize wider distribution.
- [Runtime evidence and qualification gaps](RUNTIME.md). Mac attested execution,
  native AMD64 qualification and publication size remain unqualified.
  Upstream proof-to-executable and imported-proof-object
  trust gaps remain open.
