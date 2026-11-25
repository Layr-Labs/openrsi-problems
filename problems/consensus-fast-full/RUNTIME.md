# Runtime and qualification status

The development target is Linux ARM64 with Lean 4.35.0. Its official ARM64
archive is pinned in `environment.json`. No intrinsic x86-only requirement has
been established. The saved manager check identified native Linux ARM64 Docker
29.9.3 with 14 CPUs and 40,041 MiB of memory and successfully reused the dependency
build. It failed while exporting that image, before building the evaluator or
measuring a score. The selected Mac VM is separate from Docker authoring; no current Mac
attested compatibility is claimed.

Authenticated discovery from the running manager on November 23 now selects
`/HOME/Documents/test/mac1/openrsi-space-dev/local-data/runtime/gpt-catalog-88152dd-16g`.
Its `image-manifest.json` reports `aarch64`, image ID
`e6dacf4a8aca884bbdd8513380889e3448e0b43cd06d0808f216edc29ef4954d`,
8 GiB RAM and one vCPU. Its runtime digest is
`27502d070de5be6daf0a290fbf7ff5908451e03aff90a6e8d1b6366a73df5b45`;
scratch is 16 GiB. The image-manifest SHA-256 is
`ff6809116df4ed5e24c8c150c2b939ea0548a41fb1187dbf502d1bdfe519939f`.
No protected-stage capability is advertised and no Mac VM execution was started.
The filtered API and manifest evidence is retained outside source at
`local/consensus-fast-selected-runtime.json` in the canonical repository.

An older saved manager configuration at
`/HOME/Documents/test/mac1/openrsi-space-dev/local-data/mac/config.json`
selects `/HOME/Documents/enchantment/local/byte-transfer/vm-byte-v1-16g-try3`.
Its `image-manifest.json` reports `arch: aarch64`, image ID
`6175b6a7a8722cd72017d9c9baa36eb1b103063afc1df40abdf98cd8eca79f05`,
and an 8 GiB/one-vCPU resource profile. Its manifest records a 16 GiB scratch
device and runtime digest
`fe73040b4560acd701bb8829ae6cccc1ec1324d7aadadd1cc1caf6156742dc24`.
The selected pins file is
`/HOME/Documents/enchantment/local/byte-transfer/enchantment/runner/runtime-pins.json`
(SHA-256 `f7b98399564b60f6a27f0b3dd4235725cbb3c9c964af92e98bd77f5b19abafdd`).
Those older files differ from the live manager selection above. Neither
configuration observation qualifies an exercised VM. The declared protected stages require four CPUs and
10 GiB plus the scorer; this saved VM profile does not satisfy those allocations.

## Implemented preparation and evaluation

`Dependencies.Dockerfile` installs the digest-pinned Python/native build image,
the hash-pinned Lean release and nine Lake packages. `prepare_libraries.py`
rewrites only dependency locations to the downloaded local paths, preserves
library options, builds Mathlib including C artifacts, and independently compiles
the consensus framework and auditor. The 8,624 Mathlib modules are selected in
68 batches of at most 128 roots; Lake resolves each batch's prerequisites.
Each completed batch is a separate Docker cache layer. A final complete-library
build checks coverage and the original C facet. No candidate is built during preparation.
`dependency-lock.json` contains stable dependency inputs; mutable runtime notes
are copied and checked after library preparation. Editing those notes therefore
does not invalidate the expensive compilation layers.
The pinned ProofWidgets archive includes its JavaScript assets and Lake trace.
The manager's successful cached build is evidence of dependency preparation,
but its retained log does not contain the original compilation details.
No online Lake cache command,
package installation or candidate access to dependency caches is used.

The current recipe uses a separate final image stage to copy only installed
`/opt` contents. This excludes downloaded archives retained in the old image's
earlier layers while preserving all installed tools, sources, libraries and
license notices. Installed sizes are logged before export. This change has not
yet been built or exported; it does not establish that the final package fits.

`build.py` validates/seals source into one bounded JSON artifact. `score.py` now
orchestrates the five declared protected stages and validates their outcomes.
It runs the trusted simulator with a callback proxy; the generated native library
is loaded only inside the protected protocol worker. See `stages/README.md` for
input/output boundaries, serialization and remaining timing/transport gaps.
The legacy `host_evaluate.py` is not used by this path.

The pinned upstream simulation profile, 11 scenarios, three execution indices,
seven derived random streams and exact Fraction-based aggregation are retained.
The score is the ceiling of the equal-weight mean decision latency in nanoseconds;
lower is better. Runtime budgets are ceilings, not the scoring rule.

## Resource declarations

- Reference harness and source packaging: 512 MiB, one CPU, 60 seconds each.
- Trusted scorer: 2 GiB, one CPU, 12,000 seconds overall.
- Protected stages: 10 GiB, four CPUs, 256 PIDs, 1 GiB private tmpfs each.
- Deadlines: proof 1,800 seconds; audit 600; extraction 1,250; compilation 1,200;
  protocol 600 per protected session, with a trusted 600-second scenario check.
- Runtime preflight accounts for the scorer plus one active protected stage.
- Protocol: 8 MiB JSON messages, 1,000,000 exchanges, 1 GiB total output.
- Proof export: 1 GiB/20,000 files; extraction: 512 MiB/5,000 files;
  compilation: 512 MiB/100 files. These are transfers, not scratch quotas.
- Free staging disk request: 16 GiB, a preflight allowance, not a hard quota.

These requested limits have not been qualified against an actual baseline.
Full source compilation duration, image/package size and free disk needs remain
unmeasured. Candidate sources retain the upstream 8 MiB/file, 32 MiB total and
1,000-entry limits; the canonical source envelope is capped at 64 MiB.

## Remaining blockers and verification gaps

The coding session now has approved Docker and localhost access. Authenticated
manager discovery verified project `38e48c8f3c9047dbb54eb9edc225e67b` and this
source folder. Native ARM64 toolchain probes passed. A separate offline compile
also built the trusted simulator and protected native worker successfully;
it did not execute a candidate or measure a score.

The November 23 check at `local/checks/consensus-fast-full-20261123-2`
failed with `tools_changed`: the authoring CLI files changed during execution.
Its dependency build stopped near the one-hour deadline, before an image was
retained. A separate local run was building the same dependency recipe
concurrently. An auxiliary retention attempt was canceled before it completed;
it did not retain an image. The current batched recipe addresses loss of all
library work when one large build step is interrupted. A fresh check is required.

The successor `local/checks/consensus-fast-full-20261123-4` used the documented
`--local-only` path. All 68 Mathlib batches and the consensus framework built.
The dependency image was
`sha256:abe4a98c98907e50b7bee662204229e80b346529e78cecfc28cbc0b33cd8e790`,
and the evaluator image was
`sha256:4de2a95c55a9a295a4621e863cbc434ea2a01317b726930c6f143250eca39e9d`.
Installed `/opt` dependencies occupy about 15.3 GiB. The first protected proof
stage completed Lake compilation but failed while collecting a nonexistent
artifact for an unused source module. The collection adapter now exports only
built modules while requiring the Solution and ConsensusSim.Adapter roots.
This attempt did not reach certificate audit or simulation.

Check `consensus-fast-full-20261123-6` subsequently passed proof compilation,
certificate audit and extraction for both the baseline fixture and reference
harness. Native compilation could not start because its incoming transfer was
limited to 100 entries. The extracted baseline package contained 1,258 entries
and 184,155,079 bytes; proof imports contained 75 entries and 75,503,357 bytes.
Audit now accepts the proof stage's 1 GiB/20,000-entry limits, compilation accepts
the extraction stage's 512 MiB/5,000-entry limits, and the protocol worker accepts
a library up to the compiler's 512 MiB limit. These bounds apply to inputs and
outputs. A regression check enforces compatible successive-stage limits.
Per-simulation timing and callback sizes are recorded as diagnostics, outside the
deterministic graded result.

The development recipe now retains prepared layers directly. The prior final
stage copied the complete 15.3 GiB `/opt` tree, consuming substantial extra local
storage during iteration. Removing that redundant copy preserves the installed
filesystem and isolation boundaries. Earlier layers still contain deleted
download archives, so this is not a publication-size optimization. The named
local image `consensus-fast-prepared-cache:20261123` retains completed library
layers independently of the checker's temporary image tags.

The supplied manager evidence is at
`/HOME/Documents/test/mac1/openrsi-space-dev/local-data/dashboard-state/problem-projects/38e48c8f3c9047dbb54eb9edc225e67b/checks/95a2c04e-7518-46ef-b597-73ab590f6713/delivery/report.json`.
That report binds the previous source hash
`020e44789217b4cce7fee918f7ab6033d5ceece2361f0d4dfe4d695b15957986`.
Its error combined a deadline and 16 GiB staging limit, so the actual export
failure cause is unresolved. The updated platform exporter has separate size
and timeout diagnostics and a 32 GiB raw staging limit; its compressed image
and package limits remain 2 GiB. Development checks now omit publication archives;
export size and publication packaging remain unqualified.

The implementation has host-safe parser, policy, recipe, transfer-bound and
synthetic aggregation unit tests. Consult the current source-bound check report
for native compilation, simulation and repeated end-to-end results. The fixture's
expected 61,459,150 ns is from upstream `DEV_BASELINE.json`; only actual evaluator
output establishes a local measurement.

The callback action-batch ceiling and timing differences are explicit in
`stages/README.md`. Imported proof-object trust, compiler/runtime/ABI behavior and
proof-to-executable correspondence remain open upstream assurance gaps. Separate
containers and a successful future smoke test do not close them.

The private upstream repository and imported formalization/simulator lack resolved
redistribution permissions. Dependency licenses are retained in their archives.
The source remains a private draft; no publication, signing, verifier approval or
paid run is authorized. The released Mac attested runtime still lacks protected
stages and an unsigned-draft check interface.
