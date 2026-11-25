# Consensus Fast — unqualified protected-stage draft

Problem ID: `consensus-fast-full`; proposed release: `draft-v1`.
This is a faithful source draft of the full **development** track, not a
qualified OpenRSI problem or an approved release.

The research goal is proof-certified secret-sharing-based asynchronous consensus
with lower simulated decision latency. The scalar nanosecond minimization score
already matches OpenRSI; no inversion, normalization or alternate metric is
proposed. `content/problem/description.md` is the run statement. No additional
harness-author constraint or generality requirement is imposed.

## Sources and permissions

The challenge URL is
<https://yukon-dev.vercel.app/eigenlabs-consensus-fast-full>.
The page was inaccessible through available page/browser tools. Yukon
`benchmark show eigenlabs/consensus-fast/full --json` resolved its repository and
revision, which were retrieved through authenticated Git. Rules were derived
from that source, not guessed from the URL.

The complete per-file pin inventory is in
`content/problem/resources/SOURCES.json`. The resource tree preserves the
upstream source bytes, excluding repository agent instructions and GitHub
workflows; it contains no downloaded toolchains, caches, credentials or keys.

- [Challenge source](https://github.com/Layr-Labs/consensus-fast-dev/tree/3a4f0598f01e6ff42fad140ff07a35d1da3ca60b):
  private repository; no license file in the pinned tree, and GitHub license
  metadata is null. Redistribution rights remain unresolved.
- [Formalization provenance](https://github.com/CharlieQiu2017/async_lean/tree/5048ccab8a8914f4761a75a2a08fe76076e672da):
  preserved in `BASELINE_IMPORT.json`. Independent license lookup returned 404;
  no license is inferred.
- [Simulator provenance](https://github.com/ChunjiangChe/BFT_simulator/tree/dc2a8e0154c0b6ed590e2b19f733ac02d595653e):
  preserved in `simulator/UPSTREAM.json`. Independent lookup returned 404;
  no license is inferred.
- Lean `4.35.0`, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
  transitive dependencies are pinned in the preserved Lake files and the new
  `environment.json` download recipe. Dependency source/binary license notices
  must accompany any future runtime distribution. Downloaded archives stay
  outside Git; prepared development images remain local.

Obtain the applicable reuse/distribution permissions before pushing these
private-source copies to a broader audience or publishing a package.

## Delivery contract and runtime gap

The updated tools at
`/CHECKOUT/problem-check-delivery` accept this
existing problem folder directly. `environment.json` declares Linux ARM64,
integer nanosecond minimization, resource ceilings, artifact format, pinned
dependencies and verification gaps. The official Lean release has a Linux
ARM64 asset; the upstream wrapper's x86 preflight does not establish an
intrinsic architecture requirement. The supplied manager report confirms a
native ARM64 Docker backend and a successful cached dependency build, followed
by an image-export failure. No full ARM64 evaluator run is claimed.

**Required capability: `isolated-candidate-subprocess-v1`.** The updated local
Docker checker now implements it. The stage wrappers and simulator callback adapter are now implemented; see
[stages/README.md](stages/README.md). They still need actual Docker qualification.
Docker and authenticated manager access now work. The native dependency,
evaluator and reference images built successfully. The first baseline attempt
compiled its Lean roots, then exposed an output-collection bug for an unused
helper module. The adapter now transfers built modules and requires both root
outputs; unused files do not need compiled artifacts.
Later checks passed baseline compilation, audit and extraction, exposing input
transfer limits that have now been corrected using measured artifact sizes.
Consult the current source-bound check report for full evaluation and score results.
See [RUNTIME.md](RUNTIME.md) for dependency and
runtime qualification work. Mac attested execution remains unsupported.

`Dependencies.Dockerfile` now includes offline library and auditor compilation.
The evaluator image builds the protected worker and independent trusted simulator.
The scorer uses the platform stage API and the upstream aggregation formula; it
never loads candidate native code or substitutes the documented baseline score.
The local development image reuses the prepared layers directly, avoiding a
second 15.3 GiB filesystem copy. Deleted download archives remain in earlier
layers; publication archive size is unqualified. Dependency pins live in
`dependency-lock.json`; their equality with `environment.json` is checked.
Mathlib compilation uses 68 separately cached batches, so a later timeout does
not discard every successful batch, and runtime-note edits do not invalidate
library compilation. Installed sizes are logged before export.
The revised recipe and full evaluator path remain unqualified until
Docker checks pass.

The old `host_evaluate.py` is retained as unqualified historical maintainer work.
It is not the delivery path and is not invoked as a workaround for unsupported
isolation. No host Docker socket is passed to grading code. Upstream's known
compiled-output and proof-to-executable trust limitations remain explicit.

## Fixtures and checks

The reference harness copies the source-supplied baseline into `submission/`
without model calls. The baseline's **upstream documented** result is
61,459,150 ns; this is the expected value in `checks.json`. A local measurement
must come from the trusted evaluator's result in the check report.
Fixtures include that full source, an admitted certificate, a
lexically permitted but incorrect proof term, an unexpected candidate score
file, and an empty answer. The new checker adds the absent-directory case and
runs all fixtures and the complete reference harness twice from fresh state.

```sh
cd /CHECKOUT/openrsi-problems
python3 -m unittest discover -s problems/consensus-fast-full/unit_tests -v

cd /CHECKOUT/problem-check-delivery
uv run --locked python script/problem.py check \
  /CHECKOUT/openrsi-problems/problems/consensus-fast-full \
  --runtime docker --local-only \
  --manager http://127.0.0.1:8000 \
  --project-id 38e48c8f3c9047dbb54eb9edc225e67b \
  --output /CHECKOUT/openrsi-problems/local/checks/consensus-fast-full-UNIQUE
```

Unit checks exercise data transport, rejection, resource/profile aggregation and
the reference harness locally. They are not Lean verification or simulation.
Keep output outside the problem and choose a new directory on each run.
Local-only checks retain reports and image identities without publication archives.
The source and report must not be labeled ready for publication.
