# OpenRSI Problems

Canonical problem sources and publishing workflows for OpenRSI.

For persistent local drafts, agent registration and offline Workspace tests, see
[Manager drafts](docs/manager-drafts.md).

| Problem | Source | Purpose |
| --- | --- | --- |
| ECDSA Fail | [problems/ecdsa.fail](problems/ecdsa.fail) | Research elliptic-curve point-addition circuits |
| ECDSA Sprint | [problems/ecdsa-sprint](problems/ecdsa-sprint) | Compare ECDSA research within 20 minutes and $20 |
| Consensus Fast (beta) | [beta/consensus-fast-full](beta/consensus-fast-full) | Develop proof-certified consensus protocols |
| Echo 42 (beta) | [beta/echo.42](beta/echo.42) | Exercise execution and grading without model calls |

The [ECDSA Sprint track](problems/ecdsa-sprint) reuses published ECDSA with its
papers under a shared $20 budget and 20-minute research limit.

Experimental sources live under `beta/<problem-id>/`; other sources live under
`problems/<problem-id>/`. These folders classify source maturity, not publication
or runtime approval. See [beta problems](beta/README.md).

Each problem owns its statement, [public constraints](docs/authoring.md#public-constraints),
resources, evaluator source, package definition, and examples.
The manager downloads signed releases from the configured catalog;
solvers do not need to clone this repository.

## ECDSA execution package

ECDSA Fail and Sprint share one archive. The [build recipe](packages/ecdsa.fail/package-dev-v1/build.py)
uses the evaluator and scaffold revisions pinned by the original problem publisher.
Only the dev-specific inputs live alongside the recipe. The blank workspace,
reference circuit, trusted evaluator and matching tools are assembled in CI.

To reproduce the CI artifact locally, run these commands from a clean checkout.

```sh
uv run --locked python -B packages/ecdsa.fail/package-dev-v1/build.py ecdsa-package-dev-v1.tar
sha256sum -c packages/ecdsa.fail/package-dev-v1/SHA256SUMS
```

The [registered contract](packages/ecdsa.fail/package-dev-v1/problem-set.json)
pins the hosted evaluator and source. Keep the release ID `package-dev-v1` on
promotion. Renaming it changes the source digest. The archive contains the
solver inputs and tools. Operators also need the matching hosted evaluator
image. A fresh Docker build can have a different image ID.

## Develop and publish

- [Import an existing challenge](docs/importing.md): reuse ECDSA Fail's evaluator
  pattern, adapt executable candidates, and save a draft for local testing.
- [Authoring guide](docs/authoring.md): create an unpublished draft, test its
  evaluator and reference harness locally, and prepare a GitHub PR.
- [Ivy playtest and Dungeness integration](docs/ivy-playtest.md): author and
  evaluate `openrsi-problem-v1` challenges and subscription-funded agent
  harnesses on Cloud Ivy (`agent-compose`) with a Yukon-compatible draft feed.
- [Preparation and delivery contract](docs/check-contract.md): one `problem.py check`
  command, dependency recipes, runtime compatibility, retained packages and exact-byte publication.
- [Publishing guide](docs/publishing.md): build, validate and sign a release.
- [Repository boundaries](docs/architecture.md): source, runtime and release ownership.
- [Migration provenance](docs/import-provenance.json): original revisions and file hashes.

Run the offline checks with `make check` (Python 3.11+ and uv). Docker and the
pinned upstream source checkouts are needed when building evaluator images.
Tests use temporary signing keys and synthetic Docker exports; they do not
publish to the dev server or start model calls.

Keep signing keys and build outputs outside Git. Every published problem version
is immutable. Moving sources here does not replace existing archives, signatures,
catalog entries or verifier approvals.
