# OpenRSI Problems

Canonical problem sources and publishing workflows for OpenRSI.

For persistent local drafts, agent registration and offline Workspace tests, see
[Manager drafts](docs/manager-drafts.md).

| Problem | Source | Purpose |
| --- | --- | --- |
| ECDSA Fail | [problems/ecdsa.fail](problems/ecdsa.fail) | Research elliptic-curve point-addition circuits |
| Echo 42 | [problems/echo.42](problems/echo.42) | Exercise execution and attestation without model calls |
| Kissing number in 11 dimensions | [problems/kissing-number-11](problems/kissing-number-11) | Find directions separated by at least 60 degrees |

Each problem owns its statement, resources, evaluator source, package definition,
and examples. The manager downloads signed releases from the configured catalog;
solvers do not need to clone this repository.

## Develop and publish

- [Import an existing challenge](docs/importing.md): reuse ECDSA Fail's evaluator
  pattern, adapt executable candidates, and save a draft for local testing.
- [Authoring guide](docs/authoring.md): create an unpublished draft, test its
  evaluator and reference harness locally, and prepare a GitHub PR.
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
