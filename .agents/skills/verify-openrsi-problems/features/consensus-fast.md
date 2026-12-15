# Consensus Fast

Consensus Fast (`beta/consensus-fast-full`) packages the Lean consensus protocol challenge using pinned external upstream source and overlay fixtures so offline pinning tests always run while full adapter and Docker checks activate once the pinned upstream checkout is materialized.

## Sub-features

- `cf-offline-pinning` runs `beta/consensus-fast-full/unit_tests/test_pinned_source.py` through `make check` without any external upstream checkout or Lean toolchain.
- `cf-authorized-skip` skips only `test_consensus_fast_draft.ConsensusFastDraftTests.test_offline_draft_checks` with its exact reason when `beta/consensus-fast-full/content/problem/resources/upstream` is absent.
- `cf-prepare-upstream` materializes the pinned `Layr-Labs/consensus-fast-public` commit (`upstream.lock.json`), verifies `tree_sha256`, writes `SOURCES.json`, and builds workspace/fixture overlays without running upstream code.
- `cf-full-adapter` runs all unit tests in `beta/consensus-fast-full/unit_tests/` (`test_develop.py`, `test_draft.py`, `test_pinned_source.py`, `test_protected_adapter.py`), `develop.py validate`, `run-draft`, and `check`.

## How to get to it (user POV)

- Run `uv run --offline --locked python -m unittest tests.test_consensus_fast_draft -v` (also executed inside `make check` and `make verify`).
- Run `python3 beta/consensus-fast-full/develop.py --upstream <checkout> prepare` to materialize the pinned upstream tree and overlays.
- Run `python3 beta/consensus-fast-full/develop.py validate`, `run-draft`, or `check --runtime docker --local-only --no-register` after preparation.
- Run `python3 -B -m unittest discover -s beta/consensus-fast-full/unit_tests -v` to exercise the full adapter unit suite directly.

## Driving it with develop.py and unittest

Preconditions:

- Locked Python environment synced (`uv sync --locked`).
- For `cf-prepare-upstream` and `cf-full-adapter`, a local Git checkout containing commit `ad236f207878dc63db5b9478db5f3e769bc6fa8b` from `upstream.lock.json` (for example `local/consensus-fast-public`).
- For `develop.py run-draft` and `develop.py check`, a local Docker daemon and network/cache access for the pinned Mathlib cache objects (~455 MB) on first build.

- **Verify offline pinning without upstream.** Run `uv run --offline --locked python -m unittest tests.test_consensus_fast_draft -v`. `test_upstream_pinning_without_external_dependencies` passes; if `beta/consensus-fast-full/content/problem/resources/upstream` is absent, `test_offline_draft_checks` reports the single authorized skip `Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare.`
- **Materialize pinned upstream.** With a local checkout at `local/consensus-fast-public`, run `python3 beta/consensus-fast-full/develop.py --upstream local/consensus-fast-public prepare`. Exit code `0`, and `beta/consensus-fast-full/content/problem/resources/upstream` plus `SOURCES.json` and generated fixture trees are populated.
- **Validate and run full adapter unit tests.** Run `python3 beta/consensus-fast-full/develop.py validate` and `python3 -B -m unittest discover -s beta/consensus-fast-full/unit_tests -v`. Both exit `0` with `test_offline_draft_checks` no longer skipped when running `tests.test_consensus_fast_draft`.
- **Run baseline draft or full Docker check.** Run `python3 beta/consensus-fast-full/develop.py run-draft --output local/consensus-fast-baseline` or `python3 beta/consensus-fast-full/develop.py check --runtime docker --local-only --no-register`. Exit code `0` and `report.json` under the output directory records `passed: true`.

## Gotchas

- `upstream.lock.json` pins a public repository (`Layr-Labs/consensus-fast-public`) with no LICENSE file; it is intentionally unvendored and Git-ignored once materialized. Do not commit generated upstream files.
- `verify/problems.py` fails immediately if `test_offline_draft_checks` is skipped when `beta/consensus-fast-full/content/problem/resources/upstream` exists, or if any other skip or duplicate skip appears.
- `develop.py prepare` preserves local edits and fails rather than overwriting modified generated files or `SOURCES.json`.
- If upstream checkout is unavailable in an offline environment, `cf-full-adapter` is unreachable; report `test_offline_draft_checks` as skipped due to missing `content/problem/resources/upstream` rather than verified.
