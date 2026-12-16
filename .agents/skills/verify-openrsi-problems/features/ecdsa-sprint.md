# ECDSA Sprint

ECDSA Sprint (`problems/ecdsa-sprint/track.json`) defines a research-track deployment policy that binds the existing qualified `ecdsa.fail@package-dev-v1` execution package to a 20-minute (`1200` s) and `$20` model-credit cap without introducing a second evaluator.

## Sub-features

- `sprint-validate` validates `problems/ecdsa-sprint/track.json` schema, identifiers, and `kind: "research-track"` via `script/problem.py validate`.
- `sprint-contract-pin` verifies `problem.contract_sha256` equals the canonical SHA-256 digest of `packages/ecdsa.fail/package-dev-v1/problem-set.json`.
- `sprint-run-limits` enforces verifier bounds (`max_seconds` integer 1–21600, `max_model_credits` finite number >0–200) and rejects booleans, non-finite literals, and out-of-range values.
- `sprint-runtime-envelope` validates optional `runtime` overrides against `vm_tier` capacity and fails closed on unknown shared evaluators or unresolved bound problems.
- `sprint-contract-fault` proves `verify/problems.py --prove` turns red when a copy of `problems/ecdsa-sprint/track.json` has a mismatched `contract_sha256`.

## How to get to it (user POV)

- Run `uv run --offline --locked python script/problem.py validate problems/ecdsa-sprint` to validate the track directly.
- Run `uv run --offline --locked python -m unittest tests.test_problem_authoring -v` (included in `make check` and `make verify`) for full contract, run-limit, and runtime-envelope tests.
- Run `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults.VerificationSeededFaultTests.test_sprint_track_contract_mismatch_proof_turns_red -v` or `make verify PROVE=1` to run the `sprint-track-contract-mismatch` fault proof.
- Optionally reproduce the shared ECDSA archive with `uv run --locked python -B packages/ecdsa.fail/package-dev-v1/build.py /tmp/ecdsa-package-dev-v1.tar` (fetches pinned upstream GitHub repos over the network; write outside the checkout so `make verify` sees a clean tree) and verify against `packages/ecdsa.fail/package-dev-v1/SHA256SUMS`.

## Driving it with script/problem.py and verify/problems.py

Preconditions:

- Locked Python environment synced (`uv sync --locked`).
- No Docker daemon, network access, or model credentials are required for track validation or the offline fault proof (only the optional archive rebuild above fetches upstream repos).

- **Validate the Sprint track.** Run `uv run --offline --locked python script/problem.py validate problems/ecdsa-sprint`. Exit code `0` and stdout prints JSON with `"valid": true`, `"track_id": "ecdsa-sprint"`, `"problem_id": "ecdsa.fail"`, and `"source_sha256"`.
- **Verify exact package binding and limit bounds.** Run `uv run --offline --locked python -m unittest tests.test_problem_authoring.AuthoringTests.test_sprint_matches_the_qualified_execution_package tests.test_problem_authoring.AuthoringTests.test_track_run_limits_match_verifier_bounds tests.test_problem_authoring.AuthoringTests.test_track_contract_digest_is_checked_for_release_contracts tests.test_problem_authoring.AuthoringTests.test_legacy_ecdsa_track_runtime_uses_the_shared_evaluator_budget -v`. All 4 tests exit `0` (`OK`).
- **Prove contract-mismatch detection.** Run `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults.VerificationSeededFaultTests.test_sprint_track_contract_mismatch_proof_turns_red -v` (or full `make verify PROVE=1`). The `sprint-track-contract-mismatch` fault records `turned_red: true`, confirming `script/problem.py validate` exits `1` with `Track differs from the pinned package contract.` and no traceback.

## Gotchas

- `problems/ecdsa-sprint` must not contain `definition.json`; it is a policy binding an existing package, not a standalone evaluator source.
- Validating `problems/ecdsa-sprint` verifies track metadata, run limits, and contract digest against `packages/ecdsa.fail/package-dev-v1/problem-set.json`. It does **not** run the pinned ECDSA Rust scorer (`ecdsa-case-selection` skip) or verify live hosted verifier `/public/runs?track=ecdsa-sprint` filtering.
- If a track declares `runtime` overrides against a local package directory that cannot be auto-resolved or is ambiguous, pass `--problem-dir PATH` to `script/problem.py validate`.
