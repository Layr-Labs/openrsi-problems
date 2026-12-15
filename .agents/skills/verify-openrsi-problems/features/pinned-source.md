# Pinned source

Shared pinned source preparation (`script/pinned_source.py` + `upstream.lock.json`) materializes a committed upstream Git tree by digest without executing upstream code, writes a `SOURCES.json` file inventory, and refuses to overwrite modified trees or inventories.

## Sub-features

- `pin-archive-materialize` reads committed bytes and executable modes from a local Git checkout via `git archive`, ignoring dirty worktree edits and excluded paths.
- `pin-checksum-gate` rejects mismatched `tree_sha256`, invalid revisions, symlinks, non-regular entries, and case-alias collisions without writing target files or `SOURCES.json`.
- `pin-preserve-edits` refuses to overwrite modified files inside an already-materialized upstream tree, edited `SOURCES.json` inventories, or edited overlay trees (`write_trees`).
- `pin-prove-faults` proves `verify/problems.py --prove` turns red on both `pinned-source-checksum-mismatch` and `pinned-source-preserve-edits` using the offline `beta/echo.42/content` fixture.

## How to get to it (user POV)

- Run `uv run --offline --locked python -m unittest discover -s beta/consensus-fast-full/unit_tests -p test_pinned_source.py -v` (also invoked via `tests/test_consensus_fast_draft.py` in `make check` and `make verify`).
- Run `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults.VerificationSeededFaultTests.test_pinned_source_proofs_turn_red_and_preserve_edits -v` or `make verify PROVE=1` to run the seeded fault proofs.
- Invoke `python3 <problem-dir>/develop.py --upstream /path/to/checkout prepare` when authoring or refreshing a problem that uses `script/pinned_source.py`.

## Driving it with unittest and verify/problems.py

Preconditions:

- Locked Python environment synced (`uv sync --locked`) and `git` available on `PATH`.
- No Docker daemon, network access, or external upstream checkout is required.

- **Run pinned-source unit suite.** Run `uv run --offline --locked python -m unittest discover -s beta/consensus-fast-full/unit_tests -p test_pinned_source.py -v`. All tests in `PinnedSourceTests` pass using a disposable local Git repository, confirming archive extraction, exclusion filtering, checksum enforcement, edit preservation, inventory checks, and symlink rejection.
- **Run top-level wrapper test.** Run `uv run --offline --locked python -m unittest tests.test_consensus_fast_draft.ConsensusFastDraftTests.test_upstream_pinning_without_external_dependencies -v`. Exit code `0` (`OK`) with zero skips.
- **Prove checksum mismatch and edit preservation faults.** Run `uv run --offline --locked python -m unittest tests.test_verify_seeded_faults.VerificationSeededFaultTests.test_pinned_source_proofs_turn_red_and_preserve_edits -v` (or full `make verify PROVE=1`). Both `pinned-source-checksum-mismatch` and `pinned-source-preserve-edits` record `turned_red: true`, confirming no files are written on mismatch and modified files plus `SOURCES.json` keep their bytes on re-prepare.

## Gotchas

- `script/pinned_source.py` requires a full 40-character hex Git revision and 64-character hex `tree_sha256` in `upstream.lock.json`; short SHAs fail validation.
- On case-insensitive filesystems (default macOS APFS), case-alias collisions raise `FileExistsError` via exclusive staging (`exclusive=True`) and leave no partial target or `SOURCES.json`.
- Inherited `GIT_DIR` / `GIT_WORK_TREE` variables can redirect `git archive` if not cleared by the caller; `verify/problems.py` strips `GIT_*` before running `prove_pinned_source`.
