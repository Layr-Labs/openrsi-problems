---
name: published-releases-never-change-bytes
description: Check that published problem releases never change bytes. Use when changing how the catalog publishes or retires releases, rejects duplicates, or locks writes.
---

# Check that published problem releases never change bytes

Once the catalog publishes a release for a problem, that release must always point to the same package bytes.

If the bytes change, consumers can hold valid signed receipts for different packages under the same problem and release.

The TLC model checker explores the order of publication and retirement in `PublishedReleasesNeverChangeBytes.tla`. The checker reads the duplicate checks, the history check and the lock boundaries from the Python source.

## Run the checks

Use Python 3.12 and an existing JDK. Set `JAVA_HOME` and `TLA2TOOLS_JAR` if needed. The checker tries the Homebrew JDK and then `PATH` when `JAVA_HOME` is unset. The default jar is `~/.local/share/tlaplus/tla2tools-1.7.4.jar`. The checker requires the v1.7.4 SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.

```sh
python3.12 .agents/skills/published-releases-never-change-bytes/check.py --facts
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --repro
python3.12 .agents/skills/published-releases-never-change-bytes/check.py
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --prove
```

The real-code modes use the repo's locked dependencies and create a disposable Ed25519 key and a local store. They do not need Docker or a catalog server.

Java runs the verified jar with a private home and temporary directory. It inherits only `PATH`, `SYSTEMROOT` and the locale variables, so `JAVA_TOOL_OPTIONS`, `CLASSPATH` and the like cannot change what runs. TLC's statistics report is off.

On the current code, all four commands exit `0`.

- Exit 0 means the selected check passed. For `--repro`, it means the real code kept the release bytes and printed `HOLDS`. For `--prove`, it also means every deliberate break was caught.
- Exit 1 means a rule broke: TLC found a trace, `--repro` printed `VIOLATED`, or `--prove` saw a result it did not expect.
- Exit 2 means setup failed, `DRIFT`, `OUT OF SYNC`, or a `VACUOUS` pass.
- Use `--out DIR` with a new scratch directory to retain TLC configurations and logs. `--out` cannot be combined with `--facts` or `--repro`, which do not run TLC.

## Code the checks cover

| Source | Modeled step |
| --- | --- |
| [`problem_delivery.publish`](../../../script/problem_delivery.py#L412-L451) | Checks the catalog and the history under the store lock and releases the lock to copy and unpack the package. It then locks again, checks both again, and saves the history and the catalog. |
| [`problem_delivery._checked_catalog`](../../../script/problem_delivery.py#L401-L409) | Rejects the pair if a verified live row already has it. |
| [Vendored `publish.main`](../../../tools/problem-publisher/publisher/publish.py#L84-L140) | Holds the store lock from the catalog read at line 85 through the save of the history and the catalog at line 140. |
| [`release_history.locked`](../../../tools/problem-publisher/shared/release_history.py#L20-L31) | Takes the exclusive `.publish.lock` that both writers and retirement share. It refuses a link, a FIFO or a directory in the lock's place. |
| [`release_history.live_rows`](../../../tools/problem-publisher/shared/release_history.py#L65-L67) | Reads the live catalog for both writers and retirement. It refuses a link and anything that is not a strict v1 catalog. |
| [`release_history.claimed`](../../../tools/problem-publisher/shared/release_history.py#L70-L87) | Verifies every row in `history.json`, adds the live rows, and rejects a pair that is on record with another manifest. |
| [`release_history.save`](../../../tools/problem-publisher/shared/release_history.py#L90-L98) | Checks the size of both files, replaces `history.json`, and then replaces `catalog.json`. [`_replace`](../../../tools/problem-publisher/shared/release_history.py#L52-L62) writes each to a new file and renames it into place. |
| [`release_history.retire`](../../../tools/problem-publisher/shared/release_history.py#L101-L115) | Under the lock, saves the history and the catalog without the retired row. |
| [`problem_package.verify`](../../../tools/problem-publisher/shared/problem_package.py#L16) | Verifies the signed rows that every check compares. |
| [`publish-problem.main`](../../../script/publish-problem.py#L61-L64) | Runs `retire` and starts the vendored publisher at lines 121–123. It takes no lock, because the publisher it starts would wait for that lock forever. |
| [Retirement policy](../../../docs/publishing.md#L124-L140) | The operator retires with the `retire` command, which keeps the archive and the history row. |

`--facts` reads six Boolean facts. Both writers reject a duplicate `(id, release)` in the live catalog. Both hold the exclusive `.publish.lock` from the catalog read through replacement, and so does retirement. The history check rejects a pair that was ever published with another manifest. The checker also matches the lock itself, the catalog read, and the one save that replaces the history and then the catalog.

The prepared writer takes the lock twice. The first hold only fails fast before the package copy, and another writer can publish while the lock is free. `PreparedStoreLock` is TRUE because the second hold reads and checks the catalog and the history again before it replaces the catalog.

The checker reads each fact from the current code. A fact is TRUE only when the exact safe statements are present. `_checked_catalog` must match the copy in `check.py`, with or without its duplicate loop. `claimed` must match its copy as well, from the read of `history.json` to the last row, with or without the history check. The legacy writer's steps and the retirement steps must each appear once and in order, all inside the one lock or with no lock at all. Any other shape returns `OUT OF SYNC`. `LegacyLiveGuard` is always TRUE, because a legacy writer without its live check is `OUT OF SYNC`.

`check.py` also pins the SHA-256 of every file in the table. `shasum -a 256 FILE` prints the same value. A changed file returns `DRIFT` and prints its new hash. Read the change, then update the pin or pass `--allow-drift` for that run. `--allow-drift` skips only the pin comparison. The pins hold file contents rather than a commit, so a squash merge or an unrelated commit does not move them.

## What the model checks

One store, one target identity, two distinct candidate digests, and one in-flight publish per writer. Either writer can retry. One unrelated live row lets TLC check retirement during a write for another identity. Retirement can remove any live row at any time the lock allows. There is no bound on the number of times a state can recur.

The model treats a successful catalog replacement as the publication point. It records every issued mapping at that point because a consumer can keep a signed receipt. Retirement removes a row from the current snapshot and leaves that history intact. A digest stands for one signed manifest. The code compares whole manifests, which is at least as strict.

The model assumes a valid signing key and package, collision-free digests, atomic file replacement, and that `history.json` holds every release the store has published. It omits filesystem and crash failures, staging-file collisions, catalog and history size limits, and a store that someone edits without the publisher. A release that was removed by hand before the store had a history is therefore outside the model. So is a deleted `history.json`, which the next publication starts again from the live rows.

| Run | Does the release keep its bytes? | Does the unrelated release stay retired? |
| --- | --- | --- |
| Current code | Holds: 270 generated, 114 distinct, depth 9 | Holds: 270 / 114, depth 9 |
| Without the history check | Breaks in a 6-state trace: 77 / 51 | Holds: 413 / 200, depth 12 |
| Prepared writer reuses its first read | Breaks in a 5-state trace: 66 / 50 | Breaks in a 4-state trace: 35 / 29 |
| Legacy writer without the lock | Breaks in a 5-state trace: 66 / 50 | Breaks in a 4-state trace: 37 / 31 |
| Retirement without the lock | Holds: 500 / 198, depth 9 | Breaks in a 4-state trace: 23 / 21 |
| Without the live duplicate check | Holds: 284 / 122, depth 9 | Holds: 284 / 122, depth 9 |

The default run checks only the first row. `--prove` runs all six. TLC stops at the first break, so a broken run's depth equals its trace length. These counts come from TLC 1.7.4 with one worker on the pinned files. The default run takes about 5 seconds and `--prove` about 12.

The passing run of the current code must reach seven witnesses: a live conflict rejected by each writer, a history conflict rejected by each writer, retirement of the target row, retirement of the unrelated row, and republication of a retired release with the same digest. Each witness is an intentionally false invariant in a separate TLC run and takes 2 to 6 states. A witness that TLC cannot reach produces `VACUOUS`.

The last row is not a break. The history holds every live row, so the history check also rejects other bytes for a live release. The live check stays for two reasons. It keeps a release that is already live from being published again with the same bytes, which the history check allows and which would list the release twice in `catalog.json`. It also gives a clearer message.

## How a release could change bytes

Read the `State N:` lines that a failing run prints, or the `.out` logs that `--out DIR` retains. Follow the shortest trace through the source before calling a rule break a code finding. Without the history check, the trace is:

1. A publisher reads the live catalog and sees no matching pair.
2. The publisher appends the row for digest A and replaces the live catalog.
3. The operator retires A's row. The archive and signed receipt for A still exist.
4. A publisher reads the live catalog and sees no matching pair.
5. The publisher appends the row for digest B and replaces the catalog. The two receipts now bind one pair to different bytes.

`--repro` runs this sequence with the real prepared publisher and the real `retire`:

1. It starts B and publishes A while B copies its package between the two lock holds. B's second check must reject it.
2. It retires A. B must then fail with the history error, the catalog must stay as it was, and the store must hold no archive for B.
3. It publishes A again, which must restore the row that was signed before.
4. While that write holds the lock, it retires an unrelated release. The retirement must wait for the lock, and the release must stay retired afterwards.

The replay prints `HOLDS` only when all four steps end that way. An accepted B prints `VIOLATED` and exits `1`, and so does an unrelated release that is live again. Any other outcome is a `FAIL`. The fixture supplies a tiny image export and a synthetic passing report. Signing, report checks, archive extraction, both checks, the history and catalog replacement use the real code.

The replay does not run the legacy writer. `tests/test_problem_publisher.py` runs it through the CLI: it retires a release, refuses other bytes, and checks that the publisher holds the lock itself.

A writer that does not hold the lock from its read through its replacement can pass both checks before another writer replaces the catalog. Its own replacement then publishes a different digest even without retirement, and it restores any row that was retired since its read. With an unlocked retirement, a writer can read the unrelated row before the operator removes it. The writer's later catalog replacement restores that row while the target release keeps its bytes.

## Update the checks

When a covered step changes, map it to the model before updating the pins. Run the baseline and `--prove` on the intended code shape. The proof command checks that the replay and the model hold on the current code. It then makes five deliberate edits, each in its own scratch copy, and each must turn exactly one fact FALSE:

| Edit | Fact | Replay must end at | Rules TLC must break |
| --- | --- | --- | --- |
| Remove the history check from `claimed` | `RetainDigestHistory` | B accepted after retirement | The release keeps its bytes |
| Make `publish` read the catalog and the history only before the package copy | `PreparedStoreLock` | B accepted while A is live | Both |
| Remove the lock from the legacy `main` | `LegacyDirectStoreLock` | Not replayed | Both |
| Remove the lock from `retire` | `RetirementUsesLock` | The unrelated release is live again | The unrelated release stays retired |
| Remove the duplicate loop from `_checked_catalog` | `PreparedLiveGuard` | `HOLDS` | Neither |
