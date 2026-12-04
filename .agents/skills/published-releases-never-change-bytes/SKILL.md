---
name: published-releases-never-change-bytes
description: Check that published problem releases never change bytes. Use when changing how the catalog publishes or retires releases, rejects duplicates, or locks writes.
---

# Check that published problem releases never change bytes

Once the catalog publishes a release for a problem, that release must always point to the same package bytes.

If the bytes change, consumers can hold valid signed receipts for different packages under the same problem and release.

The TLC model checker explores the order of publication and retirement in `PublishedReleasesNeverChangeBytes.tla`. The checker reads the duplicate checks and lock boundaries from the Python source.

## Run the checks

Use Python 3.12 and an existing JDK. Set `JAVA_HOME` and `TLA2TOOLS_JAR` if needed. The checker tries the Homebrew JDK and then `PATH` when `JAVA_HOME` is unset. The default jar is `~/.local/share/tlaplus/tla2tools-1.7.4.jar`. The checker requires the v1.7.4 SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.

```sh
python3.12 .agents/skills/published-releases-never-change-bytes/check.py --facts
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --repro
python3.12 .agents/skills/published-releases-never-change-bytes/check.py
uv run --locked --python 3.12 python .agents/skills/published-releases-never-change-bytes/check.py --prove
```

The real-code modes use the repo's locked dependencies and create a disposable Ed25519 key and a local store. They do not need Docker or a catalog server.

On the current code, `--repro` and the default run exit `1` and report the known findings. `--prove` exits `0` when those findings match and every deliberate break is caught.

- Exit 0 means the selected check passed. For `--repro`, it means the real code kept the release bytes and printed `HOLDS`.
- Exit 1 means a rule broke: TLC found a trace, `--repro` printed `VIOLATED`, or `--prove` saw a result it did not expect.
- Exit 2 means setup failed, `DRIFT`, `OUT OF SYNC`, or a `VACUOUS` pass.
- Use `--only no-retirement` or another configuration name to run one case. Use `--out DIR` with a new scratch directory to retain TLC configurations and logs. `--out` cannot be combined with `--facts` or `--repro`, which do not run TLC.

## Code the checks cover

| Source | Modeled step |
| --- | --- |
| [`problem_delivery.publish`](../../../script/problem_delivery.py#L413-L456) | Checks the catalog under the store lock and releases the lock to copy and unpack the package. It then locks again, checks the catalog again, appends a signed row and replaces the catalog. |
| [`problem_delivery._checked_catalog`](../../../script/problem_delivery.py#L401-L410) | Reads the live catalog and rejects the pair if a verified live row already has it. |
| [Vendored `publish.main`](../../../tools/problem-publisher/publisher/publish.py#L135-L136) | Checks the verified live rows at lines 83–87 and appends and replaces at lines 135–136. A direct call takes no store lock. |
| [`publish-problem.main`](../../../script/publish-problem.py#L96-L113) | Holds the same lock while the vendored subprocess reads and replaces the catalog. |
| [`problem.write_json`](../../../script/problem.py#L54-L58) | Replaces the catalog with a prepared snapshot. |
| [`problem_package.verify`](../../../tools/problem-publisher/shared/problem_package.py#L16) | Verifies the signed live rows that both duplicate checks compare. |
| [Retirement policy](../../../docs/publishing.md#L105-L106) | The operator removes a live row and keeps the archive and approval records. The CLI has no retirement command. |

`--facts` reads five Boolean facts. Both writers check only the live catalog for a duplicate `(id, release)`. The prepared writer and legacy wrapper each hold the exclusive `.publish.lock` from the catalog read through replacement. The direct legacy writer takes no lock. The checker also matches both atomic replacement paths.

The prepared writer takes the lock twice. The first hold only fails fast before the package copy, and another writer can publish while the lock is free. `PreparedStoreLock` is TRUE because the second hold reads and checks the catalog again before it replaces it.

The checker reads each fact from the current code. A fact is TRUE only when the exact safe statements are present. `_checked_catalog` must match the copy in `check.py`, with or without its duplicate loop. Any other shape reads as FALSE or returns `OUT OF SYNC`.

`check.py` also pins the SHA-256 of every file in the table. `shasum -a 256 FILE` prints the same value. A changed file returns `DRIFT` and prints its new hash. Read the change, then update the pin or pass `--allow-drift` for that run. `--allow-drift` skips only the pin comparison. The pins hold file contents rather than a commit, so a squash merge or an unrelated commit does not move them.

## What the model checks and finds

One store, one target identity, two distinct candidate digests, and one in-flight publish per writer. Either writer can retry. One unrelated live row lets TLC check retirement during a write for another identity. There is no bound on the number of times a state can recur.

The model treats a successful catalog replacement as the publication point. It records every issued mapping at that point because a consumer can keep a signed receipt. Retirement removes a row from the current snapshot and leaves that history intact. The model assumes a valid signing key and package, collision-free digests, and atomic file replacement. It omits filesystem and crash failures, staging-file collisions, catalog size limits, and retirement based on an already stale operator snapshot.

| Configuration | Environment | Does the release keep its bytes? | Generated / distinct, depth |
| --- | --- | --- | --- |
| `retire-republish` | Both CLI writers share the lock. The operator can retire the target row. | Breaks in a 6-state trace | 46 / 36, 6 |
| `no-retirement` | Both CLI writers share the lock. All live rows stay in the catalog. | Holds | 21 / 11, 4 |
| `fix` | Both writers consult durable digest history and the operator holds the same lock during retirement. | Holds | 270 / 114, 9 |
| `unlocked-writers` | The legacy writer runs directly. Live rows stay in the catalog. | Breaks in a 5-state trace | 35 / 27, 5 |
| `unlocked-retirement` | Both CLI writers share the lock. The operator can retire the unrelated row without it. | Holds for the target pair | 74 / 32, 5 |

The unrelated release stays retired in `fix` with the same counts. It reappears in `unlocked-retirement` in a 4-state trace after 22 generated and 20 distinct states. `--prove` runs `no-retirement` once for each deliberate break, and the release changes bytes in a 5-state trace both times. Without the duplicate check, TLC generates 17 states and finds 14 distinct. Without the second catalog check, it generates 35 and finds 27. TLC stops at the first break, so a broken run's depth equals its trace length. The `no-retirement` witnesses each take 4 states. The `fix` witnesses take 2 to 6 states. These counts come from TLC 1.7.4 with one worker on the pinned files. The default run and `--prove` each take about 11 seconds.

In `fix`, the retired pair can return with the same digest. A different digest is rejected. The same lock must cover the history check, the publication, and retirement. This configuration models the proposed fix.

The passing `no-retirement` run must reach a live conflict rejected by each writer. The passing `fix` run must also reach retirement of either row, a history conflict rejected by each writer, and same-digest republication. Each witness is an intentionally false invariant in a separate TLC run. A witness that TLC cannot reach produces `VACUOUS`.

## How a release can change bytes

Use `/statechart` to read the TLC results. It keeps exploring after a break, so it reports more states than the table above. Follow the shortest trace through the source before calling a rule break a code finding.

1. A publisher reads the live catalog and sees no matching pair.
2. The publisher appends the row for digest A and replaces the live catalog.
3. The operator removes A's row. The archive and signed receipt for A still exist.
4. A publisher reads the live catalog and sees no matching pair.
5. The publisher appends the row for digest B and replaces the catalog. The two receipts now bind one pair to different bytes.

`--repro` checks this sequence with the real prepared publisher. It starts B first and publishes A while B copies its package between the two lock holds. B's second check must reject it with the live duplicate error. After retirement the publisher accepts B, and the replay prints `VIOLATED` and exits `1`. The replay prints `HOLDS` only when B fails with that same duplicate error, the catalog stays empty, and the store holds only A's archive. Any other rejection is a `FAIL`. It verifies the old signed envelope, the new live envelope, and both exact stored archives. The fixture supplies a tiny image export and a synthetic passing report. Signing, report checks, archive extraction, duplicate detection, and catalog replacement use the real code.

With a direct legacy call, both writers can pass the live check before either replaces the catalog. The second replacement can publish a different digest even without retirement. With an unlocked retirement, a writer can read the unrelated row before the operator removes it. The writer's later catalog replacement restores that row while the target release keeps its bytes.

## Update the checks

Use `/maintain-formal-verification-skill` when a covered step changes. Map it to the model before updating the pins. Run the baseline and `--prove` on the intended code shape. The proof command checks the real retirement sequence and every baseline configuration. It then makes two deliberate breaks, each in its own scratch copy:

- It removes the duplicate loop from `_checked_catalog`, which must turn only `PreparedLiveGuard` FALSE.
- It makes `publish` reuse the catalog it read before the package copy, which must turn only `PreparedStoreLock` FALSE.

For each break, the seeded publisher must accept B while A is live, and the seeded `no-retirement` run must show that the release changes bytes.
