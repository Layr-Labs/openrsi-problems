# Signed problem packages (dev)

This repository supplies signed problem packages to the OpenRSI dev catalog.
Enchantment downloads and evaluates them locally on Apple Silicon. Publishing a
package does **not** authorize its app/runtime for official attestation acceptance.

One generic publisher serves all problems: add an adapter directory here, give
each release a new identifier, and publish into the same catalog. The archives
are static HTTPS objects, not GitHub Packages or large files committed to Git.
Old archives remain available by hash. A new problem using `openrsi-problem-v1`
does not require rebuilding the generic app/VM.

ECDSA source and its adapter live together under [`problems/ecdsa.fail/`](../problems/ecdsa.fail).
Its statement, reference papers, scaffolds and research evaluators are in
`content/problem/`; the package definition and Dockerfiles are alongside `content/`.
[`beta/echo.42/`](../beta/echo.42) contains the development-only Echo 42 smoke test.
Neither problem is authored in the manager or Enchantment repository.

## Publish

For a delivery produced by `problem.py check`, prefer
[`release-prepared`](check-contract.md#authorized-publication): it validates the
source/report and signs the exact package that passed, without rebuilding or
repackaging it. The legacy `release` commands below construct a new package and
do not carry that exact-tested-package guarantee.

Use a clean checkout and `uv sync --locked`. Initialize the dev key once,
outside the repository and outside the served directory:

```sh
uv run --locked python script/publish-problem.py init \
  --key /PRIVATE/signing.key --source /PUBLIC/source.json \
  --url https://DEV-HOST/problem-packages/catalog.json
```

Keep the private key mode 0600 and back it up privately. Only `source.json` goes
to the Enchantment developer: its public key and URL are embedded in the app and
VM at build time. Do not replace the key on each deployment.

For ECDSA, use a clean `Layr-Labs/ecdsafail-challenge` checkout at
`62ae3d00d1e01d7bc640b5163cfea8dabffd8392` and a clean checkout of this repository.
Preparation uses the pinned Dungeness revision
`dbe7ee52974d25ddb109b5759491086d22bcf8f9`. Supply a clean checkout at that revision with `--dungeness`; the preparation
script has no dependency on an OpenRSI manager installation. From this repository:

```sh
uv run --locked python script/prepare-ecdsa-package.py /WORK/ecdsa \
  --problems /CHECKOUT/openrsi-problems --evaluator /CHECKOUT/ecdsafail-challenge \
  --dungeness /CHECKOUT/dungeness
docker build --platform linux/arm64 -f /WORK/ecdsa/Trusted.Dockerfile \
  -t openrsi-guest-evaluator:dev /WORK/ecdsa
docker build --platform linux/arm64 -f /WORK/ecdsa/Dockerfile \
  -t openrsi-problem-ecdsa:dev /WORK/ecdsa
uv run --locked python script/publish-problem.py release \
  --key /PRIVATE/signing.key --definition /WORK/ecdsa/definition.json \
  --content /WORK/ecdsa/content --source-record /WORK/ecdsa/source.json \
  --image openrsi-problem-ecdsa:dev --store /PUBLIC
uv run --locked python script/publish-problem.py verify \
  --store /PUBLIC --source /PUBLIC/source.json
```

Build on Linux ARM64 or an ARM64-capable Docker builder. These commands do not
install host emulation. Validate the evaluator in Enchantment before approving
its release. Preparation uses Dungeness's declarative source selection and
scaffold helpers to apply the commit-scoped streaming patch and trusted scaffold
edits. It supplies the complete SDK workspace, copies the problem's research
`serve.py` and `grade.py`, and stages the adapter and both Dockerfiles into one
build context. The trusted scorer is compiled with an empty candidate stub;
only the isolated builder compiles the submitted candidate.

The research service runs candidate children under a separate UID without
external network, model credentials or attestation access. Research feedback
does not replace the final isolated build and score. It requires the
`dungeness-research-v1` feature already used by the v3 package.

The publisher locks the store, validates existing signatures, exports the pinned
image ID, signs the manifest and checks extraction before atomically updating the
catalog. Its provenance contains full Git revisions only. Duplicate id/release
pairs are rejected; change the release identifier for an update. Different bytes
produce different archive and manifest hashes, which official challenges bind.

The store keeps `history.json` beside `catalog.json`. It holds the signed row of
every release the store has published, including retired ones. Both publishers
save a release there before the catalog lists it, and both refuse an id/release
pair that the history records with a different manifest. A retired release can
therefore return only with the bytes it had. Keep `history.json` with the
archives and back it up. Do not edit or delete it: a damaged file stops
publication, and a deleted one forgets the retired releases. Like the catalog, it
verifies only under the store's signing key.

A store without `history.json` starts it from the live catalog rows on its next
publication or retirement. A release that was removed from the catalog by hand
before then is not on record.

`catalog.json`, `history.json` and `.publish.lock` must be regular files in the
store. The publishers and `retire` refuse a link or any other kind of file in
their place. They also refuse a catalog or a history that is not exactly
`{"version": 1, "packages": [...]}`, and one that would grow past its size limit
(4 MiB for the catalog). Neither file changes when they refuse.

## Static delivery and app handoff

Serve only `source.json`, `catalog.json`, and `<64-hex-sha256>.tar` over HTTPS:

- Catalog: `Cache-Control: no-cache`, ETag/conditional requests.
- Archives: `Cache-Control: public, max-age=31536000, immutable` and range requests.
- No directory listing, publisher keys, staging files or redirects.
- Preserve old archives when updating the catalog; monitor available disk.
- Do not serve `history.json` or `.publish.lock`. Only the publisher reads them.

Give the app developer the trusted source configuration through the operator
handoff. Enchantment verifies signatures and hashes before using downloaded
content. This is not trust-on-first-download of an arbitrary catalog key.
The source configuration is passed to both app and runtime build scripts via
`--problem-source`. Then use the app's **Sync → Download problem** flow, or its
`enchantment sync` / `enchantment pull ecdsa.fail --release RELEASE` commands,
selecting a release listed in the catalog.
The consolidated adapter is staged as **v4**, the next unpublished release after
v1–v3. Moving the source does not republish or replace those existing packages.
The new source revisions change package identity; v4 must be built, validated,
published and separately approved before it can be used for official runs.
For subsequent updates, select another unused release identifier.

The v1 app contract permits 100 catalog entries and archives up to 2 GiB. These
limits accommodate 20 problems but include historical releases. Retire old
catalog entries deliberately if needed, retaining archives and approval records.
Larger catalogs require a versioned app contract, not silently truncated lists.

Retire a release with the publisher, not by editing `catalog.json`:

```sh
uv run --locked python script/publish-problem.py retire \
  --store /PUBLIC --source /PUBLIC/source.json --id ecdsa.fail --release v3
```

`retire` takes the same store lock as the publishers, so it cannot lose a
concurrent publication and a publisher cannot restore the retired row. It
removes the row from `catalog.json` and keeps it in `history.json`. The archive
stays in the store. The retired id/release pair can be published again only
with the same manifest. Any other bytes need a new release identifier.

The pinned publisher helpers in `tools/problem-publisher/` are pinned to the
Enchantment revision and file hashes recorded in `UPSTREAM.json`. Changes to Enchantment itself belong in a separate PR.
`publisher/publish.py` and `shared/release_history.py` hold the store lock and
the release history, which Enchantment does not have yet. `local_changes` in
`UPSTREAM.json` maps each to its hash in Enchantment at the pinned revision:
that hash for `publisher/publish.py`, which is modified here, and `null` for
`shared/release_history.py`, which is new here. Remove an entry once Enchantment
has the change and the file matches it again.
Proof submission and approval policy are documented in
[verifier-dev](https://github.com/Layr-Labs/openrsi-space-verifier-dev/blob/main/docs/attested-local.md).
This workflow targets dev; it does not modify production.

## Echo 42

Build and test its evaluator from this repository:

```sh
docker build --platform linux/arm64 -t openrsi-problem-echo-42:dev beta/echo.42
```

The definition stages `echo.42` / `v3`, explicitly supporting ARM64 and AMD64
and declaring `maximize`: correct output still scores 1, wrong output 0.
Existing published packages are unchanged.
For a fresh disposable test catalog, it can be published with the same generic
publisher and a source record containing this checkout's full `problems_commit`.
For an existing dev catalog, choose a new release identifier before publishing
changed bytes or provenance. Do not replace an existing package.

## Historical client compatibility snapshot

The old manager v1 interface consumes a fixed exported data set. To deliberately
prepare a new snapshot for review, export a committed revision into a new folder:

```sh
uv run --locked python script/export-legacy-client-data.py \
  --revision COMMIT --output /WORK/legacy-client-data
```

The output includes `SOURCE.json` with the source revision and hashes. This is
an explicit compatibility maintenance operation, not part of publishing a new
problem or syncing the solver catalog.
