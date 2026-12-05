# Problem ownership

`openrsi-problems` is the authoring source for ECDSA Fail, Echo 42, and future
problems. Add experimental problems under `beta/<problem-id>/` and other
problems under `problems/<problem-id>/`. Problem-specific
preparation, statements, reference material, evaluator source and package
definitions belong here.

The dev manager (`openrsi-space-dev`) consumes signed packages and provides the
solver UI. Enchantment owns the generic package contract and publisher;
Dungeness owns sandbox execution. The small publisher implementation under
`tools/problem-publisher/` is the existing pinned Enchantment distribution,
with byte hashes in `UPSTREAM.json`. Update it from its source rather than
editing a separate implementation here. The files that differ from that source
are listed under `local_changes` in `UPSTREAM.json`, as
[publishing](publishing.md#static-delivery-and-app-handoff) explains.

Evaluator images and signed package archives are release artifacts. The
publishing service retains its private signing key. Neither keys nor large
built images belong in this repository.

## Migration and compatibility

ECDSA's source and publishing adapter were imported from `openrsi-space-dev`.
Echo 42 was imported from Enchantment. `import-provenance.json` records the
original source revisions, paths and hashes; the initial import preserves those
problem bytes.

The manager's older v1 execution interface still needs a fixed ECDSA data set.
It retains a **generated, frozen compatibility snapshot**, not an editable
problem definition. `script/export-legacy-client-data.py` creates that snapshot
from a committed revision here and records every file hash. This keeps old
receipts and offline clients working without adding another private GitHub
checkout to solver installation. New problem authoring happens only here.

The frozen snapshot is independent of current signed catalog versions. It must
not be silently refreshed when the published problem changes.

This source migration does not republish an existing release or change verifier
approvals. ECDSA's adapter remains the staged, unpublished v4 definition. Echo
42's beta source declares v3, portable ARM64/AMD64 execution and maximization;
its existing signed releases retain their original hashes. A future build that changes
package bytes or provenance must use a new release identifier before publishing
to an existing catalog. Keep old content-addressed archives available.

A problem that fits the current package/runtime contract does not require a
new VM. New execution features still need runtime qualification. Publishing a
package and approving it for attested execution remain separate steps.

## Solver-facing guidance

Each problem owns `content/problem/authoring.md` for harness-author guidance and
`content/problem/constraints.json` for authoritative public rules. See
[public constraints](authoring.md#public-constraints). New problems need no JSON
guidance file. Existing `authoring.json` files provide compatibility summaries
and resource links for older dashboard readers.

For older packages without embedded JSON guidance, `catalog/legacy-guides.json`
binds their exact signed document hashes to help authored here.
`script/export-client-guides.py --revision <commit> --output <file>` exports a
small generated manager fallback with source hashes. It does not rewrite a
published package, override embedded guidance, or apply rules to future
versions of the same problem. Never widen these bindings to all versions.

Guidance is explanatory text, not executable policy. The current OpenRSI
checker accepts finite, nonnegative scores with `minimize` or `maximize` declared
in `environment.json`. Runtime consumers must preserve that direction;
putting it in help text alone cannot change scoring.
