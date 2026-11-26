## Add Consensus Fast — Full Development Track (consensus-fast-full / draft-v1)

Research question, sources and licenses: [author/reviewer to complete]

- Source SHA-256: `bd6ac60ca3f99e04c5af7008ea1eb93bd27148a6260e760252cdb866acedf750`
- Local runtime: docker / amd64 (emulated)
- 7 evaluator/reference cases passed, each run twice.
- Images: `{"dependencies": "sha256:9c52a880016d0da15375e1decbb72527939f1b1aa77fbec18b56251355a886eb", "evaluator": "sha256:18bdcea1a5eb25ac6789952243b1543d6dc372162c72a3c2001603f3ca82e1ff", "reference": "sha256:482e337a9c0a2675ffb7d6bf47d083346ee6ba1ffab47ae12e346f89cc4620b3"}`

Reproduce from source:
```sh
python3 script/problem.py check /CHECKOUT/openrsi-problems/problems/consensus-fast-full --runtime docker --local-only --no-register --output /NEW/REPORT/DIRECTORY
```

Verification gaps:
- The released Mac attested runtime does not implement protected stages. Passing Docker authoring checks would not establish Mac attested compatibility.
- Publication archive export and the 2 GiB compressed package limit remain unqualified. Use --local-only for development checks; successful cached builds or early stages alone do not establish full evaluation success.
- The adapter carries up to 6 MiB minus 256 bytes of encoded callback fields per exchange, including action lists. This fits individual upstream 1 MiB payloads, but larger action batches may exceed the platform message ceiling. The 1000000-exchange and 1 GiB total-output ceilings per run are additional development runtime limits, not changes to the latency formula. Baseline measurements do not qualify every possible candidate workload.
- Upstream per-callback 5-second checks run with the native driver inside the protected worker; the broker enforces the outer stage deadline. The per-call checks are not independently trusted against a compromised native worker. Transport time is excluded from simulated cost but consumes the 600-second per-scenario wall deadline. Callback timing and proof-to-executable correspondence need qualification.
- Upstream documents shared compiled-output trust and proof-to-executable assurance gaps. The adapter prevents cross-stage writable overlays but does not independently kernel-replay imported candidate objects or prove extracted-code correspondence. See resources/upstream/docs/THREAT-MODEL.md.
- Redistribution permissions for the private upstream repository and imported formalization/simulator are unresolved. No publication or signing is authorized.
- Protected stages are qualified only in the local Docker authoring backend; the current signed Mac v1 runtime does not implement this interface.

Local source tests only. No publication package was produced and no attestation was performed.
Before signing a release, the publisher must run the separate package checks and review the result.

