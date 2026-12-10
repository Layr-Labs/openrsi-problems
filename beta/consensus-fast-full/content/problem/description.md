# Consensus Fast: full development track

Design faster secret-sharing-based asynchronous consensus in the supplied
setup-free ideal-primitive model. Prove one-shot multi-valued agreement and
probabilistic termination in Lean, then minimize simulated decision latency.
Concrete cryptographic implementations and their security proofs are outside
this task.

## Starting material and deliverable

The workspace's `submission/` contains the upstream Das MVA paper baseline with
its complete certificate. You may improve or replace it. Frozen contract
sources, verifier, simulator, dependency pins, rules, and the four-scenario
`consensus-fast-dev-v5` profile are in `resources/upstream/`.

Produce a `submission/` directory containing regular UTF-8 Lean source:

- `Solution.lean`, declaring `Consensus.Challenge.submission : Consensus.Submission`
  and `Consensus.Challenge.certificate : Consensus.Certificate submission`.
- `ConsensusCandidate/Protocol.lean`, declaring
  `ConsensusCandidate.protocol : Consensus.Submission`.
- Any additional `.lean` modules under `ConsensusCandidate/`.

The certified submission and exported protocol must be definitionally equal.
No participant-written C, binaries, compiled Lean modules, Lake configuration,
extra dependencies, verification receipts, or score files are accepted.
The upstream limits are 1,000 file/directory entries, 8 MiB per file and 32 MiB
total. Module paths must also fit USTAR archive path limits (`c/consensus-fast/<rel>.c`).
Preserve the module layout and source restrictions in
`resources/upstream/docs/grader.md`.

## Correctness

The exact frozen `Consensus.Certificate` is authoritative:

- `n = 3f + 1`, exactly `2f + 1` honest and `f` Byzantine-designated nodes;
  proofs cover every static assignment of that size, hidden from the protocol.
- Honest returns agree across the execution. Returned values must have been
  proposed by some participant and validated by the returning honest node
  (external validity; because `f >= 1` allows a Byzantine node to propose any
  value, honest-proposer and unanimity validity are not additional requirements).
- For each positive rational error tolerance, termination has a finite logical
  horizon with success probability at least one minus that tolerance, after all
  honest proposals, under the frozen segmented-trace fairness and bounded
  validation propagation assumptions. Logical horizons are not network deadlines.
- Use the supplied authenticated network, ideal ASKS and CRH semantics,
  serialization, reconstruction conditions and random range. Fair traces bound
  Byzantine hash requests by `2^128`; CRH responses require explicit requests.
  No trusted dealer, correlated setup, signatures, VRF, threshold signatures, or
  common-coin oracle are supplied.

Independent declaration-only kernel replay (`verifier/Replay.lean`) checks the
required declarations, protocol identity, organizer adapter binding, organizer
namespace boundaries, and executable closure, permitting only `propext`,
`Quot.sound`, and `Classical.choice` as transitive axioms and only the reviewed
pure Lean core primitives in reachable compiled code. Admissions, extra axioms,
`native_decide`, and the forbidden execution/metaprogramming constructs listed
in the grader requirements are rejected, including in unused modules. The
certified term is regenerated into `ConsensusSim.Adapter` C from replayed
kernel declarations and simulated. Local random steps support at most 65,536
branches with probabilities exact multiples of `2^-64`.

Implement a general protocol across the admissible domain; benchmark case
recognition or seed inference is prohibited by `resources/upstream/RULES.md`.

## Evaluation and score

The frozen `consensus-fast-dev-v5` profile (`schema_version = 2`) evaluates
seven-node committees (`f = 2`, `n = 7`, `q = 5`, `w = 3`) with random 64-byte
inputs at time zero. At time zero each node holds only its own input and valid
vote; at `50,021,600` ns (`input_spread`, one hop) it receives the valid votes
for all other inputs (including designated faulty inputs) together with 25
node-private votes; at `10` seconds (`private_spread`) all private votes become
globally valid.

Four scenarios cover the four designated-fault behaviors, each across all 21
faulty pairs (`decoys`, indices `0..20`), for **84 required executions** total:

- `honest-behaving-n7` (weight **40%**, 21 decoys): faulty nodes follow the protocol.
- `crash-n7` (weight **20%**, 21 decoys): faulty nodes crash at time zero.
- `withhold-n7` (weight **20%**, 21 decoys): faulty nodes withhold messages from a seeded non-empty proper subset of honest nodes.
- `split-brain-n7` (weight **20%**, 21 decoys): faulty nodes run a shadow instance with an invalid second input for a seeded partition of honest nodes.

Per-scenario seeds are derived via one-way SHA-256 from `master_seed = 20261111`
for public development runs (or via HMAC when `CONSENSUS_SEED_KEY` is configured
for keyed grading, accompanied by `seed_commitment`).

For every scenario `s` and decoy `k`, take the last required honest commit
timestamp `T[s,k]` in integer nanoseconds from input availability (`time = 0`):

```text
L[s,k]   = T[s,k] + 10,000
worst[s] = max(L[s,k] for k in 0..20)
score    = ceil(0.4 * worst[honest-behaving-n7] + 0.2 * worst[crash-n7]
                + 0.2 * worst[withhold-n7] + 0.2 * worst[split-brain-n7])
```

Use exact rational arithmetic and round up once. Lower is better. The result
must be an integer from zero through `2^53 - 1`, and every execution and the
aggregate score must satisfy the one-hop latency floor
(`L[s,k] >= 10,000 + delta[s] = 50,010,000` ns). Every execution must be present,
unique, complete, and compliant with its decoy's faulty set, one-way stream
seeds, agreement/external-validity, honest-node completion, and resource checks.
Failed or unfinished executions cannot be dropped. Proof failures, missing
answers, and noncompliant runs receive no score. The trusted evaluator computes
the score; a candidate's reported score is ignored.

The profile fixes network parameters (`delta = 50ms`, `bw_up = bw_down = 100Mbit`,
`header = 5`, `packet_header = 66`), primitive costs, a 256 MiB per-node
delivered-wire-byte ledger, a 120-second simulated deadline, and a
200,000,000-event limit. The ledger is not full retained-state accounting. Host
execution budgets (1,500 seconds per scenario) limit evaluation; they do not
define the latency score or require using all available research time.

See `resources/upstream/RULES.md`,
`resources/upstream/docs/performance-evaluation.md`, and
`resources/upstream/profiles/dev/profile.json` for all fixed parameters.
