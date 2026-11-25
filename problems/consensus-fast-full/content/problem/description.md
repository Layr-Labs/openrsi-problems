# Consensus Fast: full development track

Design faster secret-sharing-based asynchronous consensus in the supplied
setup-free ideal-primitive model. Prove one-shot multi-valued agreement and
probabilistic termination in Lean, then minimize simulated decision latency.
Concrete cryptographic implementations and their security proofs are outside
this task.

## Starting material and deliverable

The workspace's `submission/` contains the upstream Das MVA baseline with fast
broadcast, eager dispersal, and its complete certificate. You may improve or
replace it. Frozen contract sources, verifier, simulator, dependency pins, rules,
and eleven-scenario profile are in `resources/upstream/`.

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
total. Preserve the module layout and source restrictions in
`resources/upstream/docs/grader.md`.

## Correctness

The exact frozen `Consensus.Certificate` is authoritative:

- `n = 3f + 1`, exactly `2f + 1` honest and `f` Byzantine-designated nodes;
  proofs cover every static assignment of that size, hidden from the protocol.
- Honest returns agree across the execution. Returned values must have been
  proposed by some participant and validated by the returning honest node.
  Honest-proposer and unanimity validity are not additional requirements.
- For each positive rational error tolerance, termination has a finite logical
  horizon with success probability at least one minus that tolerance, after all
  honest proposals, under the frozen segmented-trace fairness and bounded
  validation propagation assumptions. Logical horizons are not network deadlines.
- Use the supplied authenticated network, ideal ASKS and CRH semantics,
  serialization, reconstruction conditions and random range. Fair traces bound
  Byzantine hash requests by `2^128`; CRH responses require explicit requests.
  No trusted dealer, correlated setup, signatures, VRF, threshold signatures, or
  common-coin oracle are supplied.

The exact Lean type/identity audit permits only `propext`, `Quot.sound` and
`Classical.choice` as transitive axioms. Admissions, extra axioms,
`native_decide`, and the forbidden execution/metaprogramming constructs listed
in the grader requirements are rejected, including in unused modules.
The certified term is extracted through the organizer adapter and simulated.
Local random steps support at most 65,536 branches with probabilities exact
multiples of `2^-64`.

## Evaluation and score

The frozen `consensus-fast-dev-v2` profile supplies distinct 512-byte inputs at
time zero and immediate validation votes. Committees have 4, 7 or 10 nodes,
with exactly `f` Byzantine-designated participants. Eleven scenarios cover
honest-behaving designated faults, crashes, withholding, split-brain behavior
and a latency spike. All three execution indices (0, 1, 2) per scenario are
required, using master seed `20261111`.

For every scenario `s` and execution `r`, take the last required honest commit
timestamp `T[s,r]` in nanoseconds from input availability:

```text
L[s,r] = T[s,r] + 10,000
scenario_mean[s] = sum(L[s,r] for r in {0,1,2}) / 3
score = ceil(sum(scenario_mean[s] for all eleven scenarios) / 11)
```

Use exact rational means and round up once. Lower is better. The result must be
an integer from zero through `2^53 - 1`. Every execution must be present, unique,
complete, and compliant with the fixed seeds, agreement/validity, honest-node
completion and resource checks. Failed or unfinished executions cannot be
dropped. Proof failures, missing answers and noncompliant runs receive no score.
The trusted evaluator computes the score; a candidate's reported score is ignored.

The profile fixes network and primitive costs, a 256 MiB per-node
delivered-wire-byte ledger, a 120-second simulated deadline and a 200,000,000-event
limit. The ledger is not full retained-state accounting. Host execution budgets
limit evaluation; they do not define the latency score or require using all
available research time.

See `resources/upstream/RULES.md`,
`resources/upstream/docs/performance-evaluation.md`, and
`resources/upstream/profiles/dev/profile.json` for all fixed parameters.
This is the upstream **development** profile; its production profile remains
pending. The OpenRSI runtime port is also pending, as recorded in the draft README.
No working OpenRSI scoring service is claimed by this draft.
