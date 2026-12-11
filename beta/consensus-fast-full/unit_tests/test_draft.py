"""Offline adapter/aggregation tests, not Lean or simulator qualification."""
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / "content/problem/resources/upstream"
if not UPSTREAM.is_dir():
    raise unittest.SkipTest("Pinned upstream required: run develop.py --upstream CHECKOUT prepare.")
sys.path.insert(0, str(ROOT))
import develop
import submission_io
import score
sys.path[:0] = [str(UPSTREAM / name) for name in ("scripts", "verifier", "simulator")]
import common
import evaluate


def setUpModule():
    develop.prepare()


class DraftTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name)

    def test_frozen_source_baseline_contract_and_profile_hashes(self):
        inventory = json.loads((ROOT / "content/problem/resources/SOURCES.json").read_text())
        for item in inventory["files"]:
            self.assertEqual(hashlib.sha256((UPSTREAM / item["path"]).read_bytes()).hexdigest(),
                             item["sha256"], item["path"])
        baseline = json.loads((UPSTREAM / "BASELINE.json").read_text())
        self.assertEqual(baseline["profile_id"], "consensus-fast-dev-v5")
        self.assertEqual(common.contract_digest(UPSTREAM), baseline["contract_sha256"])
        self.assertEqual(common.digest_paths(UPSTREAM / "profiles/dev"), baseline["profile_sha256"])
        for relative in ("tests/valid", "content/workspace/submission"):
            self.assertEqual(common.digest_paths(ROOT / relative), baseline["source"]["sha256"])
        self.assertEqual(common.digest_paths(UPSTREAM / "submission"),
                         common.digest_paths(UPSTREAM / "baseline/submission"))

    def test_valid_source_roundtrip_deterministic(self):
        source = ROOT / "tests/valid"
        raw = submission_io.encode(source)
        self.assertEqual(raw, submission_io.encode(source))
        target = submission_io.decode(raw, self.work / "candidate")
        self.assertEqual(common.digest_paths(source), common.digest_paths(target))
        self.assertEqual(raw, submission_io.encode(target))

    def test_invalid_missing_and_score_claim_rejected(self):
        for name in ("invalid-proof", "unexpected-file", "missing"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                submission_io.encode(ROOT / "tests" / name)

    def test_duplicate_keys_traversal_and_wrong_schema_rejected(self):
        for raw in (b'{"version":1,"version":1,"files":{}}',
                    b'{"version":true,"files":{}}',
                    b'{"version":1,"files":{"../escape.lean":"x"}}',
                    b'{"version":1,"files":{"/escape.lean":"x"}}',
                    b'{"version":1,"files":{"ConsensusCandidate//X.lean":"x"}}',
                    b'{"version":1,"files":{},"score":0}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                submission_io.decode(raw, self.work / "candidate")
        self.assertFalse((self.work / "escape.lean").exists())

    def test_nonregular_and_existing_destination_rejected(self):
        source = self.work / "source"
        source.mkdir()
        (source / "Solution.lean").symlink_to(ROOT / "tests/valid/Solution.lean")
        with self.assertRaises(ValueError):
            submission_io.encode(source)
        with self.assertRaises(OSError):
            submission_io.regular_bytes(source / "Solution.lean", 10000)
        raw = submission_io.encode(ROOT / "tests/valid")
        with self.assertRaises(FileExistsError):
            submission_io.decode(raw, source)

    def test_oversized_source_rejected(self):
        raw = json.dumps({"version": 1, "files": {
            "Solution.lean": " " * (submission_io.check_submission.MAX_FILE_BYTES + 1)}}).encode()
        with self.assertRaisesRegex(ValueError, "byte limits"):
            submission_io.decode(raw, self.work / "candidate")

    def test_reference_harness_produces_baseline_without_gateway(self):
        workspace = self.work / "workspace"
        workspace.mkdir()
        task = self.work / "task.json"
        task.write_text(json.dumps({"problem": {"files": str(ROOT / "content/problem")},
                                    "workspace": str(workspace), "gateway": None}))
        subprocess.run([sys.executable, str(ROOT / "reference/agent.py")], check=True,
                       env={**os.environ, "OPENRSI_TASK": str(task)})
        self.assertEqual(submission_io.encode(workspace / "submission"),
                         submission_io.encode(ROOT / "tests/valid"))

    def test_valid_source_never_gets_fabricated_score(self):
        artifact, result = self.work / "submission", self.work / "result.json"
        artifact.write_bytes(submission_io.encode(ROOT / "tests/valid"))
        result.write_text('{"status":"evaluated","score":0}')
        self.assertEqual(score.main(artifact, result), 3)
        self.assertFalse(result.exists())

    def test_incorrect_certificate_is_not_mistaken_for_proof_acceptance(self):
        # This fixture passes the lexical policy. Only actual Lean checking
        # may reject the proof term; a missing platform SDK must not fake it.
        artifact, result = self.work / "submission", self.work / "result.json"
        artifact.write_bytes(submission_io.encode(ROOT / "tests/invalid-certificate"))
        self.assertEqual(score.main(artifact, result), 3)
        self.assertFalse(result.exists())

    def test_fresh_initial_workspace_and_explicit_workspace_environment(self):
        for repeat in range(2):
            workspace = self.work / str(repeat)
            shutil.copytree(ROOT / "content/workspace", workspace)
            task = self.work / "task.json"
            task.write_text(json.dumps({"problem": {"files": str(ROOT / "content/problem")},
                                        "workspace": str(workspace), "gateway": None}))
            subprocess.run([sys.executable, str(ROOT / "reference/agent.py")], check=True,
                           env={**os.environ, "OPENRSI_TASK": str(task),
                                "OPENRSI_WORKSPACE": str(workspace)})
            self.assertEqual(submission_io.encode(workspace / "submission"),
                             submission_io.encode(ROOT / "tests/valid"))

    def test_delivery_declares_protected_execution_and_actual_score_semantics(self):
        env = json.loads((ROOT / "environment.json").read_text())
        self.assertIn("isolated-candidate-subprocess-v1",
                      env["requirements"]["capabilities"])
        self.assertTrue(env["verification_gaps"])
        self.assertEqual(env["score"]["kind"], "integer")
        self.assertEqual(env["score"]["direction"], "minimize")
        self.assertEqual(env["score"]["unit"], "nanoseconds")
        self.assertEqual(env["artifact"]["max_bytes"], submission_io.MAX_ARTIFACT)
        self.assertEqual(env["runtime"], {"vm_tier": "large"})
        dependency_lock = json.loads((ROOT / "dependency-lock.json").read_text())
        self.assertEqual(dependency_lock["dependencies"], env["dependencies"])
        lock = json.loads((UPSTREAM / "lake-manifest.json").read_text())
        for package in lock["packages"]:
            self.assertEqual(env["dependencies"]["identities"][package["name"]],
                             package["rev"])
        baseline = json.loads((UPSTREAM / "BASELINE.json").read_text())
        self.assertEqual(env["dependencies"]["identities"]["profile"],
                         f"{baseline['profile_id']}; sha256:{baseline['profile_sha256']}")
        checks = json.loads((ROOT / "checks.json").read_text())
        self.assertEqual(checks["reference"]["expected"]["score"], baseline["score"])
        self.assertEqual(checks["tests"][0]["expected"]["score"], baseline["score"])
        self.assertIn("invalid-certificate", [case["name"] for case in checks["tests"]])

    def test_missing_artifact_is_invalid(self):
        result = self.work / "result.json"
        self.assertEqual(score.main(self.work / "missing", result), 0)
        self.assertEqual(json.loads(result.read_text())["status"], "invalid")

    def test_stage_handoffs_accept_preceding_stage_artifact_limits(self):
        stages = json.loads((ROOT / "environment.json").read_text())["protected_stages"]
        # Transfer limits apply to incoming snapshots as well as exports.
        # Proof objects and the extracted C tree cross these boundaries whole.
        for producer, consumer in (("proof", "audit"), ("extract", "compile")):
            for key in ("transfer_max_bytes", "transfer_max_files"):
                self.assertGreaterEqual(stages[consumer][key], stages[producer][key],
                                        f"{producer} -> {consumer}: {key}")
        # The protocol stage receives one library from the native compiler.
        self.assertGreaterEqual(stages["protocol"]["transfer_max_bytes"],
                                stages["compile"]["transfer_max_bytes"])


def synthetic_record(scenario, profile, index, commit, seed=None):
    """Synthetic trusted-output fixture; not a measured consensus execution."""
    f, n = scenario["f"], 3 * scenario["f"] + 1
    faulty = list(scenario["decoys"][index])
    scenario_seed = evaluate.scenario_seed(profile, scenario, None) if seed is None else seed
    return {
        "run": index,
        "seeds": evaluate.execution_seeds(scenario_seed, index, one_way=True),
        "n": n, "f": f, "q": 2 * f + 1, "w": f + 1,
        "completed": True, "reason": "done", "agreement": True,
        "validity": True, "external_validity": True,
        "adversary": {"faulty": faulty}, "ledger_violations": [],
        "nodes": [{"id": i, "faulty": i in faulty, "crashed": False,
                   "commit_vote": True, "proposed": 0, "commit": commit,
                   "retained_bytes": 0,
                   "func_requests": {"hash": 1, "asks_eval": 0}} for i in range(n)],
    }


class AggregationTests(unittest.TestCase):
    def setUp(self):
        self.profile = evaluate.profile(UPSTREAM / "profiles/dev/profile.json")
        self.scenario = self.profile["scenarios"][0]
        self.seed = evaluate.scenario_seed(self.profile, self.scenario, None)
        self.records = [synthetic_record(self.scenario, self.profile, i, 60_000_000 + i, self.seed)
                        for i in range(len(self.scenario["decoys"]))]

    def test_v5_profile_has_84_runs_and_exact_40_20_20_20_worst_decoy_rounding_once(self):
        self.assertEqual(self.profile["id"], "consensus-fast-dev-v5")
        self.assertEqual(self.profile["schema_version"], 2)
        self.assertEqual(len(self.profile["scenarios"]), 4)
        self.assertEqual(sum(len(s["seeds"]) for s in self.profile["scenarios"]), 84)
        self.assertEqual([(b["id"], b["weight"]) for b in self.profile["behaviours"]],
                         [("honest-behaving", 40), ("crash", 20), ("withhold", 20), ("split-brain", 20)])

        # Distinct worst decoys per scenario so fractional 40/20/20/20 mean rounds up once.
        # Worst commits: 100_000_001, 200_000_000, 300_000_000, 400_000_000 (+10_000 init)
        # => worst latencies: 100_010_001, 200_010_000, 300_010_000, 400_010_000
        # Weighted mean = (40*100_010_001 + 20*200_010_000 + 20*300_010_000 + 20*400_010_000)/100
        #               = 220_010_000.4 => ceil = 220_010_001
        worst_commits = [100_000_001, 200_000_000, 300_000_000, 400_000_000]
        outcomes = []
        for _ in range(2):
            means, details = [], []
            for scenario, worst_commit in zip(self.profile["scenarios"], worst_commits):
                seed = evaluate.scenario_seed(self.profile, scenario, None)
                records = [synthetic_record(scenario, self.profile, i,
                                            worst_commit - (len(scenario["decoys"]) - 1 - i), seed)
                           for i in range(len(scenario["decoys"]))]
                worst, detail = evaluate.aggregate(records, scenario, self.profile, seed)
                self.assertEqual(worst, Fraction(worst_commit + 10_000))
                self.assertEqual(detail["worst_ns"], worst_commit + 10_000)
                means.append(worst)
                details.append(detail)
            total_score, metrics = score.aggregate_profile(self.profile, means, details, evaluate)
            outcomes.append(total_score)
            self.assertEqual(metrics["profile"], "consensus-fast-dev-v5")
            self.assertEqual(metrics["simulations"], 84)
            self.assertEqual(metrics["seeds"], "public")
            self.assertNotIn("seed_commitment", metrics)
            self.assertEqual(metrics["latency_floor_ns"], 50_010_000)
            self.assertEqual(metrics["functionality_requests"], 84 * 5)
        self.assertEqual(outcomes, [220_010_001, 220_010_001])

    def test_keyed_seed_derivation_commitment_and_scrub(self):
        key = b"a" * 32
        keyed_seed = evaluate.scenario_seed(self.profile, self.scenario, key)
        self.assertNotEqual(keyed_seed, self.seed)
        records = [synthetic_record(self.scenario, self.profile, i, 60_000_000 + i, keyed_seed)
                   for i in range(len(self.scenario["decoys"]))]
        worst, detail = evaluate.aggregate(records, self.scenario, self.profile, keyed_seed)
        means = [worst] * 4
        details = [detail] * 4
        total_score, metrics = score.aggregate_profile(self.profile, means, details, evaluate, key=key)
        self.assertEqual(total_score, 60_010_020)
        self.assertEqual(metrics["seeds"], "secret")
        self.assertEqual(metrics["seed_commitment"], evaluate.seed_commitment(key))

        with tempfile.TemporaryDirectory() as directory:
            cfg = Path(directory) / "scenario.cfg"
            cfg.write_text(evaluate.configuration(self.profile, self.scenario, keyed_seed))
            jsonl = Path(directory) / "run.jsonl"
            jsonl.write_text(json.dumps(records[0]) + "\n")
            evaluate.scrub([cfg, jsonl])
            self.assertNotIn(str(keyed_seed), cfg.read_text())
            self.assertNotIn("seeds", json.loads(jsonl.read_text()))

    def test_missing_duplicate_unfinished_bad_seed_and_wrong_decoy_rejected(self):
        cases = [self.records[:20], self.records + [deepcopy(self.records[0])]]
        for field, value in (("completed", False), ("agreement", False),
                             ("external_validity", False), ("validity", "not-a-bool"),
                             ("seeds", [0] * 7), ("ledger_violations", ["overflow"]),
                             ("adversary", {"faulty": [5, 6]})):
            records = deepcopy(self.records)
            records[0][field] = value
            cases.append(records)
        for records in cases:
            with self.subTest(records=records[0] if records else None), self.assertRaises(ValueError):
                evaluate.aggregate(records, self.scenario, self.profile, self.seed)

        # In v5, validity=False is recorded and allowed as long as external_validity=True.
        records = deepcopy(self.records)
        records[0]["validity"] = False
        worst, _ = evaluate.aggregate(records, self.scenario, self.profile, self.seed)
        self.assertEqual(worst, Fraction(60_010_020))

    def test_honest_completion_floor_and_ledger_limits_enforced(self):
        # Node 2 is honest in decoy 0 ([0, 1] are faulty).
        for field, value in (("commit", None), ("commit_vote", False), ("crashed", True),
                             ("retained_bytes", 268435457), ("commit", -1),
                             ("func_requests", {})):
            records = deepcopy(self.records)
            records[0]["nodes"][2][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                evaluate.aggregate(records, self.scenario, self.profile, self.seed)

        # Latency below one-hop floor (50_010_000 ns) must be rejected.
        below_floor = deepcopy(self.records)
        for node in below_floor[0]["nodes"]:
            node["commit"] = 49_999_999
        with self.assertRaisesRegex(ValueError, "floor"):
            evaluate.aggregate(below_floor, self.scenario, self.profile, self.seed)

    def test_non_schema_2_profile_rejected(self):
        worst, detail = evaluate.aggregate(self.records, self.scenario, self.profile, self.seed)
        for bad_version in (1, 0, 3, None):
            bad_profile = deepcopy(self.profile)
            if bad_version is None:
                bad_profile.pop("schema_version", None)
            else:
                bad_profile["schema_version"] = bad_version
            with self.subTest(schema_version=bad_version):
                with self.assertRaisesRegex(ValueError, "schema_version") as ctx:
                    score.aggregate_profile(bad_profile, [worst] * 4, [detail] * 4, evaluate)
                self.assertNotIsInstance(ctx.exception, score.Rejected)
                with self.assertRaisesRegex(ValueError, "schema_version") as sim_ctx:
                    score.simulate(None, Path("libprotocol.so"), Path("."), bad_profile,
                                   evaluate, RuntimeError)
                self.assertNotIsInstance(sim_ctx.exception, score.Rejected)


if __name__ == "__main__":
    unittest.main()
