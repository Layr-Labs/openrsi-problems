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
        baseline = json.loads((UPSTREAM / "DEV_BASELINE.json").read_text())
        self.assertEqual(common.contract_digest(UPSTREAM), baseline["contract_sha256"])
        self.assertEqual(common.digest_paths(UPSTREAM / "profiles/dev"), baseline["profile_sha256"])
        for relative in ("tests/valid", "content/workspace/submission"):
            self.assertEqual(common.digest_paths(ROOT / relative), baseline["submission_sha256"])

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
        dependency_lock = json.loads((ROOT / "dependency-lock.json").read_text())
        self.assertEqual(dependency_lock["dependencies"], env["dependencies"])
        lock = json.loads((UPSTREAM / "lake-manifest.json").read_text())
        for package in lock["packages"]:
            self.assertEqual(env["dependencies"]["identities"][package["name"]],
                             package["rev"])
        checks = json.loads((ROOT / "checks.json").read_text())
        self.assertEqual(checks["reference"]["expected"]["score"],
                         json.loads((UPSTREAM / "DEV_BASELINE.json").read_text())["score"])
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


def synthetic_record(scenario, profile, index, commit):
    """Synthetic trusted-output fixture; not a measured consensus execution."""
    f, n = scenario["f"], 3 * scenario["f"] + 1
    faulty = list(range(f))
    return {
        "run": index, "seeds": evaluate.execution_seeds(profile["master_seed"], index),
        "n": n, "f": f, "q": 2 * f + 1, "w": f + 1,
        "completed": True, "reason": "done", "agreement": True,
        "validity": True, "external_validity": True,
        "adversary": {"faulty": faulty}, "ledger_violations": [],
        "nodes": [{"id": i, "faulty": i in faulty, "crashed": i in faulty,
                   "commit_vote": True, "proposed": 0, "commit": commit,
                   "retained_bytes": 0} for i in range(n)],
    }


class AggregationTests(unittest.TestCase):
    def setUp(self):
        self.profile = evaluate.profile(UPSTREAM / "profiles/dev/profile.json")
        self.scenario = self.profile["scenarios"][0]
        self.records = [synthetic_record(self.scenario, self.profile, i, 100 + (i != 0))
                        for i in range(3)]

    def test_exact_mean_rounding_once_across_33_synthetic_records(self):
        self.assertEqual(len(self.profile["scenarios"]), 11)
        outcomes = []
        for _ in range(2):
            means = []
            for s, scenario in enumerate(self.profile["scenarios"]):
                records = [synthetic_record(scenario, self.profile, i, 100 + s + (i != 0))
                           for i in range(3)]
                mean, _ = evaluate.aggregate(records, scenario, self.profile)
                means.append(mean)
            overall = sum(means, Fraction()) / len(means)
            outcomes.append(-(-overall.numerator // overall.denominator))
        self.assertEqual(outcomes, [10106, 10106])
        mean, _ = evaluate.aggregate(self.records, self.scenario, self.profile)
        self.assertEqual(mean, Fraction(30302, 3))

    def test_missing_duplicate_unfinished_and_bad_seed_rejected(self):
        cases = [self.records[:2], self.records + [deepcopy(self.records[0])]]
        for field, value in (("completed", False), ("agreement", False),
                             ("validity", False), ("external_validity", False),
                             ("seeds", [0] * 7), ("ledger_violations", ["overflow"])):
            records = deepcopy(self.records)
            records[0][field] = value
            cases.append(records)
        for records in cases:
            with self.subTest(records=records), self.assertRaises(ValueError):
                evaluate.aggregate(records, self.scenario, self.profile)

    def test_honest_completion_and_ledger_limits_enforced(self):
        for field, value in (("commit", None), ("commit_vote", False),
                             ("retained_bytes", 268435457), ("commit", -1)):
            records = deepcopy(self.records)
            records[0]["nodes"][1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                evaluate.aggregate(records, self.scenario, self.profile)


if __name__ == "__main__":
    unittest.main()
