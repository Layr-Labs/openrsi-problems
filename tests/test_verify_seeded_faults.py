"""Fast offline tests for seeded verification fault anchors and non-Docker proofs."""
import ast
import io
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT))
from verify import problems


class VerificationSeededFaultTests(unittest.TestCase):
    def test_seeded_fault_targets_and_anchors_apply_cleanly(self):
        addition_score = (problems.ADDITION_CHAIN / "score.py").read_text()
        self.assertEqual(addition_score.count(problems.INVALID_ACCEPTANCE_ANCHOR), 1)
        ast.parse(addition_score.replace(problems.INVALID_ACCEPTANCE_ANCHOR, problems.INVALID_ACCEPTANCE_PATCH, 1))

        echo_score = (problems.ECHO / "score.py").read_text()
        self.assertEqual(echo_score.count(problems.GRADE_DRIFT_ANCHOR), 1)
        ast.parse(echo_score.replace(problems.GRADE_DRIFT_ANCHOR, problems.GRADE_DRIFT_PATCH, 1))

        addition_env = problems.problem.json_read(problems.ADDITION_CHAIN / "environment.json")
        self.assertIn("dependencies", addition_env)

        sprint_track = problems.problem.json_read(problems.SPRINT / "track.json")
        self.assertRegex(sprint_track["problem"]["contract_sha256"], r"^[0-9a-f]{64}$")

        self.assertTrue((problems.ECHO / "content/workspace/answer/answer.txt").is_file())

    def test_sprint_track_contract_mismatch_proof_turns_red(self):
        with tempfile.TemporaryDirectory() as temporary:
            temp_root = Path(temporary).resolve()
            run_dir = temp_root / "run"
            scratch = temp_root / "scratch"
            run_dir.mkdir()
            scratch.mkdir()
            with (patch.object(problems, "ROOT", temp_root),
                  patch.object(sys, "stdout", io.StringIO())):
                verify = problems.Verification(run_dir, cwd=REPO_ROOT)
                verify.prove_sprint_track_contract_mismatch(scratch)
            self.assertEqual(verify.evidence["faults"]["sprint-track-contract-mismatch"], {
                "turned_red": True,
                "evidence": "Track validation rejected the mismatched Sprint contract digest.",
            })

    def test_pinned_source_proofs_turn_red_and_preserve_edits(self):
        with tempfile.TemporaryDirectory() as temporary:
            scratch = Path(temporary).resolve()
            verify = problems.Verification(scratch)
            with patch.dict(os.environ, {"GIT_DIR": str(scratch / "nonexistent.git")}):
                verify.prove_pinned_source(scratch)
            self.assertEqual(verify.evidence["faults"], {
                "pinned-source-checksum-mismatch": {
                    "turned_red": True,
                    "evidence": "Pinned source preparation rejected the mismatched checksum without writing files.",
                },
                "pinned-source-preserve-edits": {
                    "turned_red": True,
                    "evidence": "Pinned source preparation rejected the modified tree and preserved local edits.",
                },
            })

    def test_ecdsa_skip_separates_process_isolation_sprint_and_case_selection(self):
        source = (REPO_ROOT / "verify/problems.py").read_text()
        self.assertNotIn("This loop does not test ECDSA.", source)
        self.assertIn("ECDSA process-isolation", source)
        self.assertIn("ECDSA Sprint", source)
        self.assertIn("case selection", source)

    def test_catalog_invariants_and_source_digest_isolation_proof_turn_red(self):
        self.assertGreaterEqual(problems.check_catalog_invariants(REPO_ROOT), 4)
        with tempfile.TemporaryDirectory() as temporary:
            scratch = Path(temporary).resolve()
            verify = problems.Verification(scratch)
            verify.prove_source_digest_isolation(scratch)
            self.assertEqual(verify.evidence["faults"], {
                "source-digest-isolation": {
                    "turned_red": True,
                    "evidence": "Catalog check rejected baseline data placed inside a problem folder.",
                },
            })
            stable_missing = scratch / "missing-presentation"
            target = stable_missing / "problems/echo.42"
            shutil.copytree(problems.ECHO, target)
            (target / "content/problem/presentation.json").unlink()
            with self.assertRaisesRegex(problems.VerificationError, r"content/problem/presentation\.json"):
                problems.check_catalog_invariants(stable_missing)


if __name__ == "__main__":
    unittest.main()
