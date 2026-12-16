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

    def test_drive_records_accurate_ecdsa_skip_and_catalog_invariants(self):
        with tempfile.TemporaryDirectory() as temporary:
            scratch = Path(temporary).resolve()
            verify = problems.Verification(scratch, cwd=REPO_ROOT)

            class StopAfterCatalog(Exception):
                pass

            with patch.object(verify, "check", side_effect=StopAfterCatalog):
                with self.assertRaises(StopAfterCatalog):
                    verify.drive(scratch, "arm64", prove=False)

            skip = verify.evidence["skips"]["ecdsa-case-selection"]
            self.assertNotIn("This loop does not test ECDSA.", skip)
            self.assertIn("ECDSA process-isolation", skip)
            self.assertIn("ECDSA Sprint", skip)
            self.assertIn("case selection", skip)
            self.assertGreater(verify.evidence["checks"]["catalog-invariants"]["entries"], 0)

    def test_catalog_invariants_and_source_digest_isolation_proof_turn_red(self):
        self.assertGreater(problems.check_catalog_invariants(REPO_ROOT), 0)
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

            def make_repo(name, subpaths):
                repo = scratch / name
                for sub in subpaths:
                    shutil.copytree(problems.ECHO, repo / sub)
                return repo

            repo = make_repo("missing-presentation", ("problems/echo.42",))
            (repo / "problems/echo.42/content/problem/presentation.json").unlink()
            with self.assertRaisesRegex(problems.VerificationError, r"content/problem/presentation\.json"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("dangling-presentation-symlink", ("beta/echo.42",))
            pres = repo / "beta/echo.42/content/problem/presentation.json"
            pres.unlink()
            pres.symlink_to("missing-target.json")
            with self.assertRaisesRegex(problems.VerificationError, r"beta/echo\.42/content/problem/presentation\.json.*symbolic link"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("bad-presentation", ("beta/echo.42",))
            (repo / "beta/echo.42/content/problem/presentation.json").write_text("{}\n")
            with self.assertRaisesRegex(problems.VerificationError, r"beta/echo\.42/content/problem/presentation\.json"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("bad-definition", ("beta/echo.42",))
            def_path = repo / "beta/echo.42/definition.json"
            data = problems.problem.json_read(def_path)
            data["title"] = 25
            problems.problem.write_json(def_path, data)
            with self.assertRaisesRegex(problems.VerificationError, r"beta/echo\.42/definition\.json.*invalid title"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("duplicate-id", ("problems/echo.42", "beta/echo.42"))
            with self.assertRaisesRegex(problems.VerificationError, r"Duplicate catalog id 'echo\.42'"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("dot-prefixed", ("problems/.draft",))
            (repo / "problems/.draft/content/problem/presentation.json").unlink()
            with self.assertRaisesRegex(problems.VerificationError, r"problems/\.draft.*presentation\.json"):
                problems.check_catalog_invariants(repo)

            repo = make_repo("both-def-and-track", ("beta/echo.42",))
            (repo / "beta/echo.42/track.json").write_text("{}\n")
            with self.assertRaisesRegex(problems.VerificationError, r"exactly one of definition\.json or track\.json"):
                problems.check_catalog_invariants(repo)

            repo = scratch / "neither-def-nor-track"
            (repo / "beta/empty").mkdir(parents=True)
            with self.assertRaisesRegex(problems.VerificationError, r"exactly one of definition\.json or track\.json"):
                problems.check_catalog_invariants(repo)


if __name__ == "__main__":
    unittest.main()
