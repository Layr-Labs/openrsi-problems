import io
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import problems


class VerificationHeadDriftTests(unittest.TestCase):
    def setUp(self):
        environment_without_git = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        self.enterContext(patch.dict(os.environ, environment_without_git, clear=True))
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.workspace = Path(temporary.name)

    def git(self, repo, *args):
        return subprocess.run(
            ["git", "-C", repo, "-c", "core.hooksPath=/dev/null", *args], check=True, capture_output=True, text=True,
            env={**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
                 "GIT_AUTHOR_DATE": "2026-12-04T00:00:00Z",
                 "GIT_COMMITTER_DATE": "2026-12-04T00:00:00Z"},
        ).stdout.strip()

    def commit(self, repo, message):
        self.git(repo, "-c", "user.name=Verification Test", "-c", "user.email=verify@example.invalid",
                 "commit", "--quiet", "--no-gpg-sign", "--allow-empty", "--all", "-m", message)

    def repository(self, name):
        repo = self.workspace / name
        repo.mkdir()
        self.git(repo, "init", "--quiet", "--initial-branch=main", "--template=")
        (repo / ".gitignore").write_text("/.verify/\n")
        (repo / "fixture").write_text(f"initial {name}")
        self.git(repo, "add", "--", ".gitignore", "fixture")
        self.commit(repo, "Initial fixture")
        return repo

    def verification_directory(self, name):
        repo = self.repository(name)
        directory = repo / ".verify"
        directory.mkdir()
        self.enterContext(patch.object(problems, "ROOT", repo))
        self.enterContext(patch.object(sys, "stdout", io.StringIO()))
        return directory

    def verify(self, repo, workload):
        def doctor(verify, scratch):
            verify.evidence["pins"] = {"problems_commit": self.git(repo, "rev-parse", "--verify", "HEAD^{commit}"),
                                       "base_image": "image", "enchantment": "reader",
                                       "python": "3", "uv": "uv", "docker": "docker"}
            return "arm64"

        with (patch.object(problems, "ROOT", repo),
              patch.object(sys, "argv", ["verify/problems.py"]),
              patch.object(sys, "stdout", io.StringIO()),
              patch.object(sys, "stderr", io.StringIO()) as stderr,
              patch.object(problems.Verification, "doctor", doctor),
              patch.object(problems.Verification, "drive", side_effect=workload),
              patch.object(problems.Verification, "sweep_scoped_images")):
            exit_code = problems.main()
        evidence = json.loads((repo / ".verify/evidence.json").read_text())
        return exit_code, evidence, stderr.getvalue()

    def assert_rejects_clean_head_change(self, repo, change):
        start = self.git(repo, "rev-parse", "HEAD")

        def workload(*args):
            self.assertEqual(self.git(repo, "status", "--porcelain", "--untracked-files=all"), "")
            change()
            self.assertEqual(self.git(repo, "status", "--porcelain", "--untracked-files=all"), "")

        exit_code, evidence, stderr = self.verify(repo, workload)
        end = self.git(repo, "rev-parse", "HEAD")
        self.assertNotEqual(start, end)
        self.assertEqual((exit_code, evidence["passed"]), (1, False), f"HEAD moved from {start} to {end}")
        self.assertIn("HEAD changed", evidence["error"])
        self.assertIn(start, evidence["error"])
        self.assertIn(end, evidence["error"])
        self.assertIn(evidence["error"], stderr)
        return end

    def test_clean_commit_during_run_fails_verification(self):
        repo = self.repository("single-commit")

        def change():
            (repo / "fixture").write_text("0")
            self.commit(repo, "Change fixture")

        self.assert_rejects_clean_head_change(repo, change)

    def test_seeded_head_drift_fails_verification(self):
        end_heads = set()
        for seed in range(24):
            with self.subTest(seed=seed):
                repo = self.repository(f"seed-{seed}")
                self.git(repo, "switch", "--quiet", "-c", "alternate")
                self.commit(repo, "Prepare alternate branch")
                self.git(repo, "switch", "--quiet", "main")

                def change():
                    rng = random.Random(seed)
                    switch_branch = rng.choice((True, False))
                    for step in range(rng.randint(0 if switch_branch else 1, 5)):
                        self.commit(repo, f"Advance HEAD {step}")
                    if switch_branch:
                        self.git(repo, "switch", "--quiet", "alternate")

                end = self.assert_rejects_clean_head_change(repo, change)
                self.assertNotIn(end, end_heads)
                end_heads.add(end)

    def test_unchanged_clean_head_passes_verification(self):
        repo = self.repository("unchanged")
        alias = self.workspace / "checkout-link"
        alias.symlink_to(repo, target_is_directory=True)
        exit_code, evidence, stderr = self.verify(alias, lambda *args: None)
        self.assertEqual((exit_code, evidence["passed"]), (0, True), stderr)

    def test_poisoned_git_environment_cannot_hide_dirty_tree_or_head_drift(self):
        directory = self.verification_directory("actual")
        repo = directory.parent
        other = self.repository("other")
        start = self.git(repo, "rev-parse", "HEAD")
        with patch.dict(os.environ, GIT_DIR=str(other / ".git"), GIT_WORK_TREE=str(other)):
            verify = problems.Verification(directory)
            verify.clean_tree("start")

        (repo / "fixture").write_text("changed")
        with (self.subTest(state="dirty"),
              self.assertRaisesRegex(problems.VerificationError, "requires a clean checkout")):
            verify.clean_tree("end")

        self.commit(repo, "Change fixture during verification")
        end = self.git(repo, "rev-parse", "HEAD")
        with (self.subTest(state="committed"),
              self.assertRaisesRegex(problems.VerificationError, f"HEAD changed.*{start}.*{end}")):
            verify.clean_tree("end")

        self.assertFalse(any(key.startswith("GIT_") for key in verify.env))
        self.assertEqual(verify.env.get("HOME"), os.environ.get("HOME"))

    def test_clean_tree_rejects_parent_repository(self):
        directory = self.verification_directory("parent")
        verify = problems.Verification(directory, cwd=directory)
        with self.assertRaisesRegex(problems.VerificationError, "checkout root"):
            verify.clean_tree("start")

    def test_clean_tree_end_requires_start_head(self):
        directory = self.verification_directory("no-start")
        verify = problems.Verification(directory)
        with self.assertRaisesRegex(problems.VerificationError, "starting HEAD"):
            verify.clean_tree("end")

    def test_seeded_proof_detects_head_drift(self):
        directory = self.verification_directory("proof")
        scratch = directory / "scratch"
        scratch.mkdir()
        verify = problems.Verification(directory)
        verify.prove_head_drift(scratch)
        self.assertEqual(verify.evidence["faults"]["head-drift-during-verify"], {
            "turned_red": True,
            "evidence": "Verification rejected the clean checkout and named both commits.",
        })


if __name__ == "__main__":
    unittest.main()
