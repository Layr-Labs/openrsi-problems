"""Publishing must identify clean source revisions before staging build inputs."""
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "prepare_ecdsa_package", ROOT / "script/prepare-ecdsa-package.py")
prepare = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prepare)


class PreparationSourceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.git("init", "--quiet")
        (self.root / "source.txt").write_text("committed source\n")
        self.git("add", "source.txt")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "Fixture")
        self.revision = self.git("rev-parse", "HEAD").strip()

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    def test_clean_checkout_records_exact_revision_and_rejects_wrong_pin(self):
        self.assertEqual(prepare.clean_checkout(self.root, self.revision),
                         (self.root, self.revision))
        with self.assertRaisesRegex(ValueError, "revision"):
            prepare.clean_checkout(self.root, "0" * 40)

    def test_modified_and_untracked_inputs_cannot_claim_clean_revision(self):
        (self.root / "source.txt").write_text("uncommitted change\n")
        with self.assertRaisesRegex(ValueError, "clean, committed"):
            prepare.clean_checkout(self.root)
        (self.root / "source.txt").write_text("committed source\n")
        (self.root / "untracked.txt").write_text("unreviewed input\n")
        with self.assertRaisesRegex(ValueError, "clean, committed"):
            prepare.clean_checkout(self.root)

    def test_nested_directory_cannot_stand_in_for_source_repository(self):
        nested = self.root / "nested"
        nested.mkdir()
        with self.assertRaisesRegex(ValueError, "repository root"):
            prepare.clean_checkout(nested)
