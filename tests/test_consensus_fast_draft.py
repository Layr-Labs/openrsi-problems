"""Run draft adapter tests in a process with isolated upstream module imports."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ConsensusFastDraftTests(unittest.TestCase):
    def test_upstream_pinning_without_external_dependencies(self):
        checked = subprocess.run(
            [sys.executable, "-B", "-m", "unittest", "discover", "-s",
             str(ROOT / "problems/consensus-fast-full/unit_tests"),
             "-p", "test_pinned_source.py", "-v"],
            cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    @unittest.skipUnless(
        (ROOT / "problems/consensus-fast-full/content/problem/resources/upstream").is_dir(),
        "Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare.")
    def test_offline_draft_checks(self):
        checked = subprocess.run(
            [sys.executable, "-B", "-m", "unittest", "discover", "-s",
             str(ROOT / "problems/consensus-fast-full/unit_tests"), "-v"],
            cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
