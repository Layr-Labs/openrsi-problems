"""Run draft adapter tests in a process with isolated upstream module imports."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ConsensusFastDraftTests(unittest.TestCase):
    def test_offline_draft_checks(self):
        checked = subprocess.run(
            [sys.executable, "-B", "-m", "unittest", "discover", "-s",
             str(ROOT / "problems/consensus-fast-full/unit_tests"), "-v"],
            cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
