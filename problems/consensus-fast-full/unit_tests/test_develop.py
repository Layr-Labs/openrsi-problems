"""Generated inputs must preserve the original fixtures and local edits."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import develop
UPSTREAM = ROOT / "content/problem/resources/upstream"
if UPSTREAM.is_dir():
    sys.path.insert(0, str(UPSTREAM / "scripts"))
    from common import digest_paths


@unittest.skipUnless(UPSTREAM.is_dir(), "Prepare the pinned upstream for baseline fixture tests.")
class PreparationTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        self.root = self.repo / "problems/consensus-fast-full"
        resources = self.root / "content/problem/resources"
        shutil.copytree(UPSTREAM, resources / "upstream",
                        ignore=shutil.ignore_patterns("__pycache__", ".DS_Store"))
        shutil.copyfile(ROOT / "content/problem/resources/SOURCES.json",
                        resources / "SOURCES.json")
        shutil.copyfile(ROOT / "upstream.lock.json", self.root / "upstream.lock.json")
        shutil.copytree(ROOT / "fixtures", self.root / "fixtures")

    def test_generated_bytes_match_all_original_trees_and_are_idempotent(self):
        develop.prepare(self.root)
        # Independent hashes captured before removing duplicate tracked trees.
        expected = json.loads((ROOT / "fixtures/expected-trees.json").read_text())
        for relative, digest in expected.items():
            self.assertEqual(digest_paths(self.root / relative), digest, relative)
        before = {p: p.stat().st_mtime_ns for rel in develop.GENERATED
                  for p in (self.root / rel).rglob("*")}
        develop.prepare(self.root)
        self.assertEqual(before, {p: p.stat().st_mtime_ns for p in before})

    def test_partial_preparation_can_resume(self):
        solution = self.root / "tests/valid/Solution.lean"
        solution.parent.mkdir(parents=True)
        original = ROOT / "content/problem/resources/upstream/submission/Solution.lean"
        solution.write_bytes(original.read_bytes())
        develop.prepare(self.root)
        self.assertEqual(digest_paths(solution.parent), digest_paths(original.parent))

    def test_modified_or_extra_files_are_preserved_before_any_output_is_written(self):
        target = self.root / "tests/unexpected-file"
        target.mkdir(parents=True)
        for name in ("Solution.lean", "my-notes.txt"):
            with self.subTest(name=name):
                path = target / name
                path.write_text("local edit")
                with self.assertRaisesRegex(ValueError, "Preserving"):
                    develop.prepare(self.root)
                self.assertEqual(path.read_text(), "local edit")
                self.assertFalse((self.root / "content/workspace").exists())
                path.unlink()

    def test_symlinked_outputs_are_rejected(self):
        outside = self.repo / "outside"
        outside.mkdir()
        for relative in ("tests", "tests/valid", "tests/valid/Solution.lean"):
            with self.subTest(relative=relative):
                target = self.root / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(outside, target_is_directory=True)
                with self.assertRaises(ValueError):
                    develop.prepare(self.root)
                self.assertEqual(list(outside.iterdir()), [])
                self.assertFalse((self.root / "content/workspace").exists())
                target.unlink()

    def test_changed_baseline_is_rejected(self):
        path = self.root / "content/problem/resources/upstream/submission/Solution.lean"
        path.write_text("changed upstream")
        with self.assertRaisesRegex(ValueError, "pinned"):
            develop.prepare(self.root)
        self.assertFalse((self.root / "tests").exists())

    def test_prepared_upstream_can_validate_through_real_authoring_cli(self):
        def omit_generated(folder, names):
            return [name for name in names if name in {"__pycache__", ".DS_Store"}
                    or (Path(folder) / name).relative_to(ROOT).as_posix() in develop.GENERATED]

        shutil.copytree(ROOT, self.root, dirs_exist_ok=True, ignore=omit_generated)
        shutil.copytree(ROOT.parents[1] / "script", self.repo / "script",
                        ignore=shutil.ignore_patterns("__pycache__"))
        self.assertFalse((self.root / "tests/valid").exists())
        checked = subprocess.run(
            [sys.executable, "-B", str(self.root / "develop.py"), "validate"],
            cwd=self.repo, capture_output=True, text=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertTrue((self.root / "tests/valid/Solution.lean").is_file())
        self.assertTrue(json.loads(checked.stdout)["valid"])
        help_result = subprocess.run(
            [sys.executable, "-B", str(self.root / "develop.py"), "check", "--help"],
            cwd=self.repo, capture_output=True, text=True)
        self.assertEqual(help_result.returncode, 0, help_result.stderr)
        self.assertIn("--runtime", help_result.stdout)


if __name__ == "__main__":
    unittest.main()
