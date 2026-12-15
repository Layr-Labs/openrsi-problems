"""Pinning tests use a tiny local Git repository; no network or Lean required."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / "script"))
import pinned_source
import problem


class PinnedSourceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name) / "problem"
        self.root.mkdir()
        self.checkout = Path(temporary.name) / "upstream"
        self.checkout.mkdir()
        self.git("init", "-q")
        self.files = {"submission/Solution.lean": (b"-- test baseline\n", False),
                      "scripts/probe.sh": (b"exit 0\n", True),
                      "notes,original.md": (b"upstream", False)}
        for name, (data, executable) in self.files.items():
            path = self.checkout / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            path.chmod(0o755 if executable else 0o644)
        (self.checkout / "AGENTS.md").write_text("Excluded reference text.")
        self.git("add", ".")
        self.git("commit", "-qm", "test fixture")
        self.pin = {"repository": "https://example.invalid/upstream",
                    "revision": self.git("rev-parse", "HEAD").strip(), "excluded": ["AGENTS.md"],
                    "tree_sha256": problem.digest(self.files)}
        self.save_pin()

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-C", str(self.checkout), "-c", "user.name=Test",
             "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
             "-c", "core.hooksPath=/dev/null", *args], text=True, stderr=subprocess.PIPE)

    def save_pin(self):
        (self.root / "upstream.lock.json").write_text(json.dumps(self.pin))

    @property
    def output(self):
        return self.root / "content/problem/resources/upstream"

    def prepare(self, checkout=None):
        pinned_source.prepare(self.root, checkout, self.output, self.output.parent / "SOURCES.json")

    def test_committed_bytes_and_modes_ignore_worktree_edits_and_are_reused_offline(self):
        (self.checkout / "submission/Solution.lean").write_text("local work")
        self.prepare(self.checkout)
        self.assertEqual(pinned_source.local_files(self.output), self.files)
        self.assertFalse((self.output / "AGENTS.md").exists())
        manifest = self.output.parent / "SOURCES.json"
        expected = {k: v for k, v in self.pin.items() if k != "tree_sha256"}
        expected["files"] = [
            {"path": name, "sha256": hashlib.sha256(data).hexdigest(), "executable": executable}
            for name, (data, executable) in sorted(self.files.items())
        ]
        self.assertEqual(manifest.read_bytes(), (json.dumps(expected, indent=2) + "\n").encode())
        before = manifest.stat().st_mtime_ns
        self.prepare()
        self.assertEqual(before, manifest.stat().st_mtime_ns)
        self.assertEqual((self.checkout / "submission/Solution.lean").read_text(), "local work")

    def test_case_aliases_cannot_overwrite_staged_files(self):
        alias = "submission/solution.lean"
        blob = self.git("rev-parse", "HEAD:submission/Solution.lean").strip()
        self.git("-c", "core.ignorecase=false", "update-index", "--add", "--cacheinfo", f"100644,{blob},{alias}")
        self.git("commit", "-qm", "case alias")
        self.files[alias] = self.files["submission/Solution.lean"]
        self.pin.update(revision=self.git("rev-parse", "HEAD").strip(), tree_sha256=problem.digest(self.files))
        self.save_pin()
        if (self.checkout / alias).exists():
            with self.assertRaises(FileExistsError):
                self.prepare(self.checkout)
            self.assertFalse(self.output.exists())
            self.assertFalse((self.output.parent / "SOURCES.json").exists())
        else:
            self.prepare(self.checkout)
            self.assertEqual(pinned_source.local_files(self.output), self.files)

    def test_missing_checkout_gives_actionable_error(self):
        with self.assertRaisesRegex(ValueError, "--upstream"):
            self.prepare()
        self.assertFalse(self.output.exists())

    def test_wrong_tree_checksum_and_unavailable_revision_do_not_write(self):
        self.pin["tree_sha256"] = "0" * 64
        self.save_pin()
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.prepare(self.checkout)
        self.assertFalse(self.output.exists())
        self.pin["revision"] = "0" * 40
        self.save_pin()
        with self.assertRaises(subprocess.CalledProcessError):
            self.prepare(self.checkout)
        self.assertFalse(self.output.exists())

    def test_existing_upstream_edits_are_preserved(self):
        self.prepare(self.checkout)
        path = self.output / "submission/Solution.lean"
        path.write_text("local edit")
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.prepare(self.checkout)
        self.assertEqual(path.read_text(), "local edit")

    def test_existing_inventory_edit_prevents_materialization(self):
        manifest = self.output.parent / "SOURCES.json"
        manifest.parent.mkdir(parents=True)
        manifest.write_text("local edit")
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.prepare(self.checkout)
        self.assertFalse(self.output.exists())
        self.assertEqual(manifest.read_text(), "local edit")

    def test_symlinked_archive_or_destination_rejected(self):
        (self.checkout / "link").symlink_to("submission/Solution.lean")
        self.git("add", "link")
        self.git("commit", "-qm", "symlink")
        self.pin["revision"] = self.git("rev-parse", "HEAD").strip()
        self.save_pin()
        with self.assertRaisesRegex(ValueError, "Non-regular"):
            self.prepare(self.checkout)
        self.output.parent.mkdir(parents=True)
        self.output.symlink_to(self.checkout, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "non-directory"):
            self.prepare(self.checkout)


if __name__ == "__main__":
    unittest.main()
