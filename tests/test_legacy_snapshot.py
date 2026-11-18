"""Historical client exports use immutable committed bytes."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("legacy_export", ROOT / "script/export-legacy-client-data.py")
exporter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(exporter)


class LegacySnapshotTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "source"
        self.root.mkdir()
        self.git("init", "-q")
        self.content = self.root / exporter.SOURCE
        (self.content / "releases").mkdir(parents=True)
        (self.content / "releases/v1.json").write_text('{"problems":[]}\n')
        (self.content / "runtime-assets.json").write_text('{"schema_version":1,"assets":{}}\n')
        self.commit()
        self.output = Path(self.temp.name) / "snapshot"

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], stderr=subprocess.PIPE).decode().strip()

    def commit(self):
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture")

    def test_dirty_and_untracked_files_are_not_exported_and_identity_is_recorded(self):
        committed = (self.content / "releases/v1.json").read_bytes()
        (self.content / "releases/v1.json").write_text("uncommitted")
        (self.content / "secret").write_text("not an input")
        record = exporter.export(self.root, "HEAD", self.output)
        self.assertEqual(record["commit"], self.git("rev-parse", "HEAD"))
        self.assertEqual((self.output / "ecdsa-fail/releases/v1.json").read_bytes(), committed)
        self.assertFalse((self.output / "ecdsa-fail/secret").exists())
        self.assertEqual(json.loads((self.output / "SOURCE.json").read_text()), record)
        for path, digest in record["files"].items():
            self.assertEqual(hashlib.sha256((self.output / path).read_bytes()).hexdigest(), digest)
        with self.assertRaisesRegex(ValueError, "already exists"):
            exporter.export(self.root, "HEAD", self.output)

    def test_symlinks_are_not_exported(self):
        (self.content / "escape").symlink_to("/etc/passwd")
        self.commit()
        with self.assertRaisesRegex(ValueError, "Unsupported"):
            exporter.export(self.root, "HEAD", self.output)
        self.assertFalse(self.output.exists())
