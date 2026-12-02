"""Exports bind historical help to exact packages and committed sources."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("client_guides", ROOT / "script/export-client-guides.py")
exporter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(exporter)


class ClientGuideTests(unittest.TestCase):
    def test_export_ignores_uncommitted_help_and_records_provenance(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = "problems/new.problem/content/problem/authoring.json"
            guide = root / source
            guide.parent.mkdir(parents=True)
            guide.write_text('{"schema_version":1,"author_guidance":"Generic fixture"}\n')
            original = guide.read_bytes()
            (root / "catalog").mkdir()
            (root / "catalog/legacy-guides.json").write_text(json.dumps({
                "schema_version": 1, "packages": [{"id": "new.problem", "release": "v9",
                    "snapshot": "a" * 64, "source": source}]}))
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE)
            git("init", "-q")
            git("add", ".")
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture")
            guide.write_text('{"schema_version":1,"author_guidance":"Dirty"}')
            result = exporter.export(root, "HEAD")
            self.assertEqual(result["commit"], git("rev-parse", "HEAD").decode().strip())
            self.assertEqual(result["packages"][0]["authoring"], json.loads(original))
            self.assertEqual(result["files"][source], hashlib.sha256(original).hexdigest())
            self.assertEqual(result["packages"][0]["snapshot"], "a" * 64)

    def test_staged_echo_guide_does_not_republish_v1(self):
        definition = json.loads((ROOT / "problems/echo.42/definition.json").read_text())
        self.assertEqual(definition["release"], "v3")
        bindings = json.loads((ROOT / "catalog/legacy-guides.json").read_text())
        self.assertEqual({p["release"] for p in bindings["packages"] if p["id"] == "echo.42"}, {"v1"})
