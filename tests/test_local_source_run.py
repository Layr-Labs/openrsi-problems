import importlib
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
author = importlib.import_module("problem")
checker = importlib.import_module("problem_check")
draft = importlib.import_module("draft_run")
delivery = importlib.import_module("problem_delivery")


class LocalSourceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / "source"
        shutil.copytree(author.ROOT / "examples/addition-chain", self.source)
        self.output = self.root / "result"
        self.engine = None
        owner = self

        class Engine:
            def __init__(self, api, env, output):
                self.author, self.env, self.output = api, env, output
                self.tags, self.dependencies = [], None
                self.closed = False
                owner.engine = self
            def build(self, *_args, **_kwargs):
                self.tags.append("local-image-" + str(len(self.tags)))
                return "sha256:" + str(len(self.tags)) * 64
            def run(self, *_args, **_kwargs):
                raise AssertionError("Use the test reference candidate")
            def close(self):
                self.closed = True
        self.Engine = Engine
        self.runtime = {"backend": "docker", "os": "linux", "architecture": "arm64",
                        "execution_mode": "native", "capabilities": checker.CAPABILITIES,
                        "memory_mib": 32768, "cpus": 16, "local_free_disk_mib": 65536}

    def reference(self, _engine, folder, _definition, _reference, stage):
        target = stage / "candidate"
        author.copy_files(author.source_files(folder / "tests/valid"), target)
        return target, "reference", ""

    def fake_operations(self):
        from contextlib import ExitStack
        stack = ExitStack()
        stack.enter_context(patch.object(checker, "docker_runtime", return_value=self.runtime))
        stack.enter_context(patch.object(checker, "DockerChecks", self.Engine))
        stack.enter_context(patch.object(checker, "downloads",
                                        side_effect=lambda _dep, _cache, stage, _arch=None: stage.mkdir()))
        stack.enter_context(patch.object(author, "reference_candidate", self.reference))
        stack.enter_context(patch.object(delivery, "export_image", side_effect=AssertionError("Local runs must never export")))
        stack.enter_context(patch.object(delivery, "verified_delivery", side_effect=AssertionError("No package prerequisite")))
        return stack

    def test_registered_source_runs_before_checks_or_publication(self):
        with self.fake_operations(), patch.object(checker, "score", return_value={"status": "evaluated", "score": 0}):
            report = draft.run(author, self.source, None, self.output,
                               source_sha256=author.digest(author.source_files(self.source)))
        self.assertTrue(report["completed"])
        self.assertTrue(report["passed"])
        self.assertFalse(report["submission_eligible"])
        self.assertTrue((self.output / "candidate").is_dir())
        self.assertFalse(any(self.output.glob("*.tar*")))
        self.assertTrue(self.engine.closed)

    def test_registration_race_fails_before_execution(self):
        identity = author.digest(author.source_files(self.source))
        (self.source / "score.py").write_text("changed")
        with self.fake_operations():
            report = draft.run(author, self.source, None, self.output, source_sha256=identity)
        self.assertIn("Register the update", report["error"])
        self.assertIsNone(self.engine)

    def test_selected_harness_builder_does_not_replace_evaluator_build(self):
        from unittest.mock import Mock
        build = Mock(return_value="sha256:" + "f" * 64)
        harness = self.source / "reference"
        with self.fake_operations(), patch.object(checker, "score", return_value={"status": "evaluated", "score": 5}):
            report = draft.run(author, self.source, None, self.output, harness, harness_builder=build)
        self.assertTrue(report["passed"], report)
        build.assert_called_once()
        self.assertEqual(build.call_args.args[1].name, ".experiment-harness")
        self.assertEqual(report["harness_image"], "sha256:" + "f" * 64)
        self.assertNotEqual(report["runtime"]["evaluator_image"], report["harness_image"])
        build.reset_mock()
        with self.fake_operations(), patch.object(checker, "score", return_value={"status": "evaluated", "score": 5}):
            report = draft.run(author, self.source, None, self.root / "reference-result", harness_builder=build)
        self.assertTrue(report["passed"])
        build.assert_not_called()

    def test_invalid_candidate_is_completed_and_failure_retains_candidate(self):
        with self.fake_operations(), patch.object(checker, "score", return_value={"status": "invalid", "reason": "bad_answer"}):
            report = draft.run(author, self.source, None, self.output)
        self.assertTrue(report["completed"])
        self.assertFalse(report["passed"])
        with self.fake_operations(), patch.object(checker, "score", side_effect=ValueError("scorer crashed")):
            report = draft.run(author, self.source, None, self.root / "failed")
        self.assertEqual(report["error"], "scorer crashed")
        self.assertTrue((self.root / "failed/candidate").is_dir())
        self.assertTrue(self.engine.closed)

    def test_local_suite_pass_does_not_grant_publication(self):
        def score(_author, _engine, _image, _policy, candidate, *_):
            return {"status": "evaluated", "score": 5} if candidate.name in ("valid", "candidate") else {"status": "invalid"}
        # Match this example's actual reference score without assuming it.
        definition, spec, _ = author.validate(self.source)
        expected = spec["reference"]["expected"]
        def result(*args):
            candidate = args[4]
            if candidate.name in ("valid", "candidate"):
                return expected.copy()
            return {"status": "invalid"}
        with self.fake_operations(), patch.object(checker, "score", side_effect=result):
            report = checker.check(author, self.source, self.output, runtime="docker", local_only=True)
        self.assertTrue(report["passed"], report.get("error"))
        self.assertFalse(report["publication_ready"])
        self.assertEqual(report["files"], {})
        self.assertIn("No publication package", author.review(self.source, self.output / "report.json"))
        with self.assertRaises(ValueError):
            delivery.verified_delivery(self.output, self.source, author)


if __name__ == "__main__":
    unittest.main()
