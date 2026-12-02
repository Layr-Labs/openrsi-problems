import importlib
import io
from contextlib import ExitStack
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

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
        stack = ExitStack()
        stack.enter_context(patch.object(checker, "docker_runtime", return_value=self.runtime))
        stack.enter_context(patch.object(checker, "DockerChecks", self.Engine))
        stack.enter_context(patch.object(checker, "downloads",
                                        side_effect=lambda _dep, _cache, stage, _arch=None: stage.mkdir()))
        stack.enter_context(patch.object(author, "reference_candidate", self.reference))
        stack.enter_context(patch.object(delivery, "export_image", side_effect=AssertionError("Local runs must never export")))
        stack.enter_context(patch.object(delivery, "verified_delivery", side_effect=AssertionError("No package prerequisite")))
        return stack

    def prepared_operations(self, stack):
        _, _, files = author.validate(self.source)
        guest = "sha256:" + "a" * 64
        daemon = "sha256:" + "b" * 64
        manifest = {"evaluator": {"image": guest}, "archive": {"sha256": "payload"}}
        prepared = self.root / "delivery"
        prepared.mkdir(exist_ok=True)
        contents = {}
        for name in ("reference.tar.gz", "dependencies.tar.gz"):
            (prepared / name).write_bytes(name.encode())
            contents[name] = delivery.file_hash(prepared / name)
        previous = {"source_sha256": author.digest(files), "tools_sha256": "tools",
                    "payload_sha256": "payload", "environment": checker.environment(self.source, author),
                    "files": contents, "dependencies": True}
        stack.enter_context(patch.object(checker, "docker_runtime", return_value=self.runtime))
        stack.enter_context(patch.object(delivery, "verified_delivery", return_value=(manifest, previous)))
        stack.enter_context(patch.object(delivery, "extract", return_value=manifest))
        stack.enter_context(patch.object(delivery, "exported_image_id", return_value=guest))
        stack.enter_context(patch.object(author, "docker", return_value=f"Loaded image ID: {daemon}\n"))
        return prepared, guest, daemon

    def test_prepared_draft_executes_with_loaded_images(self):
        for custom in (False, True):
            with self.subTest(custom_harness=custom), ExitStack() as stack:
                prepared, guest, daemon = self.prepared_operations(stack)
                engine = Mock()
                engine.load.return_value = daemon
                engine.tag.return_value = "local-dependencies"
                stack.enter_context(patch.object(checker, "DockerChecks", return_value=engine))
                score = stack.enter_context(patch.object(checker, "score", return_value={"status": "evaluated"}))
                def reference(wrapper, *args):
                    self.assertEqual(wrapper.build(), daemon)
                    return self.reference(wrapper, *args)
                stack.enter_context(patch.object(author, "reference_candidate", side_effect=reference))
                def build(wrapper, *_):
                    self.assertEqual(wrapper.dependencies, "local-dependencies")
                    return daemon
                report = draft.run(author, self.source, prepared, self.root / f"prepared-{custom}",
                                   self.source / "reference" if custom else None, harness_builder=build)
                self.assertTrue(report["passed"], report)
                self.assertEqual(score.call_args.args[2], daemon)
                self.assertEqual(report["runtime"]["evaluator_image"], guest)
                self.assertEqual(report["runtime"]["loaded_evaluator_image"], daemon)
                self.assertEqual([call.args[0].name for call in engine.load.call_args_list],
                                 ["evaluator.tar.gz", "dependencies.tar.gz" if custom else "reference.tar.gz"])
                if custom:
                    engine.tag.assert_called_once_with(daemon)
                else:
                    engine.tag.assert_not_called()
                    self.assertEqual(report["runtime"]["reference_image"], guest)
                    self.assertEqual(report["runtime"]["loaded_reference_image"], daemon)

    def test_publication_check_reports_signed_and_loaded_images(self):
        with ExitStack() as stack:
            prepared, guest, daemon = self.prepared_operations(stack)
            engine = stack.enter_context(patch.object(checker, "DockerChecks")).return_value
            engine.load.return_value = daemon
            reference = stack.enter_context(patch.object(author, "reference_candidate", side_effect=self.reference))
            score = stack.enter_context(patch.object(checker, "score", return_value={"status": "invalid"}))
            report = checker.check(author, self.source, self.output, runtime="docker", prepared=prepared)
        self.assertEqual(score.call_args.args[2], daemon)
        self.assertEqual(reference.call_args.args[0].build(), daemon)
        for name in ("evaluator", "reference"):
            self.assertEqual(report["runtime"][f"{name}_image"], guest)
            self.assertEqual(report["runtime"][f"loaded_{name}_image"], daemon)

    def test_repeat_score_drift_has_its_own_failure(self):
        first = {"status": "evaluated", "score": 5}
        second = {"status": "evaluated", "score": 6}
        rejected = {"status": "invalid"}
        scores = [first, second, *([rejected] * 6), first, first]
        with self.fake_operations(), patch.object(checker, "score", side_effect=scores):
            report = checker.check(author, self.source, self.output, runtime="docker", local_only=True)
        self.assertFalse(report["passed"])
        self.assertEqual(report["failure_kind"], "repeatability_mismatch")
        self.assertEqual([c["name"] for c in report["checks"] if not c["passed"]], ["valid"])

    def test_draft_cleanup_conflict_preserves_execution_outcome(self):
        for prepared_mode in (False, True):
            for scorer_error in (None, ValueError("scorer crashed")):
                with self.subTest(prepared=prepared_mode, scorer_error=scorer_error), ExitStack() as stack:
                    cleanup = ValueError("image still in use")
                    if prepared_mode:
                        prepared, _, daemon = self.prepared_operations(stack)
                        engine = stack.enter_context(patch.object(checker, "DockerChecks")).return_value
                        engine.load.return_value = daemon
                        engine.close.side_effect = cleanup
                        stack.enter_context(patch.object(author, "reference_candidate", side_effect=self.reference))
                    else:
                        prepared = None
                        stack.enter_context(self.fake_operations())
                        stack.enter_context(patch.object(self.Engine, "close", side_effect=cleanup))
                    stack.enter_context(patch.object(checker, "score", side_effect=scorer_error,
                                                     return_value={"status": "evaluated", "score": 5}))
                    output = self.root / f"cleanup-{prepared_mode}-{scorer_error is not None}"
                    report = draft.run(author, self.source, prepared, output)
                    self.assertEqual(report["passed"], scorer_error is None)
                    self.assertEqual(report.get("error"), str(scorer_error) if scorer_error else None)
                    self.assertEqual(report.get("failure_kind"), "execution_failure" if scorer_error else None)
                    self.assertEqual(report.get("cleanup_error"), str(cleanup))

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
        # Match this example's actual reference score without assuming it.
        definition, spec, _ = author.validate(self.source)
        expected = spec["reference"]["expected"]
        def result(*args):
            candidate = args[4]
            if candidate.name in ("valid", "candidate"):
                return expected.copy()
            return {"status": "invalid"}
        with self.fake_operations(), patch.object(checker, "score", side_effect=result):
            report = checker.check(author, self.source, self.output, runtime="docker", local_only=True,
                                   target_architecture="arm64")
        self.assertTrue(report["passed"], report.get("error"))
        self.assertFalse(report["publication_ready"])
        self.assertEqual(report["files"], {})
        review = author.review(self.source, self.output / "report.json")
        self.assertIn("No publication package", review)
        self.assertIn("--target-architecture arm64", review)
        with patch.object(author, "ROOT", self.root.resolve()):
            self.assertIn("check source --runtime", author.review(self.source, self.output / "report.json"))
        with self.assertRaises(ValueError):
            delivery.verified_delivery(self.output, self.source, author)
        (self.source / "score.py").write_text("changed after checking")
        with self.assertRaisesRegex(ValueError, "current source"):
            author.review(self.source, self.output / "report.json")

    def test_legacy_test_uses_declared_runtime_and_fresh_reference_runs(self):
        env = checker.environment(self.source, author)
        env["requirements"]["architecture"] = "amd64"
        env["limits"]["harness"]["timeout_seconds"] = 123
        author.write_json(self.source / "environment.json", env)
        self.runtime["architecture"] = "amd64"
        results = [{"status": "evaluated", "score": 5}] * 2 + [{"status": "invalid"}] * 6
        results += [{"status": "evaluated", "score": 5}] * 2
        requested = self.root / "legacy.json"
        with (self.fake_operations(),
              patch.object(checker, "score", side_effect=results),
              patch.object(author, "reference_candidate", side_effect=self.reference) as reference):
            report = author.test_problem(self.source, requested)
        self.assertTrue(report["passed"], report.get("error"))
        self.assertTrue(self.engine.closed)
        self.assertEqual(report["environment"]["requirements"]["architecture"], "amd64")
        self.assertEqual(report["environment"]["limits"]["harness"]["timeout_seconds"], 123)
        self.assertEqual(report["runtime"]["architecture"], "amd64")
        self.assertEqual(reference.call_count, 2)
        self.assertIn("missing-candidate", [case["name"] for case in report["checks"]])
        self.assertEqual(author.json_read(requested), report)
        retained = author.json_read(Path(report["delivery"]) / "report.json")
        self.assertEqual(retained["checks"], report["checks"])
        self.assertIn("amd64", author.review(self.source, requested))

    def test_legacy_test_rejects_unavailable_runtime_before_build(self):
        env = checker.environment(self.source, author)
        env["requirements"]["architecture"] = "amd64"
        author.write_json(self.source / "environment.json", env)
        with self.fake_operations():
            report = author.test_problem(self.source, self.root / "legacy.json")
        self.assertFalse(report["passed"])
        self.assertEqual(report["failure_kind"], "unsupported_runtime")
        self.assertIsNone(self.engine)

    def test_legacy_timeout_has_actionable_migration_error(self):
        with (patch.object(sys, "argv", ["problem.py", "test", str(self.source),
                                        "--report", str(self.root / "old.json"), "--timeout", "60"]),
              patch.object(sys, "stderr", io.StringIO()) as stderr,
              patch.object(checker, "check") as check):
            self.assertEqual(author.main(), 1)
        self.assertIn("environment.json", stderr.getvalue())
        check.assert_not_called()

    def test_check_rejects_source_changes_during_execution(self):
        def changed(*_):
            (self.source / "score.py").write_text("changed during check")
            return {"status": "invalid"}
        with self.fake_operations(), patch.object(checker, "score", side_effect=changed):
            report = checker.check(author, self.source, self.output, runtime="docker", local_only=True)
        self.assertFalse(report["passed"])
        self.assertEqual(report["failure_kind"], "source_changed")
        self.assertTrue(self.engine.closed)


if __name__ == "__main__":
    unittest.main()
