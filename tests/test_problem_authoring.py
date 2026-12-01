import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("problem_authoring", ROOT / "script/problem.py")
author = importlib.util.module_from_spec(spec)
spec.loader.exec_module(author)


class AuthoringTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / "problem"
        shutil.copytree(ROOT / "examples/addition-chain", self.source)

    def edit_checks(self, update):
        path = self.source / "checks.json"
        value = json.loads(path.read_text())
        update(value)
        path.write_text(json.dumps(value))

    def test_examples_validate_and_hash_tracks_every_source_edit(self):
        for source in (ROOT / "problems/echo.42", ROOT / "examples/addition-chain"):
            author.validate(source)
        before = author.digest(author.validate(self.source)[2])
        (self.source / "tests/valid/chain.json").write_text("[1,2,4,8,12,14,15]")
        self.assertNotEqual(before, author.digest(author.validate(self.source)[2]))

    def test_constraints_distinguish_legacy_metadata_from_explicit_empty_rules(self):
        path = self.source / "content/problem/constraints.json"
        self.assertEqual(author.validate_constraints(self.source), [])
        path.unlink()
        (path.parent / "authoring.json").write_text(
            '{"schema_version":1,"author_guidance":"Legacy guidance"}')
        self.assertIsNone(author.validate_constraints(self.source))
        author.validate(self.source)

    def test_all_problem_constraints_are_explicit_and_ecdsa_rule_is_not_inherited(self):
        for group in ("problems", "beta", "examples"):
            for definition in (ROOT / group).glob("*/definition.json"):
                with self.subTest(problem=definition.parent.name):
                    rules = author.validate_constraints(definition.parent)
                    self.assertIsNotNone(rules)
                    if definition.parent.name == "ecdsa.fail":
                        self.assertEqual(len(rules), 1)
                        self.assertEqual(rules[0]["id"], "general-purpose-research-harness")
                        self.assertEqual(rules[0]["scope"], "harness")
                    elif definition.parent.name in {
                            "echo.42", "consensus-fast-full", "addition-chain", "protected-stages"}:
                        self.assertEqual(rules, [])

    def test_constraint_edits_change_source_identity_and_malformed_rules_fail(self):
        path = self.source / "content/problem/constraints.json"
        rule = {"id": "fixture-rule", "version": 1, "scope": "harness",
                "rule": "Do not bundle a prepared solution."}
        def put(rules):
            path.write_text(json.dumps({"schema_version": 1, "constraints": rules}))
        before = author.digest(author.validate(self.source)[2])
        put([rule])
        self.assertNotEqual(before, author.digest(author.validate(self.source)[2]))
        put([{**rule, "scope": "candidate", "exceptions": ["Task-supplied baseline."]}])
        author.validate(self.source)
        for rules in (None, {}, [rule, rule], [None],
                      [{**rule, "id": "../other"}], [{**rule, "version": True}],
                      [{**rule, "version": 0}], [{**rule, "scope": "unknown"}],
                      [{**rule, "rule": " "}], [{**rule, "exceptions": "all"}],
                      [{**rule, "exceptions": [None]}], [{**rule, "exceptions": []}]*65,
                      [{**rule, "enforcement_command": ["unreviewed-command"]}]):
            with self.subTest(rules=rules):
                put(rules)
                with self.assertRaises(author.CheckError):
                    author.validate(self.source)
        for guide in ([], {"schema_version": 1},
                      {"schema_version": 1, "constraints": [], "command": "anything"},
                      {"schema_version": True, "constraints": []},
                      {"schema_version": 2, "constraints": []}):
            path.write_text(json.dumps(guide))
            with self.assertRaises(author.CheckError):
                author.validate(self.source)

    def test_links_special_files_and_credentials_rejected(self):
        target = self.source / "unexpected"
        for kind in ("file-link", "directory-link", "fifo", "credential"):
            with self.subTest(kind=kind):
                if kind == "file-link":
                    target.symlink_to("/etc/hosts")
                elif kind == "directory-link":
                    target.symlink_to(self.root, target_is_directory=True)
                elif kind == "fifo":
                    os.mkfifo(target)
                else:
                    target = self.source / ".env"
                    target.write_text("DO_NOT_COPY=test")
                with self.assertRaises((ValueError, OSError)):
                    author.validate(self.source)
                target.unlink()

    def test_traversal_and_duplicate_case_names_rejected(self):
        self.edit_checks(lambda c: c["tests"][0].update(candidate="../elsewhere"))
        with self.assertRaisesRegex(ValueError, "relative path"):
            author.validate(self.source)
        self.edit_checks(lambda c: c["tests"][0].update(candidate="tests/valid", name="reference-harness"))
        with self.assertRaisesRegex(ValueError, "unique"):
            author.validate(self.source)

    def test_invalid_outcomes_and_nonfinite_scores_rejected(self):
        for expected in ({"status": "failed"}, {"status": "evaluated", "score": True},
                         {"status": "evaluated", "score": -1},
                         {"status": "evaluated", "score": float("inf")},
                         {"status": "invalid", "score": 0}):
            with self.subTest(expected=expected), self.assertRaises(ValueError):
                author.expectation(expected)
        self.edit_checks(lambda c: c.update(tests=[c["tests"][0], {
            **c["tests"][0], "name": "second-valid"}]))
        with self.assertRaisesRegex(ValueError, "one evaluated and one invalid"):
            author.validate(self.source)

    def test_unsupported_manifest_fails_without_traceback(self):
        (self.source / "reference/harness.json").write_text("[]")
        with self.assertRaisesRegex(ValueError, "openrsi-exec-v1"):
            author.validate(self.source)

    def test_scorer_crash_is_not_an_expected_invalid_answer(self):
        class Engine:
            def run(self, image, argv, mounts, workdir, **kwargs):
                if workdir == "/work":
                    (mounts[1][0] / "submission").write_text("data")
                    return 0, ""
                return 2, "evaluator bug"
        policy = author.validate(self.source)[0]["evaluator"]
        with self.assertRaisesRegex(ValueError, "Trusted evaluator failed"):
            author.score_candidate(Engine(), "image", policy, self.source / "tests/valid", self.root / "stage")

    def test_scorer_never_receives_writable_candidate_or_builder_output(self):
        class Engine:
            def run(inner, image, argv, mounts, workdir, **kwargs):
                if workdir == "/work":
                    self.assertEqual(mounts[0][1:], ("/candidate", False))
                    (mounts[1][0] / "submission").write_text("data")
                    (mounts[1][0] / "extra-secret").write_text("not copied")
                else:
                    self.assertEqual(mounts[0][1:], ("/input", False))
                    self.assertEqual([p.name for p in mounts[0][0].iterdir()], ["submission"])
                    (mounts[1][0] / "result.json").write_text('{"status":"evaluated","score":5}')
                return 0, ""
        policy = author.validate(self.source)[0]["evaluator"]
        result, _ = author.score_candidate(Engine(), "image", policy, self.source / "tests/valid",
                                           self.root / "stage")
        self.assertEqual(result, {"status": "evaluated", "score": 5})

    def test_linked_artifact_never_crosses_to_scorer(self):
        class Engine:
            def run(self, image, argv, mounts, workdir, **kwargs):
                (mounts[1][0] / "submission").symlink_to("/etc/hosts")
                return 0, ""
        policy = author.validate(self.source)[0]["evaluator"]
        with self.assertRaises(OSError):
            author.score_candidate(Engine(), "image", policy, self.source / "tests/valid", self.root / "stage")

    def fake_test(self, score=None):
        images = []

        class Engine:
            def __init__(self, seconds):
                pass
            def build(self, folder, recipe):
                images.append("build")
                return "sha256:" + "1" * 64
            def close(self):
                images.append("cleanup")

        reference = self.source / "tests/valid"
        report = self.root / "report.json"
        with patch.object(author, "LocalDocker", Engine), patch.object(author, "reference_candidate",
                return_value=(reference, "sha256:" + "2" * 64, "")), patch.object(
                    author, "score_candidate", side_effect=score or (
                        lambda engine, image, policy, candidate, stage: (
                            {"status": "evaluated", "score": 5} if candidate.name == "valid"
                            else {"status": "invalid"}, ""))):
            value = author.test_problem(self.source, report)
        self.assertEqual(images[-1], "cleanup")
        return value, report

    def test_passing_review_then_source_edit_invalidates_report(self):
        value, report = self.fake_test()
        self.assertTrue(value["passed"])
        self.assertIn("not an execution attestation", author.review(self.source, report))
        (self.source / "score.py").write_text("changed")
        with self.assertRaisesRegex(ValueError, "current source"):
            author.review(self.source, report)

    def test_nondeterministic_result_fails_and_cleans_up(self):
        count = 0
        def score(*args):
            nonlocal count
            count += 1
            return {"status": "evaluated", "score": count}, ""
        value, _ = self.fake_test(score)
        self.assertFalse(value["passed"])
        self.assertFalse(value["checks"][0]["passed"])

    def test_error_saved_and_source_change_during_test_rejected(self):
        def broken(*args):
            raise author.CheckError("scorer crashed")
        value, report = self.fake_test(broken)
        self.assertFalse(value["passed"])
        self.assertIn("scorer crashed", json.loads(report.read_text())["error"])

        def changed(engine, image, policy, candidate, stage):
            (self.source / "score.py").write_text("edited during check")
            return {"status": "invalid"}, ""
        value, _ = self.fake_test(changed)
        self.assertFalse(value["passed"])
        self.assertIn("Source changed", value["error"])

    def test_subprocess_output_is_bounded_and_timeout_reaps(self):
        status, output = author.run_command([sys.executable, "-c", "print('x'*1000000)"])
        self.assertEqual(status, 0)
        self.assertLessEqual(len(output), 65536)
        with self.assertRaisesRegex(ValueError, "Timed out"):
            author.run_command([sys.executable, "-c", "import time; time.sleep(5)"], timeout=.1)

    def test_timed_out_container_is_force_removed(self):
        calls = []
        def fake_docker(*args, **kwargs):
            calls.append(args)
            return ""
        with patch.object(author, "docker", side_effect=fake_docker), patch.object(
                author, "run_command", side_effect=author.CheckError("Timed out")):
            with self.assertRaisesRegex(ValueError, "Timed out"):
                author.LocalDocker(1).run("image", ["sleep", "5"], [], "/tmp")
        self.assertEqual(calls[-1][:2], ("rm", "-f"))
        self.assertEqual(calls[0][2], calls[-1][2])

    def test_duplicate_json_is_rejected(self):
        (self.source / "checks.json").write_text('{"version":1,"version":2}')
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            author.validate(self.source)


if __name__ == "__main__":
    unittest.main()
