import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("problem_authoring", ROOT / "script/problem.py")
author = importlib.util.module_from_spec(spec)
spec.loader.exec_module(author)
contract_spec = importlib.util.spec_from_file_location("check_contract", ROOT / "script/check_contract.py")
contract = importlib.util.module_from_spec(contract_spec)
contract_spec.loader.exec_module(contract)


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
        for source in (ROOT / "beta/echo.42", ROOT / "examples/addition-chain"):
            author.validate(source)
        before = author.digest(author.validate(self.source)[2])
        (self.source / "tests/valid/chain.json").write_text("[1,2,4,8,12,14,15]")
        self.assertNotEqual(before, author.digest(author.validate(self.source)[2]))

    def test_presentation_is_optional_hashed_and_cannot_override_scoring(self):
        path = self.source / "content/problem/presentation.json"
        self.assertIsNone(author.validate_presentation(self.source))
        before = author.digest(author.validate(self.source)[2])
        value = {"runChart": {"preset": "optimization", "groupBy": "model"},
                 "metricName": "Correctness", "precision": 0}
        path.write_text(json.dumps(value))
        self.assertEqual(author.validate_presentation(self.source), value)
        self.assertNotEqual(before, author.digest(author.validate(self.source)[2]))
        for invalid in (
                [], {}, {**value, "direction": "minimize"},
                {**value, "renderer": "unknown"}, {**value, "renderer": "ecdsa"},
                {"renderer": "ecdsa", "direction": "minimize"},
                {**value, "precision": True}, {**value, "precision": 9},
                {**value, "metricName": " "},
                {**value, "runChart": {"preset": []}}, {**value, "runChart": {"preset": "unknown"}},
                {**value, "runChart": {"preset": "comparison"}},
                {**value, "runChart": {"preset": "optimization", "groupBy": "solver"}},
                {**value, "runChart": {"preset": "optimization", "objective": "other-score"}}):
            with self.subTest(value=invalid):
                path.write_text(json.dumps(invalid))
                with self.assertRaises(author.CheckError):
                    author.validate(self.source)

    def test_problems_share_optimization_without_named_renderers(self):
        ecdsa = author.validate_presentation(ROOT / "problems/ecdsa.fail")
        echo = author.validate_presentation(ROOT / "beta/echo.42")
        self.assertEqual(ecdsa["runChart"]["preset"], "optimization")
        self.assertEqual(echo["runChart"]["preset"], "optimization")
        self.assertNotIn("renderer", ecdsa)
        self.assertNotIn("renderer", echo)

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

    def test_subprocess_output_is_bounded_and_timeout_reaps(self):
        status, output = author.run_command([sys.executable, "-c", "print('x'*1000000)"])
        self.assertEqual(status, 0)
        self.assertLessEqual(len(output), 65536)
        with self.assertRaisesRegex(ValueError, "Timed out"):
            author.run_command([sys.executable, "-c", "import time; time.sleep(5)"], timeout=.1)

    def test_duplicate_json_is_rejected(self):
        (self.source / "checks.json").write_text('{"version":1,"version":2}')
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            author.validate(self.source)

    def test_research_tracks_and_runtime_resources_validate(self):
        tracks = [path.parent for group in ("problems", "beta")
                  for path in (ROOT / group).glob("*/track.json")]
        self.assertIn(ROOT / "problems/ecdsa-sprint", tracks)
        for folder in tracks:
            with self.subTest(track=folder.name):
                parsed = contract.research_track(folder, author)
                self.assertEqual(parsed["kind"], "research-track")
                status, output = author.run_command(
                    [sys.executable, str(ROOT / "script/problem.py"), "validate", str(folder)])
                self.assertEqual(status, 0, output)
                payload = json.loads(output)
                self.assertTrue(payload["valid"])
                self.assertEqual(payload["track_id"], parsed["id"])

        track_dir = self.root / "track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        legacy_track = author.json_read(track_dir / "track.json")
        problem_def = author.json_read(self.source / "definition.json")
        base_track = {
            **legacy_track,
            "id": "addition-chain-sprint",
            "problem": {
                "id": problem_def["id"],
                "release": problem_def["release"],
                "contract_sha256": legacy_track["problem"]["contract_sha256"],
            },
        }
        author.write_json(track_dir / "track.json", {
            **base_track,
            "runtime": {
                "workspace": {"cpus": 8, "memory_mib": 16384, "storage_mib": 20480},
                "evaluation": {"max_parallel_evaluations": 3, "max_parallel_model_requests": 16},
                "vm_tier": "compute-large",
            },
        })
        parsed = contract.research_track(track_dir, author)
        self.assertEqual(parsed["runtime"]["vm_tier"], "compute-large")
        self.assertEqual(parsed["runtime"]["workspace"]["cpus"], 8)
        self.assertEqual(parsed["runtime"]["evaluation"]["max_parallel_evaluations"], 3)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(track_dir)])
        self.assertEqual(status, 0, output)
        self.assertTrue(json.loads(output)["valid"])

        # Tracks declaring runtime overrides must fail closed when their bound problem cannot be resolved.
        author.write_json(track_dir / "track.json", {
            **legacy_track,
            "runtime": {
                "workspace": {"cpus": 8, "memory_mib": 16384, "storage_mib": 20480},
                "evaluation": {"max_parallel_evaluations": 3, "max_parallel_model_requests": 16},
                "vm_tier": "compute-large",
            },
        })
        with self.assertRaisesRegex(ValueError, "could not be resolved.*--problem-dir"):
            contract.research_track(track_dir, author)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(track_dir)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("could not be resolved", output)
        self.assertIn("--problem-dir", output)

        # Track directories must not double as standalone problem packages.
        author.write_json(track_dir / "track.json", base_track)
        author.write_json(track_dir / "definition.json", {"id": "conflict"})
        with self.assertRaisesRegex(ValueError, "definition.json"):
            contract.research_track(track_dir, author)
        status, _ = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(track_dir)])
        self.assertNotEqual(status, 0)
        (track_dir / "definition.json").unlink()

        for bad_runtime in (
            None,
            {},
            {"vm_tier": "arbitrary-ec2-metal"},
            {"workspace": {"cpus": 8, "memory_mib": 4096}, "vm_tier": "standard"},
            {"workspace": {"cpus": 4, "memory_mib": 16384}, "vm_tier": "standard"},
            {"workspace": {"cpus": True}},
            {"evaluation": {"max_parallel_evaluations": 0}},
            {"evaluation": {"max_parallel_model_requests": 65}},
            {"unknown": 1},
        ):
            author.write_json(track_dir / "track.json", {**base_track, "runtime": bad_runtime})
            with self.subTest(bad_runtime=bad_runtime), self.assertRaises(ValueError):
                contract.research_track(track_dir, author)


if __name__ == "__main__":
    unittest.main()
