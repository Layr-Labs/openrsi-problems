import importlib.util
import json
import os
from pathlib import Path
import re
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
        # (ECDSA v1 itself now resolves as a release contract; see the shared-evaluator tests.)
        author.write_json(track_dir / "track.json", {
            **legacy_track,
            "problem": {"id": "unpublished-problem", "release": "v9", "contract_sha256": "c" * 64},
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
            # Null sections are rejected, matching the verifier and client.
            {"workspace": None},
            {"evaluation": None, "vm_tier": "standard"},
        ):
            author.write_json(track_dir / "track.json", {**base_track, "runtime": bad_runtime})
            with self.subTest(bad_runtime=bad_runtime), self.assertRaises(ValueError):
                contract.research_track(track_dir, author)

    def sprint_track(self, **changes):
        track_dir = self.root / "sprint"
        if not track_dir.exists():
            shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        track = {**author.json_read(ROOT / "problems/ecdsa-sprint/track.json"), **changes}
        author.write_json(track_dir / "track.json", track)
        return track_dir

    def test_vm_tier_envelopes_are_pinned(self):
        # verifier-dev keeps the same literal table; each tier's selectable
        # instance types provide at least these values.
        self.assertEqual(contract.VM_TIER_ENVELOPES, {
            "standard": {"max_cpus": 4, "max_memory_mib": 8192},
            "large": {"max_cpus": 8, "max_memory_mib": 32768},
            "compute-large": {"max_cpus": 32, "max_memory_mib": 65536},
            "memory-large": {"max_cpus": 32, "max_memory_mib": 262144},
        })
        self.assertEqual(contract.SYSTEM_OVERHEAD_MIB, 2048)

    def test_track_run_limits_match_verifier_bounds(self):
        limits = author.json_read(ROOT / "problems/ecdsa-sprint/track.json")["run_limits"]
        for good in ({"max_seconds": 21600}, {"max_seconds": 1}, {"max_model_credits": 200},
                     {"max_model_credits": 0.5}, {"max_model_credits": 199.99}):
            with self.subTest(good=good):
                parsed = contract.research_track(self.sprint_track(run_limits={**limits, **good}), author)
                self.assertEqual(parsed["run_limits"], {**limits, **good})
        for bad in ({"max_seconds": 21601}, {"max_seconds": 0}, {"max_seconds": True}, {"max_seconds": 600.0},
                    {"max_model_credits": 200.5}, {"max_model_credits": 0}, {"max_model_credits": -1},
                    {"max_model_credits": True}, {"max_model_credits": "20"}, {"max_model_credits": None}):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "run_limits"):
                contract.research_track(self.sprint_track(run_limits={**limits, **bad}), author)
        track_dir = self.sprint_track()
        for literal in ("NaN", "Infinity", "1e309"):
            # NaN/Infinity are rejected while reading JSON; 1e309 parses to inf.
            text = (track_dir / "track.json").read_text()
            (track_dir / "track.json").write_text(re.sub(r'"max_model_credits": [^,\n}]+',
                                                         f'"max_model_credits": {literal}', text))
            with self.subTest(literal=literal), self.assertRaises(ValueError):
                contract.research_track(track_dir, author)

    def test_track_contract_digest_is_checked_for_release_contracts(self):
        release = author.json_read(ROOT / "problems/ecdsa.fail/content/problem/releases/v1.json")
        expected = contract.digest(release["problems"])
        self.assertEqual(expected, "f225a401aebee96e742a6836bb0fd4b55fccbf3e597847c34b1a6d2df0b1addd")
        self.assertEqual(contract.research_track(self.sprint_track(problem={
            "id": "ecdsa.fail", "release": "v1", "contract_sha256": expected}), author)["problem"]["release"], "v1")
        problem = {"id": "ecdsa.fail", "release": "v1", "contract_sha256": "0" * 64}
        with self.assertRaisesRegex(ValueError, "contract_sha256 0{64}.*has digest " + expected):
            contract.research_track(self.sprint_track(problem=problem), author)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(self.root / "sprint")])
        self.assertNotEqual(status, 0, output)
        self.assertIn(expected, output)

    def test_sprint_matches_the_qualified_execution_package(self):
        package = ROOT / "packages/ecdsa.fail/package-dev-v1"
        problem, = author.json_read(package / "problem-set.json")
        track = contract.research_track(ROOT / "problems/ecdsa-sprint", author)
        self.assertEqual(track["problem"], {"id": "ecdsa.fail", "release": package.name,
                                            "contract_sha256": contract.digest([problem])})
        self.assertEqual(problem["adapter"], "openrsi-problem-v1")
        self.assertEqual(problem["release"], package.name)
        self.assertEqual(problem["id"], track["problem"]["id"])
        self.assertEqual(track["run_limits"], {"max_seconds": 1200, "max_model_credits": 20})
        changed = {**track["problem"], "contract_sha256": "0" * 64}
        with self.assertRaisesRegex(ValueError, "pinned package contract"):
            contract.research_track(self.sprint_track(problem=changed), author)

    def test_legacy_ecdsa_track_runtime_uses_the_shared_evaluator_budget(self):
        # One dev-scorer container (8192 MiB / 4 cpus) serves every slot with a
        # 2048 MiB budget each; the workspace inherits the 4 cpu / 4096 MiB agent.
        legacy = {"id": "ecdsa.fail", "release": "v1", "contract_sha256":
                  contract.digest(author.json_read(ROOT / "problems/ecdsa.fail/content/problem/releases/v1.json")["problems"])}
        sprint = {"evaluation": {"max_parallel_evaluations": 1}}
        parsed = contract.research_track(self.sprint_track(problem=legacy, runtime=sprint), author)
        self.assertEqual(parsed["runtime"], sprint)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(self.root / "sprint")])
        self.assertEqual(status, 0, output)

        entry = author.json_read(ROOT / "problems/ecdsa.fail/content/problem/releases/v1.json")["problems"][0]
        workspace, evaluator = contract.contract_workspace(entry), contract.shared_evaluator(entry)
        self.assertEqual(workspace, {"cpus": 4, "memory_mib": 4096, "storage_mib": 10240})
        self.assertEqual(contract.check_runtime_envelope(sprint, workspace, evaluator)["memory_mib"], 8192)
        self.assertEqual(contract.check_runtime_envelope(
            {"evaluation": {"max_parallel_evaluations": 2}, "vm_tier": "large"}, workspace, evaluator),
            {"vm_tier": "large", "workspace": workspace, "max_parallel_evaluations": 2,
             "memory_mib": 10240, "cpus": 8})

        for runtime, message in (
            ({"evaluation": {"max_parallel_evaluations": 2}}, "'standard'.*10240 MiB total"),
            # Omitted workspace cpus stay 4, so two slots need 4 + 4 cpus.
            ({"evaluation": {"max_parallel_evaluations": 2}, "vm_tier": "large", "workspace": {"cpus": 5}},
             "'large'.*9 cpus required"),
            ({"workspace": {"memory_mib": 6144}}, "'standard'.*10240 MiB total"),
            # 4 x 2048 + 512 MiB sidecar overhead exceeds the 8192 MiB container.
            ({"evaluation": {"max_parallel_evaluations": 4}, "vm_tier": "memory-large"}, "8704 MiB required"),
        ):
            with self.subTest(runtime=runtime), self.assertRaisesRegex(ValueError, message):
                contract.research_track(self.sprint_track(problem=legacy, runtime=runtime), author)
        for runtime in ({"evaluation": {"max_parallel_evaluations": 2}, "vm_tier": "large"},
                        {"evaluation": {"max_parallel_evaluations": 3}, "vm_tier": "large"},
                        {"evaluation": {"max_parallel_model_requests": 16}}):
            with self.subTest(runtime=runtime):
                self.assertEqual(contract.research_track(self.sprint_track(problem=legacy, runtime=runtime), author)["runtime"],
                                 runtime)

    def test_unknown_shared_evaluator_fails_closed(self):
        entry = author.json_read(ROOT / "problems/ecdsa.fail/content/problem/releases/v1.json")["problems"][0]
        other = {**entry, "id": "other.problem", "dungeness": {**entry["dungeness"], "verifier": "other/verifier"}}
        with self.assertRaisesRegex(ValueError, "other/verifier.*per-slot memory budget is unknown"):
            contract.shared_evaluator(other)
        # A repository-local release contract with an unknown sidecar validates
        # without a runtime, and fails closed once a runtime is declared.
        releases = self.root / "problems/other.problem/content/problem/releases"
        releases.mkdir(parents=True)
        author.write_json(releases / "v1.json", {"schema_version": 1, "problems": [other]})
        track_dir = self.root / "problems/other-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        track = {**author.json_read(track_dir / "track.json"), "id": "other-track",
                 "problem": {"id": "other.problem", "release": "v1", "contract_sha256": contract.digest([other])}}
        author.write_json(track_dir / "track.json", track)
        self.assertIsNone(contract.research_track(track_dir, author)["runtime"])
        author.write_json(track_dir / "track.json", {**track, "runtime": {"vm_tier": "large"}})
        with self.assertRaisesRegex(ValueError, "per-slot memory budget is unknown"):
            contract.research_track(track_dir, author)

    def test_shared_evaluator_budget_matches_the_sidecar_source(self):
        import ast
        source = (ROOT / "problems/ecdsa.fail/content/problem/verifiers/benchmark-sh/serve.py").read_text()

        def constant(node):
            if isinstance(node, ast.Constant) and type(node.value) is int:
                return node.value
            operators = {ast.Mult: lambda a, b: a * b, ast.Pow: lambda a, b: a ** b}
            if isinstance(node, ast.BinOp) and type(node.op) in operators:
                return operators[type(node.op)](constant(node.left), constant(node.right))
            raise AssertionError(ast.dump(node))

        values = {}
        for node in ast.walk(ast.parse(source)):
            if isinstance(node, ast.Assign) and [getattr(t, "id", None) for t in node.targets] == ["SLOT_MEMORY_BYTES"]:
                # int(os.environ.get("SLOT_MEMORY_BYTES", str(<default>)))
                values["slot"] = constant(node.value.args[0].args[1].args[0])
            if isinstance(node, ast.Assign) and [getattr(t, "id", None) for t in node.targets] == ["required"]:
                # MAX_PARALLEL_EVALUATIONS * SLOT_MEMORY_BYTES + <overhead>
                values["overhead"] = constant(node.value.right)
        self.assertEqual(values, {
            "slot": contract.SHARED_EVALUATOR_SLOT_MEMORY_MIB["ecdsa-fail/benchmark-sh"] * contract.MIB,
            "overhead": contract.SHARED_EVALUATOR_OVERHEAD_MIB * contract.MIB,
        })
        entry = author.json_read(ROOT / "problems/ecdsa.fail/content/problem/releases/v1.json")["problems"][0]
        self.assertEqual(entry["dungeness"]["verifier"], "ecdsa-fail/benchmark-sh")

    def test_package_runtime_keeps_undeclared_fields_inherited(self):
        path = self.source / "environment.json"
        original = author.json_read(path)
        self.assertIsNone(contract.environment(self.source, author)["runtime"])
        for declared in ({"vm_tier": "standard"}, {"evaluation": {"max_parallel_evaluations": 2}},
                         {"workspace": {"memory_mib": 5000}}):
            author.write_json(path, {**original, "runtime": declared})
            with self.subTest(declared=declared):
                runtime = contract.environment(self.source, author)["runtime"]
                # No 4 CPU / 4096 MiB / 4-request defaults are filled in.
                self.assertEqual(runtime, declared)
                self.assertNotIn("4096", json.dumps(runtime))
        # Four slots: the inherited 1-cpu harness plus 4 x 1-cpu slots needs 5 cpus.
        author.write_json(path, {**original, "runtime": {"evaluation": {"max_parallel_evaluations": 4}}})
        with self.assertRaisesRegex(ValueError, "'standard'.*5 cpus required"):
            contract.environment(self.source, author)
        author.write_json(path, original)
        limits = contract.environment(self.source, author)["limits"]
        self.assertEqual(contract.hosted_workspace(limits), {"cpus": 1, "memory_mib": 512, "storage_mib": 10240})

        # A track over the package also emits only declared fields.
        track_dir = self.root / "package-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        definition = author.json_read(self.source / "definition.json")
        track = {**author.json_read(track_dir / "track.json"), "id": "package-track",
                 "problem": {"id": definition["id"], "release": definition["release"], "contract_sha256": "a" * 64},
                 "runtime": {"vm_tier": "large"}}
        author.write_json(track_dir / "track.json", track)
        self.assertEqual(contract.research_track(track_dir, author)["runtime"], {"vm_tier": "large"})
        author.write_json(path, {**original, "runtime": {"workspace": {"cpus": 2}}})
        self.assertEqual(contract.research_track(track_dir, author)["runtime"],
                         {"workspace": {"cpus": 2}, "vm_tier": "large"})


if __name__ == "__main__":
    unittest.main()
