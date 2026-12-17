"""Offline tests for Commit Golf evaluator stages, CGP1 envelope, and incremental fast cache."""
from contextlib import redirect_stderr
import fcntl
import importlib
import io
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import call, patch

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(os.environ.get("OPENRSI_COMMIT_GOLF_DIR", ROOT / "beta/commit.golf")).resolve()
FIXTURES = SOURCE / "tests"
SAMPLE = FIXTURES / "broken-certificate"
STEP_09_CLAIM = {"commitCycles": 671613460, "openingCycles": 42744, "proofBytes": 71680}
EXPORT = b'{"stub": "lean export"}\n'
MAX_SCORE = 2**53 - 1

sys.path.insert(0, str(ROOT / "script"))
import problem


class EvaluatorTests(unittest.TestCase):
    def setUp(self):
        self.compiled = []
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(sys, "path", [str(SOURCE), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        self.enterContext(patch.dict(sys.modules))
        for module in ("artifact", "build", "check_fast", "check_submission", "contract", "envelope", "score", "scoring"):
            sys.modules.pop(module, None)
        self.build = importlib.import_module("build")
        self.score = importlib.import_module("score")
        self.check_fast = importlib.import_module("check_fast")
        self.envelope = importlib.import_module("envelope")
        self.contract = self.score.contract
        env = {key: value for key, value in os.environ.items() if not key.startswith("COMMIT_GOLF_")}
        self.enterContext(patch.dict(os.environ, env, clear=True))

    def write_artifact(self, fixture=SAMPLE, *, claim=None, programs=None, export=EXPORT):
        artifact = self.root / "submission"
        with artifact.open("wb") as stream:
            self.envelope.write_prefix(stream,
                                       (fixture / "claim.json").read_bytes() if claim is None else claim,
                                       (fixture / "programs.json").read_bytes() if programs is None else programs)
            stream.write(export)
        return artifact

    def make_candidate(self, name: str, modules: dict[str, str], solution: str) -> Path:
        cand = self.root / name
        (cand / "CommitGolfCandidate").mkdir(parents=True)
        shutil.copyfile(SAMPLE / "claim.json", cand / "claim.json")
        shutil.copyfile(SAMPLE / "programs.json", cand / "programs.json")
        for mod, text in modules.items():
            (cand / "CommitGolfCandidate" / f"{mod}.lean").write_text(text)
        (cand / "Solution.lean").write_text(solution)
        return cand

    def test_envelope_round_trip_and_exact_fd_offset(self):
        source = self.write_artifact(claim=b"{}", programs=b"[]")
        with source.open("rb") as stream:
            fd = stream.fileno()
            self.assertEqual(self.envelope.read_envelope(fd, source.stat().st_size), (b"{}", b"[]"))
            self.assertEqual(os.lseek(fd, 0, os.SEEK_CUR), self.envelope.HEADER.size + 4)
            self.assertEqual(os.read(fd, len(EXPORT)), EXPORT)

    def test_invalid_envelopes(self):
        header = self.envelope.HEADER
        valid = header.pack(b"CGP1", 2, 2)
        cases = [
            (b"CGP", None, "envelope_malformed"),
            (header.pack(b"BAD!", 2, 2) + b"{}[]\n", None, "envelope_malformed"),
            (header.pack(b"CGP1", 513, 2), None, "claim_invalid"),
            (header.pack(b"CGP1", 2, 8 * 1024**2 + 1), None, "programs_invalid"),
            (valid + b"{}[", None, "envelope_malformed"),
            (valid + b"{}[]", None, "export_empty"),
            (valid + b"{}[]\n", len(valid) + 4, "artifact_too_large"),
        ]
        source = self.root / "submission"
        for raw, limit, reason in cases:
            with self.subTest(reason=reason, size=len(raw)):
                source.write_bytes(raw)
                with source.open("rb") as stream, self.assertRaises(self.envelope.InvalidSubmission) as error:
                    self.envelope.read_envelope(stream.fileno(), len(raw) if limit is None else limit)
                self.assertEqual(error.exception.reason.value, reason)

    def prepare_template(self, *, build=False):
        template = self.root / "template"
        lib = template / ".lake/build/lib/lean"
        (lib / "CommitGolf").mkdir(parents=True)
        (lib / "CommitGolf.olean").touch()
        for module in ("Programs", "Binding", "ArtifactEncoding", "Artifact", "Challenge"):
            (lib / "CommitGolf" / f"{module}.olean").touch()
        (template / "verifier").mkdir()
        shutil.copyfile(SOURCE / "verifier/Challenge.lean.in", template / "verifier/Challenge.lean.in")
        shutil.copyfile(SOURCE / "lean_wrapper/lean-toolchain", template / "lean-toolchain")
        (template / "lean-path.json").write_text(json.dumps([str(lib)]))
        self.enterContext(patch.object(self.contract, "TEMPLATE", template))
        if build:
            for name in self.build.PROJECT_FILES:
                if not (template / name).is_file():
                    (template / name).write_text("-- stub\n")
            (template / "CommitGolf").mkdir(exist_ok=True)
            (template / "CommitGolf/Statements.lean").write_text("-- stub\n")
            sources = self.root / "sources"
            sources.mkdir()
            self.enterContext(patch.object(self.build, "SOURCES", sources))
            self.enterContext(patch.object(self.build, "WORK", self.root))
            self.enterContext(patch.object(self.build, "CANDIDATE", SAMPLE))
        return lib

    def fake_tool(self, args, *, stdout=None, **kwargs):
        if args[0] == "lean4export":
            stdout.write(EXPORT)
            self.compiled.append("lean4export")
            return subprocess.CompletedProcess(args, 0)
        if args[0] == "lean":
            name = Path(args[-1]).stem
            output = Path(args[args.index("-o") + 1])
        elif args[0].endswith("commit-golf-fastcheck"):
            name, output = "FastCheck", Path(args[2])
        else:
            self.fail(f"unexpected subprocess: {args}")
        output.write_bytes(b"olean")
        self.compiled.append(name)
        result = "fastcheck-ok propext,Quot.sound\n" if name == "FastCheck" else ""
        return subprocess.CompletedProcess(args, 0, stdout=result, stderr="")

    def test_check_fast_incremental_dag_and_quick_vs_full(self):
        self.prepare_template()
        cand = self.make_candidate(
            "cand",
            {"Base": "import CommitGolf\ndef x := 1\n", "Leaf": "import CommitGolfCandidate.Base\ndef y := x + 1\n"},
            "import CommitGolfCandidate.Leaf\nimport CommitGolf.Artifact\n",
        )
        cache = self.root / "fast-cache"

        def fake_score(submission_path, out_dir):
            self.assertTrue(submission_path.is_file())
            (out_dir / "result.json").write_text(json.dumps({
                "status": "evaluated", "score": 405449900236800,
                "metrics": {"proofBytes": 16, "commitCycles": 100, "openingCycles": 100, "proverCycles": 200},
            }))
            return 0

        with patch.object(shutil, "which", return_value=None), patch.object(self.check_fast, "_exec_tool", side_effect=self.fake_tool):
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["status"]), (3, "error"))
            self.assertIn("commit-golf-fastcheck", rep["error"])
            self.assertEqual(self.compiled, [])

        orig_sol = (cand / "Solution.lean").read_text()
        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", side_effect=self.fake_tool),
              patch.object(self.check_fast.contract, "targets", return_value=["CommitGolf.Challenge.certificate"]),
              patch.object(self.check_fast.score_mod, "score", side_effect=fake_score)):
            (cand / "Solution.lean").write_text("set_option debug.skipKernelTC true\n" + orig_sol)
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["reason"], self.compiled), (1, "kernel_rejected", []))
            (cand / "Solution.lean").write_text(orig_sol)

            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["status"], rep["mode"], rep["score"]),
                             (0, "fast_checked", "quick", 405449900236800))
            self.assertEqual(self.compiled, ["Artifact", "Base", "Leaf", "FastCheck"])

            self.compiled.clear()
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, self.compiled, rep["timings"]["solution_cache_hit"]), (0, [], 1.0))
            self.assertEqual(rep["axioms"], ["propext", "Quot.sound"])

            self.compiled.clear()
            (cand / "Solution.lean").write_text((cand / "Solution.lean").read_text() + "-- harmless comment\n")
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, self.compiled, rep["timings"]["modules_dirty"]), (0, ["FastCheck"], 0.0))

            self.compiled.clear()
            (cand / "CommitGolfCandidate/Leaf.lean").write_text("import CommitGolfCandidate.Base\ndef y := x + 2\n")
            code, _ = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, self.compiled), (0, ["Leaf", "FastCheck"]))

            self.compiled.clear()
            programs = json.loads((cand / "programs.json").read_text())
            programs["steps"]["commit"] += 1
            (cand / "programs.json").write_text(json.dumps(programs))
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["timings"]["artifact_rebuilt"], self.compiled), (0, 1.0, ["Artifact", "FastCheck"]))

            self.compiled.clear()
            code, rep = self.check_fast.run_check(cand, cache, mode="full", jobs=2)
            self.assertEqual((code, rep["status"], rep["mode"], rep["timings"]["solution_rebuilt"], self.compiled),
                             (0, "evaluated", "full", 0.0, ["lean4export"]))

            (cand / "Solution.lean").write_text((cand / "Solution.lean").read_text() + "set_option debug.skipKernelTC true\n")
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["reason"]), (1, "kernel_rejected"))

    def test_check_fast_parallel_failure_invalidates_cache(self):
        self.prepare_template()
        orig_a, orig_b = "import CommitGolf\ndef a := 1\n", "import CommitGolf\ndef b := 1\n"
        cand = self.make_candidate(
            "cand-par", {"A": orig_a, "B": orig_b},
            "import CommitGolfCandidate.A\nimport CommitGolfCandidate.B\nimport CommitGolf.Artifact\n",
        )
        cache = self.root / "fast-cache-par"
        fail_a = False
        saw_invalidated_on_disk = []

        def fail_one_module(args, **kwargs):
            if fail_a and args[0] == "lean":
                stem = Path(args[-1]).stem
                on_disk = json.loads((cache / "cache-index.json").read_text())["modules"]
                saw_invalidated_on_disk.append((stem, set(on_disk)))
                if stem == "A":
                    return subprocess.CompletedProcess(args, 1, stdout="", stderr="broken A")
            return self.fake_tool(args, **kwargs)

        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", side_effect=fail_one_module)):
            self.assertEqual(self.check_fast.run_check(cand, cache, mode="quick", jobs=2)[0], 0)

            fail_a = True
            self.compiled.clear()
            (cand / "CommitGolfCandidate/A.lean").write_text("import CommitGolf\ndef a := 2\n")
            (cand / "CommitGolfCandidate/B.lean").write_text("import CommitGolf\ndef b := 2\n")
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
            self.assertEqual((code, rep["reason"]), (1, "candidate_build_failed"))
            self.assertTrue(saw_invalidated_on_disk)
            for stem, keys in saw_invalidated_on_disk:
                self.assertNotIn("CommitGolfCandidate.A", keys, f"stale A key during {stem}")
                self.assertNotIn("CommitGolfCandidate.B", keys, f"stale B key during {stem}")

            fail_a = False
            self.compiled.clear()
            (cand / "CommitGolfCandidate/A.lean").write_text(orig_a)
            (cand / "CommitGolfCandidate/B.lean").write_text(orig_b)
            self.assertEqual(self.check_fast.run_check(cand, cache, mode="quick", jobs=2)[0], 0)
            self.assertIn("A", self.compiled)
            self.assertIn("B", self.compiled)

    def test_check_fast_invalid_edits_return_json_and_lock_cache(self):
        self.prepare_template()
        cand = self.make_candidate(
            "cand-err", {"A": "import CommitGolfCandidate.B\n", "B": "import CommitGolfCandidate.A\n"},
            "import CommitGolfCandidate.A\n",
        )
        cache = self.root / "fast-cache-err"
        lock_checked = []

        def artifact_ok(args, **kwargs):
            with (cache / ".lock").open("a+", encoding="utf-8") as probe:
                with self.assertRaises(BlockingIOError):
                    fcntl.flock(probe.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            lock_checked.append(True)
            return self.fake_tool(args, **kwargs)

        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", side_effect=artifact_ok)):
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=2)
        self.assertEqual((code, rep["status"], rep["reason"], lock_checked),
                         (1, "invalid", "candidate_build_failed", [True]))
        self.assertIn("cyclic imports", rep["error"])
        with (cache / ".lock").open("a+", encoding="utf-8") as probe:
            fcntl.flock(probe.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(probe.fileno(), fcntl.LOCK_UN)

        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", return_value=subprocess.CompletedProcess(["lean"], 1, stdout="", stderr="art err"))):
            code, rep = self.check_fast.run_check(cand, self.root / "fast-cache-art-fail", mode="quick", jobs=1)
        self.assertEqual((code, rep["reason"]), (1, "candidate_build_failed"))
        self.assertIn("art err", rep["error"])

        (cand / "CommitGolfCandidate/A.lean").write_text("import CommitGolf\ndef a := 1\n")
        (cand / "CommitGolfCandidate/B.lean").unlink()
        (cand / "Solution.lean").write_text("import CommitGolf\n")

        def export_fail(args, **kwargs):
            if args[0] == "lean4export":
                return subprocess.CompletedProcess(args, 1, stderr="missing target declaration")
            return self.fake_tool(args, **kwargs)

        with (patch.object(self.check_fast, "_exec_tool", side_effect=export_fail),
              patch.object(self.check_fast.contract, "targets", return_value=["CommitGolf.Challenge.certificate"])):
            code, rep = self.check_fast.run_check(cand, cache, mode="full", jobs=1)
        self.assertEqual((code, rep["status"], rep["reason"]), (1, "invalid", "candidate_build_failed"))
        self.assertIn("lean4export failed", rep["error"])

    def test_check_fast_timeouts_return_json_and_retry_recompiles(self):
        self.prepare_template()
        cand = self.make_candidate(
            "cand-timeout", {"Mod": "import CommitGolf\ndef m := 1\n"},
            "import CommitGolfCandidate.Mod\nimport CommitGolf.Artifact\n",
        )
        cache = self.root / "fast-cache-timeout"
        timeout_stage = "module"

        def time_out(args, **kwargs):
            if timeout_stage == "module" and args[0] == "lean" and Path(args[-1]).stem == "Mod":
                Path(args[args.index("-o") + 1]).write_bytes(b"partial-olean")
            elif timeout_stage == "quick" and args[0].endswith("commit-golf-fastcheck"):
                Path(args[2]).write_bytes(b"partial-sol")
            elif timeout_stage == "export" and args[0] == "lean4export":
                raise subprocess.TimeoutExpired(args, kwargs["timeout"])
            else:
                return self.fake_tool(args, **kwargs)
            raise subprocess.TimeoutExpired(args, kwargs["timeout"])

        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", side_effect=time_out),
              patch.object(self.check_fast.contract, "targets", return_value=["CommitGolf.Challenge.certificate"])):
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=1)
            self.assertEqual((code, rep["reason"]), (1, "candidate_build_failed"))
            self.assertIn("timed out", rep["error"])
            self.assertFalse((cache / "lib/CommitGolfCandidate/Mod.olean").exists())
            self.assertFalse((cache / "lib/CommitGolfCandidate/Mod.olean.tmp").exists())

            timeout_stage = "quick"
            self.compiled.clear()
            code, _ = self.check_fast.run_check(cand, cache, mode="quick", jobs=1)
            self.assertEqual(code, 1)
            self.assertIn("Mod", self.compiled)
            self.assertFalse((cache / "lib/Solution.olean").exists())
            self.assertFalse((cache / "lib/Solution.olean.tmp").exists())

            timeout_stage = "none"
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=1)
            self.assertEqual((code, rep["status"]), (0, "fast_checked"))

            timeout_stage = "export"
            code, rep = self.check_fast.run_check(cand, cache, mode="full", jobs=1)
            self.assertEqual(code, 1)
            self.assertIn("timed out", rep["error"])

    def test_build_probe_failure_is_infrastructure(self):
        self.prepare_template(build=True)
        with (patch.object(shutil, "which", return_value=None), redirect_stderr(io.StringIO()) as log):
            self.assertEqual(self.build.main(), 125)
        self.assertIn("missing prepared executable: lean", log.getvalue())
        self.assertFalse(list(self.root.glob("project-*")))

    def test_build_source_policy_failure_is_invalid(self):
        self.prepare_template(build=True)
        empty = self.root / "candidate"
        empty.mkdir()
        with (patch.object(self.build, "CANDIDATE", empty), patch.object(self.build, "probe", return_value=["target"]),
              redirect_stderr(io.StringIO()) as log):
            self.assertEqual(self.build.main(), 1)
        self.assertIn("candidate source policy rejected", log.getvalue())
        self.assertFalse(list(self.root.glob("project-*")))

    def test_build_child_codes_are_invalid_and_project_is_cleaned(self):
        self.prepare_template(build=True)
        for code in (125, 126, 127):
            for command in ("build", "env"):
                with self.subTest(code=code, command=command):
                    def child(args, **kwargs):
                        self.assertEqual(kwargs["cwd"].parent, self.root)
                        self.assertTrue((kwargs["cwd"] / "CommitGolf/Challenge.lean").is_file())
                        if args[1] == command:
                            raise subprocess.CalledProcessError(code, args)
                        return subprocess.CompletedProcess(args, 0)

                    with (patch.object(self.build, "probe", return_value=["target"]),
                          patch.object(subprocess, "run", side_effect=child), redirect_stderr(io.StringIO()) as log):
                        self.assertEqual(self.build.main(), 1)
                    self.assertIn(f"exit status {code}", log.getvalue())
                    self.assertFalse(list(self.root.glob("project-*")))
                    (self.root / "submission").unlink(missing_ok=True)

    def test_build_copies_sealed_candidate_and_cleans_read_only_output(self):
        self.prepare_template(build=True)
        sealed = self.root / "sealed"
        shutil.copytree(SAMPLE, sealed)
        (sealed / "CommitGolfCandidate").mkdir()
        (sealed / "CommitGolfCandidate/Helper.lean").write_text("def helper := 1\n")
        for path in [sealed, *sealed.rglob("*")]:
            path.chmod(0o555 if path.is_dir() else 0o444)
        self.addCleanup(lambda: (sealed / "CommitGolfCandidate").chmod(0o755))
        self.addCleanup(lambda: sealed.chmod(0o755))

        def child(args, *, cwd, **kwargs):
            if args[1] == "build":
                self.assertFalse((cwd / ".lake/packages").is_symlink())
                self.assertEqual(stat.S_IMODE((cwd / "Solution.lean").stat().st_mode), 0o644)
                folder = cwd / "CommitGolfCandidate"
                self.assertEqual((folder / "Helper.lean").read_text(), "def helper := 1\n")
                for path in [folder, *folder.rglob("*")]:
                    self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o755 if path.is_dir() else 0o644)
                cache = cwd / ".lake/build/restricted"
                cache.mkdir()
                (cache / "trace").touch()
                cache.chmod(0o555)
            else:
                os.write(kwargs["stdout"].fileno(), EXPORT)
            return subprocess.CompletedProcess(args, 0)

        with (patch.object(self.build, "CANDIDATE", sealed),
              patch.object(subprocess, "run", side_effect=child)):
            self.build.build(["target"])
        self.assertFalse(list(self.root.glob("project-*")))
        self.assertEqual(stat.S_IMODE((sealed / "CommitGolfCandidate").stat().st_mode), 0o555)

    def score_artifact(self, artifact, *, code=0, marker=b"challenge-ok\n", timeout=False, lib=None):
        output = self.root / "output"
        output.mkdir(exist_ok=True)

        def child(args, **kwargs):
            if args == ["commit-golf-verify", "targets"]:
                return subprocess.CompletedProcess(args, 0, stdout="CommitGolf.Challenge.certificate\n")
            if args[0] in ("lean", "lean4export"):
                settings = self.contract.settings()
                self.assertGreater(kwargs["timeout"], 0)
                self.assertLessEqual(kwargs["timeout"], settings["limits"]["scorer"]["timeout_seconds"] / 2)
                self.assertEqual(kwargs["env"]["LEAN_NUM_THREADS"], "1")
                with (patch.object(resource, "getrlimit", return_value=(resource.RLIM_INFINITY, resource.RLIM_INFINITY)),
                      patch.object(resource, "setrlimit") as setrlimit):
                    kwargs["preexec_fn"]()
                max_bytes = settings["artifact"]["max_bytes"]
                setrlimit.assert_called_once_with(resource.RLIMIT_FSIZE, (max_bytes, max_bytes))
                with (patch.object(resource, "getrlimit", return_value=(1024, 2048)),
                      patch.object(resource, "setrlimit") as capped):
                    kwargs["preexec_fn"]()
                capped.assert_called_once_with(resource.RLIMIT_FSIZE, (1024, 2048))
            if args[0] == "lean":
                target = Path(args[args.index("-o") + 1])
                self.assertFalse(target.exists())
                return self.fake_tool(args, **kwargs)
            elif args[0] == "lean4export":
                kwargs["stdout"].write(b"trusted challenge export\n")
            else:
                self.assertEqual(args[:2], ["commit-golf-verify", "verify"])
                self.assertEqual(Path(args[2]).read_bytes(), b"trusted challenge export\n")
                self.assertEqual(os.read(kwargs["stdin"], len(EXPORT) + 1), EXPORT)
                self.assertEqual(kwargs["env"]["LEAN_NUM_THREADS"], "1")
                self.assertEqual(kwargs["stderr"], subprocess.DEVNULL)
                with (patch.object(resource, "setrlimit") as setrlimit,
                      patch.object(resource, "getrlimit", return_value=(8 * 1024**2, resource.RLIM_INFINITY)) as getrlimit):
                    kwargs["preexec_fn"]()
                getrlimit.assert_called_once_with(resource.RLIMIT_STACK)
                expected_memory = 7168 * 1024**2
                expected_seconds = 900
                self.assertEqual(setrlimit.call_args_list, [
                    call(resource.RLIMIT_DATA, (expected_memory, expected_memory)),
                    call(resource.RLIMIT_CPU, (expected_seconds, expected_seconds)),
                    call(resource.RLIMIT_STACK, (64 * 1024**2, resource.RLIM_INFINITY)),
                ])
                if lib is not None:
                    merged = output / ".scratch/lib"
                    roots = kwargs["env"]["LEAN_PATH"].split(os.pathsep)
                    self.assertEqual(roots, [str(merged), str(lib)])
                    for name in ("CommitGolf.olean", "CommitGolf/Binding.olean", "CommitGolf/Programs.olean",
                                 "CommitGolf/ArtifactEncoding.olean"):
                        self.assertTrue((merged / name).is_symlink())
                        self.assertEqual((merged / name).resolve(), lib / name)
                    for name in ("Artifact", "Challenge"):
                        module = merged / "CommitGolf" / f"{name}.olean"
                        self.assertTrue(module.is_file())
                        self.assertFalse(module.is_symlink())
                if timeout:
                    raise subprocess.TimeoutExpired(args, kwargs["timeout"], output=marker)
                return subprocess.CompletedProcess(args, code, stdout=marker)
            return subprocess.CompletedProcess(args, 0)

        with patch.object(subprocess, "run", side_effect=child), redirect_stderr(io.StringIO()) as log:
            exit_code = self.score.score(artifact, output)
        if exit_code == 3:
            self.assertIn("verifier could not load the trusted challenge", log.getvalue())
        elif timeout or (code != 0 and code not in (10, 11, 12, 13)):
            self.assertEqual(log.getvalue(), f"verifier hit resource limit (exit={None if timeout else code})\n")
        else:
            self.assertEqual(log.getvalue(), "")
        result = output / "result.json"
        self.assertEqual(list(output.iterdir()), [result] if exit_code == 0 else [], log.getvalue())
        return exit_code, result.read_bytes() if result.exists() else None

    def test_exact_scores_and_repeatability(self):
        lib = self.prepare_template()
        if (FIXTURES / "step-09-tagged-128b-salt/claim.json").is_file():
            self.assertEqual(problem.json_read(FIXTURES / "step-09-tagged-128b-salt/claim.json"), STEP_09_CLAIM)
        cases = (
            ("baseline", problem.json_read(SAMPLE / "claim.json"), 405449900236800),
            ("step-09-tagged-128b-salt", STEP_09_CLAIM, 48144316702720),
        )
        for label, claim, value in cases:
            with self.subTest(fixture=label):
                source = self.write_artifact(claim=json.dumps(claim).encode())
                exit_code, raw = self.score_artifact(source, lib=lib)
                self.assertEqual(exit_code, 0)
                metrics = {**claim, "proverCycles": claim["commitCycles"] + claim["openingCycles"]}
                self.assertEqual(json.loads(raw), {"status": "evaluated", "score": value, "metrics": metrics})
                self.assertIs(type(json.loads(raw)["score"]), int)
                self.assertEqual(self.score_artifact(source, lib=lib), (0, raw))

    def test_score_ceiling(self):
        self.prepare_template()
        fields = {"proofBytes": 1, "commitCycles": MAX_SCORE, "openingCycles": 0}
        self.assertEqual(self.score.parse_claim(json.dumps(fields).encode()), (fields, MAX_SCORE))
        fields.update(proofBytes=2, commitCycles=MAX_SCORE // 2 + 1)
        source = self.write_artifact(claim=json.dumps(fields).encode())
        exit_code, raw = self.score_artifact(source)
        self.assertEqual(exit_code, 0)
        self.assertEqual(json.loads(raw), {"status": "invalid", "reason": "score_exceeds_max_safe_integer"},
                         "score ceiling accepted an out-of-range product")

    def test_bad_programs_claim_and_artifact_limit(self):
        for override, reason in [({"claim": b'{"proofBytes":true}'}, "claim_invalid"),
                                 ({"claim": b'{"proofBytes":1,"proofBytes":2,"commitCycles":3,"openingCycles":4}'},
                                  "claim_invalid"),
                                 ({"claim": b"[" * 300}, "claim_invalid"),
                                 ({"programs": b"{"}, "programs_invalid"),
                                 ({"programs": b"[" * 100000}, "programs_invalid")]:
            with self.subTest(reason=reason):
                source = self.write_artifact(**override)
                code, raw = self.score_artifact(source)
                self.assertEqual(code, 0)
                self.assertEqual(json.loads(raw), {"status": "invalid", "reason": reason})
        source = self.write_artifact()
        current = self.contract.settings()
        tight = {**current, "artifact": {**current["artifact"], "max_bytes": source.stat().st_size - 1}}
        with patch.object(self.contract, "settings", return_value=tight):
            code, raw = self.score_artifact(source)
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(raw), {"status": "invalid", "reason": "artifact_too_large"})

    def test_invalid_submission_paths(self):
        directory = self.root / "directory"
        directory.mkdir()
        symlink = self.root / "symlink"
        symlink.symlink_to(self.write_artifact())
        for source in (self.root / "missing", symlink, directory):
            with self.subTest(source=source.name):
                code, raw = self.score_artifact(source)
                self.assertEqual(code, 0)
                self.assertEqual(json.loads(raw), {"status": "invalid", "reason": "envelope_malformed"})

    def test_verifier_rejections_after_challenge_marker(self):
        self.prepare_template()
        source = self.write_artifact()
        for code, timeout, reason in [
            (10, False, "export_malformed"), (11, False, "statement_mismatch"),
            (12, False, "axiom_not_permitted"), (13, False, "kernel_rejected"),
            (-signal.SIGKILL, False, "verifier_limit"), (0, True, "verifier_limit"),
        ]:
            with self.subTest(code=code, timeout=timeout):
                exit_code, raw = self.score_artifact(source, code=code, timeout=timeout)
                self.assertEqual(exit_code, 0)
                self.assertEqual(json.loads(raw), {"status": "invalid", "reason": reason})
                if reason == "verifier_limit":
                    self.assertEqual(raw, b'{"reason": "verifier_limit", "status": "invalid"}\n')

    def test_verifier_setup_failures_leave_no_grade(self):
        self.prepare_template()
        source = self.write_artifact()
        for code, marker, timeout in [(2, b"challenge-ok\n", False), (3, b"challenge-ok\n", False),
                                      (0, b"", False), (10, b"", False), (0, b"", True)]:
            with self.subTest(code=code, timeout=timeout):
                self.assertEqual(self.score_artifact(source, code=code, marker=marker, timeout=timeout), (3, None))

    def test_check_submission_claim_rejects_duplicate_json_keys(self):
        sys.path.insert(0, str(SOURCE / "verifier"))
        try:
            import check_submission
            raw = b'{"proofBytes": 1, "proofBytes": 2, "commitCycles": 1, "openingCycles": 1}'
            with self.assertRaisesRegex(ValueError, "duplicate manifest key: proofBytes"):
                check_submission.parse_claim(raw)
            dup_cand = self.make_candidate("dup-cand", {}, "import CommitGolf\n")
            (dup_cand / "claim.json").write_bytes(raw)
            report, snap = check_submission.load_submission(dup_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("duplicate manifest key: proofBytes" in e for e in report["errors"]))
        finally:
            sys.path.pop(0)

    def test_check_submission_rejects_fifo_symlink_and_oversized_without_reading(self):
        sys.path.insert(0, str(SOURCE / "verifier"))
        try:
            import check_submission
            fifo_cand = self.make_candidate("fifo-cand", {}, "import CommitGolf\n")
            (fifo_cand / "claim.json").unlink()
            os.mkfifo(fifo_cand / "claim.json")
            report, snap = check_submission.load_submission(fifo_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("claim.json: symlinks and special files are forbidden" in e for e in report["errors"]))

            big_raw = b" " * 600 + b'{"proofBytes":1,"commitCycles":1,"openingCycles":1}'
            with self.assertRaisesRegex(ValueError, "claim.json exceeds 512 bytes"):
                check_submission.parse_claim(big_raw)
            big_cand = self.make_candidate("big-claim-cand", {}, "import CommitGolf\n")
            (big_cand / "claim.json").write_bytes(big_raw)
            report, snap = check_submission.load_submission(big_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("claim.json exceeds 512 bytes" in e for e in report["errors"]))

            sym_cand = self.make_candidate("sym-cand", {}, "import CommitGolf\n")
            (sym_cand / "Solution.lean").unlink()
            (sym_cand / "Solution.lean").symlink_to(fifo_cand / "claim.json")
            report, snap = check_submission.load_submission(sym_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("Solution.lean: symlinks and special files are forbidden" in e for e in report["errors"]))
        finally:
            sys.path.pop(0)

    def test_check_fast_compiles_single_validated_snapshot(self):
        self.prepare_template()
        orig_base = "import CommitGolf\ndef x := 1\n"
        orig_leaf = "import CommitGolfCandidate.Base\ndef y := x + 1\n"
        orig_sol = "import CommitGolfCandidate.Leaf\nimport CommitGolf.Artifact\n"
        cand = self.make_candidate("snap-cand", {"Base": orig_base, "Leaf": orig_leaf}, orig_sol)
        cache = self.root / "snap-cache"
        mutated = False

        def mutate_after_policy(args, **kwargs):
            nonlocal mutated
            if not mutated and args[0] == "lean" and Path(args[-1]).stem == "Artifact":
                mutated = True
                (cand / "CommitGolfCandidate/Leaf.lean").write_text("import CommitGolf\ndef y := 999\n")
                (cand / "Solution.lean").write_text("import CommitGolf\ndef tampered := 1\n")
            return self.fake_tool(args, **kwargs)

        with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
              patch.object(self.check_fast, "_exec_tool", side_effect=mutate_after_policy)):
            code, rep = self.check_fast.run_check(cand, cache, mode="quick", jobs=1)
        self.assertEqual((code, rep["status"], mutated), (0, "fast_checked", True))
        self.assertEqual((cache / "src/CommitGolfCandidate/Leaf.lean").read_text(), orig_leaf)
        self.assertEqual((cache / "src/Solution.lean").read_text(), orig_sol)

    def test_check_fast_full_replay_caps_export_size(self):
        self.prepare_template()
        cand = self.make_candidate("cap-cand", {}, "import CommitGolf.Artifact\n")
        cache = self.root / "cap-cache"
        max_bytes = self.contract.settings()["artifact"]["max_bytes"]
        seen_rlimit = []

        def export_sigxfsz(args, **kwargs):
            if args[0] == "lean4export":
                with (patch.object(resource, "getrlimit", return_value=(resource.RLIM_INFINITY, resource.RLIM_INFINITY)),
                      patch.object(resource, "setrlimit") as setrlimit):
                    kwargs["preexec_fn"]()
                seen_rlimit.append(setrlimit.call_args)
                # Also verify inherited hard limit below max_bytes is respected without raising.
                with (patch.object(resource, "getrlimit", return_value=(1024, 2048)),
                      patch.object(resource, "setrlimit") as capped):
                    kwargs["preexec_fn"]()
                capped.assert_called_once_with(resource.RLIMIT_FSIZE, (1024, 2048))
                return subprocess.CompletedProcess(args, -signal.SIGXFSZ, stdout="", stderr="")
            return self.fake_tool(args, **kwargs)

        with (patch.object(self.check_fast, "_exec_tool", side_effect=export_sigxfsz),
              patch.object(self.check_fast.contract, "targets", return_value=["CommitGolf.Challenge.certificate"])):
            code, rep = self.check_fast.run_check(cand, cache, mode="full", jobs=1)
        self.assertEqual((code, rep["status"], rep["reason"]), (1, "invalid", "artifact_too_large"))
        self.assertEqual(seen_rlimit, [call(resource.RLIMIT_FSIZE, (max_bytes, max_bytes))])

        tight = {**self.contract.settings(), "artifact": {**self.contract.settings()["artifact"], "max_bytes": 1}}
        with (patch.object(self.check_fast, "_exec_tool", side_effect=self.fake_tool),
              patch.object(self.check_fast.contract, "settings", return_value=tight),
              patch.object(self.check_fast.contract, "targets", return_value=["CommitGolf.Challenge.certificate"])):
            code, rep = self.check_fast.run_check(cand, cache, mode="full", jobs=1)
        self.assertEqual((code, rep["status"], rep["reason"]), (1, "invalid", "artifact_too_large"))

    def test_check_submission_enforces_entry_budget_canonical_modules_and_no_solution_import(self):
        sys.path.insert(0, str(SOURCE / "verifier"))
        try:
            import check_submission

            dotted = self.make_candidate("dotted-cand", {}, "import CommitGolf\n")
            (dotted / "CommitGolfCandidate/A.B.lean").write_text("import CommitGolf\n")
            report, snap = check_submission.load_submission(dotted)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("A.B.lean" in e for e in report["errors"]))

            sol_cycle = self.make_candidate(
                "sol-cycle-cand",
                {"Helper": "import Solution\ndef h := 1\n"},
                "import CommitGolfCandidate.Helper\nimport CommitGolf.Artifact\n",
            )
            report, snap = check_submission.load_submission(sol_cycle)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any("import Solution is outside the allowed modules" in e for e in report["errors"]))

            many = self.make_candidate("many-cand", {f"M{i}": "import CommitGolf\n" for i in range(6)}, "import CommitGolf\n")
            with patch.object(check_submission, "MAX_FILES", 4):
                report, snap = check_submission.load_submission(many)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertEqual(report["files"], 5)
            self.assertTrue(any("more than 4 entries" in e for e in report["errors"]))

            budget_cand = self.make_candidate("budget-cand", {"A": "x" * 20, "B": "y" * 20}, "z" * 20)
            with patch.object(check_submission, "MAX_TOTAL_BYTES", 32):
                report, snap = check_submission.load_submission(budget_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertLessEqual(report["bytes"], 32)
            self.assertTrue(any("submission exceeds 32 MiB" in e for e in report["errors"]))

            real_cand = self.make_candidate("real-cand", {}, "import CommitGolf\n")
            sym_root = self.root / "sym-root"
            sym_root.symlink_to(real_cand)
            with patch.object(sys, "argv", ["check_fast.py", str(sym_root), "--cache-dir", str(self.root / "sym-cache")]), \
                    patch("sys.stdout", new_callable=io.StringIO) as out:
                code = self.check_fast.main()
            self.assertEqual(code, 1)
            self.assertIn("submission root is not a directory", out.getvalue())

            # Deeply nested directories must be rejected without RecursionError or quadratic traversal.
            deep = self.make_candidate("deep-cand", {}, "import CommitGolf\n")
            cur = deep / "CommitGolfCandidate"
            for _ in range(check_submission.MAX_DEPTH + 4):
                cur = cur / "A"
                cur.mkdir()
            report, snap = check_submission.load_submission(deep)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertTrue(any(f"directory nesting exceeds {check_submission.MAX_DEPTH}" in e for e in report["errors"]))

            # Header-only imports() parses comments around imports cleanly in O(N) and rejects alternate headers.
            self.assertEqual(check_submission.imports("import/- x -/Init\nprivate def foo := 1\n"), ["Init"])
            self.assertEqual(len(check_submission.imports("import Init\n" * 20000)), 20000)
            with self.assertRaises(ValueError):
                check_submission.imports("import--x\nSolution\n")
            with self.assertRaisesRegex(ValueError, "alternate module headers"):
                check_submission.imports("public import Init\n")

            # Quick mode accepts normal Lean sources with strings/comments/macros, and conservatively rejects
            # any raw occurrence of skipKernelTC (including tricky lexer inputs) while directing users to --mode full.
            lit_cand = self.make_candidate(
                "lit-cand",
                {
                    "Lit": (
                        'import/- c -/CommitGolf\n'
                        'private def marker : String := "/-"\n'
                        'def rawStr : String := r#"quote: " /-"#\n'
                        'def q : Char := \'"\'\n'
                        'def interp : String := s!"{"/-"}"\n'
                        'def «literal/-marker» : Nat := 1\n'
                    ),
                },
                'import CommitGolfCandidate.Lit\nimport CommitGolf.Artifact\ndef s := "escaped \\" /- ok"\n',
            )
            self.prepare_template()
            with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
                  patch.object(self.check_fast, "_exec_tool", side_effect=self.fake_tool)):
                code, rep = self.check_fast.run_check(lit_cand, self.root / "lit-cache", mode="quick", jobs=1)
            self.assertEqual((code, rep["status"]), (0, "fast_checked"))

            for case, body in (
                ("panic-brace", 'import CommitGolf\ndef f := panic! "{"\nset_option debug.skipKernelTC true\n'),
                ("unclosed-comment", "import CommitGolf\ndef x := 1\n/- unclosed skipKernelTC\n"),
                ("raw-string-trick", 'import CommitGolf\ndef x := ²r"\\"; set_option debug.skipKernelTC true in 0 -- "\n'),
                ("comment-conservative", "import CommitGolf\n-- skipKernelTC\ndef x := 1\n"),
            ):
                with self.subTest(quick_reject=case):
                    bad = self.make_candidate(f"quick-{case}", {}, body)
                    with (patch.object(shutil, "which", return_value="/usr/local/bin/commit-golf-fastcheck"),
                          patch.object(self.check_fast, "_exec_tool", side_effect=self.fake_tool)):
                        code, rep = self.check_fast.run_check(bad, self.root / f"cache-{case}", mode="quick", jobs=1)
                    self.assertEqual((code, rep["reason"]), (1, "kernel_rejected"))
                    self.assertIn("--mode full", rep["error"])

            # Real subprocess output in check_fast._exec_tool must stay bounded while preserving the LAST fastcheck-ok,
            # and a descendant holding pipes open past the deadline must trigger TimeoutExpired promptly.
            noisy = (
                "import sys\n"
                "sys.stdout.write('fastcheck-ok spoofed\\n' + 'A' * (1024 * 1024) + '\\nfastcheck-ok propext,Quot.sound\\n' + 'B' * (1024 * 1024))\n"
                "sys.stderr.write('E' * (1024 * 1024))\n"
            )
            proc = self.check_fast._exec_tool(
                [sys.executable, "-c", noisy], cwd=self.root, env=os.environ.copy(), timeout=15,
            )
            self.assertEqual(proc.returncode, 0)
            self.assertLessEqual(len(proc.stdout), self.check_fast.MAX_TOOL_OUTPUT_BYTES + 256)
            self.assertLessEqual(len(proc.stderr), self.check_fast.MAX_TOOL_OUTPUT_BYTES)
            markers = [row for row in proc.stdout.splitlines() if row.startswith("fastcheck-ok")]
            self.assertEqual(markers[-1], "fastcheck-ok propext,Quot.sound")

            lingering = (
                "import subprocess, sys\n"
                "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(5)'])\n"
            )
            import time as _time
            t0 = _time.monotonic()
            with self.assertRaises(subprocess.TimeoutExpired):
                self.check_fast._exec_tool(
                    [sys.executable, "-c", lingering], cwd=self.root, env=os.environ.copy(), timeout=0.25,
                )
            self.assertLess(_time.monotonic() - t0, 2.0)

            # Unbuffered _read_bounded must not read ahead past cap + 1 bytes at the OS fd level.
            probe_file = self.root / "probe-unbuf.txt"
            probe_file.write_bytes(b"0123456789" * 1000)
            os_reads = []
            orig_os_read = os.read

            def spy_os_read(fd, n):
                piece = orig_os_read(fd, n)
                os_reads.append(len(piece))
                return piece

            with patch.object(check_submission.os, "read", side_effect=spy_os_read):
                got = check_submission._read_bounded(probe_file, 4, "probe")
            self.assertEqual((len(got), sum(os_reads)), (5, 5))

            # Growing files between lstat and read must still charge consumed bytes against MAX_TOTAL_BYTES.
            grow_cand = self.make_candidate("grow-cand", {"A": "x", "B": "y"}, "z")
            reads = []
            orig_lstat = os.lstat

            def small_lstat(path, *, dir_fd=None):
                st = orig_lstat(path, dir_fd=dir_fd)
                if stat.S_ISREG(st.st_mode):
                    return os.stat_result((st.st_mode, st.st_ino, st.st_dev, st.st_nlink,
                                           st.st_uid, st.st_gid, 1, st.st_atime, st.st_mtime, st.st_ctime))
                return st

            (grow_cand / "CommitGolfCandidate/A.lean").write_bytes(b"a" * 30)
            (grow_cand / "CommitGolfCandidate/B.lean").write_bytes(b"b" * 30)
            orig_read_bounded = check_submission._read_bounded

            def tracked_read(*args, **kwargs):
                out = orig_read_bounded(*args, **kwargs)
                reads.append(len(out))
                return out

            with (patch.object(check_submission, "MAX_TOTAL_BYTES", 16),
                  patch.object(check_submission.os, "lstat", side_effect=small_lstat),
                  patch.object(check_submission, "_read_bounded", side_effect=tracked_read)):
                report, snap = check_submission.load_submission(grow_cand)
            self.assertFalse(report["ok"])
            self.assertIsNone(snap)
            self.assertLessEqual(sum(reads), 17)
            self.assertEqual(report["bytes"], sum(reads))
            self.assertTrue(any("submission exceeds 32 MiB" in e for e in report["errors"]))
        finally:
            sys.path.pop(0)


if __name__ == "__main__":
    unittest.main()
