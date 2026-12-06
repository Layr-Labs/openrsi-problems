"""Offline tests for the Commit Golf source package and both evaluator stages."""
from contextlib import redirect_stderr
import gzip
import hashlib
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
import tomllib
import unittest
from unittest.mock import call, patch
from urllib.parse import urlsplit
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(os.environ.get("OPENRSI_COMMIT_GOLF_DIR", ROOT / "beta/commit.golf")).resolve()
FIXTURES = SOURCE / "tests"
BASELINE = FIXTURES / "baseline"
EXPORT = b'{"stub": "lean export"}\n'
MAX_SCORE = 2**53 - 1

sys.path.insert(0, str(ROOT / "script"))
import check_contract
import problem


class PackageTests(unittest.TestCase):
    def test_draft_contract(self):
        definition, checks, _ = problem.validate(SOURCE)
        self.assertEqual((definition["id"], definition["release"]), ("commit.golf", "v1"))
        env = check_contract.environment(SOURCE, problem)
        harness = SOURCE / checks["reference"]["path"]
        execution = problem.json_read(harness / "harness.json")["execution"]
        check_contract.check_dockerfile(SOURCE / env["dependencies"]["dockerfile"])
        check_contract.check_dockerfile(SOURCE / checks["dockerfile"], dependencies=True)
        check_contract.check_dockerfile(harness / execution["dockerfile"])
        self.assertEqual(problem.validate_constraints(SOURCE), [])
        self.assertEqual(problem.validate_presentation(SOURCE), {
            "runChart": {"preset": "optimization", "groupBy": "model", "scale": "log", "format": "compact"},
            "metricName": "Prover cycles × proof bytes",
            "precision": 0,
        })
        self.assertEqual(checks["reference"], {
            "path": "reference", "expected": {"status": "evaluated", "score": 405449900236800},
        })

    def test_locked_dependencies_and_upstream(self):
        env = problem.json_read(SOURCE / "environment.json")
        lock = problem.json_read(SOURCE / "dependency-lock.json")
        self.assertEqual(lock["dependencies"], env["dependencies"])
        with gzip.open(SOURCE / "mathlib-cache.json.gz", "rt") as stream:
            cache = json.load(stream)
        self.assertTrue(cache)
        self.assertEqual(len({entry["path"] for entry in cache}), len(cache))
        upstream = problem.json_read(SOURCE / "upstream.lock.json")
        self.assertEqual(upstream["tree_sha256"], problem.digest(problem.source_files(SOURCE / "upstream")))

    def test_dependency_dockerfile_python_probes_compile(self):
        path = SOURCE / "Dependencies.Dockerfile"
        probes = 0
        for line_number, line in enumerate(path.read_text().splitlines(), 1):
            if line.startswith("RUN ["):
                args = json.loads(line.removeprefix("RUN "))
                if args[:2] == ["python3", "-c"]:
                    compile(args[2], f"{path.name}:{line_number}", "exec")
                    probes += 1
        self.assertGreater(probes, 0)

    def test_wrapper_uses_pinned_toolchain_and_local_dependencies(self):
        wrapper = SOURCE / "lean_wrapper"
        toolchain = wrapper / "lean-toolchain"
        self.assertTrue(toolchain.is_file())
        self.assertEqual(toolchain.read_bytes(), (SOURCE / "upstream/lean-toolchain").read_bytes())
        self.assertIn("import Lean", (wrapper / "Verify.lean").read_text().splitlines())

        requires = tomllib.loads((wrapper / "lakefile.toml").read_text())["require"]
        self.assertTrue(requires)
        for dependency in requires:
            with self.subTest(dependency=dependency):
                self.assertEqual(set(dependency), {"name", "path"})
                self.assertTrue(dependency["path"])
                path = urlsplit(dependency["path"])
                self.assertFalse(path.scheme or path.netloc)

    def test_reference_checks_exact_baseline(self):
        workspace = SOURCE / "content/workspace"
        initial = problem.source_files(workspace / "submission")
        self.assertEqual(initial, problem.source_files(BASELINE))
        harness = SOURCE / "reference/agent.py"
        with tempfile.TemporaryDirectory() as temporary:
            target = Path(temporary)
            problem.copy_files(initial, target / "submission")
            env = {**os.environ, "OPENRSI_WORKSPACE": str(target)}
            args = [sys.executable, "-B", str(harness)]
            subprocess.run(args, env=env, check=True, capture_output=True)
            (target / "submission/claim.json").write_text("{}")
            result = subprocess.run(args, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("differs from the pinned baseline", result.stderr)

    def test_bundled_papers_and_fixture_boundaries(self):
        knowledge = SOURCE / "content/problem/knowledge-base"
        inventory = problem.json_read(knowledge / "v1.json")
        licences = problem.json_read(knowledge / "licenses-v1.json")
        bundled = {path.name: path for path in (knowledge / "bundled").glob("*.pdf")}
        self.assertEqual(len(bundled), 4)
        allowed = {"CC-BY-4.0", "Public-Domain", "CC0-1.0", "Apache-2.0 / MIT", "Apache-2.0 OR MIT"}
        for manifest in (inventory, licences):
            self.assertEqual({Path(paper["file"]).name for paper in manifest["papers"]}, bundled.keys())
            for paper in manifest["papers"]:
                with self.subTest(paper=paper["file"]):
                    raw = bundled[Path(paper["file"]).name].read_bytes()
                    self.assertEqual(paper["sha256"], hashlib.sha256(raw).hexdigest())
                    self.assertIn(paper["license"], allowed)
        fixture = problem.source_files(FIXTURES / "step-09-tagged-128b-salt")
        published = problem.source_files(SOURCE / "content")
        self.assertFalse(any("step-09-tagged-128b-salt" in name for name in published))
        baseline = problem.source_files(BASELINE)
        step_only = {raw for name, (raw, mode) in fixture.items() if baseline.get(name) != (raw, mode)}
        self.assertTrue(step_only)
        self.assertTrue(step_only.isdisjoint(raw for raw, _ in published.values()))


class DependencyPreparationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(sys, "path", [str(SOURCE), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        self.libraries = importlib.import_module("prepare_libraries")
        self.dependencies = importlib.import_module("prepare_dependencies")

    def test_localize_lean_and_manifest(self):
        upstream = SOURCE / "upstream"
        for name in ("lakefile.lean", "lake-manifest.json"):
            shutil.copyfile(upstream / name, self.root / name)
        manifest = self.root / "lake-manifest.json"
        original = json.loads(manifest.read_text())
        dirs = {p["name"].strip("«»"): self.root / "sources" / p["name"].strip("«»")
                for p in original["packages"]}

        self.libraries.localize(self.root, dirs)

        lean = self.root / "lakefile.lean"
        self.assertEqual([line for line in lean.read_text().splitlines() if line.startswith("require ")],
                         [f'require «{name}» from "{dirs[name]}"'
                          for name in ("riscv-zkvm", "Arklib", "CompPoly", "VCVio")])
        self.assertNotIn("from git", lean.read_text())
        self.assertIn("lean_lib CommitGolfTests", lean.read_text())
        localized = json.loads(manifest.read_text())
        self.assertEqual(localized["packagesDir"], original["packagesDir"])
        for package in localized["packages"]:
            self.assertEqual(package["type"], "path")
            self.assertEqual(package["dir"], str(dirs[package["name"].strip("«»")]))
            self.assertTrue({"git", "url", "rev", "inputRev", "subDir"}.isdisjoint(package))

    def test_localize_toml_require_blocks(self):
        configs = {
            "riscv-zkvm": '''[[require]]
name = "Sail"
git = "https://github.com/dhsorens/lean-sail"
rev = "8d57a8b537f1a4e7cdf558c3d87a79f453bf3817"
''',
            "Arklib": '''[[require]]
name = "«doc-gen4»"
git = "https://github.com/leanprover/doc-gen4"
rev = "v4.35.0"

[[require]]
name = "CompPoly"
git = "https://github.com/Verified-zkEVM/CompPoly"
rev = "a1ac8925bde72472724e978d7aa9b94bef3149d9"
''',
            "importGraph": '''[[require]]
name = "Cli"
scope = "leanprover"
rev = "v4.35.0"
''',
        }
        for name, requirements in configs.items():
            with self.subTest(package=name):
                source = f'name = "{name}"\n\n{requirements}\n[[lean_lib]]\nname = "Example"\n'
                toml = self.root / "lakefile.toml"
                toml.write_text(source)
                expected = tomllib.loads(source)
                dirs = {p["name"].strip("«»"): self.root / "sources" / p["name"].strip("«»")
                        for p in expected["require"]}
                expected["require"] = [{"name": p["name"], "path": str(dirs[p["name"].strip("«»")])}
                                       for p in expected["require"]]

                self.libraries.localize(self.root, dirs)

                self.assertEqual(tomllib.loads(toml.read_text()), expected)

    def test_bake_prebuilds_candidate_libraries(self):
        sources = self.root / "sources"
        for name in ("lean4export", "comparator"):
            (sources / name).mkdir(parents=True)
        template = self.root / "template"
        with (patch.object(self.libraries, "SOURCES", sources),
              patch.object(self.libraries, "UPSTREAM", SOURCE / "upstream"),
              patch.object(self.libraries, "TEMPLATE", template),
              patch.object(self.libraries, "WRAPPER", SOURCE / "lean_wrapper"),
              patch.object(self.libraries, "localize"),
              patch.object(subprocess, "run") as run,
              patch.object(shutil, "copy2"),
              patch.object(subprocess, "check_output", side_effect=[
                  str(template / ".lake/build/lib/lean"), subprocess.SubprocessError("test stop"),
              ])):
            with self.assertRaisesRegex(subprocess.SubprocessError, "test stop"):
                self.libraries.bake()
        self.assertEqual(run.call_args_list[:2], [
            call(["lake", "--no-build", "build", "Mathlib"], cwd=template, check=True),
            call(["lake", "--no-cache", "build", "ToMathlib", "VCVio", "CompPoly", "ArkLib",
                  "RiscvZkvm.Rv64", "RiscvZkvm.Rv64.Logic", "RiscvZkvm.Interpreter",
                  "CommitGolf", "CommitGolfTests"], cwd=template, check=True),
        ])

    def test_lean_zip_links_must_stay_inside_release(self):
        archive = self.root / "lean.zip"
        release = "lean-release"
        link = zipfile.ZipInfo(f"{release}/bin/lean")
        link.create_system = 3
        link.external_attr = (stat.S_IFLNK | 0o777) << 16
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr(link, "../../outside-release")
        temporary_directory = tempfile.TemporaryDirectory
        with patch.object(tempfile, "TemporaryDirectory", side_effect=lambda **_: temporary_directory(dir=self.root)):
            with self.assertRaisesRegex(ValueError, "contains an external link"):
                self.dependencies.install_lean(archive, self.root / "lean", release)


class EvaluatorTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(sys, "path", [str(SOURCE), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        self.enterContext(patch.dict(sys.modules))
        for module in ("artifact", "build", "check_submission", "contract", "envelope", "score", "scoring"):
            sys.modules.pop(module, None)
        self.build = importlib.import_module("build")
        self.score = importlib.import_module("score")
        self.envelope = importlib.import_module("envelope")
        self.contract = self.score.contract
        env = {key: value for key, value in os.environ.items() if not key.startswith("COMMIT_GOLF_")}
        self.enterContext(patch.dict(os.environ, env, clear=True))

    def write_artifact(self, fixture=BASELINE, *, claim=None, programs=None, export=EXPORT):
        artifact = self.root / "submission"
        with artifact.open("wb") as stream:
            self.envelope.write_prefix(stream,
                                       (fixture / "claim.json").read_bytes() if claim is None else claim,
                                       (fixture / "programs.json").read_bytes() if programs is None else programs)
            stream.write(export)
        return artifact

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
        shutil.copyfile(SOURCE / "upstream/verifier/Challenge.lean.in", template / "verifier/Challenge.lean.in")
        (template / "lean-path.json").write_text(json.dumps([str(lib)]))
        self.enterContext(patch.object(self.contract, "TEMPLATE", template))
        if build:
            for name in self.build.PROJECT_FILES:
                shutil.copyfile(SOURCE / "upstream" / name, template / name)
            shutil.copytree(SOURCE / "upstream/CommitGolf", template / "CommitGolf")
            sources = self.root / "sources"
            sources.mkdir()
            self.enterContext(patch.object(self.build, "SOURCES", sources))
            self.enterContext(patch.object(self.build, "WORK", self.root))
            self.enterContext(patch.object(self.build, "CANDIDATE", BASELINE))
        return lib

    def test_build_probe_failure_is_infrastructure(self):
        self.prepare_template(build=True)
        with (patch.object(shutil, "which", return_value=None), redirect_stderr(io.StringIO()) as log):
            self.assertEqual(self.build.main(), 125)
        self.assertIn("missing prepared executable: lean", log.getvalue())
        self.assertFalse((self.root / "project").exists())

    def test_build_source_policy_failure_is_invalid(self):
        self.prepare_template(build=True)
        empty = self.root / "candidate"
        empty.mkdir()
        with (patch.object(self.build, "CANDIDATE", empty), patch.object(self.build, "probe", return_value=["target"]),
              redirect_stderr(io.StringIO()) as log):
            self.assertEqual(self.build.main(), 1)
        self.assertIn("candidate source policy rejected", log.getvalue())
        self.assertFalse((self.root / "project").exists())

    def test_build_child_codes_are_invalid_and_project_is_cleaned(self):
        self.prepare_template(build=True)
        for code in (125, 126, 127):
            for command in ("build", "env"):
                with self.subTest(code=code, command=command):
                    def child(args, **kwargs):
                        self.assertEqual(kwargs["cwd"], self.root / "project")
                        self.assertTrue((kwargs["cwd"] / "CommitGolf/Challenge.lean").is_file())
                        if args[1] == command:
                            raise subprocess.CalledProcessError(code, args)
                        return subprocess.CompletedProcess(args, 0)

                    with (patch.object(self.build, "probe", return_value=["target"]),
                          patch.object(subprocess, "run", side_effect=child), redirect_stderr(io.StringIO()) as log):
                        self.assertEqual(self.build.main(), 1)
                    self.assertIn(f"exit status {code}", log.getvalue())
                    self.assertFalse((self.root / "project").exists())
                    (self.root / "submission").unlink(missing_ok=True)

    def test_build_copies_sealed_candidate_and_cleans_read_only_output(self):
        self.prepare_template(build=True)
        sealed = self.root / "sealed"
        shutil.copytree(BASELINE, sealed)
        for path in [sealed, *sealed.rglob("*")]:
            path.chmod(0o555 if path.is_dir() else 0o444)
        self.addCleanup(lambda: (sealed / "CommitGolfCandidate").chmod(0o755))
        self.addCleanup(lambda: sealed.chmod(0o755))

        def child(args, *, cwd, **kwargs):
            if args[1] == "build":
                self.assertFalse((cwd / ".lake/packages").is_symlink())
                self.assertEqual(stat.S_IMODE((cwd / "Solution.lean").stat().st_mode), 0o644)
                folder = cwd / "CommitGolfCandidate"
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
        self.assertFalse((self.root / "project").exists())
        self.assertEqual(stat.S_IMODE((sealed / "CommitGolfCandidate").stat().st_mode), 0o555)

    def score_artifact(self, artifact, *, code=0, marker=b"challenge-ok\n", timeout=False, lib=None,
                       memory_mode=None):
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
                with patch.object(resource, "setrlimit") as setrlimit:
                    kwargs["preexec_fn"]()
                max_bytes = settings["artifact"]["max_bytes"]
                setrlimit.assert_called_once_with(resource.RLIMIT_FSIZE, (max_bytes, max_bytes))
            if args[0] == "lean":
                target = Path(args[args.index("-o") + 1])
                target.touch(exist_ok=False)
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
                    call(resource.RLIMIT_AS if memory_mode == "as" else resource.RLIMIT_DATA,
                         (expected_memory, expected_memory)),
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

        with (patch.dict(os.environ), patch.object(subprocess, "run", side_effect=child),
              redirect_stderr(io.StringIO()) as log):
            if memory_mode is None:
                os.environ.pop("COMMIT_GOLF_RLIMIT_MODE", None)
            else:
                os.environ["COMMIT_GOLF_RLIMIT_MODE"] = memory_mode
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
        for fixture, value in ((BASELINE, 405449900236800), (FIXTURES / "step-09-tagged-128b-salt", 48144316702720)):
            with self.subTest(fixture=fixture.name):
                source = self.write_artifact(fixture)
                exit_code, raw = self.score_artifact(source, lib=lib)
                self.assertEqual(exit_code, 0)
                claim = problem.json_read(fixture / "claim.json")
                metrics = {**claim, "proverCycles": claim["commitCycles"] + claim["openingCycles"]}
                self.assertEqual(json.loads(raw), {"status": "evaluated", "score": value, "metrics": metrics})
                self.assertIs(type(json.loads(raw)["score"]), int)
                self.assertEqual(self.score_artifact(source, lib=lib, memory_mode="as"), (0, raw))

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
        with patch.dict(os.environ, {"COMMIT_GOLF_MAX_EXPORT_BYTES": str(source.stat().st_size - 1)}):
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


if __name__ == "__main__":
    unittest.main()
