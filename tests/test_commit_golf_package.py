"""Offline tests for Commit Golf pinned-source materialization, authoring contract, and dependency build."""
import gzip
import hashlib
import importlib
import io
import json
import os
from pathlib import Path
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import call, patch
from urllib.parse import urlsplit
import zipfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(os.environ.get("OPENRSI_COMMIT_GOLF_DIR", ROOT / "beta/commit.golf")).resolve()
FIXTURES = SOURCE / "tests"
SAMPLE = FIXTURES / "broken-certificate"
STEP_09_CLAIM = {"commitCycles": 671613460, "openingCycles": 42744, "proofBytes": 71680}
GENERATED = {
    "SOURCES.json", "upstream", "content/workspace",
    "tests/baseline", "tests/artifact-mismatch", "tests/disallowed-axiom", "tests/unchecked-declaration",
    "tests/score-over-limit", "tests/step-09-tagged-128b-salt",
}

sys.path.insert(0, str(ROOT / "script"))
import check_contract
import problem
import pinned_source


def git_run(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
        text=True, stderr=subprocess.PIPE,
    )


def copy_unmaterialized_problem(source: Path, destination: Path) -> None:
    def ignore(folder: str, names: list[str]) -> list[str]:
        rel_dir = Path(folder).relative_to(source)
        return [n for n in names if n in {"__pycache__", ".DS_Store"} or (rel_dir / n).as_posix() in GENERATED]

    shutil.copytree(source, destination, ignore=ignore)


def stage_synthetic_problem(temp: Path, source: Path = SOURCE) -> tuple[Path, Path, dict, dict, dict]:
    problem_dir = temp / "repo/beta/commit.golf"
    copy_unmaterialized_problem(source, problem_dir)
    checkout = temp / "upstream-git"
    checkout.mkdir(parents=True, exist_ok=True)
    git_run(checkout, "init", "-q")
    manifest = {
        "version": "1.1.0", "packagesDir": ".lake/packages",
        "packages": [
            {"name": "Sail", "type": "git", "url": "https://github.com/dhsorens/lean-sail", "rev": "1" * 40},
            {"name": "VCVio", "type": "git", "url": "https://github.com/Verified-zkEVM/VCVio", "rev": "2" * 40},
        ],
    }
    base_files = {
        "CommitGolf.lean": (b"import CommitGolf.Statements\n", False),
        "CommitGolf/Statements.lean": (b"namespace CommitGolf\nend CommitGolf\n", False),
        "CommitGolfTests.lean": (b"import CommitGolf\n", False),
        "LICENSE": (b"Apache-2.0\n", False),
        "RULES.md": (b"# Rules\n", False),
        "lake-manifest.json": ((json.dumps(manifest, indent=2) + "\n").encode(), False),
        "lakefile.lean": (b"import Lake\nopen Lake DSL\npackage CommitGolf\n", False),
        "lean-toolchain": ((source / "lean_wrapper/lean-toolchain").read_bytes(), False),
        "submission/CommitGolfCandidate/Helper.lean": (b"def helper := 1\n", False),
        "submission/README.md": (b"# Baseline\n", False),
        "submission/Solution.lean": ((SAMPLE / "Solution.lean").read_bytes(), False),
        "submission/claim.json": ((SAMPLE / "claim.json").read_bytes(), False),
        "submission/programs.json": ((SAMPLE / "programs.json").read_bytes(), False),
        **{f"verifier/{n}": ((source / "verifier" / n).read_bytes(), False)
           for n in ("Challenge.lean.in", "artifact.py", "check_submission.py", "comparator.json", "scoring.py")},
    }
    for rel, (data, executable) in base_files.items():
        target = checkout / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        target.chmod(0o755 if executable else 0o644)
    (checkout / "AGENTS.md").write_text("excluded\n", encoding="utf-8")
    git_run(checkout, "add", ".")
    git_run(checkout, "commit", "-qm", "baseline")
    base_rev = git_run(checkout, "rev-parse", "HEAD").strip()

    step_claim = (json.dumps(STEP_09_CLAIM, indent=2) + "\n").encode()
    (checkout / "submission/claim.json").write_bytes(step_claim)
    git_run(checkout, "add", "submission/claim.json")
    git_run(checkout, "commit", "-qm", "step-09")
    step_rev = git_run(checkout, "rev-parse", "HEAD").strip()
    step_files = {
        rel.removeprefix("submission/"): ((step_claim, False) if rel == "submission/claim.json" else val)
        for rel, val in base_files.items() if rel.startswith("submission/")
    }

    lock = json.loads((problem_dir / "upstream.lock.json").read_text())
    lock.update(revision=base_rev, tree_sha256=problem.digest(base_files), fixtures={
        "tests/step-09-tagged-128b-salt": {
            "revision": step_rev, "subtree": "submission", "tree_sha256": problem.digest(step_files),
        }
    })
    (problem_dir / "upstream.lock.json").write_text(json.dumps(lock, indent=2) + "\n")
    return problem_dir, checkout, lock, base_files, step_files


class PinnedSourceAndDevelopTests(unittest.TestCase):
    def setUp(self):
        self.temp = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(sys, "path", [str(SOURCE), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        sys.modules.pop("develop", None)
        self.develop = importlib.import_module("develop")
        self.problem_dir, self.checkout, self.lock, self.base_files, self.step_files = stage_synthetic_problem(self.temp)

    def save_lock(self):
        (self.problem_dir / "upstream.lock.json").write_text(json.dumps(self.lock, indent=2) + "\n")

    def test_materialization_ignores_dirty_worktree_strips_sail_and_reuses_offline(self):
        (self.checkout / "submission/Solution.lean").write_text("dirty local work\n")
        self.develop.prepare(self.problem_dir, self.checkout)
        self.assertEqual(pinned_source.local_files(self.problem_dir / "upstream"), self.base_files)
        self.assertEqual(pinned_source.local_files(self.problem_dir / "tests/step-09-tagged-128b-salt"), self.step_files)
        self.assertFalse((self.problem_dir / "upstream/AGENTS.md").exists())
        expected = problem.json_read(SOURCE / "fixtures/expected-trees.json")
        for name in ("tests/disallowed-axiom", "tests/unchecked-declaration"):
            self.assertEqual(problem.digest(problem.source_files(self.problem_dir / name)), expected[name])
        ws_manifest = json.loads((self.problem_dir / "content/workspace/lake-manifest.json").read_text())
        self.assertEqual([pkg["name"] for pkg in ws_manifest["packages"]], ["VCVio"])

        (self.problem_dir / "content/workspace/.DS_Store").touch()
        mtimes = {p: p.stat().st_mtime_ns for rel in GENERATED
                  for p in ([self.problem_dir / rel] if (self.problem_dir / rel).is_file()
                            else (self.problem_dir / rel).rglob("*")) if p.is_file()}
        self.develop.prepare(self.problem_dir)
        self.assertEqual(mtimes, {p: p.stat().st_mtime_ns for p in mtimes})

    def test_workflow_fetches_both_pins(self):
        workflow = yaml.safe_load((ROOT / ".github/workflows/commit-golf-qualify.yml").read_text())
        steps = workflow["jobs"]["qualify"]["steps"]
        fetch = next(step["run"] for step in steps if step.get("name") == "Fetch pinned revisions")
        self.lock["repository"] = str(self.checkout)
        self.save_lock()
        subprocess.run([sys.executable, "-c", fetch], cwd=self.problem_dir.parents[1],
                       env={**os.environ, "RUNNER_TEMP": str(self.temp)}, check=True)
        self.develop.prepare(self.problem_dir, self.temp / "commit-golf-upstream")
        self.assertEqual(pinned_source.local_files(self.problem_dir / "upstream"), self.base_files)
        self.assertEqual(pinned_source.local_files(self.problem_dir / "tests/step-09-tagged-128b-salt"), self.step_files)

    def test_missing_checkout_names_quoted_develop_command(self):
        spaced = self.temp / "draft 'with' spaces"
        copy_unmaterialized_problem(self.problem_dir, spaced)
        with self.assertRaisesRegex(ValueError, "Upstream source is not prepared") as error:
            self.develop.prepare(spaced)
        _, _, command = str(error.exception).partition(": python3 ")
        self.assertEqual(shlex.split("python3 " + command),
                         ["python3", str(spaced / "develop.py"), "--upstream", "/path/to/checkout", "prepare"])
        self.assertFalse((spaced / "upstream").exists())

    def test_wrong_checksums_and_missing_revisions_do_not_write(self):
        self.lock["fixtures"]["tests/step-09-tagged-128b-salt"]["tree_sha256"] = "0" * 64
        self.save_lock()
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.develop.prepare(self.problem_dir, self.checkout)
        self.assertFalse((self.problem_dir / "upstream").exists())
        self.assertFalse((self.problem_dir / "tests/step-09-tagged-128b-salt").exists())

        self.lock["revision"] = "0" * 40
        self.save_lock()
        with self.assertRaises(subprocess.CalledProcessError):
            self.develop.prepare(self.problem_dir, self.checkout)
        self.assertFalse((self.problem_dir / "upstream").exists())

    def test_existing_local_edits_and_symlinks_are_rejected_without_overwriting(self):
        target = self.problem_dir / "tests/score-over-limit"
        target.mkdir(parents=True)
        note = target / "local-note.txt"
        note.write_text("keep me")
        with self.assertRaisesRegex(ValueError, "Preserving"):
            self.develop.prepare(self.problem_dir, self.checkout)
        self.assertEqual(note.read_text(), "keep me")
        self.assertFalse((self.problem_dir / "content/workspace").exists())
        shutil.rmtree(target)

        outside = self.temp / "outside"
        outside.mkdir()
        link = self.problem_dir / "tests/baseline"
        link.symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "non-directory"):
            self.develop.prepare(self.problem_dir, self.checkout)
        self.assertEqual(list(outside.iterdir()), [])
        link.unlink()

        shutil.rmtree(self.problem_dir / "upstream", ignore_errors=True)
        (self.problem_dir / "SOURCES.json").unlink(missing_ok=True)
        (self.checkout / "bad-link").symlink_to("LICENSE")
        git_run(self.checkout, "add", "bad-link")
        git_run(self.checkout, "commit", "-qm", "symlink")
        self.lock["revision"] = git_run(self.checkout, "rev-parse", "HEAD").strip()
        self.save_lock()
        with self.assertRaisesRegex(ValueError, "Non-regular"):
            self.develop.prepare(self.problem_dir, self.checkout)

    def test_partial_preparation_resumes_and_cli_validates(self):
        repo = self.problem_dir.parents[1]
        shutil.copytree(ROOT / "script", repo / "script", ignore=shutil.ignore_patterns("__pycache__"))
        partial = self.problem_dir / "tests/baseline/claim.json"
        partial.parent.mkdir(parents=True)
        partial.write_bytes((SAMPLE / "claim.json").read_bytes())

        checked = subprocess.run(
            [sys.executable, "-B", str(self.problem_dir / "develop.py"),
             "--upstream", str(self.checkout), "validate"],
            cwd=repo, capture_output=True, text=True,
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertTrue(json.loads(checked.stdout)["valid"])
        self.assertTrue((self.problem_dir / "content/workspace/submission/Solution.lean").is_file())


class PackageTests(unittest.TestCase):
    def materialized_source(self) -> Path:
        if (SOURCE / "content/workspace/submission").is_dir():
            return SOURCE
        temp = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        staged, checkout, *_ = stage_synthetic_problem(temp)
        self.enterContext(patch.object(sys, "path", [str(staged), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        sys.modules.pop("develop", None)
        importlib.import_module("develop").prepare(staged, checkout)
        return staged

    def test_draft_contract(self):
        definition, checks, _ = problem.validate(self.materialized_source())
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
        self.assertEqual(env["runtime"], {
            "workspace": {"cpus": 16, "memory_mib": 65536, "storage_mib": 32768},
            "evaluation": {"max_parallel_evaluations": 4, "max_parallel_model_requests": 16},
            "vm_tier": "memory-large",
        })
        self.assertTrue(any("2 GiB publication package cap" in gap for gap in env["verification_gaps"]))
        self.assertTrue(any("Dependencies.Dockerfile at this revision" in gap for gap in env["verification_gaps"]))

    def test_locked_dependencies_and_upstream(self):
        env = problem.json_read(SOURCE / "environment.json")
        lock = problem.json_read(SOURCE / "dependency-lock.json")
        self.assertEqual(lock["dependencies"], env["dependencies"])
        self.assertEqual(env["requirements"]["architecture"], "amd64")
        self.assertNotIn("Sail", lock["dependencies"]["identities"])
        self.assertFalse(any("sail" in item.get("path", "").lower() or "sail" in item.get("url", "").lower()
                             for item in lock["dependencies"]["downloads"]))
        self.assertFalse(any("aarch64" in item.get("path", "").lower()
                             for item in lock["dependencies"]["downloads"]))
        with gzip.open(SOURCE / "mathlib-cache.json.gz", "rt") as stream:
            cache = json.load(stream)
        self.assertTrue(cache)
        self.assertEqual(len({entry["path"] for entry in cache}), len(cache))

        upstream = problem.json_read(SOURCE / "upstream.lock.json")
        self.assertEqual(upstream["license"]["unlicensed_dependencies"], 0)
        self.assertNotIn("dependency_blocker", upstream["license"])
        expected_trees = problem.json_read(SOURCE / "fixtures/expected-trees.json")
        self.assertEqual(expected_trees["tests/step-09-tagged-128b-salt"],
                         upstream["fixtures"]["tests/step-09-tagged-128b-salt"]["tree_sha256"])
        if (SOURCE / "upstream").is_dir():
            self.assertEqual(upstream["tree_sha256"], problem.digest(problem.source_files(SOURCE / "upstream")))
            for name in ("Challenge.lean.in", "artifact.py", "check_submission.py", "comparator.json", "scoring.py"):
                self.assertEqual((SOURCE / "verifier" / name).read_bytes(),
                                 (SOURCE / "upstream/verifier" / name).read_bytes())
        if (SOURCE / "content/workspace").is_dir():
            packages = problem.json_read(SOURCE / "content/workspace/lake-manifest.json")["packages"]
            self.assertFalse(any(p["name"].strip("«»") == "Sail" for p in packages))
            for rel, digest in expected_trees.items():
                self.assertEqual(problem.digest(problem.source_files(SOURCE / rel)), digest, rel)

    def test_dependency_dockerfile_python_probes_compile(self):
        path = SOURCE / "Dependencies.Dockerfile"
        text = path.read_text()
        self.assertIn("upstream.lock.json", text)
        self.assertIn("COPY check_fast.py contract.py envelope.py score.py selftest_wrapper.py environment.json /opt/commit-golf/", text)
        self.assertIn("COPY verifier/ /opt/commit-golf/verifier/", text)
        self.assertIn('RUN ["python3", "/opt/commit-golf/selftest_wrapper.py"]', text)
        probes = 0
        for line_number, line in enumerate(text.splitlines(), 1):
            if line.startswith("RUN ["):
                args = json.loads(line.removeprefix("RUN "))
                if args[:2] == ["python3", "-c"]:
                    compile(args[2], f"{path.name}:{line_number}", "exec")
                    probes += 1
        self.assertGreater(probes, 0)

    def test_wrapper_uses_pinned_toolchain_and_local_dependencies(self):
        wrapper = SOURCE / "lean_wrapper"
        toolchain = wrapper / "lean-toolchain"
        self.assertEqual(toolchain.read_text().strip(), "leanprover/lean4:v4.35.0")
        if (SOURCE / "upstream/lean-toolchain").is_file():
            self.assertEqual(toolchain.read_bytes(), (SOURCE / "upstream/lean-toolchain").read_bytes())
        self.assertIn("import Targets", (wrapper / "Verify.lean").read_text().splitlines())
        self.assertIn("import Targets", (wrapper / "FastCheck.lean").read_text().splitlines())
        self.assertIn("namespace CommitGolfVerifier", (wrapper / "Targets.lean").read_text().splitlines())

        parsed = tomllib.loads((wrapper / "lakefile.toml").read_text())
        self.assertTrue(parsed["require"])
        for dependency in parsed["require"]:
            with self.subTest(dependency=dependency):
                self.assertEqual(set(dependency), {"name", "path"})
                self.assertTrue(dependency["path"])
                path = urlsplit(dependency["path"])
                self.assertFalse(path.scheme or path.netloc)
        self.assertEqual({exe["name"] for exe in parsed["lean_exe"]},
                         {"commit-golf-verify", "commit-golf-fastcheck"})

    def test_reference_checks_exact_baseline(self):
        baseline_map = problem.json_read(SOURCE / "reference/baseline.json")
        self.assertEqual(len(baseline_map), 85)
        records = [{"path": name, "sha256": digest, "executable": False}
                   for name, digest in sorted(baseline_map.items())]
        expected_trees = problem.json_read(SOURCE / "fixtures/expected-trees.json")
        tree_digest = hashlib.sha256(json.dumps(records, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        self.assertEqual(tree_digest, expected_trees["tests/baseline"])

        with tempfile.TemporaryDirectory() as temporary:
            temp = Path(temporary)
            harness_dir = temp / "reference"
            shutil.copytree(SOURCE / "reference", harness_dir)
            workspace = temp / "workspace"
            if (SOURCE / "content/workspace/submission").is_dir():
                problem.copy_files(problem.source_files(SOURCE / "content/workspace/submission"),
                                   workspace / "submission")
            else:
                synthetic = {"claim.json": b"{}\n", "Solution.lean": b"-- stub\n"}
                for rel, raw in synthetic.items():
                    target = workspace / "submission" / rel
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(raw)
                (harness_dir / "baseline.json").write_text(json.dumps(
                    {rel: hashlib.sha256(raw).hexdigest() for rel, raw in synthetic.items()}
                ))
            env = {**os.environ, "OPENRSI_WORKSPACE": str(workspace)}
            args = [sys.executable, "-B", str(harness_dir / "agent.py")]
            subprocess.run(args, env=env, check=True, capture_output=True)
            (workspace / "submission/claim.json").write_text('{"tampered": true}')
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
        published = problem.source_files(SOURCE / "content")
        self.assertFalse(any("step-09-tagged-128b-salt" in name for name in published))
        if (FIXTURES / "step-09-tagged-128b-salt").is_dir() and (FIXTURES / "baseline").is_dir():
            fixture = problem.source_files(FIXTURES / "step-09-tagged-128b-salt")
            baseline = problem.source_files(FIXTURES / "baseline")
            step_only = {raw for name, (raw, mode) in fixture.items() if baseline.get(name) != (raw, mode)}
            self.assertTrue(step_only)
            self.assertTrue(step_only.isdisjoint(raw for raw, _ in published.values()))


class DependencyPreparationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(sys, "path", [str(SOURCE), *sys.path]))
        self.enterContext(patch.object(sys, "dont_write_bytecode", True))
        for mod in ("prepare_libraries", "prepare_dependencies"):
            sys.modules.pop(mod, None)
        self.libraries = importlib.import_module("prepare_libraries")
        self.dependencies = importlib.import_module("prepare_dependencies")

    def test_localize_lean_and_manifest(self):
        (self.root / "lakefile.lean").write_text(
            'import Lake\nopen Lake DSL\npackage CommitGolf\n'
            'require «riscv-zkvm» from git "https://github.com/Verified-zkEVM/riscv-zkvm.git" @ "4634e41b"\n'
            'require Arklib from git "https://github.com/Verified-zkEVM/ArkLib.git" @ "3b2ff0cc"\n'
            'require CompPoly from git "https://github.com/Verified-zkEVM/CompPoly.git" @ "e28da348"\n'
            'require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @ "90549893"\n'
            'require Sail from git "https://github.com/dhsorens/lean-sail.git" @ "8d57a8b5"\n'
            'lean_lib CommitGolfTests\n'
        )
        original = {
            "version": "1.1.0", "packagesDir": ".lake/packages",
            "packages": [
                {"name": name, "type": "git", "url": f"https://example.invalid/{name}", "rev": "a" * 40, "inputRev": "main"}
                for name in ("riscv-zkvm", "Arklib", "CompPoly", "VCVio", "Sail")
            ],
        }
        manifest = self.root / "lake-manifest.json"
        manifest.write_text(json.dumps(original, indent=2) + "\n")
        dirs = {name: self.root / "sources" / name for name in ("riscv-zkvm", "Arklib", "CompPoly", "VCVio")}

        self.libraries.localize(self.root, dirs, {"Sail"})

        lean = self.root / "lakefile.lean"
        self.assertEqual([line for line in lean.read_text().splitlines() if line.startswith("require ")],
                         [f'require «{name}» from "{dirs[name]}"'
                          for name in ("riscv-zkvm", "Arklib", "CompPoly", "VCVio")])
        self.assertNotIn("from git", lean.read_text())
        self.assertNotIn("Sail", lean.read_text())
        self.assertIn("lean_lib CommitGolfTests", lean.read_text())
        localized = json.loads(manifest.read_text())
        self.assertEqual([pkg["name"] for pkg in localized["packages"]],
                         ["riscv-zkvm", "Arklib", "CompPoly", "VCVio"])
        for package in localized["packages"]:
            self.assertEqual(package["type"], "path")
            self.assertEqual(package["dir"], str(dirs[package["name"].strip("«»")]))
            self.assertTrue({"git", "url", "rev", "inputRev", "subDir"}.isdisjoint(package))

    def test_localize_toml_require_blocks(self):
        configs = {
            "riscv-zkvm": '[[require]]\nname = "Sail"\ngit = "https://github.com/dhsorens/lean-sail"\nrev = "8d57a8b"\n',
            "Arklib": ('[[require]]\nname = "«doc-gen4»"\ngit = "https://github.com/leanprover/doc-gen4"\nrev = "v4.35.0"\n\n'
                       '[[require]]\nname = "CompPoly"\ngit = "https://github.com/Verified-zkEVM/CompPoly"\nrev = "a1ac892"\n'),
            "importGraph": '[[require]]\nname = "Cli"\nscope = "leanprover"\nrev = "v4.35.0"\n',
        }
        for name, requirements in configs.items():
            with self.subTest(package=name):
                source = f'name = "{name}"\n\n{requirements}\n[[lean_lib]]\nname = "Example"\n'
                toml = self.root / "lakefile.toml"
                toml.write_text(source)
                expected = tomllib.loads(source)
                kept = [p for p in expected["require"]
                        if p["name"].strip("«»") != "Sail"]
                dirs = {p["name"].strip("«»"): self.root / "sources" / p["name"].strip("«»") for p in kept}
                if kept:
                    expected["require"] = [{"name": p["name"], "path": str(dirs[p["name"].strip("«»")])} for p in kept]
                else:
                    expected.pop("require")
                self.libraries.localize(self.root, dirs, {"Sail"})
                self.assertEqual(tomllib.loads(toml.read_text()), expected)

    def test_prune_riscv_sail_removes_unused_targets_and_files(self):
        riscv = self.root / "riscv-zkvm"
        for folder in ("RiscvZkvm/Sail", "RiscvZkvm/Rv64/SailEquiv", "sail-import"):
            (riscv / folder).mkdir(parents=True)
        for rel in ("RiscvZkvm/Sail.lean", "RiscvZkvm/Rv64/SailEquiv.lean",
                    "RiscvZkvm/Rv64/Execution.lean", "sail-import/PROVENANCE.toml"):
            (riscv / rel).write_text("-- stub\n")
        (riscv / "lakefile.toml").write_text(
            'name = "riscv-zkvm"\n'
            'defaultTargets = [\n  "RiscvZkvm.Sail",\n  "RiscvZkvm.Rv64",\n  "RiscvZkvm.Rv64.SailEquiv",\n'
            '  "RiscvZkvm.Rv64.Logic",\n  "RiscvZkvm.Interpreter",\n]\n\n'
            '[[lean_lib]]\nname = "RiscvZkvm.Sail"\n\n[[lean_lib]]\nname = "RiscvZkvm.Rv64"\n\n'
            '[[lean_lib]]\nname = "RiscvZkvm.Rv64.SailEquiv"\n\n[[lean_lib]]\nname = "RiscvZkvm.Rv64.Logic"\n\n'
            '[[lean_lib]]\nname = "RiscvZkvm.Interpreter"\n\n# lean-sail v4 pin\n'
        )
        self.libraries.prune_riscv_sail(riscv)
        toml_text = (riscv / "lakefile.toml").read_text()
        self.assertNotIn("lean-sail", toml_text.lower())
        parsed = tomllib.loads(toml_text)
        expected_targets = ["RiscvZkvm.Rv64", "RiscvZkvm.Rv64.Logic", "RiscvZkvm.Interpreter"]
        self.assertEqual(parsed["defaultTargets"], expected_targets)
        self.assertEqual([lib["name"] for lib in parsed["lean_lib"]], expected_targets)
        for removed in ("RiscvZkvm/Sail.lean", "RiscvZkvm/Sail",
                        "RiscvZkvm/Rv64/SailEquiv.lean", "RiscvZkvm/Rv64/SailEquiv", "sail-import"):
            self.assertFalse((riscv / removed).exists())
        self.assertTrue((riscv / "RiscvZkvm/Rv64/Execution.lean").is_file())

    def test_bake_prebuilds_candidate_libraries(self):
        sources = self.root / "sources"
        for name in ("lean4export", "comparator", "riscv-zkvm"):
            (sources / name).mkdir(parents=True)
        (sources / "riscv-zkvm/lakefile.toml").write_text(
            'name = "riscv-zkvm"\ndefaultTargets = ["RiscvZkvm.Rv64"]\n\n[[lean_lib]]\nname = "RiscvZkvm.Rv64"\n'
        )
        upstream = self.root / "upstream"
        (upstream / "CommitGolf").mkdir(parents=True)
        (upstream / "verifier").mkdir(parents=True)
        shutil.copyfile(SOURCE / "lean_wrapper/lean-toolchain", upstream / "lean-toolchain")
        shutil.copyfile(SOURCE / "verifier/Challenge.lean.in", upstream / "verifier/Challenge.lean.in")
        shutil.copyfile(SOURCE / "verifier/comparator.json", upstream / "verifier/comparator.json")
        for name in ("lakefile.lean", "lake-manifest.json", "CommitGolf.lean", "CommitGolfTests.lean",
                     "CommitGolf/Statements.lean"):
            (upstream / name).write_text("-- stub\n")
        template = self.root / "template"
        with (patch.object(self.libraries, "SOURCES", sources),
              patch.object(self.libraries, "UPSTREAM", upstream),
              patch.object(self.libraries, "TEMPLATE", template),
              patch.object(self.libraries, "WRAPPER", SOURCE / "lean_wrapper"),
              patch.object(self.libraries, "BIN_DIR", self.root / "bin"),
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
        built_cmds = [c.args[0] for c in run.call_args_list]
        self.assertIn(["lake", "build", "commit-golf-verify"], built_cmds)
        self.assertIn(["lake", "build", "commit-golf-fastcheck"], built_cmds)

        shutil.rmtree(sources / "riscv-zkvm")
        with (patch.object(self.libraries, "SOURCES", sources),
              patch.object(self.libraries, "UPSTREAM", upstream),
              patch.object(self.libraries, "WRAPPER", SOURCE / "lean_wrapper"),
              self.assertRaises(KeyError)):
            self.libraries.bake()

    def test_pruned_packages_follow_the_lock(self):
        self.assertEqual(self.dependencies.pruned_packages(), {"Sail"})
        (self.root / "upstream.lock.json").write_text(json.dumps({"pruned_packages": ["Sail", "Extra"]}))
        self.assertEqual(self.dependencies.pruned_packages(self.root), {"Sail", "Extra"})
        (self.root / "lakefile.lean").write_text('require «Extra» from git "source" @ "rev"\n')
        self.libraries.localize(self.root, {}, self.dependencies.pruned_packages(self.root))
        self.assertEqual((self.root / "lakefile.lean").read_text().strip(), "")

    def test_verify_targets(self):
        config = problem.json_read(SOURCE / "verifier/comparator.json")
        required = [*config["theorem_names"], *config["permitted_axioms"], *config["definition_names"]]
        builtins = self.libraries.wrapper_builtin_targets(SOURCE / "lean_wrapper")
        self.assertTrue(builtins)
        self.assertTrue(set(builtins).isdisjoint(required))
        self.libraries.verify_targets([*builtins, *reversed(required)], config, SOURCE / "lean_wrapper")
        with self.assertRaisesRegex(ValueError, "target set differs"):
            self.libraries.verify_targets([*builtins, *required[:-1], "Other"], config, SOURCE / "lean_wrapper")
        with self.assertRaisesRegex(ValueError, "target set differs"):
            self.libraries.verify_targets([*builtins, *required], {**config, "enable_nanoda": True},
                                          SOURCE / "lean_wrapper")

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


if __name__ == "__main__":
    unittest.main()
