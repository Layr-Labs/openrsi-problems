"""Historical authoring regressions with offline filesystem and Docker fixtures."""

from contextlib import contextmanager, redirect_stderr, redirect_stdout
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

from hypothesis import example, given, settings, strategies as st
from hypothesis.configuration import set_hypothesis_home_dir, storage_directory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))

import check_contract as contract
import draft_run as draft
import problem as author
import problem_check as checker
import problem_delivery as delivery
from verify import problems as verification

REGRESSION_TEST_SETTINGS = settings(derandomize=True, deadline=None, max_examples=50)
TOKEN = st.text(alphabet="abcdefghijklmnopqrstuvwxyz0123456789", min_size=1, max_size=12)
ARCH = ("arm64", "amd64")
STORE_STATUS = [["driver-type", "io.containerd.snapshotter.v1"]]
SOURCE = ROOT / "examples/addition-chain"


def setUpModule():
    previous = storage_directory(intent_to_write=False)
    scratch = TemporaryDirectory(prefix="openrsi-authoring-hypothesis-")
    unittest.addModuleCleanup(scratch.cleanup)
    unittest.addModuleCleanup(set_hypothesis_home_dir, previous)
    set_hypothesis_home_dir(scratch.name)


def load_script(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(value):
    return "sha256:" + hashlib.sha256(value.encode()).hexdigest()


@contextmanager
def local_backend(architecture, *, loaded=None):
    runtime = {"backend": "docker", "architecture": architecture, "os": "linux",
               "execution_mode": "native", "capabilities": checker.CAPABILITIES,
               "memory_mib": 32768, "cpus": 16, "local_free_disk_mib": 65536}
    engines = []

    def create(_author, env, output):
        engine = Mock(env=env, output=output, tags=[], dependencies=None)

        def build(folder, dockerfile, *, dependency=False):
            engine.tags.append(f"tag-{len(engine.tags)}")
            return digest(f"{folder.name}/{dockerfile}")

        engine.build.side_effect = build
        engine.load.return_value = loaded
        engines.append(engine)
        return engine

    def reference(_engine, folder, _definition, _reference, stage):
        candidate = stage / "candidate"
        shutil.copytree(folder / "tests/valid", candidate)
        return candidate, "reference", ""

    with (patch.object(checker, "docker_runtime", side_effect=lambda *_: runtime.copy()),
          patch.object(checker, "DockerChecks", side_effect=create),
          patch.object(checker, "downloads", side_effect=lambda _dep, _cache, folder, _arch: folder.mkdir()) as fetch,
          patch.object(author, "reference_candidate", side_effect=reference) as harness,
          redirect_stdout(io.StringIO())):
        yield engines, fetch, harness


def passing_score(expected):
    def score(_author, _engine, _image, _policy, candidate, _stage, _env):
        return expected.copy() if candidate.name in {"valid", "candidate"} else {"status": "invalid"}

    return score


def review_args(source, report_path):
    command = author.review(source, report_path).split("```sh\n", 1)[1].splitlines()[0]
    return shlex.split(command)


class AuthoringRegressionTests(unittest.TestCase):
    @REGRESSION_TEST_SETTINGS
    @given(parent=TOKEN, name=TOKEN, spaced=st.booleans())
    def test_prb_001_lock_is_portable(self, parent, name, spaced):
        with TemporaryDirectory() as temporary:
            project = Path(temporary) / parent / (f"{name} copy" if spaced else name)
            project.mkdir(parents=True)
            for filename in ("pyproject.toml", "uv.lock"):
                shutil.copyfile(ROOT / filename, project / filename)
            lock = project / "uv.lock"
            before = lock.read_bytes()
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith("UV_") and key != "VIRTUAL_ENV"}
            result = subprocess.run(
                ["uv", "--offline", "--no-config", "--no-python-downloads", "lock",
                 "--check", "--python", sys.executable],
                cwd=project, env=env, capture_output=True, text=True, timeout=10,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(lock.read_bytes(), before)

    @REGRESSION_TEST_SETTINGS
    @given(track=st.sampled_from(("problems", "beta", "examples")),
           folders=st.lists(TOKEN, min_size=1, max_size=5), name=TOKEN,
           minor=st.integers(min_value=0, max_value=7),
           payloads=st.lists(st.binary(max_size=128), min_size=2, max_size=2, unique=True))
    @example(track="problems", folders=["draft"], name="reference", minor=7, payloads=[b"before", b"after"])
    def test_prb_002_reference_pdf_diffs_are_binary(self, track, folders, name, minor, payloads):
        path = Path(track, *folders, f"{name}.pdf").as_posix()
        env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ATTR_NOSYSTEM="1", LC_ALL="C")

        def git(cwd, *args):
            return subprocess.check_output(
                ["git", *args], cwd=cwd, env=env, stderr=subprocess.PIPE, errors="backslashreplace", timeout=10,
            )

        attributes = git(ROOT, "check-attr", "binary", "diff", "--", path)
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            git(root, "init", "--quiet", "--template=")
            shutil.copyfile(ROOT / ".gitattributes", root / ".gitattributes")
            pdf = root / path
            pdf.parent.mkdir(parents=True)
            header = f"%PDF-1.{minor}\n".encode()
            before, after = payloads
            pdf.write_bytes(header + before)
            git(root, "add", "--", path)
            pdf.write_bytes(header + after)
            diff = git(root, "diff", "--no-color", "--no-ext-diff", "--no-textconv", "--patch", "--", path)

        self.assertIn(f"Binary files a/{path} and b/{path} differ", diff)
        self.assertNotRegex(diff, r"(?m)^@@")
        self.assertEqual(attributes.splitlines(), [f"{path}: binary: set", f"{path}: diff: unset"])

    @REGRESSION_TEST_SETTINGS
    @given(explicit=st.booleans(), injected=st.booleans(), prepared_mode=st.booleans(), token=TOKEN)
    def test_prb_004_custom_harness_builder_keeps_original_evaluator(self, explicit, injected, prepared_mode, token):
        with TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            source = root / "source"
            shutil.copytree(SOURCE, source)
            custom = root / "harnesses" / token if explicit else None
            if custom:
                shutil.copytree(source / "reference", custom)
            definition, spec, files = author.validate(source)
            recipe = author.json_read(source / spec["reference"]["path"] / "harness.json")["execution"]["dockerfile"]
            builder = Mock(return_value=digest(f"custom-{token}"))
            output = root / "result"
            expected = spec["reference"]["expected"]
            loaded = digest(f"loaded-{token}")
            with (local_backend("arm64", loaded=loaded) as (engines, _, reference),
                  patch.object(checker, "score", return_value=expected) as score):
                prepared = None
                if prepared_mode:
                    prepared = root / "delivery"
                    prepared.mkdir()
                    archive = prepared / "reference.tar.gz"
                    archive.write_bytes(b"reference image fixture")
                    manifest = {**definition, "evaluator": {**definition["evaluator"], "image": digest(token)}}
                    previous = {"source_sha256": author.digest(files), "tools_sha256": "tools",
                                "payload_sha256": "payload", "environment": contract.environment(source, author),
                                "files": {archive.name: delivery.file_hash(archive)}, "dependencies": False}

                    def load_package(_delivery, package, _author):
                        shutil.copytree(source / "content", package)
                        return manifest

                    with (patch.object(delivery, "verified_delivery", return_value=(manifest, previous)),
                          patch.object(delivery, "extract", side_effect=load_package),
                          patch.object(delivery, "exported_image_id", return_value=digest(token))):
                        report = draft.run(author, source, prepared, output, custom,
                                           harness_builder=builder if injected else None)
                    evaluator = loaded
                else:
                    report = draft.run(author, source, prepared, output, custom,
                                       harness_builder=builder if injected else None)
                    evaluator = digest(f"source/{spec['dockerfile']}")

            self.assertTrue(report["passed"], report.get("error"))
            self.assertEqual(score.call_args.args[2], evaluator)
            if explicit and injected:
                builder.assert_called_once()
                engine, harness, dockerfile = builder.call_args.args
                self.assertIs(engine, engines[0])
                self.assertEqual(harness.name, "experiment-harness" if prepared_mode else ".experiment-harness")
                self.assertEqual(dockerfile, Path(recipe))
                image = builder.return_value
            else:
                builder.assert_not_called()
                if explicit:
                    name = "experiment-harness" if prepared_mode else ".experiment-harness"
                    image = digest(f"{name}/{recipe}")
                else:
                    image = loaded if prepared_mode else digest(f"{spec['reference']['path']}/{recipe}")
            self.assertEqual(report["harness_image"], image)
            self.assertEqual(reference.call_args.args[0].build(), image)

    @REGRESSION_TEST_SETTINGS
    @given(mode=st.sampled_from(("same", "wrong", "score-drift", "metadata-drift")),
           delta=st.integers(min_value=1, max_value=1000), token=TOKEN)
    def test_prb_015_repeatability_has_its_own_diagnostic(self, mode, delta, token):
        with TemporaryDirectory() as temporary:
            output = Path(temporary) / "result"
            _, spec, _ = author.validate(SOURCE)
            expected = spec["tests"][0]["expected"]
            first = {**expected, "metrics": {"detail": token}}
            second = first.copy()
            if mode == "wrong":
                first["score"] += delta
                second = first.copy()
            elif mode == "score-drift":
                second["score"] += delta
            elif mode == "metadata-drift":
                second["metrics"] = {"detail": token + " changed"}
            attempts = iter((first, second))
            baseline = passing_score(spec["reference"]["expected"])

            def score(*args):
                return next(attempts) if args[4].name == "valid" else baseline(*args)

            with local_backend("arm64"), patch.object(checker, "score", side_effect=score):
                report = checker.check(author, SOURCE, output, runtime="docker", local_only=True)
            self.assertEqual(author.json_read(output / "report.json", 4 * 1024**2), report)
            self.assertEqual(report["checks"][0]["attempts"], [first, second])
            self.assertEqual(report["repeatability"]["passed"], first == second)
            self.assertEqual(report["passed"], mode == "same")
            diagnosis = {"same": None, "wrong": "expectation_mismatch",
                         "score-drift": "repeatability_mismatch", "metadata-drift": "repeatability_mismatch"}
            self.assertEqual(report.get("failure_kind"), diagnosis[mode])

    @REGRESSION_TEST_SETTINGS
    @given(target=st.sampled_from((None, *ARCH, "other")), route=st.sampled_from(
        ("local", "selected", "delivery", "prepared")))
    def test_prb_018_target_round_trips_from_check_to_review(self, target, route):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            output = root / "check"
            _, spec, _ = author.validate(SOURCE)
            runtime = "selected" if route == "selected" else "docker"
            local = route == "local"
            prepared = root / "delivery" if route == "prepared" else None
            if target is None and not local:
                return
            with (local_backend(target if target in ARCH else "arm64") as (engines, _, _),
                  patch.object(checker, "selected_runtime", side_effect=AssertionError("No network")),
                  patch.object(checker, "score", side_effect=passing_score(spec["reference"]["expected"]))):
                report = checker.check(author, SOURCE, output, runtime=runtime, local_only=local,
                                       prepared=prepared, target_architecture=target)
            if target == "other" or not local:
                self.assertFalse(report["passed"])
                self.assertIn("--target-architecture", report["error"])
                self.assertEqual(engines, [])
                return
            self.assertTrue(report["passed"], report.get("error"))
            self.assertEqual(report["environment"]["requirements"]["architecture"], target or "arm64")
            args = review_args(SOURCE, output / "report.json")
            if target:
                self.assertEqual(args.count("--target-architecture"), 1)
                self.assertEqual(args[args.index("--target-architecture") + 1], target)
            else:
                self.assertNotIn("--target-architecture", args)

    @REGRESSION_TEST_SETTINGS
    @given(token=TOKEN, case=st.sampled_from(("valid", "url", "truncated", "manifest-path", "download-path")),
           wrong_url=st.one_of(st.none(), st.booleans(), st.integers(), st.lists(st.integers(), max_size=3)),
           bad_component=st.sampled_from(("", ".", "..", chr(92), chr(10), chr(13), ",")))
    def test_prb_032_bad_dependency_manifests_raise_authoring_errors(self, token, case, wrong_url, bad_component):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            name = f"{token}.json.gz"
            entry = {"path": f"{token}/item", "url": "https://fixtures.invalid/item", "sha256": "a" * 64}
            if case == "url":
                entry["url"] = wrong_url
            if case == "download-path":
                entry["path"] = f"{token}/{bad_component}/item"
            compressed = gzip.compress(json.dumps([entry]).encode())
            (root / name).write_bytes(compressed[:-1] if case == "truncated" else compressed)
            if case == "manifest-path":
                if bad_component in ("", ".", ".."):
                    name = f"{bad_component}/{name}"
                else:
                    name = f"{token}{bad_component}manifest.json.gz"
                    (root / name).write_bytes(compressed)
            recipe = {"downloads": [{"manifest": name}]}
            problems = {"url": "HTTPS URL strings", "truncated": "Invalid dependency manifest",
                        "manifest-path": "relative .json.gz", "download-path": "Invalid dependency download path"}
            if case == "valid":
                self.assertEqual(contract.dependency_downloads(recipe, root), [entry])
            else:
                with self.assertRaises(Exception) as error:
                    contract.dependency_downloads(recipe, root)
                self.assertIs(type(error.exception), ValueError)
                self.assertRegex(str(error.exception), problems[case])

    @REGRESSION_TEST_SETTINGS
    @given(parent=TOKEN, leaf=TOKEN, separator=st.sampled_from((" ", "'", " - ")))
    def test_prb_035_consensus_points_to_adjacent_prepare_script(self, parent, leaf, separator):
        pinning = load_script("consensus_pinned_source", ROOT / "beta/consensus-fast-full/pinned_source.py")
        with TemporaryDirectory() as temporary:
            root = Path(temporary) / parent / f"{leaf}{separator}draft"
            root.mkdir(parents=True)
            for name in ("upstream.lock.json", "develop.py"):
                shutil.copyfile(ROOT / "beta/consensus-fast-full" / name, root / name)
            with self.assertRaisesRegex(ValueError, "Upstream source is not prepared") as error:
                pinning.prepare(root)
            _, _, command = str(error.exception).partition(": python3 ")
            self.assertEqual(shlex.split("python3 " + command),
                             ["python3", str(root / "develop.py"), "--upstream", "/path/to/checkout", "prepare"])
            self.assertTrue((root / "develop.py").is_file())

    @REGRESSION_TEST_SETTINGS
    @given(kind=st.sampled_from(("integer", "number")),
           direction=st.sampled_from((None, "minimize", "maximize", "other", "")),
           numerator=st.integers(min_value=0, max_value=2**53 - 1))
    def test_prb_037_declared_score_direction_preserves_raw_score(self, kind, direction, numerator):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            document = {"version": 1, "score": {"kind": kind}}
            if direction is not None:
                document["score"]["direction"] = direction
            author.write_json(root / "environment.json", document)
            if direction in ("other", ""):
                with self.assertRaisesRegex(ValueError, "direction"):
                    contract.environment(root, author)
                return
            try:
                env = contract.environment(root, author)
            except ValueError as error:
                self.fail(str(error))
            self.assertEqual(env["score"]["kind"], kind)
            self.assertEqual(env["score"]["direction"], direction or "minimize")
            candidate = root / "candidate"
            candidate.mkdir()
            (candidate / "answer").write_text("sample")
            raw_score = numerator if kind == "integer" else numerator / 8
            expected = {"status": "evaluated", "score": raw_score}

            def run(_image, _command, mounts, workdir, **_kwargs):
                target = next(path for path, mount, _ in mounts if mount == workdir)
                if workdir == "/work":
                    (target / "submission").write_text("sample")
                else:
                    author.write_json(target / "result.json", expected)
                return 0, ""

            stage = root / "stage"
            try:
                grade = checker.score(author, Mock(run=run), digest("image"), {"build": ["build"], "score": ["score"]},
                                      candidate, stage, env)
            finally:
                frozen = stage / "candidate"
                if frozen.is_dir():
                    frozen.chmod(0o755)
            self.assertEqual(grade, expected)
            self.assertIs(type(grade["score"]), type(raw_score))

    @REGRESSION_TEST_SETTINGS
    @given(selected=st.sampled_from((("problems",), ("problems", "beta"), ("beta",))),
           child=st.sampled_from(("definition.json", "checks.json", "Dockerfile", "build.py", "score.py")))
    def test_prb_039_echo_source_is_only_in_beta(self, selected, child):
        sources = [path.parent for track in selected for path in (ROOT / track).glob("*/definition.json")
                   if author.json_read(path)["id"] == "echo.42"]
        expected = [ROOT / "beta/echo.42"] if "beta" in selected else []
        self.assertEqual(sources, expected)
        for source in sources:
            definition, _, files = author.validate(source)
            self.assertEqual(definition["id"], source.name)
            self.assertIn(child, files)

    @REGRESSION_TEST_SETTINGS
    @given(token=TOKEN, root_name=st.sampled_from(("beta", "problems", "examples")), duplicate=st.booleans())
    def test_prb_040_legacy_guide_resolves_an_immutable_source(self, token, root_name, duplicate):
        exporter = load_script("legacy_guide_exporter", ROOT / "script/export-client-guides.py")
        env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        with TemporaryDirectory() as temporary, patch.dict(os.environ, env, clear=True):
            root = Path(temporary)
            source = f"{root_name}/{token}/content/problem/authoring.json"
            snapshot = digest(token).removeprefix("sha256:")
            binding = {"id": token, "release": "v1", "snapshot": snapshot, "source": source}
            guide = {"schema_version": 1, "guidance": token}
            guide_path = root / source
            guide_path.parent.mkdir(parents=True)
            author.write_json(guide_path, guide)
            (root / "catalog").mkdir()
            author.write_json(root / "catalog/legacy-guides.json",
                              {"schema_version": 1, "packages": [binding] * (2 if duplicate else 1)})

            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.PIPE, text=True).strip()

            git("init", "--quiet", "--template=")
            git("add", "catalog", root_name)
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
                "-c", "core.hooksPath=/dev/null", "commit", "--quiet", "-m", "Test guide binding")
            before = hashlib.sha256(guide_path.read_bytes()).hexdigest()
            author.write_json(guide_path, {"guidance": "changed after commit"})
            if root_name == "examples" or duplicate:
                with self.assertRaisesRegex(ValueError, "Invalid historical guide binding"):
                    exporter.export(root, "HEAD")
                return
            try:
                result = exporter.export(root, "HEAD")
            except ValueError as error:
                self.fail(str(error))
            self.assertEqual(result["commit"], git("rev-parse", "HEAD"))
            self.assertEqual(result["files"][source], before)
            self.assertEqual(result["packages"],
                             [{"id": token, "release": "v1", "snapshot": snapshot, "authoring": guide}])

    @REGRESSION_TEST_SETTINGS
    @given(declared=st.sampled_from(ARCH), available=st.sampled_from(ARCH),
           timeout=st.integers(min_value=1, max_value=86400), dependencies=st.booleans())
    def test_prb_041_legacy_test_and_source_check_agree(self, declared, available, timeout, dependencies):
        with TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            source = root / "source"
            shutil.copytree(SOURCE, source)
            env = author.json_read(source / "environment.json")
            env["requirements"]["architecture"] = declared
            env["limits"]["harness"]["timeout_seconds"] = timeout
            if not dependencies:
                env.pop("dependencies")
            author.write_json(source / "environment.json", env)
            _, spec, _ = author.validate(source)
            expected = spec["reference"]["expected"]
            baseline = passing_score(expected)

            def score(*args):
                _, engine, *_ = args
                evidence = engine.output / "logs/protected-sample.json"
                evidence.parent.mkdir(exist_ok=True)
                author.write_json(evidence, {"score": expected["score"]})
                return baseline(*args)

            def legacy_docker(*args, **_kwargs):
                if args[:2] == ("image", "inspect"):
                    return json.dumps([{"Os": "linux", "Architecture": "arm64", "Id": digest("legacy")}])
                return ""

            requested = root / "legacy.json"
            with (local_backend(available) as (engines, fetch, harness),
                  patch.object(checker, "score", side_effect=score),
                  patch.object(author, "score_candidate", create=True,
                               side_effect=lambda *args: (baseline(None, None, *args[1:], None), "")),
                  patch.object(author, "docker", side_effect=legacy_docker),
                  patch.object(author, "run_command", return_value=(0, "")),
                  redirect_stderr(io.StringIO())):
                legacy = author.test_problem(source, requested)
                current = checker.check(author, source, root / "current", runtime="docker", local_only=True)
            self.assertEqual(legacy["passed"], current["passed"])
            self.assertEqual(legacy.get("failure_kind"), current.get("failure_kind"))
            self.assertEqual(legacy["checks"], current["checks"])
            self.assertEqual(legacy["environment"], current["environment"])
            self.assertEqual(legacy["passed"], declared == available)
            self.assertEqual(author.json_read(requested), legacy)
            retained = Path(legacy["delivery"])
            self.assertEqual(author.json_read(retained / "report.json")["checks"], current["checks"])
            if declared == available:
                self.assertEqual(len(engines), 2)
                self.assertEqual(fetch.call_count, 2 if dependencies else 0)
                self.assertEqual(len(harness.call_args_list), 4)
                self.assertTrue(all(args[0].seconds == timeout for args, _ in harness.call_args_list))
                self.assertEqual(len({args[4] for args, _ in harness.call_args_list}), 4)
                self.assertIn("missing-candidate", {case["name"] for case in legacy["checks"]})
                evidence, = legacy["stage_evidence"]
                self.assertEqual(root / evidence["path"], retained / "logs/protected-sample.json")
                self.assertEqual(evidence["sha256"], delivery.file_hash(root / evidence["path"]))
            else:
                self.assertEqual(legacy["failure_kind"], "unsupported_runtime")
                self.assertEqual(engines, [])
                fetch.assert_not_called()
                harness.assert_not_called()

    @REGRESSION_TEST_SETTINGS
    @given(first=TOKEN, second=TOKEN, name=TOKEN)
    def test_prb_043_local_review_command_moves_between_clones(self, first, second, name):
        with TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            relative_source = Path("beta") / (name + "'s draft")
            definition, _, files = author.validate(SOURCE)
            report = root / "report.json"
            author.write_json(report, {"kind": "problem-check", "local_only": True, "passed": True,
                                       "checks": [{"passed": True}], "source_sha256": author.digest(files),
                                       "tools_sha256": delivery.tools_hash(),
                                       "runtime": {"backend": "docker", "architecture": "arm64"}})
            commands = []
            for checkout in (root / ("first " + first), root / ("second " + second)):
                source = checkout / relative_source
                shutil.copytree(SOURCE, source)
                with patch.object(author, "ROOT", checkout):
                    args = review_args(source, report)
                    self.assertEqual(args[3], relative_source.as_posix(), definition["id"])
                    commands.append(args)
                    self.assertEqual(review_args(SOURCE, report)[3], str(SOURCE.resolve()))
            self.assertEqual(*commands)

    @REGRESSION_TEST_SETTINGS
    @given(bad=st.one_of(st.integers(min_value=-int(sys.float_info.max), max_value=-1),
                         st.floats(max_value=0, exclude_max=True, allow_infinity=False),
                         st.sampled_from((float("nan"), float("inf"), float("-inf"))),
                         st.booleans(), st.text(), st.none()))
    def test_prb_044_invalid_score_message_is_direction_neutral(self, bad):
        with self.assertRaises(author.CheckError) as error:
            author.expectation({"status": "evaluated", "score": bad})
        self.assertEqual(str(error.exception), "Scores must be finite, nonnegative numbers.")


class VerificationRegressionTests(unittest.TestCase):
    @REGRESSION_TEST_SETTINGS
    @given(token=TOKEN, containerd=st.booleans(), referrer=st.booleans(), matching=st.booleans())
    def test_prb_029_replays_checked_second_build(self, token, containerd, referrer, matching):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            verify = verification.Verification(root)
            verify.scratch = root / "scratch"
            verify.scratch.mkdir()
            verify.containerd_store = containerd
            builds = []
            config = digest(f"config-{token}")
            first_image = digest(f"built-{token}")
            loaded_image = digest(f"loaded-{token}")
            distinct_config = digest(f"other-{token}")
            index = {"manifests": [{"digest": digest(f"manifest-{token}")}]}
            if referrer:
                index["manifests"].append({"digest": digest(f"referrer-{token}"),
                                           "annotations": {"io.containerd.manifest.subject": first_image}})

            def add(archive, name, data):
                member = tarfile.TarInfo(name)
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))

            def build(_source, _recipe):
                builds.append("first-build")
                return first_image

            def export(image, _archive):
                builds.append("first-export")
                self.assertEqual(image, first_image)
                return config

            def load(_archive, expected):
                builds.append("first-load")
                self.assertEqual(expected, config)
                return loaded_image

            def check(name, _source, *, target=None, prepared=None):
                report = {"checks": [{"name": "echo", "attempts": [{"score": 1}]}],
                          "runtime": {"evaluator_image": config}, "files": {"package.tar": digest(token)}}
                directory = root / "echo-delivery"
                if name == "echo-delivery":
                    builds.append("second-build")
                    report["runtime"]["evaluator_image"] = config if matching else distinct_config
                    directory.mkdir()
                    image = io.BytesIO()
                    with tarfile.open(fileobj=image, mode="w:gz") as archive:
                        add(archive, "index.json", json.dumps(index).encode())
                    with tarfile.open(directory / "package.tar", "w") as archive:
                        add(archive, "evaluator.tar.gz", image.getvalue())
                if name == "echo-replay":
                    builds.append("replay")
                    self.assertEqual(prepared, directory)
                return report

            engine = Mock(logs=root / "echo-first-build/logs", build=build, load=load)
            with (patch.object(verification, "ROOT", root),
                  patch.object(checker, "DockerChecks", return_value=engine),
                  patch.object(delivery, "export_image", side_effect=export),
                  patch.object(verify, "check", side_effect=check),
                  patch.object(verify, "suite"),
                  patch.object(verify, "ecdsa_process_tests") as process_checks,
                  patch.object(verify, "sign_and_read"),
                  redirect_stdout(io.StringIO())):
                if not matching:
                    with self.assertRaisesRegex(verification.VerificationError, "different evaluator images"):
                        verify.drive(verify.scratch, "arm64", False)
                elif containerd and not referrer:
                    with self.assertRaisesRegex(verification.VerificationError, "lacks a top-level containerd referrer"):
                        verify.drive(verify.scratch, "arm64", False)
                else:
                    verify.drive(verify.scratch, "arm64", False)

            process_checks.assert_called_once_with("arm64")
            replayed = matching and (referrer or not containerd)
            self.assertEqual(builds, ["first-build", "first-export", "first-load", "second-build"]
                             + (["replay"] if replayed else []))
            self.assertEqual(verify.evidence["echo_first_build"]["evaluator_image"], config)
            self.assertEqual(verify.evidence["echo_first_build"]["loaded_evaluator_image"], loaded_image)
            self.assertEqual(verify.evidence.get("echo_rebuild_index"), index if containerd and matching else None)
            engine.close.assert_called_once_with()

    @REGRESSION_TEST_SETTINGS
    @given(store=st.sampled_from((None, [], STORE_STATUS)),
           offset=st.integers(min_value=-2, max_value=2), version_patch=st.integers(min_value=0, max_value=15),
           suffix=st.sampled_from(("", "-rc1", "+local")))
    def test_prb_030_doctor_checks_containerd_version_before_workload(self, store, offset, version_patch, suffix):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            verify = verification.Verification(root)
            major, minor = verification.MIN_CONTAINERD_DOCKER
            release = (major, minor + offset) if minor + offset >= 0 else (major - 1, 99)
            version = f"{release[0]}.{release[1]}.{version_patch}{suffix}"
            runtime = {"daemon_architecture": "arm64", "os": "linux", "engine_version": version}

            def command(name, _argv):
                return json.dumps(store) if name == "docker-driver-status" else "fixture"

            with (patch.object(verification.platform, "system", return_value="Darwin"),
                  patch.object(verification, "native_architecture", return_value="arm64"),
                  patch.object(verification, "fixture_base_image", return_value="fixture"),
                  patch.object(checker, "docker_runtime", return_value=runtime),
                  patch.object(verify, "must_run", side_effect=command) as run):
                unsupported = store == STORE_STATUS and offset < 0
                if unsupported:
                    with self.assertRaisesRegex(verification.VerificationError, "requires Docker Engine"):
                        verify.doctor(root)
                else:
                    self.assertEqual(verify.doctor(root), "arm64")
            commands = [entry.args[0] for entry in run.call_args_list]
            self.assertEqual("docker-arm64-preflight" in commands, not unsupported)
            self.assertEqual((root / "probe").exists(), not unsupported)
            self.assertEqual(verify.evidence["host"]["docker_driver_status"], store)
            self.assertEqual(verify.evidence["skips"].get("containerd-referrer"),
                             None if store == STORE_STATUS else
                             "The classic Docker image store does not export referrers.")

    @REGRESSION_TEST_SETTINGS
    @given(start=st.booleans(), end=st.booleans(), token=TOKEN,
           names=st.sets(st.sampled_from(("package.tar", "dependencies.tar.gz", "reference.tar.gz")), min_size=1))
    def test_prb_031_dirty_runs_fail_and_only_passes_discard_archives(self, start, end, token, names):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            status = f"?? changed-{token}\n"
            files = {name: hashlib.sha256(name.encode()).hexdigest() for name in sorted(names)}

            def run(verify, name, argv, *, env=None):
                verify.evidence["commands"].append({"argv": argv, "name": name})
                if name in ("git-toplevel-start", "git-toplevel-end"):
                    self.assertEqual(argv, [*verification.GIT_SAFE, "rev-parse", "--show-toplevel"])
                    return 0, f"{root}\n"
                if name in ("git-head-start", "git-head-end"):
                    self.assertEqual(argv, [*verification.GIT_SAFE, "rev-parse", "--verify", "HEAD^{commit}"])
                    head = "a" * 40
                    return 0, f"{head}\n"
                dirty = {"git-status-start": start, "git-status-end": end}[name]
                self.assertEqual(argv, [*verification.GIT_SAFE, "status", "--porcelain", "--untracked-files=all"])
                return 0, status if dirty else ""

            def doctor(verify, _scratch):
                verify.evidence["pins"] = {"problems_commit": "commit", "base_image": "image",
                                           "enchantment": "reader", "python": "python", "uv": "uv", "docker": "docker"}
                return "arm64"

            def drive(verify, _scratch, _arch, _prove):
                output = verify.directory / "check"
                output.mkdir()
                for name in files:
                    (output / name).write_text(name)
                (output / "keep.tar.gz").write_text(token)
                (output / "build.log").write_text(token)
                report = output / "report.json"
                author.write_json(report, {"files": files})
                verify.evidence["checks"]["check"] = {"report": verify.relative(report),
                                                       "logs": verify.relative(output / "build.log"), "files": files}

            with (patch.object(verification, "ROOT", root),
                  patch.object(sys, "argv", ["verify/problems.py"]),
                  patch.object(verification.Verification, "run", run),
                  patch.object(verification.Verification, "doctor", doctor),
                  patch.object(verification.Verification, "drive", drive),
                  patch.object(verification.Verification, "sweep_scoped_images"),
                  redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO())):
                rc = verification.main()

            latest = author.json_read(root / ".verify/evidence.json")
            retained, = (root / ".verify/runs").glob("run-*/evidence.json")
            self.assertEqual(author.json_read(retained), latest)
            self.assertEqual(rc, int(start or end))
            self.assertEqual(latest["passed"], not (start or end))
            expected_commands = ["git-toplevel-start", "git-status-start"]
            if not start:
                expected_commands.extend(["git-head-start", "git-toplevel-end", "git-status-end"])
                if not end:
                    expected_commands.append("git-head-end")
            self.assertEqual([invocation["name"] for invocation in latest["commands"]], expected_commands)
            if start or end:
                self.assertIn(f"clean checkout ({'start' if start else 'end'})", latest["error"])
                self.assertIn(status.strip(), latest["error"])
                self.assertNotIn("discarded_archives", latest)
            if start:
                self.assertEqual(latest["checks"], {})
            else:
                check = latest["checks"]["check"]
                self.assertEqual(check["files"], files)
                report_path = root / check["report"]
                self.assertEqual(author.json_read(report_path)["files"], files)
                self.assertEqual((root / check["logs"]).read_text(), token)
                self.assertEqual((report_path.parent / "keep.tar.gz").read_text(), token)
                remaining = {name for name in files if (report_path.parent / name).is_file()}
                self.assertEqual(remaining, names if end else set())
                if not end:
                    self.assertEqual(set(latest.get("discarded_archives", ())),
                                     {str((report_path.parent / name).relative_to(root)) for name in names})

    @REGRESSION_TEST_SETTINGS
    @given(case=st.sampled_from(("none", "optional", "wrong-test", "wrong-reason", "extra", "unidentified")),
           count=st.integers(min_value=5, max_value=2000), prepared=st.booleans(), qualified=st.booleans())
    def test_prb_034_records_only_the_authorized_consensus_skip(self, case, count, prepared, qualified):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            if prepared:
                (root / "beta/consensus-fast-full/content/problem/resources/upstream").mkdir(parents=True)
            verify = verification.Verification(root)
            reason = "Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare."
            method = "test_offline_draft_checks"
            suite = "test_consensus_fast_draft.ConsensusFastDraftTests"
            identity = f"{suite}.{method}"
            shown = identity if qualified else suite
            row = f"{method} ({shown}) ... skipped {reason!r}\n"
            rows, skipped = "", 0
            if case == "optional":
                rows, skipped = row, 1
            elif case == "wrong-test":
                rows, skipped = "test_other (tests.Other.test_other) ... skipped 'other'\n", 1
            elif case == "wrong-reason":
                rows, skipped = f"{method} ({shown}) ... skipped 'other'\n", 1
            elif case == "extra":
                rows, skipped = row + "test_other (tests.Other.test_other) ... skipped 'other'\n", 2
            elif case == "unidentified":
                rows, skipped = row, 2
            status = f"OK (skipped={skipped})" if skipped else "OK"
            log = f"{rows}Ran {count} tests in 0.1s\n\n{status}\n"
            with (patch.object(verification, "ROOT", root),
                  patch.object(verify, "must_run", return_value=log)):
                if case == "none" or (case == "optional" and not prepared):
                    try:
                        verify.suite(root / "protected")
                    except verification.VerificationError as error:
                        self.fail(str(error))
                    self.assertEqual(verify.evidence["counts"]["unit_tests"], count)
                    self.assertEqual(verify.evidence["counts"]["unit_tests_skipped"], skipped)
                    self.assertEqual(verify.evidence["skips"], {identity: reason} if skipped else {})
                else:
                    with self.assertRaises(verification.VerificationError):
                        verify.suite(root / "protected")

    @REGRESSION_TEST_SETTINGS
    @given(host=st.sampled_from(ARCH), target=st.sampled_from(ARCH), token=TOKEN)
    def test_prb_038_portable_echo_builds_and_replays_arm64(self, host, target, token):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            verify = verification.Verification(root)
            verify.scratch = root / "scratch"
            verify.scratch.mkdir()
            config = digest(token)
            source = root / "echo"
            shutil.copytree(ROOT / "beta/echo.42", source)
            selected = author.json_read(source / "environment.json")
            self.assertCountEqual(selected["requirements"]["architecture"], ARCH)
            report = {"passed": True, "checks": [], "files": {}}
            builds = []

            def run(name, argv, *, env):
                chosen = target if name == "local-echo" else "arm64"
                self.assertEqual(env.get("DOCKER_DEFAULT_PLATFORM", f"linux/{host}"), f"linux/{chosen}")
                if name == "local-echo":
                    self.assertEqual(argv[argv.index("--target-architecture") + 1], target)
                    self.assertIn("--local-only", argv)
                else:
                    self.assertNotIn("--target-architecture", argv)
                if name == "replay-echo":
                    self.assertEqual(argv[argv.index("--prepared") + 1], root / "echo-delivery")
                output = Path(argv[argv.index("--output") + 1])
                output.mkdir()
                runtime = {"architecture": chosen, "execution_mode": "native" if host == chosen else "emulated",
                           "evaluator_image": config}
                author.write_json(output / "report.json", {**report, "runtime": runtime})
                if name == "echo-delivery":
                    builds.append(chosen)
                return 0, ""

            def make_engine(_author, env, output):
                self.assertEqual(env["requirements"]["architecture"], "arm64")
                builds.append(env["requirements"]["architecture"])
                return Mock(logs=output / "logs", build=Mock(return_value=digest("local")),
                            load=Mock(return_value=digest("loaded")))

            with (patch.object(verification, "ROOT", root),
                  patch.object(verification, "ECHO", source),
                  patch.object(verification, "native_architecture", return_value=host),
                  patch.object(verify, "run", side_effect=run),
                  patch.object(verify, "sweep_scoped_images"),
                  patch.object(checker, "DockerChecks", side_effect=make_engine),
                  patch.object(delivery, "export_image", return_value=config),
                  redirect_stdout(io.StringIO())):
                self.assertEqual(verify.check("local-echo", source, target=target)["runtime"]["architecture"], target)
                self.assertEqual(verify.check_rebuilt_echo()["runtime"]["evaluator_image"], config)
                self.assertEqual(verify.check("replay-echo", source, prepared=root / "echo-delivery")["runtime"]["architecture"],
                                 "arm64")
            self.assertEqual(builds, ["arm64", "arm64"])
