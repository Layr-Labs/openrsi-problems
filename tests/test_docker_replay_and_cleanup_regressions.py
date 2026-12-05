"""Regressions for Docker replay and cleanup with an inert Docker CLI."""

from contextlib import ExitStack, contextmanager, redirect_stderr, redirect_stdout
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import MagicMock, Mock, call, patch

from hypothesis import given, settings, strategies as st
from hypothesis.configuration import set_hypothesis_home_dir, storage_directory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))

import draft_run as draft
import problem as author
import problem_check as checker
import problem_delivery as delivery
from verify import problems as verification

SOURCE = ROOT / "examples/addition-chain"
STORE_STATUS = [["driver-type", "io.containerd.snapshotter.v1"]]
TOKEN = st.text(alphabet="abcdefghijklmnopqrstuvwxyz0123456789", min_size=1, max_size=12)
EXIT = st.integers(min_value=1, max_value=125)
FLAG = st.booleans()
REGRESSION_SETTINGS = settings(derandomize=True, deadline=None, max_examples=50)


def setUpModule():
    previous = storage_directory(intent_to_write=False)
    scratch = TemporaryDirectory(prefix="openrsi-hypothesis-")
    unittest.addModuleCleanup(scratch.cleanup)
    unittest.addModuleCleanup(set_hypothesis_home_dir, previous)
    set_hypothesis_home_dir(scratch.name)


def digest(value):
    return "sha256:" + hashlib.sha256(value.encode()).hexdigest()


def engine_at(root):
    return checker.DockerChecks(author, checker.environment(SOURCE, author), root)


def fake_runtime():
    return {"backend": "docker", "os": "linux", "architecture": "arm64",
            "capabilities": checker.CAPABILITIES, "memory_mib": 32768,
            "cpus": 16, "local_free_disk_mib": 65536}


def expected_grades():
    _, spec, _ = author.validate(SOURCE)
    grades = {case["name"]: case["expected"] for case in spec["tests"]}
    grades["reference-harness"] = spec["reference"]["expected"]
    grades["missing-candidate"] = {"status": "invalid"}
    return grades


def image_metadata(config, *, schema="anonymous"):
    entries = {"manifest.json": b"[{}]"}

    def blob(document):
        raw = json.dumps(document)
        identity = digest(raw)
        entries["blobs/sha256/" + identity.removeprefix("sha256:")] = raw.encode()
        return identity

    image = blob({"config": {"digest": config}})
    descriptor = {"digest": image}
    if schema == "unknown-field":
        descriptor["note"] = "unused"
    if schema == "named":
        descriptor["annotations"] = {"io.containerd.image.name": "sample"}
    attestation_config = blob({"os": "unknown", "architecture": "unknown"})
    attestation = blob({"config": {"digest": attestation_config}})
    subject = digest("unrelated") if schema == "unrelated-subject" else image
    entries["index.json"] = json.dumps({"manifests": [
        descriptor,
        {"digest": attestation, "annotations": {"io.containerd.manifest.subject": subject}},
    ]}).encode()
    return entries, image


def loaded_lines(*identities):
    return "\n".join(f"Loaded image ID: {identity}" for identity in identities)


@contextmanager
def prepared_replay(root, nonce, *, containerd, bad_role=None, rejection=None):
    roles = ("evaluator", "reference", "dependencies")
    signed = {role: digest(f"{role}-config-{nonce}") for role in roles}
    archives = {}
    loaded = {}
    for role in roles:
        config = digest("different-config") if role == bad_role and rejection == "config" else signed[role]
        archives[role], image = image_metadata(config)
        loaded[role] = image if containerd else signed[role]

    prepared = root / "delivery"
    prepared.mkdir()
    files = {}
    for role in ("reference", "dependencies"):
        name = f"{role}.tar.gz"
        (prepared / name).write_text(role)
        files[name] = delivery.file_hash(prepared / name)
    manifest = {"evaluator": {"image": signed["evaluator"]}, "archive": {"sha256": "payload"}}
    previous = {"source_sha256": author.digest(author.source_files(SOURCE)), "tools_sha256": "tools",
                "payload_sha256": "payload", "environment": checker.environment(SOURCE, author),
                "files": files, "dependencies": True}
    events = []

    def docker(command, *args, **kwargs):
        if command == "info":
            return json.dumps(STORE_STATUS if containerd else [])
        if command == "load":
            role = Path(args[1]).name.removesuffix(".tar.gz")
            events.append(("load", role))
            if role == bad_role:
                if rejection == "empty":
                    return ""
                if rejection == "multiple":
                    return loaded_lines(loaded[role], loaded[role])
                if rejection == "unrelated":
                    return loaded_lines(digest("unreported"))
            return loaded_lines(loaded[role])
        if command == "image" and args[0] == "tag":
            events.append(("tag", args[1]))
            return ""
        raise AssertionError((command, args, kwargs))

    with (patch.object(checker, "docker_runtime", return_value=fake_runtime()),
          patch.object(delivery, "verified_delivery", return_value=(manifest, previous)),
          patch.object(delivery, "extract", return_value=manifest),
          patch.object(delivery, "exported_image_id",
                       side_effect=lambda path: signed[path.name.removesuffix(".tar.gz")]),
          patch.object(delivery, "docker_export_metadata",
                       side_effect=lambda path: context_reader(archives[path.name.removesuffix(".tar.gz")])),
          patch.object(author, "docker", side_effect=docker),
          patch.object(author, "run_command", return_value=(0, "")),
          redirect_stdout(io.StringIO())):
        yield prepared, signed, loaded, events


@contextmanager
def context_reader(entries):
    yield entries.__getitem__


def reference_candidate(engine, folder, definition, reference, stage):
    return folder / "tests/valid", engine.build(), ""


def fake_members(records):
    archive = MagicMock()
    members = []
    for name, contents in records:
        member = tarfile.TarInfo(name)
        member.size = len(contents)
        members.append(member)
    raw = dict(records)
    archive.__enter__.return_value = archive
    archive.__iter__.return_value = iter(members)
    archive.extractfile.side_effect = lambda member: io.BytesIO(raw[member.name])
    return archive


class DockerReplayRegressions(unittest.TestCase):
    @REGRESSION_SETTINGS
    @given(containerd=FLAG, nonce=TOKEN)
    def test_prb_005_replay_grades_with_loaded_id(self, containerd, nonce):
        expected = expected_grades()

        def grade(api, engine, image, policy, candidate, trial, env):
            return expected[trial.parent.parent.name]

        with TemporaryDirectory() as directory:
            root = Path(directory)
            with (prepared_replay(root, nonce, containerd=containerd) as (prepared, signed, loaded, _),
                  patch.object(checker, "score", side_effect=grade) as score,
                  patch.object(author, "reference_candidate", side_effect=reference_candidate) as reference):
                report = checker.check(author, SOURCE, root / "result", runtime="docker", prepared=prepared)
            self.assertTrue(report["passed"], report.get("error"))
            self.assertEqual({entry.args[2] for entry in score.call_args_list}, {loaded["evaluator"]})
            self.assertEqual({entry.args[0].build() for entry in reference.call_args_list}, {loaded["reference"]})
            for role in ("evaluator", "reference"):
                self.assertEqual(report["runtime"][f"{role}_image"], signed[role])
                self.assertEqual(report["runtime"][f"loaded_{role}_image"], loaded[role])

    @REGRESSION_SETTINGS
    @given(role=st.sampled_from(("evaluator", "reference", "dependencies")),
           rejection=st.sampled_from((None, "config", "empty", "multiple", "unrelated")), nonce=TOKEN)
    def test_prb_006_prepared_roles_require_validated_identity(self, role, rejection, nonce):
        grade = {"status": "evaluated", "score": 1}
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with (prepared_replay(root, nonce, containerd=True, bad_role=role, rejection=rejection)
                  as (prepared, _, loaded, events),
                  patch.object(checker, "score", return_value=grade) as score,
                  patch.object(author, "reference_candidate", side_effect=reference_candidate) as reference):
                custom = SOURCE / "reference" if role == "dependencies" else None
                build = Mock(return_value=loaded["reference"])
                report = draft.run(author, SOURCE, prepared, root / "result", custom, harness_builder=build)

        second_role = "dependencies" if custom else "reference"
        expected_loads = ["evaluator", second_role]
        if rejection:
            expected_loads = expected_loads[:expected_loads.index(role) + (rejection != "config")]
        self.assertEqual([image_role for operation, image_role in events if operation == "load"], expected_loads)
        if rejection:
            self.assertFalse(report["passed"])
            self.assertIn("expected config digest" if rejection == "config" else "unexpected image identity",
                          report["error"])
            score.assert_not_called()
            reference.assert_not_called()
            build.assert_not_called()
            self.assertFalse(any(operation == "tag" for operation, _ in events))
        else:
            self.assertTrue(report["passed"], report.get("error"))
            self.assertEqual(report["result"], grade)
            self.assertEqual(score.call_args.args[2], loaded["evaluator"])
            self.assertEqual(reference.call_args.args[0].build(), loaded["reference"])
            self.assertEqual(events[-1], ("tag", loaded["dependencies"]) if custom else ("load", "reference"))
            self.assertEqual(build.call_count, int(bool(custom)))

    @REGRESSION_SETTINGS
    @given(schema=st.sampled_from(("anonymous", "unknown-field", "named", "unrelated-subject")), nonce=TOKEN)
    def test_prb_007_only_valid_anonymous_metadata_can_load(self, schema, nonce):
        config = digest(nonce)
        metadata, image = image_metadata(config, schema=schema)
        with (TemporaryDirectory() as directory,
              patch.object(delivery, "docker_export_metadata", return_value=context_reader(metadata)),
              patch.object(author, "docker", side_effect=[json.dumps(STORE_STATUS), loaded_lines(image)]) as docker):
            engine = engine_at(Path(directory))
            if schema == "anonymous":
                self.assertEqual(engine.load(Path("unused.tar.gz"), config), image)
                self.assertEqual([item.args[0] for item in docker.call_args_list], ["info", "load"])
            else:
                message = {"unknown-field": "Unknown key", "named": "must not contain image tags",
                           "unrelated-subject": "Invalid Docker export attestation"}[schema]
                with self.assertRaisesRegex(ValueError, message):
                    engine.load(Path("unused.tar.gz"), config)
                docker.assert_not_called()

    @REGRESSION_SETTINGS
    @given(name=TOKEN, shape=st.sampled_from(("regular", "directory", "duplicate", "noncanonical", "extension")))
    def test_prb_008_preflight_rejects_invalid_member_records(self, name, shape):
        types = {"directory": tarfile.DIRTYPE, "extension": tarfile.XHDTYPE}
        member = delivery.DockerExportMember(name if shape != "noncanonical" else f"./{name}")
        member.type = types.get(shape, tarfile.REGTYPE)
        source = SimpleNamespace(fileobj=io.BytesIO(bytes(tarfile.BLOCKSIZE)), encoding="utf-8", errors="strict")
        archive = fake_members([("manifest.json", b"[{}]")])

        def header_records(tarinfo):
            yield next(archive_records)
            if tarinfo is not tarfile.TarInfo:
                yield tarinfo.fromtarfile(source)
            elif shape != "extension":
                yield member
            if shape == "duplicate":
                yield member

        archive_records = iter(archive)

        def read_members(*, fileobj, mode, tarinfo=tarfile.TarInfo):
            archive.__iter__.side_effect = lambda: header_records(tarinfo)
            return archive

        config = digest(name)
        with (TemporaryDirectory() as directory, patch.object(tarfile, "open", side_effect=read_members),
              patch.object(delivery.gzip, "open", return_value=io.BytesIO()),
              patch.object(delivery.DockerExportMember, "frombuf", return_value=member),
              patch.object(member, "_proc_member", return_value=member, create=True),
              patch.object(author, "docker", side_effect=["[]", loaded_lines(config)]) as docker):
            engine = engine_at(Path(directory))
            if shape in ("regular", "directory"):
                self.assertEqual(engine.load(Path("unused.tar.gz"), config), config)
                self.assertEqual([item.args[0] for item in docker.call_args_list], ["info", "load"])
            else:
                with self.assertRaisesRegex(ValueError, "Unsupported|Duplicate"):
                    engine.load(Path("unused.tar.gz"), config)
                docker.assert_not_called()

    @REGRESSION_SETTINGS
    @given(containerd=FLAG, reply=st.sampled_from(("config", "manifest", "index", "unknown")), nonce=TOKEN)
    def test_prb_009_loaded_ids_are_store_specific(self, containerd, reply, nonce):
        ids = {kind: digest(f"{kind}-{nonce}") for kind in ("config", "manifest", "index", "unknown")}
        expected = {"manifest", "index"} if containerd else {"config"}
        with (TemporaryDirectory() as directory,
              patch.object(delivery, "exported_image_load_ids", return_value=set(ids.values()) - {ids["unknown"]}),
              patch.object(author, "docker", side_effect=[
                  json.dumps(STORE_STATUS if containerd else []), loaded_lines(ids[reply])])):
            engine = engine_at(Path(directory))
            if reply in expected:
                self.assertEqual(engine.load(Path("unused.tar.gz"), ids["config"]), ids[reply])
            else:
                with self.assertRaisesRegex(ValueError, "unexpected image identity"):
                    engine.load(Path("unused.tar.gz"), ids["config"])

    @REGRESSION_SETTINGS
    @given(containerd=FLAG, has_manifest=FLAG, nonce=TOKEN)
    def test_prb_010_identity_preflight_precedes_load(self, containerd, has_manifest, nonce):
        config, image = digest("config-" + nonce), digest("image-" + nonce)
        expected = image if containerd else config
        ids = {config, image} if has_manifest else {config}
        with (TemporaryDirectory() as directory,
              patch.object(delivery, "exported_image_load_ids", return_value=ids),
              patch.object(author, "docker", side_effect=[
                  json.dumps(STORE_STATUS if containerd else []), loaded_lines(expected)]) as docker):
            engine = engine_at(Path(directory))
            if containerd and not has_manifest:
                with self.assertRaisesRegex(ValueError, "no acceptable image identity"):
                    engine.load(Path("unused.tar.gz"), config)
                self.assertEqual([item.args[0] for item in docker.call_args_list], ["info"])
            else:
                self.assertEqual(engine.load(Path("unused.tar.gz"), config), expected)
                self.assertEqual([item.args[0] for item in docker.call_args_list], ["info", "load"])

    @REGRESSION_SETTINGS
    @given(trailer=st.sampled_from(("intact", "truncated", "checksum")), padding=st.integers(65536, 70000))
    def test_prb_011_archive_requires_a_valid_gzip_trailer(self, trailer, padding):
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w") as archive:
            entry = tarfile.TarInfo("manifest.json")
            contents = b"[{}]"
            entry.size = len(contents)
            archive.addfile(entry, io.BytesIO(contents))
        compressed = bytearray(gzip.compress(raw.getvalue() + bytes(padding)))
        if trailer == "intact":
            with delivery.docker_export_metadata(io.BytesIO(compressed)) as read:
                self.assertEqual(read("manifest.json"), contents)
        else:
            if trailer == "truncated":
                del compressed[-1:]
            else:
                compressed[-8] ^= 1
            with self.assertRaisesRegex(ValueError, "Could not read Docker export archive"):
                with delivery.docker_export_metadata(io.BytesIO(compressed)):
                    pass

    @REGRESSION_SETTINGS
    @given(lengths=st.lists(st.integers(1, 80), min_size=2, max_size=6))
    def test_prb_012_metadata_cap_applies_to_the_total(self, lengths):
        records = [("manifest.json", b"[{}]")]
        records += [("blobs/sha256/" + digest(str(index)).removeprefix("sha256:"),
                     b'{"value":"' + b"x" * size + b'"}') for index, size in enumerate(lengths)]
        total = sum(len(raw) for _, raw in records)
        for cap in (total, total - 1):
            with (patch.object(delivery, "MAX_DOCKER_METADATA", cap),
                  patch.object(delivery.gzip, "open", return_value=io.BytesIO()),
                  patch.object(tarfile, "open", return_value=fake_members(records))):
                if cap == total:
                    with delivery.docker_export_metadata(None) as read:
                        self.assertEqual({name: read(name) for name, _ in records}, dict(records))
                else:
                    with self.assertRaisesRegex(ValueError, "exceeds the total size limit"):
                        with delivery.docker_export_metadata(None):
                            pass

    @REGRESSION_SETTINGS
    @given(layers=st.lists(st.integers(1, 1024), min_size=1, max_size=5))
    def test_prb_013_layer_bytes_do_not_use_metadata_budget(self, layers):
        metadata = [("manifest.json", b"[{}]"), ("index.json", b'{"manifests":[]}')]
        total = sum(len(raw) for _, raw in metadata)
        blobs = [("blobs/sha256/" + digest(str(index)).removeprefix("sha256:"), b"x" * size)
                 for index, size in enumerate(layers)]
        with (patch.object(delivery, "MAX_DOCKER_METADATA", total),
              patch.object(delivery.gzip, "open", return_value=io.BytesIO()),
              patch.object(tarfile, "open", return_value=fake_members(metadata + blobs)),
              delivery.docker_export_metadata(None) as read):
            self.assertEqual({name: read(name) for name, _ in metadata}, dict(metadata))


class DockerRuntimeRegressions(unittest.TestCase):
    @REGRESSION_SETTINGS
    @given(protected=FLAG, code=EXIT, prefix_size=st.integers(0, 5000), diagnostic=TOKEN)
    def test_prb_014_scorer_failure_keeps_bounded_log(self, protected, code, prefix_size, diagnostic):
        definition, _, _ = author.validate(SOURCE)
        env = checker.environment(SOURCE, author)
        env["protected_stages"] = protected
        log = "x" * prefix_size + diagnostic

        def run(image, argv, mounts, workdir, *args, **kwargs):
            if workdir == "/work":
                (mounts[1][0] / "submission").write_text("candidate")
                return 0, ""
            return code, log

        broker = SimpleNamespace(mounts=[], environment={}, failure=None)
        with (TemporaryDirectory() as directory,
              patch("protected_stages.Broker") as factory):
            factory.return_value.__enter__.return_value = broker
            with self.assertRaises(ValueError) as error:
                checker.score(author, SimpleNamespace(run=run), "evaluator", definition["evaluator"],
                              SOURCE / "tests/valid", Path(directory) / "stage", env)
        message, _, tail = str(error.exception).partition("\n")
        self.assertIn(f"Trusted scorer failed (exit {code})", message)
        self.assertEqual(tail, log[-4000:])
        self.assertEqual(factory.call_count, int(protected))

    @REGRESSION_SETTINGS
    @given(crash=FLAG, removal_fails=FLAG, nonce=TOKEN)
    def test_prb_016_check_keeps_primary_failure_and_cleanup_evidence(self, crash, removal_fails, nonce):
        expected = expected_grades()
        score_error, cleanup_error = f"scorer {nonce}", f"cleanup {nonce}"

        def grade(api, engine, image, policy, candidate, trial, env):
            if crash:
                raise ValueError(score_error)
            return expected[trial.parent.parent.name]

        def remove(args):
            self.assertEqual(args[:4], ["docker", "image", "rm", "--no-prune"])
            return (1, cleanup_error) if removal_fails else (0, "")

        def build(api, engine, snapshot, checks, **kwargs):
            engine.tags.append("evaluator")
            return {"evaluator": "evaluator", "reference": "reference"}

        with (TemporaryDirectory() as directory,
              patch.object(checker, "docker_runtime", return_value=fake_runtime()),
              patch.object(checker.local_execution, "build", side_effect=build),
              patch.object(checker, "score", side_effect=grade),
              patch.object(author, "reference_candidate", side_effect=reference_candidate),
              patch.object(author, "run_command", side_effect=remove) as cleanup,
              redirect_stdout(io.StringIO())):
            output = Path(directory) / "result"
            report = checker.check(author, SOURCE, output, runtime="docker", local_only=True)
            self.assertEqual(author.json_read(output / "report.json"), report)

        cleanup.assert_called_once()
        self.assertEqual(report["passed"], not (crash or removal_fails))
        cleanup_message = "Docker image cleanup failed: " + cleanup_error
        self.assertEqual(report.get("cleanup_error"), cleanup_message if removal_fails else None)
        self.assertEqual(report.get("error"), score_error if crash else cleanup_message if removal_fails else None)
        reason = "infrastructure_failure" if crash else "cleanup_failure" if removal_fails else None
        self.assertEqual(report.get("failure_kind"), reason)

    @REGRESSION_SETTINGS
    @given(prepared_mode=FLAG, removal_fails=FLAG, outcome=st.sampled_from(("evaluated", "invalid", "failure")),
           value=st.integers(0, 10000), nonce=TOKEN)
    def test_prb_017_draft_keeps_outcome_when_image_cleanup_fails(
            self, prepared_mode, removal_fails, outcome, value, nonce):
        grade = {"status": "evaluated", "score": value} if outcome == "evaluated" else {"status": "invalid"}
        failure = f"evaluation {nonce}"
        cleanup = f"removal {nonce}"
        with TemporaryDirectory() as directory, ExitStack() as stack:
            root = Path(directory)
            prepared, signed, _, _ = stack.enter_context(prepared_replay(root, nonce, containerd=False))
            engine = stack.enter_context(patch.object(checker, "DockerChecks")).return_value
            engine.load.side_effect = lambda path, config: config
            engine.close.side_effect = ValueError(cleanup) if removal_fails else None
            if not prepared_mode:
                prepared = None
                stack.enter_context(patch.object(checker.local_execution, "build", return_value=signed))
            stack.enter_context(patch.object(author, "reference_candidate", side_effect=reference_candidate))
            stack.enter_context(patch.object(checker, "score", return_value=grade,
                                            side_effect=ValueError(failure) if outcome == "failure" else None))
            output = root / "result"
            report = draft.run(author, SOURCE, prepared, output)
            self.assertEqual(author.json_read(output / "report.json"), report)
        engine.close.assert_called_once()
        self.assertEqual(report["passed"], outcome == "evaluated")
        self.assertEqual(report.get("completed", False), outcome != "failure")
        self.assertEqual(report.get("result"), None if outcome == "failure" else grade)
        self.assertEqual(report.get("error"), failure if outcome == "failure" else None)
        self.assertEqual(report.get("failure_kind"), "execution_failure" if outcome == "failure" else None)
        self.assertEqual(report.get("cleanup_error"), cleanup if removal_fails else None)

    @REGRESSION_SETTINGS
    @given(owners=st.lists(FLAG, min_size=1, max_size=4), label=TOKEN)
    def test_prb_019_scratch_cleanup_recovers_foreign_directories(self, owners, label):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            engine = engine_at(root)
            engine.scratch_image = "stage-image"
            scratch = root / "scratch"
            holder = scratch / "workspace"
            holder.mkdir(parents=True)
            sentinel = root / "sentinel"
            sentinel.mkdir()
            link = scratch / "link"
            link.symlink_to(sentinel, target_is_directory=True)
            foreign = set()
            for index, is_foreign in enumerate(owners):
                child = holder / f"{label}-{index}"
                child.mkdir()
                if is_foreign:
                    foreign.add(child)
            holder.chmod(0o555)
            original_lstat = Path.lstat

            def lstat(path, *args, **kwargs):
                info = original_lstat(path, *args, **kwargs)
                if path == link or path in foreign:
                    return SimpleNamespace(st_uid=os.getuid() + 1, st_mode=info.st_mode)
                return info

            with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
                  patch.object(engine, "create", return_value="helper") as create,
                  patch.object(author, "docker") as docker,
                  patch.object(checker.subprocess, "run") as copy,
                  patch.object(Path, "lstat", lstat)):
                temporary.return_value.name = str(scratch)
                temporary.return_value.cleanup.side_effect = PermissionError("container-owned scratch")
                with checker.docker_scratch("test-", lambda: engine) as stage:
                    self.assertEqual(stage, scratch)
            self.assertFalse(scratch.exists())
            self.assertTrue(sentinel.is_dir())
            self.assertEqual(create.call_count, bool(foreign))
            self.assertEqual(docker.call_args_list, [call("rm", "helper", timeout=15)] if foreign else [])
            copied = set()
            for command in copy.call_args_list:
                self.assertEqual(command.args[0], ["docker", "cp", "-a", "-", "helper:/cleanup/workspace"])
                with tarfile.open(fileobj=io.BytesIO(command.kwargs["input"])) as archive:
                    member, = archive.getmembers()
                self.assertTrue(member.isdir())
                self.assertEqual((member.mode, member.uid, member.gid), (0o700, os.getuid(), os.getgid()))
                copied.add(holder / member.name)
            self.assertEqual(copy.call_count, len(foreign))
            self.assertEqual(copied, foreign)

    @REGRESSION_SETTINGS
    @given(primary_fails=FLAG, reclaim_fails=FLAG, nonce=TOKEN)
    def test_prb_020_scratch_cleanup_preserves_primary_failure(self, primary_fails, reclaim_fails, nonce):
        primary = ValueError("evaluation " + nonce)
        secondary = ValueError("reclaim " + nonce)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            scratch = root / "scratch"
            scratch.mkdir()
            engine = engine_at(root)
            engine.scratch_image = "stage-image"
            with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
                  patch.object(engine, "reclaim_scratch", side_effect=secondary if reclaim_fails else None) as reclaim):
                temporary.return_value.name = str(scratch)
                temporary.return_value.cleanup.side_effect = PermissionError("initial scratch cleanup")
                expected = primary if primary_fails else secondary if reclaim_fails else None
                with ExitStack() as capture:
                    error = capture.enter_context(self.assertRaises(ValueError)) if expected else None
                    with checker.docker_scratch("test-", lambda: engine):
                        if primary_fails:
                            raise primary
                if error:
                    self.assertIs(error.exception, expected)
                self.assertEqual(scratch.exists(), reclaim_fails)
                reclaim.assert_called_once_with(scratch)
            logs = [path.read_text() for path in engine.logs.glob("*-cleanup.log")]
            self.assertEqual(logs, [str(secondary)] if primary_fails and reclaim_fails else [])

            with (patch.object(verification.tempfile, "TemporaryDirectory") as temporary,
                  patch.object(verification, "ROOT", root),
                  patch.object(sys, "argv", ["verify/problems.py"]),
                  patch.object(verification.Verification, "clean_tree"),
                  patch.object(verification.Verification, "doctor", stub_doctor),
                  patch.object(verification.Verification, "drive", side_effect=primary if primary_fails else None),
                  patch.object(verification.Verification, "sweep_scoped_images"),
                  redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO())):
                temporary.return_value.name = str(scratch)
                temporary.return_value.cleanup.side_effect = OSError(str(secondary)) if reclaim_fails else None
                self.assertEqual(verification.main(), int(primary_fails or reclaim_fails))
            evidence = author.json_read(root / ".verify/evidence.json")
            self.assertEqual(evidence.get("error"), str(expected) if expected else None)
            self.assertEqual(evidence.get("cleanup_error"), str(secondary) if primary_fails and reclaim_fails else None)

    @REGRESSION_SETTINGS
    @given(foreign=FLAG, mode=st.sampled_from((0o500, 0o555, 0o700, 0o755)),
           copy_result=st.sampled_from(("ok", "failed", "timeout")), diagnostic=TOKEN)
    def test_prb_021_repairs_host_modes_and_retains_docker_copy_reason(self, foreign, mode, copy_result, diagnostic):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            engine = engine_at(root)
            scratch = root / "scratch"
            child = scratch / "workspace"
            child.mkdir(parents=True)
            child.chmod(mode)
            original_lstat = Path.lstat

            def lstat(path, *args, **kwargs):
                info = original_lstat(path, *args, **kwargs)
                if path == child and foreign:
                    return SimpleNamespace(st_uid=os.getuid() + 1, st_mode=info.st_mode)
                return info

            stderr = ("daemon: " + diagnostic).encode()
            failures = {"failed": subprocess.CalledProcessError(1, ["docker", "cp"], stderr=stderr),
                        "timeout": subprocess.TimeoutExpired(["docker", "cp"], 15, stderr=stderr)}
            failure = failures.get(copy_result)
            with (patch.object(Path, "lstat", lstat),
                  patch.object(engine, "create", return_value="helper") as create,
                  patch.object(author, "docker") as docker,
                  patch.object(checker.subprocess, "run", side_effect=failure) as copy):
                if foreign and failure:
                    with self.assertRaises(ValueError) as error:
                        engine.reclaim_scratch(scratch)
                    self.assertIn(stderr.decode(), str(error.exception))
                    self.assertIs(error.exception.__cause__, failure)
                else:
                    engine.reclaim_scratch(scratch)
            self.assertEqual((create.call_count, copy.call_count, docker.call_count), (int(foreign),) * 3)
            if not foreign:
                self.assertEqual(stat.S_IMODE(child.stat().st_mode), mode if mode & 0o700 == 0o700 else 0o700)

    @REGRESSION_SETTINGS
    @given(logs=st.sampled_from(("present", "already-missing", "removed-during-cleanup")), nonce=TOKEN)
    def test_prb_022_reclaim_logs_survive_partial_scratch_deletion(self, logs, nonce):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            engine = engine_at(root)
            engine.scratch_image = "stage-image"
            scratch = root / f"scratch-{nonce}"
            scratch.mkdir()
            if logs == "already-missing":
                engine.logs.rmdir()

            def partial_cleanup():
                if logs == "removed-during-cleanup":
                    engine.logs.rmdir()
                raise PermissionError("initial cleanup")

            with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
                  redirect_stderr(io.StringIO()) as stderr):
                temporary.return_value.name = str(scratch)
                temporary.return_value.cleanup.side_effect = partial_cleanup
                with checker.docker_scratch("test-", lambda: engine):
                    pass
            self.assertFalse(scratch.exists())
            messages = [path.read_text() for path in engine.logs.glob("*-scratch-reclaim.log")]
            if logs == "present":
                self.assertEqual(len(messages), 1)
                self.assertIn("Reclaiming scratch", messages[0])
                self.assertEqual(stderr.getvalue(), "")
            else:
                self.assertEqual(messages, [])
                self.assertEqual(stderr.getvalue().count("Reclaiming scratch"), 1)

    @REGRESSION_SETTINGS
    @given(reclaim=FLAG, primary_fails=FLAG, removal_fails=FLAG, code=st.integers(0, 124), nonce=TOKEN)
    def test_prb_023_removal_is_fatal_only_without_primary_failure(
            self, reclaim, primary_fails, removal_fails, code, nonce):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            engine = engine_at(root)
            primary = author.CheckError(f"execution {nonce}")
            cleanup = author.CheckError(f"removal {nonce}")
            diagnostic = f"copy {nonce}"
            copy_failure = subprocess.CalledProcessError(1, ["docker", "cp"], stderr=diagnostic.encode())
            child = root / "scratch" / "foreign"
            child.mkdir(parents=True)
            foreign = SimpleNamespace(st_uid=os.getuid() + 1, st_mode=child.stat().st_mode)

            def docker(command, *args, **kwargs):
                if command == "inspect":
                    return json.dumps({"ExitCode": code})
                self.assertEqual(command, "rm")
                if removal_fails:
                    raise cleanup

            with (patch.object(engine, "create", return_value="helper"),
                  patch.object(engine, "command", side_effect=primary if primary_fails else None,
                               return_value=(code, "stage log")),
                  patch.object(author, "docker", side_effect=docker) as cli,
                  patch.object(Path, "lstat", return_value=foreign),
                  patch.object(checker.subprocess, "run", side_effect=copy_failure if primary_fails else None)):
                with ExitStack() as capture:
                    error = capture.enter_context(self.assertRaises(ValueError)) if primary_fails or removal_fails else None
                    if reclaim:
                        engine.reclaim_scratch(child.parent)
                    else:
                        self.assertEqual(engine.run("evaluator", ["score"], [], "/output"), (code, "stage log"))
                if primary_fails and reclaim:
                    self.assertIn(diagnostic, str(error.exception))
                    self.assertIs(error.exception.__cause__, copy_failure)
                elif error:
                    self.assertIs(error.exception, primary if primary_fails else cleanup)
            expected_rm = call("rm", "helper", timeout=15) if reclaim else call("rm", "-f", "helper")
            self.assertEqual([entry for entry in cli.call_args_list if entry.args[0] == "rm"], [expected_rm])
            logs = [path.read_text() for path in engine.logs.glob("*-cleanup.log")]
            self.assertEqual(logs, [str(cleanup)] if primary_fails and removal_fails else [])

    @REGRESSION_SETTINGS
    @given(limit=st.sampled_from(("timeout", "memory_limit")), removal_fails=FLAG, nonce=TOKEN)
    def test_prb_024_failed_removal_overrides_candidate_limit(self, limit, removal_fails, nonce):
        cleanup = author.CheckError(f"could not remove container {nonce}")

        def docker(command, *args, **kwargs):
            if command == "inspect":
                self.assertEqual(limit, "memory_limit")
                return '{"OOMKilled": true}'
            self.assertEqual(command, "rm")
            if removal_fails:
                raise cleanup

        with (TemporaryDirectory() as directory, patch.object(author, "docker", side_effect=docker) as cli):
            engine = engine_at(Path(directory))
            with (patch.object(engine, "create", return_value="candidate"),
                  patch.object(engine, "command", return_value=(137, ""),
                               side_effect=author.CheckError("Timed out") if limit == "timeout" else None),
                  self.assertRaises(author.CheckError if removal_fails else checker.CandidateLimit) as error):
                engine.run("candidate-image", ["prepare"], [], "/work")
            removals = [entry for entry in cli.call_args_list if entry.args[0] == "rm"]
            self.assertEqual(removals, [call("rm", "-f", "candidate")])
        if removal_fails:
            self.assertIs(error.exception, cleanup)
        else:
            self.assertEqual(str(error.exception), "candidate_" + limit)

    @REGRESSION_SETTINGS
    @given(gaps=st.lists(st.integers(0, 3), min_size=2, max_size=8), nonce=TOKEN)
    def test_prb_025_dependents_are_removed_before_parent_images(self, gaps, nonce):
        chain = [f"chain-{nonce}-{index}" for index in range(len(gaps))]
        build_order = []
        for index, (tag, gap) in enumerate(zip(chain, gaps)):
            build_order.append(tag)
            build_order.extend(f"independent-{index}-{other}" for other in range(gap))
        with (TemporaryDirectory() as directory,
              patch.object(author, "run_command", return_value=(0, "")) as remove):
            engine = engine_at(Path(directory))
            engine.tags.extend(build_order)
            engine.close()
        self.assertEqual(remove.call_count, len(build_order))
        commands = [entry.args[0] for entry in remove.call_args_list]
        self.assertTrue(all(argv[:4] == ["docker", "image", "rm", "--no-prune"] for argv in commands))
        positions = {argv[-1]: index for index, argv in enumerate(commands)}
        self.assertEqual(set(positions), set(build_order))
        for parent, child in zip(chain, chain[1:]):
            self.assertLess(positions[child], positions[parent])

    @REGRESSION_SETTINGS
    @given(reply=st.sampled_from(("empty", "invalid", "diagnostic-first", "server-errors",
                                  "incomplete", "healthy", "nonzero")),
           cpu=st.integers(1, 32), length=st.integers(1, 600), nonce=TOKEN)
    def test_prb_036_daemon_probe_reports_the_docker_reason(self, reply, cpu, length, nonce):
        endpoint = f"unix:///{nonce}.sock"
        diagnostic = "daemon\x07  unavailable " + nonce + "x" * length
        sanitized = ("daemon unavailable " + nonce + "x" * length)[:500]
        healthy = {"Architecture": "aarch64", "OSType": "linux", "ServerVersion": "test",
                   "MemTotal": 8 * 1024**3, "NCPU": cpu}
        incomplete = {key: value for key, value in healthy.items() if key != "NCPU"}
        responses = {"empty": "", "invalid": "no info", "diagnostic-first": diagnostic + "\n" + json.dumps(incomplete),
                     "server-errors": json.dumps({**healthy, "ServerErrors": [diagnostic]}),
                     "incomplete": json.dumps(incomplete), "healthy": json.dumps(healthy),
                     "nonzero": f"permission denied for {endpoint}"}
        reason = {"empty": f"Docker at {endpoint} returned no output.",
                  "invalid": f"Docker at {endpoint} returned empty or invalid output.",
                  "diagnostic-first": sanitized, "server-errors": sanitized,
                  "incomplete": f"Docker at {endpoint} returned incomplete daemon information (NCPU)."}
        with (TemporaryDirectory() as directory, patch.dict(os.environ, {"DOCKER_HOST": endpoint}, clear=True),
              patch.object(author, "run_command", return_value=(int(reply == "nonzero"), responses[reply])) as cli):
            env = checker.environment(SOURCE, author)
            if reply == "healthy":
                runtime = checker.docker_runtime(author, env, Path(directory))
                self.assertEqual((runtime["architecture"], runtime["cpus"]), ("arm64", cpu))
            else:
                with self.assertRaises(author.CheckError) as error:
                    checker.docker_runtime(author, env, Path(directory))
                expected = ("Docker info --format failed:\n" + responses[reply] if reply == "nonzero"
                            else "Docker info --format failed: " + reason[reply])
                self.assertEqual(str(error.exception), expected)
            self.assertEqual(cli.call_args.args[0][:3], ["docker", "info", "--format"])


def child_report(passed, cleanup=None):
    mode = "native" if verification.native_architecture() == "arm64" else "emulated"
    return {"passed": passed, "cleanup_error": cleanup, "checks": [], "files": {},
            "runtime": {"architecture": "arm64", "execution_mode": mode}}


def stub_doctor(loop, scratch):
    loop.evidence["pins"] = dict.fromkeys(("problems_commit", "base_image", "enchantment", "python", "uv", "docker"),
                                         "fixture")
    return "arm64"


class VerificationCleanupRegressions(unittest.TestCase):
    @REGRESSION_SETTINGS
    @given(expected=st.integers(0, 3), wrong_exit=FLAG, passed=FLAG, cleanup=st.one_of(st.none(), TOKEN))
    def test_prb_026_check_rejects_child_cleanup_evidence(self, expected, wrong_exit, passed, cleanup):
        loop = verification.Verification(ROOT)
        loop.scratch = ROOT
        code = expected + int(wrong_exit)
        report = child_report(passed, cleanup)
        if wrong_exit:
            reason = f"expected exit {expected}, got {code}"
        elif passed != (expected == 0):
            reason = "report disagrees with the exit code"
        elif cleanup:
            reason = f"report has a cleanup error: {cleanup}"
        else:
            reason = None
        with (patch.object(loop, "run", return_value=(code, "")),
              patch.object(author, "json_read", return_value=report),
              patch.object(loop, "sweep_scoped_images") as sweep):
            if reason:
                with self.assertRaisesRegex(verification.VerificationError, reason):
                    loop.check("probe", SOURCE, expected_exit=expected)
                self.assertEqual(loop.evidence["checks"], {})
                sweep.assert_not_called()
            else:
                self.assertEqual(loop.check("probe", SOURCE, expected_exit=expected), report)
                sweep.assert_called_once_with("probe")

    @REGRESSION_SETTINGS
    @given(doctor_only=FLAG, failed_sweep=st.sampled_from((None, "first-check", "final")), proof_exit=EXIT,
           other_images=st.lists(st.sampled_from(((False, False), (False, True), (True, False))), max_size=5),
           nonce=TOKEN)
    def test_prb_027_sweeps_scoped_dangling_images_between_children(
            self, doctor_only, failed_sweep, proof_exit, other_images, nonce):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            live = {digest(f"other-{index}"): ownership for index, ownership in enumerate(other_images)}
            initial = live.copy()
            removed = []
            sweeps = []
            diagnostic = f"sweep {nonce}"
            stages = [("first-check", 0), ("expected-failure", proof_exit)]

            def drive(loop, scratch, arch, prove):
                for name, expected in stages:
                    loop.check(name, root, expected_exit=expected)

            def execute(loop, name, argv, *, env=None):
                if argv[0] == verification.PYTHON:
                    self.assertFalse(any(owned and dangling for owned, dangling in live.values()))
                    code = dict(stages)[name]
                    output = Path(argv[argv.index("--output") + 1])
                    output.mkdir()
                    author.write_json(output / "report.json", child_report(code == 0))
                    live[digest(name)] = (True, True)
                    return code, ""
                if argv[2] == "ls":
                    sweeps.append(name)
                    key = checker.DockerChecks.VERIFY_IMAGE_LABEL
                    scope = loop.env["OPENRSI_VERIFY_IMAGE_SCOPE"]
                    self.assertIn(f"label={key}={scope}", argv)
                    self.assertIn("dangling=true", argv)
                    if name == f"docker-scoped-image-list-{failed_sweep}":
                        return 1, diagnostic
                    return 0, "\n".join(image for image, ownership in live.items() if ownership == (True, True))
                self.assertEqual(argv[:4], ["docker", "image", "rm", "--no-prune"])
                for image in argv[4:]:
                    self.assertEqual(live.pop(image), (True, True))
                    removed.append(image)
                return 0, ""

            with (patch.object(verification, "ROOT", root),
                  patch.object(sys, "argv", ["verify/problems.py"] + (["--doctor"] if doctor_only else [])),
                  patch.object(verification.Verification, "clean_tree"),
                  patch.object(verification.Verification, "doctor", stub_doctor),
                  patch.object(verification.Verification, "drive", drive),
                  patch.object(verification.Verification, "run", execute),
                  redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO())):
                code = verification.main()
            path, = (root / ".verify/runs").glob("*/evidence.json")
            report = author.json_read(path)

        self.assertEqual(live, initial)
        if doctor_only:
            self.assertEqual(sweeps, [])
            self.assertEqual(removed, [])
        else:
            completed = stages[:1] if failed_sweep == "first-check" else stages
            self.assertEqual(sweeps, [f"docker-scoped-image-list-{name}" for name, _ in completed]
                             + ["docker-scoped-image-list-final"])
            self.assertEqual(removed, [digest(name) for name, _ in completed])
        failed = bool(failed_sweep) and not doctor_only
        self.assertEqual(code, int(failed))
        self.assertEqual(report["passed"], not failed)
        if failed:
            self.assertIn(diagnostic, report["error"])
            if failed_sweep == "final":
                self.assertEqual(report["error"], report["image_sweep_error"])

    @REGRESSION_SETTINGS
    @given(names=st.lists(TOKEN, min_size=2, max_size=4, unique=True),
           invalid=st.one_of(st.none(), TOKEN, TOKEN.map(lambda suffix: "sha256:" + suffix)), nonce=TOKEN)
    def test_prb_028_sweeps_validate_ids_and_keep_distinct_logs(self, names, invalid, nonce):
        ids = [digest(f"{name}-{nonce}") for name in names]
        listing = iter(ids + ([ids[0] + "\n" + invalid] if invalid else []))

        def subprocess_run(argv, *, stdout, **kwargs):
            output = next(listing) if argv[2] == "ls" else argv[-1]
            stdout.write(output.encode())
            return subprocess.CompletedProcess(argv, 0)

        with (TemporaryDirectory() as directory, redirect_stdout(io.StringIO()),
              patch.object(verification.subprocess, "run", side_effect=subprocess_run) as run):
            root = Path(directory)
            loop = verification.Verification(root)
            with patch.object(verification, "ROOT", root):
                for name in names:
                    loop.sweep_scoped_images(name)
                if invalid:
                    with self.assertRaisesRegex(verification.VerificationError, "unexpected image ID"):
                        loop.sweep_scoped_images("invalid-list")

            commands = loop.evidence["commands"]
            logged = [root / entry["log"] for entry in commands]
            expected = [image for identity in ids for image in (identity, identity)]
            if invalid:
                expected.append(ids[0] + "\n" + invalid)
            self.assertEqual(len(set(logged)), len(expected))
            self.assertEqual([path.read_text() for path in logged], expected)
            self.assertEqual([entry.args[0][-1] for entry in run.call_args_list if entry.args[0][2] == "rm"], ids)
