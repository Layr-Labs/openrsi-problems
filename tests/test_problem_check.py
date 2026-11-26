import copy
import hashlib
import importlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
author = importlib.import_module("problem")
contract = importlib.import_module("check_contract")
checker = importlib.import_module("problem_check")
delivery = importlib.import_module("problem_delivery")


class CheckTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / "problem"
        shutil.copytree(ROOT / "examples/addition-chain", self.source)
        self.env = contract.environment(self.source, author)

    def test_no_problem_specific_toolchain_in_contract(self):
        self.assertEqual(self.env["score"]["kind"], "integer")
        (self.source / "environment.json").unlink()
        generic = contract.environment(self.source, author)
        self.assertIsNone(generic["dependencies"])
        self.assertEqual(generic["limits"]["candidate"]["memory_mib"], 512)

    def image_archive(self, entries):
        archive = self.root / "image.tar.gz"
        with tarfile.open(archive, "w:gz") as stream:
            for name, raw in entries.items():
                entry = tarfile.TarInfo(name)
                entry.size = len(raw)
                stream.addfile(entry, io.BytesIO(raw))
        return archive

    def oci_archive(self, config):
        blob = json.dumps({"config": {"digest": config}}).encode()
        digest = hashlib.sha256(blob).hexdigest()
        daemon_id = "sha256:" + digest
        index = {"manifests": [{"digest": daemon_id}]}
        archive = self.image_archive({"index.json": json.dumps(index).encode(), "blobs/sha256/" + digest: blob})
        return archive, daemon_id

    def test_reload_uses_the_daemon_id_without_replacing_the_manifest_id(self):
        guest_id = "sha256:" + "a" * 64
        archive, daemon_id = self.oci_archive(guest_id)
        engine = checker.DockerChecks(author, self.env, self.root)
        with patch.object(author, "docker", return_value=f"Loaded image ID: {daemon_id}\n"):
            self.assertEqual(engine.load(archive, guest_id), daemon_id)

    def test_load_rejects_oci_index_pointing_to_another_config(self):
        archive, daemon_id = self.oci_archive("sha256:" + "b" * 64)
        engine = checker.DockerChecks(author, self.env, self.root)
        with patch.object(author, "docker", return_value=f"Loaded image ID: {daemon_id}\n"):
            with self.assertRaisesRegex(ValueError, "config digest"):
                engine.load(archive, "sha256:" + "a" * 64)

    def test_load_rejects_malformed_oci_index(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        for raw in (b"[]", b'{"manifests": [{}]}', b'{"manifests": [{"digest": 1}]}'):
            archive = self.image_archive({"index.json": raw})
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "Docker export"):
                engine.load(archive, "sha256:" + "a" * 64)

    def test_load_classic_archive_requires_one_expected_identity(self):
        image = "sha256:" + "a" * 64
        loaded = f"Loaded image ID: {image}\n"
        archive = self.image_archive({})
        engine = checker.DockerChecks(author, self.env, self.root)
        with patch.object(author, "docker", return_value=loaded):
            self.assertEqual(engine.load(archive, image), image)
        for output in (loaded + loaded, loaded + "Loaded image ID: invalid\n",
                       "Loaded image ID: sha256:" + "b" * 64 + "\n"):
            with self.subTest(output=output), patch.object(author, "docker", return_value=output):
                with self.assertRaisesRegex(ValueError, "unexpected image identity"):
                    engine.load(archive, image)

    def test_unknown_capability_and_resource_requests_fail_before_build(self):
        runtime = {"backend": "docker", "os": "linux", "architecture": "arm64",
                   "capabilities": contract.CAPABILITIES, "memory_mib": 2048, "cpus": 4,
                   "local_free_disk_mib": 2048}
        self.env["requirements"]["capabilities"] = ["future-unsupported-capability-v1"]
        self.env["limits"]["scorer"]["memory_mib"] = 10240
        issues = contract.compatibility(self.env, runtime)
        self.assertIn("Unsupported capability", issues[0])
        self.assertIn("10240", issues[1])
        self.assertIn("2048", issues[1])

    def test_selected_vm_is_never_silently_replaced_by_docker(self):
        assets = self.root / "vm"
        assets.mkdir()
        author.write_json(assets / "manifest.json", {"version": 1, "os_image_hash": "a" * 64, "features": []})
        config = self.root / "mac.json"
        author.write_json(config, {"assets": str(assets)})
        with patch.object(checker, "DockerChecks", side_effect=AssertionError("must not build")):
            result = checker.check(author, self.source, self.root / "out", config=config)
        self.assertFalse(result["passed"])
        self.assertEqual(result["failure_kind"], "unsupported_runtime")
        self.assertIn("publisher-signed", result["error"])
        self.assertEqual(result["runtime"]["image_digest"], "a" * 64)
        self.assertIsNone(result["runtime"]["architecture"])

    def test_manager_must_be_local_and_read_only(self):
        for url in ("https://example.com", "http://127.0.0.1/private", "http://name:secret@localhost"):
            with self.subTest(url=url), self.assertRaises(ValueError):
                contract.selected_runtime(author, url)

    def test_mutable_base_and_remote_add_rejected(self):
        path = self.root / "Dockerfile"
        for content in ("FROM python:latest", "FROM ${BASE}", "FROM scratch\nADD https://example.com/a /a",
                        "# syntax=docker/dockerfile:latest\nFROM scratch"):
            path.write_text(content)
            with self.subTest(content=content), self.assertRaises(ValueError):
                contract.check_dockerfile(path)
        path.write_text("ARG OPENRSI_DEPENDENCIES\nFROM ${OPENRSI_DEPENDENCIES}")
        contract.check_dockerfile(path, dependencies=True)

    def test_dependency_recipe_validates_urls_hashes_and_paths(self):
        original = json.loads((self.source / "environment.json").read_text())
        for item in ({"path": "../escape", "url": "https://example.com/x", "sha256": "a" * 64},
                     {"path": "x", "url": "http://example.com/x", "sha256": "a" * 64},
                     {"path": "x", "url": "https://example.com/x", "sha256": "not-a-hash"}):
            value = copy.deepcopy(original)
            value["dependencies"]["downloads"] = [item]
            author.write_json(self.source / "environment.json", value)
            with self.subTest(item=item), self.assertRaises(ValueError):
                contract.environment(self.source, author)

    def test_download_cache_verified_and_bad_bytes_never_used(self):
        import hashlib
        data = b"pinned toolchain"
        item = {"url": "https://example.com/toolchain", "path": "toolchain.tar",
                "sha256": hashlib.sha256(data).hexdigest()}
        class Opener:
            def open(self, *args, **kwargs):
                return io.BytesIO(data)
        cache = self.root / "cache"
        with patch.object(checker.urllib.request, "build_opener", return_value=Opener()):
            checker.downloads({"downloads": [item]}, cache, self.root / "first")
        with patch.object(checker.urllib.request, "build_opener") as opener:
            checker.downloads({"downloads": [item]}, cache, self.root / "second")
            opener.return_value.open.assert_not_called()
        (cache / item["sha256"]).write_bytes(b"tampered cache")
        class BadOpener:
            def open(self, *args, **kwargs):
                return io.BytesIO(b"wrong response")
        with patch.object(checker.urllib.request, "build_opener", return_value=BadOpener()):
            with self.assertRaisesRegex(ValueError, "checksum"):
                checker.downloads({"downloads": [item]}, cache, self.root / "third")
        self.assertFalse((self.root / "third/toolchain.tar").exists())

    def test_missing_candidate_and_resource_exhaustion_are_invalid(self):
        policy = author.validate(self.source)[0]["evaluator"]
        absent = checker.score(author, None, "image", policy, self.root / "absent", self.root / "stage", self.env)
        self.assertEqual(absent["reason"], "candidate_missing")
        class Engine:
            def run(self, *args, **kwargs):
                raise checker.CandidateLimit("candidate_timeout")
        limited = checker.score(author, Engine(), "image", policy, self.source / "tests/valid",
                                self.root / "limited", self.env)
        self.assertEqual(limited, {"status": "invalid", "reason": "candidate_timeout"})

    def test_missing_toolchain_exit_cannot_satisfy_invalid_fixture(self):
        policy = author.validate(self.source)[0]["evaluator"]
        class Engine:
            def run(self, *args, **kwargs):
                return 127, "compiler missing"
        with self.assertRaisesRegex(ValueError, "toolchain"):
            checker.score(author, Engine(), "image", policy, self.source / "tests/valid",
                          self.root / "missing-tool", self.env)

    def scoring_engine(self, result, crash=False):
        outer = self
        class Engine:
            def run(self, image, argv, mounts, workdir, **kwargs):
                if workdir == "/work":
                    (mounts[1][0] / "submission").write_text("data")
                    (mounts[1][0] / "malicious-framework.py").write_text("not transferred")
                else:
                    outer.assertEqual([p.name for p in mounts[0][0].iterdir()], ["submission"])
                    outer.assertFalse(mounts[0][2])
                    if crash:
                        return 2, "broken scorer"
                    author.write_json(mounts[1][0] / "result.json", result)
                return 0, ""
        return Engine()

    def test_scorer_crash_is_infrastructure_failure_and_only_artifact_transfers(self):
        policy = author.validate(self.source)[0]["evaluator"]
        with self.assertRaisesRegex(ValueError, "not candidate rejection"):
            checker.score(author, self.scoring_engine({}, crash=True), "image", policy, self.source / "tests/valid",
                          self.root / "crash", self.env)

    def test_integer_scores_preserve_precision_and_reject_unrepresentable_values(self):
        policy = author.validate(self.source)[0]["evaluator"]
        for index, value in enumerate((1234567890123, 123.0, 2**53)):
            operation = lambda: checker.score(author, self.scoring_engine({"status": "evaluated", "score": value}),
                "image", policy, self.source / "tests/valid", self.root / str(index), self.env)
            if index == 0:
                result = operation()
                self.assertEqual(result["score"], value)
                self.assertIs(type(result["score"]), int)
            else:
                with self.assertRaises(ValueError):
                    operation()

    def test_failed_check_retains_report_and_preserves_existing_evidence(self):
        with patch.object(checker, "docker_runtime", side_effect=ValueError("Start Docker.")):
            report = checker.check(author, self.source, self.root / "out", runtime="docker")
        self.assertFalse(report["passed"])
        self.assertEqual(report["failure_kind"], "infrastructure_failure")
        self.assertIn("Start Docker", report["error"])
        with self.assertRaisesRegex(ValueError, "exists"):
            checker.check(author, self.source, self.root / "out", runtime="docker")

    def fake_delivery(self):
        directory = self.root / "delivery"
        directory.mkdir()
        definition, _, files = author.validate(self.source)
        (directory / "package.tar").write_bytes(b"payload")
        (directory / "reference.tar.gz").write_bytes(b"reference")
        manifest = {**definition, "evaluator": {**definition["evaluator"], "image": "sha256:" + "1" * 64},
                    "archive": {"sha256": delivery.file_hash(directory / "package.tar")}}
        author.write_json(directory / "manifest.json", manifest)
        report = {"version": 2, "kind": "problem-check", "passed": True,
                  "compatibility": {"passed": True}, "repeatability": {"passed": True},
                  "checks": [{"name": "reference-harness", "passed": True}, {"name": "missing-candidate", "passed": True}],
                  "source_sha256": author.digest(files), "tools_sha256": delivery.tools_hash(),
                  "files": {p.name: delivery.file_hash(p) for p in directory.iterdir()},
                  "payload_sha256": manifest["archive"]["sha256"]}
        author.write_json(directory / "report.json", report)
        return directory

    def test_package_edits_and_source_edits_invalidate_delivery(self):
        directory = self.fake_delivery()
        delivery.verified_delivery(directory, self.source, author)
        (directory / "package.tar").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed"):
            delivery.verified_delivery(directory, self.source, author)
        (directory / "package.tar").write_bytes(b"payload")
        (self.source / "score.py").write_text("changed")
        with self.assertRaisesRegex(ValueError, "Source changed"):
            delivery.verified_delivery(directory, self.source, author)

    def test_empty_checks_cannot_publish(self):
        directory = self.fake_delivery()
        path = directory / "report.json"
        report = author.json_read(path)
        report["checks"] = []
        author.write_json(path, report)
        with self.assertRaisesRegex(ValueError, "lacks"):
            delivery.verified_delivery(directory, self.source, author)

    def test_review_uses_actual_source_folder_not_problem_id(self):
        directory = self.fake_delivery()
        path = directory / "report.json"
        report = author.json_read(path)
        report["runtime"] = {"backend": "docker", "os": "linux", "architecture": "arm64", "execution_mode": "native"}
        author.write_json(path, report)
        text = author.review(self.source, path)
        self.assertIn("check " + str(self.source.resolve()), text)
        self.assertNotIn("check problems/addition-chain", text)


class PublicationTests(unittest.TestCase):
    """Use disposable keys and miniature Docker exports; never publish remotely."""

    setUp = CheckTests.setUp

    def test_signing_preserves_exact_payload_and_blocks_duplicate_release(self):
        try:
            from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
            from cryptography.hazmat.primitives import serialization
        except ImportError:
            self.skipTest("Install locked dependencies for publication tests.")
        import hashlib
        import tarfile
        image = self.root / "image.tar.gz"
        config = b'{"os":"linux","architecture":"arm64"}'
        config_name = hashlib.sha256(config).hexdigest() + ".json"
        members = {config_name: config, "manifest.json": json.dumps(
            [{"Config": config_name, "Layers": [], "RepoTags": []}]).encode()}
        with tarfile.open(image, "w:gz") as archive:
            for name, raw in members.items():
                entry = tarfile.TarInfo(name)
                entry.size = len(raw)
                archive.addfile(entry, io.BytesIO(raw))
        image_id = delivery.exported_image_id(image)
        directory = self.root / "real-delivery"
        directory.mkdir()
        definition, _, files = author.validate(self.source)
        def export(_image, target):
            shutil.copyfile(image, target)
            return image_id
        with patch.object(delivery, "export_image", side_effect=export):
            manifest = delivery.prepare(author, self.source, definition, image_id, directory)
        shutil.copyfile(image, directory / "reference.tar.gz")
        report = {"version": 2, "kind": "problem-check", "passed": True,
                  "compatibility": {"passed": True}, "repeatability": {"passed": True},
                  "checks": [{"name": "reference-harness", "passed": True}, {"name": "missing-candidate", "passed": True}],
                  "source_sha256": author.digest(files), "tools_sha256": delivery.tools_hash(),
                  "runtime": {"backend": "docker"}, "verification_gaps": [],
                  "files": {p.name: delivery.file_hash(p) for p in directory.iterdir()},
                  "payload_sha256": manifest["archive"]["sha256"]}
        author.write_json(directory / "report.json", report)
        private = self.root / "signing.key"
        private.write_bytes(Ed25519PrivateKey.generate().private_bytes(
            serialization.Encoding.Raw, serialization.PrivateFormat.Raw, serialization.NoEncryption()))
        private.chmod(0o600)
        store = self.root / "store"
        with patch.object(subprocess, "Popen", side_effect=AssertionError("publication must not execute builds")):
            result = delivery.publish(directory, self.source, private, store, author)
        package = store / (result["package_sha256"] + ".tar")
        self.assertEqual(package.read_bytes(), (directory / "package.tar").read_bytes())
        envelope = author.json_read(store / "catalog.json")["packages"][0]
        self.assertEqual(delivery.package_api().verify(envelope, result["publisher_public_key"]), manifest)
        with self.assertRaisesRegex(ValueError, "already exists"):
            delivery.publish(directory, self.source, private, store, author)
        report["verification_gaps"] = ["Unresolved correspondence between checked source and executable."]
        author.write_json(directory / "report.json", report)
        with self.assertRaisesRegex(ValueError, "verification gaps"):
            delivery.publish(directory, self.source, private, self.root / "other-store", author)


if __name__ == "__main__":
    unittest.main()
