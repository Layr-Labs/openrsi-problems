import copy
import gzip
import hashlib
import importlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
from types import SimpleNamespace
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest.mock import call, patch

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

    def test_score_direction_is_declared_by_the_problem(self):
        path = self.source / "environment.json"
        value = json.loads(path.read_text())
        for direction in ("minimize", "maximize"):
            value["score"]["direction"] = direction
            author.write_json(path, value)
            self.assertEqual(contract.environment(self.source, author)["score"]["direction"], direction)
        for direction in ("+", "-", None, True, []):
            value["score"]["direction"] = direction
            author.write_json(path, value)
            with self.subTest(direction=direction), self.assertRaisesRegex(ValueError, "direction"):
                contract.environment(self.source, author)
        echo = contract.environment(ROOT / "beta/echo.42", author)
        self.assertEqual(echo["score"]["direction"], "maximize")
        self.assertEqual(echo["requirements"]["architecture"], ["arm64", "amd64"])

    def image_archive(self, entries, *, extra=()):
        archive = self.root / "image.tar.gz"
        with tarfile.open(archive, "w:gz") as stream:
            for name, raw in [*entries.items(), *extra]:
                entry = tarfile.TarInfo(name) if isinstance(name, str) else name
                entry.size = len(raw)
                stream.addfile(entry, io.BytesIO(raw))
        return archive

    def oci_archive(self, config):
        blob = json.dumps({"config": {"digest": config}}).encode()
        digest = hashlib.sha256(blob).hexdigest()
        daemon_id = "sha256:" + digest
        index = {"manifests": [{"digest": daemon_id}]}
        archive = self.image_archive({"index.json": json.dumps(index).encode(), "blobs/sha256/" + digest: blob,
                                      "manifest.json": b"[{}]"})
        return archive, daemon_id

    def docker_export(self, *, fake_attestation_platform=None, top_referrer=False, extra_image=False,
                      depth=1, image_annotations=None, manifest_fields=None, attestation_config=None,
                      image_layers=()):
        entries = {}
        config_type = "application/vnd.oci.image.config.v1+json"
        manifest_type = "application/vnd.oci.image.manifest.v1+json"
        index_type = "application/vnd.oci.image.index.v1+json"
        platform = {"os": "linux", "architecture": "arm64"}
        unknown = {"os": "unknown", "architecture": "unknown"}

        def blob(value, media_type):
            raw = json.dumps(value).encode()
            digest = hashlib.sha256(raw).hexdigest()
            entries[f"blobs/sha256/{digest}"] = raw
            return {"mediaType": media_type, "digest": f"sha256:{digest}", "size": len(raw)}

        def manifest(target, config_fields=None):
            config = blob({**target, **(config_fields or {})}, config_type)
            value = {"schemaVersion": 2, "mediaType": manifest_type, "config": config, "layers": []}
            if target == platform:
                value["layers"] = layers
                value.update(manifest_fields or {})
            descriptor = blob(value, manifest_type)
            return config["digest"], {**descriptor, "platform": target}

        layers = []
        for raw in image_layers:
            digest = hashlib.sha256(raw).hexdigest()
            entries[f"blobs/sha256/{digest}"] = raw
            layers.append({"mediaType": "application/vnd.oci.image.layer.v1.tar",
                           "digest": f"sha256:{digest}", "size": len(raw)})
        rootfs = {"type": "layers", "diff_ids": [layer["digest"] for layer in layers]}
        config, image = manifest(platform, {"rootfs": rootfs} if layers else None)
        _, attestation = manifest(unknown, attestation_config)
        attestation["annotations"] = {
            "vnd.docker.reference.type": "attestation-manifest",
            "vnd.docker.reference.digest": image["digest"],
        }
        if fake_attestation_platform is not None:
            attestation["platform"] = fake_attestation_platform
            attestation["annotations"] = {"io.containerd.manifest.subject": image["digest"]}
        if image_annotations is not None:
            image["annotations"] = image_annotations
        descriptors = [image, attestation]
        if extra_image:
            _, other_image = manifest({"os": "linux", "architecture": "amd64"})
            descriptors.append(other_image)
        ids = {config, image["digest"]}
        for _ in range(depth):
            nested = blob({"schemaVersion": 2, "mediaType": index_type, "manifests": descriptors}, index_type)
            ids.add(nested["digest"])
            descriptors = [nested]
        if top_referrer:
            layer = blob({"predicateType": "https://slsa.dev/provenance/v0.2"}, "application/vnd.in-toto+json")
            referrer = blob({"schemaVersion": 2, "mediaType": manifest_type, "layers": [layer],
                             "config": blob(unknown, config_type)}, manifest_type)
            referrer["annotations"] = {"io.containerd.manifest.subject": image["digest"]}
            descriptors.append(referrer)
        entries["index.json"] = json.dumps({"schemaVersion": 2, "manifests": descriptors}).encode()
        entries["manifest.json"] = json.dumps(
            [{"Config": "blobs/" + config.replace(":", "/"), "RepoTags": None,
              "Layers": ["blobs/" + layer["digest"].replace(":", "/") for layer in layers]}]
        ).encode()
        return entries, config, ids

    def test_canonical_docker_export_reads_metadata_without_member_lookup(self):
        entries, config, ids = self.docker_export(top_referrer=True)
        directory = tarfile.TarInfo("blobs/")
        directory.type = tarfile.DIRTYPE
        entries["oci-layout"] = b'{"imageLayoutVersion":"1.0.0"}'
        archive = self.image_archive(entries, extra=[(directory, b"")])
        with patch.object(tarfile.TarFile, "getmember", side_effect=AssertionError("random access")):
            self.assertEqual(delivery.exported_image_id(archive), config)
            self.assertEqual(delivery.exported_image_load_ids(archive, config), ids)

    def assert_export_member_rejected(self, archive, config, message):
        for reader, args in ((delivery.exported_image_id, (archive,)),
                             (delivery.exported_image_load_ids, (archive, config))):
            with self.subTest(reader=reader.__name__), self.assertRaisesRegex(ValueError, message):
                reader(*args)

    def test_export_rejects_dot_prefixed_oci_members(self):
        entries, config, _ = self.docker_export()
        entries["./index.json"] = entries.pop("index.json")
        entries["./oci-layout"] = b'{"imageLayoutVersion":"1.0.0"}'
        self.assert_export_member_rejected(self.image_archive(entries), config, "Unsupported Docker export member")

    def test_export_rejects_duplicate_index(self):
        entries, config, _ = self.docker_export()
        archive = self.image_archive(entries, extra=[("index.json", entries["index.json"])])
        self.assert_export_member_rejected(archive, config, "Duplicate Docker export member")

    def test_export_rejects_unsupported_member_types(self):
        entries, config, _ = self.docker_export()
        for member_type in (tarfile.SYMTYPE, tarfile.CONTTYPE, tarfile.XHDTYPE):
            entry = tarfile.TarInfo("unexpected")
            entry.type = member_type
            with self.subTest(member_type=member_type):
                archive = self.image_archive({}, extra=[(entry, b""), *entries.items()])
                self.assert_export_member_rejected(archive, config, "Unsupported Docker export member")

    def test_export_rejects_parent_segments(self):
        entries, config, _ = self.docker_export()
        entries["blobs/../extra"] = b""
        self.assert_export_member_rejected(self.image_archive(entries), config, "Unsupported Docker export member")

    def test_export_requires_index_for_oci_layout(self):
        entries, config, _ = self.docker_export()
        entries.pop("index.json")
        entries["oci-layout"] = b'{"imageLayoutVersion":"1.0.0"}'
        self.assert_export_member_rejected(self.image_archive(entries), config, "OCI layout is missing index.json")

    def test_export_ignores_small_layers_over_total_metadata_cap(self):
        layers = []
        for i in range(5):
            raw = io.BytesIO()
            with tarfile.open(fileobj=raw, mode="w") as stream:
                entry = tarfile.TarInfo(f"{{layer-{i}")
                entry.size = 900 * 1024
                stream.addfile(entry, io.BytesIO(bytes(entry.size)))
            layers.append(raw.getvalue())
        self.assertTrue(all(len(layer) <= contract.MIB for layer in layers))
        self.assertGreater(sum(map(len, layers)), 4 * contract.MIB)
        entries, config, ids = self.docker_export(image_layers=layers)
        entries["oci-layout"] = b'{"imageLayoutVersion":"1.0.0"}'
        archive = self.image_archive(entries)
        self.assertEqual(delivery.exported_image_id(archive), config)
        self.assertEqual(delivery.exported_image_load_ids(archive, config), ids)

    def test_export_caps_total_cached_metadata(self):
        entries, config, _ = self.docker_export()
        for i in range(5):
            raw = b" " * tarfile.BLOCKSIZE + json.dumps({"data": str(i) * (900 * 1024)}).encode()
            entries[f"blobs/sha256/{hashlib.sha256(raw).hexdigest()}"] = raw
        self.assert_export_member_rejected(self.image_archive(entries), config, "metadata exceeds")

    def test_export_rejects_short_metadata_read(self):
        entries, config, _ = self.docker_export()
        archive = self.image_archive(entries)
        extract = tarfile.TarFile.extractfile

        def short_read(stream, member):
            if member.name == "manifest.json":
                return io.BytesIO(entries[member.name][:-1])
            return extract(stream, member)

        with patch.object(tarfile.TarFile, "extractfile", short_read):
            self.assert_export_member_rejected(archive, config, "metadata member size")

    def test_export_rejects_truncated_gzip(self):
        entries, config, _ = self.docker_export()
        archive = self.image_archive(entries)
        archive.write_bytes(archive.read_bytes()[:-1])
        self.assert_export_member_rejected(archive, config, "Docker export")

    def test_export_rejects_invalid_tar(self):
        archive = self.root / "image.tar.gz"
        archive.write_bytes(gzip.compress(b"not a tar"))
        self.assert_export_member_rejected(archive, "sha256:" + "a" * 64, "Docker export")

    def test_export_requires_manifest(self):
        entries, config, _ = self.docker_export()
        del entries["manifest.json"]
        self.assert_export_member_rejected(self.image_archive(entries), config, "missing manifest.json")

    def test_export_requires_manifest_objects(self):
        entries, config, _ = self.docker_export()
        entries["manifest.json"] = b"[null]"
        self.assert_export_member_rejected(self.image_archive(entries), config, "Docker export")

    def test_containerd_rejects_classic_archive_before_docker_load(self):
        entries, image, _ = self.docker_export()
        del entries["index.json"]
        archive = self.image_archive(entries)
        engine = checker.DockerChecks(author, self.env, self.root)
        driver = '[["driver-type", "io.containerd.snapshotter.v1"]]'
        with patch.object(author, "docker", side_effect=[driver, f"Loaded image ID: {image}\n"]) as docker:
            with self.assertRaises(ValueError) as failure:
                engine.load(archive, image)
            self.assertFalse(any(args[0] == "load" for args, _ in docker.call_args_list))
            self.assertRegex(str(failure.exception), "no acceptable image identity")

    def test_load_rejects_an_index_with_too_many_descriptors(self):
        entries, config, _ = self.docker_export(top_referrer=True)
        index = json.loads(entries["index.json"])
        image, referrer = index["manifests"]
        index["manifests"] = [image] + [referrer] * 64
        entries["index.json"] = json.dumps(index).encode()
        with self.assertRaisesRegex(ValueError, "Too many descriptors in Docker export index"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_case_variants_in_attestation_config(self):
        for key in ("OS", "Architecture", "VARIANT"):
            entries, config, _ = self.docker_export(attestation_config={key: "runnable"})
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Invalid Docker export attestation platform"):
                delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_accepts_nested_docker_export_with_attestation(self):
        entries, config, ids = self.docker_export()
        self.assertEqual(delivery.exported_image_load_ids(self.image_archive(entries), config), ids)

    def test_load_rejects_mixed_case_manifest_config(self):
        entries, config, _ = self.docker_export(manifest_fields={"Config": {"digest": "sha256:" + "a" * 64}})
        with self.assertRaisesRegex(ValueError, "Unknown key in Docker export manifest"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_mixed_case_index_manifests(self):
        entries, config, _ = self.docker_export()
        index = json.loads(entries["index.json"])
        index["Manifests"] = []
        entries["index.json"] = json.dumps(index).encode()
        with self.assertRaisesRegex(ValueError, "Unknown key in Docker export index"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_unknown_index_descriptor_and_platform_keys(self):
        entries, config, _ = self.docker_export()
        for kind in ("index", "descriptor", "platform"):
            index = json.loads(entries["index.json"])
            descriptor = index["manifests"][0]
            platform = descriptor.setdefault("platform", {"os": "linux", "architecture": "arm64"})
            objects = {"index": index, "descriptor": descriptor, "platform": platform}
            objects[kind]["unexpected"] = True
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, f"Unknown key in Docker export {kind}"):
                archive = self.image_archive({**entries, "index.json": json.dumps(index).encode()})
                delivery.exported_image_load_ids(archive, config)

    def test_load_rejects_unknown_layer_and_subject_descriptor_keys(self):
        for field, value in (("layers", [{"Digest": "sha256:" + "a" * 64}]), ("subject", {"extra": True})):
            entries, config, _ = self.docker_export(manifest_fields={field: value})
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Unknown key in Docker export descriptor"):
                delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_mixed_case_legacy_manifest_tags(self):
        entries, config, _ = self.docker_export()
        legacy = json.loads(entries["manifest.json"])
        legacy[0]["repotags"] = ["fixture:latest"]
        entries["manifest.json"] = json.dumps(legacy).encode()
        with self.assertRaisesRegex(ValueError, "Unknown key in Docker export legacy manifest"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_accepts_repeat_build_export_with_top_level_referrer(self):
        entries, config, ids = self.docker_export(top_referrer=True)
        with self.subTest(platform="absent"):
            self.assertEqual(delivery.exported_image_load_ids(self.image_archive(entries), config), ids)
        index = json.loads(entries["index.json"])
        index["manifests"][1]["platform"] = {"os": "unknown", "architecture": "unknown"}
        entries["index.json"] = json.dumps(index).encode()
        with self.subTest(platform="unknown"):
            self.assertEqual(delivery.exported_image_load_ids(self.image_archive(entries), config), ids)

    def test_load_rejects_invalid_top_level_referrers(self):
        entries, config, _ = self.docker_export(top_referrer=True)
        nested, referrer = json.loads(entries["index.json"])["manifests"]
        subject = referrer["annotations"]["io.containerd.manifest.subject"]
        for field, value, error in (
            ("platform", {"os": "linux", "architecture": "arm64"}, "one runnable image"),
            ("annotations", {"io.containerd.manifest.subject": "sha256:" + "a" * 64}, "Invalid Docker export attestation"),
            ("digest", subject, "Invalid Docker export attestation platform"),
        ):
            index = {"schemaVersion": 2, "manifests": [nested, {**referrer, field: value}]}
            entries["index.json"] = json.dumps(index).encode()
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_platform_labelled_fake_attestation(self):
        for platform in ({"os": "linux", "architecture": "arm64"}, {"os": "unknown", "architecture": "unknown"}):
            entries, config, _ = self.docker_export(fake_attestation_platform=platform)
            with self.subTest(platform=platform), self.assertRaisesRegex(ValueError, "one runnable image"):
                delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_nested_docker_export_with_two_runnable_images(self):
        entries, config, _ = self.docker_export(extra_image=True)
        with self.assertRaisesRegex(ValueError, "one runnable image"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_damaged_nested_docker_export(self):
        entries, config, _ = self.docker_export()
        nested = json.loads(entries["index.json"])["manifests"][0]["digest"]
        blob = "blobs/" + nested.replace(":", "/")
        with self.subTest(damage="tampered bytes"), self.assertRaisesRegex(ValueError, "does not match its digest"):
            delivery.exported_image_load_ids(self.image_archive({**entries, blob: b"{}"}), config)
        del entries[blob]
        with self.subTest(damage="missing blob"), self.assertRaisesRegex(ValueError, "missing blob"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_overdeep_docker_export_index(self):
        entries, config, _ = self.docker_export(depth=7)
        delivery.exported_image_load_ids(self.image_archive(entries), config)
        entries, config, _ = self.docker_export(depth=8)
        with self.assertRaisesRegex(ValueError, "Invalid Docker export index"):
            delivery.exported_image_load_ids(self.image_archive(entries), config)

    def test_load_rejects_nested_docker_export_with_wrong_config(self):
        entries, _, _ = self.docker_export()
        with self.assertRaisesRegex(ValueError, "expected config digest"):
            delivery.exported_image_load_ids(self.image_archive(entries), "sha256:" + "a" * 64)

    def test_load_rejects_named_oci_descriptors_before_docker_load(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        for annotation in ("io.containerd.image.name", "org.opencontainers.image.ref.name"):
            entries, config, _ = self.docker_export(image_annotations={annotation: "fixture:latest"})
            with self.subTest(annotation=annotation), patch.object(author, "docker") as docker:
                docker.return_value = f"Loaded image ID: {config}\n"
                with self.assertRaisesRegex(ValueError, "image tags"):
                    engine.load(self.image_archive(entries), config)
                docker.assert_not_called()

    def test_load_rejects_non_null_repo_tags_before_docker_load(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        config = "sha256:" + "a" * 64
        for tags in (["fixture:latest"], []):
            archive = self.image_archive({"manifest.json": json.dumps([{"RepoTags": tags}]).encode()})
            with self.subTest(tags=tags), patch.object(author, "docker") as docker:
                docker.return_value = f"Loaded image ID: {config}\n"
                with self.assertRaisesRegex(ValueError, "image tags"):
                    engine.load(archive, config)
                docker.assert_not_called()

    def test_reload_uses_the_daemon_id_without_replacing_the_manifest_id(self):
        entries, guest_id, ids = self.docker_export()
        archive = self.image_archive(entries)
        first_id, second_id = sorted(ids - {guest_id})
        engine = checker.DockerChecks(author, self.env, self.root)
        driver = '[["driver-type", "io.containerd.snapshotter.v1"]]'
        info = call("info", "--format", "{{json .DriverStatus}}")
        replies = [driver, f"Loaded image ID: {guest_id}\n", f"Loaded image ID: {first_id}\n",
                   f"Loaded image ID: {second_id}\n"]
        with patch.object(author, "docker", side_effect=replies) as docker:
            with self.assertRaisesRegex(ValueError, "unexpected image identity"):
                engine.load(archive, guest_id)
            self.assertEqual(engine.load(archive, guest_id), first_id)
            self.assertEqual(engine.load(archive, guest_id), second_id)
            self.assertEqual(docker.call_args_list.count(info), 1)
            self.assertFalse(any(args[:2] == ("image", "inspect") for args, _ in docker.call_args_list))
        with patch.object(author, "run_command") as run_command:
            engine.close()
        run_command.assert_not_called()

    def test_load_rejects_oci_index_pointing_to_another_config(self):
        archive, daemon_id = self.oci_archive("sha256:" + "b" * 64)
        engine = checker.DockerChecks(author, self.env, self.root)
        with patch.object(author, "docker", return_value=f"Loaded image ID: {daemon_id}\n"):
            with self.assertRaisesRegex(ValueError, "config digest"):
                engine.load(archive, "sha256:" + "a" * 64)

    def test_load_rejects_malformed_oci_index(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        for raw in (b"[]", b'{"manifests": [{}]}', b'{"manifests": [{"digest": 1}]}'):
            archive = self.image_archive({"index.json": raw, "manifest.json": b"[{}]"})
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "Docker export"):
                engine.load(archive, "sha256:" + "a" * 64)

    def test_load_classic_archive_requires_one_expected_identity(self):
        image = "sha256:" + "a" * 64
        loaded = f"Loaded image ID: {image}\n"
        archive = self.image_archive({"manifest.json": b"[{}]"})
        engine = checker.DockerChecks(author, self.env, self.root)
        with patch.object(author, "docker", side_effect=['[["Backing Filesystem", "extfs"]]', loaded]):
            self.assertEqual(engine.load(archive, image), image)
        for output in (loaded + loaded, loaded + "Loaded image ID: invalid\n",
                       "Loaded image ID: sha256:" + "b" * 64 + "\n"):
            with self.subTest(output=output), patch.object(author, "docker", return_value=output):
                with self.assertRaisesRegex(ValueError, "unexpected image identity"):
                    engine.load(archive, image)

    def test_scratch_cleanup_reclaims_foreign_directories(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.scratch_image = "stage-image"
        scratch = self.root / "scratch"
        answer = scratch / "workspace" / "answer"
        answer.mkdir(parents=True)
        (answer / "result").write_text("candidate")
        answer.parent.chmod(0o555)
        (scratch / "link").symlink_to(self.source, target_is_directory=True)
        lstat = Path.lstat

        def file_info(path):
            info = lstat(path)
            if path == answer:
                return SimpleNamespace(st_uid=os.getuid() + 1, st_mode=info.st_mode)
            return info

        with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
              patch.object(engine, "create", return_value="reclaim") as create,
              patch.object(author, "docker") as docker,
              patch.object(checker.subprocess, "run") as copy,
              patch.object(Path, "lstat", file_info)):
            temporary.return_value.name = str(scratch)
            temporary.return_value.cleanup.side_effect = PermissionError("container owns answer")
            with checker.docker_scratch("test-", lambda: engine) as path:
                self.assertEqual(path, scratch)
        self.assertEqual(create.call_args.args[:3],
                         ("stage-image", ["/unused"], [(scratch, "/cleanup", True)]))
        self.assertEqual(create.call_args.kwargs["user"], f"{os.getuid()}:{os.getgid()}")
        docker.assert_called_once_with("rm", "reclaim", timeout=15)
        copy.assert_called_once()
        self.assertEqual(copy.call_args.args[0], ["docker", "cp", "-a", "-", "reclaim:/cleanup/workspace"])
        self.assertEqual(copy.call_args.kwargs["stderr"], subprocess.PIPE)
        with tarfile.open(fileobj=io.BytesIO(copy.call_args.kwargs["input"])) as archive:
            member, = archive.getmembers()
        self.assertEqual((member.name, member.uid, member.gid, member.mode),
                         ("answer", os.getuid(), os.getgid(), 0o700))
        self.assertTrue(member.isdir())
        self.assertFalse(scratch.exists())
        self.assertTrue(self.source.is_dir())
        self.assertIn("Reclaiming scratch", (engine.logs / "001-scratch-reclaim.log").read_text())

    def test_scratch_reclaim_reports_docker_stderr(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        scratch = self.root / "scratch"
        child = scratch / "owned-by-container"
        child.mkdir(parents=True)
        failure = subprocess.CalledProcessError(1, ["docker", "cp"], stderr=b"daemon rejected copy")
        info = SimpleNamespace(st_uid=os.getuid() + 1, st_mode=child.stat().st_mode)
        with (patch.object(Path, "lstat", return_value=info),
              patch.object(engine, "create", return_value="reclaim"),
              patch.object(author, "docker", side_effect=ValueError("helper removal failed")),
              patch.object(checker.subprocess, "run", side_effect=failure)):
            with self.assertRaisesRegex(ValueError, "daemon rejected copy"):
                engine.reclaim_scratch(scratch)
        self.assertIn("helper removal failed", (engine.logs / "002-cleanup.log").read_text())

    def test_reclaim_helper_removal_failure_raises_without_original_error(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.scratch_image = "stage-image"
        scratch = self.root / "scratch"
        child = scratch / "owned-by-container"
        child.mkdir(parents=True)
        lstat = Path.lstat

        def file_info(path):
            info = lstat(path)
            if path == child:
                return SimpleNamespace(st_uid=os.getuid() + 1, st_mode=info.st_mode)
            return info

        with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
              patch.object(engine, "create", return_value="reclaim"),
              patch.object(author, "docker", side_effect=ValueError("helper removal failed")),
              patch.object(checker.subprocess, "run"),
              patch.object(Path, "lstat", file_info)):
            temporary.return_value.name = str(scratch)
            temporary.return_value.cleanup.side_effect = PermissionError("container owns answer")
            with self.assertRaisesRegex(ValueError, "helper removal failed"):
                with checker.docker_scratch("test-", lambda: engine):
                    pass

    def test_run_removal_failure_raises_without_original_error(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        state = json.dumps({"OOMKilled": False, "Running": False, "Error": "", "ExitCode": 0})

        def docker(*args, **kwargs):
            if args[0] == "inspect":
                return state
            raise ValueError("container removal failed")

        with (patch.object(engine, "create", return_value="container"),
              patch.object(engine, "command", return_value=(0, "log")),
              patch.object(author, "docker", side_effect=docker)):
            with self.assertRaisesRegex(ValueError, "container removal failed"):
                engine.run("image", ["run"], [], "/work")

    def test_candidate_limit_removal_failure_is_raised(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        with (patch.object(engine, "create", return_value="container"),
              patch.object(engine, "command",
                           side_effect=author.CheckError("Timed out after 5s: docker start")),
              patch.object(author, "docker", side_effect=ValueError("container removal failed"))):
            with self.assertRaisesRegex(ValueError, "container removal failed"):
                engine.run("image", ["run"], [], "/work")

    def test_run_removal_failure_keeps_original_error(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        with (patch.object(engine, "create", return_value="container"),
              patch.object(engine, "command", side_effect=author.CheckError("execution exploded")),
              patch.object(author, "docker", side_effect=ValueError("container removal failed"))):
            with self.assertRaisesRegex(author.CheckError, "execution exploded"):
                engine.run("image", ["run"], [], "/work")
        self.assertIn("container removal failed", (engine.logs / "001-cleanup.log").read_text())

    def test_close_reports_failed_image_removal(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.tags = ["image-one"]
        with patch.object(author, "run_command", return_value=(1, "image is in use")):
            with self.assertRaisesRegex(ValueError, "image is in use"):
                engine.close()

    def test_close_ignores_missing_image(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.tags = ["image-one"]
        with patch.object(author, "run_command", return_value=(1, "No such image: image-one")):
            engine.close()

    def test_close_reports_raised_image_removal_error(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.tags = ["image-one"]
        with patch.object(author, "run_command", side_effect=ValueError("daemon unavailable")):
            with self.assertRaisesRegex(ValueError, "Docker image cleanup failed: daemon unavailable"):
                engine.close()

    def test_close_removes_tags_in_reverse_build_order(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.tags = ["dependency", "evaluator", "reference"]
        with patch.object(author, "run_command", return_value=(0, "")) as run_command:
            engine.close()
        self.assertEqual([entry.args[0][-1] for entry in run_command.call_args_list],
                         ["reference", "evaluator", "dependency"])

    def test_build_adds_verify_scope_label_only_when_set(self):
        inspected = json.dumps([{"Id": "sha256:" + "a" * 64, "Os": "linux",
                                 "Architecture": "arm64", "Config": {}}])
        for scope in ("this-run", None):
            output = self.root / ("labeled" if scope else "unlabeled")
            output.mkdir()
            with patch.dict("os.environ"):
                if scope:
                    os.environ["OPENRSI_VERIFY_IMAGE_SCOPE"] = scope
                else:
                    os.environ.pop("OPENRSI_VERIFY_IMAGE_SCOPE", None)
                engine = checker.DockerChecks(author, self.env, output)
            with (patch.object(checker, "check_dockerfile"),
                  patch.object(engine, "command", return_value=(0, "")) as command,
                  patch.object(author, "docker", return_value=inspected)):
                engine.build(self.source, "Dockerfile")
            argv = command.call_args.args[1]
            if scope:
                self.assertEqual(argv[argv.index("--label") + 1], "org.openrsi.verify.scope=this-run")
            else:
                self.assertNotIn("--label", argv)

    def test_scratch_reclaim_survives_removal_of_its_logs(self):
        scratch = self.root / "scratch"
        scratch.mkdir()
        engine = checker.DockerChecks(author, self.env, scratch)
        engine.scratch_image = "stage-image"

        def partial_cleanup():
            engine.logs.rmdir()
            raise PermissionError("container owns answer")

        with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
              patch.object(sys, "stderr", io.StringIO()) as stderr):
            temporary.return_value.name = str(scratch)
            temporary.return_value.cleanup.side_effect = partial_cleanup
            with checker.docker_scratch("test-", lambda: engine):
                pass
        self.assertFalse(scratch.exists())
        self.assertIn("Reclaiming scratch", stderr.getvalue())

    def test_scratch_cleanup_keeps_primary_error_when_reclaim_fails(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        engine.scratch_image = "stage-image"
        with (patch.object(checker.tempfile, "TemporaryDirectory") as temporary,
              patch.object(engine, "reclaim_scratch", side_effect=ValueError("reclaim failed"))):
            temporary.return_value.name = str(self.root)
            temporary.return_value.cleanup.side_effect = PermissionError("container owns answer")
            with self.assertRaisesRegex(ValueError, "^evaluation failed$"):
                with checker.docker_scratch("test-", lambda: engine):
                    raise ValueError("evaluation failed")
        self.assertIn("reclaim failed", (engine.logs / "001-cleanup.log").read_text())

    def test_verify_keeps_primary_error_when_scratch_cleanup_fails(self):
        from verify import problems

        with (patch.object(problems, "ROOT", self.root),
              patch.object(sys, "argv", ["verify/problems.py"]),
              patch.object(sys, "stderr", io.StringIO()),
              patch.object(problems.Verification, "clean_tree"),
              patch.object(problems.Verification, "doctor", side_effect=problems.VerificationError("check failed")),
              patch.object(problems.Verification, "sweep_scoped_images"),
              patch.object(problems.tempfile, "TemporaryDirectory") as temporary):
            temporary.return_value.name = str(self.root / "scratch")
            failure = PermissionError("scratch cleanup failed")
            temporary.return_value.__exit__.side_effect = failure
            temporary.return_value.cleanup.side_effect = failure
            self.assertEqual(problems.main(), 1)
        latest = self.root / ".verify/evidence.json"
        evidence = json.loads(latest.read_text())
        retained, = (self.root / ".verify/runs").glob("run-*/evidence.json")
        self.assertEqual(evidence, json.loads(retained.read_text()))
        self.assertEqual(list((self.root / ".verify").glob("evidence.json.*")), [])
        self.assertEqual(evidence["error"], "check failed")
        self.assertEqual(evidence["cleanup_error"], "scratch cleanup failed")

    def test_verify_sweep_removes_scoped_dangling_images(self):
        from verify import problems

        verify = problems.Verification(self.root)
        scope = verify.env["OPENRSI_VERIFY_IMAGE_SCOPE"]
        first, second = "sha256:" + "a" * 64, "sha256:" + "b" * 64
        with patch.object(verify, "run", side_effect=[(0, f"{first}\n{second}\n"), (0, "")]) as run:
            verify.sweep_scoped_images()
        self.assertEqual(run.call_args_list[0].args[0], "docker-scoped-image-list-final")
        list_argv = run.call_args_list[0].args[1]
        remove_argv = run.call_args_list[1].args[1]
        self.assertIn(f"label=org.openrsi.verify.scope={scope}", list_argv)
        self.assertIn("--no-trunc", list_argv)
        self.assertIn("dangling=true", list_argv)
        self.assertEqual(remove_argv, ["docker", "image", "rm", "--no-prune", first, second])

    def test_verify_records_only_the_unprepared_private_adapter_skip(self):
        from verify import problems

        reason = "Consensus adapter tests need its pinned upstream: run develop.py --upstream CHECKOUT prepare."
        identity = "test_consensus_fast_draft.ConsensusFastDraftTests.test_offline_draft_checks"
        log = f"test_offline_draft_checks ({identity}) ... skipped {reason!r}\nRan 135 tests in 1.0s\nOK (skipped=1)\n"
        verify = problems.Verification(self.root)
        with patch.object(problems, "ROOT", self.root), patch.object(verify, "must_run", return_value=log):
            verify.suite(self.root / "protected")
        self.assertEqual(verify.evidence["skips"], {identity: reason})
        self.assertEqual(verify.evidence["counts"]["unit_tests_skipped"], 1)

        upstream = self.root / "beta/consensus-fast-full/content/problem/resources/upstream"
        upstream.mkdir(parents=True)
        with patch.object(problems, "ROOT", self.root), patch.object(verify, "must_run", return_value=log):
            with self.assertRaisesRegex(problems.VerificationError, "Unexpected skipped test"):
                verify.suite(self.root / "protected")

    def test_verify_rejects_unexpected_or_unidentified_skips(self):
        from verify import problems

        for log in (
            "test_missing_stage_tool (test_protected_stages_docker.DockerFailureTests.test_missing_stage_tool)"
            " ... skipped 'Requires Docker'\nRan 1 test in 0.1s\nOK (skipped=1)\n",
            "Ran 1 test in 0.1s\nOK (skipped=1)\n",
            "Ran 1 test in 0.1s\nFAILED (errors=1)\n",
        ):
            verify = problems.Verification(self.root)
            with self.subTest(log=log), patch.object(verify, "must_run", return_value=log):
                with self.assertRaises(problems.VerificationError):
                    verify.suite(self.root / "protected")

    def test_verify_sweep_reports_failure(self):
        from verify import problems

        verify = problems.Verification(self.root)
        with patch.object(verify, "run", return_value=(1, "daemon unavailable")):
            with self.assertRaisesRegex(problems.VerificationError, "daemon unavailable"):
                verify.sweep_scoped_images()

    def test_verify_sweep_failure_turns_passing_run_red(self):
        from verify import problems

        with (patch.object(problems, "ROOT", self.root),
              patch.object(sys, "argv", ["verify/problems.py"]),
              patch.object(sys, "stderr", io.StringIO()),
              patch.object(problems.Verification, "clean_tree"),
              patch.object(problems.Verification, "doctor", return_value="arm64"),
              patch.object(problems.Verification, "drive"),
              patch.object(problems.Verification, "sweep_scoped_images",
                           side_effect=problems.VerificationError("sweep failed"))):
            self.assertEqual(problems.main(), 1)
        evidence = json.loads((self.root / ".verify/evidence.json").read_text())
        self.assertFalse(evidence["passed"])
        self.assertEqual(evidence["image_sweep_error"], "sweep failed")
        self.assertEqual(evidence["error"], "sweep failed")

    def test_check_sweeps_scoped_images_after_each_child(self):
        from verify import problems

        verify = problems.Verification(self.root)
        verify.scratch = self.root
        verify.relative = str
        mode = "native" if problems.native_architecture() == "arm64" else "emulated"

        def run_child(name, argv, env=None):
            output = Path(argv[argv.index("--output") + 1])
            output.mkdir(parents=True)
            passed = name == "passing-check"
            author.write_json(output / "report.json",
                              {"passed": passed, "checks": [], "files": {},
                               "runtime": {"architecture": "arm64", "execution_mode": mode}})
            return (0, "") if passed else (1, "")

        with (patch.object(verify, "run", side_effect=run_child),
              patch.object(verify, "sweep_scoped_images") as sweep):
            verify.check("passing-check", problems.ECHO)
            verify.check("fault-check", problems.ECHO, expected_exit=1)
        self.assertEqual(sweep.call_args_list, [call("passing-check"), call("fault-check")])

    def test_verify_doctor_never_sweeps_scoped_images(self):
        from verify import problems

        def fake_doctor(verify, scratch):
            verify.evidence["pins"] = {"problems_commit": "commit", "base_image": "image",
                                       "enchantment": "reader", "python": "3", "uv": "uv 0", "docker": "29"}
            return "arm64"

        with (patch.object(problems, "ROOT", self.root),
              patch.object(sys, "argv", ["verify/problems.py", "--doctor"]),
              patch.object(sys, "stderr", io.StringIO()),
              patch.object(problems.Verification, "clean_tree"),
              patch.object(problems.Verification, "doctor", fake_doctor),
              patch.object(problems.Verification, "sweep_scoped_images") as sweep):
            self.assertEqual(problems.main(), 0)
        sweep.assert_not_called()

    def test_verify_doctor_requires_referrer_support_on_containerd(self):
        from verify import problems

        containerd = [["driver-type", "io.containerd.snapshotter.v1"]]
        cases = [(containerd, "28.5.2", False), (containerd, "29.0.4", False),
                 (containerd, "29.1.0", True), ([], "28.5.2", True)]
        for driver_status, version, supported in cases:
            verify = problems.Verification(self.root)
            runtime = {"daemon_architecture": "arm64", "os": "linux", "engine_version": version}
            with (self.subTest(driver_status=driver_status, version=version),
                  patch.object(problems.platform, "system", return_value="Darwin"),
                  patch.object(problems, "native_architecture", return_value="arm64"),
                  patch.object(problems, "fixture_base_image", return_value="test-image"),
                  patch.object(checker, "docker_runtime", return_value=runtime),
                  patch.object(verify, "must_run", return_value=json.dumps(driver_status)) as run):
                if supported:
                    self.assertEqual(verify.doctor(self.root), "arm64")
                    self.assertEqual("containerd-referrer" in verify.evidence["skips"], not driver_status)
                else:
                    with self.assertRaisesRegex(problems.VerificationError, f"Found {version}"):
                        verify.doctor(self.root)
                    self.assertNotIn("docker-arm64-preflight", [args[0] for args, _ in run.call_args_list])

    def test_scratch_reclaim_chmods_host_directories_without_docker(self):
        engine = checker.DockerChecks(author, self.env, self.root)
        scratch = self.root / "scratch"
        workspace = scratch / "workspace"
        workspace.mkdir(parents=True)
        workspace.chmod(0o555)
        with (patch.object(engine, "create") as create,
              patch.object(author, "docker") as docker,
              patch.object(checker.subprocess, "run") as docker_copy):
            engine.reclaim_scratch(scratch)
        create.assert_not_called()
        docker.assert_not_called()
        docker_copy.assert_not_called()
        self.assertEqual(workspace.stat().st_mode & 0o777, 0o700)

    def test_target_architecture_is_for_local_docker_checks_only(self):
        with patch.object(checker, "docker_runtime", side_effect=ValueError("stop")) as runtime:
            report = checker.check(author, self.source, self.root / "native", runtime="docker",
                                   local_only=True, target_architecture="amd64")
        self.assertEqual(report.get("target_architecture"), "amd64")
        self.assertEqual(runtime.call_args.args[1]["requirements"]["architecture"], "amd64")
        self.assertEqual(contract.environment(self.source, author)["requirements"]["architecture"], "arm64")
        with patch.object(checker, "DockerChecks", side_effect=AssertionError("must not build")):
            report = checker.check(author, self.source, self.root / "publication", runtime="docker",
                                   target_architecture="amd64")
        self.assertIn("requires --runtime docker --local-only", report["error"])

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
        opener = Opener()
        with patch.object(checker.urllib.request, "build_opener", return_value=opener):
            checker.downloads({"downloads": [item]}, cache, self.root / "first")
        self.assertIn(("User-Agent", "openrsi-problem-check/1.0"), opener.addheaders)
        with patch.object(checker.urllib.request, "build_opener") as opener:
            checker.downloads({"downloads": [item]}, cache, self.root / "second")
            opener.return_value.open.assert_not_called()
        (cache / item["sha256"]).write_bytes(b"tampered cache")
        class BadOpener:
            def open(self, *args, **kwargs):
                return io.BytesIO(data[:-1])
        with patch.object(checker.urllib.request, "build_opener", return_value=BadOpener()):
            with self.assertRaisesRegex(ValueError, "checksum"):
                checker.downloads({"downloads": [item]}, cache, self.root / "third")
        self.assertFalse((self.root / "third/toolchain.tar").exists())
        for status in (404, 429):
            with self.subTest(status=status), patch.object(checker.urllib.request, "build_opener") as opener:
                request = opener.return_value.open
                request.side_effect = checker.urllib.error.HTTPError(item["url"], status, "failed", {}, None)
                with self.assertRaises(checker.urllib.error.HTTPError):
                    checker.downloads({"downloads": [item]}, cache, self.root / f"failed-{status}")
                request.assert_called_once()
                self.assertFalse((self.root / f"failed-{status}/toolchain.tar").exists())

    def test_cache_manifest_and_architecture_filter(self):
        data = b"official cached artifact"
        item = {"path": "cache/a.ltar", "url": "https://example.com/a",
                "sha256": hashlib.sha256(data).hexdigest()}
        manifest = self.root / "cache.json.gz"
        manifest.write_bytes(gzip.compress(json.dumps([item]).encode()))
        other = {"path": "amd64.zip", "url": "https://example.com/amd64",
                 "sha256": "b" * 64, "architectures": ["amd64"]}
        recipe = {"downloads": [{"manifest": manifest.name}, other]}
        cache = self.root / "cache"
        cache.mkdir()
        (cache / item["sha256"]).write_bytes(data)
        with patch.object(checker.urllib.request, "build_opener") as opener:
            checker.downloads(recipe, cache, self.root / "prepared", "arm64")
            opener.return_value.open.assert_not_called()
        self.assertEqual((self.root / "prepared/cache/a.ltar").read_bytes(), data)
        self.assertFalse((self.root / "prepared/amd64.zip").exists())
        manifest.write_bytes(gzip.compress(json.dumps([item, item]).encode()))
        with self.assertRaisesRegex(ValueError, "overlap"):
            contract.dependency_downloads(recipe, self.root)
        manifest.write_bytes(gzip.compress(json.dumps([{**item, "path": "../escape"}]).encode()))
        with self.assertRaisesRegex(ValueError, "path"):
            contract.dependency_downloads(recipe, self.root)
        manifest.write_bytes(gzip.compress(b" " * (8 * contract.MIB + 1)))
        with self.assertRaisesRegex(ValueError, "exceeds"):
            contract.dependency_downloads(recipe, self.root)

    def test_download_manifest_errors_produce_failed_check_reports(self):
        original = json.loads((self.source / "environment.json").read_text())
        manifest = self.source / "cache.json.gz"
        cases = [
            (b"", {"manifest": manifest.name}, "manifest"),
            (gzip.compress(b"[]")[:-4], {"manifest": manifest.name}, "manifest"),
            (b"", {"path": "x", "url": 7, "sha256": "a" * 64}, "HTTPS"),
        ]
        for index, (content, entry, message) in enumerate(cases):
            with self.subTest(index=index):
                manifest.write_bytes(content)
                value = copy.deepcopy(original)
                value["dependencies"]["downloads"] = [entry]
                author.write_json(self.source / "environment.json", value)
                with patch.object(checker, "docker_runtime", side_effect=AssertionError("no Docker needed")):
                    report = checker.check(author, self.source, self.root / str(index), runtime="docker")
                self.assertFalse(report["passed"])
                self.assertIn(message, report["error"])
                self.assertTrue((self.root / str(index) / "report.json").is_file())

    def test_download_paths_keep_original_restrictions(self):
        for character in "\\\0\n\r,":
            name = "cache" + character + "entry"
            entry = {"path": name, "url": "https://example.com/x", "sha256": "a" * 64}
            with self.subTest(character=repr(character)), self.assertRaisesRegex(ValueError, "path"):
                contract.dependency_downloads({"downloads": [entry]}, self.root)
            with self.subTest(manifest=repr(character)), self.assertRaisesRegex(ValueError, "manifest"):
                contract.dependency_downloads({"downloads": [{"manifest": name + ".json.gz"}]}, self.root)

    def test_failed_download_cancels_queued_downloads(self):
        shutting_down = threading.Event()

        class SingleWorker(ThreadPoolExecutor):
            def __init__(self, **_kwargs):
                super().__init__(max_workers=1)

            def shutdown(self, *args, **kwargs):
                shutting_down.set()
                return super().shutdown(*args, **kwargs)

        class Opener:
            def open(self, url, **_kwargs):
                if url.endswith("/0"):
                    raise OSError("first download failed")
                if not shutting_down.wait(5):
                    raise TimeoutError("downloader did not shut down")
                return io.BytesIO(url.encode())

        entries = [{"path": f"{index}.bin", "url": f"https://example.com/{index}",
                    "sha256": hashlib.sha256(f"https://example.com/{index}".encode()).hexdigest()}
                   for index in range(12)]
        stage = self.root / "prepared"
        with patch.object(checker, "ThreadPoolExecutor", SingleWorker), \
                patch.object(checker.urllib.request, "build_opener", return_value=Opener()), \
                self.assertRaisesRegex(OSError, "first download failed"):
            checker.downloads({"downloads": entries}, self.root / "cache", stage)
        # One request may already be in flight; the remaining queued work must not run.
        self.assertLessEqual(len(list(stage.glob("*.bin"))), 1)

    def test_multi_architecture_selects_daemon_or_explicit_platform(self):
        info = {"Architecture": "aarch64", "OSType": "linux",
                "ServerVersion": "test", "MemTotal": 8 * 1024**3, "NCPU": 4}
        for requested, expected in ((None, "arm64"), ("linux/amd64", "amd64")):
            env = copy.deepcopy(self.env)
            env["requirements"]["architecture"] = ["arm64", "amd64"]
            values = {"DOCKER_HOST": "unix:///test"}
            if requested:
                values["DOCKER_DEFAULT_PLATFORM"] = requested
            with patch.dict(checker.os.environ, values, clear=True), \
                    patch.object(author, "docker", return_value=json.dumps(info)):
                runtime = checker.docker_runtime(author, env, self.root)
            self.assertEqual(runtime["architecture"], expected)
            self.assertEqual(env["requirements"]["architecture"], expected)
            self.assertEqual(runtime["execution_mode"], "native" if expected == "arm64" else "emulated")
        env["requirements"]["architecture"] = ["arm64", "amd64"]
        with patch.dict(checker.os.environ, {"DOCKER_HOST": "unix:///test",
                                           "DOCKER_DEFAULT_PLATFORM": "linux/riscv64"}), \
                patch.object(author, "docker", return_value=json.dumps(info)), \
                self.assertRaisesRegex(ValueError, "not among"):
            checker.docker_runtime(author, env, self.root)

    def test_docker_runtime_reports_unavailable_daemon_instead_of_json_error(self):
        valid = {"Architecture": "aarch64", "OSType": "linux",
                 "ServerVersion": "test", "MemTotal": 8 * 1024**3, "NCPU": 4}
        zero = {"Architecture": "", "OSType": "", "ServerVersion": "", "MemTotal": 0, "NCPU": 0}
        cannot_connect = ("Cannot connect to the Docker daemon at unix:///test/docker.sock. "
                          "Is the docker daemon running?")
        cases = (
            ("", "Docker info --format failed: Docker at unix:///test/docker.sock returned no output"),
            ("oops", "Docker info --format failed:"),
            ("null", "Docker info --format failed:"),
            (cannot_connect + "\n" + json.dumps(zero),
             r"(?i)cannot connect to the Docker daemon|no such file or directory|connection refused"),
            (json.dumps({"ServerErrors": [cannot_connect], "ClientInfo": {}}),
             r"(?i)cannot connect to the Docker daemon|no such file or directory|connection refused"),
            (json.dumps({**valid, "ServerErrors": ["daemon exploded", "try again"]}),
             "Docker info --format failed: daemon exploded; try again"),
            (json.dumps({key: value for key, value in valid.items() if key != "NCPU"}),
             r"incomplete daemon information \(NCPU\)"),
            (json.dumps(zero), r"incomplete daemon information \(Architecture\)"),
            ("Cannot\x07 connect to the Docker daemon\n" + json.dumps(zero),
             "Cannot connect to the Docker daemon"),
            ("x" * 600 + "\n" + json.dumps(zero), r"^Docker info --format failed: x{500}$"),
        )
        for raw, pattern in cases:
            with self.subTest(raw=raw), \
                    patch.dict(checker.os.environ, {"DOCKER_HOST": "unix:///test/docker.sock"}, clear=True), \
                    patch.object(author, "docker", return_value=raw), \
                    self.assertRaisesRegex(author.CheckError, pattern):
                checker.docker_runtime(author, copy.deepcopy(self.env), self.root)

    def test_docker_nonzero_exit_keeps_docker_stderr(self):
        with patch.dict(checker.os.environ, {"DOCKER_HOST": "unix:///test/docker.sock"}, clear=True), \
                patch.object(author, "run_command", return_value=(1, "permission denied on docker.sock")), \
                self.assertRaisesRegex(author.CheckError, "permission denied on docker.sock"):
            checker.docker_runtime(author, copy.deepcopy(self.env), self.root)

    def test_docker_runtime_names_context_endpoint_when_docker_host_unset(self):
        def docker(*args):
            if args[0] == "context":
                return json.dumps("unix:///context/docker.sock")
            return ""

        with patch.dict(checker.os.environ, {}, clear=True), \
                patch.object(author, "docker", side_effect=docker), \
                self.assertRaisesRegex(author.CheckError,
                                       "Docker at unix:///context/docker.sock returned no output"):
            checker.docker_runtime(author, copy.deepcopy(self.env), self.root)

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

    def test_linked_artifact_never_crosses_to_scorer(self):
        class Engine:
            def run(self, image, argv, mounts, workdir, **kwargs):
                if workdir != "/work":
                    raise AssertionError("Linked artifacts must never reach the scorer.")
                (mounts[1][0] / "submission").symlink_to("/etc/hosts")
                return 0, ""
        policy = author.validate(self.source)[0]["evaluator"]
        result = checker.score(author, Engine(), "image", policy, self.source / "tests/valid",
                               self.root / "linked-artifact", self.env)
        self.assertEqual(result, {"status": "invalid", "reason": "candidate_artifact_missing_or_linked"})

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

    def test_environment_and_track_runtime_envelopes_fail_closed_on_tier_overflow(self):
        self.assertIsNone(self.env["runtime"])
        path = self.source / "environment.json"
        base = json.loads(path.read_text())

        # Heavy protected-stage problem (10 GiB stage + 2 GiB scorer = 12 GiB/slot, 6 CPUs/slot)
        # x 3 slots + 8 CPU / 24 GiB workspace + 2 GiB overhead = 62 GiB / 26 CPUs <= memory-large (32 CPUs / 256 GiB).
        heavy = {
            **base,
            "requirements": {
                **base.get("requirements", {}),
                "capabilities": contract.CAPABILITIES,
            },
            "limits": {
                **base.get("limits", {}),
                "scorer": {"memory_mib": 2048, "timeout_seconds": 1200, "cpus": 2},
            },
            "protected_stages": {
                "proof": {
                    "command": ["python", "/opt/problem/proof.py"],
                    "limits": {"memory_mib": 10240, "cpus": 4, "timeout_seconds": 1800},
                }
            },
            "runtime": {
                "workspace": {"cpus": 8, "memory_mib": 24576, "storage_mib": 32768},
                "evaluation": {"max_parallel_evaluations": 3, "max_parallel_model_requests": 16},
                "vm_tier": "memory-large",
            },
        }
        author.write_json(path, heavy)
        parsed = contract.environment(self.source, author)
        self.assertEqual(parsed["runtime"]["vm_tier"], "memory-large")
        self.assertEqual(parsed["runtime"]["workspace"]["memory_mib"], 24576)
        self.assertEqual(parsed["runtime"]["evaluation"]["max_parallel_evaluations"], 3)

        # Offline Docker check preflights local Docker against offline limits/stages, not hosted workspace size.
        local_docker = {
            "backend": "docker", "os": "linux", "architecture": "arm64",
            "capabilities": contract.CAPABILITIES, "memory_mib": 16384, "cpus": 8,
            "local_free_disk_mib": 4096,
        }
        self.assertEqual(contract.compatibility(parsed, local_docker), [])

        # Fitting 62 GiB combined (24 GiB workspace + 3 x 12 GiB slots + 2 GiB overhead) into "large" (32 GiB) must fail closed.
        overflow = copy.deepcopy(heavy)
        overflow["runtime"]["vm_tier"] = "large"
        overflow["runtime"]["workspace"]["cpus"] = 8
        author.write_json(path, overflow)
        with self.assertRaisesRegex(ValueError, "vm_tier"):
            contract.environment(self.source, author)

        # Track-level runtime overrides inherit problem runtime defaults and re-verify combined slot memory,
        # including via CLI `problem.py validate` without manually passing problem_env.
        author.write_json(path, heavy)
        problem_def = author.json_read(self.source / "definition.json")
        problem_env = contract.environment(self.source, author)
        track_dir = self.root / "heavy-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        base_track = {
            **author.json_read(track_dir / "track.json"),
            "id": "heavy-track",
            "problem": {
                "id": problem_def["id"],
                "release": problem_def["release"],
                "contract_sha256": "a" * 64,
            },
        }
        author.write_json(track_dir / "track.json", base_track)
        inherited = contract.research_track(track_dir, author)
        self.assertEqual(inherited["runtime"], problem_env["runtime"])

        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(track_dir)])
        self.assertEqual(status, 0, output)
        self.assertTrue(json.loads(output)["valid"])

        author.write_json(track_dir / "track.json", {
            **base_track,
            "runtime": {"evaluation": {"max_parallel_evaluations": 4}, "vm_tier": "compute-large"},
        })
        # Inherited 8 CPU / 24 GiB workspace + 4 * (6 CPU / 12 GiB) slots + 2 GiB overhead:
        # 32 CPUs <= 32, but 75776 MiB > 65536 MiB ("compute-large") -> rejected by CLI too!
        with self.assertRaisesRegex(ValueError, "compute-large.*75776 MiB"):
            contract.research_track(track_dir, author)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(track_dir)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("compute-large", output)
        self.assertIn("75776 MiB", output)

        # CPU-only overflow (16 workspace CPUs + 4 * 6 slot CPUs = 40 > 32 vCPUs, even when memory fits) fails closed.
        author.write_json(track_dir / "track.json", {
            **base_track,
            "runtime": {
                "workspace": {"cpus": 16, "memory_mib": 4096},
                "evaluation": {"max_parallel_evaluations": 4},
                "vm_tier": "compute-large",
            },
        })
        with self.assertRaisesRegex(ValueError, "compute-large.*40 cpus required"):
            contract.research_track(track_dir, author)

        # Restore memory-overflow track for --problem-dir and ambiguity checks.
        author.write_json(track_dir / "track.json", {
            **base_track,
            "runtime": {"evaluation": {"max_parallel_evaluations": 4}, "vm_tier": "compute-large"},
        })

        # Explicit --problem-dir also resolves a bound problem outside sibling directories.
        isolated = self.root / "nested" / "isolated-track"
        shutil.copytree(track_dir, isolated)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(isolated),
             "--problem-dir", str(self.source)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("compute-large", output)
        self.assertIn("75776 MiB", output)

        # --problem-dir rejects mismatched problem id/release and standalone problem folders.
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(isolated),
             "--problem-dir", str(ROOT / "beta/echo.42")])
        self.assertNotEqual(status, 0, output)
        self.assertIn("echo.42", output)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(self.source),
             "--problem-dir", str(self.source)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("--problem-dir", output)

        # Duplicate local sibling matches fail closed until disambiguated with --problem-dir.
        dup = self.root / "duplicate-source"
        shutil.copytree(self.source, dup)
        with self.assertRaisesRegex(ValueError, "Multiple problem directories match"):
            contract.research_track(track_dir, author)
        with self.assertRaisesRegex(ValueError, "compute-large.*75776 MiB"):
            contract.research_track(track_dir, author, problem_dir=self.source)
        shutil.rmtree(dup)

        # Tracks declaring runtime overrides fail closed when their bound problem cannot be resolved,
        # and validate cleanly once --problem-dir is provided.
        unresolved = self.root / "nested" / "unresolved-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", unresolved)
        author.write_json(unresolved / "track.json", {
            **base_track,
            "id": "unresolved-runtime-track",
            "problem": {
                "id": "unpublished-heavy-problem",
                "release": "v9",
                "contract_sha256": "c" * 64,
            },
            "runtime": {
                "workspace": {"cpus": 8, "memory_mib": 16384},
                "evaluation": {"max_parallel_evaluations": 2},
                "vm_tier": "compute-large",
            },
        })
        with self.assertRaisesRegex(ValueError, "could not be resolved.*--problem-dir"):
            contract.research_track(unresolved, author)
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(unresolved)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("could not be resolved", output)
        self.assertIn("--problem-dir", output)

        custom_problem = self.root / "elsewhere" / "unpublished-heavy"
        shutil.copytree(self.source, custom_problem)
        author.write_json(custom_problem / "definition.json", {
            **problem_def, "id": "unpublished-heavy-problem", "release": "v9",
        })
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(unresolved),
             "--problem-dir", str(custom_problem)])
        self.assertEqual(status, 0, output)
        self.assertTrue(json.loads(output)["valid"])

        # Tracks binding a repository beta problem (consensus-fast-full) auto-resolve its 12 GiB protected-stage slots.
        cf_track = self.root / "cf-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", cf_track)
        author.write_json(cf_track / "track.json", {
            **base_track,
            "id": "consensus-fast-overflow",
            "problem": {
                "id": "consensus-fast-full",
                "release": "draft-v1",
                "contract_sha256": "b" * 64,
            },
            "runtime": {
                "workspace": {"cpus": 8, "memory_mib": 24576},
                "evaluation": {"max_parallel_evaluations": 4},
                "vm_tier": "compute-large",
            },
        })
        status, output = author.run_command(
            [sys.executable, str(ROOT / "script/problem.py"), "validate", str(cf_track)])
        self.assertNotEqual(status, 0, output)
        self.assertIn("compute-large", output)
        self.assertIn("75776 MiB", output)


if __name__ == "__main__":
    unittest.main()
