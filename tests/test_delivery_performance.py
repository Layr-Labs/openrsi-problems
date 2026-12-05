"""Parity and work-count checks for delivery operations."""
import base64
import fcntl
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
import problem as author
import problem_delivery as delivery


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "script" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


publisher = load_script("publish-problem")
guides = load_script("export-client-guides")
api = delivery.package_api()
import release_history  # noqa: E402
EVALUATOR = gzip.compress(b"Fixture evaluator", mtime=0)
IMAGE = "sha256:" + "a" * 64


def sign(key, manifest):
    raw = delivery.canonical(manifest)
    return {"document": base64.b64encode(raw).decode(), "signature": key.sign(api.DOMAIN + raw).hex()}


def guide_fixture(root, sources):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args])

    bindings = [{"id": "fixture", "release": f"v{index}", "snapshot": f"{index:064x}", "source": source}
                for index, source in enumerate(sources)]
    (root / "catalog").mkdir()
    (root / "catalog/legacy-guides.json").write_text(json.dumps({"schema_version": 1, "packages": bindings}))
    git("init", "-q")
    git("add", ".")
    git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture")
    return git


class DeliveryPerformanceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.folder = self.root / "draft"
        self.content = self.folder / "content"
        (self.content / "problem").mkdir(parents=True)
        (self.content / "problem/description.md").write_text("Fixture problem\n")
        (self.content / "workspace").mkdir()
        (self.content / "workspace/seed").write_bytes(b"\0seed")
        self.definition = author.json_read(ROOT / "examples/addition-chain/definition.json")
        self.output = self.root / "delivery"
        self.output.mkdir()
        self.package = self.output / "package.tar"
        self.store = self.root / "store"
        self.store.mkdir()
        self.catalog = self.store / "catalog.json"
        self.key = Ed25519PrivateKey.generate()
        self.key_path = self.root / "key"
        self.key_path.write_bytes(self.key.private_bytes_raw())
        self.key_path.chmod(0o600)
        self.source = self.root / "source.json"
        author.write_json(self.source, {"public_key": self.key.public_key().public_bytes_raw().hex()})

    def prepare(self):
        def export_image(image, target):
            target.write_bytes(EVALUATOR)
            return IMAGE

        with patch.object(delivery, "export_image", side_effect=export_image):
            return delivery.prepare(author, self.folder, self.definition, "fixture", self.output)

    def test_hashing_writer_counts_only_bytes_written(self):
        stream = io.BytesIO()
        writer = delivery._HashingWriter(stream)
        with patch.object(stream, "write", side_effect=lambda data: io.BytesIO.write(stream, data[:3])):
            self.assertEqual(writer.write(b"abcdef"), 3)
        self.assertEqual(writer.tell(), len(stream.getvalue()))
        self.assertEqual(writer.digest.digest(), hashlib.sha256(stream.getvalue()).digest())

    def test_prepare_writes_legacy_tar_and_manifest_without_rereading(self):
        legacy = self.root / self.package.name
        with tarfile.open(legacy, "w", format=tarfile.USTAR_FORMAT) as archive:
            members = [("evaluator.tar.gz", EVALUATOR)]
            members += [(name, (self.content / name).read_bytes()) for name in sorted(author.source_files(self.content))]
            for name, raw in members:
                entry = tarfile.TarInfo(name)
                entry.mode, entry.size = 0o644, len(raw)
                archive.addfile(entry, io.BytesIO(raw))
        expected_archive = legacy.read_bytes()
        expected_metadata = {"sha256": hashlib.sha256(expected_archive).hexdigest(), "bytes": len(expected_archive)}
        real_open = Path.open

        def open_path(path, mode="r", *args, **kwargs):
            if path == self.package:
                self.assertEqual(mode, "wb")
            return real_open(path, mode, *args, **kwargs)

        with patch.object(Path, "open", open_path):
            manifest = self.prepare()
        expected = {**self.definition, "version": 1, "interface": "openrsi-problem-v1",
                    "archive": expected_metadata, "evaluator": {**self.definition["evaluator"], "image": IMAGE}}
        self.assertEqual(self.package.read_bytes(), expected_archive)
        self.assertEqual((self.output / "manifest.json").read_bytes(), delivery.canonical(expected))
        self.assertEqual(manifest, expected)

    def test_publish_stages_outside_lock_and_rechecks_conflicts_under_lock(self):
        manifest = self.prepare()
        report = {"verification_gaps": [], "runtime": {"backend": "fixture"}}
        target = self.store / (manifest["archive"]["sha256"] + ".tar")
        lock_path = self.store / ".publish.lock"
        real_copy, real_extract = shutil.copyfile, api.extract
        real_read, real_hash = release_history._rows, delivery.file_hash

        def assert_unlocked():
            with lock_path.open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)

        def assert_locked():
            with self.assertRaises(BlockingIOError):
                assert_unlocked()

        def copy(source, destination):
            assert_unlocked()
            return real_copy(source, destination)

        for conflict, message in [
            ("duplicate", "Release already exists; choose a new release identifier."),
            ("full", "The v1 catalog is full; retire a release first."),
            ("archive", "Existing content-addressed archive is corrupt."),
            ("none", None),
        ]:
            with self.subTest(conflict=conflict):
                self.catalog.unlink(missing_ok=True)
                target.unlink(missing_ok=True)
                packages = [sign(self.key, manifest)] * (100 if conflict == "full" else 1)
                expected = {"version": 1, "packages": packages if conflict in {"duplicate", "full"} else []}

                def extract(*args):
                    assert_unlocked()
                    real_extract(*args)
                    with lock_path.open("a") as other:
                        fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        author.write_json(self.catalog, expected)
                        if conflict == "archive":
                            target.write_bytes(b"Corrupt")

                def read(path, *args):
                    assert_locked()
                    return real_read(path, *args)

                def hash_archive(path):
                    assert_locked()
                    return real_hash(path)

                with (patch.object(delivery, "verified_delivery", return_value=(manifest, report)),
                      patch.object(shutil, "copyfile", side_effect=copy) as copied,
                      patch.object(api, "extract", side_effect=extract) as extracted,
                      patch.object(release_history, "_rows", side_effect=read),
                      patch.object(delivery, "file_hash", side_effect=hash_archive)):
                    if message is None:
                        delivery.publish(self.output, self.folder, self.key_path, self.store, author)
                    else:
                        with self.assertRaises(ValueError) as error:
                            delivery.publish(self.output, self.folder, self.key_path, self.store, author)
                        self.assertEqual(str(error.exception), message)
                    copied.assert_called_once()
                    extracted.assert_called_once()
                if message is None:
                    expected["packages"] = packages
                    self.assertEqual(target.read_bytes(), self.package.read_bytes())
                elif conflict == "archive":
                    self.assertEqual(target.read_bytes(), b"Corrupt")
                else:
                    self.assertFalse(target.exists())
                self.assertEqual(json.loads(self.catalog.read_bytes()), expected)
                self.assertFalse(any(path.is_dir() for path in self.store.iterdir()))

    def test_publish_rejects_catalog_before_staging(self):
        manifest = self.prepare()
        signed = sign(self.key, manifest)
        result = (manifest, {"verification_gaps": []})
        for packages, kind, message in [
            ([signed], ValueError, "Release already exists; choose a new release identifier."),
            ([signed] * 100, ValueError, "The v1 catalog is full; retire a release first."),
            ([{**signed, "signature": "ff" * 64}], api.Rejected, "Problem publisher signature or manifest is invalid."),
        ]:
            with self.subTest(message=message):
                author.write_json(self.catalog, {"version": 1, "packages": packages})
                with (patch.object(delivery, "verified_delivery", return_value=result),
                      patch.object(shutil, "copyfile", wraps=shutil.copyfile) as copied,
                      patch.object(api, "extract", wraps=api.extract) as extracted):
                    with self.assertRaises(kind) as error:
                        delivery.publish(self.output, self.folder, self.key_path, self.store, author)
                    self.assertEqual(str(error.exception), message)
                    copied.assert_not_called()
                    extracted.assert_not_called()

    def test_publish_reports_existing_release_before_staging_error(self):
        manifest = self.prepare()
        author.write_json(self.catalog, {"version": 1, "packages": [sign(self.key, manifest)]})
        result = (manifest, {"verification_gaps": []})
        with (patch.object(delivery, "verified_delivery", return_value=result),
              patch.object(tempfile, "TemporaryDirectory", side_effect=OSError("Staging unavailable"))):
            with self.assertRaisesRegex(ValueError, r"^Release already exists; choose a new release identifier\.$"):
                delivery.publish(self.output, self.folder, self.key_path, self.store, author)
            self.catalog.unlink()
            with self.assertRaisesRegex(OSError, "^Staging unavailable$"):
                delivery.publish(self.output, self.folder, self.key_path, self.store, author)

    def test_verify_extracts_shared_archive_once_and_preserves_rejections(self):
        manifest = self.prepare()
        archive = self.store / (manifest["archive"]["sha256"] + ".tar")
        shutil.copyfile(self.package, archive)
        first = sign(self.key, manifest)
        next_release = {**manifest, "release": "next"}
        second = sign(self.key, next_release)
        wrong_size = {**manifest["archive"], "bytes": manifest["archive"]["bytes"] + 1}
        for case, packages, message in [
            ("shared", [first, second], None),
            ("signature", [first, {**second, "signature": "ff" * 64}],
             "Problem publisher signature or manifest is invalid."),
            ("duplicate", [first, first], "Duplicate release."),
            ("size", [first, sign(self.key, {**next_release, "archive": wrong_size})],
             "Problem package size mismatch."),
            ("corrupt", [first, second], "Problem package digest mismatch."),
        ]:
            with self.subTest(case=case):
                if case == "corrupt":
                    archive.write_bytes(b"Corrupt")
                author.write_json(self.catalog, {"version": 1, "packages": packages})
                argv = ["publish-problem.py", "verify", "--store", str(self.store), "--source", str(self.source)]
                with (patch.object(sys, "argv", argv), patch.object(publisher, "extract", wraps=api.extract) as extract,
                      redirect_stdout(io.StringIO()) as output):
                    if message is None:
                        publisher.main()
                        self.assertEqual(output.getvalue(), '{"verified_packages": 2}\n')
                    else:
                        kind = ValueError if case == "duplicate" else api.Rejected
                        with self.assertRaises(kind) as error:
                            publisher.main()
                        self.assertIs(type(error.exception), kind)
                        self.assertEqual(str(error.exception), message)
                        self.assertEqual(output.getvalue(), "")
                    self.assertEqual(extract.call_count, 2 if case == "size" else 1)

    def test_guides_match_git_show_bytes_with_duplicate_paths(self):
        source = "problems/fixture/content/problem/authoring.json"
        guide = self.root / source
        guide.parent.mkdir(parents=True)
        guide.write_text('{"guidance":"Café","list":[1,2]}\n')
        git = guide_fixture(self.root, [source, source])
        commit = git("rev-parse", "HEAD").decode().strip()
        bindings = "catalog/legacy-guides.json"
        original = {name: git("show", f"{commit}:{name}") for name in (bindings, source)}
        expected = {"schema_version": 1, "repository": guides.REPOSITORY, "commit": commit,
                    "files": {name: hashlib.sha256(raw).hexdigest() for name, raw in original.items()},
                    "packages": [
                        {**{k: binding[k] for k in ("id", "release", "snapshot")},
                         "authoring": json.loads(original[source])}
                        for binding in json.loads(original[bindings])["packages"]
                    ]}
        guide.write_text("{}")
        with patch.object(subprocess, "Popen", wraps=subprocess.Popen) as popen:
            actual = guides.export(self.root, "HEAD")
        self.assertEqual([call.args[0][3] for call in popen.call_args_list], ["rev-parse", "cat-file"])
        self.assertEqual(
            (json.dumps(actual, ensure_ascii=False, indent=2) + "\n").encode(),
            (json.dumps(expected, ensure_ascii=False, indent=2) + "\n").encode())

    def test_guides_preserve_missing_and_non_blob_errors(self):
        missing = "beta/missing/content/problem/authoring.json"
        non_blob = "beta/tree/content/problem/authoring.json"
        empty = "beta/empty/content/problem/authoring.json"
        gitlink = "beta/gitlink/content/problem/authoring.json"
        tree = self.root / non_blob
        tree.mkdir(parents=True)
        (tree / "member").write_text("file")
        (self.root / empty).parent.mkdir(parents=True)
        (self.root / empty).touch()
        git = guide_fixture(self.root, [missing])
        path = self.root / "catalog/legacy-guides.json"
        for source, kind in [
            (missing, subprocess.CalledProcessError),
            (non_blob, json.JSONDecodeError),
            (empty, json.JSONDecodeError),
            (gitlink, subprocess.CalledProcessError),
        ]:
            with self.subTest(source=source):
                value = author.json_read(path)
                value["packages"][0]["source"] = source
                author.write_json(path, value)
                git("add", ".")
                if source == gitlink:
                    git("update-index", "--add", "--cacheinfo", f"160000,{'1' * len(git('rev-parse', 'HEAD').strip())},{gitlink}")
                git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "-c", "commit.gpgsign=false", "commit", "--amend", "--no-edit", "-q")
                commit = git("rev-parse", "HEAD").decode().strip()
                with self.assertRaises(kind) as before:
                    json.loads(git("show", f"{commit}:{source}"))
                with self.assertRaises(kind) as after:
                    guides.export(self.root, "HEAD")
                self.assertEqual(str(after.exception), str(before.exception))
