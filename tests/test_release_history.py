"""A published release keeps its bytes after retirement: the prepared publisher, retire and history.json."""
import base64
import errno
import fcntl
import gzip
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
import problem as author  # noqa: E402
import problem_delivery as delivery  # noqa: E402

api = delivery.package_api()
import release_history  # noqa: E402

EVALUATOR = gzip.compress(b"Fixture evaluator", mtime=0)
IMAGE = "sha256:" + "a" * 64
REPUBLISHED = "Release was already published with different contents; choose a new release identifier."


class ReleaseHistoryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.store = self.root / "store"
        self.catalog, self.history = self.store / "catalog.json", self.store / "history.json"
        self.key = Ed25519PrivateKey.generate()
        self.public = self.key.public_key().public_bytes_raw().hex()
        self.key_path = self.root / "key"
        self.key_path.write_bytes(self.key.private_bytes_raw())
        self.key_path.chmod(0o600)

    def package(self, release, text):
        """Prepare a package for `release` whose bytes depend on `text`."""
        name = f"{release}-{text}"
        folder, output = self.root / "source" / name, self.root / "delivery" / name
        (folder / "content/problem").mkdir(parents=True)
        (folder / "content/problem/description.md").write_text(text)
        output.mkdir(parents=True)
        definition = {**author.json_read(ROOT / "examples/addition-chain/definition.json"), "release": release}

        def export_image(image, target):
            target.write_bytes(EVALUATOR)
            return IMAGE

        with patch.object(delivery, "export_image", side_effect=export_image):
            return output, folder, delivery.prepare(author, folder, definition, "fixture", output)

    def publish(self, package):
        output, folder, manifest = package
        report = {"verification_gaps": [], "runtime": {"backend": "fixture"}}
        with patch.object(delivery, "verified_delivery", return_value=(manifest, report)):
            return delivery.publish(output, folder, self.key_path, self.store, author)

    def signed(self, manifest):
        raw = delivery.canonical(manifest)
        return {"document": base64.b64encode(raw).decode(), "signature": self.key.sign(api.DOMAIN + raw).hex()}

    def retire(self, package):
        manifest = package[2]
        return release_history.retire(self.store, self.public, manifest["id"], manifest["release"])

    def rows(self, path):
        value = json.loads(path.read_bytes())
        self.assertEqual(set(value), {"version", "packages"})
        self.assertEqual(value["version"], 1)
        return [api.verify(row, self.public) for row in value["packages"]]

    def archives(self):
        return sorted(path.name for path in self.store.glob("*.tar"))

    def files(self):
        return {path.name: path.read_bytes() for path in self.store.iterdir() if path.is_file()}

    def assert_refused(self, package, message=REPUBLISHED):
        """Publishing must fail with `message`, or with a refused link when it is None, and write nothing."""
        before = self.files()
        with self.assertRaises(OSError if message is None else ValueError) as error:
            self.publish(package)
        if message is None:
            self.assertEqual(error.exception.errno, errno.ELOOP)
        else:
            self.assertEqual(str(error.exception), message)
        self.assertEqual(self.files(), before)

    def test_retired_release_returns_only_with_the_same_bytes(self):
        first, changed = self.package("v1", "A"), self.package("v1", "B")
        digest = self.publish(first)["package_sha256"]
        published = self.catalog.read_bytes()
        self.assertEqual(self.retire(first), {"id": first[2]["id"], "release": "v1", "package_sha256": digest})
        self.assertEqual(self.rows(self.catalog), [])
        self.assertEqual(self.rows(self.history), [first[2]])
        self.assert_refused(changed)
        self.assertEqual(self.archives(), [digest + ".tar"])
        self.publish(first)
        self.assertEqual(json.loads(self.catalog.read_bytes()), json.loads(published))
        self.assert_refused(changed, "Release already exists; choose a new release identifier.")
        with self.assertRaisesRegex(ValueError, r"^Release is not in the catalog\.$"):
            self.retire(self.package("v9", "A"))

    def test_new_release_identifier_publishes_after_retirement(self):
        first, changed = self.package("v1", "A"), self.package("v2", "B")
        self.publish(first)
        self.retire(first)
        self.publish(changed)
        self.assertEqual(self.rows(self.catalog), [changed[2]])
        self.assertEqual(self.rows(self.history), [first[2], changed[2]])
        self.assertEqual(len(self.archives()), 2)

    def test_retirement_waits_for_the_writer_so_an_unrelated_retirement_persists(self):
        other, target = self.package("other", "A"), self.package("v1", "A")
        self.publish(other)
        write_json, flock, waited = author.write_json, fcntl.flock, []

        def retire_other_then_write(path, value):
            # The writer has read the catalog and still holds the lock. A retirement that ran now would be undone.
            self.assertEqual(self.rows(self.catalog), [other[2]])
            with patch.object(fcntl, "flock", lambda lock, _: flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)):
                with self.assertRaises(BlockingIOError):
                    self.retire(other)
            waited.append(path)
            write_json(path, value)

        with patch.object(author, "write_json", side_effect=retire_other_then_write):
            self.publish(target)
        self.assertEqual(waited, [self.catalog])
        self.retire(other)
        self.assertEqual(self.rows(self.catalog), [target[2]])
        self.assertEqual(self.rows(self.history), [other[2], target[2]])

    def test_release_is_on_record_before_the_catalog_lists_it(self):
        first, changed = self.package("v1", "A"), self.package("v1", "B")
        with patch.object(author, "write_json", side_effect=OSError("Catalog write failed")):
            with self.assertRaisesRegex(OSError, "^Catalog write failed$"):
                self.publish(first)
        self.assertFalse(self.catalog.exists())
        self.assertEqual(self.rows(self.history), [first[2]])
        self.assert_refused(changed)
        self.publish(first)
        self.assertEqual(self.rows(self.catalog), [first[2]])
        self.assertEqual(self.rows(self.history), [first[2]])

    def test_store_older_than_the_history_starts_from_its_live_rows(self):
        first, changed, unrelated = self.package("v1", "A"), self.package("v1", "B"), self.package("v2", "A")
        self.publish(first)
        self.history.unlink()
        self.publish(unrelated)
        self.assertEqual(self.rows(self.history), [first[2], unrelated[2]])
        self.history.unlink()
        self.retire(first)
        self.assertEqual(self.rows(self.history), [first[2], unrelated[2]])
        self.assert_refused(changed)

    def test_unusable_history_refuses_publication_and_retirement(self):
        first, changed, unrelated = self.package("v1", "A"), self.package("v1", "B"), self.package("v2", "A")
        self.publish(first)
        self.publish(unrelated)
        self.retire(first)
        good = self.history.read_bytes()
        value = json.loads(good)
        document = base64.b64encode(delivery.canonical(changed[2])).decode()
        edited = {"document": document, "signature": value["packages"][0]["signature"]}
        other_key = Ed25519PrivateKey.generate()
        resigned = {"document": document, "signature": other_key.sign(api.DOMAIN + delivery.canonical(changed[2])).hex()}
        elsewhere = self.root / "elsewhere.json"
        elsewhere.write_bytes(good)

        def write(value):
            self.history.write_text(json.dumps(value))

        def link(target):
            self.history.unlink()
            self.history.symlink_to(target)

        def directory():
            self.history.unlink()
            self.history.mkdir()

        invalid = "Invalid history.json."
        signature = "Problem publisher signature or manifest is invalid."
        for name, damage, message in [
            ("not JSON", lambda: self.history.write_bytes(b"{"), "Invalid JSON document."),
            ("truncated", lambda: self.history.write_bytes(good[:-20]), "Invalid JSON document."),
            ("not an object", lambda: write([]), invalid),
            ("extra key", lambda: write({**value, "note": 1}), invalid),
            ("wrong version", lambda: write({**value, "version": 2}), invalid),
            ("packages not a list", lambda: write({**value, "packages": {}}), invalid),
            ("edited row", lambda: write({**value, "packages": [edited]}), signature),
            ("row signed by another key", lambda: write({**value, "packages": [resigned]}), signature),
            ("two contents for one release",
             lambda: write({**value, "packages": [*value["packages"], self.signed(changed[2])]}), invalid),
            ("directory", directory, "Expected a bounded regular file."),
            ("link to a valid history", lambda: link(elsewhere), None),
            ("dangling link", lambda: link(self.root / "missing.json"), None),
        ]:
            with self.subTest(name):
                damage()
                self.assert_refused(changed, message)
                self.assert_refused(first, message)
                with self.assertRaises(OSError if message is None else ValueError):
                    self.retire(unrelated)
                self.assertEqual(self.rows(self.catalog), [unrelated[2]])
                self.assertEqual(elsewhere.read_bytes(), good)
                if self.history.is_symlink() or self.history.is_file():
                    self.history.unlink()
                else:
                    self.history.rmdir()
                self.history.write_bytes(good)
        self.assert_refused(changed)
        self.publish(first)

    def test_history_and_catalog_must_agree(self):
        first, changed = self.package("v1", "A"), self.package("v1", "B")
        self.publish(first)
        history = self.history.read_bytes()
        self.retire(first)
        self.history.unlink()
        self.publish(changed)
        self.history.write_bytes(history)
        for refused in (lambda: self.publish(self.package("v2", "A")), lambda: self.retire(changed)):
            with self.assertRaisesRegex(ValueError, r"^A catalog row differs from the release history\.$"):
                refused()
        self.assertEqual(self.rows(self.catalog), [changed[2]])
        self.assertEqual(self.history.read_bytes(), history)


if __name__ == "__main__":
    unittest.main()
