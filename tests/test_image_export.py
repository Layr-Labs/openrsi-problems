"""Image staging caps and timeouts are distinct; failed exports leave no partial files."""
import gzip
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script"))
import problem_delivery as delivery


class ExportTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.target = self.root / "image.tar.gz"

    def process(self, payload, running=False):
        class Process:
            returncode = None if running else 0
            killed = False
            def poll(self):
                return self.returncode
            def kill(self):
                self.killed = True
                self.returncode = -9
            def wait(self):
                return self.returncode
        process = Process()
        def start(*args, stdout, **kwargs):
            stdout.write(payload)
            stdout.flush()
            return process
        return process, start

    def test_larger_raw_image_is_compressed_and_preserved_within_staging_cap(self):
        payload = b"a" * 20
        _, start = self.process(payload)
        with patch.object(delivery, "MAX_IMAGE_EXPORT", 32), \
             patch.object(delivery.subprocess, "Popen", side_effect=start), \
             patch.object(delivery, "exported_image_id", return_value="sha256:tested"):
            self.assertEqual(delivery.export_image("image", self.target), "sha256:tested")
        self.assertEqual(gzip.decompress(self.target.read_bytes()), payload)
        self.assertEqual(list(self.root.iterdir()), [self.target])

    def test_raw_size_failure_kills_export_and_removes_partial_data(self):
        process, start = self.process(b"a" * 33, running=True)
        with patch.object(delivery, "MAX_IMAGE_EXPORT", 32), \
             patch.object(delivery.subprocess, "Popen", side_effect=start):
            with self.assertRaisesRegex(ValueError, "exceeding.*staging limit") as error:
                delivery.export_image("image", self.target)
        self.assertNotIn("timed out", str(error.exception))
        self.assertTrue(process.killed)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_timeout_reports_time_and_progress_and_removes_partial_data(self):
        process, start = self.process(b"a", running=True)
        with patch.object(delivery.subprocess, "Popen", side_effect=start), \
             patch.object(delivery.time, "monotonic", side_effect=[0, 3]):
            with self.assertRaisesRegex(ValueError, "timed out after 1 seconds.*exported"):
                delivery.export_image("image", self.target, timeout=1)
        self.assertTrue(process.killed)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_compressed_package_limit_is_still_enforced(self):
        _, start = self.process(b"test")
        with patch.object(delivery, "MAX_PACKAGE", 1), \
             patch.object(delivery.subprocess, "Popen", side_effect=start):
            with self.assertRaisesRegex(ValueError, "Compressed image"):
                delivery.export_image("image", self.target)
        self.assertEqual(list(self.root.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
