import gzip
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
import check_contract
import problem

MANIFEST = "dependencies.json.gz"
ERROR_PREFIX = f"Invalid dependency manifest {MANIFEST}:"
DOWNLOAD = {"path": "0", "url": "https://example.invalid", "sha256": "a" * 64}
GZIP_HEADER_SIZE = 10


def corrupt_manifests():
    rng = random.Random(20261204)
    entry = {**DOWNLOAD, "sha256": f"{rng.getrandbits(256):064x}"}
    valid = gzip.compress(json.dumps([entry]).encode(), mtime=0)
    first_byte = range(8 * GZIP_HEADER_SIZE, 8 * (GZIP_HEADER_SIZE + 1))
    remaining = range(first_byte.stop, 8 * len(valid))
    for index in [*first_byte, *rng.sample(remaining, 128)]:
        offset, bit = divmod(index, 8)
        damaged = valid[:offset] + bytes([valid[offset] ^ (1 << bit)]) + valid[offset + 1:]
        # Some bits in the DEFLATE stream are padding.
        try:
            gzip.decompress(damaged)
        except (OSError, EOFError, zlib.error):
            yield offset, bit, damaged


class CorruptGzipDependencyTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_corrupt_gzip_dependency_manifest_raises_value_error(self):
        manifest = self.root / MANIFEST
        value = {"downloads": [{"manifest": MANIFEST}]}
        for offset, bit, data in corrupt_manifests():
            with self.subTest(offset=offset, bit=bit):
                manifest.write_bytes(data)
                with self.assertRaises(ValueError) as error:
                    check_contract.dependency_downloads(value, self.root)
                self.assertTrue(str(error.exception).startswith(ERROR_PREFIX), str(error.exception))

    def test_problem_check_reports_corrupt_gzip_manifest_cleanly(self):
        source = self.root / "problem"
        shutil.copytree(ROOT / "examples/addition-chain", source)
        environment = source / "environment.json"
        value = problem.json_read(environment)
        value["dependencies"]["downloads"] = [{"manifest": MANIFEST}]
        problem.write_json(environment, value)
        valid = gzip.compress(json.dumps([DOWNLOAD]).encode(), mtime=0)
        (source / MANIFEST).write_bytes(valid[:GZIP_HEADER_SIZE] + b"\x07" + valid[GZIP_HEADER_SIZE + 1:])
        output = self.root / "check"
        result = subprocess.run(
            [sys.executable, ROOT / "script/problem.py", "check", source,
             "--runtime", "docker", "--no-register", "--local-only", "--output", output],
            env={**os.environ, "PATH": "", "TMPDIR": str(self.root)}, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertNotIn("Traceback", result.stdout + result.stderr)
        report = problem.json_read(output / "report.json")
        self.assertIs(report["passed"], False)
        self.assertTrue((report["error"] or "").startswith(ERROR_PREFIX), report)


if __name__ == "__main__":
    unittest.main()
