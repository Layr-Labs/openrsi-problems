import io
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import problems

REPORT_BYTES = b'{"result": "passed"}\n'


class KeepArchiveOnSweepFailureTests(unittest.TestCase):
    def run_verification(self, archives, *, sweep_error=None, drive_error=None, expected_exception=None):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))

        def doctor(verify, scratch):
            verify.evidence["pins"] = {
                "problems_commit": "commit", "base_image": "image", "enchantment": "reader",
                "python": "3", "uv": "uv", "docker": "docker",
            }
            return "arm64"

        def drive(verify, scratch, arch, prove):
            for relative, contents in archives.items():
                archive = verify.directory / relative
                archive.parent.mkdir(exist_ok=True)
                archive.write_bytes(contents)
                report_path = archive.parent / "report.json"
                report_path.write_bytes(REPORT_BYTES)
                report = verify.relative(report_path)
                check = verify.evidence["checks"].setdefault(relative.parent.name, {"report": report, "files": {}})
                check["files"][archive.name] = {}
            if drive_error:
                raise drive_error

        with (patch.object(problems, "ROOT", root),
              patch.object(sys, "argv", ["verify/problems.py"]),
              patch.object(sys, "stdout", io.StringIO()),
              patch.object(sys, "stderr", io.StringIO()) as stderr,
              patch.object(problems.Verification, "clean_tree"),
              patch.object(problems.Verification, "doctor", doctor),
              patch.object(problems.Verification, "drive", drive),
              patch.object(problems.Verification, "sweep_scoped_images", side_effect=sweep_error) as sweep):
            if expected_exception is None:
                exit_code = problems.main()
            else:
                with self.assertRaises(type(expected_exception)) as raised:
                    problems.main()
                self.assertIs(raised.exception, expected_exception)
                exit_code = None

        sweep.assert_called_once_with()
        run, = (root / ".verify/runs").iterdir()
        evidence = json.loads((run / "evidence.json").read_text())
        self.assertEqual(evidence, json.loads((root / ".verify/evidence.json").read_text()))
        self.assertEqual(list(run.glob("scratch-*")), [])
        return exit_code, evidence, run, stderr.getvalue()

    def assert_archives_intact(self, run, archives):
        for relative, contents in archives.items():
            archive = run / relative
            self.assertTrue(archive.is_file(), f"Missing diagnostic archive {relative}")
            self.assertEqual(archive.read_bytes(), contents)

    def assert_sweep_failure_keeps_archives(self, archives, error):
        exit_code, evidence, run, stderr = self.run_verification(archives, sweep_error=error)
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(error))
        self.assertEqual(evidence["image_sweep_error"], str(error))
        self.assertIn(str(error), stderr)
        self.assert_archives_intact(run, archives)

    def seeded_archives(self, seed):
        rng = random.Random(seed)
        names = ("package.tar", "reference.tar.gz", "dependencies.tar.gz")
        archives = {}
        for index in range(rng.randint(1, 6)):
            directory = Path(f"check-{index}-{rng.getrandbits(32):08x}")
            for name in rng.sample(names, rng.randint(1, len(names))):
                archives[directory / name] = rng.randbytes(rng.randint(0, 512))
        return archives

    def test_seeded_sweep_failure_keeps_archives(self):
        errors = (problems.VerificationError, OSError, subprocess.SubprocessError)
        for seed in range(48):
            with self.subTest(seed=seed):
                error = errors[seed % len(errors)](f"leftover image {seed}")
                self.assert_sweep_failure_keeps_archives(self.seeded_archives(seed), error)

    def test_seeded_sweep_success_discards_archives(self):
        for seed in range(48):
            with self.subTest(seed=seed):
                archives = self.seeded_archives(seed)
                exit_code, evidence, run, stderr = self.run_verification(archives)
                self.assertEqual(exit_code, 0, stderr)
                self.assertIs(evidence["passed"], True)
                for relative in archives:
                    self.assertFalse((run / relative).exists(), f"Successful sweep left {relative}")
                for directory in {relative.parent for relative in archives}:
                    self.assertEqual((run / directory / "report.json").read_bytes(), REPORT_BYTES)
                self.assertCountEqual(
                    evidence["discarded_archives"],
                    [str(Path(".verify/runs", run.name) / relative) for relative in archives],
                )

    def test_drive_and_sweep_failure_keep_primary_error_and_archives(self):
        archives = {Path("fixture/reference.tar.gz"): b"archive from earlier check"}
        primary = problems.VerificationError("verification stage failed")
        sweep = OSError("image sweep failed")
        exit_code, evidence, run, stderr = self.run_verification(archives, drive_error=primary, sweep_error=sweep)
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(primary))
        self.assertEqual(evidence["image_sweep_error"], str(sweep))
        self.assertIn(str(primary), stderr)
        self.assert_archives_intact(run, archives)

    def test_prove_final_sweep_failure_in_external_scratch(self):
        with (tempfile.TemporaryDirectory() as temporary,
              patch.object(sys, "stderr", io.StringIO()),
              patch.object(problems.subprocess, "run", side_effect=AssertionError("Proof started a subprocess"))):
            scratch = Path(temporary)
            verify = problems.Verification(scratch)
            verify.prove_final_sweep_failure(scratch)
            self.assertIs(verify.evidence["faults"]["final-sweep-failure"]["turned_red"], True)

    def test_unexpected_discard_exception_propagates_after_writing_evidence(self):
        for error in (RuntimeError("unexpected discard error"), KeyboardInterrupt()):
            with self.subTest(error=type(error).__name__):
                with patch.object(problems.Verification, "discard_archives", side_effect=error):
                    _, evidence, _, _ = self.run_verification({}, expected_exception=error)
                self.assertIs(evidence["passed"], False)
                self.assertEqual(evidence["error"], str(error) or type(error).__name__)

    def test_earlier_failure_runs_sweep_and_keeps_archives(self):
        archives = {Path("fixture/reference.tar.gz"): b"archive from earlier check"}
        error = problems.VerificationError("verification stage failed")
        exit_code, evidence, run, stderr = self.run_verification(archives, drive_error=error)
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(error))
        self.assertIn(str(error), stderr)
        self.assert_archives_intact(run, archives)

    def test_archive_discard_failure_fails_run(self):
        error = PermissionError("could not remove diagnostic archive")
        with patch.object(problems.Verification, "discard_archives", side_effect=error):
            exit_code, evidence, _, stderr = self.run_verification({})
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(error))
        self.assertNotIn("image_sweep_error", evidence)
        self.assertIn(str(error), stderr)


if __name__ == "__main__":
    unittest.main()
