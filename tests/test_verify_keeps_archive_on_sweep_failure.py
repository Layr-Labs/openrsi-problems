from contextlib import redirect_stderr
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
        self.assertNotIn("discarded_archives", evidence)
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
        self.assertNotIn("discarded_archives", evidence)
        self.assertIn(str(primary), stderr)
        self.assert_archives_intact(run, archives)

    def test_prove_final_sweep_failure_in_external_scratch(self):
        stderr = io.StringIO()
        with (tempfile.TemporaryDirectory() as temporary,
              redirect_stderr(stderr),
              patch.object(problems.subprocess, "run", side_effect=AssertionError("Proof started a subprocess"))):
            scratch = Path(temporary)
            verify = problems.Verification(scratch)
            verify.prove_final_sweep_failure(scratch)
            self.assertIs(verify.evidence["faults"]["final-sweep-failure"]["turned_red"], True)
        self.assertEqual(stderr.getvalue(), "")

    def test_unexpected_exception_propagates_after_writing_evidence(self):
        archives = {Path("fixture/package.tar"): b"diagnostic archive"}
        for error in (RuntimeError("unexpected verification error"), KeyboardInterrupt()):
            expected = f"{type(error).__name__}: {error}" if str(error) else type(error).__name__
            for stage in ("drive", "sweep", "discard"):
                with self.subTest(stage=stage, error=type(error).__name__):
                    with patch.object(problems.Verification, "discard_archives") as discard:
                        discard.side_effect = error if stage == "discard" else None
                        _, evidence, run, _ = self.run_verification(
                            archives,
                            drive_error=error if stage == "drive" else None,
                            sweep_error=error if stage == "sweep" else None,
                            expected_exception=error,
                        )
                    if stage == "discard":
                        discard.assert_called_once_with()
                    else:
                        discard.assert_not_called()
                    self.assertIs(evidence["passed"], False)
                    self.assertEqual(evidence["error"], expected)
                    self.assertNotIn("discarded_archives", evidence)
                    self.assert_archives_intact(run, archives)

    def test_discard_refuses_outside_reports_and_archive_symlinks(self):
        for location in ("outside report", "linked directory", "linked archive"):
            with self.subTest(location=location), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                run = root / "run"
                run.mkdir()
                outside = root / "outside"
                outside.mkdir()
                archive = outside / "package.tar"
                archive.write_bytes(b"outside archive")
                report = outside / "report.json"
                report.write_bytes(REPORT_BYTES)
                if location == "linked directory":
                    link = run / "linked"
                    link.symlink_to(outside, target_is_directory=True)
                    report = link / report.name
                if location == "linked archive":
                    report = run / report.name
                    report.write_bytes(REPORT_BYTES)
                    report.with_name(archive.name).symlink_to(archive)
                verify = problems.Verification(run)
                verify.evidence["checks"]["fixture"] = {"report": str(report), "files": {archive.name: {}}}

                with self.assertRaises(problems.VerificationError):
                    verify.discard_archives()

                self.assertEqual(archive.read_bytes(), b"outside archive")
                if location == "linked archive":
                    self.assertTrue(report.with_name(archive.name).is_symlink())

    def test_earlier_failure_runs_sweep_and_keeps_archives(self):
        archives = {Path("fixture/reference.tar.gz"): b"archive from earlier check"}
        error = problems.VerificationError("verification stage failed")
        exit_code, evidence, run, stderr = self.run_verification(archives, drive_error=error)
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(error))
        self.assertIn(str(error), stderr)
        self.assertNotIn("discarded_archives", evidence)
        self.assert_archives_intact(run, archives)

    def test_archive_discard_failure_fails_run(self):
        archives = {Path("fixture/package.tar"): b"diagnostic archive"}
        error = PermissionError("could not remove diagnostic archive")

        def fail_discard(verify):
            self.assertIs(verify.evidence["passed"], False)
            raise error

        with patch.object(problems.Verification, "discard_archives", fail_discard):
            exit_code, evidence, run, stderr = self.run_verification(archives)
        self.assertEqual(exit_code, 1)
        self.assertIs(evidence["passed"], False)
        self.assertEqual(evidence["error"], str(error))
        self.assertNotIn("image_sweep_error", evidence)
        self.assertNotIn("discarded_archives", evidence)
        self.assertIn(str(error), stderr)
        self.assert_archives_intact(run, archives)


if __name__ == "__main__":
    unittest.main()
