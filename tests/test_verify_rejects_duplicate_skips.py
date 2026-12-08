from pathlib import Path
import random
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import problems
from verify.problems import CONSENSUS_SKIP_REASON, CONSENSUS_SKIP_TEST


TEST_CLASS, METHOD = CONSENSUS_SKIP_TEST.rsplit(".", 1)


def skip_line(identity):
    return f"{METHOD} ({identity}) ... skipped {CONSENSUS_SKIP_REASON!r}\n"


class DuplicateVerifySkipTests(unittest.TestCase):
    def assert_rejects_duplicate_skip(self, log):
        error = re.escape(f"Duplicate skipped test: {CONSENSUS_SKIP_TEST}")
        with self.assertRaisesRegex(problems.VerificationError, error):
            problems.parse_suite_log(log, upstream_present=False)

    def test_repeated_authorized_skip_fails_verification(self):
        self.assert_rejects_duplicate_skip(skip_line(CONSENSUS_SKIP_TEST) * 2 + "Ran 2 tests in 0.1s\nOK (skipped=2)\n")

    def test_any_duplicate_skip_count_fails_verification(self):
        for seed in range(42):
            rng = random.Random(seed)
            duplicates = 2 + seed % 14
            lines = [skip_line(rng.choice((CONSENSUS_SKIP_TEST, TEST_CLASS))) for _ in range(duplicates)]
            for index in range(rng.randint(1, 12)):
                method = f"test_pass_{index}"
                lines.append(f"{method} (test_example.ExampleTests.{method}) ... ok\n")
            rng.shuffle(lines)
            log = "".join(lines) + f"\nRan {len(lines)} tests in 0.1s\n\nOK (skipped={duplicates})\n"
            with self.subTest(seed=seed, duplicates=duplicates, total_tests=len(lines)):
                self.assert_rejects_duplicate_skip(log)

    def test_single_authorized_skip_still_passes(self):
        log = skip_line(TEST_CLASS) + "Ran 1 test in 0.1s\nOK (skipped=1)\n"
        self.assertEqual(problems.parse_suite_log(log, upstream_present=False),
                         (1, {CONSENSUS_SKIP_TEST: CONSENSUS_SKIP_REASON}))

    def test_unclosed_parentheses_do_not_capture_the_authorized_skip(self):
        for stray_lines in (1, 10, 100, 2000):
            with self.subTest(stray_lines=stray_lines):
                log = "a (b\n" * stray_lines + skip_line(TEST_CLASS) + "Ran 1 test in 0.1s\nOK (skipped=1)\n"
                self.assertEqual(problems.parse_suite_log(log, upstream_present=False),
                                 (1, {CONSENSUS_SKIP_TEST: CONSENSUS_SKIP_REASON}))

    def test_no_skips_passes(self):
        log = "test_pass (test_example.ExampleTests.test_pass) ... ok\nRan 1 test in 0.1s\nOK\n"
        self.assertEqual(problems.parse_suite_log(log, upstream_present=False), (1, {}))

    def test_earlier_success_cannot_mask_the_final_summary(self):
        for earlier, skips in (("OK", ""), ("OK (skipped=1)", skip_line(TEST_CLASS))):
            for final in ("OK (skipped=2)", "FAILED (failures=1)"):
                log = f"{skips}\nRan 1 test in 0.1s\n\n{earlier}\n\nRan 2 tests in 0.1s\n\n{final}\n"
                with self.subTest(earlier=earlier, final=final):
                    with self.assertRaisesRegex(problems.VerificationError, "Expected unittest success"):
                        problems.parse_suite_log(log, upstream_present=False)

    def test_earlier_run_count_does_not_override_final_summary(self):
        log = "Ran 1 test in 0.1s\n\nOK\n\nRan 12 tests in 0.2s\n\nOK\n"
        self.assertEqual(problems.parse_suite_log(log, upstream_present=False), (12, {}))

    def test_zero_tests_fails_verification(self):
        with self.assertRaisesRegex(problems.VerificationError, "Expected unittest success"):
            problems.parse_suite_log("Ran 0 tests in 0.000s\n\nOK\n", upstream_present=False)

    def test_malformed_summary_duration_fails_verification(self):
        for duration in (".", ".1", "1.", "1..2"):
            with self.subTest(duration=duration):
                log = f"Ran 1 test in {duration}s\n\nOK\n"
                with self.assertRaisesRegex(problems.VerificationError, "Expected unittest success"):
                    problems.parse_suite_log(log, upstream_present=False)

    def test_non_ascii_summary_digits_fail_verification(self):
        for summary in ("Ran ١ test in 0.1s\n\nOK (skipped=1)\n",
                        "Ran 1 test in 0.1s\n\nOK (skipped=١)\n"):
            with self.subTest(summary=summary):
                with self.assertRaisesRegex(problems.VerificationError, "Expected unittest success"):
                    problems.parse_suite_log(skip_line(TEST_CLASS) + summary, upstream_present=False)

    def test_non_ascii_skip_method_does_not_satisfy_skip_count(self):
        log = skip_line(TEST_CLASS).replace(METHOD, "test_١", 1) + "Ran 1 test in 0.1s\n\nOK (skipped=1)\n"
        with self.assertRaisesRegex(problems.VerificationError, "Expected unittest success"):
            problems.parse_suite_log(log, upstream_present=False)

    def test_suite_runs_make_without_directory_lines_and_unbuffered(self):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        verification = problems.Verification(directory)
        protected = directory / "protected"
        with patch.object(verification, "must_run", return_value="Ran 1 test in 0.1s\n\nOK\n") as run:
            verification.suite(protected)
        run.assert_called_once_with("make-check", ["make", "--no-print-directory", "check", "TEST_ARGS=-v"],
                                    env={"OPENRSI_STAGE_TEST_DELIVERY": protected, "PYTHONUNBUFFERED": "1"})

    def test_ecdsa_process_checks_use_the_pinned_isolated_container(self):
        directory = problems.ROOT / ".verify" / "fixture-process-tests"
        verification = problems.Verification(directory)
        image = "python@sha256:" + "a" * 64
        verification.evidence["pins"] = {"base_image": image}
        with patch.object(verification, "must_run", return_value="OK") as run:
            verification.ecdsa_process_tests("amd64")
        name, command = run.call_args.args
        self.assertEqual(name, "ecdsa-process-isolation")
        for option, value in (("--network", "none"), ("--user", "0:0"),
                              ("--memory", "2g"), ("--pids-limit", "128"),
                              ("--platform", "linux/amd64"), ("--pull", "never")):
            self.assertEqual(command[command.index(option) + 1], value)
        self.assertIn("--read-only", command)
        self.assertIn(f"type=bind,src={verification.cwd},dst=/source,readonly", command)
        self.assertEqual(command[-4:], [image, "python", "/source/verify/ecdsa_process_tests.py", "-v"])
        self.assertEqual(verification.evidence["skips"], {})

    def test_ecdsa_process_failure_is_not_waived_as_a_skip(self):
        verification = problems.Verification(problems.ROOT / ".verify" / "fixture-process-failure")
        verification.evidence["pins"] = {"base_image": "pinned-image"}
        with patch.object(verification, "must_run", side_effect=problems.VerificationError("isolation failed")):
            with self.assertRaisesRegex(problems.VerificationError, "isolation failed"):
                verification.ecdsa_process_tests("amd64")
        self.assertNotIn("ecdsa-process-isolation", verification.evidence["checks"])
        self.assertEqual(verification.evidence["skips"], {})

    def test_duplicate_authorized_skip_proof_turns_red(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        verification = problems.Verification(Path(directory))
        counts = verification.evidence["counts"].copy()
        verification.prove_duplicate_authorized_skip()
        self.assertEqual(verification.evidence["skips"], {})
        self.assertEqual(verification.evidence["counts"], counts)
        self.assertEqual(verification.evidence["faults"], {
            "duplicate-authorized-skip": {
                "turned_red": True,
                "evidence": "Verification rejected the repeated Consensus skip and named the test.",
            },
        })


if __name__ == "__main__":
    unittest.main()
