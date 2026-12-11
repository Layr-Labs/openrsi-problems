"""Host-safe serialization/build-recipe tests, not protected runtime evidence."""
import io
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import callback_transport as transport
import prepare_libraries

PREPARED = (ROOT / "content/problem/resources/upstream").is_dir()


def words(*values):
    return b"".join(struct.pack("<Q", value) for value in values)


def blob(value):
    return words(len(value)) + value


class CallbackTests(unittest.TestCase):
    def test_full_upstream_payload_roundtrip_and_json_bound(self):
        frame = words(6, 0, 1, 2) + blob(b"\xff" * 1048576)
        value = transport.encode(frame)
        self.assertLess(len(json.dumps(value).encode()) + 1, transport.MAX_MESSAGE)
        self.assertEqual(transport.decode(value), frame)
        stream = io.BytesIO()
        transport.write_frame(stream, frame)
        stream.seek(0)
        self.assertEqual(transport.read_frame(stream), frame)
        self.assertIsNone(transport.read_frame(stream))

    def test_truncation_oversize_and_candidate_score_fields_rejected(self):
        for value in ({"version": 1, "frame": "", "score": 0},
                      {"version": True, "frame": ""},
                      {"version": 1, "frame": "!!!!"},
                      {"version": 1, "frame": "AB=="}, None):
            with self.subTest(value=value), self.assertRaises(transport.ProtocolError):
                transport.decode(value)
        for raw in (b"\x01", words(3) + b"ab", words(transport.MAX_FRAME + 1)):
            with self.subTest(raw=raw), self.assertRaises(transport.ProtocolError):
                transport.read_frame(io.BytesIO(raw))

    def test_max_frame_fits_platform_message_with_envelope(self):
        value = transport.encode(b"\0" * transport.MAX_FRAME)
        self.assertLessEqual(len(json.dumps(value).encode()) + 1, transport.MAX_MESSAGE)

    def test_batch_roundtrip_bounds_and_rejection(self):
        calls = [(i, words(6, 0, i, 2) + blob(bytes([i]) * 256)) for i in range(21)]
        req = transport.encode_batch_request(calls, close=[21, 22])
        self.assertLessEqual(len(json.dumps(req, separators=(",", ":")).encode()) + 1, transport.MAX_MESSAGE)
        decoded_calls, decoded_close = transport.decode_batch_request(req)
        self.assertEqual(decoded_calls, calls)
        self.assertEqual(decoded_close, [21, 22])

        resp = transport.encode_batch_response(calls)
        self.assertLessEqual(len(json.dumps(resp, separators=(",", ":")).encode()) + 1, transport.MAX_MESSAGE)
        self.assertEqual(transport.decode_batch_response(resp, list(range(21))), calls)

        for bad in (
            {"version": 2, "calls": [], "close": []},
            {"version": 2, "calls": [{"slot": 0, "frame": ""}, {"slot": 0, "frame": ""}], "close": []},
            {"version": 2, "calls": [{"slot": True, "frame": ""}], "close": []},
            {"version": 2, "calls": [{"slot": 0, "frame": ""}], "close": [0]},
            {"version": 2, "calls": [{"slot": 0, "frame": ""}], "close": [], "score": 0},
        ):
            with self.subTest(bad=bad), self.assertRaises(transport.ProtocolError):
                transport.decode_batch_request(bad)

        with self.assertRaises(transport.ProtocolError):
            transport.decode_batch_response(resp, list(reversed(range(21))))

        # 21 max-sized calls pack within MAX_MESSAGE when each batch respects max_batch_frame_budget.
        big_req = transport.encode_batch_request([(0, b"\0" * transport.max_batch_frame_budget(1))])
        self.assertLessEqual(len(json.dumps(big_req, separators=(",", ":")).encode()) + 1, transport.MAX_MESSAGE)
        with self.assertRaises(transport.ProtocolError):
            transport.encode_batch_request([(i, b"\0" * (1024 * 1024)) for i in range(7)])

    @unittest.skipUnless(PREPARED, "Prepare the pinned upstream for evaluator adapter tests.")
    def test_pack_batches_splits_oversized_waves(self):
        import score
        big = [(i, b"\0" * (1024 * 1024)) for i in range(7)]
        batches = score._pack_batches(big)
        self.assertEqual(len(batches), 2)
        self.assertEqual([slot for b in batches for slot, _ in b], list(range(7)))
        for batch in batches:
            req = transport.encode_batch_request(batch)
            self.assertLessEqual(len(json.dumps(req, separators=(",", ":")).encode()) + 1, transport.MAX_MESSAGE)

    @unittest.skipUnless(PREPARED, "Prepare the pinned upstream for evaluator adapter tests.")
    def test_stage_infrastructure_failure_cannot_satisfy_invalid_fixture(self):
        import score
        for code in (125, 126, 127):
            with self.assertRaises(RuntimeError):
                score.require_success({"status": "exited", "exit_code": code}, "proof")
        for result in ({"status": "exited", "exit_code": 1}, {"status": "timeout"},
                       {"status": "transfer_file_policy"}):
            with self.assertRaises(score.Rejected):
                score.require_success(result, "proof")

    @unittest.skipUnless(PREPARED, "Prepare the pinned upstream for evaluator adapter tests.")
    def test_protocol_stage_failed_routes_infra_exits_and_scrubs_keyed_logs(self):
        import score
        upstream_sim = ROOT / "content/problem/resources/upstream/simulator"
        if str(upstream_sim) not in sys.path:
            sys.path.insert(0, str(upstream_sim))
        import evaluate

        class FakeStageFailed(RuntimeError):
            def __init__(self, result):
                self.result = result
                super().__init__(str(result))

        class FakeWorker:
            def __init__(self, failure_result):
                self.failure_result = failure_result

            def __enter__(self):
                return self

            def __exit__(self, exc_type, exc, tb):
                return False

            def exchange(self, value):
                raise FakeStageFailed(self.failure_result)

        class FakeStages:
            def __init__(self, failure_result):
                self.failure_result = failure_result

            def start(self, stage, inputs):
                return FakeWorker(self.failure_result)

        class FakeProc:
            def __init__(self, stderr_stream):
                self.stdout = io.BytesIO(words(4) + b"ping")
                self.stdin = io.BytesIO()
                self.returncode = None
                stderr_stream.write(b"synthetic simulator stderr\n")
                stderr_stream.flush()

            def poll(self):
                return self.returncode

            def kill(self):
                self.returncode = -9

            def wait(self):
                if self.returncode is None:
                    self.returncode = 0
                return self.returncode

        profile = evaluate.profile(ROOT / "content/problem/resources/upstream/profiles/dev/profile.json")
        mini_profile = {**profile, "scenarios": [{**profile["scenarios"][0], "seeds": [0]}]}
        sid = mini_profile["scenarios"][0]["id"]

        for code in (125, 126, 127):
            with self.subTest(infra_exit=code), tempfile.TemporaryDirectory() as directory:
                out = Path(directory)
                with patch.object(score.subprocess, "Popen",
                                  side_effect=lambda *a, **kw: FakeProc(kw["stderr"])):
                    with self.assertRaises(RuntimeError) as ctx:
                        score.simulate(
                            FakeStages({"status": "exited", "exit_code": code}),
                            Path("libprotocol.so"), out, mini_profile, evaluate,
                            FakeStageFailed, key=b"a" * 32,
                        )
                self.assertNotIsInstance(ctx.exception, score.Rejected)
                self.assertFalse((out / f"{sid}-0.log").exists())
                self.assertNotIn("seed =", (out / f"{sid}.cfg").read_text())

        for result in ({"status": "exited", "exit_code": 1},
                       {"status": "exited", "exit_code": 0},
                       {"status": "timeout"}):
            with self.subTest(rejected=result), tempfile.TemporaryDirectory() as directory:
                out = Path(directory)
                with patch.object(score.subprocess, "Popen",
                                  side_effect=lambda *a, **kw: FakeProc(kw["stderr"])):
                    with self.assertRaises(score.Rejected):
                        score.simulate(
                            FakeStages(result), Path("libprotocol.so"), out,
                            mini_profile, evaluate, FakeStageFailed, key=None,
                        )
                # Public dev runs retain per-run stderr logs for debugging.
                self.assertTrue((out / f"{sid}-0.log").is_file())

    def test_dependency_config_rewrites_preserve_other_options(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            file = root / "lakefile.toml"
            file.write_text('name = "aesop"\nprecompileModules = false\n'
                            '[[require]]\nname = "batteries"\nscope = "leanprover-community"\n'
                            'rev = "v4.35.0"\n\n[[lean_lib]]\nname = "Aesop"\n')
            with patch.object(prepare_libraries, "SOURCES", root / "sources"):
                prepare_libraries.local_config(root, {"batteries"})
            value = tomllib.loads(file.read_text())
            self.assertFalse(value["precompileModules"])
            self.assertEqual(value["require"], [{"name": "batteries",
                                                "path": str(root / "sources/batteries")}])
            self.assertEqual(value["lean_lib"], [{"name": "Aesop"}])

    def test_dependencies_and_auditor_preparation_does_not_build_solution(self):
        text = (ROOT / "prepare_libraries.py").read_text()
        self.assertNotIn('"Solution"', text)
        env = json.loads((ROOT / "environment.json").read_text())
        self.assertEqual(set(env["protected_stages"]), {"proof", "audit", "extract", "compile", "protocol"})
        self.assertEqual(env["protected_stages"]["protocol"]["protocol"]["max_message_bytes"],
                         transport.MAX_MESSAGE)

    @unittest.skipUnless(PREPARED, "Prepare the pinned upstream for organizer module checks.")
    def test_organizer_modules_match_pinned_organizer_c_manifest(self):
        upstream = ROOT / "content/problem/resources/upstream"
        modules = prepare_libraries.organizer_modules(upstream)
        self.assertNotIn("ConsensusSim.Adapter", modules)
        self.assertIn("ConsensusSim.Parameters", modules)
        self.assertIn("ConsensusSim.Runtime", modules)
        self.assertIn("Consensus.Verifier.TailFold", modules)
        pinned = json.loads((upstream / "simulator/ORGANIZER_C.json").read_text())["modules"]
        self.assertEqual(set(modules), set(pinned))


@unittest.skipUnless(shutil.which("cc"), "a host C compiler is needed for parser tests")
@unittest.skipUnless(PREPARED, "Prepare the pinned upstream for trusted C parser tests.")
class TrustedDecoderTests(unittest.TestCase):
    """Compile/run only the trusted byte parser, never candidate code."""
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.directory = Path(cls.temp.name)
        cls.binary = cls.directory / "decode"
        source = cls.directory / "decode.c"
        source.write_text(
            '#include "wire.h"\n'
            'int main(int argc, char **argv) {\n'
            ' struct wire w={0}; if(!read_frame(stdin,&w)) return 2;\n'
            ' struct step_result r=decode_step(&w,argc>1?atoi(argv[1]):POLL,0);\n'
            ' printf("%d %d %d %zu\\n",r.abi_calls,r.prims.n[PRIM_HASH],'
            'r.committed,r.n_payloads);\n'
            ' step_result_free(&r); release_wire(&w); return 0;\n}\n')
        upstream = ROOT / "content/problem/resources/upstream/simulator/src/src"
        built = subprocess.run(["cc", "-std=c11", "-D_GNU_SOURCE", "-Werror=implicit-function-declaration",
                                "-I", str(upstream), "-I", str(ROOT / "stages"), str(source),
                                *[str(upstream / "common" / name) for name in
                                  ("protocol.c", "bytes.c", "util.c")],
                                "-lm", "-o", str(cls.binary)], capture_output=True, text=True)
        if built.returncode:
            raise AssertionError(built.stdout + built.stderr)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def parse(self, frame, op=10):
        return subprocess.run([str(self.binary), str(op)],
                              input=words(len(frame)) + frame, capture_output=True)

    def test_costs_reconstructed_from_outputs(self):
        frame = words(0) + blob(b"") + words(0, 0, 0, 0, 0, 2) + blob(b"a") + blob(b"b") + words(1) + blob(b"answer")
        result = self.parse(frame)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b"9 2 1 0\n")

    def test_empty_poll_and_handler_have_fixed_abi_costs(self):
        frame = words(0) + blob(b"") + words(0, 0, 0, 0, 0, 0, 0)
        self.assertEqual(self.parse(frame).stdout, b"8 0 0 0\n")
        self.assertEqual(self.parse(frame, op=4).stdout, b"1 0 0 0\n")

    def test_trailing_fields_huge_counts_and_handler_outputs_rejected(self):
        empty = words(0) + blob(b"") + words(0, 0, 0, 0, 0, 0, 0)
        malicious = [empty + words(0), words(0) + blob(b"") + words(2**64 - 1),
                     words(2) + blob(b"") + words(0, 0, 0, 0, 0, 0, 0)]
        for frame in malicious:
            self.assertEqual(self.parse(frame).returncode, 65)
        committing = words(0) + blob(b"") + words(0, 0, 0, 0, 0, 0, 1) + blob(b"x")
        self.assertEqual(self.parse(committing, op=4).returncode, 65)

    def test_payload_over_upstream_limit_rejected(self):
        frame = words(0) + blob(b"") + words(1) + blob(b"x" * 1048577) + words(0, 0, 0, 0, 0, 0)
        self.assertEqual(self.parse(frame).returncode, 65)


if __name__ == "__main__":
    unittest.main()
