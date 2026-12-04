import importlib
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
author = importlib.import_module("problem")
contract = importlib.import_module("check_contract")
sdk = importlib.import_module("openrsi_stages")
stages = importlib.import_module("protected_stages")
handoff = importlib.import_module("draft_handoff")


class ProtectedStagesTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / "source"
        shutil.copytree(ROOT / "examples/protected-stages", self.source)

    def test_stage_contract_and_concurrent_resource_preflight(self):
        env = contract.environment(self.source, author)
        self.assertIn("isolated-candidate-subprocess-v1", contract.CAPABILITIES)
        self.assertEqual(env["protected_stages"]["candidate"]["limits"]["pids"], 128)
        runtime = {"backend": "docker", "os": "linux", "architecture": "arm64",
                   "capabilities": contract.CAPABILITIES, "memory_mib": 600, "cpus": 1,
                   "local_free_disk_mib": 4096}
        errors = contract.compatibility(env, runtime)
        self.assertTrue(any("plus the live scorer" in error for error in errors))
        value = json.loads((self.source / "environment.json").read_text())
        value["protected_stages"]["candidate"]["mounts"] = ["/var/run/docker.sock"]
        author.write_json(self.source / "environment.json", value)
        with self.assertRaises(ValueError):
            contract.environment(self.source, author)

    def test_capability_requires_adapter_declaration(self):
        value = json.loads((self.source / "environment.json").read_text())
        del value["protected_stages"]
        author.write_json(self.source / "environment.json", value)
        with self.assertRaisesRegex(ValueError, "Declare protected_stages"):
            contract.environment(self.source, author)

    def test_protocol_limits_are_declared_and_bounded(self):
        value = json.loads((self.source / "environment.json").read_text())
        protocol = {"max_message_bytes": 2 * 1024**2, "max_exchanges": 20000,
                    "max_output_bytes": 128 * 1024**2}
        value["protected_stages"]["candidate"]["protocol"] = protocol
        author.write_json(self.source / "environment.json", value)
        self.assertEqual(contract.environment(self.source, author)["protected_stages"]["candidate"]["protocol"], protocol)
        for field, invalid in (("max_message_bytes", 16 * 1024**2), ("max_exchanges", 0),
                               ("max_output_bytes", True), ("arbitrary_option", 1)):
            value["protected_stages"]["candidate"]["protocol"] = {**protocol, field: invalid}
            author.write_json(self.source / "environment.json", value)
            with self.subTest(field=field), self.assertRaises(ValueError):
                contract.environment(self.source, author)

    def test_unfinished_adapter_preserves_source_and_review_gaps(self):
        value = json.loads((self.source / "environment.json").read_text())
        del value["protected_stages"]
        value["verification_gaps"] = ["Proof-to-executable correspondence remains unverified."]
        author.write_json(self.source / "environment.json", value)
        checker = importlib.import_module("problem_check")
        with patch.object(author, "docker", side_effect=AssertionError("Preflight must not execute")):
            report = checker.check(author, self.source, self.root / "failed", runtime="docker")
        self.assertFalse(report["passed"])
        self.assertEqual(report["source_sha256"], author.digest(author.source_files(self.source)))
        self.assertEqual(report["verification_gaps"], value["verification_gaps"])
        self.assertIn("Declare protected_stages", report["error"])
        self.assertEqual(report["checks"], [])

    def test_transfers_reject_links_parent_escape_fifo_and_size(self):
        source = self.root / "incoming"
        source.mkdir()
        (source / "file").write_text("four")
        (source / "link").symlink_to(source / "file")
        (source / "dirlink").symlink_to(self.root, target_is_directory=True)
        os.mkfifo(source / "fifo")
        for path in ("link", "dirlink/source/definition.json", "fifo", "../source/definition.json"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                stages.copy_bounded(source, path, self.root / "copy",
                                    {"bytes": 1024, "entries": 100})
        with self.assertRaisesRegex(stages.StageLimit, "byte_limit"):
            stages.copy_bounded(source, "file", self.root / "small", {"bytes": 3, "entries": 2})
        stages.copy_bounded(source, "file", self.root / "good", {"bytes": 4, "entries": 2})
        self.assertEqual((self.root / "good").read_text(), "four")
        self.assertEqual((self.root / "good").stat().st_mode & 0o777, 0o444)

    def test_scorer_cannot_select_host_files_or_arbitrary_commands(self):
        broker = object.__new__(stages.Broker)
        broker.sealed, broker.output, broker.artifacts = self.root, self.root, self.root
        for path in ("/etc/passwd", "/output/../etc/passwd", "/var/run/docker.sock"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                broker.source(path)
        request = {"version": 1, "sequence": 1, "operation": "start",
                   "stage": "candidate", "inputs": {}, "command": ["sh"]}
        with self.assertRaisesRegex(ValueError, "fields"):
            broker.dispatch(request)

    def test_sequential_file_exchanges(self):
        broker = self.broker()
        broker.session = SimpleNamespace(exchange=lambda value: value, remove=lambda: None)
        broker.session_id = "echo"
        client = self.client(broker.channel)
        session = sdk.Session(client, broker.session_id)
        replace = Path.replace
        write_bytes = Path.write_bytes
        published_modes = []
        timestamp = 1_700_000_000_000_000_000

        def write_private(path, data):
            written = write_bytes(path, data)
            path.chmod(0o600)
            return written

        def publish(source, target):
            if target.name == "request.json":
                os.utime(source, ns=(timestamp, timestamp))
            if target.name == "response.json":
                published_modes.append(stat.S_IMODE(source.stat().st_mode))
            return replace(source, target)

        with patch.object(Path, "write_bytes", write_private), patch.object(Path, "replace", publish), broker:
            start = time.monotonic()
            for count in range(32):
                self.assertEqual(session.exchange(f"echo {count:02}"), f"echo {count:02}")
            elapsed = time.monotonic() - start
        self.assertLess(elapsed / 32, .015)
        self.assertEqual(broker.sequence, 32)
        self.assertIsNone(broker.failure)
        self.assertEqual(published_modes, [0o644] * 32)
        self.assertEqual(stat.S_IMODE((broker.channel / "response.json").stat().st_mode), 0o644)

    def test_stale_and_invalid_responses_can_be_replaced(self):
        client = self.client(self.root)
        response = self.root / "response.json"
        temporary = response.with_suffix(".tmp")
        stale = '{"sequence":0,"result":"old"}'
        fresh = '{"sequence":1,"result":"new"}'
        response.write_text(stale)
        timestamp = 1_700_000_000_000_000_000
        os.utime(response, ns=(timestamp, timestamp))
        updates = iter((None, "{", stale, fresh))

        def update(_):
            value = next(updates)
            if value is not None:
                temporary.write_text(value)
                os.utime(temporary, ns=(timestamp, timestamp))
                temporary.replace(response)

        with patch.object(sdk.time, "sleep", side_effect=update):
            self.assertEqual(client.request("run", stage="echo", inputs={}), "new")

    def test_response_wait_does_not_overshoot_deadline(self):
        client = self.client(self.root)
        now = 0.0
        client.deadline = .025

        def advance(delay):
            nonlocal now
            now += delay or .00001

        with patch.object(sdk.time, "monotonic", side_effect=lambda: now), \
             patch.object(sdk.time, "sleep", side_effect=advance):
            with self.assertRaisesRegex(sdk.InfrastructureError, "Protected-stage broker timed out"):
                client.request("run", stage="echo", inputs={})
        self.assertEqual(now, client.deadline)

    def test_invalid_request_sequence_is_rejected_once(self):
        broker = self.broker()
        author.write_json(broker.channel / "request.json", {"version": 1, "sequence": 2})
        response = broker.channel / "response.json"

        with patch.object(broker.stop_event, "wait", side_effect=(False, False, True)), \
             patch.object(Path, "replace", autospec=True, side_effect=Path.replace) as publish:
            broker.loop()

        self.assertEqual(author.json_read(response), {
            "sequence": 2, "error": "Protected-stage sequence must increase by one.",
        })
        self.assertEqual(broker.sequence, 0)
        self.assertEqual(publish.call_count, 1)

    def test_idle_broker_stops_cleanly(self):
        broker = self.broker()
        waiting = threading.Event()
        wait = broker.stop_event.wait

        def observe_wait(delay):
            if delay >= .02:
                waiting.set()
            return wait(delay)

        with patch.object(broker.stop_event, "wait", side_effect=observe_wait), broker:
            self.assertTrue(waiting.wait(.5))
            broker.stop_event.set()
            broker.thread.join(timeout=.1)
            self.assertFalse(broker.thread.is_alive())
        self.assertIsNone(broker.failure)

    def broker(self):
        engine = SimpleNamespace(logs=self.root / "logs", env={
            "protected_stages": {}, "limits": {"scorer": {"timeout_seconds": 10}},
        })
        return stages.Broker(author, engine, "echo", self.root, self.root, self.root)

    def client(self, channel):
        with patch.dict(os.environ, {"OPENRSI_STAGES": str(channel), "OPENRSI_STAGES_TIMEOUT": "10"}):
            return sdk.Stages()

    def test_file_handoff_never_uses_network_and_preserves_request_identity(self):
        path = self.root / "handoff.json"
        with patch("urllib.request.build_opener", side_effect=AssertionError("No network")):
            first = handoff.save(author, self.source, path)
            identity = author.json_read(path)["request_id"]
            handoff.save(author, self.source, path, delivery=self.root / "delivery")
            handoff.save(author, self.source, path, delivery=self.root / "delivery")
        value = author.json_read(path)
        self.assertEqual(first["status"], "ready_to_import")
        self.assertEqual(value["request_id"], identity)
        self.assertEqual(value["deliveries"], [str((self.root / "delivery").resolve())])
        with self.assertRaisesRegex(ValueError, "outside"):
            handoff.save(author, self.source, self.source / "handoff.json")


if __name__ == "__main__":
    unittest.main()
