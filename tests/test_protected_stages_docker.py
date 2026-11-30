"""Optional real-container failure tests, using the image from the checked stage example.

OPENRSI_STAGE_TEST_DELIVERY=local/checks/... python -m unittest discover -s tests \
  -p test_protected_stages_docker.py
"""
import importlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "script"))
author = importlib.import_module("problem")
checker = importlib.import_module("problem_check")
contract = importlib.import_module("check_contract")
delivery = importlib.import_module("problem_delivery")


@unittest.skipUnless(os.environ.get("OPENRSI_STAGE_TEST_DELIVERY"), "Requires the checked example's delivery.")
class DockerFailureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as temporary:
            package = Path(temporary) / "package"
            manifest = delivery.extract(Path(os.environ["OPENRSI_STAGE_TEST_DELIVERY"]), package, author)
            engine = checker.DockerChecks(author, contract.environment(ROOT / "examples/protected-stages", author),
                                          Path(temporary))
            cls.image = engine.load(package / "evaluator.tar.gz", manifest["evaluator"]["image"])

    def setUp(self):
        self.engine = None
        parent = Path(os.environ["OPENRSI_STAGE_TEST_DELIVERY"]).resolve().parent
        output = Path(self.enterContext(tempfile.TemporaryDirectory(dir=parent)))
        self.root = self.enterContext(checker.docker_scratch("protected-stage-", lambda: self.engine, dir=parent))
        self.source = ROOT / "examples/protected-stages"
        self.env = contract.environment(self.source, author)
        self.engine = checker.DockerChecks(author, self.env, output)
        self.created = []
        create = self.engine.create

        def record(*args, **kwargs):
            name = create(*args, **kwargs)
            self.created.append(name)
            return name
        self.engine.create = record

    def stage(self, command, *, memory=128, seconds=10):
        self.env["protected_stages"]["probe"] = {
            "command": command,
            "limits": {"memory_mib": memory, "cpus": 1, "timeout_seconds": seconds, "pids": 32, "tmp_mib": 16},
            "transfer_max_bytes": 1024, "transfer_max_files": 10}

    def evaluate(self, code):
        definition = author.json_read(self.source / "definition.json")
        policy = {**definition["evaluator"], "score": ["python", "-c", code]}
        try:
            return checker.score(author, self.engine, self.image, policy, self.source / "tests/valid",
                                 self.root / "attempt", self.env)
        finally:
            for name in self.created:
                status, _ = author.run_command(["docker", "inspect", name], timeout=15)
                self.assertNotEqual(status, 0, f"Container {name} survived scorer cleanup.")

    def test_missing_stage_tool_is_infrastructure_even_if_adapter_suppresses_exception(self):
        self.stage(["/not-installed"])
        code = """from openrsi_stages import Stages, InfrastructureError
from pathlib import Path
try:
    Stages().run("probe")
except InfrastructureError:
    pass
Path("/output/result.json").write_text('{"status":"evaluated","score":1}')
"""
        with self.assertRaisesRegex(ValueError, "Protected-stage infrastructure failed"):
            self.evaluate(code)

    def test_scorer_has_no_route_outside_container(self):
        result = self.evaluate("""import errno
import socket
from pathlib import Path
with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
    try:
        probe.connect(("192.0.2.1", 9))
    except OSError as error:
        assert error.errno == errno.ENETUNREACH, error
    else:
        raise AssertionError("Scorer has an external network route")
Path("/output/result.json").write_text('{"status":"evaluated","score":1}')
""")
        self.assertEqual(result["score"], 1)

    def test_scorer_exit_cancels_live_candidate(self):
        self.stage(["python", "-c", "import time;time.sleep(60)"], seconds=60)
        with self.assertRaisesRegex(ValueError, "Trusted scorer failed") as failure:
            self.evaluate('from openrsi_stages import Stages\nStages().start("probe")\n'
                          'print("Scorer stopped with a live stage.")\nraise SystemExit(3)')
        self.assertIn("Scorer stopped with a live stage.", str(failure.exception))

    def test_memory_limit_remains_candidate_limit(self):
        # Leave room for both interpreters under QEMU, and make the allocating
        # child the OOM victim. Keep PID 1 alive for Docker's OOM watcher.
        self.stage(["python", "-c", """import signal, subprocess, sys, time
child = subprocess.run([sys.executable, "-c",
    "from pathlib import Path; Path('/proc/self/oom_score_adj').write_text('1000'); bytearray(1024 * 1024 * 1024)"])
assert child.returncode == -signal.SIGKILL, child.returncode
time.sleep(1)
"""], memory=256)
        result = self.evaluate("""from openrsi_stages import Stages
from pathlib import Path
result=Stages().run("probe")
assert result["status"]=="memory_limit",result
Path("/output/result.json").write_text('{"status":"invalid","reason":"candidate_memory_limit"}')
""")
        self.assertEqual(result["reason"], "candidate_memory_limit")

    def test_oversized_protocol_line_is_bounded(self):
        self.stage(["python", "-u", "-c", "input();print('x'*70000)"])
        result = self.evaluate("""from openrsi_stages import Stages,StageFailed
from pathlib import Path
with Stages().start("probe") as candidate:
    try:
        candidate.exchange({"go":True})
        raise AssertionError("oversized response accepted")
    except StageFailed as error:
        assert error.result["status"]=="protocol_line_limit",error.result
Path("/output/result.json").write_text('{"status":"invalid","reason":"protocol_limit"}')
""")
        self.assertEqual(result["reason"], "protocol_limit")

    def test_one_mib_binary_callback_uses_declared_transport_and_exchange_limit(self):
        self.stage(["python", "-u", "-c",
                    "import sys,json\nfor line in sys.stdin: print(json.dumps(json.loads(line)))"])
        self.env["protected_stages"]["probe"]["protocol"] = {
            "max_message_bytes": 2 * 1024**2, "max_exchanges": 1, "max_output_bytes": 4 * 1024**2}
        result = self.evaluate("""from openrsi_stages import Stages,StageFailed
from pathlib import Path
import base64
original=bytes(range(256))*4096
payload={"bytes":base64.b64encode(original).decode(),"label":"callback"}
with Stages().start("probe") as candidate:
    answer=candidate.exchange(payload)
    assert base64.b64decode(answer["bytes"])==original
    try:
        candidate.exchange({"again":True})
        raise AssertionError("Declared exchange limit ignored")
    except StageFailed as error:
        assert error.result["status"]=="protocol_request_limit",error.result
Path("/output/result.json").write_text('{"status":"evaluated","score":1}')
""")
        self.assertEqual(result["score"], 1)


if __name__ == "__main__":
    unittest.main()
