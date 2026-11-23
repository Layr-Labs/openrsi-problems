"""Evaluator-side SDK. Mounted only in the trusted scorer by the local checker."""
import json
import os
from pathlib import Path
import time
import uuid

MAX_ENVELOPE_BYTES = 16 * 1024**2


def wire_bytes(value):
    return json.dumps(value, allow_nan=False, ensure_ascii=False, separators=(",", ":")).encode()


class InfrastructureError(RuntimeError):
    pass


class StageFailed(RuntimeError):
    def __init__(self, result):
        self.result = result
        super().__init__("Candidate stage: " + str(result.get("status")))


class Stages:
    """One outstanding stage/session; sequential file requests, no socket or Docker access."""
    def __init__(self):
        self.root = Path(os.environ["OPENRSI_STAGES"])
        self.sequence = 0
        self.deadline = time.monotonic() + int(os.environ["OPENRSI_STAGES_TIMEOUT"])

    def request(self, operation, **arguments):
        self.sequence += 1
        request = {"version": 1, "sequence": self.sequence, "operation": operation, **arguments}
        raw = wire_bytes(request)
        if len(raw) > MAX_ENVELOPE_BYTES:
            raise ValueError("Protected-stage request exceeds 16 MiB.")
        temporary = self.root / (uuid.uuid4().hex + ".tmp")
        temporary.write_bytes(raw)
        temporary.replace(self.root / "request.json")
        while time.monotonic() < self.deadline:
            try:
                with (self.root / "response.json").open("rb") as stream:
                    raw = stream.read(MAX_ENVELOPE_BYTES + 1)
                if len(raw) > MAX_ENVELOPE_BYTES:
                    raise InfrastructureError("Stage response exceeds 16 MiB.")
                response = json.loads(raw)
                if response.get("sequence") == self.sequence:
                    if response.get("error"):
                        raise InfrastructureError(response["error"])
                    return response["result"]
            except (FileNotFoundError, json.JSONDecodeError):
                pass
            time.sleep(.02)
        raise InfrastructureError("Protected-stage broker timed out.")

    def run(self, stage, inputs=None):
        """Run a fixed declared command to completion; inspect status/exit_code before using outputs."""
        return self.request("run", stage=stage, inputs=inputs or {})

    def start(self, stage, inputs=None):
        result = self.request("start", stage=stage, inputs=inputs or {})
        return Session(self, result["session"])


class Session:
    def __init__(self, client, identity):
        self.client, self.identity, self.closed = client, identity, False

    def exchange(self, value):
        if self.closed:
            raise ValueError("Stage session is closed.")
        result = self.client.request("exchange", session=self.identity, value=value)
        if result["status"] != "response":
            self.closed = True
            raise StageFailed(result)
        return result["value"]

    def finish(self):
        result = self.client.request("finish", session=self.identity)
        self.closed = True
        return result

    def close(self):
        if not self.closed:
            self.client.request("stop", session=self.identity)
            self.closed = True

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()
