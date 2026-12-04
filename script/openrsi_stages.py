"""Evaluator-side SDK. Mounted only in the trusted scorer by the local checker."""
import json
import os
from pathlib import Path
import time
import uuid

MAX_ENVELOPE_BYTES = 16 * 1024**2
MIN_POLL_DELAY = .00001
MAX_POLL_DELAY = .02
FAST_POLL_WINDOW = .0005


def file_stamp(info):
    return info.st_dev, info.st_ino, info.st_mtime_ns, info.st_ctime_ns, info.st_size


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
        self._response_stamp = None

    def request(self, operation, **arguments):
        self.sequence += 1
        request = {"version": 1, "sequence": self.sequence, "operation": operation, **arguments}
        raw = wire_bytes(request)
        if len(raw) > MAX_ENVELOPE_BYTES:
            raise ValueError("Protected-stage request exceeds 16 MiB.")
        temporary = self.root / (uuid.uuid4().hex + ".tmp")
        temporary.write_bytes(raw)
        temporary.replace(self.root / "request.json")
        response_path = self.root / "response.json"
        last_response = self._response_stamp
        delay = MIN_POLL_DELAY
        fast_until = time.monotonic() + FAST_POLL_WINDOW
        while time.monotonic() < self.deadline:
            try:
                stamp = file_stamp(response_path.stat())
                if stamp != last_response:
                    with response_path.open("rb") as stream:
                        raw = stream.read(MAX_ENVELOPE_BYTES + 1)
                    if len(raw) > MAX_ENVELOPE_BYTES:
                        raise InfrastructureError("Stage response exceeds 16 MiB.")
                    response = json.loads(raw)
                    if response.get("sequence") == self.sequence:
                        self._response_stamp = stamp
                        if response.get("error"):
                            raise InfrastructureError(response["error"])
                        return response["result"]
                    last_response = stamp
            except FileNotFoundError:
                last_response = None
            except json.JSONDecodeError:
                pass
            now = time.monotonic()
            remaining = self.deadline - now
            if remaining <= 0:
                break
            if now < fast_until:
                time.sleep(0)
                continue
            time.sleep(min(delay, remaining))
            delay = min(delay * 2, MAX_POLL_DELAY)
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
