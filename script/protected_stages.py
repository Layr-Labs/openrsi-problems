"""Host-owned broker for isolated evaluator stages. Never executes package commands on the host."""
import json
import hashlib
import os
from pathlib import Path, PurePosixPath
import select
import stat
import subprocess
import threading
import time
import uuid

from openrsi_stages import (
    FAST_POLL_WINDOW, MAX_ENVELOPE_BYTES, MAX_POLL_DELAY, MIN_POLL_DELAY, file_stamp, wire_bytes,
)

MIB = 1024**2


class StageLimit(ValueError):
    pass


def tree_digest(root):
    inventory = {}
    for path in sorted(root.rglob("*")):
        if path.is_file():
            with path.open("rb") as stream:
                inventory[path.relative_to(root).as_posix()] = hashlib.file_digest(stream, "sha256").hexdigest()
    return hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()


def copy_bounded(root, relative, target, budget):
    """Traverse by directory FDs, rejecting links and special files even during concurrent changes."""
    parts = PurePosixPath(relative).parts
    if any(p in ("..", "/", "") for p in parts):
        raise ValueError("Stage transfer paths must remain inside their declared mount.")
    opened = []
    try:
        fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        opened.append(fd)
        for index, part in enumerate(parts):
            flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
            if index < len(parts) - 1:
                flags |= os.O_DIRECTORY
            fd = os.open(part, flags, dir_fd=fd)
            opened.append(fd)

        def copy(source, destination):
            info = os.fstat(source)
            budget["entries"] -= 1
            if budget["entries"] < 0:
                raise StageLimit("transfer_file_limit")
            if stat.S_ISDIR(info.st_mode):
                destination.mkdir()
                for name in sorted(os.listdir(source)):
                    if name in (".", "..") or "/" in name or "\0" in name:
                        raise StageLimit("transfer_file_policy")
                    child = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=source)
                    try:
                        copy(child, destination / name)
                    finally:
                        os.close(child)
                destination.chmod(0o555)
            elif stat.S_ISREG(info.st_mode):
                if info.st_size > budget["bytes"]:
                    raise StageLimit("transfer_byte_limit")
                with destination.open("xb") as output:
                    while raw := os.read(source, MIB):
                        budget["bytes"] -= len(raw)
                        if budget["bytes"] < 0:
                            raise StageLimit("transfer_byte_limit")
                        output.write(raw)
                destination.chmod(0o444)
            else:
                raise StageLimit("transfer_file_policy")

        copy(fd, target)
    except OSError as error:
        # Linked/special/missing stage outputs are candidate failures, not a host fallback.
        raise StageLimit("transfer_file_policy: " + error.strerror) from error
    finally:
        for fd in reversed(opened):
            os.close(fd)


class Process:
    def __init__(self, broker, name, spec, work, inputs):
        self.broker, self.spec, self.work = broker, spec, work
        self.name = broker.engine.create(broker.image, spec["command"],
            [(inputs, "/input", False), (work, "/work", True)], "/work", spec["limits"], interactive=True)
        self.deadline = time.monotonic() + spec["limits"]["timeout_seconds"]
        self.protocol = {"max_message_bytes": 65536, "max_exchanges": 10000,
                         "max_output_bytes": 64 * MIB, **spec.get("protocol", {})}
        self.total, self.requests = 0, 0
        self.tail, self.buffer = bytearray(), bytearray()
        self.process = None
        self.removed = False
        try:
            self.process = subprocess.Popen(["docker", "start", "-a", "-i", self.name],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            for stream in (self.process.stdin, self.process.stdout, self.process.stderr):
                os.set_blocking(stream.fileno(), False)
            self.readers = [self.process.stdout, self.process.stderr]
        except BaseException:
            self.remove()
            raise

    def tick(self, *, line=False, writing=False):
        if self.broker.stop_event.is_set():
            raise StageLimit("cancelled")
        if time.monotonic() > self.deadline:
            raise StageLimit("timeout")
        ready, writable, _ = select.select(self.readers, [self.process.stdin] if writing else [], [], .02)
        for stream in ready:
            raw = os.read(stream.fileno(), 16384)
            if not raw:
                self.readers.remove(stream)
                continue
            self.total += len(raw)
            if self.total > self.protocol["max_output_bytes"]:
                raise StageLimit("output_limit")
            self.tail.extend(raw)
            del self.tail[:-65536]
            if stream is self.process.stdout:
                self.buffer.extend(raw)
                if line:
                    if len(self.buffer) > self.protocol["max_message_bytes"]:
                        raise StageLimit("protocol_line_limit")
                else:
                    del self.buffer[:-65536]
        return writable

    def exchange(self, value):
        self.requests += 1
        if self.requests > self.protocol["max_exchanges"]:
            raise StageLimit("protocol_request_limit")
        raw = wire_bytes(value) + b"\n"
        if len(raw) > self.protocol["max_message_bytes"]:
            raise ValueError("Protocol request exceeds the declared max_message_bytes "
                             f"({self.protocol['max_message_bytes']} bytes).")
        while raw:
            writable = self.tick(line=True, writing=True)
            if self.process.poll() is not None:
                self.protocol_exit()
            if writable:
                try:
                    raw = raw[os.write(self.process.stdin.fileno(), raw):]
                except BrokenPipeError as error:
                    self.protocol_exit()
        while b"\n" not in self.buffer:
            self.tick(line=True)
            if not self.readers and self.process.poll() is not None:
                self.protocol_exit()
        raw, _, rest = self.buffer.partition(b"\n")
        self.buffer = bytearray(rest)
        try:
            return json.loads(raw, parse_constant=lambda _: (_ for _ in ()).throw(ValueError()))
        except (ValueError, UnicodeError) as error:
            raise StageLimit("protocol_invalid_json") from error

    def protocol_exit(self):
        state = json.loads(self.broker.author.docker("inspect", "--format", "{{json .State}}", self.name, timeout=15))
        if state.get("OOMKilled"):
            raise StageLimit("memory_limit")
        if state.get("Error") or state.get("ExitCode") in (125, 126, 127):
            raise ValueError("Protected stage executable or container could not start.")
        raise StageLimit("protocol_process_exited")

    def finish(self):
        self.process.stdin.close()
        while self.readers or self.process.poll() is None:
            self.tick()
        state = json.loads(self.broker.author.docker("inspect", "--format", "{{json .State}}", self.name, timeout=15))
        if state.get("Running") or state.get("Error"):
            raise ValueError("Protected stage container did not complete.")
        if state.get("OOMKilled"):
            return {"status": "memory_limit"}
        code = state.get("ExitCode")
        if type(code) is not int or code in (125, 126, 127):
            raise ValueError(f"Protected stage command/toolchain failed to start (exit {code}).")
        if self.process.returncode and not code:
            raise ValueError("Docker attach failed; no trustworthy stage completion status.")
        return {"status": "exited", "exit_code": code, "stdout": self.buffer.decode(errors="replace")}

    def remove(self):
        if self.removed:
            return
        try:
            self.broker.author.docker("rm", "-f", self.name, timeout=15)
            self.removed = True
        finally:
            if self.process:
                if self.process.poll() is None:
                    self.process.kill()
                self.process.wait(timeout=10)
                for stream in (self.process.stdin, self.process.stdout, self.process.stderr):
                    stream.close()
            self.broker.engine.log("protected-stage", self.tail.decode(errors="replace"))


class Broker:
    def __init__(self, author, engine, image, root, sealed, output):
        self.author, self.engine, self.image = author, engine, image
        self.root, self.sealed, self.output = root, sealed, output
        self.channel = author.writable(root / "channel")
        self.artifacts = root / "artifacts"
        self.artifacts.mkdir()
        self.specs = engine.env["protected_stages"]
        self.session, self.session_id = None, None
        self.stop_event = threading.Event()
        self.failure, self.sequence, self.count = None, 0, 0
        self.events = []
        self.mounts = [(self.channel, "/run/openrsi-stages", True),
                       (self.artifacts, "/run/openrsi-stage-artifacts", False),
                       (Path(__file__).with_name("openrsi_stages.py"), "/run/openrsi-sdk/openrsi_stages.py", False)]
        self.environment = {"OPENRSI_STAGES": "/run/openrsi-stages",
                            "OPENRSI_STAGES_TIMEOUT": str(engine.env["limits"]["scorer"]["timeout_seconds"]),
                            "PYTHONPATH": "/run/openrsi-sdk"}

    def source(self, raw):
        if not isinstance(raw, str) or any(p in raw.split("/") for p in ("..", ".")):
            raise ValueError("Stage inputs require canonical absolute scorer paths.")
        for prefix, root in (("/input/", self.sealed), ("/output/", self.output),
                             ("/run/openrsi-stage-artifacts/", self.artifacts)):
            if raw.startswith(prefix) and raw[len(prefix):]:
                return root, raw[len(prefix):]
        raise ValueError("Stage inputs must come from /input, /output or previous stage artifacts.")

    def start(self, request):
        if self.session:
            raise ValueError("Finish or stop the active stage before starting another.")
        spec = self.specs.get(request.get("stage"))
        if not spec:
            raise ValueError("Unknown protected stage. Commands must be declared in environment.json.")
        inputs = request.get("inputs", {})
        if not isinstance(inputs, dict) or len(inputs) > 32:
            raise ValueError("Stage inputs must map up to 32 simple names to scorer paths.")
        self.count += 1
        if self.count > 256:
            raise ValueError("At most 256 stage sessions per evaluation.")
        identity = uuid.uuid4().hex
        root = self.root / "sessions" / identity
        incoming, work = root / "input", self.author.writable(root / "work")
        incoming.mkdir()
        budget = {"bytes": spec["transfer_max_bytes"], "entries": spec["transfer_max_files"]}
        for name, source in inputs.items():
            if not isinstance(name, str) or not name or "/" in name or "\\" in name or name in (".", ".."):
                raise ValueError("Stage input names must be single file/directory names.")
            source_root, relative = self.source(source)
            copy_bounded(source_root, relative, incoming / name, budget)
        incoming.chmod(0o555)
        self.session = Process(self, request["stage"], spec, work, incoming)
        self.session_id = identity
        self.events.append({"session": identity, "stage": request["stage"], "image": self.image,
                            "input_sha256": tree_digest(incoming), "limits": spec["limits"],
                            "protocol": self.session.protocol,
                            "status": "started"})
        return {"status": "started", "session": identity}

    def finish(self):
        session, identity = self.session, self.session_id
        try:
            result = session.finish()
            # Stop the entire container before exposing any generated files.
            session.remove()
            if result["status"] == "exited":
                budget = {"bytes": session.spec["transfer_max_bytes"], "entries": session.spec["transfer_max_files"]}
                copy_bounded(session.work, "", self.artifacts / identity, budget)
                result["outputs"] = "/run/openrsi-stage-artifacts/" + identity
                self.events[-1]["output_sha256"] = tree_digest(self.artifacts / identity)
            self.events[-1].update(status=result["status"], exit_code=result.get("exit_code"),
                                   exchanges=session.requests)
            return result
        finally:
            self.session, self.session_id = None, None
            session.remove()

    def dispatch(self, request):
        if not isinstance(request, dict) or request.get("version") != 1:
            raise ValueError("Invalid protected-stage request.")
        operation = request.get("operation")
        common = {"version", "sequence", "operation"}
        expected = {"run": {"stage", "inputs"}, "start": {"stage", "inputs"},
                    "exchange": {"session", "value"}, "finish": {"session"}, "stop": {"session"}}
        if operation not in expected or request.keys() != common | expected[operation]:
            raise ValueError("Unsupported stage operation or fields.")
        try:
            if operation in ("run", "start"):
                result = self.start(request)
                return self.finish() if operation == "run" else result
            if not self.session or request["session"] != self.session_id:
                raise ValueError("Unknown or closed protected-stage session.")
            if operation == "exchange":
                return {"status": "response", "value": self.session.exchange(request["value"])}
            if operation == "finish":
                return self.finish()
            self.session.remove()
            self.events[-1].update(status="cancelled", exchanges=self.session.requests)
            self.session, self.session_id = None, None
            return {"status": "cancelled"}
        except StageLimit as error:
            if self.events and self.events[-1]["status"] == "started":
                self.events[-1]["status"] = str(error)
            if self.session:
                self.session.remove()
                self.session, self.session_id = None, None
            return {"status": str(error)}

    def work(self):
        try:
            self.loop()
        finally:
            if self.session:
                try:
                    self.session.remove()
                except (OSError, ValueError, subprocess.SubprocessError) as error:
                    self.failure = str(error)
                self.session = None
                if self.events and self.events[-1]["status"] == "started":
                    self.events[-1]["status"] = "cancelled"

    def loop(self):
        request_path = self.channel / "request.json"
        response_path = self.channel / "response.json"
        last_request = None
        delay = 0
        fast_until = 0
        while not self.stop_event.wait(delay):
            if time.monotonic() >= fast_until:
                delay = min(max(delay * 2, MIN_POLL_DELAY), MAX_POLL_DELAY)
            try:
                stamp = file_stamp(request_path.lstat())
                if stamp == last_request:
                    continue
                request = self.author.json_read(request_path, MAX_ENVELOPE_BYTES)
            except FileNotFoundError:
                last_request = None
                continue
            except (OSError, ValueError) as error:
                self.failure = str(error)
                return
            sequence = request.get("sequence") if isinstance(request, dict) else None
            if sequence == self.sequence:
                last_request = stamp
                continue
            try:
                if type(sequence) is not int or sequence != self.sequence + 1:
                    raise ValueError("Protected-stage sequence must increase by one.")
                self.sequence = sequence
                last_request = stamp
                response = {"sequence": sequence, "result": self.dispatch(request)}
            except Exception as error:
                self.failure = str(error)
                response = {"sequence": sequence, "error": str(error)}
            try:
                raw = wire_bytes(response)
                if len(raw) > MAX_ENVELOPE_BYTES:
                    self.failure = "Protected-stage response exceeds 16 MiB."
                    raw = wire_bytes({"sequence": sequence, "error": self.failure})
                temporary = self.channel / (uuid.uuid4().hex + ".tmp")
                temporary.write_bytes(raw)
                temporary.chmod(0o644)
                temporary.replace(response_path)
                if sequence == self.sequence:
                    delay = 0
                    fast_until = time.monotonic() + FAST_POLL_WINDOW
            except OSError as error:
                self.failure = str(error)
                return

    def __enter__(self):
        self.thread = threading.Thread(target=self.work, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *_):
        self.stop_event.set()
        self.thread.join(timeout=45)
        if self.thread.is_alive():
            self.failure = "Protected-stage broker did not stop."
        self.author.write_json(self.engine.logs / ("protected-" + uuid.uuid4().hex + ".json"),
                               {"version": 1, "events": self.events, "infrastructure_error": self.failure})
