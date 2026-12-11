"""Entry point used only inside the platform's protected protocol container."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, "/opt/problem")
from callback_transport import (
    MAX_MESSAGE,
    ProtocolError,
    decode,
    decode_batch_request,
    encode,
    encode_batch_response,
    read_frame,
    write_frame,
)

WORKER_BIN = "/opt/problem/bin/protocol-worker"


class SetupError(RuntimeError):
    pass


def exchange_worker(process, frame):
    write_frame(process.stdin, frame)
    response = read_frame(process.stdout)
    if response is None:
        status = process.wait()
        if status in (125, 126, 127):
            raise SetupError(f"native worker setup failed (exit {status})")
        raise ProtocolError(f"native worker exited before its response (exit {status})")
    return response


def close_worker(process):
    if process.stdin and not process.stdin.closed:
        process.stdin.close()
    status = process.wait()
    if status in (125, 126, 127):
        raise SetupError(f"native worker setup failed (exit {status})")
    if status:
        raise ProtocolError(f"native worker exited {status}")


def main(source=Path("/input/library"), library=Path("/work/libprotocol.so"),
         worker_bin=WORKER_BIN):
    # A transferred shared object is non-executable. Copy into this stage's own
    # writable area; no other stage or the trusted scorer loads these bytes.
    if str(source) != "toy":
        if not source.is_file() or source.is_symlink():
            print("missing compiled library", file=sys.stderr)
            return 1
        shutil.copyfile(source, library)
        library.chmod(0o500)
        lib_arg = str(library)
    else:
        lib_arg = "toy"
    workers = {}
    pool = ThreadPoolExecutor(max_workers=4)
    try:
        def get_worker(slot):
            proc = workers.get(slot)
            if proc is None:
                proc = subprocess.Popen(
                    [worker_bin, lib_arg],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE)
                workers[slot] = proc
            return proc

        while True:
            line = sys.stdin.buffer.readline(MAX_MESSAGE + 1)
            if not line:
                break
            if len(line) > MAX_MESSAGE or not line.endswith(b"\n"):
                raise ProtocolError("oversized JSON request")
            message = json.loads(line)
            if isinstance(message, dict) and message.get("version") == 1:
                frame = decode(message)
                response = exchange_worker(get_worker(0), frame)
                reply = encode(response)
            else:
                calls, close_slots = decode_batch_request(message)
                for slot in close_slots:
                    proc = workers.pop(slot, None)
                    if proc is None:
                        raise ProtocolError(f"unknown worker slot {slot}")
                    close_worker(proc)
                if len(calls) == 1:
                    slot, frame = calls[0]
                    results = [(slot, exchange_worker(get_worker(slot), frame))]
                elif calls:
                    futures = [(slot, pool.submit(exchange_worker, get_worker(slot), frame))
                               for slot, frame in calls]
                    results = [(slot, future.result()) for slot, future in futures]
                else:
                    results = []
                reply = encode_batch_response(results)
            sys.stdout.write(json.dumps(reply, separators=(",", ":")) + "\n")
            sys.stdout.flush()
        for slot in list(workers):
            close_worker(workers.pop(slot))
        return 0
    except SetupError as error:
        print(str(error), file=sys.stderr)
        return 125
    except (BrokenPipeError, ProtocolError, ValueError) as error:
        print(str(error), file=sys.stderr)
        return 1
    finally:
        pool.shutdown(wait=False)
        for proc in workers.values():
            if proc.poll() is None:
                proc.kill()
            proc.wait()
        # The scorer needs no exported native worker state.
        if str(source) != "toy":
            library.unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(main())
