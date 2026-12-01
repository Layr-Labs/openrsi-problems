"""Entry point used only inside the platform's protected protocol container."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, "/opt/problem")
from callback_transport import MAX_MESSAGE, ProtocolError, decode, encode, read_frame, write_frame


def main():
    # A transferred shared object is non-executable. Copy into this stage's own
    # writable area; no other stage or the trusted scorer loads these bytes.
    source = Path("/input/library")
    library = Path("/work/libprotocol.so")
    if not source.is_file() or source.is_symlink():
        print("missing compiled library", file=sys.stderr)
        return 1
    shutil.copyfile(source, library)
    library.chmod(0o500)
    process = subprocess.Popen(
        ["/opt/problem/bin/protocol-worker", str(library)],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        while True:
            line = sys.stdin.buffer.readline(MAX_MESSAGE + 1)
            if not line:
                break
            if len(line) > MAX_MESSAGE or not line.endswith(b"\n"):
                raise ProtocolError("oversized JSON request")
            frame = decode(json.loads(line))
            write_frame(process.stdin, frame)
            response = read_frame(process.stdout)
            if response is None:
                raise ProtocolError("native worker exited before its response")
            sys.stdout.write(json.dumps(encode(response), separators=(",", ":")) + "\n")
            sys.stdout.flush()
        process.stdin.close()
        status = process.wait()
        if status:
            return 1
        return 0
    except (BrokenPipeError, ProtocolError, ValueError) as error:
        print(str(error), file=sys.stderr)
        return 1
    finally:
        if process.poll() is None:
            process.kill()
        process.wait()
        # The scorer needs no exported native worker state.
        library.unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(main())
