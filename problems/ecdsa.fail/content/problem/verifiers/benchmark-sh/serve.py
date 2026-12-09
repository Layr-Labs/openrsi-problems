#!/usr/bin/env python3
"""Stateless eval sidecar for ecdsa-fail checkpoints using `benchmark-sh`.

Runs the SAME scoring core as the one-shot verifier (grade.score_candidate) --
assemble the trusted harness + the candidate module and run the upstream
benchmark.sh -- behind Dungeness's gateway (`/evaluator/score`). Because the
benchmark derives its test points from the candidate's own op stream, the
returned score IS the real objective, the same one the verifier reports.

Unlike the historical single-file `experiment-bin` sidecar, the candidate here
is the whole `src/point_add/` module submitted as an opaque TAR archive. Each
request unpacks into a private temporary directory and compiles/simulates under
a distinct unprivileged UID/GID. A bounded pool runs `1..16` requests
concurrently (default one).

Run state -- submission budgets, best-score tracking, sequenced event logging,
and atomic `passing-candidates/<sha256>.json` persistence -- is owned by the
Dungeness gateway. On `status == "ok"`, this sidecar returns the validated
UTF-8 source map in-band as `retained_candidate` for the gateway to verify by
SHA-256 and persist in the trusted `usage/` mount.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import tarfile
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import grade

SIDECAR_CONTRACT = "stateless-evaluator-v1"
PORT = int(os.environ.get("DEV_SCORER_PORT", "8090"))
MAX_PARALLEL_EVALUATIONS = int(os.environ.get("MAX_PARALLEL_EVALUATIONS", "1"))
if not 1 <= MAX_PARALLEL_EVALUATIONS <= 16:
    raise ValueError("MAX_PARALLEL_EVALUATIONS must be 1..16")
# Operator physical-memory admission budget per concurrent evaluation slot
# (separate from grade.MEMORY_LIMIT, which sets prlimit --as virtual space).
# Measured Dec 9, 2026 on an 11,610,514-op production circuit: 0.62 GiB peak
# anonymous memory (1.54 GiB incl. file cache) for 1 slot, and 1.83 GiB anon
# (3.78 GiB incl. cache) for 3 concurrent slots. Default 2 GiB/slot leaves
# headroom for larger circuits while fitting 3 slots in an 8 GiB container
# (6.5 GiB required) and 8 slots in 16.5 GiB.
SLOT_MEMORY_BYTES = int(os.environ.get("SLOT_MEMORY_BYTES", str(2 * 1024**3)))
if SLOT_MEMORY_BYTES <= 0:
    raise ValueError("SLOT_MEMORY_BYTES must be positive")
MAX_SOURCE_BYTES = int(os.environ.get("MAX_SOURCE_BYTES", str(16 * 1024 * 1024)))
MAX_CANDIDATE_BYTES = 8 * 1024**2
MAX_CANDIDATE_FILES = 2000

NOTE = (
    "real objective (avg_Toffoli x peak_qubits, lower is better); the verifier "
    "re-runs this same benchmark for the reported score"
)

_slots = threading.BoundedSemaphore(MAX_PARALLEL_EVALUATIONS)
_lock = threading.Lock()
_next_attempt = 0


def _iter_candidate_files(root: Path) -> list[tuple[str, Path]]:
    """Return regular files sorted by relative POSIX path string (matching gateway and verifier)."""
    return sorted(
        (item.relative_to(root).as_posix(), item)
        for item in root.rglob("*")
        if item.is_file()
    )


def _candidate_digest(path: Path) -> str:
    digest = hashlib.sha256()
    for name, child in _iter_candidate_files(path):
        digest.update(name.encode("utf-8"))
        digest.update(b"\0")
        digest.update(child.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def _retained_candidate_document(module: Path, digest: str) -> dict:
    """Return the exact scored UTF-8 source snapshot for gateway retention."""
    files = {}
    size = 0
    for name, path in _iter_candidate_files(module):
        raw = path.read_bytes()
        size += len(raw)
        if size > MAX_CANDIDATE_BYTES or len(files) >= MAX_CANDIDATE_FILES:
            raise OSError("Candidate retention supports at most 8 MiB and 2000 files")
        files[name] = raw.decode("utf-8")
    return {"schema_version": 1, "candidate_sha256": digest, "files": files}


def _candidate_format_findings(root: Path) -> list[dict]:
    """Apply the same public candidate file contract to local and remote checks."""
    findings = []
    for name, path in _iter_candidate_files(root):
        rule = None
        if path.suffix != ".rs":
            rule = "candidate-not-rust"
        else:
            try:
                path.read_bytes().decode("utf-8")
            except UnicodeDecodeError:
                rule = "candidate-not-utf8"
        if rule:
            findings.append({"path": name, "rule": rule, "line": 1})
    return findings


def _safe_extract_tar(data: bytes, dest: Path) -> None:
    """Extract a tar of the point_add module into dest, rejecting path escapes."""
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tar:
        dest_resolved = dest.resolve()
        members = tar.getmembers()
        if (
            len(members) > 4000
            or sum(m.isfile() for m in members) > MAX_CANDIDATE_FILES
            or sum(m.size for m in members) > MAX_CANDIDATE_BYTES
        ):
            raise ValueError("Candidate exceeds 8 MiB or 4000 archive entries")
        for member in members:
            if not (member.isfile() or member.isdir()):
                raise ValueError("tar may contain only regular files and dirs")
            target = (dest / member.name).resolve()
            if not target.is_relative_to(dest_resolved):
                raise ValueError("tar entry escapes destination")
        if hasattr(tarfile, "data_filter"):
            tar.extractall(dest, filter="data")  # noqa: S202 - members validated above
        else:
            tar.extractall(dest)  # noqa: S202 - members validated above


class Handler(BaseHTTPRequestHandler):
    def _reply(self, code: int, payload: dict) -> None:
        body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        self.send_response(code)
        self.send_header("content-type", "application/json")
        self.send_header("content-length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:  # noqa: N802
        if self.path == "/healthz":
            self._reply(200, {"status": "ok", "contract": SIDECAR_CONTRACT})
        else:
            self._reply(404, {"error": "not found"})

    def do_POST(self) -> None:  # noqa: N802
        global _next_attempt
        if self.path != "/score":
            self._reply(404, {"error": "not found"})
            return
        try:
            length = int(self.headers.get("content-length", "0"))
        except ValueError:
            length = 0
        if length <= 0 or length > MAX_SOURCE_BYTES:
            self._reply(400, {"error": "missing or oversized candidate tar"})
            return
        source = self.rfile.read(length)
        if len(source) != length:
            self._reply(400, {"error": "truncated candidate tar"})
            return
        digest = hashlib.sha256(source).hexdigest()
        with tempfile.TemporaryDirectory(prefix="ecdsa-request-") as tmp:
            root = Path(tmp)
            # Each compiler gets a different UID and a private build directory.
            # The original submitted snapshot remains root-owned and private.
            root.chmod(0o711)
            module = root / "point_add"
            module.mkdir(mode=0o700)
            try:
                _safe_extract_tar(source, module)
                module.chmod(0o700)  # Ignore archive modes on the private snapshot root.
                candidate_digest = _candidate_digest(module)
                findings = _candidate_format_findings(module)
            except (ValueError, tarfile.TarError):
                self._reply(400, {"error": "invalid candidate archive"})
                return
            with _slots:
                with _lock:
                    _next_attempt += 1
                    attempt_index = _next_attempt
                retained_candidate = None
                try:
                    if findings:
                        details = {
                            "status": "screen_rejected",
                            "score": grade.INVALID_SCORE,
                            "avg_toffoli": None,
                            "peak_qubits": None,
                            "screening_findings": findings[:20],
                            "screening_findings_truncated": len(findings) > 20,
                            "stderr_tail": (
                                "Only UTF-8 .rs files belong in src/point_add/. "
                                "Move notes and other non-Rust files outside it and evaluate again.\n"
                                + json.dumps(findings[:5], ensure_ascii=True)[:700]
                            ),
                        }
                    else:
                        uid = 20001 + ((attempt_index - 1) % 30000)
                        score_kwargs: dict[str, object] = {
                            "workdir": root / "build",
                            "identity": (uid, uid),
                        }
                        if MAX_PARALLEL_EVALUATIONS > 1:
                            score_kwargs["cargo_jobs"] = max(
                                1, (os.cpu_count() or 1) // MAX_PARALLEL_EVALUATIONS
                            )
                        details = grade.score_candidate(module, **score_kwargs)
                        if details["status"] == "ok":
                            retained_candidate = _retained_candidate_document(
                                module, candidate_digest
                            )
                except Exception:  # Never leak internals to the agent.
                    self._reply(500, {"error": "scoring failed"})
                    return
                status, score = details["status"], details["score"]
                metrics = {
                    name: details[name]
                    for name in ("avg_toffoli", "peak_qubits")
                    if details.get(name) is not None
                }
                payload = {
                    "status": status,
                    "source_sha256": digest,
                    "candidate_sha256": candidate_digest,
                    "score": score,
                    "metrics": metrics,
                    "avg_toffoli": details["avg_toffoli"],
                    "peak_qubits": details["peak_qubits"],
                    "note": NOTE,
                }
                if retained_candidate is not None:
                    payload["retained_candidate"] = retained_candidate
                if details.get("screening_findings"):
                    payload["screening_findings"] = details["screening_findings"]
                    payload["screening_findings_truncated"] = details.get(
                        "screening_findings_truncated", False
                    )
                if status != "ok":
                    payload["detail"] = (
                        "\n".join(
                            f"{stream}:\n{details[key][-1000:]}"
                            for stream, key in (
                                ("stdout", "stdout_tail"),
                                ("stderr", "stderr_tail"),
                            )
                            if details.get(key)
                        )
                        or "Candidate evaluation failed without diagnostic output."
                    )
            self._reply(200, payload)

    def log_message(self, *args) -> None:  # silence request logging
        pass


def validate_parallel_resources() -> None:
    if MAX_PARALLEL_EVALUATIONS == 1:
        return
    # Parallelism is operator-enabled, never selected by a submitted candidate.
    # Require a finite container memory limit covering the operator per-slot
    # physical budget (SLOT_MEMORY_BYTES, default 2 GiB) plus 512 MiB overhead.
    limit_file = Path("/sys/fs/cgroup/memory.max")
    if not limit_file.exists():
        limit_file = Path("/sys/fs/cgroup/memory/memory.limit_in_bytes")
    try:
        capacity = int(limit_file.read_text().strip())
    except (OSError, ValueError):
        raise ValueError("Parallel evaluation requires an explicit container memory limit") from None
    required = MAX_PARALLEL_EVALUATIONS * SLOT_MEMORY_BYTES + 512 * 1024**2
    if SLOT_MEMORY_BYTES <= 0 or capacity < required:
        raise ValueError(
            "Container memory must cover every evaluation slot "
            f"({MAX_PARALLEL_EVALUATIONS} * {SLOT_MEMORY_BYTES} B) plus 512 MiB overhead"
        )


if __name__ == "__main__":
    if not grade.EVALUATOR_ROOT.is_dir():
        raise SystemExit(f"eval sidecar: evaluator missing: {grade.EVALUATOR_ROOT}")
    validate_parallel_resources()
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
