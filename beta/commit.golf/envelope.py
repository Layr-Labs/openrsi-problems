"""CGP1 carries two length-prefixed JSON documents and a streamed Lean export."""
from enum import Enum
import os
from pathlib import Path
import stat
import struct
import sys

_VERIFIER = str(Path(__file__).resolve().parent / "verifier")
if _VERIFIER not in sys.path:
    sys.path.insert(0, _VERIFIER)
from check_submission import MAX_CLAIM_BYTES as MAX_CLAIM, MAX_FILE_BYTES as MAX_PROGRAMS

HEADER = struct.Struct(">4sII")
MAGIC = b"CGP1"


class Reason(str, Enum):
    ENVELOPE_MALFORMED = "envelope_malformed"
    CLAIM_INVALID = "claim_invalid"
    PROGRAMS_INVALID = "programs_invalid"
    EXPORT_EMPTY = "export_empty"
    ARTIFACT_TOO_LARGE = "artifact_too_large"
    SCORE_TOO_LARGE = "score_exceeds_max_safe_integer"
    EXPORT_MALFORMED = "export_malformed"
    STATEMENT_MISMATCH = "statement_mismatch"
    AXIOM_NOT_PERMITTED = "axiom_not_permitted"
    KERNEL_REJECTED = "kernel_rejected"
    VERIFIER_LIMIT = "verifier_limit"


VERIFIER_REJECTIONS = {
    10: Reason.EXPORT_MALFORMED,
    11: Reason.STATEMENT_MISMATCH,
    12: Reason.AXIOM_NOT_PERMITTED,
    13: Reason.KERNEL_REJECTED,
}


class InvalidSubmission(ValueError):
    def __init__(self, reason: Reason):
        self.reason = reason
        super().__init__(reason.value)


def validate_lengths(claim_len: int, programs_len: int):
    if not 1 <= claim_len <= MAX_CLAIM:
        raise InvalidSubmission(Reason.CLAIM_INVALID)
    if not 1 <= programs_len <= MAX_PROGRAMS:
        raise InvalidSubmission(Reason.PROGRAMS_INVALID)


def write_prefix(stream, claim: bytes, programs: bytes) -> int:
    validate_lengths(len(claim), len(programs))
    stream.write(HEADER.pack(MAGIC, len(claim), len(programs)))
    stream.write(claim)
    stream.write(programs)
    stream.flush()
    return HEADER.size + len(claim) + len(programs)


def read_exact(fd: int, size: int) -> bytes:
    chunks = bytearray()
    while len(chunks) < size:
        piece = os.read(fd, size - len(chunks))
        if not piece:
            raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
        chunks.extend(piece)
    return bytes(chunks)


def read_envelope(fd: int, max_bytes: int) -> tuple[bytes, bytes]:
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode) or info.st_size < HEADER.size:
        raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
    if info.st_size > max_bytes:
        raise InvalidSubmission(Reason.ARTIFACT_TOO_LARGE)
    os.lseek(fd, 0, os.SEEK_SET)
    magic, claim_len, programs_len = HEADER.unpack(read_exact(fd, HEADER.size))
    if magic != MAGIC:
        raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
    validate_lengths(claim_len, programs_len)
    offset = HEADER.size + claim_len + programs_len
    if offset > info.st_size:
        raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
    if offset == info.st_size:
        raise InvalidSubmission(Reason.EXPORT_EMPTY)
    return read_exact(fd, claim_len), read_exact(fd, programs_len)
