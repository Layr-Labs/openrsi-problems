"""CGP1 carries two length-prefixed JSON documents and a streamed Lean export."""
import os
import stat
import struct
from enum import Enum

HEADER = struct.Struct(">4sII")
MAGIC = b"CGP1"
MAX_CLAIM = 512
MAX_PROGRAMS = 8 * 1024**2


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


def read_envelope(fd: int, max_bytes: int) -> tuple[bytes, bytes]:
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode) or info.st_size < HEADER.size:
        raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
    if info.st_size > max_bytes:
        raise InvalidSubmission(Reason.ARTIFACT_TOO_LARGE)
    with os.fdopen(fd, "rb", closefd=False) as stream:
        stream.seek(0)
        header = stream.read(HEADER.size)
        if len(header) != HEADER.size:
            raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
        magic, claim_len, programs_len = HEADER.unpack(header)
        if magic != MAGIC:
            raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
        validate_lengths(claim_len, programs_len)
        offset = HEADER.size + claim_len + programs_len
        if offset > info.st_size:
            raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
        if offset == info.st_size:
            raise InvalidSubmission(Reason.EXPORT_EMPTY)
        claim = stream.read(claim_len)
        programs = stream.read(programs_len)
        if len(claim) != claim_len or len(programs) != programs_len:
            raise InvalidSubmission(Reason.ENVELOPE_MALFORMED)
    # The verifier inherits the raw fd, including its offset. Undo buffered read-ahead.
    os.lseek(fd, offset, os.SEEK_SET)
    return claim, programs
