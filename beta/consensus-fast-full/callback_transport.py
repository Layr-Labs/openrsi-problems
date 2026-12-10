"""Serialization only. Isolation and JSON-line transport belong to OpenRSI."""
import base64
import binascii
import struct

# Leaves space for base64 padding, field names and a newline in an 8 MiB message.
MAX_FRAME = 6 * 1024 * 1024 - 256
MAX_MESSAGE = 8 * 1024 * 1024
MAX_BATCH_SLOTS = 200
# Reserve room for per-item JSON keys/slot indices inside the 8 MiB message budget.
MAX_BATCH_OVERHEAD_PER_ITEM = 64


class ProtocolError(ValueError):
    pass


def read_exact(stream, length):
    parts = []
    remaining = length
    while remaining:
        part = stream.read(remaining)
        if not part:
            raise ProtocolError("truncated native callback frame")
        parts.append(part)
        remaining -= len(part)
    return b"".join(parts)


def read_frame(stream):
    first = stream.read(1)
    if not first:
        return None
    size, = struct.unpack("<Q", first + read_exact(stream, 7))
    if size > MAX_FRAME:
        raise ProtocolError("native callback exceeds declared frame limit")
    return read_exact(stream, size)


def write_frame(stream, frame):
    if len(frame) > MAX_FRAME:
        raise ProtocolError("native callback exceeds declared frame limit")
    stream.write(struct.pack("<Q", len(frame)) + frame)
    stream.flush()


def _encode_b64(frame):
    if not isinstance(frame, (bytes, bytearray)) or len(frame) > MAX_FRAME:
        raise ProtocolError("callback exceeds declared frame limit")
    return base64.b64encode(frame).decode("ascii")


def _decode_b64(text, limit=MAX_FRAME):
    if not isinstance(text, str) or len(text) > ((limit + 2) // 3) * 4:
        raise ProtocolError("invalid callback base64")
    try:
        data = base64.b64decode(text, validate=True)
    except (ValueError, binascii.Error) as error:
        raise ProtocolError("invalid callback base64") from error
    if len(data) > limit or base64.b64encode(data).decode("ascii") != text:
        raise ProtocolError("noncanonical or oversized callback")
    return data


def _check_slot(slot):
    if type(slot) is not int or not 0 <= slot < MAX_BATCH_SLOTS:
        raise ProtocolError("invalid batch slot")
    return slot


def encode(frame):
    return {"version": 1, "frame": _encode_b64(frame)}


def decode(value):
    if (not isinstance(value, dict) or set(value) != {"version", "frame"}
            or type(value["version"]) is not int or value["version"] != 1):
        raise ProtocolError("invalid callback envelope")
    return _decode_b64(value["frame"])


def max_batch_frame_budget(count):
    return max(0, MAX_FRAME - count * MAX_BATCH_OVERHEAD_PER_ITEM)


def encode_batch_request(calls, close=()):
    if len(calls) > MAX_BATCH_SLOTS or len(close) > MAX_BATCH_SLOTS:
        raise ProtocolError("batch exceeds slot limit")
    seen_calls, encoded_calls, total = set(), [], 0
    budget = max_batch_frame_budget(len(calls))
    for slot, frame in calls:
        _check_slot(slot)
        if slot in seen_calls:
            raise ProtocolError("duplicate batch call slot")
        seen_calls.add(slot)
        total += len(frame)
        if total > budget:
            raise ProtocolError("batched callback exceeds declared frame limit")
        encoded_calls.append({"slot": slot, "frame": _encode_b64(frame)})
    seen_close, encoded_close = set(), []
    for slot in close:
        _check_slot(slot)
        if slot in seen_close or slot in seen_calls:
            raise ProtocolError("duplicate or conflicting close slot")
        seen_close.add(slot)
        encoded_close.append(slot)
    if not encoded_calls and not encoded_close:
        raise ProtocolError("empty callback batch")
    return {"version": 2, "calls": encoded_calls, "close": encoded_close}


def decode_batch_request(value):
    if (not isinstance(value, dict) or set(value) != {"version", "calls", "close"}
            or type(value["version"]) is not int or value["version"] != 2
            or not isinstance(value["calls"], list) or not isinstance(value["close"], list)
            or len(value["calls"]) > MAX_BATCH_SLOTS or len(value["close"]) > MAX_BATCH_SLOTS):
        raise ProtocolError("invalid batch request envelope")
    seen_calls, calls, total = set(), [], 0
    budget = max_batch_frame_budget(len(value["calls"]))
    for entry in value["calls"]:
        if not isinstance(entry, dict) or set(entry) != {"slot", "frame"}:
            raise ProtocolError("invalid batch call entry")
        slot = _check_slot(entry["slot"])
        if slot in seen_calls:
            raise ProtocolError("duplicate batch call slot")
        seen_calls.add(slot)
        data = _decode_b64(entry["frame"], limit=budget - total)
        total += len(data)
        calls.append((slot, data))
    seen_close, close = set(), []
    for slot in value["close"]:
        _check_slot(slot)
        if slot in seen_close or slot in seen_calls:
            raise ProtocolError("duplicate or conflicting close slot")
        seen_close.add(slot)
        close.append(slot)
    if not calls and not close:
        raise ProtocolError("empty callback batch")
    return calls, close


def encode_batch_response(results):
    if len(results) > MAX_BATCH_SLOTS:
        raise ProtocolError("batch response exceeds slot limit")
    seen, encoded, total = set(), [], 0
    budget = max_batch_frame_budget(len(results))
    for slot, frame in results:
        _check_slot(slot)
        if slot in seen:
            raise ProtocolError("duplicate batch response slot")
        seen.add(slot)
        total += len(frame)
        if total > budget:
            raise ProtocolError("batched callback response exceeds declared frame limit")
        encoded.append({"slot": slot, "frame": _encode_b64(frame)})
    return {"version": 2, "results": encoded}


def decode_batch_response(value, expected_slots):
    if (not isinstance(value, dict) or set(value) != {"version", "results"}
            or type(value["version"]) is not int or value["version"] != 2
            or not isinstance(value["results"], list)
            or len(value["results"]) != len(expected_slots)):
        raise ProtocolError("invalid batch response envelope")
    results, total = [], 0
    budget = max_batch_frame_budget(len(expected_slots))
    for entry, expected_slot in zip(value["results"], expected_slots):
        if not isinstance(entry, dict) or set(entry) != {"slot", "frame"}:
            raise ProtocolError("invalid batch response entry")
        slot = _check_slot(entry["slot"])
        if slot != expected_slot:
            raise ProtocolError("batch response slot mismatch")
        data = _decode_b64(entry["frame"], limit=budget - total)
        total += len(data)
        results.append((slot, data))
    return results
