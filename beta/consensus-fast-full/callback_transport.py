"""Serialization only. Isolation and JSON-line transport belong to OpenRSI."""
import base64
import binascii
import struct

# Leaves space for base64 padding, field names and a newline in an 8 MiB message.
MAX_FRAME = 6 * 1024 * 1024 - 256
MAX_MESSAGE = 8 * 1024 * 1024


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


def encode(frame):
    if len(frame) > MAX_FRAME:
        raise ProtocolError("callback exceeds declared frame limit")
    return {"version": 1, "frame": base64.b64encode(frame).decode("ascii")}


def decode(value):
    if (not isinstance(value, dict) or set(value) != {"version", "frame"}
            or type(value["version"]) is not int or value["version"] != 1
            or not isinstance(value["frame"], str)
            or len(value["frame"]) > ((MAX_FRAME + 2) // 3) * 4):
        raise ProtocolError("invalid callback envelope")
    try:
        data = base64.b64decode(value["frame"], validate=True)
    except (ValueError, binascii.Error) as error:
        raise ProtocolError("invalid callback base64") from error
    if len(data) > MAX_FRAME or base64.b64encode(data).decode("ascii") != value["frame"]:
        raise ProtocolError("noncanonical or oversized callback")
    return data
