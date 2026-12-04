"""Every release a store has published, kept in history.json beside catalog.json.

A retired release leaves the catalog but keeps its signed row here, so the same
id and release can return only with the manifest that was signed before.
"""
from contextlib import contextmanager
import fcntl
import uuid

from openrsi_contract import Rejected, canonical, read_regular, strict_json
from problem_package import verify

MAX_CATALOG = 4 * 1024**2
# shortcut: every publish reads and verifies the whole history; split the file before a store nears 64 MiB.
MAX_HISTORY = 64 * 1024**2


@contextmanager
def locked(store):
    """Hold the one lock for every read of catalog.json or history.json that leads to a write."""
    with (store / ".publish.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def _rows(path, limit):
    try:
        value = strict_json(read_regular(path, limit))  # Refuses a link, even a dangling one.
    except FileNotFoundError:
        return []
    if (not isinstance(value, dict) or set(value) != {"version", "packages"}
            or type(value["version"]) is not int or value["version"] != 1 or not isinstance(value["packages"], list)):
        raise Rejected(f"Invalid {path.name}.")
    return value["packages"]


def _replace(path, rows, limit):
    raw = canonical({"version": 1, "packages": rows}) + b"\n"
    if len(raw) > limit:
        raise ValueError(f"{path.name} exceeds its size limit.")
    temporary = path.with_name(f"{path.name}.{uuid.uuid4().hex}")
    temporary.write_bytes(raw)
    temporary.replace(path)


def claimed(store, public, live, envelope=None):
    """Return the history to save before `envelope` joins the `live` catalog rows. Call under locked(store)."""
    rows, published = [], {}
    for source, message in (
        (_rows(store / "history.json", MAX_HISTORY), "Invalid history.json."),
        # A store older than the history starts from its live rows.
        (live, "A catalog row differs from the release history."),
        ([] if envelope is None else [envelope],
         "Release was already published with different contents; choose a new release identifier."),
    ):
        for row in source:
            manifest = verify(row, public)
            previous = published.setdefault((manifest["id"], manifest["release"]), manifest)
            if previous is manifest:
                rows.append(row)
            elif previous != manifest:
                raise ValueError(message)
    return rows


def save(store, rows):
    """Replace history.json. Call under locked(store), before catalog.json lists a new row."""
    _replace(store / "history.json", rows, MAX_HISTORY)


def retire(store, public, identifier, release):
    """Take a release out of catalog.json. Its signed row stays in history.json."""
    with locked(store):
        live = _rows(store / "catalog.json", MAX_CATALOG)
        kept, retired = [], None
        for row in live:
            manifest = verify(row, public)
            if (manifest["id"], manifest["release"]) == (identifier, release):
                retired = manifest
            else:
                kept.append(row)
        if retired is None:
            raise ValueError("Release is not in the catalog.")
        save(store, claimed(store, public, live))
        _replace(store / "catalog.json", kept, MAX_CATALOG)
    return {"id": identifier, "release": release, "package_sha256": retired["archive"]["sha256"]}
