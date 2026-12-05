"""Every release a store has published, kept in history.json beside catalog.json.

A retired release leaves the catalog but keeps its signed row here, so the same
id and release can return only with the manifest that was signed before.
"""
from contextlib import contextmanager
import fcntl
import os
import stat
import uuid

from openrsi_contract import Rejected, canonical, read_regular, strict_json
from problem_package import verify

MAX_CATALOG = 4 * 1024**2
# shortcut: every publish reads and verifies the whole history; split the file before a store nears 64 MiB.
MAX_HISTORY = 64 * 1024**2


@contextmanager
def locked(store):
    """Hold the one lock for every read of catalog.json or history.json that leads to a write."""
    # O_NOFOLLOW and O_NONBLOCK: a link or a FIFO in the lock's place fails here. It is never followed or waited on.
    fd = os.open(store / ".publish.lock", os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("Publish lock must be a regular file.")
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def _rows(path, limit):
    try:
        value = strict_json(read_regular(path, limit))  # Refuses a link, even a dangling one.
    except FileNotFoundError:
        return []
    if (not isinstance(value, dict) or set(value) != {"version", "packages"}
            or type(value["version"]) is not int or value["version"] != 1 or not isinstance(value["packages"], list)):
        raise Rejected(f"Invalid {path.name}.")
    return value["packages"]


def _encoded(name, rows, limit):
    raw = canonical({"version": 1, "packages": rows}) + b"\n"
    if len(raw) > limit:
        raise ValueError(f"{name} exceeds its size limit.")
    return raw


def _replace(path, raw):
    temporary = path.with_name(f"{path.name}.{uuid.uuid4().hex}")
    # O_EXCL: the staging name must be new, so the bytes never go through a link or into a file already there.
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
        temporary.replace(path)
    except BaseException:
        temporary.unlink(missing_ok=True)
        raise


def live_rows(store):
    """Return the rows of catalog.json. Call under locked(store) when a write follows."""
    return _rows(store / "catalog.json", MAX_CATALOG)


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


def save(store, history, live):
    """Replace history.json, then catalog.json with the `live` rows. Call under locked(store).

    The history goes first, so a release the catalog lists is always on record.
    Both files are sized before either changes.
    """
    recorded, listed = _encoded("history.json", history, MAX_HISTORY), _encoded("catalog.json", live, MAX_CATALOG)
    _replace(store / "history.json", recorded)
    _replace(store / "catalog.json", listed)


def retire(store, public, identifier, release):
    """Take a release out of catalog.json. Its signed row stays in history.json."""
    with locked(store):
        live = live_rows(store)
        kept, retired = [], None
        for row in live:
            manifest = verify(row, public)
            if (manifest["id"], manifest["release"]) == (identifier, release):
                retired = manifest
            else:
                kept.append(row)
        if retired is None:
            raise ValueError("Release is not in the catalog.")
        save(store, claimed(store, public, live), kept)
    return {"id": identifier, "release": release, "package_sha256": retired["archive"]["sha256"]}
