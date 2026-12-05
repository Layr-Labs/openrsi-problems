#!/usr/bin/env python3
"""Check that published problem releases never change bytes."""

import argparse
import ast
import fcntl
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
from unittest.mock import patch


SPEC = Path(__file__).resolve().with_name("PublishedReleasesNeverChangeBytes.tla")
ROOT = SPEC.parents[3]
DELIVERY = "script/problem_delivery.py"
LEGACY = "tools/problem-publisher/publisher/publish.py"
HISTORY = "tools/problem-publisher/shared/release_history.py"
# SHA-256 of each file as last reviewed. `shasum -a 256 FILE` prints the same value.
COVERED_FILES = {  # the code the facts are read from
    DELIVERY: "30e503ebfb4ba98c1599530510e60240cbf043ffe0ce5aa4cd3cbd1e7dd0f908",
    LEGACY: "68e7db8eadef1ea06206c1b3e431d45b31cc56eeb38bc04e516756a786b96d97",
    HISTORY: "0776a6f1791d36367398bb0af08cde87c8df320b230c1d860a838d48c4baa303",
}
CONTEXT_FILES = {  # the CLI that runs both writers and retirement, its guide, and the receipt verifier
    "script/publish-problem.py": "e048a335e8abc74fc71cf608fe509499db61482a74b76cad660038240b381040",
    "docs/publishing.md": "bacdd799be4814352d11a918d6f32019af6e49e20d6532d1a1289fd5a6cc1993",
    "tools/problem-publisher/shared/problem_package.py": "1ba049730663d2865a6e5d6992a00d9e4462b37c7ec00009a3e3608c33b832d2",
}
TLA2TOOLS_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
JAR_READ_LIMIT = 16 * 1024**2  # the pinned jar is 2.2 MB
# What Java inherits. JAVA_TOOL_OPTIONS, _JAVA_OPTIONS, JDK_JAVA_OPTIONS and CLASSPATH would change what it runs.
JAVA_ENV = ("PATH", "SYSTEMROOT", "LANG", "LC_ALL", "LC_CTYPE")

RULE = "PublishedReleaseKeepsItsBytes"
RETIREMENT_RULE = "UnrelatedRetirementPersists"
RULE_LABELS = {
    RULE: "The published release keeps its bytes",
    RETIREMENT_RULE: "The unrelated release stays retired",
}
WITNESSES = [  # what a passing run must reach, so that it does not pass by doing nothing
    "ReachNoPreparedLiveConflict",
    "ReachNoLegacyLiveConflict",
    "ReachNoRetiredTarget",
    "ReachNoPreparedHistoryConflict",
    "ReachNoLegacyHistoryConflict",
    "ReachNoSameDigestRepublish",
    "ReachNoRetiredOther",
]
DUPLICATE = "Release already exists; choose a new release identifier."
REPUBLISHED = "Release was already published with different contents; choose a new release identifier."
# The two checks as the safe code has them. Each may lose only the part its seed removes.
CHECKED_CATALOG = f"""
def _checked_catalog(live, manifest, public, api):
    \"\"\"Return the live rows when the v1 catalog has room for this release and does not list it.\"\"\"
    if len(live) >= 100:
        raise ValueError("The v1 catalog is full; retire a release first.")
    for item in live:
        previous = api.verify(item, public)
        if (previous["id"], previous["release"]) == (manifest["id"], manifest["release"]):
            raise ValueError("{DUPLICATE}")
    return live
"""
CLAIMED = f"""
def claimed(store, public, live, envelope=None):
    \"\"\"Return the history to save before `envelope` joins the `live` catalog rows. Call under locked(store).\"\"\"
    rows, published = [], {{}}
    for source, message in (
        (_rows(store / "history.json", MAX_HISTORY), "Invalid history.json."),
        (live, "A catalog row differs from the release history."),
        ([] if envelope is None else [envelope], "{REPUBLISHED}"),
    ):
        for row in source:
            manifest = verify(row, public)
            previous = published.setdefault((manifest["id"], manifest["release"]), manifest)
            if previous is manifest:
                rows.append(row)
            elif previous != manifest:
                raise ValueError(message)
    return rows
"""


def normal(source):
    """Each statement of source as ast.unparse prints it, to compare with the statements read from a file."""
    return [ast.unparse(node) for node in ast.parse(source).body]


# What every writer relies on in release_history: each function's statements after its docstring.
HISTORY_BODIES = {
    "locked": normal("""
fd = os.open(store / ".publish.lock", os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
try:
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        raise ValueError("Publish lock must be a regular file.")
    fcntl.flock(fd, fcntl.LOCK_EX)
    yield
finally:
    os.close(fd)
"""),
    "live_rows": normal("""
return _rows(store / "catalog.json", MAX_CATALOG)
"""),
    "save": normal("""
recorded, listed = _encoded("history.json", history, MAX_HISTORY), _encoded("catalog.json", live, MAX_CATALOG)
_replace(store / "history.json", recorded)
_replace(store / "catalog.json", listed)
"""),
    "_replace": normal("""
temporary = path.with_name(f"{path.name}.{uuid.uuid4().hex}")
fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
try:
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
    temporary.replace(path)
except BaseException:
    temporary.unlink(missing_ok=True)
    raise
"""),
}
PREPARED_LOCK, LEGACY_LOCK, RETIRE_LOCK = "release_history.locked(store)", "locked(args.store)", "locked(store)"
PREPARED_READS = normal("""
live = _checked_catalog(release_history.live_rows(store), manifest, public, api)
published = release_history.claimed(store, public, live, envelope)
""")
PREPARED_WRITE = normal("""
release_history.save(store, published, [*live, envelope])
""")
LEGACY_STEPS = normal("""
live = live_rows(args.store)
existing = [verify(item, public) for item in live]
if any((v["id"], v["release"]) == (definition["id"], definition["release"]) for v in existing):
    raise ValueError("Release already exists; publish a new release identifier.")
published = claimed(args.store, public, live, envelope)
save(args.store, published, [*live, envelope])
""")
RETIRE_STEPS = normal("""
live = live_rows(store)
save(store, claimed(store, public, live), kept)
""")
[HISTORY_CHECK] = normal("""
if previous is manifest:
    rows.append(row)
elif previous != manifest:
    raise ValueError(message)
""")
# Replay steps that break a rule.
OVERWRITTEN, RETIRED = "publish B while A is live", "publish B after retirement"
RETURNED = "retire the unrelated release while a writer holds the lock"
MODEL_ONLY = "the replay does not run the legacy writer"


class OutOfSync(Exception):
    pass


class CheckFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise OutOfSync(message)


def expect(condition, message):
    if not condition:
        raise CheckFailure(message)


def parse(source_root, path):
    try:
        return ast.parse((source_root / path).read_text())
    except OSError as error:
        raise OutOfSync(f"Cannot read {path}: {error}") from error


def file_sha256(path):
    try:
        return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
    except OSError as error:
        raise OutOfSync(f"Cannot read {path}: {error}") from error


def function(module, name):
    matches = [node for node in module.body if isinstance(node, ast.FunctionDef) and node.name == name]
    require(len(matches) == 1, f"Expected one top-level {name} function")
    return matches[0]


def code(node):
    return [ast.unparse(item) for item in node.body]


def body(node):
    """Each statement of a function as source text, without its docstring."""
    return code(node)[ast.get_docstring(node) is not None:]


def matches(path, module, source, unsafe):
    """Whether a function is exactly source. Its only other accepted shape is source after the unsafe edit."""
    expected = ast.parse(source)
    name = expected.body[0].name
    found = ast.dump(function(module, name))
    if found == ast.dump(expected.body[0]):
        return True
    unsafe(expected)
    require(found == ast.dump(expected.body[0]), f"{path}: unrecognized {name}")
    return False


def statements(node):
    """Every statement under node as source text, in source order."""
    found = [item for item in ast.walk(node) if isinstance(item, ast.stmt) and item is not node]
    return [ast.unparse(item) for item in sorted(found, key=lambda item: (item.lineno, item.col_offset))]


def in_order(node, steps):
    """Whether node holds each step exactly once, in this order."""
    return [text for text in statements(node) if text in steps] == steps


def lock_blocks(node, held):
    blocks = [item for item in ast.walk(node)
              if isinstance(item, ast.With) and [ast.unparse(entry) for entry in item.items] == [held]]
    return sorted(blocks, key=lambda item: (item.lineno, item.col_offset))  # ast.walk is not in source order


def locks(path, node, held, steps):
    """Whether the one store lock in node covers every step. The steps must be there, locked or not."""
    blocks = lock_blocks(node, held)
    covered = len(blocks) == 1 and in_order(blocks[0], steps)
    require(in_order(node, steps) and (covered or not blocks),
            f"{path}: expected these steps once and in order, all inside the store lock or with no lock: {steps}")
    return covered


def read_facts(source_root):
    """A fact is TRUE only for the exact safe code. Any other shape is FALSE or OUT OF SYNC."""
    delivery = parse(source_root, DELIVERY)
    prepared_guard = matches(DELIVERY, delivery, CHECKED_CATALOG, drop_duplicate_check)

    # publish locks twice. The first hold only fails fast. The lock protects the release only when
    # the hold that replaces the catalog also reads the catalog and the history again.
    prepared = function(delivery, "publish")
    holds = lock_blocks(prepared, PREPARED_LOCK)
    require(len(holds) == 2 and code(holds[1])[-1:] == PREPARED_WRITE
            and ast.unparse(prepared).count("release_history.save(") == 1,
            f"{DELIVERY}: expected two store lock holds, the second ending with the one save of the history and the catalog")
    prepared_lock = code(holds[1])[:2] == PREPARED_READS
    require(prepared_lock or code(holds[0]) == PREPARED_READS,
            f"{DELIVERY}: expected the catalog and the history to be read under the store lock")

    legacy_module, history = parse(source_root, LEGACY), parse(source_root, HISTORY)
    legacy_lock = locks(LEGACY, function(legacy_module, "main"), LEGACY_LOCK, LEGACY_STEPS)
    retirement_lock = locks(HISTORY, function(history, "retire"), RETIRE_LOCK, RETIRE_STEPS)
    retains_history = matches(HISTORY, history, CLAIMED, drop_history_check)
    for name, expected in HISTORY_BODIES.items():
        require(body(function(history, name)) == expected, f"{HISTORY}: unrecognized {name}")
    return {
        "PreparedLiveGuard": prepared_guard,
        "LegacyLiveGuard": True,  # LEGACY_STEPS holds the check, and a file without it is OUT OF SYNC
        "PreparedStoreLock": prepared_lock,
        "LegacyDirectStoreLock": legacy_lock,
        "RetainDigestHistory": retains_history,
        "RetirementUsesLock": retirement_lock,
    }


def drop_duplicate_check(delivery):
    del function(delivery, "_checked_catalog").body[-2]


def reuse_first_reads(delivery):
    holds = lock_blocks(function(delivery, "publish"), PREPARED_LOCK)
    require(len(holds) == 2 and code(holds[1])[:2] == PREPARED_READS,
            "The seed expects a first check, then a lock hold that reads the catalog and the history again")
    holds[0].body, holds[1].body = holds[1].body[:2], holds[1].body[2:]


def drop_history_check(history):
    checks = [node for node in ast.walk(function(history, "claimed"))
              if isinstance(node, ast.If) and ast.unparse(node) == HISTORY_CHECK]
    require(len(checks) == 1, "The seed expects one history check")
    checks[0].orelse = []


def without_lock(name, held):
    def edit(module):
        body = function(module, name).body
        blocks = [index for index, node in enumerate(body) if node in lock_blocks(function(module, name), held)]
        require(len(blocks) == 1, f"The seed expects one store lock at the top of {name}")
        body[blocks[0]:blocks[0] + 1] = body[blocks[0]].body
    return edit


# deliberate edit -> (the one fact it turns FALSE, the file, the edit, the rules it breaks, the replay step that breaks one)
SEEDS = {
    "drop the history check": ("RetainDigestHistory", HISTORY, drop_history_check, {RULE}, RETIRED),
    # A writer that replaces the catalog from a stale read also restores a row retired since that read.
    "reuse the catalog and the history read before the copy":
        ("PreparedStoreLock", DELIVERY, reuse_first_reads, {RULE, RETIREMENT_RULE}, OVERWRITTEN),
    "run the legacy writer without the store lock":
        ("LegacyDirectStoreLock", LEGACY, without_lock("main", LEGACY_LOCK), {RULE, RETIREMENT_RULE}, MODEL_ONLY),
    "retire without the store lock":
        ("RetirementUsesLock", HISTORY, without_lock("retire", RETIRE_LOCK), {RETIREMENT_RULE}, RETURNED),
    # Not a break: the history check also covers a live release. The live check still keeps it from being listed twice.
    "drop the live duplicate check": ("PreparedLiveGuard", DELIVERY, drop_duplicate_check, set(), None),
}


def seed_break(scratch, path, edit):
    for name in COVERED_FILES:
        copy = scratch / name
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, copy)
    module = ast.parse((scratch / path).read_text())
    edit(module)
    (scratch / path).write_text(ast.unparse(module))
    return scratch


def make_delivery(author, delivery, source, directory, image):
    directory.mkdir()
    definition, _, files = author.validate(source)
    with patch.object(delivery, "export_image", side_effect=lambda _, target: copy_image(delivery, image, target)):
        manifest = delivery.prepare(author, source, definition, "fixture", directory)
    shutil.copyfile(image, directory / "reference.tar.gz")
    author.write_json(directory / "report.json", {
        "version": 2, "kind": "problem-check", "passed": True,
        "compatibility": {"passed": True}, "repeatability": {"passed": True},
        "checks": [{"name": name, "passed": True} for name in ("reference-harness", "missing-candidate")],
        "source_sha256": author.digest(files), "tools_sha256": delivery.tools_hash(),
        "runtime": {"backend": "docker"}, "verification_gaps": [],
        "files": {path.name: delivery.file_hash(path) for path in directory.iterdir()},
        "payload_sha256": manifest["archive"]["sha256"],
    })
    return manifest


def copy_image(delivery, image, target):
    shutil.copyfile(image, target)
    return delivery.exported_image_id(target)


def load_publisher(seeded=None):
    """Return the author, delivery and history modules and publish, taken from the seeded copies when given."""
    import problem as author
    import problem_delivery as delivery

    delivery.package_api()  # makes release_history importable
    import release_history as history

    if seeded is None:
        return author, delivery, history, delivery.publish
    spec = importlib.util.spec_from_file_location("seeded_release_history", seeded / HISTORY)
    history = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(history)
    module = ast.parse((seeded / DELIVERY).read_text())
    module.body = [function(module, name) for name in ("_checked_catalog", "publish")]
    namespace = vars(delivery).copy()
    exec(compile(module, str(seeded / DELIVERY), "exec"), namespace)
    return author, delivery, history, namespace["publish"]


def build_fixtures(scratch, author, delivery):
    """Create a signing key and three deliveries: A and B of one release with different bytes, and another release."""
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

    scratch.mkdir()
    key = scratch / "signing.key"
    private = Ed25519PrivateKey.generate()
    public = private.public_key().public_bytes_raw().hex()
    with os.fdopen(os.open(key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as stream:
        stream.write(private.private_bytes_raw())

    image = scratch / "evaluator.tar.gz"
    config = b'{"os":"linux","architecture":"arm64"}'
    config_name = hashlib.sha256(config).hexdigest() + ".json"
    members = {config_name: config, "manifest.json": json.dumps([{"Config": config_name}]).encode()}
    with image.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0, filename="") as compressed, \
            tarfile.open(fileobj=compressed, mode="w") as bundle:
        for name, contents in members.items():
            entry = tarfile.TarInfo(name)
            entry.size = len(contents)
            bundle.addfile(entry, io.BytesIO(contents))

    sources, packages, manifests = [], [], []
    for version in ("A", "B", "unrelated"):
        source, package = scratch / f"source-{version}", scratch / f"delivery-{version}"
        shutil.copytree(ROOT / "beta/echo.42", source, ignore=shutil.ignore_patterns(*author.IGNORED))
        with (source / "content/problem/description.md").open("a") as stream:
            stream.write(f"\nDisposable publication fixture {version}.\n")
        if version == "unrelated":
            definition = author.json_read(source / "definition.json")
            author.write_json(source / "definition.json", {**definition, "release": version})
        sources.append(source)
        packages.append(package)
        manifests.append(make_delivery(author, delivery, source, package, image))
    return key, public, sources, packages, manifests


def replay(scratch, seeded=None):
    """Return the step that breaks a rule, or None when the release keeps its bytes and the other one stays retired."""
    author, delivery, history, publish = load_publisher(seeded)
    key, public, sources, packages, manifests = build_fixtures(scratch, author, delivery)
    first, second, other = manifests
    identity, unrelated = ((manifest["id"], manifest["release"]) for manifest in (first, other))
    expect(identity == (second["id"], second["release"]) and identity != unrelated,
           "Replay packages A and B must share one release identity, and the third package must have another")
    digest_a, digest_b, digest_other = (manifest["archive"]["sha256"] for manifest in manifests)
    expect(digest_a != digest_b, "Replay packages must have distinct digests")
    store = scratch / "store"
    catalog_path = store / "catalog.json"
    api = delivery.package_api()
    extract, replace, flock, receipts, waited = api.extract, history._replace, fcntl.flock, [], []

    def verified(envelope):
        try:
            return api.verify(envelope, public)
        except ValueError as error:
            raise CheckFailure(f"Verify receipt: {error}") from error

    def live():
        return [verified(envelope) for envelope in author.json_read(catalog_path)["packages"]]

    def refusal(package):
        """Publish one package. Return why the publisher refused it, or None when it is live."""
        try:
            publish(packages[package], sources[package], key, store, author)
        except ValueError as error:
            return str(error)

    def accept(package, step):
        refused = refusal(package)
        expect(refused is None, f"{step}: {refused}")

    def extract_then_publish_a(*args):
        api.extract = extract  # only once: publishing A extracts as well
        extract(*args)
        accept(0, "Publish A")
        receipts.append(author.json_read(catalog_path)["packages"][-1])

    def retire_other_then_replace(path, raw):
        if path == catalog_path:
            # The writer has read the catalog and still holds the lock. A retirement that ran now would be undone.
            with (patch.object(history, "_replace", replace),
                  patch.object(fcntl, "flock", lambda lock, _: flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB))):
                try:
                    history.retire(store, public, *unrelated)
                except BlockingIOError:
                    waited.append(path)
        replace(path, raw)

    def rejected(step, refused, reasons, rows):
        archives = sorted(f"{digest}.tar" for digest in (digest_a, digest_other))
        expect(refused in reasons and live() == rows and sorted(path.name for path in store.glob("*.tar")) == archives,
               f"{step} must fail as a duplicate, leave the catalog as it was, and store no archive for B: {refused}")
        print(f"  {step}: rejected ({refused})")

    def changed(step):
        expect(live()[-1:] == [second] and verified(receipts[0]) == first,
               "The saved receipt and the live catalog must bind A and B to the same release")
        for package, digest in zip(packages[:2], (digest_a, digest_b), strict=True):
            expect((store / f"{digest}.tar").read_bytes() == (package / "package.tar").read_bytes(),
                   "The store did not preserve the exact package bytes")
        print(f"  {step}: {identity[0]}/{identity[1]} -> {digest_b}")
        print("  VIOLATED: the saved receipt and the live catalog point to different bytes for the same release")
        return step

    # publish imports release_history when it runs, so a seeded copy takes its place here.
    with patch.dict(sys.modules, {"release_history": history}):
        accept(2, "Publish the unrelated release")
        # publish copies its package between two lock holds. A is published in that gap.
        with patch.object(api, "extract", extract_then_publish_a):
            refused = refusal(1)
        expect(len(receipts) == 1, f"Publish A did not run between publish B's two lock holds: {refused}")
        print(f"  publish A while B copies its package: {identity[0]}/{identity[1]} -> {digest_a}")
        if refused is None:
            return changed(OVERWRITTEN)
        rejected("publish B, checked again under the lock", refused, {DUPLICATE, REPUBLISHED}, [other, first])
        history.retire(store, public, *identity)
        expect(live() == [other], "Retiring A must remove its live row and no other")
        print("  retire A: live row removed, archive and history row retained")
        refused = refusal(1)
        if refused is None:
            return changed(RETIRED)
        rejected(RETIRED, refused, {REPUBLISHED}, [other])
        # A returns with the bytes it had. The unrelated release is retired while that write holds the lock.
        with patch.object(history, "_replace", retire_other_then_replace):
            accept(0, "Publish A again")
        expect(author.json_read(catalog_path)["packages"][-1] == receipts[0],
               "Publishing A again must restore the row that was signed before")
        print(f"  publish A again: {identity[0]}/{identity[1]} -> {digest_a}, the bytes it had")
        if not waited:
            expect(live() == [other, first], "A retirement that did not wait must be undone by the writer")
            print(f"  {RETURNED}: {unrelated[0]}/{unrelated[1]} is live again")
            print("  VIOLATED: the writer restored a release that was retired while it held the lock")
            return RETURNED
        history.retire(store, public, *unrelated)
        expect(live() == [first], "Retiring the unrelated release must remove its live row and no other")
        print("  retire the unrelated release during that write: waited for the store lock, then removed its row")
    print("  HOLDS: the retired release returned only with its own bytes, and the unrelated release stayed retired")


def tools(work):
    java_home = os.environ.get("JAVA_HOME")
    java = Path(java_home).expanduser() / "bin/java" if java_home else None
    if java is None:
        brew_java = Path("/opt/homebrew/opt/openjdk/bin/java")
        java = brew_java if brew_java.is_file() else shutil.which("java")
    if not java or not Path(java).is_file():
        raise RuntimeError("Set JAVA_HOME or put an existing JDK on PATH")
    jar = Path(os.environ.get("TLA2TOOLS_JAR") or "~/.local/share/tlaplus/tla2tools-1.7.4.jar").expanduser()
    # O_NONBLOCK: opening a FIFO must fail the regular-file check below, not wait for a writer.
    with os.fdopen(os.open(jar, os.O_RDONLY | os.O_NONBLOCK), "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise RuntimeError(f"TLC jar is not a regular file: {jar}")
        contents = stream.read(JAR_READ_LIMIT + 1)
    if len(contents) > JAR_READ_LIMIT:
        raise RuntimeError(f"TLC jar is larger than {JAR_READ_LIMIT} bytes: {jar}")
    digest = hashlib.sha256(contents).hexdigest()
    if digest != TLA2TOOLS_SHA256:
        raise RuntimeError(f"TLC jar SHA-256 mismatch for {jar}: {digest}")
    # Java runs the bytes that were hashed, from a private directory with no sibling jars.
    verified_jar = work / "tla2tools.jar"
    verified_jar.write_bytes(contents)
    # TLC 1.7.4 reports statistics unless this file under user.home opts out. Its
    # util.ExecutionStatisticsCollector.id property cannot: any value, even NO_STATISTICS, turns reporting on.
    settings = work / "home/.tlaplus"
    settings.mkdir(parents=True)
    (settings / "esc.txt").write_text("NO_STATISTICS\n")
    (work / "tmp").mkdir()
    return Path(java).resolve(), verified_jar


def run_tlc(work, toolchain, label, constants, rule):
    cfg = work / f"{label}.cfg"
    settings = [f"    {name} = {str(value).upper()}" for name, value in constants.items()]
    cfg.write_text("\n".join(["SPECIFICATION Spec", "CONSTANTS", *settings, "INVARIANTS",
                              "    TypeOK", f"    {rule}", "CHECK_DEADLOCK FALSE", ""]))
    java, jar = toolchain
    private = jar.parent  # tools() made it, with the home and tmp directories that keep Java out of the user's
    scratch = str(private / "tmp")
    result = subprocess.run(
        # TLC's scratch states go beside the private jar, which is deleted on exit, never into --out.
        [str(java), "-Xmx512m", "-XX:+UseParallelGC", f"-Duser.home={private / 'home'}", f"-Djava.io.tmpdir={scratch}",
         "-jar", str(jar), "-workers", "1",
         "-metadir", str(private / "meta" / label), "-config", cfg.name, SPEC.name],
        cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
        env={**{name: os.environ[name] for name in JAVA_ENV if name in os.environ},
             "TMPDIR": scratch, "TEMP": scratch, "TMP": scratch},
    )
    output = result.stdout
    cfg.with_suffix(".out").write_text(output)
    broken = re.findall(r"^Error: Invariant (\w+) is violated", output, re.MULTILINE)
    if result.returncode == 12 and broken == [rule]:
        return False, output
    if result.returncode == 0 and not broken and "Model checking completed. No error has been found." in output:
        return True, output
    # No log path here: without --out the directory is temporary, and with --out run() already printed it.
    raise RuntimeError(f"TLC exited {result.returncode} for {label}\n{output[-1600:]}")


def check_model(work, toolchain, facts, *, seeded=""):
    """Run TLC on both rules. A passing run of the current code must also reach every witness."""
    label = f"without-{seeded}" if seeded else "current-code"
    outcomes = {}
    for rule in RULE_LABELS:
        held, output = run_tlc(work, toolchain, f"{label}-{rule}", facts, rule)
        outcomes[rule] = held
        counts = re.search(r"([\d,]+) states generated, ([\d,]+) distinct states found", output)
        if counts is None:
            raise RuntimeError(f"No TLC state counts for {label}-{rule}")
        print(f"  {label}: {'PASS' if held else 'FAIL'}: {RULE_LABELS[rule]}"
              f" ({counts[1]} generated, {counts[2]} distinct)")
        if not held:
            print("\n".join(line for line in output.splitlines() if line.startswith("State ")))
    if not seeded and all(outcomes.values()):
        for witness in WITNESSES:
            unreachable, _ = run_tlc(work, toolchain, f"{label}-{witness}", facts, witness)
            if unreachable:
                raise RuntimeError(f"VACUOUS: {label} never reaches the witness for {witness}")
        print(f"  {label}: reached all {len(WITNESSES)} witnesses")
    return outcomes


def run(args, facts, work):
    if args.repro or args.prove:
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(ROOT / "script"))
        print("[repro] Publish, retire, and republish in a temporary store")
        broken = replay(work / "repro")
        if args.repro:
            return int(broken is not None)

    toolchain = tools(work)
    out = work
    if args.out:
        args.out.mkdir()  # before resolve: mkdir refuses an existing path or a dangling symlink
        out = args.out.resolve(strict=True)
        print(f"TLC configurations and logs: {out}")
    shutil.copyfile(SPEC, out / SPEC.name)
    outcomes = check_model(out, toolchain, facts)
    if not args.prove:
        return int(not all(outcomes.values()))
    expect(broken is None and all(outcomes.values()),
           "PROVE FAILED: the current code breaks a rule in the replay or in the model")
    for label, (fact, path, edit, rules, step) in SEEDS.items():
        print(f"[seeded] {label}")
        seeded = seed_break(work / fact, path, edit)
        seeded_facts = read_facts(seeded)
        expect(seeded_facts == {**facts, fact: False}, f"PROVE FAILED: the seed must turn only {fact} FALSE")
        if step is not MODEL_ONLY:
            expect(replay(work / f"{fact}-repro", seeded) == step,
                   f"PROVE FAILED: the seeded replay did not end as expected ({label})")
        expect(check_model(out, toolchain, seeded_facts, seeded=fact) == {rule: rule not in rules for rule in RULE_LABELS},
               f"PROVE FAILED: the model did not end as expected ({label})")
    breaks = sum(bool(rules) for _, _, _, rules, _ in SEEDS.values())
    print(f"PROVE PASSED: the current code holds, all {breaks} deliberate breaks failed,"
          " and the release kept its bytes without the live duplicate check")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--facts", action="store_true", help="show which duplicate checks and locks the publishers use")
    modes.add_argument("--repro", action="store_true", help="replay racing, retiring, and republishing with the prepared writer")
    modes.add_argument("--prove", action="store_true", help="check that each deliberate break makes the checks fail")
    parser.add_argument("--allow-drift", action="store_true", help="continue after reviewing changes to the pinned files")
    parser.add_argument("--out", type=Path, help="retain TLC configurations and logs in a new directory")
    args = parser.parse_args()
    if args.out and (args.facts or args.repro):
        parser.error("--out cannot be combined with --facts or --repro, which do not run TLC")
    try:
        facts = read_facts(ROOT)
        print("Code facts: " + ", ".join(f"{name}={str(value).upper()}" for name, value in facts.items()))
        changed = [f"  {path} is now {digest}" for path, pin in {**COVERED_FILES, **CONTEXT_FILES}.items()
                   if (digest := file_sha256(path)) != pin]
        if changed:
            sys.stdout.flush()  # keep the facts line ahead of DRIFT when both streams share a pipe
            print("DRIFT: these files changed since their SHA-256 was pinned in check.py\n" + "\n".join(changed),
                  file=sys.stderr)
            if not args.allow_drift:
                return 2
        if args.facts:
            return 0
        with tempfile.TemporaryDirectory(prefix="published-releases-never-change-bytes-") as temporary:
            # resolve: TLC runs from another directory, so a relative TMPDIR would break -jar.
            return run(args, facts, Path(temporary).resolve())
    except (OutOfSync, SyntaxError) as error:
        print(f"OUT OF SYNC: {error}", file=sys.stderr)
        return 2
    except CheckFailure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    # ValueError: the real author and delivery code rejected the replay's own fixtures.
    except (ImportError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
