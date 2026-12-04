#!/usr/bin/env python3
"""Check that published problem releases never change bytes."""

import argparse
import ast
import gzip
import hashlib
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
WRAPPER = "script/publish-problem.py"
AUTHOR = "script/problem.py"
# SHA-256 of each file as last reviewed. `shasum -a 256 FILE` prints the same value.
COVERED_FILES = {  # the code the facts are read from
    DELIVERY: "aa663b1d708bb3e3d5043accfb1c9da979b415587929777b3042690ff99af47c",
    LEGACY: "61e94d0a079dd76dc52e4694eca2a199dee7b892a7e7e4bee2a8e794f7b65a97",
    WRAPPER: "822efd1faa699dba63480d217db424d474e0694fdb09071b65ac12912c0beb39",
    AUTHOR: "37af58f3ae8fcf9dcbfc80ec351e6298c04e8f8d127938da047662fe69b90c23",
}
CONTEXT_FILES = {  # the retirement policy and the receipt verifier the model relies on
    "docs/publishing.md": "684c370f8f06149d6c8512180b4646474279a9115656606c450c8490fd879dd3",
    "tools/problem-publisher/shared/problem_package.py": "1ba049730663d2865a6e5d6992a00d9e4462b37c7ec00009a3e3608c33b832d2",
}
TLA2TOOLS_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
JAR_READ_LIMIT = 16 * 1024**2  # the pinned jar is 2.2 MB

RULE = "PublishedReleaseKeepsItsBytes"
RETIREMENT_RULE = "UnrelatedRetirementPersists"
RULE_LABELS = {
    RULE: "The published release keeps its bytes",
    RETIREMENT_RULE: "The unrelated release stays retired",
}
LIVE_REACH = ["ReachNoPreparedLiveConflict", "ReachNoLegacyLiveConflict"]
CONFIGS = {
    "retire-republish": {"overrides": {"RetireTarget": True}, "expected": {RULE: False}},
    "no-retirement": {
        "expected": {RULE: True},
        "witnesses": LIVE_REACH,
        "seeded_expected": {RULE: False},
    },
    "fix": {
        "overrides": {"RetireTarget": True, "RetireOther": True, "RetirementUsesLock": True, "RetainDigestHistory": True},
        "expected": {RULE: True, RETIREMENT_RULE: True},
        "witnesses": [
            *LIVE_REACH,
            "ReachNoRetiredTarget",
            "ReachNoPreparedHistoryConflict",
            "ReachNoLegacyHistoryConflict",
            "ReachNoSameDigestRepublish",
            "ReachNoRetiredOther",
        ],
    },
    "unlocked-writers": {"overrides": {"LegacyViaCLI": False}, "expected": {RULE: False}},
    "unlocked-retirement": {"overrides": {"RetireOther": True}, "expected": {RULE: True, RETIREMENT_RULE: False}},
}
DUPLICATE = "Release already exists; choose a new release identifier."
CHECKED_CATALOG = f"""
def _checked_catalog(store, manifest, public, author, api):
    path = store / "catalog.json"
    catalog = author.json_read(path, 4 * 1024**2) if path.exists() else {{"version": 1, "packages": []}}
    if catalog.get("version") != 1 or not isinstance(catalog.get("packages"), list) or len(catalog["packages"]) >= 100:
        raise ValueError("Invalid or full v1 catalog.")
    for item in catalog["packages"]:
        previous = api.verify(item, public)
        if (previous["id"], previous["release"]) == (manifest["id"], manifest["release"]):
            raise ValueError("{DUPLICATE}")
    return catalog
"""
LOCK = "fcntl.flock(lock, fcntl.LOCK_EX)"
RECHECK = "catalog = _checked_catalog(store, manifest, public, author, api)"
LEGACY_GUARD = """
existing = [verify(item, public) for item in catalog["packages"]]
if any((v["id"], v["release"]) == (definition["id"], definition["release"]) for v in existing):
    raise ValueError("Release already exists; publish a new release identifier.")
"""
OVERWRITTEN, RETIRED = "publish B while A is live", "publish B after retirement"  # replay steps that change bytes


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


def lock_blocks(node, opened):
    blocks = [item for item in ast.walk(node)
              if isinstance(item, ast.With) and ast.unparse(item.items[0]) == f"{opened}.open('a') as lock"]
    return sorted(blocks, key=lambda item: (item.lineno, item.col_offset))  # ast.walk is not in source order


def read_facts(source_root):
    """A fact is TRUE only for the exact safe code. Any other shape is FALSE or OUT OF SYNC."""
    delivery = parse(source_root, DELIVERY)
    checked, expected = function(delivery, "_checked_catalog"), ast.parse(CHECKED_CATALOG).body[0]
    prepared_guard = ast.dump(checked) == ast.dump(expected)
    if not prepared_guard:
        del expected.body[-2]
        require(ast.dump(checked) == ast.dump(expected), f"{DELIVERY}: unrecognized catalog check")

    # publish locks twice. The first hold only fails fast. The lock protects the release only when
    # the hold that replaces the catalog also reads and checks it again.
    prepared = function(delivery, "publish")
    replacing = [block for block in lock_blocks(prepared, "lock_path")
                 if "author.write_json(store / 'catalog.json', catalog)" in code(block)]
    require(len(replacing) == 1 and ast.unparse(prepared).count("write_json") == 1
            and "lock_path = store / '.publish.lock'" in code(prepared),
            f"{DELIVERY}: expected one catalog replacement, inside a .publish.lock block")
    prepared_lock = code(replacing[0])[:2] == [LOCK, RECHECK]

    legacy_module = parse(source_root, LEGACY)
    legacy = function(legacy_module, "main")
    legacy_guard = all(ast.unparse(node) in code(legacy) for node in ast.parse(LEGACY_GUARD).body)
    require(legacy_guard and ast.unparse(legacy).count("write(catalog_path, catalog)") == 1,
            f"{LEGACY}: expected one catalog replacement after a check of both identity fields on verified live rows")
    legacy_direct_lock = "flock" in ast.unparse(legacy)
    require(not legacy_direct_lock, "Expected the direct legacy writer to rely on the CLI wrapper for locking")

    held = lock_blocks(function(parse(source_root, WRAPPER), "main"), "(args.store / '.publish.lock')")
    require(len(held) == 1 and code(held[0])[0] == LOCK
            and any(ast.unparse(node).startswith("subprocess.run([*publisher, 'release',") for node in ast.walk(held[0])),
            f"{WRAPPER}: expected the legacy release to run while the wrapper holds .publish.lock")

    for module, path, name in ((legacy_module, LEGACY, "write"), (parse(source_root, AUTHOR), AUTHOR, "write_json")):
        require(code(function(module, name))[-1] == "temporary.replace(path)", f"{path}: unrecognized catalog replacement")
    return {
        "PreparedLiveGuard": prepared_guard,
        "LegacyLiveGuard": legacy_guard,
        "PreparedStoreLock": prepared_lock,
        "LegacyDirectStoreLock": legacy_direct_lock,
        "LegacyWrapperStoreLock": True,
    }


def drop_duplicate_check(delivery):
    del function(delivery, "_checked_catalog").body[-2]


def reuse_first_catalog(delivery):
    blocks = lock_blocks(function(delivery, "publish"), "lock_path")
    require(len(blocks) == 2 and len(blocks[0].body) == 2 and code(blocks[1])[1:2] == [RECHECK],
            "The seed expects a first check, then a lock hold that checks the catalog again before replacing it")
    blocks[0].body[1] = blocks[1].body.pop(1)


SEEDS = {  # deliberate break -> (the one fact it must turn FALSE, the edit)
    "drop the duplicate check": ("PreparedLiveGuard", drop_duplicate_check),
    "reuse the catalog read before the copy": ("PreparedStoreLock", reuse_first_catalog),
}


def seed_break(scratch, edit):
    for name in COVERED_FILES:
        copy = scratch / name
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, copy)
    copy = scratch / DELIVERY
    delivery = ast.parse(copy.read_text())
    edit(delivery)
    copy.write_text(ast.unparse(delivery))
    return copy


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
    """Return the author and delivery modules and publish, taken from the seeded copy when one is given."""
    import problem as author
    import problem_delivery as delivery

    if seeded is None:
        return author, delivery, delivery.publish
    module = ast.parse(seeded.read_text())
    module.body = [function(module, name) for name in ("_checked_catalog", "publish")]
    namespace = vars(delivery).copy()
    exec(compile(module, str(seeded), "exec"), namespace)
    return author, delivery, namespace["publish"]


def build_fixtures(scratch, author, delivery):
    """Create a signing key and two deliveries, A and B, of one release with different bytes."""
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
    for version in ("A", "B"):
        source, package = scratch / f"source-{version}", scratch / f"delivery-{version}"
        shutil.copytree(ROOT / "beta/echo.42", source, ignore=shutil.ignore_patterns(*author.IGNORED))
        with (source / "content/problem/description.md").open("a") as stream:
            stream.write(f"\nDisposable publication fixture {version}.\n")
        sources.append(source)
        packages.append(package)
        manifests.append(make_delivery(author, delivery, source, package, image))
    return key, public, sources, packages, manifests


def replay(scratch, seeded=None):
    """Return the step that makes one release point to two packages, or None when the release keeps its bytes."""
    author, delivery, publish = load_publisher(seeded)
    key, public, sources, packages, manifests = build_fixtures(scratch, author, delivery)
    first, second = manifests
    identity = first["id"], first["release"]
    expect(identity == (second["id"], second["release"]), "Replay packages must share the same release identity")
    digest_a, digest_b = (manifest["archive"]["sha256"] for manifest in manifests)
    expect(digest_a != digest_b, "Replay packages must have distinct digests")
    store = scratch / "store"
    catalog_path = store / "catalog.json"
    api = delivery.package_api()
    extract, receipts = api.extract, []

    def verified(envelope):
        try:
            return api.verify(envelope, public)
        except ValueError as error:
            raise CheckFailure(f"Verify receipt: {error}") from error

    def live():
        return [verified(envelope) for envelope in author.json_read(catalog_path)["packages"]]

    def publish_b():
        try:
            publish(packages[1], sources[1], key, store, author)
        except ValueError as error:
            return str(error)

    def extract_then_publish_a(*args):
        api.extract = extract  # only once: publishing A extracts as well
        extract(*args)
        try:
            publish(packages[0], sources[0], key, store, author)
        except ValueError as error:
            raise CheckFailure(f"Publish A: {error}") from error
        receipts.extend(author.json_read(catalog_path)["packages"])

    def rejected(step, refused, rows):
        expect(refused == DUPLICATE and live() == rows
               and [path.name for path in store.glob("*.tar")] == [f"{digest_a}.tar"],
               f"{step} must fail the duplicate check, leave the catalog as it was, and store only A's archive: {refused}")
        print(f"  {step}: rejected ({refused})")

    def changed(step):
        expect(live()[-1:] == [second] and verified(receipts[0]) == first,
               "The saved receipt and the live catalog must bind A and B to the same release")
        for package, digest in zip(packages, (digest_a, digest_b), strict=True):
            expect((store / f"{digest}.tar").read_bytes() == (package / "package.tar").read_bytes(),
                   "The store did not preserve the exact package bytes")
        print(f"  {step}: {identity[0]}/{identity[1]} -> {digest_b}")
        print("  VIOLATED: the saved receipt and the live catalog point to different bytes for the same release")
        return step

    # publish copies its package between two lock holds. A is published in that gap.
    with patch.object(api, "extract", extract_then_publish_a):
        refused = publish_b()
    expect(len(receipts) == 1, f"Publish A did not run between publish B's two lock holds: {refused}")
    print(f"  publish A while B copies its package: {identity[0]}/{identity[1]} -> {digest_a}")
    if refused is None:
        return changed(OVERWRITTEN)
    rejected("publish B, checked again under the lock", refused, [first])
    catalog = author.json_read(catalog_path)
    catalog["packages"].clear()
    author.write_json(catalog_path, catalog)
    print("  retire A: live row removed, archive and signed receipt retained")
    refused = publish_b()
    if refused is None:
        return changed(RETIRED)
    rejected(RETIRED, refused, [])
    print("  HOLDS: the retired release cannot come back with different bytes")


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
    return Path(java).resolve(), verified_jar


def run_tlc(work, toolchain, label, constants, rule):
    cfg = work / f"{label}.cfg"
    settings = [f"    {name} = {str(value).upper()}" for name, value in constants.items()]
    cfg.write_text("\n".join(["SPECIFICATION Spec", "CONSTANTS", *settings, "INVARIANTS",
                              "    TypeOK", f"    {rule}", "CHECK_DEADLOCK FALSE", ""]))
    java, jar = toolchain
    result = subprocess.run(
        # TLC's scratch states go beside the private jar, which is deleted on exit, never into --out.
        [str(java), "-Xmx512m", "-XX:+UseParallelGC", "-jar", str(jar), "-workers", "1",
         "-metadir", str(jar.parent / "meta" / label), "-config", cfg.name, SPEC.name],
        cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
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


def run_case(work, toolchain, name, facts, *, seeded=""):
    settings = dict(LegacyViaCLI=True, RetireTarget=False, RetireOther=False, RetirementUsesLock=False, RetainDigestHistory=False)
    config = CONFIGS[name]
    constants = {**facts, **settings, **config.get("overrides", {})}
    label = f"{name}-without-{seeded}" if seeded else name
    outcomes = {}
    for rule in config["expected"]:
        run_label = label if rule == RULE else f"{label}-{rule}"
        held, output = run_tlc(work, toolchain, run_label, constants, rule)
        outcomes[rule] = held
        counts = re.search(r"([\d,]+) states generated, ([\d,]+) distinct states found", output)
        if counts is None:
            raise RuntimeError(f"No TLC state counts for {run_label}")
        print(f"  {label}: {'PASS' if held else 'FAIL'}: {RULE_LABELS[rule]}"
              f" ({counts[1]} generated, {counts[2]} distinct)")
        if not held:
            print("\n".join(line for line in output.splitlines() if line.startswith("State ")))
    witnesses = config.get("witnesses", [])
    if witnesses and not seeded and all(outcomes.values()):
        for witness in witnesses:
            unreachable, _ = run_tlc(work, toolchain, f"{label}-{witness}", constants, witness)
            if unreachable:
                raise RuntimeError(f"VACUOUS: {label} never reaches the witness for {witness}")
        print(f"  {label}: reached all {len(witnesses)} witnesses")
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
    outcomes = {
        name: run_case(out, toolchain, name, facts)
        for name in ([args.only] if args.only else CONFIGS)
    }
    if args.prove:
        expected = {name: config["expected"] for name, config in CONFIGS.items()}
        expect(broken == RETIRED and outcomes == expected,
               "PROVE FAILED: the replay or the baseline TLC results differ from the pinned findings")
        name = "no-retirement"
        for label, (fact, edit) in SEEDS.items():
            print(f"[seeded] {label}")
            seeded = seed_break(work / fact, edit)
            seeded_facts = read_facts(work / fact)
            expect(seeded_facts == {**facts, fact: False}, f"PROVE FAILED: the seed must turn only {fact} FALSE")
            expect(replay(work / f"{fact}-repro", seeded) == OVERWRITTEN,
                   f"PROVE FAILED: the seeded publisher still kept the release bytes ({label})")
            expect(run_case(out, toolchain, name, seeded_facts, seeded=fact) == CONFIGS[name]["seeded_expected"],
                   f"PROVE FAILED: {name} did not catch the seed ({label})")
        print(f"PROVE PASSED: the baseline matched and all {len(SEEDS)} deliberate breaks failed the replay and the model")
        return 0
    return int(any(not all(result.values()) for result in outcomes.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--facts", action="store_true", help="show which duplicate checks and locks the publishers use")
    modes.add_argument("--repro", action="store_true", help="replay racing, retiring, and republishing with the prepared writer")
    modes.add_argument("--prove", action="store_true", help="check that each deliberate break makes the checks fail")
    modes.add_argument("--only", choices=CONFIGS, help="run one model configuration")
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
