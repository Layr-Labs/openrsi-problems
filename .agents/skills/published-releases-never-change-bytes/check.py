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
import subprocess
import sys
import tarfile
import tempfile
from unittest.mock import patch


SPEC = Path(__file__).resolve().with_name("PublishedReleasesNeverChangeBytes.tla")
ROOT = SPEC.parents[3]
SYNC = "5e18fc5cf1c1ebb5ec8d41e7c6a015ff8ba7c297"
COVERED_FILES = ["script/problem_delivery.py", "tools/problem-publisher/publisher/publish.py"]
WRAPPER = "script/publish-problem.py"
AUTHOR = "script/problem.py"
CONTEXT_FILES = [WRAPPER, AUTHOR, "docs/publishing.md", "tools/problem-publisher/shared/problem_package.py"]
TLA2TOOLS_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"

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
        "overrides": {"RetireTarget": True, "RetireOther": True, "RetirementUsesLock": True, "Tombstones": True},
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
PREPARED_GUARD = """
for item in catalog["packages"]:
    previous = api.verify(item, public)
    if (previous["id"], previous["release"]) == (manifest["id"], manifest["release"]):
        raise ValueError("Release already exists; choose a new release identifier.")
"""
LEGACY_GUARD = """
existing = [verify(item, public) for item in catalog["packages"]]
if any((v["id"], v["release"]) == (definition["id"], definition["release"]) for v in existing):
    raise ValueError("Release already exists; publish a new release identifier.")
"""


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


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True, text=True).stdout


def function(module, name):
    matches = [node for node in module.body if isinstance(node, ast.FunctionDef) and node.name == name]
    require(len(matches) == 1, f"Expected one top-level {name} function")
    return matches[0]


def prepared_lock(node):
    matches = [
        item for item in node.body
        if isinstance(item, ast.With) and ast.unparse(item.items[0]) == "(store / '.publish.lock').open('a') as lock"
    ]
    require(len(matches) == 1, "Expected prepared publication to open .publish.lock")
    return matches[0]


def ast_equal(left, right):
    return ast.dump(left) == ast.dump(right)


def prepared_guard(lock):
    expected = ast.parse(PREPARED_GUARD).body[0]
    matches = [node for node in lock.body if ast_equal(node, expected)]
    return matches[0] if len(matches) == 1 else None


def pinned_function(source_root, path, name):
    try:
        source = (source_root / path).read_text()
    except OSError as error:
        raise OutOfSync(f"Cannot read {path}: {error}") from error
    return function(ast.parse(source), name), function(ast.parse(git("show", f"{SYNC}:{path}")), name)


def read_facts(source_root):
    prepared, pinned = pinned_function(source_root, COVERED_FILES[0], "publish")
    lock, pinned_lock = prepared_lock(prepared), prepared_lock(pinned)
    guard, pinned_guard = prepared_guard(lock), prepared_guard(pinned_lock)
    require(pinned_guard is not None, "Pinned prepared guard shape changed")
    if guard is None:
        pinned_lock.body.remove(pinned_guard)
    require(ast_equal(prepared, pinned), f"{COVERED_FILES[0]}: unrecognized publish path")

    legacy, pinned = pinned_function(source_root, COVERED_FILES[1], "main")
    require(ast_equal(legacy, pinned), f"{COVERED_FILES[1]}: unrecognized release path")
    legacy_body = {ast.dump(node) for node in legacy.body}
    legacy_guard = all(ast.dump(node) in legacy_body for node in ast.parse(LEGACY_GUARD).body)
    require(legacy_guard, "Expected the legacy guard to verify live catalog rows and compare both identity fields")

    wrapper, pinned = pinned_function(source_root, WRAPPER, "main")
    require(ast_equal(wrapper, pinned), f"{WRAPPER}: unrecognized legacy wrapper path")
    wrapper_lock = next((node for node in wrapper.body if isinstance(node, ast.With)
                         and ast.unparse(node.items[0]) == "(args.store / '.publish.lock').open('a') as lock"), None)
    for node in (lock, wrapper_lock):
        require(node is not None and ast.unparse(node.body[0]) == "fcntl.flock(lock, fcntl.LOCK_EX)",
                "Expected the shared exclusive publication lock before catalog access")

    for path, name in ((COVERED_FILES[1], "write"), (AUTHOR, "write_json")):
        writer, pinned = pinned_function(source_root, path, name)
        require(ast_equal(writer, pinned) and ast.unparse(writer.body[-1]) == "temporary.replace(path)",
                f"{path}: unrecognized catalog replacement")

    legacy_direct_lock = any(isinstance(node, ast.Attribute) and node.attr == "flock" for node in ast.walk(legacy))
    require(not legacy_direct_lock, "Expected the direct legacy writer to rely on the CLI wrapper for locking")
    return {
        "PreparedLiveGuard": guard is not None,
        "LegacyLiveGuard": legacy_guard,
        "PreparedStoreLock": True,
        "LegacyDirectStoreLock": legacy_direct_lock,
        "LegacyWrapperStoreLock": True,
    }


def seed_break(scratch):
    for name in [*COVERED_FILES, WRAPPER, AUTHOR]:
        copy = scratch / name
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, copy)
    copy = scratch / COVERED_FILES[0]
    source = copy.read_text()
    guard = prepared_guard(prepared_lock(function(ast.parse(source), "publish")))
    require(guard is not None, "The seed requires the prepared live duplicate guard")
    lines = source.splitlines(keepends=True)
    del lines[guard.lineno - 1:guard.end_lineno]
    copy.write_text("".join(lines))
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


def replay(scratch, seeded=None):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

    import problem as author
    import problem_delivery as delivery

    publish = delivery.publish
    if seeded is not None:
        module = ast.parse(seeded.read_text())
        module.body = [function(module, "publish")]
        namespace = vars(delivery).copy()
        exec(compile(module, str(seeded), "exec"), namespace)
        publish = namespace["publish"]

    scratch.mkdir()
    key = scratch / "signing.key"
    with os.fdopen(os.open(key, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as stream:
        stream.write(Ed25519PrivateKey.generate().private_bytes_raw())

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

    first, second = manifests
    identity = first["id"], first["release"]
    expect(identity == (second["id"], second["release"]), "Replay packages must share the same release identity")
    digest_a, digest_b = (manifest["archive"]["sha256"] for manifest in manifests)
    expect(digest_a != digest_b, "Replay packages must have distinct digests")
    store = scratch / "store"
    catalog_path = store / "catalog.json"

    def must_succeed(operation, call, *args):
        try:
            return call(*args)
        except ValueError as error:
            raise CheckFailure(f"{operation}: {error}") from error

    first_result = must_succeed("Publish A", publish, packages[0], sources[0], key, store, author)
    public = first_result["publisher_public_key"]
    api = delivery.package_api()

    def catalog_rows(expected):
        catalog = author.json_read(catalog_path)
        actual = [must_succeed("Verify live receipt", api.verify, envelope, public) for envelope in catalog["packages"]]
        expect(actual == expected, "The signed live catalog differs from the expected release mapping")
        return catalog

    catalog = catalog_rows([first])
    receipt = catalog["packages"][0]
    print(f"  publish A: {identity[0]}/{identity[1]} -> {digest_a}")
    if seeded is not None:
        must_succeed("Publish B with the guard removed", publish, packages[1], sources[1], key, store, author)
        catalog_rows([first, second])
        print(f"  seeded publish B while live: same identity now has two signed rows ({digest_b})")
        return

    try:
        publish(packages[1], sources[1], key, store, author)
    except ValueError as error:
        expect(str(error) == "Release already exists; choose a new release identifier.",
               f"Live republish failed outside the duplicate guard: {error}")
        print(f"  publish B while live: rejected ({error})")
    else:
        raise CheckFailure("Live republish unexpectedly succeeded")
    catalog_rows([first])
    catalog["packages"].clear()
    author.write_json(catalog_path, catalog)
    catalog_rows([])
    print("  retire A: live row removed, archive and signed receipt retained")
    must_succeed("Publish B after retirement", publish, packages[1], sources[1], key, store, author)
    catalog_rows([second])
    retained = must_succeed("Verify retained receipt", api.verify, receipt, public)
    expect(retained == first, "The retained receipt binds a different package")
    for package, digest in zip(packages, (digest_a, digest_b), strict=True):
        expect((store / f"{digest}.tar").read_bytes() == (package / "package.tar").read_bytes(),
               "The store did not preserve the exact package bytes")
    print(f"  publish B after retirement: {identity[0]}/{identity[1]} -> {digest_b}")
    print("  Reproduced: the saved receipt and live catalog point to different bytes for the same release")


def tools():
    java_home = os.environ.get("JAVA_HOME")
    java = Path(java_home).expanduser() / "bin/java" if java_home else None
    if java is None:
        brew_java = Path("/opt/homebrew/opt/openjdk/bin/java")
        java = brew_java if brew_java.is_file() else shutil.which("java")
    if not java or not Path(java).is_file():
        raise RuntimeError("Set JAVA_HOME or put an existing JDK on PATH")
    jar = Path(os.environ.get("TLA2TOOLS_JAR") or "~/.local/share/tlaplus/tla2tools-1.7.4.jar").expanduser().resolve()
    with jar.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != TLA2TOOLS_SHA256:
        raise RuntimeError(f"TLC jar SHA-256 mismatch for {jar}: {digest}")
    return Path(java).resolve(), jar


def run_tlc(work, toolchain, label, constants, rule):
    cfg = work / f"{label}.cfg"
    settings = [f"    {name} = {str(value).upper()}" for name, value in constants.items()]
    cfg.write_text("\n".join(["SPECIFICATION Spec", "CONSTANTS", *settings, "INVARIANTS",
                              "    TypeOK", f"    {rule}", "CHECK_DEADLOCK FALSE", ""]))
    java, jar = toolchain
    result = subprocess.run(
        [str(java), "-Xmx512m", "-XX:+UseParallelGC", "-cp", str(jar), "tlc2.TLC", "-workers", "1",
         "-metadir", str(work / "meta" / label), "-config", cfg.name, SPEC.name],
        cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
    )
    output = result.stdout
    log = cfg.with_suffix(".out")
    log.write_text(output)
    broken = re.findall(r"^Error: Invariant (\w+) is violated", output, re.MULTILINE)
    if result.returncode == 12 and broken == [rule]:
        return False, output
    if result.returncode == 0 and not broken and "Model checking completed. No error has been found." in output:
        return True, output
    raise RuntimeError(f"TLC exited {result.returncode} for {label} ({log})\n{output[-1600:]}")


def run_case(work, toolchain, name, facts, *, seeded=False):
    settings = dict(LegacyViaCLI=True, RetireTarget=False, RetireOther=False, RetirementUsesLock=False, Tombstones=False)
    config = CONFIGS[name]
    constants = {**facts, **settings, **config.get("overrides", {})}
    label = f"seeded-{name}" if seeded else name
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
    guards = config.get("witnesses", [])
    if guards and not seeded and all(outcomes.values()):
        for guard in guards:
            unreachable, _ = run_tlc(work, toolchain, f"{label}-{guard}", constants, guard)
            if unreachable:
                raise RuntimeError(f"VACUOUS: {label} never reaches the witness for {guard}")
        print(f"  {label}: reached all {len(guards)} witnesses")
    return outcomes


def run(args, facts, work):
    if args.repro or args.prove:
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(ROOT / "script"))
        print("[repro] Publish, retire, and republish in a temporary store")
        replay(work / "repro")
        if args.repro:
            return 0

    toolchain = tools()
    out = work
    if args.out:
        out = args.out.resolve()
        out.mkdir()
        print(f"TLC configurations and logs: {out}")
    shutil.copyfile(SPEC, out / SPEC.name)
    outcomes = {
        name: run_case(out, toolchain, name, facts)
        for name in ([args.only] if args.only else CONFIGS)
    }
    if args.prove:
        expected = {name: config["expected"] for name, config in CONFIGS.items()}
        expect(outcomes == expected, "PROVE FAILED: baseline TLC results differ from the pinned findings")
        seeded = seed_break(work / "seeded")
        seeded_facts = read_facts(work / "seeded")
        expect(seeded_facts == {**facts, "PreparedLiveGuard": False},
               "PROVE FAILED: the seed must remove only PreparedLiveGuard")
        replay(work / "seeded-repro", seeded)
        name = "no-retirement"
        expect(run_case(out, toolchain, name, seeded_facts, seeded=True) == CONFIGS[name]["seeded_expected"],
               f"PROVE FAILED: {name} did not catch the removed guard")
        print("PROVE PASSED: the baseline matched and removing the duplicate check made the model fail")
        return 0
    return int(any(not all(result.values()) for result in outcomes.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--facts", action="store_true", help="show which duplicate checks and locks the publishers use")
    modes.add_argument("--repro", action="store_true", help="replay retirement and republication through the prepared writer")
    modes.add_argument("--prove", action="store_true", help="check that removing the duplicate check makes the test fail")
    modes.add_argument("--only", choices=CONFIGS, help="run one model configuration")
    parser.add_argument("--allow-drift", action="store_true", help="continue after reviewing changes to covered code")
    parser.add_argument("--out", type=Path, help="retain TLC configurations and logs in a new directory")
    args = parser.parse_args()
    try:
        facts = read_facts(ROOT)
        print("Code facts: " + ", ".join(f"{name}={str(value).upper()}" for name, value in facts.items()))
        changed = git("diff", "--name-only", SYNC, "--", *COVERED_FILES, *CONTEXT_FILES).strip()
        if changed:
            print(f"DRIFT: files differ from {SYNC}\n{changed}")
            if not args.allow_drift:
                return 2
        if args.facts:
            return 0
        with tempfile.TemporaryDirectory(prefix="published-releases-never-change-bytes-") as temporary:
            return run(args, facts, Path(temporary))
    except (OutOfSync, SyntaxError) as error:
        print(f"OUT OF SYNC: {error}", file=sys.stderr)
        return 2
    except CheckFailure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    except (ImportError, OSError, RuntimeError, subprocess.SubprocessError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
