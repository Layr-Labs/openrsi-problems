#!/usr/bin/env python3
"""Incremental .olean cache and precheck loop for commit.golf."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
from graphlib import CycleError, TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

import contract
from envelope import Reason, VERIFIER_REJECTIONS, write_prefix
import score as score_mod

CACHE_SCHEMA = 2
CANDIDATE_BUILD_FAILED = "candidate_build_failed"


class CheckFailed(Exception):
    def __init__(self, reason: str = CANDIDATE_BUILD_FAILED, *,
                 error: str | None = None, errors: list[str] | None = None):
        super().__init__(error or reason)
        self.reason = reason
        self.error = error
        self.errors = errors


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@contextmanager
def timed(timings: dict[str, float], key: str):
    t0 = time.monotonic()
    try:
        yield
    finally:
        timings[key] = round(time.monotonic() - t0, 3)


@contextmanager
def cache_lock(cache_dir: Path):
    cache_dir.mkdir(parents=True, exist_ok=True)
    with (cache_dir / ".lock").open("a+", encoding="utf-8") as handle:
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


class CacheIndex:
    def __init__(self, path: Path):
        self.path = path
        self.modules: dict[str, str] = {}
        self.axioms: list[str] = []
        try:
            data = json.loads(path.read_text())
        except (OSError, ValueError):
            return
        if (isinstance(data, dict) and data.get("schema") == CACHE_SCHEMA
                and isinstance(data.get("modules"), dict)):
            self.modules = data["modules"]
            self.axioms = data.get("axioms", [])

    def save(self):
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"schema": CACHE_SCHEMA, "modules": self.modules, "axioms": self.axioms}))
        tmp.replace(self.path)

    def forget(self, names=()):
        for name in (*names, "Solution", "Quick"):
            self.modules.pop(name, None)
        self.axioms = []
        self.save()

    def record(self, keys: dict[str, str], *, axioms=()):
        self.modules.update(keys)
        self.axioms = list(axioms)
        self.save()


@dataclass
class BuildContext:
    store: CacheIndex
    src_dir: Path
    lib_dir: Path
    env: dict
    tmpl_fp: str
    lean_threads: int
    timeout: float
    timings: dict[str, float]
    started: float


@dataclass
class StagedSolution:
    olean: Path
    key: str
    claim_key: str
    claim: dict[str, int]
    score: int


def template_fingerprint() -> str:
    hasher = hashlib.sha256()
    for path in (contract.TEMPLATE / "lean-toolchain", contract.TEMPLATE / "lean-path.json"):
        hasher.update(path.name.encode("utf-8") + b"\0" + path.read_bytes() + b"\0")
    for rel, path in contract.prepared_contract_files():
        if path.is_file():
            hasher.update(rel.as_posix().encode("utf-8") + b"\0" + path.read_bytes() + b"\0")
    return hasher.hexdigest()


def module_relpath(module: str, suffix: str) -> Path:
    return Path(*module.split(".")).with_suffix(suffix)


def module_key(tmpl_fp: str, artifact_key: str, mod_keys: dict[str, str], deps: list[str], raw: bytes) -> str:
    parts = [f"{imp}={mod_keys[imp]}" if imp in mod_keys else f"CommitGolf.Artifact={artifact_key}"
             for imp in deps if imp in mod_keys or imp == "CommitGolf.Artifact"]
    return sha256_bytes("\n".join([tmpl_fp, *parts, ""]).encode() + raw)


def build_candidate_dag(candidate: Path) -> tuple[dict[str, Path], dict[str, list[str]], list[str]]:
    from check_submission import imports

    files: dict[str, Path] = {}
    cand_root = candidate / "CommitGolfCandidate"
    if cand_root.is_dir():
        for path in sorted(cand_root.rglob("*.lean")):
            files[".".join(path.relative_to(candidate).with_suffix("").parts)] = path

    deps = {mod: sorted(set(imports(path.read_text(encoding="utf-8")))) for mod, path in files.items()}
    sorter = TopologicalSorter({mod: [dep for dep in deps[mod] if dep in files] for mod in sorted(files)})
    try:
        return files, deps, list(sorter.static_order())
    except CycleError as exc:
        raise CheckFailed(error="cyclic imports in CommitGolfCandidate") from exc


def run_tool(ctx, args, *, threads=None, stdout=subprocess.PIPE, rejections=None):
    env = {**ctx.env, "LEAN_NUM_THREADS": str(ctx.lean_threads if threads is None else threads)}
    try:
        proc = subprocess.run(args, cwd=ctx.src_dir, env=env, timeout=ctx.timeout,
                              stdout=stdout, stderr=subprocess.PIPE, text=True, errors="replace")
    except subprocess.TimeoutExpired as exc:
        raise CheckFailed(error=str(exc)) from exc
    if proc.returncode:
        rejection = rejections.get(proc.returncode) if rejections else None
        detail = (proc.stderr or proc.stdout or "").strip()[-2000:]
        raise CheckFailed(rejection.value if rejection else CANDIDATE_BUILD_FAILED,
                          error=f"{args[0]} failed (exit {proc.returncode}): {detail}")
    return proc.stdout


def compile_lean_module(ctx: BuildContext, mod: str, *, threads=None, quick=None):
    source = ctx.src_dir / module_relpath(mod, ".lean")
    output = ctx.lib_dir / module_relpath(mod, ".olean")
    tmp = output.with_suffix(".olean.tmp")
    tmp.unlink(missing_ok=True)
    if quick:
        fastcheck, claim = quick
        args = [fastcheck, str(source), str(tmp), str(claim["proofBytes"]),
                str(claim["commitCycles"]), str(claim["openingCycles"])]
    else:
        args = contract.lean_command(ctx.src_dir, source, tmp)
    try:
        result = run_tool(ctx, args, threads=threads, rejections=VERIFIER_REJECTIONS if quick else None)
        tmp.replace(output)
        return result
    finally:
        tmp.unlink(missing_ok=True)


def ensure_artifact(ctx: BuildContext, artifact) -> str:
    from artifact import write_artifact_module

    key = sha256_bytes(f"{ctx.tmpl_fp}:{artifact.digest}".encode())
    with timed(ctx.timings, "artifact_s"):
        if ctx.store.modules.get("CommitGolf.Artifact") != key or not (ctx.lib_dir / "CommitGolf/Artifact.olean").is_file():
            ctx.store.forget({"CommitGolf.Artifact"})
            (ctx.src_dir / "CommitGolf/Artifact.lean").unlink(missing_ok=True)
            write_artifact_module(artifact, ctx.src_dir)
            compile_lean_module(ctx, "CommitGolf.Artifact", threads=1)
            ctx.store.record({"CommitGolf.Artifact": key})
            ctx.timings["artifact_rebuilt"] = 1.0
        else:
            ctx.timings["artifact_rebuilt"] = 0.0
    return key


def compile_dirty(ctx: BuildContext, dirty: set[str], all_deps: dict[str, list[str]],
                  mod_keys: dict[str, str], jobs: int | None) -> None:
    ctx.store.forget(dirty)
    max_workers = jobs or max(1, min(os.cpu_count() or 2, 8))
    sorter = TopologicalSorter({mod: [d for d in all_deps[mod] if d in dirty] for mod in sorted(dirty)})
    sorter.prepare()
    ready = list(sorter.get_ready())
    in_flight = {}
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        while ready or in_flight:
            while ready and len(in_flight) < max_workers:
                mod = ready.pop()
                in_flight[pool.submit(compile_lean_module, ctx, mod)] = mod
            done_set, _ = wait(in_flight, return_when=FIRST_COMPLETED)
            for done in done_set:
                try:
                    done.result()
                except OSError as exc:
                    raise CheckFailed(error=str(exc)) from exc
                sorter.done(in_flight.pop(done))
            ready.extend(sorter.get_ready())
    ctx.store.record({mod: mod_keys[mod] for mod in dirty})


def sync_and_build_candidates(ctx: BuildContext, candidate: Path, artifact_key: str,
                              jobs: int | None) -> dict[str, str]:
    with timed(ctx.timings, "dag_scan_s"):
        files, all_deps, order = build_candidate_dag(candidate)
        for base, suffix in ((ctx.src_dir, ".lean"), (ctx.lib_dir, ".olean")):
            cand_dir = base / "CommitGolfCandidate"
            expected = {base / module_relpath(mod, suffix) for mod in files}
            if cand_dir.is_dir():
                for existing in list(cand_dir.rglob(f"*{suffix}")):
                    if existing not in expected:
                        existing.unlink(missing_ok=True)

        stale = {name for name in ctx.store.modules if name.startswith("CommitGolfCandidate.") and name not in files}
        if stale:
            ctx.store.forget(stale)
        mod_keys: dict[str, str] = {}
        dirty: set[str] = set()
        for mod in order:
            raw = files[mod].read_bytes()
            dst = ctx.src_dir / module_relpath(mod, ".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            if not dst.is_file() or dst.read_bytes() != raw:
                dst.write_bytes(raw)
            key = module_key(ctx.tmpl_fp, artifact_key, mod_keys, all_deps[mod], raw)
            mod_keys[mod] = key
            if ctx.store.modules.get(mod) != key or not (ctx.lib_dir / module_relpath(mod, ".olean")).is_file():
                dirty.add(mod)

    ctx.timings["modules_total"] = float(len(order))
    ctx.timings["modules_dirty"] = float(len(dirty))

    with timed(ctx.timings, "candidate_compile_s"):
        if dirty:
            compile_dirty(ctx, dirty, all_deps, mod_keys, jobs)
    return mod_keys


def preflight_quick_mode(candidate: Path) -> str:
    from check_submission import strip_comments

    fastcheck_bin = shutil.which("commit-golf-fastcheck")
    if fastcheck_bin is None:
        raise FileNotFoundError("missing prepared executable: commit-golf-fastcheck")
    cand_root = candidate / "CommitGolfCandidate"
    cand_files = sorted(cand_root.rglob("*.lean")) if cand_root.is_dir() else []
    for check_path in [candidate / "Solution.lean", *cand_files]:
        if "skipKernelTC" in strip_comments(check_path.read_text(encoding="utf-8", errors="ignore")):
            raise CheckFailed(
                Reason.KERNEL_REJECTED.value,
                error=f"debug.skipKernelTC detected in {check_path.name}; use --mode full for fresh kernel replay",
            )
    return fastcheck_bin


def run_quick_check(ctx: BuildContext, fastcheck_bin: str, sol: StagedSolution) -> tuple[int, dict]:
    with timed(ctx.timings, "solution_check_s"):
        if ctx.store.modules.get("Quick") == sol.claim_key and sol.olean.is_file():
            ctx.timings["solution_cache_hit"] = 1.0
            note = "Fast incremental check (cache hit). Run --mode full for fresh Lean kernel replay."
        else:
            ctx.store.forget()
            ctx.timings["solution_cache_hit"] = 0.0
            result = compile_lean_module(ctx, "Solution", quick=(fastcheck_bin, sol.claim))
            line = next((row for row in result.splitlines() if row.startswith("fastcheck-ok")), "")
            axioms = [ax for ax in line.removeprefix("fastcheck-ok").strip().split(",") if ax]
            ctx.store.record({"Solution": sol.key, "Quick": sol.claim_key}, axioms=axioms)
            note = "Fast incremental check (elaboration + target types + axioms). Run --mode full for fresh Lean kernel replay."

    metrics = {**sol.claim, "proverCycles": sol.claim["commitCycles"] + sol.claim["openingCycles"]}
    ctx.timings["total_s"] = round(time.monotonic() - ctx.started, 3)
    return 0, {
        "status": "fast_checked", "mode": "quick", "score": sol.score,
        "metrics": metrics, "axioms": ctx.store.axioms, "note": note, "timings": ctx.timings,
    }


def run_full_replay(ctx: BuildContext, sol: StagedSolution,
                    raw_claim: bytes, raw_programs: bytes) -> tuple[int, dict]:
    with timed(ctx.timings, "solution_compile_s"):
        if ctx.store.modules.get("Solution") != sol.key or not sol.olean.is_file():
            ctx.store.forget()
            compile_lean_module(ctx, "Solution")
            ctx.store.record({"Solution": sol.key})
            ctx.timings["solution_rebuilt"] = 1.0
        else:
            ctx.timings["solution_rebuilt"] = 0.0

    targets = contract.targets()
    with tempfile.TemporaryDirectory(prefix="commit-golf-full-") as tmp_str:
        tmp = Path(tmp_str)
        submission_path, out_dir = tmp / "submission", tmp / "output"
        out_dir.mkdir()
        with timed(ctx.timings, "lean4export_s"):
            with submission_path.open("wb") as out:
                export_offset = write_prefix(out, raw_claim, raw_programs)
                run_tool(ctx, ["lean4export", "Solution", "--", *targets], stdout=out)
        ctx.timings["export_mib"] = round((submission_path.stat().st_size - export_offset) / (1024 * 1024), 2)

        with timed(ctx.timings, "score_s"):
            sc_exit = score_mod.score(submission_path, out_dir)
        ctx.timings["total_s"] = round(time.monotonic() - ctx.started, 3)
        if sc_exit != 0 or not (out_dir / "result.json").is_file():
            return 3, {"status": "error", "mode": "full", "error": f"scorer failed (exit={sc_exit})", "timings": ctx.timings}
        result = json.loads((out_dir / "result.json").read_text(encoding="utf-8"))
        result["mode"] = "full"
        result["timings"] = ctx.timings
        return (0 if result.get("status") == "evaluated" else 1), result


def run_check(candidate: Path, cache_dir: Path, *, mode: str = "quick",
              jobs: int | None = None, lean_threads: int = 1) -> tuple[int, dict]:
    from artifact import parse_artifact
    from check_submission import check, imports

    started = time.monotonic()
    timings: dict[str, float] = {}
    timeout = float(contract.settings()["limits"]["candidate"]["timeout_seconds"])

    try:
        with timed(timings, "policy_s"):
            policy = check(candidate)
        if not policy["ok"]:
            raise CheckFailed(errors=policy["errors"])

        fastcheck_bin = ""
        if mode == "quick":
            try:
                fastcheck_bin = preflight_quick_mode(candidate)
            except FileNotFoundError as exc:
                timings["total_s"] = round(time.monotonic() - started, 3)
                return 3, {"status": "error", "mode": "quick", "error": str(exc), "timings": timings}

        raw_claim = (candidate / "claim.json").read_bytes()
        raw_programs = (candidate / "programs.json").read_bytes()
        artifact = parse_artifact(raw_programs)

        with cache_lock(cache_dir):
            src_dir, lib_dir = cache_dir / "src", cache_dir / "lib"
            (src_dir / "CommitGolf").mkdir(parents=True, exist_ok=True)
            lean_paths = contract.link_contract_lib(lib_dir)
            ctx = BuildContext(
                store=CacheIndex(cache_dir / "cache-index.json"),
                src_dir=src_dir, lib_dir=lib_dir,
                env={**contract.lean_env(), "LEAN_PATH": os.pathsep.join(lean_paths)},
                tmpl_fp=template_fingerprint(),
                lean_threads=lean_threads, timeout=timeout,
                timings=timings, started=started,
            )
            artifact_key = ensure_artifact(ctx, artifact)
            mod_keys = sync_and_build_candidates(ctx, candidate, artifact_key, jobs)

            sol_src = src_dir / "Solution.lean"
            sol_bytes = (candidate / "Solution.lean").read_bytes()
            if not sol_src.is_file() or sol_src.read_bytes() != sol_bytes:
                sol_src.write_bytes(sol_bytes)
            sol_deps = sorted(set(imports(sol_bytes.decode("utf-8"))))
            sol_key = module_key(ctx.tmpl_fp, artifact_key, mod_keys, sol_deps, sol_bytes)
            claim = policy["claim"]
            sol = StagedSolution(
                olean=lib_dir / "Solution.olean", key=sol_key,
                claim_key=sha256_bytes(
                    f"{sol_key}:{claim['proofBytes']}:{claim['commitCycles']}:{claim['openingCycles']}".encode()
                ),
                claim=claim, score=policy["score"],
            )
            if mode == "quick":
                return run_quick_check(ctx, fastcheck_bin, sol)
            return run_full_replay(ctx, sol, raw_claim, raw_programs)
    except CheckFailed as failure:
        timings["total_s"] = round(time.monotonic() - started, 3)
        report: dict = {"status": "invalid", "reason": failure.reason, "timings": timings}
        if failure.error is not None:
            report["error"] = failure.error
        if failure.errors is not None:
            report["errors"] = failure.errors
        return 1, report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, help="Path to submission directory")
    parser.add_argument("--cache-dir", type=Path, default=Path("/tmp/commit-golf-fast-cache"),
                        help="Persistent incremental .olean cache directory")
    parser.add_argument("--mode", choices=("quick", "full"), default="quick",
                        help="quick: fast incremental edit->check; full: cached build + exact kernel replay")
    parser.add_argument("--jobs", type=int, default=None, help="Parallel Lean compilation workers")
    parser.add_argument("--lean-threads", type=int, default=1, help="LEAN_NUM_THREADS per worker")
    args = parser.parse_args()

    code, report = run_check(
        args.candidate.resolve(), args.cache_dir.resolve(),
        mode=args.mode, jobs=args.jobs, lean_threads=args.lean_threads,
    )
    print(json.dumps(report, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
