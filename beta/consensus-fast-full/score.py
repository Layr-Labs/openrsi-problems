"""Trusted orchestration and aggregation; never loads candidate native code."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from callback_transport import (
    ProtocolError,
    decode_batch_response,
    encode_batch_request,
    max_batch_frame_budget,
    read_frame,
    write_frame,
)
from submission_io import MAX_ARTIFACT, decode, regular_bytes

DEPENDENCIES = Path("/opt/consensus-dependencies")
TEMPLATE = Path("/opt/consensus-template")
UPSTREAM = Path("/opt/consensus-upstream")
ROOT = Path("/opt/problem")


class Rejected(ValueError):
    pass


def require_success(result, name):
    if not isinstance(result, dict):
        raise RuntimeError(f"malformed broker result: {name}")
    if result.get("status") == "exited":
        code = result.get("exit_code")
        if code in (125, 126, 127):
            raise RuntimeError(f"{name}: toolchain or adapter setup failed (exit {code})")
        if code == 0:
            return Path(result["outputs"])
    raise Rejected(f"{name}: {result.get('status')}; exit={result.get('exit_code')}")


def aggregate_profile(profile, means, details, upstream_evaluate, key=None):
    """Exact v5 schema-2 aggregation, floor check, and metrics dictionary."""
    if profile.get("schema_version") != 2:
        raise ValueError(
            f"unsupported profile schema_version: {profile.get('schema_version')!r}; expected 2"
        )
    floors = [Fraction(scenario["floor_ns"]) for scenario in profile["scenarios"]]
    mean, behaviours = upstream_evaluate.weighted(profile, means)
    floor_mean, _ = upstream_evaluate.weighted(profile, floors)
    score = upstream_evaluate.integer(-(-mean.numerator // mean.denominator))
    floor = upstream_evaluate.integer(-(-floor_mean.numerator // floor_mean.denominator))
    if score < floor:
        raise Rejected("aggregate latency is below the profile's one-hop floor")
    metrics = {
        "profile": profile["id"],
        "simulations": sum(len(scenario["seeds"]) for scenario in profile["scenarios"]),
        "latency_floor_ns": floor,
        "scenarios": details,
        "behaviours": behaviours,
        "seeds": "secret" if key is not None else "public",
        "functionality_requests": sum(detail["functionality_requests"] for detail in details),
    }
    if key is not None:
        metrics["seed_commitment"] = upstream_evaluate.seed_commitment(key)
    return score, metrics


def _pack_batches(calls):
    """Split pending (slot, frame) calls into <= MAX_FRAME transport batches."""
    batches = []
    current, total = [], 0
    for item in calls:
        frame_len = len(item[1])
        next_budget = max_batch_frame_budget(len(current) + 1)
        if current and total + frame_len > next_budget:
            batches.append(current)
            current, total = [item], frame_len
        else:
            current.append(item)
            total += frame_len
    if current:
        batches.append(current)
    return batches


def simulate(stages, library, output, profile, upstream_evaluate, stage_failed, key=None):
    if profile.get("schema_version") != 2:
        raise ValueError(
            f"unsupported profile schema_version: {profile.get('schema_version')!r}; expected 2"
        )
    means, details = [], []
    timeout = profile.get("scenario_timeout_s", 600)
    seed_files = []
    log_files = []
    try:
        for scenario in profile["scenarios"]:
            sid = scenario["id"]
            seed = upstream_evaluate.scenario_seed(profile, scenario, key)
            config = output / f"{sid}.cfg"
            config.write_text(upstream_evaluate.configuration(profile, scenario, seed))
            seed_files.append(config)
            indices = list(scenario["seeds"])
            started = time.monotonic()

            def check_deadline():
                if time.monotonic() - started > timeout:
                    raise Rejected(f"{sid}: scenario exceeded the upstream {timeout}-second deadline")

            # Multiplex all decoys of a scenario concurrently through one protected
            # protocol container (separate seccomp-BPF-confined protocol-worker
            # subprocesses per decoy), keeping all trusted simulator state here.
            check_deadline()
            batched_exchanges = 0
            stats = {
                index: {"exchanges": 0, "request_bytes": 0, "response_bytes": 0,
                        "max_callback_bytes": 0, "started": started}
                for index in indices
            }
            paths = {index: output / f"{sid}-{index}.jsonl" for index in indices}
            logs = {index: output / f"{sid}-{index}.log" for index in indices}
            seed_files.extend(paths.values())
            log_files.extend(logs.values())
            for index in indices:
                print(json.dumps({"event": "simulation-start", "scenario": sid,
                                  "index": index}), file=sys.stderr, flush=True)

            error_logs = {}
            procs = {}
            with stages.start("protocol", {"library": str(library)}) as worker:
                with ThreadPoolExecutor(max_workers=max(1, len(indices))) as reader_pool:
                    try:
                        for index in indices:
                            error_logs[index] = logs[index].open("wb")
                            procs[index] = subprocess.Popen(
                                [str(ROOT / "bin/trusted-sim"), str(config), str(index), str(paths[index])],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=error_logs[index])
                        active = list(indices)
                        while active:
                            futures = [(index, reader_pool.submit(read_frame, procs[index].stdout))
                                       for index in active]
                            calls, closed = [], []
                            next_active = []
                            for index, future in futures:
                                request = future.result()
                                if request is None:
                                    proc = procs[index]
                                    proc.stdin.close()
                                    status = proc.wait()
                                    if status == 65:
                                        raise Rejected(f"{sid}/{index}: invalid callback response")
                                    if status:
                                        raise RuntimeError(
                                            f"trusted simulator exited {status}; see {logs[index].name}")
                                    closed.append(index)
                                    st = stats[index]
                                    print(json.dumps({
                                        "event": "simulation-complete", "scenario": sid,
                                        "index": index, "wall_seconds": time.monotonic() - st["started"],
                                        "exchanges": st["exchanges"], "request_bytes": st["request_bytes"],
                                        "response_bytes": st["response_bytes"],
                                        "max_callback_bytes": st["max_callback_bytes"],
                                    }), file=sys.stderr, flush=True)
                                else:
                                    calls.append((index, request))
                                    next_active.append(index)
                            active = next_active
                            batches = _pack_batches(calls)
                            if not batches and closed:
                                check_deadline()
                                response = worker.exchange(encode_batch_request([], close=closed))
                                decode_batch_response(response, [])
                                batched_exchanges += 1
                            else:
                                for batch_idx, batch in enumerate(batches):
                                    check_deadline()
                                    close_slots = closed if batch_idx == 0 else []
                                    # Only callback inputs cross, never scenario state,
                                    # adversary assignments, records or output paths.
                                    response = worker.exchange(
                                        encode_batch_request(batch, close=close_slots))
                                    batched_exchanges += 1
                                    expected_slots = [slot for slot, _ in batch]
                                    decoded = decode_batch_response(response, expected_slots)
                                    check_deadline()
                                    for (slot, req_frame), (_, resp_frame) in zip(batch, decoded):
                                        st = stats[slot]
                                        st["exchanges"] += 1
                                        st["request_bytes"] += len(req_frame)
                                        st["response_bytes"] += len(resp_frame)
                                        st["max_callback_bytes"] = max(
                                            st["max_callback_bytes"], len(req_frame), len(resp_frame))
                                        write_frame(procs[slot].stdin, resp_frame)
                        require_success(worker.finish(), f"protocol/{sid}")
                    except stage_failed as error:
                        result = error.result
                        if not isinstance(result, dict):
                            require_success(result, f"protocol/{sid}")
                        if result.get("exit_code") in (125, 126, 127):
                            require_success(
                                {"status": "exited", "exit_code": result["exit_code"]},
                                f"protocol/{sid}",
                            )
                        raise Rejected(f"{sid}: protected worker {result}") from error
                    except (ProtocolError, BrokenPipeError) as error:
                        raise Rejected(f"{sid}: {error}") from error
                    finally:
                        for proc in procs.values():
                            if proc.poll() is None:
                                proc.kill()
                            proc.wait()
                        for stream in error_logs.values():
                            stream.close()

            records = []
            for index in indices:
                path = paths[index]
                if path.is_symlink() or not path.is_file() or path.stat().st_size > 32 * 1024 * 1024:
                    raise RuntimeError(f"missing/oversized trusted result for {sid}/{index}")
                lines = path.read_text().splitlines()
                if len(lines) != 1:
                    raise RuntimeError(f"trusted simulator emitted {len(lines)} records")
                records.append(upstream_evaluate.strict_json(lines[0]))
            check_deadline()
            try:
                mean, detail = upstream_evaluate.aggregate(records, scenario, profile, seed)
            except ValueError as error:
                raise Rejected(f"{sid}: {error}") from error
            # Wall-clock diagnostics must not make equal graded results differ.
            print(json.dumps({"event": "scenario-complete", "scenario": sid,
                              "wall_seconds": time.monotonic() - started,
                              "batched_exchanges": batched_exchanges}),
                  file=sys.stderr, flush=True)
            details.append(detail)
            means.append(mean)
    finally:
        if key is not None:
            upstream_evaluate.scrub(seed_files)
            for log_path in log_files:
                if not log_path.is_symlink():
                    log_path.unlink(missing_ok=True)
    return aggregate_profile(profile, means, details, upstream_evaluate, key=key)


def main(artifact=Path("/input/submission"), result=Path("/output/result.json")):
    result.unlink(missing_ok=True)
    try:
        with (tempfile.TemporaryDirectory() as work,
              tempfile.TemporaryDirectory(dir=result.parent, prefix="stage-inputs-") as inputs_dir):
            work_dir = Path(work)
            stage_inputs = Path(inputs_dir)
            try:
                candidate = decode(regular_bytes(artifact, MAX_ARTIFACT), work_dir / "candidate")
            except (OSError, ValueError, UnicodeError) as error:
                raise Rejected(f"invalid source artifact: {error}") from error
            from openrsi_stages import Stages, StageFailed
            sys.path[:0] = [str(UPSTREAM / name) for name in ("scripts", "verifier", "simulator")]
            from common import contract_digest, digest_paths
            import evaluate
            import protocol_package
            import stage_artifacts

            candidate_modules = stage_artifacts.candidate_modules(candidate)
            modules_file = stage_inputs / "candidate-modules.txt"
            modules_file.write_text("".join(module + "\n" for module in candidate_modules))
            stages = Stages()
            proof = require_success(stages.run("proof", {"source.json": str(artifact)}), "proof")
            audit = require_success(
                stages.run("audit", {"imports": str(proof / "imports"),
                                     "modules.txt": str(modules_file)}),
                "audit")
            trusted_owners = json.loads((TEMPLATE / "trusted-owners.json").read_text())
            replay_path = audit / "replay.json"
            adapter_path = audit / "Adapter.c"
            try:
                replay = protocol_package.strict_json(
                    regular_bytes(replay_path, protocol_package.MAX_METADATA_BYTES).decode("utf-8"))
                if (not isinstance(replay, dict)
                        or replay.get("schema_version") != 1
                        or replay.get("modules") != candidate_modules
                        or replay.get("extraction_method") != "replayed-kernel-codegen"
                        or not replay.get("regenerated_code")
                        or not isinstance(replay.get("trusted_imports"), list)):
                    raise ValueError("independent replay audit report mismatch")
                if (adapter_path.is_symlink() or not adapter_path.is_file()
                        or adapter_path.stat().st_size > protocol_package.MAX_FILE_BYTES):
                    raise ValueError("missing or oversized regenerated Adapter.c")
                adapter_sha = protocol_package.sha256_file(adapter_path)
                extraction_modules = stage_artifacts.extraction_modules(
                    trusted_owners, replay["trusted_imports"])
            except (OSError, ValueError, UnicodeError, TypeError) as error:
                raise Rejected(f"invalid replay audit output: {error}") from error

            extraction_inventory_file = stage_inputs / "extraction-modules.json"
            stage_artifacts.write_inventory(extraction_inventory_file, extraction_modules)
            provenance = {
                "schema_version": 1,
                "protocol": "ConsensusCandidate.protocol",
                "submission_sha256": digest_paths(candidate),
                "contract_sha256": contract_digest(UPSTREAM),
                "extraction_method": "replayed-kernel-codegen",
                "trusted_modules_sha256": stage_artifacts.digest(trusted_owners),
                "regenerated_root_sha256": adapter_sha,
                "regenerated_code": replay["regenerated_code"],
                "simulator_revision": json.loads((UPSTREAM / "simulator/UPSTREAM.json").read_text())["revision"],
            }
            provenance_file = stage_inputs / "provenance.json"
            provenance_file.write_bytes(protocol_package.canonical_json(provenance))

            extracted = require_success(
                stages.run("extract", {
                    "Adapter.c": str(adapter_path),
                    "extraction-modules.json": str(extraction_inventory_file),
                    "provenance.json": str(provenance_file),
                }),
                "extract")
            package = extracted / "extracted"
            try:
                manifest, _ = protocol_package.validate(package, provenance, trusted=DEPENDENCIES)
                if {item["module"]: item["package"] for item in manifest["files"]} != extraction_modules:
                    raise ValueError("extraction module set differs from independent replay")
                root_c = next(item for item in manifest["files"]
                              if item["module"] == protocol_package.ROOT_MODULE)
                if root_c["sha256"] != adapter_sha:
                    raise ValueError("extracted root differs from independently regenerated C")
            except (ValueError, OSError, StopIteration) as error:
                raise Rejected(f"invalid extracted package: {error}") from error

            compiled = require_success(stages.run("compile", {"package": str(package)}), "compile")
            library = compiled / "libprotocol.so"
            if library.is_symlink() or not library.is_file() or library.stat().st_size > 512 * 1024 * 1024:
                raise Rejected("missing or oversized compiled protocol library")
            profile = evaluate.profile(UPSTREAM / "profiles/dev/profile.json")
            if profile.get("schema_version") != 2:
                raise ValueError(
                    f"unsupported profile schema_version: {profile.get('schema_version')!r}; expected 2"
                )
            key = evaluate.seed_key()
            score, metrics = simulate(stages, library, result.parent, profile, evaluate, StageFailed, key=key)
            value = {"status": "evaluated", "score": score, "metrics": metrics}
    except Rejected as error:
        value = {"status": "invalid", "reason": str(error)[:4096]}
    except FileNotFoundError as error:
        if not artifact.exists():
            value = {"status": "invalid", "reason": "missing source artifact"}
        else:
            print(f"missing evaluator dependency: {error}", file=sys.stderr)
            return 3
    except Exception as error:
        print(f"evaluator infrastructure failure: {type(error).__name__}: {error}", file=sys.stderr)
        return 3
    result.write_text(json.dumps(value, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
