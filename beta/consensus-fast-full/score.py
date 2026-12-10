"""Trusted orchestration and aggregation; never loads candidate native code."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from callback_transport import ProtocolError, decode as decode_callback, encode, read_frame, write_frame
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
    """Exact v5/v1 aggregation, floor check, and metrics dictionary."""
    floors = [Fraction(scenario["floor_ns"]) for scenario in profile["scenarios"]]
    if profile["schema_version"] == 2:
        mean, behaviours = upstream_evaluate.weighted(profile, means)
        floor_mean, _ = upstream_evaluate.weighted(profile, floors)
    else:
        mean, behaviours = sum(means, Fraction()) / len(means), None
        floor_mean = sum(floors, Fraction()) / len(floors)
    score = upstream_evaluate.integer(-(-mean.numerator // mean.denominator))
    floor = upstream_evaluate.integer(-(-floor_mean.numerator // floor_mean.denominator))
    if score < floor:
        raise Rejected("aggregate latency is below the profile's one-hop floor")
    metrics = {
        "profile": profile["id"],
        "simulations": sum(len(scenario["seeds"]) for scenario in profile["scenarios"]),
        "latency_floor_ns": floor,
        "scenarios": details,
    }
    if behaviours is not None:
        metrics["behaviours"] = behaviours
        metrics["seeds"] = "secret" if key is not None else "public"
        metrics["functionality_requests"] = sum(detail["functionality_requests"] for detail in details)
        if key is not None:
            metrics["seed_commitment"] = upstream_evaluate.seed_commitment(key)
    return score, metrics


def simulate(stages, library, output, profile, upstream_evaluate, stage_failed, key=None):
    means, details = [], []
    timeout = profile.get("scenario_timeout_s", 600)
    seed_files = []
    try:
        for scenario in profile["scenarios"]:
            sid = scenario["id"]
            seed = upstream_evaluate.scenario_seed(profile, scenario, key)
            config = output / f"{sid}.cfg"
            config.write_text(upstream_evaluate.configuration(profile, scenario, seed))
            seed_files.append(config)
            records = []
            started = time.monotonic()

            def check_deadline():
                if time.monotonic() - started > timeout:
                    raise Rejected(f"{sid}: scenario exceeded the upstream {timeout}-second deadline")

            # Do not interrupt an outstanding SDK request. Check the scenario
            # ceiling between exchanges; the active stage enforces its own ceiling.
            for index in scenario["seeds"]:
                check_deadline()
                run_started = time.monotonic()
                exchanges = request_bytes = response_bytes = max_callback_bytes = 0
                print(json.dumps({"event": "simulation-start", "scenario": sid,
                                  "index": index}), file=sys.stderr, flush=True)
                path = output / f"{sid}-{index}.jsonl"
                seed_files.append(path)
                log = output / f"{sid}-{index}.log"
                with stages.start("protocol", {"library": str(library)}) as worker:
                    with log.open("wb") as error_log:
                        process = subprocess.Popen(
                            [str(ROOT / "bin/trusted-sim"), str(config), str(index), str(path)],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=error_log)
                        try:
                            while True:
                                request = read_frame(process.stdout)
                                if request is None:
                                    break
                                # Only callback inputs cross, never scenario state,
                                # adversary assignments, records or output paths.
                                check_deadline()
                                response = decode_callback(worker.exchange(encode(request)))
                                exchanges += 1
                                request_bytes += len(request)
                                response_bytes += len(response)
                                max_callback_bytes = max(max_callback_bytes, len(request), len(response))
                                check_deadline()
                                write_frame(process.stdin, response)
                            process.stdin.close()
                            status = process.wait()
                            if status == 65:
                                raise Rejected(f"{sid}/{index}: invalid callback response")
                            if status:
                                raise RuntimeError(f"trusted simulator exited {status}; see {log.name}")
                            require_success(worker.finish(), f"protocol/{sid}/{index}")
                        except stage_failed as error:
                            raise Rejected(f"{sid}/{index}: protected worker {error.result}") from error
                        except (ProtocolError, BrokenPipeError) as error:
                            raise Rejected(f"{sid}/{index}: {error}") from error
                        finally:
                            if process.poll() is None:
                                process.kill()
                            process.wait()
                print(json.dumps({"event": "simulation-complete", "scenario": sid,
                                  "index": index, "wall_seconds": time.monotonic() - run_started,
                                  "exchanges": exchanges, "request_bytes": request_bytes,
                                  "response_bytes": response_bytes,
                                  "max_callback_bytes": max_callback_bytes}),
                      file=sys.stderr, flush=True)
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
                              "wall_seconds": time.monotonic() - started}),
                  file=sys.stderr, flush=True)
            details.append(detail)
            means.append(mean)
    finally:
        if key is not None:
            upstream_evaluate.scrub(seed_files)
    return aggregate_profile(profile, means, details, upstream_evaluate, key=key)


def main(artifact=Path("/input/submission"), result=Path("/output/result.json")):
    result.unlink(missing_ok=True)
    try:
        with tempfile.TemporaryDirectory() as work:
            work_dir = Path(work)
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
            modules_file = work_dir / "candidate-modules.txt"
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
            except (OSError, ValueError, UnicodeError) as error:
                raise Rejected(f"invalid replay audit output: {error}") from error

            extraction_inventory_file = work_dir / "extraction-modules.json"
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
            provenance_file = work_dir / "provenance.json"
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
            key = evaluate.seed_key() if profile["schema_version"] == 2 else None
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
