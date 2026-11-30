"""Local harness experiments from captured source or an explicitly supplied delivery."""
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import problem_check as checks
import problem_delivery as delivery
from check_contract import compatibility, environment
import local_execution


def run_source(author, folder, output, harness=None, *, source_sha256=None, cache=None, harness_builder=None):
    if output.exists() or output.resolve().is_relative_to(folder.resolve()):
        raise ValueError("Use a new output directory outside the problem source.")
    output.mkdir(parents=True)
    report = {"version": 2, "kind": "local-draft-run", "passed": False, "attested": False,
              "submission_eligible": False, "local_only": True, "model": "none",
              "started_at": time.time(), "tools_sha256": delivery.tools_hash()}
    engine = None
    try:
        with tempfile.TemporaryDirectory(prefix="openrsi-local-run-") as temporary:
            stage = Path(temporary)
            snapshot = stage / "source"
            definition, spec, identity = local_execution.registered_source(
                author, folder, snapshot, source_sha256)
            report["source_sha256"] = identity
            env = environment(snapshot, author)
            local_execution.progress(author, output, "Checking Docker")
            actual = checks.docker_runtime(author, env, output)
            issues = compatibility(env, actual)
            if issues:
                raise ValueError("\n".join(issues))
            report.update(runtime=actual, qualification="Local Docker run; no Mac app or execution attestation.")
            engine = checks.DockerChecks(author, env, output)
            images = local_execution.build(author, engine, snapshot, spec, cache=cache, reference=not harness)
            report["local_images"] = images
            reference = spec["reference"]
            if harness:
                reference = {"path": ".experiment-harness"}
                if (snapshot / reference["path"]).exists():
                    raise ValueError(".experiment-harness is reserved for the selected harness.")
                harness_files = author.source_files(harness)
                author.copy_files(harness_files, snapshot / reference["path"])
                execution = author.json_read(snapshot / reference["path"] / "harness.json").get("execution", {})
                if execution.get("interface") != "openrsi-exec-v1":
                    raise ValueError("Harness must use openrsi-exec-v1.")
                author.command_args(execution.get("entrypoint"))
                recipe = author.relative(execution.get("dockerfile"))
                local_execution.progress(author, output, "Building harness")
                image = (harness_builder(engine, snapshot / reference["path"], recipe)
                         if harness_builder else engine.build(snapshot / reference["path"], recipe))
            else:
                harness_files = author.source_files(snapshot / reference["path"])
                image = images["reference"]
            report.update(harness_image=image, harness_sha256=author.digest(harness_files))
            report["runtime"]["evaluator_image"] = images["evaluator"]

            class BuiltEngine:
                seconds = env["limits"]["harness"]["timeout_seconds"]
                build = lambda self, *_: image
                run = engine.run

            local_execution.progress(author, output, "Running harness")
            candidate, _, _ = author.reference_candidate(BuiltEngine(), snapshot, definition, reference, stage / "run")
            # Preserve the candidate even if the evaluator later fails.
            if candidate.is_dir():
                author.copy_files(author.source_files(candidate), output / "candidate")
            local_execution.progress(author, output, "Evaluating candidate")
            result = checks.score(author, engine, images["evaluator"], definition["evaluator"],
                                  candidate, stage / "evaluate", env)
            report.update(result=result, passed=result["status"] == "evaluated", completed=True)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report.update(error=str(error), failure_kind="execution_failure")
    finally:
        if engine:
            try:
                engine.close()
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                report.update(passed=False, error=str(error), failure_kind="cleanup_failure")
        report["finished_at"] = time.time()
        local_execution.progress(author, output, "Completed" if report.get("completed") else "Run failed",
                                 report.get("error", ""))
        author.write_json(output / "report.json", report)
    return report


def run(author, folder, prepared, output, harness=None, *, source_sha256=None, harness_builder=None):
    if prepared is None:
        return run_source(author, folder, output, harness, source_sha256=source_sha256,
                          harness_builder=harness_builder)
    if output.exists() or output.resolve().is_relative_to(folder):
        raise ValueError("Use a new output directory outside the problem source.")
    output.mkdir(parents=True)
    report = {"version": 1, "kind": "local-draft-run", "passed": False, "attested": False,
              "submission_eligible": False, "model": "none", "started_at": time.time()}
    engine = None
    try:
        manifest, previous = delivery.verified_delivery(prepared, folder, author)
        # Capture all source before executing anything; require the checked revision.
        definition, spec, files = author.validate(folder)
        if author.digest(files) != previous["source_sha256"]:
            raise ValueError("Source changed while preparing the run. Recheck the draft.")
        env = previous["environment"]
        actual = checks.docker_runtime(author, env, output)
        issues = compatibility(env, actual)
        if issues:
            raise ValueError("\n".join(issues))
        report.update(source_sha256=previous["source_sha256"], tools_sha256=previous["tools_sha256"],
                      payload_sha256=previous["payload_sha256"], runtime=actual,
                      qualification="Offline Docker development run; no Mac VM or App Attest qualification.")
        engine = checks.DockerChecks(author, env, output)
        with tempfile.TemporaryDirectory(prefix="openrsi-draft-run-") as temporary:
            stage = Path(temporary)
            snapshot = stage / "source"
            author.copy_files(files, snapshot)
            # Stage and verify actual package bytes before extraction or execution.
            frozen = stage / "delivery"
            frozen.mkdir()
            for name in ("package.tar", "manifest.json", "reference.tar.gz", "dependencies.tar.gz"):
                if name in previous["files"]:
                    shutil.copyfile(prepared / name, frozen / name)
                    if delivery.file_hash(frozen / name) != previous["files"][name]:
                        raise ValueError("Prepared artifact changed during staging; recheck.")
            package = stage / "package"
            delivery.extract(frozen, package, author)
            config = manifest["evaluator"]["image"]
            evaluator = engine.load(package / "evaluator.tar.gz", config)
            actual.update(evaluator_image=config, loaded_evaluator_image=evaluator)
            shutil.rmtree(snapshot / "content")
            (snapshot / "content").mkdir()
            for name in ("problem", "workspace"):
                if (package / name).is_dir():
                    shutil.copytree(package / name, snapshot / "content" / name)
            if harness:
                harness_files = author.source_files(harness)
                author.copy_files(harness_files, snapshot / "experiment-harness")
                reference = {"path": "experiment-harness"}
                execution = author.json_read(snapshot / "experiment-harness/harness.json").get("execution", {})
                if execution.get("interface") != "openrsi-exec-v1":
                    raise ValueError("Harness must use openrsi-exec-v1.")
                author.command_args(execution.get("entrypoint"))
                recipe = author.relative(execution.get("dockerfile"))
                report["harness_sha256"] = author.digest(harness_files)
                if previous.get("dependencies"):
                    archive = frozen / "dependencies.tar.gz"
                    image_id = engine.load(archive, delivery.exported_image_id(archive))
                    engine.dependencies = engine.tag(image_id)
                image = (harness_builder(engine, snapshot / "experiment-harness", recipe)
                         if harness_builder else engine.build(snapshot / "experiment-harness", recipe))
            else:
                reference = spec["reference"]
                archive = frozen / "reference.tar.gz"
                reference_config = delivery.exported_image_id(archive)
                image = engine.load(archive, reference_config)
                actual.update(reference_image=reference_config, loaded_reference_image=image)
                report["harness_sha256"] = previous["files"]["reference.tar.gz"]
            report["harness_image"] = image

            class FrozenEngine:
                seconds = env["limits"]["harness"]["timeout_seconds"]
                build = lambda self, *_: image
                run = engine.run

            candidate, _, _ = author.reference_candidate(FrozenEngine(), snapshot, definition, reference, stage / "run")
            result = checks.score(author, engine, evaluator, definition["evaluator"], candidate, stage / "evaluate", env)
            report.update(result=result, passed=result["status"] == "evaluated", completed=True)
            # Retain bounded candidate source and report, never scratch disks or credentials.
            author.copy_files(author.source_files(candidate), output / "candidate")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report.update(error=str(error), failure_kind="execution_failure")
    finally:
        if engine:
            try:
                engine.close()
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                report.update(passed=False, error=str(error), failure_kind="cleanup_failure")
        report["finished_at"] = time.time()
        author.write_json(output / "report.json", report)
    return report
