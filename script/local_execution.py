"""Local source execution. No publication archive or signed VM package is required."""
import os
from pathlib import Path
import time


def progress(author, output, phase, detail=""):
    value = {"phase": phase, "detail": detail, "updated_at": time.time()}
    temporary = output / "progress.tmp"
    author.write_json(temporary, value)
    os.replace(temporary, output / "progress.json")
    print(phase + (": " + detail if detail else ""), flush=True)


def build(author, engine, snapshot, spec, *, cache=None, reference=True):
    """Build from one captured source tree; retain image identities, not exported layers."""
    import problem_check
    env = engine.env
    if (snapshot / ".openrsi-downloads").exists():
        raise ValueError(".openrsi-downloads is reserved for prepared dependencies.")
    if env["dependencies"]:
        dep = env["dependencies"]
        progress(author, engine.output, "Preparing dependencies")
        problem_check.downloads(dep, cache or author.ROOT / "local/dependency-cache",
                                snapshot / ".openrsi-downloads", env["requirements"]["architecture"])
        image = engine.build(snapshot, dep["dockerfile"], dependency=True)
        # The randomly named local tag lets Docker resolve FROM without a registry lookup.
        # Execution and reports use the immutable image ID returned by Docker.
        engine.dependencies = engine.tags[-1]
    else:
        image = None
    progress(author, engine.output, "Building evaluator")
    evaluator = engine.build(snapshot, spec["dockerfile"])
    reference_image = None
    if reference:
        progress(author, engine.output, "Building reference harness")
        folder = snapshot / spec["reference"]["path"]
        execution = author.json_read(folder / "harness.json")["execution"]
        reference_image = engine.build(folder, execution["dockerfile"])
    return {"dependencies": image, "evaluator": evaluator, "reference": reference_image}


def registered_source(author, folder, snapshot, expected=None):
    files = author.source_files(folder)
    identity = author.digest(files)
    if expected and identity != expected:
        raise ValueError("Source changed after registration. Register the update and retry.")
    author.copy_files(files, snapshot)
    # Parse the captured bytes, never reopen the mutable working tree for execution settings.
    definition, spec, captured = author.validate(snapshot)
    if author.digest(captured) != identity:
        raise ValueError("Source snapshot does not match the registered version.")
    return definition, spec, identity
