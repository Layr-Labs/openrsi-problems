"""Prepare and test a problem, retaining exact payload bytes and bounded diagnostics."""
from contextlib import contextmanager
import errno
from concurrent.futures import ThreadPoolExecutor
from functools import cached_property
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
from urllib.parse import urlsplit
import urllib.request
import uuid

from check_contract import CAPABILITIES, MIB, canonical, check_dockerfile, compatibility, dependency_downloads, digest, environment, selected_runtime
import problem_delivery as delivery
import local_execution


class CandidateLimit(ValueError):
    pass


class HTTPSOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        url = urlsplit(newurl)
        if url.scheme != "https" or url.username or url.password:
            raise ValueError("Dependency redirects must remain HTTPS without credentials.")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def downloads(recipe, cache, stage, architecture=None):
    """Download inert bytes by hash; extraction, if needed, happens inside the build."""
    cache.mkdir(parents=True, exist_ok=True)
    stage.mkdir()
    items = dependency_downloads(recipe, stage.parent)
    items = [item for item in items if architecture is None
             or architecture in item.get("architectures", [architecture])]

    def fetch(item):
        opener = urllib.request.build_opener(HTTPSOnly())
        target = cache / item["sha256"]
        if target.is_symlink():
            raise ValueError("Dependency cache entries must not be symlinks.")
        if not target.is_file() or delivery.file_hash(target) != item["sha256"]:
            with tempfile.NamedTemporaryFile(dir=cache, delete=False) as temporary:
                path = Path(temporary.name)
                try:
                    total, checksum = 0, hashlib.sha256()
                    deadline = time.monotonic() + 600
                    with opener.open(item["url"], timeout=30) as response:
                        while chunk := response.read(MIB):
                            total += len(chunk)
                            if total > 2 * 1024**3 or time.monotonic() > deadline:
                                raise ValueError("Dependency download exceeded 2 GiB or 600 seconds.")
                            temporary.write(chunk)
                            checksum.update(chunk)
                    if checksum.hexdigest() != item["sha256"]:
                        raise ValueError(f"Dependency checksum mismatch: {item['path']}")
                    temporary.close()
                    path.replace(target)
                finally:
                    path.unlink(missing_ok=True)
        destination = stage / item["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(target, destination)
        if delivery.file_hash(destination) != item["sha256"]:
            raise ValueError("Dependency cache changed during preparation; retry.")
    with ThreadPoolExecutor(max_workers=16) as pool:
        for index, _ in enumerate(pool.map(fetch, items), 1):
            if len(items) > 100 and (index % 500 == 0 or index == len(items)):
                print(f"Verified dependency downloads: {index}/{len(items)}", flush=True)


class DockerChecks:
    VERIFY_IMAGE_LABEL = "org.openrsi.verify.scope"

    def __init__(self, author, env, output):
        self.author, self.env, self.output = author, env, output
        self.tags, self.log_count = [], 0
        self.dependencies = None
        self.scratch_image = None
        self.verify_scope = os.environ.get("OPENRSI_VERIFY_IMAGE_SCOPE")
        self.seconds = env["limits"]["harness"]["timeout_seconds"]
        self.logs = output / "logs"
        self.logs.mkdir()

    def log(self, label, output, *, fallback=False):
        self.log_count += 1
        try:
            (self.logs / f"{self.log_count:03d}-{label}.log").write_text(output)
        except OSError:
            if not fallback:
                raise
            print(output, file=sys.stderr)

    def command(self, label, args, timeout):
        self.log_count += 1
        path = self.logs / f"{self.log_count:03d}-{label}.log"
        return self.author.run_command(args, timeout=timeout, log_path=path)

    def build(self, folder, recipe, *, dependency=False):
        check_dockerfile(folder / recipe, dependencies=bool(self.dependencies))
        tag = "openrsi-check-" + uuid.uuid4().hex
        self.tags.append(tag)
        args = ["docker", "build", "--platform", "linux/" + self.env["requirements"]["architecture"],
                "--network", "none", "--tag", tag, "--file", str(folder / recipe)]
        if self.verify_scope:
            args += ["--label", f"{self.VERIFY_IMAGE_LABEL}={self.verify_scope}"]
        if self.dependencies and not dependency:
            args += ["--build-arg", "OPENRSI_DEPENDENCIES=" + self.dependencies]
        args += [str(folder)]
        # Builds execute only in Docker; no recipe command executes on the host.
        try:
            status, log = self.command("dependency-build" if dependency else "image-build", args, 3600)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            self.log("dependency-build" if dependency else "image-build", str(error))
            raise
        if status:
            raise ValueError("Image build failed. See logs; RUN steps have no network. "
                             "Declare downloads in environment.json and use digest-pinned bases.")
        image = json.loads(self.author.docker("image", "inspect", tag))[0]
        if (image.get("Os") != "linux" or image.get("Architecture") != self.env["requirements"]["architecture"]
                or image.get("Config", {}).get("Volumes")):
            raise ValueError("Built image has the wrong platform or declares VOLUME.")
        return image["Id"]

    def create(self, image, argv, mounts, workdir, limit, env=None, user="10000:10000", interactive=False,
               network="none"):
        name = "openrsi-check-" + uuid.uuid4().hex
        args = ["create", "--name", name, "--platform", "linux/" + self.env["requirements"]["architecture"],
                "--network", network, "--read-only", "--cap-drop", "ALL",
                "--security-opt", "no-new-privileges", "--pids-limit", str(limit.get("pids", 128)),
                "--memory", f"{limit['memory_mib']}m", "--memory-swap", f"{limit['memory_mib']}m",
                "--cpus", str(limit["cpus"]), "--user", user, "--log-driver", "none",
                "--no-healthcheck", "--ulimit", "core=0",
                "--tmpfs", f"/tmp:rw,nosuid,nodev,size={limit.get('tmp_mib', 256)}m,mode=1777", "--workdir", workdir]
        if interactive:
            args += ["--interactive"]
        for source, destination, writable in mounts:
            if "," in str(source):
                raise ValueError("Docker mount paths must not contain commas.")
            args += ["--mount", f"type=bind,src={source},dst={destination}" + ("" if writable else ",readonly")]
        values = {"HOME": "/tmp", **dict.fromkeys(
            ["HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "all_proxy"], ""),
            "NO_PROXY": "*", "no_proxy": "*", **(env or {})}
        for key, value in values.items():
            args += ["--env", key + "=" + value]
        self.author.docker(*args, "--entrypoint", argv[0], image, *argv[1:], timeout=15)
        self.scratch_image = image
        return name

    def run(self, image, argv, mounts, workdir, env=None, user="10000:10000"):
        stage = {"/work": "candidate", "/output": "scorer"}.get(workdir, "harness")
        limit = self.env["limits"][stage]
        name = self.create(image, argv, mounts, workdir, limit, env, user)
        failed = False
        try:
            try:
                status, log = self.command(stage, ["docker", "start", "-a", name], limit["timeout_seconds"])
            except self.author.CheckError as error:
                if str(error).startswith("Timed out"):
                    self.log(stage, str(error))
                    if stage == "candidate":
                        raise CandidateLimit("candidate_timeout") from error
                    raise ValueError(f"{stage} exceeded {limit['timeout_seconds']} seconds; see logs.") from error
                raise
            state = json.loads(self.author.docker("inspect", "--format", "{{json .State}}", name))
            if state.get("OOMKilled"):
                if stage == "candidate":
                    raise CandidateLimit("candidate_memory_limit")
                raise ValueError(f"{stage} exceeded {limit['memory_mib']} MiB memory.")
            if state.get("Running") or state.get("Error") or (status and not state.get("ExitCode")):
                raise ValueError(f"{stage} container failed to complete; see logs.")
            return state["ExitCode"], log
        except CandidateLimit:
            raise
        except BaseException:
            failed = True
            raise
        finally:
            self._remove_container("-f", name, failed=failed)

    def _remove_container(self, *args, failed=False, **kwargs):
        try:
            self.author.docker("rm", *args, **kwargs)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            if not failed:
                raise
            self.log("cleanup", str(error), fallback=True)

    @cached_property
    def containerd_store(self):
        status = json.loads(self.author.docker("info", "--format", "{{json .DriverStatus}}"))
        return ["driver-type", "io.containerd.snapshotter.v1"] in (status or [])

    def load(self, archive, image):
        ids = delivery.exported_image_load_ids(archive, image)
        expected = ids - {image} if self.containerd_store else {image}
        if not expected:
            raise ValueError("Docker export has no acceptable image identity for the containerd image store.")
        loaded = self.author.docker("load", "-i", str(archive), timeout=600)
        reported = [line.removeprefix("Loaded image ID: ") for line in loaded.splitlines()
                    if line.startswith("Loaded image ID:")]
        if len(reported) != 1 or reported[0] not in expected:
            raise ValueError("Docker loaded an unexpected image identity.")
        return reported[0]

    def tag(self, image):
        tag = "openrsi-check-" + uuid.uuid4().hex
        self.author.docker("image", "tag", image, tag)
        self.tags.append(tag)
        return tag

    def reclaim_scratch(self, root):
        # Docker can restore directory ownership through its archive API without running the image.
        self.log("scratch-reclaim", f"Reclaiming scratch directories under {root}", fallback=True)
        uid, gid = os.getuid(), os.getgid()
        name = None
        failed = False
        try:
            for folder, directories, _ in os.walk(root):
                for directory in directories:
                    path = Path(folder) / directory
                    info = path.lstat()
                    if not stat.S_ISDIR(info.st_mode):
                        continue
                    if info.st_uid == uid:
                        if info.st_mode & 0o700 != 0o700:
                            path.chmod(0o700)
                        continue
                    if name is None:
                        name = self.create(self.scratch_image, ["/unused"], [(root, "/cleanup", True)], "/",
                                           self.env["limits"]["harness"], user=f"{uid}:{gid}")
                    buffer = io.BytesIO()
                    with tarfile.open(fileobj=buffer, mode="w") as archive:
                        entry = tarfile.TarInfo(path.name)
                        entry.type, entry.mode, entry.uid, entry.gid = tarfile.DIRTYPE, 0o700, uid, gid
                        archive.addfile(entry)
                    target = (Path("/cleanup") / path.parent.relative_to(root)).as_posix()
                    try:
                        subprocess.run(["docker", "cp", "-a", "-", f"{name}:{target}"],
                                       input=buffer.getvalue(), stderr=subprocess.PIPE, timeout=15, check=True)
                    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
                        diagnostic = (error.stderr or b"").decode(errors="replace").strip()
                        raise ValueError(f"Docker scratch reclaim failed: {error}\n{diagnostic}".rstrip()) from error
        except BaseException:
            failed = True
            raise
        finally:
            if name is not None:
                self._remove_container(name, failed=failed, timeout=15)

    def close(self):
        errors = []
        for image in reversed(self.tags):
            try:
                status, output = self.author.run_command(["docker", "image", "rm", "--no-prune", image])
                if status and "No such image" not in output:
                    errors.append(output.strip())
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                errors.append(str(error))
        if errors:
            raise ValueError("Docker image cleanup failed: " + "\n".join(errors))


@contextmanager
def docker_scratch(prefix, get_engine, *, dir=None):
    temporary = tempfile.TemporaryDirectory(prefix=prefix, dir=dir)
    root = Path(temporary.name)
    failed = False
    try:
        yield root
    except BaseException:
        failed = True
        raise
    finally:
        engine = None
        try:
            try:
                temporary.cleanup()
            except PermissionError:
                engine = get_engine()
                if engine is None or not engine.scratch_image:
                    raise
                engine.reclaim_scratch(root)
                shutil.rmtree(root)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            if not failed:
                raise
            if engine is None:
                print(f"Docker scratch cleanup failed: {error}", file=sys.stderr)
            else:
                engine.log("cleanup", str(error), fallback=True)


def docker_runtime(author, env, output):
    endpoint = os.environ.get("DOCKER_HOST") or json.loads(
        author.docker("context", "inspect", "--format", "{{json .Endpoints.docker.Host}}"))
    if not endpoint.startswith("unix://"):
        raise ValueError("Docker checks require a local Unix-socket daemon with access to the staging folder. "
                         "Remote Docker contexts are not supported.")
    def reason(text):
        cleaned = "".join(char if char.isprintable() else " " for char in text)
        return " ".join(cleaned.split())[:500]

    raw_info = author.docker("info", "--format", "{{json .}}")
    text = raw_info.strip()
    if not text:
        raise author.CheckError(
            f"Docker info --format failed: Docker at {endpoint} returned no output.")
    start = text.find("{")
    if start > 0:
        try:
            prefixed = json.loads(text[start:])
        except json.JSONDecodeError:
            prefixed = None
        if isinstance(prefixed, dict):
            raise author.CheckError("Docker info --format failed: " + reason(text[:start]))
    try:
        info = json.loads(text)
    except json.JSONDecodeError:
        info = None
    if not isinstance(info, dict):
        raise author.CheckError(
            f"Docker info --format failed: Docker at {endpoint} returned empty or invalid output.")
    server_errors = info.get("ServerErrors")
    if server_errors:
        joined = "; ".join(str(error) for error in server_errors) \
            if isinstance(server_errors, list) else str(server_errors)
        if joined.strip():
            raise author.CheckError("Docker info --format failed: " + reason(joined))
    if not all(info.get(field) for field in ("Architecture", "OSType", "ServerVersion", "MemTotal", "NCPU")):
        raise author.CheckError(
            f"Docker info --format failed: Docker at {endpoint} returned incomplete daemon information.")
    architecture = {"aarch64": "arm64", "x86_64": "amd64"}.get(info["Architecture"], info["Architecture"])
    target = env["requirements"]["architecture"]
    if isinstance(target, list):
        platform = os.environ.get("DOCKER_DEFAULT_PLATFORM", "linux/" + architecture)
        if platform not in ["linux/" + value for value in target]:
            raise ValueError(f"Requested Docker platform {platform} is not among {target}.")
        target = platform.split("/")[1]
        # Resolve the selected target once for builds, execution and retained evidence.
        env["requirements"]["architecture"] = target
    return {"backend": "docker", "os": info["OSType"], "architecture": target,
            "daemon_architecture": architecture, "execution_mode": "native" if architecture == target else "emulated",
            "engine_version": info["ServerVersion"], "capabilities": CAPABILITIES,
            "memory_mib": info["MemTotal"] // MIB, "cpus": info["NCPU"],
            "local_free_disk_mib": shutil.disk_usage(output).free // MIB,
            "draft_execution_supported": True,
            "limits": env["limits"], "scratch_quota_enforced": False}


def score(author, engine, image, policy, candidate, stage, env):
    if not candidate.exists():
        return {"status": "invalid", "reason": "candidate_missing"}
    if not candidate.is_dir() or candidate.is_symlink():
        return {"status": "invalid", "reason": "candidate_file_policy"}
    try:
        files = author.source_files(candidate)
    except ValueError:
        return {"status": "invalid", "reason": "candidate_file_policy"}
    except OSError as error:
        if error.errno == errno.ELOOP:
            return {"status": "invalid", "reason": "candidate_file_policy"}
        raise
    if (len(files) > 2000 or sum(len(v[0]) for v in files.values()) > 64 * MIB
            or any(len(v[0]) > 8 * MIB for v in files.values())):
        return {"status": "invalid", "reason": "candidate_size_limit"}
    frozen = stage / "candidate"
    author.copy_files(files, frozen)
    for path in [frozen, *frozen.rglob("*")]:
        path.chmod(0o555 if path.is_dir() else 0o444)
    work, output, sealed = (author.writable(stage / n) for n in ("work", "output", "input"))
    try:
        status, _ = engine.run(image, policy["build"], [(frozen, "/candidate", False), (work, "/work", True)], "/work")
    except CandidateLimit as error:
        return {"status": "invalid", "reason": str(error)}
    if status in (125, 126, 127):
        raise ValueError(f"Candidate preparation infrastructure failed (exit {status}). "
                         "Check the adapter's toolchain and executable availability; this is not candidate rejection.")
    if status:
        return {"status": "invalid", "reason": "candidate_build_failed", "exit_code": status}
    path = work / "submission"
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        if error.errno in (errno.ENOENT, errno.ELOOP):
            return {"status": "invalid", "reason": "candidate_artifact_missing_or_linked"}
        raise
    with os.fdopen(fd, "rb") as source, (sealed / "submission").open("xb") as target:
        info = os.fstat(source.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > env["artifact"]["max_bytes"]:
            return {"status": "invalid", "reason": "candidate_artifact_limit"}
        total = 0
        while chunk := source.read(MIB):
            total += len(chunk)
            if total > env["artifact"]["max_bytes"]:
                return {"status": "invalid", "reason": "candidate_artifact_limit"}
            target.write(chunk)
    (sealed / "submission").chmod(0o444)
    mounts = [(sealed, "/input", False), (output, "/output", True)]
    if env.get("protected_stages"):
        from protected_stages import Broker
        with Broker(author, engine, image, stage / "protected", sealed, output) as broker:
            status, log = engine.run(image, policy["score"], mounts + broker.mounts, "/output",
                                     broker.environment, user="20001:20001")
        if broker.failure:
            raise ValueError("Protected-stage infrastructure failed: " + broker.failure)
    else:
        status, log = engine.run(image, policy["score"], mounts, "/output", user="20001:20001")
    if status:
        message = f"Trusted scorer failed (exit {status}); this is not candidate rejection."
        raise ValueError((message + "\n" + log[-4000:]).rstrip())
    result = author.json_read(output / "result.json")
    if not isinstance(result, dict) or result.keys() - {"status", "score", "reason", "metrics"}:
        raise ValueError("Invalid evaluator result schema.")
    author.expectation({k: v for k, v in result.items() if k in ("status", "score")})
    if result["status"] == "evaluated":
        if result["score"] > 2**53 - 1:
            raise ValueError("Score exceeds the exact integer range supported by the current consumer (2^53-1).")
        if env["score"]["kind"] == "integer" and type(result["score"]) is not int:
            raise ValueError("Evaluator must return an integer score, without float conversion.")
    if "reason" in result and (not isinstance(result["reason"], str) or len(result["reason"]) > 4096):
        raise ValueError("Evaluator reason must be a bounded string.")
    if "metrics" in result and not isinstance(result["metrics"], dict):
        raise ValueError("Evaluator metrics must be an object.")
    return result


def validate_target_architecture(target, runtime, local_only, prepared):
    if target is not None and (
            target not in ("arm64", "amd64") or runtime != "docker" or not local_only or prepared):
        raise ValueError("--target-architecture requires --runtime docker --local-only without --prepared "
                         "and an arm64 or amd64 target.")


def check(author, folder, output, *, runtime="selected", manager="http://127.0.0.1:8000", config=None, cache=None,
          prepared=None, local_only=False, target_architecture=None):
    if output.exists():
        raise ValueError("Output directory exists. Choose a new directory to preserve previous evidence.")
    if output.resolve().is_relative_to(folder.resolve()):
        raise ValueError("Keep check output outside the problem source.")
    output.mkdir(parents=True)
    report = {"version": 2, "kind": "problem-check", "passed": False, "attested": False,
              "source_sha256": None, "tools_sha256": delivery.tools_hash(),
              "compatibility": {"passed": False}, "repeatability": {"passed": False},
              "checks": [], "files": {}, "verification_gaps": [], "local_only": local_only,
              "target_architecture": target_architecture}
    engine = None
    try:
        if local_only and (prepared or runtime != "docker"):
            raise ValueError("Local source checks require --runtime docker and no --prepared package.")
        validate_target_architecture(target_architecture, runtime, local_only, prepared)
        definition, checks, files = author.validate(folder)
        # Record the inspected source before validating optional execution facilities.
        # An unfinished adapter still needs an identifiable, useful failure report.
        report.update(problem_id=definition["id"], release=definition["release"],
                      source_sha256=author.digest(files))
        environment_file = folder / "environment.json"
        if environment_file.exists():
            declared = author.json_read(environment_file)
            gaps = declared.get("verification_gaps") if isinstance(declared, dict) else None
            if isinstance(gaps, list) and len(gaps) <= 100 and all(
                    isinstance(gap, str) and 0 < len(gap) <= 4096 for gap in gaps):
                report["verification_gaps"] = gaps
        env = environment(folder, author)
        if target_architecture:
            env["requirements"]["architecture"] = target_architecture
        if cache and cache.resolve().is_relative_to(folder.resolve()):
            raise ValueError("Keep the dependency cache outside the problem source.")
        report.update(problem_id=definition["id"], release=definition["release"], source_sha256=author.digest(files),
                      environment=env, verification_gaps=env["verification_gaps"])
        if env.get("protected_stages"):
            report["verification_gaps"] = [*env["verification_gaps"],
                "Protected stages are qualified only in the local Docker authoring backend; "
                "the current signed Mac v1 runtime does not implement this interface."]
        actual = (selected_runtime(author, manager, config) if runtime == "selected"
                  else docker_runtime(author, env, output))
        report["runtime"] = actual
        print("Runtime: " + json.dumps(actual), flush=True)
        issues = compatibility(env, actual)
        if not local_only and env["requirements"]["architecture"] != "arm64":
            issues.append("The current openrsi-problem-v1 publisher/VM supports Linux ARM64 packages only.")
        if definition["evaluator"].get("research"):
            issues.append("Interactive evaluation is not exercised by this offline checker. "
                          "It requires a runtime with an interactive authoring-check capability.")
        if any(case["name"] == "missing-candidate" for case in checks["tests"]):
            issues.append("The test name missing-candidate is reserved for the built-in absent-directory check.")
        report["compatibility"] = {"passed": not issues, "issues": issues}
        if issues:
            report["failure_kind"] = "unsupported_runtime"
            raise ValueError("\n".join(issues))
        engine = DockerChecks(author, env, output)
        with docker_scratch("openrsi-check-", lambda: engine) as stage:
            snapshot = stage / "source"
            author.copy_files(files, snapshot)
            if (snapshot / ".openrsi-downloads").exists():
                raise ValueError(".openrsi-downloads is reserved for prepared dependencies.")
            reference = checks["reference"]
            if local_only:
                images = local_execution.build(author, engine, snapshot, checks, cache=cache)
                evaluator, reference_image = images["evaluator"], images["reference"]
                report["local_images"] = images
                manifest = {**definition, "evaluator": {**definition["evaluator"], "image": evaluator}}
            elif prepared:
                manifest, previous = delivery.verified_delivery(prepared, folder, author)
                for name in ("package.tar", "manifest.json", "reference.tar.gz", "dependencies.tar.gz"):
                    if name in previous["files"]:
                        shutil.copyfile(prepared / name, output / name)
                report["dependencies"] = previous.get("dependencies")
            else:
                if env["dependencies"]:
                    dep = env["dependencies"]
                    downloads(dep, cache or author.ROOT / "local/dependency-cache", snapshot / ".openrsi-downloads",
                              env["requirements"]["architecture"])
                    dep_id = engine.build(snapshot, dep["dockerfile"], dependency=True)
                    # Use an immutable image identity; no candidate can see a Docker socket or mutate it.
                    engine.dependencies = engine.tags[-1]
                    exported = delivery.export_image(dep_id, output / "dependencies.tar.gz")
                    report["dependencies"] = {"recipe_sha256": digest(dep), "identities": dep["identities"],
                                              "built_image": dep_id, "exported_image": exported}
                evaluator = engine.build(snapshot, checks["dockerfile"])
                reference_image = engine.build(snapshot / reference["path"],
                                               author.json_read(snapshot / reference["path"] / "harness.json")["execution"]["dockerfile"])
                delivery.export_image(reference_image, output / "reference.tar.gz")
                manifest = delivery.prepare(author, snapshot, definition, evaluator, output)
            if not local_only:
                # Publication checks still test the exact exported payload.
                package = stage / "package"
                manifest = delivery.extract(output, package, author)
                evaluator = engine.load(package / "evaluator.tar.gz", manifest["evaluator"]["image"])
                reference_config = delivery.exported_image_id(output / "reference.tar.gz")
                reference_image = engine.load(output / "reference.tar.gz", reference_config)
                actual.update(loaded_evaluator_image=evaluator, loaded_reference_image=reference_image)
                report["payload_sha256"] = manifest["archive"]["sha256"]
                shutil.rmtree(snapshot / "content")
                (snapshot / "content").mkdir()
                for name in ("problem", "workspace"):
                    if (package / name).is_dir():
                        shutil.copytree(package / name, snapshot / "content" / name)
            actual.update(evaluator_image=manifest["evaluator"]["image"],
                          reference_image=reference_image if local_only else reference_config)
            missing = stage / ("absent-" + uuid.uuid4().hex)
            cases = checks["tests"] + [{"name": "missing-candidate", "candidate": missing, "expected": {"status": "invalid"}}]
            for case in [*cases, {"name": "reference-harness", "expected": reference["expected"]}]:
                attempts = []
                for repeat in range(2):
                    local_execution.progress(author, output, "Testing evaluator",
                                             f"{case['name']} · attempt {repeat + 1}/2")
                    trial = stage / case["name"] / str(repeat)
                    if case["name"] == "reference-harness":
                        # Each repetition reruns the reference harness from a fresh initial workspace.
                        class ReferenceEngine:
                            seconds = env["limits"]["harness"]["timeout_seconds"]
                            build = lambda self, *_: reference_image
                            run = engine.run
                        candidate, _, _ = author.reference_candidate(ReferenceEngine(), snapshot, definition, reference, trial)
                    else:
                        candidate = snapshot / case["candidate"]
                    attempts.append(score(author, engine, evaluator, definition["evaluator"],
                                          candidate, trial / "evaluate", env))
                passed = attempts[0] == attempts[1] and all(attempts[0].get(k) == v for k, v in case["expected"].items())
                report["checks"].append({"name": case["name"], "passed": passed, "attempts": attempts})
            report["repeatability"] = {"passed": all(c["attempts"][0] == c["attempts"][1] for c in report["checks"]),
                                       "repetitions": 2, "scope": "fixtures and fresh reference harness"}
            report["passed"] = all(c["passed"] for c in report["checks"])
            if not report["repeatability"]["passed"]:
                report["failure_kind"] = "repeatability_mismatch"
                report["error"] = "A fixture or reference result changed between repetitions."
            elif not report["passed"]:
                report["failure_kind"] = "expectation_mismatch"
                report["error"] = "A fixture or reference result differs from its expectation."
            report["qualification"] = "Docker development execution only; the selected Mac VM was not exercised."
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report["passed"] = False
        report.setdefault("failure_kind", "infrastructure_failure")
        report["error"] = str(error)
    finally:
        if engine:
            try:
                engine.close()
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                report["cleanup_error"] = str(error)
                if report["passed"]:
                    report.update(passed=False, failure_kind="cleanup_failure", error=str(error))
        try:
            if report["source_sha256"] and author.digest(author.source_files(folder)) != report["source_sha256"]:
                report.update(passed=False, failure_kind="source_changed", error="Source changed during check; rerun.")
            if delivery.tools_hash() != report["tools_sha256"]:
                report.update(passed=False, failure_kind="tools_changed", error="Authoring tools changed during check; rerun.")
            for name in ("package.tar", "manifest.json", "reference.tar.gz", "dependencies.tar.gz"):
                if (output / name).is_file():
                    report["files"][name] = delivery.file_hash(output / name)
            report["stage_evidence"] = [
                {"path": path.relative_to(output).as_posix(), "sha256": delivery.file_hash(path)}
                for path in sorted((output / "logs").glob("protected-*.json"))]
        except (OSError, ValueError) as error:
            report.update(passed=False, failure_kind="evidence_failure", error=str(error))
        report["publication_ready"] = not local_only and report["passed"] and not report["verification_gaps"]
        local_execution.progress(author, output, "Checks passed" if report["passed"] else "Checks failed",
                                 report.get("error", ""))
        author.write_json(output / "report.json", report)
    return report
