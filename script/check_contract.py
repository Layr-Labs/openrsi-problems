"""Versioned authoring requirements, separate from the signed execution manifest."""
from copy import deepcopy
from datetime import datetime, timezone
import hashlib
import gzip
import json
import math
import re
from pathlib import Path
from urllib.parse import urlsplit
import urllib.request
import zlib

HASH = re.compile(r"[0-9a-f]{64}\Z")
IMAGE = re.compile(r"[a-zA-Z0-9./_:-]+@sha256:[0-9a-f]{64}\Z")
UTC_TIMESTAMP = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z\Z")
COMPONENT_ID = re.compile(r"[a-z][a-z0-9_.-]{0,63}\Z")
LABEL_IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
STARTING_CODE_TYPES = (
    "blank_scaffold_v1",
    "checkpoint_skywalk_sanitized_v1",
    "checkpoint_era2_sanitized_v1",
    "checkpoint_post_c3b_sketch_v1",
)
ELIGIBILITY_TIERS = ("Tier A-Immutable", "Tier A-Alias", "Tier B-low", "Tier B-high")
BASE_CAPABILITIES = ["offline-v1", "two-stage-data-v1", "initial-workspace-v1"]
CAPABILITIES = [*BASE_CAPABILITIES, "isolated-candidate-subprocess-v1"]
MIB = 1024**2
# Hosted runtime declarations are partial: omitted fields keep the problem's
# current hosted values (see hosted_workspace and contract_workspace). These
# values are only used to check a declaration against its VM tier.
DEFAULT_STORAGE_MIB = 10240
SYSTEM_OVERHEAD_MIB = 2048
RUNTIME_FIELDS = {
    "workspace": (("cpus", 1, 1024), ("memory_mib", 64, 1048576), ("storage_mib", 256, 1048576)),
    "evaluation": (("max_parallel_evaluations", 1, 64), ("max_parallel_model_requests", 1, 64)),
}
# Every instance type the verifier may select for a tier provides at least this
# envelope. verifier-dev keeps an identical table and restricts its instance lists
# to types that meet it.
VM_TIER_ENVELOPES = {
    "standard": {"max_cpus": 4, "max_memory_mib": 8192},
    "large": {"max_cpus": 8, "max_memory_mib": 32768},
    "compute-large": {"max_cpus": 32, "max_memory_mib": 65536},
    "memory-large": {"max_cpus": 32, "max_memory_mib": 262144},
}
# Legacy release contracts run one shared Dungeness dev-scorer container
# (mem_limit = resources.verifier.memory_mb) that serves every evaluation slot.
# Each value is that sidecar's own per-slot physical budget, keyed by the
# contract's dungeness.verifier; tests pin it to the sidecar source default.
# The container must also hold the sidecar's fixed overhead.
SHARED_EVALUATOR_SLOT_MEMORY_MIB = {"ecdsa-fail/benchmark-sh": 2048}
SHARED_EVALUATOR_OVERHEAD_MIB = 512
# Matches hosted research-track bounds.
TRACK_MAX_SECONDS = 21600
TRACK_MAX_MODEL_CREDITS = 200
TRACK_MAX_DEV_EVALUATIONS = 10000


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def fields(value, required, optional=()):
    if not isinstance(value, dict) or not set(required) <= value.keys() or value.keys() - set(required) - set(optional):
        raise ValueError(f"Expected fields {', '.join(required)}; optional: {', '.join(optional)}.")


def integer(value, low, high, name):
    if type(value) is not int or not low <= value <= high:
        raise ValueError(f"{name} must be an integer from {low} to {high}.")
    return value


def strings(value, maximum=100):
    if (not isinstance(value, list) or len(value) > maximum
            or any(not isinstance(v, str) or not v or len(v) > 4096 for v in value)):
        raise ValueError("Expected a bounded list of nonempty strings.")


def architectures(value):
    if (not isinstance(value, list) or not 1 <= len(value) <= 2
            or any(v not in ("arm64", "amd64") for v in value)
            or len(set(value)) != len(value)):
        raise ValueError("Architectures must be a unique list of arm64 and/or amd64.")
    return value


def dependency_downloads(recipe, folder):
    """Expand inert, source-controlled manifests; never execute a download recipe."""
    entries = recipe["downloads"]
    if not isinstance(entries, list) or len(entries) > 100:
        raise ValueError("Supply at most 100 downloads or checksum manifests.")
    expanded = []
    for item in entries:
        if isinstance(item, dict) and "manifest" in item:
            fields(item, ["manifest"])
            name = item["manifest"]
            if (not isinstance(name, str) or not name.endswith(".json.gz") or len(name) > 4096
                    or any(c in name for c in "\\\0\n\r,")
                    or Path(name).is_absolute() or any(p in ("", ".", "..") for p in name.split("/"))):
                raise ValueError("Dependency manifest must be a relative .json.gz source file.")
            path = folder / name
            if path.is_symlink() or not path.resolve().is_relative_to(folder.resolve()):
                raise ValueError("Dependency manifest must remain inside the source.")
            try:
                with gzip.open(path, "rb") as stream:
                    data = stream.read(8 * MIB + 1)
                if len(data) > 8 * MIB:
                    raise ValueError("exceeds 8 MiB uncompressed")
                nested = json.loads(data)
            except (OSError, EOFError, ValueError, zlib.error) as error:
                raise ValueError(f"Invalid dependency manifest {name}: {error}") from error
            if not isinstance(nested, list):
                raise ValueError("Dependency manifest must contain a list of downloads.")
            expanded.extend(nested)
        else:
            expanded.append(item)
        if len(expanded) > 20000:
            raise ValueError("Supply at most 20000 expanded dependency downloads.")
    paths = []
    for item in expanded:
        fields(item, ["path", "url", "sha256"], ["architectures"])
        name = item["path"]
        if (not isinstance(name, str) or not name or len(name) > 4096
                or any(c in name for c in "\\\0\n\r,")
                or Path(name).is_absolute() or any(p in ("", ".", "..") for p in name.split("/"))):
            raise ValueError("Invalid dependency download path.")
        paths.append(name)
        if not isinstance(item["url"], str):
            raise ValueError("Dependencies require HTTPS URL strings.")
        url = urlsplit(item["url"])
        if (url.scheme != "https" or not url.hostname or url.username or url.password or url.fragment
                or not isinstance(item["sha256"], str) or not HASH.fullmatch(item["sha256"])):
            raise ValueError("Dependencies require HTTPS URLs without credentials and SHA-256 digests.")
        if "architectures" in item:
            architectures(item["architectures"])
    seen = set(paths)
    if len(seen) != len(paths) or any(
            parent.as_posix() in seen for name in paths for parent in Path(name).parents):
        raise ValueError("Dependency download paths overlap.")
    return expanded


def evaluation_slot_memory_mib(limits, protected_stages):
    if protected_stages:
        return limits["scorer"]["memory_mib"] + max(stage["limits"]["memory_mib"] for stage in protected_stages.values())
    return max(limits["candidate"]["memory_mib"], limits["scorer"]["memory_mib"])


def evaluation_slot_cpus(limits, protected_stages):
    if protected_stages:
        return limits["scorer"]["cpus"] + max(stage["limits"]["cpus"] for stage in protected_stages.values())
    return max(limits["candidate"]["cpus"], limits["scorer"]["cpus"])


def declared_runtime(raw):
    """Validate a hosted runtime declaration and return only its declared fields.

    Nothing is filled in: omitted fields keep the problem's current hosted values.
    """
    if not isinstance(raw, dict) or not raw:
        raise ValueError("runtime must be a nonempty object when declared.")
    fields(raw, [], ["workspace", "evaluation", "vm_tier"])
    declared = {}
    for section, bounds in RUNTIME_FIELDS.items():
        if section not in raw:
            continue
        value = raw[section]
        if not isinstance(value, dict) or not value:
            raise ValueError(f"runtime.{section} must be a nonempty object when declared.")
        fields(value, [], [key for key, _, _ in bounds])
        for key, low, high in bounds:
            if key in value:
                integer(value[key], low, high, f"runtime.{section}.{key}")
        declared[section] = dict(value)
    if "vm_tier" in raw:
        if not isinstance(raw["vm_tier"], str) or raw["vm_tier"] not in VM_TIER_ENVELOPES:
            raise ValueError(f"runtime.vm_tier must be one of: {', '.join(VM_TIER_ENVELOPES)}.")
        declared["vm_tier"] = raw["vm_tier"]
    return declared


def merge_runtime(base, override):
    """Deep-merge declared runtimes per section; override fields win."""
    if base is None or override is None:
        return deepcopy(override if base is None else base)
    merged = deepcopy(base)
    for key, value in override.items():
        merged[key] = {**merged.get(key, {}), **value} if key in RUNTIME_FIELDS else value
    return merged


def hosted_workspace(limits):
    """A package problem's current hosted workspace is its harness stage limit."""
    return {"cpus": limits["harness"]["cpus"], "memory_mib": limits["harness"]["memory_mib"],
            "storage_mib": DEFAULT_STORAGE_MIB}


def per_slot_evaluator(limits, protected_stages):
    """Package problems start separate evaluator containers for each slot."""
    return {"shared": False, "memory_mib": evaluation_slot_memory_mib(limits, protected_stages),
            "cpus": evaluation_slot_cpus(limits, protected_stages)}


def _positive(value):
    return type(value) is int and value > 0


def contract_workspace(contract):
    """A legacy contract's current hosted workspace is its Dungeness agent resources."""
    dungeness = contract.get("dungeness")
    resources = dungeness.get("resources") if isinstance(dungeness, dict) else None
    agent = resources.get("agent") if isinstance(resources, dict) else None
    if (not isinstance(agent, dict) or not _positive(agent.get("cpus")) or not _positive(agent.get("memory_mb"))
            or not _positive(agent.get("storage_mb", DEFAULT_STORAGE_MIB))):
        raise ValueError(f"{contract.get('id')}@{contract.get('release')} has no Dungeness agent "
                         "cpus/memory_mb to inherit; cannot size a hosted runtime for it.")
    return {"cpus": agent["cpus"], "memory_mib": agent["memory_mb"],
            "storage_mib": agent.get("storage_mb", DEFAULT_STORAGE_MIB)}


def shared_evaluator(contract):
    """Legacy contracts run one shared dev-scorer container for every slot."""
    dungeness = contract.get("dungeness")
    name = dungeness.get("verifier") if isinstance(dungeness, dict) else None
    resources = dungeness.get("resources") if isinstance(dungeness, dict) else None
    verifier = resources.get("verifier") if isinstance(resources, dict) else None
    label = f"{contract.get('id')}@{contract.get('release')}"
    if not isinstance(name, str) or name not in SHARED_EVALUATOR_SLOT_MEMORY_MIB:
        raise ValueError(f"{label} uses shared evaluator {name!r}, whose per-slot memory budget is unknown; "
                         "add it to SHARED_EVALUATOR_SLOT_MEMORY_MIB before declaring a hosted runtime.")
    if not isinstance(verifier, dict) or not _positive(verifier.get("memory_mb")) or not _positive(verifier.get("cpus")):
        raise ValueError(f"{label} has no Dungeness verifier memory_mb/cpus; cannot size its shared evaluator.")
    return {"shared": True, "name": name, "slot_memory_mib": SHARED_EVALUATOR_SLOT_MEMORY_MIB[name],
            "memory_mib": verifier["memory_mb"], "cpus": verifier["cpus"]}


def check_runtime_envelope(declared, workspace, evaluator):
    """Resolve declared fields over current hosted values and check the VM tier.

    `workspace` holds the problem's current hosted workspace values. `evaluator`
    is per_slot_evaluator(...) or shared_evaluator(...). Returns the resolved
    requirement; the declaration itself stays partial.
    """
    tier = declared.get("vm_tier", "standard")
    envelope = VM_TIER_ENVELOPES[tier]
    workspace = {**workspace, **declared.get("workspace", {})}
    slots = declared.get("evaluation", {}).get("max_parallel_evaluations", 1)
    if workspace["cpus"] > envelope["max_cpus"] or workspace["memory_mib"] > envelope["max_memory_mib"]:
        raise ValueError(
            f"runtime.vm_tier {tier!r} supports at most {envelope['max_cpus']} workspace cpus and "
            f"{envelope['max_memory_mib']} MiB workspace memory.")
    if evaluator["shared"]:
        name, guard = evaluator["name"], evaluator["slot_memory_mib"]
        container = slots * guard + SHARED_EVALUATOR_OVERHEAD_MIB
        if container > evaluator["memory_mib"]:
            raise ValueError(
                f"Shared evaluator {name!r} ({evaluator['memory_mib']} MiB container) cannot hold {slots} "
                f"evaluation slot(s) ({guard} MiB each) plus {SHARED_EVALUATOR_OVERHEAD_MIB} MiB overhead "
                f"({container} MiB required).")
        slot_memory, evaluation_cpus = guard, evaluator["cpus"]
        slot_text = f"in shared evaluator {name!r} ({guard} MiB each)"
        cpu_text = f"in shared evaluator {name!r} ({evaluation_cpus} cpus total"
    else:
        slot_memory, evaluation_cpus = evaluator["memory_mib"], slots * evaluator["cpus"]
        slot_text = f"({slot_memory} MiB each)"
        cpu_text = f"({evaluator['cpus']} cpus each"
    memory = workspace["memory_mib"] + slots * slot_memory + SYSTEM_OVERHEAD_MIB
    if memory > envelope["max_memory_mib"]:
        raise ValueError(
            f"runtime.vm_tier {tier!r} ({envelope['max_memory_mib']} MiB) cannot fit workspace "
            f"({workspace['memory_mib']} MiB) plus {slots} parallel evaluation slot(s) {slot_text} "
            f"and {SYSTEM_OVERHEAD_MIB} MiB system overhead ({memory} MiB total).")
    # One slot may share CPUs with the workspace; parallel slots need their own.
    cpus = workspace["cpus"] + evaluation_cpus if slots > 1 else max(workspace["cpus"], evaluation_cpus)
    if cpus > envelope["max_cpus"]:
        raise ValueError(
            f"runtime.vm_tier {tier!r} ({envelope['max_cpus']} vCPUs) cannot fit workspace "
            f"({workspace['cpus']} cpus) with {slots} parallel evaluation slot(s) "
            f"{cpu_text} = {cpus} cpus required).")
    return {"vm_tier": tier, "workspace": workspace, "max_parallel_evaluations": slots,
            "memory_mib": memory, "cpus": cpus}


def _matching_problem_dirs(roots, problem_ref, author, *, exclude):
    seen = set()
    matches = []
    for root in roots:
        if not root.is_dir():
            continue
        for def_path in sorted(root.glob("*/definition.json")):
            candidate = def_path.parent.resolve()
            if candidate in seen or candidate == exclude:
                continue
            seen.add(candidate)
            try:
                definition = author.json_read(def_path)
            except (OSError, ValueError):
                continue
            if (isinstance(definition, dict)
                    and definition.get("id") == problem_ref["id"]
                    and definition.get("release") == problem_ref["release"]):
                matches.append(candidate)
    return matches


def _search_scopes(resolved_folder, author):
    groups = ("problems", "beta", "examples")
    scopes = [[resolved_folder.parent, *(resolved_folder.parent.parent / group for group in groups)]]
    repo_root = getattr(author, "ROOT", None)
    if repo_root is not None:
        scopes.append([Path(repo_root) / group for group in groups])
    return scopes


def resolve_bound_release_contract(folder, problem_ref, author):
    """Find the legacy release contract (content/problem/releases/*.json) a track binds."""
    for roots in _search_scopes(Path(folder).resolve(), author):
        matches, seen = [], set()
        for root in roots:
            if not root.is_dir():
                continue
            for path in sorted(root.glob("*/content/problem/releases/*.json")):
                if path.resolve() in seen:
                    continue
                seen.add(path.resolve())
                try:
                    document = author.json_read(path)
                except (OSError, ValueError):
                    continue
                entries = document.get("problems") if isinstance(document, dict) else None
                matches.extend(entry for entry in (entries if isinstance(entries, list) else [])
                               if isinstance(entry, dict) and entry.get("id") == problem_ref["id"]
                               and entry.get("release") == problem_ref["release"])
        if len(matches) > 1:
            raise ValueError(f"Multiple release contracts match {problem_ref['id']}@{problem_ref['release']}.")
        if matches:
            return matches[0]
    return None


def contract_runtime(contract):
    """A legacy contract's own runtime declaration, read where the verifier reads it."""
    raw = contract.get("runtime")
    if raw is None and isinstance(contract.get("dungeness"), dict):
        raw = contract["dungeness"].get("runtime")
    return None if raw is None else declared_runtime(raw)


def resolve_bound_problem_env(folder, problem_ref, author, *, problem_dir=None):
    """Resolve the bound problem's environment.json for inherited runtime and slot validation."""
    if problem_dir is not None:
        candidate = Path(problem_dir).resolve()
        if not (candidate / "definition.json").is_file():
            raise ValueError(f"Bound problem directory is missing definition.json: {candidate}")
        definition = author.json_read(candidate / "definition.json")
        if (not isinstance(definition, dict)
                or definition.get("id") != problem_ref["id"]
                or definition.get("release") != problem_ref["release"]):
            found_id = definition.get("id") if isinstance(definition, dict) else None
            found_rel = definition.get("release") if isinstance(definition, dict) else None
            raise ValueError(
                f"Bound problem directory {candidate} declares {found_id}@{found_rel}, "
                f"not {problem_ref['id']}@{problem_ref['release']}.")
        return environment(candidate, author)

    resolved_folder = Path(folder).resolve()
    for roots in _search_scopes(resolved_folder, author):
        matches = _matching_problem_dirs(roots, problem_ref, author, exclude=resolved_folder)
        if len(matches) > 1:
            raise ValueError(
                f"Multiple problem directories match {problem_ref['id']}@{problem_ref['release']}; "
                "pass --problem-dir to disambiguate.")
        if len(matches) == 1:
            return environment(matches[0], author)
    return None


def _utc_timestamp(value, name):
    if not isinstance(value, str) or not UTC_TIMESTAMP.fullmatch(value):
        raise ValueError(f"{name} must be a strict UTC ISO-8601 timestamp (YYYY-MM-DDTHH:MM:SSZ).")
    try:
        return datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError as error:
        raise ValueError(f"{name} is not a valid UTC timestamp.") from error


def _validate_experiment(raw, author):
    fields(
        raw,
        ["id", "condition"],
        [
            "comparison_group",
            "comparison_group_key",
            "cutoff_id",
            "cutoff_utc",
            "starting_code_type",
            "kb_id",
            "kb_manifest_sha256",
            "preregistered_n",
        ],
    )
    for key in ("id", "condition"):
        if not isinstance(raw[key], str) or not LABEL_IDENTIFIER.fullmatch(raw[key]):
            raise ValueError(f"experiment.{key} must be a valid identifier.")
    for key in ("comparison_group", "comparison_group_key"):
        if key in raw:
            if not isinstance(raw[key], str) or not 0 < len(raw[key].encode()) <= 256:
                raise ValueError(f"experiment.{key} must be a nonempty string of at most 256 bytes.")
    for key in ("cutoff_id", "kb_id"):
        if key in raw:
            if not isinstance(raw[key], str) or not LABEL_IDENTIFIER.fullmatch(raw[key]):
                raise ValueError(f"experiment.{key} must be a valid identifier.")
    if "cutoff_utc" in raw:
        _utc_timestamp(raw["cutoff_utc"], "experiment.cutoff_utc")
    if "starting_code_type" in raw:
        if raw["starting_code_type"] not in STARTING_CODE_TYPES:
            raise ValueError(
                f"experiment.starting_code_type must be one of: {', '.join(STARTING_CODE_TYPES)}."
            )
    if "kb_manifest_sha256" in raw:
        if not isinstance(raw["kb_manifest_sha256"], str) or not HASH.fullmatch(raw["kb_manifest_sha256"]):
            raise ValueError("experiment.kb_manifest_sha256 must be a 64-character lowercase SHA-256 digest.")
    if "preregistered_n" in raw:
        integer(raw["preregistered_n"], 1, 1000, "experiment.preregistered_n")


def _validate_rewind(raw, author):
    fields(
        raw,
        ["cutoff_id", "cutoff_utc"],
        [
            "condition",
            "starting_code_type",
            "kb_id",
            "kb_manifest_sha256",
            "timeline_sha256",
            "cutoffs_sha256",
            "eligible_tiers",
            "attribution_gated",
        ],
    )
    for key in ("cutoff_id", "condition", "kb_id"):
        if key in raw:
            if not isinstance(raw[key], str) or not LABEL_IDENTIFIER.fullmatch(raw[key]):
                raise ValueError(f"rewind.{key} must be a valid identifier.")
    _utc_timestamp(raw["cutoff_utc"], "rewind.cutoff_utc")
    if "starting_code_type" in raw:
        if raw["starting_code_type"] not in STARTING_CODE_TYPES:
            raise ValueError(
                f"rewind.starting_code_type must be one of: {', '.join(STARTING_CODE_TYPES)}."
            )
    for key in ("kb_manifest_sha256", "timeline_sha256", "cutoffs_sha256"):
        if key in raw:
            if not isinstance(raw[key], str) or not HASH.fullmatch(raw[key]):
                raise ValueError(f"rewind.{key} must be a 64-character lowercase SHA-256 digest.")
    if "eligible_tiers" in raw:
        tiers = raw["eligible_tiers"]
        if (not isinstance(tiers, list) or not tiers
                or any(not isinstance(t, str) or t not in ELIGIBILITY_TIERS for t in tiers)
                or len(set(tiers)) != len(tiers)):
            raise ValueError(
                f"rewind.eligible_tiers must be a nonempty unique list from: {', '.join(ELIGIBILITY_TIERS)}."
            )
    if "attribution_gated" in raw and type(raw["attribution_gated"]) is not bool:
        raise ValueError("rewind.attribution_gated must be a boolean.")


def _validate_score_components(raw):
    if not isinstance(raw, list) or not 1 <= len(raw) <= 16:
        raise ValueError("score.components must be a list of 1 to 16 component definitions.")
    seen = set()
    for component in raw:
        fields(component, ["id", "kind", "direction"], ["name", "unit"])
        cid = component["id"]
        if not isinstance(cid, str) or not COMPONENT_ID.fullmatch(cid) or cid in seen:
            raise ValueError("score.components entries require unique lowercase ids.")
        seen.add(cid)
        if component["kind"] not in ("number", "integer") or component["direction"] not in ("minimize", "maximize"):
            raise ValueError("score.components entries require integer/number kind and minimize/maximize direction.")
        for key in ("name", "unit"):
            if key in component and (not isinstance(component[key], str) or len(component[key]) > 512):
                raise ValueError(f"score.components.{key} must be a string of at most 512 characters.")


def _validate_pass_rule_error_caps(raw, prefix):
    m_shots = integer(raw["m_shots"], 1, 10**9, f"{prefix}.m_shots")
    k_max = integer(raw["k_max"], 0, m_shots - 1, f"{prefix}.k_max")
    if "m_dev" in raw or "dev_k_max" in raw:
        if "m_dev" not in raw or "dev_k_max" not in raw:
            raise ValueError(f"{prefix} must declare both m_dev and dev_k_max together.")
        m_dev = integer(raw["m_dev"], 1, 10**7, f"{prefix}.m_dev")
        integer(raw["dev_k_max"], 0, m_dev - 1, f"{prefix}.dev_k_max")
    if "op_count_fallback" in raw:
        fb = raw["op_count_fallback"]
        fields(fb, ["min_ops_exclusive", "m_shots", "k_max"])
        integer(fb["min_ops_exclusive"], 1, 10**12, f"{prefix}.op_count_fallback.min_ops_exclusive")
        fb_m = integer(fb["m_shots"], 1, 10**9, f"{prefix}.op_count_fallback.m_shots")
        integer(fb["k_max"], 0, fb_m - 1, f"{prefix}.op_count_fallback.k_max")
    return m_shots, k_max


def _validate_pareto_vertices(raw, prefix):
    if not isinstance(raw, list) or not 1 <= len(raw) <= 64:
        raise ValueError(f"{prefix}.vertices must be a nonempty list of at most 64 vertices.")
    parsed = []
    seen_ids = set()
    for idx, vertex in enumerate(raw):
        fields(vertex, ["peak_qubits", "avg_toffoli", "exact_tie_allowed"],
               ["id", "label", "source_id", "derived"])
        q = integer(vertex["peak_qubits"], 1, 10**9, f"{prefix}.vertices[{idx}].peak_qubits")
        tof = integer(vertex["avg_toffoli"], 1, 10**15, f"{prefix}.vertices[{idx}].avg_toffoli")
        if type(vertex["exact_tie_allowed"]) is not bool:
            raise ValueError(f"{prefix}.vertices[{idx}].exact_tie_allowed must be a boolean.")
        if "derived" in vertex and type(vertex["derived"]) is not bool:
            raise ValueError(f"{prefix}.vertices[{idx}].derived must be a boolean.")
        if "id" in vertex:
            vid = vertex["id"]
            if not isinstance(vid, str) or not vid.strip() or len(vid) > 64 or vid in seen_ids:
                raise ValueError(f"{prefix}.vertices[{idx}].id must be a unique nonempty string.")
            seen_ids.add(vid)
        for key in ("label", "source_id"):
            if key in vertex and (not isinstance(vertex[key], str) or not vertex[key].strip() or len(vertex[key]) > 256):
                raise ValueError(f"{prefix}.vertices[{idx}].{key} must be a nonempty bounded string.")
        parsed.append((q, tof))
    for i in range(len(parsed) - 1):
        q_a, tof_a = parsed[i]
        q_b, tof_b = parsed[i + 1]
        if not (q_a < q_b and tof_a > tof_b):
            raise ValueError(
                f"{prefix}.vertices must be strictly mutually non-dominated "
                "(peak_qubits strictly increasing and avg_toffoli strictly decreasing)."
            )


def _validate_score_pass_rule(raw):
    if not isinstance(raw, dict) or "kind" not in raw:
        raise ValueError("score.pass_rule must be an object declaring kind.")
    kind = raw["kind"]
    for key in ("require_zero_ancilla_failures", "require_zero_phase_failures"):
        if key in raw and type(raw[key]) is not bool:
            raise ValueError(f"score.pass_rule.{key} must be a boolean.")
    if kind == "pareto-hull-v1":
        fields(
            raw,
            ["kind", "vertices", "m_shots", "k_max"],
            [
                "m_dev",
                "dev_k_max",
                "metric_regime",
                "tie_rule",
                "require_zero_ancilla_failures",
                "require_zero_phase_failures",
                "op_count_fallback",
            ],
        )
        _validate_pass_rule_error_caps(raw, "score.pass_rule")
        _validate_pareto_vertices(raw["vertices"], "score.pass_rule")
    elif kind == "two-branch-hull-v1":
        fields(
            raw,
            ["kind", "branches"],
            ["metric_regime", "require_zero_ancilla_failures", "require_zero_phase_failures"],
        )
        branches = raw["branches"]
        if not isinstance(branches, list) or not 2 <= len(branches) <= 8:
            raise ValueError("score.pass_rule.branches must contain 2 to 8 branches.")
        seen = set()
        for idx, branch in enumerate(branches):
            bprefix = f"score.pass_rule.branches[{idx}]"
            fields(
                branch,
                ["branch_id", "vertices", "m_shots", "k_max"],
                [
                    "label",
                    "source_id",
                    "m_dev",
                    "dev_k_max",
                    "product_bound",
                    "attribution_gated_on_shell",
                    "op_count_fallback",
                ],
            )
            bid = branch["branch_id"]
            if not isinstance(bid, str) or not COMPONENT_ID.fullmatch(bid) or bid in seen:
                raise ValueError(f"{bprefix}.branch_id must be a unique lowercase identifier.")
            seen.add(bid)
            _validate_pass_rule_error_caps(branch, bprefix)
            _validate_pareto_vertices(branch["vertices"], bprefix)
            if "attribution_gated_on_shell" in branch and type(branch["attribution_gated_on_shell"]) is not bool:
                raise ValueError(f"{bprefix}.attribution_gated_on_shell must be a boolean.")
            if "product_bound" in branch:
                pb = branch["product_bound"]
                fields(pb, ["max_peak_qubits", "max_product_exclusive"])
                integer(pb["max_peak_qubits"], 1, 10**9, f"{bprefix}.product_bound.max_peak_qubits")
                integer(pb["max_product_exclusive"], 1, 10**18, f"{bprefix}.product_bound.max_product_exclusive")
    else:
        raise ValueError("score.pass_rule.kind must be 'pareto-hull-v1' or 'two-branch-hull-v1'.")


def research_track(folder, author, *, problem_env=None, problem_dir=None):
    """Validate an operator research-track policy (track.json) reusing a published problem."""
    if (folder / "definition.json").exists():
        raise ValueError("A research track directory must not also contain definition.json.")
    track = author.json_read(folder / "track.json")
    fields(
        track,
        ["schema_version", "kind", "id", "title", "description", "problem", "run_limits"],
        ["runtime", "experiment", "rewind"],
    )
    if type(track["schema_version"]) is not int or track["schema_version"] != 1:
        raise ValueError("track.json requires schema_version 1.")
    if track["kind"] != "research-track":
        raise ValueError("track.json kind must be 'research-track'.")
    if not isinstance(track["id"], str) or not author.IDENTIFIER.fullmatch(track["id"]):
        raise ValueError("Invalid track id.")
    for key, maximum in (("title", 512), ("description", 16384)):
        if not isinstance(track[key], str) or not 0 < len(track[key].encode()) <= maximum:
            raise ValueError(f"Invalid track {key}.")
    problem_ref = track["problem"]
    fields(problem_ref, ["id", "release", "contract_sha256"])
    for key in ("id", "release"):
        if not isinstance(problem_ref[key], str) or not author.IDENTIFIER.fullmatch(problem_ref[key]):
            raise ValueError(f"Invalid track problem.{key}.")
    if not isinstance(problem_ref["contract_sha256"], str) or not HASH.fullmatch(problem_ref["contract_sha256"]):
        raise ValueError("track problem.contract_sha256 must be a 64-character lowercase SHA-256 hex digest.")
    limits_ref = track["run_limits"]
    fields(limits_ref, ["max_seconds", "max_model_credits"], ["max_model_tokens", "max_dev_evaluations"])
    max_seconds = integer(limits_ref["max_seconds"], 1, TRACK_MAX_SECONDS, "run_limits.max_seconds")
    max_credits = limits_ref["max_model_credits"]
    # Same bounds the hosted runner applies when loading a track; bool is not a number here.
    if (type(max_credits) not in (int, float) or not math.isfinite(max_credits)
            or not 0 < max_credits <= TRACK_MAX_MODEL_CREDITS):
        raise ValueError("run_limits.max_model_credits must be a finite number greater than 0 "
                         f"and at most {TRACK_MAX_MODEL_CREDITS}.")
    run_limits = {"max_seconds": max_seconds, "max_model_credits": max_credits}
    if "max_model_tokens" in limits_ref:
        tokens = limits_ref["max_model_tokens"]
        if tokens is not None:
            integer(tokens, 1, 10**12, "run_limits.max_model_tokens")
        run_limits["max_model_tokens"] = tokens
    if "max_dev_evaluations" in limits_ref:
        max_dev = limits_ref["max_dev_evaluations"]
        if max_dev is not None:
            integer(max_dev, 1, TRACK_MAX_DEV_EVALUATIONS, "run_limits.max_dev_evaluations")
        run_limits["max_dev_evaluations"] = max_dev
    if "experiment" in track:
        _validate_experiment(track["experiment"], author)
    if "rewind" in track:
        _validate_rewind(track["rewind"], author)
    track_runtime = declared_runtime(track["runtime"]) if "runtime" in track else None
    # A prepared package may publish its exact, image-bound problem set
    # separately from the problem's authoring sources and legacy releases.
    repo = getattr(author, "ROOT", None)
    if repo is not None:
        pin = Path(repo) / "packages" / problem_ref["id"] / problem_ref["release"] / "problem-set.json"
        if pin.exists():
            entries = author.json_read(pin)
            if (not isinstance(entries, list) or len(entries) != 1 or not isinstance(entries[0], dict)
                    or entries[0].get("id") != problem_ref["id"]
                    or entries[0].get("release") != problem_ref["release"]
                    or digest(entries) != problem_ref["contract_sha256"]):
                raise ValueError("Track differs from the pinned package contract.")
    release_contract = None
    if problem_env is None:
        problem_env = resolve_bound_problem_env(folder, problem_ref, author, problem_dir=problem_dir)
        if problem_dir is None:
            release_contract = resolve_bound_release_contract(folder, problem_ref, author)
            if problem_env is not None and release_contract is not None:
                raise ValueError(
                    f"Both a problem package and a release contract match "
                    f"{problem_ref['id']}@{problem_ref['release']}; pass --problem-dir to disambiguate.")
    if release_contract is not None:
        # The verifier binds digest([contract]); legacy release contracts are
        # served verbatim, so this repository can check the pinned value.
        expected = digest([release_contract])
        if problem_ref["contract_sha256"] != expected:
            raise ValueError(
                f"Track {track['id']!r} pins contract_sha256 {problem_ref['contract_sha256']}, but release "
                f"contract {problem_ref['id']}@{problem_ref['release']} has digest {expected}.")
        runtime = merge_runtime(contract_runtime(release_contract), track_runtime)
        if runtime is not None:
            check_runtime_envelope(runtime, contract_workspace(release_contract), shared_evaluator(release_contract))
    elif problem_env is not None:
        # A package's served contract is built by the client from this source, so
        # its digest cannot be recomputed here. The verifier rejects a track whose
        # contract_sha256 matches no configured problem when it loads the track.
        runtime = merge_runtime(problem_env.get("runtime"), track_runtime)
        if runtime is not None:
            check_runtime_envelope(runtime, hosted_workspace(problem_env["limits"]),
                                   per_slot_evaluator(problem_env["limits"], problem_env["protected_stages"]))
    elif track_runtime is not None:
        raise ValueError(
            f"Track {track['id']!r} declares runtime overrides, but bound problem "
            f"{problem_ref['id']}@{problem_ref['release']} could not be resolved; "
            "pass --problem-dir PATH to validate inherited workspace and evaluation slot requirements.")
    else:
        runtime = None
    return {
        **track,
        "run_limits": run_limits,
        "runtime": runtime,
    }


def environment(folder, author):
    path = folder / "environment.json"
    value = author.json_read(path) if path.exists() else {"version": 1}
    fields(value, ["version"], ["requirements", "limits", "dependencies", "artifact", "score",
                               "verification_gaps", "protected_stages", "runtime"])
    if type(value["version"]) is not int or value["version"] != 1:
        raise ValueError("environment.json requires version 1.")
    requirement = value.get("requirements", {})
    fields(requirement, [], ["os", "architecture", "capabilities", "minimum_free_disk_mib"])
    requirement = {"os": "linux", "architecture": "arm64", "capabilities": BASE_CAPABILITIES,
                   "minimum_free_disk_mib": 1024, **requirement}
    target = requirement["architecture"]
    if isinstance(target, list):
        architectures(target)
    elif target not in ("arm64", "amd64"):
        raise ValueError("Declare Linux and an explicit arm64 or amd64 architecture.")
    if requirement["os"] != "linux":
        raise ValueError("Declare Linux.")
    strings(requirement["capabilities"])
    integer(requirement["minimum_free_disk_mib"], 1, 1024**2, "minimum_free_disk_mib")
    stages = value.get("limits", {})
    fields(stages, [], ["harness", "candidate", "scorer"])
    limits = {}
    for name in ("harness", "candidate", "scorer"):
        fields(stages.get(name, {}), [], ["memory_mib", "timeout_seconds", "cpus"])
        limit = {"memory_mib": 512, "timeout_seconds": 60, "cpus": 1, **stages.get(name, {})}
        integer(limit["memory_mib"], 64, 1048576, name + ".memory_mib")
        integer(limit["timeout_seconds"], 1, 86400, name + ".timeout_seconds")
        integer(limit["cpus"], 1, 1024, name + ".cpus")
        limits[name] = limit
    artifact = value.get("artifact", {})
    fields(artifact, [], ["format", "schema_version", "max_bytes"])
    artifact = {"format": "problem-defined data", "schema_version": "1", "max_bytes": 64 * MIB, **artifact}
    if any(not isinstance(artifact[k], str) or not 0 < len(artifact[k]) <= 512
           for k in ("format", "schema_version")):
        raise ValueError("Artifact format and schema_version must be nonempty strings.")
    integer(artifact["max_bytes"], 1, 8 * 1024**3, "artifact.max_bytes")
    score = value.get("score", {})
    fields(score, [], ["name", "unit", "kind", "direction", "components", "pass_rule"])
    score = {"name": "score", "unit": "", "kind": "number", "direction": "minimize", **score}
    if (score["kind"] not in ("number", "integer") or score["direction"] not in ("minimize", "maximize")
            or any(not isinstance(score[k], str) or len(score[k]) > 512 for k in ("name", "unit"))):
        raise ValueError("Score requires integer/number kind and minimize/maximize direction.")
    if "components" in score:
        _validate_score_components(score["components"])
    if "pass_rule" in score:
        _validate_score_pass_rule(score["pass_rule"])
    gaps = value.get("verification_gaps", [])
    strings(gaps)
    deps = value.get("dependencies")
    if deps is not None:
        fields(deps, ["dockerfile", "downloads", "identities"])
        if not (folder / author.relative(deps["dockerfile"])).is_file():
            raise ValueError("Dependency Dockerfile is missing.")
        if not isinstance(deps["identities"], dict) or len(deps["identities"]) > 100:
            raise ValueError("dependencies.identities must map names to pinned versions/revisions.")
        for key, item in deps["identities"].items():
            if not isinstance(key, str) or not isinstance(item, str) or not key or not item or len(item) > 512:
                raise ValueError("Dependency identities must be nonempty strings.")
        dependency_downloads(deps, folder)
    protected = value.get("protected_stages", {})
    if not isinstance(protected, dict) or len(protected) > 32:
        raise ValueError("protected_stages must map up to 32 stage names to fixed commands and limits.")
    if "isolated-candidate-subprocess-v1" in requirement["capabilities"] and not protected:
        raise ValueError("isolated-candidate-subprocess-v1 is available in the Docker checker. "
                         "Declare protected_stages in environment.json and use /run/openrsi-sdk/openrsi_stages.py "
                         "from the trusted scorer. See docs/protected-stages.md.")
    if protected and "isolated-candidate-subprocess-v1" not in requirement["capabilities"]:
        raise ValueError("protected_stages requires isolated-candidate-subprocess-v1.")
    prepared = {}
    for name, stage in protected.items():
        if not isinstance(name, str) or not re.fullmatch(r"[a-z][a-z0-9-]{0,63}", name):
            raise ValueError("Protected stage names must use lowercase letters, digits and hyphens.")
        fields(stage, ["command", "limits"], ["transfer_max_bytes", "transfer_max_files", "protocol"])
        author.command_args(stage["command"])
        fields(stage["limits"], ["memory_mib", "cpus", "timeout_seconds"], ["pids", "tmp_mib"])
        limit = {"pids": 128, "tmp_mib": 256, **stage["limits"]}
        for key, low, high in (("memory_mib", 64, 1048576), ("cpus", 1, 1024), ("timeout_seconds", 1, 86400),
                               ("pids", 16, 4096), ("tmp_mib", 1, 16384)):
            integer(limit[key], low, high, name + "." + key)
        protocol = stage.get("protocol", {})
        fields(protocol, [], ["max_message_bytes", "max_exchanges", "max_output_bytes"])
        protocol = {"max_message_bytes": 65536, "max_exchanges": 10000,
                    "max_output_bytes": 64 * MIB, **protocol}
        for key, low, high in (("max_message_bytes", 1024, 8 * MIB),
                               ("max_exchanges", 1, 1000000), ("max_output_bytes", 1024, 1024 * MIB)):
            integer(protocol[key], low, high, name + ".protocol." + key)
        prepared[name] = {**stage, "limits": limit, "protocol": protocol,
                         "transfer_max_bytes": integer(stage.get("transfer_max_bytes", 64 * MIB), 1, 8 * 1024**3, name + ".transfer_max_bytes"),
                         "transfer_max_files": integer(stage.get("transfer_max_files", 2000), 1, 50000, name + ".transfer_max_files")}
    runtime_cfg = None
    if value.get("runtime") is not None:
        runtime_cfg = declared_runtime(value["runtime"])
        check_runtime_envelope(runtime_cfg, hosted_workspace(limits), per_slot_evaluator(limits, prepared))
    return {"version": 1, "requirements": requirement, "limits": limits, "protected_stages": prepared,
            "artifact": artifact, "score": score, "dependencies": deps, "verification_gaps": gaps,
            "runtime": runtime_cfg}


def check_dockerfile(path, *, dependencies=False):
    """Permit pinned bases and previous stages; no network-capable remote ADD."""
    stages, count = set(), 0
    for line in path.read_text().splitlines():
        line = line.strip()
        if line.lower().startswith("add "):
            raise ValueError(f"{path.name}: use COPY; dependency downloads belong in environment.json.")
        if line.lower().startswith("# syntax="):
            raise ValueError(f"{path.name}: external Dockerfile frontends are not supported.")
        if line.lower().startswith("run ") and "--mount=" in line.lower():
            raise ValueError(f"{path.name}: build mounts are not supported; use the immutable dependency image.")
        if line.lower().startswith("copy ") and "--from=" in line.lower():
            source = next(v.split("=", 1)[1] for v in line.split() if v.lower().startswith("--from="))
            if source.lower() not in stages and not IMAGE.fullmatch(source):
                raise ValueError(f"{path.name}: COPY --from must use a previous named stage or a digest-pinned image.")
        if not line.lower().startswith("from "):
            continue
        parts = line.split()
        if len(parts) < 2 or parts[1].startswith("--"):
            raise ValueError(f"{path.name}: declare platform through the check command, not FROM.")
        image = parts[1]
        if not (IMAGE.fullmatch(image) or image == "scratch" or image.lower() in stages
                or (dependencies and image in ("${OPENRSI_DEPENDENCIES}", "$OPENRSI_DEPENDENCIES"))):
            raise ValueError(f"{path.name}: FROM must use a digest, a previous stage, or OPENRSI_DEPENDENCIES.")
        if len(parts) == 4 and parts[2].lower() == "as":
            stages.add(parts[3].lower())
        elif len(parts) != 2:
            raise ValueError(f"{path.name}: unsupported FROM syntax.")
        count += 1
    if not count:
        raise ValueError(f"{path.name}: no FROM instruction.")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError("Manager redirects are not permitted.")


def selected_runtime(author, manager, config=None):
    """Read existing manager metadata; never change its configuration or start a run."""
    if config:
        settings = author.json_read(Path(config).expanduser())
        assets = Path(settings["assets"])
        location = str(config)
    else:
        url = urlsplit(manager)
        if (url.scheme != "http" or url.hostname not in ("127.0.0.1", "localhost", "::1")
                or url.username or url.password or url.query or url.fragment or url.path not in ("", "/")):
            raise ValueError("--manager must be a loopback HTTP origin, e.g. http://127.0.0.1:8000.")
        try:
            from manager_client import Manager
            status = Manager(manager).request("/api/mac/runtime-update")
            if not status.get("assets"):
                raise ValueError("No runtime is selected in the manager. Complete System setup first.")
            assets = Path(status["assets"])
        except OSError as error:
            raise ValueError("Cannot read the selected runtime. Start the manager or pass --mac-config PATH.") from error
        location = manager
    if not assets.is_absolute():
        raise ValueError("Manager runtime assets must be an absolute local path.")
    manifest = author.json_read(assets / "manifest.json")
    # The v1 manifest has no authoring endpoint or architecture/capability contract.
    # Do not invent limits or infer architecture from the author's Mac.
    return {"backend": "mac-vm", "selection": location, "os": "linux",
            "architecture": manifest.get("architecture"), "execution_mode": "unknown",
            "image_digest": manifest.get("os_image_hash"), "runtime_digest": manifest.get("runtime_sha256"),
            "manifest_sha256": hashlib.sha256(author.read_file(assets / "manifest.json")).hexdigest(),
            "features": manifest.get("features", []), "capabilities": [],
            "scratch_bytes": manifest.get("scratch_bytes"),
            "draft_execution_supported": False}


def compatibility(env, runtime):
    issues = []
    required = env["requirements"]
    for key in ("os", "architecture"):
        allowed = required[key] if isinstance(required[key], list) else [required[key]]
        if runtime.get(key) not in allowed:
            issues.append(f"Requires {key}={required[key]}; selected runtime reports {runtime.get(key) or 'unknown'}.")
    for capability in required["capabilities"]:
        if capability not in runtime["capabilities"]:
            issues.append(f"Unsupported capability: {capability}. Available: {', '.join(runtime['capabilities']) or 'none advertised'}.")
    if runtime["backend"] == "mac-vm":
        issues.append("The selected Mac VM accepts publisher-signed packages only and has no unsigned-draft check endpoint. "
                      "Use --runtime docker for development checks; qualification on this VM requires a supported "
                      "draft-execution interface or an operator-published test release. No VM run was started.")
    else:
        for name, limit in env["limits"].items():
            for key, capacity in (("memory_mib", runtime["memory_mib"]), ("cpus", runtime["cpus"])):
                if limit[key] > capacity:
                    issues.append(f"{name} requests {limit[key]} {key}; Docker has {capacity}.")
        for name, stage in env.get("protected_stages", {}).items():
            for key, capacity in (("memory_mib", runtime["memory_mib"]), ("cpus", runtime["cpus"])):
                combined = stage["limits"][key] + env["limits"]["scorer"][key]
                if combined > capacity:
                    issues.append(f"Protected stage {name} plus the live scorer requests {combined} {key}; "
                                  f"Docker has {capacity}.")
        if required["minimum_free_disk_mib"] > runtime["local_free_disk_mib"]:
            issues.append(f"Requires {required['minimum_free_disk_mib']} MiB free staging space; "
                          f"{runtime['local_free_disk_mib']} MiB available.")
    return issues
