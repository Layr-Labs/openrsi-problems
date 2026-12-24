#!/usr/bin/env python3
"""Standardized Model Cutoff Registry & Structural Temporal Gate (closed API + open weights).

Mirrors actively maintained open-source foundations:
- anomalyco/models.dev (MIT): verbatim `$0` metadata fields (`id`, `name`, `family`,
  `open_weights`, `knowledge`, `release_date`, `last_updated`)
- Epoch AI flat provenance + HuggingFace Hub API: per-shard `.safetensors` LFS commit
  timestamp (`weights_last_commit_utc`) as immutable freeze proof for open weights
- microsoft/SWE-bench-Live & SWE-rebench (MIT): structural temporal decoupling
  (`release_date < cutoff`) with an explicit `straddling_release` bucket when a closed
  model's SFT/RL post-training window crosses the cutoff date

Matches `openrsi-space`'s `openrsi_space.contracts.model_cutoffs` 100% field-for-field.

Usage:
  python3 tools/model_cutoffs.py sync --out rewind-mvp/models-cutoffs.json
  python3 tools/model_cutoffs.py check --registry rewind-mvp/models-cutoffs.json --cutoff 2026-05-29
"""
from __future__ import annotations

import argparse
import calendar
from datetime import date, datetime, timezone
import json
from pathlib import Path
import re
from typing import Any, Callable
import urllib.error
import urllib.parse
import urllib.request

MODELS_DEV_API_URL = "https://models.dev/api.json"
HF_API_BASE = "https://huggingface.co/api/models"

# Balanced 16-model starter roster (10 closed-source frontier APIs + 6 open-weight models).
DEFAULT_MODEL_SPECS: list[dict[str, Any]] = [
    {"provider": "anthropic", "model": "claude-opus-4-5-20251101", "hf_repo": None},
    {"provider": "openai", "model": "gpt-5.5", "hf_repo": None},
    {"provider": "anthropic", "model": "claude-opus-4-8", "hf_repo": None},
    {"provider": "xai", "model": "grok-4.5", "hf_repo": None},
    {"provider": "openai", "model": "gpt-6-astra", "hf_repo": None},
    {"provider": "anthropic", "model": "claude-opus-5-5", "hf_repo": None},
    {"provider": "anthropic", "model": "claude-fable-5-2", "hf_repo": None},
    {"provider": "google", "model": "gemini-4-neon", "hf_repo": None},
    {"provider": "openai", "model": "gpt-6.3-astra", "hf_repo": None},
    {"provider": "anthropic", "model": "claude-opus-5-6", "hf_repo": None},
    {"provider": "openrouter", "model": "deepseek/deepseek-v3.2", "hf_repo": "deepseek-ai/DeepSeek-V3.2"},
    {"provider": "openrouter", "model": "qwen/qwen3.5-122b-a10b", "hf_repo": "Qwen/Qwen3.5-122B-A10B"},
    {"provider": "openrouter", "model": "z-ai/glm-5.1", "hf_repo": "zai-org/GLM-5.1"},
    {"provider": "openrouter", "model": "moonshotai/kimi-k2.6", "hf_repo": "moonshotai/Kimi-K2.6"},
    {"provider": "openrouter", "model": "moonshotai/kimi-k3", "hf_repo": "moonshotai/Kimi-K3"},
    {
        "provider": "openrouter",
        "model": "deepseek/deepseek-v4-pro-0813",
        "hf_repo": "deepseek-ai/DeepSeek-V4-Pro-0813",
        "snapshot_pinned": True,
    },
]

_DATE_RE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")
_MONTH_RE = re.compile(r"[0-9]{4}-[0-9]{2}")
_UTC_RE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?Z")
_SNAPSHOT_TOKEN_RE = re.compile(
    r"(?:^|(?<=[-_@]))(?:"
    r"(?P<ymd>[0-9]{4}-[0-9]{2}-[0-9]{2})"
    r"|(?P<ymd8>[0-9]{8})"
    r"|(?P<md>[0-9]{2}-[0-9]{2})"
    r"|(?P<yymm>[0-9]{4})"
    r")(?=$|[-_:@])"
)
_LINK_ENTRY_RE = re.compile(r"<([^>]+)>\s*((?:;\s*[^,<>]*)*)")
_LINK_REL_RE = re.compile(r';\s*rel\s*=\s*(?:"([^"]*)"|([^\s;]+))', re.IGNORECASE)


def _parse_iso_date(value: Any, label: str) -> date:
    if isinstance(value, str) and _DATE_RE.fullmatch(value):
        try:
            return date.fromisoformat(value)
        except ValueError:
            pass
    raise ValueError(f"{label} must be a valid YYYY-MM-DD date.")


def end_of_knowledge_cutoff(knowledge: Any, label: str = "knowledge") -> date:
    """Convert a models.dev `knowledge` value (`YYYY-MM` or `YYYY-MM-DD`) to its inclusive end date."""
    if isinstance(knowledge, str) and _DATE_RE.fullmatch(knowledge):
        return _parse_iso_date(knowledge, label)
    if isinstance(knowledge, str) and _MONTH_RE.fullmatch(knowledge):
        year, month = int(knowledge[:4]), int(knowledge[5:7])
        if 1 <= month <= 12:
            try:
                return date(year, month, calendar.monthrange(year, month)[1])
            except ValueError:
                pass
    raise ValueError(f"{label} must be a valid YYYY-MM or YYYY-MM-DD date (got {knowledge!r}).")


def _parse_utc_date(value: Any, label: str) -> date:
    if isinstance(value, str) and _UTC_RE.fullmatch(value):
        try:
            return datetime.fromisoformat(value[:-1]).date()
        except ValueError:
            pass
    raise ValueError(f"{label} must be a valid ISO-8601 UTC timestamp ending in 'Z'.")


def _validate_str(value: Any, label: str, *, required: bool = False) -> str | None:
    if value is None and not required:
        return None
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{label} must be a non-empty string.")
    return value.strip()


def _opt_str(value: Any) -> str | None:
    return value.strip() if isinstance(value, str) and value.strip() else None


def is_snapshot_pinned(
    model_id: str,
    *,
    open_weights: bool = False,
    weights_last_commit_utc: str | None = None,
) -> bool:
    """Detect whether a model carries an immutable weights commit or an explicit valid-calendar date pin."""
    if isinstance(weights_last_commit_utc, str) and weights_last_commit_utc.strip():
        return True
    if not isinstance(model_id, str):
        return False
    tail = model_id.rsplit("/", 1)[-1]
    for match in _SNAPSHOT_TOKEN_RE.finditer(tail):
        ymd = match.group("ymd")
        if ymd is not None:
            year, month, day = int(ymd[:4]), int(ymd[5:7]), int(ymd[8:10])
            if 2000 <= year <= 2099:
                try:
                    date(year, month, day)
                    return True
                except ValueError:
                    pass
            continue
        ymd8 = match.group("ymd8")
        if ymd8 is not None:
            year, month, day = int(ymd8[:4]), int(ymd8[4:6]), int(ymd8[6:8])
            if 2000 <= year <= 2099:
                try:
                    date(year, month, day)
                    return True
                except ValueError:
                    pass
            continue
        md = match.group("md")
        if md is not None:
            month, day = int(md[:2]), int(md[3:5])
            try:
                date(2024, month, day)
                return True
            except ValueError:
                pass
            continue
        yymm = match.group("yymm")
        if yymm is not None:
            yy, month = int(yymm[:2]), int(yymm[2:4])
            if 23 <= yy <= 29 and 1 <= month <= 12:
                return True
    return False


def compute_post_training_window_days(knowledge: str | None, release_date: str | None) -> int | None:
    """Compute non-negative gap in days between `knowledge` end and `release_date`."""
    if not isinstance(knowledge, str) or not isinstance(release_date, str):
        return None
    try:
        knowledge_end = end_of_knowledge_cutoff(knowledge)
        release_day = _parse_iso_date(release_date, "release_date")
    except ValueError:
        return None
    return max(0, (release_day - knowledge_end).days)


def fetch_json(url: str, *, timeout: int = 20) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": "openrsi-model-cutoffs/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def _extract_next_link(headers: Any, base_url: str) -> str | None:
    raw_links: list[str] = []
    if headers is not None:
        if hasattr(headers, "get_all"):
            raw_links = list(headers.get_all("Link") or [])
        elif isinstance(headers, dict):
            for key, value in headers.items():
                if str(key).lower() == "link":
                    if isinstance(value, list):
                        raw_links.extend(str(item) for item in value if item is not None)
                    elif value is not None:
                        raw_links.append(str(value))
    for header_val in raw_links:
        for href, params in _LINK_ENTRY_RE.findall(header_val):
            for quoted, unquoted in _LINK_REL_RE.findall(params):
                tokens = (quoted or unquoted).lower().split()
                if "next" in tokens:
                    next_url = urllib.parse.urljoin(base_url, href.strip())
                    parsed = urllib.parse.urlparse(next_url)
                    if parsed.scheme not in ("http", "https") or not parsed.netloc:
                        raise RuntimeError(f"HF Hub API returned invalid pagination Link URL: {next_url!r}")
                    return next_url
    return None


def fetch_hf_safetensors_last_commit_utc(
    hf_repo: str,
    *,
    urlopen: Callable[..., Any] = urllib.request.urlopen,
    timeout: int = 15,
    max_pages: int = 200,
) -> str | None:
    """Return max ISO-8601 UTC commit timestamp across all `.safetensors` shards on HuggingFace Hub."""
    if type(max_pages) is not int or max_pages < 1:
        raise ValueError("max_pages must be a positive integer.")
    encoded = urllib.parse.quote(hf_repo, safe="/")
    url: str | None = f"{HF_API_BASE}/{encoded}/tree/main?recursive=true&expand=true"
    visited: set[str] = set()
    max_dt: datetime | None = None

    for _ in range(max_pages):
        assert url is not None
        if url in visited:
            raise RuntimeError(f"HF Hub pagination loop detected for {hf_repo!r} at {url!r}.")
        visited.add(url)
        req = urllib.request.Request(url, headers={"User-Agent": "openrsi-model-cutoffs/1.0"})
        try:
            with urlopen(req, timeout=timeout) as resp:
                raw_body = resp.read().decode("utf-8")
                headers = getattr(resp, "headers", None)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f"HF Hub API HTTP {exc.code} for {hf_repo!r} ({url}): {exc.reason}") from exc
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            raise RuntimeError(f"HF Hub API network error for {hf_repo!r} ({url}): {exc}") from exc

        try:
            entries = json.loads(raw_body)
        except json.JSONDecodeError as exc:
            raise RuntimeError(f"HF Hub API returned invalid JSON for {hf_repo!r} ({url}): {exc}") from exc
        if not isinstance(entries, list):
            raise RuntimeError(f"HF Hub API returned non-list payload for {hf_repo!r} ({url}).")

        for item in entries:
            if not isinstance(item, dict):
                continue
            if item.get("type") not in (None, "file"):
                continue
            if not str(item.get("path") or "").endswith(".safetensors"):
                continue
            last_commit = item.get("lastCommit")
            if not isinstance(last_commit, dict):
                continue
            raw_date = last_commit.get("date")
            if not isinstance(raw_date, str) or not raw_date.strip():
                continue
            try:
                dt = datetime.fromisoformat(raw_date.strip().replace("Z", "+00:00"))
            except ValueError:
                continue
            if dt.tzinfo is None:
                continue  # reject naive timestamps
            dt_utc = dt.astimezone(timezone.utc)
            if max_dt is None or dt_utc > max_dt:
                max_dt = dt_utc

        next_url = _extract_next_link(headers, url)
        if next_url is None:
            if max_dt is None:
                return None
            ts = max_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
            if not _UTC_RE.fullmatch(ts):
                raise RuntimeError(f"Normalized HF timestamp out of ISO-8601 range for {hf_repo!r}: {ts!r}")
            return ts
        url = next_url

    raise RuntimeError(
        f"HF Hub pagination for {hf_repo!r} exceeded max_pages={max_pages}; "
        "refusing truncated .safetensors max timestamp."
    )


def sync_from_models_dev(
    specs: list[dict[str, Any]],
    *,
    models_dev_payload: dict[str, Any] | None = None,
    hf_fetcher: Callable[[str], str | None] | None = None,
) -> dict[str, Any]:
    """Build a flat `models-cutoffs.json` registry using verbatim `models.dev` field names + HF Hub."""
    catalog = models_dev_payload if models_dev_payload is not None else fetch_json(MODELS_DEV_API_URL)
    if not isinstance(catalog, dict):
        raise ValueError("models.dev catalog payload must be a JSON object.")
    hf_fn = hf_fetcher if hf_fetcher is not None else fetch_hf_safetensors_last_commit_utc

    rows: list[dict[str, Any]] = []
    for spec in specs:
        provider = str(spec["provider"])
        model = str(spec["model"])
        hf_repo = spec.get("hf_repo")
        prov_obj = catalog.get(provider)
        models_map = prov_obj.get("models") if isinstance(prov_obj, dict) else None
        raw_md = models_map.get(model) if isinstance(models_map, dict) else None
        md = raw_md if isinstance(raw_md, dict) else {}

        model_id_part = _opt_str(md.get("id")) or model
        qualified_id = f"{provider}/{model_id_part}"
        open_weights = md["open_weights"] if type(md.get("open_weights")) is bool else bool(hf_repo)
        knowledge = _opt_str(md.get("knowledge"))
        release_date = _opt_str(md.get("release_date"))
        weights_ts = hf_fn(hf_repo) if hf_repo else None

        raw_spec_pinned = spec.get("snapshot_pinned")
        if raw_spec_pinned is not None and type(raw_spec_pinned) is not bool:
            raise ValueError(f"{qualified_id}: spec.snapshot_pinned must be a boolean.")
        snapshot_pinned = (
            raw_spec_pinned
            if raw_spec_pinned is not None
            else is_snapshot_pinned(
                qualified_id,
                open_weights=open_weights,
                weights_last_commit_utc=weights_ts,
            )
        )

        rows.append({
            "id": qualified_id,
            "provider": provider,
            "name": _opt_str(md.get("name")),
            "family": _opt_str(md.get("family")),
            "open_weights": open_weights,
            "knowledge": knowledge,
            "release_date": release_date,
            "last_updated": _opt_str(md.get("last_updated")),
            "model_kind": "open_weights" if open_weights else "closed_api",
            "snapshot_pinned": snapshot_pinned,
            "post_training_window_days": compute_post_training_window_days(knowledge, release_date),
            "weights_last_commit_utc": weights_ts,
            "source_url": f"https://huggingface.co/{hf_repo}" if hf_repo else MODELS_DEV_API_URL,
        })

    rows.sort(key=lambda r: (r["release_date"] or "9999-99-99", r["id"]))
    return {
        "schema_version": 1,
        "generated_from": [
            "https://models.dev/api.json (MIT, anomalyco/models.dev)",
            "https://huggingface.co/api/models (per-shard .safetensors commit timestamps)",
        ],
        "models": rows,
    }


def validate_model_cutoff_entry(raw: dict[str, Any]) -> dict[str, Any]:
    """Validate and normalize one models.dev-aligned model cutoff fact row (fail-closed)."""
    if not isinstance(raw, dict):
        raise ValueError("Model cutoff entry must be a JSON object.")

    model_id = _validate_str(raw.get("id"), "id", required=True)
    provider = _validate_str(raw.get("provider"), f"{model_id}.provider", required=True)
    name = _validate_str(raw.get("name"), f"{model_id}.name")
    family = _validate_str(raw.get("family"), f"{model_id}.family")

    open_weights = raw.get("open_weights")
    if type(open_weights) is not bool:
        raise ValueError(f"{model_id}: open_weights must be a boolean.")
    model_kind = "open_weights" if open_weights else "closed_api"
    if raw.get("model_kind") is not None and raw["model_kind"] != model_kind:
        raise ValueError(f"{model_id}: model_kind must be {model_kind!r} when open_weights={open_weights}.")

    knowledge, release_date, last_updated = raw.get("knowledge"), raw.get("release_date"), raw.get("last_updated")
    knowledge_end = end_of_knowledge_cutoff(knowledge, f"{model_id}.knowledge") if knowledge is not None else None
    release_obj = _parse_iso_date(release_date, f"{model_id}.release_date") if release_date is not None else None
    if last_updated is not None:
        _parse_iso_date(last_updated, f"{model_id}.last_updated")

    weights_utc = raw.get("weights_last_commit_utc")
    if weights_utc is not None:
        _parse_utc_date(weights_utc, f"{model_id}.weights_last_commit_utc")
    raw_pinned = raw.get("snapshot_pinned")
    if raw_pinned is not None and type(raw_pinned) is not bool:
        raise ValueError(f"{model_id}: snapshot_pinned must be a boolean.")
    snapshot_pinned = (weights_utc is not None) if raw_pinned is None else raw_pinned

    ptw = raw.get("post_training_window_days")
    if ptw is not None and (type(ptw) is not int or ptw < 0):
        raise ValueError(f"{model_id}: post_training_window_days must be a non-negative integer.")
    if ptw is None and knowledge_end is not None and release_obj is not None:
        ptw = max(0, (release_obj - knowledge_end).days)

    source_url = raw.get("source_url")
    if source_url is not None and (
        not isinstance(source_url, str)
        or not source_url.startswith(("http://", "https://"))
        or any(ch.isspace() for ch in source_url)
        or not source_url.split("://", 1)[1]
    ):
        raise ValueError(f"{model_id}: source_url must be an HTTP(S) URL.")

    return {
        "id": model_id,
        "provider": provider,
        "name": name,
        "family": family,
        "open_weights": open_weights,
        "knowledge": knowledge,
        "release_date": release_date,
        "last_updated": last_updated,
        "model_kind": model_kind,
        "snapshot_pinned": snapshot_pinned,
        "post_training_window_days": ptw,
        "weights_last_commit_utc": weights_utc,
        "source_url": source_url,
    }


def validate_cutoff_registry(raw: dict[str, Any]) -> dict[str, Any]:
    """Validate a top-level models-cutoffs.json document."""
    if (
        not isinstance(raw, dict)
        or type(raw.get("schema_version")) is not int
        or raw["schema_version"] != 1
        or not isinstance(raw.get("models"), list)
    ):
        raise ValueError("Model cutoff registry must be a JSON object with schema_version 1 and a models list.")
    seen: set[str] = set()
    normalized: list[dict[str, Any]] = []
    for item in raw["models"]:
        entry = validate_model_cutoff_entry(item)
        if entry["id"] in seen:
            raise ValueError(f"Duplicate model id in cutoff registry: {entry['id']}")
        seen.add(entry["id"])
        normalized.append(entry)
    return {"schema_version": 1, "models": normalized}


def check_model_cutoff(entry: dict[str, Any], cutoff_date: str) -> dict[str, Any]:
    """Evaluate model eligibility against `cutoff_date` via 3-bucket structural temporal decoupling.

    Buckets:
    - `pre_cutoff` (`eligible=True`): open weights `.safetensors` commit `< cutoff`, or closed API
      `release_date < cutoff` (warns if `not snapshot_pinned`).
    - `straddling_release` (`eligible=False`): closed API with `end_of(knowledge) < cutoff <= release_date`,
      whose SFT/RL post-training window crosses `cutoff` — evaluate on a fresh breakthrough dated after
      `release_date` instead of guessing with black-box MIA.
    - `post_cutoff` (`eligible=False`): weights/release on or after `cutoff` without a straddling window.
    - `unknown` (`eligible=False`): missing both `weights_last_commit_utc` and `release_date`.
    """
    norm = validate_model_cutoff_entry(entry)
    cutoff = _parse_iso_date(cutoff_date, "cutoff_date")
    reasons: list[str] = []
    warnings: list[str] = []

    def _result(eligible: bool, status: str, freeze_date: str | None, freeze_source: str | None) -> dict[str, Any]:
        return {
            "id": norm["id"],
            "model_kind": norm["model_kind"],
            "cutoff_date": cutoff_date,
            "eligible": eligible,
            "status": status,
            "freeze_date": freeze_date,
            "freeze_source": freeze_source,
            "knowledge": norm["knowledge"],
            "release_date": norm["release_date"],
            "post_training_window_days": norm["post_training_window_days"],
            "snapshot_pinned": norm["snapshot_pinned"],
            "reasons": reasons,
            "warnings": warnings,
        }

    if norm["weights_last_commit_utc"] is not None:
        freeze_obj = _parse_utc_date(norm["weights_last_commit_utc"], "weights_last_commit_utc")
        freeze_date = freeze_obj.isoformat()
        if freeze_obj < cutoff:
            return _result(True, "pre_cutoff", freeze_date, "weights_last_commit_utc")
        reasons.append(f"weights_last_commit_utc date {freeze_date} is on or after cutoff {cutoff_date}")
        return _result(False, "post_cutoff", freeze_date, "weights_last_commit_utc")

    if norm["release_date"] is not None:
        release_obj = _parse_iso_date(norm["release_date"], "release_date")
        freeze_date = release_obj.isoformat()
        if not norm["snapshot_pinned"]:
            warnings.append("floating alias (snapshot_pinned=false): record provider model/fingerprint per run")
        if release_obj < cutoff:
            return _result(True, "pre_cutoff", freeze_date, "release_date")
        knowledge_end = (
            end_of_knowledge_cutoff(norm["knowledge"], "knowledge") if norm["knowledge"] is not None else None
        )
        if knowledge_end is not None and knowledge_end < cutoff <= release_obj:
            reasons.append(
                f"knowledge ({norm['knowledge']}) precedes cutoff {cutoff_date}, but release_date "
                f"({norm['release_date']}) is on or after cutoff (post-training SFT/RL window of "
                f"{norm['post_training_window_days']} days straddles cutoff; treat as unverified or "
                f"evaluate on a fresh breakthrough dated after {norm['release_date']})"
            )
            return _result(False, "straddling_release", freeze_date, "release_date")
        if knowledge_end is not None:
            reasons.append(
                f"knowledge ({norm['knowledge']}) and release_date ({norm['release_date']}) "
                f"are on or after cutoff {cutoff_date}"
            )
        else:
            reasons.append(f"release_date ({norm['release_date']}) is on or after cutoff {cutoff_date}")
        return _result(False, "post_cutoff", freeze_date, "release_date")

    reasons.append("missing both weights_last_commit_utc and release_date")
    return _result(False, "unknown", None, None)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Sync and check a models.dev-aligned models-cutoffs.json registry ($0).")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_sync = sub.add_parser("sync", help="Fetch $0 public metadata from models.dev (MIT) + HuggingFace Hub.")
    p_sync.add_argument("--out", type=Path, required=True, help="Path to write models-cutoffs.json.")
    p_check = sub.add_parser("check", help="Check which models in models-cutoffs.json predate a cutoff date.")
    p_check.add_argument("--registry", type=Path, required=True, help="Path to models-cutoffs.json.")
    p_check.add_argument("--cutoff", required=True, help="Cutoff date YYYY-MM-DD.")
    p_check.add_argument("--json", action="store_true", help="Print JSON instead of a summary table.")
    args = parser.parse_args(argv)

    if args.cmd == "sync":
        reg = sync_from_models_dev(DEFAULT_MODEL_SPECS)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(reg, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Synced {len(reg['models'])} models into {args.out}")
        return 0

    reg = validate_cutoff_registry(json.loads(args.registry.read_text(encoding="utf-8")))
    results = [check_model_cutoff(m, args.cutoff) for m in reg["models"]]
    if args.json:
        print(json.dumps({"cutoff_date": args.cutoff, "results": results}, indent=2))
        return 0
    print(f"Cutoff: {args.cutoff}")
    print(f"{'Model':42} {'Kind':12} {'Freeze':11} {'Knowledge':11} {'RL(d)':>5}  {'Pin':3}  {'Status'}")
    print("-" * 114)
    for r in results:
        rl = str(r["post_training_window_days"]) if r["post_training_window_days"] is not None else "—"
        pin = "yes" if r["snapshot_pinned"] else "no"
        print(f"{r['id']:42} {r['model_kind']:12} {(r['freeze_date'] or '—'):11} {(r['knowledge'] or '—'):11} {rl:>5}  {pin:3}  {r['status']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
