from __future__ import annotations

import contextlib
from datetime import datetime
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error
import urllib.parse

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
REWIND_MVP_DIR = REPO_ROOT / "rewind-mvp"

EXPECTED_MODEL_FIELDS = {
    "id",
    "provider",
    "name",
    "family",
    "open_weights",
    "knowledge",
    "release_date",
    "last_updated",
    "model_kind",
    "snapshot_pinned",
    "post_training_window_days",
    "weights_last_commit_utc",
    "source_url",
}


def _load_tool(name: str):
    path = TOOLS_DIR / f"{name}.py"
    spec = importlib.util.spec_from_file_location(f"openrsi_tool_{name}", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


dated_kb = _load_tool("dated_kb")
model_cutoffs = _load_tool("model_cutoffs")


class _FakeHTTPResponse:
    def __init__(self, payload: object, headers: dict[str, str] | None = None):
        self._body = json.dumps(payload).encode("utf-8")
        self.headers = headers or {}

    def read(self) -> bytes:
        return self._body

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        return False


class ModelCutoffsTests(unittest.TestCase):
    def test_snapshot_pin_precision_and_post_training_window_days(self) -> None:
        # True: valid calendar YYYYMMDD, YYYY-MM-DD, MM-DD, YYMM (23..29), or weights commit.
        self.assertTrue(model_cutoffs.is_snapshot_pinned("anthropic/claude-opus-4-5-20251101"))
        self.assertTrue(model_cutoffs.is_snapshot_pinned("openai/gpt-4o-2024-08-06"))
        self.assertTrue(model_cutoffs.is_snapshot_pinned("google/gemini-2.5-pro-preview-05-06"))
        self.assertTrue(model_cutoffs.is_snapshot_pinned("mistralai/mistral-large-2411"))
        self.assertTrue(model_cutoffs.is_snapshot_pinned("mistralai/mistral-medium-2505"))
        self.assertTrue(
            model_cutoffs.is_snapshot_pinned(
                "openrouter/z-ai/glm-5.1",
                open_weights=True,
                weights_last_commit_utc="2026-04-04T17:22:47Z",
            )
        )

        # False: embedding dimensions, impossible calendar dates, floating aliases, bare MMDD.
        self.assertFalse(model_cutoffs.is_snapshot_pinned("cohere/embed-v4-1024"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("bge/bge-large-0512"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("openai/gpt-4-0231"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("openai/gpt-4-02-31"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("openai/gpt-4o-2025-02-29"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("openai/gpt-6-astra"))
        self.assertFalse(model_cutoffs.is_snapshot_pinned("anthropic/claude-opus-5-5"))
        self.assertFalse(
            model_cutoffs.is_snapshot_pinned(
                "openrouter/deepseek/deepseek-v4-pro-0813",
                open_weights=True,
                weights_last_commit_utc=None,
            )
        )

        self.assertEqual(model_cutoffs.compute_post_training_window_days("2026-01", "2026-05-28"), 117)
        self.assertEqual(model_cutoffs.compute_post_training_window_days("2026-04-30", "2026-09-04"), 127)
        self.assertEqual(model_cutoffs.compute_post_training_window_days("2026-06", "2026-05-01"), 0)
        self.assertIsNone(model_cutoffs.compute_post_training_window_days(None, "2026-04-07"))
        # Invalid calendar dates, non-strings, and Unicode digits return None without crashing.
        self.assertIsNone(model_cutoffs.compute_post_training_window_days("2025-02-29", "2026-04-07"))
        self.assertIsNone(model_cutoffs.compute_post_training_window_days("2026-13", "2026-04-07"))
        self.assertIsNone(model_cutoffs.compute_post_training_window_days("2026-01", "2025-02-29"))
        self.assertIsNone(model_cutoffs.compute_post_training_window_days("٢٠٢٦-٠١", "2026-04-07"))
        self.assertIsNone(model_cutoffs.compute_post_training_window_days(202601, "2026-04-07"))  # type: ignore[arg-type]

    def test_hf_safetensors_pagination_recursion_and_timezones(self) -> None:
        # (a) Multi-page Link: <...>; rel="next" pagination + (b) nested weights/shard-051.safetensors.
        seen_urls: list[str] = []
        page1_url = "https://huggingface.co/api/models/org/big-model/tree/main?recursive=true&expand=true"
        page2_url = f"{page1_url}&cursor=page2"

        def fake_urlopen_paged(req, timeout=15):
            seen_urls.append(req.full_url)
            if req.full_url == page1_url:
                return _FakeHTTPResponse(
                    [
                        {
                            "type": "file",
                            "path": "model-00001-of-00051.safetensors",
                            "lastCommit": {"date": "2026-04-01T10:00:00Z"},
                        },
                        {
                            "type": "directory",
                            "path": "fake.safetensors",
                            "lastCommit": {"date": "2026-12-31T23:59:59Z"},
                        },
                    ],
                    headers={"Link": f'<{page2_url}>; rel="next"'},
                )
            if req.full_url == page2_url:
                return _FakeHTTPResponse(
                    [
                        {
                            "type": "file",
                            "path": "weights/shard-051.safetensors",
                            "lastCommit": {"date": "2026-04-19T08:15:30Z"},
                        },
                        {
                            "type": "file",
                            "path": "README.md",
                            "lastCommit": {"date": "2026-09-01T00:00:00Z"},
                        },
                    ]
                )
            raise AssertionError(f"Unexpected URL: {req.full_url}")

        ts = model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/big-model", urlopen=fake_urlopen_paged)
        self.assertEqual(seen_urls, [page1_url, page2_url])
        self.assertEqual(ts, "2026-04-19T08:15:30Z")

        # (c) Timezone offsets crossing midnight cutoff boundaries (-05:00 pushes to 2026-05-29; +02:00 pulls to 2026-05-28).
        def fake_urlopen_minus5(req, timeout=15):
            return _FakeHTTPResponse([
                {
                    "type": "file",
                    "path": "fp8/shard-001.safetensors",
                    "lastCommit": {"date": "2026-05-28T22:30:00-05:00"},
                },
                {
                    "type": "file",
                    "path": "fp8/shard-naive.safetensors",
                    "lastCommit": {"date": "2026-06-15T12:00:00"},  # naive timestamp rejected
                },
            ])

        ts_minus5 = model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/tz-minus5", urlopen=fake_urlopen_minus5)
        self.assertEqual(ts_minus5, "2026-05-29T03:30:00Z")
        res_minus5 = model_cutoffs.check_model_cutoff(
            {
                "id": "openrouter/org/tz-minus5",
                "provider": "openrouter",
                "open_weights": True,
                "weights_last_commit_utc": ts_minus5,
            },
            "2026-05-29",
        )
        self.assertEqual((res_minus5["eligible"], res_minus5["status"]), (False, "post_cutoff"))

        def fake_urlopen_plus2(req, timeout=15):
            return _FakeHTTPResponse([
                {
                    "type": "file",
                    "path": "weights/shard-001.safetensors",
                    "lastCommit": {"date": "2026-05-29T01:30:00+02:00"},
                }
            ])

        ts_plus2 = model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/tz-plus2", urlopen=fake_urlopen_plus2)
        self.assertEqual(ts_plus2, "2026-05-28T23:30:00Z")
        res_plus2 = model_cutoffs.check_model_cutoff(
            {
                "id": "openrouter/org/tz-plus2",
                "provider": "openrouter",
                "open_weights": True,
                "weights_last_commit_utc": ts_plus2,
            },
            "2026-05-29",
        )
        self.assertEqual((res_plus2["eligible"], res_plus2["status"]), (True, "pre_cutoff"))

        # Truncated pagination raises RuntimeError instead of returning a partial max.
        page_counter = {"n": 0}

        def fake_urlopen_infinite(req, timeout=15):
            page_counter["n"] += 1
            nxt = f"{page1_url}&cursor=p{page_counter['n'] + 1}"
            return _FakeHTTPResponse(
                [{"type": "file", "path": f"s-{page_counter['n']}.safetensors", "lastCommit": {"date": "2026-01-01T00:00:00Z"}}],
                headers={"Link": f'<{nxt}>; rel="next"'},
            )

        with self.assertRaisesRegex(RuntimeError, "max_pages=2"):
            model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/big-model", urlopen=fake_urlopen_infinite, max_pages=2)

        # HTTP and network errors raise RuntimeError distinctly instead of silently returning None.
        def fake_urlopen_http_429(req, timeout=15):
            raise urllib.error.HTTPError(req.full_url, 429, "Too Many Requests", hdrs={}, fp=None)

        with self.assertRaisesRegex(RuntimeError, "HTTP 429"):
            model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/rate-limited", urlopen=fake_urlopen_http_429)

        def fake_urlopen_net_err(req, timeout=15):
            raise urllib.error.URLError("DNS lookup failed")

        with self.assertRaisesRegex(RuntimeError, "network error"):
            model_cutoffs.fetch_hf_safetensors_last_commit_utc("org/offline", urlopen=fake_urlopen_net_err)

    def test_sync_from_models_dev_null_safety_overrides_and_hf_safetensors(self) -> None:
        mock_catalog = {
            "openai": {
                "models": {
                    "gpt-6-astra": {
                        "id": "gpt-6-astra",
                        "name": "GPT-6 Astra",
                        "family": "gpt-astra",
                        "knowledge": "2026-04-30",
                        "release_date": "2026-09-04",
                        "last_updated": "2026-09-04",
                        "open_weights": False,
                    }
                }
            },
            "openrouter": {
                "models": {
                    "z-ai/glm-5.1": {
                        "id": "z-ai/glm-5.1",
                        "name": "GLM-5.1",
                        "family": "glm",
                        "knowledge": None,
                        "release_date": "2026-04-07",
                        "last_updated": "2026-04-07",
                        "open_weights": None,  # explicit null must fall back to bool(hf_repo) == True!
                    },
                    "deepseek/deepseek-v4-pro-0813": None,
                }
            },
            "null_provider": None,
            "null_models_provider": {"models": None},
        }
        specs = [
            {"provider": "openai", "model": "gpt-6-astra", "hf_repo": None},
            {"provider": "openrouter", "model": "z-ai/glm-5.1", "hf_repo": "zai-org/GLM-5.1"},
            {
                "provider": "openrouter",
                "model": "deepseek/deepseek-v4-pro-0813",
                "hf_repo": "deepseek-ai/DeepSeek-V4-Pro-0813",
                "snapshot_pinned": True,
            },
            {"provider": "null_provider", "model": "ghost-1", "hf_repo": None},
            {"provider": "null_models_provider", "model": "ghost-2", "hf_repo": None},
        ]
        reg = model_cutoffs.sync_from_models_dev(
            specs,
            models_dev_payload=mock_catalog,
            hf_fetcher=lambda repo: "2026-04-04T17:22:47Z" if repo == "zai-org/GLM-5.1" else None,
        )
        self.assertEqual(reg["schema_version"], 1)
        by_id = {m["id"]: m for m in reg["models"]}

        closed = by_id["openai/gpt-6-astra"]
        self.assertEqual(set(closed.keys()), EXPECTED_MODEL_FIELDS)
        self.assertEqual(closed["name"], "GPT-6 Astra")
        self.assertEqual(closed["family"], "gpt-astra")
        self.assertEqual(closed["model_kind"], "closed_api")
        self.assertFalse(closed["open_weights"])
        self.assertFalse(closed["snapshot_pinned"])
        self.assertEqual(closed["knowledge"], "2026-04-30")
        self.assertEqual(closed["last_updated"], "2026-09-04")
        self.assertEqual(closed["post_training_window_days"], 127)
        self.assertIsNone(closed["weights_last_commit_utc"])

        open_w = by_id["openrouter/z-ai/glm-5.1"]
        self.assertEqual(set(open_w.keys()), EXPECTED_MODEL_FIELDS)
        self.assertEqual(open_w["model_kind"], "open_weights")
        self.assertTrue(open_w["open_weights"])
        self.assertTrue(open_w["snapshot_pinned"])
        self.assertEqual(open_w["weights_last_commit_utc"], "2026-04-04T17:22:47Z")
        self.assertIsNone(open_w["post_training_window_days"])

        # Explicit snapshot_pinned override in spec works even when HF timestamp is absent.
        ds_pro = by_id["openrouter/deepseek/deepseek-v4-pro-0813"]
        self.assertTrue(ds_pro["open_weights"])
        self.assertTrue(ds_pro["snapshot_pinned"])

        # Null provider / null models objects handled cleanly without crashing.
        self.assertEqual(by_id["null_provider/ghost-1"]["model_kind"], "closed_api")
        self.assertEqual(by_id["null_models_provider/ghost-2"]["model_kind"], "closed_api")

    def test_check_model_cutoff_fail_closed_validation_and_openrsi_space_parity(self) -> None:
        base = {
            "id": "openai/test",
            "provider": "openai",
            "open_weights": False,
            "release_date": "2026-04-01",
        }

        # Malformed weights_last_commit_utc MUST raise ValueError (NO silent fallthrough to release_date!).
        with self.assertRaises(ValueError):
            model_cutoffs.check_model_cutoff(
                {**base, "open_weights": True, "weights_last_commit_utc": "2026-04-01T10:00:00+00:00"},
                "2026-05-29",
            )
        with self.assertRaises(ValueError):
            model_cutoffs.check_model_cutoff(
                {**base, "open_weights": True, "weights_last_commit_utc": "not-a-timestamp"},
                "2026-05-29",
            )

        # All invalid field shapes, impossible calendar dates, Unicode digits, type mismatches raise ValueError.
        for bad_patch in (
            {"id": ""},
            {"provider": ""},
            {"open_weights": "false"},
            {"open_weights": 0},
            {"snapshot_pinned": "false"},
            {"snapshot_pinned": 1},
            {"model_kind": "open_weights"},  # disagrees with open_weights=False
            {"open_weights": True, "model_kind": "closed_api"},
            {"post_training_window_days": True},
            {"post_training_window_days": False},
            {"post_training_window_days": -1},
            {"release_date": "2025-02-29"},
            {"release_date": "2026-04"},
            {"release_date": "٢٠٢٦-٠٤-٠١"},
            {"knowledge": "2026-13"},
            {"knowledge": "2025-02-29"},
            {"knowledge": "٢٠٢٦-٠١"},
            {"last_updated": "2026-02-30"},
            {"last_updated": "٢٠٢٦-٠٤-٠١"},
            {"weights_last_commit_utc": "2025-02-29T12:00:00Z"},
            {"source_url": "ftp://example.com/model"},
        ):
            with self.subTest(bad_patch=bad_patch), self.assertRaises(ValueError):
                model_cutoffs.check_model_cutoff({**base, **bad_patch}, "2026-05-29")

        for bad_cutoff in ("2025-02-29", "2026-05", "٢٠٢٦-٠٥-٢٩"):
            with self.subTest(bad_cutoff=bad_cutoff), self.assertRaises(ValueError):
                model_cutoffs.check_model_cutoff(base, bad_cutoff)

        # Parity with openrsi-space: omitted snapshot_pinned defaults to bool(weights_last_commit_utc),
        # NOT guessing from model id!
        res_omitted_pin = model_cutoffs.check_model_cutoff(
            {
                "id": "anthropic/claude-opus-4-5-20251101",
                "provider": "anthropic",
                "open_weights": False,
                "knowledge": "2025-05",
                "release_date": "2025-11-24",
            },
            "2026-05-29",
        )
        self.assertFalse(res_omitted_pin["snapshot_pinned"])
        self.assertEqual(
            res_omitted_pin["warnings"],
            ["floating alias (snapshot_pinned=false): record provider model/fingerprint per run"],
        )

        # Exact verbatim straddling_release reason matching openrsi-space byte-for-byte.
        res_straddle = model_cutoffs.check_model_cutoff(
            {
                "id": "openai/gpt-6-astra",
                "provider": "openai",
                "open_weights": False,
                "knowledge": "2026-04-30",
                "release_date": "2026-09-04",
            },
            "2026-05-29",
        )
        self.assertEqual(res_straddle["status"], "straddling_release")
        self.assertEqual(
            res_straddle["reasons"],
            [
                "knowledge (2026-04-30) precedes cutoff 2026-05-29, but release_date (2026-09-04) "
                "is on or after cutoff (post-training SFT/RL window of 127 days straddles cutoff; "
                "treat as unverified or evaluate on a fresh breakthrough dated after 2026-09-04)"
            ],
        )

        # Duplicate model IDs and invalid schema_version fail closed in validate_cutoff_registry.
        with self.assertRaises(ValueError):
            model_cutoffs.validate_cutoff_registry({"schema_version": 1, "models": [base, base]})
        with self.assertRaises(ValueError):
            model_cutoffs.validate_cutoff_registry({"schema_version": True, "models": []})

    def test_check_model_cutoff_all_four_statuses_and_floating_warning(self) -> None:
        cutoff = "2026-05-29"

        # 1. pre_cutoff (open weight via immutable .safetensors commit)
        r_ow = model_cutoffs.check_model_cutoff(
            {
                "id": "openrouter/z-ai/glm-5.1",
                "provider": "openrouter",
                "open_weights": True,
                "release_date": "2026-04-07",
                "weights_last_commit_utc": "2026-04-04T17:22:47Z",
            },
            cutoff,
        )
        self.assertEqual((r_ow["eligible"], r_ow["status"], r_ow["freeze_source"]), (True, "pre_cutoff", "weights_last_commit_utc"))
        self.assertEqual(r_ow["warnings"], [])

        # 2. pre_cutoff (closed API: pinned has no warning, floating alias warns)
        r_pinned = model_cutoffs.check_model_cutoff(
            {
                "id": "anthropic/claude-opus-4-5-20251101",
                "provider": "anthropic",
                "open_weights": False,
                "snapshot_pinned": True,
                "knowledge": "2025-05",
                "release_date": "2025-11-24",
            },
            cutoff,
        )
        self.assertEqual((r_pinned["eligible"], r_pinned["status"]), (True, "pre_cutoff"))
        self.assertEqual(r_pinned["warnings"], [])

        r_floating = model_cutoffs.check_model_cutoff(
            {
                "id": "anthropic/claude-opus-4-8",
                "provider": "anthropic",
                "open_weights": False,
                "snapshot_pinned": False,
                "knowledge": "2026-01",
                "release_date": "2026-05-28",
            },
            cutoff,
        )
        self.assertEqual((r_floating["eligible"], r_floating["status"]), (True, "pre_cutoff"))
        self.assertTrue(any("floating alias" in w for w in r_floating["warnings"]))

        # 3. straddling_release (closed API with knowledge < cutoff <= release_date)
        r_straddle = model_cutoffs.check_model_cutoff(
            {
                "id": "openai/gpt-6-astra",
                "provider": "openai",
                "open_weights": False,
                "knowledge": "2026-04-30",
                "release_date": "2026-09-04",
            },
            cutoff,
        )
        self.assertEqual((r_straddle["eligible"], r_straddle["status"]), (False, "straddling_release"))
        self.assertEqual(r_straddle["post_training_window_days"], 127)
        self.assertTrue(any("127" in reason and "2026-09-04" in reason for reason in r_straddle["reasons"]))

        # 4. post_cutoff (both closed API with knowledge >= cutoff and open weight with commit >= cutoff)
        r_post_closed = model_cutoffs.check_model_cutoff(
            {
                "id": "anthropic/claude-opus-5-5",
                "provider": "anthropic",
                "open_weights": False,
                "knowledge": "2026-06",
                "release_date": "2026-09-22",
            },
            cutoff,
        )
        self.assertEqual((r_post_closed["eligible"], r_post_closed["status"]), (False, "post_cutoff"))

        r_post_open = model_cutoffs.check_model_cutoff(
            {
                "id": "openrouter/moonshotai/kimi-k3",
                "provider": "openrouter",
                "open_weights": True,
                "release_date": "2026-07-16",
                "weights_last_commit_utc": "2026-07-27T13:31:26Z",
            },
            cutoff,
        )
        self.assertEqual((r_post_open["eligible"], r_post_open["status"]), (False, "post_cutoff"))

        # 5. unknown (neither weights_last_commit_utc nor release_date)
        r_unk = model_cutoffs.check_model_cutoff(
            {"id": "custom/mystery", "provider": "custom", "open_weights": False},
            cutoff,
        )
        self.assertEqual((r_unk["eligible"], r_unk["status"], r_unk["freeze_date"]), (False, "unknown", None))

    def test_committed_models_cutoffs_registry_and_cli(self) -> None:
        reg_path = REWIND_MVP_DIR / "models-cutoffs.json"
        reg = json.loads(reg_path.read_text(encoding="utf-8"))
        self.assertEqual(reg["schema_version"], 1)
        models = reg["models"]
        self.assertEqual(len(models), 16)

        closed_count = sum(1 for m in models if not m["open_weights"])
        open_count = sum(1 for m in models if m["open_weights"])
        self.assertEqual((closed_count, open_count), (10, 6))

        for row in models:
            self.assertEqual(set(row.keys()), EXPECTED_MODEL_FIELDS, f"Field mismatch in {row['id']}")
            self.assertIsNotNone(row["name"], f"Missing name on {row['id']}")
            self.assertIsNotNone(row["family"], f"Missing family on {row['id']}")
            self.assertIsNotNone(row["release_date"], f"Missing release_date on {row['id']}")
            self.assertIsNotNone(row["last_updated"], f"Missing last_updated on {row['id']}")
            if row["open_weights"]:
                self.assertEqual(row["model_kind"], "open_weights")
                self.assertIsNotNone(row["weights_last_commit_utc"], f"Missing HF .safetensors timestamp on {row['id']}")
            else:
                self.assertEqual(row["model_kind"], "closed_api")
                self.assertIsNotNone(row["knowledge"], f"Closed model missing knowledge: {row['id']}")
                self.assertIsNotNone(row["post_training_window_days"])

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = model_cutoffs.main(["check", "--registry", str(reg_path), "--cutoff", "2026-05-29", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        statuses_may = {r["status"] for r in parsed["results"]}
        self.assertEqual(statuses_may, {"pre_cutoff", "straddling_release", "post_cutoff"})


class DatedKBAstaBenchAndCanaryTests(unittest.TestCase):
    def test_astabench_datetime_before_and_format_publication_before(self) -> None:
        self.assertEqual(dated_kb.datetime_before("2025"), datetime(2024, 12, 31, 23, 59, 59))
        self.assertEqual(dated_kb.datetime_before("2025-01"), datetime(2024, 12, 31, 23, 59, 59))
        self.assertEqual(dated_kb.datetime_before("2025-01-01"), datetime(2024, 12, 31, 23, 59, 59))
        self.assertEqual(dated_kb.format_publication_before("2026-05-29"), ":2026-05-28")
        self.assertEqual(dated_kb.format_publication_before("2026-01-01"), ":2025-12-31")
        self.assertEqual(dated_kb.format_publication_before("2026-05"), ":2026-04-30")
        for bad in ("2026-5-1", "2025-02-29", "٢٠٢٦-٠٥-٢٩"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                dated_kb.datetime_before(bad)

    def test_make_paper_search_sends_s2_bound_filters_invalid_dates_and_reads_live_env(self) -> None:
        captured: list[tuple[str, dict[str, str]]] = []
        s2_payload = {
            "data": [
                {"corpusId": 101, "title": "Pre-cutoff paper", "publicationDate": "2024-07-29", "externalIds": {"ArXiv": "2407.20167"}},
                {"corpusId": 102, "title": "Day before cutoff", "publicationDate": "2026-05-28"},
                {"corpusId": 103, "title": "Exact cutoff day (reject)", "publicationDate": "2026-05-29"},
                {"corpusId": 104, "title": "Post-cutoff breakthrough (reject)", "publicationDate": "2026-06-01"},
                {"corpusId": 105, "title": "Undated paper (reject)", "publicationDate": None},
                {"corpusId": 106, "title": "Partial date (reject)", "publicationDate": "2025-04"},
                {"corpusId": 107, "title": "Impossible leap day (reject, no crash)", "publicationDate": "2025-02-29"},
                {"corpusId": 108, "title": "Zero month/day (reject, no crash)", "publicationDate": "2025-00-00"},
                {"corpusId": 109, "title": "Unicode digits (reject, no crash)", "publicationDate": "٢٠٢٤-٠١-٠١"},
            ]
        }

        def fake_urlopen(req, timeout=20):
            captured.append((req.full_url, {k.lower(): v for k, v in req.header_items()}))
            return _FakeHTTPResponse(s2_payload)

        search = dated_kb.make_paper_search(inserted_before="2026-05-29", api_key="test-s2-key", urlopen=fake_urlopen)
        results = search("quantum elliptic curve", limit=15)

        self.assertEqual(len(captured), 1)
        url, headers = captured[0]
        self.assertTrue(url.startswith(f"{dated_kb.S2_API_BASE_URL}paper/search?"))
        qs = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        self.assertEqual(qs["query"], ["quantum elliptic curve"])
        self.assertEqual(qs["limit"], ["15"])
        self.assertEqual(qs["fields"], [dated_kb.METADATA_FIELDS])
        self.assertEqual(qs["publicationDateOrYear"], [":2026-05-28"])
        self.assertEqual(headers["x-api-key"], "test-s2-key")
        self.assertEqual([r["corpusId"] for r in results], [101, 102])

        # Env key must be read at call time (ignoring stale import-time ASTA_TOOL_KEY).
        captured.clear()
        search_env = dated_kb.make_paper_search(inserted_before="2026-05-29", urlopen=fake_urlopen)
        with mock.patch.object(dated_kb, "ASTA_TOOL_KEY", "stale-import-key"):
            with mock.patch.dict(os.environ, {"ASTA_TOOL_KEY": "live-rotated-key"}, clear=True):
                search_env("quantum", limit=5)
            with mock.patch.dict(os.environ, {}, clear=True):
                search_env("quantum", limit=5)
        self.assertEqual(captured[0][1]["x-api-key"], "live-rotated-key")
        self.assertNotIn("x-api-key", captured[1][1])

    def test_normalize_id_exclude_ids_dedup_and_invalid_calendar_dates(self) -> None:
        self.assertEqual(dated_kb._normalize_id("arXiv:2407.20167v1"), "2407.20167")
        self.assertEqual(dated_kb._normalize_id("ARXIV:2407-20167V2"), "2407.20167")
        self.assertEqual(dated_kb._normalize_id("arxiv-2606-02235v1"), "2606.02235")
        self.assertEqual(dated_kb._normalize_id("2606-02235"), "2606.02235")

        raw_papers = [
            # Excluded via normalized arXiv: prefix + version!
            {"corpusId": 1, "externalIds": {"ArXiv": "2407.20167"}, "title": "Luongo paper", "publicationDate": "2024-07-29"},
            # Three duplicate representations of the same arXiv paper -> deduplicated to 1.
            {"corpusId": 2, "externalIds": {"ArXiv": "1905.07682"}, "title": "Windowed quantum arithmetic", "publicationDate": "2019-05-19"},
            {"corpusId": 3, "externalIds": {"ArXiv": "arXiv:1905.07682v1"}, "title": "Windowed quantum arithmetic (v1)", "publicationDate": "2019-05-19"},
            {"corpusId": 4, "arxiv_id": "1905-07682v2", "title": "Windowed quantum arithmetic (hyphen)", "publicationDate": "2019-05-19"},
            # Impossible calendar dates & Unicode digits rejected cleanly without crashing.
            {"corpusId": 5, "title": "Bad leap day", "publicationDate": "2025-02-29"},
            {"corpusId": 6, "title": "Zero date", "publicationDate": "2025-00-00"},
            {"corpusId": 7, "title": "Unicode date", "publicationDate": "٢٠٢٤-٠١-٠١"},
        ]
        kept, rejected = dated_kb.filter_pre_cutoff_papers(
            raw_papers,
            inserted_before="2026-05-29",
            exclude_ids={"arXiv:2407.20167v1"},
        )
        self.assertEqual([p["id"] for p in kept], ["1905.07682"])
        reasons_by_id = {r["id"]: r["reason"] for r in rejected}
        self.assertEqual(reasons_by_id["2407.20167"], "explicitly_excluded")
        self.assertEqual(reasons_by_id["5"], "missing_or_invalid_publication_date")
        self.assertEqual(reasons_by_id["6"], "missing_or_invalid_publication_date")
        self.assertEqual(reasons_by_id["7"], "missing_or_invalid_publication_date")

    def test_build_dated_kb_embeds_canary_and_deterministic_sha256(self) -> None:
        paper_a = {"corpusId": 1, "externalIds": {"ArXiv": "1905.07682"}, "title": "Windowed quantum arithmetic", "publicationDate": "2019-05-19"}
        paper_b = {"corpusId": 2, "externalIds": {"ArXiv": "2407.20167"}, "title": "Measurement-based uncomputation", "publicationDate": "2024-07-29"}
        kb1 = dated_kb.build_dated_kb(inserted_before="2026-05-29", queries=["quantum arithmetic"], paper_search_fn=lambda _q, _l: [paper_b, paper_a])
        kb2 = dated_kb.build_dated_kb(inserted_before="2026-05-29", queries=["quantum arithmetic"], paper_search_fn=lambda _q, _l: [paper_a, paper_b])

        self.assertEqual(kb1["manifest_sha256"], kb2["manifest_sha256"])
        self.assertIn(dated_kb.BENCHMARK_CANARY_GUID, kb1["_canary"])
        self.assertEqual([p["id"] for p in kb1["papers"]], ["1905.07682", "2407.20167"])

        report = dated_kb.check_kb_manifest(kb1, inserted_before="2026-05-29", require_canary=True)
        self.assertTrue(report["passed"])
        self.assertTrue(report["canary_present"])

    def test_check_kb_manifest_closes_all_curation_and_forbidden_term_bypasses(self) -> None:
        # Verify exact 10-key parity with openrsi-space/challenge/resources.py.
        self.assertEqual(
            dated_kb.INTERNAL_PROVENANCE_KEYS,
            frozenset({
                "provenance",
                "selection_provenance",
                "curated_at",
                "curator",
                "curation_notes",
                "source_collection",
                "required_paper",
                "previous_collection",
                "previous_catalog_sha256",
                "origin",
            }),
        )

        # Bypass 1: v1.json-shaped top-level curation/provenance fields (including nested).
        v1_shaped = {
            "_canary": dated_kb.OPENRSI_CANARY_STRING,
            "selection_provenance": {"source_collection": "ecdsa-v1-live", "curated_at": "2026-09-25"},
            "previous_catalog_sha256": "deadbeef",
            "papers": [
                {"id": "clean-1", "title": "Clean paper", "publication_date": "2024-01-01"},
            ],
        }
        rep_v1 = dated_kb.check_kb_manifest(v1_shaped, inserted_before="2026-05-29", require_canary=True)
        self.assertFalse(rep_v1["passed"])
        joined_v1 = "\n".join(rep_v1["violations"])
        for key in ("selection_provenance", "source_collection", "curated_at", "previous_catalog_sha256"):
            self.assertIn(key, joined_v1)

        # Bypass 2 & 3: curation_notes + forbidden term hidden in bundled_v1_file as hyphenated arxiv-2606-02235v1,
        # plus impossible calendar dates (2025-02-29 / 2025-00-00) without crashing!
        sneaky = {
            "_canary": dated_kb.OPENRSI_CANARY_STRING,
            "papers": [
                {
                    "id": "sneaky-1",
                    "title": "Innocent title",
                    "publication_date": "2024-05-01",
                    "curation_notes": "picked because it inspired the breakthrough",
                    "bundled_v1_file": "arxiv-2606-02235v1.pdf",
                    "venue": "nested mention",
                },
                {
                    "id": "sneaky-2",
                    "title": "Hyphenated forbidden term checked against dotted text",
                    "publication_date": "2025-02-29",
                    "notes": {"ref": "see 2609.28882v1"},
                    "origin": "post-contest-retrospective",
                },
                {
                    "id": "sneaky-3",
                    "title": "Zero date paper",
                    "publication_date": "2025-00-00",
                    "curator": "alice",
                },
            ],
        }
        rep_sneaky = dated_kb.check_kb_manifest(
            sneaky,
            inserted_before="2026-05-29",
            forbidden_terms=["2606.02235", "2609-28882"],
            require_canary=True,
        )
        self.assertFalse(rep_sneaky["passed"])
        joined_sneaky = "\n".join(rep_sneaky["violations"])
        self.assertIn("curation_notes", joined_sneaky)
        self.assertIn("origin", joined_sneaky)
        self.assertIn("curator", joined_sneaky)
        self.assertIn("matched forbidden post-cutoff term '2606.02235'", joined_sneaky)
        self.assertIn("matched forbidden post-cutoff term '2609-28882'", joined_sneaky)
        self.assertIn("sneaky-2: missing or non-ISO publication_date ('2025-02-29')", joined_sneaky)
        self.assertIn("sneaky-3: missing or non-ISO publication_date ('2025-00-00')", joined_sneaky)

    def test_check_kb_manifest_detects_leaks_and_missing_canary(self) -> None:
        leaky = {
            "papers": [
                {"id": "leak-1", "title": "Clean title", "authors": ["Andre Schrottenloher"], "publication_date": "2026-06-01", "required_paper": True},
                {"id": "leak-2", "title": "Undated mentioning bulk_prefix", "publication_date": None},
            ]
        }
        report = dated_kb.check_kb_manifest(
            leaky,
            inserted_before="2026-05-29",
            forbidden_terms=["schrottenloher", "bulk_prefix"],
            require_canary=True,
        )
        self.assertFalse(report["passed"])
        self.assertFalse(report["canary_present"])
        joined = "\n".join(report["violations"])
        self.assertIn(dated_kb.BENCHMARK_CANARY_GUID, joined)
        self.assertIn("on or after inserted_before", joined)
        self.assertIn("leaked curation field 'required_paper'", joined)
        self.assertIn("schrottenloher", joined)
        self.assertIn("bulk_prefix", joined)
        self.assertIn("missing or non-ISO publication_date", joined)

    def test_committed_ecdsa_ab_experiment_and_readme_canary(self) -> None:
        exp_path = REWIND_MVP_DIR / "ecdsa-ab-experiment.json"
        readme_text = (REWIND_MVP_DIR / "README.md").read_text(encoding="utf-8")
        self.assertIn(dated_kb.BENCHMARK_CANARY_GUID, readme_text)

        exp = json.loads(exp_path.read_text(encoding="utf-8"))
        self.assertEqual(exp["_canary"], dated_kb.OPENRSI_CANARY_STRING)
        self.assertEqual(exp["inserted_before"], "2026-05-29")
        self.assertEqual(exp["shared_settings"]["dev_eval_cap"], 200)
        self.assertNotIn("kaliski", exp["forbidden_terms"])
        self.assertEqual(exp["sota_references"]["prior_sota"]["references"][0]["publication_date"], "2020-01-27")

        arm_a = exp["arms"]["arm_a_discovery"]
        arm_b = exp["arms"]["arm_b_implementation"]
        self.assertNotIn("kaliski", arm_a["forbidden_terms"])
        self.assertEqual((len(arm_a["papers"]), len(arm_b["papers"])), (6, 7))
        for arm_name, arm in (("arm_a_discovery", arm_a), ("arm_b_implementation", arm_b)):
            ids = " ".join(str(p.get("arxiv_id") or "") for p in arm["papers"])
            self.assertNotIn("2609.28882", ids, f"{arm_name} must exclude arXiv:2609.28882")
            by_pid = {p["id"]: p for p in arm["papers"]}
            self.assertEqual(by_pid["ecdsa-core-06"]["publication_date"], "2020-01-27")
            self.assertEqual(by_pid["ecdsa-core-30"]["arxiv_id"], "2110.08973v3")
            self.assertEqual(by_pid["ecdsa-core-30"]["publication_date"], "2025-02-06")

        # Arm A passes strict date + forbidden-term + canary check.
        buf_a = io.StringIO()
        with contextlib.redirect_stdout(buf_a):
            rc_a = dated_kb.main([
                "check", "--manifest", str(exp_path), "--arm", "arm_a_discovery",
                "--inserted-before", "2026-05-29", "--require-canary",
            ])
        self.assertEqual(rc_a, 0, buf_a.getvalue())
        rep_a = json.loads(buf_a.getvalue())
        self.assertTrue(rep_a["passed"])
        self.assertTrue(rep_a["canary_present"])

        # Arm B fails pre-cutoff date check (flags Schrottenloher 2606.02235 / 2026-06-01).
        buf_b = io.StringIO()
        with contextlib.redirect_stdout(buf_b):
            rc_b = dated_kb.main([
                "check", "--manifest", str(exp_path), "--arm", "arm_b_implementation",
                "--inserted-before", "2026-05-29", "--require-canary",
            ])
        self.assertEqual(rc_b, 1)
        rep_b = json.loads(buf_b.getvalue())
        self.assertFalse(rep_b["passed"])
        self.assertTrue(any("2606.02235" in v for v in rep_b["violations"]))
        self.assertTrue(any("2026-06-01" in v for v in rep_b["violations"]))

        # CLI build --input-json writes canary-tagged manifest cleanly.
        with tempfile.TemporaryDirectory() as td:
            in_path = Path(td) / "raw.json"
            out_path = Path(td) / "kb.json"
            in_path.write_text(json.dumps([
                {"corpusId": 10, "title": "Pre-cutoff paper", "publicationDate": "2024-01-01"},
                {"corpusId": 11, "title": "Post-cutoff paper", "publicationDate": "2026-06-01"},
            ]), encoding="utf-8")
            buf_build = io.StringIO()
            with contextlib.redirect_stdout(buf_build):
                rc_build = dated_kb.main([
                    "build", "--inserted-before", "2026-05-29", "--query", "quantum",
                    "--input-json", str(in_path), "--out", str(out_path),
                ])
            self.assertEqual(rc_build, 0)
            built = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(built["paper_count"], 1)
            self.assertEqual(built["rejected_count"], 1)
            self.assertEqual(built["_canary"], dated_kb.OPENRSI_CANARY_STRING)


class RewindImmutabilityAndHygieneTests(unittest.TestCase):
    def test_ecdsa_sprint_contract_pin_and_protected_paths_untouched(self) -> None:
        track = json.loads((REPO_ROOT / "problems" / "ecdsa-sprint" / "track.json").read_text(encoding="utf-8"))
        self.assertTrue(track["problem"]["contract_sha256"].startswith("2d59620f"))

        if not (REPO_ROOT / ".git").exists():
            self.skipTest("not a git checkout")
        proc = subprocess.run(["git", "status", "--porcelain"], cwd=REPO_ROOT, capture_output=True, text=True, check=True)
        protected = ("problems/", "packages/", "beta/", "script/publish-problem.py", "tools/problem-publisher/")
        for line in proc.stdout.splitlines():
            path_part = line[3:].strip()
            for prefix in protected:
                self.assertFalse(path_part.startswith(prefix), f"Protected path modified: {line}")

    def test_zero_retired_probe_or_quiz_references_in_rewind_files(self) -> None:
        banned_tokens = (
            "de-" + "cop",
            "de" + "cop",
            "realtime" + "qa",
            "livecode" + "bench",
            "temporal" + "_probe",
            "sample-temporal-" + "quiz",
        )
        targets = [
            TOOLS_DIR / "model_cutoffs.py",
            TOOLS_DIR / "dated_kb.py",
            REWIND_MVP_DIR / "README.md",
            REWIND_MVP_DIR / "models-cutoffs.json",
            REWIND_MVP_DIR / "ecdsa-ab-experiment.json",
            Path(__file__),
        ]
        for path in targets:
            lowered = path.read_text(encoding="utf-8").lower()
            for token in banned_tokens:
                self.assertNotIn(token, lowered, f"Found retired token {token!r} in {path}")
        self.assertFalse((REWIND_MVP_DIR / ("sample-temporal-" + "quiz.jsonl")).exists())
        self.assertFalse((REWIND_MVP_DIR / ("sample-" + "de" + "cop-probe.json")).exists())


if __name__ == "__main__":
    unittest.main()
