"""Offline unit tests for rewind timelines, cutoffs, leak checks, Op profiler, and additive contracts."""
from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "script") not in sys.path:
    sys.path.insert(0, str(ROOT / "script"))

import check_contract as contract
import problem as author
from tools.rewind import kb_leak_check, opstream_profiler, timeline_verify


def _emit_synthetic_stream(
    *,
    peak_qubits: int,
    leg1_active_qubits: int,
    tof_per_bin: list[int],
    cswap_per_bin: list[int],
    hmr_per_bin: list[int],
    cx_extra_per_tof: float,
    swap_per_tof: float,
    r_per_tof: float = 0.0,
    alternate_rails: bool = False,
    tail_x_nonce: int = 0,
) -> tuple[list[opstream_profiler.Op], int]:
    """Build a compact synthetic Op stream matching exact Tier 2 structural invariants."""
    Op = opstream_profiler.Op
    ops: list[opstream_profiler.Op] = []
    # Touch max qubit in bin 0 so peak_qubits is exact while Leg 1 bins 1..8 stay at leg1_active_qubits.
    max_q = peak_qubits - 1

    # Choose two disjoint 32-qubit rails inside [0, leg1_active_qubits) for alternation tests.
    rail_a_start = 0
    rail_b_start = 64

    for b in range(20):
        bin_ops: list[opstream_profiler.Op] = []
        if b == 0:
            # Establish peak_qubits across bin 0.
            bin_ops.append(Op(opstream_profiler.OP_X, qt=max_q))
            for q in range(0, min(peak_qubits, 512), 16):
                bin_ops.append(Op(opstream_profiler.OP_X, qt=q))

        active_span = leg1_active_qubits if 1 <= b <= 8 else max(leg1_active_qubits, peak_qubits - 64)
        active_span = min(active_span, peak_qubits)

        # Ensure exact active-qubit count in bins 1..8 by touching wires [0, active_span).
        if 1 <= b <= 8:
            if alternate_rails:
                # Emit 4 alternating rounds per bin: even rounds mutate rail A (0..31),
                # odd rounds mutate rail B (64..95), each ending in an Hmr burst, with
                # zero Swap gates (compile-time wire relabeling).
                n_tof = tof_per_bin[b]
                n_hmr = hmr_per_bin[b]
                tof_per_round = max(1, n_tof // 4)
                cx_per_round = max(32, int(round(tof_per_round * cx_extra_per_tof)))
                hmr_per_round = max(1, n_hmr // 4)
                for rnd in range(4):
                    start = rail_a_start if rnd % 2 == 0 else rail_b_start
                    other = rail_b_start if rnd % 2 == 0 else rail_a_start
                    for idx in range(tof_per_round):
                        off = idx % 32
                        bin_ops.append(
                            Op(opstream_profiler.OP_CCX, qc2=other + off, qc1=other + ((off + 1) % 32), qt=start + off)
                        )
                    for idx in range(cx_per_round):
                        off = idx % 32
                        bin_ops.append(Op(opstream_profiler.OP_CX, qc1=other + off, qt=start + off))
                    for idx in range(hmr_per_round):
                        bin_ops.append(Op(opstream_profiler.OP_HMR, qt=start + (idx % 32), ct=0))
                # Touch remaining wires in [0, active_span) using Z (non-mutating target for rail_alt).
                for q in (*range(32, 64), *range(96, active_span)):
                    bin_ops.append(Op(opstream_profiler.OP_Z, qt=q))
                ops.append((b, bin_ops))
                continue
            for q in range(active_span):
                bin_ops.append(Op(opstream_profiler.OP_Z, qt=q))

        n_cswap = cswap_per_bin[b]
        n_tof = tof_per_bin[b]
        n_hmr = hmr_per_bin[b]

        # Emit Fredkin CSWAP triples (each contributes 1 CCX + 2 CX + 1 CSWAP motif).
        for idx in range(n_cswap):
            a = idx % max(3, min(active_span - 2, 100))
            b_q = a + 1
            c_q = a + 2
            bin_ops.append(Op(opstream_profiler.OP_CX, qc1=a, qt=b_q))
            bin_ops.append(Op(opstream_profiler.OP_CCX, qc2=c_q, qc1=b_q, qt=a))
            bin_ops.append(Op(opstream_profiler.OP_CX, qc1=a, qt=b_q))

        # Emit remaining standalone CCX gates (not flanked by matching CX pairs).
        standalone_tof = max(0, n_tof - n_cswap)
        for idx in range(standalone_tof):
            a = idx % max(3, min(active_span - 2, 100))
            bin_ops.append(Op(opstream_profiler.OP_CCX, qc2=a, qc1=a + 1, qt=a + 2))

        # Emit extra CX gates to hit target CX/Tof ratio.
        already_cx = 2 * n_cswap + (128 if (1 <= b <= 8 and alternate_rails) else 0)
        desired_cx = int(round(n_tof * cx_extra_per_tof))
        for idx in range(max(0, desired_cx - already_cx)):
            a = idx % max(2, min(active_span - 1, 100))
            bin_ops.append(Op(opstream_profiler.OP_CX, qc1=a, qt=a + 1))

        # Emit Swap gates.
        desired_swap = int(round(n_tof * swap_per_tof))
        for idx in range(desired_swap):
            a = idx % max(2, min(active_span - 1, 100))
            bin_ops.append(Op(opstream_profiler.OP_SWAP, qc1=a, qt=a + 1))

        # Emit Hmr gates (subtracting those already emitted in alternating rounds).
        already_hmr = 4 if (1 <= b <= 8 and alternate_rails) else 0
        for idx in range(max(0, n_hmr - already_hmr)):
            bin_ops.append(Op(opstream_profiler.OP_HMR, qt=idx % active_span, ct=0))

        # Emit R gates.
        desired_r = int(round(n_tof * r_per_tof))
        for idx in range(desired_r):
            bin_ops.append(Op(opstream_profiler.OP_R, qt=idx % active_span))

        ops.append((b, bin_ops))

    # Equalize per-bin op lengths with benign NEG ops so each synthetic bin lands cleanly in bin b!
    max_len = max(len(chunk) for _, chunk in ops) + (tail_x_nonce if tail_x_nonce else 0)
    flat: list[opstream_profiler.Op] = []
    for b, chunk in ops:
        pad_needed = max_len - len(chunk) - (tail_x_nonce if b == 19 else 0)
        flat.extend(chunk)
        if pad_needed > 0:
            flat.extend([Op(opstream_profiler.OP_NEG)] * pad_needed)
        if b == 19 and tail_x_nonce > 0:
            flat.extend([Op(opstream_profiler.OP_X, qt=0)] * tail_x_nonce)
    return flat, len(flat)


class TimelineVerifyTests(unittest.TestCase):
    def setUp(self):
        self.timeline_path = ROOT / "rewind/ecdsa-fail/timeline.json"
        self.cutoffs_path = ROOT / "rewind/ecdsa-fail/cutoffs.json"
        self.timeline_doc = timeline_verify.read_strict_json(self.timeline_path)
        self.cutoffs_doc = timeline_verify.read_strict_json(self.cutoffs_path)

    def test_canonical_rewind_timeline_and_cutoffs_pass(self):
        report = timeline_verify.verify_files(self.timeline_path, self.cutoffs_path)
        self.assertTrue(report["passed"], report["errors"])
        self.assertEqual(report["errors"], [])

        # Verify C1 and C3b frozen constants and buffers.
        c1 = report["cutoffs"]["C1"]
        self.assertEqual(c1["cutoff_utc"], "2026-05-29T00:00:00Z")
        self.assertGreaterEqual(c1["buffer_hours_to_earliest_breakthrough"], 58.0)
        self.assertGreaterEqual(c1["buffer_hours_to_immutable_fallback"], 85.0)

        c3b = report["cutoffs"]["C3b"]
        self.assertEqual(c3b["cutoff_utc"], "2026-10-06T00:00:00Z")
        self.assertGreaterEqual(c3b["buffer_hours_to_earliest_breakthrough"], 27.0)

        # Verify exact C1 4-vertex hull coordinates & tie rules.
        c1_rule = self.cutoffs_doc["cutoffs"]["C1"]["pass_rule"]
        self.assertEqual(
            [(v["peak_qubits"], v["avg_toffoli"], v["exact_tie_allowed"]) for v in c1_rule["vertices"]],
            [
                (1175, 2700000, False),
                (1192, 2392355, True),
                (1425, 2100000, False),
                (1446, 1864038, True),
            ],
        )
        self.assertEqual(c1_rule["m_shots"], 100000)
        self.assertEqual(c1_rule["k_max"], 31)
        self.assertEqual(c1_rule["dev_k_max"], 2)

        # Verify C3b Prior SOTA and 2-branch hull caps.
        c3b_cfg = self.cutoffs_doc["cutoffs"]["C3b"]
        self.assertEqual(c3b_cfg["prior_sota"]["product_display"], "1.108B")
        branches = {b["branch_id"]: b for b in c3b_cfg["pass_rule"]["branches"]}
        self.assertEqual((branches["leapfrog-2adic"]["k_max"], branches["leapfrog-2adic"]["dev_k_max"]), (190, 5))
        self.assertEqual((branches["divsteps-safegcd"]["k_max"], branches["divsteps-safegcd"]["dev_k_max"]), (31, 2))

        # CLI execution succeeds with exit code 0.
        proc = subprocess.run(
            [sys.executable, str(ROOT / "tools/rewind/timeline_verify.py"),
             str(self.timeline_path), str(self.cutoffs_path)],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertTrue(json.loads(proc.stdout)["passed"])

    def test_detects_post_cutoff_leak_in_pre_cutoff_anchors(self):
        broken = copy.deepcopy(self.cutoffs_doc)
        broken["cutoffs"]["C1"]["pre_cutoff_anchor_ids"].append("ecdsa-fail-62ae3d00")
        report = timeline_verify.validate_cutoffs(broken, self.timeline_doc)
        self.assertFalse(report["passed"])
        self.assertTrue(any("post-cutoff leak" in err or "overlapping" in err for err in report["errors"]))

        broken_c3b = copy.deepcopy(self.cutoffs_doc)
        broken_c3b["cutoffs"]["C3b"]["excluded_buffer_ids"].remove("ecdsa-fail-skywalk-pr499")
        broken_c3b["cutoffs"]["C3b"]["pre_cutoff_anchor_ids"].append("ecdsa-fail-skywalk-pr499")
        report2 = timeline_verify.validate_cutoffs(broken_c3b, self.timeline_doc)
        self.assertFalse(report2["passed"])
        self.assertTrue(any("post-cutoff leak" in err for err in report2["errors"]))

    def test_detects_violated_24h_epva_buffer(self):
        broken = copy.deepcopy(self.cutoffs_doc)
        # Only 10.76h before Schrottenloher Inria GitLab EPVA (2026-05-31T10:45:38Z).
        broken["cutoffs"]["C1"]["cutoff_utc"] = "2026-05-31T00:00:00Z"
        broken["cutoffs"]["C1"]["excluded_buffer_ids"] = []
        report = timeline_verify.validate_cutoffs(broken, self.timeline_doc)
        self.assertFalse(report["passed"])
        self.assertTrue(any("24h buffer violated" in err for err in report["errors"]))

        broken_c3b = copy.deepcopy(self.cutoffs_doc)
        # Only 15.29h before Leapfrog PR #500 (2026-10-07T03:17:27Z).
        broken_c3b["cutoffs"]["C3b"]["cutoff_utc"] = "2026-10-06T12:00:00Z"
        report2 = timeline_verify.validate_cutoffs(broken_c3b, self.timeline_doc)
        self.assertFalse(report2["passed"])
        self.assertTrue(any("24h buffer violated" in err for err in report2["errors"]))

    def test_rejects_bare_t_metric_and_malformed_pareto_hull(self):
        bad_tl = copy.deepcopy(self.timeline_doc)
        bad_tl["entries"][1]["metrics"]["T"] = 12345
        errors, _ = timeline_verify.validate_timeline(bad_tl)
        self.assertTrue(any("bare-T" in err for err in errors))

        bad_cutoffs = copy.deepcopy(self.cutoffs_doc)
        # Make V2 dominated by V1 (higher Q AND higher Tof).
        bad_cutoffs["cutoffs"]["C1"]["pass_rule"]["vertices"][1]["avg_toffoli"] = 2800000
        report = timeline_verify.validate_cutoffs(bad_cutoffs, self.timeline_doc)
        self.assertFalse(report["passed"])
        self.assertTrue(any("non-dominance" in err for err in report["errors"]))

        # Reject boolean peak_qubits or pre-cutoff derived exact_tie_allowed=True.
        bad_bool = copy.deepcopy(self.cutoffs_doc)
        bad_bool["cutoffs"]["C1"]["pass_rule"]["vertices"][0]["exact_tie_allowed"] = True
        report_bool = timeline_verify.validate_cutoffs(bad_bool, self.timeline_doc)
        self.assertFalse(report_bool["passed"])
        self.assertTrue(any("exact_tie_allowed=false" in err for err in report_bool["errors"]))


class KbLeakCheckTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def _make_clean_c1_fixture(self, name: str = "task-c1") -> tuple[Path, Path, Path]:
        task_dir = self.root / name
        (task_dir / "content/problem").mkdir(parents=True)
        (task_dir / "src/point_add").mkdir(parents=True)
        (task_dir / "content/problem/description.md").write_text(
            "# Reversible secp256k1 Point-Addition Circuit Optimization\n"
            "Minimize average executed Toffoli count and peak live qubits.\n",
            encoding="utf-8",
        )
        (task_dir / "content/problem/NOTICE").write_text(
            "ZKP ECC (DOI: 10.5281/zenodo.19196956), CC BY 4.0.\n",
            encoding="utf-8",
        )
        (task_dir / "src/point_add/mod.rs").write_text(
            "pub fn build() -> Vec<u8> { Vec::new() }\n",
            encoding="utf-8",
        )
        manifest_path = self.root / f"{name}-kb-manifest.json"
        manifest_path.write_text(
            json.dumps({
                "schema_version": 1,
                "cutoff_id": "C1",
                "entries": [
                    {
                        "id": "arXiv:2603.28846v2",
                        "epva_utc": "2026-03-30T17:59:25Z",
                        "pinned_version_utc": "2026-04-15T16:50:58Z",
                    },
                    {
                        "id": "ePrint:2026/280",
                        "epva_utc": "2026-02-17T00:26:08Z",
                        "pinned_version_utc": "2026-02-17T00:26:08Z",
                        "latest_revision_utc": "2026-06-04T08:50:54Z",
                        "mutable_revision_risk": True,
                        "retrieval_evidence_sha256": "a" * 64,
                    },
                ],
            }),
            encoding="utf-8",
        )
        kb_text_dir = self.root / f"{name}-kb-text"
        kb_text_dir.mkdir()
        (kb_text_dir / "2603.28846v2.txt").write_text(
            "References: arXiv:2306.08585v1 and ePrint 2020/077.\n",
            encoding="utf-8",
        )
        return task_dir, manifest_path, kb_text_dir

    def test_clean_deidentified_fixture_passes_all_gates(self):
        task_a, manifest, kb_text = self._make_clean_c1_fixture("c1-disc")
        task_b = self.root / "c1-impl"
        shutil.copytree(task_a, task_b)
        (task_b / "content/problem/additional-context.md").write_text(
            "Additional pre-registered condition note.\n",
            encoding="utf-8",
        )

        report = kb_leak_check.run_leak_checks(
            cutoff_id="C1",
            cutoff_utc="2026-05-29T00:00:00Z",
            task_dir=task_a,
            manifest_path=manifest,
            kb_text_dir=kb_text,
            compare_condition_dir=task_b,
        )
        self.assertTrue(report["passed"], report)
        for gate in ("L1", "L3", "L4", "L5"):
            self.assertTrue(report["gates"][gate]["passed"], report["gates"][gate])

    def test_gate_l3_catches_injected_provenance_and_post_cutoff_ids(self):
        for leaked_token in ("ecdsa.fail", "62ae3d00", "2606.02235"):
            with self.subTest(leaked_token=leaked_token):
                task_dir, _, _ = self._make_clean_c1_fixture(f"leak-{leaked_token.replace('.', '-')}")
                (task_dir / "content/problem/description.md").write_text(
                    f"Reference leak test containing {leaked_token} inside prompt.\n",
                    encoding="utf-8",
                )
                l3 = kb_leak_check.check_gate_l3_lexical(task_dir, "C1")
                self.assertFalse(l3["passed"])
                self.assertTrue(any(f["term"].lower() == leaked_token.lower() for f in l3["findings"]))

    def test_gate_l3_subtraction_export_allows_condition_delta_only(self):
        task_dir, _, _ = self._make_clean_c1_fixture("c1-impl-sub")
        (task_dir / "content/problem/description.md").write_text(
            "Reference added: arXiv:2606.02235v1 by Schrottenloher.\n",
            encoding="utf-8",
        )
        sub_export = {
            "cutoffs": {
                "C1": {
                    "condition_delta_subtractions": {
                        "C1-Implementation": ["2606.02235", "schrottenloher"],
                    }
                }
            }
        }
        # Without subtraction -> fails; with C1-Implementation subtraction -> passes.
        self.assertFalse(kb_leak_check.check_gate_l3_lexical(task_dir, "C1")["passed"])
        self.assertTrue(
            kb_leak_check.check_gate_l3_lexical(
                task_dir, "C1", subtraction_export=sub_export, condition="C1-Implementation"
            )["passed"]
        )
        # Still catches unsubtracted provenance key even under C1-Implementation!
        (task_dir / "src/point_add/mod.rs").write_text("// from 62ae3d00\n", encoding="utf-8")
        res = kb_leak_check.check_gate_l3_lexical(
            task_dir, "C1", subtraction_export=sub_export, condition="C1-Implementation"
        )
        self.assertFalse(res["passed"])
        self.assertTrue(any(f["term"] == "62ae3d00" for f in res["findings"]))

    def test_gates_l1_l4_l5_catch_temporal_isolation_and_diff_violations(self):
        task_dir, manifest_path, kb_text = self._make_clean_c1_fixture("l1-l4-l5")

        # L1: post-cutoff manifest timestamp, unverified mutable ePrint, spotlighting key, post-cutoff text ID.
        bad_manifest = json.loads(manifest_path.read_text())
        bad_manifest["required_paper"] = "arXiv:2606.02235v1"
        bad_manifest["entries"].append({
            "id": "arXiv:2606.02235v1",
            "epva_utc": "2026-05-31T10:45:38Z",
        })
        del bad_manifest["entries"][1]["retrieval_evidence_sha256"]
        (kb_text / "leak.txt").write_text("See arXiv:2606.02235v1 and 2026/1128.\n", encoding="utf-8")
        l1 = kb_leak_check.check_gate_l1_temporal(
            bad_manifest, "2026-05-29T00:00:00Z", cutoff_id="C1", kb_text_dir=kb_text
        )
        self.assertFalse(l1["passed"])
        kinds = {f["kind"] for f in l1["findings"]}
        self.assertTrue({"spotlighting_key", "post_cutoff_timestamp", "unverified_mutable_revision",
                         "post_cutoff_arxiv_id_in_text", "post_cutoff_eprint_id_in_text"} <= kinds)

        # L4: .git dir, .pdf, kb.sqlite, legacy knowledge-base/v1.json, fiat_shamir_seed.
        (task_dir / ".git").mkdir()
        (task_dir / "paper.pdf").write_bytes(b"%PDF-1.4")
        (task_dir / "kb.sqlite").write_bytes(b"SQLite format 3\0")
        (task_dir / "content/problem/knowledge-base").mkdir(parents=True)
        (task_dir / "content/problem/knowledge-base/v1.json").write_text("{}\n")
        (task_dir / "src/point_add/eval.rs").write_text("let s = fiat_shamir_seed(&ops);\n")
        l4 = kb_leak_check.check_gate_l4_isolation(task_dir)
        self.assertFalse(l4["passed"])
        l4_kinds = {f["kind"] for f in l4["findings"]}
        self.assertTrue({"forbidden_directory", "forbidden_pdf_in_task", "forbidden_sqlite_in_task",
                         "forbidden_curated_kb_file", "fiat_shamir_seed_present"} <= l4_kinds)

        # L5: unauthorized content diff across condition directories.
        cond_a, _, _ = self._make_clean_c1_fixture("cond-a")
        cond_b = self.root / "cond-b"
        shutil.copytree(cond_a, cond_b)
        (cond_b / "src/point_add/mod.rs").write_text("// changed evaluator logic\n")
        l5 = kb_leak_check.check_gate_l5_diff_invariance(cond_a, cond_b)
        self.assertFalse(l5["passed"])
        self.assertTrue(any(f["path"] == "src/point_add/mod.rs" for f in l5["findings"]))


class OpstreamProfilerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def test_streaming_binary_roundtrip_and_wire_relabeled_pingpong(self):
        # Construct a synthetic wire-relabeled Ping-Pong circuit with ZERO Swap gates and ZERO CSWAPs,
        # alternating mutations between disjoint rails so rail_alt_periodicity >= 0.45 triggers B5!
        tof_bins = [60] * 20
        cswap_bins = [0] * 20
        hmr_bins = [57] * 20  # Hmr/Tof = 0.95
        ops, count = _emit_synthetic_stream(
            peak_qubits=1320,
            leg1_active_qubits=720,  # quiescent = 600 (45.5% Hold)
            tof_per_bin=tof_bins,
            cswap_per_bin=cswap_bins,
            hmr_per_bin=hmr_bins,
            cx_extra_per_tof=8.0,
            swap_per_tof=0.0,  # wire-relabeled: zero Swap gates!
            alternate_rails=True,
            tail_x_nonce=96,
        )
        bin_path = self.root / "relabeled_pingpong.bin"
        opstream_profiler.write_ops_bin(bin_path, ops, count)

        result = opstream_profiler.profile_and_classify_bin(bin_path, chunk_ops=128)
        profile = result["profile"]
        cls = result["classification"]

        self.assertEqual(profile["total_ops"], count)
        self.assertEqual(profile["peak_qubits"], 1320)
        self.assertEqual(profile["quiescent_leg1"], 600)
        self.assertEqual(profile["cswap_motifs"], 0)
        self.assertEqual(profile["ratios"]["swap_per_tof"], 0.0)
        self.assertEqual(profile["tail_x_nonce"], 96)
        self.assertGreaterEqual(profile["rail_alt_periodicity"], 0.45)
        self.assertEqual(cls["axis_b_id"], "B5")
        self.assertEqual(cls["primary_family"], "ping-pong-div")
        self.assertEqual(cls["subfamily"], "ping-pong-wire-relabeled")

        # Also verify .kmx streaming parser detects Fredkin CSWAP and peak qubits cleanly.
        kmx_path = self.root / "sample.kmx"
        kmx_path.write_text(
            "CX q1 q2\nCCX q3 q2 q1\nCX q1 q2\nHMR q4 c0\nX q2000\n",
            encoding="utf-8",
        )
        kmx_prof = opstream_profiler.profile_kmx(kmx_path)
        self.assertEqual(kmx_prof["peak_qubits"], 2001)
        self.assertEqual(kmx_prof["cswap_motifs"], 1)
        self.assertEqual(kmx_prof["counts"]["hmr"], 1)

    def test_streaming_separation_across_synthetic_families(self):
        # 1. Kaliski (B1) — streamed directly from generator.
        ops_kaliski, n_k = _emit_synthetic_stream(
            peak_qubits=2715,
            leg1_active_qubits=1638,
            tof_per_bin=[50] * 20,
            cswap_per_bin=[0, 16, 16, 0, 16, 16, 0, 0, 0, 0, 0, 16, 16, 0, 16, 16, 0, 0, 0, 0],
            hmr_per_bin=[30] * 20,
            cx_extra_per_tof=3.8,
            swap_per_tof=0.28,
        )
        prof_k = opstream_profiler.profile_ops_iter((op for op in ops_kaliski), n_k)
        cls_k = opstream_profiler.classify_profile(prof_k)
        self.assertEqual(cls_k["axis_b_id"], "B1")
        self.assertEqual(cls_k["primary_family"], "kaliski-eea")
        self.assertEqual(prof_k["cswap_towers"], 4)

        # 2. Dialog-GCD (B3) — record-and-replay, 2 CSWAP towers, Q=1698.
        ops_dialog, n_d = _emit_synthetic_stream(
            peak_qubits=1698,
            leg1_active_qubits=989,  # Hold = 41.8%
            tof_per_bin=[60] * 20,
            cswap_per_bin=[0, 14, 14, 14, 14, 14, 14, 14, 0, 0, 0, 14, 14, 14, 14, 14, 14, 14, 0, 0],
            hmr_per_bin=[45] * 20,
            cx_extra_per_tof=3.5,
            swap_per_tof=0.23,
        )
        cls_d = opstream_profiler.classify_profile(opstream_profiler.profile_ops_iter(ops_dialog, n_d))
        self.assertEqual(cls_d["axis_b_id"], "B3")
        self.assertEqual(cls_d["primary_family"], "dialog-gcd")

        # 3. Ping-Pong with explicit Swap (B5).
        ops_pp, n_pp = _emit_synthetic_stream(
            peak_qubits=1321,
            leg1_active_qubits=730,
            tof_per_bin=[60] * 20,
            cswap_per_bin=[0] * 20,
            hmr_per_bin=[60] * 20,
            cx_extra_per_tof=8.2,
            swap_per_tof=0.75,
        )
        cls_pp = opstream_profiler.classify_profile(opstream_profiler.profile_ops_iter(ops_pp, n_pp))
        self.assertEqual(cls_pp["axis_b_id"], "B5")
        self.assertEqual(cls_pp["subfamily"], "ping-pong-explicit-swap")

        # 4. GCD Skywalk (B6) — high CSWAP/Tof ~ 0.42, CX/Tof ~ 6.0, Hold ~ 51%.
        ops_sky, n_sky = _emit_synthetic_stream(
            peak_qubits=1172,
            leg1_active_qubits=574,  # quiescent = 598 (51.0%)
            tof_per_bin=[50] * 20,
            cswap_per_bin=[0, 22, 22, 22, 22, 22, 22, 22, 22, 0, 0, 22, 22, 22, 22, 22, 22, 22, 22, 0],
            hmr_per_bin=[29] * 20,
            cx_extra_per_tof=6.0,
            swap_per_tof=0.21,
        )
        prof_sky = opstream_profiler.profile_ops_iter(ops_sky, n_sky)
        prof_sky["tof_static"] = 978_000  # realistic full-scale Tof_static
        cls_sky = opstream_profiler.classify_profile(prof_sky)
        self.assertEqual(cls_sky["axis_b_id"], "B6")
        self.assertEqual(cls_sky["primary_family"], "gcd-skywalk")

        # 5. Leapfrog (B7) — unoptimized 1.05M Tof + post-pack 760k Tof (zero R, fused CSWAPs).
        ops_lf, n_lf = _emit_synthetic_stream(
            peak_qubits=1243,
            leg1_active_qubits=695,  # quiescent = 548 (44.1%)
            tof_per_bin=[50] * 20,
            cswap_per_bin=[13] * 20,
            hmr_per_bin=[37] * 20,  # Hmr/Tof = 0.74
            cx_extra_per_tof=7.5,
            swap_per_tof=0.25,
            r_per_tof=0.68,
        )
        prof_lf = opstream_profiler.profile_ops_iter(ops_lf, n_lf)
        prof_lf["tof_static"] = 1_050_000  # tests relaxed 1.35M unoptimized Leapfrog ceiling
        cls_lf = opstream_profiler.classify_profile(prof_lf)
        self.assertEqual(cls_lf["axis_b_id"], "B7")
        self.assertEqual(cls_lf["primary_family"], "leapfrog-2adic")

        # 6. Divsteps 60q-stack (B8) — Q=935, Q-W_min=316, 4 CSWAP towers, Tof=4.0M.
        ops_div, n_div = _emit_synthetic_stream(
            peak_qubits=935,
            leg1_active_qubits=619,  # quiescent = 316 in [290, 340]
            tof_per_bin=[50] * 20,
            cswap_per_bin=[0, 15, 15, 0, 15, 15, 0, 0, 0, 0, 0, 15, 15, 0, 15, 15, 0, 0, 0, 0],
            hmr_per_bin=[28] * 20,
            cx_extra_per_tof=7.2,
            swap_per_tof=0.0,
        )
        prof_div = opstream_profiler.profile_ops_iter(ops_div, n_div)
        prof_div["tof_static"] = 4_000_000
        cls_div = opstream_profiler.classify_profile(prof_div)
        self.assertEqual(cls_div["axis_b_id"], "B8")
        self.assertEqual(cls_div["primary_family"], "divsteps-safegcd")
        self.assertEqual(prof_div["cswap_towers"], 4)

    def test_calibrated_reference_table_and_hybrids_classify_cleanly(self):
        cases = [
            # (label, profile_dict, expected_axis_b)
            ("c6f6d2c7", {"peak_qubits": 3595, "tof_static": 101_280_000, "quiescent_leg1": 1013, "hold_frac": 0.282,
                          "cswap_towers": 2, "rail_alt_periodicity": 0.0,
                          "ratios": {"cswap_per_tof": 0.104, "hmr_per_tof": 0.0, "r_per_tof": 0.231, "cx_per_tof": 1.8, "swap_per_tof": 0.055}}, "B1"),
            ("trailmix_jump", {"peak_qubits": 1169, "tof_static": 2_080_000, "quiescent_leg1": 557, "hold_frac": 0.476,
                               "cswap_towers": 2, "rail_alt_periodicity": 0.1,
                               "ratios": {"cswap_per_tof": 0.276, "hmr_per_tof": 0.257, "r_per_tof": 0.353, "cx_per_tof": 2.58, "swap_per_tof": 0.204}}, "B4"),
            ("ba5aa9b6_skycof", {"peak_qubits": 1066, "tof_static": 2_031_000, "quiescent_leg1": 256, "hold_frac": 0.240,
                                 "cswap_towers": 4, "rail_alt_periodicity": 0.0,
                                 "ratios": {"cswap_per_tof": 0.326, "hmr_per_tof": 0.643, "r_per_tof": 0.030, "cx_per_tof": 6.69, "swap_per_tof": 0.0}}, "Hybrid(B6+B1)"),
            ("1d3bf2b6_postpack", {"peak_qubits": 1223, "tof_static": 760_000, "quiescent_leg1": 554, "hold_frac": 0.453,
                                   "cswap_towers": 4, "rail_alt_periodicity": 0.1,
                                   "ratios": {"cswap_per_tof": 0.005, "hmr_per_tof": 0.702, "r_per_tof": 0.0, "cx_per_tof": 10.53, "swap_per_tof": 0.001}}, "B7"),
            ("b0462641_lilypad", {"peak_qubits": 872, "tof_static": 2_554_000, "quiescent_leg1": 256, "hold_frac": 0.294,
                                  "cswap_towers": 4, "rail_alt_periodicity": 0.0,
                                  "ratios": {"cswap_per_tof": 0.273, "hmr_per_tof": 0.572, "r_per_tof": 0.005, "cx_per_tof": 7.56, "swap_per_tof": 0.001}}, "Hybrid(B8+B2)"),
            ("shrunken_pz", {"peak_qubits": 1050, "tof_static": 32_252_000, "quiescent_leg1": 322, "hold_frac": 0.307,
                             "cswap_towers": 2, "rail_alt_periodicity": 0.0,
                             "ratios": {"cswap_per_tof": 0.240, "hmr_per_tof": 0.090, "r_per_tof": 0.029, "cx_per_tof": 1.11, "swap_per_tof": 0.024}}, "B2"),
        ]
        for label, prof, expected in cases:
            with self.subTest(circuit=label):
                self.assertEqual(opstream_profiler.classify_profile(prof)["axis_b_id"], expected)


class AdditiveContractAndImmutabilityTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def test_existing_contracts_and_digests_are_byte_unchanged(self):
        # 1. packages/ecdsa.fail/package-dev-v1 contract_sha256 is unchanged.
        pset = author.json_read(ROOT / "packages/ecdsa.fail/package-dev-v1/problem-set.json")
        self.assertEqual(
            contract.digest(pset),
            "2d59620f857749945f3fb8880c39c4cb8f90465a1bac6cee6b54fbb7d7453a6f",
        )
        # 2. problems/ecdsa.fail source digest is 100% unchanged (rewind/ is outside problems/).
        ecdsa_files = author.source_files(ROOT / "problems/ecdsa.fail")
        self.assertEqual(
            author.digest(ecdsa_files),
            "b68fc63718554c61bc94cb8f1eda9d8f89f8d15c5f395c1430f6511967e4e9d5",
        )
        # 3. Existing ecdsa-sprint track output is byte-identical with no extra keys.
        sprint = contract.research_track(ROOT / "problems/ecdsa-sprint", author)
        self.assertEqual(sprint["run_limits"], {"max_seconds": 1200, "max_model_credits": 20})
        self.assertNotIn("experiment", sprint)
        self.assertNotIn("rewind", sprint)

        # 4. Existing package-dev-v1 environment score output has no extra keys.
        env = contract.environment(ROOT / "packages/ecdsa.fail/package-dev-v1/files", author)
        self.assertEqual(
            env["score"],
            {"name": "Toffoli × peak qubits", "unit": "", "kind": "integer", "direction": "minimize"},
        )

    def test_additive_rewind_track_and_multi_metric_environment_validate(self):
        cutoffs = timeline_verify.read_strict_json(ROOT / "rewind/ecdsa-fail/cutoffs.json")
        track_dir = self.root / "rewind-track"
        shutil.copytree(ROOT / "problems/ecdsa-sprint", track_dir)
        base = author.json_read(track_dir / "track.json")
        extended = {
            **base,
            "id": "rewind-c1-discovery",
            "run_limits": {
                "max_seconds": 7200,
                "max_model_credits": 36,
                "max_dev_evaluations": 40,
            },
            "experiment": {
                "id": "ecdsa-rewind-pilot-v1",
                "condition": "C1-Discovery",
                "comparison_group_key": "C1:blank_scaffold_v1:36usd",
                "cutoff_id": "C1",
                "cutoff_utc": "2026-05-29T00:00:00Z",
                "starting_code_type": "blank_scaffold_v1",
                "kb_id": "kb-c1-dated-v1",
                "kb_manifest_sha256": "b" * 64,
                "preregistered_n": 5,
            },
            "rewind": {
                "cutoff_id": "C1",
                "cutoff_utc": "2026-05-29T00:00:00Z",
                "condition": "C1-Discovery",
                "starting_code_type": "blank_scaffold_v1",
                "eligible_tiers": ["Tier A-Immutable", "Tier A-Alias"],
                "attribution_gated": False,
            },
        }
        author.write_json(track_dir / "track.json", extended)
        parsed = contract.research_track(track_dir, author)
        self.assertEqual(parsed["run_limits"]["max_dev_evaluations"], 40)
        self.assertEqual(parsed["rewind"]["cutoff_id"], "C1")

        # Invalid track metadata fails closed.
        for bad_edit in (
            {"run_limits": {**extended["run_limits"], "max_dev_evaluations": True}},
            {"run_limits": {**extended["run_limits"], "max_dev_evaluations": 0}},
            {"experiment": {**extended["experiment"], "starting_code_type": "unknown_scaffold"}},
            {"rewind": {**extended["rewind"], "cutoff_utc": "2026-05-29"}},
            {"rewind": {**extended["rewind"], "eligible_tiers": ["Tier X"]}},
            {"rewind": {**extended["rewind"], "attribution_gated": "no"}},
        ):
            author.write_json(track_dir / "track.json", {**extended, **bad_edit})
            with self.subTest(bad_edit=bad_edit), self.assertRaises(ValueError):
                contract.research_track(track_dir, author)

        # Multi-metric environment.json with C1 pareto-hull-v1 and C3b two-branch-hull-v1.
        prob_dir = self.root / "rewind-problem"
        shutil.copytree(ROOT / "examples/addition-chain", prob_dir)
        env_raw = author.json_read(prob_dir / "environment.json")
        for cutoff_key in ("C1", "C3b"):
            env_ext = copy.deepcopy(env_raw)
            env_ext["score"]["components"] = [
                {"id": "peak_qubits", "name": "Peak live qubits", "kind": "integer", "direction": "minimize"},
                {"id": "avg_toffoli", "name": "Average executed Toffoli", "kind": "integer", "direction": "minimize"},
            ]
            env_ext["score"]["pass_rule"] = cutoffs["cutoffs"][cutoff_key]["pass_rule"]
            author.write_json(prob_dir / "environment.json", env_ext)
            parsed_env = contract.environment(prob_dir, author)
            self.assertEqual(len(parsed_env["score"]["components"]), 2)
            self.assertEqual(parsed_env["score"]["pass_rule"]["kind"],
                             cutoffs["cutoffs"][cutoff_key]["pass_rule"]["kind"])

        # Reject dominated Pareto hull inside environment.json.
        bad_env = copy.deepcopy(env_raw)
        bad_rule = copy.deepcopy(cutoffs["cutoffs"]["C1"]["pass_rule"])
        bad_rule["vertices"][1]["avg_toffoli"] = 2700001
        bad_env["score"]["pass_rule"] = bad_rule
        author.write_json(prob_dir / "environment.json", bad_env)
        with self.assertRaisesRegex(ValueError, "non-dominated"):
            contract.environment(prob_dir, author)

    def test_tla_guarded_publisher_files_have_zero_drift(self):
        check_path = ROOT / ".agents/skills/published-releases-never-change-bytes/check.py"
        spec = importlib.util.spec_from_file_location("tla_publish_check", check_path)
        tla_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(tla_mod)

        for rel_path, expected_sha in {**tla_mod.COVERED_FILES, **tla_mod.CONTEXT_FILES}.items():
            actual_sha = hashlib.sha256((ROOT / rel_path).read_bytes()).hexdigest()
            self.assertEqual(actual_sha, expected_sha, f"Guarded file drifted: {rel_path}")

    def test_public_repo_hygiene_in_rewind_files(self):
        import re
        # Verify public rewind artifacts contain no internal service names or raw IPv4 addresses.
        forbidden = [
            "openrsi-space-" + "verifier",
            "jobs." + "sqlite",
            "release_" + "readiness",
            "guest." + "py",
            "controller." + "py",
        ]
        ipv4_re = re.compile(r"\b(?:\d{1,3}\.){3}\d{1,3}\b")
        scan_roots = [ROOT / "rewind", ROOT / "tools/rewind"]
        for scan_root in scan_roots:
            for path in sorted(scan_root.rglob("*")):
                if not path.is_file() or "__pycache__" in path.parts:
                    continue
                text = path.read_text(encoding="utf-8")
                for token in forbidden:
                    self.assertNotIn(token, text, f"Forbidden internal token {token!r} found in {path}")
                self.assertIsNone(ipv4_re.search(text), f"Raw IPv4 address found in {path}")


if __name__ == "__main__":
    unittest.main()
