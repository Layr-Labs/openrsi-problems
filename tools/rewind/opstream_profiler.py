#!/usr/bin/env python3
"""Single-pass streaming O(Q) structural Op-stream profiler & classifier.

Implements Tier 2 macro-invariants for ecdsa-taxonomy-v1.0 (B1-B9 + hybrids)
without materializing full Op vectors in memory:
- Peak qubits (Q) & static Toffoli count (Tof_static = CCX + CCZ)
- Quiescent memory in Leg 1 (Q - W_min, Hold%) via 20 equal-op bitmasks
- Adjacent Fredkin CSWAP density (CSWAP/Tof) & CSWAP towers via 3-op ring buffer
- Uncomputation & Clifford ratios (Hmr/Tof, R/Tof, CX/Tof, Swap/Tof, CZ/Hmr)
- Streaming wire-alternation periodicity (rail_alt_periodicity) catching
  compile-time wire-relabeled Ping-Pong circuits where Swap/Tof == 0
- Mirror symmetry correlation (mirror_corr_all) & trailing-X nonce counter
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import struct
import sys
from typing import Any, Iterable, NamedTuple

TAXONOMY_VERSION = "ecdsa-taxonomy-v1.0"

MAGIC_RAW = b"QECCOPS1"
HEADER_STRUCT = struct.Struct("<8sQ")
OP_STRUCT = struct.Struct("<IIQQQQQQ")
OP_BYTES = OP_STRUCT.size  # 56 bytes

NO_QUBIT = (1 << 64) - 1
NO_BIT = (1 << 64) - 1

OP_NEG = 0
OP_REGISTER = 1
OP_APPEND_TO_REGISTER = 2
OP_BIT_INVERT = 3
OP_BIT_STORE0 = 4
OP_BIT_STORE1 = 5
OP_X = 6
OP_Z = 7
OP_CX = 8
OP_CZ = 9
OP_SWAP = 10
OP_R = 11
OP_HMR = 12
OP_CCX = 13
OP_CCZ = 14
OP_PUSH_CONDITION = 15
OP_POP_CONDITION = 16
OP_DEBUG_PRINT = 17

KMX_KINDS = {
    "NEG": OP_NEG,
    "REGISTER": OP_REGISTER,
    "APPEND_TO_REGISTER": OP_APPEND_TO_REGISTER,
    "BIT_INVERT": OP_BIT_INVERT,
    "BIT_STORE0": OP_BIT_STORE0,
    "BIT_STORE1": OP_BIT_STORE1,
    "X": OP_X,
    "Z": OP_Z,
    "CX": OP_CX,
    "CZ": OP_CZ,
    "SWAP": OP_SWAP,
    "R": OP_R,
    "HMR": OP_HMR,
    "CCX": OP_CCX,
    "CCZ": OP_CCZ,
    "PUSH_CONDITION": OP_PUSH_CONDITION,
    "POP_CONDITION": OP_POP_CONDITION,
    "DEBUG_PRINT": OP_DEBUG_PRINT,
}

NON_QUANTUM_KINDS = {
    OP_NEG,
    OP_REGISTER,
    OP_APPEND_TO_REGISTER,
    OP_BIT_INVERT,
    OP_BIT_STORE0,
    OP_BIT_STORE1,
    OP_PUSH_CONDITION,
    OP_POP_CONDITION,
    OP_DEBUG_PRINT,
}
CONDITIONAL_QUANTUM_KINDS = {OP_X, OP_Z, OP_CX, OP_CZ, OP_SWAP, OP_CCX, OP_CCZ}
MUTATING_TARGET_KINDS = {OP_X, OP_CX, OP_CCX}
NBINS = 20


class Op(NamedTuple):
    kind: int
    qc2: int = NO_QUBIT
    qc1: int = NO_QUBIT
    qt: int = NO_QUBIT
    ct: int = NO_BIT
    cc: int = NO_BIT


def pack_op(
    kind: int,
    qc2: int = NO_QUBIT,
    qc1: int = NO_QUBIT,
    qt: int = NO_QUBIT,
    ct: int = NO_BIT,
    cc: int = NO_BIT,
) -> bytes:
    """Serialize a single 56-byte QECCOPS1 Op record."""
    return OP_STRUCT.pack(kind, 0, qc2, qc1, qt, ct, cc, 0)


def write_ops_bin(path: Path, ops: Iterable[Op], count: int) -> None:
    """Write a QECCOPS1 binary Op stream to disk without buffering all ops in RAM."""
    with Path(path).open("wb") as stream:
        stream.write(HEADER_STRUCT.pack(MAGIC_RAW, count))
        written = 0
        for op in ops:
            stream.write(pack_op(op.kind, op.qc2, op.qc1, op.qt, op.ct, op.cc))
            written += 1
        if written != count:
            raise ValueError(f"Expected {count} ops, wrote {written}.")


def _pearson_corr(xs: list[int], ys: list[int]) -> float:
    n = len(xs)
    if n == 0:
        return 0.0
    mean_x = sum(xs) / n
    mean_y = sum(ys) / n
    num = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
    dx = sum((x - mean_x) ** 2 for x in xs)
    dy = sum((y - mean_y) ** 2 for y in ys)
    denom = math.sqrt(dx * dy)
    return 0.0 if denom == 0.0 else num / denom


def _jaccard_mask(a: int, b: int) -> float:
    union = (a | b).bit_count()
    if union == 0:
        return 0.0
    return (a & b).bit_count() / union


class StreamingOpProfiler:
    """Single-pass O(Q)-memory structural Op-stream profiler."""

    def __init__(
        self,
        total_ops: int,
        *,
        block_op_window: int = 800,
        block_min_mutated_qubits: int = 16,
    ) -> None:
        if type(total_ops) is not int or total_ops < 0:
            raise ValueError("total_ops must be a nonnegative integer.")
        self.total_ops = total_ops
        self.block_op_window = max(1, int(block_op_window))
        self.block_min_mutated_qubits = max(1, int(block_min_mutated_qubits))

        self.seen_ops = 0
        self.counts = [0] * 18
        self.max_q = -1
        self.cond_gates = 0
        self.cond_depth = 0
        self.cswap_motifs = 0
        self.tail_x_nonce = 0

        self.bin_tof = [0] * NBINS
        self.bin_cswap = [0] * NBINS
        self.bin_hmr = [0] * NBINS
        self.bin_active_bits = [0] * NBINS  # O(Q) bitmask per time bin

        # 3-op ring buffer for adjacent CX(a,b); CCX(c,b,a); CX(a,b) Fredkin motifs.
        self._prev2: tuple[int, int, int, int, int] | None = None  # (kind, qc2, qc1, qt, bin_idx)
        self._prev1: tuple[int, int, int, int, int] | None = None

        # O(Q) 3-block sliding window for Leg 1 rail_alt_periodicity (rho_alt).
        self._block_mask = 0
        self._block_ops = 0
        self._in_hmr_burst = False
        self._prev_block_2: int | None = None
        self._prev_block_1: int | None = None
        self._j1_sum = 0.0
        self._j1_count = 0
        self._j2_sum = 0.0
        self._j2_count = 0
        self._block_count = 0

    def _flush_rail_block(self) -> None:
        mask = self._block_mask
        self._block_mask = 0
        self._block_ops = 0
        self._in_hmr_burst = False
        if mask.bit_count() < self.block_min_mutated_qubits:
            return
        self._block_count += 1
        if self._prev_block_1 is not None:
            self._j1_sum += _jaccard_mask(self._prev_block_1, mask)
            self._j1_count += 1
        if self._prev_block_2 is not None:
            self._j2_sum += _jaccard_mask(self._prev_block_2, mask)
            self._j2_count += 1
        self._prev_block_2 = self._prev_block_1
        self._prev_block_1 = mask

    def feed(
        self,
        kind: int,
        qc2: int = NO_QUBIT,
        qc1: int = NO_QUBIT,
        qt: int = NO_QUBIT,
        ct: int = NO_BIT,
        cc: int = NO_BIT,
    ) -> None:
        """Ingest one Op in O(1) gate time and O(Q) total memory."""
        idx = self.seen_ops
        self.seen_ops += 1
        denom = self.total_ops if self.total_ops > 0 else max(1, self.seen_ops)
        bin_idx = min(NBINS - 1, (idx * NBINS) // denom)

        if 0 <= kind < 18:
            self.counts[kind] += 1

        if kind == OP_X:
            self.tail_x_nonce += 1
        else:
            self.tail_x_nonce = 0

        if kind == OP_PUSH_CONDITION:
            self.cond_depth += 1
        elif kind == OP_POP_CONDITION:
            self.cond_depth = max(0, self.cond_depth - 1)
        elif kind in CONDITIONAL_QUANTUM_KINDS and (cc != NO_BIT or self.cond_depth > 0):
            self.cond_gates += 1

        # Track peak qubit id across all referenced wires.
        for q in (qc2, qc1, qt):
            if q != NO_QUBIT and q > self.max_q:
                self.max_q = q

        # Adjacent Fredkin triple detection: prev2=CX(a,b), prev1=CCX(c,b,a), curr=CX(a,b).
        if (
            self._prev2 is not None
            and self._prev1 is not None
            and kind == OP_CX
            and self._prev2[0] == OP_CX
            and self._prev1[0] == OP_CCX
        ):
            p2_c1, p2_t = self._prev2[2], self._prev2[3]
            p1_c2, p1_c1, p1_t, p1_bin = self._prev1[1], self._prev1[2], self._prev1[3], self._prev1[4]
            if p2_c1 == qc1 and p2_t == qt and p1_t == p2_c1 and (p1_c1 == p2_t or p1_c2 == p2_t):
                self.cswap_motifs += 1
                self.bin_cswap[p1_bin] += 1

        self._prev2 = self._prev1
        self._prev1 = (kind, qc2, qc1, qt, bin_idx)

        if kind in NON_QUANTUM_KINDS:
            return

        if kind in (OP_CCX, OP_CCZ):
            self.bin_tof[bin_idx] += 1
        elif kind == OP_HMR:
            self.bin_hmr[bin_idx] += 1

        active = self.bin_active_bits[bin_idx]
        if qc2 != NO_QUBIT:
            active |= 1 << qc2
        if qc1 != NO_QUBIT:
            active |= 1 << qc1
        if qt != NO_QUBIT:
            active |= 1 << qt
        self.bin_active_bits[bin_idx] = active

        # Streaming rail-alternation periodicity inside Leg 1 (bins 1..8).
        if 1 <= bin_idx <= 8:
            if kind == OP_HMR:
                self._in_hmr_burst = True
            else:
                if self._in_hmr_burst and self._block_mask.bit_count() >= self.block_min_mutated_qubits:
                    self._flush_rail_block()
                if kind in MUTATING_TARGET_KINDS and qt != NO_QUBIT:
                    self._block_mask |= 1 << qt
                self._block_ops += 1
                if self._block_ops >= self.block_op_window:
                    self._flush_rail_block()
        elif bin_idx > 8 and self._block_mask:
            self._flush_rail_block()

    def finalize(self) -> dict[str, Any]:
        """Compute final Tier 2 profile summary dictionary."""
        if self._block_mask:
            self._flush_rail_block()

        peak_qubits = self.max_q + 1 if self.max_q >= 0 else 0
        tof = self.counts[OP_CCX] + self.counts[OP_CCZ]
        tof_denom = max(1, tof)
        ops_denom = max(1, self.seen_ops)
        hmr_denom = max(1, self.counts[OP_HMR])

        bin_active_q = [mask.bit_count() for mask in self.bin_active_bits]
        leg1_active = bin_active_q[1:9]
        min_leg1_q = min(leg1_active) if leg1_active else 0
        quiescent_leg1 = max(0, peak_qubits - min_leg1_q)
        hold_frac = quiescent_leg1 / max(1, peak_qubits)

        max_bin_cswap = max(self.bin_cswap) if self.bin_cswap else 0
        # Allow small synthetic streams as well as full circuits to form clean towers.
        tower_floor = 1 if self.seen_ops < 100_000 else 500
        cswap_towers = 0
        in_tower = False
        for count in self.bin_cswap:
            if max_bin_cswap >= tower_floor and count * 10 >= max_bin_cswap * 2:
                if not in_tower:
                    cswap_towers += 1
                    in_tower = True
            else:
                in_tower = False

        if self._j1_count > 0 and self._j2_count > 0:
            mean_j1 = self._j1_sum / self._j1_count
            mean_j2 = self._j2_sum / self._j2_count
            rho_alt = mean_j2 - mean_j1
        else:
            mean_j1 = 0.0
            mean_j2 = 0.0
            rho_alt = 0.0

        mirror_corr_all = _pearson_corr(self.bin_tof, list(reversed(self.bin_tof)))
        leg1_tof = sum(self.bin_tof[0:9])
        mid_tof = sum(self.bin_tof[9:11])
        leg2_tof = sum(self.bin_tof[11:20])

        return {
            "schema_version": 1,
            "taxonomy_version": TAXONOMY_VERSION,
            "total_ops": self.seen_ops,
            "peak_qubits": peak_qubits,
            "tof_static": tof,
            "counts": {
                "ccx": self.counts[OP_CCX],
                "ccz": self.counts[OP_CCZ],
                "cx": self.counts[OP_CX],
                "cz": self.counts[OP_CZ],
                "swap": self.counts[OP_SWAP],
                "x": self.counts[OP_X],
                "z": self.counts[OP_Z],
                "hmr": self.counts[OP_HMR],
                "r": self.counts[OP_R],
                "push_cond": self.counts[OP_PUSH_CONDITION],
            },
            "cswap_motifs": self.cswap_motifs,
            "cswap_towers": cswap_towers,
            "cond_gates": self.cond_gates,
            "tail_x_nonce": self.tail_x_nonce,
            "quiescent_leg1": quiescent_leg1,
            "hold_frac": round(hold_frac, 5),
            "rail_alt_periodicity": round(rho_alt, 5),
            "rail_alt_stats": {
                "blocks": self._block_count,
                "mean_j1": round(mean_j1, 5),
                "mean_j2": round(mean_j2, 5),
            },
            "ratios": {
                "ccz_frac": round(self.counts[OP_CCZ] / tof_denom, 5),
                "hmr_per_tof": round(self.counts[OP_HMR] / tof_denom, 5),
                "r_per_tof": round(self.counts[OP_R] / tof_denom, 5),
                "cz_per_hmr": round(self.counts[OP_CZ] / hmr_denom, 5),
                "swap_per_tof": round(self.counts[OP_SWAP] / tof_denom, 5),
                "cswap_per_tof": round(self.cswap_motifs / tof_denom, 5),
                "cx_per_tof": round(self.counts[OP_CX] / tof_denom, 5),
                "cond_gate_frac": round(self.cond_gates / ops_denom, 5),
            },
            "phase_structure": {
                "leg1_tof_frac": round(leg1_tof / tof_denom, 4),
                "mid_tof_frac": round(mid_tof / tof_denom, 4),
                "leg2_tof_frac": round(leg2_tof / tof_denom, 4),
                "mirror_corr_all": round(mirror_corr_all, 4),
                "bin_active_q": bin_active_q,
                "bin_tof": list(self.bin_tof),
                "bin_cswap": list(self.bin_cswap),
                "bin_hmr": list(self.bin_hmr),
            },
        }


def profile_ops_iter(
    ops: Iterable[Op],
    total_ops: int,
    *,
    block_op_window: int = 800,
    block_min_mutated_qubits: int = 16,
) -> dict[str, Any]:
    """Stream an iterable of Op tuples through StreamingOpProfiler in O(Q) memory."""
    profiler = StreamingOpProfiler(
        total_ops,
        block_op_window=block_op_window,
        block_min_mutated_qubits=block_min_mutated_qubits,
    )
    for op in ops:
        profiler.feed(op.kind, op.qc2, op.qc1, op.qt, op.ct, op.cc)
    return profiler.finalize()


def profile_ops_bin(
    path: Path,
    *,
    chunk_ops: int = 4096,
    block_op_window: int = 800,
    block_min_mutated_qubits: int = 16,
) -> dict[str, Any]:
    """Stream a raw QECCOPS1 binary file in fixed chunks using O(Q) memory."""
    with Path(path).open("rb") as stream:
        header = stream.read(HEADER_STRUCT.size)
        if len(header) != HEADER_STRUCT.size:
            raise ValueError("Truncated QECCOPS1 header.")
        magic, count = HEADER_STRUCT.unpack(header)
        if magic != MAGIC_RAW:
            raise ValueError(f"Unsupported ops.bin magic {magic!r}; expected {MAGIC_RAW!r}.")
        profiler = StreamingOpProfiler(
            count,
            block_op_window=block_op_window,
            block_min_mutated_qubits=block_min_mutated_qubits,
        )
        remaining = count
        while remaining > 0:
            take = min(remaining, chunk_ops)
            raw = stream.read(take * OP_BYTES)
            if len(raw) != take * OP_BYTES:
                raise ValueError("Truncated QECCOPS1 payload.")
            for kind, _pad, qc2, qc1, qt, ct, cc, _pad2 in OP_STRUCT.iter_unpack(raw):
                profiler.feed(kind, qc2, qc1, qt, ct, cc)
            remaining -= take
    return profiler.finalize()


def _parse_kmx_line(line: str) -> Op | None:
    parts = line.split()
    if not parts:
        return None
    kind = KMX_KINDS.get(parts[0])
    if kind is None:
        return None
    qc2 = qc1 = qt = NO_QUBIT
    ct = cc = NO_BIT
    qs: list[int] = []
    for token in parts[1:]:
        if token.startswith("q") and token[1:].isdigit():
            qs.append(int(token[1:]))
        elif token[:1] in ("c", "b") and token[1:].isdigit():
            val = int(token[1:])
            if ct == NO_BIT and kind in (OP_APPEND_TO_REGISTER, OP_BIT_INVERT, OP_BIT_STORE0, OP_BIT_STORE1, OP_HMR):
                ct = val
            else:
                cc = val
    if kind in (OP_X, OP_Z, OP_R, OP_HMR, OP_APPEND_TO_REGISTER) and qs:
        qt = qs[0]
    elif kind in (OP_CX, OP_CZ, OP_SWAP) and len(qs) >= 2:
        qc1, qt = qs[0], qs[1]
    elif kind in (OP_CCX, OP_CCZ) and len(qs) >= 3:
        qc2, qc1, qt = qs[0], qs[1], qs[2]
    return Op(kind, qc2, qc1, qt, ct, cc)


def profile_kmx(
    path: Path,
    *,
    block_op_window: int = 800,
    block_min_mutated_qubits: int = 16,
) -> dict[str, Any]:
    """Stream a text .kmx circuit file in O(Q) memory (two streaming line passes)."""
    total = 0
    with Path(path).open("r", encoding="utf-8") as stream:
        for line in stream:
            if _parse_kmx_line(line) is not None:
                total += 1
    profiler = StreamingOpProfiler(
        total,
        block_op_window=block_op_window,
        block_min_mutated_qubits=block_min_mutated_qubits,
    )
    with Path(path).open("r", encoding="utf-8") as stream:
        for line in stream:
            op = _parse_kmx_line(line)
            if op is not None:
                profiler.feed(op.kind, op.qc2, op.qc1, op.qt, op.ct, op.cc)
    return profiler.finalize()


def classify_profile(profile: dict[str, Any]) -> dict[str, Any]:
    """Classify a Tier 2 structural profile into ecdsa-taxonomy-v1.0 (B1-B9 + hybrids)."""
    q = int(profile["peak_qubits"])
    tof = int(profile["tof_static"])
    quiescent = int(profile["quiescent_leg1"])
    hold_frac = float(profile["hold_frac"])
    towers = int(profile["cswap_towers"])
    rho_alt = float(profile.get("rail_alt_periodicity", 0.0))
    ratios = profile["ratios"]
    csw = float(ratios["cswap_per_tof"])
    hmr = float(ratios["hmr_per_tof"])
    rr = float(ratios["r_per_tof"])
    cx = float(ratios["cx_per_tof"])
    sw = float(ratios["swap_per_tof"])

    reasons: list[str] = []
    confidence = "high"

    if q >= 2000:
        axis_b_id = "B1"
        primary_family = "kaliski-eea"
        if hmr == 0.0:
            subfamily = "kaliski-bennett"
            reasons.append(f"Q={q}>=2000, Hmr/Tof=0.000 (pure Bennett)")
        else:
            subfamily = "kaliski-two-pass"
            reasons.append(f"Q={q}>=2000, cswap_towers={towers}, Hmr/Tof={hmr:.3f}")
    elif q <= 1080 and tof >= 10_000_000:
        axis_b_id = "B2"
        primary_family = "packed-euclid"
        subfamily = "packed-euclid"
        reasons.append(f"Q={q}<=1080 and Tof_static={tof}>=10M (low-Q packed Euclidean corner)")
    elif quiescent == 256 and towers == 4 and tof < 5_000_000 and q <= 1120:
        if q < 960:
            axis_b_id = "Hybrid(B8+B2)"
            primary_family = "divsteps-ring-hybrid"
            subfamily = "lilypad-frogtail"
            reasons.append(f"Q={q}<960, Q-W_min=256 (exact tape-free bystander), 4 CSWAP towers, CX/Tof={cx:.2f}")
        else:
            axis_b_id = "Hybrid(B6+B1)"
            primary_family = "skycof-hybrid"
            subfamily = "skywalk-cofactors"
            reasons.append(f"Q={q} in [960,1120], Q-W_min=256 (exact tape-free bystander), 4 CSWAP towers")
    elif q <= 1065 and 1_500_000 <= tof <= 6_000_000 and towers == 4 and 290 <= quiescent <= 340:
        axis_b_id = "B8"
        primary_family = "divsteps-safegcd"
        subfamily = "divsteps-60q-stack"
        reasons.append(
            f"Q={q}<=1065, Tof={tof} in [1.5M,6M], Q-W_min={quiescent} in [290,340] (60q stack), 4 CSWAP towers"
        )
    elif hold_frac >= 0.38:
        # Record-and-replay transcript regime (Hold% ~40-54%).
        if csw < 0.005 and hmr >= 0.85 and (sw >= 0.50 or (sw < 0.05 and rho_alt >= 0.45)):
            axis_b_id = "B5"
            primary_family = "ping-pong-div"
            if sw < 0.05:
                subfamily = "ping-pong-wire-relabeled"
                reasons.append(
                    f"Hold={hold_frac*100:.1f}%, CSWAP/Tof={csw:.4f}, Hmr/Tof={hmr:.3f}, "
                    f"Swap/Tof={sw:.3f} with rail_alt_periodicity={rho_alt:.3f}>=0.45 (wire-relabeled Ping-Pong)"
                )
            else:
                subfamily = "ping-pong-explicit-swap"
                reasons.append(
                    f"Hold={hold_frac*100:.1f}%, CSWAP/Tof={csw:.4f}, Hmr/Tof={hmr:.3f}, Swap/Tof={sw:.3f}"
                )
        elif tof <= 1_350_000 and cx >= 7.0 and hmr < 0.85 and (rho_alt < 0.35 or csw >= 0.05):
            axis_b_id = "B7"
            primary_family = "leapfrog-2adic"
            if csw < 0.02 and rr < 0.01:
                subfamily = "leapfrog-post-pack"
                reasons.append(
                    f"Hold={hold_frac*100:.1f}%, Tof={tof}<=1.35M, CX/Tof={cx:.2f}>=7.0, "
                    f"Hmr/Tof={hmr:.3f}<0.85, post-pack R/Tof={rr:.4f}"
                )
            else:
                subfamily = "leapfrog-barrel"
                reasons.append(
                    f"Hold={hold_frac*100:.1f}%, Tof={tof}<=1.35M, CX/Tof={cx:.2f}>=7.0, "
                    f"Hmr/Tof={hmr:.3f}<0.85, CSWAP/Tof={csw:.3f}"
                )
        elif csw >= 0.35 and cx >= 5.0 and tof < 1_150_000:
            axis_b_id = "B6"
            primary_family = "gcd-skywalk"
            subfamily = "skywalk-heo"
            reasons.append(
                f"Hold={hold_frac*100:.1f}%, Tof={tof}<1.15M, CSWAP/Tof={csw:.3f}>=0.35, CX/Tof={cx:.2f}"
            )
        elif q >= 1450 or (tof > 1_600_000 and q >= 1190 and cx <= 4.5 and hmr >= 0.45):
            axis_b_id = "B3"
            primary_family = "dialog-gcd"
            subfamily = "dialog-gcd-base3"
            reasons.append(
                f"Hold={hold_frac*100:.1f}%, Q={q}, Tof={tof}, CSWAP/Tof={csw:.3f}, CX/Tof={cx:.2f}, Hmr/Tof={hmr:.3f}"
            )
        elif cx <= 4.5:
            axis_b_id = "B4"
            primary_family = "jump-k-dialog"
            subfamily = "jump-k-dialog-base5"
            reasons.append(
                f"Hold={hold_frac*100:.1f}%, Q={q}, Tof={tof}, CSWAP/Tof={csw:.3f}, CX/Tof={cx:.2f}<=4.5"
            )
        else:
            axis_b_id = "Novel-Unlisted"
            primary_family = "novel-unlisted"
            subfamily = "unclassified-replay"
            confidence = "low"
            reasons.append(
                f"Record-and-replay regime (Hold={hold_frac*100:.1f}%) outside calibrated B3-B7 envelopes"
            )
    else:
        axis_b_id = "Novel-Unlisted"
        primary_family = "novel-unlisted"
        subfamily = "unclassified"
        confidence = "low"
        reasons.append(
            f"Q={q}, Tof={tof}, Q-W_min={quiescent} ({hold_frac*100:.1f}%), CSWAP/Tof={csw:.3f}, towers={towers}"
        )

    return {
        "taxonomy_version": TAXONOMY_VERSION,
        "axis_b_id": axis_b_id,
        "primary_family": primary_family,
        "subfamily": subfamily,
        "confidence": confidence,
        "reasons": reasons,
        "metrics": {
            "peak_qubits": q,
            "tof_static": tof,
            "quiescent_leg1": quiescent,
            "hold_frac": hold_frac,
            "cswap_per_tof": csw,
            "cswap_towers": towers,
            "hmr_per_tof": hmr,
            "r_per_tof": rr,
            "cx_per_tof": cx,
            "swap_per_tof": sw,
            "rail_alt_periodicity": rho_alt,
            "tail_x_nonce": int(profile.get("tail_x_nonce", 0)),
        },
    }


def profile_and_classify_bin(path: Path, **kwargs: Any) -> dict[str, Any]:
    """Profile a QECCOPS1 binary file and classify it into ecdsa-taxonomy-v1.0."""
    profile = profile_ops_bin(path, **kwargs)
    return {"profile": profile, "classification": classify_profile(profile)}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stream-profile and classify a circuit Op stream.")
    parser.add_argument("path", type=Path, help="Path to a QECCOPS1 .bin file or .kmx file.")
    parser.add_argument("--kmx", action="store_true", help="Parse input as text .kmx instead of binary QECCOPS1.")
    args = parser.parse_args(argv)
    profile = profile_kmx(args.path) if args.kmx else profile_ops_bin(args.path)
    result = {"profile": profile, "classification": classify_profile(profile)}
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
