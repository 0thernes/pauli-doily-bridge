# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate deterministic publication-grade vector PDF figures from verified JSON receipts."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
MEDIA_DIR = ROOT / "docs" / "media"
MEDIA_DIR.mkdir(parents=True, exist_ok=True)


def _save_fig(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight")
    fig.savefig(MEDIA_DIR / f"{stem}.png", dpi=200, bbox_inches="tight", facecolor="white")
    plt.close(fig)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def fig1_35cuts_parity() -> None:
    ds = json.loads((ROOT / "fixtures" / "pauli-doily-bridge-v2.json").read_text(encoding="utf-8"))
    pairs = ds["eight_qubit_solid"]["rank4_edge_pairs_1based"]

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(10.5, 3.2), layout="constrained")

    # Panel A: 35-cut alternating rank census
    ranks = [0, 2, 4]
    counts = [ds["summary"]["rank_histogram"][str(r)] for r in ranks]
    bars = ax1.bar(
        ["Rank 0\n(1278|3456)", "Rank 2\n(Degenerate)", "Rank 4\n(Doily Pairs)"],
        counts,
        color=["#a62b2b", "#b8892b", "#0f5c64"],
        edgecolor="#1a2126",
        linewidth=0.8,
        width=0.58,
    )
    for b, c in zip(bars, counts, strict=True):
        ax1.text(b.get_x() + b.get_width() / 2, c + 0.45, str(c), ha="center", va="bottom", fontweight="bold")
    ax1.set_ylim(0, 22)
    ax1.set_ylabel("Number of balanced 4+4 cuts")
    ax1.set_title("(a) Exact 35-cut alternating rank census")
    ax1.spines[["top", "right"]].set_visible(False)
    ax1.grid(axis="y", color="#e3e6e4", linewidth=0.6)
    ax1.set_axisbelow(True)

    # Panel B: Negative-line distribution across all 32 projected 4-qubit linear doilies
    neg_hist = ds["summary"]["projected_negative_line_histogram"]
    xs = [int(k) for k in neg_hist.keys()]
    ys = [neg_hist[str(k)] for k in xs]
    bars2 = ax2.bar(
        [f"{x} neg.\nlines" for x in xs],
        ys,
        color=["#1b6b3a", "#0f5c64", "#2f4f75"],
        edgecolor="#1a2126",
        linewidth=0.8,
        width=0.55,
    )
    for b, c in zip(bars2, ys, strict=True):
        ax2.text(b.get_x() + b.get_width() / 2, c + 0.4, str(c), ha="center", va="bottom", fontweight="bold")
    ax2.set_ylim(0, 20)
    ax2.set_ylabel("Projected 4-qubit linear doilies")
    ax2.set_title("(b) Negative lines across 32 doilies (all d=3)")
    ax2.spines[["top", "right"]].set_visible(False)
    ax2.grid(axis="y", color="#e3e6e4", linewidth=0.6)
    ax2.set_axisbelow(True)

    # Panel C: 8-vertex rank-4 slot-pair parity graph (8 edges) with 1236|4578 highlighted
    left_set = {1, 2, 3, 6}
    angles = [math.pi / 2 - (s - 1) * 2 * math.pi / 8 for s in range(1, 9)]
    coords = {s: (math.cos(a), math.sin(a)) for s, a in zip(range(1, 9), angles, strict=True)}
    for u, v in pairs:
        x0, y0 = coords[u]
        x1, y1 = coords[v]
        in_l = u in left_set and v in left_set
        in_r = u not in left_set and v not in left_set
        if in_l:
            ax3.plot([x0, x1], [y0, y1], color="#0f5c64", linewidth=2.3, zorder=3)
        elif in_r:
            ax3.plot([x0, x1], [y0, y1], color="#b8892b", linewidth=2.0, zorder=3)
        else:
            ax3.plot([x0, x1], [y0, y1], color="#8f989e", linewidth=1.1, linestyle="--", zorder=1)
    for s in range(1, 9):
        x, y = coords[s]
        is_l = s in left_set
        ax3.scatter(
            [x], [y], s=210, zorder=4,
            facecolor="#0f5c64" if is_l else "#fbf3df",
            edgecolor="#08363b" if is_l else "#9a6b16",
            linewidth=1.4,
        )
        ax3.text(x, y, str(s), ha="center", va="center", fontsize=8.5, fontweight="bold",
                 color="white" if is_l else "#4a3308", zorder=5)
    ax3.set_xlim(-1.35, 1.35)
    ax3.set_ylim(-1.42, 1.32)
    ax3.set_aspect("equal")
    ax3.axis("off")
    ax3.text(0, -1.32, "8 edges: 1 in L (teal), 1 in R (gold), 6 cross", ha="center", va="center", fontsize=7.6, color="#3a464d")
    ax3.set_title("(c) Slot-pair parity graph (1236|4578)")

    _save_fig(fig, "fig1_35cuts_parity")


def fig2_moonlab_parity() -> None:
    wasm = json.loads((ROOT / "results" / "moonlab_wasm_replay.json").read_text(encoding="utf-8"))
    pilot = json.loads((ROOT / "results" / "moonlab_pilot_receipt.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.3), layout="constrained")

    # Panel A: Clean vs Mutated divergence (log scale bar chart)
    labels = [
        "Wrong-parity mass\n(31,680 clean probs)",
        "Max |Moonlab − NumPy|\n(3,960 clean circuits)",
        "Max norm error\n|ΣP − 1|",
        "Mutation: wire swap\n(max prob diff)",
        "Mutation: sign flip\n(L1 error on XX,ZZ,YY)",
    ]
    vals = [
        1e-16,  # exact 0 plotted at machine-eps floor with explicit 'exact 0' label
        wasm["max_abs_error_vs_numpy_dense_projectors"],
        wasm["max_normalization_error"],
        wasm["negative_controls"]["wire_swap_mutation_max_diff"],
        wasm["negative_controls"]["wrong_sign_mutation_l1_error"],
    ]
    cols = ["#1b6b3a", "#0f5c64", "#2f4f75", "#b8892b", "#a62b2b"]
    y_pos = np.arange(len(labels))
    ax1.barh(y_pos, vals, color=cols, edgecolor="#1a2126", linewidth=0.7, height=0.58)
    ax1.set_xscale("log")
    ax1.set_xlim(5e-17, 20)
    ax1.set_yticks(y_pos, labels)
    ax1.invert_yaxis()
    ax1.set_xlabel("Error / divergence magnitude (log scale)")
    ax1.set_title("(a) Moonlab WASM 495-context parity & mutation controls")
    for idx, v in enumerate(vals):
        txt = "exact 0" if idx == 0 else f"{v:.2e}" if v < 1e-3 else f"{v:.3f}"
        ax1.text(v * 1.45, idx, txt, va="center", ha="left", fontsize=8.0, fontweight="bold")
    ax1.spines[["top", "right"]].set_visible(False)
    ax1.grid(axis="x", color="#e3e6e4", linewidth=0.6)
    ax1.set_axisbelow(True)

    # Panel B: Moonlab XXZ Spin Dimer Local QWC vs Full Bell-Context Variance at Delta = 1.0
    spin_d1 = [r for r in pilot["modelChecks"] if r["kind"] == "spin" and r["delta"] == 1]
    states = [r["state"] for r in spin_d1]
    loc_v = [r["localVariance"] for r in spin_d1]
    full_v = [r["fullVariance"] for r in spin_d1]
    x = np.arange(len(states))
    w = 0.36
    ax2.bar(x - w / 2, loc_v, width=w, label="Local QWC (3 bases)", color="#b8892b", edgecolor="#1a2126", linewidth=0.7)
    ax2.bar(x + w / 2, full_v, width=w, label="Full Bell Context (1 basis)", color="#0f5c64", edgecolor="#1a2126", linewidth=0.7)
    ax2.set_xticks(x, states, rotation=20, ha="right")
    ax2.set_ylabel("Estimator variance (120 shots)")
    ax2.set_title("(b) XXZ dimer (Δ=1): local QWC vs Bell doily grouping")
    ax2.legend(frameon=False, loc="upper right")
    ax2.spines[["top", "right"]].set_visible(False)
    ax2.grid(axis="y", color="#e3e6e4", linewidth=0.6)
    ax2.set_axisbelow(True)

    _save_fig(fig, "fig2_moonlab_parity")


def fig3_qgt_spectroscopy() -> None:
    spec = json.loads((ROOT / "results" / "spectroscopy_receipt.json").read_text(encoding="utf-8"))
    rows = spec["model"]["rows"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.2), layout="constrained")
    for ax, n, title in (
        (ax1, 2, "(a) 2-spin dimer: single allowed gap (tight equality)"),
        (ax2, 4, "(b) 4-spin alternating chain: multi-peak separation"),
    ):
        sub = [r for r in rows if r["spins"] == n and r["drive"] == "staggered pair"]
        hs = [r["h_over_J"] for r in sub]
        low = [r["metric_lower_bound_from_variance_and_response"] for r in sub]
        exact = [r["metric_spectral"] for r in sub]
        qgtl = [r["metric_native_qgtl"] for r in sub]
        upp = [r["variance_over_global_gap_squared"] for r in sub]

        ax.plot(hs, upp, "--", color="#a62b2b", linewidth=1.3, label=r"Upper bound $M_0/\Delta_{\min}^2$")
        ax.plot(hs, exact, "-", color="#0f5c64", linewidth=2.0, label=r"Exact QGT $g = \sum w_n/\Delta_n^2$")
        ax.scatter(hs, qgtl, marker="o", s=34, facecolor="white", edgecolor="#0f5c64", linewidth=1.3, zorder=5, label="Native QGTL C kernel")
        ax.plot(hs, low, ":", color="#9a6b16", linewidth=1.8, label=r"Cauchy–Schwarz $M_{-1}^2/M_0$")
        ax.set_xlabel(r"Staggered field $h / J$")
        ax.set_ylabel(r"Quantum geometric metric $g$")
        ax.set_title(title)
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(color="#e3e6e4", linewidth=0.6)
        ax.legend(frameon=False, fontsize=7.6)

    _save_fig(fig, "fig3_qgt_spectroscopy")


def fig4_verification_stack() -> None:
    import matplotlib.patches as patches

    fig, ax = plt.subplots(figsize=(10.4, 3.35), layout="constrained")
    ax.set_xlim(0, 10.4)
    ax.set_ylim(0, 3.35)
    ax.axis("off")

    boxes = [
        (0.15, 2.05, 3.1, 1.05, "#e2f1f2", "#0f5c64",
         "Layer 1: Zero-Mathlib Lean 4.35.0",
         "31 audited decls (QCB-001..004)\nStrictly [propext, Quot.sound]\nZero Classical.choice · Zero sorry"),
        (3.65, 2.05, 3.1, 1.05, "#e6f5ec", "#1b6b3a",
         "Layer 2: 6 Independent Kernels",
         "lake check & comparator --paranoid\nlean · leanchecker · lean4lean\nnanoda · con-leche · con-ron"),
        (7.15, 2.05, 3.1, 1.05, "#fbf3df", "#9a6b16",
         "Layer 3: Adversarial Controls",
         "4 NonVacuity + 7 Adversarial thms\nLive sorry & custom-axiom CI tamper\n6/6 isolated Python source mutants"),
        (0.15, 0.35, 3.1, 1.15, "#eef2fa", "#2f4f75",
         "Layer 4: 4 Executable Engines",
         "Safe Rust (0 deps, 3-OS) · ISO C11\n(ASan/UBSan + 100k fuzz) · NumPy\nDense Projectors · Naive Oracle"),
        (3.65, 0.35, 3.1, 1.15, "#e2f1f2", "#0f5c64",
         "Layer 5: Live Moonlab WASM 1.2.1",
         "33 doilies · 495 signed contexts\n3,960 Clifford circuits · 31,680 probs\nMax diff 1.11e-15 · wrong-par = 0"),
        (7.15, 0.35, 3.1, 1.15, "#f5eef8", "#5a3278",
         "Layer 6: Cryptographic Provenance",
         "FNV-1a 2d6e76ef4b00f0e0 · SHA-256\nDigiCert RFC 3161 .tsr · Bitcoin .ots\nSLSA Attestation · SWHID · Pages"),
    ]

    for x, y, w, h, fc, ec, title, body in boxes:
        rect = patches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.06,rounding_size=0.10",
            facecolor=fc, edgecolor=ec, linewidth=1.4,
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h - 0.20, title, ha="center", va="top",
                fontsize=8.8, fontweight="bold", color="#1a2126")
        ax.text(x + w / 2, y + h - 0.44, body, ha="center", va="top",
                fontsize=7.6, color="#2d3a42", linespacing=1.3)

    arrow_kw = dict(arrowstyle="->,head_width=0.22,head_length=0.28", color="#4b5a63", lw=1.4)
    ax.annotate("", xy=(3.60, 2.57), xytext=(3.30, 2.57), arrowprops=arrow_kw)
    ax.annotate("", xy=(7.10, 2.57), xytext=(6.80, 2.57), arrowprops=arrow_kw)
    ax.annotate("", xy=(3.60, 0.92), xytext=(3.30, 0.92), arrowprops=arrow_kw)
    ax.annotate("", xy=(7.10, 0.92), xytext=(6.80, 0.92), arrowprops=arrow_kw)
    ax.annotate("", xy=(1.70, 1.56), xytext=(1.70, 2.00), arrowprops=arrow_kw)
    ax.annotate("", xy=(5.20, 1.56), xytext=(5.20, 2.00), arrowprops=arrow_kw)
    ax.annotate("", xy=(8.70, 1.56), xytext=(8.70, 2.00), arrowprops=arrow_kw)

    _save_fig(fig, "fig4_verification_stack")


def main() -> None:
    fig1_35cuts_parity()
    fig2_moonlab_parity()
    fig3_qgt_spectroscopy()
    fig4_verification_stack()
    for f in sorted(FIG_DIR.glob("*.pdf")):
        print(f"Generated {f.name}: {f.stat().st_size:,} bytes")
    for f in sorted(MEDIA_DIR.glob("*.png")):
        print(f"Generated docs/media/{f.name}: {f.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
