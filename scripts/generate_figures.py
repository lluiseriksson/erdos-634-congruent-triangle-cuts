#!/usr/bin/env python3
"""Generate 3 publication-quality 300-DPI figures from certificates/*.json."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS = REPO_ROOT / "certificates"
FIGS = REPO_ROOT / "figures"


def load_cert(name: str) -> dict:
    with open(CERTS / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
            "legend.fontsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.dpi": 300,
        }
    )


def make_fig1() -> None:
    c01 = load_cert("C01_cyclotomic_sweep_200.json")
    c13 = load_cert("C13_cyclotomic_chebyshev_degrees.json")
    stats = c01["per_n_stats"]

    ns = [r["n"] for r in stats]
    counts = [r["triples"] for r in stats]
    degens = [r["degen"] for r in stats]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    ax1.plot(ns, counts, color="#1f4e78", linewidth=1.6, label="Coprime scalene non-right triples")
    degen_ns = [n for n, d in zip(ns, degens) if d > 0]
    degen_cs = [c for c, d in zip(counts, degens) if d > 0]
    degen_ds = [d for d in degens if d > 0]
    ax1.scatter(
        degen_ns,
        degen_cs,
        color="#c0392b",
        s=55,
        zorder=5,
        label="Moduli with rank-2 degeneracies (n in {8,10,12,18,24,30,60})",
    )
    ax1.axvline(60, color="#c0392b", linestyle="--", linewidth=1.0, alpha=0.7)
    ax1.text(64, max(counts) * 0.84, "n >= 61: 0 degeneracies\n(178,522 triples total)", color="#7f1d1d", fontsize=8.5,
             bbox={"facecolor": "white", "edgecolor": "#c0392b", "alpha": 0.9, "lw": 0.6, "pad": 3.0})
    offsets = {8: (4, 340), 10: (8, 620), 12: (12, 920), 18: (18, 420), 24: (25, 760), 30: (33, 1080), 60: (66, 420)}
    for n, c, d in zip(degen_ns, degen_cs, degen_ds):
        tx, ty = offsets[n]
        ax1.annotate(
            f"n={n} ({d})",
            xy=(n, c),
            xytext=(tx, ty),
            fontsize=7.6,
            color="#922b21",
            arrowprops={"arrowstyle": "-", "color": "#922b21", "lw": 0.75},
        )
    ax1.set_title("A. Cyclotomic Sawtooth Full-Rank Sweep (3 <= n <= 200)")
    ax1.set_xlabel("Denominator modulus n")
    ax1.set_ylabel("Triples tested per modulus n")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(alpha=0.25, linewidth=0.5)

    recs = c13["records"]
    ns13 = [r["n"] for r in recs]
    cos_deg = [r["cos_degree"] for r in recs]
    colors13 = ["#c0392b" if not r["exceeds_triangle_dim_3"] else "#2471a3" for r in recs]
    ax2.bar(ns13, cos_deg, color=colors13, width=0.75, alpha=0.88)
    ax2.axhline(2.5, color="#555555", linestyle="--", linewidth=1.0)
    ax2.annotate(
        "Embedding threshold phi(n)/2 >= 3\n(red: phi(n)/2 <= 2)",
        xy=(10, 2.5),
        xytext=(4, 24.5),
        fontsize=8.5,
        color="#222222",
        bbox={"facecolor": "white", "edgecolor": "#aaaaaa", "alpha": 0.92, "lw": 0.6, "pad": 3.0},
        arrowprops={"arrowstyle": "->", "color": "#555555", "lw": 0.85},
    )
    ax2.set_title("B. Real Cyclotomic Field Degree phi(n)/2 (3 <= n <= 60)")
    ax2.set_xlabel("Denominator modulus n")
    ax2.set_ylabel("[Q(cos(2pi/n)) : Q] = phi(n)/2")
    ax2.grid(axis="y", alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig1_cyclotomic_rank_landscape.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(12.2, 4.1))
    s3 = math.sqrt(3.0)

    # Panel 1: N=3 exact Q(sqrt(3)) dissection of 30-60-90 triangle
    ax = axes[0]
    A = (0.0, 0.0)
    B = (1.0, 0.0)
    C = (0.0, s3)
    D = (0.0, s3 / 3.0)
    E = (0.5, s3 / 2.0)
    tris_n3 = [(A, B, D, "#d6eaf8"), (B, D, E, "#aed6f1"), (C, D, E, "#85c1e9")]
    for p0, p1, p2, col in tris_n3:
        poly = patches.Polygon([p0, p1, p2], closed=True, facecolor=col, edgecolor="#1b4f72", linewidth=1.4)
        ax.add_patch(poly)
    ax.set_xlim(-0.18, 1.2)
    ax.set_ylim(-0.18, s3 + 0.22)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("A. N = 3 in 30-60-90 Triangle\nExact coords in Q(sqrt(3))^2")
    for lbl, pt, dx, dy in [("A", A, -0.09, -0.09), ("B", B, 0.04, -0.08), ("C", C, -0.08, 0.05), ("D", D, -0.11, -0.02), ("E", E, 0.05, 0.04)]:
        ax.text(pt[0] + dx, pt[1] + dy, lbl, fontsize=9, fontweight="bold", color="#154360")

    # Panel 2: N=5 = 1^2 + 2^2 right triangle altitude split
    ax = axes[1]
    # Right triangle (0,0), (2,0), (0,1); altitude from (0,0) to foot F on hypotenuse (2,0)-(0,1)
    # Hypotenuse line: x + 2y = 2. Foot from origin along (1,2): t*(1,2) with t+4t=2 -> t=2/5 -> F=(2/5, 4/5).
    O = (0.0, 0.0)
    P = (2.0, 0.0)
    Q = (0.0, 1.0)
    F = (0.4, 0.8)
    # Subdivide triangle OFQ (right angle at F) into 1 tile; subdivide O-P-F into 2x2=4 congruent tiles
    # Midpoints of O-P-F:
    mOP = (1.0, 0.0)
    mPF = (1.2, 0.4)
    mOF = (0.2, 0.4)
    tiles_n5 = [
        (O, F, Q, "#fdebd0"),
        (O, mOP, mOF, "#fad7a0"),
        (mOP, P, mPF, "#f8c471"),
        (mOF, mPF, F, "#f5b041"),
        (mOP, mPF, mOF, "#f9e79f"),
    ]
    for p0, p1, p2, col in tiles_n5:
        poly = patches.Polygon([p0, p1, p2], closed=True, facecolor=col, edgecolor="#7e5109", linewidth=1.35)
        ax.add_patch(poly)
    ax.set_xlim(-0.2, 2.2)
    ax.set_ylim(-0.2, 1.4)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("B. N = 5 = 1^2 + 2^2 Right Triangle\nAltitude foot F = (2/5, 4/5)")
    ax.text(0.06, 0.56, "1 tile", fontsize=8.2, color="#513607")
    ax.text(0.84, 0.25, "4 tiles", fontsize=8.2, color="#513607")

    # Panel 3: N=6 equilateral triangle
    ax = axes[2]
    B_l = (-1.0, 0.0)
    B_r = (1.0, 0.0)
    C_top = (0.0, s3)
    M_bot = (0.0, 0.0)
    D_mid = (0.0, s3 / 3.0)
    E_r = (0.5, s3 / 2.0)
    E_l = (-0.5, s3 / 2.0)
    tris_n6 = [
        (M_bot, B_r, D_mid, "#d5f5e3"),
        (B_r, D_mid, E_r, "#abebc6"),
        (C_top, D_mid, E_r, "#82e0aa"),
        (M_bot, B_l, D_mid, "#d4efdf"),
        (B_l, D_mid, E_l, "#a9dfbf"),
        (C_top, D_mid, E_l, "#7dcea0"),
    ]
    for p0, p1, p2, col in tris_n6:
        poly = patches.Polygon([p0, p1, p2], closed=True, facecolor=col, edgecolor="#145a32", linewidth=1.35)
        ax.add_patch(poly)
    ax.set_xlim(-1.18, 1.18)
    ax.set_ylim(-0.18, s3 + 0.2)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("C. N = 6 Equilateral Dissection\n6 congruent 30-60-90 tiles")

    fig.tight_layout(pad=1.5)
    fig.savefig(FIGS / "fig2_exact_dissections_gallery.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    c07 = load_cert("C07_beeson_prime_elimination.json")
    c03 = load_cert("C03_25_degeneracies_nullvectors.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.7))

    # Left: primes 2..47 classification
    recs07 = c07["records"]
    primes = [2, 3] + [r["p"] for r in recs07]
    heights = [1.0 if p in (2, 3) else (1.0 if r_mod4 == 1 else -1.0) for p, r_mod4 in [(2, 0), (3, 3)] + [(r["p"], r["p_mod_4"]) for r in recs07]]
    colors = ["#27ae60" if p in (2, 3) else ("#2471a3" if h > 0 else "#c0392b") for p, h in zip(primes, heights)]
    x_pos = list(range(len(primes)))
    ax1.bar(x_pos, heights, color=colors, width=0.68, alpha=0.9)
    ax1.axhline(0.0, color="#222222", linewidth=0.9)
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([str(p) for p in primes], rotation=0, fontsize=8.5)
    ax1.set_ylim(-1.32, 1.38)
    ax1.set_yticks([-1, 0, 1])
    ax1.set_yticklabels(["Obstructed\n(p=3 mod 4, p>3)", "0", "Constructible\n(p=1 mod 4 or 2,3)"])
    ax1.set_title("A. Complete Prime Dichotomy for Congruent Cuts (p <= 47)")
    ax1.set_xlabel("Prime N")
    for idx, (p, h) in enumerate(zip(primes, heights)):
        if p == 2:
            lbl = "1+1"
        elif p == 3:
            lbl = "Q(sqrt3)"
        elif h > 0:
            rec = next(r for r in recs07 if r["p"] == p)
            a, b = rec["two_squares_witness"]
            lbl = f"{a}^2+{b}^2"
        else:
            lbl = "NO"
        y_off = (0.06 if idx % 2 == 0 else 0.19) if h > 0 else (-0.11 if idx % 2 == 0 else -0.21)
        ax1.text(idx, h + y_off, lbl, ha="center", va="center", fontsize=6.8, color="#222222")

    # Right: exact 25 degeneracies stacked by primitive null vector
    records03 = c03["records"]
    moduli = sorted({r["n"] for r in records03})
    null_vecs = [tuple(v) for v in c03["distinct_primitive_null_vectors"]]
    palette = ["#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd", "#8c564b", "#17becf"]
    bottoms = [0] * len(moduli)
    xm = list(range(len(moduli)))
    for vidx, nv in enumerate(null_vecs):
        counts_v = [sum(1 for r in records03 if r["n"] == m and tuple(r["null_vector"]) == nv) for m in moduli]
        ax2.bar(xm, counts_v, bottom=bottoms, color=palette[vidx % len(palette)], width=0.62, label=str(list(nv)))
        bottoms = [b + c for b, c in zip(bottoms, counts_v)]
    for idx, tot in enumerate(bottoms):
        ax2.text(idx, tot + 0.15, str(tot), ha="center", va="bottom", fontsize=9, fontweight="bold")
    ax2.set_xticks(xm)
    ax2.set_xticklabels([f"n={m}" for m in moduli])
    ax2.set_ylim(0, max(bottoms) + 1.5)
    ax2.set_title("B. Exact 25 Rank-2 Degeneracies & 7 Primitive Null Vectors")
    ax2.set_ylabel("Degenerate scalene triples count")
    ax2.legend(title="Null vector c", loc="upper left", ncol=2, frameon=False, fontsize=7.8)
    ax2.grid(axis="y", alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig3_prime_and_degenerate_spectrum.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    FIGS.mkdir(parents=True, exist_ok=True)
    setup_style()
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly.")


if __name__ == "__main__":
    main()
