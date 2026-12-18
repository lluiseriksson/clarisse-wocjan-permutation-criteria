"""Generate publication-grade vector PDF figures using exact/mpmath arithmetic.

Outputs:
  - paper/fig1_counts_and_dichotomy.pdf
  - paper/fig2_witness_spectra.pdf
"""

import os
import sys
from fractions import Fraction
from itertools import product

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import mpmath as mp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_DIR = os.path.join(REPO_ROOT, "verify")
PAPER_DIR = os.path.join(REPO_ROOT, "paper")
os.makedirs(PAPER_DIR, exist_ok=True)
if VERIFY_DIR not in sys.path:
    sys.path.insert(0, VERIFY_DIR)

import verify_zero_float as vzf  # noqa: E402

mp.mp.dps = 110


def mp_trace_norm_from_q(M_q):
    nr, nc = len(M_q), len(M_q[0])
    A = mp.matrix(nr, nc)
    for i in range(nr):
        for j in range(nc):
            A[i, j] = mp.mpf(M_q[i][j].numerator) / mp.mpf(M_q[i][j].denominator)
    gram = A.T * A if nr >= nc else A * A.T
    eigs = mp.eigsy(gram, eigvals_only=True)
    return sum(mp.sqrt(max(mp.mpf(0), ev)) for ev in eigs)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    # Panel A: Burnside count N(r) vs asymptotic 4^r / (4 sqrt(pi r))
    rs = list(range(2, 9))
    ns = [vzf.burnside_formula(r) for r in rs]
    asymp = [
        float(mp.power(4, r) / (4 * mp.sqrt(mp.pi * r)))
        for r in rs
    ]

    ax1.semilogy(rs, ns, "o-", color="#1b4965", lw=2.0, ms=6.5, label=r"Exact $N(r)$ (Theorem 1)")
    ax1.semilogy(rs, asymp, "--", color="#ca6702", lw=1.6, label=r"Asymptotic $4^r / (4\sqrt{\pi r})$")
    for r, n in zip(rs, ns):
        offset = 1.28 if r != 8 else 0.62
        ax1.annotate(
            f"{n}",
            xy=(r, n),
            xytext=(r, n * offset),
            ha="center",
            va="bottom" if offset > 1 else "top",
            fontsize=8.5,
            color="#1b4965",
            fontweight="bold",
        )
    ax1.set_xlabel(r"Number of parties $r$", fontsize=10)
    ax1.set_ylabel(r"Non-trivial permutation criteria $N(r)$", fontsize=10)
    ax1.set_title(r"(a) Exact Burnside count $N(r)$", fontsize=10.5, fontweight="bold")
    ax1.set_xticks(rs)
    ax1.set_ylim(1.2, 8500)
    ax1.grid(True, which="both", ls=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, fontsize=8.5)

    # Panel B: Sharp (r, d) operational-independence phase diagram
    r_vals = [2, 3, 4, 5, 6]
    d_vals = [2, 3, 4, 5]
    for ri, r in enumerate(r_vals):
        for di, d in enumerate(d_vals):
            if r == 2 and d == 2:
                face = "#e63946"
                txt = "FAILS\n(T2 > R12)"
                tcol = "white"
            elif d == 2:
                face = "#2a9d8f"
                txt = "HOLDS\n(Thm 3)"
                tcol = "white"
            else:
                face = "#1b4965"
                txt = "HOLDS\n(Thm 2)"
                tcol = "white"
            rect = mpatches.FancyBboxPatch(
                (ri + 0.06, di + 0.08),
                0.88,
                0.84,
                boxstyle="round,pad=0.02,rounding_size=0.08",
                facecolor=face,
                edgecolor="white",
                lw=1.4,
            )
            ax2.add_patch(rect)
            ax2.text(
                ri + 0.5,
                di + 0.5,
                txt,
                ha="center",
                va="center",
                fontsize=7.8,
                color=tcol,
                fontweight="bold",
            )

    ax2.set_xlim(0, len(r_vals))
    ax2.set_ylim(0, len(d_vals))
    ax2.set_xticks([i + 0.5 for i in range(len(r_vals))])
    ax2.set_xticklabels([str(r) for r in r_vals])
    ax2.set_yticks([i + 0.5 for i in range(len(d_vals))])
    ax2.set_yticklabels([str(d) for d in d_vals])
    ax2.set_xlabel(r"Number of parties $r$", fontsize=10)
    ax2.set_ylabel(r"Equal local dimension $d$", fontsize=10)
    ax2.set_title(r"(b) Sharp $(r, d)$ operational-independence phase diagram", fontsize=10.5, fontweight="bold")
    for sp in ax2.spines.values():
        sp.set_visible(False)

    out1 = os.path.join(PAPER_DIR, "fig1_counts_and_dichotomy.pdf")
    fig.savefig(out1, dpi=300)
    plt.close(fig)
    print(f"Wrote {out1}")


def make_fig2():
    # Exact mpmath values for all 6 building blocks:
    # (label, detecting norm > 1, TRUE max allowed competing norm <= 1)
    # Note: Blocks 1, 2, 3, 5, 6 all allow competing roles with trace norm = 1
    # (e.g. FF/LL for Blocks 1, 2, 5; HTHT for Block 3; PT/id for Block 6);
    # only Block 4 has a strict gap below 1 for its competing role (HTFL).
    blocks = [
        (r"$\rho_c$ ($3{\times}3$)", float(mp.mpf(7) / 6), 1.0),
        (r"$\rho_{\mathrm{PT}}^{(2)}$ ($2{\times}2$)", float((2 + mp.sqrt(5)) / 4), 1.0),
        (r"$\rho_{2\mathrm{Bell}}$ ($2^4$)", 2.0, 1.0),
        (r"$\omega_4$ ($2^4$)", float(mp.mpf(11) / 10), float((7 + 2 * mp.sqrt(2)) / 10)),
        (r"$\rho_W(1/2)$ ($2{\times}2$)", float(mp.mpf(5) / 4), 1.0),
    ]

    # Compute exact mpmath norms for all 20 Z2 x Z2 orbits of rho_Shifts^filt
    _, rho_sh = vzf.build_shifts_filtered_q()

    def canon3(cfg):
        def sw_fl(c):
            return tuple({"F": "L", "L": "F"}.get(x, x) for x in c)

        def sw_ht(c):
            return tuple({"H": "T", "T": "H"}.get(x, x) for x in c)

        return min(cfg, sw_fl(cfg), sw_ht(cfg), sw_fl(sw_ht(cfg)))

    orbits = {}
    for cfg in product("FLHT", repeat=3):
        if cfg.count("H") != cfg.count("T"):
            continue
        rep = canon3(cfg)
        if rep not in orbits:
            orbits[rep] = mp_trace_norm_from_q(vzf.perm3_q(rho_sh, rep))

    # Also compute all 64 configs grouped by Z2 x Z2 orbit (including rectangular ones!)
    all_orbits = {}
    for cfg in product("FLHT", repeat=3):
        rep = canon3(cfg)
        if rep not in all_orbits:
            all_orbits[rep] = mp_trace_norm_from_q(vzf.perm3_q(rho_sh, rep))

    htf_norm = float(all_orbits[canon3(("H", "T", "F"))])
    other_non_pt = [
        (rep, float(val))
        for rep, val in all_orbits.items()
        if rep != canon3(("H", "T", "F")) and ("H" in rep or "T" in rep)
    ]
    max_comp_shifts = max(v for _, v in other_non_pt)
    blocks.append((r"$\rho_{\mathrm{Shifts}}^{\mathrm{filt}}$ ($2^3$)", htf_norm, 1.0))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.3), constrained_layout=True)

    # Panel A: 6 universal building blocks separation
    y_pos = list(range(len(blocks)))
    det_vals = [b[1] for b in blocks]
    comp_vals = [b[2] for b in blocks]
    labels = [b[0] for b in blocks]

    ax1.axvline(1.0, color="#333333", ls="--", lw=1.2, label="Threshold = 1")
    for y, d_val, c_val in zip(y_pos, det_vals, comp_vals):
        ax1.plot([c_val, d_val], [y, y], "-", color="#8d99ae", lw=2.0, zorder=1)
    ax1.scatter(comp_vals, y_pos, color="#457b9d", s=58, zorder=3, label=r"Max competing $\Vert\Lambda_{C_2}\Vert_1 \leq 1$")
    ax1.scatter(det_vals, y_pos, color="#e63946", s=64, marker="D", zorder=4, label=r"Detecting $\Vert\Lambda_{C_1}\Vert_1 > 1$")

    for y, d_val in zip(y_pos, det_vals):
        ax1.text(d_val + 0.03, y, f"{d_val:.4f}", va="center", ha="left", fontsize=8.0, color="#c1121f", fontweight="bold")

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=9.0)
    ax1.invert_yaxis()
    ax1.set_xlim(0.90, 2.22)
    ax1.set_xlabel(r"Permutation trace norm $\Vert\Lambda_C(\rho)\Vert_1$", fontsize=10)
    ax1.set_title("(a) Separation margins across all 6 building blocks", fontsize=10.3, fontweight="bold")
    ax1.grid(True, axis="x", ls=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, fontsize=8.0)

    # Panel B: All 20 Z2 x Z2 orbits of rho_Shifts^filt (64 configs)
    sorted_orbits = sorted(all_orbits.items(), key=lambda kv: float(kv[1]), reverse=True)
    x_idx = list(range(len(sorted_orbits)))
    vals_b = [float(v) for _, v in sorted_orbits]
    lbls_b = ["".join(k) for k, _ in sorted_orbits]
    cols_b = []
    for k, _ in sorted_orbits:
        if k == canon3(("H", "T", "F")):
            cols_b.append("#e63946")
        elif "H" not in k and "T" not in k:
            cols_b.append("#6c757d")
        else:
            cols_b.append("#2a9d8f")

    ax2.bar(x_idx, vals_b, color=cols_b, width=0.72, edgecolor="none")
    ax2.axhline(1.0, color="#222222", ls="--", lw=1.2)
    primal_lb = float(Fraction(200391, 198850))
    ax2.axhline(primal_lb, color="#c1121f", ls=":", lw=1.2)
    ax2.set_xticks(x_idx)
    ax2.set_xticklabels(lbls_b, rotation=65, ha="right", fontsize=7.5)
    ax2.set_ylim(0.55, 1.055)
    ax2.set_ylabel(r"Numerical trace norm $\Vert\Lambda_{\omega}(\rho_{\mathrm{Shifts}}^{\mathrm{filt}})\Vert_1$", fontsize=9.3)
    ax2.set_title(r"(b) All 20 $\mathbb{Z}_2{\times}\mathbb{Z}_2$ orbits of $\rho_{\mathrm{Shifts}}^{\mathrm{filt}}$ (64 configs)", fontsize=10.0, fontweight="bold")
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    handles = [
        mpatches.Patch(color="#e63946", label="Detecting orbit HTF (num. 1.0167)"),
        mpatches.Patch(color="#6c757d", label="4 PT / id orbits (= 1, exact PPT)"),
        mpatches.Patch(color="#2a9d8f", label=r"15 non-PT orbits (num. $\leq 0.9836$; cert. $\leq 0.9951$)"),
        plt.Line2D([0], [0], color="#c1121f", ls=":", lw=1.2, label=r"Primal LB $200391/198850 > 1.0077495$"),
    ]
    ax2.legend(handles=handles, loc="lower left", frameon=True, fontsize=6.9)

    out2 = os.path.join(PAPER_DIR, "fig2_witness_spectra.pdf")
    fig.savefig(out2, dpi=300)
    plt.close(fig)
    print(f"Wrote {out2} | HTF={htf_norm:.12f}, max_other_non_pt={max_comp_shifts:.12f}, num_orbits={len(sorted_orbits)}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
