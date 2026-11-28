"""Generate publication-grade figures directly from exact repository certificates."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.patches import FancyBboxPatch
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.titlesize": 11.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

NAVY = "#1B365D"
TEAL = "#0F766E"
CORAL = "#C84B31"
AMBER = "#D97706"
PURPLE = "#6D28D9"
SLATE = "#475569"
LIGHT_BG = "#F8FAFC"
MINT_BG = "#ECFDF5"
ROSE_BG = "#FEF2F2"
BLUE_BG = "#EFF6FF"
AMBER_BG = "#FFFBEB"

RHO = 1.0 + math.sqrt(2.0)


def load_counterexample_metrics(filename: str) -> dict:
    """Compute exact floating-point metrics directly from a counterexample JSON."""
    data = json.loads((CERT_DIR / filename).read_text())
    bk = data["block_level"]
    doublings = data["doublings"]
    a = float(Fraction(data["return_scale"]))
    beta = float(Fraction(data["residual_fraction"]))
    L = float(Fraction(data["smoothness"]))
    cden = float(data["coordinate_denominator"])
    hden = float(data["height_denominator"])

    # Terminal base objective V = A_last + B_last + ||T||^2 / (2L)
    t_raw = data["terminal_gradient"]
    t_norm2 = sum((v / cden) ** 2 for site in t_raw for v in site)
    V = data["first_heights"][-1] / hden + data["second_heights"][-1] / hden + t_norm2 / (2.0 * L)

    # Bridge factors eta_ell = a * (beta * (1 + rho^{bk + ell - 1}) - 1)
    def eta(ell: int) -> float:
        h_bridge = 1.0 + RHO ** (bk + ell - 1)
        return a * (beta * h_bridge - 1.0)

    # Compute U_m for m = 0..doublings+2 (note: valid for all m >= doublings;
    # for the main 4-query cert, local table is also valid for m < doublings since
    # its adjacent supports are verified for all ell in 0..8)
    U = [1.0]
    for m in range(doublings + 3):
        U.append(eta(m) * (U[-1] ** 2))

    # Block scale sequence R_j for j = 0 .. 2^doublings - 1
    n_blocks = 1 << doublings
    R = [1.0]
    for j in range(n_blocks - 1):
        # 2-adic valuation of (j+1)
        v2 = ((j + 1) & -(j + 1)).bit_length() - 1
        R.append(R[-1] * eta(v2))

    N_cert = 1 << (bk + doublings)
    k_cert = bk + doublings
    gap_cert = (U[doublings] ** 2) * V
    bound_cert = 1.0 / (4.0 * (RHO ** k_cert))
    return {
        "bk": bk,
        "doublings": doublings,
        "L": L,
        "L_str": data["smoothness"],
        "a": a,
        "beta": beta,
        "V": V,
        "eta": eta,
        "U": U,
        "R": R,
        "N": N_cert,
        "k": k_cert,
        "dim": data["site_dimension"] * (n_blocks + 1),
        "gap": gap_cert,
        "bound": bound_cert,
        "ratio": gap_cert / bound_cert,
    }


def make_figure_1(main_m: dict, c1024_m: dict, unit_m: dict) -> None:
    """Fig 1: Phase transition from certified sharp bound (N<=64) to super-exponential blow-up."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.4, 4.9), constrained_layout=True)

    # --- Left Panel: Terminal Objective Gap vs Horizon N = 2^k ---
    ks = np.arange(1, 13)
    Ns = 2.0 ** ks
    conj_bounds = 1.0 / (4.0 * (RHO ** ks))
    const_lower = 1.0 / (8.0 * Ns)

    # Shaded regions
    ax1.axvspan(1.6, 80, color=MINT_BG, alpha=0.85, zorder=0)
    ax1.axvspan(80, 750, color=AMBER_BG, alpha=0.65, zorder=0)
    ax1.axvspan(750, 6200, color=ROSE_BG, alpha=0.85, zorder=0)

    ax1.loglog(Ns, const_lower, linestyle=":", color=SLATE, lw=1.6,
               label=r"Best constant $\lambda$ lower bound: $1/(8N)$")
    ax1.loglog(Ns, conj_bounds, linestyle="--", color=TEAL, lw=2.0,
               label=r"Conjecture 5.6 bound: $1/(4\rho^k)$")

    # Certified sharp points N=2..64 (full interval)
    cert_k = np.arange(1, 7)
    cert_N = 2.0 ** cert_k
    ax1.scatter(cert_N, 1.0 / (4.0 * (RHO ** cert_k)), s=58, color=TEAL,
                edgecolor="white", linewidth=0.9, zorder=5,
                label=r"Certified tight ($N \leq 64$, full $\gamma L \leq 2\sqrt{2}-1$)")

    # Certified restricted points N=128, 256
    rest_k = np.array([7, 8])
    rest_N = 2.0 ** rest_k
    ax1.scatter(rest_N, 1.0 / (4.0 * (RHO ** rest_k)), s=58, marker="D",
                color=AMBER, edgecolor="white", linewidth=0.9, zorder=5,
                label=r"Certified tight on restricted $\gamma L$ ($N=128, 256$)")

    # Main 4-query family trajectory (valid at N = 4 * 2^m for m = 1..10, i.e., N = 8..4096)
    # Note: for m = 1..9 uses ell in {0..8}, and for m = 10 uses ell = 9 (certified by tailOK)
    fam_m = np.arange(6, 11)  # N = 256, 512, 1024, 2048, 4096
    fam_N = 4.0 * (2.0 ** fam_m)
    fam_gaps = [(main_m["U"][m] ** 2) * main_m["V"] for m in fam_m]
    ax1.loglog(fam_N, fam_gaps, color=CORAL, lw=2.2, marker="o", markersize=6.5,
               markeredgecolor="white", markeredgewidth=0.8, zorder=6,
               label=r"4-query family ($\gamma L=9/5$, blows up for $N \geq 2048$)")

    # Mark the two 8-query counterexamples
    ax1.scatter([c1024_m["N"]], [c1024_m["gap"]], s=95, marker="*", color="#991B1B",
                edgecolor="white", linewidth=0.6, zorder=7,
                label=r"8-query counterexample ($N=1024, \gamma L=9/5$: $84.2\times$)")
    ax1.scatter([unit_m["N"]], [unit_m["gap"]], s=72, marker="s", color=PURPLE,
                edgecolor="white", linewidth=0.8, zorder=7,
                label=r"Unit-step counterexample ($N=2048, \gamma L=1$: $55.9\times$)")

    # Annotations
    ax1.annotate("Certified\n$N\\leq 64$", xy=(8, 2.2e-5), fontsize=8.5,
                 color=TEAL, fontweight="bold", ha="center")
    ax1.annotate("Open\nfirst break", xy=(250, 2.2e-5), fontsize=8.2,
                 color="#92400E", fontweight="bold", ha="center")
    ax1.annotate("Conjecture\nfails", xy=(3600, 2.2e-5), fontsize=8.5,
                 color=CORAL, fontweight="bold", ha="center")

    ax1.annotate(r"$N=1024$: $84.18\times$", xy=(1024, c1024_m["gap"]),
                 xytext=(150, 0.06), fontsize=8.5, color="#991B1B", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.0))
    ax1.annotate(r"$N=2048$: $71.18\times$", xy=(2048, main_m["gap"]),
                 xytext=(110, 0.0038), fontsize=8.5, color=CORAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.0))
    ratio_4096 = fam_gaps[-1] * 4.0 * (RHO ** 12)
    ax1.annotate(f"$N=4096$: ${fam_gaps[-1]/1e4:.2f}\\times 10^4$\n"
                 f"(${ratio_4096/1e9:.2f}\\times 10^9\\times$ bound)",
                 xy=(4096, fam_gaps[-1]), xytext=(260, 140),
                 fontsize=8.3, color=CORAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=1.0))

    ax1.set_title("A. Phase Transition: Certified Small $N$ vs. Large-$N$ Blow-Up")
    ax1.set_xlabel(r"Dyadic Horizon $N = 2^k$ (number of proximal pairs)")
    ax1.set_ylabel(r"Unit-Radius Objective Gap $F(y^N) - F(x^\star)$")
    ax1.set_xlim(1.6, 6200)
    ax1.set_ylim(5e-6, 2e5)
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", fontsize=7.6, frameon=True, framealpha=0.92,
               edgecolor="#CBD5E1")

    # --- Right Panel: Ratio to Conjectured Bound Across Regimes ---
    labels = [
        "All 2-Quadratic\nPairs (Thm. 2,\n$k \\to \\infty$)",
        "General Class\n$N=2..64$\n(Thm. 1(c))",
        "Unit Step\n$N=2048$\n($\\gamma L=1$)",
        "Main 4-Query\n$N=2048$\n($\\gamma L=9/5$)",
        "8-Query\n$N=1024$\n($\\gamma L=9/5$)",
    ]
    ratios = [0.36369174608, 1.0, unit_m["ratio"], main_m["ratio"], c1024_m["ratio"]]
    colors = [NAVY, TEAL, PURPLE, CORAL, "#991B1B"]
    x = np.arange(len(labels))

    bars = ax2.bar(x, ratios, width=0.58, color=colors, edgecolor="white", linewidth=1.0, zorder=3)
    ax2.axhline(1.0, color=TEAL, linestyle="--", lw=1.6, zorder=2,
                label="Conjecture 5.6 ceiling (ratio = 1)")
    ax2.axhspan(1.0, 220, color=ROSE_BG, alpha=0.55, zorder=0)
    ax2.axhspan(0.15, 1.0, color=MINT_BG, alpha=0.55, zorder=0)

    ax2.set_yscale("log")
    ax2.set_ylim(0.18, 220)
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.4)
    ax2.set_ylabel(r"Ratio $(F(y^N)-F(x^\star)) \, / \, (4\gamma\rho^k)^{-1}$  (log scale)")
    ax2.set_title("B. Exact Ratio to Conjectured Bound Across Regimes")
    ax2.grid(True, axis="y", which="major", linestyle=":", alpha=0.45)

    for bar, val in zip(bars, ratios):
        txt = f"{val:.4f}×" if val < 1 else (f"{val:.1f}× (tight)" if val == 1.0 else f"{val:.2f}×")
        ax2.text(bar.get_x() + bar.get_width() / 2.0, val * 1.18, txt,
                 ha="center", va="bottom", fontsize=8.5, fontweight="bold",
                 color="#0F172A")

    ax2.text(0.03, 0.93, "VIOLATES CONJECTURE 5.6 (> 1×)", transform=ax2.transAxes,
             fontsize=8.4, fontweight="bold", color="#991B1B", va="top")
    ax2.text(0.0, 0.68, "CONJECTURE\nHOLDS (≤ 1×)",
             fontsize=7.6, fontweight="bold", color=TEAL, va="center", ha="center")

    fig.savefig(FIG_DIR / "counterexample_blowup.png", dpi=300)
    fig.savefig(FIG_DIR / "counterexample_blowup.pdf")
    plt.close(fig)


def make_figure_2(main_m: dict) -> None:
    """Fig 2: Shifted-block orthogonal architecture & exact block scale trajectory R_j."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.4, 4.7), constrained_layout=True,
                                   gridspec_kw={"width_ratios": [1.05, 1.15]})

    # --- Left Panel: Shifted-Block Orthogonal Architecture ---
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 10)
    ax1.axis("off")
    ax1.set_title("A. Shifted Orthogonal-Site Construction (513 Sites of $\\mathbb{R}^3$)",
                  pad=8)

    # Top title banner
    banner = FancyBboxPatch((0.25, 8.60), 9.5, 1.12, boxstyle="round,pad=0.12",
                            facecolor=BLUE_BG, edgecolor=NAVY, lw=1.2)
    ax1.add_patch(banner)
    ax1.text(5.0, 9.38, r"Ambient space $\mathbb{R}^{1539} = (\mathbb{R}^3)^{513}$   (each block $j$ uses only orthogonal sites $j, j+1$)",
             ha="center", va="center", fontsize=8.4, fontweight="bold", color=NAVY)
    ax1.text(5.0, 8.90, r"$f = \mathrm{Moreau}_{1/L}(\phi)$ ($L=9/5$),   $g(z) = \max(0,\, \max_{j,i}(\langle R_j E_j Q_i, z\rangle - R_j^2 c_i))$",
             ha="center", va="center", fontsize=7.9, color=SLATE)

    # Draw 3 consecutive sites & 2 blocks
    site_x = [0.55, 3.75, 6.95]
    site_labels = ["Site $j$\n($\\mathbb{R}^3$)", "Site $j+1$\n($\\mathbb{R}^3$)", "Site $j+2$\n($\\mathbb{R}^3$)"]
    for sx, sl in zip(site_x, site_labels):
        box = FancyBboxPatch((sx, 5.55), 2.35, 2.25, boxstyle="round,pad=0.1",
                             facecolor=LIGHT_BG, edgecolor="#94A3B8", lw=1.1)
        ax1.add_patch(box)
        ax1.text(sx + 1.175, 7.38, sl, ha="center", va="center",
                 fontsize=8.6, fontweight="bold", color=NAVY)

    # Block j overlay
    blk0 = FancyBboxPatch((0.75, 5.75), 4.95, 1.0, boxstyle="round,pad=0.08",
                          facecolor="#DBEAFE", edgecolor=NAVY, lw=1.2, alpha=0.92)
    ax1.add_patch(blk0)
    ax1.text(3.225, 6.42, r"Block $j$ (4 queries, steps $\sqrt{2}, 2, \sqrt{2}$)",
             ha="center", va="center", fontsize=8.1, fontweight="bold", color=NAVY)
    ax1.text(3.225, 6.02, r"$R_j(u, 0) \;\rightarrow\; R_j(0, -a u)$,   $D_3 = b W_3$",
             ha="center", va="center", fontsize=7.9, color="#1E3A8A")

    # Bridge arrow from Block j to Block j+1
    ax1.annotate("", xy=(5.1, 4.75), xytext=(5.1, 5.7),
                 arrowprops=dict(arrowstyle="-|>", color=CORAL, lw=2.0))
    bridge_box = FancyBboxPatch((1.35, 3.35), 7.3, 1.35, boxstyle="round,pad=0.1",
                                facecolor=ROSE_BG, edgecolor=CORAL, lw=1.3)
    ax1.add_patch(bridge_box)
    ax1.text(5.0, 4.30, r"Silver Bridge Update at $4(j+1)$:  $h = 1 + \rho^{1+\nu_2(j+1)}$",
             ha="center", va="center", fontsize=8.6, fontweight="bold", color="#991B1B")
    ax1.text(5.0, 3.74, r"$W_3 - h D_3 = R_j a(bh - 1) E_j(0, u) = R_{j+1} E_{j+1}(u, 0)$,   $\eta_\ell = \frac{31\rho^{\ell+1}-1}{176}$",
             ha="center", va="center", fontsize=8.1, color="#7F1D1D")

    # Block j+1 box
    ax1.annotate("", xy=(6.5, 2.75), xytext=(6.5, 3.32),
                 arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=2.0))
    blk1 = FancyBboxPatch((3.95, 1.65), 5.15, 1.05, boxstyle="round,pad=0.08",
                          facecolor=MINT_BG, edgecolor=TEAL, lw=1.2)
    ax1.add_patch(blk1)
    ax1.text(6.525, 2.34, r"Block $j+1$ starts cleanly at $R_{j+1} E_{j+1}(u, 0)$",
             ha="center", va="center", fontsize=8.1, fontweight="bold", color=TEAL)
    ax1.text(6.525, 1.94, r"Lives on Sites $j+1, j+2$  $\Rightarrow$  orthogonal to Site $j$",
             ha="center", va="center", fontsize=7.9, color="#115E59")

    # Footer box explaining why global convexity reduces to 788 local checks
    foot = FancyBboxPatch((0.25, 0.2), 9.5, 1.08, boxstyle="round,pad=0.1",
                          facecolor=AMBER_BG, edgecolor=AMBER, lw=1.1)
    ax1.add_patch(foot)
    ax1.text(5.0, 0.90, r"Orthogonal Block Reduction:  $|j - j'| \geq 2 \Rightarrow \langle E_j p_i, E_{j'} z_t \rangle = 0$",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color="#92400E")
    ax1.text(5.0, 0.48, r"All $10{,}757{,}122$ global support pairs reduce to $788$ local $\mathbb{Q}(\sqrt{2})$ checks (Lean 4).",
             ha="center", va="center", fontsize=7.4, color="#78350F")

    # --- Right Panel: Exact Block Scale Trajectory R_j (j = 0..511) ---
    R = np.array(main_m["R"])
    js = np.arange(len(R))
    ax2.semilogy(js, R, color=NAVY, lw=1.25, label=r"Block scale $R_j$ along $N=2048$ trajectory")
    ax2.axhline(1.0, color=SLATE, linestyle="--", lw=1.1, alpha=0.8, label=r"Initial radius $R_0 = 1$")

    # Highlight the dyadic milestone scales U_m = R_{2^m - 1}
    ms = np.arange(0, 10)
    j_milestones = (2 ** ms) - 1
    u_milestones = R[j_milestones]
    ax2.scatter(j_milestones, u_milestones, s=46, color=CORAL, edgecolor="white",
                linewidth=0.8, zorder=5, label=r"Dyadic endpoints $U_m = R_{2^m-1}$")

    # Highlight terminal point and major bridge cleanly in open whitespace
    ax2.annotate(r"$U_9 = R_{511} \approx 3.134$" "\n" r"($F(y^{2048}) = U_9^2 V \approx 71.18\times$ bound)",
                 xy=(511, R[-1]), xytext=(275, 290),
                 fontsize=8.1, fontweight="bold", color="#991B1B",
                 bbox=dict(boxstyle="round,pad=0.28", facecolor=ROSE_BG, edgecolor=CORAL, alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.15, connectionstyle="arc3,rad=-0.18"))
    eta7 = main_m["eta"](7)
    ax2.annotate(f"Major bridge $\\ell=7$\n($\\eta_7 \\approx {eta7:.1f}$)",
                 xy=(256, R[256]), xytext=(110, 0.0085),
                 fontsize=7.9, color=NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor=BLUE_BG, edgecolor=NAVY, alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.1, connectionstyle="arc3,rad=-0.12"))

    # Inset text box with exact bridge factors eta_0..eta_9
    eta_lines = [
        "Exact bridge factors $\\eta_\\ell$:",
        f"$\\eta_0 \\approx {main_m['eta'](0):.3f}$  (contracts)",
        f"$\\eta_1 \\approx {main_m['eta'](1):.3f}$  (amplifies)",
        f"$\\eta_2 \\approx {main_m['eta'](2):.3f}$",
        f"$\\eta_8 \\approx {main_m['eta'](8):.1f}$",
        f"$\\eta_9 \\approx {main_m['eta'](9):.1f} > 1$ (tail)",
    ]
    ax2.text(0.03, 0.96, "\n".join(eta_lines), transform=ax2.transAxes,
             fontsize=7.8, va="top", ha="left", color="#0F172A",
             bbox=dict(boxstyle="round,pad=0.35", facecolor=LIGHT_BG, edgecolor="#CBD5E1", alpha=0.95))

    ax2.set_title(r"B. Exact Dyadic Scale Trajectory $R_j$ Across All 512 Blocks")
    ax2.set_xlabel(r"Block index $j \in \{0, 1, \dots, 511\}$  (4 DRS queries per block)")
    ax2.set_ylabel(r"Block Scale $R_j$  (log scale)")
    ax2.set_xlim(-10, 528)
    ax2.set_ylim(4e-3, 9e2)
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", fontsize=7.9, frameon=True, framealpha=0.94, edgecolor="#CBD5E1")

    fig.savefig(FIG_DIR / "shifted_block_mechanism.png", dpi=300)
    fig.savefig(FIG_DIR / "shifted_block_mechanism.pdf")
    plt.close(fig)


def make_figure_3() -> None:
    """Fig 3: Complete boundary map of Silver-Relaxed DRS (Positive Theorems vs. Refutation)."""
    fig, ax = plt.subplots(figsize=(12.2, 5.2), constrained_layout=True)
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 6.2)
    ax.axis("off")

    ax.text(6.0, 5.88, "Complete Landscape of Silver-Relaxed Douglas–Rachford Splitting (Conjecture 5.6)",
            ha="center", va="center", fontsize=13, fontweight="bold", color=NAVY)
    ax.text(6.0, 5.48, r"Bound under investigation:  $F(y^N) - F(x^\star) \leq \|w^1 - w^\star\|^2 / (4\gamma\rho^k)$,  $N = 2^k$,  $0 < \gamma L < 2\sqrt{2}-1$",
            ha="center", va="center", fontsize=9.5, color=SLATE)

    # Left column: Positive All-Horizon Classes
    left_box = FancyBboxPatch((0.25, 0.35), 5.45, 4.75, boxstyle="round,pad=0.14",
                              facecolor=MINT_BG, edgecolor=TEAL, lw=1.5)
    ax.add_patch(left_box)
    ax.text(2.975, 4.82, "PROVED TRUE: All Dyadic Horizons $N = 2^k$",
            ha="center", va="center", fontsize=10.5, fontweight="bold", color=TEAL)

    pos_items = [
        ("Arbitrary Convex Quadratic $f$ + Any Closed Proper Convex $g$",
         "Thm. 4 · Full $(0, 2\\sqrt{2}-1]$ · Exact Bernstein PSD + Lean 4\n"
         "Minimax rate settled: $\\Theta(N^{-\\log_2(1+\\sqrt{2})})$ (matching Prop. 3 lower bound)"),
        ("Conservative-Residual Nonlinear Pairs ($D = \\nabla \\Psi$)",
         "Thm. 5 · Full $(0, 2]$ · Envelope gradient flow + Lean 4 (SilverLift.lean)"),
        ("1D or Jointly Separable Convex Pairs $(f, g)$",
         "Thm. 1(a) · Full $(0, 2]$ · Tight constant $1/(4\\gamma\\rho^k)$ attained for all $k$"),
        ("Strongly Convex $f$ ($\\gamma\\mu \\geq 1/3$) + Arbitrary $g$",
         "Thm. 1(f) · Pure Lean 4 (Contractive.lean) · Strengthened $O(\\rho^{-2k})$ for $N\\geq 8$"),
        ("Two Non-Commuting Convex Quadratics & One-Query Threshold",
         "Thm. 2 (limit ratio $0.36369\\times$) · Prop. 1 ($N=1$ exact threshold $2\\sqrt{2}-1$, Lean 4)"),
    ]
    y = 4.25
    for title, desc in pos_items:
        card = FancyBboxPatch((0.45, y - 0.56), 5.05, 0.72, boxstyle="round,pad=0.07",
                              facecolor="white", edgecolor="#99F6E4", lw=1.0)
        ax.add_patch(card)
        ax.text(0.62, y - 0.04, title, ha="left", va="center", fontsize=8.5, fontweight="bold", color="#0F172A")
        ax.text(0.62, y - 0.35, desc, ha="left", va="center", fontsize=7.4, color=SLATE)
        y -= 0.85

    # Top-Right: Certified Small Horizons (Explaining the PEP illusion)
    tr_box = FancyBboxPatch((6.1, 3.05), 5.65, 2.05, boxstyle="round,pad=0.14",
                            facecolor=AMBER_BG, edgecolor=AMBER, lw=1.5)
    ax.add_patch(tr_box)
    ax.text(8.925, 4.82, "GENERAL NON-QUADRATIC CLASS: Small $N$ Holds",
            ha="center", va="center", fontsize=10.0, fontweight="bold", color="#92400E")
    ax.text(6.32, 4.25,
            "• $N \\in \\{2, 4, 8, 16, 32\\}$: exact $\\mathbb{Q}(\\sqrt{2})$ certificates on $(0, 2]$ (Thm. 1(c))\n"
            "• $N = 64$: certified on full $(0, 2\\sqrt{2}-1]$ (8,386 multipliers, rank 129)\n"
            "• $N = 128$ ($\\gamma L \\leq 17/16$) & $N = 256$ ($\\gamma L \\leq 1/16$): certified tight\n"
            "• Accounts for small-horizon numerical PEP tests ($N \\leq 32$)",
            ha="left", va="top", fontsize=8.0, color="#78350F", linespacing=1.42)

    # Bottom-Right: Disproved at Large N
    br_box = FancyBboxPatch((6.1, 0.35), 5.65, 2.45, boxstyle="round,pad=0.14",
                            facecolor=ROSE_BG, edgecolor=CORAL, lw=1.6)
    ax.add_patch(br_box)
    ax.text(8.925, 2.52, "DISPROVED: General Non-Quadratic, Non-Conservative $(f, g)$",
            ha="center", va="center", fontsize=10.0, fontweight="bold", color="#991B1B")
    ax.text(6.32, 2.16,
            "• Main 4-query block ($N = 2048, \\gamma L = 9/5, d = 1539$): 71.18× bound\n"
            "• Shorter horizon ($N = 1024, \\gamma L = 9/5, d = 3999$): 84.18× bound\n"
            "• Standard step ($N = 2048, \\gamma L = 1, d = 7967$): 55.87× bound\n"
            "• All larger $N = 2^k$: absolute gap diverges $> V \\cdot 3^{N/1024} \\to +\\infty$\n"
            "• Verified in Lean 4.14.0 (Counterexample.lean) + 10.76M-pair replay",
            ha="left", va="top", fontsize=8.0, color="#7F1D1D", linespacing=1.40)

    # Arrow connecting the two right boxes
    ax.annotate("", xy=(8.925, 2.84), xytext=(8.925, 3.04),
                arrowprops=dict(arrowstyle="-|>", color=CORAL, lw=2.0))

    fig.savefig(FIG_DIR / "landscape_summary.png", dpi=300)
    fig.savefig(FIG_DIR / "landscape_summary.pdf")
    plt.close(fig)


def main() -> None:
    main_m = load_counterexample_metrics("counterexample.json")
    c1024_m = load_counterexample_metrics("counterexample-1024.json")
    unit_m = load_counterexample_metrics("counterexample-unit.json")

    print(f"Main (N=2048, L=9/5): ratio = {main_m['ratio']:.9f}x, U_9 = {main_m['U'][9]:.9f}, "
          f"U_10^2 V (N=4096) = {main_m['U'][10]**2 * main_m['V']:.3e}")
    print(f"1024 (N=1024, L=9/5): ratio = {c1024_m['ratio']:.9f}x")
    print(f"Unit (N=2048, L=1):   ratio = {unit_m['ratio']:.9f}x")

    make_figure_1(main_m, c1024_m, unit_m)
    make_figure_2(main_m)
    make_figure_3()
    print("Generated all 3 figures (PNG + PDF) in", FIG_DIR)


if __name__ == "__main__":
    main()
