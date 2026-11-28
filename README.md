# A Counterexample to the Silver Douglas–Rachford Conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24619664.svg)](https://doi.org/10.5281/zenodo.24619664)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verify CI](https://github.com/XiaTiaoQAQ/silver-drs-counterexample/actions/workflows/verify.yml/badge.svg)](https://github.com/XiaTiaoQAQ/silver-drs-counterexample/actions/workflows/verify.yml)

**English** | [简体中文](README.zh-CN.md)

**Author:** Yifan Wang ([`@XiaTiaoQAQ`](https://github.com/XiaTiaoQAQ) · `wangyifan@404.fan`)  
**Date:** November 28, 2026  
**Zenodo Archive:** [10.5281/zenodo.24619665](https://doi.org/10.5281/zenodo.24619665) (`v1.0.0`) · [10.5281/zenodo.24619664](https://doi.org/10.5281/zenodo.24619664) (all versions)  
**Manuscripts:** [Standalone Counterexample Note (PDF)](paper/counterexample.pdf) ([LaTeX](paper/counterexample.tex)) · [Full Research Manuscript (PDF)](paper/silver-drs.pdf) ([LaTeX](paper/silver-drs.tex))

---

## Headline Result: Conjecture 5.6 Is False

Consider the convex composite optimization problem $\min_{x \in \mathbb{R}^d} F(x) = f(x) + g(x)$, where $f : \mathbb{R}^d \to \mathbb{R}$ is convex and $L$-smooth, $g : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ is closed, proper, and convex, and $x^\star$ minimizes $F$ with Douglas–Rachford fixed point $w^\star = x^\star + \gamma \nabla f(x^\star)$. Starting from $w^1 \in \mathbb{R}^d$, silver-relaxed Douglas–Rachford splitting (DRS) runs for $i = 1, \dots, N$ ($N = 2^k$):

$$
x^i = \operatorname{prox}_{\gamma f}(w^i), \qquad
y^i = \operatorname{prox}_{\gamma g}(2x^i - w^i), \qquad
w^{i+1} = w^i + h_i(y^i - x^i),
$$

using the silver stepsize schedule $\pi_1 = (\sqrt{2})$, $\pi_{m+1} = (\pi_m, 1 + \rho^{m-1}, \pi_m)$ with $\rho = 1 + \sqrt{2}$ for the $N-1$ updates before returning $y^N$.

In [Abbaszadehpeivasti & Zamani (2025), Conjecture 5.6](https://arxiv.org/html/2509.06676v2#S5.SS1) (`arXiv:2509.06676v2`), it was conjectured based on small-horizon performance estimation (PEP) experiments that for every $\gamma \in (0, (2\sqrt{2}-1)/L)$ and every $N = 2^k$,

$$
F(y^N) - F(x^\star) \le \frac{\|w^1 - w^\star\|^2}{4\gamma\rho^k}.
$$

**We strictly disprove Conjecture 5.6** via explicit, fixed, finite-dimensional convex pairs $(f, g)$ — where $f$ is the $1/L$-Moreau envelope of a finite polyhedral convex function and $g$ is a finite polyhedral convex function, both globally finite on $\mathbb{R}^d$ and minimized at $0$ ($x^\star = w^\star = 0$, $\|w^1 - w^\star\| = 1$):

| Horizon $N = 2^k$ | $\gamma L$ | Dimension $d$ | Terminal Gap $F(y^N)-F(0)$ | Conjectured Bound $\frac{1}{4\gamma\rho^k}$ | Violation Ratio | Exact Certificate |
| ---: | :---: | ---: | :---: | :---: | :---: | :--- |
| **1024** ($2^{10}$) | $9/5$ | `3999` | $[0.003128802620,\; 0.003128802621]$ | $[0.000037169194,\; 0.000037169195]$ | **`84.177303850–84.177303851×`** | [`counterexample-1024.json`](certificates/counterexample-1024.json) |
| **2048** ($2^{11}$) | $9/5$ | `1539` | $[0.001095937172,\; 0.001095937173]$ | $[0.000015395984,\; 0.000015395985]$ | **`71.183311469–71.183311470×`** | [`counterexample.json`](certificates/counterexample.json) |
| **2048** ($2^{11}$) | $1$ | `7967` | $[0.000860210546,\; 0.000860210547]$ | $[0.000015395984,\; 0.000015395985]$ | **`55.872395614–55.872395615×`** | [`counterexample-unit.json`](certificates/counterexample-unit.json) |

### Unbounded Blow-Up Across All Larger Dyadic Horizons

Each local integer table satisfies certified positive tail inequalities ($\eta_9 v_t > U_{it}^+$ and $\eta_9 c_i > U_{it}^-$ with $\eta_9 > 1$ and $U_9 > 3$). Replicating the exact same 4-query local table on $2^m + 1$ orthogonal sites yields valid counterexamples for **every larger dyadic horizon** $N = 4 \cdot 2^m$ ($m \ge 9$), with block scale $U_m > 3^{2^{m-9}} = 3^{N/2048}$:

* Even with **unit initial radius** $\|w^1 - w^\star\| = 1$ (and even at the standard proximal choice $\gamma = 1/L$), the worst-case last-iterate objective gap does not merely miss the $O(N^{-\log_2(1+\sqrt{2})})$ silver rate — **it diverges to $+\infty$ exponentially in $N$** ($F(y^N) - F(0) > V \cdot 3^{N/1024}$, already exceeding $1.51 \times 10^4$ at $N = 4096$, over $2.3 \times 10^9\times$ the conjectured bound).

---

## Visual Overview: Why Small-$N$ PEP Experiments Missed the Failure

![Phase Transition from Certified Small N to Explosive Divergence](figures/counterexample_blowup.png)

![Shifted Orthogonal-Site Mechanism and Exact Dyadic Scale Trajectory](figures/shifted_block_mechanism.png)

---

## Complete Boundary Map: Where the Conjecture Holds vs. Fails

In addition to the disproof, the companion manuscript ([`paper/silver-drs.pdf`](paper/silver-drs.pdf)) explains **why** Conjecture 5.6 passed numerical PEP tests and delineates the exact structural boundary separating convergence from blow-up:

![Complete Landscape of Silver-Relaxed Douglas-Rachford Splitting](figures/landscape_summary.png)

| Function Class | Parameter Range ($\gamma L$) | Certified / Proved Horizons | Result & Verification |
| :--- | :---: | :--- | :--- |
| General finite-dim $L$-smooth convex $f$, closed proper convex $g$ | $(0, 2]$ | $N \in \{2, 4, 8, 16, 32\}$ | **Tight bound holds** (Thm. 1(c), exact $\mathbb{Q}(\sqrt{2})$ PSD certificates + `TwoQueries.lean`) |
| General finite-dim $f, g$ | $(0, 2\sqrt{2}-1]$ | $N = 64$ | **Tight bound holds** (8,386 nonnegative multipliers, rank 129) |
| General finite-dim $f, g$ | $(0, 17/16]$ / $(0, 1/16]$ | $N = 128$ / $N = 256$ | **Tight bound holds** (exact 512/768-bit & integer-congruence PSD certificates) |
| **General finite-dim non-quadratic $f$, polyhedral $g$** | **$\gamma L = 9/5$ and $\gamma L = 1$** | **All $N = 2^k \ge 1024$** | **STRICTLY FAILS** ($84.18\times$ at $N=1024$; $71.18\times$ & $55.87\times$ at $N=2048$; diverges to $+\infty$) |
| Arbitrary convex quadratic $f$ + arbitrary closed proper convex $g$ | $(0, 2\sqrt{2}-1]$ | **All $N = 2^k$** | **Tight bound holds** (Thm. 4, exact Bernstein PSD + `SilverLift.lean`; minimax $\Theta(N^{-\log_2\rho})$) |
| Conservative-residual nonlinear pairs ($D = \nabla \Psi$) | $(0, 2]$ | **All $N = 2^k$ ($k \ge 1$)** | **Bound holds** (Thm. 5, envelope gradient flow + `SilverLift.lean`) |
| 1D or jointly separable $(f, g)$ | $(0, 2]$ | **All $N = 2^k$** | **Tight bound holds** (Thm. 1(a), exact attainment for all $k$) |
| Strongly convex $f$ ($\gamma\mu \ge 1/3$) + arbitrary $g$ | $\gamma\mu \ge 1/3,\ \gamma L \le 2\sqrt{2}-1$ | **All $N = 2^k$ ($k \ge 1$)** | **Bound holds** (Thm. 1(f), pure Lean 4 `Contractive.lean`, $O(\rho^{-2k})$ for $N \ge 8$) |
| Two non-commuting convex quadratics (incl. affine constraints) | $(0, 2\sqrt{2}-1]$ | **All $N = 2^k$** | **Bound holds** with limiting worst-case ratio $\approx 0.36369174608$ (Thm. 2, `Quadratic.lean`, `quadratic_seed.py`) |
| Single proximal pair ($N = 1$, Conjecture 5.1 base case) | $(0, 2\sqrt{2}-1]$ | $N = 1$ | **Exact threshold** $\gamma L \le 2\sqrt{2}-1$ (`OneQuery.lean`, pure Lean 4) |
| Any predetermined real relaxation schedule (general class) | Any $L > 0$ | **All $N \ge 1$** | **Lower bound** $\Omega(N^{-\log_2(1+\sqrt{2})})$ transferred from `arXiv:2611.30100v1` (`Polyhedral.lean`) |

---

## Independent Verification (Zero-Dependency Python + Lean 4.14.0)

### 1. Exact Counterexample Verification (Python 3.10+ standard library only)

```bash
# Exact algebraic verification in Q(sqrt(2)) — main 4-query counterexample (71.18x)
python3 -B shifted_blocks.py certificates/counterexample.json

# Independent outward-rounded ambient-coordinate replay (10,757,122 ordered support pairs)
python3 -B replay_counterexample.py certificates/counterexample.json

# Additional certified counterexamples: N=1024 (84.18x) and standard gamma*L=1 (55.87x)
python3 -B shifted_blocks.py certificates/counterexample-1024.json
python3 -B replay_counterexample.py certificates/counterexample-1024.json
python3 -B shifted_blocks.py certificates/counterexample-unit.json
python3 -B replay_counterexample.py certificates/counterexample-unit.json
```

### 2. Lean 4.14.0 Kernel Verification (`0 sorry`, `0` custom axioms, `0 native_decide`)

All eight Lean 4.14.0 modules (`Counterexample.lean`, `OneQuery.lean`, `TwoQueries.lean`, `Contractive.lean`, `Polyhedral.lean`, `Quadratic.lean`, `SilverTheory.lean`, `SilverLift.lean`) compile cleanly against the pinned `mathlib` commit (`4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`):

```bash
lake exe cache get Mathlib/Analysis/InnerProductSpace/Basic.lean Mathlib/Data/Real/Sqrt.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/FieldSimp.lean
lake build
```

Verified axiom audit for [`Counterexample.lean`](Counterexample.lean):

```text
'SilverDR.Counterexample.reconstruct_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'SilverDR.Counterexample.first_supports' depends on axioms: [propext]
'SilverDR.Counterexample.second_supports' depends on axioms: [propext]
'SilverDR.Counterexample.ratio_gt_71' depends on axioms: [propext, Classical.choice, Quot.sound]
'SilverDR.Counterexample.local_support_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'SilverDR.Counterexample.tail_conditions' depends on axioms: [propext]
```

### 3. Positive Certificates & Companion Checks

```bash
python3 -O -B verify.py 1 2 3 4 5 6 7
python3 -O -B verify.py 8
python3 -O -B verify.py 1 2 3 4 5 6 7 --psd dyadic
python3 -B quadratic_first.py
python3 -B quadratic_seed.py
python3 -B tangent_witness.py --self-test
python3 -B trace_extrema.py --self-test
python3 -B ray_return.py --self-test
python3 -B cone_return.py --self-test
python3 -B shadow_hull.py --self-test
python3 -B first_query.py --self-test
python3 -B simplex_witness.py --self-test
```

### 4. Trust Boundary Statement

* **Lean 4.14.0 kernel ([`Counterexample.lean`](Counterexample.lean)):** proves all local 4-query integer support inequalities, all 9 adjacent-block scaled bridge inequalities, the unbounded tail-extension inequalities, the strict violation `ratio > 71`, and `reconstruct_pair` (deriving both unrestricted proximal minimizations from global supporting planes of $\phi$ and $g$). Uses pure kernel reduction (`decide`, `nlinarith`, `linarith`) with zero `sorry`, zero custom axioms, and zero `native_decide`.
* **Mathematical text + two independent exact Python verifiers:** [`paper/counterexample.pdf`](paper/counterexample.pdf) proves global $L$-smoothness of the Moreau envelope $f = \mathrm{Moreau}_{1/L}(\phi)$ and the orthogonal-site embedding in $\mathbb{R}^{1539}$; [`shifted_blocks.py`](shifted_blocks.py) (exact $\mathbb{Q}(\sqrt{2})$) and [`replay_counterexample.py`](replay_counterexample.py) (independent 224-bit outward-rounded interval replay across all 10,757,122 ordered support pairs) cross-verify the full ambient trajectory.

---

## Reproducing the Figures & Manuscripts

```bash
# Regenerate all 3 figures (PNG + vector PDF) directly from the JSON certificates
uv run --with matplotlib --with numpy python3 scripts/generate_figures.py

# Compile manuscripts (with tectonic or pdflatex)
tectonic paper/counterexample.tex
tectonic paper/silver-drs.tex
```

---

## Citation & Acknowledgments

If you use these counterexamples, certificates, or formal proofs, please cite [`CITATION.cff`](CITATION.cff) or:

```bibtex
@software{wang2026silverdrs,
  author       = {Yifan Wang},
  title        = {A Counterexample to the Silver Douglas--Rachford Conjecture and Sharp Last-Shadow Bounds},
  year         = {2026},
  month        = nov,
  version      = {v1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24619665},
  url          = {https://doi.org/10.5281/zenodo.24619665}
}
```

**Acknowledgments.** AI tools were used to assist with exploration and verification.
