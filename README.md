# Disproof of Positive-Density Lieb–Thirring Inequalities for Small Exponents (`arXiv:2007.09326v1`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR](https://img.shields.io/badge/unsolved--science-PR_%234800-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4800)
[![Verify Lean 4](https://github.com/sntntHb/positive-density-lt-disproof-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/positive-density-lt-disproof-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076110.svg)](https://doi.org/10.5281/zenodo.25076110)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) non-asymptotic disproof of **Section 4.11, line 1108** ("Are there similar inequalities for $\gamma < 1$?") from Rupert L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems* (`arXiv:2007.09326v1`, `ARXM-30154`).

## Main Results

1. **Complete Disproof for $0 < \gamma \le (3-d)/2$ (`disproof_positive_density_LT_2D`, `disproof_positive_density_LT_1D`):**
   - No finite positive-density Lieb–Thirring constant $L'_{\gamma, d} < \infty$ exists for **$d = 2, \gamma \in (0, 1/2]$** (even though zero-density Lieb–Thirring holds for every $\gamma > 0$ in $d = 2$) or for **$d = 1, \gamma \in (0, 1]$**.
   - Proved non-asymptotically via an explicit 3-mode Rayleigh–Ritz variational lower bound (`rayleigh_ritz_3mode_exact`) on periodic cosine potentials $V(x) = 2\varepsilon \cos((2 + 2^{-K}) x_1)$, yielding Oresme harmonic-series divergence (`harmonic_sum_lower`) in $K$.
2. **Exact $2k_F^+$ Semiclassical Failure Band (`exact_semiclassical_failure_ratio`, `d3_semiclassical_ratio_unbounded`):**
   - For all $d \ge 1$ and $\gamma > (3-d)/2$, the exact $2k_F^+$ linear-response ratio equals $1 / (2\gamma + d - 3)$, forcing $L'_{\gamma, d} > L_{\gamma, d}^{\mathrm{cl}}$ on $d = 2, \gamma \in (1/2, 1)$ and $d = 3, \gamma \in (0, 1/2)$.
   - In $d = 3$, this ratio satisfies $L'_{\gamma, 3} / L_{\gamma, 3}^{\mathrm{cl}} \ge 1/(2\gamma) \to +\infty$ as $\gamma \to 0^+$.

*Scope note:* Completely disjoint from open PRs `#3698` (Section 4.11 Questions A & B: $\gamma \ge 3/2$ semiclassical constants and 1D log-free $\gamma > 1$), `#4163` (critical 1D fractional LT), `#1711`, and `#4782` (spec audits). Existence of a finite constant $L'_{\gamma, d} < \infty$ in the complementary sub-unit regime $(3-d)/2 < \gamma < 1$ remains open.

## Files

- [`PositiveDensityLT.lean`](PositiveDensityLT.lean) — 2,455-line standalone pure Lean 4 (`Init`-only) formalization (15 exported theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (static audit, exact `Fraction` algebraic checks, 2D/1D lattice divergence, and continuum $2k_F^+$ response-kernel checks).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean PositiveDensityLT.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
