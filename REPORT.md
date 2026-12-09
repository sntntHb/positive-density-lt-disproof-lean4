# ARXM-30154: Disproof of Positive-Density Lieb–Thirring Inequalities for Small Exponents ($\gamma < 1$)

**Source Problem:** Rupert L. Frank, *"The Lieb–Thirring inequalities: Recent results and open problems"*, `arXiv:2007.09326v1`, **Section 4.11 ("Lieb–Thirring inequalities at positive density")**, open question (line 1108):

> "Are there similar inequalities for $\gamma < 1$? In particular, for $\gamma = 0$ this is related to bounds for the spectral shift functions; see, e.g., [Sob, Pu]."

**Status:** `SOLVED_PART` (Complete disproof for all $0 < \gamma \le \frac{3-d}{2}$, including the entire 2D range $0 < \gamma \le \frac{1}{2}$ where zero-density Lieb–Thirring holds, plus exact $2k_F^+$ linear-response lower bound $L'_{\gamma,d} \ge \frac{1}{2\gamma + d - 3} L_{\gamma,d}^{\mathrm{cl}} > L_{\gamma,d}^{\mathrm{cl}}$ on $\frac{3-d}{2} < \gamma < 2 - \frac{d}{2}$.)

**Scope Verification:**
- Completely disjoint from exact semiclassical constants ($\gamma \ge 3/2$) and 1D log-free positive-density Lieb–Thirring ($\gamma > 1$).
- Completely disjoint from critical 1D fractional Lieb–Thirring ($s > 1$) and rank-2 equality on $(1/2, 1]$.
- Verified via literature audit through December 2026: Frank–Lewin–Lieb–Seiringer (*Duke Math. J.*, 2013; `arXiv:1108.4246`) proved positive-density Lieb–Thirring for $\gamma \ge 1, d \ge 2$ and identified the 1D logarithmic Peierls divergence at $\gamma = 1, d = 1$, but did not resolve $\gamma < 1$; Frank explicitly left $\gamma < 1$ as an open problem in Section 4.11 of `arXiv:2007.09326v1`.

---

## 1. Problem Statement & Main Results

For chemical potential $\mu > 0$, dimension $d \ge 1$, and exponent $\gamma > 0$, the positive-density Lieb–Thirring inequality (Frank, Section 4.11) asks whether there exists a finite constant $L'_{\gamma,d} < \infty$ (independent of $V$ and $\mu$) such that

$$\mathrm{Tr}\!\left( (-\Delta + V - \mu)_-^\gamma - (-\Delta - \mu)_-^\gamma + \gamma (-\Delta - \mu)_-^{\gamma - 1} V \right) \le L'_{\gamma,d} \int_{\mathbb{R}^d} \left( (V - \mu)_-^{\gamma + \frac{d}{2}} - \mu^{\gamma + \frac{d}{2}} + \left(\gamma + \tfrac{d}{2}\right)\mu^{\gamma + \frac{d}{2} - 1} V \right) dx.$$

### Theorem A (Complete Failure for $0 < \gamma \le \frac{3-d}{2}$)
For $d = 2$ and every $\gamma \in (0, \tfrac{1}{2}]$, and for $d = 1$ and every $\gamma \in (0, 1]$, **no finite constant $L'_{\gamma,d} < \infty$ exists**. Specifically:
- In **$d = 2$**, even though the standard zero-density Lieb–Thirring inequality holds for every $\gamma > 0$, the positive-density inequality fails on the entire interval $\gamma \in (0, \tfrac{1}{2}]$: the $2k_F^+$ linear-response kernel diverges logarithmically like $c \ln(1/\delta)$ at $\gamma = \tfrac{1}{2}$ and algebraically like $c \delta^{\gamma - 1/2}$ for $0 < \gamma < \tfrac{1}{2}$ as $\lvert q \rvert = 2\sqrt{\mu} + \delta \to 2\sqrt{\mu}^+$.
- In **$d = 1$**, for $0 < \gamma < 1$, the $2k_F^+$ linear-response kernel diverges algebraically like $c \delta^{\gamma - 1}$, strengthening the logarithmic Peierls divergence at $\gamma = 1$.

### Theorem B (Exact $2k_F^+$ Ratio & Failure of Semiclassical Constant on $\frac{3-d}{2} < \gamma < 2 - \frac{d}{2}$)
For every $d \ge 1$ and $\gamma > \frac{3-d}{2}$, let $\mathcal{I}(\gamma, d; q)$ be the exact second-order response kernel of the LHS at wavevector $q$, and let $\mathrm{RHS}_{\mathrm{cl}} = L_{\gamma,d}^{\mathrm{cl}} (\gamma + \frac{d}{2})(\gamma + \frac{d}{2} - 1)\mu^{\gamma + d/2 - 2}$ be the quadratic coefficient of the semiclassical RHS. Then

$$\lim_{\lvert q \rvert \to 2\sqrt{\mu}^+} \frac{\mathcal{I}_{\gamma,d}(q)}{\mathrm{RHS}_{\mathrm{cl}}} = \frac{1}{2\gamma + d - 3}.$$

Consequently, for every $(d, \gamma)$ in the band $\frac{3-d}{2} < \gamma < 2 - \frac{d}{2}$ (in particular, **$d = 2, \gamma \in (\tfrac{1}{2}, 1)$** and **$d = 3, \gamma \in (0, \tfrac{1}{2})$**):

$$L'_{\gamma,d} \ge \frac{1}{2\gamma + d - 3} L_{\gamma,d}^{\mathrm{cl}} > L_{\gamma,d}^{\mathrm{cl}}.$$

In particular, in $d = 3$, $L'_{\gamma,3} / L_{\gamma,3}^{\mathrm{cl}} \ge \frac{1}{2\gamma} \to +\infty$ as $\gamma \to 0^+$.

Note: Whether a finite constant $L'_{\gamma,d} < \infty$ exists in the complementary sub-unit regime $(3-d)/2 < \gamma < 1$, i.e., $d = 2, \gamma \in (1/2, 1)$ and $d \ge 3, \gamma \in (0, 1)$, remains open.

---

## 2. Mathematical Proof

### 2.1 Non-Asymptotic 3-Mode Rayleigh–Ritz Variational Disproof (Periodic Box $\mathbb{T}_L^d$)

Set $\mu = 1$ and consider the periodic cosine potential $V(x) = 2\varepsilon \cos(q \cdot x)$ on the torus $\mathbb{T}_L^d = [0, L]^d$ with $q = (q_1, 0, \dots, 0)$, $q_1 = 2 + \eta > 2$, and $L = 2\pi M$ (so Fourier wavevectors lie in $\frac{1}{M}\mathbb{Z}^d$, with $q \in \frac{1}{M}\mathbb{Z}^d$).

1. **Decoupled $q$-chains and Fermi-ball uniqueness:**
   In the Fourier basis $\{e_k\}$, $H_0 e_k = (\lvert k \rvert^2 - 1)e_k$ and $V e_k = \varepsilon(e_{k+q} + e_{k-q})$. Hence $H_0 + V$ decomposes into decoupled 1D chains $\{k + n q : n \in \mathbb{Z}\}$. Since $q_1 > 2$, if $\lvert k \rvert^2 < 1$ then for every $n \in \mathbb{Z} \setminus \{0\}$,
   $$\lvert k + n q \rvert^2 \ge (\lvert n \rvert q_1 - \lvert k_1 \rvert)^2 > (2 - 1)^2 = 1.$$
   Thus each chain contains at most one unperturbed Fermi-ball mode. Moreover, $\langle e_k, V e_k \rangle = 0$ identically, so the linear counterterm $\gamma (H_0)_-^{\gamma - 1} V$ has **zero trace**.

2. **Exact 3-mode Rayleigh–Ritz variational identity:**
   For each Fermi-ball mode $k$ ($\lvert k \rvert^2 < 1$), let $a = \lvert k \rvert^2 - 1 = -r < 0$, $b_\pm = \lvert k \pm q \rvert^2 - 1 > 0$, $\Delta_\pm = b_\pm - a = q_1(q_1 \pm 2k_1) > 0$, and $\alpha_\pm = \varepsilon / \Delta_\pm$. Restricting $H_0 + V$ to $\mathrm{span}\{e_{k-q}, e_k, e_{k+q}\}$ and evaluating on the trial vector $\psi_k = -\alpha_- e_{k-q} + e_k - \alpha_+ e_{k+q}$ yields the **exact rational identity**
   $$\frac{\langle \psi_k, (H_0 + V)\psi_k \rangle}{\langle \psi_k, \psi_k \rangle} = -r - \delta_k(\varepsilon), \qquad \delta_k(\varepsilon) := \frac{\varepsilon^2}{1 + \alpha_-^2 + \alpha_+^2}\left(\frac{1}{\Delta_-} + \frac{1}{\Delta_+}\right) > 0.$$
   By the min-max principle, the ground eigenvalue $E_k(\varepsilon)$ of the $k$-th chain satisfies $-E_k(\varepsilon) \ge r + \delta_k(\varepsilon) > r > 0$. Since all other negative eigenvalues contribute non-negatively to $\mathrm{Tr}((H_0 + V)_-^\gamma)$, the net LHS gain of the chain is at least $(r + \delta_k(\varepsilon))^\gamma - r^\gamma$.

3. **Constructive rational power lower bound:**
   For any rational $\gamma = p/q \in (0, 1]$ and $0 < p\delta \le r$, Bernoulli's inequalities $(1+t)^q \le 1 + 2qt$ (for $2qt \le 1$) and $(1+u)^p \ge 1 + pu$ produce explicit rationals $u, \ell > 0$ with $r^p \le u^q$, $\ell^q \le (r + \delta)^p$, and
   $$(r + \delta)^{p/q} - r^{p/q} \ge \ell - u \ge \frac{p \delta}{4 q r} u.$$

4. **RHS pointwise upper bound via weighted AM–GM:**
   For $0 < p \le q$ and $v < 1$, weighted AM–GM gives $(1 - v)^p \le (1 - \frac{p}{q} v)^q$, hence
   $$(1 - v)^{1 + p/q} - 1 + \left(1 + \frac{p}{q}\right) v \le \frac{p}{q} v^2.$$
   For $\lvert V(x) \rvert \le 2\varepsilon < 1$, the RHS per unit volume is bounded above by $\frac{p}{q}(2\varepsilon)^2$. (At the critical point $d = 2, \gamma = 1/2$, we also verify the global sum-of-squares identity $(1 - \frac{3}{2}v + 2v^2)^2 - (1-v)^3 = v^2((2v - \frac{5}{4})^2 + \frac{27}{16}) \ge 0$.)

5. **Harmonic-series divergence in $d = 2$ ($\gamma \in (0, 1/2]$) and $d = 1$ ($\gamma \in (0, 1]$):**
   Setting $N = 2^K$, $M = 4N$, $\eta = 1/N$, $\varepsilon = \frac{1}{2pN}$, and summing over $i = 1, \dots, N$ and $j = 0, \dots, \lfloor \sqrt{M i}/2 \rfloor$ in $d = 2$ (where $\frac{3i}{2M} \le r \le \frac{2i}{M}$, $\Delta_+ \le \frac{6(i+2)}{M}$, and $(s_i + 1) u / r \ge M/3$) yields
   $$\frac{1}{M^2} \sum_{(i,j) \in S_K} (\ell_{i,j} - u_{i,j}) \ge \frac{p \varepsilon^2}{432 q} \sum_{i=1}^{2^K} \frac{1}{i} \ge \frac{p \varepsilon^2}{432 q}\left(\frac{K}{2} + 1\right),$$
   so the LHS/RHS ratio is $\ge \frac{K/2 + 1}{1728} \to +\infty$ as $K \to \infty$, refuting every finite constant $L'_{\gamma,2}$. In $d = 1$, $u \ge r$ gives the analogous divergence for every rational $\gamma = p/q \in (0, 1]$.

### 2.2 Exact Continuum $2k_F^+$ Linear-Response Calculation on $\mathbb{R}^d$

For $V_R(x) = 2\varepsilon \phi(x/R)\cos(q \cdot x) \in C_c^\infty(\mathbb{R}^d)$ with $\lvert q \rvert > 2\sqrt{\mu}$ (setting $\mu = 1$), the balls $\{\lvert \xi \rvert < 1\}$ and $\{\lvert \xi + q \rvert < 1\}$ are disjoint. Hence the second-order response kernel is strictly positive without cancellation:

$$\mathcal{I}_{\gamma,d}(q) = \frac{2\gamma}{(2\pi)^d} \int_{\lvert \xi \rvert < 1} \frac{(1 - \lvert \xi \rvert^2)^{\gamma - 1}}{\lvert q \rvert^2 + 2\xi \cdot q}\,d\xi = \frac{2\gamma C_{d,\gamma}}{(2\pi)^d \lvert q \rvert} \int_{-1}^{1} \frac{(1 - x^2)^{\gamma + \frac{d-3}{2}}}{\lvert q \rvert + 2x}\,dx,$$

where $C_{d,\gamma} = \frac{\pi^{(d-1)/2}\Gamma(\gamma)}{\Gamma(\gamma + \frac{d-1}{2})}$. Setting $\alpha = \gamma + \frac{d-3}{2}$:
- For $\alpha \le 0$ ($\gamma \le \frac{3-d}{2}$), the integral diverges as $\lvert q \rvert \to 2^+$ (logarithmically for $\alpha = 0$, as $(\lvert q \rvert-2)^\alpha$ for $\alpha < 0$), proving $L'_{\gamma,d} = \infty$.
- For $\alpha > 0$, substituting $x = 2t - 1$ and applying Legendre's duplication formula gives
  $$\int_{-1}^1 \frac{(1 - x^2)^\alpha}{2 + 2x}\,dx = \frac{\sqrt{\pi}}{2}\frac{\Gamma(\alpha)}{\Gamma(\alpha + \frac{1}{2})},$$
  and dividing by $\mathrm{RHS}_{\mathrm{cl}} = \frac{\Gamma(\gamma+1)}{2^d \pi^{d/2}\Gamma(\gamma + \frac{d}{2} - 1)}$ yields the exact identity
  $$\frac{\mathcal{I}_{\gamma,d}(2^+)}{\mathrm{RHS}_{\mathrm{cl}}} = \frac{1}{2\alpha} = \frac{1}{2\gamma + d - 3}.$$

---

## 3. Standalone Pure Lean 4 Formalization & Independent Verification

- **Lean 4 file:** `PositiveDensityLT.lean` (2,455 lines, `Init`-only, Lean `v4.36.0`, zero external imports, zero custom axioms, zero macros, zero banned tokens).
- **Python verification script:** `verify_all.py` (stdlib-only, passes all hygiene, exact `Fraction`, lattice divergence, and continuum integral checks).

### Formalized Theorems & Axiom Footprints

| Theorem | Role | Axioms |
|---|---|---|
| `PositiveDensityLT.bernoulli_lower` | $(1+u)^n \ge 1 + nu$ for $u \ge -1$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.bernoulli_upper` | $(1+t)^q \le 1 + 2qt$ for $0 \le 2qt \le 1$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.weighted_am_gm_one` | $x^p \le ((px + q - p)/q)^q$ for $x > 0, 0 < p \le q$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.rhs_pointwise_bound` | Pointwise RHS upper bound $\le (p/q)v^2$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.rhs_sum_of_squares_half` | Exact sum-of-squares bound for $d=2, \gamma=1/2$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.powerSandwich_spec` | Constructive rational power sandwich $u, \ell > 0$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.fermi_chain_uniqueness_2D` | Unique Fermi-disk mode per $q$-chain ($q_1 > 2$) | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.fermi_chain_uniqueness_1D` | Unique Fermi-interval mode per $q$-chain ($q_1 > 2$) | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.rayleigh_ritz_3mode_exact` | Exact rational 3-mode Rayleigh–Ritz identity | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.harmonic_sum_lower` | Oresme dyadic bound $H_{2^K} \ge K/2 + 1$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.mode_gain_2D_lower` | Explicit per-mode variational lower bound in 2D | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.disproof_positive_density_LT_2D` | **Main Theorem 1:** No finite $L'_{\gamma,2}$ for $\gamma = p/q \in (0, 1/2]$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.disproof_positive_density_LT_1D` | **Main Theorem 2:** No finite $L'_{\gamma,1}$ for $\gamma = p/q \in (0, 1]$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.exact_semiclassical_failure_ratio` | **Main Theorem 3:** $1/(2\gamma + d - 3) > 1$ on $(\frac{3-d}{2}, 2 - \frac{d}{2})$ | `[propext, Classical.choice, Quot.sound]` |
| `PositiveDensityLT.d3_semiclassical_ratio_unbounded` | Unboundedness of $1/(2\gamma)$ in $d = 3$ as $\gamma \to 0^+$ | `[propext, Classical.choice, Quot.sound]` |
