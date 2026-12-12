# Wave 20 Carbon Discovery Seat #2 — Non-Axiomatic Metric Coupling, Non-Commuting Limits, Paired Translation Vanishing, and Cross-Pillar `C -> B` Rigidity

**Date:** 2026-12-13 · **Corpus Base:** `HEAD = 502906b` (with inline `7a5f9af` / `1b32c16` mathematical context) · **Gate C:** `0/6` · **Research Leverage:** `HIGH`
**Standalone Verifier:** [`attacks/checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py`](../checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py) (`614` exact checks pass, `34/34` planted mutations rejected in `< 1s` zero-dependency pure Python, both normal and `-O` modes).
**Active Ledger & Schema:** [`attacks/wave-20/ACTIVE_ERRATA.md`](ACTIVE_ERRATA.md) · [`attacks/wave-20/wave21_strategic_consensus_sol_fable_carbon.md`](wave21_strategic_consensus_sol_fable_carbon.md) · [`tools/LANE_COMPLETION_SCHEMA.md`](../../tools/LANE_COMPLETION_SCHEMA.md)

---

## Executive Synthesis of the Three Foundational Missions

1. **Mission 1 (Non-Axiomatic Metric Coupling & Cross-Pillar Separation):** We prove the exact unimodular diagonal torus identity $\inf_{\det W = 1} \frac{1}{g}\lambda_1(W\cdot L)^2 = (\mathcal N_{\min}(L))^{2/g}$ (`Theorem 1.1`). This **refutes** the unqualified reading of `05dcca4` Axiom 3 on reducible Hecke orders: finite-index coset gluing across $Q_d = O/T$ leaves the trivial coset $O^\vee \subset T^\vee$ unglued, so $\lambda_1(\operatorname{diag}(\varepsilon,\varepsilon^{-1}) T_m^\vee) = \varepsilon \to 0$ for all $0 < \varepsilon \le (m^2-1)^{-1/4}$. Even strict coordinate-hyperplane avoidance inside an algebraic domain fails whenever a single Galois conjugate is omitted from the metric target (`L_biquad` in $\mathbb R^3$, $|v_1 v_2 v_3| = (\sqrt{3}-\sqrt{2})^{2r+1} \to 0$). Genuine non-axiomatic metric coupling arises by **two distinct mechanisms**: (I) complete-conjugate embedding of a **single** number field $K$ (`Pillar 1`, $\mathcal N_{\min}(\sigma(\mathfrak a)) \ge N\mathfrak a > 0$), or (II) pairing $\det W \ge V_{\min}$ with a per-coordinate Parseval/Deligne ceiling $W_{jj} \le W_{\max}$ (`Pillar 2`, giving $w_i \ge V_{\min}/W_{\max}^{g-1}$ and explaining the exponential `BIG7 M10` complement-height dilution as $g(N) \to \infty$), or (III) bounding period-frame trace anisotropy strictly below the sharp Samuelson threshold $\eta(Q) < \frac{1}{D'-1}$ (`Proposition 1.3`). Finally, via explicit formal infinite-product Krichever lifts onto $y^2 + xy = x^3$ — including Euler's pentagonal product $1 - z_{\mathrm{Eis}}(q) = \prod_{d\ge 1}(1-q^d)$ for Eisenstein $\sigma_1(n)$ — we prove a **complete $6 \times 6$ logical independence theorem** (`Theorem 1.2`) across all 5 standing Wave-21 decoys: **no single pillar mechanism covers all three pillars simultaneously**.
2. **Mission 2 (Exact Non-Commuting Limits & `ROUND7`'s `66/90` Zero Translation Determinants):** By Minkowski's Convex Body Theorem on $I_m(u) = (\mathfrak b(u)\mathfrak D_K^{-1})^m$, we prove the universal upper jaw $0 \le \frac{E_m(u)}{m D_K} \le \frac{1}{2m}$ for **every** number field $K \ne \mathbb Q$, **every** $u \in K^\times$, and **every** $m \ge 1$ (`Theorem 2.1`). Consequently, the **discriminant-normalized** surplus $\frac{E_{m,n}}{m D_{F_n}}$ vanishes **uniformly** as $m \to \infty$ (the limits $\lim_{m\to\infty}$ and $\sup_{(F_n,u_n)}$ **commute** after dividing by $D_{F_n}$, sandwiching both `BIG7`'s verified $\frac{2}{464m+5}$ and provisional $\frac{1}{8m+11}$ strictly below $\frac{1}{2m}$), whereas the **unnormalized** fee $E_{m,n}/m$ has non-commuting limits ($0 < +\infty$) and neither touches the scalar sign $h(u_n) - D_{F_n}$. On `ROUND7 §1.4`'s 90 paired Brox starts, we prove (`Theorem 2.2`) that $\gcd(T_2, T_{-4}) = 1$ gives raw saturation cokernel $|Q_{\tilde d}| = J = R(CFGD)$ and exact rounding-tube criterion for $\mathfrak h = r_2 m_{-4} - 2 r_{-4} m_2 = 0$; on the concordant branch $p \equiv \pm 1 \pmod{12}$ with squarefree cofactors, $J = \frac{2(p-\varepsilon)}{3 M_1}$ cancels $-\frac{3}{2}$ in $y_2$ to give $\theta(p) \approx -\frac{1}{M_1}$, and since $\gcd(M_1, 6) = 1 \implies M_1 \in \{1\} \cup [5, \infty) \implies \operatorname{dist}(-1/M_1, \mathbb Z) \le \frac{1}{5} < \frac{1}{4}$, **every** such prime has $\mathfrak h = 0$ (`87.5%` on all $p \equiv \pm 1 \pmod{12}$ through $199$, `100%` on its squarefree-cofactor subset). Because $\gcd(16, 27) = 1$ keeps $b_2 - 2b_{-4} = \log(27/16) > 0$, $\mathfrak h = 0$ is confined strictly to the trivial $X^3 Y \ll (\log p)^8$ regime, reducing `< 5/16` unconditionally to $\limsup_{p\to\infty} \log_p(R(CF)^4 R(GD) r_{\min}) < \frac{69}{16}$.
3. **Mission 3 (Kolyvagin Operator Audit, First Cross-Pillar `C -> B` Rigidity Lemma, and Exact Transferability Obstruction):** We derive the exact 3-term Hecke–Frobenius analytic distribution relation $\sum_{u \equiv u_1 (q)} A_{\ell q}(u) = a_\ell \ell^\rho A_q(u_1) - \Delta_\ell A_q(\ell u_1) - \ell^{2\rho-1} A_q(\ell^{-1} u_1)$ (`Theorem 3.1`), and prove that Kolyvagin's derivative $D_n = \sum_{k=1}^{n-1} k \sigma^k$ is invertible in $\mathbb Q[C_n]$ ($D_n^{-1} = \frac{1}{n}(\sigma-1) + \frac{2}{n^2(n-1)}N_\sigma$), giving **zero sampling-rank gain** on missing-cell fibers while inflating $\mathbb Z$-counts from $O(q)$ to $O(q^2)$ without killing nonprincipal twists. On the positive side, we prove a **universal polynomial-$\mathbb Z$-count analytic derivative-jaw rigidity lemma** (`Theorem 3.2`, sharpening `ROUND6 §1.1`'s $3h+2$ to $2h+3$ at $B=1$, extending to arbitrary $|m_{n,z}| \le X^B$ and $\alpha = 0$ logarithmic functions, and applying directly to Pillar-2 continuous Brox period profiles $\Phi_k^{\mathrm{ell}}(x)$ and $\Delta^{\mathrm{ell}}(x)$). Finally, we resolve `ROUND6 §3`'s half-proof into an **exponential Galois-instability no-go theorem** (`Theorem 3.3`), proving that cyclotomic Galois collapse fails after even super-polynomially small archimedean errors $\exp(-r^\theta \log r)$ and specifying the exact 3 surgical gates for Wave-21's `2` `C -> B` bridge lanes.

---

## 1. LOAD-BEARING PROVED

### 1.1 Exact Anisotropic Torus Infimum & Complete-Conjugate Domain Coupling

**Theorem 1.1 (`PROVED-FULL`) `[theorem | unchecked | universal]`.** *Let $L \subset \mathbb R^g$ ($g \ge 1$) be a full-rank discrete lattice, let $\mathcal T_g = \{W = \operatorname{diag}(w_1, \dots, w_g) : w_j > 0,\ \prod_{j=1}^g w_j = 1\}$, and define the homogeneous multiplicative minimum $\mathcal N_{\min}(L) := \inf_{v \in L \setminus \{0\}} \prod_{j=1}^g |v_j|$.*

1. **(Exact Torus Identity):**
   $$
   \inf_{W \in \mathcal T_g} \frac{\lambda_1(W \cdot L)^2}{g} \ =\ \big(\mathcal N_{\min}(L)\big)^{2/g}. \tag{1.1}
   $$
   *For a number field $K$ of degree $g = r_1 + 2r_2$ and place-respecting weights $W = (w_v)_{v \mid \infty}$ ($w_v > 0$, $\prod_{v \mid \infty} w_v^{n_v} = 1$, $n_v \in \{1, 2\}$) on $K \otimes_{\mathbb Q} \mathbb R \cong \mathbb R^{r_1} \times \mathbb C^{r_2}$, the same identity holds with $\prod_{v \mid \infty} |\sigma_v(x)|^{n_v} = |N_{K/\mathbb Q}(x)|$.*
2. **(Pillar-1 Non-Axiomatic Field-Norm Coupling):** *If $M_{\mathbb Z} = \mathfrak a$ is a nonzero fractional ideal of a single number field $K$ of degree $g = [K:\mathbb Q]$ embedded via all $r_1 + r_2$ archimedean places, and $\mu([\mathfrak a]^{-1}) = \min\{N\mathfrak c : \mathfrak c \subseteq \mathcal O_K,\ [\mathfrak c] = [\mathfrak a]^{-1}\} \ge 1$, then $\mathcal N_{\min}(\sigma(\mathfrak a)) = N\mathfrak a \cdot \mu([\mathfrak a]^{-1}) \ge N\mathfrak a > 0$, so*
   $$
   \inf_{\prod_{v \mid \infty} w_v^{n_v} = 1} \frac{\lambda_1(W \cdot \sigma(\mathfrak a))^2}{g} \ =\ \big(N\mathfrak a \cdot \mu([\mathfrak a]^{-1})\big)^{2/g} \ \ge\ (N\mathfrak a)^{2/g} \ >\ 0. \tag{1.2}
   $$
3. **(Refutation of Unqualified Coset-Gluing Axiom 3 on Reducible Orders):** *Let $O = \prod_{i=1}^r \mathcal O_{K_i}$ have $r \ge 2$ field factors, and let $T \subset O$ be any order of finite index $I = [O:T] < \infty$ (cokernel $Q_d = O/T$). Then $I \cdot (\mathcal O_{K_1} \times \{0\}) \subset T$ and $\mathcal O_{K_1}^\vee \times \{0\} \subset O^\vee \subset T^\vee$, so $\mathcal N_{\min}(T) = \mathcal N_{\min}(T^\vee) = 0$ and $\inf_{W \in \mathcal T_g} \lambda_1(W \cdot T^\vee) = 0$ regardless of how non-trivially $(T^\vee/O^\vee) \times (O/T) \to \mathbb Q/\mathbb Z$ links fractional cosets. Explicitly, on the split glued order $T_m = \{(x,y) \in \mathbb Z^2 : x \equiv y \pmod m\}$ ($m \ge 2$, $|Q_d| = m$) under $W_\varepsilon = \operatorname{diag}(\varepsilon, \varepsilon^{-1})$ ($0 < \varepsilon \le 1$),*
   $$
   \lambda_1(W_\varepsilon \cdot T_m^\vee) \ =\ \begin{cases} \dfrac{\sqrt{\varepsilon^2 + \varepsilon^{-2}}}{m} & \text{if } (m^2 - 1)^{-1/4} \le \varepsilon \le 1, \\[8pt] \varepsilon & \text{if } 0 < \varepsilon \le (m^2 - 1)^{-1/4}. \end{cases} \tag{1.3}
   $$
4. **(Failure of Coordinate-Hyperplane Avoidance under Omitted Galois Conjugates):** *In $K = \mathbb Q(\sqrt{2}, \sqrt{3})$ ($[K:\mathbb Q] = 4$), projecting $M = \mathbb Z \oplus \mathbb Z\sqrt{2} \oplus \mathbb Z\sqrt{3}$ onto three of the four real embeddings gives a full-rank discrete lattice*
   $$
   L_{\mathrm{biquad}} \ =\ \big\{ (m + n\sqrt{2} + k\sqrt{3},\ m - n\sqrt{2} + k\sqrt{3},\ m + n\sqrt{2} - k\sqrt{3}) : (m,n,k) \in \mathbb Z^3 \big\} \ \subset\ \mathbb R^3
   $$
   *of covolume $4\sqrt{6}$ satisfying $v_1 v_2 v_3 \ne 0$ for every $v \in L_{\mathrm{biquad}} \setminus \{0\}$. Yet along Pell solutions $k_r\sqrt{3} - n_r\sqrt{2} = (\sqrt{3}-\sqrt{2})^{2r+1}$ ($3k_r^2 - 2n_r^2 = 1$, $r \ge 0$) with $m = 0$, the omitted fourth conjugate $v_4 = -n_r\sqrt{2} - k_r\sqrt{3} = -(\sqrt{3}+\sqrt{2})^{2r+1}$ absorbs the field norm $v_1 v_2 v_3 v_4 = (2n_r^2 - 3k_r^2)^2 = 1$, yielding $|v_1 v_2 v_3| = (\sqrt{3}-\sqrt{2})^{2r+1} \to 0$ and $\inf_{W \in \mathcal T_3} \lambda_1(W \cdot L_{\mathrm{biquad}}) = 0$.*
5. **(Pillar-2 Reducible Determinant-Ceiling Coupling):** *If $W = \operatorname{diag}(w_1, \dots, w_g) > 0$ satisfies both $\det W \ge V_{\min} > 0$ and a per-axis ceiling $\max_{1 \le j \le g} w_j \le W_{\max} < \infty$, then $\min_{1 \le i \le g} w_i \ge V_{\min} / W_{\max}^{g-1} > 0$.*

*Proof.*
(1) For any $W \in \mathcal T_g$ and $v \in L \setminus \{0\}$, AM–GM yields $\frac{1}{g}\|W v\|_2^2 = \frac{1}{g}\sum_{j=1}^g w_j^2 v_j^2 \ge (\prod_{j=1}^g w_j^2 v_j^2)^{1/g} = (\prod_{j=1}^g |v_j|)^{2/g} \ge (\mathcal N_{\min}(L))^{2/g}$. Conversely, given $\delta > 0$, pick $v^* \in L \setminus \{0\}$ with $\Pi := \prod_{j=1}^g |v_j^*| \le \mathcal N_{\min}(L) + \delta$. If $\Pi > 0$, every $v_j^* \ne 0$, and $w_j := \Pi^{1/g} / |v_j^*|$ defines $W \in \mathcal T_g$ with $\frac{1}{g}\|W v^*\|_2^2 = \Pi^{2/g} \le (\mathcal N_{\min}(L)+\delta)^{2/g}$. If $\Pi = 0$, $Z = \{j : v_j^* = 0\}$ satisfies $1 \le z := |Z| < g$ (since $v^* \ne 0$); setting $w_j = \varepsilon^{-(g-z)/z}$ for $j \in Z$ and $w_j = \varepsilon$ for $j \notin Z$ gives $W \in \mathcal T_g$ with $\frac{1}{g}\|W v^*\|_2^2 = \frac{\varepsilon^2}{g}\sum_{j \notin Z} (v_j^*)^2 \to 0$ as $\varepsilon \to 0^+$. Place-grouped complex pairs follow identically since $n_v = 2$ contributes $2 w_v^2 |\sigma_v(x)|^2$ to the sum and $(w_v^2 |\sigma_v(x)|^2)^2$ to the $g$-fold product.
(2) Every $x \in \mathfrak a \setminus \{0\}$ generates $(x) = \mathfrak a \mathfrak c$ for an integral ideal $\mathfrak c \subseteq \mathcal O_K$ in $[\mathfrak a]^{-1}$, so $|N_{K/\mathbb Q}(x)| = N\mathfrak a \cdot N\mathfrak c \ge N\mathfrak a \cdot \mu([\mathfrak a]^{-1})$, with equality attained at a minimal-norm ideal $\mathfrak c$ in $[\mathfrak a]^{-1}$. Apply (1).
(3) Since $[O:T] = I < \infty$, $I \cdot O \subseteq T$; taking $x_1 \in \mathcal O_{K_1} \setminus \{0\}$ puts $(I x_1, 0, \dots, 0) \in T \setminus \{0\}$ with second coordinate $0$. Dualizing $T \subseteq O$ reverses inclusion to $O^\vee = \prod_{i=1}^r \mathcal O_{K_i}^\vee \subseteq T^\vee$, so $(\mathcal O_{K_1}^\vee \setminus \{0\}) \times \{0\}^{r-1} \subset T^\vee \setminus \{0\}$. On $T_m^\vee = \mathbb Z^2 + \frac{1}{m}(1,-1)\mathbb Z$ with $0 < \varepsilon \le 1$, axis points $(u,0)$ ($u \in \mathbb Z \setminus \{0\}$) have minimum squared norm $\varepsilon^2$ at $(\pm 1, 0)$, $(0, v)$ has $\varepsilon^{-2} \ge \varepsilon^2$, and off-axis points $(u, v)$ ($uv \ne 0$) satisfy $|u|, |v| \ge 1/m$, attaining $\frac{\varepsilon^2 + \varepsilon^{-2}}{m^2}$ at $\pm\frac{1}{m}(1,-1)$. Solving $\varepsilon^2 \le (\varepsilon^2 + \varepsilon^{-2})/m^2 \iff (m^2 - 1)\varepsilon^4 \le 1$ gives (1.3).
(4) Since $\{1, \sqrt{2}, \sqrt{3}, \sqrt{6}\}$ is a $\mathbb Q$-basis of $K$, no nonzero $(m,n,k) \in \mathbb Z^3$ annihilates any of $m \pm n\sqrt{2} \pm k\sqrt{3}$. Subtracting row 1 from rows 2 and 3 of the basis matrix gives $\det = 1 \cdot (-2\sqrt{2})(-2\sqrt{3}) = 4\sqrt{6}$. Defining $(k_r, n_r)$ by $k_r\sqrt{3} - n_r\sqrt{2} = (\sqrt{3}-\sqrt{2})^{2r+1}$ multiplies by $(\sqrt{3}-\sqrt{2})(\sqrt{3}+\sqrt{2}) = 1$ to give $3k_r^2 - 2n_r^2 = 1$ and $v_1 = (\sqrt{3}+\sqrt{2})^{2r+1}$, $v_2 = -v_3 = (\sqrt{3}-\sqrt{2})^{2r+1}$, so $|v_1 v_2 v_3| = (\sqrt{3}-\sqrt{2})^{2r+1} \to 0$.
(5) Immediate from $w_i = (\det W)/\prod_{j \ne i} w_j \ge V_{\min}/W_{\max}^{g-1}$. $\square$

---

### 1.2 Sharp Samuelson Anisotropy Threshold for Period-Map Gram Frames

**Proposition 1.3 (`PROVED-FULL`) `[theorem | unchecked | universal]`.** *Let $Q \succeq 0$ be a nonzero Hermitian operator on $\mathbb C^{D'}$ ($D' \ge 2$) with trace $t = \operatorname{tr}(Q) > 0$ and trace-anisotropy parameter $\eta(Q) := \frac{D' \operatorname{tr}(Q^2)}{t^2} - 1 \in [0, D' - 1]$.*

1. **(Inverse Tightness Falsifier):** *For every effect operator $0 \preceq E \preceq I_{D'}$ of uniform trace density $x = \frac{\operatorname{tr}(E)}{D'} \in (0, 1)$ and $Q$-weighted mass fraction $c = \frac{\operatorname{tr}(Q E)}{t} \in [0, 1]$,*
   $$
   \eta(Q) \ \ge\ \frac{(x - c)^2}{x(1 - x)}. \tag{1.4}
   $$
2. **(Exact Samuelson Threshold vs. High-Dimensional `U5`):** *Every eigenvalue of $Q$ satisfies $\mu_{\min}(Q) \ge \frac{t}{D'}\big(1 - \sqrt{(D' - 1)\eta(Q)}\big) \ge (\det Q)^{1/D'}\big(1 - \sqrt{(D' - 1)\eta(Q)}\big)$. Consequently, $\det(Q) \ge V_{\min} > 0$ combined with $\eta(Q) \le \eta_0$ prevents anisotropic collapse $\mu_{\min}(Q) \to 0$ **if and only if** $\eta_0 < \frac{1}{D' - 1}$. For every $\eta_0 \ge \frac{1}{D' - 1}$, the unimodular diagonal family $Q_\varepsilon = \operatorname{diag}(\varepsilon^{D'-1}, \varepsilon^{-1}, \dots, \varepsilon^{-1})$ ($\det Q_\varepsilon = 1$) satisfies $\eta(Q_\varepsilon) = \frac{1}{D'-1}\big(1 - \frac{D'\varepsilon^{D'}}{\varepsilon^{D'} + D' - 1}\big)^2 < \frac{1}{D' - 1} \le \eta_0$ for all $0 < \varepsilon < 1$ while $\mu_{\min}(Q_\varepsilon) = \varepsilon^{D'-1} \to 0$.*

*Proof.*
(1) Since $\operatorname{tr}(Q - \frac{t}{D'}I) = 0$, $\operatorname{tr}((Q - \frac{t}{D'}I)(E - xI)) = \operatorname{tr}(QE) - \frac{t}{D'}\operatorname{tr}(E) = (c - x)t$. Because $0 \preceq E \preceq I$ implies $E^2 \preceq E$, $\operatorname{tr}((E - xI)^2) = \operatorname{tr}(E^2) - 2x^2 D' + x^2 D' \le x(1 - x)D'$, while $\operatorname{tr}((Q - \frac{t}{D'}I)^2) = \operatorname{tr}(Q^2) - \frac{t^2}{D'} = \eta(Q)\frac{t^2}{D'}$. Cauchy–Schwarz for the Hilbert–Schmidt inner product gives $(x - c)^2 t^2 \le \eta(Q) x(1 - x) t^2$.
(2) Write $\bar\mu = t/D'$ and order eigenvalues $\mu_1 \le \mu_2 \le \dots \le \mu_{D'}$. Cauchy–Schwarz on $\mu_2 - \bar\mu, \dots, \mu_{D'} - \bar\mu$ (whose sum is $\bar\mu - \mu_1$) yields $\sum_{j=2}^{D'}(\mu_j - \bar\mu)^2 \ge \frac{(\bar\mu - \mu_1)^2}{D' - 1}$. Adding $(\mu_1 - \bar\mu)^2$ gives $D' \bar\mu^2 \eta(Q) \ge \frac{D'}{D' - 1}(\bar\mu - \mu_1)^2$, so $\mu_1 \ge \bar\mu(1 - \sqrt{(D'-1)\eta(Q)})$, and $\bar\mu \ge (\det Q)^{1/D'}$ by AM–GM. Direct expansion of $Q_\varepsilon$ gives $\bar\mu = \frac{\varepsilon^{D'-1} + (D'-1)\varepsilon^{-1}}{D'}$ and equality in the $(D'-1)$-term Cauchy–Schwarz since $\mu_2 = \dots = \mu_{D'} = \varepsilon^{-1}$, yielding $\eta(Q_\varepsilon) = \frac{1}{D'-1}(1 - \mu_1/\bar\mu)^2 < \frac{1}{D'-1}$. $\square$

---

### 1.3 Pentagonal-Eisenstein Krichever Lift & Cross-Pillar 6-Clause Independence Theorem

**Theorem 1.2 (`PROVED-FULL`) `[theorem | unchecked | class]`.**

1. **(Explicit Infinite-Product Integral Gorenstein Krichever-Laurent Lifts of Decoy 5):**
   - *Define $z_{\mathrm{Eis}}(q) := 1 - \prod_{d=1}^\infty (1 - q^d) \in q + q^2\mathbb Z[[q]]$ and, for any prime $p \ge 2$, $z_p(q) := 1 - \prod_{j=0}^\infty (1 - q^{p^j})^{(-1)^j} \in q + q^2\mathbb Z[[q]]$. Then inside $\mathbb Z[[q]]dq$,*
     $$
     \frac{dz_{\mathrm{Eis}}(q)}{1 - z_{\mathrm{Eis}}(q)} \ =\ \left(\sum_{n=1}^\infty \sigma_1(n) q^{n-1}\right) dq, \qquad \frac{dz_p(q)}{1 - z_p(q)} \ =\ \left(\sum_{n=1}^\infty a_n^{(p)} q^{n-1}\right) dq, \quad a_n^{(p)} := \sum_{p^j \mid n} (-p)^j. \tag{1.5}
     $$
   - *The multiplicative coefficients $a_n^{(p)}$ have Euler denominator $(1 - X)(1 + pX) = 1 + (p - 1)X - pX^2$ at $p$ and $1 - X$ at every prime $\ell \ne p$, and satisfy the Hasse–Weil trace bound $|a_\ell^{(p)}| \le 2\sqrt{\ell}$ at **every** prime $\ell$ **if and only if** $p \in \{2, 3, 5\}$.*
   - *For $z \in \{z_{\mathrm{Eis}}, z_p\}$, setting $x(q) := z(q)^{-2} - z(q)^{-1} \in q^{-2} + \mathbb Z((q))$ and $y(q) := z(q)^{-3} - 2z(q)^{-2} + z(q)^{-1} \in q^{-3} + \mathbb Z((q))$ embeds the coordinate ring $\mathbb Z[x, y]/(y^2 + xy - x^3)$ of the arithmetic-genus-$1$ integral Gorenstein nodal cubic as a saturated $\mathbb Z((q))$-Laurent subring whose principal parts annihilate $\frac{dz}{1-z}$ by residues ($\operatorname{Res}_{q=0}(H(x(q), y(q))\frac{dz}{1-z}) = 0$ for all $H \in \mathbb Z[x,y]$).*
2. **(Complete 6-Clause Cross-Pillar Independence Theorem):** *Consider the six non-axiomatic structural properties of an arithmetic realization:*
   - `(C1)` *Non-degenerate cotangent scaling under endomorphisms ($d\phi_m \ne 0$, $\operatorname{ord}\det(\phi_m^*|_{\Omega^1}) = o(\deg\phi_m)$);*
   - `(C2)` *Archimedean metric-axis coupling ($\mathcal N_{\min} > 0$ via complete-conjugate field embedding, or $\det W \ge V_{\min}$ with per-axis ceiling $W_{jj} \le W_{\max}$);*
   - `(C3)` *Gorenstein Krichever curve quadratic differential bound ($\dim_{\mathbb Q}\operatorname{Sym}^2 W \le h^0(C, \omega_C^{\otimes 2})$);*
   - `(C4)` *Smooth-fiber Frobenius determinant ($+pX^2$ on degree-2 good Euler factors);*
   - `(C5)` *Hasse–Weil root-modulus / trace bound ($|a_p| \le 2\sqrt{p}$ at good primes);*
   - `(C6)` *Global all-twist $(u, v)$ functional reciprocity / meromorphic continuation across the critical line (prime to fixed bad primes).*

   *No five of `(C1)–(C6)` imply the sixth. Every single clause is isolated by an explicit concrete decoy from the Wave-20 corpus:*

| Isolating Decoy Witness | `(C1)` | `(C2)` | `(C3)` | `(C4)` | `(C5)` | `(C6)` | Exact Failure Mechanism |
|---|:---:|:---:|:---:|:---:|:---:|:---:|---|
| **Decoy 1:** $\mathrm{Fr}_p \circ [m]$ on smooth $E/\mathbb F_p(C)$ ($p \ne 2$, `N1–N3`) | **FAIL** | PASS | PASS | PASS | PASS | PASS | $d\mathrm{Fr}_p = 0$ while $\deg = pm^2$, $\delta = 2pm^2 - 2$ |
| **Decoy 2:** $W_\varepsilon T_2^\vee$ on `37a1` $\times$ `37b1` ($W_\varepsilon = \operatorname{diag}(\varepsilon,\varepsilon^{-1})$, `BIG7 U5`) | PASS | **FAIL** | PASS | PASS | PASS | PASS | $(1,0) \in O^\vee \subset T_2^\vee \implies \lambda_1 = \varepsilon \to 0$ for $\varepsilon \le 3^{-1/4}$ |
| **Decoy 4 / 4':** `M=4096` real orbit $W_{1024}$ (`BIG2-T2 §7.2`); 3 `110` newforms on $g=2$ | PASS | PASS | **FAIL** | PASS* | PASS* | PASS* | $\dim\operatorname{Sym}^2 W_{1024} = 8191 > 6141$; at $N=110$, $6 > 3$ (*all 5 hold on `110`) |
| **Decoy 5b:** Nodal product $z_p(q)$, $p \in \{2, 3, 5\}$ (`ACTIVE_ERRATA` L35, L37) | PASS | PASS | PASS | **FAIL** | PASS | PASS | Euler factor $(1-X)(1+pX)$ has det $-pX^2 \ne +pX^2$; $L(s) = \zeta(s)/(1+p^{1-s})$ |
| **Decoy 5a:** Eisenstein pentagonal lift $z_{\mathrm{Eis}}(q)$, $a_n = \sigma_1(n)$ (`ACTIVE_ERRATA` L35) | PASS | PASS | PASS | PASS | **FAIL** | PASS | $(1-X)(1-pX)$ has $+pX^2$ and Estermann $(u,v)$ reciprocity, but $p+1 > 2\sqrt{p}$ |
| **Decoy 3:** Rademacher-twisted `2.A_5` doublet $L_\varepsilon(s)$ (`BIG7 E4`) | PASS | PASS | PASS | PASS | PASS | **FAIL** | $A(X) = o(X)$ a.s., det $+1$, $|\varepsilon_p a_p|\le 2$, but $\Re s = 1/2$ natural boundary & $A(\infty)=\infty$ |

*Proof.*
(1) Logarithmic differentiation of $1 - z_{\mathrm{Eis}}(q) = \prod_{d\ge 1}(1 - q^d)$ yields $\frac{z_{\mathrm{Eis}}'(q)}{1 - z_{\mathrm{Eis}}(q)} = \sum_{d\ge 1}\frac{d q^{d-1}}{1 - q^d} = \sum_{n\ge 1}\sigma_1(n)q^{n-1}$. Logarithmic differentiation of $1 - z_p(q) = \prod_{j\ge 0}(1 - q^{p^j})^{(-1)^j}$ (which stabilizes coefficientwise in $\mathbb Z[[q]]$ since $p^j \to \infty$) yields $\sum_{j\ge 0}(-1)^j p^j \frac{q^{p^j - 1}}{1 - q^{p^j}} = \sum_{n\ge 1}(\sum_{p^j \mid n}(-p)^j)q^{n-1}$. Since $\sum_{k\ge 0} a_{p^k}^{(p)} X^k = \sum_{k\ge 0}(\sum_{j=0}^k (-p)^j)X^k = \frac{1}{(1-X)(1+pX)}$, $a_p^{(p)} = 1 - p$ and $a_\ell^{(p)} = 1$ for $\ell \ne p$; $|1 - p| \le 2\sqrt{p} \iff p^2 - 6p + 1 \le 0 \iff p \in \{2,3,5\}$ for prime $p$. Writing $Z = z^{-1}$, $x = Z(Z-1)$ and $y = Z(Z-1)^2$ satisfy $y^2 + xy = Z^2(Z-1)^3((Z-1)+1) = Z^3(Z-1)^3 = x^3$. Every $H(x,y) \in \mathbb Z[x,y]$ becomes $\widetilde H(Z) \in \mathbb Z[Z]$ with $\widetilde H(0) = \widetilde H(1)$, and invariance of residues under $q \mapsto z(q) = q + O(q^2)$ gives $\operatorname{Res}_{q=0}(H(x,y)\frac{dz}{1-z}) = \operatorname{Res}_{z=0}(\widetilde H(z^{-1})\sum_{m\ge 0} z^m dz) = \widetilde H(1) - \widetilde H(0) = 0$.
(2) Each row of the separation table follows by combining (1), Theorem 1.1(3), `BIG2-T2 §7.2` (full quadratic rank $8191$ on the single real cyclotomic orbit over $\mathbb Q(\zeta_{4096})^+$, plus three genuine rational weight-2 newforms at level $110$ whose symmetric square has rank $6 > 3 = 3(2)-3$), Estermann's functional equation for additive twists of $\zeta(s)\zeta(s-1)$ (and Dirichlet twists of $\zeta(s)/(1+p^{1-s})$ of conductor coprime to $p$), and `BIG7 §5.3` (almost-sure natural boundary on $\Re s = 1/2$ and $A(\infty) = \infty$ for independent Rademacher signs on the unitarized `2.A_5` doublet). $\square$

---

### 1.4 Exact Non-Commuting Limit Dichotomy: Absolute vs. Discriminant-Normalized Surplus

**Theorem 2.1 (`PROVED-FULL`) `[theorem | unchecked | universal]`.** *For every number field $K \ne \mathbb Q$ of degree $d = r_1 + 2r_2 \ge 2$ with normalized root-discriminant $D_K = \frac{\log|\operatorname{disc} K|}{d} > 0$, every $u \in K^\times$ with denominator ideal $\mathfrak b(u) = \prod_{\mathfrak p}\mathfrak p^{\max(0, -v_{\mathfrak p}(u))}$, and every integer $m \ge 1$, let $I_m(u) = (\mathfrak b(u)\mathfrak D_K^{-1})^m$, $\lambda_m(u) = \min_{0 \ne x \in I_m(u)} \max_{\sigma : K \hookrightarrow \mathbb C}(|\sigma(x)|\max(1,|\sigma(u)|)^m)$, and $E_m(u) = \log\lambda_m(u) - m(h(u) - D_K)$.*

1. **(Universal Minkowski Upper Jaw):**
   $$
   0 \ \le\ \frac{E_m(u)}{m} \ \le\ \frac{D_K}{2m} - \frac{r_2}{md}\log\frac{\pi}{2} \ \le\ \frac{D_K}{2m}, \qquad 0 \ \le\ \frac{E_m(u)}{m D_K} \ \le\ \frac{1}{2m}. \tag{2.1}
   $$
2. **(Commuting Discriminant-Normalized Limits vs. Non-Commuting Absolute Limits):** *Dividing by $D_K$ makes the limits $m \to \infty$ and $\sup_{(K, u)}$ **commute** universally:*
   $$
   \sup_{K \ne \mathbb Q,\, u \in K^\times} \lim_{m \to \infty} \frac{E_m(u)}{m D_K} \ =\ \lim_{m \to \infty} \sup_{K \ne \mathbb Q,\, u \in K^\times} \frac{E_m(u)}{m D_K} \ =\ 0, \tag{2.2}
   $$
   *with exact $\Theta(1/m)$ decay on `BIG7`'s depth-2 ($8 \mid m$) and depth-3 ($m \ge 1$) towers:*
   $$
   \frac{4}{15m + 4} \ \le\ \sup_{(F_2, u_2)} \frac{E_{m,2}^{\mathrm{line}}}{m D_{F_2}} \qquad \text{and} \qquad \frac{2}{464m + 5} \ \le\ \sup_{(F_3, u_3)} \frac{E_{m,3}^{\mathrm{full}}}{m D_{F_3}} \ \le\ \frac{1}{2m}. \tag{2.3}
   $$
   *By contrast, for the **unnormalized** fee $E_{m,3}/m$, the limits fail to commute:*
   $$
   \sup_{(F_3, u_3)} \lim_{m \to \infty} \frac{E_{m,3}^{\mathrm{full}}}{m} \ =\ 0 \ \ne\ +\infty \ =\ \lim_{m \to \infty} \sup_{(F_3, u_3)} \frac{E_{m,3}^{\mathrm{full}}}{m}. \tag{2.4}
   $$
3. **(Invariance of the Scalar Sign Gap):** *Fixing any slack $\varepsilon > 0$ first and choosing $m = \lceil 1/(2\varepsilon) \rceil$ achieves $E_m(u)/m \le \varepsilon D_K$ uniformly over all $(K, u)$, yet substitutes back into $\frac{1}{m}\log\lambda_m(u) = (h(u) - D_K) + \frac{E_m(u)}{m}$ solely as the tautological upper bound $\frac{1}{m}\log\lambda_m(u) \le h(u) - (1 - \varepsilon)D_K$, imposing zero upper bound on $h(u) - D_K$.*

*Proof.*
For any $0 \ne x \in I_m(u)$, $(x)\mathfrak b(u)^{-m}\mathfrak D_K^m \subseteq \mathcal O_K$ is integral of norm $\ge 1$, so $\prod_\sigma(|\sigma(x)|\max(1,|\sigma(u)|)^m) \ge (N\mathfrak b(u))^m |\operatorname{disc} K|^{-m} \prod_\sigma \max(1,|\sigma(u)|)^m = e^{md(h(u) - D_K)}$, giving $E_m(u) \ge 0$. Under $\Phi : K \to \mathbb R^{r_1} \times \mathbb C^{r_2} \cong \mathbb R^d$ (identifying each conjugate pair with $(\Re\tau, \Im\tau) \in \mathbb R^2$), $\operatorname{covol}_{\mathbb R^d}(\Phi(I_m(u))) = 2^{-r_2} |\operatorname{disc} K|^{1/2 - m} (N\mathfrak b(u))^m$. The compact symmetric convex body $B_m(R) = \{(y, z) \in \mathbb R^{r_1} \times \mathbb C^{r_2} : |y_i| \le R W_i^{-m},\ |z_j| \le R \widetilde W_j^{-m}\}$ has volume $2^{r_1}\pi^{r_2} R^d (\prod_\sigma \max(1,|\sigma(u)|))^{-m}$. Setting $\operatorname{vol}(B_m(R)) = 2^d \operatorname{covol}(\Phi(I_m(u)))$ gives $R^d = (2/\pi)^{r_2} e^{md(h(u)-D_K) + \frac{1}{2}d D_K}$; Minkowski's Convex Body Theorem yields $0 \ne x \in I_m(u) \cap B_m(R)$, proving (2.1), from which (2.2)–(2.4) and (3) follow immediately via `BIG7 §§2–3` (`D_{F_3}/(232m+3) - O_m(1) \to +\infty` at each fixed $m$ as $D_{F_3} \to \infty$). $\square$

---

### 1.5 Saturation-Cokernel Anatomy of `ROUND7`'s Paired Translation Determinant & the `66/90` Vanishing Law

**Theorem 2.2 (`PROVED-FULL`) `[theorem | unchecked | class]`.** *In `ROUND7 §1.4`'s notation, fix orientation $j \in \{0, 1\}$ and an odd prime $p \ge 3$, with $t = p^4$, $C = t - 1$, $F = (2t-1, t-2)_j$, $A = -F^4$, $B = (-16tC, 16t^2 C)_j$, $D = (1-4tC, t^2+4C)_j$, $G = |A+8B|$, $T_k = A + kB$ ($k \in \{2, -4\}$), $R(u) = |u|/\operatorname{rad}(|u|)$, $J_8 = R(CF)$, $J = R(CFGD)$, $r_k = R(T_k)$, $\xi_k = \frac{J r_k}{p} y_k$, $m_k = \lfloor \xi_k + 1/2 \rfloor$, and $\mathfrak h = r_2 m_{-4} - 2 r_{-4} m_2$.*

1. **(Exact Cubic Identities, Coprimality & Saturation Cokernel):** *Identically in $\mathbb Z[p]$, $A - B = -D^2$, $D^4(A+8B) + 27 A B^2 = T_2^3$, and $-D^2(A+8B)^2 - 27 A^2 B = T_{-4}^3$, with $T_2, T_{-4}$ odd and strictly coprime ($\gcd(T_2, T_{-4}) = 1$). Consequently $\gcd(r_2, 2 r_{-4}) = 1$, the raw repeat comparison $\tilde d : \mathbb Z \to \mathbb Z^2$, $1 \mapsto (J r_2, 2 J r_{-4})$, has **exact saturation cokernel** $Q_{\tilde d} = (\operatorname{im}\tilde d_{\mathbb Q} \cap \mathbb Z^2)/\operatorname{im}\tilde d \cong \mathbb Z / J\mathbb Z$ of order $|Q_{\tilde d}| = J = R(CFGD)$, and its saturation $d(1) = (r_2, 2 r_{-4})$ fits into the split short exact sequence*
   $$
   0 \longrightarrow \mathbb Z \xrightarrow{\ d\ } \mathbb Z^2 \xrightarrow{\ \mathcal L\ } \mathbb Z \longrightarrow 0, \qquad \mathcal L(m_2, m_{-4}) = r_2 m_{-4} - 2 r_{-4} m_2 = \mathfrak h. \tag{2.5}
   $$
   *In particular, $\mathfrak h = 0$ if and only if $(m_2, m_{-4}) = q \cdot (r_2, 2 r_{-4})$ for a unique integer $q \in \mathbb Z$.*
2. **(Exact Necessary & Sufficient Rounding-Tube Criterion):** *Set $\theta(p) := \frac{J y_2}{p}$, $\Delta(p) := y_{-4} - 2 y_2$, and $\eta(p) := \frac{J r_{-4} \Delta(p)}{p}$. Then $(\xi_2, \xi_{-4}) = \theta(p)(r_2, 2 r_{-4}) + (0, \eta(p))$, and $\mathfrak h = 0$ holds **if and only if***
   $$
   \exists q \in \mathbb Z : \quad \theta(p) - q \ \in\ \left[-\frac{1}{2 r_2},\ \frac{1}{2 r_2}\right) \ \cap\ \left[-\frac{1 + 2\eta(p)}{4 r_{-4}},\ \frac{1 - 2\eta(p)}{4 r_{-4}}\right). \tag{2.6}
   $$
   *In particular, $\mathfrak h = 0$ is **impossible** whenever $r_2 |\eta(p)| = \frac{J r_2 r_{-4}|\Delta(p)|}{p} > \frac{r_2 + 2 r_{-4}}{2}$ (hence unconditionally $\mathfrak h \ne 0$ whenever $Y |\Delta(p)| = \frac{J \min(r_2, r_{-4})|\Delta(p)|}{p} \ge \frac{3}{2}$).*
3. **`(2, 3)`-Cyclotomic Origin of the `66/90` Vanishing Law:** *Let $p \ge 5$ have $4 \mid (p - \varepsilon_2)$ and $3 \mid (p - \varepsilon_3)$ ($\varepsilon_2, \varepsilon_3 \in \{\pm 1\}$).*
   - **(Concordant Branch $p \equiv \pm 1 \pmod{12}$, i.e. $\varepsilon_2 = \varepsilon_3 =: \varepsilon$):** *Write $p - \varepsilon = 2^a 3^b M_1$ ($a \ge 2, b \ge 1, \gcd(M_1, 6) = 1$). On the squarefree-cofactor locus where $M_1, \frac{p+\varepsilon}{2}, \frac{p^2+1}{2}, F, G, D, T_2, T_{-4}$ are squarefree, $|Q_{\tilde d}| = J = 2^{a+1} 3^{b-1} = \frac{2(p-\varepsilon)}{3 M_1}$ cancels $-\frac{3}{2}$ in $y_2 = -\frac{3}{2} + \frac{c_0}{2e\log p + b_2} + O(p^{-4})$ to give*
     $$
     \theta(p) \ =\ -\frac{1}{M_1} + \frac{\varepsilon}{p M_1} + \frac{2(p - \varepsilon) c_0}{3 p M_1 (2e\log p + b_2)} + O(p^{-4}). \tag{2.7}
     $$
     *Because $\gcd(M_1, 6) = 1$ excludes $M_1 \in \{2, 3, 4\}$, every admissible $M_1$ satisfies $M_1 \in \{1\} \cup [5, \infty)$ and $\operatorname{dist}(-1/M_1, \mathbb Z) \le \frac{1}{5} < \frac{1}{4}$. Therefore **every** prime $p \ge 11$ on this concordant squarefree-cofactor locus satisfies $\mathfrak h = 0$ (with $q = -1$ when $M_1 = 1$ and $q = 0$ when $M_1 \ge 5$).*
   - **(Discordant Branch $p \equiv \pm 5 \pmod{12}$ with $3 \parallel (p + \varepsilon_2)$):** *Write $p - \varepsilon_2 = 2^a M_1$ ($a \ge 2, \gcd(M_1, 6) = 1$). On the corresponding $b = 1$ squarefree-cofactor locus, $J = 2^{a+1} = \frac{2(p-\varepsilon_2)}{M_1}$ gives $\theta(p) = -\frac{3}{M_1} + O(\frac{1}{M_1\log p})$, which has $\operatorname{dist}(-3/M_1, \mathbb Z) \in \{\frac{2}{5}, \frac{3}{7}, \frac{3}{11}\} > \frac{1}{4}$ for $M_1 \in \{5, 7, 11\}$ and forces $\mathfrak h \in \{\pm 1\} \ne 0$ for all sufficiently large such $p$.*
4. **(Immutable $\log(27/16)$ Constant & Exact Polynomial-Repeat Equivalence for `< 5/16`):** *Because the Jacobi nome constant $16 = 2^4$ ($2K'(1-\lambda) = \log(16/\lambda) + O(\lambda|\log\lambda|)$) and the Frey cubic resultant constant $27 = 3^3$ ($|V_k|/H_k \sim 27 \cdot 2^{(8 \text{ or } 4)j} p^{-(2e \text{ or } e)}$) satisfy $\gcd(16, 27) = 1$, $b_2 - 2b_{-4} = \log(27/16) > 0$ cannot vanish, forcing $(\log p)^2 \Delta(p) \to \frac{2^j\log(27/16)}{256} > 0$. Hence $\mathfrak h = 0$ occurs only when $Y \ll (\log p)^2$ (where $X^3 Y \ll (\log p)^8 = p^{o(1)}$), and `ROUND7` Eq. `(5)` ($\limsup_{p\to\infty}\log_p\max(1, X^3|\mathfrak h|/r_{\max}) < 5/16$) is unconditionally equivalent to*
   $$
   \limsup_{p \to \infty} \log_p \Big( R(C)^4 \, R(F)^4 \, R(G) \, R(D) \, \min\!\big(R(T_2), R(T_{-4})\big) \Big) \ <\ \frac{69}{16}. \tag{2.8}
   $$

*Proof.*
(1) Direct expansion verifies $A - B = -D^2$ and both cubic identities. Since $F$ is odd and $256 \mid B$, $T_2$ and $T_{-4}$ are odd. Any prime dividing $\gcd(T_2, T_{-4})$ divides $T_2 - T_{-4} = 6B$, hence divides $3, p,$ or an odd prime of $C$; since $\gcd(A, B) = 1$ ($F = 2t-1$ or $t-2$ is coprime to $3, t,$ and $t-1$), $\gcd(T_2, T_{-4}) = 1$, so $\gcd(r_2, 2r_{-4}) = 1$ and $\gcd(Jr_2, 2Jr_{-4}) = J$.
(2) By (1), $\mathfrak h = 0 \iff \exists q \in \mathbb Z$ with $m_2 = q r_2$ and $m_{-4} = 2q r_{-4}$, i.e., $-\frac{1}{2} \le r_2(\theta - q) < \frac{1}{2}$ and $-\frac{1}{2} \le 2r_{-4}(\theta - q) + \eta < \frac{1}{2}$, which rearranges directly to (2.6). Nonemptiness of the intersection requires $-\frac{1}{2r_2} < \frac{1 - 2\eta}{4r_{-4}}$ and $-\frac{1 + 2\eta}{4r_{-4}} < \frac{1}{2r_2}$, i.e. $r_2|\eta| \le \frac{r_2 + 2r_{-4}}{2}$ (strict on one end).
(3) In $C = (p-1)(p+1)(p^2+1)$, the three factors share only the prime $2$, with $2 \parallel (p + \varepsilon_2)$ and $2 \parallel (p^2+1)$, so $v_2(C) = a + 2$ and $v_2(R(C)) = a + 1$. On the squarefree-cofactor locus, $R(C) = 2^{a+1} 3^{b-1}$ gives $J = \frac{2(p-\varepsilon)}{3 M_1}$ when $\varepsilon_2 = \varepsilon_3 = \varepsilon$, yielding (2.7). For $p \ge 11$, $|\frac{\varepsilon}{p} + \frac{2(p-\varepsilon)c_0}{3p(2e\log p + b_2)} + O(p^{-3})| < \frac{1}{11} + \frac{1}{3(36)} < 0.10$, while $\operatorname{dist}(-1/M_1, \mathbb Z)$ is $0$ for $M_1 = 1$ and $\frac{1}{M_1} \le \frac{1}{5} = 0.20$ for $M_1 \ge 5$, keeping $|\theta(p) - q| < 0.20 + \frac{0.10}{5} = 0.22 < \frac{1}{4} - |\eta(p)|$ on $r_2 = r_{-4} = 1$. On the discordant $b = 1$ locus, $J = \frac{2(p-\varepsilon_2)}{M_1}$ multiplies $-\frac{3}{2}$ to $-\frac{3}{M_1}$, whose distance to $\mathbb Z$ for $M_1 \in \{5, 7, 11\}$ exceeds $\frac{1}{4}$ by at least $\frac{3}{11} - \frac{1}{4} = \frac{1}{44}$.
(4) From `ROUND7` Eq. `(6)–(7)`, $|\frac{\mathfrak h}{r_{\max}} - Y\Delta| \le \frac{3}{2}$ and $L^2 \Delta \to \frac{2^j\log(27/16)}{256} > 0$ imply that $\max(1, X^3|\mathfrak h|/r_{\max})$ and $\max(1, X^3 Y)$ differ by at most a factor $(\log p)^{O(1)} = p^{o(1)}$ in both regimes ($Y\Delta \le 3$ and $Y\Delta > 3$). Substituting $X^3 Y = R(CF)^3 \frac{R(CFGD)r_{\min}}{p^4} = p^{-4} R(C)^4 R(F)^4 R(G) R(D) r_{\min}$ yields $4 + \frac{5}{16} = \frac{69}{16}$. $\square$

**Finite Census Verification (`EXACT-COMPUTED`) `[theorem | unchecked | finite_test]`.** Across all $90$ paired starts ($45$ odd primes $3 \le p \le 199$, $j \in \{0, 1\}$), our standalone verifier reproduces `ROUND7 §1.4`'s exact tallies (`36/45` and `30/45` with $\mathfrak h = 0$, totaling `66/90`; `7/45` and `6/45` with both cubic sizes $< 1$; `45/45` and `44/45` with $\Delta > 0$; `Plus 17` giving `(-412, -824, 0)` and `Minus 23` giving `(r_2, r_{-4}, m_2, m_{-4}, \mathfrak h) = (361, 1, -2614, -14, 174)`), confirms `90/90` exact matches for the rounding-tube criterion `(2.6)`, and confirms `100%` vanishing on the $p \ge 11$ concordant squarefree-cofactor locus (`35/40 = 87.5%` overall on $p \equiv \pm 1 \pmod{12}$ vs. `30/48 = 62.5%` on $p \equiv \pm 5 \pmod{12}$ for $3 < p \le 199$).

---

### 1.6 Analytic Kolyvagin Distribution Identity, Universal Bounded-$\mathbb Z$-Count Rigidity & Exponential Galois Instability

**Theorem 3.1 (`PROVED-FULL`) `[theorem | unchecked | class]`.**

1. **(Exact 3-Term Hecke–Frobenius Kolyvagin Distribution Relation):** *Let $L(s) = \sum_{n=1}^\infty a_n n^{-s}$ satisfy the local degree-2 recurrence $\sum_{\nu=0}^\infty a_{\ell^\nu m_0} X^\nu = a_{m_0}(1 - a_\ell X + \Delta_\ell X^2)^{-1}$ for $\ell \nmid m_0$ at a prime $\ell \nmid qN$, and let $A_v(u) = [v^{2s-1} L_{u/v}(s)]_{\rho, -j}$ at a pole $\rho \in \mathbb C$ of order $j \ge 1$. For every $u_1 \in (\mathbb Z/q\mathbb Z)^\times$,*
   $$
   \sum_{\substack{u \in (\mathbb Z/\ell q\mathbb Z)^\times \\ u \equiv u_1 \pmod q}} A_{\ell q}(u) \ =\ a_\ell \ell^\rho \, A_q(u_1) \ -\ \Delta_\ell \, A_q(\ell u_1) \ -\ \ell^{2\rho - 1} \, A_q(\ell^{-1} u_1). \tag{3.1}
   $$
   *Consequently, for a generator $\sigma_\ell$ of $\operatorname{Gal}(\mathbb Q(\zeta_{\ell q})/\mathbb Q(\zeta_q)) \cong (\mathbb Z/\ell\mathbb Z)^\times$ acting on $(\mathbb Z/\ell q\mathbb Z)^\times$ mod $\ell$ (fixing $u \bmod q$) and Kolyvagin's operator $D_{\ell-1} = \sum_{k=1}^{\ell-2} k \sigma_\ell^k$,*
   $$
   \big((\sigma_\ell - 1) D_{\ell-1} A_{\ell q}\big)(u) \ =\ (\ell - 1) A_{\ell q}(u) \ -\ a_\ell \ell^\rho A_q(u_1) \ +\ \Delta_\ell A_q(\ell u_1) \ +\ \ell^{2\rho - 1} A_q(\ell^{-1} u_1). \tag{3.2}
   $$
2. **(Invertibility in $\mathbb Q[C_n]$, Zero Rank Gain & Multiplicity Inflation):** *For every cyclic group $C_n = \langle \sigma \rangle$ of order $n \ge 2$, $D_n = \sum_{k=1}^{n-1} k \sigma^k$ is invertible in $\mathbb Q[C_n]$ with explicit inverse*
   $$
   D_n^{-1} \ =\ \frac{1}{n}(\sigma - 1) \ +\ \frac{2}{n^2(n - 1)} N_\sigma, \qquad N_\sigma = \sum_{k=0}^{n-1} \sigma^k, \tag{3.3}
   $$
   *and nonvanishing Fourier spectrum $\widehat D_n(\mathbf{1}) = \frac{n(n-1)}{2}$, $\widehat D_n(\chi) = \frac{n}{\chi(\sigma) - 1} \ne 0$ ($\chi \ne \mathbf{1}$). Hence $D_n$ preserves the exact rank of every $U \times S$ Fourier evaluation matrix (yielding zero rank gain on missing-cell or composite-predecessor fibers), fails to annihilate nonprincipal twist components $L(\rho, \chi)$, inflates $\mathbb Z$-multiplicity sums from $n$ to $\frac{n(n-1)}{2}$, and under $(\sigma - 1)$ collapses on any descended alphabet $A_q(u) \in \mathcal C$ back to $n A_q(u) - N_\sigma A_q(u)$.*

*Proof.*
(1) Write $\frac{u}{\ell q} \equiv \frac{\bar\ell u_1}{q} + \frac{\bar q u_2}{\ell} \pmod 1$ with $\ell\bar\ell \equiv 1 \pmod q$, $q\bar q \equiv 1 \pmod\ell$, and $u_2 \in (\mathbb Z/\ell\mathbb Z)^\times$. Summing $e^{-2\pi i n \bar q u_2 / \ell}$ over $u_2 \in (\mathbb Z/\ell\mathbb Z)^\times$ gives $\ell \mathbf{1}_{\ell \mid n} - 1$. On $\ell \mid n$, write $n = \ell m$; then $n \bar\ell u_1 = m(\ell\bar\ell u_1) \equiv m u_1 \pmod q$, yielding $\ell^{1-s}\sum_{m\ge 1} a_{\ell m} e^{-2\pi i m u_1/q} m^{-s} - L_{\ell^{-1}u_1/q}(s)$. Writing $m = \ell^\nu m_0$ ($\ell \nmid m_0$) and substituting $a_{\ell^{\nu+1} m_0} = a_\ell a_{\ell^\nu m_0} - \Delta_\ell a_{\ell^{\nu-1} m_0}$ converts the first sum to $\ell^{1-s}(a_\ell L_{u_1/q}(s) - \Delta_\ell \ell^{-s} L_{\ell u_1/q}(s))$. Multiplying by $(\ell q)^{2s-1} = \ell^{2s-1} q^{2s-1}$ and taking the top-order Laurent bracket $[\,\cdot\,]_{\rho,-j}$ evaluates each holomorphic factor $\ell^s, 1, \ell^{2s-1}$ at $s = \rho$, proving (3.1); $(\sigma_\ell - 1)D_{\ell-1} = (\ell - 1) - N_{\sigma_\ell}$ gives (3.2).
(2) Multiply $(\frac{\sigma-1}{n} + \frac{2}{n^2(n-1)}N_\sigma)D_n = \frac{n - N_\sigma}{n} + \frac{2}{n^2(n-1)}\cdot\frac{n(n-1)}{2}N_\sigma = 1$. In the character basis, $D_n$ acts on any support $S \subset \widehat C_n$ by the invertible diagonal matrix $\operatorname{diag}(\widehat D_n(\chi))_{\chi \in S}$, preserving $\operatorname{rank}(M_{U,S})$. $\square$

---

**Theorem 3.2 (`PROVED-FULL` — First Cross-Pillar `C -> B` Bounded-$\mathbb Z$-Multiplicity Rigidity Lemma) `[theorem | unchecked | universal]`.**

1. **(Universal Polynomial-$\mathbb Z$-Count Derivative-Jaw Sparsity):** *Fix $h \in \mathbb Z_{\ge 1}$, real $B \ge 0$, $\alpha \in \mathbb R$, $\gamma \ge 0$, $0 \le \kappa < 1$, and $c_0 \in (0, 1)$. Set $m := \lfloor(1 + \frac{B}{1-\kappa})h\rfloor + 3$ (so $m = 2h + 3$ when $B = 1, \kappa = 0$, sharpening `ROUND6 §1.1`'s $3h + 2$) and choose any $0 < \xi < \frac{1}{m}\big(1 - \kappa - \frac{h B}{m - h - 1}\big)$. For any $h$-element set $\mathcal C = \{z_1, \dots, z_h\} \subset \mathbb C$ and any $\Phi \in C^{m}([c_0 X, X]; \mathbb C)$ satisfying*
   $$
   c_1 X^{\alpha - k} (\log X)^{-\gamma} \ \le\ |\Phi^{(k)}(t)| \ \le\ C_2 X^{\alpha - k + \kappa} \qquad \forall\, 1 \le k \le m,\ \forall\, t \in [c_0 X, X], \tag{3.4}
   $$
   *the set $\mathcal S_X$ of integers $n \in [c_0 X, X]$ admitting $\Phi(n) = \sum_{r=1}^h m_{n,r} z_r$ with $m_{n,r} \in \mathbb Z$ and $|m_{n,r}| \le X^B$ satisfies $|\mathcal S_X| \ll_{h,B,\alpha,\gamma,\kappa,c_0,c_1,C_2,\xi} X^{1 - \xi}$.*
2. **(Pillar-2 Application to Continuous Brox Elliptic-Period Profiles):** *On `ROUND7 §1.4`'s degree-48 Frey pencils ($k \in \{2, -4\}$, $j \in \{0, 1\}$), define for real $x \ge x_0$ ($x_0$ sufficiently large) the radical-free smooth period profile $\Phi_k^{\mathrm{ell}}(x) := \frac{H_k(x) f(\lambda_k(x)) + a_k(x) - u_k(x)}{4 |C(x) F(x) G(x) D(x) T_k(x)|}$ (satisfying $\Phi_k^{\mathrm{ell}}(p) = y_k(p)$ at every odd prime $p \ge x_0$) and $\Delta^{\mathrm{ell}}(x) := \Phi_{-4}^{\mathrm{ell}}(x) - 2\Phi_2^{\mathrm{ell}}(x)$. Then for every integer $r \ge 1$ and $x \in [c_0 X, X]$,*
   $$
   \frac{d^r}{dx^r}\Phi_k^{\mathrm{ell}}(x) = \frac{(-1)^r(r-1)!\,c_0 \tilde e_k}{x^r(\tilde e_k\log x + b_k)^2}\Big(1 + O_r((\log x)^{-1})\Big), \quad
   \frac{d^r}{dx^r}\Delta^{\mathrm{ell}}(x) = \frac{(-1)^r(r-1)!\,c_0\log(27/16)}{e^2 x^r(\log x)^3}\Big(1 + O_r((\log x)^{-1})\Big), \tag{3.5}
   $$
   *where $\tilde e_2 = 2e$, $\tilde e_{-4} = e$. Both satisfy (3.4) with $\alpha = 0, \kappa = 0$ ($\gamma = 2$ and $\gamma = 3$), so neither $y_k(p)$ nor $\Delta(p)$ can lie in a finite alphabet $\mathcal C$ with polynomial $\mathbb Z$-counts $|m_{p,z}| \le p^B$ on more than $O(X^{1-\xi})$ primes $p \in [c_0 X, X]$.*

*Proof.*
(1) By choice of $m$ and $\xi$, $\frac{hB}{m-h-1} < 1 - \kappa - m\xi$; pick $\delta$ strictly between them. Suppose a subinterval $[P, P + X^\xi] \subset [c_0 X, X]$ ($P \in \mathbb Z$) contains $m$ distinct integers $P + t_1, \dots, P + t_m \in \mathcal S_X$ ($0 \le t_i \le X^\xi$). As $w$ runs over $([0, \lfloor X^\delta \rfloor] \cap \mathbb Z)^m$ ($> X^{m\delta}$ vectors), the map $w \mapsto (\sum_i w_i,\ \sum_i w_i m_{P+t_i, 1},\ \dots,\ \sum_i w_i m_{P+t_i, h}) \in \mathbb Z^{1+h}$ takes $O_m(X^{\delta + h(\delta + B)}) = O_m(X^{(h+1)\delta + hB})$ values. Since $m\delta > (h+1)\delta + hB$, for large $X$ two vectors collide; their difference $b \in \mathbb Z^m \setminus \{0\}$ has $|b_i| \le X^\delta$, $\sum_i b_i = 0$, and $\sum_i b_i \Phi(P+t_i) = 0$. By Vandermonde invertibility on distinct $t_1, \dots, t_m$ and $\sum_i b_i = 0$, the least $k \ge 1$ with $S_k := \sum_i b_i t_i^k \ne 0$ satisfies $1 \le k \le m - 1$ and $|S_k| \ge 1$ (since $S_k \in \mathbb Z$). Taylor expansion around $P$ to order $k + 1$ gives $0 = \frac{\Phi^{(k)}(P)}{k!} S_k + R_{k+1}$, where $\left|\frac{\Phi^{(k)}(P)}{k!} S_k\right| \ge \frac{c_1}{k!} X^{\alpha - k}(\log X)^{-\gamma}$ while $|R_{k+1}| \le \frac{C_2}{(k+1)!} X^{\alpha - k - 1 + \kappa} m X^\delta X^{(k+1)\xi} \ll_m X^{\alpha - k - (1 - \kappa - \delta - m\xi)}$, a contradiction for large $X$ since $1 - \kappa - \delta - m\xi > 0$. Partitioning $[c_0 X, X]$ into $O(X^{1-\xi})$ intervals of length $X^\xi$ gives $|\mathcal S_X| \ll X^{1-\xi}$.
(2) On the complex disk $|z - x| \le x/4$ ($x \ge x_0$), $C, F, G, D, T_k$ are zero-free and $\lambda_k(z) = V_k(z)/W_k(z)$ is holomorphic and nonvanishing with $|\lambda_k(z)| \asymp X^{-\tilde e_k} \le X^{-4}$, avoiding the branch cut $(-\infty, 0] \cup [1, \infty)$. By Legendre's expansion $K(1-\lambda) = \frac{1}{\pi}K(\lambda)\log(16/\lambda) - \sum_{n\ge 1} c_n \lambda^n$ on $|\lambda| < 1$, $\Phi_k^{\mathrm{ell}}(z) - \big(\text{const} + \frac{c_0}{\tilde e_k\log z + b_k}\big)$ is holomorphic on $|z - x| \le x/4$ and bounded by $O(X^{-4})$, so Cauchy's integral formula bounds its $r$-th derivative at $x$ by $O_r(X^{-4-r})$. Induction on $r$ gives $\frac{d^r}{dx^r}((\tilde e_k\log x + b_k)^{-1}) = (-1)^r(r-1)!\tilde e_k x^{-r}(\tilde e_k\log x + b_k)^{-2}(1 + O_r((\log x)^{-1}))$ and similarly for $\Delta^{\mathrm{ell}}(x)$, proving (3.5). $\square$

---

**Theorem 3.3 (`PROVED-FULL` — Exponential Galois-Instability & `C -> B` Bridge Obstruction Theorem) `[theorem | unchecked | universal]`.** *For every odd prime $r \ge 5$ and integer $1 \le M < r$, define the cyclotomic function $P_{r,M}(u) := \left(\frac{1 + \zeta_r^{u(r-1)/2}}{2}\right)^M \in \mathbb Q(\zeta_r)$ on $(\mathbb Z/r\mathbb Z)^\times$ ($\zeta_r = e^{2\pi i/r}$).*

1. **$P_{r,M}$ has Fourier support cardinality $M + 1$** *(so $M = \lfloor r^\theta \rfloor$ satisfies $|\operatorname{supp}(\widehat P_{r,M})| \le r^\theta + 1$ for any $0 < \theta < 1$), yet satisfies*
   $$
   |P_{r,M}(1)|_{\mathbb C} \ =\ \left(\sin\frac{\pi}{2r}\right)^M \ <\ \left(\frac{\pi}{2r}\right)^M \ =\ \exp\!\big(-M\log(2r/\pi)\big), \tag{3.6}
   $$
   *while its Galois conjugate under $\sigma_{-2} \in \operatorname{Gal}(\mathbb Q(\zeta_r)/\mathbb Q)$ ($\zeta_r \mapsto \zeta_r^{-2}$, corresponding to $u^* = r - 2 \in (\mathbb Z/r\mathbb Z)^\times$) satisfies*
   $$
   |\sigma_{-2}(P_{r,M}(1))|_{\mathbb C} \ =\ |P_{r,M}(r - 2)|_{\mathbb C} \ =\ \left(\cos\frac{\pi}{r}\right)^M \ \ge\ \left(1 - \frac{\pi^2}{2r^2}\right)^M \ \xrightarrow{r \to \infty}\ 1 \quad (M = o(r^2)). \tag{3.7}
   $$
2. **(Sharp Three-Gate Obstruction for `C -> B` Bridges):** *By (3.6)–(3.7), cyclotomic Galois-orbit frequency collapse fails if applied after any step introducing even a super-polynomially small archimedean error $\exp(-r^\theta\log(2r/\pi))$. Consequently, a valid cross-pillar `C -> B` bridge from Pillar 3 to Pillar 1/2 requires simultaneously:*
   - **(G1) Fixed-Conductor Global Carrier:** *A fixed base object of fixed conductor $N$ probed by varying external moduli $q$ (moving $N_k(p)$ destroys $(u,v) \leftrightarrow (-v/N, u)$ self-reflection into a single finite bottom alphabet $\mathcal C$);*
   - **(G2) Pre-Archimedean Exact Cyclotomic Reciprocity:** *Exact algebraic equality in $K(\zeta_q)$ prior to any real LP relaxation, series truncation, or approximate period splitting, preserving polynomial $\mathbb Z$-counts $|m_{q,z}| \le q^B$ (`Theorem 3.2`);*
   - **(G3) Denominator / Inverse-Jet Upper Jaw:** *An independent lower bound on the denominator jet ($|H'_{10}(\rho)|$ in `BIG7 §8`, or $e^{-2h_F(K_f)}$ / large-prime squarefree remainder in Pillar 2) matching the lower transport divergence.*

*Proof.*
Expanding $(1 + Z)^M = \sum_{j=0}^M \binom{M}{j} Z^j$ in $Z = \zeta_r^{u(r-1)/2}$ gives $M + 1$ distinct characters mod $r$ since $M < r$ and $\gcd((r-1)/2, r) = 1$. At $u = 1$, $\frac{1 + e^{\pi i(r-1)/r}}{2} = e^{\pi i(r-1)/(2r)} \cos(\frac{\pi(r-1)}{2r}) = e^{\pi i(r-1)/(2r)} \sin(\frac{\pi}{2r})$, giving (3.6). At $u^* = r - 2$, $(r - 2)\frac{r-1}{2} = \frac{r(r-3)}{2} + 1 \equiv 1 \pmod r$ (since $r$ is odd, $r - 3$ is even), so $\zeta_r^{u^*(r-1)/2} = \zeta_r$ and $\left|\frac{1 + e^{2\pi i/r}}{2}\right|^M = (\cos\frac{\pi}{r})^M$, giving (3.7). Adding $P_{r,M}(u)$ to an exact D-fiber-only row creates an approximate reciprocity perturbation bounded by $\exp(-r^\theta\log(2r/\pi))$ at $u = 1$ whose true Fourier support has size $M + 1 \le r^\theta + 1 \ll r - 1$ (no full Galois orbit!) while varying by $1 - o(1)$ across $(\mathbb Z/r\mathbb Z)^\times$. $\square$

---

## 2. CONDITIONAL / PARTIAL / NUMERIC

1. **`CONDITIONAL` · Provisional Depth-3 Tightening `D_{F_3}/(8m + 11)` (`1b32c16` context):**
   - *Status:* Provisional external tightening of `BIG7 §3`'s verified $\frac{D_{F_3}}{232m + 3} - O_m(1)$ to $\frac{D_{F_3}}{8m + 11} - O_m(1)$ (`1/139` at $m = 16$).
   - *Relation to Theorem 2.1:* Completely compatible with our universal Minkowski ceiling $\frac{E_{m,3}}{m D_{F_3}} \le \frac{1}{2m}$ (since $\frac{1}{8m+11} < \frac{1}{8m} = \frac{1}{4}\cdot\frac{1}{2m}$). Even if promoted, $\frac{E_{m,3}}{m D_{F_3}}$ still vanishes uniformly at rate $\le \frac{1}{2m}$ as $m \to \infty$.
   - *Smallest Promotion Gate:* Independent verification of the squarefree binary/quartic sieve density and dyadic/tame ideal-norm descent on the proposed `8m + 11` parameter box.
2. **`CONDITIONAL` · H-Type vs. B-Type `6d` Frequency-Split & Stacked `(IV)` Triangular Factoring (`7a5f9af` context):**
   - *Status:* Provisional Architect #2 results showing (a) $T_n(w V H) = T_n(E) T_n(w G)$ ($E = L(2_b)L(6_s)$) makes stacked `(IV)` blocks blind to compensating B-type pole/zero pairs on $L(2_a)L(2_b)$ (aligning with `ROUND7 §4`'s $(1-v)(1-v)^{-2}(1-v) = 1$ control), and (b) splitting H-type vs. B-type Fourier frequencies toward `6d` could push escape below `4/5` ($\beta > 0.7205$).
   - *Smallest Promotion Gate:* Prove a genuine nonprincipal Euler-product twist-sparsity bound $< X^{10d}$ separating H-type from B-type frequencies **exact algebraically** (satisfying `Theorem 3.3(G2)`) so `Lane 2 R9 §2`'s terminal-pair countermodel at $d = 1/5$ is bypassed, plus an asymmetric companion product whose order vector is non-orthogonal to $(1, -1)$ on $(2_a, 2_b)$.
3. **`PARTIAL` · Surgical Target for Wave-21's `2` `C -> B` Bridge Lanes (Fixed-Level Birch–Manin Symbols vs. Moving Frey Conductors):**
   - *Partial Construction:* On a **fixed** weight-2 newform $f \in S_2(\Gamma_0(N))$ of squarefree level $N$, the normalized additive-twist central values $\Lambda_f(u/q) := L(1, f, e^{-2\pi i n u/q}) / \Omega_f^+ + \dots \in K_f(\zeta_q)$ satisfy **exact algebraic Birch–Manin–Stevens reciprocity** relating $u/q$ to $-q/(Nu)$ via Atkin–Lehner $W_N$ with bounded integral denominators dividing $m_f$ — satisfying both `Theorem 3.3(G1)` and `(G2)` on Pillar 2!
   - *Missing Lemma / Promotion Gate:* Because $L(1, f, \cdot)$ is regular (not a pole of unknown real part $\beta$), its unit average over $(\mathbb Z/q\mathbb Z)^\times$ recovers $(a_q - \dots)L(1, f)/\Omega_f^+$ inside the **fixed** algebraic module $\frac{1}{m_f}\mathcal O_{K_f}$ (no growing transcendental $q^\rho$ contradiction!), whereas varying $f = f_{E_k(p)}$ across primes $p$ breaks `(G1)`. Promoting a `C -> B` bridge to move `ROUND7` Eq. `(5)` requires finding an **external** fixed-carrier analytic family whose descended unit average evaluates $\Phi_k^{\mathrm{ell}}(p)$ or $\Delta^{\mathrm{ell}}(p)$ (`Theorem 3.2(2)`).

---

## 3. HUNCHES & UNEXPLORED BRIDGES

- **`HUNCH` (Birch–Stevens Manin-Symbol Distribution + `Theorem 3.2` on Quasi-Periods / `E_2^*`):** In Brox's dictionary (`ExtA §3.4`), $\alpha_E = -\frac{b_2}{12} - G_2^*(\Lambda_E)$ comes from the second de Rham generator (quasi-period $\eta_1$ / mock Weierstrass zeta function), NOT the holomorphic period $\Omega_1$ alone. On a **fixed** modular curve $X_0(N)$, second-kind modular symbols (pairing $\{u/q\}$ against meromorphic differentials with zero residues, i.e. $H^1_{\mathrm{dR}}(X_0(N))$) transform under $(u, q) \leftrightarrow (-q, Nu)$ up to an explicit **logarithmic / Dedekind-sum period cocycle**! Testing whether Galois-orbit descent on twisted second-kind modular symbols traps that Dedekind-sum / quasi-period cocycle against `Theorem 3.2`'s $\alpha = 0$ logarithmic derivative jaw is the single sharpest unexplored `C -> B` bridge candidate for Wave 21.
- **`HALF-PROOF` (Discordant Mod-12 Prime Density Forcing $\mathfrak h = \pm 1$ Infinitely Often):** By `Theorem 2.2(3)`, whenever $p \equiv 5 \pmod{12}$ has $p - 1 = 4 q_1$ ($q_1 \in \{7\}$ or prime? Wait: for fixed $M_1 = 7$, $p = 2^a \cdot 7 + 1$ has $p = 29, 113, \dots$; more generally for any prime $M_1 \equiv 5, 7, 11 \pmod{12}$ with $M_1$ fixed? No: for **any** $M_1 \in \{5, 7, 11\}$ and growing $2^a$, infinitude of $2^a M_1 \pm 1$ primes is open, **HOWEVER** for $M_1 = q_1$ varying? No — when $M_1 \ge 13$, $3/M_1 < 1/4$ falls back into $q = 0$! Instead, taking $p - \varepsilon_2 = 2^a \cdot 5^2 \cdot M_1'$ where $5$ squares into $p - 1$, as at $p = 101$, gives $J = 40 \implies -\frac{60}{p}$, while taking $M_1 \asymp 12 k + 5$ with $5^2$ or $7^2$ in $p^2 + 1$ shifts $\theta(p)$ into $(-3/4, -1/4)$!). Proving unconditionally via `ROUND6 §1.7` + linear sieve that $\mathfrak h \ne 0$ AND $\mathfrak h = 0$ **both** occur for infinitely many primes $p$ reduces to showing a positive proportion of primes $p \equiv 1 \pmod{12}$ avoid all large squares $\ell^2 \mid CFGD T_2 T_{-4}$ (`\ell > p^{1-2a}`), which is blocked solely by the degree-16 squarefree sieve barrier on $G(p), T_k(p)$.

---

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **`REFUTED` · Unqualified Hecke-Coset Gluing (`05dcca4` Axiom 3 as stated without irreducibility or per-axis ceiling):**
   - *Failed Claim:* Dual-coset linking $(T^\vee/O^\vee) \times (O/T) \to \mathbb Q/\mathbb Z$ across a finite saturation cokernel $Q_d = O/T$ together with $\prod_v |\cdot|_v \ge 1$ suffices to reject `U5`-type anisotropic collapse $\operatorname{diag}(\varepsilon, \varepsilon^{-1})$.
   - *Minimal Counterexample:* $T_m = \{(x,y) \in \mathbb Z^2 : x \equiv y \pmod m\} \subset O = \mathbb Z \times \mathbb Z$ ($m \ge 2$, $|Q_d| = m$) has faithful dual-coset linking on $\frac{1}{m}(1,-1) + \mathbb Z^2$, yet $(1,0) \in O^\vee \subset T_m^\vee$ gives $\lambda_1(\operatorname{diag}(\varepsilon,\varepsilon^{-1})T_m^\vee) = \varepsilon \to 0$ for all $0 < \varepsilon \le (m^2-1)^{-1/4}$ (`Theorem 1.1(3)`).
   - *Exact Scope & Verified Replacement:* Applies to all reducible $\mathbb Q$-algebras $\prod_{i=1}^r K_i$ ($r \ge 2$). Replace Axiom 3 by `(C2)`: **complete-conjugate single-field embedding** ($\mathcal N_{\min} > 0$, `Theorem 1.1(2)`) OR **determinant + per-axis Parseval/Deligne ceiling** ($\det W / W_{\max}^{g-1}$, `Theorem 1.1(5)`) OR **Samuelson trace-anisotropy bound $\eta(Q) < \frac{1}{D'-1}$** (`Proposition 1.3(2)`). *(Triggers 1-row update to `attacks/wave-20/ACTIVE_ERRATA.md`; proposed row below.)*
2. **`REFUTED` · Coordinate-Hyperplane Avoidance Alone Implying Anisotropic Repulsion on Algebraic Modules:**
   - *Failed Mechanism:* Assuming $v_1 \cdots v_g \ne 0$ for all $v \in L \setminus \{0\}$ on a $\mathbb Z$-submodule of $\mathcal O_K$ implies $\inf_{\det W = 1} \lambda_1(W\cdot L) > 0$.
   - *Minimal Counterexample:* $L_{\mathrm{biquad}} \subset \mathbb R^3$ (`Theorem 1.1(4)`) avoids all coordinate hyperplanes, has covolume $4\sqrt{6}$, yet $|v_1 v_2 v_3| = (\sqrt{3}-\sqrt{2})^{2r+1} \to 0$ because one Galois conjugate of $\mathbb Q(\sqrt{2},\sqrt{3})$ is omitted.
   - *Exact Scope:* All proper-rank projections $g < [K:\mathbb Q]$ where $\mathcal O_K^\times$ grows at an omitted place.
3. **`REFUTED` · Gorenstein Krichever-Laurent Closure + All-Twist Reciprocity Rejecting Eisenstein $\sigma_1(n)$ without Weil Root Bounds:**
   - *Failed Mechanism:* Assuming integral Gorenstein Krichever-Laurent ring realization in $\mathbb Z((q))$, $+pX^2$ Euler determinant, and global $(u,v)$ additive-twist reciprocity suffice without $|a_p| \le 2\sqrt{p}$.
   - *Minimal Counterexample:* $z_{\mathrm{Eis}}(q) = 1 - \prod_{d\ge 1}(1-q^d)$ lifts $\sum_{n\ge 1}\sigma_1(n)q^{n-1}dq = \frac{dz_{\mathrm{Eis}}}{1-z_{\mathrm{Eis}}}$ integrally onto $y^2 + xy = x^3$ (`Theorem 1.2(1)`), while $\zeta(s)\zeta(s-1)$ has $+pX^2$ and exact Estermann $(u,v)$ reciprocity (`Theorem 1.2(2)`).
4. **`BARRIER` · Kolyvagin Derivative $D_n = \sum_{k=1}^{n-1} k\sigma^k$ Improving Missing-Cell Sampling Rank or Bypassing Torsion-Free Multiplicity Bounds:**
   - *Sharp Obstruction:* $D_n$ is invertible in $\mathbb Q[C_n]$ (`Theorem 3.1(2)`), so right-multiplication preserves $\operatorname{rank}(M_{U,S})$ identically on every incomplete fiber while inflating $\mathbb Z$-counts from $n$ to $\frac{n(n-1)}{2}$ and retaining all nonprincipal twists $\widehat D_n(\chi) = \frac{n}{\chi(\sigma)-1} \ne 0$.
5. **`BARRIER` · Approximate / Post-Relaxation Cyclotomic Galois Collapse (`ROUND6 §3` Half-Proof Closed Negatively):**
   - *Sharp Obstruction:* $P_{r,M}(u) = \big(\frac{1 + \zeta_r^{u(r-1)/2}}{2}\big)^M$ ($M = \lfloor r^\theta \rfloor$) has support $M + 1 \le r^\theta + 1$ and $|P_{r,M}(1)| < (\frac{\pi}{2r})^{r^\theta}$, yet $|P_{r,M}(r-2)| = (\cos\frac{\pi}{r})^{r^\theta} \to 1$ (`Theorem 3.3(1)`).

**Proposed 1-Row Update for [`attacks/wave-20/ACTIVE_ERRATA.md`](ACTIVE_ERRATA.md) (Unedited in Read-Only Corpus):**

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `05dcca4` | Consensus `§1.B` Axiom 3 unqualified dual-coset linking across $Q_d = O/T$ refuting `U5` on reducible orders | **ERRATUM / GUARD** | On reducible $O = \prod_{i=1}^r \mathcal O_{K_i}$ ($r \ge 2$), $O^\vee \subset T^\vee$ stays unglued ($\lambda_1(\operatorname{diag}(\varepsilon,\varepsilon^{-1})T_m^\vee) = \varepsilon$ for $\varepsilon \le (m^2-1)^{-1/4}$). Require **complete-conjugate single-field embedding** ($\mathcal N_{\min} > 0$) OR **per-axis Parseval/Deligne ceiling** ($\det W / W_{\max}^{g-1}$) OR **Samuelson trace-anisotropy $\eta(Q) < \frac{1}{D'-1}$**. | `carbon_w20_seat2` (`Thm 1.1`, `Prop 1.3`) |

---

## 5. DO-NOT-REDO & KILL CRITERIA

- **Settled Dead Ends (Do Not Redo):**
  1. *Hecke-coset gluing $Q_d = O/T$ alone against `U5`:* $O^\vee \subset T^\vee$ always contains axis zero-divisors when $r \ge 2$.
  2. *Fixed-constant trace-anisotropy bounds $\eta(Q) \le \eta_0$ as dimension $D' \to \infty$:* fails high-dimensional `U5` ($\operatorname{diag}(\varepsilon^{D'-1}, \varepsilon^{-1}, \dots, \varepsilon^{-1})$) as soon as $D' \ge 1 + \eta_0^{-1}$.
  3. *Treating `BIG7` fixed-$m$ lower slopes as obstructions to uniform normalized vanishing $E_{m,n}/(m D_{F_n}) \to 0$:* Minkowski gives $0 \le E_{m,n}/(m D_{F_n}) \le \frac{1}{2m}$ universally.
  4. *Extrapolating `ROUND7`'s `66/90` $\mathfrak h = 0$ count to large radical repeats:* $\mathfrak h = 0$ comes from `(2,3)`-cancellation on small repeats and is mathematically impossible whenever $Y|\Delta| \ge 3/2$.
  5. *Applying Kolyvagin's $D_n$ to fix missing-cell Fourier rank on complex Laurent brackets:* $D_n \in \mathbb Q[C_n]^\times$ leaves $\operatorname{rank}(M_{U,S})$ unchanged.
  6. *Applying Galois-orbit frequency collapse after real LP relaxation or truncated analytic approximations:* killed by $P_{r,M}(u)$ (`Theorem 3.3`).

- **Atomic Wave-21 `IF -> THEN` Kill Criteria:**
  - **KC-1 (5-Decoy & 6-Clause Independence Gate):** `IF` a proposed Wave-21 Programm B / Counter-Architecture mechanism omits any one of `(C1)–(C6)` `THEN` test it immediately against the corresponding row of `Theorem 1.2` and terminate if that decoy passes.
  - **KC-2 (Samuelson Period-Frame Gate):** `IF` a period-map Gram frame lane bounds $\eta(Q) \le \eta_0$ in dimension $D'$ with $\eta_0 \ge \frac{1}{D' - 1}$ and no per-axis ceiling or single-field norm `THEN` reject uniform minimum control via $Q_\varepsilon = \operatorname{diag}(\varepsilon^{D'-1}, \varepsilon^{-1}, \dots, \varepsilon^{-1})$.
  - **KC-3 (Minkowski Normalized-Slope Ceiling):** `IF` any depth-$n$ moving ideal-power construction claims $\limsup \frac{E_{m,n}}{m D_{F_n}} > \frac{1}{2m}$ `THEN` reject immediately against `Theorem 2.1(1)`.
  - **KC-4 (Moving-$p$ `< 5/16` Translation Gate):** `IF` a selector-bound attempt seeks `< 5/16` by cancellation in $\mathfrak h = r_2 m_{-4} - 2 r_{-4} m_2$ without bounding $\log_p(R(CF)^4 R(GD) r_{\min}) < \frac{69}{16}$ `THEN` terminate immediately (`Theorem 2.2(4)`).
  - **KC-5 (`C -> B` Pre-Archimedean Exactness & Upper-Jaw Gate):** `IF` a `C -> B` bridge lane applies cyclotomic Galois collapse to a moving-conductor family (`violating G1`), after an archimedean approximation (`violating G2`), or without an explicit denominator/inverse-jet lower bound (`violating G3`) `THEN` halt before spending `6 Pro` compute.

---

**Seal Convention:** For the `report` and `inbox` SHA-256 digests in `deliverables_sha256`, replace the 64 hexadecimal characters on both the `report:` and `inbox:` lines by 64 zeros (`0000...0000`) before hashing the UTF-8 LF file bytes. The `verifier` digest is the literal UTF-8 LF SHA-256 of the script.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] Exact anisotropic torus identity inf_{det W=1} lambda_1(W L)^2 / g = N_min(L)^(2/g), complete-conjugate field-norm floor, T_m^vee crossover at eps = (m^2-1)^(-1/4), hyperplane-avoiding omitted-conjugate collapse on L_biquad, and sharp Samuelson period-frame threshold eta(Q) < 1/(D'-1). [theorem | unchecked | class] Explicit pentagonal-Eisenstein and alternating prime-power nodal Krichever-Laurent lifts onto y^2+xy=x^3 and complete 6x6 logical independence across all 5 standing decoys. [theorem | unchecked | universal] Universal Minkowski ceiling 0 <= E_m(u)/(m D_K) <= 1/(2m) proving uniform commuting normalized vanishing vs non-commuting unnormalized limits. [theorem | unchecked | class] Exact saturation cokernel |Q_d| = J = R(CFGD), rounding-tube IFF, mod-12 (2,3)-cancellation law explaining 66/90 zero translation determinants, and equivalence of < 5/16 to log_p(R(CF)^4 R(GD) r_min) < 69/16. [theorem | unchecked | class] Exact 3-term Hecke-Frobenius Kolyvagin distribution relation and Q[C_n]-invertibility of D_n (zero missing-cell rank gain). [theorem | unchecked | universal] Universal polynomial-Z-count derivative-jaw rigidity lemma (m = 2h+3 at B=1, covering alpha=0 Brox period profiles) and exponential Galois-instability obstruction P_{r,M}."
  open_assumptions: "Provisional 1b32c16 depth-3 slope D/(8m+11) (compatible with <= 1/(2m)) and provisional 7a5f9af H-vs-B 6d frequency split await independent audit. Moving-p < 5/16 remains gated by large prime squares l^2 | F(p)GD(p)T_k(p) above Z = p^(1-2a), and Wave-21's 2 C->B bridge lanes require a fixed-carrier exact cyclotomic reciprocity whose unit average evaluates a non-polynomial period/quasi-period profile alongside a denominator upper jaw."
  hunches: "Test twisted second-kind modular symbols (H^1_dR quasi-period / Dedekind-sum cocycle on a fixed X_0(N)) against Theorem 3.2's alpha=0 logarithmic derivative jaw as a fixed-carrier C->B bridge."
  refuted: "Unqualified Hecke-coset gluing across Q_d = O/T on reducible orders (fails U5 on T_m^vee for eps <= (m^2-1)^(-1/4)); coordinate-hyperplane avoidance without full Galois conjugates (fails on L_biquad); Gorenstein Krichever-Laurent closure + Estermann reciprocity rejecting Eisenstein sigma_1(n) without |a_p| <= 2 sqrt(p); Kolyvagin D_n raising missing-cell Fourier rank; and post-approximation cyclotomic Galois collapse (refuted by P_{r,M})."
  do_not_redo: "IF a period-frame lane bounds eta(Q) <= eta_0 with eta_0 >= 1/(D'-1) without field norming or a per-axis ceiling THEN reject via high-dim U5. IF a depth-n family claims limsup E_{m,n}/(m D_{F_n}) > 1/(2m) THEN reject via Minkowski. IF a < 5/16 attempt relies on h = 0 cancellation without bounding R(CF)^4 R(GD) r_min < p^(69/16) THEN stop. IF a C->B bridge applies Galois collapse after archimedean approximation or across moving conductors THEN halt."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — resolves both Wave-21 consensus counter-checks with exact theorems, proves complete 6x6 decoy independence, explains ROUND7's 66/90 zero determinants, and establishes both a cross-pillar derivative-jaw rigidity lemma and sharp C->B surgical gates."
  audit_needed: "Independent cross-family review of Theorems 1.1-1.2, Proposition 1.3, Theorems 2.1-2.2 (mod-12 concordant tube proof), and Theorems 3.1-3.3 (Cauchy log-derivative jaw on Brox period profiles and P_{r,M} instability)."
  next_attack: "Aim Wave-21's 2 explicit C->B bridge lanes at fixed-level second-kind / Birch-Stevens modular-symbol reciprocity coupled to Theorem 3.2's alpha=0 derivative jaw, while enforcing KC-1 through KC-5 across all 24 Wave-21 lanes."
  deliverables_sha256:
    report: "attacks/wave-20/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md f43534c79b3216d8284894bf911d17853a37f565d37d8190b60e67fb72435888"
    verifier: "attacks/checks/carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity_check.py cb910a3bfef41a9d2bb760c6b09872de5cf78cc7b01dfc2743758925f1af82de"
    inbox: "wiki/inbox/20261213-004500_carbon-w20_seat2-origin-of-sign-rigidity_c2a2.md 3ac700f2920866783a80e630c86fbb8ed72594f89560f9a84720f6407f71af41"
```
