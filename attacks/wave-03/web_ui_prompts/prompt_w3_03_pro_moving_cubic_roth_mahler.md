# Stage-B Wave 3 · New Pro Campaign `W3-03` (+ `statements_only.tar`): Moving Cubic Evaluations Breaking `2.948` / `2.4325`, General Non-Pure Cubics & Characteristic-Zero Separation from Mahler's $\mathbb{F}_3[t]$ Control

**Attached Archive:** `statements_only.tar` (41 Lean 4 statement files, 7,424 lines; inspect `EffectiveRoth.lean`, `EffectiveSubspace.lean`, `EffectiveRidout.lean`, `AbcInequalityRationals.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: never reject a mathematical architecture for Mathlib/formalization reasons; ONLY mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Baseline & Closed Fixed-Lattice Walls (Waves 1–2B)

Two full waves of exact SymPy/Lean verification have **completely closed** the *fixed* rational lattice/polynomial branch for $\theta = \sqrt[3]{2}$ and sharply calibrated the vertical vs. horizontal barrier:

1. **Vertical vs. Horizontal Calibration (`W2-02` certified):**
   - For the 2-prime ghost-cluster extremal problem at $\beta = 9 + 4\sqrt{5}$, the limiting vertical rate $\rho^*$ is rigorously pinned to **$0.38638 \le \rho^* < 0.396712386$** (deg-2560 witness + 16,000-cell rational potential lower bound, well below $\frac12 \log 3 \approx 0.5493$).
   - Horizontal-only drops $\|q\|_1$ to $O(k)$ (e.g., deg-160 primitive $q$ with $\|q\|_1 = 708$, $q(\beta) = 6^{120}\beta^{79}$), **but fails completely in a $3$-adic neighborhood**: exact Horner evaluation gives **$v_3(q(\beta + 3^s)) = \min(s, 120)$ for all $s \ge 1$** (losing $120 - s$ orders of contact at scale $3^s$).

2. **Closure of ALL Fixed Bounded-Class Rational Lattice Maps (`W2B-07` + Carbon Audit):**
   - On the integral four-ghost lattice $E_{\{1,2,3,6\}}(\mathbb{Z}[\theta])$ ($\det B = 36^3$, $\operatorname{SNF}(B) = (1^6, 6^6)$), fixed primitive inter-lattice maps $Q T(X,Y) P$ CAN eliminate bad primes like $p=109$ at $(92,73)$ (e.g., $\det T_4 = 2Y^6$), **but ONLY by dropping horizontal vanishing order to $h=0$**: all 12 closed-form symbolic determinants satisfy $|\det(Q_r T P_r)| \in \{Y, Y^2, Y^4, 2Y^6, 2Y^6|N|^{r-4}, 2Y^6|N|^{r-4}|S|^{r-7}, 2Y^4|N|^7|S|^3, |N|^8|S|^4\}$.
   - **Universal Fixed-Class Obstruction:** For ANY nonzero determinant $F(X,Y)\in\mathbb{Q}[X,Y]$ (or norm $\operatorname{Norm}_{K/\mathbb{Q}} D(X,Y)$ of $D \in K[X,Y]$) extracted from fixed finite-rank integral lattices, primitive maps, compositions, tensor/exterior powers, and bounded-denominator basis changes with Galois-orbit horizontal orders $(h_1, h_2, h_3)$ along $X = \omega^k \theta Y$:
     $$(X^3 - 2Y^3)^{h_1+h_2+h_3} \mid \operatorname{Norm}_{K/\mathbb{Q}} D(X,Y) \quad \Longrightarrow \quad \frac{\deg F}{h_{\mathrm{tot}}} \ge 3 \quad (\text{exact Liouville-3 barrier!}).$$
   - **Unlocalized Characteristic-$3$ Mahler Control (`T03`):** For Mahler's separable Artin–Schreier series $\alpha = \sum_{k\ge 0} t^{-3^k} \in \mathbb{F}_3((t^{-1}))$ satisfying the primitive homogeneous cubic $Y^3 - t X Y^2 + t X^3 = 0$ over $\mathbb{F}_3[t]$ (with rational approximants $y_k = t^{3^k}$, $x_k = \sum_{j=0}^k t^{3^k - 3^j}$ achieving $|\alpha - x_k/y_k|_\infty = |y_k|_\infty^{-3}$), the saturated $\mathbb{F}_3[t]$-interpolation matrix $\widetilde{M}_{\mathrm{Mahler}} = \left(\begin{smallmatrix}t&1&0&0\\0&0&1&0\\0&1&0&1\end{smallmatrix}\right)$ ($\operatorname{SNF}_{\mathbb{F}_3[t]} = (1,1,1)$) bordered by the global evaluation row $J(x_k,y_k) = (y_k^3, x_k y_k^2, x_k^2 y_k, x_k^3)$ has **$\det = \pm t \in \mathbb{F}_3[t]$ and constant saturation index $3$ for ALL $k \ge 0$**! Any valid Roth mechanism MUST explicitly FAIL on this unlocalized $\mathbb{F}_3[t]$ equation!

3. **Existing One-Point Unconditional Benchmark vs. `EffectiveRoth.lean`:**
   - Hypergeometric Padé at $z = -3/125$ (`W2-04`) gives $|\sqrt[3]{2} - p/q| > 10^{-7} q^{-2.948}$ for all $q \ge 1$ (Voutier 2007 gives $1/(4|q|^{2.4325})$), **but relies specifically on the pure binomial relation $(1-z)^{1/3} = \frac{4}{5}\sqrt[3]{2}$** and gives only a fixed exponent $> 2.43$.
   - Meanwhile `statements_only/EffectiveRoth.lean` (lines 12–20) states an **effective all-$\varepsilon$ bound** $|\alpha - x/y| > y^{-2 - 1/(n+1)}$ for arbitrary degree-$e$ algebraic $\alpha$ once $\log y \ge 2^{2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5}(1 + \log\|f\|_1)$ — dramatically sharper (single-exponential in $n^6 \log^5(en)$!) than the tower-3 threshold obtained by substituting `AbcInequalityRationals.lean`!

---

## Wave 3 Mega-Frontier Task (Target >90 Minutes Deep Construction / Proof)

**Core Question:** *Can a genuinely **moving / scale-dependent** integral lattice/evaluation construction separate a single real cubic conjugate at every denominator scale $q$ — both for $\alpha = \sqrt[3]{2}$ AND for a **non-pure cubic** where binomial $(1-z)^{1/3}$ Padé does NOT apply — beating Voutier's `2.4325` toward `7/3` (or arbitrary $2 + 1/(n+1)$) while explicitly failing on Mahler's unlocalized $\mathbb{F}_3[t]$ cubic $Y^3 - t X Y^2 + t X^3 = 0$?*

Deliver four rigorously integrated parts:

### Part A — Moving / Scale-Dependent Evaluation on $\alpha = \sqrt[3]{2}$ AND Non-Pure Control Cubic $\beta^3 - \beta - 1 = 0$
1. Fix TWO cubic benchmarks:
   - Pure cubic $\alpha = \sqrt[3]{2}$ ($T^3 - 2 = 0$, disc $-108$, benchmarks $(2,1), (92,73), (635,504)$);
   - **Non-pure cubic** $\beta \approx 1.324717957244746$ (the real root of $T^3 - T - 1 = 0$, disc $-23$, where pure $(a/b)^{1/3}$ binomial Padé is unavailable!).
2. Construct a **scale-dependent / moving** integral linear-form or Hermite–Padé / auxiliary-lattice system that, given any reduced $(p, q)$ (or scale $Q \asymp q$), produces two independent integral rows $(A_1, B_1), (A_2, B_2) \in \mathbb{Z}^2$ (or higher-dimensional saturated lattice comparison) with:
   - Proved **independent nonvanishing** on $(p, q)$ ($A_1 B_2 - A_2 B_1 \neq 0$, or exact Wronskian / zero-lemma nonvanishing!);
   - Complete charging of **every** Galois conjugate ($\sigma_2, \sigma_3$), saturation index, carrying denominator, and archimedean norm, yielding
     $$0 < |B p - A q| \le C_\varepsilon q^{2+\varepsilon}|\alpha - p/q| + \frac{1}{2}$$
     (targeting an unconditional effective exponent **strictly $< 2.4325$**, e.g. $7/3$ or better on $\sqrt[3]{2}$, AND an unconditional effective Liouville-beating exponent $< 3$ on the non-pure cubic $\beta^3 - \beta - 1 = 0$!).
3. **Why does this work on $\mathbb{Q}$ and break on Mahler's $\mathbb{F}_3[t]$ cubic?** Run your EXACT moving construction on Mahler's primitive unlocalized equation $Y^3 - t X Y^2 + t X^3 = 0$ over $\mathbb{F}_3[t]$ along $(x_k, y_k)$ and **identify the exact characteristic-0 step** (e.g., nonzero divided-derivative Wronskian $j! \neq 0$, archimedean non-ultrametric triangle inequality, or $p$-adic/integral denominator growth) where Mahler breaks!

### Part B — Reverse-Engineering `EffectiveRoth.lean`'s Single-Exponential Threshold $2^{2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5}$
1. Inspect `statements_only/EffectiveRoth.lean` alongside `EffectiveSubspace.lean` and `AbcInequalityRationals.lean` in the attached TAR.
2. Perform a rigorous **asymptotic parameter-budget reverse-engineering** of the exponent $2^{64}(n+1)^6(\lfloor\log_2(e(n+1))\rfloor+2)^5$ on $\log y$:
   - Compare it against classical Baker's linear forms in logarithms, Bombieri–Vaaler / Bombieri–Mueller effective Thue–Siegel (Dyson's lemma + two-variable auxiliary polynomial + gap principle!), and Siegel-lemma / Grassmannian / determinant-method constructions;
   - Notice specifically WHY the dependence on $(n+1)$ is **polynomial degree $6$ times $\log^5(e(n+1))$** inside ONE exponential of $\log y$ (i.e. $y \ge \exp(\exp(\mathrm{poly}(n, \log e)))$ — NOT Dyson/Roth's doubly-exponential-in-$m$ gap-principle number of approximations, and NOT `EffectiveSubspace`'s tower-2!): what exact auxiliary-variable count $m$, derivative order, or determinant-dimension budget produces $(n+1)^6 \log^5(e(n+1))$?
3. Either construct a moving multi-scale / multi-variable prototype achieving arbitrary $2 + 1/(n+1)$ (or prove a **sharp moving-class obstruction** proving that ANY moving single-point/one-variable construction of bounded parametric height $H(p,q)$ — after charging all conjugates and denominators — hits a hard floor $\kappa_{\min} > 2$ on general non-pure cubics like $\beta^3 - \beta - 1 = 0$!).

### Part C — Exact Connection to Front 1's Two-Prime Ghost Lattice (`W2-02` Contact Loss)
Determine whether the contact-order loss $v_3(q(\beta+3^s)) = \min(s, 120)$ of fixed horizontal polynomials in `W2-02` can be overcome by **scale-adapted** horizontal polynomials $q_s(T)$ (whose coefficients/degrees depend on the scale $s$ or $q$) — explicitly charging the norm $\|q_s\|_1$ and degree $\deg q_s$ against the gained valuation — OR prove an exact impossibility theorem showing that even scale-adapted single-variable horizontal polynomials on fixed prime sets $S$ cannot beat Liouville's exponent $3$.

### Part D — Exact Verification Script & Lean 4.34.1 Blueprint
Produce and run **BOTH**:
1. A self-contained Python verifier `verify_w3_03_moving_cubic.py` (with `w3_03_exact_results.json`) executing all moving-row constructions on $\sqrt[3]{2}$ (at `(2,1)`, `(92,73)`, `(635,504)` and high-scale convergents), on $\beta^3 - \beta - 1 = 0$, and on Mahler's unlocalized $\mathbb{F}_3[t]$ control $Y^3 - tXY^2 + tX^3 = 0$, with strict `assert`s and outward exact rational/interval bounds (zero uncertified floats).
2. A compiling Lean 4.34.1 blueprint `MovingCubicEvaluation.lean` (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section` where needed, ZERO `sorry` in proved lemmas!) formalizing your effective moving-cubic inequality (or sharp moving-class obstruction) and its characteristic-zero hypothesis.
