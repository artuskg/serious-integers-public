# Stage-B Wave 2 — Pro Mega-Frontier 02: Horizontal-Only $\Lambda$-Thickening (`Proposition H`), Exact LP Rate $\rho^*$, and Breaking the $\log n$-per-Degree Wall

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies (no Mathlib/timeline dismissals; only mathematical proofs, counterexamples, and quantitative obstructions).

**Depth mandate (do NOT stop early):** Wave 1 already resolved the basic two-prime benchmark ($\frac{1}{2}\log 3$ beaten down to $0.4270$, floored at $0.3857$). Do NOT re-prove that! Push all the way to (1) an **exact rigorous proof** of the optimal potential-theoretic rate $\rho^*$, AND (2) a **deep constructive/impossibility attack on the newly exposed `Proposition H` horizontal-only regime** and the $\log n$-per-degree `Theorem W` wall!

---

## 1. Wave 1 Proven Launchpad (Already Verified — Start Here!)

Across Astra, Carbon, Fable, and Wave 1 Pro on Front 1 (golden ratio $\alpha = \frac{1+\sqrt{5}}{2}$, $\beta = \alpha^6 = 5+8\alpha$, $\beta+\beta^{-1} = 18$, $I_2 = (2, T^2+1)$, $I_3 = (3, T^2+1)$, $\deg G \le 8k$, $v_2(\Delta(G)), v_3(\Delta(G)) \ge 12k$):

1. **Optimal vertical rate pinned to $0.3857 \le \rho^* \le 0.4270$** (benchmark $\frac{1}{2}\log 3 \approx 0.549306$):
   - Upper bound: explicit certified degree-192 ($k=24$) primitive polynomial in $I_2^{72}\cap I_3^{72}$ giving rate $\le 0.426972$; certified levels $k=6\dots 24$ fit $0.3866 + 0.92/k$.
   - Lower bound: closed-form potential-theoretic floor $\rho^* \ge 0.2863$ (and at $\deg \le 3m$, $\|G\|_\infty \ge e^{0.2173 m}$); LP dual certificate gives $\rho^* \ge 0.38566$ (verified in double precision with $4\times 10^{-4}$ margin, conjectured exact value $\rho^* \approx 0.387$).
   - Degree budget law ($\deg G \le c\cdot k$): $\rho^*(c) > 0$ for all $c$, decaying like $O(1/c)$ ($\le \frac{12\log 6}{c-12}$ for $c\ge 24$), whereas the product formula alone forces $\rho^*(c) > 0$ only below $c^* = \frac{12\log 6}{\log \beta} \approx 7.4469$.
2. **`Theorem W` (Exact Characteristic-0 Valuation Equality):**
   - In any valued field of characteristic $0$,
     $$v(t^n - \mu^n) = \min_{d \mid n}\bigl(v(d) + (n/d)\, s^*\bigr),$$
     where $s^*$ is the distance to the nearest root $\zeta \mu$. Thus an $n$-th power gains at most $v(n)$ at a leg ($\log n$ per unit degree, ramified or not), unifying `T02`'s $s+1$ & $(2,1)$ exception and Mahler's characteristic-$p$ failure.
3. **`Proposition H` (MASSIVE Vertical vs. Horizontal Separation):**
   - Dropping the closed-point vertical ideal conditions $G \in I_p^{3k}$ and keeping ONLY the **horizontal valuation conditions** ($v_2(\Delta(q)), v_3(\Delta(q)) \ge 12k$, $\deg q \le 8k$, $\Delta(q)\neq 0$, primitive) collapses the archimedean norm from exponential ($\ge 1.12\times 10^{10}$ at $k=20$) all the way down to **linear $\|q\|_1 = O(k)$** (explicit $k=20$ witness has $\|q\|_1 = 556$!).
   - Moreover, naive Bost slope inequality with `multiplicity = log #torsion` **fails already at $s = H^2$**, forcing three architectural upgrades:
     - `U1`: multiplicity of a thickened leg = valuation of the restricted ideal (colength is a separate invariant);
     - `U2`: impose legs as horizontal valuations along the curve, NOT closed-point vertical ideal powers $I_p^{3k}$;
     - `U3`: carry $v(p)$ and use primes in parallel (cost $\sum p$ rather than $\prod p$).

---

## 2. Your 4-Part Deep Research Mission

### Part A — Exact Rigorous Determination of $\rho^*$ (Close the Gap $0.3857 \le \rho^* \le 0.4270$)
1. Formulate the exact **weighted Fekete / Robin / logarithmic potential variational problem** on $[-2, 2]$ (under $u = T + T^{-1}$, where $u(\beta) = 18$ and the ideal constraint $(6, T^2+1)^{3k}$ imposes exact $6$-adic weight constraints on the Taylor/Newton coefficients at $u = 0$ and the resultant imposes $v_6(g(18)) \ge 6k$).
2. **Prove rigorously (with exact rational / interval-arithmetic certificates, ZERO floating-point gaps!)** both:
   - a sharp lower bound $\rho^* \ge \rho_{\mathrm{low}}$ improving $0.38566$ (and determine whether the true potential-theoretic infimum is actually $\approx 0.387$ or strictly higher due to **integer transfinite diameter / integer Chebyshev constraints** on $[-2,2]$ — check whether integer quantization adds a strictly positive gap above the continuous LP value!), AND
   - an asymptotic **constructive upper bound** (via explicit integer Chebyshev / LLL / Fekete-weighted polynomials or an analytic family!) pushing the certified upper bound well below $0.4270$ (ideally below $0.40$ or proving the exact limit $\lim_{k\to\infty}$!).

### Part B — Deep Attack on `Proposition H` & Beating the `Theorem W` ($\log n$-per-Degree) Wall
This is the core foundational question for Alpöge's hidden "right definition":
1. **`Proposition H` removes the vertical exponential wall completely ($O(k)$ norm!), YET leaves one exact barrier:**
   - Why doesn't a horizontal-only auxiliary polynomial with $\|q\|_1 = O(k)$ immediately prove Effective Roth (`EffectiveRoth.lean`) or `abc` (`AbcInequality.lean`)?
   - Because to force a nonzero horizontal valuation at a point $x$ from a single arithmetic relation, a polynomial of degree $D$ built from pure $n$-th powers ($t^n - \mu^n$) only gains $v(n) \le \log n$ per degree (`Theorem W`), whereas Stepanov/Roth/abc needs **multiplicity $\gg p$ or $\gg \varepsilon D$** per degree!
2. **Systematically construct and test EVERY candidate mechanism for super-$\log n$ horizontal multiplicity** under `U1`–`U3` (with zero vertical ideal powers!):
   - **Candidate 1 (Multi-leg $q$-Habiro / Selected Cyclotomic Jets):** Recall Pro's Wave 0 explicit order-4 Laurent polynomial $F_{4,S}(q) = \prod_{p\in S} K_p P_p$ with denominator $D_{4,S} \le 24 R_S$ and $\|F_{4,S}\|_{\ell^1} \le C_\varepsilon R_S^\varepsilon$, whose ONLY remaining cost was Laurent width $\operatorname{width}(F) \ge \sum_{p\in S} (p-1)$ (paying $\sum p$ instead of $\sum \log p$). Can **horizontal-only specialization** (evaluating at a multiplicative subgroup / algebraic unit / Weil-restriction / prismatic/Witt lift instead of raw polynomial degree in $q$) compress $\sum p$ down to $O(\sum \log p)$ or $O(|S|\log R_S)$? Test this explicitly!
   - **Candidate 2 (Simultaneous Multi-Prime Frobenius Correspondences / $\Lambda$-Ring Thickening on $\mathbb{P}^1$ or $E$):** Consider a finite set of primes $S$ of growing size $|S| \to \infty$ acting **in parallel** (`U3`) on a horizontal curve / normed $\Lambda$-module. Compute the EXACT ratio of total horizontal valuation gain $\sum_{p \in S} v_p(\text{res}) \log p$ to archimedean + degree cost as $|S| \to \infty$!
   - **Candidate 3 (Higher-Rank Matrix / Determinant / Exterior-Power Horizontal Multiplicity):** Can a rank-$r$ matrix determinant (or `TwistedLattice` / Stepanov Wronskian with Frobenius shifts $F_{p_1}, \dots, F_{p_r}$ acting on columns) beat `Theorem W`'s scalar $\log n$-per-degree cap?
3. **Prove a sharp dichotomy:** Either exhibit an explicit horizontal-only construction whose valuation-to-(degree + log-norm) ratio strictly beats `Theorem W` as $|S|\to\infty$ (and passes `T01`–`T04` AND fails on Mahler's char-$p$ algebraic power series!), **OR** prove a rigorous **Horizontal Multiplicity Obstruction Theorem** characterizing the exact extra non-polynomial structure (e.g., $p$-adic analytic / prismatic / automorphic / global-height) required to exceed `Theorem W`!

### Part C — Exact Multi-Prime (`|S| -> infinity`) Model & `T01`–`T04` Benchmark
1. Build an explicit multi-prime generalization of `Proposition H` for $S = \{2, 3, 5, 7, 11, \dots, p_r\}$ on $\mathbb{Q}(\alpha)$ (and a cubic field $\mathbb{Q}(\sqrt[3]{2})$!).
2. Measure explicitly how the horizontal-only minimal norm $\|q_S\|_1$ and the archimedean payback ratio $\theta_S$ behave as $r = |S|$ grows! Does $\theta_S$ cross $1$ (the threshold for an actual Diophantine inequality!) for large $S$ under ANY fixed degree budget $c$, or does the degree-to-prime-sum wall block $\theta_S > 1$? Prove the exact asymptotic threshold!

### Part D — Exact Verification Script & Lean 4 Formalization
1. Deliver `verify_w2_02_horizontal_lambda.py` running exact rational/interval checks for Part A ($\rho^*$) and exact SymPy multi-prime checks for Parts B–C.
2. Deliver a clean Lean 4 blueprint (`HorizontalLambdaThickening.lean`) formalizing `Theorem W`, `Proposition H`, the `U1`–`U3` horizontal valuation interface, and your exact dichotomy theorem.
