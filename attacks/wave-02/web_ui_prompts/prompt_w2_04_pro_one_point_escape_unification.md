# Stage-B Wave 2 — Pro Mega-Frontier 04: Breaking the Liouville-$e$ Wall for One-Point Effective Roth/Subspace & Unifying Alpöge's Root Definition

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Pure-Mathematical Filter Rule applies (never reject any framework for Mathlib/timeline reasons; only mathematical contradictions and proved obstructions count).

**Depth mandate (do NOT stop early):** This is our grand synthesis & breakthrough frontier across `EffectiveRoth.lean`, `EffectiveRidout.lean`, `EffectiveSubspace.lean`, `EffectiveFaltingsCosets.lean`, `FueterPolyaConjecture.lean`, and `ConstantZero.lean`. Do NOT retreat to a toy model or re-prove classical Siegel-lemma / Roth-lemma facts. Attack the exact isolated one-point escape condition below and push all the way to a concrete construction, a proved sharp impossibility theorem, and a unified candidate "right definition" passing all 10 benchmark tests!

---

## 1. Wave 1 Proven Launchpad (Start Directly at the Isolated Frontier!)

1. **Exact One-Point Escape Condition from Campaign 06 (`EffectiveRoth.lean` / `EffectiveSubspace.lean`):**
   - Producing a canonical exceptional subspace of controlled height is already handled classically (Evertse–Ferretti). The entire breakthrough of `EffectiveRoth` / `EffectiveSubspace` lies in **effective one-point exclusion** (eliminating the Thue–Siegel–Roth–Schmidt gap principle, which normally requires $\ge 2$ huge rational approximations!).
   - Campaign 06 proved that **ALL THREE classical sources of transversality** — (i) formal differentiation / diagonal jet multiplicities, (ii) homogeneous weighted polynomial certificates, and (iii) fixed rational-curve companion pullbacks — hit the **EXACT same universal barrier: Liouville's exponent $e$**!
   - The exact missing object is a **non-rational-curve arithmetic evaluation functional $J$** satisfying:
     $$\boxed{\begin{aligned} &q^S J \text{ integral},\\ &J \text{ preserves the required multiplicity estimate},\\ &\operatorname{rank}(M \oplus J) = \operatorname{rank}(M) + 1 \end{aligned}}$$
     (i.e. $J$ is nonzero modulo the interpolation row space $M$, WITHOUT using a second rational approximation $p_2/q_2$, AND STILL fails in characteristic $p$ on Mahler's algebraic power series $\alpha = \sum_{k\ge 0} t^{-p^k} \in \mathbb{F}_p((t^{-1}))$ which has approximation exponent $p > 2$!).
2. **Convergent Clues from ALL Three Wave 1 Fronts:**
   - **Front 1 (`Proposition H` & `Theorem W`, Fable):** Dropping vertical ideals $I_p^{3k}$ and imposing legs ONLY as horizontal valuations collapses archimedean cost from exponential to $O(k)$, leaving ONLY the `Theorem W` cap ($v(t^n-\mu^n) \le \log n$ per degree).
   - **Front 2 (`Axiom D`, Fable):** For `abc` ($16 \mid abc$), zero-waste global comparison reduces equivalence to ONE integer bound $m_f \le C_\varepsilon N^{2+\varepsilon}$ (denominator of the Hecke idempotent $e_f$ = missing `DenominatorBound` of `B07`).
   - **Front 3 (Astra + Carbon):** For `ArtinHolomorphy`, `GT1` hits the divisor-exponent wall $j < p$ (forcing an external auxiliary bundle $\mathcal{A}_N$ with multiplicity $M_{\mathrm{aux}} \gg p$), $\mathbb{Q}$-rational blindness forces $\sigma_1$-asymmetry, and Pythagorean two-leg Weil positivity isolates cross-prime bulk saturation.
   - **Attack #6 (Campaign 07):** Integral parameter duplication $J_\theta(y) = (y, \theta y)$ solves the logarithmic Ackermann `+5` puzzle cleanly, leaving marked analytic degeneration on non-general-type witnesses.
   - **Constant Fingerprints in `statements_only.tar`:**
     - `EffectiveRoth.lean`: explicit Ackermann / tower dependence on degree $d$ and $\varepsilon$.
     - `EffectiveSubspace.lean`: subspace height & dimension constants; check exact exponents vs. `ConstantZero.lean` (6-fold tower in $1000k^8$, split $3+1+2$, diagonal `comparisonConstant` single-exp in $k^8\log k$).

---

## 2. Your 4-Part Deep Research Mission

### Part A — Concrete Attack on the One-Point Arithmetic Jet Row $J$ for $\alpha = \sqrt[3]{2}$ (Breaking Liouville Exponent $3$ Without a Second Rational!)
Work explicitly on the benchmark target $\alpha = \sqrt[3]{2}$ ($d = 3$, Liouville exponent $3$, Roth exponent $2+\varepsilon$) with a **single** hypothetical huge rational approximation $p/q \in \mathbb{Q}$ ($|\alpha - p/q| < q^{-2-\varepsilon}$, $q \gg 1$):
1. Construct and test concrete **non-rational-curve** arithmetic functionals $J$ aimed at breaking Liouville exponent $3$ from ONE approximation $p/q$:
   - **Route 1 (Arithmetic Frobenius / $p$-adic / Witt / Habiro Lift Evaluation):** Using primes $\ell \nmid 6q$ where $X^3 - 2$ splits/remains inert, form Frobenius-shifted evaluation functionals $\varphi_\ell(F)(p/q)$ or horizontal Witt/Habiro evaluations `U2`–`U3` across a parallel set $S$ of primes! Compute explicitly whether $\operatorname{rank}(M \oplus J) = \operatorname{rank}(M) + 1$, what denominator $q^S$ and archimedean norm $J$ pays, AND why Mahler's char-$p$ series $\alpha^p - \alpha = t^{-1}$ **breaks** this exact functional!
   - **Route 2 (Bost–Arakelov / Hard-Narasimhan Slope Filtration on One-Point Jet Bundles):** Test whether equipping the evaluation map $H^0(\mathbb{P}^1, \mathcal{O}(D)) \to \bigoplus_{j < m} \mathbb{Z}\cdot (\text{arithmetic } j\text{-jet at } p/q)$ with an arithmetic metric (encoding BOTH $p/q$ and $\alpha$ via the minimal polynomial $P_\alpha$) can force a canonical Harder–Narasimhan destabilizing subbundle that yields a strict exponent $< 3$ from a SINGLE $p/q$ — or prove the exact slope-conservation obstruction that locks it at $3$!
   - **Route 3 (Modular / Elliptic / Baker–Wüstholz / Hypergeometric–Padé Arithmetic Companion):** Recall that for $\sqrt[3]{2}$, Baker (1964) & Chudnovsky & Bennett *actually prove* effective irrationality exponents $< 3$ (e.g., $2.45$) using hypergeometric Padé approximants (which ARE non-zero determinants from a single algebraic number, NOT needing two rational approximations — though they only cover special numbers like $(a/b)^{1/n}$!). **Compare Baker–Chudnovsky's Padé / Gauss–Manin connection mechanism against `EffectiveRoth.lean`:** why does Padé beat Liouville $3$ for $\sqrt[3]{2}$ from ONE $p/q$ while general rational-curve pullbacks fail, and what exact obstruction blocks generalizing the Gauss–Manin / differential-equation mechanism to an arbitrary algebraic number $\alpha$ of degree $d$?

### Part B — Exact Comparison with `EffectiveRoth.lean`, `EffectiveSubspace.lean`, `EffectiveRidout.lean`, and `FueterPolyaConjecture.lean`
1. Inspect the exact Lean statements and constant formulas in all five files inside `statements_only.tar` (`EffectiveRoth.lean`, `EffectiveRidout.lean`, `EffectiveSubspace.lean`, `EffectiveFaltingsCosets.lean`, `FueterPolyaConjecture.lean`, `ConstantZero.lean`).
2. **Prove or refute the exact reduction graph among them:**
   - Does `EffectiveSubspace` directly imply `EffectiveRoth`, `EffectiveRidout`, `EffectiveFaltingsCosets`, and `FueterPolyaConjecture` with matching Ackermann rows, OR does `EffectiveRoth` come directly from `AbcInequalityRelative` / `VojtaConjecture` (via Elkies/Bombieri/Vojta's classical reduction `Vojta`/`abc` $\implies$ `Roth`, and check whether that reduction is **effective** and whether it explains the exact Ackermann row in `EffectiveRoth.lean`!)?
   - **CRITICAL CHECK:** Wait — Bombieri (1994) and Elkies (1991) proved that **effective `abc` over number fields ALREADY IMPLIES effective Roth** (using Belyi maps from $\mathbb{P}^1 \setminus \{0,1,\infty\}$ — NO gap principle, ONE point at a time!!)! **Verify this explicitly against the exact Ackermann rows and constants in `AbcInequality.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`, `EffectiveRoth.lean`, and `EffectiveSubspace.lean`!**
   - Does `Vojta` / `LogarithmicHeights` $\implies$ `EffectiveSubspace` (for arbitrary hyperplanes in $\mathbb{P}^n$!) work with **zero gap principle** directly as a special case of `LogarithmicHeights` / `VojtaConjecture` for $(\mathbb{P}^n, \sum H_i)$?! Check the exact constants line-by-line!

### Part C — Synthesizing the ONE Unified Candidate "Right Definition" Across All Four Fronts
If `VojtaConjecture` / `LogarithmicHeights` / `ConstantZero` sits above `Abc`, `EffectiveRoth`, `EffectiveSubspace`, `Hyperbolic`, and `ArtinHolomorphy` (or if one shared arithmetic-jet/denominator engine powers both `Vojta` and `ArtinHolomorphy`):
1. Write down the **single cleanest, mathematically complete candidate "right definition"** (with exact axioms, morphisms, norms, and core inequality) that simultaneously accommodates:
   - Front 1's `U1`–`U3` horizontal valuation law & `Proposition H` + Mahler char-$p$ failure;
   - Front 2's `Axiom D` / `DenominatorBound` ($m_f \le C_\varepsilon N^{2+\varepsilon}$ on Frey curves and its arbitrary-$K$ / higher-dimensional analogue);
   - Front 3's non-abelian $A_5$ integral stalks, inert-prime 2-cycle, $\sigma_1$-asymmetry, and external multiplicity;
   - Attack #4's one-point effective exclusion (eliminating the gap principle!).
2. Run a ruthless **10-point pass/fail scorecard** against every known obstruction from Wave 1 (explicitly stating which axioms of your candidate are *proved* and isolating the EXACT single unproved core inequality that remains!).

### Part D — Exact Verification Script & Lean 4 Specification
1. Deliver `verify_w2_04_one_point_unification.py` testing: (i) explicit one-point arithmetic functionals on $\alpha = \sqrt[3]{2}$ (Frobenius/Witt, Padé/Baker, Bost slope) and Mahler's char-$p$ series, and (ii) exact Ackermann/constant-row matching across `EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace`, `AbcInequality`, `VojtaConjecture`, `ConstantZero`.
2. Deliver a clean Lean 4 blueprint (`OnePointEscapeAndRootDef.lean`) formalizing the exact one-point escape interface and the unified candidate root definition.
