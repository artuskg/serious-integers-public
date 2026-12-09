# Stage-B Wave 2 — Pro Mega-Frontier 01: Bounding the Hecke Idempotent Denominator (`Axiom D` / Frey–Hecke `DenominatorBound`)

**Premise (fixed):** Assume Levent Alpöge & colleague's attached 41 Lean 4 statement files (`statements_only.tar`) are mathematically sound. Use the Pure-Mathematical Filter Rule (never reject an approach for Mathlib/timeline reasons; only mathematical contradictions and proved obstructions count).

**Depth mandate (do NOT stop early):** Do NOT spend time re-proving Wave 1 results summarized below, and do NOT settle for a toy model or heuristic summary. Push all the way to complete proofs, sharp conditional reductions, exact computations (at high level/precision), or proved impossibility theorems, and attach a self-contained runnable Python/SymPy verification script + Lean 4 specification/blueprint.

---

## 1. Wave 1 Proven Launchpad (Already Verified — Start Here!)

Our Wave 1 team (Astra + Carbon + Fable) resolved all local $\mathbb{P}^1$ obstructions on `AbcInequality.lean` and discovered a **zero-waste global carrier bridge**:

1. **Wave 1A's $\mathbb{P}^1$ walls are waste, not obstructions:**
   - The $\frac{1}{3}h$ minimax floor and unselected-cusp $\log(c/R)+\log(bc)$ bound apply only to degree-0 targets or forced unselected-prime contact. With target $y^*\mathcal{O}(d)$, the identity map $J_y \to y^*\Omega^1$ has exact budget $\Delta(y) := \log(c/\operatorname{rad}(abc))$.
   - Wild $H^1$ torsion is negligible: $\log R^{\mathrm{wild}} \le \sqrt{6\log 4\cdot h}$ (verified on 48,676 triples).
   - Weight-4 Kummer curvature (`RA23`) is killed cleanly by complementary maps $\tau$ (keeping the top class with regulator det $72w(t_i)\neq 0$) and $Q_{\wedge^2}$ (keeping grade-1 $r$).
2. **Zero-Waste Frey–Hecke Global Carrier ($16 \mid abc$):**
   - Realizing $J_y$ as the conductor-twisted square of the Frey curve's Hodge line and composing with the modular parametrization $X_0(N) \to E_y$ yields ONE global map with norm $\le 1$ at EVERY prime and exact budget $\Delta(y)$ on all 29 explicitly computed triples (23 newforms, genus up to 1157, zero $\log(bc)$ penalty!):
     $$\Delta(y) = \log m_f - 2\log N + \log\!\frac{8\pi^3}{L(\mathrm{Sym}^2 f, 2)} + \theta(y) - \log \kappa_y - \log(R/N),$$
     where $m_f$ is the modular degree = covolume of the $f$-part of $H_1(X_0(N),\mathbb{Z})$ = **exact denominator of the Hecke idempotent $e_f$**.
3. **Exact Equivalence (`Theorem 5.1`) & Missing `DenominatorBound` Slot:**
   - On any family with $16 \mid abc$: `abc` $\iff$ Attack #2 for some carrier of any rank $\iff$ **`Axiom D`: $m_f \le C_\varepsilon N^{2+\varepsilon}$ for Frey newforms**.
   - Under Alpöge's November 2026 `star_inequality` (`B07`) on the Hecke carrier, volume is free and abundance fails by multiplicity one (rank $2$ of $2g$), yielding only $\log m_f = O(N\log N)$ where $2\log N$ is needed — literally the missing `DenominatorBound` slot for nonabelian Steinberg towers.
4. **Empirical 2-Adic Fingerprint on $y_N = (N^2-1)/N^2$:**
   - Across our 29 exact computations:
     - $y_{16}$ ($N=510$): $m_f = 2^7$, $\Delta = -0.69$
     - $y_{32}$ ($N=2046$): $m_f = 2^9 \cdot 3$, $\Delta = -0.69$
     - $y_{64}$ ($N=2730$): $m_f = 2^{13}$, $\Delta = +0.41$
     - Balanced $p^n = 9, 32, 25, 16$ ($N = 330, 5790, 8305, 10961$): $m_f = 2^5, 2^7\cdot 17, 2^8\cdot 5, 2^8\cdot 5$.
   - On $y_N$, the growth of $m_f$ is almost entirely **2-adic** (odd part $\le 11$, 2-part jumping to $2^{13}$) at the residually reducible prime $2$!

---

## 2. Your 4-Part Deep Research Mission

### Part A — Exact Anatomy & Proof Attempt for $v_2(m_f)$ and $m_f$ on the $y_N$ and Balanced Frey Families
1. **Explain and prove the 2-adic law on $y_N = (N^2-1)/N^2$:** For $y_{2^k}$ (Frey curve $Y^2 = X(X-1)(X-2^{2k})$ or its minimal twist, semistable away from $2$), compute/determine $v_2(m_f)$ and the congruence prime structure via Eisenstein ideals, Ribet–Takahashi component groups, Agashe–Ribet–Stein congruence numbers $r_f$ vs. $m_f$, and $2$-adic Galois deformations ($\bar\rho_{E,2}$ reducible with full rational 2-torsion!).
   - Does $v_2(m_f)$ grow like $2k + O(1)$ (which gives $m_f \approx N^2$, right at the `abc` boundary!), or faster, or slower? Prove an **exact closed-form lower AND upper bound** on $v_2(m_f)$ (or $v_2(r_f)$) for $y_{2^k}$ and check it computationally on as many levels as exact modular symbols allow!
   - What happens at odd primes $\ell \mid m_f$ (e.g., $\ell = 3, 5, 17$)? Prove which congruence mechanisms can produce odd factors of $m_f$ on Frey curves and whether odd congruence primes alone can ever violate $N^{2+\varepsilon}$.

### Part B — Escaping the $O(N\log N)$ Multiplicity-One Wall in `B07` (`DenominatorBound` for Nonabelian Steinberg Towers)
1. Why does naive `B07` (`star_inequality` / Bost slope / Siegel lemma) on $H_1(X_0(N),\mathbb{Z})$ lose from $2\log N$ to $O(N\log N)$? Because the Hecke eigenline has rank $2$ inside ambient dimension $2g \asymp N/6$, so an arbitrary lattice retraction pays the full discriminant/volume of $J_0(N)$ instead of the $f$-isotypic congruence index!
2. **Construct and analyze genuine mathematical mechanisms that cut the ambient dimension from $2g \asymp N$ down to $O(\log N)$ or $O(N^\varepsilon)$** (or replace the single modular parametrization by a multi-prime / Shimura-curve / Steinberg-tower / diamond-operator / $p$-adic-uniformization / Jacquet–Langlands family — e.g. Pasten's Shimura-curve transfer where $\deg \phi_B$ drops by stripping bad primes into a quaternion algebra $B$!):
   - Specifically: analyze **Jacquet–Langlands level-stripping across all squarefree divisors $D \mid N$** (with even number of primes, Ribet–Takahashi ratio $m_{f,1}/m_{f,D} = \prod_{p\mid D} c_p$!). Since for a Frey curve $c_p = v_p(\Delta_E)$ can be HUGE (proportional to $h$!) at high-valuation primes, **how much of $m_f$ is ALREADY stripped by passing to a Shimura curve $X_0^D(N/D)$**, and what exact residual congruence degree $m_{f,D}$ remains? Compute this explicitly on our fixtures and prove the exact identity linking $m_{f,D}$ to $\Delta(y)$!
   - Can combining Shimura-curve stripping with an arithmetic jet / Frobenius-twisted / Steinberg-tower `DenominatorBound` prove a **nontrivial unconditional upper bound** on $m_f$ (beating the classical $O(N\log N)$ / Watkins / Murty–Pasten bounds), OR can you prove an exact structural theorem showing what missing input (beyond Shimura curves, Ribet–Takahashi, and Hecke-algebra Gorensteinness) is needed to get $\log m_f \le (2+\varepsilon)\log N$?

### Part C — Beyond $\mathbb{Q}$ and Beyond Elliptic Curves (`AbcInequality.lean`, `AbcInequalityRelative.lean`, `VojtaConjecture.lean`)
1. Check `AbcInequality.lean`, `AbcInequalityRelative.lean`, `LogarithmicHeights.lean`, and `VojtaConjecture.lean` in the attached `statements_only.tar`!
2. Alpöge's archive proves sharp `abc` over **arbitrary number fields $K$** (with explicit Ackermann/exponential degree dependence, including $(d+3)!$ and $\log(2d)$) AND higher-dimensional `VojtaConjecture` — where there is NO classical Shimura–Taniyama modular parametrization $X_0(N) \to E_y$!
3. **Crucial synthesis question:** Does Fable's Frey–Hecke `Axiom D` ($m_f \le C_\varepsilon N^{2+\varepsilon}$) generalize to arbitrary number fields $K$ (e.g. via Hilbert/Bianchi/automorphic congruence modules, or does `abc` over $\mathbb{Q}$ NOT come from Frey curves at all, with `Axiom D` instead being a *consequence* of a purely arithmetic-geometric `DenominatorBound` that works uniformly over all $K$ and all varieties $X$)?
   - Explicitly identify the **non-modular arithmetic-geometric analogue** of the Hecke idempotent denominator $m_f$ (i.e. an intrinsic congruence/splitting index of a global auxiliary module $\mathcal{M}_y$ over $\mathcal{O}_K$ that specializes to $m_f$ for Frey curves over $\mathbb{Q}$ while making sense for any $(X, D)$ and any $K$!), and test whether it explains the exact constants in `AbcInequalityRelative.lean` (`(d+3)!`, `log(2d)`).

### Part D — Exact Verification Script & Lean 4 Blueprint
1. Deliver a standalone, runnable Python/SymPy script (`verify_w2_01_axiom_d.py`) executing exact modular-symbol / congruence-number / Ribet–Takahashi Shimura-curve-stripping computations and verifying every algebraic identity you derive.
2. Deliver a clean, self-contained Lean 4 blueprint (`AxiomD_DenominatorBound.lean`) formalizing the exact equivalence `Theorem 5.1`, the Shimura-curve stripping identity, and the generalized `DenominatorBound` interface matching the attached `AbcInequality.lean`.
