# Wave 18 P0 Flagship Attack (W18-6P2): Unified Global Positivity Across `BogomolovMiyaokaYau`, `SharpMordell`, `EffectiveSubspace`, and the Three Walls (`Z3` / `Z5` / `Z2`)

**Attached archive:** `statements_only.tar` (41 unmodified Lean 4 files, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
**Instructions on format:** Produce **rigorous paper proofs, exact algebraic/analytic/geometric derivations, and explicit obstructions or countermodels only** — do **not** emit Lean source code (formalization is handled in a separate lane). Apply the pure-mathematical filter strictly: every substantive claim must be either a proved theorem, a proved obstruction, or an explicit counterexample.

---

## Verified Context (Established & Certified Through Wave 17)

Across Waves 16–17 we proved five sharp structural boundaries that now frame the entire 41-file problem:

1. **Complete Local Elliptic Logarithmic Theory (`Z1`) + Blind Spot:**
   - The local logarithmic threshold $\alpha_p(E, \omega_{\min})$ is completely classified for **every prime $p$** (`p ≥ 5` tame/semistable, `p = 3` exact $\alpha_{\mathrm{st}} + \mathrm{Sw}_3/12$, and `p = 2` exhaustive 26-class dyadic classification with exact excess spectrum $\{-1/3, -1/4, -1/6, -1/12, 0, 1/24, 1/12, 1/8\}$ and universal one-prime normal model $D_{\log} = \bar O - e\alpha_2\mathcal V$).
   - Under Cartesian powers, **every** elliptic curve over every finite $K/\mathbb Q_p$ satisfies **exact finite-dimension stabilization** $\alpha_K(E^d) = ds$ for all $d \ge 6$ (sharp: $d_0 = 1, 4, 6$ at $p \ge 5, 3, 2$), whereas **genus-2 curves** can retain a permanent nonzero residual floor ($C_3$ over $\mathbb Q_3$: $\alpha(C_3^d) = 1/6$ for all $d \ge 1$; Bolza $y^2 = x^5 - x$ over $\mathbb Q_2$: $\alpha(C^d) = d + 1/8$ for all $d \ge 6$).
   - **Critical Blind Spot:** Because $\Lambda_W^{\mathrm{true}} = W\cdot d\log(F^\times)$ is relative over $\mathcal O_K$, it yields $\alpha_p = 0$ on every multiplicative $I_m$ fibre and is completely blind to the thickness $m = v_p(\Delta_{\min})$ that `Szpiro` and `ABC` bound.
2. **`BogomolovMiyaokaYau.lean` Sees Multiplicative Thickness $m$ Directly:**
   - At a multiplicative node $uv = \pi^m$, the cokernel of ordinary differentials inside `BogomolovMiyaokaYau.lean`'s literal `IsDualising` has **exact length $m$**, so `nodeSum` records $m\log Np$. Conditional on literal BMY, a genus-2 construction proves an all-prime rational `abc` bound of slope $5/3 + \eta$ ($\forall \eta > 0$) with a computable intercept.
3. **The `Z3` Archimedean Wall & Sole Escape Route ($M_{0, d+3}$):**
   - On product powers $V_m^{\otimes d}$, the archimedean $L^{2/m}$ evaluation extremum is strictly multiplicative ($J_{m,d} = J_m^d$ by Tonelli/Fubini + homogeneity, even for $2/m < 1$).
   - On finite ramified covers $\pi: Y \to \mathbb P^1$ branched over $\{0,1,\infty\}$ (cyclic, Legendre, Fermat $u^n+v^n=1$), ramification divides fixed-degree exponents by $e$, yet at stable degree the single-lift mass stays asymptotic to $2\pi e\exp(1)\log(1/|t|)$ — so the `SI-10` logarithmic cusp loss is **both product-additive and cover-invariant**.
   - **Only non-product diagonal poles $\Delta_{ij} = \{z_i = z_j\}$ on $M_{0, d+3}$** break archimedean additivity unboundedly, collapsing the stable archimedean mass of $d$ distinct triples approaching a cusp at comparable rates with separated relative coordinates from $\Theta((\log 1/|t|)^d)$ down to $\Theta(\log 1/|t|)$. On the finite side, diagonal poles see full valuations $k\,v_p(a_i c_j - a_j c_i)$ (a maximum-weight spanning tree for locally optimized sections, cancelling identically for a single fixed rational section), with no literal `CanonicalLe` receiver on $M_{0, d+3}$ in the archive.
4. **The `Z5` (`Axiom D` / `ABC`) Wall:**
   - On squarefree Frey curves, $m_f A(E_{\mathrm{opt}}) = N L(1, \operatorname{Sym}^2 f)/(2\pi)$, pushing exponential-gluing danger into the period denominator $A(E_{\mathrm{opt}})^{-1} \asymp |\Delta_{\min}|^{1/6}$, while Mazur-irreducible congruences to high-dimensional newform orbits ($\dim 39, 82, 120$) drive odd-prime and $2$-adic newspace factors (`41, 5, 7, 59, 2^{10}`) invisibly to local `Z1` invariants.
5. **The `Z2` (`ERH` / `Artin` / `Dedekind` / `ClassGroupsAndFields`) Wall:**
   - Wall 3A is closed sharply at critical growth order $a_c(\beta) = (\beta - 1/2)/(1 - \beta)$. On $A_5$ extensions, $7$ extreme rays generate the monomial cone and $2$ additional rays suffice for all pure irreducible tensor powers ($d \ge 2$), leaving dual witnesses `(0, -1, 1, 1, 1)` and `(1, 1, 1, -1, 1)` that prevent linear isolation of $L_3$ or $L_4$.
   - All five classical non-classical geometries of $\mathbb Z$ tested in Wave 16 (Buium $\delta$-geometry, Borger $\Lambda$-rings, prismatic/liquid condensed math, Connes–Consani $\mathbb F_1$, IUT) failed Gate 1 on proved obstructions.

Our immutable goal is to determine the **true foundational definition / theory of the integers** (or prove an exact structural separation) connecting **all 41 unmodified files** of `statements_only.tar`.

---

## Four Required P0 Tasks

### Task 1 — Unifying `BogomolovMiyaokaYau.lean`, `SharpMordellConjecture.lean`, `HeightConjecture.lean`, and `LangSilvermanConjecture.lean` Through ONE Arithmetic-Intersection / Positivity Axiom
Inspect `statements_only/BogomolovMiyaokaYau.lean`, `statements_only/SharpMordellConjecture.lean`, `statements_only/HeightConjecture.lean`, and `statements_only/LangSilvermanConjecture.lean` directly in `statements_only.tar`.
1. Compare the exact literal `mass`, `pluriforms`, `IsDualising`, `IsLogarithmic`, `IsIntegralForm`, and `InLogLattice` predicates across these four files.
2. **Core Mathematical Question:** Can ONE single **global arithmetic positivity / Arakelov-Hodge / Noether-type axiom** (e.g. a sharp positivity bound on the arithmetic self-intersection $\widehat{\omega}_{\mathcal X/\mathbb Z}^2$ or a unified adelic dualizing-pluriform norm coupling `IsDualising` at finite places with `mass` at archimedean places) simultaneously imply:
   - `BogomolovMiyaokaYau.lean` (including its `nodeSum` $= \sum m\log Np$ detection of $I_m$ thickness!),
   - `SharpMordellConjecture.lean` + `AbcInequalityRationals.lean` (evading the single-curve `SI-10` cusp loss via fibrational 2-dimensional geometry!), and
   - `HeightConjecture.lean` + `LangSilvermanConjecture.lean`?
   Either **construct the exact unified axiom and prove the implication arrows**, OR **prove the exact geometric/analytic obstruction** showing why the single-curve `mass` functional and the 2-dimensional `IsDualising` / `nodeSum` inequality cannot arise from one single naive positivity bound without an additional global input!

### Task 2 — Bridging `EffectiveSubspace.lean` (`Frames`), `VojtaConjecture.lean`, `Skolem*.lean`, and `ErdosSzemeredi.lean` Into the Geometric Core
Inspect `statements_only/EffectiveSubspace.lean`, `statements_only/VojtaConjecture.lean`, `statements_only/EffectiveRoth.lean`, `statements_only/EffectiveRidout.lean`, `statements_only/SkolemProblem.lean`, `statements_only/SkolemPositivity.lean`, and `statements_only/ErdosSzemeredi.lean` in `statements_only.tar`.
1. Under the 12 previously documented reductions, `31` generators are needed across the 41 files — and `EffectiveSubspace.lean` (which uses `Frames` and `singleBound`, NOT `SmoothCurve`/`mass`) stands largely outside the `BMY`/`SharpMordell`/`HeightConjecture` geometric cluster!
2. **Decisive Bridge Question:**
   - (a) Does literal **`VojtaConjecture.lean`** (or an effective specialization of `VojtaConjecture.lean` + `BogomolovMiyaokaYau.lean` + `BombieriLang*.lean`) imply **`EffectiveSubspace.lean`** (or at least its qualitative form / `EffectiveRoth` / `EffectiveRidout` — prove the exact arrow and check whether `VojtaConjecture.lean` in the archive is effective or ineffective!)?
   - (b) Conversely, can **diagonal-pole pluriforms on $M_{0, d+3}$** (or logarithmic pluriforms on $(\mathbb P^n)^d$ with hyperplane-arrangement poles, generalizing `a7dc7ce`'s diagonal-pole archimedean collapse!) encode the **`Frames` / `leftHandSide`** quantity of `EffectiveSubspace.lean` directly — bridging Schmidt's Subspace Theorem into our logarithmic-pluriform geometry?! Prove either the exact translation/bridge OR the exact obstruction (e.g. why `Frames` requires hyperplane arrangements in $\mathbb P^n$ with Diophantine-approximation auxiliary polynomials / Dyson–Roth index rather than 1-dimensional `SmoothCurve` masses!).
   - (c) Check the exact logical relation between `EffectiveSubspace.lean` and **`SkolemProblem.lean` / `SkolemPositivity.lean`** (specifically whether `EffectiveSubspace.lean` quantitatively implies `SkolemProblem.lean` for simple recurrences, or exactly where the Skolem-Mahler-Lech / Baker-linear-forms / positivity obstruction blocks `EffectiveSubspace` alone!).

### Task 3 — Testing Unified Non-Classical Candidate Theories Beyond the 5 Refuted Frameworks
We have already proved Gate-1 obstructions against five standard frameworks (Buium $\delta$-geometry, Borger $\Lambda$-rings, prismatic/liquid condensed math, Connes–Consani $\mathbb F_1$, IUT). Now test **rigorously** whether ANY genuinely distinct foundational structure of $\mathbb Z$ — specifically testing:
1. **Arakelov / Bost–Zhang–Yuan–Zhang Adelic Line Bundles & Arithmetic Positivity** (adelic b-divisors / arithmetic Hilbert–Samuel / Yuan's arithmetic Siu inequality / Chen–Moriwaki),
2. **Higher-Dimensional Logarithmic / Tropical / Berkovich Potential Theory with Non-Product Diagonal Poles** (extending our Wave 17 `M_{0, d+3}` & `IsDualising` synthesis),
3. **Trace-Formula / Relative Langlands / Spectral-Geometric Positivity** (Selberg/Arthur trace formula + Rankin–Selberg / Braverman–Kazhdan / Lafforgue shtukas over $\operatorname{Spec}\mathbb Z$?),
can **genuinely bypass AT LEAST TWO of our three exact walls (`Z3` cusp/diagonal-collision wall, `Z5` period-denominator/newspace wall, `Z2` $7+2$ tensor-cone wall)**!
- For each candidate, state the **exact mathematical theorem it achieves** AND the **exact proved obstruction** (if any!) where it stops short of the 41 archive statements!

### Task 4 — Sharp Structural Verdict: Single Foundation vs Irreducible Pillars (Rival 2 vs Rival 3)
Synthesize Tasks 1–3 into an **unflinching mathematical verdict** on the 41-file archive:
- Exactly which subset of the 41 files can be unified under **ONE** arithmetic-geometric engine (Arakelov / `IsDualising` / `mass` / `Vojta` / `EffectiveSubspace`),
- Whether **any** rigorous mathematical bridge connects that arithmetic-geometric engine to the analytic/spectral pillar (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`) — beyond shared consequences like `ClassGroupsAndFields.lean`,
- And **what single concrete, falsifiable theorem or obstruction** should be the #1 target of our next research wave to settle unification vs separation once and for all!

---

## Mandatory Output Structure (Required for Independent Cross-Family Audit)
1. **Executive Summary & Headline Verdicts** (clearly separating PROVED vs OBSTRUCTED vs OPEN).
2. **Full Rigorous Proofs & Explicit Derivations** for Tasks 1, 2, 3, and 4 (with exact file and line citations from `statements_only.tar`).
3. **Gate C Strength Ledger Table** (mapping each claim against all 6 anchors: `ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `Geometric interface`, separating universal arrows vs concrete benchmarks, plus a 1-sentence **Foundational Leverage** statement).
4. **List A — Complete Technical Uncertainties & Edge Cases:** Explicitly list **every** step, constant, hypothesis, or outside theorem you are not 100% certain of, so a second model family can spot-check each item individually.
5. **List B — High-Impact Load-Bearing Claims:** Numbered list of the exact core theorems, translations, and obstructions that must survive independent cross-family verification.
