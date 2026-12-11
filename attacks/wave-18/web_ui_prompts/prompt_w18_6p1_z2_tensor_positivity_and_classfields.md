# Wave 18 P0 Flagship Attack (W18-6P1): Z2 Analytic Tensor-Power Stabilization, Actual Zero-Exclusion Beyond Wall 3A, & the `ClassGroupsAndFields.lean` Bridge

**Attached archive:** `statements_only.tar` (41 unmodified Lean 4 files, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
**Instructions on format:** Produce **rigorous paper proofs, exact algebraic/analytic derivations, and explicit countermodels/obstructions only** — do **not** emit Lean source code (formalization is handled in a separate lane). Apply the pure-mathematical filter: every claim must be either a proved theorem, a proved obstruction, or an explicit counterexample.

---

## Verified Context (Established in Waves 16–17)

1. **Wall 3A is closed sharply:** For fixed $\beta \in (1/2, 1)$, the exact critical exponential growth order separating the analytic spike obstruction $B_X = \Omega_+(X^{2\beta})$ from exclusion is
   $$a_c(\beta) = \frac{\beta - 1/2}{1 - \beta}.$$
   All growth orders strictly below $a_c(\beta)$ — including all order-$0$ functions — exclude the spike; equality at $a_c(\beta)$ is attained by explicit five-cycle Euler products under GRH for the fixed splitting field.
2. **Oriented $A_5$ Artin reduction to abelian $GL_1$:** For the minimal $A_5$ sextic/dodecic benchmark $F_{12}$ ($D_{F_{12}} = 41959^8$, root numbers $+1$ on the signed $GL_1$ characters), the oriented analytic obstruction reduces via the $A_5$ character table (`T-3`) and signed Brauer decomposition (`\rho_4`, `59/159/17` positive-cone separator) to an abelian $GL_1$ positivity / non-vanishing question.
3. **Finite-vs-Archimedean Stabilization Asymmetry (the Wave 17 geometric breakthrough):**
   - At **every finite prime $p$**, taking Cartesian powers $X \mapsto X^d$ eliminates wild logarithmic integrality defects completely in **finite dimension**: for every elliptic curve $E/K$ over every finite $K/\mathbb{Q}_p$,
     $$\alpha_K(E^d) = d \cdot s \quad \text{for every } d \ge 6$$
     (sharp: $d_0 = 1$ at $p \ge 5$, $d_0 = 4$ at $p = 3$, $d_0 = 6$ at $p = 2$, with $E_1^5 = 41/16 > 5/2$ and $E_1^6 = 3$), and in arbitrary dimension $r$ a degree-$q$ constant extension needs at most $q - 1$ retained points.
   - At the **archimedean place**, by contrast, the $L^{2/m}$ evaluation extremum $J_{m,d}$ on product powers $V_{m,d} = V_m^{\otimes d}$ is **strictly multiplicative** ($J_{m,d} = J_m^d$ by Tonelli/Fubini + homogeneity, even for $2/m < 1$), so the `SI-10` archimedean cusp loss persists per factor.

Our overarching goal remains uncovering the **foundational mathematical definition / theory of the integers** connecting **all 41 files** of `statements_only.tar`. Because `Z1`/`Z3` now has an independent stabilization theory while `Z2` (`ArtinHolomorphy.lean`, `DedekindConjecture.lean`, `ExtendedRiemannHypothesis.lean`, `ClassGroupsAndFields.lean`) still lacks an actual zero-exclusion or positivity mechanism beyond Wall 3A, attack the following four concrete `P0` questions.

---

## Four Required P0 Tasks

### Task 1 — Analytic Counterpart of Cartesian Stabilization: Tensor Powers $\rho^{\otimes d}$ & Positive-Cone Obstructions in $R(A_5)$
In $L$-function theory, the analytic analogue of Cartesian powers $X \mapsto X^d$ is passing to **tensor powers $\rho^{\otimes d}$** (or symmetric powers $\operatorname{Sym}^d \rho$) of an Artin representation $\rho: \operatorname{Gal}(L/K) \to GL_n(\mathbb{C})$ — the classical mechanism of Deligne / Rankin–Selberg / Hadamard–de la Vallée Poussin positivity.
1. For the irreducible representations $\mathbf{1}, \rho_3, \rho_3', \rho_4, \rho_5$ of $A_5$, compute the exact Clebsch–Gordan / tensor-power multiplicities of $\rho_3^{\otimes d}, \rho_4^{\otimes d}, \rho_5^{\otimes d}$ (and closed-form spectral formula via the $A_5$ character table!).
2. **Decisive Positivity / Farkas-Cone Theorem in $R(A_5)$:** Using only characters known to have holomorphic/automorphic $L$-functions (monomial / induced $GL_1$ characters from proper subgroups $A_4, D_{10}, S_3, C_5, C_3, C_2$ — i.e. the Brauer cone) plus positive linear combinations of tensor-power characters $\chi(\rho)^{\otimes d}$ (or $|\chi(\rho)|^2$-type Rankin–Selberg squares):
   - Prove the **exact Farkas-lemma / dual-cone classification** of which linear combinations of $\log L(s, \rho_i)$ (for $\rho_i \in \operatorname{Irr}(A_5)$) can be isolated with **nonnegative Dirichlet coefficients** (generalizing the `3 + 4\cos\theta + \cos 2\theta \ge 0` / `59/159/17` separator).
   - Specifically: **Can** finite-degree tensor powers $\rho^{\otimes d}$ produce a **strict zero-free / pole-free certificate** for $L(s, \rho_3)$ or $L(s, \rho_4)$ at a putative zero/pole $s_0$ with $\operatorname{Re}(s_0) \in (1/2, 1)$ (or on $\operatorname{Re}(s) = 1$), **OR** is there an exact **dual-element / archimedean-spectral multiplicativity obstruction** (prove the exact witness in $A_5$ or on the Weil explicit formula!) that blocks every finite tensor-power certificate without independent functoriality?

### Task 2 — Actual Zero-Exclusion & Positivity Beyond Wall 3A (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`)
Inspect the literal statements in `statements_only/ExtendedRiemannHypothesis.lean`, `statements_only/ArtinHolomorphy.lean`, and `statements_only/DedekindConjecture.lean` inside `statements_only.tar`.
1. Beyond growth-order exclusions (`Wall 3A`), formulate and prove the **sharpest unconditional obstruction or positive mechanism** separating:
   - (a) `ArtinHolomorphy` (entirety of $L(s,\rho)$ for irreducible nontrivial $\rho$),
   - (b) `DedekindConjecture` (`Quotient` $\zeta_L/\zeta_K$ entire and `Compositum`), and
   - (c) `ExtendedRiemannHypothesis` (all nontrivial zeros on $\operatorname{Re}(s) = 1/2$).
2. Test specifically on the explicit icosahedral benchmark $F_{12}$ ($D = 41959^8$, with $\rho_4$ and $\rho_3$): what exact **Weil explicit-formula / Stepanov-polynomial / Gram-positivity** inequality would be required to exclude a hypothetical pole of $L(s, \rho_3)$ or zero of $\zeta_{F_{12}}(s)$ at $\sigma_0 \in (1/2, 1)$, and does **any** finite set of monomial/Brauer test functions suffice — or can you construct an explicit **signed-Euler-product / pseudo-Artin countermodel** satisfying all monomial holomorphy + functional equation + Ramanujan bounds + order-$0$ growth bounds that STILL possesses an off-line zero or a pole of $L(s, \rho_3)$?

### Task 3 — The `ClassGroupsAndFields.lean` Logical & Foundational Bridge (`tower 5` vs `tower 6`)
Inspect `statements_only/ClassGroupsAndFields.lean` inside `statements_only.tar` carefully (lines 1–140: `UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith`, `MalleUpperWith`, `ClassGroupTorsionWith`, `countsSixExponentials`, and `CountsFiveExponentials`).
1. **Exact Logical Arrows:** Establish with full rigor which of the 5 component predicates in `ClassGroupsAndFields.lean` (`UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith`, `MalleUpperWith`, `ClassGroupTorsionWith`) are:
   - (a) already unconditionally known (or known with weaker/explicit tower constants) vs open;
   - (b) implied by `ExtendedRiemannHypothesis` + `ArtinHolomorphy` + `DedekindConjecture` alone (and check whether the `tower 5` / `tower 6` constants are forced by an iterated exponential / Siegel-zero / Minkowski-geometry / effective Chebotarev argument, or by a **Diophantine** argument from `ABC` / `EffectiveShafarevich` / `BombieriLang` / `HeightConjecture`!);
   - (c) **Crucial diagnostic:** Look at the EXACT exponents inside `ClassGroupsAndFields.lean`:
     - `towerConst (g : ℕ) := AbcStatement.tower 6 ((g + 2) ^ 27)`
     - `fiveExponentialsConstant (d g : ℕ) := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)`
     Why does `ClassGroupsAndFields.lean` explicitly import/reference **`AbcStatement.tower`** (`tower 6` vs `tower 5`) and parameterize by `g` (genus/degree)? Reverse-engineer the **exact mathematical proof chain** (e.g., Ellenberg–Venkatesh / Odlyzko / Schmidt / Klüners / Koymans–Pagano / ABC-to-class-group-torsion / Shafarevich-to-field-counting) that connects `ClassGroupsAndFields.lean` to the other 40 files, and prove every genuine implication (and every exact gap where `ERH`/`Artin` alone cannot yield the `tower 5` bound or vice versa!).

### Task 4 — Unified Architecture Check Across All 41 Files (No Overanchoring)
Step back and inspect **both** the analytic cluster (`ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis`, `ClassGroupsAndFields`) AND the rest of `statements_only.tar` (including `SkolemProblem`, `SkolemPositivity`, `ErdosSzemeredi`, `FueterPolyaConjecture`, `HeightConjecture`, `LangSilvermanConjecture`, `SharpMordellConjecture`):
- Given the newly proved **Finite-vs-Archimedean Stabilization Asymmetry** (finite wild defects vanish at $d_0 = 6$ via Cartesian powers, while archimedean evaluation mass is strictly multiplicative $J_{m,d} = J_m^d$):
  1. Does `Z2` exhibit an **isomorphic** finite-vs-archimedean (or local-vs-spectral) asymmetry?
  2. What is the **single sharpest mathematical obstruction** AND the **single sharpest viable unification mechanism** (if any exists) that could connect `Z1`/`Z3` (logarithmic stabilization), `Z2` (`ERH`/`Artin`/`Dedekind`/`ClassGroupsAndFields`), and `Z5` (`ABC`/`Szpiro`/`EffectiveMordell`) into one theory of $\mathbb{Z}$?

---

## Mandatory Output Structure (Required for Independent Cross-Family Audit)
1. **Executive Summary & Headline Verdicts** (clearly separating PROVED vs OBSTRUCTED vs OPEN).
2. **Full Rigorous Proofs & Explicit Calculations** for Tasks 1, 2, 3, and 4 (quoting exact declarations/line numbers from `statements_only.tar`).
3. **Gate C Strength Ledger Table** (mapping each proved claim against the 6 anchors: `ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `Geometric interface`, distinguishing universal arrows vs concrete benchmarks, plus a 1-sentence **Foundational Leverage** statement).
4. **List A — Complete Technical Uncertainties & Edge Cases:** Explicitly list **every** step, constant, exponent, convergence/regularity detail, or outside theorem you are not 100% certain of, so a second model family can spot-check each item individually.
5. **List B — High-Impact Load-Bearing Claims:** Numbered list of the exact core theorems, countermodels, and obstructions that must survive independent cross-family verification.
