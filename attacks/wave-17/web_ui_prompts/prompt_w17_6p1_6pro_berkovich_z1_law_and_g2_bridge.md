# W17-6P1 — Wave 17 Phase-IV P0 Geometric Engine: Uniform Berkovich Derivation-Ideal Law for Wild Dyadic Pluriform Lattices & Genus `g >= 2` `[2g, 2g+1]` Disc-to-Forms Duality

**Attached immutable archive:** `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 unmodified Lean 4 files).
**Execution note & smart fallback:** No Lean compilation environment is needed or expected here. Deliver rigorous mathematical proofs accompanied by exact, executed Python/SymPy verification scripts and certificates. If any optional symbolic library is unavailable in your sandbox, fall back seamlessly to pure-Python exact `Fraction`/polynomial arithmetic and document exact replay commands.

---

## 0. Context, Ground Rules & Gate C (Strength Ledger)

Our immutable end goal is discovering and rigorously verifying the foundational arithmetic/geometric theory connecting all 41 unmodified Lean files in `statements_only.tar`.

**Relevant unmodified archive interfaces (verify line anchors directly against the attached TAR):**
- `SharpMordellConjecture.lean`: `IsIntegralForm`, `HasUnitMass`, `IsLogarithmic`, `CanonicalLe`, `IsDisc`, `DiscLe`, `DivisorFormsAt`.
- `SzpiroConjectureSharp.lean`: minimal Weierstrass models, Tate/Kodaira predicates (`typeII`, `typeIII`, `typeIStar`, `HasStarOrders`), conductor exponents.
- `HeightConjecture.lean` & `BombieriLangHeights.lean`: `IsDivisorialForm`, `LogFormsAreDivisorial`, `smoothMultipliers`.

**Strict Rules:**
1. **Pure-Mathematical Filter Rule:** Only exact proofs, explicit counterexamples, and proved obstructions count. Never fit post-hoc numerology to a small table without deriving the underlying geometric mechanism.
2. **Gate C (Strength Ledger) Mandatory Tagging:** Every major theorem, algorithm, or obstruction MUST explicitly state its logical arrow (`<=`, `=>`, `<=>`, unconditional `ZFC =>`, or narrow class impossibility) against the five canonical anchors: `AbcInequalityRationals`, Wave 1 `Axiom D` (`m_f <<_eps N^{2+eps}` on Frey newforms), `ExtendedRiemannHypothesis`, `ArtinHolomorphy`, and `DedekindConjecture`.
3. **Zero Unseen-Curve Overfitting:** In Part 1, derive a **general, parameter-free closed-form geometric theorem/algorithm** applicable to an arbitrary minimal Weierstrass elliptic curve over `Q_2`. It will later be evaluated blindly on unseen holdout curves that are NOT disclosed in this prompt.
4. **Mandatory Dual Lists:** End with **(A) Technical Uncertainties** (every gap, unproved extension, or edge case) and **(B) High-Impact Load-Bearing Claims** (every load-bearing theorem for independent cross-family verification).

---

## 1. Established Wave 16 Inputs (Background — Re-verify Any Load-Bearing Formula You Use)

For an elliptic curve `E / Q_2` with minimal Weierstrass equation `y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6` and Néron invariant differential `omega = dx / (2y + a_1 x + a_3)`, define the derivation `D` by `df = (Df) omega`. The archive's `IsLogarithmic` condition says `c * omega^{tensor m}` is admissible iff for every extending valuation `w` of `Q_2(E)` (normalized by `w(2) = 1`), there exists `f in Q_2(E)^x` with `w(c) >= m * w(Df/f)`. Thus the scalar multiplier threshold is:
$$\alpha(E, 2) = \sup_{w \mid v_2} \inf_{f \in \mathbb{Q}_2(E)^\times} w(Df/f), \qquad I_m(E, 2) = 2^{\lceil m \alpha(E, 2) \rceil}\mathbb{Z}_2.$$
More generally, inside the Riemann–Roch pluriform space `L(mO) omega^{tensor m}`, define the **full graded logarithmic pluriform lattice**:
$$\mathcal{L}_m(E, O, 2) = \{ \eta \in L(mO)\omega^{\otimes m} \text{ satisfying the archive logarithmic integrality condition over } \mathbb{Q}_2 \}.$$

**Known dyadic table (7 curves; items marked `[unaudited lead]` are pending independent cross-family audit — re-verify from scratch if used):**
1. `y^2 = x^3 - x` — `(III, v_2(Delta)=6, f_2=5, Sw_2=3)`, `Phi = Q_8`, upper breaks `(1, 3/2)` → **`alpha = 7/8`** (excess `+1/8` over `(v_2(Delta)+Sw)/12 = 3/4`). Universal `7/8` across 100% of minimal `(III, 6, 5, 3)` curves (double-certified); graded ring `R_{7/8} = Z_2[A,C]/(A^8 - 2C)`.
2. `y^2 = x^3 - 2x` — `(III, 9, 8, 6)`, `Phi = Q_8`, upper breaks `(1, 2, 3)` → **`alpha = 5/4`** (excess `0`). Full graded lattice proved: basis `2^{a_{ijk}} x^i y^j (x^2+2)^k omega^m` with `a_{ijk} = ceil((5m - 2i - 5j - 10k)/4)` (`i,j in {0,1}`, `2i+3j+4k <= m`), halving asymptotic dyadic evaluation cost at `q = (-1,1)` from `5/4` to `5/8`!
3. `y^2 = x^3 + x` — `(II, 6, 6, 4)`, `Phi = Q_8`, upper breaks `(1, 2)` → **`alpha = 5/6`** (excess `0`).
4. `y^2 = x^3 - x + 2` — `(II, 7, 7, 5)` → **`alpha = 1`** (excess `0`).
5. `y^2 = x^3 - 3x + 4` — `(II, 6, 6, 4)`, non-CM → **`alpha = 5/6`** (excess `0`) `[unaudited lead]`.
6. `y^2 = x^3 + 4x` — `(I_3^*, 12, 5, 3)`, `Phi = Q_8`, upper breaks `(1, 3/2)`, degree-2 isogenous to `y^2 = x^3 - x` via `X = x - 1/x`, `Y = y(1 + 1/x^2)`, `dX/(2Y) = dx/(2y)` → **`alpha = 5/4`** (excess `0`) `[unaudited lead]`.
7. `y^2 = x^3 + 2x + 2` — `(II, 6, 6, 4)` → **`alpha = 7/8`** (excess `+1/24` over `5/6`!) `[unaudited lead]`.

**Three key recent structural results:**
- **Inertia refutation:** `Phi = Q_8` occurs on curves with excess `+1/8` (`x^3-x`) AND `0` (`x^3-2x`, `x^3+x`). Moreover, if `x^3+4x = 5/4` holds, the degree-2 isogeny `x^3-x -> x^3+4x` (prime to `3`) preserves the **entire filtered 3-adic inertia representation** while shifting `alpha - v_2(Delta)/12` from `3/8` to `1/4`, refuting `alpha = v_2(Delta)/12 + F(filtered inertia)` universally!
- **Semistable collapse:** On every minimal semistable curve `Y^2 + XY = X^3 + a_2 X^2 + a_4 X` (`v_2(c_4) = 0`), `alpha(E, 2) = 0` identically.
- **Finite-place `[2g, 2g+1]` theorem (genus `g >= 1`):** At every finite place, two coprime pole orders `[2g, 2g+1]` generate the function field, construct a normal integral model, and recover the entire `[2g, 4g]` pole window via Riemann–Roch and `H^1` vanishing, whereas at infinity the `4g` endpoint stays independent for a fixed expansion.
- **Genus-2 Bolza (`y^2 = x^5 - x`) at `p = 2`:** Stable reduction consists of two supersingular elliptic curves meeting at one node, with maximal disc radius `R_2(infty) = 2^{1/4}`.

---

## 2. Part 1 — Uniform Geometric / Berkovich Derivation-Ideal Theory for Wild Dyadic Pluriforms (`OBL-Z1-LATTICE`)

Since neither Kodaira type, `v_2(Delta) + Sw`, abstract inertia `Phi`, nor filtered 3-adic inertia determines `alpha(E, 2)`, the true mechanism MUST live in the **integral geometry of the minimal model / Berkovich analytification `E^{an}_{Q_2}` and the logarithmic derivation `D = (2y + a_1 x + a_3) d/dx`**.

1. **Derive the General Berkovich / Integral-Model Variational Law:**
   - Analyze `rho_E(w) := inf_{f in Q_2(E)^x} w(Df/f)` as a function on the Berkovich curve `E^{an}_{Q_2}` (comparing against the Berkovich radius of convergence / Temkin–Poineau different function / logarithmic derivation ideal on regular blow-ups of the minimal Weierstrass model!).
   - Prove a **general structural theorem** characterizing the maximizing point(s) `w_* in E^{an}_{Q_2}` where `alpha(E, 2) = rho_E(w_*)` is attained:
     - When is `w_*` a **unique Type-2 divisorial (Gauss) point** on the minimal-model / semistable skeleton?
     - Why do `x^3-x`, `x^3+2x+2`, `x^3+4x` produce denominators `8` and `4` (and inseparable residue extensions `X^2 = 1/t, Z^2 = X^3` or `T^2 = 1/t`), while `x^3+x` and `x^3-3x+4` produce denominator `6` (disjoint value cosets `2/3, 1/2`)?
     - Explain **geometrically** why a degree-2 isogeny `phi: E_1 -> E_2` preserving `omega` shifts `alpha(E, 2)` by `3/8` while shifting `v_2(Delta)/12` by `1/2` (track `phi_*` on the maximizing Berkovich point `w_*` and on the full graded lattice `L_m`!).
2. **Closed-Form Parameter-Free Algorithm (Blind Pre-Registration Ready!):**
   - Formulate an explicit, **self-contained, parameter-free closed-form geometric algorithm** that takes ANY minimal Weierstrass curve `E: y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6` over `Q_2` (with arbitrary additive Kodaira type) and outputs:
     (i) the exact maximizing Gauss valuation `w_*` (and its coordinate chart / Newton-polygon break),
     (ii) the exact scalar threshold `alpha(E, 2)`, and
     (iii) a finite rational witness cover certifying the matching upper bound!
   - **Test on ALL 7 known curves PLUS at least 5 NEW wild dyadic additive Kodaira strata** (specifically choose one explicit curve in each of: **`IV`**, **`IV^*`**, **`I_0^*`**, **`I_1^*`**, and **`III^*`** over `Q_2` — e.g. curves with minimal `v_2(Delta) in {4, 6, 8, 9, 10}` NOT in the 7-curve list above!), certifying BOTH the upper rational witness cover AND the matching lower valuation (carefully proving char-2 differentiation stability if inseparable residue extensions occur!) in exact SymPy!
   - *Reminder:* This algorithm will subsequently be evaluated blindly on unseen holdout curves; keep it strictly general with zero hardcoded curve lookups.
3. **Finite-Valuation Characterization of the Full Graded Lattice `L_m(E, O, 2)`:**
   - Answer rigorously: under what exact geometric hypothesis is the **full graded logarithmic pluriform lattice** `L_m(E, O, 2) <= L(mO) omega^{tensor m}` determined by a **single** (or finite family of) distinguished divisorial valuation(s) `w_*`?
   - Prove the exact graded lattice formula (generalizing `a_{ijk} = ceil((5m-2i-5j-10k)/4)`) for at least one non-`5/4` wild curve (e.g. `E_1: y^2 = x^3 - x` or `E_*: y^2 = x^3 + 2x + 2`), and check whether non-constant sections strictly reduce asymptotic dyadic evaluation heights at rational points just as `5/4 -> 5/8` happened on `y^2 = x^3 - 2x`!

---

## 3. Part 2 — Lifting `[2g, 2g+1]` Normalization & Graded Pluriform Lattices to Genus `g >= 2` (`OBL-Z3-BRIDGE`)

Test whether the emerging graded logarithmic pluriform + `[2g, 2g+1]` geometric engine scales cleanly to **genus `g >= 2`** curves in `SharpMordellConjecture.lean`!

1. **Concrete Genus-2 Benchmark #1 — Bolza `C_B: y^2 = x^5 - x` at `p = 2` (marked at `infty`):**
   - For the canonical 1-form basis `omega_1 = dx/(2y)`, `omega_2 = x dx/(2y)` (and the tangent frame at the Weierstrass point `infty`), determine the **exact dyadic logarithmic multiplier threshold(s) and graded pluriform lattice** `L_m(C_B, infty, 2)` for `m = 1, 2, 3, 4` (and asymptotically as `m -> infty`)!
   - Relate your exact dyadic pluriform exponents directly to the Bolza stable reduction (two supersingular elliptic curves meeting at a node) and maximal disc radius `R_2(infty) = 2^{1/4}`!
2. **Concrete Genus-2 Benchmark #2 — Archive Curve `277.a.277.1` (`SI-03`: `y^2 + (x^3+x^2+x+1)y = -x^2-x`) at `p = 2` and `p = 277`:**
   - Determine the exact local logarithmic pluriform integrality at `p = 2` (smooth) and `p = 277` (single nonsplit node `(22, 101)` of thickness `1`, `tau = 5/3`), and compare directly against the archive's `IsPointedCurve 2` / `FormsLe` / `HasUnitMass` interfaces!
3. **Marked-Section Collision Kill Test at `g >= 2` (Carbon's `P0-1` Kill Criterion):**
   - At genus `g >= 2`, when lifting the finite-place `[2g, 2g+1]` normalization + Riemann–Roch pole-window theorem (`H^1(C_s, O((k-1)P_s)) = 0` for `k >= 2g`) to **pointed / multi-marked curves `(C, S)`** (`|S| >= 2`) whose marked sections collide modulo `p` (reducing to the same point on the special fibre `C_s`, or hitting a singular point/node of `C_s`!):
     - Prove EXACTLY whether `H^1(C_s, O((k-1)P_s)) = 0` survives marked-section collisions (after blowing up to a semistable marked model!) OR exhibits an explicit genus-2 counterexample / threshold shift!
     - Quantify the exact finite-place (`[2g, 2g+1]`) versus archimedean (`[2g, 4g]` + Jensen cusp gap) asymmetry at genus `g = 2`, explicitly mapping what closes unconditionally (`ZFC =>`) versus what genuinely requires a global Diophantine positivity bound (`=> SharpMordellConjecture`).

---

## 4. Required Output Structure & Verification Gate

1. **Executive Verdict Table** (`PROVED` / `REFUTED` / `COMPUTED` / `OPEN`) + **Gate C Strength Ledger Table** for every theorem.
2. **Archive Custody Receipt:** Confirm SHA-256 `fc095790...94a8`, 41 unchanged files, and exact `SharpMordellConjecture.lean` / `SzpiroConjectureSharp.lean` line anchors.
3. **Part 1 Full Proofs & SymPy Certificates:** Berkovich variational theorem, parameter-free closed-form `alpha(E, 2)` algorithm, verification across all 7 known curves + 5 NEW wild Kodaira strata (`IV, IV^*, I_0^*, I_1^*, III^*`), 2-isogeny functoriality, and full graded lattice beyond `x^3-2x`.
4. **Part 2 Full Proofs & SymPy Certificates:** Genus-2 Bolza (`p=2`) and `277.a.277.1` (`p=2, 277`) pluriform lattices + `[2g, 2g+1]` marked-section collision theorem / counterexample.
5. **Mandatory Dual Lists:**
   - **List A — Technical Uncertainties & Unproved Implications**
   - **List B — High-Impact Load-Bearing Claims for Independent Cross-Family Verification**
6. **Executed Verification Summary:** Report exact Python/SymPy check counts, negative controls (including at least 4 intentional mutations that fail), and deterministic replay checksums.
