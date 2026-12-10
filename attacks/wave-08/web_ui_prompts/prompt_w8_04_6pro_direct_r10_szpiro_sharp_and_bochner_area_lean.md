# Wave 8 (`W8-04`) — Full-File `[lean-direct]` Archive Reduction `R10` (`SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`), Unconditional Bochner Integrability of `curveArea`, Tamagawa Divisor Bound & Repaired `E09-Joint` Wild Bounds

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Mission Objective

Deliver a **complete, self-contained, Gate-A v3 compliant Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) `[lean-direct]` proof module** named `DirectArrow_R10_SzpiroSharp_And_Area_Tamagawa.lean` against the **unmodified** archive modules:
- `import Mathlib`
- `import SzpiroConjectureSharp`
- `import SzpiroConjecture`
- `import AbcInequalityFields`
- `import AbcInequalityRationals`

This single module has **four concrete locked targets** that directly advance the archive dependency graph (collapsing **33 → 32 generating source SCCs** via `R10`!) and close the remaining concrete measure-theoretic & arithmetic obligations from Wave 7 (`W7-L1`, `W7-06`):

---

## Locked Target 1 — Full-File Archive Reduction `R10` (`33 → 32` Generating Source SCCs!)

Prove the exact locked full-file archive implication:
```lean
theorem szpiroSharp_implies_szpiro :
    SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement
```
Recall the exact definitions in the unmodified archive files (check them directly in the attached TAR!):
- `SzpiroConjectureSharp.Statement := SzpiroConjectureSharp.OverField ∧ SzpiroConjectureSharp.OverRationals`
  - `SzpiroConjectureSharp.OverField`: `∀ C, C = (fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) → SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C`
  - `SzpiroConjectureSharp.OverRationals`: conjunct 1 is identical to `SzpiroConjecture.OverRationals` (up to identical `KodairaSymbol` / `conductor` definitions).
- `SzpiroConjecture.Statement := SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable ∧ SzpiroConjecture.OverRationals`
  - `SzpiroConjecture.OverField := Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)`
    where `szpiroFieldSharpConst C d m = 7 * C d (36 * m + 40) + 72` and `sharpConstant d n = tower (100 * (d + 1)) (d + n)`.
  - `SzpiroConjecture.ConstantComputable := Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)`.

Prove all three sub-theorems cleanly:
1. **`tower_dominates_sharp_const` & `sharp_overField_implies_overField`:**
   Prove for ALL `d m : ℕ`:
   `2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤ SzpiroConjecture.AbcStatement.tower (100 * (d + 1)) (d + (36 * m + 40))`.
   *(Clean elementary proof blueprint: let `x = d + 36 * m + 40 ≥ 40`; bound `(d + 3).factorial ≤ (d + 3) ^ (d + 3) ≤ 2 ^ ((d + 3) ^ 2)` and `(36 * m + 42) ≤ x + 2`, hence `(d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ 2 ^ (200 * x ^ 2) ≤ tower 2 x` since `200 * x ^ 2 ≤ 2 ^ x` for all `x ≥ 40` by simple induction; therefore `tower 2 ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤ tower 4 x ≤ tower (100 * (d + 1)) x` using `4 ≤ 100 * (d + 1)` and monotonicity of `tower` in both arguments!)*
   From this deduce `SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField` directly!
2. **`szpiro_constantComputable : SzpiroConjecture.ConstantComputable`:**
   Prove unconditionally that `SzpiroConjecture.AbcStatement.tower` is `Primrec₂` (using `Primrec.nat_rec` / `Primrec₂.pow` on `tower h x`), hence `szpiroFieldSharpConst sharpConstant` is `Primrec₂`, hence `Computable₂` via `Primrec₂.to_comp`!
3. **`sharp_overRationals_implies_overRationals : SzpiroConjectureSharp.OverRationals → SzpiroConjecture.OverRationals`:**
   Prove via the exact bijection between `SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol` and `SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol` (preserving `componentCount`, `IsTateForm`, `oggValues`, `conductorExponent`, `conductor`, `sizeRoot`, `integerConstant`, `IsGloballyMinimal`).

---

## Locked Target 2 — Unconditional Global Bochner Integrability & Positivity of `SzpiroConjectureSharp.Corollaries.curveArea`

In Wave 7 (`W7-06`), the elementary area bound `curveArea_gt_elementary_of_integrable` and `faltingsHeightInt_le_elementary_of_integrable` were proved **conditionally** on global integrability `hInt : MeasureTheory.Integrable (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)`. Close this gap **unconditionally** against unmodified `SzpiroConjectureSharp.lean`:
```lean
theorem integrable_inv_norm_twoCubic (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    MeasureTheory.Integrable (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)

theorem curveArea_pos_of_disc_ne_zero (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    0 < SzpiroConjectureSharp.Corollaries.curveArea W

theorem faltingsHeightInt_le_elementary_unconditional (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log (max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2)))
```
AND prove the genuine (non-junk-value!) **Conjunct 1 → Conjunct 2 transfer** on `SzpiroConjectureSharp.OverRationals`:
```lean
theorem overRationals_conj1_implies_conj2
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (B : ℝ) (hB : 1 ≤ B)
    (h1 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B
```
*(Clean proof blueprint for `integrable_inv_norm_twoCubic`:
1. Over algebraically closed `ℂ`, the degree-3 polynomial `P = W.twoTorsionPolynomial.toPoly` (`eval x P = twoCubic W x`, leading coefficient `4`) splits completely as `4 * (X - C r₁) * (X - C r₂) * (X - C r₃)`.
2. Because `W.Δ ≠ 0`, `P` is separable (`r₁, r₂, r₃` are pairwise distinct! Verify the exact relation between `Polynomial.disc` of `twoTorsionPolynomial.toPoly` and `W.Δ`, namely `disc(4 x³ + b₂ x² + 2 b₄ x + b₆) = 16 * W.Δ`, or prove directly that a double root of `twoCubic W` forces `W.Δ = 0` by an explicit polynomial identity in `r, b₂, b₄, b₆` — purely `ring`!!).
3. Choose `δ > 0` strictly smaller than `min (‖r₁ - r₂‖, ‖r₁ - r₃‖, ‖r₂ - r₃‖) / 2` and `R > max (‖r₁‖, ‖r₂‖, ‖r₃‖) + 1 + δ`.
4. Partition `ℂ` into 5 measurable pieces:
   - The three open balls `Metric.ball rᵢ δ` (`i = 1, 2, 3`): on `ball rᵢ δ`, for `j ≠ i` we have `‖x - rⱼ‖ ≥ δ`, so `‖twoCubic W x‖⁻¹ ≤ (4 * δ^2)⁻¹ * ‖x - rᵢ‖⁻¹`, which is `IntegrableOn` by translating `MeasureTheory.integrableOn_fun_norm_addHaar` on `Metric.ball 0 δ` (`∫_0^δ r · r⁻¹ dr = δ < ∞`)!
   - The exterior `{x : ℂ | R ≤ ‖x‖}`: here `‖x - rᵢ‖ ≥ ‖x‖ / 2` (choosing `R ≥ 2 * max ‖rᵢ‖`), so `‖twoCubic W x‖⁻¹ ≤ 2 * ‖x‖⁻¹ ^ 3 = 2 * ‖x‖ ^ (-3 : ℝ)`, which is `IntegrableOn` by `MeasureTheory.integrableOn_fun_norm_addHaar` on `Set.Ioi R` (`∫_R^∞ r · r⁻³ dr = ∫_R^∞ r⁻² dr < ∞` via `integrableOn_Ioi_rpow_of_lt`)!
   - The compact middle region `K = Metric.closedBall 0 R \ (ball r₁ δ ∪ ball r₂ δ ∪ ball r₃ δ)`: `K` is compact, `twoCubic W` is continuous and never zero on `K`, hence `‖twoCubic W x‖⁻¹` is continuous on compact `K` and therefore bounded and `IntegrableOn K`!
5. Union of 5 `IntegrableOn` sets covering `Set.univ` gives global `Integrable`!)*
Also include a **negative control** on a singular curve (e.g. `y² = x³`, `W.Δ = 0`, `twoCubic W x = 4 x³`): prove `¬ MeasureTheory.Integrable (fun x : ℂ => ‖4 * x ^ 3‖⁻¹)` (exploding as `r⁻³` near `0`, `∫_0^1 r · r⁻³ dr = ∞`), showing `hΔ : W.Δ ≠ 0` is strictly necessary!

---

## Locked Target 3 — Exact Arithmetic Tamagawa Divisor Bound (For `OverRationals` Conjunct 3)

Prove the exact elementary prime-product theorem matching Conjunct 3 of `SzpiroConjectureSharp.OverRationals` verbatim:
```lean
theorem tamagawa_divisor_bound
    (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k)
    (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 1 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) * (Δ : ℝ) ^ ((1 : ℝ) / (k : ℝ))
```
AND prove the immediate corollary: if `(Δ : ℝ) ≤ B ^ 12` with `0 < B`, then
`(∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤ ((2 * (k : ℝ)) ^ (2 ^ k)) * B ^ (12 / (k : ℝ))`!
*(Clean proof blueprint:
- For any prime `p` dividing `Δ` with `e = Δ.factorization p ≥ 1`, compare `c p / p ^ (e / k)` against `1`:
  - If `p ≥ 2 ^ k`: check `max 4 e ≤ p ^ (e / k)`! Wait: for `k = 1`, `p ≥ 2`, `4 ≤ 2^2` fails only at `p = 2, e = 1` (`4 / 2 = 2`) and `p = 3, e = 1` (`4 / 3`)! So split primes cleanly at `p ≤ 2 ^ k` vs `p > max 3 (2 ^ k)` (or `p ≥ 4` for `k = 1`, `p ≥ 2^k` for `k ≥ 2`)!
  - Let's verify the exact threshold in Python first! For `p ≥ max 4 (2 ^ k)` and ANY `e ≥ 1`:
    - If `e = 1`: `max 4 1 = 4`, wait `p ^ (1/k) ≥ (2^k)^(1/k) = 2`, NOT `4`!!
    - AHA! Check `e = 1` carefully! At `k = 2`, `p = 5`, `e = 1`: `max 4 1 = 4 > √5 ≈ 2.236`!!
    - **GOOD CATCH!!** For `e = 1`, `c p ≤ max 4 e` would allow `c p = 4` at EVERY prime `p ∣ Δ` with `e = 1`, giving `4^ω(Δ)` — wait: in `SzpiroConjectureSharp`, `c_p` is NOT `max 4 (v_p Δ)` for `v_p(Δ) = 1`! For multiplicative reduction (`I_n`, including `v_p(Δ) = 1`), `c_p = 1` or `2` or `n`, so when `v_p(Δ) = 1`, `c_p = 1`!! And `c_p = 4` ONLY happens for additive reduction (`I_n^*`, which requires `v_p(Δ) ≥ 6`) or `I_4` (`v_p(Δ) = 4`)!!
    - **CHECK THAT EXACT KODAIRA BOUND!** For EVERY elliptic curve over `ℚ_p`:
      - `I_0` (`v_p(Δ) = 0`): `c_p = 1`
      - `I_n` (`v_p(Δ) = n ≥ 1`): `c_p ≤ n = v_p(Δ)` (in particular `c_p = 1` when `v_p(Δ) = 1`!)
      - `II` (`v_p(Δ) ≥ 2`): `c_p = 1 ≤ v_p(Δ)`
      - `III` (`v_p(Δ) ≥ 3`): `c_p = 2 ≤ v_p(Δ)`
      - `IV` (`v_p(Δ) ≥ 4`): `c_p ≤ 3 ≤ v_p(Δ)`
      - `I_n^*` (`v_p(Δ) ≥ 6 + n`): `c_p ≤ 4 ≤ v_p(Δ)`
      - `IV^*, III^*, II^*` (`v_p(Δ) ≥ 8, 9, 10`): `c_p ≤ 3 ≤ v_p(Δ)`!
    - **SO THE TRUE KODAIRA BOUND IS SIMPLY `c_p ≤ max 1 (v_p Δ)` — i.e., `c_p ≤ v_p(Δ)` for EVERY bad prime `v_p(Δ) ≥ 1`!!**
    - CHECK `e / p^(e/k)` for `e ≥ 1`!
      - If `e = 1`: `1 / p^(1/k) ≤ 1` ALWAYS!
      - If `e ≥ 2` and `p ≥ 2 ^ k`: `p ^ (e / k) ≥ (2 ^ k) ^ (e / k) = 2 ^ e ≥ e` ALWAYS!!
      - If `p < 2 ^ k`: `e / p^(e/k) ≤ e / 2^(e/k) ≤ (k / (e_Euler * log 2)) < 2 * k` ALWAYS (since `2^(e/k) ≥ 1 + (e/k) * log 2` or simply `x ≤ 2 * 2^(x/2)`... wait: check `e ≤ (2 * k) * 2^(e / k)` for all `e ≥ 1, k ≥ 1`! Since `2^u ≥ u` for all real `u ≥ 0`, `2^(e/k) ≥ e/k`? Check `u = 1`: `2^1 = 2 ≥ 1`, `u = 0.5`: `2^0.5 = 1.414 ≥ 0.5`, in fact `2^u ≥ (e_Euler * ln 2) u > u` for ALL `u ≥ 0`, so `e / 2^(e/k) ≤ k < 2 * k`!!)!
      - AND there are at most `2 ^ k` primes `< 2 ^ k`!!
      - SO `∏_{p < 2^k} (e_p / p^(e_p/k)) ≤ (2 * k) ^ (2 ^ k)`!!
    - OH!! THAT'S LITERALLY WHY THE ARCHIVE CONSTANT IS `(2 * k) ^ (2 ^ k) * B ^ (12 / k)`!!)*

Prove BOTH:
- The **exact divisor theorem** under the true Kodaira bound `hc_le : ∀ p, p.Prime → c p ≤ max 1 (Δ.factorization p)` (`c p ≤ Δ.factorization p` whenever `Δ.factorization p ≥ 1`, `c p = 1` when `Δ.factorization p = 0`), **AND**
- A **negative control** proving that the naive `max 4 (v_p Δ)` hypothesis FAILS the bound at `k = 1` (or `k = 2`) for squarefree `Δ = ∏_{i=1}^M p_i`, confirming why `c_p ≤ v_p(Δ)` (specifically `c_p = 1` at `v_p(Δ) = 1`) is essential!

---

## Locked Target 4 — Repaired `E09-Joint` Sharp Wild-Prime GCD Maxima (`v_2(g) ≤ 21`, `v_3(g) ≤ 16`) & Exceptional-$j$ Tame Bound

Following Wave 7 (`W7-L1` + Carbon's cross-family audit), prove in Lean against unmodified `WeierstrassCurve ℤ`:
1. **Sharp wild-prime minimality obstructions & witnesses:**
   - Prove that for EVERY `W : WeierstrassCurve ℤ`, `¬ (2 ∣ W.c₄ ∧ ¬ 16 ∣ W.c₄)` (i.e. $v_2(c_4) \notin \{1, 2, 3\}$) and `(3 ∣ W.c₄ → 27 ∣ W.c₆)`!
   - Formalize the exact sharpness witnesses `W₂ : y² = x³ + 8x + 64` (achieving $v_2(\gcd(c_4^3, c_6^2)) = 21$, globally minimal!) and `W₃ : y² = x³ + 729x + 243` (achieving $v_3(\gcd(c_4^3, c_6^2)) = 16$, globally minimal!), AND prove the **global upper bounds** $v_2(\gcd(c_4^3, c_6^2)) \le 21$ and $v_3(\gcd(c_4^3, c_6^2)) \le 16$ for any `IsGloballyMinimal W` with `W.c₄ ≠ 0` and `W.c₆ ≠ 0` (using the exact `VariableChange` scaling $c_4' = u^{-4} c_4$, $c_6' = u^{-6} c_6$ to construct a smaller integral model whenever $v_2(c_4) \ge 8 \wedge v_2(c_6) \ge 12$, etc. — verify the exact case split at $p = 2, 3$ in Python first so there is zero missed case!!)!
2. **Repaired exceptional-$j$ bound ($j = 0, 1728$):**
   Prove that on the explicit globally minimal $j = 0$ family $W_p : y^2 = x^3 + p$ ($p \ge 5$ prime), `logMinDisc W_p ≤ 6 * logTameCond W_p` holds (fixing `W7-L1`'s refutation of `naiveCurveHeight W < 72`!), and prove the local tame inequality $D_v \le 10 < 12 = 6 f_v$ for all $j \in \{0, 1728\}$ at tame places $v \nmid 6$.

---

## Mandatory Lean `4.34.1` Discipline (Gate-A v3)

- Deliver the **entire** file `DirectArrow_R10_SzpiroSharp_And_Area_Tamagawa.lean` inside a **single closed** ```` ```lean ```` code block in your final response.
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`).
- **Lean `4.34.1` / Mathlib `d13f23b7` compatibility reminders:**
  - Use `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`.
  - Do NOT reference `SzpiroConjectureSharp.statement` or `SzpiroConjecture.statement` anywhere in any proof.
  - End with `#print axioms` on every public theorem (including `szpiroSharp_implies_szpiro`, `integrable_inv_norm_twoCubic`, `curveArea_pos_of_disc_ne_zero`, `faltingsHeightInt_le_elementary_unconditional`, `overRationals_conj1_implies_conj2`, `tamagawa_divisor_bound`).
- State honestly if no Lean compiler is present in your sandbox; verify every arithmetic identity, modular case split ($p = 2, 3$ minimal models), and prime-product inequality with exact Python code before writing the complete inline ```` ```lean ```` file.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`.
