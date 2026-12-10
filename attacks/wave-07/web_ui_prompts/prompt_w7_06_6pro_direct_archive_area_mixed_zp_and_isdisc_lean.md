# Wave 7 Batch 2 — `W7-06` (6 Pro): Direct Archive Lean `4.34.1` Bundle — Elementary `curveArea` Bound (`SzpiroConjectureSharp`), Literal `[H, Z] = 2Z` Mixed Shimura Datum (`ZilberPinkConjecture`), and `IsDisc`/`IsMarkedDisc` (`SharpMordellConjecture`)

You have the attached `statements_only.tar` containing the 41-file December 2026 Lean 4 arithmetic framework.

## Mission: ONE Clean, Self-Contained, Kernel-Verifiable `[lean-direct]` Lean `4.34.1` Module

Build ONE complete, warning-free, `sorry`-free Lean `4.34.1` + Mathlib `v4.34.1` module:
- **File name:** `DirectArrow_Wave7_Area_MixedZP_IsDisc.lean`
- **Imports:**
  ```lean
  import Mathlib
  import SzpiroConjectureSharp
  import ZilberPinkConjecture
  import SharpMordellConjecture
  ```
  *(Use bare module names — NO `statements_only.` prefix!)*
- **Options:**
  ```lean
  set_option autoImplicit false
  set_option relaxedAutoImplicit false
  set_option maxHeartbeats 1200000
  ```
  *(NEVER use `maxHeartbeats 0`!)*
- **Gate-A v3 Concrete-Type Contract (STRICT):**
  - Every target below MUST bind **directly** to the literal unmodified definitions in `SzpiroConjectureSharp`, `ZilberPinkConjecture`, and `SharpMordellConjecture` — **ZERO uncoupled proxy structures**!
  - **ZERO `sorry`**, **ZERO custom `axiom`**, **ZERO references to `*.statement` placeholder theorems**.
  - Any helper predicate you define MUST include both a concrete positive witness and a concrete negative witness in the same file.

---

## Exact Three `[lean-direct]` Targets to Prove

### Target 1 — Elementary 3-Line `curveArea` & `faltingsHeightInt` Bound on Unmodified `SzpiroConjectureSharp.lean` (No Modular Forms!)
Recall from `SzpiroConjectureSharp.lean` (lines 89–95):
```lean
def Corollaries.twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def Corollaries.curveArea (W : WeierstrassCurve ℂ) : ℝ :=
  2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

noncomputable def Corollaries.faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * Real.log (curveArea (W.map (Int.castRingHom ℂ)))
```
Prove directly against these literal unmodified definitions:
1. **`twoCubic_depressed_eq`:** For any `W : WeierstrassCurve ℂ` and `x : ℂ`, setting `z = x + W.b₂ / 12`, prove the exact identity
   ```lean
   SzpiroConjectureSharp.Corollaries.twoCubic W x =
     4 * z ^ 3 - (W.c₄ / 12) * z - (W.c₆ / 216)
   ```
   *(Check signs of `W.c₄ = W.b₂^2 - 24 * W.b₄` and `W.c₆ = -W.b₂^3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆` in Mathlib's `WeierstrassCurve`! Verify algebraically by expanding `(4 * (x + b₂/12)^3 - (b₂^2 - 24 b₄)/12 * (x + b₂/12) - (-b₂^3 + 36 b₂ b₄ - 216 b₆)/216)` = `4x^3 + b₂ x^2 + 2 b₄ x + b₆` — exact!)*
2. **`norm_twoCubic_le_on_disk`:** For any `W : WeierstrassCurve ℂ` and `X : ℝ` with `0 < X`, `‖W.c₄‖ ^ 3 ≤ X`, `‖W.c₆‖ ^ 2 ≤ X`, and `‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ)`, prove
   ```lean
   ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤ (4 + 1 / 12 + 1 / 216 : ℝ) * X ^ (1 / 2 : ℝ)
   ```
   (and hence `< 5 * X ^ (1 / 2 : ℝ)`!).
3. **`curveArea_ge_elementary` & `faltingsHeightInt_le_elementary`:**
   - First prove `Integrable (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)` for any `W : WeierstrassCurve ℂ` with `W.Δ ≠ 0` (Wait: note carefully whether `‖twoCubic W x‖⁻¹` is integrable near the three roots of the cubic `4z^3 - c₄ z / 12 - c₆ / 216`, which are simple when `W.Δ ≠ 0` since `disc(twoCubic) = 16 Δ ≠ 0`! Around each simple root `r`, `‖x - r‖⁻¹` is locally $L^1$ in $\mathbb{R}^2 \cong \mathbb{C}$ because $\int_0^\varepsilon r^{-1} \cdot r\, dr = \varepsilon < \infty$, AND at $\infty$ `‖twoCubic W x‖⁻¹ = O(‖x‖⁻³)` which is $L^1$ on `‖x‖ ≥ R` because $\int_R^\infty r^{-3} \cdot r\, dr = R^{-1} < \infty$!).
   - Using translation invariance of Lebesgue measure on `ℂ` (`integral_add_right_eq_self` / `Measure.addHaar_ball` giving volume `π * R^2` for `Metric.closedBall 0 R` in `ℂ`), restrict the integral of the nonnegative function `‖twoCubic W x‖⁻¹` to the closed disk `Metric.closedBall (-(W.b₂ / 12)) (X ^ (1 / 6 : ℝ))` to prove:
     ```lean
     (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) ≤ SzpiroConjectureSharp.Corollaries.curveArea W
     ```
     and since `2 * Real.pi / 5 > 1` (as `Real.pi > 3`), deduce
     ```lean
     X ^ (-(1 / 6 : ℝ)) < SzpiroConjectureSharp.Corollaries.curveArea W
     ```
     and for any `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and `X = max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))`,
     ```lean
     SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ (1 / 12 : ℝ) * Real.log X
     ```
   - *(Note: If proving global `Integrable` near the three simple roots in Mathlib takes significant polar-coordinate boilerplate, build that local $L^1$ lemma cleanly via `integral_comp_polarCoord` / `Complex.volume_preserving_equivRealProd` + `lintegral` lower bound, or prove BOTH the exact `lintegral` bound without integrability assumptions AND the full Bochner `Integrable` + `curveArea` theorem!)*

### Target 2 — Literal 2D Mixed Shimura Datum `[H, Z] = 2Z` (`u = ⊥`) on Unmodified `ZilberPinkConjecture.lean`
Recall from `ZilberPinkConjecture.lean` (lines 15–30, 162–308):
- `PureShimura.LieLattice 2`
- `MixedShimura.Datum 2`, `MixedShimura.Pure`, `MixedShimura.periodPoints`, `MixedShimura.hermitianDomain`, `MixedShimura.complexDimension`, `MixedShimura.IsFrame`, `MixedShimura.IsAut`, `MixedShimura.Arithmetic`, `MixedShimura.IsForm`, `MixedShimura.forms`, `MixedShimura.Special`
- `MixedShimuraBounds.HeightAtMost`, `MixedShimuraBounds.Small`, `MixedShimuraBounds.Index`, `MixedShimuraBounds.formsLe`, `MixedShimuraBounds.CutOutInWeight`, `MixedShimuraBounds.OptimalBound`.

Construct explicitly in Lean against these literal unmodified definitions:
1. **`solvable2Lattice : ZilberPinkConjecture.PureShimura.LieLattice 2`** with basis `e₀ = H`, `e₁ = Z` and bracket `[H, Z] = 2 Z` (check `alt` and `jac` directly by `decide`/`fin_cases`!).
2. **`solvable2Datum : ZilberPinkConjecture.MixedShimura.Datum 2`** with `L := solvable2Lattice`, `w := ![1, 0]`, `u := ⊥` ($\mathfrak{u} = 0$). Verify `deg`, `cen`, and `low` cleanly!
3. **Verify `periodPoints`, `hermitianDomain`, `complexDimension`, `IsFrame`, and `IsAut`:**
   - Show `Pure solvable2Datum 0` holds (`J = 0`), and characterize `MixedShimura.periodPoints solvable2Datum` explicitly as the 1D complex affine line `{ ![-(1/2 : ℂ), z] | z : ℂ }` (check exact sign in `((1 + ad s) * ...) *ᵥ (-I * J - w/2)`: `ad(s) *ᵥ (-w/2) = s₁ * (-2 * (-1/2)) Z = s₁ Z`!).
   - Show `μ₀ := ![-(1/2 : ℂ), 0] ∈ MixedShimura.periodPoints solvable2Datum`, `MixedShimura.hermitianDomain solvable2Datum μ₀ = MixedShimura.periodPoints solvable2Datum` (path-connected / convex!), and `MixedShimura.complexDimension solvable2Datum μ₀ = 1`!
   - Characterize `MixedShimura.IsAut solvable2Datum μ₀` and exhibit an explicit `Γ : Subgroup (GL (Fin 2) ℤ)` satisfying `MixedShimura.Arithmetic solvable2Datum μ₀ Γ` and `MixedShimuraBounds.Index solvable2Datum μ₀ Γ s` (as well as `MixedShimuraBounds.Small solvable2Datum s`)!
4. **Cutout Complexity & Uncountable Complex-Fibre Separation:**
   - Formalize the explicit characterization of `MixedShimura.IsForm` / `MixedShimuraBounds.formsLe` on `solvable2Datum` (exponential polynomials $\sum_{\chi \in s} c_\chi e^{2\pi i \chi_1 z}$ with bounded rational frequencies `HeightAtMost δ χ`!), and prove as much of Astra's linear bound (`C_s(δ) = 1 + s * δ` / degree bound on isolated zeros) and **uncountable complex-fibre evasion of countable `HeightAtMost` cutouts** (`Set.Uncountable` of points `μ(λ) = ![-(1/2 : ℂ), λ]` not cut out by any `F` with purely rational/integer coefficients) directly against the unmodified archive definitions!

### Target 3 — `IsDisc` $g = 0$ Vacuity & `IsMarkedDisc` Evaluation Constraint on Unmodified `SharpMordellConjecture.lean`
Directly against unmodified `SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc` and `IsMarkedDisc`:
1. **`isDisc_zero_third_clause` & `isDisc_zero_iff`:** Prove that at `g = 0`, the third clause of `IsDisc 0 v ι μ` is ALWAYS satisfied (by `f = 1 = ι 1`), so `IsDisc 0 v ι μ` reduces identically to `μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff`.
2. **`isMarkedDisc_zero_eval_bound` & `isMarkedDisc_collision_ineq`:** Prove directly from `IsMarkedDisc g χ v ι μ` that:
   - At `g = 0`, `IsMarkedDisc 0 χ v ι μ` STILL holds trivially via `c = Finsupp.single 1 1` (since `χ i 1 = 1` and `v 1 = 1`), so `IsMarkedDisc` is ALSO vacuous at `g = 0`!
   - At any `g ≥ 1` and `k ∈ Set.Icc (2 * g) (4 * g)`, if `v` is non-archimedean (`∀ x y, v (x + y) ≤ max (v x) (v y)`) and a basis element `a₀ : A` with `a₀.1.order = -(k : ℤ)` and `a₀.1.leadingCoeff = 1` generates the order-`k` component of a witness `c` (explicitly stated with concrete positive & negative witnesses in the same file!), prove the exact sharp valuation constraint linking `v μ ^ k` and `v (algebraMap F E (χ i a₀))`!

---

## Delivery Rules (Strict)
- Do **NOT** create `.zip` archives, do **NOT** rely on external downloads, and do **NOT** try to run `lake`/`elan`/`curl`.
- Provide a brief mathematical & Lean structure summary (including exact proof strategies for the `curveArea` integrability and `[H, Z] = 2Z` `IsForm` characterization), followed by **ONE single closed ```` ```lean ```` code block** containing the entire complete `DirectArrow_Wave7_Area_MixedZP_IsDisc.lean` file.
- Verify carefully in your head/sandbox that every Mathlib `v4.34.1` identifier, `open` scope, implicit argument, and `WeierstrassCurve` / `AbsoluteValue` / `LaurentSeries` / `MeasureTheory` lemma signature is exact and compiles with **0 errors and 0 warnings**.
