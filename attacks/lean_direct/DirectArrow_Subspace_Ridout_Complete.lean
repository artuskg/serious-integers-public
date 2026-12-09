import EffectiveSubspace
import EffectiveRidout

/-!
# Direct Arrow `R7`: `EffectiveSubspace.Statement → EffectiveRidout.Statement`

Complete proof of `EffectiveRidout.Statement` from `EffectiveSubspace.Statement` directly against
the unmodified `statements_only` modules in Lean `4.34.1` + Mathlib `v4.34.1`.

## Proof Architecture (Splitting-Field Fix for the One-Place Obstruction)
Given an irreducible polynomial `f ∈ ℤ[X]` of degree `d ≥ 2`, a real root `α` of `f`, a finite set
`S` of rational primes, and coprime integers `x ≠ 0`, `y > 0`, we pass to the splitting field
`L = (f.map (Int.castRingHom ℚ)).SplittingField` of degree `D = [L : ℚ] ≤ d!`:
1. **Conjugate alignment at all infinite places:** Since `p = f.map (Int.castRingHom ℚ)` splits in
   `L`, for every `w : InfinitePlace L` (both real and complex), `Splits.roots_map w.embedding`
   yields a root `β_w ∈ p.rootSet L` with `w.embedding β_w = (α : ℂ)`, so
   `w ((x : L) - β_w * (y : L)) = |(x : ℝ) - α * (y : ℝ)| = |α - x / y| * y`.
2. **Finite places over `S`:** Taking `T` to be all `FinitePlace L` lying over `S`, the
   ramification-inertia identity `∑_{q | l} e_q f_q = D` gives both
   `∏_{v ∈ T} v (z : L) = (∏_{l ∈ S} padicNorm l z) ^ D` and
   `∑_{v ∈ T} log (absNorm v) ≤ D * logSum S`.
3. **Discriminant and form-height bounds:** Scaling the roots in `L` by `a = f.leadingCoeff` gives
   algebraic integers `γ_r = a * r` of degree `≤ d` and house `≤ coefficientNorm f`. Their
   bounded-degree monomials span `L` over `ℚ` (via a stabilizer-subalgebra argument), yielding an
   integral `ℚ`-basis of `L` and the explicit bound
   `|discr L| ≤ (D * coefficientNorm f ^ (d ^ 2)) ^ (2 * D)`, while projective height invariance
   bounds `listHeight ≤ log (coefficientNorm f)`.
4. **Subspace contradiction:** Applying `EffectiveSubspace.Statement` with `r = 2`, `R = d + 2`,
   `n = 2 * t + 1` produces a nonzero orthogonal vector `z = c • ![-y, x]` whose projective height
   `log (max |x| y) ≥ log y` contradicts `144 * (1 + listHeight) < log y`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace DirectSubspaceRidout

open NumberField Polynomial Matrix Module
open EffectiveSubspace.Arithmetic.Roth.Subspace
open EffectiveRidout.Arithmetic.Roth
open scoped BigOperators

local instance (p : Polynomial ℚ) : NumberField p.SplittingField := {}

/-! ### Section 1: Elementary Weighted-Error and Annihilator Helpers -/

theorem weighted_normalized_error
    (X Y E P q : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hlower : 1 ≤ X * Y * P) (hweighted : E * P * Y ^ 2 ≤ q) :
    E * Y ≤ X * q := by
  have h₁ := mul_le_mul_of_nonneg_left hlower (mul_nonneg hE hY)
  have h₂ := mul_le_mul_of_nonneg_left hweighted hX
  nlinarith [h₁, h₂]

theorem weighted_ratio_bound
    (α x y P q : ℝ) (hy : 0 < y)
    (hlower : 1 ≤ |x| * y * P)
    (hweighted : |α - x / y| * P * y ^ 2 ≤ q) (hq : q ≤ 1 / 2) :
    |x| ≤ 2 * |α| * y := by
  have herror := weighted_normalized_error |x| y |α - x / y| P q
    (abs_nonneg x) hy.le (abs_nonneg _) hlower hweighted
  have htriangle₀ : |x / y| ≤ |α| + |α - x / y| := by
    calc
      |x / y| = |α + -(α - x / y)| := by congr 1; ring
      _ ≤ |α| + |-(α - x / y)| := abs_add_le _ _
      _ = |α| + |α - x / y| := by rw [abs_neg]
  have htriangle : |x| ≤ (|α| + |α - x / y|) * y := by
    apply (div_le_iff₀ hy).mp
    simpa only [abs_div, abs_of_pos hy] using htriangle₀
  have hhalf := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
  nlinarith [herror, htriangle, hhalf]

theorem weighted_height_bound
    (α x y P q C : ℝ) (hy : 0 < y) (hroot : |α| ≤ C)
    (hlower : 1 ≤ |x| * y * P)
    (hweighted : |α - x / y| * P * y ^ 2 ≤ q) (hq : q ≤ 1 / 2) :
    max |x| y ≤ 2 * (C + 1) * y := by
  have hx := weighted_ratio_bound α x y P q hy hlower hweighted hq
  have hrooty := mul_le_mul_of_nonneg_right hroot hy.le
  have hC : 0 ≤ C := (abs_nonneg α).trans hroot
  have hCy : 0 ≤ C * y := mul_nonneg hC hy.le
  apply max_le
  · nlinarith [hx, hrooty, hCy]
  · nlinarith [hx, hrooty, hCy]

theorem exponential_budget
    (ε logH logY : ℝ) (hε : 0 ≤ ε) (hH : logH ≤ 2 * logY) :
    Real.exp (-ε * logY - 2 * logH) ≤ Real.exp (-(2 + ε / 2) * logH) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hH hε
  nlinarith [h]

theorem doubled_parameter (t : ℕ) :
    (1 : ℝ) / (((2 * t + 1 : ℕ) : ℝ) + 1) = (1 / ((t : ℝ) + 1)) / 2 := by
  have hden : (((2 * t + 1 : ℕ) : ℝ) + 1) = ((t : ℝ) + 1) * 2 := by
    push_cast
    ring
  rw [hden, div_mul_eq_div_div]

theorem annihilator_scalar
    {K : Type*} [Field K] (x y : K) (z : Fin 2 → K)
    (hy : y ≠ 0) (hz : z ≠ 0) (hdot : z ⬝ᵥ ![x, y] = 0) :
    ∃ c : K, c ≠ 0 ∧ z = c • ![-y, x] := by
  have hdot' : z 0 * x + z 1 * y = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  have hz₀ : z 0 ≠ 0 := by
    intro hz₀
    have hz₁ : z 1 = 0 := by
      have h : z 1 * y = 0 := by simpa [hz₀] using hdot'
      exact (mul_eq_zero.mp h).resolve_right hy
    apply hz
    funext i
    fin_cases i
    · simpa using hz₀
    · simpa using hz₁
  refine ⟨-(z 0 / y), neg_ne_zero.mpr (div_ne_zero hz₀ hy), ?_⟩
  funext i
  fin_cases i
  · change z 0 = -(z 0 / y) * (-y)
    field_simp [hy]
  · change z 1 = -(z 0 / y) * x
    calc
      z 1 = (-(z 0 * x)) / y := by
        apply (eq_div_iff hy).mpr
        linear_combination hdot'
      _ = -(z 0 / y) * x := by ring

/-! ### Section 2: Polynomial Root Bounds, Splitting-Field Degree, and Discriminant -/

theorem coeff_sum_range_eq_coefficientNorm
    (f : Polynomial ℤ) (d : ℕ) (hfd : f.natDegree = d) :
    (∑ i ∈ Finset.range (d + 1), |(f.coeff i : ℝ)|) = coefficientNorm f := by
  classical
  unfold coefficientNorm
  symm
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    omega
  · intro i _ hi
    rw [Polynomial.mem_support_iff, not_not] at hi
    simp [hi]

theorem coefficientNorm_one_le
    (f : Polynomial ℤ) (hf0 : f ≠ 0) :
    (1 : ℝ) ≤ coefficientNorm f := by
  have hsum := coeff_sum_range_eq_coefficientNorm f f.natDegree rfl
  rw [← hsum, Finset.sum_range_succ]
  have hlead_ne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have h1 : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    exact_mod_cast Int.one_le_abs hlead_ne
  have hnn : 0 ≤ ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

theorem lead_abs_le_coefficientNorm
    (f : Polynomial ℤ) :
    |(f.leadingCoeff : ℝ)| ≤ coefficientNorm f := by
  have hsum := coeff_sum_range_eq_coefficientNorm f f.natDegree rfl
  rw [← hsum, Finset.sum_range_succ, Polynomial.leadingCoeff]
  have hnn : 0 ≤ ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

theorem root_lead_norm_le_coefficientNorm
    (f : Polynomial ℤ) (d : ℕ) (hd : 1 ≤ d) (hfd : f.natDegree = d) (hf0 : f ≠ 0)
    (z : ℂ) (hz : Polynomial.aeval z f = 0) :
    |(f.leadingCoeff : ℝ)| * ‖z‖ ≤ coefficientNorm f ∧ ‖z‖ ≤ coefficientNorm f := by
  have hlead_eq : f.leadingCoeff = f.coeff d := by rw [Polynomial.leadingCoeff, hfd]
  have hlead_ne : f.coeff d ≠ 0 := by
    rw [← hlead_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hone_le_lead : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
    exact_mod_cast Int.one_le_abs hlead_ne
  have hsum_eq := coeff_sum_range_eq_coefficientNorm f d hfd
  have hlead_le_norm : |(f.coeff d : ℝ)| ≤ coefficientNorm f := by
    rw [← hsum_eq, Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hmain : |(f.coeff d : ℝ)| * ‖z‖ ≤ coefficientNorm f := by
    by_cases hz1 : ‖z‖ ≤ 1
    · calc
        |(f.coeff d : ℝ)| * ‖z‖ ≤ |(f.coeff d : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
        _ = |(f.coeff d : ℝ)| := mul_one _
        _ ≤ coefficientNorm f := hlead_le_norm
    · have hz1' : 1 < ‖z‖ := lt_of_not_ge hz1
      have haeval : ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℂ) * z ^ i = 0 := by
        have h1 := hz
        rw [Polynomial.aeval_eq_sum_range, hfd] at h1
        simpa [Algebra.smul_def] using h1
      rw [Finset.sum_range_succ] at haeval
      have htop : (f.coeff d : ℂ) * z ^ d = - ∑ i ∈ Finset.range d, (f.coeff i : ℂ) * z ^ i := by
        linear_combination haeval
      have hnorm_top : |(f.coeff d : ℝ)| * ‖z‖ ^ d = ‖(f.coeff d : ℂ) * z ^ d‖ := by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
      have htri : ‖(f.coeff d : ℂ) * z ^ d‖ ≤
          ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| * ‖z‖ ^ i := by
        rw [htop, norm_neg]
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow, Complex.norm_intCast]
      have hpow_le : ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| * ‖z‖ ^ i ≤
          (∑ i ∈ Finset.range d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact pow_le_pow_right₀ hz1'.le (by omega)
      have hcoeff_sub : ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| ≤ coefficientNorm f := by
        rw [← hsum_eq, Finset.sum_range_succ]
        linarith [abs_nonneg (f.coeff d : ℝ)]
      have hzd : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
        conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
      have hzpos : 0 < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
      have hcomb : (|(f.coeff d : ℝ)| * ‖z‖) * ‖z‖ ^ (d - 1) ≤
          coefficientNorm f * ‖z‖ ^ (d - 1) := by
        calc
          (|(f.coeff d : ℝ)| * ‖z‖) * ‖z‖ ^ (d - 1) = |(f.coeff d : ℝ)| * ‖z‖ ^ d := by
            rw [mul_assoc, ← hzd]
          _ ≤ (∑ i ∈ Finset.range d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := by
            linarith [hnorm_top, htri, hpow_le]
          _ ≤ coefficientNorm f * ‖z‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hcoeff_sub hzpos.le
      exact le_of_mul_le_mul_right hcomb hzpos
  rw [hlead_eq]
  refine ⟨hmain, ?_⟩
  calc
    ‖z‖ = 1 * ‖z‖ := (one_mul _).symm
    _ ≤ |(f.coeff d : ℝ)| * ‖z‖ := mul_le_mul_of_nonneg_right hone_le_lead (norm_nonneg z)
    _ ≤ coefficientNorm f := hmain

theorem scaled_root_isIntegral_and_pow
    {L : Type*} [Field L] [CharZero L]
    (f : Polynomial ℤ) (d : ℕ) (hd : 1 ≤ d) (hfd : f.natDegree = d)
    (r : L) (hr : Polynomial.aeval r f = 0) :
    let a := f.leadingCoeff
    let γ := (a : L) * r
    IsIntegral ℤ γ ∧
      γ ^ d = - ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * γ ^ k := by
  intro a γ
  have ha_eq : a = f.coeff d := by dsimp [a]; rw [Polynomial.leadingCoeff, hfd]
  let g : Polynomial ℤ :=
    Polynomial.X ^ d +
      ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k
  have hg_coeff_gt : ∀ m : ℕ, d < m → g.coeff m = 0 := by
    intro m hm
    dsimp [g]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
      Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  have hg_coeff_d : g.coeff d = 1 := by
    dsimp [g]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
      Polynomial.finsetSum_coeff]
    suffices (∑ k ∈ Finset.range d,
        (Polynomial.C (f.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k).coeff d) = 0 by
      rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  have hg_deg_le : g.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_coeff_gt
  have hg_deg : g.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hg_deg_le (by rw [hg_coeff_d]; decide)
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_coeff_d]
  have haeval_f : ∑ k ∈ Finset.range (d + 1), (f.coeff k : L) * r ^ k = 0 := by
    have h1 := hr
    rw [Polynomial.aeval_eq_sum_range, hfd] at h1
    simpa [Algebra.smul_def] using h1
  have hg_aeval : Polynomial.aeval γ g = 0 := by
    dsimp [g]
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
    have hsum_rw :
        (∑ k ∈ Finset.range d,
          (Polynomial.aeval γ) (Polynomial.C (f.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k)) =
        ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * γ ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      simp
    rw [hsum_rw]
    have hfactor :
        γ ^ d + ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * γ ^ k =
          (a : L) ^ (d - 1) * (∑ k ∈ Finset.range (d + 1), (f.coeff k : L) * r ^ k) := by
      rw [Finset.sum_range_succ, mul_add, add_comm ((a : L) ^ (d - 1) * _) _]
      congr 1
      · have had : (a : L) ^ d = (a : L) ^ (d - 1) * (f.coeff d : L) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_add, pow_one]
          rw [ha_eq]
        dsimp [γ]
        rw [mul_pow, had]
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        dsimp [γ]
        rw [Int.cast_mul, Int.cast_pow, mul_pow]
        have hexp : (a : L) ^ (d - 1 - k) * (a : L) ^ k = (a : L) ^ (d - 1) := by
          rw [← pow_add, show d - 1 - k + k = d - 1 by omega]
        calc
          (f.coeff k : L) * (a : L) ^ (d - 1 - k) * ((a : L) ^ k * r ^ k)
              = ((a : L) ^ (d - 1 - k) * (a : L) ^ k) * ((f.coeff k : L) * r ^ k) := by ring
          _ = (a : L) ^ (d - 1) * ((f.coeff k : L) * r ^ k) := by rw [hexp]
    rw [hfactor, haeval_f, mul_zero]
  have hpow : γ ^ d = - ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * γ ^ k := by
    have h0 : γ ^ d + ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * γ ^ k = 0 := by
      have h1 := hg_aeval
      dsimp [g] at h1
      rw [map_add, map_pow, Polynomial.aeval_X, map_sum] at h1
      convert h1 using 2
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      simp
    linear_combination h0
  exact ⟨⟨g, hg_monic, hg_aeval⟩, hpow⟩

theorem complex_det_norm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (B : ℝ) (hB : 0 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ ((Fintype.card ι : ℝ) * B) ^ Fintype.card ι := by
  let D := Fintype.card ι
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i‖
        ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, B ^ D := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : ‖Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i‖ = ‖∏ i : ι, M (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hsign, norm_prod]
      calc
        (∏ i : ι, ‖M (σ i) i‖) ≤ ∏ _i : ι, B := by
          gcongr with i
          exact hM (σ i) i
        _ = B ^ D := by simp [D]
    _ = (D.factorial : ℝ) * B ^ D := by
      simp [D, Fintype.card_perm]
    _ ≤ (D : ℝ) ^ D * B ^ D := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB D)
      exact_mod_cast Nat.factorial_le_pow D
    _ = ((D : ℝ) * B) ^ D := (mul_pow _ _ _).symm

theorem splittingField_finrank_bounds
    (f : Polynomial ℤ) (d : ℕ) (hfd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    let p := f.map (Int.castRingHom ℚ)
    1 ≤ Module.finrank ℚ p.SplittingField ∧
      Module.finrank ℚ p.SplittingField ≤ d.factorial := by
  classical
  intro p
  let L := p.SplittingField
  have hp_deg : p.natDegree = d := by
    rw [← hfd]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hgal : Nat.card p.Gal = Module.finrank ℚ L :=
    Polynomial.Gal.card_of_separable hirr.separable
  let permHom : p.Gal →* Equiv.Perm (p.rootSet L) :=
    MulAction.toPermHom p.Gal (p.rootSet L)
  have hinj : Function.Injective permHom := by
    intro σ τ hστ
    apply Polynomial.Gal.ext
    intro r hr
    have h := Equiv.Perm.ext_iff.mp hστ ⟨r, hr⟩
    exact congrArg Subtype.val h
  have hcard_gal : Fintype.card p.Gal ≤ Fintype.card (Equiv.Perm (p.rootSet L)) :=
    Fintype.card_le_of_injective permHom hinj
  have hcard_roots : Fintype.card (p.rootSet L) ≤ d := by
    calc
      Fintype.card (p.rootSet L) = (p.aroots L).toFinset.card :=
        Fintype.card_coe (p.aroots L).toFinset
      _ ≤ Multiset.card (p.aroots L) := Multiset.toFinset_card_le _
      _ ≤ (p.map (algebraMap ℚ L)).natDegree := Polynomial.card_roots' _
      _ ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = d := hp_deg
  have hfact : Fintype.card (Equiv.Perm (p.rootSet L)) ≤ d.factorial := by
    rw [Fintype.card_perm]
    exact Nat.factorial_le hcard_roots
  refine ⟨hpos, ?_⟩
  rw [← hgal, Nat.card_eq_fintype_card]
  exact hcard_gal.trans hfact

theorem aeval_real_to_complex
    (f : Polynomial ℤ) (α : ℝ) (hα : Polynomial.aeval α f = 0) :
    Polynomial.aeval (α : ℂ) f = 0 := by
  have h1 : Complex.ofRealHom (Polynomial.aeval α f) = 0 := by rw [hα, map_zero]
  rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := by ext n; simp
  rw [hcomp]
  rfl

theorem exists_root_at_infinitePlace
    (f : Polynomial ℤ) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0) :
    let p := f.map (Int.castRingHom ℚ)
    ∀ w : InfinitePlace p.SplittingField,
      ∃ β ∈ p.rootSet p.SplittingField, w.embedding β = (α : ℂ) := by
  classical
  intro p w
  let L := p.SplittingField
  have hp0 : p ≠ 0 := hirr.ne_zero
  have hmap_eq : (p.map (algebraMap ℚ L)).map w.embedding = p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    simp
  have hsplits := (Polynomial.SplittingField.splits p).roots_map w.embedding
  rw [hmap_eq] at hsplits
  have hpC0 : p.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hp0
  have hrootC : Polynomial.IsRoot (p.map (algebraMap ℚ ℂ)) (α : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := by
      ext n; simp
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact aeval_real_to_complex f α hα
  have hmemC : (α : ℂ) ∈ (p.map (algebraMap ℚ ℂ)).roots :=
    (Polynomial.mem_roots hpC0).mpr hrootC
  rw [hsplits, Multiset.mem_map] at hmemC
  obtain ⟨β, hβ, hwβ⟩ := hmemC
  refine ⟨β, ?_, hwβ⟩
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
  exact hβ

theorem splittingField_discr_bound
    (f : Polynomial ℤ) (d : ℕ) (hd : 2 ≤ d) (hfd : f.natDegree = d) :
    let p := f.map (Int.castRingHom ℚ)
    let L := p.SplittingField
    let D := Module.finrank ℚ L
    |(NumberField.discr L : ℝ)| ≤ ((D : ℝ) * coefficientNorm f ^ (d ^ 2)) ^ (2 * D) := by
  classical
  intro p L D
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hfd
    omega
  have hp_deg : p.natDegree = d := by
    rw [← hfd]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hC1 : (1 : ℝ) ≤ coefficientNorm f := coefficientNorm_one_le f hf0
  let a : ℤ := f.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let rootsType := p.rootSet L
  have hcard_roots : Fintype.card rootsType ≤ d := by
    calc
      Fintype.card rootsType = (p.aroots L).toFinset.card :=
        Fintype.card_coe (p.aroots L).toFinset
      _ ≤ Multiset.card (p.aroots L) := Multiset.toFinset_card_le _
      _ ≤ (p.map (algebraMap ℚ L)).natDegree := Polynomial.card_roots' _
      _ ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = d := hp_deg
  let γ : rootsType → L := fun r => (a : L) * r.val
  have hroot_f : ∀ r : rootsType, Polynomial.aeval r.val f = 0 := by
    intro r
    have hrp : Polynomial.aeval r.val p = 0 := (Polynomial.mem_rootSet'.mp r.prop).2
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := by
      ext n; simp
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
    exact hrp
  have hγ_prop : ∀ r : rootsType,
      IsIntegral ℤ (γ r) ∧
        (γ r) ^ d = - ∑ k ∈ Finset.range d, ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * (γ r) ^ k :=
    fun r => scaled_root_isIntegral_and_pow f d (by omega) hfd r.val (hroot_f r)
  let monom : (rootsType → Fin d) → L := fun e => ∏ r : rootsType, (γ r) ^ (e r).val
  let M : Set L := Set.range monom
  let W : Submodule ℚ L := Submodule.span ℚ M
  have h1_mem_W : (1 : L) ∈ W := by
    apply Submodule.subset_span
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    simp [monom]
  have hmul_monom : ∀ (r₀ : rootsType) (e : rootsType → Fin d), γ r₀ * monom e ∈ W := by
    intro r₀ e
    have hsplit : monom e =
        (γ r₀) ^ (e r₀).val * ∏ r ∈ Finset.univ.erase r₀, (γ r) ^ (e r).val := by
      dsimp [monom]
      exact (Finset.mul_prod_erase Finset.univ (fun r => (γ r) ^ (e r).val) (Finset.mem_univ r₀)).symm
    rw [hsplit, ← mul_assoc, ← pow_succ']
    by_cases hlt : (e r₀).val + 1 < d
    · apply Submodule.subset_span
      refine ⟨Function.update e r₀ ⟨(e r₀).val + 1, hlt⟩, ?_⟩
      dsimp [monom]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      have hrne : r ≠ r₀ := Finset.ne_of_mem_erase hr
      simp [Function.update_of_ne hrne]
    · have heq : (e r₀).val + 1 = d := by omega
      rw [heq, (hγ_prop r₀).2, neg_mul, Finset.sum_mul]
      apply W.neg_mem
      apply W.sum_mem
      intro k hk
      rw [Finset.mem_range] at hk
      let c_k : ℚ := ((f.coeff k * a ^ (d - 1 - k) : ℤ) : ℚ)
      have hterm :
          ((f.coeff k * a ^ (d - 1 - k) : ℤ) : L) * (γ r₀) ^ k *
              (∏ r ∈ Finset.univ.erase r₀, (γ r) ^ (e r).val) =
            c_k • monom (Function.update e r₀ ⟨k, hk⟩) := by
        dsimp [c_k, monom]
        rw [Algebra.smul_def, map_intCast,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [Function.update_self]
        rw [mul_assoc]
        congr 2
        apply Finset.prod_congr rfl
        intro r hr
        have hrne : r ≠ r₀ := Finset.ne_of_mem_erase hr
        simp [Function.update_of_ne hrne]
      rw [hterm]
      exact W.smul_mem c_k (Submodule.subset_span ⟨_, rfl⟩)
  have hmul_W : ∀ (r₀ : rootsType) (w : L), w ∈ W → γ r₀ * w ∈ W := by
    intro r₀ w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨e, rfl⟩
      exact hmul_monom r₀ e
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact W.add_mem hx hy
    · intro q x _ hx
      rw [mul_smul_comm]
      exact W.smul_mem q hx
  let Stab : Subalgebra ℚ L :=
    { carrier := { x : L | ∀ w ∈ W, x * w ∈ W }
      mul_mem' := fun {x y} hx hy w hw => by rw [mul_assoc]; exact hx _ (hy w hw)
      one_mem' := fun w hw => by simpa using hw
      add_mem' := fun {x y} hx hy w hw => by rw [add_mul]; exact W.add_mem (hx w hw) (hy w hw)
      zero_mem' := fun w _ => by simp
      algebraMap_mem' := fun q w hw => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact W.smul_mem q hw }
  have hroots_in_Stab : (p.rootSet L : Set L) ⊆ (Stab : Set L) := by
    intro r hr
    have hγ_mem : γ ⟨r, hr⟩ ∈ Stab := fun w hw => hmul_W ⟨r, hr⟩ w hw
    have hr_eq : r = ((a : ℚ)⁻¹ : ℚ) • γ ⟨r, hr⟩ := by
      dsimp [γ]
      rw [Algebra.smul_def, map_inv₀, map_intCast, inv_mul_cancel_left₀]
      exact_mod_cast ha_ne
    rw [hr_eq]
    exact Stab.smul_mem hγ_mem _
  have hStab_top : Stab = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet p, Algebra.adjoin_le_iff]
    exact hroots_in_Stab
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxStab : x ∈ Stab := by rw [hStab_top]; trivial
    simpa using hxStab 1 h1_mem_W
  obtain ⟨s, hsM, hspan_s, hlin_s⟩ := exists_linearIndependent ℚ M
  have hfin_s : s.Finite := (Set.finite_range monom).subset hsM
  let _ : Fintype s := hfin_s.fintype
  let b : Module.Basis s ℚ L :=
    Module.Basis.mk hlin_s (by rw [Subtype.range_coe, hspan_s]; change ⊤ ≤ W; rw [hW_top])
  let b₀ := NumberField.RingOfIntegers.basis L
  let ι₀ := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let e_idx : s ≃ ι₀ := b.indexEquiv (NumberField.integralBasis L)
  let b' : Module.Basis ι₀ ℚ L := b.reindex e_idx
  have hb'_mem : ∀ j : ι₀, b' j ∈ M := by
    intro j
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hsM (e_idx.symm j).prop
  have hb'_int : ∀ j : ι₀, IsIntegral ℤ (b' j) := by
    intro j
    obtain ⟨e, he⟩ := hb'_mem j
    rw [← he]
    exact Finset.prod_induction _ (IsIntegral ℤ) (fun _ _ => IsIntegral.mul) isIntegral_one
      (fun r _ => (hγ_prop r).1.pow _)
  let B : ℝ := coefficientNorm f ^ (d ^ 2)
  have hB_pos : 0 ≤ B := by positivity
  have hb'_norm : ∀ (j : ι₀) (φ : L →+* ℂ), ‖φ (b' j)‖ ≤ B := by
    intro j φ
    obtain ⟨e, he⟩ := hb'_mem j
    rw [← he]
    dsimp [monom]
    rw [map_prod, norm_prod]
    calc
      (∏ r : rootsType, ‖φ ((γ r) ^ (e r).val)‖)
          ≤ ∏ _r : rootsType, coefficientNorm f ^ d := by
        gcongr with r
        rw [map_pow, norm_pow]
        have haeval_C : Polynomial.aeval (φ r.val) f = 0 := by
          have h1 : φ (Polynomial.aeval r.val f) = 0 := by rw [hroot_f r, map_zero]
          rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
          congr 1
          ext n; simp
        have hγ_norm : ‖φ (γ r)‖ ≤ coefficientNorm f := by
          dsimp [γ, a]
          rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
          exact (root_lead_norm_le_coefficientNorm f d (by omega) hfd hf0 (φ r.val) haeval_C).1
        calc
          ‖φ (γ r)‖ ^ (e r).val ≤ coefficientNorm f ^ (e r).val :=
            pow_le_pow_left₀ (norm_nonneg _) hγ_norm _
          _ ≤ coefficientNorm f ^ d :=
            pow_le_pow_right₀ hC1 (e r).isLt.le
      _ = coefficientNorm f ^ (Fintype.card rootsType * d) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm d _]
      _ ≤ B := by
        dsimp [B]
        rw [sq]
        exact pow_le_pow_right₀ hC1 (Nat.mul_le_mul_right d hcard_roots)
  let c : ι₀ → 𝓞 L := fun j => ⟨b' j, hb'_int j⟩
  let P : Matrix ι₀ ι₀ ℤ := fun k j => b₀.repr (c j) k
  let Q : Matrix ι₀ ι₀ ℚ := P.map (algebraMap ℤ ℚ)
  have hvecMul : (⇑(NumberField.integralBasis L) ᵥ* Q.map (algebraMap ℚ L)) = ⇑b' := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Q, P]
    have hrepr := b₀.sum_repr (c j)
    have hcoe : (algebraMap (𝓞 L) L) (∑ k : ι₀, b₀.repr (c j) k • b₀ k) = b' j :=
      congrArg (algebraMap (𝓞 L) L) hrepr
    change (∑ k : ι₀, (NumberField.integralBasis L k) * (algebraMap ℚ L (algebraMap ℤ ℚ (b₀.repr (c j) k)))) = b' j
    rw [← hcoe, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hib : NumberField.integralBasis L k = algebraMap (𝓞 L) L (b₀ k) := by
      simp [NumberField.integralBasis_apply, b₀]
    rw [hib, zsmul_eq_mul, map_mul, map_intCast]
    have hcast : (algebraMap ℚ L) ((algebraMap ℤ ℚ) ((b₀.repr (c j)) k)) =
        (((b₀.repr (c j)) k : ℤ) : L) := by simp
    rw [hcast, mul_comm]
  have hdiscr_Q : Algebra.discr ℚ b' = Q.det ^ 2 * (NumberField.discr L : ℚ) := by
    rw [← hvecMul, Algebra.discr_of_matrix_vecMul, NumberField.coe_discr]
  have hQdet_int : Q.det = (P.det : ℚ) := by
    dsimp [Q]
    exact (RingHom.map_det (algebraMap ℤ ℚ) P).symm
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    have hb'_ne : Algebra.discr ℚ b' ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b'
    rw [hdiscr_Q, hQdet_int, h0, Int.cast_zero, zero_pow (by decide), zero_mul] at hb'_ne
    exact hb'_ne rfl
  have hPdet_ge : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(P.det : ℝ)| := by exact_mod_cast Int.one_le_abs hPdet_ne
    nlinarith [sq_abs (P.det : ℝ)]
  have hdiscr_le_b' : |(NumberField.discr L : ℝ)| ≤ |((Algebra.discr ℚ b' : ℚ) : ℝ)| := by
    rw [hdiscr_Q, hQdet_int, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_intCast,
      abs_mul, abs_sq]
    calc
      |(NumberField.discr L : ℝ)| = 1 * |(NumberField.discr L : ℝ)| := (one_mul _).symm
      _ ≤ (P.det : ℝ) ^ 2 * |(NumberField.discr L : ℝ)| :=
        mul_le_mul_of_nonneg_right hPdet_ge (abs_nonneg _)
  have hcard_ι₀ : Fintype.card ι₀ = D := by
    dsimp [D]
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis L)]
  have hcard_emb : Fintype.card (L →ₐ[ℚ] ℂ) = Fintype.card ι₀ := by
    rw [AlgHom.card ℚ L ℂ, hcard_ι₀]
  let e_emb : ι₀ ≃ (L →ₐ[ℚ] ℂ) := (Fintype.equivOfCardEq hcard_emb).symm
  have hdiscr_C := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (⇑b') e_emb
  let M_emb := Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b') e_emb
  have hnorm_C : |((Algebra.discr ℚ b' : ℚ) : ℝ)| = ‖M_emb.det‖ ^ 2 := by
    have h1 := congrArg (‖·‖) hdiscr_C
    have hlhs : ‖algebraMap ℚ ℂ (Algebra.discr ℚ b')‖ = |((Algebra.discr ℚ b' : ℚ) : ℝ)| := by
      rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, ← Complex.ofReal_ratCast,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, norm_pow] at h1
    exact h1
  have hM_entry : ∀ j k : ι₀, ‖M_emb j k‖ ≤ B := by
    intro j k
    dsimp [M_emb, Algebra.embeddingsMatrixReindex]
    exact hb'_norm j (e_emb k).toRingHom
  have hdet_le : ‖M_emb.det‖ ≤ ((D : ℝ) * B) ^ D := by
    rw [← hcard_ι₀]
    exact complex_det_norm_le M_emb B hB_pos hM_entry
  calc
    |(NumberField.discr L : ℝ)| ≤ |((Algebra.discr ℚ b' : ℚ) : ℝ)| := hdiscr_le_b'
    _ = ‖M_emb.det‖ ^ 2 := hnorm_C
    _ ≤ (((D : ℝ) * B) ^ D) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg M_emb.det, pow_nonneg (mul_nonneg (Nat.cast_nonneg D) hB_pos) D]) hdet_le
    _ = ((D : ℝ) * B) ^ (2 * D) := by rw [← pow_mul, mul_comm D 2]

theorem splittingField_log_discr_le
    (f : Polynomial ℤ) (d : ℕ) (hd : 2 ≤ d) (hfd : f.natDegree = d)
    (hf0 : f ≠ 0) :
    let p := f.map (Int.castRingHom ℚ)
    let L := p.SplittingField
    let D := Module.finrank ℚ L
    0 ≤ Real.log |(NumberField.discr L : ℝ)| ∧
      Real.log |(NumberField.discr L : ℝ)| ≤
        2 * (D : ℝ) ^ 2 + 2 * (D : ℝ) * (d ^ 2 : ℝ) * Real.log (coefficientNorm f) := by
  intro p L D
  have hD_pos : 0 < D := Module.finrank_pos
  have hD_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hC_pos : (0 : ℝ) < coefficientNorm f :=
    lt_of_lt_of_le zero_lt_one (coefficientNorm_one_le f hf0)
  have hdiscr_one : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero L)
  have hdiscr_pos : (0 : ℝ) < |(NumberField.discr L : ℝ)| :=
    lt_of_lt_of_le zero_lt_one hdiscr_one
  have hbound := splittingField_discr_bound f d hd hfd
  have hlog_le := Real.log_le_log hdiscr_pos hbound
  rw [Real.log_pow, Real.log_mul hD_real.ne' (pow_pos hC_pos _).ne', Real.log_pow] at hlog_le
  have hlogD : Real.log (D : ℝ) ≤ (D : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hD_real
    linarith
  refine ⟨Real.log_nonneg hdiscr_one, ?_⟩
  have hmulD : (2 * D : ℕ) * Real.log (D : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
    push_cast
    nlinarith [hlogD, hD_real]
  push_cast at hlog_le ⊢
  nlinarith [hlog_le, hlogD, hD_real]

/-! ### Section 3: Finite Places of `L` Lying Over `S` and `p`-adic Norm Identities -/

theorem finrank_ringOfIntegers_over_rat_integers
    (L : Type) [Field L] [NumberField L] :
    Module.finrank (𝓞 ℚ) (𝓞 L) = Module.finrank ℚ L := by
  classical
  let bZ := NumberField.RingOfIntegers.basis L
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hsmul : ∀ (r : 𝓞 ℚ) (x : 𝓞 L), r • x = (e r) • x := by
    intro r x
    have hr : r = (e r : 𝓞 ℚ) := e.injective (by simp)
    conv_lhs => rw [hr]
    rw [Algebra.smul_def, map_intCast, ← zsmul_eq_mul]
  have hlin : LinearIndependent (𝓞 ℚ) bZ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgZ : ∑ j, e (g j) • bZ j = 0 := by
      simpa only [hsmul] using hg
    have hiZ : e (g i) = 0 :=
      Fintype.linearIndependent_iff.mp bZ.linearIndependent (fun j => e (g j)) hgZ i
    exact e.injective (by simpa using hiZ)
  have hspan : ⊤ ≤ Submodule.span (𝓞 ℚ) (Set.range bZ) := by
    intro x _
    rw [← bZ.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    have h1 : (bZ.repr x i) • bZ i = (e.symm (bZ.repr x i)) • bZ i := by
      rw [hsmul, e.apply_symm_apply]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bOQ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) (𝓞 ℚ) (𝓞 L) :=
    Module.Basis.mk hlin hspan
  rw [Module.finrank_eq_card_basis bOQ, ← Module.finrank_eq_card_basis bZ,
    NumberField.RingOfIntegers.rank L]

def ratPrimeSpectrum (l : ℕ) (hl : l.Prime) : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span ({(l : 𝓞 ℚ)} : Set (𝓞 ℚ))
  isPrime := by
    let e : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
    have hZ0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hZprime : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hspanZ : (Ideal.span ({(l : ℤ)} : Set ℤ)).IsPrime :=
      (Ideal.span_singleton_prime hZ0).mpr hZprime
    have hmap : Ideal.map e.toRingHom (Ideal.span ({(l : ℤ)} : Set ℤ)) =
        Ideal.span ({(l : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe]
      simp
    rw [← hmap]
    exact Ideal.map_isPrime_of_equiv e
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hl.ne_zero

theorem ratPrimeSpectrum_absNorm (l : ℕ) (hl : l.Prime) :
    Ideal.absNorm (ratPrimeSpectrum l hl).asIdeal = l := by
  dsimp [ratPrimeSpectrum]
  have hr : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
  rw [Ideal.absNorm_span_natCast, hr, pow_one]

def ratPrimePlace (l : ℕ) (hl : l.Prime) : FinitePlace ℚ :=
  FinitePlace.equivHeightOneSpectrum.symm (ratPrimeSpectrum l hl)

theorem ratPrimePlace_mem_iff_dvd (l : ℕ) (hl : l.Prime) (m : ℕ) :
    (m : 𝓞 ℚ) ∈ (ratPrimeSpectrum l hl).asIdeal ↔ l ∣ m := by
  dsimp [ratPrimeSpectrum]
  rw [Ideal.mem_span_singleton]
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  constructor
  · rintro ⟨k, hk⟩
    have hkZ := congrArg e hk
    simp only [map_natCast, map_mul] at hkZ
    have hdvdZ : (l : ℤ) ∣ (m : ℤ) := ⟨e k, hkZ⟩
    exact Int.natCast_dvd_natCast.mp hdvdZ
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by push_cast; rfl⟩

theorem rat_infinite_prod_eq (f : InfinitePlace ℚ → ℝ) :
    (∏ w : InfinitePlace ℚ, f w) = f Rat.infinitePlace := by
  classical
  have hu : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim w Rat.infinitePlace
  rw [hu, Finset.prod_singleton]

theorem ratPrimePlace_apply_int (l : ℕ) (hl : l.Prime) (z : ℤ) :
    ratPrimePlace l hl (z : ℚ) = ((padicNorm l (z : ℚ) : ℚ) : ℝ) := by
  have : Fact l.Prime := ⟨hl⟩
  suffices hnat : ∀ n : ℕ, ratPrimePlace l hl (n : ℚ) = ((padicNorm l (n : ℚ) : ℚ) : ℝ) by
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simpa using hnat n
    · simp only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg]
      exact hnat n
  intro n
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
      have : Fact q.Prime := ⟨hq⟩
      by_cases hql : l = q
      · subst hql
        rw [padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast]
        have hlQ : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
        have hpf := NumberField.prod_abs_eq_one (K := ℚ) hlQ
        have hinf : (∏ w : InfinitePlace ℚ, w (l : ℚ) ^ w.mult) = (l : ℝ) := by
          rw [rat_infinite_prod_eq, Rat.isReal_infinitePlace.mult_eq_one, pow_one,
            InfinitePlace.map_natCast]
        have hfin : (∏ᶠ v : FinitePlace ℚ, v (l : ℚ)) = ratPrimePlace l hl (l : ℚ) := by
          apply finprod_eq_single _
          intro v hv
          have hnotMem : (l : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
            intro hmem
            apply hv
            have hle : (ratPrimeSpectrum l hl).asIdeal ≤ v.maximalIdeal.asIdeal := by
              dsimp [ratPrimeSpectrum]
              rw [Ideal.span_singleton_le_iff_mem]
              exact hmem
            have heq_ideal : (ratPrimeSpectrum l hl).asIdeal = v.maximalIdeal.asIdeal :=
              ((ratPrimeSpectrum l hl).isMaximal).eq_of_le v.maximalIdeal.isPrime.ne_top hle
            have heq_spec : ratPrimeSpectrum l hl = v.maximalIdeal :=
              IsDedekindDomain.HeightOneSpectrum.ext heq_ideal
            dsimp [ratPrimePlace]
            rw [heq_spec]
            exact (FinitePlace.mk_maximalIdeal v).symm
          have h1 := (FinitePlace.norm_eq_one_iff_notMem ℚ v.maximalIdeal (l : 𝓞 ℚ)).mpr hnotMem
          rw [map_natCast, FinitePlace.norm_embedding_eq] at h1
          exact h1
        rw [hinf, hfin] at hpf
        exact eq_inv_of_mul_eq_one_right hpf
      · rw [padicNorm.padicNorm_of_prime_of_ne hql, Rat.cast_one]
        have hnotMem : (q : 𝓞 ℚ) ∉ (ratPrimeSpectrum l hl).asIdeal := by
          rw [ratPrimePlace_mem_iff_dvd l hl q, Nat.dvd_prime hq]
          rintro (h1 | h2)
          · exact hl.ne_one h1
          · exact hql h2
        have h1 :=
          (FinitePlace.norm_eq_one_iff_notMem ℚ (ratPrimeSpectrum l hl) (q : 𝓞 ℚ)).mpr hnotMem
        rw [map_natCast] at h1
        exact h1
  | mul a b ha hb =>
      simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]

def specOfPrimeOver (L : Type) [Field L] [NumberField L] (l : ℕ) (hl : l.Prime)
    (q : (ratPrimeSpectrum l hl).asIdeal.primesOver (𝓞 L)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 L) where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    intro hbot
    have hover : (ratPrimeSpectrum l hl).asIdeal =
        Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 L)) q.1 := q.2.2.over
    have hmem : (l : 𝓞 ℚ) ∈ (ratPrimeSpectrum l hl).asIdeal := by
      dsimp [ratPrimeSpectrum]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hover, hbot, Ideal.mem_comap, Ideal.mem_bot, map_natCast] at hmem
    have hl0 : l = 0 := Nat.cast_eq_zero.mp hmem
    exact hl.ne_zero hl0

def placeOfPrimeOver (L : Type) [Field L] [NumberField L] (l : ℕ) (hl : l.Prime)
    (q : (ratPrimeSpectrum l hl).asIdeal.primesOver (𝓞 L)) : FinitePlace L :=
  FinitePlace.equivHeightOneSpectrum.symm (specOfPrimeOver L l hl q)

theorem placeOfPrimeOver_injective (L : Type) [Field L] [NumberField L] (l : ℕ) (hl : l.Prime) :
    Function.Injective (placeOfPrimeOver L l hl) := by
  intro q₁ q₂ h
  have h1 : specOfPrimeOver L l hl q₁ = specOfPrimeOver L l hl q₂ :=
    FinitePlace.equivHeightOneSpectrum.symm.injective h
  have h2 : q₁.1 = q₂.1 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h1
  exact Subtype.ext h2

def placesOverPrime (L : Type) [Field L] [NumberField L] (l : ℕ) (hl : l.Prime) :
    Finset (FinitePlace L) := by
  classical
  have : (ratPrimeSpectrum l hl).asIdeal.IsPrime := (ratPrimeSpectrum l hl).isPrime
  have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) := Algebra.IsIntegral.of_finite (𝓞 ℚ) (𝓞 L)
  let _ : Fintype ((ratPrimeSpectrum l hl).asIdeal.primesOver (𝓞 L)) :=
    (IsDedekindDomain.primesOver_finite (ratPrimeSpectrum l hl).asIdeal (𝓞 L)).fintype
  exact Finset.univ.image (placeOfPrimeOver L l hl)

def placesOverS (L : Type) [Field L] [NumberField L]
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) : Finset (FinitePlace L) := by
  classical
  exact S.attach.biUnion (fun l => placesOverPrime L l.1 (hS l.1 l.2))

theorem placesOverPrime_disjoint (L : Type) [Field L] [NumberField L]
    {l₁ l₂ : ℕ} (hl₁ : l₁.Prime) (hl₂ : l₂.Prime) (hne : l₁ ≠ l₂) :
    Disjoint (placesOverPrime L l₁ hl₁) (placesOverPrime L l₂ hl₂) := by
  classical
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  dsimp [placesOverPrime] at hw₁ hw₂
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hw₁
  obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hw₂
  have hspec : specOfPrimeOver L l₂ hl₂ q₂ = specOfPrimeOver L l₁ hl₁ q₁ :=
    FinitePlace.equivHeightOneSpectrum.symm.injective hq₂
  have hideal : q₂.1 = q₁.1 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hspec
  have ho₁ : (ratPrimeSpectrum l₁ hl₁).asIdeal =
      Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 L)) q₁.1 := q₁.2.2.over
  have ho₂ : (ratPrimeSpectrum l₂ hl₂).asIdeal =
      Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 L)) q₂.1 := q₂.2.2.over
  have heq : (ratPrimeSpectrum l₁ hl₁).asIdeal = (ratPrimeSpectrum l₂ hl₂).asIdeal := by
    rw [ho₁, ho₂, hideal]
  have hnorm := congrArg Ideal.absNorm heq
  rw [ratPrimeSpectrum_absNorm l₁ hl₁, ratPrimeSpectrum_absNorm l₂ hl₂] at hnorm
  exact hne hnorm

theorem prod_placesOverS_int (L : Type) [Field L] [NumberField L]
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (z : ℤ) :
    (∏ w ∈ placesOverS L S hS, w (z : L)) =
      (∏ l ∈ S, ((padicNorm l (z : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ L := by
  classical
  dsimp [placesOverS]
  rw [Finset.prod_biUnion]
  · conv_rhs => rw [← Finset.prod_attach S, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro l _
    have hl : l.1.Prime := hS l.1 l.2
    have : (ratPrimeSpectrum l.1 hl).asIdeal.IsPrime := (ratPrimeSpectrum l.1 hl).isPrime
    have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) := Algebra.IsIntegral.of_finite (𝓞 ℚ) (𝓞 L)
    let _ : Fintype ((ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L)) :=
      (IsDedekindDomain.primesOver_finite (ratPrimeSpectrum l.1 hl).asIdeal (𝓞 L)).fintype
    dsimp [placesOverPrime]
    rw [Finset.prod_image (fun q₁ _ q₂ _ h => placeOfPrimeOver_injective L l.1 hl h)]
    have hlocal : ∀ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
        placeOfPrimeOver L l.1 hl q (z : L) =
          ratPrimePlace l.1 hl (z : ℚ) ^
            (q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ)) := by
      intro q
      have : (specOfPrimeOver L l.1 hl q).asIdeal.LiesOver (ratPrimeSpectrum l.1 hl).asIdeal :=
        q.2.2
      have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
        (ratPrimeSpectrum l.1 hl) (specOfPrimeOver L l.1 hl q) (z : ℚ)
      simpa [placeOfPrimeOver, ratPrimePlace, specOfPrimeOver] using h
    calc
      (∏ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L), placeOfPrimeOver L l.1 hl q (z : L))
          = ∏ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
              ratPrimePlace l.1 hl (z : ℚ) ^
                (q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ)) := by
        apply Finset.prod_congr rfl
        intro q _
        exact hlocal q
      _ = ratPrimePlace l.1 hl (z : ℚ) ^
            (∑ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
              q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ)) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ = ratPrimePlace l.1 hl (z : ℚ) ^ Module.finrank ℚ L := by
        rw [Ideal.sum_ramification_inertia_eq_finrank (ratPrimeSpectrum l.1 hl).asIdeal (𝓞 L),
          finrank_ringOfIntegers_over_rat_integers L]
      _ = ((padicNorm l.1 (z : ℚ) : ℚ) : ℝ) ^ Module.finrank ℚ L := by
        rw [ratPrimePlace_apply_int l.1 hl z]
  · intro l₁ _ l₂ _ hne
    exact placesOverPrime_disjoint L (hS l₁.1 l₁.2) (hS l₂.1 l₂.2) (fun h => hne (Subtype.ext h))

theorem sum_log_absNorm_placesOverS_le (L : Type) [Field L] [NumberField L]
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    (∑ w ∈ placesOverS L S hS, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      (Module.finrank ℚ L : ℝ) * logSum S := by
  classical
  dsimp [placesOverS, logSum]
  rw [Finset.sum_biUnion, ← Finset.sum_attach S, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro l _
    have hl : l.1.Prime := hS l.1 l.2
    have : (ratPrimeSpectrum l.1 hl).asIdeal.IsPrime := (ratPrimeSpectrum l.1 hl).isPrime
    have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) := Algebra.IsIntegral.of_finite (𝓞 ℚ) (𝓞 L)
    let _ : Fintype ((ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L)) :=
      (IsDedekindDomain.primesOver_finite (ratPrimeSpectrum l.1 hl).asIdeal (𝓞 L)).fintype
    dsimp [placesOverPrime]
    rw [Finset.sum_image (fun q₁ _ q₂ _ h => placeOfPrimeOver_injective L l.1 hl h)]
    have hterm : ∀ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
        Real.log (Ideal.absNorm (placeOfPrimeOver L l.1 hl q).maximalIdeal.asIdeal) =
          (q.1.inertiaDeg (𝓞 ℚ) : ℝ) * Real.log (l.1 : ℝ) := by
      intro q
      have : q.1.IsPrime := q.2.1
      have : q.1.LiesOver (ratPrimeSpectrum l.1 hl).asIdeal := q.2.2
      have hmax : (placeOfPrimeOver L l.1 hl q).maximalIdeal = specOfPrimeOver L l.1 hl q :=
        FinitePlace.maximalIdeal_mk (specOfPrimeOver L l.1 hl q)
      rw [hmax]
      change Real.log (Ideal.absNorm q.1) = _
      have hpow := Ideal.absNorm_pow_inertiaDeg (ratPrimeSpectrum l.1 hl).asIdeal q.1
      rw [ratPrimeSpectrum_absNorm l.1 hl] at hpow
      rw [← hpow, Nat.cast_pow, Real.log_pow]
    calc
      (∑ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
          Real.log (Ideal.absNorm (placeOfPrimeOver L l.1 hl q).maximalIdeal.asIdeal))
          = ∑ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
              (q.1.inertiaDeg (𝓞 ℚ) : ℝ) * Real.log (l.1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro q _
        exact hterm q
      _ = (∑ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L),
            (q.1.inertiaDeg (𝓞 ℚ) : ℝ)) * Real.log (l.1 : ℝ) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (l.1 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hl.one_le))
        have hsum_nat :
            (∑ q : (ratPrimeSpectrum l.1 hl).asIdeal.primesOver (𝓞 L), q.1.inertiaDeg (𝓞 ℚ)) ≤
              Module.finrank ℚ L := by
          rw [← finrank_ringOfIntegers_over_rat_integers L,
            ← Ideal.sum_ramification_inertia_eq_finrank (ratPrimeSpectrum l.1 hl).asIdeal (𝓞 L)]
          apply Finset.sum_le_sum
          intro q _
          have : q.1.IsPrime := q.2.1
          have : q.1.LiesOver (ratPrimeSpectrum l.1 hl).asIdeal := q.2.2
          have he_pos : 1 ≤ q.1.ramificationIdx (𝓞 ℚ) :=
            (specOfPrimeOver L l.1 hl q).asIdeal.ramificationIdx_pos (𝓞 ℚ)
          calc
            q.1.inertiaDeg (𝓞 ℚ) = 1 * q.1.inertiaDeg (𝓞 ℚ) := (one_mul _).symm
            _ ≤ q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ) :=
              Nat.mul_le_mul_right _ he_pos
        exact_mod_cast hsum_nat
  · intro l₁ _ l₂ _ hne
    exact placesOverPrime_disjoint L (hS l₁.1 l₁.2) (hS l₂.1 l₂.2) (fun h => hne (Subtype.ext h))

theorem one_le_abs_mul_padic_prod
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (z : ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ |(z : ℝ)| * ∏ l ∈ S, ((padicNorm l (z : ℚ) : ℚ) : ℝ) := by
  classical
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) hzQ
  have hinf : (∏ w : InfinitePlace ℚ, w (z : ℚ) ^ w.mult) = |(z : ℝ)| := by
    rw [rat_infinite_prod_eq, Rat.isReal_infinitePlace.mult_eq_one, pow_one,
      InfinitePlace.map_intCast, Int.norm_eq_abs]
  rw [hinf] at hpf
  let imgS : Finset (FinitePlace ℚ) :=
    S.attach.image (fun l => ratPrimePlace l.1 (hS l.1 l.2))
  have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach,
      ratPrimePlace a.1 (hS a.1 a.2) = ratPrimePlace b.1 (hS b.1 b.2) → a = b := by
    intro a _ b _ hab
    have hspec : ratPrimeSpectrum a.1 (hS a.1 a.2) = ratPrimeSpectrum b.1 (hS b.1 b.2) :=
      FinitePlace.equivHeightOneSpectrum.symm.injective hab
    have hnorm := congrArg (fun P => Ideal.absNorm P.asIdeal) hspec
    rw [ratPrimeSpectrum_absNorm, ratPrimeSpectrum_absNorm] at hnorm
    exact Subtype.ext hnorm
  have hprod_img : (∏ v ∈ imgS, v (z : ℚ)) = ∏ l ∈ S, ((padicNorm l (z : ℚ) : ℚ) : ℝ) := by
    dsimp [imgS]
    rw [Finset.prod_image hinj]
    conv_rhs => rw [← Finset.prod_attach S]
    apply Finset.prod_congr rfl
    intro l _
    exact ratPrimePlace_apply_int l.1 (hS l.1 l.2) z
  have hfin_le : (∏ᶠ v : FinitePlace ℚ, v (z : ℚ)) ≤ ∏ v ∈ imgS, v (z : ℚ) := by
    have hsupp := FinitePlace.hasFiniteMulSupport (K := ℚ) hzQ
    let T_all : Finset (FinitePlace ℚ) := hsupp.toFinset ∪ imgS
    have hsub :
        Function.mulSupport (fun v : FinitePlace ℚ => v (z : ℚ)) ⊆
          (T_all : Set (FinitePlace ℚ)) := by
      intro v hv
      dsimp [T_all]
      rw [Finset.coe_union, Set.mem_union]
      left
      exact (Set.Finite.mem_toFinset hsupp).mpr hv
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hle1 : ∀ v : FinitePlace ℚ, v (z : ℚ) ≤ 1 := by
      intro v
      have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (z : 𝓞 ℚ)
      rw [map_intCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ v : FinitePlace ℚ, 0 ≤ v (z : ℚ) := fun v => apply_nonneg v _
    have hsplit : T_all = imgS ∪ (T_all \ imgS) :=
      (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
    have hrest_le : (∏ v ∈ T_all \ imgS, v (z : ℚ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => hpos v) (fun v _ => hle1 v)
    have himg_nn : 0 ≤ ∏ v ∈ imgS, v (z : ℚ) :=
      Finset.prod_nonneg (fun v _ => hpos v)
    calc
      (∏ v ∈ imgS, v (z : ℚ)) * (∏ v ∈ T_all \ imgS, v (z : ℚ))
          ≤ (∏ v ∈ imgS, v (z : ℚ)) * 1 := mul_le_mul_of_nonneg_left hrest_le himg_nn
      _ = ∏ v ∈ imgS, v (z : ℚ) := mul_one _
  rw [← hprod_img, ← hpf]
  exact mul_le_mul_of_nonneg_left hfin_le (abs_nonneg _)

/-! ### Section 4: Heights, Linear Forms, Frames, and `leftHandSide` -/

theorem fin2_iSup (f : Fin 2 → ℝ) :
    (⨆ i : Fin 2, f i) = max (f 0) (f 1) := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_ciSup (Set.finite_range f).bddAbove 0)
      (le_ciSup (Set.finite_range f).bddAbove 1)

theorem finitePlace_intCast_le_one
    {L : Type} [Field L] [NumberField L] (v : FinitePlace L) (z : ℤ) :
    v (z : L) ≤ 1 := by
  have h := FinitePlace.norm_le_one L v.maximalIdeal (z : 𝓞 L)
  rw [map_intCast, FinitePlace.norm_embedding_eq] at h
  exact h

theorem finiteNorm_coprime_int
    {L : Type} [Field L] [NumberField L] (v : FinitePlace L)
    (x y : ℤ) (hcop : IsCoprime x y) :
    finiteNorm v ![(x : L), (y : L)] = 1 := by
  unfold finiteNorm
  rw [fin2_iSup]
  change max (v (x : L)) (v (y : L)) = 1
  have hx1 : v (x : L) ≤ 1 := finitePlace_intCast_le_one v x
  have hy1 : v (y : L) ≤ 1 := finitePlace_intCast_le_one v y
  apply le_antisymm (max_le hx1 hy1)
  obtain ⟨a, b, hab⟩ := hcop
  have habL : (a : L) * (x : L) + (b : L) * (y : L) = 1 := by exact_mod_cast hab
  have ha1 : v (a : L) ≤ 1 := finitePlace_intCast_le_one v a
  have hb1 : v (b : L) ≤ 1 := finitePlace_intCast_le_one v b
  calc
    (1 : ℝ) = v 1 := (map_one v).symm
    _ = v ((a : L) * (x : L) + (b : L) * (y : L)) := by rw [habL]
    _ ≤ max (v ((a : L) * (x : L))) (v ((b : L) * (y : L))) := FinitePlace.add_le v _ _
    _ = max (v (a : L) * v (x : L)) (v (b : L) * v (y : L)) := by rw [map_mul, map_mul]
    _ ≤ max (1 * v (x : L)) (1 * v (y : L)) := by
      apply max_le_max
      · exact mul_le_mul_of_nonneg_right ha1 (apply_nonneg v _)
      · exact mul_le_mul_of_nonneg_right hb1 (apply_nonneg v _)
    _ = max (v (x : L)) (v (y : L)) := by rw [one_mul, one_mul]

theorem infiniteNorm_int_pair
    {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (x y : ℤ) :
    infiniteNorm w ![(x : L), (y : L)] = max |(x : ℝ)| |(y : ℝ)| := by
  unfold infiniteNorm
  rw [fin2_iSup]
  change max (w (x : L)) (w (y : L)) = max |(x : ℝ)| |(y : ℝ)|
  simp [InfinitePlace.map_intCast, Int.norm_eq_abs]

theorem affineHeight_int_pair
    {L : Type} [Field L] [NumberField L] (x y : ℤ) (hcop : IsCoprime x y) :
    affineHeight ![(x : L), (y : L)] = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  unfold affineHeight relativeLogHeight
  have hfin : (∏ᶠ v : FinitePlace L, finiteNorm v ![(x : L), (y : L)]) = 1 :=
    finprod_eq_one_of_forall_eq_one (fun v => finiteNorm_coprime_int v x y hcop)
  have hinf : (∏ w : InfinitePlace L, infiniteNorm w ![(x : L), (y : L)] ^ w.mult) =
      (max |(x : ℝ)| |(y : ℝ)|) ^ Module.finrank ℚ L := by
    calc
      (∏ w : InfinitePlace L, infiniteNorm w ![(x : L), (y : L)] ^ w.mult)
          = ∏ w : InfinitePlace L, (max |(x : ℝ)| |(y : ℝ)|) ^ w.mult := by
        apply Finset.prod_congr rfl
        intro w _
        rw [infiniteNorm_int_pair]
      _ = (max |(x : ℝ)| |(y : ℝ)|) ^ (∑ w : InfinitePlace L, w.mult) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ = (max |(x : ℝ)| |(y : ℝ)|) ^ Module.finrank ℚ L := by
        rw [InfinitePlace.sum_mult_eq]
  rw [hfin, mul_one, hinf, Real.log_pow]
  have hD : (Module.finrank ℚ L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
  exact mul_div_cancel_left₀ _ hD

theorem affineHeight_smul
    {L : Type} [Field L] [NumberField L] {n : ℕ}
    (c : L) (hc : c ≠ 0) (u : Fin n → L) (hu : u ≠ 0) :
    affineHeight (c • u) = affineHeight u := by
  have hcu : c • u ≠ 0 := smul_ne_zero hc hu
  have hrel_u : relativeLogHeight u = Height.mulHeight u := by
    unfold relativeLogHeight infiniteNorm finiteNorm
    exact (NumberField.mulHeight_eq hu).symm
  have hrel_cu : relativeLogHeight (c • u) = Height.mulHeight (c • u) := by
    unfold relativeLogHeight infiniteNorm finiteNorm
    exact (NumberField.mulHeight_eq hcu).symm
  unfold affineHeight
  rw [hrel_cu, hrel_u, Height.mulHeight_smul_eq_mulHeight u hc]

theorem formHeight_zero_one_coords
    {L : Type} [Field L] [NumberField L] (l : Fin 2 → L)
    (hcoord : ∀ i : Fin 2, l i = 0 ∨ l i = 1) :
    formHeight l = 0 := by
  let u : Fin 3 → L := Fin.cons 1 l
  have hu_coord : ∀ j : Fin 3, u j = 0 ∨ u j = 1 := by
    intro j
    fin_cases j
    · exact Or.inr rfl
    · exact hcoord 0
    · exact hcoord 1
  have hinf : ∀ w : InfinitePlace L, infiniteNorm w u = 1 := by
    intro w
    unfold infiniteNorm
    apply le_antisymm
    · apply ciSup_le
      intro j
      rcases hu_coord j with h | h <;> simp [h]
    · calc
        (1 : ℝ) = w (u (0 : Fin 3)) := by change (1 : ℝ) = w 1; simp
        _ ≤ ⨆ j : Fin 3, w (u j) :=
          le_ciSup (f := fun j : Fin 3 => w (u j)) (Set.finite_range _).bddAbove (0 : Fin 3)
  have hfin : ∀ v : FinitePlace L, finiteNorm v u = 1 := by
    intro v
    unfold finiteNorm
    apply le_antisymm
    · apply ciSup_le
      intro j
      rcases hu_coord j with h | h <;> simp [h]
    · calc
        (1 : ℝ) = v (u (0 : Fin 3)) := by change (1 : ℝ) = v 1; simp
        _ ≤ ⨆ j : Fin 3, v (u j) :=
          le_ciSup (f := fun j : Fin 3 => v (u j)) (Set.finite_range _).bddAbove (0 : Fin 3)
  unfold formHeight affineHeight relativeLogHeight
  change Real.log ((∏ w : InfinitePlace L, infiniteNorm w u ^ w.mult) *
      ∏ᶠ v : FinitePlace L, finiteNorm v u) / (Module.finrank ℚ L : ℝ) = 0
  simp only [hinf, hfin, one_pow, Finset.prod_const_one, finprod_one, mul_one, Real.log_one,
    zero_div]

theorem formHeight_root_le
    {L : Type} [Field L] [NumberField L]
    (f : Polynomial ℤ) (d : ℕ) (hd : 2 ≤ d) (hfd : f.natDegree = d) (hf0 : f ≠ 0)
    (β : L) (hβ : Polynomial.aeval β f = 0) :
    formHeight ![(1 : L), -β] ≤ Real.log (coefficientNorm f) := by
  let u : Fin 3 → L := Fin.cons 1 ![(1 : L), -β]
  have hu : u ≠ 0 := by
    intro h0
    have h1 : (1 : L) = 0 := congrFun h0 0
    exact one_ne_zero h1
  let a : ℤ := f.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have haL : (a : L) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hsmul : formHeight ![(1 : L), -β] = affineHeight ((a : L) • u) := by
    unfold formHeight
    exact (affineHeight_smul (a : L) haL u hu).symm
  rw [hsmul]
  let γ : L := (a : L) * β
  have hγ_int : IsIntegral ℤ γ :=
    (scaled_root_isIntegral_and_pow f d (by omega) hfd β hβ).1
  let u_int : Fin 3 → 𝓞 L := ![(a : 𝓞 L), (a : 𝓞 L), -⟨γ, hγ_int⟩]
  have hu_int_ne : u_int ≠ 0 := by
    intro h0
    have ha0 : (a : 𝓞 L) = 0 := congrFun h0 0
    have haL0 : (a : L) = 0 := by simpa using congrArg (algebraMap (𝓞 L) L) ha0
    exact haL haL0
  have hcoe : ∀ j : Fin 3, ((a : L) • u) j = (u_int j : L) := by
    intro j
    fin_cases j
    · change (a : L) * 1 = (a : L); exact mul_one _
    · change (a : L) * 1 = (a : L); exact mul_one _
    · change (a : L) * (-β) = -((a : L) * β); ring
  have hfin_norm_eq : ∀ v : FinitePlace L,
      finiteNorm v ((a : L) • u) = ⨆ j : Fin 3, v (u_int j : L) := by
    intro v
    unfold finiteNorm
    congr 1
    funext j
    rw [hcoe j]
  have hfin_prod_le : (∏ᶠ v : FinitePlace L, finiteNorm v ((a : L) • u)) ≤ 1 := by
    have hprod1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one (x := u_int) hu_int_ne
    simp_rw [← hfin_norm_eq] at hprod1
    let N := (Ideal.span (Set.range u_int)).absNorm
    let P_fin := ∏ᶠ v : FinitePlace L, finiteNorm v ((a : L) • u)
    change (N : ℝ) * P_fin = 1 at hprod1
    have hN0 : N ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at hprod1
      norm_num at hprod1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN0)
    have hP_nn : 0 ≤ P_fin := by
      apply finprod_nonneg
      intro v
      exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (apply_nonneg v _)
    calc
      P_fin = 1 * P_fin := (one_mul _).symm
      _ ≤ (N : ℝ) * P_fin := mul_le_mul_of_nonneg_right hN1 hP_nn
      _ = 1 := hprod1
  have hinf_le : ∀ w : InfinitePlace L, infiniteNorm w ((a : L) • u) ≤ coefficientNorm f := by
    intro w
    unfold infiniteNorm
    apply ciSup_le
    intro j
    rw [hcoe j]
    fin_cases j
    · change w (a : L) ≤ coefficientNorm f
      rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
      exact lead_abs_le_coefficientNorm f
    · change w (a : L) ≤ coefficientNorm f
      rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
      exact lead_abs_le_coefficientNorm f
    · change w (-γ) ≤ coefficientNorm f
      rw [← w.norm_embedding_eq, map_neg, norm_neg]
      dsimp [γ, a]
      rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
      have haeval_C : Polynomial.aeval (w.embedding β) f = 0 := by
        have h1 : w.embedding (Polynomial.aeval β f) = 0 := by rw [hβ, map_zero]
        rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext n; simp
      exact (root_lead_norm_le_coefficientNorm f d (by omega) hfd hf0 (w.embedding β) haeval_C).1
  have hinf_prod_le :
      (∏ w : InfinitePlace L, infiniteNorm w ((a : L) • u) ^ w.mult) ≤
        coefficientNorm f ^ Module.finrank ℚ L := by
    calc
      (∏ w : InfinitePlace L, infiniteNorm w ((a : L) • u) ^ w.mult)
          ≤ ∏ w : InfinitePlace L, coefficientNorm f ^ w.mult := by
        gcongr with w
        · intro w' _
          exact pow_nonneg
            (le_ciSup_of_le (Set.finite_range _).bddAbove (0 : Fin 3) (apply_nonneg w' _)) _
        · exact le_ciSup_of_le (Set.finite_range _).bddAbove (0 : Fin 3) (apply_nonneg w _)
        · exact hinf_le w
      _ = coefficientNorm f ^ (∑ w : InfinitePlace L, w.mult) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ = coefficientNorm f ^ Module.finrank ℚ L := by
        rw [InfinitePlace.sum_mult_eq]
  have hcu : ((a : L) • u) ≠ 0 := smul_ne_zero haL hu
  have hrel_pos : 0 < relativeLogHeight ((a : L) • u) := by
    have heq : relativeLogHeight ((a : L) • u) = Height.mulHeight ((a : L) • u) := by
      unfold relativeLogHeight infiniteNorm finiteNorm
      exact (NumberField.mulHeight_eq hcu).symm
    rw [heq]
    exact Height.mulHeight_pos ((a : L) • u)
  have hrel_le : relativeLogHeight ((a : L) • u) ≤ coefficientNorm f ^ Module.finrank ℚ L := by
    unfold relativeLogHeight
    have hinf_nn : 0 ≤ ∏ w : InfinitePlace L, infiniteNorm w ((a : L) • u) ^ w.mult := by
      apply Finset.prod_nonneg
      intro w _
      apply pow_nonneg
      exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (apply_nonneg w _)
    have hfin_nn : 0 ≤ ∏ᶠ v : FinitePlace L, finiteNorm v ((a : L) • u) := by
      apply finprod_nonneg
      intro v
      exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (apply_nonneg v _)
    calc
      (∏ w : InfinitePlace L, infiniteNorm w ((a : L) • u) ^ w.mult) *
          (∏ᶠ v : FinitePlace L, finiteNorm v ((a : L) • u))
          ≤ coefficientNorm f ^ Module.finrank ℚ L * 1 :=
        mul_le_mul hinf_prod_le hfin_prod_le hfin_nn
          (pow_nonneg (lt_of_lt_of_le zero_lt_one (coefficientNorm_one_le f hf0)).le _)
      _ = coefficientNorm f ^ Module.finrank ℚ L := mul_one _
  unfold affineHeight
  have hD_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  rw [div_le_iff₀ hD_pos, mul_comm _ (Module.finrank ℚ L : ℝ)]
  have hlog := Real.log_le_log hrel_pos hrel_le
  rwa [Real.log_pow] at hlog

def formAt {L : Type} [Field L] {d : ℕ} (rootAt : Fin d → L) (i : Fin (d + 2)) : Fin 2 → L :=
  if h0 : i.val = 0 then ![1, 0]
  else if h1 : i.val = 1 then ![0, 1]
  else ![1, -rootAt ⟨i.val - 2, by omega⟩]

theorem formAt_zero {L : Type} [Field L] {d : ℕ} (rootAt : Fin d → L) :
    formAt rootAt ⟨0, by omega⟩ = ![1, 0] := rfl

theorem formAt_one {L : Type} [Field L] {d : ℕ} (rootAt : Fin d → L) :
    formAt rootAt ⟨1, by omega⟩ = ![0, 1] := rfl

theorem formAt_root {L : Type} [Field L] {d : ℕ} (rootAt : Fin d → L) (k : Fin d) :
    formAt rootAt ⟨k.val + 2, by omega⟩ = ![1, -rootAt k] := by
  unfold formAt
  have h0 : k.val + 2 ≠ 0 := by omega
  have h1 : k.val + 2 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte]
  congr 2

theorem listHeight_formAt_bounds
    {L : Type} [Field L] [NumberField L]
    (f : Polynomial ℤ) (d : ℕ) (hd : 2 ≤ d) (hfd : f.natDegree = d) (hf0 : f ≠ 0)
    (rootAt : Fin d → L)
    (hroots : ∀ k : Fin d, rootAt k = 0 ∨ Polynomial.aeval (rootAt k) f = 0) :
    0 ≤ listHeight (formAt rootAt) ∧
      listHeight (formAt rootAt) ≤ Real.log (coefficientNorm f) := by
  let i0 : Fin (d + 2) := ⟨0, by omega⟩
  have h0_zero : formHeight (formAt rootAt i0) = 0 := by
    rw [formAt_zero]
    apply formHeight_zero_one_coords
    intro i; fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hlog_nn : 0 ≤ Real.log (coefficientNorm f) :=
    Real.log_nonneg (coefficientNorm_one_le f hf0)
  refine ⟨?_, ?_⟩
  · unfold listHeight
    rw [← h0_zero]
    exact le_ciSup (f := fun i : Fin (d + 2) => formHeight (formAt rootAt i))
      (Set.finite_range _).bddAbove i0
  · unfold listHeight
    have : Nonempty (Fin (d + 2)) := ⟨⟨0, by omega⟩⟩
    apply ciSup_le
    intro i
    unfold formAt
    split_ifs with hi0 hi1
    · rw [formHeight_zero_one_coords]
      · exact hlog_nn
      · intro j; fin_cases j
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rw [formHeight_zero_one_coords]
      · exact hlog_nn
      · intro j; fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rcases hroots ⟨i.val - 2, by omega⟩ with hzero | haeval
      · rw [hzero, neg_zero, formHeight_zero_one_coords]
        · exact hlog_nn
        · intro j; fin_cases j
          · exact Or.inr rfl
          · exact Or.inl rfl
      · exact formHeight_root_le f d hd hfd hf0 _ haeval

theorem linIndep_pair_root
    {L : Type} [Field L] (β : L) :
    LinearIndependent L ![![(1 : L), -β], ![(0 : L), 1]] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 = 0 := by
    simpa [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (0 : Fin 2)
  have h1 : g 1 = 0 := by
    have h := congrFun hg (1 : Fin 2)
    simpa [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0] using h
  fin_cases i
  · exact h0
  · exact h1

theorem linIndep_std_pair
    {L : Type} [Field L] :
    LinearIndependent L ![![(1 : L), 0], ![(0 : L), 1]] := by
  simpa using linIndep_pair_root (0 : L)

/-! ### Section 5: Explicit Constant Comparison -/

private theorem subspace_threshold_lt_ridoutExplicit_aux
    (d t D s M K : ℕ) (hd : 2 ≤ d) (hs : s = d + t + 2)
    (hD_pow : D ≤ s ^ d) (hM_ge : 2 * d + 4 ≤ M)
    (hKd : 14 * d + 352 ≤ (2 * d + 4) * K) :
    2 ^ ((16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
      ((D + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
        (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7)) *
      (3 * D ^ 2 * d ^ 2) <
      2 ^ ((s ^ M + 2) ^ K) := by
  have hs4 : 4 ≤ s := by omega
  have hs0 : 0 < s := by omega
  have h16 : 16 * (2 + (d + 2) + 1) ≤ s ^ 4 := by
    have h1 : 2 + (d + 2) + 1 ≤ 2 * s := by omega
    calc
      16 * (2 + (d + 2) + 1) ≤ 16 * (2 * s) := Nat.mul_le_mul_left 16 h1
      _ = 4 * 4 * 2 * s := by ring
      _ ≤ s * s * s * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs4 hs4) (by omega)) (le_refl s)
      _ = s ^ 4 := by ring
  have h16_pow : (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) ≤ s ^ 304 := by
    calc
      (16 * (2 + (d + 2) + 1)) ^ 76 ≤ (s ^ 4) ^ 76 := Nat.pow_le_pow_left h16 76
      _ = s ^ 304 := by rw [← pow_mul]
  have hD1 : D + 1 ≤ s ^ (d + 1) := by
    have hsd1 : 1 ≤ s ^ d := Nat.one_le_pow d s hs0
    calc
      D + 1 ≤ s ^ d + s ^ d := by omega
      _ = 2 * s ^ d := (two_mul _).symm
      _ ≤ s * s ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ (d + 1) := (pow_succ' s d).symm
  have hD1_7 : (D + 1) ^ 7 ≤ s ^ (7 * d + 7) := by
    calc
      (D + 1) ^ 7 ≤ (s ^ (d + 1)) ^ 7 := Nat.pow_le_pow_left hD1 7
      _ = s ^ (7 * d + 7) := by rw [← pow_mul]; congr 1; omega
  have ht1 : (2 * t + 1) + 1 ≤ s ^ 2 := by
    have h1 : 2 * t + 2 ≤ 2 * s := by omega
    calc
      (2 * t + 1) + 1 ≤ 2 * s := h1
      _ ≤ s * s := Nat.mul_le_mul_right s (by omega)
      _ = s ^ 2 := by ring
  have ht1_6 : ((2 * t + 1) + 1) ^ 6 ≤ s ^ 12 := by
    calc
      ((2 * t + 1) + 1) ^ 6 ≤ (s ^ 2) ^ 6 := Nat.pow_le_pow_left ht1 6
      _ = s ^ 12 := by rw [← pow_mul]
  have hlog_base : Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1 ≤ s ^ (d + 4) := by
    have hself := Nat.log_le_self 2 ((D + 1) * ((2 * t + 1) + 1))
    have hprod : (D + 1) * ((2 * t + 1) + 1) ≤ s ^ (d + 3) := by
      calc
        (D + 1) * ((2 * t + 1) + 1) ≤ s ^ (d + 1) * s ^ 2 := Nat.mul_le_mul hD1 ht1
        _ = s ^ ((d + 1) + 2) := (pow_add s (d + 1) 2).symm
        _ = s ^ (d + 3) := by congr 1
    have hsd3 : 1 ≤ s ^ (d + 3) := Nat.one_le_pow _ s hs0
    calc
      Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1
          ≤ s ^ (d + 3) + s ^ (d + 3) := by omega
      _ = 2 * s ^ (d + 3) := (two_mul _).symm
      _ ≤ s * s ^ (d + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ (d + 4) := (pow_succ' s (d + 3)).symm
  have hlog_7 : (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 ≤ s ^ (7 * d + 28) := by
    calc
      (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7
          ≤ (s ^ (d + 4)) ^ 7 := Nat.pow_le_pow_left hlog_base 7
      _ = s ^ (7 * d + 28) := by rw [← pow_mul]; congr 1; omega
  have hE_sub :
      (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
        ((D + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
          (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7) ≤
        s ^ (14 * d + 351) := by
    calc
      (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
          ((D + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
            (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7)
          ≤ s ^ 304 * (s ^ (7 * d + 7) * s ^ 12 * s ^ (7 * d + 28)) :=
        Nat.mul_le_mul h16_pow (Nat.mul_le_mul (Nat.mul_le_mul hD1_7 ht1_6) hlog_7)
      _ = s ^ (304 + ((7 * d + 7) + 12 + (7 * d + 28))) := by
        simp only [← pow_add]
      _ = s ^ (14 * d + 351) := by congr 1; omega
  have hextra : 3 * D ^ 2 * d ^ 2 < 2 ^ (s ^ (2 * d + 3)) := by
    have hD2 : D ^ 2 ≤ s ^ (2 * d) := by
      calc
        D ^ 2 ≤ (s ^ d) ^ 2 := Nat.pow_le_pow_left hD_pow 2
        _ = s ^ (2 * d) := by rw [← pow_mul]; congr 1; omega
    have hd2 : d ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 3 * D ^ 2 * d ^ 2 ≤ s ^ (2 * d + 3) := by
      calc
        3 * D ^ 2 * d ^ 2 ≤ s ^ 1 * s ^ (2 * d) * s ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) hD2) hd2
        _ = s ^ (1 + 2 * d + 2) := by rw [← pow_add, ← pow_add]
        _ = s ^ (2 * d + 3) := by congr 1; omega
    exact h1.trans_lt Nat.lt_two_pow_self
  let E_sub :=
    (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
      ((D + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
        (Nat.log 2 ((D + 1) * ((2 * t + 1) + 1)) + 1) ^ 7)
  have hprod_lt : 2 ^ E_sub * (3 * D ^ 2 * d ^ 2) < 2 ^ (s ^ (14 * d + 352)) := by
    calc
      2 ^ E_sub * (3 * D ^ 2 * d ^ 2)
          < 2 ^ E_sub * 2 ^ (s ^ (2 * d + 3)) :=
        Nat.mul_lt_mul_of_pos_left hextra (Nat.two_pow_pos E_sub)
      _ = 2 ^ (E_sub + s ^ (2 * d + 3)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (s ^ (14 * d + 352)) := by
        apply Nat.pow_le_pow_right (by decide)
        have hsmall : s ^ (2 * d + 3) ≤ s ^ (14 * d + 351) :=
          Nat.pow_le_pow_right hs0 (by omega)
        calc
          E_sub + s ^ (2 * d + 3) ≤ s ^ (14 * d + 351) + s ^ (14 * d + 351) :=
            Nat.add_le_add hE_sub hsmall
          _ = 2 * s ^ (14 * d + 351) := (two_mul _).symm
          _ ≤ s * s ^ (14 * d + 351) := Nat.mul_le_mul_right _ (by omega)
          _ = s ^ (14 * d + 352) := (pow_succ' s (14 * d + 351)).symm
  have hrhs_exp : s ^ (14 * d + 352) ≤ (s ^ M + 2) ^ K := by
    have h1 : s ^ (14 * d + 352) ≤ s ^ ((2 * d + 4) * K) :=
      Nat.pow_le_pow_right hs0 hKd
    have h2 : s ^ ((2 * d + 4) * K) = (s ^ (2 * d + 4)) ^ K := by rw [pow_mul]
    have h3 : s ^ (2 * d + 4) ≤ s ^ M + 2 :=
      (Nat.pow_le_pow_right hs0 hM_ge).trans (Nat.le_add_right _ 2)
    exact h1.trans (h2.le.trans (Nat.pow_le_pow_left h3 K))
  exact hprod_lt.trans_le (Nat.pow_le_pow_right (by decide) hrhs_exp)

theorem subspace_threshold_lt_ridoutExplicit
    (d t D : ℕ) (hd : 2 ≤ d) (hD_fact : D ≤ d.factorial) :
    singleBound 2 (d + 2) D (2 * t + 1) * (3 * D ^ 2 * d ^ 2) < ridoutExplicit d t := by
  have hD_pow : D ≤ (d + t + 2) ^ d := by
    calc
      D ≤ d.factorial := hD_fact
      _ ≤ d ^ d := Nat.factorial_le_pow d
      _ ≤ (d + t + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have hM_ge : 2 * d + 4 ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
    have hexp : 1 ≤ 24 * (t + 1) ^ 2 + 2 := by omega
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2 * d + 4) hexp
  have hKd : 14 * d + 352 ≤ (2 * d + 4) * 16000 := by omega
  unfold singleBound ridoutExplicit
  exact subspace_threshold_lt_ridoutExplicit_aux d t D (d + t + 2)
    ((2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 hd rfl hD_pow hM_ge hKd

theorem ridoutExplicit_gt_basic
    (d t : ℕ) (hd : 2 ≤ d) :
    144 < ridoutExplicit d t ∧ t + 2 < ridoutExplicit d t := by
  have hsub := subspace_threshold_lt_ridoutExplicit d t 1 hd (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d))
  have h144 : 144 ≤ singleBound 2 (d + 2) 1 (2 * t + 1) * (3 * 1 ^ 2 * d ^ 2) := by
    have hsb_pos : 1 ≤ singleBound 2 (d + 2) 1 (2 * t + 1) := by
      unfold singleBound
      exact Nat.one_le_two_pow
    have hd_sq : 12 ≤ 3 * 1 ^ 2 * d ^ 2 := by nlinarith
    have hsb_ge16 : 16 ≤ singleBound 2 (d + 2) 1 (2 * t + 1) := by
      unfold singleBound
      have hexp : 4 ≤ (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
          ((1 + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
            (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7) := by
        have hA : 4 ≤ (16 * (2 + (d + 2) + 1)) ^ 76 := by
          calc
            4 ≤ 16 * (2 + (d + 2) + 1) := by omega
            _ = (16 * (2 + (d + 2) + 1)) ^ 1 := (pow_one _).symm
            _ ≤ (16 * (2 + (d + 2) + 1)) ^ 76 := Nat.pow_le_pow_right (by omega) (by decide)
        have hB : 1 ≤ (1 + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
            (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 := by
          have hb1 : 1 ≤ (1 + 1) ^ 7 := by decide
          have hb2 : 1 ≤ ((2 * t + 1) + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
          have hb3 : 1 ≤ (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 :=
            Nat.one_le_pow _ _ (by omega)
          calc
            1 = 1 * 1 * 1 := by decide
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
        exact hA.trans (Nat.le_mul_of_pos_right _ hB)
      calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by decide) hexp
    nlinarith
  have ht2 : t + 2 ≤ singleBound 2 (d + 2) 1 (2 * t + 1) * (3 * 1 ^ 2 * d ^ 2) := by
    have hsb_t : t + 2 ≤ singleBound 2 (d + 2) 1 (2 * t + 1) := by
      unfold singleBound
      have hexp : t + 2 ≤ (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
          ((1 + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
            (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7) := by
        have hA : 1 ≤ (16 * (2 + (d + 2) + 1)) ^ 76 := Nat.one_le_pow _ _ (by omega)
        have hB : t + 2 ≤ (1 + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
            (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 := by
          have ht_pow : t + 2 ≤ ((2 * t + 1) + 1) ^ 6 := by
            calc
              t + 2 ≤ 2 * t + 2 := by omega
              _ = ((2 * t + 1) + 1) ^ 1 := (pow_one _).symm
              _ ≤ ((2 * t + 1) + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
          have hC : 1 ≤ (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 :=
            Nat.one_le_pow _ _ (by omega)
          have h27 : 1 ≤ (1 + 1) ^ 7 := by decide
          calc
            t + 2 = 1 * (t + 2) * 1 := by ring
            _ ≤ (1 + 1) ^ 7 * ((2 * t + 1) + 1) ^ 6 *
                (Nat.log 2 ((1 + 1) * ((2 * t + 1) + 1)) + 1) ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul h27 ht_pow) hC
        calc
          t + 2 = 1 * (t + 2) := (one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul hA hB
      exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) hexp)
    have hd_pos : 1 ≤ 3 * 1 ^ 2 * d ^ 2 := by nlinarith
    calc
      t + 2 = (t + 2) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul hsb_t hd_pos
  exact ⟨h144.trans_lt hsub, ht2.trans_lt hsub⟩

end DirectSubspaceRidout

open DirectSubspaceRidout
open NumberField
open EffectiveSubspace.Arithmetic.Roth.Subspace
open EffectiveRidout.Arithmetic.Roth
open scoped BigOperators

attribute [local irreducible]
  EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound
  EffectiveRidout.Arithmetic.Roth.ridoutExplicit

/-! ### Section 6: Locked Target Implication `R7` -/

theorem effectiveSubspace_implies_effectiveRidout :
    EffectiveSubspace.Statement → EffectiveRidout.Statement := by
  classical
  intro hSub d t hd f hfd hirr α hα S hS x y hx hy hcop hlarge
  by_contra hnot
  have hcontra :
      |α - (x : ℝ) / (y : ℝ)| *
        (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ≤
      (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) := le_of_not_gt hnot
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hfd
    omega
  let p : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  let L : Type := p.SplittingField
  let _ : NumberField L := {}
  let D : ℕ := Module.finrank ℚ L
  obtain ⟨hD1, hD_fact⟩ := splittingField_finrank_bounds f d hfd hirr
  change 1 ≤ D at hD1
  change D ≤ d.factorial at hD_fact
  have hp_deg : p.natDegree = d := by
    rw [← hfd]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  let rootsFin : Finset L := (p.aroots L).toFinset
  have hroots_card : rootsFin.card ≤ d := by
    calc
      rootsFin.card ≤ Multiset.card (p.aroots L) := Multiset.toFinset_card_le _
      _ ≤ (p.map (algebraMap ℚ L)).natDegree := Polynomial.card_roots' _
      _ ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = d := hp_deg
  let e_roots : Fin rootsFin.card ≃ rootsFin := rootsFin.equivFin.symm
  let rootAt : Fin d → L := fun k =>
    if hk : k.val < rootsFin.card then (e_roots ⟨k.val, hk⟩).val else 0
  have hrootAt_prop : ∀ k : Fin d, rootAt k = 0 ∨ Polynomial.aeval (rootAt k) f = 0 := by
    intro k
    dsimp [rootAt]
    split_ifs with hk
    · right
      have hmem : (e_roots ⟨k.val, hk⟩).val ∈ p.rootSet L := by
        rw [Polynomial.rootSet_def, Finset.mem_coe]
        exact (e_roots ⟨k.val, hk⟩).prop
      have hrp : Polynomial.aeval (e_roots ⟨k.val, hk⟩).val p = 0 :=
        (Polynomial.mem_rootSet'.mp hmem).2
      have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := by
        ext n; simp
      rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
      exact hrp
    · left; rfl
  have hrootAt_surj : ∀ β ∈ p.rootSet L, ∃ k : Fin d, rootAt k = β := by
    intro β hβ
    have hβ_fin : β ∈ rootsFin := by
      rwa [Polynomial.rootSet_def, Finset.mem_coe] at hβ
    let idx : Fin rootsFin.card := e_roots.symm ⟨β, hβ_fin⟩
    have hlt : idx.val < d := idx.isLt.trans_le hroots_card
    refine ⟨⟨idx.val, hlt⟩, ?_⟩
    dsimp [rootAt]
    rw [ite_eq_left_iff.mpr (fun h => (h idx.isLt).elim)]
    exact congrArg Subtype.val (e_roots.apply_symm_apply ⟨β, hβ_fin⟩)
  let L_forms : Fin (d + 2) → Fin 2 → L := formAt rootAt
  let T : Finset (FinitePlace L) := placesOverS L S hS
  have hex_kw : ∀ w : InfinitePlace L, ∃ k : Fin d, w.embedding (rootAt k) = (α : ℂ) := by
    intro w
    obtain ⟨β, hβ, hwβ⟩ := exists_root_at_infinitePlace f hirr α hα w
    obtain ⟨k, rfl⟩ := hrootAt_surj β hβ
    exact ⟨k, hwβ⟩
  let kw : InfinitePlace L → Fin d := fun w => Classical.choose (hex_kw w)
  have hkw_spec : ∀ w : InfinitePlace L, w.embedding (rootAt (kw w)) = (α : ℂ) :=
    fun w => Classical.choose_spec (hex_kw w)
  let idx0 : Fin (d + 2) := ⟨0, by omega⟩
  let idx1 : Fin (d + 2) := ⟨1, by omega⟩
  let idxRoot : Fin d → Fin (d + 2) := fun k => ⟨k.val + 2, by omega⟩
  let fI : InfinitePlace L → Fin 2 → Fin (d + 2) := fun w => ![idxRoot (kw w), idx1]
  let fF : FinitePlace L → Fin 2 → Fin (d + 2) := fun _ => ![idx0, idx1]
  have hFrames : Frames L_forms T fI fF := by
    constructor
    · intro w
      have hfun : (fun i : Fin 2 => L_forms (fI w i)) =
          ![![(1 : L), -rootAt (kw w)], ![(0 : L), 1]] := by
        funext i
        fin_cases i
        · dsimp [L_forms, fI, idxRoot]
          exact formAt_root rootAt (kw w)
        · dsimp [L_forms, fI, idx1]
          exact formAt_one rootAt
      rw [hfun]
      exact linIndep_pair_root (rootAt (kw w))
    · intro v _
      have hfun : (fun i : Fin 2 => L_forms (fF v i)) =
          ![![(1 : L), 0], ![(0 : L), 1]] := by
        funext i
        fin_cases i
        · dsimp [L_forms, fF, idx0]
          exact formAt_zero rootAt
        · dsimp [L_forms, fF, idx1]
          exact formAt_one rootAt
      rw [hfun]
      exact linIndep_std_pair
  -- Setup heights and parameters
  let v_pt : Fin 2 → L := ![(x : L), (y : L)]
  have hy_ne : y ≠ 0 := hy.ne'
  have hyL_ne : (y : L) ≠ 0 := Int.cast_ne_zero.mpr hy_ne
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hy_abs : |(y : ℝ)| = (y : ℝ) := abs_of_pos hyR
  let H : ℝ := max |(x : ℝ)| (y : ℝ)
  have hy_le_H : (y : ℝ) ≤ H := le_max_right _ _
  have hH_pos : 0 < H := lt_of_lt_of_le hyR hy_le_H
  have h1_le_y : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h1_le_H : (1 : ℝ) ≤ H := h1_le_y.trans hy_le_H
  have hh_pt : affineHeight v_pt = Real.log H := by
    dsimp [v_pt, H]
    rw [affineHeight_int_pair x y hcop, hy_abs]
  have hh_orth : affineHeight ![-(y : L), (x : L)] = Real.log H := by
    have hvec : (![-(y : L), (x : L)] : Fin 2 → L) = ![((-y : ℤ) : L), (x : L)] := by
      funext i; fin_cases i <;> simp
    rw [hvec, affineHeight_int_pair (-y) x hcop.symm.neg_left, Int.cast_neg, abs_neg, hy_abs,
      max_comm]
  -- Evaluate leftHandSide exactly
  let P : ℝ := ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)
  have hP_nn : 0 ≤ P := by
    dsimp [P]
    apply Finset.prod_nonneg
    intro l _
    push_cast
    exact mul_nonneg (by exact_mod_cast padicNorm.nonneg (x : ℚ))
      (by exact_mod_cast padicNorm.nonneg (y : ℚ))
  have hlhs_eq :
      leftHandSide L_forms T fI fF v_pt =
        (|α - (x : ℝ) / (y : ℝ)| * P * ((y : ℝ) ^ 2 / H ^ 2)) ^ D := by
    unfold leftHandSide
    have hinf_prod :
        (∏ w : InfinitePlace L,
          ∏ i : Fin 2, (w (L_forms (fI w i) ⬝ᵥ v_pt) / infiniteNorm w v_pt) ^ w.mult) =
          (|α - (x : ℝ) / (y : ℝ)| * ((y : ℝ) ^ 2 / H ^ 2)) ^ D := by
      have hterm : ∀ w : InfinitePlace L,
          (∏ i : Fin 2, (w (L_forms (fI w i) ⬝ᵥ v_pt) / infiniteNorm w v_pt) ^ w.mult) =
            (|α - (x : ℝ) / (y : ℝ)| * ((y : ℝ) ^ 2 / H ^ 2)) ^ w.mult := by
        intro w
        rw [Fin.prod_univ_two, ← mul_pow]
        congr 1
        have hnorm_w : infiniteNorm w v_pt = H := by
          dsimp [v_pt, H]
          rw [infiniteNorm_int_pair, hy_abs]
        have hdot0 : L_forms (fI w 0) ⬝ᵥ v_pt = (x : L) - rootAt (kw w) * (y : L) := by
          have hf0_eq : L_forms (fI w 0) = ![(1 : L), -rootAt (kw w)] := by
            dsimp [L_forms, fI, idxRoot]
            exact formAt_root rootAt (kw w)
          rw [hf0_eq]
          simp only [v_pt, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hdot1 : L_forms (fI w 1) ⬝ᵥ v_pt = (y : L) := by
          have hf1_eq : L_forms (fI w 1) = ![(0 : L), 1] := by
            dsimp [L_forms, fI, idx1]
            exact formAt_one rootAt
          rw [hf1_eq]
          simp [v_pt, dotProduct, Fin.sum_univ_two]
        have hw0 : w ((x : L) - rootAt (kw w) * (y : L)) = |α - (x : ℝ) / (y : ℝ)| * (y : ℝ) := by
          rw [← w.norm_embedding_eq, map_sub, map_mul, map_intCast, map_intCast, hkw_spec w]
          have hC : ((x : ℂ) - (α : ℂ) * (y : ℂ)) = (((x : ℝ) - α * (y : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hC, Complex.norm_real, Real.norm_eq_abs]
          have hsub_eq : (x : ℝ) - α * (y : ℝ) = -(α - (x : ℝ) / (y : ℝ)) * (y : ℝ) := by
            field_simp [hyR.ne']
            ring
          rw [hsub_eq, abs_mul, abs_neg, hy_abs]
        have hw1 : w (y : L) = (y : ℝ) := by
          rw [InfinitePlace.map_intCast, Int.norm_eq_abs, hy_abs]
        rw [hnorm_w, hdot0, hdot1, hw0, hw1]
        field_simp [hH_pos.ne']
      calc
        (∏ w : InfinitePlace L,
            ∏ i : Fin 2, (w (L_forms (fI w i) ⬝ᵥ v_pt) / infiniteNorm w v_pt) ^ w.mult)
            = ∏ w : InfinitePlace L,
                (|α - (x : ℝ) / (y : ℝ)| * ((y : ℝ) ^ 2 / H ^ 2)) ^ w.mult := by
          apply Finset.prod_congr rfl
          intro w _
          exact hterm w
        _ = (|α - (x : ℝ) / (y : ℝ)| * ((y : ℝ) ^ 2 / H ^ 2)) ^ (∑ w : InfinitePlace L, w.mult) :=
          Finset.prod_pow_eq_pow_sum _ _ _
        _ = (|α - (x : ℝ) / (y : ℝ)| * ((y : ℝ) ^ 2 / H ^ 2)) ^ D := by
          dsimp [D]; rw [InfinitePlace.sum_mult_eq]
    have hfin_prod :
        (∏ v ∈ T, ∏ i : Fin 2, v (L_forms (fF v i) ⬝ᵥ v_pt) / finiteNorm v v_pt) = P ^ D := by
      have hterm : ∀ v ∈ T,
          (∏ i : Fin 2, v (L_forms (fF v i) ⬝ᵥ v_pt) / finiteNorm v v_pt) =
            v (x : L) * v (y : L) := by
        intro v _
        rw [Fin.prod_univ_two]
        have hfn : finiteNorm v v_pt = 1 := finiteNorm_coprime_int v x y hcop
        have hd0 : L_forms (fF v 0) ⬝ᵥ v_pt = (x : L) := by
          have h0 : L_forms (fF v 0) = ![(1 : L), 0] := formAt_zero rootAt
          rw [h0]; simp [v_pt, dotProduct, Fin.sum_univ_two]
        have hd1 : L_forms (fF v 1) ⬝ᵥ v_pt = (y : L) := by
          have h1 : L_forms (fF v 1) = ![(0 : L), 1] := formAt_one rootAt
          rw [h1]; simp [v_pt, dotProduct, Fin.sum_univ_two]
        rw [hfn, hd0, hd1, div_one, div_one]
      calc
        (∏ v ∈ T, ∏ i : Fin 2, v (L_forms (fF v i) ⬝ᵥ v_pt) / finiteNorm v v_pt)
            = ∏ v ∈ T, (v (x : L) * v (y : L)) := Finset.prod_congr rfl hterm
        _ = (∏ v ∈ T, v (x : L)) * (∏ v ∈ T, v (y : L)) := Finset.prod_mul_distrib
        _ = (∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) ^ D *
              (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D := by
          dsimp [T, D]
          rw [prod_placesOverS_int L S hS x, prod_placesOverS_int L S hS y]
        _ = P ^ D := by
          rw [← mul_pow, ← Finset.prod_mul_distrib]
          dsimp [P]
          congr 1
          apply Finset.prod_congr rfl
          intro l _
          exact (Rat.cast_mul _ _).symm
    rw [hinf_prod, hfin_prod, ← mul_pow]
    congr 1
    ring
  -- Weight and height bounds
  let C_f : ℝ := coefficientNorm f
  have hC1 : 1 ≤ C_f := coefficientNorm_one_le f hf0
  have hlogC_nn : 0 ≤ Real.log C_f := Real.log_nonneg hC1
  have hlogS_nn : 0 ≤ logSum S := by
    unfold logSum
    apply Finset.sum_nonneg
    intro l hl
    exact Real.log_nonneg (by exact_mod_cast (hS l hl).one_le)
  let W : ℝ := 1 + Real.log C_f + logSum S
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  obtain ⟨h144_lt, ht2_lt⟩ := ridoutExplicit_gt_basic d t hd
  have h144_lt_R : (144 : ℝ) < (ridoutExplicit d t : ℝ) := by exact_mod_cast h144_lt
  have ht2_lt_R : (t : ℝ) + 2 < (ridoutExplicit d t : ℝ) := by exact_mod_cast ht2_lt
  have hlogy_ge_W : (ridoutExplicit d t : ℝ) ≤ Real.log (y : ℝ) := by
    calc
      (ridoutExplicit d t : ℝ) = (ridoutExplicit d t : ℝ) * 1 := (mul_one _).symm
      _ ≤ (ridoutExplicit d t : ℝ) * W :=
        mul_le_mul_of_nonneg_left hW1 (Nat.cast_nonneg _)
      _ ≤ Real.log (y : ℝ) := hlarge
  -- Exponential error bound q ≤ 1/2 and H ≤ y^2
  let ε : ℝ := 1 / ((t : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let q : ℝ := (y : ℝ) ^ (-ε)
  have hq_exp : q = Real.exp (-ε * Real.log (y : ℝ)) := by
    dsimp [q]
    rw [Real.rpow_def_of_pos hyR, mul_comm]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hq_half : q ≤ 1 / 2 := by
    have ht1_le : (t : ℝ) + 1 ≤ Real.log (y : ℝ) := by linarith [ht2_lt_R, hlogy_ge_W]
    have h1_le_εlog : 1 ≤ ε * Real.log (y : ℝ) := by
      dsimp [ε]
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact ht1_le
    have hexp_le : -ε * Real.log (y : ℝ) ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      linarith [h1_le_εlog, hlog2_le1]
    rw [hq_exp, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.exp_le_exp.mpr hexp_le
  have hlower_P : 1 ≤ |(x : ℝ)| * (y : ℝ) * P := by
    have hxP := one_le_abs_mul_padic_prod S hS x hx
    have hyP := one_le_abs_mul_padic_prod S hS y hy_ne
    rw [hy_abs] at hyP
    have hmul : (1 : ℝ) * 1 ≤
        (|(x : ℝ)| * ∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
          ((y : ℝ) * ∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) :=
      mul_le_mul hxP hyP zero_le_one
        (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun l _ => by exact_mod_cast padicNorm.nonneg _))
    have hprod_eq :
        (∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
          (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) = P := by
      rw [← Finset.prod_mul_distrib]
      dsimp [P]
      apply Finset.prod_congr rfl
      intro l _
      exact (Rat.cast_mul _ _).symm
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := hmul
      _ = |(x : ℝ)| * (y : ℝ) *
            ((∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
              (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ))) := by ring
      _ = |(x : ℝ)| * (y : ℝ) * P := by rw [hprod_eq]
  have hweighted_q : |α - (x : ℝ) / (y : ℝ)| * P * (y : ℝ) ^ 2 ≤ q := by
    have hm := mul_le_mul_of_nonneg_right hcontra (sq_nonneg (y : ℝ))
    have hrpow : (y : ℝ) ^ (-2 - ε) * (y : ℝ) ^ 2 = q := by
      dsimp [q]
      rw [← Real.rpow_natCast (y : ℝ) 2, ← Real.rpow_add hyR]
      congr 1
      push_cast
      ring
    simpa only [ε, hrpow] using hm
  have hα_le_C : |α| ≤ C_f := by
    have haeval_C : Polynomial.aeval (α : ℂ) f = 0 := aeval_real_to_complex f α hα
    have h := (root_lead_norm_le_coefficientNorm f d (by omega) hfd hf0 (α : ℂ) haeval_C).2
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  have hH_linear : H ≤ 2 * (C_f + 1) * (y : ℝ) :=
    weighted_height_bound α (x : ℝ) (y : ℝ) P q C_f hyR hα_le_C hlower_P hweighted_q hq_half
  have h2C_le_y : 2 * (C_f + 1) ≤ (y : ℝ) := by
    have h4C : 2 * (C_f + 1) ≤ 4 * C_f := by linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, Real.log_mul two_ne_zero two_ne_zero]
      linarith [hlog2_le1]
    have hlog_bound : Real.log (2 * (C_f + 1)) ≤ Real.log (y : ℝ) := by
      calc
        Real.log (2 * (C_f + 1)) ≤ Real.log (4 * C_f) :=
          Real.log_le_log (by linarith) h4C
        _ = Real.log 4 + Real.log C_f := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 + Real.log C_f := by linarith [hlog4]
        _ ≤ 2 * W := by dsimp [W]; linarith [hlogC_nn, hlogS_nn]
        _ ≤ (ridoutExplicit d t : ℝ) * W :=
          mul_le_mul_of_nonneg_right (by linarith [h144_lt_R]) (by linarith [hW1])
        _ ≤ Real.log (y : ℝ) := hlarge
    rw [← Real.exp_log (by linarith : 0 < 2 * (C_f + 1)), ← Real.exp_log hyR]
    exact Real.exp_le_exp.mpr hlog_bound
  have hH_le_sq : H ≤ (y : ℝ) ^ 2 := by
    calc
      H ≤ 2 * (C_f + 1) * (y : ℝ) := hH_linear
      _ ≤ (y : ℝ) * (y : ℝ) := mul_le_mul_of_nonneg_right h2C_le_y hyR.le
      _ = (y : ℝ) ^ 2 := (sq _).symm
  have hlogH_le : Real.log H ≤ 2 * Real.log (y : ℝ) := by
    have h := Real.log_le_log hH_pos hH_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  -- Subspace hypothesis hle
  have hle_sub :
      leftHandSide L_forms T fI fF v_pt ≤
        Real.exp
          (-(2 + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * (Module.finrank ℚ L : ℝ) *
            affineHeight v_pt) := by
    rw [hlhs_eq, hh_pt]
    have hbase_nn : 0 ≤ |α - (x : ℝ) / (y : ℝ)| * P * ((y : ℝ) ^ 2 / H ^ 2) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hP_nn) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hbase_le :
        |α - (x : ℝ) / (y : ℝ)| * P * ((y : ℝ) ^ 2 / H ^ 2) ≤
          Real.exp (-(2 + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * Real.log H) := by
      have h1 : |α - (x : ℝ) / (y : ℝ)| * P * ((y : ℝ) ^ 2 / H ^ 2) ≤ q / H ^ 2 := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hweighted_q (sq_nonneg H)
      have hH2_exp : H ^ 2 = Real.exp (2 * Real.log H) := by
        rw [show (2 : ℝ) * Real.log H = Real.log (H ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
          Real.exp_log (pow_pos hH_pos 2)]
      have h2 : q / H ^ 2 = Real.exp (-ε * Real.log (y : ℝ) - 2 * Real.log H) := by
        rw [hq_exp, hH2_exp, ← Real.exp_sub]
      have h3 := exponential_budget ε (Real.log H) (Real.log (y : ℝ)) hε_pos.le hlogH_le
      rw [← doubled_parameter t] at h3
      exact h1.trans (h2.le.trans h3)
    calc
      (|α - (x : ℝ) / (y : ℝ)| * P * ((y : ℝ) ^ 2 / H ^ 2)) ^ D
          ≤ (Real.exp (-(2 + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * Real.log H)) ^ D :=
        pow_le_pow_left₀ hbase_nn hbase_le D
      _ = Real.exp ((D : ℝ) * (-(2 + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * Real.log H)) :=
        (Real.exp_nat_mul _ D).symm
      _ = Real.exp
            (-(2 + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * (Module.finrank ℚ L : ℝ) * Real.log H) := by
        dsimp [D]; ring_nf
  -- Subspace hypothesis hlt
  obtain ⟨hlist_nn, hlist_le⟩ := listHeight_formAt_bounds f d hd hfd hf0 rootAt hrootAt_prop
  change 0 ≤ listHeight L_forms at hlist_nn
  change listHeight L_forms ≤ Real.log C_f at hlist_le
  obtain ⟨hdiscr_nn, hdiscr_le⟩ := splittingField_log_discr_le f d hd hfd hf0
  change 0 ≤ Real.log |(NumberField.discr L : ℝ)| at hdiscr_nn
  change Real.log |(NumberField.discr L : ℝ)| ≤
    2 * (D : ℝ) ^ 2 + 2 * (D : ℝ) * (d ^ 2 : ℝ) * Real.log C_f at hdiscr_le
  have hsumT_le :
      (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤ (D : ℝ) * logSum S :=
    sum_log_absNorm_placesOverS_le L S hS
  have hfactor_le :
      1 + listHeight L_forms + Real.log |(NumberField.discr L : ℝ)| +
        (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤
      ((3 * D ^ 2 * d ^ 2 : ℕ) : ℝ) * W := by
    have hD_R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hd_R : (4 : ℝ) ≤ (d ^ 2 : ℝ) := by
      have hd2 : 4 ≤ d ^ 2 := by nlinarith
      exact_mod_cast hd2
    have hD2_R : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hDd2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have h_c1 : 1 + 2 * (D : ℝ) ^ 2 ≤ 3 * (D : ℝ) ^ 2 * (d ^ 2 : ℝ) := by nlinarith
    have h_c2 : 1 + 2 * (D : ℝ) * (d ^ 2 : ℝ) ≤ 3 * (D : ℝ) ^ 2 * (d ^ 2 : ℝ) := by nlinarith
    have h_c3 : (D : ℝ) ≤ 3 * (D : ℝ) ^ 2 * (d ^ 2 : ℝ) := by nlinarith
    push_cast
    dsimp [W]
    nlinarith [hlist_le, hdiscr_le, hsumT_le, hlogC_nn, hlogS_nn, h_c1, h_c2, h_c3]
  have hlt_sub :
      (singleBound 2 (d + 2) (Module.finrank ℚ L) (2 * t + 1) : ℝ) *
        (1 + listHeight L_forms + Real.log |(NumberField.discr L : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
        affineHeight v_pt := by
    have hconst_lt :
        ((singleBound 2 (d + 2) D (2 * t + 1) * (3 * D ^ 2 * d ^ 2) : ℕ) : ℝ) <
          (ridoutExplicit d t : ℝ) := by
      exact_mod_cast subspace_threshold_lt_ridoutExplicit d t D hd hD_fact
    have hlogy_le_logH : Real.log (y : ℝ) ≤ Real.log H :=
      Real.log_le_log hyR hy_le_H
    rw [hh_pt]
    calc
      (singleBound 2 (d + 2) (Module.finrank ℚ L) (2 * t + 1) : ℝ) *
          (1 + listHeight L_forms + Real.log |(NumberField.discr L : ℝ)| +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
          ≤ (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) * (((3 * D ^ 2 * d ^ 2 : ℕ) : ℝ) * W) :=
        mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg _)
      _ = ((singleBound 2 (d + 2) D (2 * t + 1) * (3 * D ^ 2 * d ^ 2) : ℕ) : ℝ) * W := by
        push_cast; ring
      _ < (ridoutExplicit d t : ℝ) * W :=
        mul_lt_mul_of_pos_right hconst_lt (lt_of_lt_of_le zero_lt_one hW1)
      _ ≤ Real.log (y : ℝ) := hlarge
      _ ≤ Real.log H := hlogy_le_logH
  -- Invoke EffectiveSubspace.Statement and deduce contradiction
  have hv_ne : v_pt ≠ 0 := by
    intro h0
    have hy0 : (y : L) = 0 := congrFun h0 1
    exact hyL_ne hy0
  obtain ⟨z, hz_ne, hz_dot, hz_height⟩ :=
    hSub 2 (d + 2) (2 * t + 1) L L_forms T fI fF (by decide) hFrames v_pt hv_ne
      (by simpa using hle_sub) hlt_sub
  obtain ⟨c, hc_ne, rfl⟩ := annihilator_scalar (x : L) (y : L) z hyL_ne hz_ne hz_dot
  have horth_ne : (![-(y : L), (x : L)] : Fin 2 → L) ≠ 0 := by
    intro h0
    have hy0 : -(y : L) = 0 := congrFun h0 0
    exact hyL_ne (neg_eq_zero.mp hy0)
  rw [affineHeight_smul c hc_ne ![-(y : L), (x : L)] horth_ne, hh_orth] at hz_height
  have h4_144 : (4 : ℝ) ^ (2 : ℕ) * ((2 : ℝ) + 1) ^ (2 : ℕ) = 144 := by norm_num
  have hz_144 : Real.log H ≤ 144 * (1 + listHeight L_forms) := by
    simpa [h4_144] using hz_height
  have h144_lt_logH : 144 * (1 + listHeight L_forms) < Real.log H := by
    have h1_list_W : 1 + listHeight L_forms ≤ W := by
      dsimp [W]; linarith [hlist_le, hlogS_nn]
    calc
      144 * (1 + listHeight L_forms) ≤ 144 * W :=
        mul_le_mul_of_nonneg_left h1_list_W (by norm_num)
      _ < (ridoutExplicit d t : ℝ) * W :=
        mul_lt_mul_of_pos_right h144_lt_R (lt_of_lt_of_le zero_lt_one hW1)
      _ ≤ Real.log (y : ℝ) := hlarge
      _ ≤ Real.log H := Real.log_le_log hyR hy_le_H
  exact (not_lt_of_ge hz_144) h144_lt_logH

#print axioms effectiveSubspace_implies_effectiveRidout
