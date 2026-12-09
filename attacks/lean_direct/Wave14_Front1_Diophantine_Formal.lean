import Mathlib

set_option autoImplicit false

noncomputable section

open Polynomial
open scoped BigOperators

namespace Wave14Front1

/-!
# Stage-B Wave 4L-c2, Bundle #6

Front 1 formalization over Lean 4.34.1 + Mathlib.

The file contains:
* irreducible cubic multiplicity descent and the degree floor;
* the rational-gap lower bound and its scaled consequence;
* the pure and plastic cubic Halley covariant identities;
* all requested Layer-2 satisfiability and necessity witnesses.
-/

/-! ## Part A: irreducible cubic multiplicity descent -/

/--
If an irreducible cubic over `ℚ` has a real root `α`, and a nonzero rational
polynomial has order of vanishing at least `h` at `α` after scalar extension to
`ℝ`, then the `h`-th power of the cubic divides it over `ℚ`.
-/
theorem irreducible_cubic_pow_dvd
    (f N : Polynomial ℚ) (α : ℝ) (h : ℕ)
    (hf : Irreducible f)
    (hdeg : f.natDegree = 3)
    (hN : N ≠ 0)
    (hroot : Polynomial.aeval α f = 0)
    (hvanish : (Polynomial.X - Polynomial.C α) ^ h ∣
      N.map (algebraMap ℚ ℝ)) :
    f ^ h ∣ N := by
  have hf0 : f ≠ 0 := by
    intro hzero
    subst f
    norm_num at hdeg

  -- Normalize `f` to a monic annihilating polynomial, giving integrality of α.
  let fm : Polynomial ℚ := Polynomial.C (f.leadingCoeff)⁻¹ * f
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hfmMonic : fm.Monic := by
    change (Polynomial.C (f.leadingCoeff)⁻¹ * f).leadingCoeff = 1
    simp [hlc]
  have hfmRoot : Polynomial.aeval α fm = 0 := by
    simp [fm, hroot]
  have hαint : IsIntegral ℚ α := ⟨fm, hfmMonic, hfmRoot⟩

  -- An irreducible annihilator is associated to the minimal polynomial.
  have hrootDvd : ∀ {P : Polynomial ℚ},
      Polynomial.aeval α P = 0 → f ∣ P := by
    intro P hP
    have hm_f : minpoly ℚ α ∣ f := by
      first
      | exact minpoly.dvd hαint hroot
      | exact minpoly.dvd hαint f hroot
      | exact minpoly.dvd _ hroot
      | exact minpoly.dvd _ _ hroot
      | exact minpoly.dvd ℚ α hαint hroot
      | exact minpoly.dvd (R := ℚ) hαint hroot
      | exact (minpoly.dvd hαint).2 hroot
      | exact (minpoly.dvd hαint).mpr hroot
    have hm_P : minpoly ℚ α ∣ P := by
      first
      | exact minpoly.dvd hαint hP
      | exact minpoly.dvd hαint P hP
      | exact minpoly.dvd _ hP
      | exact minpoly.dvd _ _ hP
      | exact minpoly.dvd ℚ α hαint hP
      | exact minpoly.dvd (R := ℚ) hαint hP
      | exact (minpoly.dvd hαint).2 hP
      | exact (minpoly.dvd hαint).mpr hP
    have hm_irred : Irreducible (minpoly ℚ α) := by
      first
      | exact minpoly.irreducible hαint
      | exact minpoly.irreducible (R := ℚ) hαint
      | exact minpoly.irreducible ℚ α hαint
    obtain ⟨k, hfk⟩ := hm_f
    have hkUnit : IsUnit k := by
      rcases hf.isUnit_or_isUnit hfk with hmUnit | hkUnit
      · first
        | exact (hm_irred.not_isUnit hmUnit).elim
        | exact (hm_irred.1 hmUnit).elim
      · exact hkUnit
    have hfm : f ∣ minpoly ℚ α := by
      rcases hkUnit with ⟨u, rfl⟩
      refine ⟨(↑(u⁻¹) : Polynomial ℚ), ?_⟩
      rw [hfk]
      simp [mul_assoc]
    exact hfm.trans hm_P

  let L : Polynomial ℝ := Polynomial.X - Polynomial.C α
  have hL0 : L ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hzero
    simpa [L] using hc

  have hfMapRoot : (f.map (algebraMap ℚ ℝ)).eval α = 0 := by
    simpa [Polynomial.aeval_def] using hroot
  have hLf : L ∣ f.map (algebraMap ℚ ℝ) := by
    dsimp [L]
    exact (Polynomial.dvd_iff_isRoot).2 hfMapRoot
  obtain ⟨S, hfS⟩ := hLf

  -- The cubic derivative is nonzero, and an irreducible cubic cannot divide it.
  have hcoeff3 : f.coeff 3 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hfDeriv0 : f.derivative ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) hzero
    apply hcoeff3
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero, mul_eq_zero] at hc
    rcases hc with hc | h3
    · exact hc
    · norm_num at h3
  have hfDerivDegree : f.derivative.natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_derivative_le f
    omega
  have hDerivRootNe : Polynomial.aeval α f.derivative ≠ 0 := by
    intro hzero
    have hfd : f ∣ f.derivative := hrootDvd hzero
    have hle := Polynomial.natDegree_le_of_dvd hfd hfDeriv0
    omega
  have hMapDerivRootNe :
      (f.map (algebraMap ℚ ℝ)).derivative.eval α ≠ 0 := by
    intro hzero
    apply hDerivRootNe
    simpa [Polynomial.aeval_def] using hzero

  -- In `f.map = (X - α) * S`, the cofactor is nonzero at α.
  have hSRootNe : S.eval α ≠ 0 := by
    intro hzero
    apply hMapDerivRootNe
    rw [hfS]
    simp [L, hzero]

  -- Cancellation of a power of `X - α` from a product whose left factor is
  -- nonzero at α.  This is kept local so it does not add a top-level theorem.
  have hcancel : ∀ n : ℕ, ∀ A B : Polynomial ℝ,
      A.eval α ≠ 0 → L ^ n ∣ A * B → L ^ n ∣ B := by
    intro n
    induction n with
    | zero =>
        intro A B hA hAB
        simp
    | succ n ih =>
        intro A B hA hAB
        have hLpow : L ∣ L ^ (n + 1) := by
          refine ⟨L ^ n, ?_⟩
          simp [pow_succ, mul_comm]
        have hLAB : L ∣ A * B := hLpow.trans hAB
        have hABRoot : (A * B).eval α = 0 := by
          obtain ⟨R, hR⟩ := hLAB
          rw [hR]
          simp [L]
        have hBRoot : B.eval α = 0 := by
          have hmul : A.eval α * B.eval α = 0 := by
            simpa using hABRoot
          exact (mul_eq_zero.mp hmul).resolve_left hA
        have hLB : L ∣ B := by
          dsimp [L]
          exact (Polynomial.dvd_iff_isRoot).2 hBRoot
        obtain ⟨B', hB'⟩ := hLB
        obtain ⟨R, hR⟩ := hAB
        have hEqL : L * (A * B') = L * (L ^ n * R) := by
          calc
            L * (A * B') = A * (L * B') := by ring
            _ = A * B := by rw [← hB']
            _ = L ^ (n + 1) * R := hR
            _ = L * (L ^ n * R) := by
              rw [pow_succ]
              ring
        have hEq : A * B' = L ^ n * R :=
          mul_left_cancel₀ hL0 hEqL
        have hpowAB' : L ^ n ∣ A * B' := ⟨R, hEq⟩
        have hpowB' : L ^ n ∣ B' := ih A B' hA hpowAB'
        obtain ⟨T, hT⟩ := hpowB'
        refine ⟨T, ?_⟩
        calc
          B = L * B' := hB'
          _ = L * (L ^ n * T) := by rw [hT]
          _ = L ^ (n + 1) * T := by
            rw [pow_succ]
            ring

  induction h generalizing N with
  | zero =>
      exact one_dvd N
  | succ h ih =>
      have hLpow : L ∣ L ^ (h + 1) := by
        refine ⟨L ^ h, ?_⟩
        simp [pow_succ, mul_comm]
      have hLN : L ∣ N.map (algebraMap ℚ ℝ) := hLpow.trans hvanish
      have hNMapRoot : (N.map (algebraMap ℚ ℝ)).eval α = 0 := by
        obtain ⟨R, hR⟩ := hLN
        rw [hR]
        simp [L]
      have hNRoot : Polynomial.aeval α N = 0 := by
        simpa [Polynomial.aeval_def] using hNMapRoot
      have hfN : f ∣ N := hrootDvd hNRoot
      obtain ⟨Q, hNQ⟩ := hfN
      have hQ0 : Q ≠ 0 := by
        intro hzero
        apply hN
        rw [hNQ, hzero]
        simp

      obtain ⟨R, hR⟩ := hvanish
      have hEqL :
          L * (S * Q.map (algebraMap ℚ ℝ)) =
            L * (L ^ h * R) := by
        calc
          L * (S * Q.map (algebraMap ℚ ℝ)) =
              (f.map (algebraMap ℚ ℝ)) * Q.map (algebraMap ℚ ℝ) := by
                rw [hfS]
                ring
          _ = (f * Q).map (algebraMap ℚ ℝ) := by simp
          _ = N.map (algebraMap ℚ ℝ) := by rw [hNQ]
          _ = L ^ (h + 1) * R := hR
          _ = L * (L ^ h * R) := by
            rw [pow_succ]
            ring
      have hEq : S * Q.map (algebraMap ℚ ℝ) = L ^ h * R :=
        mul_left_cancel₀ hL0 hEqL
      have hSQ : L ^ h ∣ S * Q.map (algebraMap ℚ ℝ) := ⟨R, hEq⟩
      have hQvanish : L ^ h ∣ Q.map (algebraMap ℚ ℝ) :=
        hcancel h S (Q.map (algebraMap ℚ ℝ)) hSRootNe hSQ
      have hQpow : f ^ h ∣ Q := ih Q hQ0 hQvanish
      obtain ⟨T, hT⟩ := hQpow
      refine ⟨T, ?_⟩
      calc
        N = f * Q := hNQ
        _ = f * (f ^ h * T) := by rw [hT]
        _ = f ^ (h + 1) * T := by
          rw [pow_succ]
          ring

/-- The multiplicity theorem gives the cubic degree floor `3h ≤ deg N`. -/
theorem irreducible_cubic_degree_floor
    (f N : Polynomial ℚ) (α : ℝ) (h : ℕ)
    (hf : Irreducible f)
    (hdeg : f.natDegree = 3)
    (hN : N ≠ 0)
    (hroot : Polynomial.aeval α f = 0)
    (hvanish : (Polynomial.X - Polynomial.C α) ^ h ∣
      N.map (algebraMap ℚ ℝ)) :
    3 * h ≤ N.natDegree := by
  have hdvd : f ^ h ∣ N :=
    irreducible_cubic_pow_dvd f N α h hf hdeg hN hroot hvanish
  have hle : (f ^ h).natDegree ≤ N.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hN
  simpa [Polynomial.natDegree_pow, hdeg, Nat.mul_comm] using hle

/--
Layer-2 satisfier for both Part-A theorems: `X³ - 2`, its square, and the
positive real cube root of `2`.  The degree floor is attained exactly.
-/
theorem cubic_floor_exists_nontrivial_satisfier :
    ∃ (f N : Polynomial ℚ) (h : ℕ) (α : ℝ),
      Irreducible f ∧
      f.natDegree = 3 ∧
      N ≠ 0 ∧
      Polynomial.aeval α f = 0 ∧
      (Polynomial.X - Polynomial.C α) ^ h ∣
        N.map (algebraMap ℚ ℝ) ∧
      f ^ h ∣ N ∧
      3 * h = N.natDegree := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 - 2
  let N : Polynomial ℚ := f ^ 2
  let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  refine ⟨f, N, 2, α, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Irreducibility of `X^3 - 2` over `ℚ`: degree 3 with no rational root.
    have hfdeg : f.natDegree = 3 := by dsimp [f]; compute_degree!
    have hfne : f ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
      norm_num [f] at this
    have hnoroot : ∀ r : ℚ, f.eval r ≠ 0 := by
      intro r hr
      have hcube : r ^ 3 = 2 := by
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_ofNat, sub_eq_zero] at hr
        exact hr
      have hnum : (r.num : ℤ) ^ 3 = 2 * (r.den : ℤ) ^ 3 := by
        have hq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        have hrq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
        rw [← hrq, div_pow, div_eq_iff (pow_ne_zero 3 hq)] at hcube
        exact_mod_cast hcube
      have hnat : r.num.natAbs ^ 3 = 2 * r.den ^ 3 := by
        have habs := congrArg Int.natAbs hnum
        simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
      have h2dvd_pow : 2 ∣ r.num.natAbs ^ 3 := ⟨r.den ^ 3, hnat⟩
      have h2dvd_num : 2 ∣ r.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_pow
      rcases h2dvd_num with ⟨k, hk⟩
      have h2dvd_den_pow : 2 ∣ r.den ^ 3 := by
        have h2eq : 2 * r.den ^ 3 = 2 * (2 * (2 * k ^ 3)) := by
          rw [← hnat, hk]; ring
        exact ⟨2 * k ^ 3, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq⟩
      have h2dvd_den : 2 ∣ r.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_den_pow
      have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
      have h21 : 2 ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd ⟨k, hk⟩ h2dvd_den
      omega
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hfne hab
      have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hfne hab
      have hdegsum : a.natDegree + b.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hfdeg]
      have hlin_no : ∀ p : Polynomial ℚ, p ∣ f → p.natDegree ≠ 1 := by
        intro p hp hdeg1
        have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro hp0; rw [hp0] at hdeg1; simp at hdeg1)
        let r : ℚ := -(p.coeff 0) / p.leadingCoeff
        have hpeval : p.eval r = 0 := by
          have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
          rw [hp_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          have h1 : p.coeff 1 = p.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdeg1]
          rw [h1]
          field_simp [hlc]
          ring
        obtain ⟨q, hq⟩ := hp
        apply hnoroot r
        rw [hq, Polynomial.eval_mul, hpeval, zero_mul]
      by_cases ha : a.natDegree = 0
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree ha0 ▸ by simp [ha])
      · by_cases hb : b.natDegree = 0
        · right
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hb0 ▸ by simp [hb])
        · exfalso
          have : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
          rcases this with ha1 | hb1
          · exact hlin_no a ⟨b, hab⟩ ha1
          · exact hlin_no b ⟨a, by rw [mul_comm]; exact hab⟩ hb1
  · dsimp [f]; compute_degree!
  · intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    norm_num [N, f] at this
  · have hcube : α ^ (3 : ℕ) = 2 := by
      dsimp [α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [f, hcube, map_ofNat]
  · have hfroot : (f.map (algebraMap ℚ ℝ)).eval α = 0 := by
      have hcube : α ^ (3 : ℕ) = 2 := by
        dsimp [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp [f, hcube, map_ofNat]
    have hlin : Polynomial.X - Polynomial.C α ∣
        f.map (algebraMap ℚ ℝ) :=
      (Polynomial.dvd_iff_isRoot).2 hfroot
    obtain ⟨Q, hQ⟩ := hlin
    refine ⟨Q ^ 2, ?_⟩
    simp [N, hQ]
    ring
  · exact dvd_rfl
  · have hfdeg : f.natDegree = 3 := by dsimp [f]; compute_degree!
    dsimp [N]
    rw [Polynomial.natDegree_pow, hfdeg]

/--
Layer-2 necessity witness: after dropping irreducibility, a reducible cubic can
vanish at `1` while a linear `N` has the required first-order zero.  Both the
power-divisibility conclusion and the degree floor fail.
-/
theorem cubic_floor_exists_counterexample_without_irreducible :
    ∃ (f N : Polynomial ℚ) (h : ℕ) (α : ℝ),
      f.natDegree = 3 ∧
      N ≠ 0 ∧
      Polynomial.aeval α f = 0 ∧
      (Polynomial.X - Polynomial.C α) ^ h ∣
        N.map (algebraMap ℚ ℝ) ∧
      ¬ f ^ h ∣ N ∧
      ¬ 3 * h ≤ N.natDegree := by
  let f : Polynomial ℚ :=
    (Polynomial.X - 1) * (Polynomial.X ^ 2 + 1)
  let N : Polynomial ℚ := Polynomial.X - 1
  have hfdeg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hNdeg : N.natDegree = 1 := by dsimp [N]; compute_degree!
  have hNne : N ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    norm_num [N] at this
  refine ⟨f, N, 1, 1, hfdeg, hNne, ?_, ?_, ?_, ?_⟩
  · simp [f]
  · refine ⟨1, ?_⟩
    simp [N]
  · intro hdvd
    have hle : (f ^ 1).natDegree ≤ N.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hNne
    rw [pow_one, hfdeg, hNdeg] at hle
    omega
  · rw [hNdeg]; omega

/-! ## Part B: rational-gap obstruction -/

/--
Two distinct rational approximants obey the determinant gap.  Combining it
with the two approximation inequalities and `q₁ ≤ q₂` yields the scaled lower
bound used to exclude a second denominator in the intermediate power window.
-/
theorem rational_gap_lower_bound
    (γ : ℝ) (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) (C κ : ℝ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hC : 0 < C) (hκ : 2 < κ)
    (hdistinct : (p₁ : ℝ) / (q₁ : ℝ) ≠
      (p₂ : ℝ) / (q₂ : ℝ))
    (happrox₁ : |γ - (p₁ : ℝ) / (q₁ : ℝ)| ≤
      C * (q₁ : ℝ) ^ (-κ))
    (happrox₂ : |γ - (p₂ : ℝ) / (q₂ : ℝ)| ≤
      C * (q₂ : ℝ) ^ (-κ))
    (hqorder : q₁ ≤ q₂) :
    1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ∧
    1 ≤ 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have hqorderR : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hqorder
  let z : ℤ := p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)
  have hz : z ≠ 0 := by
    intro hzero
    apply hdistinct
    apply (div_eq_div_iff hq₁pos.ne' hq₂pos.ne').2
    have hcross : p₁ * (q₂ : ℤ) = p₂ * (q₁ : ℤ) := by
      exact sub_eq_zero.mp hzero
    exact_mod_cast hcross
  have hzabsZ : (1 : ℤ) ≤ |z| := by
    by_cases hznonneg : 0 ≤ z
    · rw [abs_of_nonneg hznonneg]
      omega
    · have hzneg : z < 0 := lt_of_not_ge hznonneg
      rw [abs_of_neg hzneg]
      omega
  have hzabsR : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast hzabsZ
  have hfrac :
      (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
        (z : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    dsimp [z]
    push_cast
    field_simp [hq₁pos.ne', hq₂pos.ne']
    <;> ring
  have hprodpos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
    mul_pos hq₁pos hq₂pos
  have hgap :
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| := by
    rw [hfrac, abs_div, abs_of_pos hprodpos]
    exact div_le_div_of_nonneg_right hzabsR hprodpos.le

  have hpow : (q₂ : ℝ) ^ (-κ) ≤ (q₁ : ℝ) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hq₁pos hqorderR (by linarith)
  have htri :
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
        |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
          |γ - (p₂ : ℝ) / (q₂ : ℝ)| := by
    calc
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| =
          |(((p₁ : ℝ) / (q₁ : ℝ)) - γ) +
            (γ - ((p₂ : ℝ) / (q₂ : ℝ)))| := by congr 1; ring
      _ ≤ |((p₁ : ℝ) / (q₁ : ℝ)) - γ| +
          |γ - ((p₂ : ℝ) / (q₂ : ℝ))| := abs_add_le _ _
      _ = |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
          |γ - (p₂ : ℝ) / (q₂ : ℝ)| := by
            rw [abs_sub_comm ((p₁ : ℝ) / (q₁ : ℝ)) γ]
  have hupper :
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
        2 * C * (q₁ : ℝ) ^ (-κ) := by
    calc
      |((p₁ : ℝ) / (q₁ : ℝ)) - ((p₂ : ℝ) / (q₂ : ℝ))| ≤
          |γ - (p₁ : ℝ) / (q₁ : ℝ)| +
            |γ - (p₂ : ℝ) / (q₂ : ℝ)| := htri
      _ ≤ C * (q₁ : ℝ) ^ (-κ) + C * (q₂ : ℝ) ^ (-κ) :=
        add_le_add happrox₁ happrox₂
      _ ≤ C * (q₁ : ℝ) ^ (-κ) + C * (q₁ : ℝ) ^ (-κ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC.le)
      _ = 2 * C * (q₁ : ℝ) ^ (-κ) := by ring

  have hcombined :
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤
        2 * C * (q₁ : ℝ) ^ (-κ) := hgap.trans hupper
  have hscaled :
      1 ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
        ((q₁ : ℝ) * (q₂ : ℝ)) := by
    calc
      1 = (1 / ((q₁ : ℝ) * (q₂ : ℝ))) *
          ((q₁ : ℝ) * (q₂ : ℝ)) := by field_simp [hprodpos.ne']
      _ ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
          ((q₁ : ℝ) * (q₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hcombined hprodpos.le
  have hshift :
      (q₁ : ℝ) ^ (1 - κ) =
        (q₁ : ℝ) * (q₁ : ℝ) ^ (-κ) := by
    calc
      (q₁ : ℝ) ^ (1 - κ) =
          (q₁ : ℝ) ^ ((1 : ℝ) + (-κ)) := by congr 1 <;> ring
      _ = (q₁ : ℝ) ^ (1 : ℝ) * (q₁ : ℝ) ^ (-κ) := by
        first
        | rw [Real.rpow_add (by positivity)]
        | rw [Real.rpow_add]
      _ = (q₁ : ℝ) * (q₁ : ℝ) ^ (-κ) := by simp
  refine ⟨hgap, ?_⟩
  calc
    1 ≤ (2 * C * (q₁ : ℝ) ^ (-κ)) *
        ((q₁ : ℝ) * (q₂ : ℝ)) := hscaled
    _ = 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
      rw [hshift]
      ring

/-- Layer-2 satisfier for the rational-gap theorem. -/
theorem rational_gap_exists_nontrivial_satisfier :
    ∃ (γ : ℝ) (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) (C κ : ℝ),
      1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 0 < C ∧ 2 < κ ∧
      (p₁ : ℝ) / (q₁ : ℝ) ≠ (p₂ : ℝ) / (q₂ : ℝ) ∧
      |γ - (p₁ : ℝ) / (q₁ : ℝ)| ≤ C * (q₁ : ℝ) ^ (-κ) ∧
      |γ - (p₂ : ℝ) / (q₂ : ℝ)| ≤ C * (q₂ : ℝ) ^ (-κ) ∧
      q₁ ≤ q₂ ∧
      1 ≤ 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
  refine ⟨(1 : ℝ) / 2, 0, 1, 1, 1, 1, 3, ?_⟩
  norm_num <;> positivity

/--
Layer-2 necessity witness: all hypotheses except distinctness hold, while the
scaled conclusion is `1 ≤ 2/5`, hence false.
-/
theorem rational_gap_exists_counterexample_without_distinct :
    ∃ (γ : ℝ) (p₁ p₂ : ℤ) (q₁ q₂ : ℕ) (C κ : ℝ),
      1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 0 < C ∧ 2 < κ ∧
      (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) ∧
      |γ - (p₁ : ℝ) / (q₁ : ℝ)| ≤ C * (q₁ : ℝ) ^ (-κ) ∧
      |γ - (p₂ : ℝ) / (q₂ : ℝ)| ≤ C * (q₂ : ℝ) ^ (-κ) ∧
      q₁ ≤ q₂ ∧
      ¬ 1 ≤ 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ) := by
  refine ⟨0, 0, 0, 1, 2, (1 : ℝ) / 10, 5, ?_⟩
  norm_num <;> positivity

/-! ## Part C: cubic covariant Halley identities -/

def fα : Polynomial ℤ := Polynomial.X ^ 3 - 2

def Pα : Polynomial ℤ := Polynomial.X ^ 4 + 4 * Polynomial.X

def Qα : Polynomial ℤ := 2 * Polynomial.X ^ 3 + 2

def fβ : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.X - 1

def Pβ : Polynomial ℤ :=
  9 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 +
    18 * Polynomial.X ^ 2 + 18 * Polynomial.X + 1

def Qβ : Polynomial ℤ :=
  3 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 3 +
    6 * Polynomial.X ^ 2 + 6 * Polynomial.X + 8

def Hβ : Polynomial ℤ :=
  3 * Polynomial.X ^ 2 + 9 * Polynomial.X + 1

/-- The three pure-cubic Halley covariant identities. -/
theorem halley_pure_identities :
    Polynomial.X * Qα - Pα = Polynomial.X * fα ∧
    Pα.derivative * Qα - Pα * Qα.derivative = 2 * fα ^ 2 ∧
    Pα ^ 3 - 2 * Qα ^ 3 =
      (Polynomial.X ^ 3 + 2) * fα ^ 3 := by
  constructor
  · simp [fα, Pα, Qα] <;> ring
  constructor
  · simp [fα, Pα, Qα] <;> ring
  · simp [fα, Pα, Qα] <;> ring

/-- Layer-2 satisfier for the pure identities, including nonzero data. -/
theorem halley_pure_exists_nontrivial_satisfier :
    fα ≠ 0 ∧ Pα ≠ 0 ∧ Qα ≠ 0 ∧
    Polynomial.X * Qα - Pα = Polynomial.X * fα ∧
    Pα.derivative * Qα - Pα * Qα.derivative = 2 * fα ^ 2 ∧
    Pα ^ 3 - 2 * Qα ^ 3 =
      (Polynomial.X ^ 3 + 2) * fα ^ 3 := by
  have hf : fα ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 3) hzero
    norm_num [fα] at hc
  have hP : Pα ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 4) hzero
    norm_num [Pα, Polynomial.coeff_X] at hc
  have hQ : Qα ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 3) hzero
    norm_num [Qα] at hc
  rcases halley_pure_identities with ⟨h1, h2, h3⟩
  exact ⟨hf, hP, hQ, h1, h2, h3⟩

/--
Layer-2 coefficient-necessity check for the pure package: perturbing `Pα` by
its constant coefficient `+1` already destroys the first identity.
-/
theorem halley_pure_exists_counterexample_without_key_coefficients :
    ∃ P : Polynomial ℤ,
      P = Pα + 1 ∧
      Polynomial.X * Qα - P ≠ Polynomial.X * fα := by
  refine ⟨Pα + 1, rfl, ?_⟩
  intro hbad
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hbad
  norm_num [fα, Pα, Qα] at hc

/-- The three plastic-cubic Halley covariant identities. -/
theorem halley_plastic_identities :
    Polynomial.X * Qβ - Pβ = Hβ * fβ ∧
    Pβ.derivative * Qβ - Pβ * Qβ.derivative = 138 * fβ ^ 2 ∧
    Pβ ^ 3 - Pβ * Qβ ^ 2 - Qβ ^ 3 =
      23 * (27 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 +
        27 * Polynomial.X + 25) * fβ ^ 3 := by
  constructor
  · simp [fβ, Pβ, Qβ, Hβ] <;> ring
  constructor
  · simp [fβ, Pβ, Qβ] <;> ring
  · simp [fβ, Pβ, Qβ] <;> ring

/-- Layer-2 satisfier for the plastic identities, including nonzero data. -/
theorem halley_plastic_exists_nontrivial_satisfier :
    fβ ≠ 0 ∧ Pβ ≠ 0 ∧ Qβ ≠ 0 ∧ Hβ ≠ 0 ∧
    Polynomial.X * Qβ - Pβ = Hβ * fβ ∧
    Pβ.derivative * Qβ - Pβ * Qβ.derivative = 138 * fβ ^ 2 ∧
    Pβ ^ 3 - Pβ * Qβ ^ 2 - Qβ ^ 3 =
      23 * (27 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 +
        27 * Polynomial.X + 25) * fβ ^ 3 := by
  have hf : fβ ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.eval 0) hzero
    norm_num [fβ] at hc
  have hP : Pβ ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.eval 1) hzero
    norm_num [Pβ] at hc
  have hQ : Qβ ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.eval 1) hzero
    norm_num [Qβ] at hc
  have hH : Hβ ≠ 0 := by
    intro hzero
    have hc := congrArg (fun p : Polynomial ℤ => p.eval 1) hzero
    norm_num [Hβ] at hc
  rcases halley_plastic_identities with ⟨h1, h2, h3⟩
  exact ⟨hf, hP, hQ, hH, h1, h2, h3⟩

/--
Layer-2 coefficient-necessity check for the plastic package: perturbing `Pβ`
by `+1` destroys the first identity.
-/
theorem halley_plastic_exists_counterexample_without_key_coefficients :
    ∃ P : Polynomial ℤ,
      P = Pβ + 1 ∧
      Polynomial.X * Qβ - P ≠ Hβ * fβ := by
  refine ⟨Pβ + 1, rfl, ?_⟩
  intro hbad
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hbad
  norm_num [fβ, Pβ, Qβ, Hβ] at hc

/--
The balanced family has contact/degree ratio at least `24/7`; under positive
contact it is strictly larger than `3`.
-/
theorem balanced_factor_ratio_ge_24_7 (c b : ℕ) :
    24 * (7 * c + 2 * b) ≤ 7 * (24 * c + 7 * b) ∧
    (0 < 7 * c + 2 * b →
      3 * (7 * c + 2 * b) < 24 * c + 7 * b) := by
  omega

/-- Layer-2 satisfier: `c = 1, b = 0` attains the exact ratio `24/7`. -/
theorem balanced_ratio_exists_nontrivial_satisfier :
    ∃ c b : ℕ,
      0 < 7 * c + 2 * b ∧
      24 * (7 * c + 2 * b) = 7 * (24 * c + 7 * b) ∧
      3 * (7 * c + 2 * b) < 24 * c + 7 * b := by
  exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- Layer-2 necessity witness: without positivity, the strict inequality fails. -/
theorem balanced_ratio_counterexample_without_pos :
    ∃ c b : ℕ,
      ¬ 0 < 7 * c + 2 * b ∧
      ¬ 3 * (7 * c + 2 * b) < 24 * c + 7 * b := by
  exact ⟨0, 0, by norm_num, by norm_num⟩

/-! ## Axiom audit -/

#print axioms irreducible_cubic_pow_dvd
#print axioms irreducible_cubic_degree_floor
#print axioms cubic_floor_exists_nontrivial_satisfier
#print axioms cubic_floor_exists_counterexample_without_irreducible

#print axioms rational_gap_lower_bound
#print axioms rational_gap_exists_nontrivial_satisfier
#print axioms rational_gap_exists_counterexample_without_distinct

#print axioms halley_pure_identities
#print axioms halley_pure_exists_nontrivial_satisfier
#print axioms halley_pure_exists_counterexample_without_key_coefficients

#print axioms halley_plastic_identities
#print axioms halley_plastic_exists_nontrivial_satisfier
#print axioms halley_plastic_exists_counterexample_without_key_coefficients

#print axioms balanced_factor_ratio_ge_24_7
#print axioms balanced_ratio_exists_nontrivial_satisfier
#print axioms balanced_ratio_counterexample_without_pos

end Wave14Front1
