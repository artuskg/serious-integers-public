import AbcInequalityRationals
import SzpiroConjectureSharp

/-
W10-02: verified partial development, not a completion of OverRationals.

The archive definitions are imported unchanged. Tate-form existence,
unconditional conductor lower bounds, the global ABC assembly, and the
bad-prime local-index bound are not established here.

The integral-parameter arguments adapt Mathlib's Reduction.lean:
Copyright (c) 2025 Bryan Wang. Released under Apache 2.0.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/- Integral parameters of a change of variables. -/

namespace W10IntegralChange
open WeierstrassCurve Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W W' : WeierstrassCurve K} [IsIntegral R W] [IsIntegral R W']
  {CK : VariableChange K} (hCK : CK • W = W')
  {u : R} (hu : algebraMap R K u = CK.u)

include hCK hu

private lemma r_integral_of_integral_u : ∃ r : R, algebraMap R K r = CK.r := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - C (integralModel R W).b₄ * X ^ 2 -
    C (u ^ 6 * (integralModel R W').b₆ + 2 * (integralModel R W).b₆) * X -
    C ((integralModel R W).b₈ - u ^ 8 * (integralModel R W').b₈), by monicity!, ?_⟩
  simp [map_ofNat, hu, ← hCK, integralModel_b₄_eq, integralModel_b₆_eq,
    integralModel_b₈_eq, variableChange_b₆, variableChange_b₈]
  ring1

private lemma s_integral_of_integral_u : ∃ s : R, algebraMap R K s = CK.s := by
  rcases r_integral_of_integral_u hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 + C (integralModel R W).a₁ * X +
    C (u ^ 2 * (integralModel R W').a₂ - (integralModel R W).a₂ - 3 * r), by monicity!, ?_⟩
  simp [map_ofNat, hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq,
    variableChange_a₂]
  ring1

private lemma t_integral_of_integral_u : ∃ t : R, algebraMap R K t = CK.t := by
  rcases r_integral_of_integral_u hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 +
    C ((integralModel R W).a₃ + r * (integralModel R W).a₁) * X +
    C (u ^ 6 * (integralModel R W').a₆ - (integralModel R W).a₆ - r * (integralModel R W).a₄
      - r ^ 2 * (integralModel R W).a₂ - r ^ 3), by monicity!, ?_⟩
  simp [hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₃_eq,
    integralModel_a₄_eq, integralModel_a₆_eq, variableChange_a₆]
  ring1

theorem parameters_integral_of_integral_u :
    (∃ r : R, algebraMap R K r = CK.r) ∧
    (∃ s : R, algebraMap R K s = CK.s) ∧
    (∃ t : R, algebraMap R K t = CK.t) :=
  ⟨r_integral_of_integral_u hCK hu,
    s_integral_of_integral_u hCK hu, t_integral_of_integral_u hCK hu⟩

#print axioms parameters_integral_of_integral_u

end W10IntegralChange

/- Integer approximation of integral p-adic shifts. -/

namespace DirectArrowW10IntegralShift

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries.ConductorCount

variable {p : ℕ} [Fact p.Prime]

/-- A p-adic integral shift can be matched by an integer shift modulo any
fixed power of p, without denominators at any other prime. -/
theorem integral_shift_mod_p_pow (W : WeierstrassCurve ℤ)
    (r s t : ℤ_[p]) (n : ℕ) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧
      ((C • W).baseChange ℤ_[p]).map (PadicInt.toZModPow n) =
        ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) •
          W.baseChange ℤ_[p]).map (PadicInt.toZModPow n) := by
  let φ := PadicInt.toZModPow (p := p) n
  let C : VariableChange ℤ := ⟨1, r.appr n, s.appr n, t.appr n⟩
  refine ⟨C, rfl, ?_⟩
  have hr : φ (r.appr n : ℤ_[p]) = φ r := by
    rw [map_natCast]
    rfl
  have hs : φ (s.appr n : ℤ_[p]) = φ s := by
    rw [map_natCast]
    rfl
  have ht : φ (t.appr n : ℤ_[p]) = φ t := by
    rw [map_natCast]
    rfl
  have hC : (C.baseChange ℤ_[p]).map φ =
      (⟨1, r, s, t⟩ : VariableChange ℤ_[p]).map φ := by
    ext
    · simp [C, VariableChange.baseChange, VariableChange.map]
    · change φ ((r.appr n : ℤ) : ℤ_[p]) = φ r
      simpa only [Int.cast_natCast] using hr
    · change φ ((s.appr n : ℤ) : ℤ_[p]) = φ s
      simpa only [Int.cast_natCast] using hs
    · change φ ((t.appr n : ℤ) : ℤ_[p]) = φ t
      simpa only [Int.cast_natCast] using ht
  change ((C • W).baseChange ℤ_[p]).map φ =
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map φ
  calc
    ((C • W).baseChange ℤ_[p]).map φ =
        (C.baseChange ℤ_[p]).map φ • (W.baseChange ℤ_[p]).map φ := by
      simp only [WeierstrassCurve.baseChange, VariableChange.baseChange,
        ← WeierstrassCurve.map_variableChange]
    _ = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]).map φ •
        (W.baseChange ℤ_[p]).map φ := by rw [hC]
    _ = ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) •
        W.baseChange ℤ_[p]).map φ :=
      WeierstrassCurve.map_variableChange _ _ _

private theorem integer_order_of_residue_eq {a : ℤ} {b : ℤ_[p]} {e n : ℕ}
    (hen : e ≤ n)
    (heq : PadicInt.toZModPow n (a : ℤ_[p]) = PadicInt.toZModPow n b)
    (hb : (p : ℤ_[p]) ^ e ∣ b) : (p : ℤ) ^ e ∣ a := by
  have hd : (p : ℤ_[p]) ^ n ∣ (a : ℤ_[p]) - b := by
    apply Ideal.mem_span_singleton.mp
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, heq, sub_self]
  have hd' : (p : ℤ_[p]) ^ e ∣ (a : ℤ_[p]) - b :=
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) hen) hd
  apply (PadicInt.pow_p_dvd_int_iff e a).mp
  simpa only [sub_add_cancel] using dvd_add hd' hb

/-- Matching an integral p-adic shift modulo p^6 transfers all five
coefficient orders needed to divide an integral equation by p. -/
theorem integral_shift_descends_scaling_orders (W : WeierstrassCurve ℤ)
    (r s t : ℤ_[p])
    (h : HasCoefficientOrders
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧
      (p : ℤ) ^ 1 ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧
      (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨C, hCu, hC⟩ := integral_shift_mod_p_pow W r s t 6
  refine ⟨C, hCu, ?_, ?_, ?_, ?_, ?_⟩
  · have ha := congrArg WeierstrassCurve.a₁ hC
    change PadicInt.toZModPow 6 ((C • W).a₁ : ℤ_[p]) = _ at ha
    exact integer_order_of_residue_eq (by omega) ha h.1
  · have ha := congrArg WeierstrassCurve.a₂ hC
    change PadicInt.toZModPow 6 ((C • W).a₂ : ℤ_[p]) = _ at ha
    exact integer_order_of_residue_eq (by omega) ha h.2.1
  · have ha := congrArg WeierstrassCurve.a₃ hC
    change PadicInt.toZModPow 6 ((C • W).a₃ : ℤ_[p]) = _ at ha
    exact integer_order_of_residue_eq (by omega) ha h.2.2.1
  · have ha := congrArg WeierstrassCurve.a₄ hC
    change PadicInt.toZModPow 6 ((C • W).a₄ : ℤ_[p]) = _ at ha
    exact integer_order_of_residue_eq (by omega) ha h.2.2.2.1
  · have ha := congrArg WeierstrassCurve.a₆ hC
    change PadicInt.toZModPow 6 ((C • W).a₆ : ℤ_[p]) = _ at ha
    exact integer_order_of_residue_eq (by omega) ha h.2.2.2.2

#print axioms integral_shift_mod_p_pow
#print axioms integral_shift_descends_scaling_orders

end DirectArrowW10IntegralShift

/- Global minimality excludes an integral scaling. -/

namespace DirectArrowW10MinimalityScaling

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

private theorem integral_division_model (W : WeierstrassCurve ℤ) (q : ℤ)
    (hq : q ≠ 0)
    (h : q ^ 1 ∣ W.a₁ ∧ q ^ 2 ∣ W.a₂ ∧ q ^ 3 ∣ W.a₃ ∧
      q ^ 4 ∣ W.a₄ ∧ q ^ 6 ∣ W.a₆) :
    ∃ (W₂ : WeierstrassCurve ℤ) (S : VariableChange ℚ),
      W₂.baseChange ℚ = S • W.baseChange ℚ ∧ W.Δ = q ^ 12 * W₂.Δ := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, ⟨a₆, h₆⟩⟩ := h
  let W₂ : WeierstrassCurve ℤ := ⟨a₁, a₂, a₃, a₄, a₆⟩
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine ⟨W₂, ⟨Units.mk0 (q : ℚ) hqQ, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;>
      simp [W₂, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.variableChange_def, h₁, h₂, h₃, h₄, h₆, hqQ,
        ← mul_assoc]
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h₁, h₂, h₃, h₄, h₆, W₂]
    ring

/-- Global minimality forbids an integral unit shift whose coefficients
all allow division by the powers needed for a nontrivial integral scaling. -/
theorem globallyMinimal_no_divisible_integral_shift
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (q : ℤ) (hq : 1 < q) (C : VariableChange ℤ) (hCu : C.u = 1) :
    ¬ (q ^ 1 ∣ (C • W).a₁ ∧ q ^ 2 ∣ (C • W).a₂ ∧ q ^ 3 ∣ (C • W).a₃ ∧
      q ^ 4 ∣ (C • W).a₄ ∧ q ^ 6 ∣ (C • W).a₆) := by
  intro horders
  obtain ⟨W₂, S, hmodel, hdisc⟩ := integral_division_model (C • W) q (by omega) horders
  have hshift : (C • W).baseChange ℚ = C.baseChange ℚ • W.baseChange ℚ :=
    (WeierstrassCurve.map_variableChange W C (algebraMap ℤ ℚ)).symm
  have hmodel' : W₂.baseChange ℚ = (S * C.baseChange ℚ) • W.baseChange ℚ := by
    rw [mul_smul, ← hshift]
    exact hmodel
  have hmin := hminimal (S * C.baseChange ℚ) W₂ hmodel'
  have hshiftΔ : (C • W).Δ = W.Δ := by
    rw [WeierstrassCurve.variableChange_Δ, hCu]
    simp
  have hd : W.Δ = q ^ 12 * W₂.Δ := by simpa only [hshiftΔ] using hdisc
  have h₂Δ : W₂.Δ ≠ 0 := by
    intro hz
    apply hΔ
    rw [hd, hz, mul_zero]
  have hq₀ : 0 ≤ q := by omega
  have hpow : 1 < q ^ 12 := one_lt_pow₀ hq (by norm_num)
  have habs : |W.Δ| = q ^ 12 * |W₂.Δ| := by
    rw [hd, abs_mul, abs_of_nonneg (pow_nonneg hq₀ 12)]
  rw [habs] at hmin
  have hpos : 0 < |W₂.Δ| := abs_pos.mpr h₂Δ
  have hprod : 0 < (q ^ 12 - 1) * |W₂.Δ| := mul_pos (sub_pos.mpr hpow) hpos
  nlinarith

/-- The same obstruction holds for arbitrary integral p-adic shifts;
matching the shift modulo p^6 produces the global contradiction. -/
theorem globallyMinimal_no_padic_shift_scaling_orders
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W) (r s t : ℤ_[p]) :
    ¬ HasCoefficientOrders
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6 := by
  intro horders
  obtain ⟨C, hCu, hCorders⟩ :=
    DirectArrowW10IntegralShift.integral_shift_descends_scaling_orders W r s t horders
  exact globallyMinimal_no_divisible_integral_shift W hΔ hminimal (p : ℤ)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt) C hCu hCorders

#print axioms globallyMinimal_no_divisible_integral_shift
#print axioms globallyMinimal_no_padic_shift_scaling_orders

end DirectArrowW10MinimalityScaling

/- Global minimality implies local discriminant minimality. -/

namespace DirectArrowW10GlobalLocalMinimality

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

variable {p : ℕ} [Fact p.Prime]

/-- An isomorphism from a globally minimal integer equation to an integral
p-adic equation cannot have positive valuation of its scaling parameter. -/
theorem globallyMinimal_variableChange_u_valuation_nonpos
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    {W' : WeierstrassCurve ℤ_[p]} {C : VariableChange ℚ_[p]}
    (hC : C • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) :
    (C.u : ℚ_[p]).valuation ≤ 0 := by
  by_contra hnot
  have hv : 0 < (C.u : ℚ_[p]).valuation := lt_of_not_ge hnot
  let u : ℤ_[p] := ⟨(C.u : ℚ_[p]),
    (Padic.norm_le_one_iff_val_nonneg _).mpr hv.le⟩
  have hu : algebraMap ℤ_[p] ℚ_[p] u = (C.u : ℚ_[p]) := rfl
  have hu₀ : u ≠ 0 := by
    intro hz
    exact (Units.ne_zero C.u) (congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz)
  have hval : (u.valuation : ℤ) = (C.u : ℚ_[p]).valuation :=
    (PadicInt.valuation_coe u).symm
  have huv : 1 ≤ u.valuation := by omega
  have hpdu : (p : ℤ_[p]) ∣ u := by
    have hh := (PadicInt.mem_span_pow_iff_le_valuation u hu₀ 1).mpr huv
    simpa only [pow_one] using (Ideal.mem_span_singleton.mp hh)
  have hbase : (W.baseChange ℤ_[p]).baseChange ℚ_[p] = W.baseChange ℚ_[p] := by
    ext <;> simp [WeierstrassCurve.baseChange]
  let : WeierstrassCurve.IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) :=
    ⟨⟨W.baseChange ℤ_[p], hbase.symm⟩⟩
  let : WeierstrassCurve.IsIntegral ℤ_[p] (W'.baseChange ℚ_[p]) := ⟨⟨W', rfl⟩⟩
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    W10IntegralChange.parameters_integral_of_integral_u hC hu
  let T : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  let S : VariableChange ℚ_[p] := ⟨C.u, 0, 0, 0⟩
  let V := T • W.baseChange ℤ_[p]
  have hST : S * T.baseChange ℚ_[p] = C := by
    ext <;> simp [S, T, VariableChange.mul_def, VariableChange.baseChange,
      VariableChange.map, hr, hs, ht]
  have hV : V.baseChange ℚ_[p] = S⁻¹ • W'.baseChange ℚ_[p] := by
    calc
      V.baseChange ℚ_[p] = T.baseChange ℚ_[p] • W.baseChange ℚ_[p] := by
        change (T • W.baseChange ℤ_[p]).baseChange ℚ_[p] = _
        rw [WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange]
        change T.baseChange ℚ_[p] • (W.baseChange ℤ_[p]).baseChange ℚ_[p] = _
        rw [hbase]
      _ = S⁻¹ • ((S * T.baseChange ℚ_[p]) • W.baseChange ℚ_[p]) := by
        simp only [mul_smul, inv_smul_smul]
      _ = S⁻¹ • W'.baseChange ℚ_[p] := by rw [hST, hC]
  have hscaled :
      (⟨u ^ 1 * W'.a₁, u ^ 2 * W'.a₂, u ^ 3 * W'.a₃,
        u ^ 4 * W'.a₄, u ^ 6 * W'.a₆⟩ : WeierstrassCurve ℤ_[p]).baseChange ℚ_[p] =
      (⟨(C.u : ℚ_[p]) ^ 1 * (W'.a₁ : ℚ_[p]),
        (C.u : ℚ_[p]) ^ 2 * (W'.a₂ : ℚ_[p]),
        (C.u : ℚ_[p]) ^ 3 * (W'.a₃ : ℚ_[p]),
        (C.u : ℚ_[p]) ^ 4 * (W'.a₄ : ℚ_[p]),
        (C.u : ℚ_[p]) ^ 6 * (W'.a₆ : ℚ_[p])⟩ : WeierstrassCurve ℚ_[p]) := by
    ext <;> rfl
  have hVcoeff : V =
      ⟨u ^ 1 * W'.a₁, u ^ 2 * W'.a₂, u ^ 3 * W'.a₃,
        u ^ 4 * W'.a₄, u ^ 6 * W'.a₆⟩ := by
    apply WeierstrassCurve.map_injective (f := algebraMap ℤ_[p] ℚ_[p])
      (fun _ _ h => Subtype.coe_injective h)
    change V.baseChange ℚ_[p] =
      (⟨u ^ 1 * W'.a₁, u ^ 2 * W'.a₂, u ^ 3 * W'.a₃,
        u ^ 4 * W'.a₄, u ^ 6 * W'.a₆⟩ : WeierstrassCurve ℤ_[p]).baseChange ℚ_[p]
    rw [hV, hscaled]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.variableChange_def, S, VariableChange.inv_def]
  apply DirectArrowW10MinimalityScaling.globallyMinimal_no_padic_shift_scaling_orders
    W hΔ hminimal r s t
  change HasCoefficientOrders V 1 2 3 4 6
  rw [hVcoeff]
  exact ⟨dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpdu 1) _,
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpdu 2) _,
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpdu 3) _,
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpdu 4) _,
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpdu 6) _⟩

/-- Literal global minimality over the integers implies discriminant
minimality among all isomorphic integral p-adic equations, at every prime. -/
theorem globallyMinimal_discriminant_valuation_le
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (W' : WeierstrassCurve ℤ_[p]) (hm : IsModelOf W' (W.baseChange ℚ_[p])) :
    (W.baseChange ℤ_[p]).Δ.valuation ≤ W'.Δ.valuation := by
  obtain ⟨C, hC⟩ := hm
  have hu := globallyMinimal_variableChange_u_valuation_nonpos W hΔ hminimal hC
  let U := W.baseChange ℤ_[p]
  have hUΔ : U.Δ ≠ 0 := by
    simpa [U, WeierstrassCurve.baseChange] using
      (Int.cast_ne_zero.mpr hΔ : (W.Δ : ℤ_[p]) ≠ 0)
  have hd : (W'.Δ : ℚ_[p]) =
      (C.u⁻¹ : ℚ_[p]) ^ 12 * (U.Δ : ℚ_[p]) := by
    have hh := congrArg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ] at hh
    simpa [U, WeierstrassCurve.baseChange, Units.val_inv_eq_inv_val] using hh.symm
  have hv := congrArg Padic.valuation hd
  rw [Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u)))
      (PadicInt.coe_ne_zero.mpr hUΔ), Padic.valuation_pow, Padic.valuation_inv,
      PadicInt.valuation_coe, PadicInt.valuation_coe] at hv
  norm_num only [Nat.cast_ofNat] at hv
  change U.Δ.valuation ≤ W'.Δ.valuation
  omega

#print axioms globallyMinimal_variableChange_u_valuation_nonpos
#print axioms globallyMinimal_discriminant_valuation_le

end DirectArrowW10GlobalLocalMinimality

/- Additive discriminant orders and Ogg feasibility. -/

namespace DirectArrowW10TateAdditive

open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem pow_dvd_mul_orders {R : Type*} [CommRing R] {q x y : R}
    {a b : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y) :
    q ^ (a + b) ∣ x * y := by
  simpa only [pow_add] using mul_dvd_mul hx hy

private theorem pow_dvd_pow_orders {R : Type*} [CommRing R] {q x : R}
    {a : ℕ} (hx : q ^ a ∣ x) (b : ℕ) : q ^ (a * b) ∣ x ^ b := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨c ^ b, ?_⟩
  rw [mul_pow, pow_mul]

private theorem lower_order {R : Type*} [CommRing R] {q x : R}
    {a b : ℕ} (h : a ≤ b) (hx : q ^ b ∣ x) : q ^ a ∣ x :=
  dvd_trans (pow_dvd_pow q h) hx

private theorem b_orders_of_coefficient_orders
    {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ j₂ j₄ j₆ j₈ : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆)
    (h₂₁ : j₂ ≤ i₁ * 2) (h₂₂ : j₂ ≤ i₂)
    (h₄₁ : j₄ ≤ i₄) (h₄₂ : j₄ ≤ i₁ + i₃)
    (h₆₁ : j₆ ≤ i₃ * 2) (h₆₂ : j₆ ≤ i₆)
    (h₈₁ : j₈ ≤ i₁ * 2 + i₆) (h₈₂ : j₈ ≤ i₂ + i₆)
    (h₈₃ : j₈ ≤ i₁ + i₃ + i₄) (h₈₄ : j₈ ≤ i₂ + i₃ * 2)
    (h₈₅ : j₈ ≤ i₄ * 2) :
    (p : ℤ_[p]) ^ j₂ ∣ W.b₂ ∧ (p : ℤ_[p]) ^ j₄ ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ j₆ ∣ W.b₆ ∧ (p : ℤ_[p]) ^ j₈ ∣ W.b₈ := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₆⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_add (lower_order h₂₁ (pow_dvd_pow_orders h₁ 2))
      (dvd_mul_of_dvd_right (lower_order h₂₂ h₂) 4)
  · exact dvd_add (dvd_mul_of_dvd_right (lower_order h₄₁ h₄) 2)
      (lower_order h₄₂ (pow_dvd_mul_orders h₁ h₃))
  · exact dvd_add (lower_order h₆₁ (pow_dvd_pow_orders h₃ 2))
      (dvd_mul_of_dvd_right (lower_order h₆₂ h₆) 4)
  · change (p : ℤ_[p]) ^ j₈ ∣
      W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
        W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2
    apply dvd_sub
    · apply dvd_add
      · apply dvd_sub
        · apply dvd_add
          · exact lower_order h₈₁ (pow_dvd_mul_orders (pow_dvd_pow_orders h₁ 2) h₆)
          · have hh := dvd_mul_of_dvd_right
              (lower_order h₈₂ (pow_dvd_mul_orders h₂ h₆)) 4
            simpa only [mul_assoc] using hh
        · exact lower_order h₈₃ (pow_dvd_mul_orders (pow_dvd_mul_orders h₁ h₃) h₄)
      · exact lower_order h₈₄ (pow_dvd_mul_orders h₂ (pow_dvd_pow_orders h₃ 2))
    · exact lower_order h₈₅ (pow_dvd_pow_orders h₄ 2)

private theorem disc_order_of_b_orders
    {W : WeierstrassCurve ℤ_[p]} {j₂ j₄ j₆ j₈ k : ℕ}
    (h : (p : ℤ_[p]) ^ j₂ ∣ W.b₂ ∧ (p : ℤ_[p]) ^ j₄ ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ j₆ ∣ W.b₆ ∧ (p : ℤ_[p]) ^ j₈ ∣ W.b₈)
    (hk₁ : k ≤ j₂ * 2 + j₈) (hk₂ : k ≤ j₄ * 3)
    (hk₃ : k ≤ j₆ * 2) (hk₄ : k ≤ j₂ + j₄ + j₆) :
    (p : ℤ_[p]) ^ k ∣ W.Δ := by
  rcases h with ⟨h₂, h₄, h₆, h₈⟩
  change (p : ℤ_[p]) ^ k ∣
    -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
      9 * W.b₂ * W.b₄ * W.b₆
  apply dvd_add
  · apply dvd_sub
    · apply dvd_sub
      · have hh := dvd_neg.mpr
          (lower_order hk₁ (pow_dvd_mul_orders (pow_dvd_pow_orders h₂ 2) h₈))
        simpa only [neg_mul] using hh
      · exact dvd_mul_of_dvd_right (lower_order hk₂ (pow_dvd_pow_orders h₄ 3)) 8
    · exact dvd_mul_of_dvd_right (lower_order hk₃ (pow_dvd_pow_orders h₆ 2)) 27
  · have hh := dvd_mul_of_dvd_right
      (lower_order hk₄ (pow_dvd_mul_orders (pow_dvd_mul_orders h₂ h₄) h₆)) 9
    simpa only [mul_assoc] using hh

private theorem cusp_disc_order
    {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ^ 2 ∣ W.Δ := by
  rcases h with ⟨h₃, h₄, h₆, h₂⟩
  have hb₄ : (p : ℤ_[p]) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h₄ 2) (dvd_mul_of_dvd_right h₃ W.a₁)
  have hb₆ : (p : ℤ_[p]) ∣ W.b₆ := by
    change (p : ℤ_[p]) ∣ W.a₃ ^ 2 + 4 * W.a₆
    apply dvd_add
    · rw [pow_two]
      exact dvd_mul_of_dvd_left h₃ W.a₃
    · exact dvd_mul_of_dvd_right h₆ 4
  apply disc_order_of_b_orders (j₂ := 1) (j₄ := 1) (j₆ := 1) (j₈ := 0)
  · exact ⟨by simpa using h₂, by simpa using hb₄, by simpa using hb₆, by simp⟩
  all_goals omega


private theorem cusp_square_a6_b_orders
    {W : WeierstrassCurve ℤ_[p]} (hc : HasCuspAtOrigin W)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) :
    (p : ℤ_[p]) ^ 1 ∣ W.b₄ ∧ (p : ℤ_[p]) ^ 2 ∣ W.b₆ ∧
      (p : ℤ_[p]) ^ 2 ∣ W.b₈ := by
  have hcoeff : HasCoefficientOrders W 0 0 1 1 2 :=
    ⟨by simp, by simp, by simpa using hc.1, by simpa using hc.2.1, h₆⟩
  exact (b_orders_of_coefficient_orders (j₂ := 0) (j₄ := 1) (j₆ := 2)
    (j₈ := 2) hcoeff (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2

private theorem typeIII_disc_order
    {W : WeierstrassCurve ℤ_[p]} (h : IsTateForm W .typeIII) :
    (p : ℤ_[p]) ^ 3 ∣ W.Δ := by
  have hb := cusp_square_a6_b_orders h.1 h.2.1
  apply disc_order_of_b_orders (j₂ := 1) (j₄ := 1) (j₆ := 2) (j₈ := 2)
  · exact ⟨by simpa only [pow_one] using h.1.2.2.2, hb⟩
  all_goals omega

private theorem typeIV_disc_order
    {W : WeierstrassCurve ℤ_[p]} (h : IsTateForm W .typeIV) :
    (p : ℤ_[p]) ^ 4 ∣ W.Δ := by
  classical
  have hb := cusp_square_a6_b_orders h.1 h.2.1
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by simpa only [pow_one] using h.1.2.2.2
  have hb₈ : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := h.2.2.1
  have hb₄sq : (p : ℤ_[p]) ^ 3 ∣ W.b₄ ^ 2 := by
    have hrel : W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ := by
      rw [W.b_relation]
      ring
    rw [hrel]
    exact dvd_sub (pow_dvd_mul_orders hb₂ hb.2.1) (dvd_mul_of_dvd_right hb₈ 4)
  have hb₄ : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    by_cases hz : W.b₄ = 0
    · simp [hz]
    · have hv : 3 ≤ (W.b₄ ^ 2).valuation :=
        (PadicInt.mem_span_pow_iff_le_valuation (W.b₄ ^ 2) (pow_ne_zero 2 hz) 3).mp
          (Ideal.mem_span_singleton.mpr hb₄sq)
      rw [PadicInt.valuation_pow] at hv
      exact Ideal.mem_span_singleton.mp
        ((PadicInt.mem_span_pow_iff_le_valuation W.b₄ hz 2).mpr (by omega))
  apply disc_order_of_b_orders (j₂ := 1) (j₄ := 2) (j₆ := 2) (j₈ := 3)
  · exact ⟨hb₂, hb₄, hb.2.1, hb₈⟩
  all_goals omega

/-- Every literal additive Tate form has discriminant order at least one more
than its component count. This includes residue characteristics two and three. -/
theorem additive_disc_divisibility_succ
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol}
    (h : IsTateForm W κ) (hadd : ∀ n, κ ≠ .typeI n) :
    (p : ℤ_[p]) ^ (κ.componentCount + 1) ∣ W.Δ := by
  cases κ with
  | typeI n => exact (hadd n rfl).elim
  | typeII => simpa only [KodairaSymbol.componentCount] using cusp_disc_order h.1
  | typeIII => simpa only [KodairaSymbol.componentCount] using typeIII_disc_order h
  | typeIV => simpa only [KodairaSymbol.componentCount] using typeIV_disc_order h
  | typeIStar n =>
      cases n with
      | zero =>
          have hb := b_orders_of_coefficient_orders (j₂ := 1) (j₄ := 2) (j₆ := 3)
            (j₈ := 4) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
      | succ n =>
          have hb := b_orders_of_coefficient_orders (j₂ := 1) (j₄ := (n + 6) / 2)
            (j₆ := n + 4) (j₈ := n + 5) h.1.1 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          apply disc_order_of_b_orders hb <;> simp only [KodairaSymbol.componentCount] <;> omega
  | typeIVStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 3) (j₆ := 4)
        (j₈ := 6) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
  | typeIIIStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 3) (j₆ := 5)
        (j₈ := 6) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
  | typeIIStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 4) (j₆ := 5)
        (j₈ := 7) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]

/-- Ogg's defining equation forces at least two for every nonsingular
additive Tate form, without a wild discriminant ceiling. -/
theorem additive_ogg_value_ge_two
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol} {f : ℕ}
    (hΔ : W.Δ ≠ 0) (ht : IsTateForm W κ) (hadd : ∀ n, κ ≠ .typeI n)
    (hf : f + κ.componentCount = W.Δ.valuation + 1) : 2 ≤ f := by
  have hv : κ.componentCount + 1 ≤ W.Δ.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation W.Δ hΔ (κ.componentCount + 1)).mp
      (Ideal.mem_span_singleton.mpr (additive_disc_divisibility_succ ht hadd))
  omega

/-- The lower conductor bound follows once termination supplies an Ogg
witness and every integral Tate model is additive and nonsingular. -/
theorem conductorExponent_ge_two_of_nonempty_of_additive_models
    {E : WeierstrassCurve ℚ_[p]}
    (hne : (oggValues E).Nonempty)
    (hΔ : ∀ W : WeierstrassCurve ℤ_[p], IsModelOf W E → W.Δ ≠ 0)
    (hadd : ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
      IsModelOf W E → IsTateForm W κ → ∀ n, κ ≠ .typeI n) :
    2 ≤ conductorExponent E := by
  obtain ⟨W, κ, hm, ht, hf⟩ := Nat.sInf_mem hne
  exact additive_ogg_value_ge_two (hΔ W hm) ht (hadd W κ hm ht) hf

/-- Every literal Tate symbol on a nonsingular integral equation admits
an Ogg exponent in the natural numbers. -/
theorem componentCount_le_valuation_add_one
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol}
    (hΔ : W.Δ ≠ 0) (ht : IsTateForm W κ) :
    κ.componentCount ≤ W.Δ.valuation + 1 := by
  classical
  by_cases hi : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hi
    have hv : n ≤ W.Δ.valuation :=
      (PadicInt.mem_span_pow_iff_le_valuation W.Δ hΔ n).mp
        (Ideal.mem_span_singleton.mpr ht.1)
    simp only [KodairaSymbol.componentCount]
    omega
  · have hadd : ∀ n, κ ≠ .typeI n := by simpa only [not_exists] using hi
    have hv : κ.componentCount + 1 ≤ W.Δ.valuation :=
      (PadicInt.mem_span_pow_iff_le_valuation W.Δ hΔ (κ.componentCount + 1)).mp
        (Ideal.mem_span_singleton.mpr (additive_disc_divisibility_succ ht hadd))
    omega

/-- An actual Tate-form model supplies nonemptiness; no empty-infimum
convention is used in this conclusion. -/
theorem oggValues_nonempty_of_tateForm
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol} (hm : IsModelOf W E) (hΔ : W.Δ ≠ 0)
    (ht : IsTateForm W κ) : (oggValues E).Nonempty := by
  refine ⟨W.Δ.valuation + 1 - κ.componentCount, W, κ, hm, ht, ?_⟩
  exact Nat.sub_add_cancel (componentCount_le_valuation_add_one hΔ ht)

#print axioms additive_disc_divisibility_succ
#print axioms additive_ogg_value_ge_two
#print axioms conductorExponent_ge_two_of_nonempty_of_additive_models
#print axioms componentCount_le_valuation_add_one
#print axioms oggValues_nonempty_of_tateForm

end DirectArrowW10TateAdditive

/- Bounds for actual Ogg witnesses. -/

namespace DirectArrowW10OggWitnessBounds

open WeierstrassCurve
open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount

variable {p : ℕ} [Fact p.Prime]

private theorem integral_inverse_scale
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (W' : WeierstrassCurve ℤ_[p]) (hm : IsModelOf W' (W.baseChange ℚ_[p])) :
    ∃ v : ℤ_[p], v ≠ 0 ∧
      W'.Δ = v ^ 12 * (W.Δ : ℤ_[p]) ∧ W'.c₄ = v ^ 4 * (W.c₄ : ℤ_[p]) := by
  obtain ⟨C, hC⟩ := hm
  have hu := DirectArrowW10GlobalLocalMinimality.globallyMinimal_variableChange_u_valuation_nonpos
    W hΔ hminimal hC
  have huinv : 0 ≤ ((C.u : ℚ_[p])⁻¹).valuation := by
    rw [Padic.valuation_inv]
    omega
  let v : ℤ_[p] := ⟨(C.u : ℚ_[p])⁻¹,
    (Padic.norm_le_one_iff_val_nonneg _).mpr huinv⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hz
    exact (inv_ne_zero (Units.ne_zero C.u))
      (congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz)
  · apply Subtype.coe_injective
    change (W'.Δ : ℚ_[p]) = (v : ℚ_[p]) ^ 12 * (W.Δ : ℚ_[p])
    have hh := congrArg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ] at hh
    simpa [v, WeierstrassCurve.baseChange, Units.val_inv_eq_inv_val] using hh.symm
  · apply Subtype.coe_injective
    change (W'.c₄ : ℚ_[p]) = (v : ℚ_[p]) ^ 4 * (W.c₄ : ℚ_[p])
    have hh := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at hh
    simpa [v, WeierstrassCurve.baseChange, Units.val_inv_eq_inv_val] using hh.symm

/-- Every integral p-adic model of the globally minimal equation remains
nonsingular. -/
theorem all_models_discriminant_ne_zero
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (W' : WeierstrassCurve ℤ_[p]) (hm : IsModelOf W' (W.baseChange ℚ_[p])) :
    W'.Δ ≠ 0 := by
  obtain ⟨v, hv, hd, _⟩ := integral_inverse_scale W hΔ hminimal W' hm
  rw [hd]
  exact mul_ne_zero (pow_ne_zero _ hv) (Int.cast_ne_zero.mpr hΔ)

/-- A bad prime of a globally minimal integer equation stays bad in every
isomorphic integral p-adic model. -/
theorem all_models_discriminant_divisible
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hbad : (p : ℤ) ∣ W.Δ) (W' : WeierstrassCurve ℤ_[p])
    (hm : IsModelOf W' (W.baseChange ℚ_[p])) : (p : ℤ_[p]) ∣ W'.Δ := by
  obtain ⟨v, _, hd, _⟩ := integral_inverse_scale W hΔ hminimal W' hm
  have hp : (p : ℤ_[p]) ∣ (W.Δ : ℤ_[p]) := by
    simpa using
      (map_dvd (Int.castRingHom ℤ_[p]) hbad)
  rw [hd]
  exact dvd_mul_of_dvd_right hp _

/-- Divisibility of c₄ also persists, including the exceptional case c₄=0. -/
theorem all_models_c4_divisible
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hc₄ : (p : ℤ) ∣ W.c₄) (W' : WeierstrassCurve ℤ_[p])
    (hm : IsModelOf W' (W.baseChange ℚ_[p])) : (p : ℤ_[p]) ∣ W'.c₄ := by
  obtain ⟨v, _, _, hc⟩ := integral_inverse_scale W hΔ hminimal W' hm
  have hp : (p : ℤ_[p]) ∣ (W.c₄ : ℤ_[p]) := by
    simpa using
      (map_dvd (Int.castRingHom ℤ_[p]) hc₄)
  rw [hc]
  exact dvd_mul_of_dvd_right hp _

/-- Every actual Ogg witness at a bad prime is positive. -/
theorem bad_ogg_value_ge_one
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hbad : (p : ℤ) ∣ W.Δ) {f : ℕ} (hf : f ∈ oggValues (W.baseChange ℚ_[p])) :
    1 ≤ f := by
  classical
  obtain ⟨W', κ, hm, ht, heq⟩ := hf
  have hΔ' := all_models_discriminant_ne_zero W hΔ hminimal W' hm
  have hbad' := all_models_discriminant_divisible W hΔ hminimal hbad W' hm
  by_cases hi : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hi
    have hn : 1 ≤ n := by
      by_contra hn
      have hz : n = 0 := by omega
      subst n
      exact ht.2.1 (by simpa only [zero_add, pow_one] using hbad')
    have hv : n ≤ W'.Δ.valuation :=
      (PadicInt.mem_span_pow_iff_le_valuation W'.Δ hΔ' n).mp
        (Ideal.mem_span_singleton.mpr ht.1)
    simp only [KodairaSymbol.componentCount, max_eq_left hn] at heq
    omega
  · have hadd : ∀ n, κ ≠ .typeI n := by simpa only [not_exists] using hi
    have hh := DirectArrowW10TateAdditive.additive_ogg_value_ge_two hΔ' ht hadd heq
    omega

/-- Every actual Ogg witness at an additive prime is at least two, for
all primes and with no nonzero-c₄ hypothesis. -/
theorem additive_ogg_value_ge_two
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hbad : (p : ℤ) ∣ W.Δ) (hc₄ : (p : ℤ) ∣ W.c₄)
    {f : ℕ} (hf : f ∈ oggValues (W.baseChange ℚ_[p])) : 2 ≤ f := by
  obtain ⟨W', κ, hm, ht, heq⟩ := hf
  have hΔ' := all_models_discriminant_ne_zero W hΔ hminimal W' hm
  have hbad' := all_models_discriminant_divisible W hΔ hminimal hbad W' hm
  have hc₄' := all_models_c4_divisible W hΔ hminimal hc₄ W' hm
  have hadd : ∀ n, κ ≠ .typeI n := by
    intro n hn
    subst κ
    rcases ht.2.2 with hz | hc
    · subst n
      exact ht.2.1 (by simpa only [zero_add, pow_one] using hbad')
    · exact hc hc₄'
  exact DirectArrowW10TateAdditive.additive_ogg_value_ge_two hΔ' ht hadd heq

/-- Nonemptiness is explicit: the natural infimum of an empty set does
not yield this positive lower bound. -/
theorem conductorExponent_ge_one_of_nonempty
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hbad : (p : ℤ) ∣ W.Δ) (hne : (oggValues (W.baseChange ℚ_[p])).Nonempty) :
    1 ≤ conductorExponent (W.baseChange ℚ_[p]) :=
  bad_ogg_value_ge_one W hΔ hminimal hbad (Nat.sInf_mem hne)

/-- The additive lower bound reduces exactly to Tate-form existence. -/
theorem conductorExponent_ge_two_of_nonempty
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminimal : IsGloballyMinimal W)
    (hbad : (p : ℤ) ∣ W.Δ) (hc₄ : (p : ℤ) ∣ W.c₄)
    (hne : (oggValues (W.baseChange ℚ_[p])).Nonempty) :
    2 ≤ conductorExponent (W.baseChange ℚ_[p]) :=
  additive_ogg_value_ge_two W hΔ hminimal hbad hc₄ (Nat.sInf_mem hne)

#print axioms all_models_discriminant_ne_zero
#print axioms all_models_discriminant_divisible
#print axioms all_models_c4_divisible
#print axioms bad_ogg_value_ge_one
#print axioms additive_ogg_value_ge_two
#print axioms conductorExponent_ge_one_of_nonempty
#print axioms conductorExponent_ge_two_of_nonempty

end DirectArrowW10OggWitnessBounds

/- Good-prime local index and finite Tamagawa support. -/

noncomputable section
namespace DirectArrowW10LocalIndex

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

private theorem norm_y_le_one_of_equation (W : WeierstrassCurve ℤ_[p])
    {x y : ℚ_[p]} (he : (W.baseChange ℚ_[p]).toAffine.Equation x y)
    (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  let X : ℤ_[p] := ⟨x, hx⟩
  let A : ℤ_[p] := W.a₁ * X + W.a₃
  let R : ℤ_[p] := X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆
  have hE : y ^ 2 + (A : ℚ_[p]) * y = (R : ℚ_[p]) := by
    have hA : (A : ℚ_[p]) = (W.a₁ : ℚ_[p]) * x + (W.a₃ : ℚ_[p]) := rfl
    have hR : (R : ℚ_[p]) =
        x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) := rfl
    rw [hA, hR]
    have he' := (WeierstrassCurve.Affine.equation_iff _ _).mp he
    change y ^ 2 + (W.a₁ : ℚ_[p]) * x * y + (W.a₃ : ℚ_[p]) * y =
      x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) at he'
    simpa only [add_mul, add_assoc] using he'
  by_contra hy'
  have hy : 1 < ‖y‖ := lt_of_not_ge hy'
  have hAy : ‖(A : ℚ_[p]) * y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg y) A.property
  have hsq : ‖y‖ < ‖y ^ 2‖ := by
    rw [norm_pow]
    nlinarith
  have hn : ‖y ^ 2 + (A : ℚ_[p]) * y‖ = ‖y ^ 2‖ := by
    rw [Padic.add_eq_max_of_ne (ne_of_gt (hAy.trans_lt hsq)),
      max_eq_left (hAy.trans hsq.le)]
  have hR : ‖(R : ℚ_[p])‖ ≤ 1 := R.property
  rw [← hE, hn, norm_pow] at hR
  nlinarith

private theorem toZMod_eq_zero_iff_norm_lt_one (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

theorem nonsingularPoints_eq_univ_of_reduced_discriminant_ne_zero
    (W : WeierstrassCurve ℤ_[p]) (hΔ : PadicInt.toZMod W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.nonsingularPoints W = Set.univ := by
  apply Set.eq_univ_of_forall
  intro P x y h _heq hs
  let X : ℤ_[p] := ⟨x, hs.1⟩
  have hy : ‖y‖ ≤ 1 := norm_y_le_one_of_equation W h.1 hs.1
  let Y : ℤ_[p] := ⟨y, hy⟩
  have he : W.toAffine.Equation X Y := by
    apply (WeierstrassCurve.Affine.map_equation W
      (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp
    exact h.1
  have hred : (W.map PadicInt.toZMod).toAffine.Equation
      (PadicInt.toZMod X) (PadicInt.toZMod Y) :=
    WeierstrassCurve.Affine.Equation.map PadicInt.toZMod he
  have hΔ' : (W.map PadicInt.toZMod).Δ ≠ 0 := by
    simpa only [WeierstrassCurve.map_Δ] using hΔ
  have hn := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp hred
  have hY : PadicInt.toZMod (2 * Y + W.a₁ * X + W.a₃) = 0 := by
    apply (toZMod_eq_zero_iff_norm_lt_one _).mpr
    exact hs.2.1
  have hX : PadicInt.toZMod (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) = 0 := by
    apply (toZMod_eq_zero_iff_norm_lt_one _).mpr
    exact hs.2.2
  rcases ((WeierstrassCurve.Affine.nonsingular_iff' _ _).mp hn).2 with hnX | hnY
  · apply hnX
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat,
      WeierstrassCurve.map] using hX
  · apply hnY
    simpa only [map_add, map_mul, map_ofNat, WeierstrassCurve.map] using hY

theorem nonsingularPoints_eq_univ_of_good (W : WeierstrassCurve ℤ)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    SzpiroConjectureSharp.Corollaries.nonsingularPoints (W.baseChange ℤ_[p]) = Set.univ := by
  apply nonsingularPoints_eq_univ_of_reduced_discriminant_ne_zero
  intro he
  have hn := (toZMod_eq_zero_iff_norm_lt_one _).mp he
  have hn' : ‖(W.Δ : ℤ_[p])‖ < 1 := by
    simpa [WeierstrassCurve.baseChange] using hn
  exact hΔ ((PadicInt.norm_int_lt_one_iff_dvd _).mp hn')

theorem localIndex_eq_one_of_good (W : WeierstrassCurve ℤ)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) = 1 := by
  classical
  rw [SzpiroConjectureSharp.Corollaries.localIndex,
    nonsingularPoints_eq_univ_of_good W hΔ, AddSubgroup.closure_univ,
    AddSubgroup.index_top]

theorem localIndex_le_max_of_bad_localIndex_le_val (W : WeierstrassCurve ℤ)
    (hbad : (p : ℤ) ∣ W.Δ →
      SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) ≤
        W.Δ.natAbs.factorization p) :
    SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) ≤
      max 1 (W.Δ.natAbs.factorization p) := by
  by_cases hd : (p : ℤ) ∣ W.Δ
  · exact (hbad hd).trans (le_max_right _ _)
  · rw [localIndex_eq_one_of_good W hd]
    exact le_max_left _ _

noncomputable def localTamagawaFactor (W : WeierstrassCurve ℤ) (q : Nat.Primes) : ℕ :=
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[q])

theorem localTamagawaFactor_support_subset (W : WeierstrassCurve ℤ) :
    Function.mulSupport (localTamagawaFactor W) ⊆
      {q : Nat.Primes | (q : ℕ) ∣ W.Δ.natAbs} := by
  intro q hq
  by_contra hn
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hi : localTamagawaFactor W q = 1 :=
    localIndex_eq_one_of_good W (fun hd => hn (Int.natCast_dvd.mp hd))
  exact hq hi

theorem localTamagawaFactor_support_finite (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) : (Function.mulSupport (localTamagawaFactor W)).Finite := by
  have hf : {q : Nat.Primes | (q : ℕ) ∈ W.Δ.natAbs.primeFactors}.Finite :=
    W.Δ.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn
  apply hf.subset
  intro q hq
  exact Nat.mem_primeFactors.mpr
    ⟨q.2, localTamagawaFactor_support_subset W hq, by simpa using hΔ⟩

theorem tamagawaProduct_eq_product_over_support (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.tamagawaProduct W =
      ∏ q ∈ (localTamagawaFactor_support_finite W hΔ).toFinset,
        localTamagawaFactor W q := by
  classical
  change (∏ᶠ q : Nat.Primes, localTamagawaFactor W q) = _
  apply finprod_eq_prod_of_mulSupport_subset
  intro q hq
  simpa using hq

#print axioms nonsingularPoints_eq_univ_of_reduced_discriminant_ne_zero
#print axioms nonsingularPoints_eq_univ_of_good
#print axioms localIndex_eq_one_of_good
#print axioms localIndex_le_max_of_bad_localIndex_le_val
#print axioms localTamagawaFactor_support_subset
#print axioms localTamagawaFactor_support_finite
#print axioms tamagawaProduct_eq_product_over_support

end DirectArrowW10LocalIndex
end

/- The first numerical conjunct implies the height conjunct. -/

noncomputable section
namespace W10HeightBridge

open scoped ENNReal

private theorem twoCubic_depressed_eq (W : WeierstrassCurve ℂ) (x : ℂ) :
    SzpiroConjectureSharp.Corollaries.twoCubic W x =
      4 * (x + W.b₂ / 12) ^ 3 -
        (W.c₄ / 12) * (x + W.b₂ / 12) - W.c₆ / 216 := by
  dsimp [SzpiroConjectureSharp.Corollaries.twoCubic,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private theorem norm_twoCubic_le_on_disk
    (W : WeierstrassCurve ℂ) (X : ℝ) (x : ℂ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X)
    (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hx : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ)) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
      (4 + 1 / 12 + 1 / 216 : ℝ) * X ^ (1 / 2 : ℝ) := by
  let z : ℂ := x + W.b₂ / 12
  change ‖z‖ ≤ X ^ (1 / 6 : ℝ) at hx
  have h4root : ‖W.c₄‖ ≤ X ^ (1 / 3 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg W.c₄) hX.le
      (by norm_num : (0 : ℝ) < 3)).2
    simpa using h4
  have h6root : ‖W.c₆‖ ≤ X ^ (1 / 2 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg W.c₆) hX.le
      (by norm_num : (0 : ℝ) < 2)).2
    simpa using h6
  have hz3 : ‖z‖ ^ 3 ≤ (X ^ (1 / 6 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg z) hx 3
  have hr3 : (X ^ (1 / 6 : ℝ)) ^ 3 = X ^ (1 / 2 : ℝ) := by
    calc
      (X ^ (1 / 6 : ℝ)) ^ 3 = X ^ ((1 / 6 : ℝ) * (3 : ℝ)) :=
        (Real.rpow_mul_natCast hX.le (1 / 6) 3).symm
      _ = X ^ (1 / 2 : ℝ) := by norm_num
  have hprod : X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ) =
      X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX]
    norm_num
  have h4term : (‖W.c₄‖ / 12) * ‖z‖ ≤
      (X ^ (1 / 3 : ℝ) / 12) * X ^ (1 / 6 : ℝ) :=
    mul_le_mul (div_le_div_of_nonneg_right h4root (by norm_num)) hx
      (norm_nonneg z) (by positivity)
  have h6term : ‖W.c₆‖ / 216 ≤ X ^ (1 / 2 : ℝ) / 216 :=
    div_le_div_of_nonneg_right h6root (by norm_num)
  have hnorm : ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
      4 * ‖z‖ ^ 3 + (‖W.c₄‖ / 12) * ‖z‖ + ‖W.c₆‖ / 216 := by
    rw [twoCubic_depressed_eq]
    change ‖4 * z ^ 3 - (W.c₄ / 12) * z - W.c₆ / 216‖ ≤ _
    calc
      ‖4 * z ^ 3 - (W.c₄ / 12) * z - W.c₆ / 216‖ ≤
          ‖4 * z ^ 3 - (W.c₄ / 12) * z‖ + ‖W.c₆ / 216‖ :=
        norm_sub_le _ _
      _ ≤ (‖4 * z ^ 3‖ + ‖(W.c₄ / 12) * z‖) + ‖W.c₆ / 216‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ = _ := by norm_num [norm_mul, norm_div, norm_pow]
  calc
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
        4 * ‖z‖ ^ 3 + (‖W.c₄‖ / 12) * ‖z‖ + ‖W.c₆‖ / 216 := hnorm
    _ ≤ 4 * (X ^ (1 / 6 : ℝ)) ^ 3 +
        (X ^ (1 / 3 : ℝ) / 12) * X ^ (1 / 6 : ℝ) +
        X ^ (1 / 2 : ℝ) / 216 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hz3 (by norm_num))
        h4term) h6term
    _ = 4 * X ^ (1 / 2 : ℝ) +
        (X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ)) / 12 +
        X ^ (1 / 2 : ℝ) / 216 := by
      rw [hr3]
      ring
    _ = (4 + 1 / 12 + 1 / 216 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [hprod]
      ring

private theorem norm_twoCubic_lt_five_on_disk
    (W : WeierstrassCurve ℂ) (X : ℝ) (x : ℂ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hx : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ)) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ <
      5 * X ^ (1 / 2 : ℝ) := by
  exact (norm_twoCubic_le_on_disk W X x hX h4 h6 hx).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num)
      (Real.rpow_pos_of_pos hX (1 / 2)))

private theorem twoCubic_zero_set_finite (W : WeierstrassCurve ℂ) :
    {x : ℂ | SzpiroConjectureSharp.Corollaries.twoCubic W x = 0}.Finite := by
  have hp : W.twoTorsionPolynomial.toPoly ≠ 0 :=
    Cubic.ne_zero_of_a_ne_zero (by norm_num [WeierstrassCurve.twoTorsionPolynomial])
  simpa only [Polynomial.IsRoot, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
    SzpiroConjectureSharp.Corollaries.twoCubic] using
    (Polynomial.finite_setOfPred_isRoot hp)

private theorem faltingsHeightInt_le_of_area
    (W : WeierstrassCurve ℤ) (X : ℝ) (hX : 0 < X)
    (hArea : X ^ (-(1 / 6 : ℝ)) ≤
      SzpiroConjectureSharp.Corollaries.curveArea
        (W.map (Int.castRingHom ℂ))) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log X := by
  have hlog := Real.log_le_log
    (Real.rpow_pos_of_pos hX (-(1 / 6 : ℝ))) hArea
  rw [Real.log_rpow hX] at hlog
  unfold SzpiroConjectureSharp.Corollaries.faltingsHeightInt
  linarith

/- This private theorem assumes global integrability; it does not establish it. -/
open MeasureTheory in
private theorem curveArea_ge_elementary_of_integrable
    (W : WeierstrassCurve ℂ) (X : ℝ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hInt : Integrable
      (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)) :
    (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) ≤
      SzpiroConjectureSharp.Corollaries.curveArea W := by
  let B : Set ℂ := Metric.closedBall (-(W.b₂ / 12)) (X ^ (1 / 6 : ℝ))
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBfinite : volume B ≠ ∞ := by
    simp only [B, Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.coe_ne_top
  have hR : 0 ≤ X ^ (1 / 6 : ℝ) := Real.rpow_nonneg hX.le _
  have hvol : volume.real B = (X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi := by
    simp only [Measure.real, B, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.coe_toReal,
      NNReal.coe_real_pi]
  have hconst : IntegrableOn
      (fun _ : ℂ => (5 * X ^ (1 / 2 : ℝ))⁻¹) B :=
    integrableOn_const hBfinite
  have hne : ∀ᵐ x : ℂ,
      SzpiroConjectureSharp.Corollaries.twoCubic W x ≠ 0 :=
    (twoCubic_zero_set_finite W).countable.ae_notMem volume
  have hcmp : (∫ x : ℂ in B, (5 * X ^ (1 / 2 : ℝ))⁻¹) ≤
      ∫ x : ℂ in B, ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹ := by
    apply setIntegral_mono_on_ae hconst hInt.integrableOn hB
    filter_upwards [hne] with x hx
    intro hxB
    have hx' : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ) := by
      simpa only [B, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hxB
    have hup := (norm_twoCubic_lt_five_on_disk W X x hX h4 h6 hx').le
    have hp : 0 < ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ :=
      norm_pos_iff.mpr hx
    simpa only [one_div] using
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hp hup)
  have hglobal : (X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi *
      (5 * X ^ (1 / 2 : ℝ))⁻¹ ≤
      ∫ x : ℂ, ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, hvol] at hcmp
    exact hcmp.trans (setIntegral_le_integral hInt
      (Filter.Eventually.of_forall fun x => inv_nonneg.mpr (norm_nonneg _)))
  have hratio : (X ^ (1 / 6 : ℝ)) ^ 2 *
      (X ^ (1 / 2 : ℝ))⁻¹ = X ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hX.le (1 / 6) 2,
      ← div_eq_mul_inv, ← Real.rpow_sub hX]
    norm_num
  have hscale : 2 * ((X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi *
      (5 * X ^ (1 / 2 : ℝ))⁻¹) =
      (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) := by
    rw [← hratio]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hX (1 / 2))]
  rw [← hscale]
  exact mul_le_mul_of_nonneg_left hglobal (by norm_num)

open MeasureTheory in
private theorem curveArea_gt_elementary_of_integrable
    (W : WeierstrassCurve ℂ) (X : ℝ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hInt : Integrable
      (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)) :
    X ^ (-(1 / 6 : ℝ)) < SzpiroConjectureSharp.Corollaries.curveArea W := by
  have hc : (1 : ℝ) < 2 * Real.pi / 5 := by
    linarith [Real.pi_gt_three]
  calc
    X ^ (-(1 / 6 : ℝ)) = 1 * X ^ (-(1 / 6 : ℝ)) := by ring
    _ < (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) :=
      mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hX _)
    _ ≤ SzpiroConjectureSharp.Corollaries.curveArea W :=
      curveArea_ge_elementary_of_integrable W X hX h4 h6 hInt


open SzpiroConjectureSharp.Corollaries MeasureTheory in
theorem faltingsHeightInt_le_log_of_conj1
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (B : ℝ) (hB : 0 < B)
    (hM : (((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2))
      (1728 * |W.Δ|)) : ℤ) : ℝ) ≤ B ^ 12) :
    faltingsHeightInt W ≤ Real.log B := by
  have hΔone : (1 : ℤ) ≤ |W.Δ| := by
    have := abs_pos.mpr hΔ
    omega
  have hMone : (1 : ℤ) ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2))
      (1728 * |W.Δ|) :=
    le_trans (by omega) (le_max_right _ _)
  have hpowone : (1 : ℝ) ≤ B ^ 12 := by
    have hm : (1 : ℝ) ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2))
        (1728 * |W.Δ|) : ℤ) : ℝ) := by exact_mod_cast hMone
    exact hm.trans hM
  have hone : (1 : ℝ) ≤ B :=
    le_of_pow_le_pow_left₀ (by decide : (12 : ℕ) ≠ 0) hB.le
      (by simpa only [one_pow] using hpowone)
  have h4i : (((|W.c₄| ^ 3) : ℤ) : ℝ) ≤ B ^ 12 := by
    have hm : (|W.c₄| ^ 3 : ℤ) ≤
        max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact (Int.cast_le.mpr hm).trans hM
  have h6i : (((W.c₆ ^ 2) : ℤ) : ℝ) ≤ B ^ 12 := by
    have hm : (W.c₆ ^ 2 : ℤ) ≤
        max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    exact (Int.cast_le.mpr hm).trans hM
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ B ^ 12 := by
    rw [WeierstrassCurve.map_c₄]
    change ‖(W.c₄ : ℂ)‖ ^ 3 ≤ B ^ 12
    simpa only [Complex.norm_intCast, Int.cast_pow, Int.cast_abs] using h4i
  have h6 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ B ^ 12 := by
    rw [WeierstrassCurve.map_c₆]
    change ‖(W.c₆ : ℂ)‖ ^ 2 ≤ B ^ 12
    simpa only [Complex.norm_intCast, sq_abs, Int.cast_pow] using h6i
  by_cases hInt : Integrable (fun x : ℂ =>
      ‖twoCubic (W.map (Int.castRingHom ℂ)) x‖⁻¹)
  · have hheight := faltingsHeightInt_le_of_area W (B ^ 12) (pow_pos hB _)
      (curveArea_gt_elementary_of_integrable
        (W.map (Int.castRingHom ℂ)) (B ^ 12) (pow_pos hB _) h4 h6 hInt).le
    rw [Real.log_pow] at hheight
    nlinarith
  · simp only [faltingsHeightInt, curveArea, integral_undef hInt,
      mul_zero, Real.log_zero]
    exact Real.log_nonneg hone

#print axioms faltingsHeightInt_le_log_of_conj1

end W10HeightBridge
end

/- Counterexample to the raw radical divisibility in Step 4. -/

namespace DirectArrowW10Radical

open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
open WeierstrassCurve
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

private theorem valuation_eq_of_pow_dvd_not_dvd
    {x : ℤ_[p]} {n : ℕ}
    (hlo : (p : ℤ_[p]) ^ n ∣ x)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    intro h
    apply hhi
    rw [h]
    exact dvd_zero _
  have hle : n ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx n).mp
      (Ideal.mem_span_singleton.mpr hlo)
  have hnle : ¬ n + 1 ≤ x.valuation := by
    intro h
    exact hhi (Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).mpr h))
  omega

private theorem isTateForm_typeI_zero
    {W : WeierstrassCurve ℤ_[p]} (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    IsTateForm W (.typeI 0) := by
  change (p : ℤ_[p]) ^ 0 ∣ W.Δ ∧
    ¬ (p : ℤ_[p]) ^ (0 + 1) ∣ W.Δ ∧ (0 = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  exact ⟨by simp, by simpa using hgood, Or.inl rfl⟩

private theorem conductorExponent_eq_zero_of_good
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    (hmodel : IsModelOf W E) (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    conductorExponent E = 0 := by
  have ht := isTateForm_typeI_zero hgood
  have hv : W.Δ.valuation = 0 :=
    valuation_eq_of_pow_dvd_not_dvd (by simp) (by simpa using hgood)
  have hw : 0 ∈ oggValues E := by
    refine ⟨W, .typeI 0, hmodel, ht, ?_⟩
    simp [KodairaSymbol.componentCount, hv]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hw)

private theorem integer_local_model {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    IsModelOf (W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

private theorem integer_local_exponent_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hgood : ¬ p ∣ W.Δ.natAbs) :
    conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) = 0 := by
  apply conductorExponent_eq_zero_of_good (integer_local_model W)
  intro hd
  have hd' : (p : ℤ_[p]) ^ 1 ∣ (W.Δ : ℤ_[p]) := by
    simpa [WeierstrassCurve.baseChange] using hd
  exact hgood (Int.natCast_dvd.mp (by
    simpa only [pow_one] using ((PadicInt.pow_p_dvd_int_iff 1 W.Δ).mp hd')))

/-- The concrete integral equation y²+y=x³−x²−10x−20. -/
def elevenA1 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem elevenA1_discriminant : elevenA1.Δ = -(11 ^ 5 : ℤ) := by
  norm_num [elevenA1, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem elevenA1_c4 : elevenA1.c₄ = 496 := by
  norm_num [elevenA1, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]

theorem elevenA1_c6 : elevenA1.c₆ = 20008 := by
  norm_num [elevenA1, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]

theorem elevenA1_nonsingular : elevenA1.Δ ≠ 0 := by
  rw [elevenA1_discriminant]
  norm_num

private theorem globallyMinimal_of_twelfth_power_free
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 12 ∣ W.Δ.natAbs) :
    IsGloballyMinimal W := by
  intro C W' hmodel
  let q : ℚ := ↑(C.u⁻¹)
  have hq : q ≠ 0 := Units.ne_zero _
  have hΔQ : (W.Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  have heq : (W'.Δ : ℚ) = q ^ 12 * (W.Δ : ℚ) := by
    have h := congrArg WeierstrassCurve.Δ hmodel
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_Δ, q] using h
  have hratio : q ^ 12 = (W'.Δ : ℚ) / (W.Δ : ℚ) :=
    (eq_div_iff hΔQ).mpr heq.symm
  have hden : q.den ^ 12 ∣ W.Δ.natAbs := by
    have h := Rat.den_dvd W'.Δ W.Δ
    rw [Rat.divInt_eq_div, ← hratio, Rat.den_pow] at h
    exact Int.natCast_dvd.mp h
  have hden1 : q.den = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpd
    exact hfree p hp ((pow_dvd_pow_of_dvd hpd 12).trans hden)
  have hint : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one hden1
  have hΔ' : W'.Δ ≠ 0 := by
    intro hz
    have hn := mul_ne_zero (pow_ne_zero 12 hq) hΔQ
    apply hn
    rw [← heq, hz, Int.cast_zero]
  have heqZ : W'.Δ = q.num ^ 12 * W.Δ := by
    rw [← hint] at heq
    exact_mod_cast heq
  have hdiv : W.Δ ∣ W'.Δ := ⟨q.num ^ 12, by rw [heqZ, mul_comm]⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hΔ'
  have hleZ : (W.Δ.natAbs : ℤ) ≤ (W'.Δ.natAbs : ℤ) := by exact_mod_cast hle
  simpa only [Int.natCast_natAbs] using hleZ

theorem elevenA1_isGloballyMinimal : IsGloballyMinimal elevenA1 := by
  apply globallyMinimal_of_twelfth_power_free
  · rw [elevenA1_discriminant]
    norm_num
  · intro p hp hdiv
    have hd : p ^ 12 ∣ 11 ^ 5 := by
      simpa [elevenA1_discriminant] using hdiv
    have hp11 : p = 11 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num)
      ((dvd_pow_self p (by norm_num : 12 ≠ 0)).trans hd)
    subst p
    norm_num at hd



noncomputable def localExponent (W : WeierstrassCurve ℤ) (q : Nat.Primes) : ℕ :=
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  conductorExponent ((W.baseChange ℚ).baseChange ℚ_[q])

noncomputable def localFactor (W : WeierstrassCurve ℤ) (q : Nat.Primes) : ℕ :=
  (q : ℕ) ^ localExponent W q

/-- Only the prime 11 can support a conductor factor of this equation. -/
theorem elevenA1_conductor_is_power :
    ∃ e : ℕ, conductor (elevenA1.baseChange ℚ) = 11 ^ e := by
  classical
  let q₁₁ : Nat.Primes := ⟨11, by norm_num⟩
  refine ⟨localExponent elevenA1 q₁₁, ?_⟩
  change (∏ᶠ q : Nat.Primes, localFactor elevenA1 q) = _
  have hprod : (∏ᶠ q : Nat.Primes, localFactor elevenA1 q) =
      ∏ q ∈ ({q₁₁} : Finset Nat.Primes), localFactor elevenA1 q := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro q hq
    by_contra hmem
    have hqne : (q : ℕ) ≠ 11 := by
      intro he
      exact hmem (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext he)))
    have hgood : ¬ (q : ℕ) ∣ elevenA1.Δ.natAbs := by
      intro hd
      have hd' : (q : ℕ) ∣ 11 ^ 5 := by simpa [elevenA1_discriminant] using hd
      exact hqne (Nat.prime_eq_prime_of_dvd_pow q.2 (by norm_num) hd')
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hz : localExponent elevenA1 q = 0 := integer_local_exponent_zero elevenA1 hgood
    exact hq (by simp [localFactor, hz])
  calc
    (∏ᶠ q : Nat.Primes, localFactor elevenA1 q) = localFactor elevenA1 q₁₁ := by
      simpa only [Finset.prod_singleton] using hprod
    _ = 11 ^ localExponent elevenA1 q₁₁ := rfl

/-- A good prime dividing c₄ need not divide the conductor. -/
theorem thirtyone_not_dvd_elevenA1_conductor :
    ¬ 31 ∣ conductor (elevenA1.baseChange ℚ) := by
  rcases elevenA1_conductor_is_power with ⟨e, he⟩
  rw [he]
  intro hd
  have hh := (show Nat.Prime 31 by norm_num).dvd_of_dvd_pow hd
  norm_num at hh

/-- Exact reduced, positive, coprime ABC triple for 11a1. -/
theorem elevenA1_reduced_triple :
    Nat.gcd (elevenA1.c₄.natAbs ^ 3) (elevenA1.c₆.natAbs ^ 2) = 64 ∧
    elevenA1.c₄.natAbs ^ 3 / 64 = 1906624 ∧
    1728 * elevenA1.Δ.natAbs / 64 = 4348377 ∧
    elevenA1.c₆.natAbs ^ 2 / 64 = 6255001 ∧
    (1906624 : ℕ) + 4348377 = 6255001 ∧
    Nat.Coprime 1906624 4348377 := by
  norm_num [elevenA1_c4, elevenA1_c6, elevenA1_discriminant]

theorem thirtyone_dvd_reduced_radical :
    31 ∣ AbcInequalityRationals.AbcStatement.naturalRadical
      (1906624 * 4348377 * 6255001) := by
  apply Finset.dvd_prod_of_mem
  exact Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- The raw radical-versus-conductor divisibility in Step 4 is false. -/
theorem reduced_radical_not_dvd_thirtysix_conductor :
    ¬ AbcInequalityRationals.AbcStatement.naturalRadical
      (1906624 * 4348377 * 6255001) ∣
      36 * conductor (elevenA1.baseChange ℚ) := by
  intro hd
  have h31 := thirtyone_dvd_reduced_radical.trans hd
  rcases (show Nat.Prime 31 by norm_num).dvd_mul.mp h31 with h36 | hN
  · norm_num at h36
  · exact thirtyone_not_dvd_elevenA1_conductor hN

end DirectArrowW10Radical

#print axioms DirectArrowW10Radical.elevenA1_discriminant
#print axioms DirectArrowW10Radical.elevenA1_c4
#print axioms DirectArrowW10Radical.elevenA1_c6
#print axioms DirectArrowW10Radical.elevenA1_nonsingular
#print axioms DirectArrowW10Radical.elevenA1_isGloballyMinimal
#print axioms DirectArrowW10Radical.elevenA1_conductor_is_power
#print axioms DirectArrowW10Radical.thirtyone_not_dvd_elevenA1_conductor
#print axioms DirectArrowW10Radical.elevenA1_reduced_triple
#print axioms DirectArrowW10Radical.thirtyone_dvd_reduced_radical
#print axioms DirectArrowW10Radical.reduced_radical_not_dvd_thirtysix_conductor
