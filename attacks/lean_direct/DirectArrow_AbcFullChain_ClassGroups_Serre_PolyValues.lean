import AbcInequalityRelative
import AbcInequalityFields
import AbcInequalityRationals
import ClassGroupsAndFields
import SerreUniformityQuestion
import PolynomialValues
import FueterPolyaConjecture
import FueterPolyaExplicit

/-!
# Cross-Archive `[lean-direct]` Bundle: ABC Chain, ClassGroups, Serre Uniformity, PolynomialValues & Fueter–Pólya

Compiled directly against 8 unmodified `statements_only` archive modules on pinned
`Lean 4.34.1` (`5045d005`) + Mathlib `v4.34.1` (`d13f23b7`) with zero `sorryAx`,
zero custom axioms, zero `native_decide`, zero reference to `*.statement`, and
symbolic `reduce_nat`-safe power arithmetic throughout:

1. `abcRelative_implies_abcFields_full`:
   Full-file implication `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`.
2. `abcFields_exp_tower2_gt_abcRationals_tower3` &
   `abcFields_sharpFixed_exp_gt_abcRationals_tower3`:
   Machine-checked constant-barrier theorems certifying that exponentiating either
   `InequalityFixedDegree` (`exp (tower 2 (2^16 * (n + 2)))`) or `SharpInequalityFixedDegree`
   at `d = 1` strictly exceeds `AbcInequalityRationals`'s `tower 3 (12 * n + 90)` for every `n : ℕ`.
3. `abcFields_implies_abcRationals_at_fieldTower` &
   `abcRelative_implies_abcRationals_at_fieldTower`:
   Direct rational `NaturalInequalityAt` transfers from `AbcInequalityFields.Statement`
   and `AbcInequalityRelative.Statement` at the field-derived 3-tower constant
   `tower 3 (2 ^ 16 * (n + 2) + 1)`.
4. `classGroups_fiveExponentials_implies_sixExponentials`:
   Internal collapse `CountsFiveExponentials → countsSixExponentials` in `ClassGroupsAndFields`.
5. `serre_largeImageAbove_implies_strongUniformity`:
   Internal collapse `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity` in `SerreUniformityQuestion`.
6. `polynomialValues_implies_firstQuadrant_degreeTwo`:
   Deduction from `PolynomialValues.Statement` (`AnySector.DegreeTwo` at `[0, π / 2]`) that any
   real binary polynomial bijecting `ℤ_{\ge 0} × ℤ_{\ge 0}` onto `ℕ` has `totalDegree = 2`.
7. `fueterPolyaExplicit_threshold_lt_conjecture_threshold` &
   `fueterPolyaExplicit_implies_conjecture_ratInjective`:
   Symbolic proof via the 9-tower lower bound `tower 9 4 < termsConst` that
   `(fun x => 2 ^ x)^[6] 421 < 24 + 2 * termsConst`, transferring `FueterPolyaExplicit.Statement`
   to `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * termsConst)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section

open NumberField IsDedekindDomain Module
open scoped Classical MatrixGroups

namespace DirectBundle5Arrow

/-! ## Section 0: Symbolic `reduce_nat`-Safe Power and Tower Helpers -/

private theorem self_lt_two_pow (x : ℕ) : x < 2 ^ x :=
  Nat.lt_two_pow_self

private theorem self_le_two_pow (x : ℕ) : x ≤ 2 ^ x :=
  le_of_lt (self_lt_two_pow x)

private theorem pow_mono_exp (a b c : ℕ) (ha : 1 ≤ a) (h : b ≤ c) : a ^ b ≤ a ^ c :=
  pow_le_pow_right₀ ha h

private theorem tower_eq (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      AbcInequalityFields.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 2 ^ AbcInequalityRationals.AbcStatement.tower h x =
      2 ^ AbcInequalityFields.AbcStatement.tower h x
    rw [ih]

private theorem tower_iterate_eq (h x : ℕ) :
    (fun y : ℕ => 2 ^ y)^[h] x = AbcInequalityFields.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    change 2 ^ ((fun y : ℕ => 2 ^ y)^[h] x) = 2 ^ AbcInequalityFields.AbcStatement.tower h x
    rw [ih]

private theorem tower_succ_pos (h x : ℕ) :
    1 ≤ AbcInequalityFields.AbcStatement.tower (h + 1) x :=
  Nat.one_le_pow _ 2 (by decide)

private theorem tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    AbcInequalityFields.AbcStatement.tower h x ≤
      AbcInequalityFields.AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih =>
    change 2 ^ AbcInequalityFields.AbcStatement.tower h x ≤
      2 ^ AbcInequalityFields.AbcStatement.tower h y
    exact Nat.pow_le_pow_right (by decide) ih

private theorem tower_strictMono_right (h : ℕ) {x y : ℕ} (hxy : x < y) :
    AbcInequalityFields.AbcStatement.tower h x <
      AbcInequalityFields.AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih =>
    change 2 ^ AbcInequalityFields.AbcStatement.tower h x <
      2 ^ AbcInequalityFields.AbcStatement.tower h y
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) ih

private theorem tower_le_succ (h x : ℕ) :
    AbcInequalityFields.AbcStatement.tower h x ≤
      AbcInequalityFields.AbcStatement.tower (h + 1) x :=
  self_le_two_pow _

private theorem tower_add (a b x : ℕ) :
    AbcInequalityFields.AbcStatement.tower a
      (AbcInequalityFields.AbcStatement.tower b x) =
      AbcInequalityFields.AbcStatement.tower (a + b) x := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change 2 ^ AbcInequalityFields.AbcStatement.tower a
        (AbcInequalityFields.AbcStatement.tower b x) =
      2 ^ AbcInequalityFields.AbcStatement.tower (a + b) x
    rw [ih]

/-! ## Section 1: ABC Helpers (`AbcInequalityRelative`, `AbcInequalityFields`, `AbcInequalityRationals`) -/

private theorem rat_log_discr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
  have h := NumberField.rootDiscr_rat
  rw [NumberField.rootDiscr_def, Module.finrank_self] at h
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  rw [← Int.cast_abs, h, Real.log_one]

private theorem discr_log_div_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F := by
  apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private theorem abc_fixed_from_relative (h : AbcInequalityRelative.Statement) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx hx1
  have H := h.1 d n ℚ F (by simpa using hd) x hx hx1
  change AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤ _ at H
  simp only [rat_log_discr, Module.finrank_self, Nat.cast_one, Real.log_one,
    zero_div, add_zero, zero_add, one_pow, mul_one] at H
  rw [hd] at H
  exact H

private theorem abc_fixed_le_allDegrees_const (d n : ℕ) (hd : 1 ≤ d) :
    2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) ≤
      2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) := by
  apply pow_mono_exp 2 _ _ (by decide)
  apply pow_mono_exp 2 _ _ (by decide)
  refine le_trans ?_ (self_le_two_pow _)
  exact Nat.mul_le_mul
    (pow_mono_exp _ _ _ (Nat.factorial_pos (d + 3)) (by omega))
    (pow_mono_exp _ _ _ (by omega) (by omega))

private theorem abc_slope_one_const_le (t : ℕ) :
    2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := by
  apply pow_mono_exp 2 _ _ (by decide)
  refine le_trans ?_ (self_le_two_pow _)
  exact Nat.mul_le_mul_right _ (by decide : (2 : ℕ) ^ 13 ≤ 2 ^ 16)

private theorem rat_integral_cast (z : ℤ) :
    (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv.symm z) = (z : ℚ) := by
  rw [← Rat.ringOfIntegersEquiv_apply_coe, RingEquiv.apply_symm_apply]

private theorem rat_integer_finrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
  let e : (𝓞 ℚ) ≃ₗ[ℤ] ℤ :=
    { Rat.ringOfIntegersEquiv.toAddEquiv with
      map_smul' := fun r x => map_zsmul Rat.ringOfIntegersEquiv r x }
  calc
    Module.finrank ℤ (𝓞 ℚ) = Module.finrank ℤ ℤ := e.finrank_eq
    _ = 1 := Module.finrank_self ℤ

private theorem rat_absNorm_span_nat (p : ℕ) :
    Ideal.absNorm (Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))) = p := by
  have hn : Algebra.norm ℤ (p : 𝓞 ℚ) = (p : ℤ) := by
    have hc : algebraMap ℤ (𝓞 ℚ) (p : ℤ) = (p : 𝓞 ℚ) := by simp
    rw [← hc, Algebra.norm_algebraMap, rat_integer_finrank, pow_one]
  rw [Ideal.absNorm_span_singleton (p : 𝓞 ℚ), hn]
  simp

private theorem prime_ringOfIntegers_of_natPrime {p : ℕ} (hp : p.Prime) :
    Prime (p : 𝓞 ℚ) := by
  let e : (𝓞 ℚ) ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have he_p : e (p : 𝓞 ℚ) = (p : ℤ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hpZ.1
    rw [← he_p, h0, map_zero]
  · intro hu
    apply hpZ.2.1
    rcases hu with ⟨u, hu⟩
    refine ⟨Units.map e.toRingHom.toMonoidHom u, ?_⟩
    simpa [he_p] using congrArg e hu
  · intro a b hab
    rcases hab with ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ e a * e b := ⟨e c, by simpa [map_mul, he_p] using congrArg e hc⟩
    rcases hpZ.2.2 (e a) (e b) hZ with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨e.symm k, e.injective ?_⟩
      simpa [map_mul, he_p] using hk
    · right
      refine ⟨e.symm k, e.injective ?_⟩
      simpa [map_mul, he_p] using hk

private def ratSpectrumOfPrime (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))
  isPrime := by
    have hp0 : (p : 𝓞 ℚ) ≠ 0 := (prime_ringOfIntegers_of_natPrime hp).ne_zero
    exact (Ideal.span_singleton_prime hp0).mpr (prime_ringOfIntegers_of_natPrime hp)
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact (prime_ringOfIntegers_of_natPrime hp).ne_zero

private theorem ratSpectrumOfPrime_absNorm (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratSpectrumOfPrime p hp).asIdeal = p :=
  rat_absNorm_span_nat p

private theorem spectrum_ext {P Q : HeightOneSpectrum (𝓞 ℚ)}
    (h : P.asIdeal = Q.asIdeal) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem rat_spectrum_data (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime ∧
    v.asIdeal = Ideal.span ({(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} : Set (𝓞 ℚ)) ∧
    ∀ z : ℤ, Rat.ringOfIntegersEquiv.symm z ∈ v.asIdeal ↔
      (Ideal.absNorm v.asIdeal : ℤ) ∣ z := by
  let e : (𝓞 ℚ) ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal (𝓞 ℚ) := v.asIdeal
  let J : Ideal ℤ := Ideal.comap e.symm.toRingHom I
  have hIprime : I.IsPrime := v.isPrime
  have hJprime : J.IsPrime := Ideal.comap_isPrime e.symm.toRingHom I
  have hIne : I ≠ ⊥ := v.ne_bot
  have hJne : J ≠ ⊥ := by
    intro hJ
    apply hIne
    apply le_antisymm _ bot_le
    intro x hx
    have hxJ : e x ∈ J := by
      change e.symm (e x) ∈ I
      simpa only [RingEquiv.symm_apply_apply] using hx
    rw [hJ] at hxJ
    have hx0 : e x = 0 := by simpa using hxJ
    have hxzero : x = 0 := e.injective (by simpa only [map_zero] using hx0)
    simp [hxzero]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, J = Ideal.span ({z} : Set ℤ) :=
    (IsPrincipalIdealRing.principal J).principal
  have hz0 : z ≠ 0 := by
    intro h0
    apply hJne
    rw [hz, h0]
    simp
  have hzPrime : Prime z := by
    have hsp : (Ideal.span ({z} : Set ℤ)).IsPrime := hz ▸ hJprime
    exact (Ideal.span_singleton_prime hz0).mp hsp
  let p : ℕ := z.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.mp hzPrime
  have hpz : (p : ℤ) = z ∨ (p : ℤ) = -z := by
    dsimp [p]
    cases z with
    | ofNat n => exact Or.inl rfl
    | negSucc n => exact Or.inr rfl
  have hJp : J = Ideal.span ({(p : ℤ)} : Set ℤ) := by
    rw [hz]
    rcases hpz with h | h
    · rw [h]
    · rw [h]
      ext w
      simp only [Ideal.mem_span_singleton]
      exact ⟨fun ⟨k, hk⟩ => ⟨-k, by linarith⟩, fun ⟨k, hk⟩ => ⟨-k, by linarith⟩⟩
  have hmemI (x : 𝓞 ℚ) : x ∈ I ↔ (p : ℤ) ∣ e x := by
    have H : e x ∈ J ↔ x ∈ I := by
      change e.symm (e x) ∈ I ↔ x ∈ I
      rw [RingEquiv.symm_apply_apply]
    rw [← H, hJp, Ideal.mem_span_singleton]
  have hIspan : I = Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
    have hcast : e.symm (p : ℤ) = (p : 𝓞 ℚ) := by simp
    rw [← hcast]
    ext x
    rw [hmemI, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm k, e.injective ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using hk
    · rintro ⟨k, hk⟩
      refine ⟨e k, ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hk
  have hpnorm : Ideal.absNorm I = p := by
    rw [hIspan, rat_absNorm_span_nat]
  refine ⟨hpnorm.symm ▸ hp, ?_, ?_⟩
  · rw [hpnorm]
    exact hIspan
  · intro w
    rw [hpnorm, hmemI, RingEquiv.apply_symm_apply]

private theorem rat_valuation_int_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    v.valuation ℚ (z : ℚ) = 1 ↔ ¬ (Ideal.absNorm v.asIdeal ∣ z.natAbs) := by
  have hval : v.valuation ℚ (z : ℚ) = v.intValuation (Rat.ringOfIntegersEquiv.symm z) := by
    rw [← rat_integral_cast z, v.valuation_of_algebraMap]
  rw [hval, HeightOneSpectrum.intValuation_eq_one_iff, (rat_spectrum_data v).2.2 z]
  refine not_congr ?_
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]

private theorem rat_valuation_reduced_div_ne_one_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℤ} {d : ℕ}
    (hd : 0 < d) (hcop : Nat.Coprime n.natAbs d) :
    v.valuation ℚ ((n : ℚ) / (d : ℚ)) ≠ 1 ↔
      (Ideal.absNorm v.asIdeal ∣ n.natAbs ∨ Ideal.absNorm v.asIdeal ∣ d) := by
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hvd_ne : v.valuation ℚ (d : ℚ) ≠ 0 := (v.valuation ℚ).ne_zero_iff.mpr hd_ne
  rw [map_div₀]
  have hdiv1 : v.valuation ℚ (n : ℚ) / v.valuation ℚ (d : ℚ) = 1 ↔
      (v.valuation ℚ (n : ℚ) = 1 ∧ v.valuation ℚ (d : ℚ) = 1) := by
    rw [div_eq_one_iff_eq hvd_ne]
    constructor
    · intro heq
      by_cases h1 : v.valuation ℚ (n : ℚ) = 1
      · exact ⟨h1, heq ▸ h1⟩
      · exfalso
        have h2 : v.valuation ℚ (d : ℚ) ≠ 1 := heq ▸ h1
        have hdvd1 : Ideal.absNorm v.asIdeal ∣ n.natAbs :=
          Classical.not_not.mp (mt (rat_valuation_int_eq_one_iff v n).mpr h1)
        have hdvd2 : Ideal.absNorm v.asIdeal ∣ d := by
          have h' : Ideal.absNorm v.asIdeal ∣ (d : ℤ).natAbs :=
            Classical.not_not.mp (mt (rat_valuation_int_eq_one_iff v (d : ℤ)).mpr h2)
          simpa using h'
        have hdvd_gcd : Ideal.absNorm v.asIdeal ∣ Nat.gcd n.natAbs d :=
          Nat.dvd_gcd hdvd1 hdvd2
        rw [hcop.gcd_eq_one] at hdvd_gcd
        exact (rat_spectrum_data v).1.not_dvd_one hdvd_gcd
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  rw [ne_eq, hdiv1]
  have hn1 := rat_valuation_int_eq_one_iff v n
  have hd1 : v.valuation ℚ (d : ℚ) = 1 ↔ ¬ (Ideal.absNorm v.asIdeal ∣ d) := by
    simpa using rat_valuation_int_eq_one_iff v (d : ℤ)
  rw [hn1, hd1]
  tauto

private theorem rat_logarithmicRadical_eq
    (x : ℚ) {m : ℕ} (hm_pos : 0 < m)
    (hm : m = x.num.natAbs * (x.num - x.den).natAbs * x.den) :
    AbcInequalityFields.AbcStatement.logarithmicRadical x =
      Real.log (AbcInequalityRationals.AbcStatement.naturalRadical m : ℝ) := by
  have hd_pos : 0 < x.den := x.den_pos
  have hd_neQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hcop1 : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hcop2 : Nat.Coprime (x.num - (x.den : ℤ)).natAbs x.den := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop1.gcd_eq_one]
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have hd1 : ((Nat.gcd (x.num - (x.den : ℤ)).natAbs x.den : ℕ) : ℤ) ∣
        (x.num - (x.den : ℤ)) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : ((Nat.gcd (x.num - (x.den : ℤ)).natAbs x.den : ℕ) : ℤ) ∣ (x.den : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hd3 := dvd_add hd1 hd2
    rw [sub_add_cancel] at hd3
    exact Int.natCast_dvd.mp hd3
  have hx1_div : x - 1 = ((x.num - (x.den : ℤ) : ℤ) : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [Int.cast_sub, Int.cast_natCast, sub_div, div_self hd_neQ]
  let S : Finset ℕ := m.primeFactors
  let φ : {p : ℕ // p ∈ S} → HeightOneSpectrum (𝓞 ℚ) :=
    fun p => ratSpectrumOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hEq
    apply Subtype.ext
    have hN := congrArg (fun v => Ideal.absNorm v.asIdeal) hEq
    simpa only [φ, ratSpectrumOfPrime_absNorm] using hN
  let emb : {p : ℕ // p ∈ S} ↪ HeightOneSpectrum (𝓞 ℚ) := ⟨φ, hφ_inj⟩
  let t : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.attach.map emb
  have hmem_t (v : HeightOneSpectrum (𝓞 ℚ)) :
      v ∈ t ↔ Ideal.absNorm v.asIdeal ∈ S := by
    simp only [t, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hpS, rfl⟩
      simpa only [emb, Function.Embedding.coeFn_mk, φ, ratSpectrumOfPrime_absNorm] using hpS
    · intro hvS
      refine ⟨Ideal.absNorm v.asIdeal, hvS, ?_⟩
      apply spectrum_ext
      exact (rat_spectrum_data v).2.1.symm
  have hcond (v : HeightOneSpectrum (𝓞 ℚ)) :
      (v.valuation ℚ x ≠ 1 ∨ v.valuation ℚ (x - 1) ≠ 1) ↔ v ∈ t := by
    rw [hmem_t]
    have hv1 : v.valuation ℚ x ≠ 1 ↔
        (Ideal.absNorm v.asIdeal ∣ x.num.natAbs ∨ Ideal.absNorm v.asIdeal ∣ x.den) := by
      conv_lhs => rw [← Rat.num_div_den x]
      exact rat_valuation_reduced_div_ne_one_iff v hd_pos hcop1
    have hv2 : v.valuation ℚ (x - 1) ≠ 1 ↔
        (Ideal.absNorm v.asIdeal ∣ (x.num - (x.den : ℤ)).natAbs ∨
          Ideal.absNorm v.asIdeal ∣ x.den) := by
      conv_lhs => rw [hx1_div]
      exact rat_valuation_reduced_div_ne_one_iff v hd_pos hcop2
    rw [hv1, hv2]
    have hpv : (Ideal.absNorm v.asIdeal).Prime := (rat_spectrum_data v).1
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm_pos
    change _ ↔ Ideal.absNorm v.asIdeal ∈ m.primeFactors
    rw [Nat.mem_primeFactors, and_iff_right hpv, and_iff_left hm_ne, hm,
      hpv.dvd_mul, hpv.dvd_mul]
    tauto
  unfold AbcInequalityFields.AbcStatement.logarithmicRadical
  rw [Module.finrank_self, Nat.cast_one, div_one]
  have hfinsum :
      (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
        (_ : v.valuation ℚ x ≠ 1 ∨ v.valuation ℚ (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ t, Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_cond_eq_sum_of_cond_iff _ (fun {_} _ => hcond _)
  rw [hfinsum]
  have hsum_t :
      ∑ v ∈ t, Real.log (Ideal.absNorm v.asIdeal) =
        ∑ p ∈ S, Real.log (p : ℝ) := by
    dsimp [t]
    rw [Finset.sum_map]
    have heq : ∀ p : {p : ℕ // p ∈ S},
        Real.log (Ideal.absNorm (emb p).asIdeal : ℝ) = Real.log (p.1 : ℝ) := by
      intro p
      simp only [emb, Function.Embedding.coeFn_mk, φ, ratSpectrumOfPrime_absNorm]
    rw [Finset.sum_congr rfl (fun p _ => heq p)]
    exact Finset.sum_attach S (fun p => Real.log (p : ℝ))
  rw [hsum_t]
  unfold AbcInequalityRationals.AbcStatement.naturalRadical
  rw [Nat.cast_prod]
  symm
  apply Real.log_prod
  intro p hp
  exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hp))

private theorem rat_div_num_den_of_coprime {c a : ℕ} (hc : 0 < c) (ha : 0 < a)
    (hcop : c.Coprime a) :
    ((c : ℚ) / (a : ℚ)).num = (c : ℤ) ∧ ((c : ℚ) / (a : ℚ)).den = a := by
  let x : ℚ := (c : ℚ) / (a : ℚ)
  have hx_pos : (0 : ℚ) < x :=
    div_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr ha)
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hnum_q_pos : (0 : ℚ) < (x.num : ℚ) := by
    have hmul : (x.num : ℚ) = x * (x.den : ℚ) := by
      calc
        (x.num : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) :=
          (div_mul_cancel₀ _ (ne_of_gt hden_pos)).symm
        _ = x * (x.den : ℚ) := by rw [Rat.num_div_den]
    rw [hmul]
    exact mul_pos hx_pos hden_pos
  have hnum_pos : 0 < x.num := Int.cast_pos.mp hnum_q_pos
  have hnum_abs : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hcross_q : (x.num : ℚ) * (a : ℚ) = (c : ℚ) * (x.den : ℚ) := by
    have heq : (x.num : ℚ) / (x.den : ℚ) = (c : ℚ) / (a : ℚ) := Rat.num_div_den x
    exact (div_eq_div_iff (ne_of_gt hden_pos) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))).mp heq
  have hcross_nat : x.num.natAbs * a = c * x.den := by
    have hcross_int : x.num * (a : ℤ) = (c : ℤ) * (x.den : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      exact hcross_q
    rw [← hnum_abs] at hcross_int
    exact_mod_cast hcross_int
  have hdvd1 : x.den ∣ a := by
    have hd : x.den ∣ x.num.natAbs * a := ⟨c, by linarith⟩
    exact x.reduced.symm.dvd_of_dvd_mul_left hd
  have hdvd2 : a ∣ x.den := by
    have hd : a ∣ c * x.den := ⟨x.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hden_eq : x.den = a := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_nat_eq : x.num.natAbs = c := by
    rw [hden_eq] at hcross_nat
    exact Nat.eq_of_mul_eq_mul_right ha hcross_nat
  refine ⟨?_, hden_eq⟩
  rw [← hnum_abs, hnum_nat_eq]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem exp_tower2_le_tower3_succ (m : ℕ) :
    Real.exp (AbcInequalityFields.AbcStatement.tower 2 m : ℝ) ≤
      (AbcInequalityRationals.AbcStatement.tower 3 (m + 1) : ℝ) := by
  let T : ℕ := AbcInequalityFields.AbcStatement.tower 2 m
  have hexp_eq : Real.exp (T : ℝ) = (Real.exp 1) ^ T := by
    rw [← Real.exp_nat_mul, mul_one]
  have hexp_le_four : (Real.exp 1) ^ T ≤ (4 : ℝ) ^ T :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1))
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4) T
  have hfour_eq : (4 : ℝ) ^ T = ((2 ^ (2 * T) : ℕ) : ℝ) := by
    have h4 : (4 : ℕ) ^ T = 2 ^ (2 * T) := by
      change (2 ^ 2) ^ T = 2 ^ (2 * T)
      rw [← pow_mul]
    exact_mod_cast h4
  have h2T_le : 2 * T ≤ AbcInequalityFields.AbcStatement.tower 2 (m + 1) := by
    change 2 * 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (m + 1))
    rw [Nat.mul_comm, ← pow_succ]
    apply pow_mono_exp 2 _ _ (by decide)
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ]
    omega
  have hpow_le : 2 ^ (2 * T) ≤ AbcInequalityRationals.AbcStatement.tower 3 (m + 1) := by
    rw [tower_eq]
    exact pow_mono_exp 2 _ _ (by decide) h2T_le
  calc
    Real.exp (T : ℝ) = (Real.exp 1) ^ T := hexp_eq
    _ ≤ (4 : ℝ) ^ T := hexp_le_four
    _ = ((2 ^ (2 * T) : ℕ) : ℝ) := hfour_eq
    _ ≤ (AbcInequalityRationals.AbcStatement.tower 3 (m + 1) : ℝ) :=
      Nat.cast_le.mpr hpow_le

/-! ## Section 2: `ClassGroupsAndFields` Helpers -/

private theorem cg_tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    ClassGroupsAndFields.AbcStatement.tower h x ≤
      ClassGroupsAndFields.AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih =>
    change 2 ^ ClassGroupsAndFields.AbcStatement.tower h x ≤
      2 ^ ClassGroupsAndFields.AbcStatement.tower h y
    exact Nat.pow_le_pow_right (by decide) ih

private theorem cg_tower_shift (h x : ℕ) :
    ClassGroupsAndFields.AbcStatement.tower h (2 ^ x) =
      ClassGroupsAndFields.AbcStatement.tower (h + 1) x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 2 ^ ClassGroupsAndFields.AbcStatement.tower h (2 ^ x) =
      2 ^ ClassGroupsAndFields.AbcStatement.tower (h + 1) x
    rw [ih]

private theorem le_succ_mul_self_of_le {d g : ℕ} (hd : d ≤ g) : d ≤ (g + 1) * g := by
  rcases g with _ | g
  · omega
  · nlinarith

private theorem cg_fiveExp_le_towerConst {k g : ℕ} (hk : k ≤ (g + 1) * g) :
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant k g ≤
      ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g := by
  unfold ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
  unfold ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst
  rw [← cg_tower_shift 5 ((g + 2) ^ 27)]
  apply cg_tower_mono_right 5
  have hg6 : (g + 1) ^ 6 ≤ 2 ^ ((g + 1) * 6) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (self_le_two_pow (g + 1)) 6
  have hmul : 2 ^ (7 * (k + 4) ^ 4) * (g + 1) ^ 6 ≤ 2 ^ (7 * (k + 4) ^ 4 + (g + 1) * 6) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hg6
  refine hmul.trans (pow_mono_exp 2 _ _ (by decide) ?_)
  have hk4 : k + 4 ≤ (g + 2) ^ 2 := by nlinarith
  have hpow4 : (k + 4) ^ 4 ≤ (g + 2) ^ 8 := by
    calc
      (k + 4) ^ 4 ≤ ((g + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left hk4 4
      _ = (g + 2) ^ (2 * 4) := (pow_mul (g + 2) 2 4).symm
      _ = (g + 2) ^ 8 := rfl
  have hg2_ge2 : 2 ≤ g + 2 := by omega
  have hg2_3 : 8 ≤ (g + 2) ^ 3 := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left hg2_ge2 3
  have hterm1 : 7 * (k + 4) ^ 4 ≤ (g + 2) ^ 11 := by
    calc
      7 * (k + 4) ^ 4 ≤ (g + 2) ^ 3 * (g + 2) ^ 8 :=
        Nat.mul_le_mul (by omega) hpow4
      _ = (g + 2) ^ (3 + 8) := (pow_add (g + 2) 3 8).symm
      _ = (g + 2) ^ 11 := rfl
  have hterm2 : (g + 1) * 6 ≤ (g + 2) ^ 11 := by
    have h4 : (g + 1) * 6 ≤ (g + 2) ^ 4 := by
      calc
        (g + 1) * 6 ≤ (g + 2) * (g + 2) ^ 3 := Nat.mul_le_mul (by omega) (by omega)
        _ = (g + 2) ^ 1 * (g + 2) ^ 3 := by rw [pow_one]
        _ = (g + 2) ^ (1 + 3) := (pow_add (g + 2) 1 3).symm
        _ = (g + 2) ^ 4 := rfl
    exact h4.trans (pow_mono_exp (g + 2) 4 11 (by omega) (by decide))
  calc
    7 * (k + 4) ^ 4 + (g + 1) * 6 ≤ (g + 2) ^ 11 + (g + 2) ^ 11 :=
      Nat.add_le_add hterm1 hterm2
    _ = 2 * (g + 2) ^ 11 := (two_mul _).symm
    _ ≤ (g + 2) ^ 1 * (g + 2) ^ 11 := by
      rw [pow_one]
      exact Nat.mul_le_mul_right _ hg2_ge2
    _ = (g + 2) ^ 12 := by rw [← pow_add]
    _ ≤ (g + 2) ^ 27 := pow_mono_exp (g + 2) 12 27 (by omega) (by decide)

private theorem cg_atMost_mono {S : Set ClassGroupsAndFields.CountingFields.Subfields}
    {x y : ℝ} (h : ClassGroupsAndFields.CountingFields.AtMost S x) (hxy : x ≤ y) :
    ClassGroupsAndFields.CountingFields.AtMost S y :=
  ⟨h.1, h.2.trans hxy⟩

/-! ## Section 3: `SerreUniformityQuestion` Threshold Helper -/

private theorem serre_exp_le (d : ℕ) (hd : 1 ≤ d) :
    max (2 ^ 20) (d * 4) + 1 ≤ 2 ^ (360 * d ^ 2 + 13) := by
  let E : ℕ := 360 * d ^ 2 + 13
  have hE_ge : 21 ≤ E := by
    dsimp [E]
    nlinarith
  have hK1 : 2 ^ 20 + 1 ≤ 2 ^ E := by
    have h21 : 2 ^ 20 + 1 ≤ 2 ^ 21 := by decide
    exact h21.trans (pow_mono_exp 2 21 E (by decide) hE_ge)
  have hK2 : d * 4 + 1 ≤ 2 ^ E := by
    have hlin : d * 4 + 1 ≤ E := by
      dsimp [E]
      nlinarith
    exact hlin.trans (self_le_two_pow E)
  have hmax : max (2 ^ 20) (d * 4) + 1 = max (2 ^ 20 + 1) (d * 4 + 1) := by omega
  rw [hmax]
  exact max_le hK1 hK2

private theorem serre_threshold_le (d : ℕ) (hd : 1 ≤ d) :
    2 ^ 2 ^ 2 ^ 20 * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have hd4 : d ^ 4 ≤ 2 ^ (d * 4) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (self_le_two_pow d) 4
  have hprod : 2 ^ 2 ^ 2 ^ 20 * d ^ 4 ≤ 2 ^ (2 ^ 2 ^ 20 + d * 4) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hd4
  refine hprod.trans (pow_mono_exp 2 _ _ (by decide) ?_)
  let K : ℕ := max (2 ^ 20) (d * 4)
  have hsum_K : 2 ^ (2 ^ 20) + d * 4 ≤ 2 ^ (K + 1) := by
    have h1 : 2 ^ (2 ^ 20) ≤ 2 ^ K := pow_mono_exp 2 _ _ (by decide) (le_max_left _ _)
    have h2 : d * 4 ≤ 2 ^ K := (le_max_right _ _).trans (self_le_two_pow K)
    calc
      2 ^ (2 ^ 20) + d * 4 ≤ 2 ^ K + 2 ^ K := Nat.add_le_add h1 h2
      _ = 2 ^ K * 2 := (mul_two _).symm
      _ = 2 ^ (K + 1) := (pow_succ 2 K).symm
  exact hsum_K.trans (pow_mono_exp 2 _ _ (by decide) (serre_exp_le d hd))

/-! ## Section 4: `PolynomialValues` First-Quadrant Sector Characterization -/

private theorem mem_sector_zero_pi_div_two_iff (x y : ℝ) :
    (x, y) ∈ PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.pi / 2) ↔
      0 ≤ x ∧ 0 ≤ y := by
  change (∃ r θ : ℝ, 0 ≤ r ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      (x, y) = (r * Real.cos θ, r * Real.sin θ)) ↔ 0 ≤ x ∧ 0 ≤ y
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨r, θ, hr, hθ0, hθ1, hx, hy⟩
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith [Real.pi_pos]⟩
    exact ⟨hx ▸ mul_nonneg hr hcos, hy ▸ mul_nonneg hr hsin⟩
  · rintro ⟨hx, hy⟩
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr0 : r = 0
    · have hsum0 : x ^ 2 + y ^ 2 = 0 := by nlinarith
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact ⟨0, 0, le_rfl, le_rfl, by positivity, by simp [hx0], by simp [hy0]⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hx_le_r : x ≤ r := by nlinarith
      have hdiv_nonneg : 0 ≤ x / r := div_nonneg hx hr_nonneg
      have hdiv_le_one : x / r ≤ 1 := (div_le_one hr_pos).mpr hx_le_r
      let θ : ℝ := Real.arccos (x / r)
      refine ⟨r, θ, hr_nonneg, Real.arccos_nonneg _,
        Real.arccos_le_pi_div_two.mpr hdiv_nonneg, ?_, ?_⟩
      · dsimp [θ]
        rw [Real.cos_arccos (by linarith) hdiv_le_one, mul_div_cancel₀ x hr0]
      · dsimp [θ]
        rw [Real.sin_arccos]
        have hsub : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by
          field_simp [hr0]
          linarith [hr_sq]
        rw [hsub, Real.sqrt_sq (div_nonneg hy hr_nonneg), mul_div_cancel₀ y hr0]

/-! ## Section 5: `FueterPolyaConjecture` 9-Tower Constant Hierarchy Helpers -/

private theorem two_pow_le_comparisonConstantDiagonal (r : ℕ) (hr : 1 ≤ r) :
    2 ^ r ≤ FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal r := by
  unfold FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal
  unfold FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant
  dsimp only
  let b : ℕ := r ^ 2
  let E : ℕ := 100 * (b + 1) * r * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * r + 1)
  let Ab : ℕ := 4 * r * (5 + (b + 2) * E + 2 * b)
  let H : ℕ := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * r ^ 2)
  let Y : ℕ := 7 * r * H * b * E ^ 3 * Ab ^ 2
  have hb : 1 ≤ b := by dsimp [b]; nlinarith
  have hE : 1 ≤ E := by
    dsimp [E]
    have h1 : 1 ≤ 100 * (b + 1) * r := by nlinarith
    have h2 : 1 ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * r + 1 := Nat.succ_pos _
    exact Nat.mul_pos h1 h2
  have hAb : 1 ≤ Ab := by
    dsimp [Ab]
    have h1 : 1 ≤ 4 * r := by omega
    have h2 : 1 ≤ 5 + (b + 2) * E + 2 * b := by omega
    exact Nat.mul_pos h1 h2
  have h2r_le_H : 2 ^ r ≤ H := by
    have h_base : 2 ^ r ≤ 3 ^ (25 + b) := by
      have hr_le : r ≤ 25 + b := by dsimp [b]; nlinarith
      exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) hr_le)
    have h_mul : 3 ^ (25 + b) ≤ 3 ^ (25 + b) * E ^ (b + 2) :=
      Nat.le_mul_of_pos_right _ (pow_pos hE _)
    have h_exp : 3 ^ (25 + b) * E ^ (b + 2) ≤ H := by
      dsimp [H]
      exact Nat.le_self_pow (by nlinarith : 8 * r ^ 2 ≠ 0) _
    exact h_base.trans (h_mul.trans h_exp)
  have hH_le_Y : H ≤ Y := by
    dsimp [Y]
    have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
    have hAb2 : 1 ≤ Ab ^ 2 := one_le_pow₀ hAb
    have h1 : H ≤ 7 * r * H := Nat.le_mul_of_pos_left H (by omega)
    have h2 : 7 * r * H ≤ 7 * r * H * b := Nat.le_mul_of_pos_right _ hb
    have h3 : 7 * r * H * b ≤ 7 * r * H * b * E ^ 3 := Nat.le_mul_of_pos_right _ hE3
    exact h1.trans (h2.trans (h3.trans (Nat.le_mul_of_pos_right _ hAb2)))
  have hY_le_pow : Y ≤ Y ^ (2 * b) :=
    Nat.le_self_pow (by omega : 2 * b ≠ 0) Y
  have hpow_le_out : Y ^ (2 * b) ≤ 100 * b * r * E ^ 3 * Ab * Y ^ (2 * b) + 100 := by
    have hpref : 1 ≤ 100 * b * r * E ^ 3 * Ab := by
      have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
      have hp1 : 1 ≤ 100 * b * r := by nlinarith
      exact Nat.mul_pos (Nat.mul_pos hp1 hE3) hAb
    exact (Nat.le_mul_of_pos_left _ hpref).trans (Nat.le_add_right _ 100)
  exact h2r_le_H.trans (hH_le_Y.trans (hY_le_pow.trans hpow_le_out))

private theorem aux_tower_lt {c a x : ℕ} (hc : 1 ≤ c) (hax : a ≤ x) :
    2 ^ 2 ^ a < 2 ^ 2 ^ (c * x + c) := by
  have hlin : a < c * x + c := by nlinarith
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hlin)

private theorem le_blockSize (m : ℕ) :
    m ≤ FueterPolyaConjecture.Arithmetic.blockSize m := by
  unfold FueterPolyaConjecture.Arithmetic.blockSize
  unfold FueterPolyaConjecture.Arithmetic.primitiveElementConstant
  have h1 : m ≤ 32 * (m + 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ 16 * (m + 1) ^ 3 := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos m) 3)
  have h3 : 1 ≤ FueterPolyaConjecture.Arithmetic.kappa1 m m +
      FueterPolyaConjecture.Arithmetic.normFormConstant m + 16 * (m + 1) ^ 3 := by omega
  exact h1.trans (Nat.le_mul_of_pos_right _ h3)

private theorem two_pow_two_pow_le_pow_four_pow {a b c : ℕ} (hab : a ≤ b) (hc : 2 ≤ c) :
    2 ^ (2 ^ a) ≤ c ^ (4 ^ b) := by
  have hexp : 2 ^ a ≤ 4 ^ b :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hab).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) b)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hexp).trans
    (Nat.pow_le_pow_left hc (4 ^ b))

private theorem tower3_four_le_kappa22 (t u : ℕ) :
    AbcInequalityFields.AbcStatement.tower 3 4 ≤
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 2 9 1 t u := by
  open FueterPolyaConjecture.Arithmetic.Roth.Subspace in
  have hk8 : 4 ≤ kappa8 2 9 := by
    unfold kappa8
    omega
  have hk9 : 16 ≤ kappa9 2 9 t := by
    unfold kappa9
    have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
    nlinarith
  have hk10 : AbcInequalityFields.AbcStatement.tower 1 4 ≤ kappa10 2 9 t := by
    have ht1_eq : AbcInequalityFields.AbcStatement.tower 1 4 = 16 := by decide
    rw [ht1_eq]
    unfold kappa10
    have hdiv : 5 ≤ (kappa9 2 9 t + 3 + kappa6 2 9 + 1) / 2 := by omega
    have hpow : 32 ≤ 4 ^ ((kappa9 2 9 t + 3 + kappa6 2 9 + 1) / 2) := by
      have h32 : (32 : ℕ) = 2 ^ 5 := by decide
      rw [h32]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hdiv).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    omega
  have hk12 : 1 ≤ kappa12 2 9 1 t := by
    unfold kappa12
    omega
  have hk14 : 1 ≤ kappa14 2 9 1 t := by
    unfold kappa14
    have hsum : 1 ≤ kappa9 2 9 t + kappa8 2 9 := by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hsum) hk12
  have hk16 : AbcInequalityFields.AbcStatement.tower 3 4 ≤ kappa16 2 9 1 t := by
    unfold kappa16 kappa2
    have hbase : 2 ≤ 2 * kappa14 2 9 1 t + 2 := by omega
    have ht3_unfold (x : ℕ) :
        AbcInequalityFields.AbcStatement.tower 3 x =
          2 ^ (2 ^ AbcInequalityFields.AbcStatement.tower 1 x) := rfl
    rw [ht3_unfold 4]
    exact (two_pow_two_pow_le_pow_four_pow hk10 hbase).trans (Nat.le_add_right _ _)
  have hk22 : kappa16 2 9 1 t ≤ kappa22 2 9 1 t u := by
    unfold kappa22
    have hle_sum : kappa16 2 9 1 t ≤
        2 + 9 + 1 + t + u + kappa10 2 9 t + kappa5 2 t + kappa11 2 9 1 t +
        kappa12 2 9 1 t + kappa13 2 9 1 t + kappa15 2 9 t + kappa14 2 9 1 t +
        kappa16 2 9 1 t + kappa17 2 9 1 t u + kappa18 2 9 1 t u (1 + 1) +
        kappa19 2 9 1 t u (1 + 1) + kappa21 2 9 1 t + kappa20 2 9 t + 10 := by omega
    exact hle_sum.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  exact hk16.trans hk22

private theorem step_lt_kappa31 (cz bs : ℕ → ℕ) (m : ℕ) :
    cz (bs m) < FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 cz bs m := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem step_le_kappa29
    (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) :
    B (5 * FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 N q d t u ^ 2) ≤
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 B cF N q d t u := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem step_le_kappa30
    (ht : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) :
    ht N q d t u ≤ FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 ht N q d t u := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem step_le_kappa37
    (ht : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ) (s u : ℕ) :
    ht 2 9 1 (2 * (2 + 3 + 1) * (s + 1) - 1) u ≤
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 ht C₃ Cₑ 2 3 1 s u := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37
  have hmem : (1 : ℕ) ∈ Finset.range 2 := by decide
  have hsum := Finset.single_le_sum
    (f := fun k => ht (Nat.choose 2 k) (3 ^ 2) 1 (2 * (2 + 3 + 1) * (s + 1) - 1) u)
    (fun _ _ => Nat.zero_le _) hmem
  have hc21 : Nat.choose 2 1 = 2 := by decide
  have h32 : (3 : ℕ) ^ 2 = 9 := by decide
  rw [hc21, h32] at hsum
  have hp1 : 1 ≤ C₃ 2 3 1 + Cₑ 2 3 1 + 1 := Nat.succ_pos _
  have hp2 : 1 ≤ (2 + 3 + 2) ^ 2 := by decide
  have hp3 : 1 ≤ 1 + 1 := by decide
  have hp4 : 1 ≤ Nat.factorial 2 + 1 := Nat.succ_pos _
  have hp5 : 1 ≤ s + 1 := Nat.succ_pos _
  have hpref : 1 ≤ (C₃ 2 3 1 + Cₑ 2 3 1 + 1) * (2 + 3 + 2) ^ 2 *
      (1 + 1) * (Nat.factorial 2 + 1) * (s + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3) hp4) hp5
  exact (hsum.trans (Nat.le_add_left _ 1)).trans (Nat.le_mul_of_pos_left _ hpref)

private theorem step_le_kappa39
    (ht : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) (t : ℕ) :
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 ht C₃ Cₑ 2 3 1
        (2 ^ 2 * (t + 1) - 1) (2 * 3 ^ 2 * 2 ^ 2 * (2 + 3 + 1) * (t + 1) - 1) ≤
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 ht C₃ Cₑ C₇ Cₚ 2 1 t := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38
  have ha : 1 ≤ 8 * 2 ^ 2 * (t + 1) := Nat.mul_pos (by decide) (Nat.succ_pos t)
  have hb1 : 1 ≤ C₃ 2 (2 + 1) 1 + C₇ 2 (2 + 1) 1 + Cₚ 1 + 1 := Nat.succ_pos _
  have hpref : 1 ≤ 8 * 2 ^ 2 * (t + 1) *
      ((C₃ 2 (2 + 1) 1 + C₇ 2 (2 + 1) 1 + Cₚ 1 + 1) * (0 + 1) *
        (2 + (2 + 1) + 1) * (1 + 1) * ((2 + 1) ^ 2 + 1)) :=
    Nat.mul_pos ha (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb1 (by decide)) (by decide)) (by decide)) (by decide))
  exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hpref)).trans (Nat.le_add_right _ _)

private theorem step_le_sumOfTwoBounds_kappa40 (A : ℕ → ℕ → ℕ → ℕ) :
    A 2 1 ((0 + 1) * (Nat.choose 2 2 + 1)) ≤
      FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds
        (FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 A) := by
  unfold FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem constantZero_lt_termsConst :
    ∃ K : ℕ,
      AbcInequalityFields.AbcStatement.tower 3 4 ≤ K ∧
      FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero K <
        FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  open FueterPolyaConjecture.Arithmetic in
  open FueterPolyaConjecture.Arithmetic.Roth.Subspace in
  open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues in
  let t₀ : ℕ := (0 + 1) * (Nat.choose 2 2 + 1)
  let s₀ : ℕ := 2 ^ 2 * (t₀ + 1) - 1
  let u₀ : ℕ := 2 * 3 ^ 2 * 2 ^ 2 * (2 + 3 + 1) * (t₀ + 1) - 1
  let t₁ : ℕ := 2 * (2 + 3 + 1) * (s₀ + 1) - 1
  let M : ℕ := 5 * kappa22 2 9 1 t₁ u₀ ^ 2
  let K : ℕ := blockSize M
  have hK_tower3 : AbcInequalityFields.AbcStatement.tower 3 4 ≤ K := by
    have h1 : AbcInequalityFields.AbcStatement.tower 3 4 ≤ kappa22 2 9 1 t₁ u₀ :=
      tower3_four_le_kappa22 t₁ u₀
    have h2 : kappa22 2 9 1 t₁ u₀ ≤ M :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
    exact h1.trans (h2.trans (le_blockSize M))
  have h1 : BoundConstants.constantZero K < kappa31 BoundConstants.constantZero blockSize M :=
    step_lt_kappa31 BoundConstants.constantZero blockSize M
  have h2 : kappa31 BoundConstants.constantZero blockSize M ≤
      kappa29 (kappa31 BoundConstants.constantZero blockSize) kappa28 2 9 1 t₁ u₀ :=
    step_le_kappa29 (kappa31 BoundConstants.constantZero blockSize) kappa28 2 9 1 t₁ u₀
  have h3 : kappa29 (kappa31 BoundConstants.constantZero blockSize) kappa28 2 9 1 t₁ u₀ ≤
      kappa41 2 9 1 t₁ u₀ :=
    step_le_kappa30 (kappa29 (kappa31 BoundConstants.constantZero blockSize) kappa28) 2 9 1 t₁ u₀
  have h4 : kappa41 2 9 1 t₁ u₀ ≤
      kappa37 kappa41 kappa34 (kappa33 kappa32) 2 3 1 s₀ u₀ :=
    step_le_kappa37 kappa41 kappa34 (kappa33 kappa32) s₀ u₀
  have h5 : kappa37 kappa41 kappa34 (kappa33 kappa32) 2 3 1 s₀ u₀ ≤
      kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 2 1 t₀ :=
    step_le_kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 t₀
  have h6 : kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 2 1 t₀ ≤
      termsConst :=
    step_le_sumOfTwoBounds_kappa40
      (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)
  exact ⟨K, hK_tower3, lt_of_lt_of_le h1 (h2.trans (h3.trans (h4.trans (h5.trans h6))))⟩

private theorem constantZero_gt_tower6 (k : ℕ) (hk : 1 ≤ k) :
    AbcInequalityFields.AbcStatement.tower 6 (1000 * k ^ 8 + 4) <
      FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero k := by
  open FueterPolyaConjecture.Arithmetic in
  open FueterPolyaConjecture.Arithmetic.ConstantTuple in
  open FueterPolyaConjecture.Arithmetic.BoundConstants in
  open FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily in
  let m : ℕ := 1000 * k ^ 8
  let s : ℕ := constantSizeC m
  have hs_eq : s = AbcInequalityFields.AbcStatement.tower 3 (m + 4) := rfl
  have hs_pos : 1 ≤ s := hs_eq ▸ tower_succ_pos 2 (m + 4)
  have hr_ge_s : s ≤ 20 * s ^ 4 :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) s).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
  have hr_pos : 1 ≤ 20 * s ^ 4 := le_trans hs_pos hr_ge_s
  have hD : 2 ^ s ≤ comparisonConstantDiagonal (20 * s ^ 4) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr_ge_s).trans
      (two_pow_le_comparisonConstantDiagonal (20 * s ^ 4) hr_pos)
  have harg : 2 ^ s ≤ 2 * s * comparisonConstantDiagonal (20 * s ^ 4) :=
    hD.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * s))
  have ht6_lt_M : AbcInequalityFields.AbcStatement.tower 6 (m + 4) <
      constantM comparisonConstantDiagonal auxiliaryConstant s := by
    unfold constantM auxiliaryConstant
    have ht6 : AbcInequalityFields.AbcStatement.tower 6 (m + 4) = 2 ^ 2 ^ (2 ^ s) := by
      rw [hs_eq]
      rfl
    rw [ht6]
    exact aux_tower_lt (c := 100000) (by decide : 1 ≤ 100000) harg
  have hM_le_C : constantM comparisonConstantDiagonal auxiliaryConstant s ≤
      constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m := by
    unfold constantC
    change constantM comparisonConstantDiagonal auxiliaryConstant s ≤
      (constantM comparisonConstantDiagonal auxiliaryConstant s + 1) * s
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hs_pos)
  have hC_le_H : constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m ≤
      constantZero k := by
    unfold constantZero derivativeConstant constantH
    change constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m ≤
      (10 ^ 4 * k ^ 8 *
        (constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m + 1)) ^ 2
    have hk8 : 1 ≤ k ^ 8 := one_le_pow₀ hk
    have h10 : 1 ≤ (10 : ℕ) ^ 4 := Nat.one_le_pow 4 10 (by decide)
    have hpref : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.mul_pos h10 hk8
    exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hpref)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact lt_of_lt_of_le ht6_lt_M (hM_le_C.trans hC_le_H)

private theorem tower9_four_lt_termsConst :
    AbcInequalityFields.AbcStatement.tower 9 4 <
      FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  obtain ⟨K, hK_t3, hK_lt⟩ := constantZero_lt_termsConst
  have hK_ge1 : 1 ≤ K := le_trans (tower_succ_pos 2 4) hK_t3
  have hK_le_arg : K ≤ 1000 * K ^ 8 + 4 := by
    have hk8 : K ≤ K ^ 8 := Nat.le_self_pow (by decide : 8 ≠ 0) K
    omega
  have ht9 : AbcInequalityFields.AbcStatement.tower 9 4 ≤
      AbcInequalityFields.AbcStatement.tower 6 (1000 * K ^ 8 + 4) := by
    rw [← tower_add 6 3 4]
    exact tower_mono_right 6 (hK_t3.trans hK_le_arg)
  exact lt_of_le_of_lt ht9 (lt_trans (constantZero_gt_tower6 K hK_ge1) hK_lt)

end DirectBundle5Arrow

open DirectBundle5Arrow

/-! ## Exported `[lean-direct]` Theorems -/

/-- Full-file implication `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`. -/
theorem abcRelative_implies_abcFields_full :
    AbcInequalityRelative.Statement → AbcInequalityFields.Statement := by
  intro hRel
  have hFixed := abc_fixed_from_relative hRel
  refine ⟨?_, hFixed, ?_⟩
  · intro d n F _ _ hd x hx0 hx1
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hc : ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (abc_fixed_le_allDegrees_const d n (by omega))
    exact (hFixed d n F hd x hx0 hx1).trans (add_le_add le_rfl hc)
  · intro t F _ _ x hx0 hx1
    have hSlope := hRel.2.2 t F x hx0 hx1
    have hc : ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (abc_slope_one_const_le t)
    apply hSlope.trans
    change _ ≤ _ + ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) * _
    rw [mul_add, add_assoc]
    exact add_le_add le_rfl
      (add_le_add (mul_le_mul_of_nonneg_right hc (discr_log_div_nonneg F)) le_rfl)

private theorem tower3_lt_exp_tower2 {x y : ℕ} (hxy : x < y) :
    (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ) <
      Real.exp (AbcInequalityFields.AbcStatement.tower 2 y : ℝ) := by
  let A : ℕ := AbcInequalityFields.AbcStatement.tower 2 x
  let B : ℕ := AbcInequalityFields.AbcStatement.tower 2 y
  have hAB : A < B := tower_strictMono_right 2 hxy
  have hK_eq : AbcInequalityRationals.AbcStatement.tower 3 x = 2 ^ A := by
    rw [tower_eq]
    rfl
  have hK_pos : (0 : ℝ) < (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ) := by
    rw [hK_eq]
    exact Nat.cast_pos.mpr (pow_pos (by decide : 0 < 2) A)
  have hlog_lt : Real.log (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ) < (B : ℝ) := by
    rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hmul : (A : ℝ) * Real.log 2 ≤ (A : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg A)
    have hAB_real : (A : ℝ) < (B : ℝ) := Nat.cast_lt.mpr hAB
    linarith
  calc
    (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ)
        = Real.exp (Real.log (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ)) :=
      (Real.exp_log hK_pos).symm
    _ < Real.exp (B : ℝ) := Real.exp_lt_exp.mpr hlog_lt

private theorem tower3_lt_exp_two_pow_two_pow {x y : ℕ} (hxy : x < y) :
    (AbcInequalityRationals.AbcStatement.tower 3 x : ℝ) <
      Real.exp (((2 ^ 2 ^ y : ℕ) : ℝ)) :=
  tower3_lt_exp_tower2 hxy

/-- Constant-barrier certificate #1 (`AbcInequalityFields` vs `AbcInequalityRationals`):
for every `n : ℕ`, `exp (tower 2 (2^16 * (n + 2)))` strictly exceeds
`AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90)`. -/
theorem abcFields_exp_tower2_gt_abcRationals_tower3 (n : ℕ) :
    (AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) : ℝ) <
      Real.exp (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (n + 2)) : ℝ) := by
  apply tower3_lt_exp_tower2
  have h16 : (2 : ℕ) ^ 16 = 65536 := by decide
  omega

/-- Constant-barrier certificate #2 (`SharpInequalityFixedDegree` at `d = 1` vs
`AbcInequalityRationals`): for every `n : ℕ`, exponentiating the `d = 1` fixed-degree
additive constant also strictly exceeds `tower 3 (12 * n + 90)`. -/
theorem abcFields_sharpFixed_exp_gt_abcRationals_tower3 (n : ℕ) :
    (AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) : ℝ) <
      Real.exp (((2 ^ 2 ^ ((1 + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ)) := by
  apply tower3_lt_exp_two_pow_two_pow
  have hfac : 24 ≤ (1 + 3).factorial ^ 160 :=
    (by decide : 24 ≤ (1 + 3).factorial).trans
      (Nat.le_self_pow (by decide : 160 ≠ 0) ((1 + 3).factorial))
  have hsq : n + 4 ≤ (n + 2) ^ 2 := by nlinarith
  have hmul : 24 * (n + 4) ≤ (1 + 3).factorial ^ 160 * (n + 2) ^ 2 :=
    Nat.mul_le_mul hfac hsq
  have hlin : 12 * n + 90 < 24 * (n + 4) := by omega
  exact lt_of_lt_of_le hlin hmul

/-- Rational `NaturalInequalityAt` transfer from `AbcInequalityFields.Statement` at the
field-derived 3-tower constant `tower 3 (2 ^ 16 * (n + 2) + 1)`. -/
theorem abcFields_implies_abcRationals_at_fieldTower :
    AbcInequalityFields.Statement →
    ∀ n : ℕ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / (n + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℕ) := by
  intro hFields n a b c ha hb hcop habc
  have hc_pos : 0 < c := by omega
  have hcop_ca : c.Coprime a := by
    have hac : a.Coprime c := by
      rw [← habc]
      exact Nat.coprime_self_add_right.mpr hcop
    exact hac.symm
  let x : ℚ := (c : ℚ) / (a : ℚ)
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
  have hx0 : x ≠ 0 := div_ne_zero hc_ne ha_ne
  have hx1 : x ≠ 1 := by
    intro h1
    have hca_q : (c : ℚ) = (a : ℚ) := (div_eq_one_iff_eq ha_ne).mp h1
    have hca : c = a := Nat.cast_injective hca_q
    omega
  obtain ⟨hx_num, hx_den⟩ := rat_div_num_den_of_coprime hc_pos ha hcop_ca
  have hx_ht : AbcInequalityFields.AbcStatement.absoluteLogHeight x = Real.log (c : ℝ) := by
    unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
    rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
      hx_num, hx_den, Int.natAbs_natCast, max_eq_left (by omega : a ≤ c)]
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc_pos
  have habc_prod : a * b * c = x.num.natAbs * (x.num - (x.den : ℤ)).natAbs * x.den := by
    rw [hx_num, hx_den, Int.natAbs_natCast]
    have hsub : ((c : ℤ) - (a : ℤ)).natAbs = b := by omega
    rw [hsub]
    ring
  let R : ℕ := AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c)
  have hx_rad : AbcInequalityFields.AbcStatement.logarithmicRadical x = Real.log (R : ℝ) :=
    rat_logarithmicRadical_eq x habc_pos habc_prod
  have hQ := hFields.2.2 n ℚ x hx0 hx1
  have hrhs_Q :
      Real.log |(NumberField.discr ℚ : ℝ)| / Module.finrank ℚ ℚ +
        (1 + Real.log (Module.finrank ℚ ℚ)) ^ 2 ^ (2 ^ 13 * (n + 2)) = 1 := by
    rw [rat_log_discr, Module.finrank_self, Nat.cast_one, Real.log_one,
      zero_div, zero_add, add_zero, one_pow]
  rw [hx_ht, hx_rad, hrhs_Q, mul_one] at hQ
  have hR_pos_nat : 0 < R := by
    dsimp [R]
    unfold AbcInequalityRationals.AbcStatement.naturalRadical
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  let T₂ : ℕ := AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (n + 2))
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hexp := Real.exp_le_exp.mpr hQ
  rw [Real.exp_log hc_real_pos, Real.exp_add, mul_comm (1 + ε) (Real.log (R : ℝ)),
    ← Real.rpow_def_of_pos hR_pos (1 + ε), mul_comm] at hexp
  have hK_le : Real.exp (T₂ : ℝ) ≤
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℝ) :=
    exp_tower2_le_tower3_succ (2 ^ 16 * (n + 2))
  exact hexp.trans (mul_le_mul_of_nonneg_right hK_le (le_of_lt (Real.rpow_pos_of_pos hR_pos _)))

/-- Composed rational `NaturalInequalityAt` transfer from `AbcInequalityRelative.Statement`. -/
theorem abcRelative_implies_abcRationals_at_fieldTower :
    AbcInequalityRelative.Statement →
    ∀ n : ℕ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / (n + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℕ) :=
  fun hRel => abcFields_implies_abcRationals_at_fieldTower (abcRelative_implies_abcFields_full hRel)

/-- Internal collapse of `ClassGroupsAndFields`:
`CountsFiveExponentials → countsSixExponentials`. -/
theorem classGroups_fiveExponentials_implies_sixExponentials :
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials →
    ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials := by
  rintro ⟨hUnram, hDisc, hLin, hMalle, hTors⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hdg m hm
    have hc : (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) ≤
        (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) :=
      Nat.cast_le.mpr (cg_fiveExp_le_towerConst (le_succ_mul_self_of_le hdg))
    exact cg_atMost_mono (hUnram d g m hm)
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  · intro g d hdg D hD
    have hc : (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) ≤
        (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) :=
      Nat.cast_le.mpr (cg_fiveExp_le_towerConst (le_succ_mul_self_of_le hdg))
    exact cg_atMost_mono (hDisc d g D hD)
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg D) _))
  · intro g d hdg X hX
    have hc : (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) ≤
        (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) :=
      Nat.cast_le.mpr (cg_fiveExp_le_towerConst (le_succ_mul_self_of_le hdg))
    exact cg_atMost_mono (hLin d g X hX)
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_trans zero_le_one hX) _))
  · intro g d a hdg ha X hX
    have hc : (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) ≤
        (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) :=
      Nat.cast_le.mpr (cg_fiveExp_le_towerConst (le_succ_mul_self_of_le hdg))
    exact cg_atMost_mono (hMalle d a g ha X hX)
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_trans zero_le_one hX) _))
  · intro g l hl hlg K _ _ hfin
    let d : ℕ := Module.finrank ℚ K
    have hdl : (d + 1) * l ≤ (g + 1) * g :=
      Nat.mul_le_mul (Nat.add_le_add_right hfin 1) hlg
    have hc : (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ((d + 1) * l) g : ℝ) ≤
        (ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) :=
      Nat.cast_le.mpr (cg_fiveExp_le_towerConst hdl)
    exact (hTors d l g hl K rfl).trans
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (abs_nonneg _) _))

/-- Internal collapse of `SerreUniformityQuestion`:
`LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`. -/
theorem serre_largeImageAbove_implies_strongUniformity :
    SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) →
    SerreUniformityQuestion.StrongUniformity := by
  intro hLarge F _ _ W p hΔ hCM hp hp_gt
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hp_bound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p :=
    lt_of_le_of_lt (serre_threshold_le (Module.finrank ℚ F) hd) hp_gt
  obtain ⟨hSL, hFullImp⟩ := hLarge F W hCM p hp hp_bound
  by_cases hndvd : ¬ (p : ℤ) ∣ NumberField.discr F
  · obtain ⟨e, he_inj, he_surj, he_act⟩ := hFullImp hndvd
    refine ⟨e, ⟨he_inj, he_surj⟩, ?_⟩
    intro g _
    exact he_act g
  · obtain ⟨e, he_inj, he_surj, he_act⟩ := hSL
    refine ⟨e, ⟨he_inj, he_surj⟩, ?_⟩
    intro g hcond
    rcases hcond with hdet | hnd
    · exact he_act ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod p)), hdet⟩
    · exact False.elim (hndvd hnd)

/-- From `PolynomialValues.Statement` (`AnySector.DegreeTwo` at `(0, π / 2)`), any binary real
polynomial bijecting `{z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2}` onto `ℕ` has `totalDegree = 2`. -/
theorem polynomialValues_implies_firstQuadrant_degreeTwo :
    PolynomialValues.Statement →
    ∀ f : MvPolynomial (Fin 2) ℝ,
      Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
        {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2} (Set.range (Nat.cast : ℕ → ℝ)) →
      f.totalDegree = 2 := by
  intro hPV f hBij
  have hset :
      {z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈
        PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.pi / 2)} =
      {z : ℤ × ℤ | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
    ext ⟨z₁, z₂⟩
    change ((z₁ : ℝ), (z₂ : ℝ)) ∈
        PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.pi / 2) ↔
      0 ≤ z₁ ∧ 0 ≤ z₂
    rw [mem_sector_zero_pi_div_two_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  apply hPV.2.1 0 (Real.pi / 2) f (by positivity : (0 : ℝ) < Real.pi / 2)
  simpa only [hset] using hBij

/-- Symbolic threshold strict inequality between `FueterPolyaExplicit` (`T_6(421)`) and
`FueterPolyaConjecture` (`24 + 2 * termsConst`, bounded below via `T_9(4) < termsConst`). -/
theorem fueterPolyaExplicit_threshold_lt_conjecture_threshold :
    (fun x : ℕ => 2 ^ x)^[6] 421 <
    24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  rw [tower_iterate_eq 6 421]
  have h421_le_t3 : 421 ≤ AbcInequalityFields.AbcStatement.tower 3 4 := by
    have h1 : 421 ≤ 2 ^ 9 := by decide
    have h2 : 9 ≤ AbcInequalityFields.AbcStatement.tower 1 4 := by decide
    have h3 : 421 ≤ AbcInequalityFields.AbcStatement.tower 2 4 :=
      h1.trans (pow_mono_exp 2 9 _ (by decide) h2)
    exact h3.trans (tower_le_succ 2 4)
  have ht6_le_t9 : AbcInequalityFields.AbcStatement.tower 6 421 ≤
      AbcInequalityFields.AbcStatement.tower 9 4 := by
    rw [← tower_add 6 3 4]
    exact tower_mono_right 6 h421_le_t3
  have hlt := lt_of_le_of_lt ht6_le_t9 tower9_four_lt_termsConst
  have hrhs : FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst ≤
      24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_left _ 24)
  exact lt_of_lt_of_le hlt hrhs

/-- Direct `[lean-direct]` corollary transferring `FueterPolyaExplicit.Statement` to
`FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * termsConst)`. -/
theorem fueterPolyaExplicit_implies_conjecture_ratInjective :
    FueterPolyaExplicit.Statement →
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst) := by
  intro hExp n hOdd hgt
  exact hExp n hOdd
    (le_of_lt (lt_trans fueterPolyaExplicit_threshold_lt_conjecture_threshold hgt))

end
