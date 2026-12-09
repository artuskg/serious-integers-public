import FueterPolyaConjecture
import EffectiveMordell
import EffectiveMordellSharp
import AbcInequalityRationals
import AbcInequalityFields

/-!
# Wave 4L-e4 (`[lean-direct]`): `AbcRationals ⇒ AbcFields|_ℚ`, `SmoothPlane` Domination & Fueter–Pólya Tower Bounds

Direct formalization against unmodified `statements_only` modules (`Lean 4.34.1`, Mathlib `d13f23b7`)
using only standard Lean axioms, explicit `Statement` hypotheses, and zero
kernel evaluation of large closed powers (`reduce_nat`-safe symbolic power monotonicity throughout):

1. `abcRationals_implies_abcFields_at_Q`: `AbcInequalityRationals.Statement` implies
   `AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`
   specialized to `F = ℚ`.
2. `mordellSharp_smoothPlane_const_domination` & `mordellSharp_smoothPlane_implies_effectiveMordell_bound`:
   `EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane` implies the projective-ratio
   bound with the `EffectiveMordell.Arithmetic.CurveHeights.Plane` shape and constants.
3. `abcFields_fixedDegree_implies_allDegrees_at_d`: at every degree `1 ≤ d`,
   `SharpInequalityFixedDegree`'s tower-2 constant dominates `SharpInequalityAllDegrees`'s
   tower-3 constant.
4. `fueterPolya_constantZero_ge_tower6`, `fueterPolya_termsConst_gt_tower6`, and
   `fueterPolya_termsConst_gt_tower9`: explicit symbolic lower bounds on
   `FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero` and
   `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField IsDedekindDomain Module

namespace DirectArrowW4Le4

/-! ## Symbolic `reduce_nat`-Safe Power and Tower Helpers -/

private theorem self_lt_two_pow (x : ℕ) : x < 2 ^ x :=
  Nat.lt_two_pow_self

private theorem self_le_two_pow (x : ℕ) : x ≤ 2 ^ x :=
  le_of_lt (self_lt_two_pow x)

private theorem tower_eq (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      AbcInequalityFields.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 2 ^ AbcInequalityRationals.AbcStatement.tower h x =
      2 ^ AbcInequalityFields.AbcStatement.tower h x
    rw [ih]

private theorem tower_pos (h x : ℕ) (hx : 1 ≤ x) :
    1 ≤ AbcInequalityFields.AbcStatement.tower h x := by
  induction h with
  | zero => exact hx
  | succ h _ =>
    change 1 ≤ 2 ^ AbcInequalityFields.AbcStatement.tower h x
    exact Nat.one_le_pow _ 2 (by decide)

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

/-! ## Section 1 Helpers: Rational Discriminant, Coprime `abc` Triple, and `HeightOneSpectrum (𝓞 ℚ)` -/

private theorem rat_log_discr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
  have h := NumberField.rootDiscr_rat
  rw [NumberField.rootDiscr_def, Module.finrank_self] at h
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  rw [← Int.cast_abs, h, Real.log_one]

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

private theorem exists_coprime_triple_of_rat (x : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ a b c : ℕ,
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      max x.num.natAbs x.den ≤ c ∧
      a * b * c = x.num.natAbs * (x.num - x.den).natAbs * x.den := by
  let u : ℤ := x.num
  let v : ℕ := x.den
  let w : ℤ := (v : ℤ) - u
  have hv_pos : 0 < v := x.den_pos
  have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hx0
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hx1
    have huv : x.num = (x.den : ℤ) := by dsimp [u, v, w] at hw0; omega
    rw [← Rat.num_div_den x, huv, Int.cast_natCast]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv_pos))
  have hcop_uv : Nat.Coprime u.natAbs v := x.reduced
  have hw_abs : w.natAbs = (u - (v : ℤ)).natAbs := by
    have hneg : -w = u - (v : ℤ) := by dsimp [w]; ring
    rw [← hneg, Int.natAbs_neg]
  by_cases hu_pos : 0 < u
  · by_cases hw_pos : 0 < w
    · refine ⟨u.natAbs, w.natAbs, v, Int.natAbs_pos.mpr hu_ne, Int.natAbs_pos.mpr hw_ne,
        ?_, ?_, ?_, ?_⟩
      · have hab : u.natAbs + w.natAbs = v := by omega
        have hc : Nat.Coprime u.natAbs (u.natAbs + w.natAbs) := by
          simpa only [hab] using hcop_uv
        exact (Nat.coprime_self_add_right.mp hc)
      · omega
      · omega
      · rw [hw_abs]
    · have hw_lt : w < 0 := by omega
      refine ⟨v, w.natAbs, u.natAbs, hv_pos, Int.natAbs_pos.mpr hw_ne, ?_, ?_, ?_, ?_⟩
      · have hab : v + w.natAbs = u.natAbs := by omega
        have hc : Nat.Coprime v (v + w.natAbs) := by
          simpa only [hab] using hcop_uv.symm
        exact (Nat.coprime_self_add_right.mp hc)
      · omega
      · omega
      · rw [hw_abs]
        ring
  · have hu_lt : u < 0 := by omega
    have hw_pos : 0 < w := by omega
    refine ⟨u.natAbs, v, w.natAbs, Int.natAbs_pos.mpr hu_ne, hv_pos, hcop_uv, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hw_abs]
      ring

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

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem abcQ_tower_arg_le (t : ℕ) :
    12 * t + 90 ≤ 2 ^ 16 * (t + 2) := by
  have h1 : 12 * t + 90 ≤ 64 * (t + 2) := by omega
  have h2 : (64 : ℕ) = 2 ^ 6 := by decide
  have h3 : (2 : ℕ) ^ 6 ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
  exact h1.trans (h2 ▸ Nat.mul_le_mul_right (t + 2) h3)

/-! ## Section 2 Helpers: Homogeneous Support Bound & Symbolic Exponent Domination -/

private theorem discr_log_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private theorem absoluteLogHeight_nonneg
    {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ EffectiveMordellSharp.AbcStatement.absoluteLogHeight x := by
  unfold EffectiveMordellSharp.AbcStatement.absoluteLogHeight
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem homogeneous_fin3_support_card_le
    {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) :
    G.support.card ≤ (N + 1) ^ 3 := by
  have hbound : ∀ m ∈ G.support, ∀ k : Fin 3, m k < N + 1 := by
    intro m hm k
    have hw : Finsupp.weight 1 m = N := hG (MvPolynomial.mem_support_iff.mp hm)
    have hdeg : Finsupp.degree m = N := by
      rw [Finsupp.degree_eq_weight_one]
      exact hw
    exact Nat.lt_succ_of_le ((Finsupp.le_degree k m).trans (le_of_eq hdeg))
  let φ : {m // m ∈ G.support} → (Fin 3 → Fin (N + 1)) :=
    fun m k => ⟨m.1 k, hbound m.1 m.2 k⟩
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hEq
    apply Subtype.ext
    ext k
    exact congrArg Fin.val (congrFun hEq k)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard

private theorem smoothPlane_exp_dom_1 (e d : ℕ) (he : 1 ≤ e) (hd : 1 ≤ d) :
    2 * e * d + 3 ≤ 2 * (e * 10) * d := by
  nlinarith

private theorem smoothPlane_exp_dom_2 (e d : ℕ) :
    4 * e * d ≤ 4 * (e * 10) * d := by
  nlinarith

/-! ## Section 4 Helpers: Fueter–Pólya Constant Hierarchy Bounds -/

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

private theorem blockSize_pos (m : ℕ) :
    1 ≤ FueterPolyaConjecture.Arithmetic.blockSize m := by
  unfold FueterPolyaConjecture.Arithmetic.blockSize
  unfold FueterPolyaConjecture.Arithmetic.primitiveElementConstant
  have h1 : 1 ≤ 32 * (m + 1) ^ 2 := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos m) 2)
  have h2 : 1 ≤ 16 * (m + 1) ^ 3 := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos m) 3)
  have h3 : 1 ≤ FueterPolyaConjecture.Arithmetic.kappa1 m m +
      FueterPolyaConjecture.Arithmetic.normFormConstant m + 16 * (m + 1) ^ 3 := by omega
  exact Nat.mul_pos h1 h3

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
  have hb2 : 1 ≤ (0 + 1) * (2 + (2 + 1) + 1) * (1 + 1) * ((2 + 1) ^ 2 + 1) := by decide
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

end DirectArrowW4Le4

open DirectArrowW4Le4

/-! ## Locked `[lean-direct]` Theorems -/

/-- `W4-06` Partial Arrow #4: `AbcInequalityRationals.Statement` implies
`AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`
specialized to `F = ℚ`. -/
theorem abcRationals_implies_abcFields_at_Q :
    AbcInequalityRationals.Statement →
    ∀ (t : ℕ) (x : ℚ), x ≠ 0 → x ≠ 1 →
      AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤
        (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityFields.AbcStatement.logarithmicRadical x +
        (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
          (Real.log |(NumberField.discr ℚ : ℝ)| / Module.finrank ℚ ℚ +
            (1 + Real.log (Module.finrank ℚ ℚ)) ^ 2 ^ (2 ^ 13 * (t + 2))) := by
  intro hAbc t x hx0 hx1
  obtain ⟨a, b, c, ha, hb, hcop, hab, hmax_le, habc_eq⟩ :=
    exists_coprime_triple_of_rat x hx0 hx1
  have habc_pos : 0 < a * b * c :=
    Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
  let K_nat : ℕ := AbcInequalityRationals.AbcStatement.tower 3 (12 * t + 90)
  let R_nat : ℕ := AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c)
  have hrad_eq : AbcInequalityFields.AbcStatement.logarithmicRadical x =
      Real.log (R_nat : ℝ) :=
    rat_logarithmicRadical_eq x habc_pos habc_eq
  have hht_eq : AbcInequalityFields.AbcStatement.absoluteLogHeight x =
      Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
    unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
    rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  have hnat : (c : ℝ) ≤ (K_nat : ℝ) * (R_nat : ℝ) ^ (1 + 1 / ((t : ℝ) + 1)) :=
    hAbc t a b c ha hb hcop hab
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by
    have hk1 : 1 ≤ K_nat := by
      dsimp [K_nat]
      rw [tower_eq]
      exact tower_succ_pos 2 (12 * t + 90)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hR_pos_nat : 0 < R_nat := by
    dsimp [R_nat]
    unfold AbcInequalityRationals.AbcStatement.naturalRadical
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hR_pos : (0 : ℝ) < (R_nat : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  have hmax_pos : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le x.den_pos (le_max_right _ _))
  have hmax_le_rhs : ((max x.num.natAbs x.den : ℕ) : ℝ) ≤
      (K_nat : ℝ) * (R_nat : ℝ) ^ (1 + 1 / ((t : ℝ) + 1)) :=
    (Nat.cast_le.mpr hmax_le).trans hnat
  have hlog_ineq : Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) ≤
      Real.log (K_nat : ℝ) + (1 + 1 / ((t : ℝ) + 1)) * Real.log (R_nat : ℝ) := by
    have hrpow_pos : (0 : ℝ) < (R_nat : ℝ) ^ (1 + 1 / ((t : ℝ) + 1)) :=
      Real.rpow_pos_of_pos hR_pos _
    calc
      Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)
          ≤ Real.log ((K_nat : ℝ) * (R_nat : ℝ) ^ (1 + 1 / ((t : ℝ) + 1))) :=
        Real.log_le_log hmax_pos hmax_le_rhs
      _ = Real.log (K_nat : ℝ) + Real.log ((R_nat : ℝ) ^ (1 + 1 / ((t : ℝ) + 1))) :=
        Real.log_mul (ne_of_gt hK_pos) (ne_of_gt hrpow_pos)
      _ = Real.log (K_nat : ℝ) + (1 + 1 / ((t : ℝ) + 1)) * Real.log (R_nat : ℝ) := by
        rw [Real.log_rpow hR_pos]
  have hlogK_le : Real.log (K_nat : ℝ) ≤
      (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) := by
    have hK_eq : K_nat = 2 ^ AbcInequalityFields.AbcStatement.tower 2 (12 * t + 90) := by
      dsimp [K_nat]
      rw [tower_eq]
      rfl
    have hlogK_eq : Real.log (K_nat : ℝ) =
        (AbcInequalityFields.AbcStatement.tower 2 (12 * t + 90) : ℝ) * Real.log 2 := by
      rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlogK_eq]
    have hmul_le : (AbcInequalityFields.AbcStatement.tower 2 (12 * t + 90) : ℝ) * Real.log 2 ≤
        (AbcInequalityFields.AbcStatement.tower 2 (12 * t + 90) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)
    have htow_le : ((AbcInequalityFields.AbcStatement.tower 2 (12 * t + 90) : ℕ) : ℝ) ≤
        ((AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (tower_mono_right 2 (abcQ_tower_arg_le t))
    linarith
  have hrhs_field :
      Real.log |(NumberField.discr ℚ : ℝ)| / Module.finrank ℚ ℚ +
        (1 + Real.log (Module.finrank ℚ ℚ)) ^ 2 ^ (2 ^ 13 * (t + 2)) = 1 := by
    rw [rat_log_discr, Module.finrank_self, Nat.cast_one, Real.log_one,
      zero_div, zero_add, add_zero, one_pow]
  rw [hht_eq, hrad_eq, hrhs_field, mul_one]
  rw [add_comm] at hlog_ineq
  exact hlog_ineq.trans (add_le_add (le_refl _) hlogK_le)

/-- Symbolic constant domination from `EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane`'s
RHS to `EffectiveMordell.Arithmetic.CurveHeights.Plane`'s RHS on homogeneous degree-`N`
polynomials in `Fin 3` (`4 ≤ N`, `1 ≤ d`). -/
theorem mordellSharp_smoothPlane_const_domination
    (N d : ℕ) (hN : 4 ≤ N) (hd : 1 ≤ d)
    (F : Type) [Field F] [NumberField F]
    (G : MvPolynomial (Fin 3) F) (hG : G.IsHomogeneous N)
    (H : ℝ) (hH : ∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) :
    (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) *
        (1 + EffectiveMordellSharp.Arithmetic.D.hP G + Real.log |(NumberField.discr F : ℝ)|) +
      (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d) ≤
    (15 * N * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(NumberField.discr F : ℝ)|) +
      (15 * N * d : ℝ) ^ (4 * 10 ^ 16 * d) := by
  let B : ℝ := (15 * N * d : ℝ)
  let L : ℝ := Real.log |(NumberField.discr F : ℝ)|
  have hH_nonneg : 0 ≤ H := (absoluteLogHeight_nonneg (G.coeff 0)).trans (hH 0)
  have hL_nonneg : 0 ≤ L := discr_log_nonneg F
  have hB_ge1 : 1 ≤ B := by
    have hnat : 1 ≤ 15 * N * d := by nlinarith
    have hcast : (1 : ℝ) ≤ ((15 * N * d : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [B, Nat.cast_mul] using hcast
  have hB_nonneg : 0 ≤ B := le_trans zero_le_one hB_ge1
  have hN1_le_B : (N + 1 : ℝ) ≤ B := by
    have hnat : N + 1 ≤ 15 * N * d := by nlinarith
    have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((15 * N * d : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [B, Nat.cast_add, Nat.cast_mul] using hcast
  have hcard_le : (G.support.card : ℝ) ≤ B ^ 3 := by
    have hc1 : (G.support.card : ℝ) ≤ ((N + 1 : ℝ) ^ 3) := by
      exact_mod_cast homogeneous_fin3_support_card_le hG
    have hc2 : (N + 1 : ℝ) ^ 3 ≤ B ^ 3 :=
      pow_le_pow_left₀ (by positivity) hN1_le_B 3
    exact hc1.trans hc2
  have hhP_le : EffectiveMordellSharp.Arithmetic.D.hP G ≤ B ^ 3 * H := by
    unfold EffectiveMordellSharp.Arithmetic.D.hP
    have hsum : ∑ m ∈ G.support, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤
        (G.support.card : ℝ) * H := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul G.support
          (fun m => EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m)) H
          (fun m _ => hH m))
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard_le hH_nonneg)
  have hB3_ge1 : 1 ≤ B ^ 3 := one_le_pow₀ hB_ge1
  have hbracket : 1 + EffectiveMordellSharp.Arithmetic.D.hP G + L ≤ B ^ 3 * (1 + H + L) := by
    have hL_mul : L ≤ B ^ 3 * L := le_mul_of_one_le_left hL_nonneg hB3_ge1
    linarith
  have hexp1 : 2 * 10 ^ 8 * d + 3 ≤ 2 * 10 ^ 9 * d := by
    have h9 : (10 : ℕ) ^ 9 = 10 ^ 8 * 10 := pow_succ 10 8
    rw [h9]
    exact smoothPlane_exp_dom_1 (10 ^ 8) d (Nat.one_le_pow 8 10 (by decide)) hd
  have hexp2 : 4 * 10 ^ 15 * d ≤ 4 * 10 ^ 16 * d := by
    have h16 : (10 : ℕ) ^ 16 = 10 ^ 15 * 10 := pow_succ 10 15
    rw [h16]
    exact smoothPlane_exp_dom_2 (10 ^ 15) d
  have hterm1 : B ^ (2 * 10 ^ 8 * d) * (1 + EffectiveMordellSharp.Arithmetic.D.hP G + L) ≤
      B ^ (2 * 10 ^ 9 * d) * (1 + H + L) := by
    calc
      B ^ (2 * 10 ^ 8 * d) * (1 + EffectiveMordellSharp.Arithmetic.D.hP G + L)
          ≤ B ^ (2 * 10 ^ 8 * d) * (B ^ 3 * (1 + H + L)) :=
        mul_le_mul_of_nonneg_left hbracket (pow_nonneg hB_nonneg _)
      _ = B ^ (2 * 10 ^ 8 * d + 3) * (1 + H + L) := by
        rw [← mul_assoc, ← pow_add]
      _ ≤ B ^ (2 * 10 ^ 9 * d) * (1 + H + L) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB_ge1 hexp1) (by linarith)
  have hterm2 : B ^ (4 * 10 ^ 15 * d) ≤ B ^ (4 * 10 ^ 16 * d) :=
    pow_le_pow_right₀ hB_ge1 hexp2
  exact add_le_add hterm1 hterm2

/-- `W4-06` Partial Arrow #2: `EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane`
implies the projective-coordinate ratio height bound with `EffectiveMordell`'s polynomial
coefficient bound `H` and `(15 * N * d) ^ (2 * 10 ^ 9 * d)` / `(15 * N * d) ^ (4 * 10 ^ 16 * d)`
constants for every smooth plane curve of degree `4 ≤ N`. -/
theorem mordellSharp_smoothPlane_implies_effectiveMordell_bound :
    EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane →
    ∀ (N d : ℕ), 4 ≤ N → 1 ≤ d →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : MvPolynomial (Fin 3) F), EffectiveMordellSharp.Arithmetic.D.Smooth N G →
    ∀ (H : ℝ), (∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ (P : Fin 3 → F), MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      EffectiveMordell.AbcStatement.absoluteLogHeight (P j / P i) ≤
        (15 * N * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(NumberField.discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 16 * d) := by
  intro hSP N d hN hd F _ _ hfin G hSmooth H hH P heval i j hPi
  have h1 := hSP N d hN F hfin G hSmooth P heval i j hPi
  have h2 := mordellSharp_smoothPlane_const_domination N d hN hd F G hSmooth.1 H hH
  change EffectiveMordellSharp.AbcStatement.absoluteLogHeight (P j / P i) ≤ _
  exact h1.trans h2

/-- Exact constant domination between `SharpInequalityFixedDegree` (tower height 2) and
`SharpInequalityAllDegrees` (tower height 3) at every degree `1 ≤ d`. -/
theorem abcFields_fixedDegree_implies_allDegrees_at_d
    (d n : ℕ) (hd : 1 ≤ d) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d (1 / (n + 1))
      (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) →
    AbcInequalityFields.AbcStatement.SharpInequalityAt d (1 / (n + 1))
      (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) := by
  intro hFixed F _ _ hfin x hx0 hx1
  have h1 := hFixed F hfin x hx0 hx1
  have hconst_nat :
      2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) ≤
        2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    refine le_trans ?_ (self_le_two_pow _)
    have hexp_fac : 160 ≤ 80 * (d + 1) := by omega
    have hexp_n : 2 ≤ d + 1 := by omega
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.factorial_pos (d + 3)) hexp_fac)
      (Nat.pow_le_pow_right (by omega : 0 < n + 2) hexp_n)
  have hconst_real :
      ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hconst_nat
  linarith

/-- `B66`: Explicit symbolic lower bound `tower 6 (1000 * k^8 + 4) < constantZero k`
for every `1 ≤ k`, proved purely via symbolic `Nat.pow` monotonicity (`zero` `reduce_nat`). -/
theorem fueterPolya_constantZero_ge_tower6 (k : ℕ) (hk : 1 ≤ k) :
    AbcInequalityFields.AbcStatement.tower 6 (1000 * k ^ 8 + 4) <
      FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero k := by
  open FueterPolyaConjecture.Arithmetic in
  open FueterPolyaConjecture.Arithmetic.ConstantTuple in
  open FueterPolyaConjecture.Arithmetic.BoundConstants in
  open FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily in
  let m : ℕ := 1000 * k ^ 8
  let s : ℕ := constantSizeC m
  have hs_eq : s = AbcInequalityFields.AbcStatement.tower 3 (m + 4) := rfl
  have hs_pos : 1 ≤ s := by
    rw [hs_eq]
    exact tower_succ_pos 2 (m + 4)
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

/-- Corollary on `FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst`:
`tower 6 1004 < termsConst`. -/
theorem fueterPolya_termsConst_gt_tower6 :
    AbcInequalityFields.AbcStatement.tower 6 1004 <
      FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  obtain ⟨K, hK_t3, hK_lt⟩ := constantZero_lt_termsConst
  have hK_ge1 : 1 ≤ K := le_trans (tower_succ_pos 2 4) hK_t3
  have harg : 1004 ≤ 1000 * K ^ 8 + 4 := by
    have hk8 : 1 ≤ K ^ 8 := one_le_pow₀ hK_ge1
    omega
  exact lt_of_le_of_lt (tower_mono_right 6 harg)
    (lt_trans (fueterPolya_constantZero_ge_tower6 K hK_ge1) hK_lt)

/-- Strengthened 9-tower lower bound (`B66`) directly on `FueterPolyaConjecture`'s
top-level constant `termsConst`: `tower 9 4 < termsConst`. -/
theorem fueterPolya_termsConst_gt_tower9 :
    AbcInequalityFields.AbcStatement.tower 9 4 <
      FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  obtain ⟨K, hK_t3, hK_lt⟩ := constantZero_lt_termsConst
  have hK_ge1 : 1 ≤ K := le_trans (tower_succ_pos 2 4) hK_t3
  have hK_le_arg : K ≤ 1000 * K ^ 8 + 4 := by
    have hk8 : K ≤ K ^ 8 := Nat.le_self_pow (by decide : 8 ≠ 0) K
    omega
  have ht9 : AbcInequalityFields.AbcStatement.tower 9 4 ≤
      AbcInequalityFields.AbcStatement.tower 6 (1000 * K ^ 8 + 4) := by
    have hadd : AbcInequalityFields.AbcStatement.tower 9 4 =
        AbcInequalityFields.AbcStatement.tower 6
          (AbcInequalityFields.AbcStatement.tower 3 4) :=
      (tower_add 6 3 4).symm
    rw [hadd]
    exact tower_mono_right 6 (hK_t3.trans hK_le_arg)
  exact lt_of_le_of_lt ht9 (lt_trans (fueterPolya_constantZero_ge_tower6 K hK_ge1) hK_lt)

end

#print axioms abcRationals_implies_abcFields_at_Q
#print axioms mordellSharp_smoothPlane_const_domination
#print axioms mordellSharp_smoothPlane_implies_effectiveMordell_bound
#print axioms abcFields_fixedDegree_implies_allDegrees_at_d
#print axioms fueterPolya_constantZero_ge_tower6
#print axioms fueterPolya_termsConst_gt_tower6
#print axioms fueterPolya_termsConst_gt_tower9
