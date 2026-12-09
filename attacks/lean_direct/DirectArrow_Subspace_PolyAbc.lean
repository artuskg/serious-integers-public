import EffectiveSubspace

/-! Direct specialization of the archived EffectiveSubspace.Statement to ℚ.
    The only conjectural input is the argument of the final theorem. -/

open NumberField Matrix
open EffectiveSubspace.Arithmetic.Roth.Subspace
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section

namespace DirectSubspacePolyAbc

/-! Rational places. -/

private theorem rat_mk_maximal (v : FinitePlace ℚ) :
    FinitePlace.mk v.maximalIdeal = v := by
  first
  | rfl
  | exact (FinitePlace.equivHeightOneSpectrum (K := ℚ)).symm_apply_apply v
  | exact?

private theorem rat_finite_eval (v : FinitePlace ℚ) (q : ℚ) :
    v q = ‖FinitePlace.embedding v.maximalIdeal q‖ := by
  calc
    v q = (FinitePlace.mk v.maximalIdeal) q := by rw [rat_mk_maximal]
    _ = _ := FinitePlace.mk_apply v.maximalIdeal q

private theorem rat_finite_mul (v : FinitePlace ℚ) (q s : ℚ) :
    v (q * s) = v q * v s := by
  first
  | exact map_mul v q s
  | exact v.map_mul q s
  | simp only [rat_finite_eval, map_mul, norm_mul]

private theorem rat_finite_neg (v : FinitePlace ℚ) (q : ℚ) :
    v (-q) = v q := by
  simp only [rat_finite_eval, map_neg, norm_neg]

private theorem rat_finite_nonneg (v : FinitePlace ℚ) (q : ℚ) :
    0 ≤ v q := by
  rw [rat_finite_eval]
  exact norm_nonneg _

private theorem rat_finite_one (v : FinitePlace ℚ) : v 1 = 1 := by
  simp only [rat_finite_eval, map_one, norm_one]

private theorem rat_finite_zero (v : FinitePlace ℚ) : v 0 = 0 := by
  simp only [rat_finite_eval, map_zero, norm_zero]

private theorem rat_integral_cast (z : ℤ) :
    (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv.symm z) = (z : ℚ) := by
  rw [← Rat.ringOfIntegersEquiv_apply_coe, RingEquiv.apply_symm_apply]

private theorem rat_finite_int_le_one (v : FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) ≤ 1 := by
  have H := FinitePlace.norm_le_one ℚ v.maximalIdeal (Rat.ringOfIntegersEquiv.symm z)
  rw [← rat_finite_eval, rat_integral_cast] at H
  exact H

private theorem rat_finite_nat_le_one (v : FinitePlace ℚ) (m : ℕ) :
    v (m : ℚ) ≤ 1 := by
  simpa only [Int.cast_natCast] using rat_finite_int_le_one v (m : ℤ)

private theorem rat_finite_lt_int (v : FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) < 1 ↔ Rat.ringOfIntegersEquiv.symm z ∈ v.maximalIdeal.asIdeal := by
  have H := FinitePlace.norm_lt_one_iff_mem ℚ v.maximalIdeal (Rat.ringOfIntegersEquiv.symm z)
  rw [← rat_finite_eval, rat_integral_cast] at H
  exact H

private theorem rat_inf_abs (w : InfinitePlace ℚ) (q : ℚ) :
    w q = |(q : ℝ)| := by
  first
  | simpa only [Rat.cast_abs] using Rat.infinitePlace_apply w q
  | rw [Rat.infinitePlace_apply]; norm_cast

private theorem rat_inf_nat (w : InfinitePlace ℚ) (m : ℕ) :
    w (m : ℚ) = (m : ℝ) := by
  rw [rat_inf_abs]
  simp

private theorem rat_inf_mul (w : InfinitePlace ℚ) (q s : ℚ) :
    w (q * s) = w q * w s := by
  simp only [rat_inf_abs, Rat.cast_mul, abs_mul]

private theorem rat_inf_neg (w : InfinitePlace ℚ) (q : ℚ) :
    w (-q) = w q := by
  simp only [rat_inf_abs, Rat.cast_neg, abs_neg]

private theorem rat_inf_mult (w : InfinitePlace ℚ) : w.mult = 1 := by
  rw [Subsingleton.elim w Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

private theorem rat_infinite_prod (f : InfinitePlace ℚ → ℝ) :
    (∏ w : InfinitePlace ℚ, f w) = f Rat.infinitePlace := by
  classical
  have he : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim w Rat.infinitePlace
  rw [he, Finset.prod_singleton]

private theorem rat_log_discr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
  have H := NumberField.rootDiscr_rat
  rw [NumberField.rootDiscr_def, Module.finrank_self] at H
  have H' : |(NumberField.discr ℚ : ℝ)| = 1 := by
    first
    | simpa only [Nat.cast_one, inv_one, Real.rpow_one, Int.cast_abs] using H
    | simpa using H
  rw [H', Real.log_one]

/-! Absolute ideal norms identify rational finite places with distinct primes.
    Only injectivity, not surjectivity, is needed for the radical bound. -/

private def placePrime (v : FinitePlace ℚ) : ℕ :=
  Ideal.absNorm v.maximalIdeal.asIdeal

private theorem rat_integer_finrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
  first
  | simpa only [Module.finrank_self] using (NumberField.RingOfIntegers.finrank ℚ)
  | simpa only [Module.finrank_self] using (NumberField.RingOfIntegers.finrank_eq ℚ)
  | let e : (𝓞 ℚ) ≃ₗ[ℤ] ℤ :=
      { Rat.ringOfIntegersEquiv.toAddEquiv with
        map_smul' := by
          intro r x
          change Rat.ringOfIntegersEquiv (r • x) = r • Rat.ringOfIntegersEquiv x
          exact map_zsmul Rat.ringOfIntegersEquiv r x }
    calc
      Module.finrank ℤ (𝓞 ℚ) = Module.finrank ℤ ℤ := e.finrank_eq
      _ = 1 := Module.finrank_self ℤ

private theorem rat_absNorm_span_nat (p : ℕ) :
    Ideal.absNorm (Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))) = p := by
  have hn : Algebra.norm ℤ (p : 𝓞 ℚ) = (p : ℤ) := by
    have hc : algebraMap ℤ (𝓞 ℚ) (p : ℤ) = (p : 𝓞 ℚ) := by simp
    rw [← hc, Algebra.norm_algebraMap, rat_integer_finrank, pow_one]
  have H : Ideal.absNorm (Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))) =
      (Algebra.norm ℤ (p : 𝓞 ℚ)).natAbs := by
    first
    | exact Ideal.absNorm_span_singleton (p : 𝓞 ℚ)
    | exact Ideal.absNorm_span_singleton
    | exact?
  rw [H, hn] <;> simp

private theorem place_data (v : FinitePlace ℚ) :
    (placePrime v).Prime ∧
    (∀ m : ℕ, v (m : ℚ) < 1 ↔ placePrime v ∣ m) ∧
    v.maximalIdeal.asIdeal = Ideal.span ({(placePrime v : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
  classical
  let e : (𝓞 ℚ) ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal (𝓞 ℚ) := v.maximalIdeal.asIdeal
  let J : Ideal ℤ := Ideal.comap e.symm.toRingHom I
  have hIprime : I.IsPrime := v.maximalIdeal.isPrime
  letI : I.IsPrime := hIprime
  have hJprime : J.IsPrime := by
    change (Ideal.comap e.symm.toRingHom I).IsPrime
    first
    | infer_instance
    | exact Ideal.comap_isPrime _ _
    | exact?
  have hIne : I ≠ ⊥ := v.maximalIdeal.ne_bot
  have hJne : J ≠ ⊥ := by
    intro hJ
    apply hIne
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxJ : e x ∈ J := by
      change e.symm (e x) ∈ I
      simpa only [RingEquiv.symm_apply_apply] using hx
    rw [hJ] at hxJ
    have hx0 : e x = 0 := by simpa using hxJ
    have hxzero : x = 0 := e.injective (by simpa only [map_zero] using hx0)
    simp [hxzero]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, J = Ideal.span ({z} : Set ℤ) := by
    first
    | exact (inferInstance : Submodule.IsPrincipal J).principal
    | exact IsPrincipalIdealRing.principal J
    | exact?
  have hz0 : z ≠ 0 := by
    intro H
    apply hJne
    rw [hz, H]
    simp
  have hzPrime : Prime z := by
    have H : (Ideal.span ({z} : Set ℤ)).IsPrime := hz ▸ hJprime
    first
    | exact (Ideal.span_singleton_prime hz0).mp H
    | exact (Ideal.span_singleton_prime).mp H
    | refine ⟨hz0, ?_, ?_⟩
      · intro hu
        apply hJprime.ne_top
        rw [hz]
        exact Ideal.span_singleton_eq_top.mpr hu
      · intro u w huw
        have hmem : u * w ∈ J := by
          rw [hz, Ideal.mem_span_singleton]
          exact huw
        rcases hJprime.mem_or_mem hmem with h | h
        · left
          simpa only [hz, Ideal.mem_span_singleton] using h
        · right
          simpa only [hz, Ideal.mem_span_singleton] using h
  let p : ℕ := z.natAbs
  have hp : p.Prime := by
    change z.natAbs.Prime
    first
    | exact Int.prime_iff_natAbs_prime.mp hzPrime
    | exact Int.prime_iff_natAbs_prime.mpr hzPrime
    | exact?
  have hpz : (p : ℤ) = z ∨ (p : ℤ) = -z := by
    dsimp [p]
    cases z with
    | ofNat n => exact Or.inl rfl
    | negSucc n => exact Or.inr rfl
  have hJp : J = Ideal.span ({(p : ℤ)} : Set ℤ) := by
    rw [hz]
    rcases hpz with H | H
    · rw [H]
    · rw [H]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        intro x hx
        have hx' : x = z := Set.mem_singleton_iff.mp hx
        subst x
        change _ ∈ Ideal.span _
        rw [Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
      · apply Ideal.span_le.mpr
        intro x hx
        have hx' : x = -z := Set.mem_singleton_iff.mp hx
        subst x
        change _ ∈ Ideal.span _
        rw [Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
  have hmemI (x : 𝓞 ℚ) : x ∈ I ↔ (p : ℤ) ∣ e x := by
    have H : e x ∈ J ↔ x ∈ I := by
      change e.symm (e x) ∈ I ↔ x ∈ I
      rw [RingEquiv.symm_apply_apply]
    rw [← H, hJp, Ideal.mem_span_singleton]
  have hIspan : I = Ideal.span ({e.symm (p : ℤ)} : Set (𝓞 ℚ)) := by
    ext x
    rw [hmemI, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm k, e.injective ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using hk
    · rintro ⟨k, hk⟩
      refine ⟨e k, ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hk
  have hcast : e.symm (p : ℤ) = (p : 𝓞 ℚ) := by simp
  have hIspan' : I = Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
    rw [hIspan, hcast]
  have hpnorm : placePrime v = p := by
    change Ideal.absNorm I = p
    rw [hIspan', rat_absNorm_span_nat]
  have hdvd (m : ℕ) : v (m : ℚ) < 1 ↔ p ∣ m := by
    calc
      v (m : ℚ) < 1 ↔ e.symm (m : ℤ) ∈ I := by
        simpa only [Int.cast_natCast] using rat_finite_lt_int v (m : ℤ)
      _ ↔ (p : ℤ) ∣ (m : ℤ) := by rw [hmemI, RingEquiv.apply_symm_apply]
      _ ↔ p ∣ m := by
        first
        | exact Int.natCast_dvd_natCast
        | norm_cast
  rw [hpnorm]
  exact ⟨hp, hdvd, hIspan'⟩

private theorem spectrum_ext
    {P Q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (h : P.asIdeal = Q.asIdeal) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem placePrime_injective : Function.Injective placePrime := by
  intro v w h
  have hI : v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal := by
    rw [(place_data v).2.2, (place_data w).2.2, h]
  have hs := spectrum_ext hI
  calc
    v = FinitePlace.mk v.maximalIdeal := (rat_mk_maximal v).symm
    _ = FinitePlace.mk w.maximalIdeal := congrArg (fun P => FinitePlace.mk P) hs
    _ = w := rat_mk_maximal w

private def placeSubFintype (S : Finset ℕ) : Fintype {v : FinitePlace ℚ // placePrime v ∈ S} := by
  classical
  let f : {v : FinitePlace ℚ // placePrime v ∈ S} → {p : ℕ // p ∈ S} :=
    fun v => ⟨placePrime v.val, v.property⟩
  have hf : Function.Injective f := by
    intro v w H
    apply Subtype.ext
    apply placePrime_injective
    exact congrArg Subtype.val H
  exact Fintype.ofInjective f hf

private def placeSet (S : Finset ℕ) : Finset (FinitePlace ℚ) := by
  classical
  letI := placeSubFintype S
  exact (@Finset.univ {v : FinitePlace ℚ // placePrime v ∈ S} _).image Subtype.val

private theorem mem_placeSet (S : Finset ℕ) (v : FinitePlace ℚ) :
    v ∈ placeSet S ↔ placePrime v ∈ S := by
  classical
  letI := placeSubFintype S
  change v ∈ (@Finset.univ {v : FinitePlace ℚ // placePrime v ∈ S} _).image Subtype.val ↔ placePrime v ∈ S
  constructor
  · intro H
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp H
    rw [← hu]
    exact u.property
  · intro H
    exact Finset.mem_image.mpr ⟨⟨v, H⟩, Finset.mem_univ _, rfl⟩

private theorem mem_support (m : ℕ) (hm : m ≠ 0) (v : FinitePlace ℚ) :
    v ∈ placeSet m.primeFactors ↔ v (m : ℚ) < 1 := by
  rw [mem_placeSet, (place_data v).2.1]
  simp [Nat.mem_primeFactors, (place_data v).1, hm]

private theorem support_log_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ v ∈ placeSet S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤
      Real.log (∏ p ∈ S, (p : ℝ)) := by
  classical
  let T := placeSet S
  have hsub : T.image placePrime ⊆ S := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_placeSet S v).mp hv
  have hsum : (∑ p ∈ T.image placePrime, Real.log (p : ℝ)) =
      ∑ v ∈ T, Real.log (placePrime v : ℝ) := by
    apply Finset.sum_image
    intro v _ w _ H
    exact placePrime_injective H
  have hle : (∑ p ∈ T.image placePrime, Real.log (p : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    apply Real.log_nonneg
    exact_mod_cast (hS p hp).one_le
  have hlog : Real.log (∏ p ∈ S, (p : ℝ)) = ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Real.log_prod
    intro p hp
    exact_mod_cast (hS p hp).ne_zero
  change (∑ v ∈ T, Real.log (placePrime v : ℝ)) ≤ _
  rw [← hsum, hlog]
  exact hle

private theorem finite_product_support (m : ℕ) (hm : m ≠ 0) :
    (∏ v ∈ placeSet m.primeFactors, v (m : ℚ)) = (m : ℝ)⁻¹ := by
  classical
  let T := placeSet m.primeFactors
  let f : FinitePlace ℚ → ℝ := fun v => v (m : ℚ)
  have hsub : Function.mulSupport f ⊆ (↑T : Set (FinitePlace ℚ)) := by
    intro v hv
    change f v ≠ 1 at hv
    change v ∈ T
    apply (mem_support m hm v).mpr
    exact lt_of_le_of_ne (rat_finite_nat_le_one v m) hv
  have hfin : (∏ᶠ v, f v) = ∏ v ∈ T, f v := by
    first
    | exact finprod_eq_prod_of_mulSupport_subset T hsub
    | exact finprod_eq_prod_of_mulSupport_subset f T hsub
    | exact finprod_eq_prod_of_mulSupport_subset hsub
    | exact?
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) hmQ
  simp only [rat_infinite_prod, rat_inf_mult, pow_one, rat_inf_nat] at hpf
  change (m : ℝ) * (∏ᶠ v, f v) = 1 at hpf
  have H : (∏ᶠ v, f v) = (m : ℝ)⁻¹ := by
    calc
      (∏ᶠ v, f v) = (m : ℝ)⁻¹ * ((m : ℝ) * (∏ᶠ v, f v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hmR, one_mul]
      _ = _ := by rw [hpf, mul_one]
  exact hfin.symm.trans H

/-! Primitive vectors and their heights. -/

private theorem no_common_prime {p a b : ℕ} (hp : p.Prime)
    (hab : Nat.Coprime a b) (hpa : p ∣ a) (hpb : p ∣ b) : False := by
  have H : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have H' : p ∣ 1 := by simpa only [hab.gcd_eq_one] using H
  exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) H')

private theorem finite_max_coprime (v : FinitePlace ℚ) (a b : ℕ)
    (hcop : Nat.Coprime a b) : max (v (a : ℚ)) (v (b : ℚ)) = 1 := by
  have ha := rat_finite_nat_le_one v a
  have hb := rat_finite_nat_le_one v b
  by_cases H : v (a : ℚ) = 1
  · rw [H, max_eq_left hb]
  · have hlt := lt_of_le_of_ne ha H
    have hb1 : v (b : ℚ) = 1 := by
      apply le_antisymm hb
      by_contra! hblt
      exact no_common_prime (place_data v).1 hcop
        (((place_data v).2.1 a).mp hlt) (((place_data v).2.1 b).mp hblt)
    rw [hb1, max_eq_right ha]

private theorem finite_b_eq_one_of_c (v : FinitePlace ℚ) (a b c : ℕ)
    (hcop : Nat.Coprime a b) (heq : a + b = c) (hc : v (c : ℚ) < 1) :
    v (b : ℚ) = 1 := by
  apply le_antisymm (rat_finite_nat_le_one v b)
  by_contra! hb
  have hpb := ((place_data v).2.1 b).mp hb
  have hpc := ((place_data v).2.1 c).mp hc
  have hsub : c - b = a := by omega
  have hpa : placePrime v ∣ a := by
    simpa only [hsub] using Nat.dvd_sub hpc hpb
  exact no_common_prime (place_data v).1 hcop hpa hpb

private theorem fin_iSup_eq_of_attain {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (h : ∀ i, f i ≤ M) (i : Fin n) (hi : f i = M) :
    (⨆ i, f i) = M := by
  letI : Nonempty (Fin n) := ⟨i⟩
  apply le_antisymm
  · exact ciSup_le h
  · rw [← hi]
    exact le_ciSup (Set.finite_range f).bddAbove i

private theorem fin2_iSup (f : Fin 2 → ℝ) :
    (⨆ i, f i) = max (f 0) (f 1) := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_ciSup (Set.finite_range f).bddAbove 0)
      (le_ciSup (Set.finite_range f).bddAbove 1)

private theorem max_mul_nonneg_left (t u v : ℝ) (ht : 0 ≤ t) :
    max (t * u) (t * v) = t * max u v := by
  rcases le_total u v with H | H
  · rw [max_eq_right H, max_eq_right (mul_le_mul_of_nonneg_left H ht)]
  · rw [max_eq_left H, max_eq_left (mul_le_mul_of_nonneg_left H ht)]

private def abcX (a b : ℕ) : Fin 2 → ℚ := ![(a : ℚ), (b : ℚ)]
private def abcU (a b : ℕ) : Fin 2 → ℚ := ![-(b : ℚ), (a : ℚ)]
private def abcL : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![1, 1]]

private theorem finiteNorm_x (v : FinitePlace ℚ) (a b : ℕ)
    (hcop : Nat.Coprime a b) : finiteNorm v (abcX a b) = 1 := by
  unfold finiteNorm
  rw [fin2_iSup]
  change max (v (a : ℚ)) (v (b : ℚ)) = 1
  exact finite_max_coprime v a b hcop

private theorem finiteNorm_u (v : FinitePlace ℚ) (a b : ℕ)
    (hcop : Nat.Coprime a b) : finiteNorm v (abcU a b) = 1 := by
  unfold finiteNorm
  rw [fin2_iSup]
  change max (v (-(b : ℚ))) (v (a : ℚ)) = 1
  rw [rat_finite_neg, max_comm]
  exact finite_max_coprime v a b hcop

private theorem infiniteNorm_x (w : InfinitePlace ℚ) (a b : ℕ)
    (hab : a ≤ b) : infiniteNorm w (abcX a b) = (b : ℝ) := by
  unfold infiniteNorm
  rw [fin2_iSup]
  change max (w (a : ℚ)) (w (b : ℚ)) = (b : ℝ)
  simp only [rat_inf_nat]
  exact max_eq_right (by exact_mod_cast hab)

private theorem infiniteNorm_u (w : InfinitePlace ℚ) (a b : ℕ)
    (hab : a ≤ b) : infiniteNorm w (abcU a b) = (b : ℝ) := by
  unfold infiniteNorm
  rw [fin2_iSup]
  change max (w (-(b : ℚ))) (w (a : ℚ)) = (b : ℝ)
  simp only [rat_inf_neg, rat_inf_nat]
  exact max_eq_left (by exact_mod_cast hab)

private theorem finiteNorm_smul (v : FinitePlace ℚ) (t : ℚ) (u : Fin 2 → ℚ) :
    finiteNorm v (t • u) = v t * finiteNorm v u := by
  unfold finiteNorm
  simp only [fin2_iSup]
  change max (v (t * u 0)) (v (t * u 1)) = v t * max (v (u 0)) (v (u 1))
  simp only [rat_finite_mul]
  exact max_mul_nonneg_left _ _ _ (rat_finite_nonneg v t)

private theorem infiniteNorm_smul (w : InfinitePlace ℚ) (t : ℚ) (u : Fin 2 → ℚ) :
    infiniteNorm w (t • u) = w t * infiniteNorm w u := by
  unfold infiniteNorm
  simp only [fin2_iSup]
  change max (w (t * u 0)) (w (t * u 1)) = w t * max (w (u 0)) (w (u 1))
  simp only [rat_inf_mul]
  apply max_mul_nonneg_left
  rw [rat_inf_abs]
  exact abs_nonneg _

private theorem height_x (a b : ℕ) (hab : a ≤ b) (hcop : Nat.Coprime a b) :
    affineHeight (abcX a b) = Real.log (b : ℝ) := by
  unfold affineHeight relativeLogHeight
  simp only [rat_infinite_prod, rat_inf_mult, pow_one, infiniteNorm_x _ a b hab,
    finiteNorm_x _ a b hcop, finprod_one, mul_one, Module.finrank_self, Nat.cast_one, div_one]

private theorem height_smul_u (a b : ℕ) (hab : a ≤ b) (hcop : Nat.Coprime a b)
    (t : ℚ) (ht : t ≠ 0) : affineHeight (t • abcU a b) = Real.log (b : ℝ) := by
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) ht
  simp only [rat_infinite_prod, rat_inf_mult, pow_one] at hpf
  have H : relativeLogHeight (t • abcU a b) = (b : ℝ) := by
    unfold relativeLogHeight
    simp only [rat_infinite_prod, rat_inf_mult, pow_one, infiniteNorm_smul,
      infiniteNorm_u _ a b hab, finiteNorm_smul, finiteNorm_u _ a b hcop, mul_one]
    calc
      Rat.infinitePlace t * (b : ℝ) * (∏ᶠ v : FinitePlace ℚ, v t) =
          (Rat.infinitePlace t * (∏ᶠ v : FinitePlace ℚ, v t)) * (b : ℝ) := by ac_rfl
      _ = _ := by rw [hpf, one_mul]
  simp only [affineHeight, H, Module.finrank_self, Nat.cast_one, div_one]

/-! The three primitive forms have height zero. -/

private theorem form_coord (k i : Fin 3) :
    (Fin.cons 1 (abcL k) : Fin 3 → ℚ) i = 0 ∨
      (Fin.cons 1 (abcL k) : Fin 3 → ℚ) i = 1 := by
  fin_cases k <;> fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | norm_num [abcL, Fin.cons]

private theorem form_infiniteNorm (w : InfinitePlace ℚ) (k : Fin 3) :
    infiniteNorm w (Fin.cons 1 (abcL k) : Fin 3 → ℚ) = 1 := by
  unfold infiniteNorm
  apply fin_iSup_eq_of_attain (i := (0 : Fin 3))
  · intro i
    rcases form_coord k i with H | H <;> rw [H, rat_inf_abs] <;> norm_num
  · change w (1 : ℚ) = 1
    rw [rat_inf_abs]
    norm_num

private theorem form_finiteNorm (v : FinitePlace ℚ) (k : Fin 3) :
    finiteNorm v (Fin.cons 1 (abcL k) : Fin 3 → ℚ) = 1 := by
  unfold finiteNorm
  apply fin_iSup_eq_of_attain (i := (0 : Fin 3))
  · intro i
    rcases form_coord k i with H | H
    · rw [H, rat_finite_zero]
      norm_num
    · rw [H, rat_finite_one]
  · change v (1 : ℚ) = 1
    exact rat_finite_one v

private theorem formHeight_abcL (k : Fin 3) : formHeight (abcL k) = 0 := by
  simp only [formHeight, affineHeight, relativeLogHeight, rat_infinite_prod,
    rat_inf_mult, pow_one, form_infiniteNorm, form_finiteNorm, finprod_one,
    mul_one, Real.log_one, zero_div]

private theorem listHeight_abcL : listHeight abcL = 0 := by
  unfold listHeight
  apply fin_iSup_eq_of_attain (i := (0 : Fin 3))
  · intro k
    rw [formHeight_abcL]
  · exact formHeight_abcL 0

/-! Local frames: use forms (a,b) unless c has nonunit local norm,
    in which case use (a,c).  The omitted factor then has norm one. -/

private def abcFI (_ : InfinitePlace ℚ) : Fin 2 → Fin 3 := ![0, 1]
private def abcFF (c : ℕ) (v : FinitePlace ℚ) : Fin 2 → Fin 3 :=
  if v (c : ℚ) < 1 then ![0, 2] else ![0, 1]

private theorem abcLI01 : LinearIndependent ℚ
    (fun i : Fin 2 => abcL ((![0, 1] : Fin 2 → Fin 3) i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 = 0 := by
    simpa [Fin.sum_univ_two, abcL, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (0 : Fin 2)
  have h1 : g 1 = 0 := by
    simpa [Fin.sum_univ_two, abcL, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (1 : Fin 2)
  first
  | intro i; fin_cases i <;> assumption
  | funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

private theorem abcLI02 : LinearIndependent ℚ
    (fun i : Fin 2 => abcL ((![0, 2] : Fin 2 → Fin 3) i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h01 : g 0 + g 1 = 0 := by
    simpa [Fin.sum_univ_two, abcL, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (0 : Fin 2)
  have h1 : g 1 = 0 := by
    simpa [Fin.sum_univ_two, abcL, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hg (1 : Fin 2)
  have h0 : g 0 = 0 := by linarith
  first
  | intro i; fin_cases i <;> assumption
  | funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

private theorem abc_frames (c : ℕ) (T : Finset (FinitePlace ℚ)) :
    Frames abcL T abcFI (abcFF c) := by
  constructor
  · intro w
    exact abcLI01
  · intro v hv
    by_cases H : v (c : ℚ) < 1
    · simpa only [abcFF, if_pos H] using abcLI02
    · simpa only [abcFF, if_neg H] using abcLI01

private theorem dotL0 (a b : ℕ) : abcL 0 ⬝ᵥ abcX a b = (a : ℚ) := by
  simp [abcL, abcX, dotProduct, Fin.sum_univ_two]

private theorem dotL1 (a b : ℕ) : abcL 1 ⬝ᵥ abcX a b = (b : ℚ) := by
  simp [abcL, abcX, dotProduct, Fin.sum_univ_two]

private theorem dotL2 (a b c : ℕ) (heq : a + b = c) :
    abcL 2 ⬝ᵥ abcX a b = (c : ℚ) := by
  have H : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast heq
  simpa [abcL, abcX, dotProduct, Fin.sum_univ_two] using H

private theorem infinite_local (w : InfinitePlace ℚ) (a b : ℕ)
    (hb : 0 < b) (hab : a ≤ b) :
    (∏ i : Fin 2, (w (abcL (abcFI w i) ⬝ᵥ abcX a b) /
        infiniteNorm w (abcX a b)) ^ w.mult) = (a : ℝ) / (b : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  simp only [Fin.prod_univ_two, rat_inf_mult, pow_one]
  change (w (abcL 0 ⬝ᵥ abcX a b) / infiniteNorm w (abcX a b)) *
    (w (abcL 1 ⬝ᵥ abcX a b) / infiniteNorm w (abcX a b)) = _
  rw [dotL0, dotL1, infiniteNorm_x w a b hab]
  simp only [rat_inf_nat, div_self hbR, mul_one]

private theorem finite_local (v : FinitePlace ℚ) (a b c : ℕ)
    (hcop : Nat.Coprime a b) (heq : a + b = c) :
    (∏ i : Fin 2, v (abcL (abcFF c v i) ⬝ᵥ abcX a b) /
      finiteNorm v (abcX a b)) = v ((a * b * c : ℕ) : ℚ) := by
  simp only [Fin.prod_univ_two, finiteNorm_x v a b hcop, div_one]
  by_cases H : v (c : ℚ) < 1
  · have hb := finite_b_eq_one_of_c v a b c hcop heq H
    simp only [abcFF, if_pos H]
    change v (abcL 0 ⬝ᵥ abcX a b) * v (abcL 2 ⬝ᵥ abcX a b) = _
    rw [dotL0, dotL2 a b c heq]
    simp only [Nat.cast_mul, rat_finite_mul, hb, mul_one]
  · have hc : v (c : ℚ) = 1 := le_antisymm (rat_finite_nat_le_one v c) (le_of_not_gt H)
    simp only [abcFF, if_neg H]
    change v (abcL 0 ⬝ᵥ abcX a b) * v (abcL 1 ⬝ᵥ abcX a b) = _
    rw [dotL0, dotL1]
    simp only [Nat.cast_mul, rat_finite_mul, hc, mul_one]

private theorem abc_lhs (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hcop : Nat.Coprime a b) (heq : a + b = c) :
    leftHandSide abcL (placeSet (a * b * c).primeFactors) abcFI (abcFF c) (abcX a b) ≤
      Real.exp (-3 * Real.log (b : ℝ)) := by
  classical
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := by omega
  have hm : a * b * c ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hbcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
  have Hf : (∏ v ∈ placeSet (a * b * c).primeFactors,
      ∏ i : Fin 2, v (abcL (abcFF c v i) ⬝ᵥ abcX a b) /
        finiteNorm v (abcX a b)) =
      ∏ v ∈ placeSet (a * b * c).primeFactors, v ((a * b * c : ℕ) : ℚ) := by
    apply Finset.prod_congr rfl
    intro v hv
    exact finite_local v a b c hcop heq
  unfold leftHandSide
  rw [rat_infinite_prod, infinite_local Rat.infinitePlace a b hb hab,
    Hf, finite_product_support (a * b * c) hm]
  have H : (a : ℝ) / (b : ℝ) * ((a * b * c : ℕ) : ℝ)⁻¹ =
      ((b : ℝ)^2 * (c : ℝ))⁻¹ := by
    push_cast
    field_simp [haR.ne', hbR.ne', hcR.ne'] <;> ring
  have Hexp : Real.exp (-3 * Real.log (b : ℝ)) = ((b : ℝ)^3)⁻¹ := by
    rw [show (-3 : ℝ) * Real.log (b : ℝ) =
      -(Real.log (b : ℝ) + Real.log (b : ℝ) + Real.log (b : ℝ)) by ring,
      Real.exp_neg]
    simp only [Real.exp_add, Real.exp_log hbR, pow_succ, pow_zero, one_mul]
  rw [H, Hexp]
  have Hden : (b : ℝ)^3 ≤ (b : ℝ)^2 * (c : ℝ) := by
    calc
      (b : ℝ)^3 = (b : ℝ)^2 * (b : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbcR (sq_nonneg _)
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (b : ℝ)^3) Hden

/-! The orthogonal line is generated by (-b,a), and its projective
    height is exactly log b. -/

private theorem orthogonal_height (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hcop : Nat.Coprime a b) (y : Fin 2 → ℚ) (hy : y ≠ 0)
    (horth : y ⬝ᵥ abcX a b = 0) : affineHeight y = Real.log (b : ℝ) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have H : y 0 * (a : ℚ) + y 1 * (b : ℚ) = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, abcX] using horth
  let t : ℚ := y 1 / (a : ℚ)
  have hrep : y = t • abcU a b := by
    funext i
    fin_cases i
    · change y 0 = (y 1 / (a : ℚ)) * -(b : ℚ)
      field_simp [haQ] <;> linarith [H]
    · change y 1 = (y 1 / (a : ℚ)) * (a : ℚ)
      exact (div_mul_cancel₀ _ haQ).symm
  have ht : t ≠ 0 := by
    intro ht
    apply hy
    rw [hrep, ht, zero_smul]
  rw [hrep, height_smul_u a b hab hcop t ht]

end DirectSubspacePolyAbc

open DirectSubspacePolyAbc

-- Keep the explicit tower symbolic throughout elaboration.
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

theorem effectiveSubspace_implies_polyAbc
   (h : EffectiveSubspace.Statement)
   (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b) (hcop : Nat.Coprime a b) (heq : a + b = c) :
   Real.log (b : ℝ) ≤
     max 144
       ((EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 : ℝ) *
         (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)))) := by
  classical
  by_contra hnot
  have hbad := lt_of_not_ge hnot
  have h144 : (144 : ℝ) < Real.log (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hbad
  have hBig : (singleBound 2 3 1 0 : ℝ) *
      (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ))) < Real.log (b : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hbad
  let T := placeSet (a * b * c).primeFactors
  let x := abcX a b
  have hx : x ≠ 0 := by
    intro h0
    have hz : (a : ℚ) = 0 := congrFun h0 (0 : Fin 2)
    exact (Nat.ne_of_gt ha) (by exact_mod_cast hz)
  have hF : Frames abcL T abcFI (abcFF c) := abc_frames c T
  have hhx : affineHeight x = Real.log (b : ℝ) := height_x a b hab hcop
  have hle : leftHandSide abcL T abcFI (abcFF c) x ≤
      Real.exp (-((2 : ℝ) + 1 / ((0 : ℝ) + 1)) *
        (Module.finrank ℚ ℚ : ℝ) * affineHeight x) := by
    calc
      leftHandSide abcL T abcFI (abcFF c) x ≤ Real.exp (-3 * Real.log (b : ℝ)) :=
        abc_lhs a b c ha hab hcop heq
      _ = _ := by norm_num [Module.finrank_self, hhx]
  have hsum : (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤
      Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) := by
    apply support_log_le
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  have hthreshold : (singleBound 2 3 1 0 : ℝ) *
      (1 + listHeight abcL + Real.log |(NumberField.discr ℚ : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x := by
    simp only [hhx, listHeight_abcL, rat_log_discr, add_zero]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum)
        (Nat.cast_nonneg (singleBound 2 3 1 0))) hBig
  have hlt : (singleBound 2 3 (Module.finrank ℚ ℚ) 0 : ℝ) *
      (1 + listHeight abcL + Real.log |(NumberField.discr ℚ : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x := by
    rw [Module.finrank_self]
    exact hthreshold
  obtain ⟨y, hy, hyorth, hyheight⟩ :=
    h 2 3 0 ℚ abcL T abcFI (abcFF c) (by decide) hF x hx (by simpa using hle) hlt
  have hy144 : affineHeight y ≤ (144 : ℝ) := by
    norm_num [listHeight_abcL] at hyheight
    exact hyheight
  have hyH : affineHeight y = Real.log (b : ℝ) :=
    orthogonal_height a b ha hab hcop y hy hyorth
  rw [hyH] at hy144
  exact (not_le_of_gt h144) hy144

#print axioms effectiveSubspace_implies_polyAbc
