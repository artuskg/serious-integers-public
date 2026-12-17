import statements_only.ClassGroupsAndFields

/- Reduction of the integral embedding matrix and tame lifting. -/
noncomputable section
open Module NumberField
namespace R09
local notation "Ω" => AlgebraicClosure ℚ

variable {K : Type} [Field K] {F : Type} [Field F]

def ints [CharZero K] {L : Type} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) : 𝓞 K →+* 𝓞 L :=
  RingOfIntegers.mapRingHom f.toRingHom

theorem columns {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ A) (f : ι → A →+* F) :
    (Matrix.of fun i j => f j (b i)).det ≠ 0 ↔ Function.Injective f := by
  classical
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  constructor
  · intro h i j hij
    apply h.injective
    funext k
    exact DFunLike.congr_fun hij (b k)
  · intro h
    have hinj : Function.Injective (fun j => (f j).toMonoidHom) := by
      intro i j hij
      exact h (RingHom.ext fun a => DFunLike.congr_fun hij a)
    have li := (linearIndependent_monoidHom A F).comp _ hinj
    refine Fintype.linearIndependent_iff.mpr fun g hg =>
      Fintype.linearIndependent_iff.mp li g ?_
    let T : A →ₗ[ℤ] F := ∑ j, g j • (f j).toIntAlgHom.toLinearMap
    have eval (a : A) : T a = ∑ j, g j * f j a := by
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have ht : T = 0 := by
      apply b.ext
      intro k
      rw [eval]
      simpa only [LinearMap.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Matrix.of_apply, Pi.zero_apply] using congrFun hg k
    funext a
    simpa only [LinearMap.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.zero_apply] using! (eval a).symm.trans (DFunLike.congr_fun ht a)

theorem separates [NumberField K] (r : 𝓞 Ω →+* F) :
    (discr K : F) ≠ 0 ↔ Function.Injective (fun σ : K →ₐ[ℚ] Ω => r.comp (ints σ)) := by
  classical
  let b := RingOfIntegers.basis K
  let ι := Free.ChooseBasisIndex ℤ (𝓞 K)
  let e : ι ≃ (K →ₐ[ℚ] Ω) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis (integralBasis K)).symm.trans (AlgHom.card ℚ K Ω).symm)
  let B : Matrix ι ι (𝓞 Ω) := Matrix.of fun i j => ints (e j) (b i)
  have hB : (discr K : 𝓞 Ω) = B.det ^ 2 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 Ω) Ω _ = algebraMap (𝓞 Ω) Ω _
    rw [map_intCast, map_pow, RingHom.map_det]
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ Ω (integralBasis K) e
    rw [← coe_discr, map_intCast] at h
    refine h.trans ?_
    congr 2
    ext i j
    simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
      integralBasis_apply]
    rfl
  have hd : (discr K : F) = (r.mapMatrix B).det ^ 2 := by
    simpa only [map_intCast, map_pow, RingHom.map_det] using congrArg r hB
  rw [hd, pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)]
  exact (columns b (fun j => r.comp (ints (e j)))).trans
    (Equiv.injective_comp e (fun σ => r.comp (ints σ)))

theorem tame {R : Type} [CommRing R] [IsDomain R] (r : R →+* F)
    {n : ℕ} (hn : (n : F) ≠ 0) {u v : R} (h : u ^ n = v ^ n)
    (he : r u = r v) (hu : r u ≠ 0) : u = v := by
  have hz := geom_sum₂_mul u v n
  rw [h, sub_self] at hz
  refine sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left fun hc => ?_)
  have hr := congrArg r hc
  simp only [map_sum, map_mul, map_pow, ← he, geom_sum₂_self, map_zero] at hr
  exact mul_ne_zero hn (pow_ne_zero _ hu) hr

theorem residue {p : ℕ} (hp : p.Prime) :
    ∃ (F : Type) (_ : Field F) (_ : 𝓞 Ω →+* F), ∀ z : ℤ, (z : F) = 0 ↔ (p : ℤ) ∣ z := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
  let := Ideal.Quotient.field Q
  refine ⟨𝓞 Ω ⧸ Q, inferInstance, Ideal.Quotient.mk Q, fun z => ?_⟩
  rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver Q P, ← Ideal.Quotient.eq_zero_iff_mem,
    algebraMap_int_eq, Int.coe_castRingHom, map_intCast]
end R09
end

/- Extension of ideals and prime support. -/
noncomputable section
open Module NumberField
namespace R09
local notation "Ω" => AlgebraicClosure ℚ

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {I : Ideal (𝓞 K)} {a : 𝓞 K} {b : 𝓞 L} {n : ℕ}

theorem cancelIdeal {R : Type} [CommRing R] [IsDedekindDomain R]
    {U V : Ideal R} (hn : 0 < n) (h : U ^ n = V ^ n) : U = V := by
  apply le_antisymm <;> rw [← Ideal.dvd_iff_le,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn.ne', h]

theorem extended (f : K →ₐ[ℚ] L) (hn : 0 < n)
    (hi : I ^ n = Ideal.span {a}) (hb : b ^ n = ints f a) :
    Ideal.map (ints f) I = Ideal.span {b} := by
  apply cancelIdeal hn
  rw [← Ideal.map_pow, hi, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hb]

theorem witness {R S F : Type} [CommRing R] [CommRing S] [IsDomain S] [Field F]
    {J : Ideal R} {z : S} (f : R →+* S) (r : S →+* F)
    (hj : Ideal.map f J = Ideal.span {z}) (hz : z ≠ 0) :
    ∃ x ∈ J, ∃ y : S, z * y = f x ∧ r y ≠ 0 := by
  by_contra! h
  have hle : Ideal.map f J ≤ Ideal.span {z} * RingHom.ker r := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hfx := Ideal.mem_map_of_mem f hx
    rw [hj, Ideal.mem_span_singleton] at hfx
    obtain ⟨y, hy⟩ := hfx
    exact Ideal.mem_span_singleton_mul.mpr ⟨y, RingHom.mem_ker.mpr (h x hx y hy.symm), hy.symm⟩
  rw [hj, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at hle
  obtain ⟨y, hy, he⟩ := hle
  have hy1 := mul_left_cancel₀ hz (he.trans (mul_one z).symm)
  exact one_ne_zero ((map_one r).symm.trans (hy1 ▸ RingHom.mem_ker.mp hy))

theorem support (f : K →ₐ[ℚ] L) (hn : 0 < n)
    (hi : I ^ n = Ideal.span {a}) (hb : b ^ n = ints f a) (hb0 : b ≠ 0)
    (gen : ∀ σ τ : L →ₐ[ℚ] Ω, σ.comp f = τ.comp f → σ (b : L) = τ (b : L) → σ = τ)
    (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ discr L) : p ∣ n * (discr K).natAbs := by
  obtain ⟨F, inst, r, hr⟩ := residue hp
  by_contra bad
  have hnF : (n : F) ≠ 0 := by
    have h := mt (hr (n : ℤ)).mp (fun h => bad (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp h) _))
    simpa using h
  have hk : (discr K : F) ≠ 0 :=
    mt (hr _).mp (fun h => bad (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _))
  apply (separates (K := L) r).mpr _ ((hr _).mpr hd)
  intro σ τ he
  have hst : σ.comp f = τ.comp f := (separates r).mp hk
    (RingHom.ext fun x => DFunLike.congr_fun he (ints f x))
  have same (x : 𝓞 K) : ints σ (ints f x) = ints τ (ints f x) :=
    RingOfIntegers.ext (DFunLike.congr_fun hst (x : K))
  obtain ⟨x, _, y, hy, hy0⟩ := witness (ints f) (r.comp (ints σ)) (extended f hn hi hb) hb0
  have ny : y ≠ 0 := fun h => hy0 (h.symm ▸ map_zero (r.comp (ints σ)))
  have inj : Function.Injective (ints σ) := fun _ _ h =>
    RingOfIntegers.ext (σ.injective (congrArg (fun z : 𝓞 Ω => (z : Ω)) h))
  have hpw : (ints σ y) ^ n = (ints τ y) ^ n := by
    apply mul_left_cancel₀ (show (ints σ b) ^ n ≠ 0 from
      pow_ne_zero _ ((map_ne_zero_iff _ inj).mpr hb0))
    have hpow : (ints σ b) ^ n = (ints τ b) ^ n := by
      rw [← map_pow, ← map_pow, hb, same]
    conv_rhs => rw [hpow]
    rw [← mul_pow, ← mul_pow, ← map_mul, ← map_mul, hy, same]
  have ey : ints σ y = ints τ y :=
    tame r hnF hpw (DFunLike.congr_fun he y) hy0
  have eb : ints σ b = ints τ b := by
    apply mul_right_cancel₀ ((map_ne_zero_iff _ inj).mpr ny)
    conv_rhs => rw [ey]
    rw [← map_mul, ← map_mul, hy, same]
  exact gen σ τ hst (congrArg (fun z : 𝓞 Ω => (z : Ω)) eb)
end R09
end

/- Descent of equal words and the cost of a fibre. -/
noncomputable section
open Module NumberField
namespace R09
local notation "Ω" => AlgebraicClosure ℚ

open scoped nonZeroDivisors Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev Tor (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  {c : ClassGroup (𝓞 K) // c ^ n = 1}

theorem representative (c : Tor K n) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c.val ∧
    ∃ a : 𝓞 K, a ≠ 0 ∧ (I : Ideal (𝓞 K)) ^ n = Ideal.span {a} := by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective c.val
  have hp : ClassGroup.mk0 (I ^ n) = 1 := by rw [map_pow, hI, c.property]
  have hpr : ((I : Ideal (𝓞 K)) ^ n).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (pow_mem I.property n)).mp hp
  obtain ⟨a, ha⟩ := hpr.principal
  refine ⟨I, hI, a, ?_, ha⟩
  intro hz
  have he : (I : Ideal (𝓞 K)) ^ n = Ideal.span {a} := ha
  exact pow_ne_zero n (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
    (he.trans (Ideal.span_singleton_eq_bot.mpr hz))

variable (i : K →ₐ[ℚ] Ω)

def Rep (c : Tor K n) (z : Ω) : Prop :=
  z ≠ 0 ∧ ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c.val ∧
    ∃ a : 𝓞 K, (I : Ideal (𝓞 K)) ^ n = Ideal.span {a} ∧ z ^ n = i (a : K)

theorem descend (hn : 0 < n) {c d : Tor K n} {z w : Ω}
    (hc : Rep i c z) (hd : Rep i d w) (hzw : z / w ∈ i.fieldRange) : c = d := by
  obtain ⟨hz, I, hi, a, ha, hza⟩ := hc
  obtain ⟨hw, J, hj, b, hb, hwb⟩ := hd
  obtain ⟨v, hv⟩ := AlgHom.mem_fieldRange.mp hzw
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) v
  have hy0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hy' : i (y : K) ≠ 0 := (map_ne_zero_iff _ i.injective).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr hy0)
  have hfrac : i (x : K) / i (y : K) = z / w := by
    rw [← map_div₀]
    exact (congrArg i hxy).trans hv
  have hx : x ≠ 0 := by
    intro he
    apply div_ne_zero hz hw
    rw [← hfrac, he, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero, zero_div]
  have heq := (div_eq_div_iff hy' hw).mp hfrac
  have hxyab : y ^ n * a = x ^ n * b := by
    apply RingOfIntegers.ext
    apply i.injective
    simp only [map_mul, map_pow]
    change i (y : K) ^ n * i (a : K) = i (x : K) ^ n * i (b : K)
    rw [← hza, ← hwb]
    rw [← mul_pow, ← mul_pow, heq, mul_comm]
  apply Subtype.ext
  rw [← hi, ← hj]
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨y, x, hy0, hx, cancelIdeal hn ?_⟩
  rw [mul_pow, mul_pow, ha, hb, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hxyab]

variable {L : IntermediateField ℚ Ω}

abbrev Roots (n : ℕ) := ↥(Polynomial.nthRootsFinset n (1 : Ω))

def word (hn : 0 < n) (z : L) (σ : L →ₐ[ℚ] Ω) : Roots n :=
  if h : (σ z / (z : Ω)) ^ n = 1 then
    ⟨_, (Polynomial.mem_nthRootsFinset hn _).mpr h⟩
  else ⟨1, Polynomial.one_mem_nthRootsFinset hn⟩

theorem letter (hn : 0 < n) {c : Tor K n} {z : L} (hc : Rep i c z)
    {τ : Ω ≃ₐ[ℚ] Ω} (ht : τ ∈ i.fieldRange.fixingSubgroup) :
    (word hn z (τ.toAlgHom.comp L.val) : Ω) = τ z / (z : Ω) := by
  obtain ⟨hz, _, _, a, _, ha⟩ := hc
  have he : (τ (z : Ω) / (z : Ω)) ^ n = 1 := by
    rw [div_pow, ← map_pow, ha, (i.fieldRange.mem_fixingSubgroup_iff τ).mp ht _
      (AlgHom.mem_fieldRange.mpr ⟨(a : K), rfl⟩), div_self]
    exact ha ▸ pow_ne_zero n hz
  unfold word
  split
  · rfl
  · rename_i hf
    exact (hf he).elim

theorem recover (hn : 0 < n) {c d : Tor K n} {z w : L}
    (hc : Rep i c z) (hd : Rep i d w) (he : word hn z = word hn w) : c = d := by
  refine descend i hn hc hd ?_
  rw [← InfiniteGalois.fixedField_fixingSubgroup i.fieldRange,
    IntermediateField.mem_fixedField_iff]
  intro τ ht
  have hh := congrArg Subtype.val (congrFun he (τ.toAlgHom.comp L.val))
  rw [letter i hn hc ht, letter i hn hd ht] at hh
  rw [map_div₀, div_eq_div_iff ((map_ne_zero_iff _ τ.injective).mpr hd.1) hd.1]
  rw [mul_comm (z : Ω)]
  exact (div_eq_div_iff hc.1 hd.1).mp hh

def fibre (n : ℕ) (L : IntermediateField ℚ Ω) : Set (Tor K n) :=
  {c | ∃ z : L, Rep i c z}

theorem fibre_sharp (hn : 0 < n) (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] :
    (fibre i n L).ncard ≤ n ^ (finrank ℚ L - 1) := by
  have h : ∀ c : ↥(fibre i n L), ∃ z : L, Rep i c.val z := fun c => c.property
  choose z hz using h
  have hinj : Function.Injective
      (fun c => fun σ : {σ : L →ₐ[ℚ] Ω // ¬ σ = L.val} => word hn (z c) σ.val) := by
    intro c d he
    apply Subtype.ext
    apply recover i hn (hz c) (hz d)
    funext σ
    by_cases hσ : σ = L.val
    · subst σ
      have hv (x : L) (hx : (x : Ω) ≠ 0) : (word hn x L.val : Ω) = 1 := by
        unfold word
        split
        · exact div_self hx
        · rfl
      exact Subtype.ext ((hv _ (hz c).1).trans (hv _ (hz d).1).symm)
    · exact congrFun he ⟨σ, hσ⟩
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Set.ncard_def]
  refine hcard.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, AlgHom.card, Fintype.card_coe]
  exact Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots n (1 : Ω))) _
end R09
end

/- One embedded simple extension for each class. -/
noncomputable section
open Module NumberField
namespace R09
local notation "Ω" => AlgebraicClosure ℚ

open IntermediateField ClassGroupsAndFields.CountingFields
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem generated [Algebra K Ω] (z : Ω) (σ τ : K⟮z⟯ →ₐ[ℚ] Ω)
    (hs : ∀ x : K, σ (algebraMap K K⟮z⟯ x) = τ (algebraMap K K⟮z⟯ x))
    (hz : σ ⟨z, mem_adjoin_simple_self K z⟩ = τ ⟨z, mem_adjoin_simple_self K z⟩) : σ = τ := by
  apply AlgHom.ext
  rintro ⟨x, hx⟩
  refine adjoin_induction K (s := {z}) (p := fun x h => σ ⟨x, h⟩ = τ ⟨x, h⟩)
    ?_ (fun a => hs a) ?_ ?_ ?_ hx
  · rintro _ rfl
    exact hz
  · intro a b ha hb ea eb
    exact (map_add σ ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ (· + ·) ea eb).trans (map_add τ _ _).symm)
  · intro a ha ea
    exact (map_inv₀ σ ⟨a, ha⟩).trans ((congrArg Inv.inv ea).trans (map_inv₀ τ _).symm)
  · intro a b ha hb ea eb
    exact (map_mul σ ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ (· * ·) ea eb).trans (map_mul τ _ _).symm)

def slice (e m : ℕ) : Set Subfields :=
  {L | finrank ℚ L.val = e ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr L.val → p ∣ m}

open Polynomial in
omit [NumberField K] in
theorem degree [Algebra K Ω] (z : Ω) (a : K) (hn : 0 < n) (h : z ^ n = algebraMap K Ω a) :
    FiniteDimensional K K⟮z⟯ ∧ finrank K K⟮z⟯ ≤ n := by
  have hz : IsIntegral K z := IsIntegral.of_pow hn (h.symm ▸ isIntegral_algebraMap)
  refine ⟨adjoin.finiteDimensional hz, ?_⟩
  rw [adjoin.finrank hz]
  have hf : aeval z (X ^ n - C a) = 0 := by simp [h]
  simpa only [natDegree_X_pow_sub_C] using
    natDegree_le_of_dvd (minpoly.dvd K z hf) (X_pow_sub_C_ne_zero hn a)

set_option maxHeartbeats 1200000 in
theorem realize (i : K →ₐ[ℚ] Ω) (hn : 0 < n) (c : Tor K n) :
    ∃ e ∈ Finset.Icc 1 (finrank ℚ K * n), ∃ L ∈ slice e (n * (discr K).natAbs),
      c ∈ fibre i n L.val := by
  obtain ⟨I, hI, a, ha, hi⟩ := representative c
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (i (a : K)) hn
  have hz0 : z ≠ 0 := by
    intro h0
    have hne := (map_ne_zero_iff _ i.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
    exact hne (hz.symm.trans (h0.symm ▸ zero_pow hn.ne'))
  let _ : Algebra K Ω := i.toRingHom.toAlgebra
  let A := K⟮z⟯
  obtain ⟨hfin, hdeg⟩ := degree z (a : K) hn hz
  let _ : NumberField A := NumberField.of_module_finite K A
  let f : K →ₐ[ℚ] A := (algebraMap K A).toRatAlgHom
  let w : A := ⟨z, mem_adjoin_simple_self K z⟩
  have hw : w ^ n = f (a : K) := by
    apply A.val.injective
    rw [map_pow]
    exact hz
  have hwInt : IsIntegral ℤ w := by
    apply IsIntegral.of_pow hn
    rw [hw]
    exact (ints f a).property
  let b : 𝓞 A := ⟨w, hwInt⟩
  have hb : b ^ n = ints f a := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hw
  have hb0 : b ≠ 0 := by
    intro h0
    apply hz0
    change A.val (algebraMap (𝓞 A) A b) = 0
    rw [h0, map_zero, map_zero]
  have hgen : ∀ σ τ : A →ₐ[ℚ] Ω, σ.comp f = τ.comp f → σ (b : A) = τ (b : A) → σ = τ :=
    fun σ τ hst => generated z σ τ (fun x => DFunLike.congr_fun hst x)
  let L : Subfields := ⟨A.restrictScalars ℚ, inferInstanceAs (FiniteDimensional ℚ A)⟩
  refine ⟨finrank ℚ A, Finset.mem_Icc.mpr ⟨finrank_pos, ?_⟩, L,
    ⟨rfl, support (L := A) f hn hi hb hb0 hgen⟩, w, hz0, I, hI, a, hi, hz⟩
  rw [← finrank_mul_finrank ℚ K A]
  exact Nat.mul_le_mul_left _ hdeg
end R09
end

/- Counting the finite cover and paying for the fibres. -/
noncomputable section
open Module NumberField
namespace R09
local notation "Ω" => AlgebraicClosure ℚ

open ClassGroupsAndFields.AbcStatement
open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem coverSum {X Y : Type} [Finite X] (T : Set X) (s : Finset Y)
    (A : Y → Set X) (B : Y → ℝ)
    (hc : ∀ x ∈ T, ∃ y ∈ s, x ∈ A y)
    (hb : ∀ y ∈ s, ((A y).ncard : ℝ) ≤ B y) :
    (T.ncard : ℝ) ≤ ∑ y ∈ s, B y := by
  classical
  let f := fun y => (A y).toFinite.toFinset
  have sub : T.toFinite.toFinset ⊆ s.biUnion f := by
    intro x hx
    obtain ⟨y, hy, h⟩ := hc x (T.toFinite.mem_toFinset.mp hx)
    exact Finset.mem_biUnion.mpr ⟨y, hy, (A y).toFinite.mem_toFinset.mpr h⟩
  rw [Set.ncard_eq_toFinset_card]
  have h := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun y hy => by
    simpa only [f, ← Set.ncard_eq_toFinset_card] using hb y hy

theorem rise (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => Nat.pow_lt_pow_right (by decide) (ih h)

theorem gain {f : ℕ → ℕ} (hf : StrictMono f) (x t : ℕ) : f x + t ≤ f (x + t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (Nat.succ_le_succ ih).trans (hf (Nat.lt_succ_self _))

theorem increase (g : ℕ) : Monotone (fun e => fiveExponentialsConstant e g) := by
  intro x y h
  apply (rise 5).monotone
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (Nat.add_le_add_right h 4) _)))

theorem allowance (E n g : ℕ) (hn : 0 < n) :
    E * n ^ (E + 1) * fiveExponentialsConstant E g ≤ fiveExponentialsConstant (E + n) g := by
  let t := E + (E + 1) * n
  let p := fun x : ℕ => 7 * (x + 4) ^ 4
  let f := fun y : ℕ => tower 4 (2 ^ y * (g + 1) ^ 6)
  have hf : StrictMono f := fun _ _ h => rise 4
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) h) (by positivity))
  have hbudget : E * n ^ (E + 1) ≤ 2 ^ t := by
    unfold t
    rw [pow_add (2 : ℕ), Nat.mul_comm (E + 1), pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hgap : p E + t ≤ p (E + n) := by
    unfold p t
    have he : E ≤ E * n := Nat.le_mul_of_pos_right E hn
    nlinarith only [he, Nat.zero_le (E ^ 3 * n), Nat.zero_le (E ^ 2 * n),
      Nat.zero_le (E ^ 2 * n ^ 2), Nat.zero_le (E * n ^ 3), Nat.zero_le (E * n ^ 2),
      Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le (E * n), hn]
  change E * n ^ (E + 1) * 2 ^ f (p E) ≤ 2 ^ f (p (E + n))
  refine (Nat.mul_le_mul_right _ hbudget).trans ?_
  rw [mul_comm, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((gain hf _ _).trans (hf.monotone hgap))

open ClassGroupsAndFields.CountingFields (Subfields)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem slice_sum {C : ℕ → ℕ → ℕ} (hu : UnramifiedOutsideWith C)
    (hn : 0 < n) (g : ℕ) (K : Type) [Field K] [NumberField K] :
    (Nat.card (Tor K n) : ℝ) ≤
      ∑ e ∈ Finset.Icc 1 (finrank ℚ K * n),
        ((C e g : ℝ) * ((n * (discr K).natAbs : ℕ) : ℝ) ^ (1 / (g + 1 : ℝ))) *
          (n : ℝ) ^ (e - 1) := by
  classical
  let i : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let m := n * (discr K).natAbs
  have hm : 0 < m := Nat.mul_pos hn (Int.natAbs_pos.mpr (discr_ne_zero K))
  let A : ℕ → Set (Tor K n) := fun e => {c | ∃ L ∈ slice e m, c ∈ fibre i n L.val}
  rw [← Set.ncard_univ]
  refine coverSum _ _ A _ (fun c _ => realize i hn c) ?_
  intro e _
  obtain ⟨hf, hb⟩ := hu e g m hm
  change (slice e m).Finite at hf
  change ((slice e m).ncard : ℝ) ≤ _ at hb
  have hs : ((A e).ncard : ℝ) ≤ ∑ _L ∈ hf.toFinset, (n : ℝ) ^ (e - 1) := by
    refine coverSum _ _ (fun L : Subfields => fibre i n L.val) _ ?_ ?_
    · rintro c ⟨L, hL, hc⟩
      exact ⟨L, hf.mem_toFinset.mpr hL, hc⟩
    · intro L hL
      have hdeg := (hf.mem_toFinset.mp hL).1
      let _ : FiniteDimensional ℚ L.val := L.property
      rw [← hdeg, ← Nat.cast_pow]
      exact Nat.cast_le.mpr (fibre_sharp i hn L.val)
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card (slice e m) hf] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hb (by positivity))

theorem uniform_bound {C : ℕ → ℕ → ℕ} (hu : UnramifiedOutsideWith C)
    (hm : ∀ g, Monotone fun e => C e g) (hn : 0 < n) (g : ℕ)
    (K : Type) [Field K] [NumberField K] :
    (Nat.card (Tor K n) : ℝ) ≤
      ((finrank ℚ K * n : ℕ) : ℝ) *
        ((C (finrank ℚ K * n) g : ℝ) *
          ((n * (discr K).natAbs : ℕ) : ℝ) ^ (1 / (g + 1 : ℝ)) *
            (n : ℝ) ^ (finrank ℚ K * n)) := by
  refine (slice_sum hu hn g K).trans ?_
  let E := finrank ℚ K * n
  have hE : (Finset.Icc 1 E).card = E := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  conv_rhs => lhs; change (E : ℝ); rw [← hE]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  have h := (Finset.mem_Icc.mp he).2
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm g h)) (by positivity)
  · rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right hn ((Nat.sub_le e 1).trans h))

theorem price (E n g : ℕ) (hn : 0 < n) (A B : ℕ) (hab : E * n ^ (E + 1) * A ≤ B) (D : ℝ) (hD : 0 ≤ D) :
    (E : ℝ) * ((A : ℝ) * ((n : ℝ) * D) ^ (1 / (g + 1 : ℝ)) * (n : ℝ) ^ E) ≤
    (B : ℝ) * D ^ (1 / (g + 1 : ℝ)) := by
  let t : ℝ := 1 / (g + 1 : ℝ)
  have ht : t ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < g + 1)).mpr (by linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_self_of_one_le hn' ht
  rw [Real.mul_rpow (by positivity) hD]
  refine le_trans (b := (E : ℝ) *
    ((A : ℝ) * ((n : ℝ) * D ^ t) * (n : ℝ) ^ E)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)) (by positivity)) (by positivity)
  · refine le_trans (b := ((E * n ^ (E + 1) * A : ℕ) : ℝ) * D ^ t) ?_
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)
end R09

open ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem support_to_CGT
    (hu : UnramifiedOutsideWith fiveExponentialsConstant) :
    ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g) := by
  intro d n g hn K _ _ hd
  subst d
  have hD : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h := R09.uniform_bound hu R09.increase hn g K
  rw [Nat.cast_mul n, hD] at h
  dsimp only
  rw [Nat.add_mul, one_mul]
  exact h.trans (R09.price _ _ g hn _ _ (R09.allowance _ _ g hn) _ (abs_nonneg _))
end
