import IntegralGramBound

noncomputable section
namespace EmbeddingIndex
open ClassGroupsAndFields.CountingFields NumberField Module Polynomial
open scoped Classical Matrix

abbrev O := 𝓞 Ω
abbrev rowMap {K : Subfields} (s : Emb K) : 𝓞 K.1 →+* O :=
  RingOfIntegers.mapRingHom s.toRingHom
abbrev onO (σ : Aut) : O →+* O := RingOfIntegers.mapRingHom σ.toRingHom

private theorem row_action {K : Subfields} (σ : Aut) (s : Emb K) (x : 𝓞 K.1) :
    onO σ (rowMap s x) = rowMap (action K σ s) x := rfl

private def rho (K : Subfields) : K.1.fixingSubgroup →* Equiv.Perm (Emb K) where
  toFun σ := action K σ.val
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private abbrev H (K : Subfields) := (rho K).range

private theorem fixes_descend {K : Subfields} (z : O)
    (hz : ∀ σ : K.1.fixingSubgroup, onO σ.val z = z) :
    ∃ x : 𝓞 K.1, rowMap K.1.val x = z := by
  have hmem : (z : Ω) ∈ K.1 := by
    apply (InfiniteGalois.fixedField_fixingSubgroup K.1).le
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    exact congrArg (fun t : O => (t : Ω)) (hz ⟨σ,hσ⟩)
  let x : K.1 := ⟨z, hmem⟩
  have hx : IsIntegral ℤ x :=
    (isIntegral_algebraMap_iff (B := Ω)).mp (RingOfIntegers.isIntegral_coe z)
  exact ⟨⟨x,hx⟩, RingOfIntegers.ext rfl⟩

section Encode
variable {ι : Type} [Fintype ι] {R : Type} [CommRing R]

private def encode (v : ι → R) : R[X] :=
  ∑ i, monomial (Fintype.equivFin ι i).val (v i)

private theorem decode (v : ι → R) (i : ι) :
    (encode v).coeff (Fintype.equivFin ι i).val = v i := by
  simp [encode, coeff_monomial, Fin.val_inj]

private theorem encode_map {S : Type} [CommRing S] (f : R →+* S) (v : ι → R) :
    Polynomial.map f (encode v) = encode (fun i => f (v i)) := by
  simp only [encode, Polynomial.map_sum, map_monomial]

private def orbitPoly {J : Type} [Fintype J] (v : J → ι → R) : R[X][X] :=
  ∏ j, (X - C (encode (v j)))

private theorem orbit_map {S : Type} [CommRing S] {J : Type} [Fintype J]
    (f : R →+* S) (v : J → ι → R) :
    Polynomial.map (mapRingHom f) (orbitPoly v) =
      orbitPoly (fun j i => f (v j i)) := by
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    coe_mapRingHom, encode_map]

private theorem orbit_match {k J : Type} [Field k] [Fintype J] [One J] (v : J → ι → R)
    (s t : R →+* k) (h : ∀ i j, s (((orbitPoly v).coeff i).coeff j) =
      t (((orbitPoly v).coeff i).coeff j)) :
    ∃ u : J, ∀ i, s (v u i) = t (v 1 i) := by
  have he : Polynomial.map (mapRingHom s) (orbitPoly v) =
      Polynomial.map (mapRingHom t) (orbitPoly v) := by
    ext i j
    simp only [coeff_map, coe_mapRingHom]
    exact h i j
  rw [orbit_map, orbit_map] at he
  let y := encode (fun i => t (v 1 i))
  have hz : eval y (orbitPoly (fun j i => s (v j i))) = 0 := by
    rw [he, orbitPoly, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : J))
    simp [y]
  rw [orbitPoly, eval_prod] at hz
  obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hu
  refine ⟨u, fun i => ?_⟩
  have := congrArg (fun z : k[X] => z.coeff (Fintype.equivFin ι i).val) hu.symm
  simpa only [y, decode] using this
end Encode

variable {k : Type} [Field k]

private theorem join_fibres (K : Subfields) (b : Emb K → 𝓞 K.1) (π : O →+* k)
    (s t : Emb K) (hst : ∀ x : 𝓞 K.1, π (rowMap s x) = π (rowMap t x)) :
    ∃ σ : Aut, action K σ t = s ∧
      ∀ w i, π (rowMap (action K σ w) (b i)) = π (rowMap w (b i)) := by
  obtain ⟨S, hS⟩ := extend K s
  obtain ⟨T, hT⟩ := extend K t
  let v : H K → Emb K × Emb K → O := fun u j => rowMap (u.val j.1) (b j.2)
  have hinv (τ : K.1.fixingSubgroup) :
      Polynomial.map (mapRingHom (onO τ.val)) (orbitPoly v) = orbitPoly v := by
    rw [orbit_map]
    let a : H K := ⟨rho K τ, τ, rfl⟩
    apply Fintype.prod_equiv (Equiv.mulLeft a)
    intro u
    rfl
  have he (i j : ℕ) :
      (π.comp (onO S)) (((orbitPoly v).coeff i).coeff j) =
      (π.comp (onO T)) (((orbitPoly v).coeff i).coeff j) := by
    obtain ⟨x,hx⟩ := fixes_descend (K := K) (((orbitPoly v).coeff i).coeff j) (by
      intro τ
      have ht := congrArg (fun z : O[X][X] => (z.coeff i).coeff j) (hinv τ)
      simpa only [coeff_map, coe_mapRingHom] using ht)
    rw [← hx, RingHom.comp_apply, RingHom.comp_apply, row_action, row_action, hS, hT]
    exact hst x
  obtain ⟨u, hu⟩ := orbit_match v _ _ he
  obtain ⟨τ, hτ⟩ := u.property
  have hv : action K τ.val K.1.val = K.1.val := by
    ext x
    exact (K.1.mem_fixingSubgroup_iff τ.val).mp τ.property _ x.property
  refine ⟨S * τ.val * T⁻¹, ?_, ?_⟩
  · rw [← hT]
    change action K S (action K τ.val ((action K T).symm (action K T K.1.val))) = s
    rw [Equiv.symm_apply_apply, hv, hS]
  · intro w i
    obtain ⟨r,rfl⟩ := (action K T).surjective w
    change π (rowMap (action K S (action K τ.val ((action K T).symm (action K T r)))) (b i)) = _
    rw [Equiv.symm_apply_apply]
    have h := hu (r,i)
    change π (onO S (rowMap (u.val r) (b i))) = π (onO T (rowMap r (b i))) at h
    rw [← hτ] at h
    exact h

private theorem trace_integral (K : Subfields) (x : 𝓞 K.1) :
    (Algebra.trace ℤ (𝓞 K.1) x : O) = ∑ s : Emb K, rowMap s x := by
  apply RingOfIntegers.coe_injective
  rw [map_intCast, map_sum]
  have he := trace_eq_sum_embeddings (K := ℚ) (L := K.1) Ω
    (x := algebraMap (𝓞 K.1) K.1 x)
  rw [Algebra.trace_localization ℤ (nonZeroDivisors ℤ)] at he
  change (algebraMap ℚ Ω) ((Algebra.trace ℤ (𝓞 K.1) x : ℤ) : ℚ) = _ at he
  rw [map_intCast] at he
  exact he

private def mat (K : Subfields) (b : Emb K → 𝓞 K.1) (π : O →+* k) :
    Matrix (Emb K) (Emb K) k := Matrix.of fun s i => π (rowMap s (b i))

private theorem gram (K : Subfields) (b : Emb K → 𝓞 K.1) (π : O →+* k) :
    (Int.castRingHom k).mapMatrix (Algebra.traceMatrix ℤ b) =
    (mat K b π)ᵀ * mat K b π := by
  ext i j
  change (Algebra.traceMatrix ℤ b i j : k) = _
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← map_intCast π, trace_integral K,
    map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, map_mul]
  rfl

private theorem independent_rows (K : Subfields) (b : Basis (Emb K) ℤ (𝓞 K.1))
    (π : O →+* k) (hi : Function.Injective
      (fun s : Emb K => (π.comp (rowMap s)).toMonoidHom)) :
    LinearIndependent k (mat K b π).row := by
  have hl := (linearIndependent_monoidHom (𝓞 K.1) k).comp _ hi
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g hg
  apply hl g
  funext x
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  change ∑ s : Emb K, g s * (π.comp (rowMap s)) x = 0
  rw [← b.sum_repr x]
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hj := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
  have hzero := congrArg (fun a : k => ((b.repr x j : ℤ) : k) * a) hj
  simp only [mul_zero, Finset.mul_sum] at hzero
  exact (Finset.sum_congr rfl (fun s _ => mul_left_comm _ _ _)).trans hzero

private theorem collide (K : Subfields) (b : Basis (Emb K) ℤ (𝓞 K.1))
    (π : O →+* k) (hz : ((discr K.1 : ℤ) : k) = 0) :
    ∃ s t : Emb K, s ≠ t ∧ ∀ x : 𝓞 K.1, π (rowMap s x) = π (rowMap t x) := by
  have hn : ¬ Function.Injective (fun s : Emb K => (π.comp (rowMap s)).toMonoidHom) := by
    intro hi
    have hv := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
      (independent_rows K b π hi))
    change (Int.castRingHom k) (discr K.1) = 0 at hz
    rw [← discr_eq_discr K.1 b, Algebra.discr_def, RingHom.map_det, gram K,
      Matrix.det_mul, Matrix.det_transpose] at hz
    exact (mul_ne_zero hv.ne_zero hv.ne_zero) hz
  obtain ⟨s,t,he,hne⟩ := Function.not_injective_iff.mp hn
  exact ⟨s,t,hne, fun x => DFunLike.congr_fun he x⟩

theorem witness_at_residue (K : Subfields) (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (π : O →+* k) (hd : (p : ℤ) ∣ discr K.1) :
    ∃ σ : Aut, 0 < index K σ ∧ index K σ ≤ (discr K.1).natAbs.factorization p := by
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis (integralBasis K.1)).symm.trans
    (emb_count K).symm)
  let b := (RingOfIntegers.basis K.1).reindex e
  obtain ⟨s,t,hne,hst⟩ := collide K b π ((CharP.intCast_eq_zero_iff k p _).mpr hd)
  obtain ⟨σ,hσ,hw⟩ := join_fibres K b π s t hst
  have hmov : action K σ ≠ 1 := fun h => hne (by rw [← hσ, h]; rfl)
  refine ⟨σ,(index_bounds K σ hmov).1, ?_⟩
  have hi := index_rank K σ (mat K b π) (fun w => funext (hw w))
  have hdvd := integral_defect (k := k) p (Algebra.traceMatrix ℤ b)
  rw [gram K b π, ← Algebra.discr_def, discr_eq_discr K.1 b] at hdvd
  apply hi.trans
  apply (hp.out.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (discr_ne_zero K.1))).mp
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact hdvd

theorem discriminant_witness (K : Subfields) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr K.1) :
    ∃ σ : Aut, 0 < index K σ ∧ index K σ ≤ (discr K.1).natAbs.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) P
  let _ := Ideal.Quotient.field Q
  have : CharP (O ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    have hz := (Q.mem_of_liesOver P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
    have hv := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    simpa using hv
  exact witness_at_residue K p (Ideal.Quotient.mk Q) hd
end EmbeddingIndex
