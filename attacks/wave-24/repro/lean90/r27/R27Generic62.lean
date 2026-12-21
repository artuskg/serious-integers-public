import R27Rees62

noncomputable section
namespace Origin62
namespace Rees
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Seat59 Seat58 OAI.NumberTheory.Vojta
open HomogeneousLocalization NumberField
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
variable (A : Subring Kxy) (J : Ideal (rationalize A))
abbrev φ := Subring.inclusion (base_le A)
abbrev H := Blowup60.contract A J

def mapRees : grade (H A J) →+*ᵍ grade J := by
  let g := (Polynomial.mapRingHom (φ A)).comp (reesAlgebra (H A J)).val.toRingHom
  have e : ∀ p, g p ∈ reesAlgebra J := by
    intro p
    apply (mem_reesAlgebra_iff _ _).mpr
    intro i
    change (Polynomial.map (φ A) p.val).coeff i ∈ _
    rw [Polynomial.coeff_map]
    have h : Ideal.map (φ A) (H A J) ≤ J := Ideal.map_le_iff_le_comap.mpr le_rfl
    apply (Ideal.pow_right_mono h i)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ((mem_reesAlgebra_iff _ _).mp p.property i)
  refine ⟨g.codRestrict _ e,?_⟩
  rintro i p ⟨a,ha⟩
  refine ⟨φ A a,?_⟩
  change Polynomial.map (φ A) p.val = _
  rw [ha,Polynomial.map_monomial]

theorem linearMap (a : A) (ha : a ∈ H A J) :
    mapRees A J (linearTerm _ a ha) = linearTerm J (φ A a) ha := by
  apply Subtype.ext
  exact Polynomial.map_monomial (φ A)

theorem relevant :
    HomogeneousIdeal.irrelevant (grade J) ≤ HomogeneousIdeal.map (mapRees A J)
      (HomogeneousIdeal.irrelevant (grade (H A J))) := by
  let K := (HomogeneousIdeal.map (mapRees A J) (HomogeneousIdeal.irrelevant (grade (H A J)))).toIdeal
  have lin (a : rationalize A) (ha : a ∈ J) : linearTerm J a ha ∈ K := by
    obtain ⟨n,hn,h⟩ := a.property
    let t : A := ⟨n*a.val,h⟩
    have ht : φ A t = n*a := Subtype.ext (by simp [φ,t])
    have ht' : t ∈ H A J := (show φ A t ∈ J by rw [ht]; exact J.mul_mem_left _ ha)
    have mem : mapRees A J (linearTerm _ t ht') ∈ K := by
      unfold K
      rw [HomogeneousIdeal.toIdeal_map]
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (linear _ _ ht'))
    let r : rationalize A := ⟨(n:Kxy)⁻¹,n,hn,by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)];exact A.one_mem⟩
    have er : r * φ A t = a := by
      rw [ht,← mul_assoc,show r * n = 1 from Subtype.ext (by
        rw [Subring.coe_mul,Subring.coe_natCast]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)),one_mul]
    have eq : (ground J r).val * mapRees A J (linearTerm _ t ht') = linearTerm J a ha := by
      rw [linearMap]
      apply Subtype.ext
      change Polynomial.C r * Polynomial.monomial 1 (φ A t) = Polynomial.monomial 1 a
      rw [← Polynomial.monomial_zero_left,Polynomial.monomial_mul_monomial,er]
    exact eq ▸ K.mul_mem_left _ mem
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  rintro (_|n) hn p hp
  · exact (lt_irrefl _ hn).elim
  obtain ⟨a,ha⟩ := (show p ∈ grade J (n+1) from hp)
  have mem := p.property
  rw [ha,reesAlgebra.monomial_mem,pow_succ] at mem
  have aux : ∃ z ∈ K, z.val = Polynomial.monomial (n+1) a := by
    refine Submodule.mul_induction_on mem ?_ ?_
    · intro b hb c hc
      exact ⟨_,K.mul_mem_left (term J n b hb) (lin c hc),Polynomial.monomial_mul_monomial _ _ _ _⟩
    · rintro b c ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      exact ⟨u+v,K.add_mem hu hv,by rw [map_add,← eu,← ev]; rfl⟩
  obtain ⟨z,hz,ez⟩ := aux
  exact (show z = p from Subtype.ext (ez.trans ha.symm)) ▸ hz

def generic : blow J ⟶ blow (H A J) := Proj.map _ (relevant A J)

variable (a : A) (ha : a ∈ H A J) (ne : a.val ≠ 0)

theorem evMap (p : reesAlgebra (H A J)) (n : ℕ) (hp : p ∈ grade (H A J) n) :
    ev J (mapRees A J p) = ev (H A J) p := by
  obtain ⟨b,hb⟩ := hp
  rw [evTerm _ p n b hb,evTerm J _ n (φ A b) (by
    change Polynomial.map (φ A) p.val = _
    rw [hb,Polynomial.map_monomial])]
  rfl

include ne in
theorem mapped (t : reesAlgebra J) (ht : t ∈ grade J 1)
    (e : t = mapRees A J (linearTerm _ a ha)) (r : Away (grade J) t →+* C J (φ A a))
    (hr : ∀ (n : ℕ) (p : reesAlgebra J) (hp : p ∈ grade J (n • (1:ℕ))),
      (r (Away.mk _ ht n p hp)).val * a.val^n = ev J p)
    (ρ : C (H A J) a →+* C J (φ A a)) (hρ : ∀ z, (ρ z).val = z.val) :
    (spMap r ≫ Proj.awayι (grade J) t ht Nat.one_pos) ≫ generic A J =
      spMap ρ ≫ chart _ a ha ne := by
  subst t
  have eq : chart _ a ha ne = spMap (chartIso _ a ha ne).toRingHom ≫
      Proj.awayι (grade (H A J)) _ (linear _ a ha) Nat.one_pos := by
    erw [← Proj.basicOpenIsoSpec_inv_ι,← Category.assoc]
    rfl
  rw [eq,generic,Category.assoc]
  erw [Proj.awayι_comp_map _ _ Nat.one_pos _ (linear _ a ha),← Category.assoc,← Category.assoc (spMap ρ)]
  apply congrArg (fun k => k ≫ Proj.awayι _ _ (linear _ a ha) Nat.one_pos)
  unfold spMap
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (linear _ a ha) z
  change r ((Away.map (mapRees A J) _) (Away.mk _ (linear _ a ha) n p hp)) =
    ρ (chartIso _ a ha ne (Away.mk _ (linear _ a ha) n p hp))
  erw [Away.map_mk]
  apply Subtype.ext
  rw [hρ]
  apply mul_right_cancel₀ (pow_ne_zero n ne)
  exact (hr n _ _).trans ((evMap A J p _ hp).trans (readEq _ a ha ne n p hp).symm)

theorem chartRange {R : Subring Kxy} (I : Ideal R) (u : R) (hu : u ∈ I) (nu : u.val ≠ 0) :
    (chart I u hu nu).opensRange = Proj.basicOpen (grade I) (linearTerm I u hu) := by
  unfold chart
  erw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]

theorem square (ρ : C (H A J) a →+* C J (φ A a)) (hρ : ∀ z, (ρ z).val = z.val) :
    IsPullback (spMap ρ) (chart J (φ A a) ha ne) (chart _ a ha ne) (generic A J) := by
  have ho : IsOpenImmersion (chart J (φ A a) ha ne) := openChart J (φ A a) ha ne
  apply IsOpenImmersion.isPullback
  · have eq : chart J (φ A a) ha ne = spMap (chartIso J (φ A a) ha ne).toRingHom ≫
        Proj.awayι (grade J) _ (linear J (φ A a) ha) Nat.one_pos := by
      erw [← Proj.basicOpenIsoSpec_inv_ι,← Category.assoc]
      rfl
    rw [eq]
    exact mapped A J a ha ne _ _ (linearMap A J a ha).symm _
      (fun n p hp => readEq J (φ A a) ha ne n p hp) ρ hρ
  · erw [chartRange,chartRange J (φ A a) ha ne,generic,Proj.map_preimage_basicOpen,linearMap]

abbrev Index {R : Subring Kxy} (I : Ideal R) := {z : R // z ∈ I ∧ z.val ≠ 0}

def cover {R : Subring Kxy} (I : Ideal R) : (blow I).OpenCover.{0} :=
  Scheme.Cover.mkOfCovers (Index I) (fun u => sp (C I u.val))
    (fun u => chart I u.val u.property.1 u.property.2) (by
      intro x
      obtain ⟨d,hd,ne,h⟩ := covers I x
      exact ⟨⟨d,hd,ne⟩,Scheme.Hom.mem_opensRange.mp h⟩)

theorem localBase :
    ∃ ρ : C (H A J) a →+* C J (φ A a), (∀ z, (ρ z).val = z.val) ∧
      ∀ (u : 𝓞 ℚ →+* C (H A J) a) (q : ℚ →+* C J (φ A a)),
        IsPullback (spMap ρ) (spMap q) (spMap u) (spMap (algebraMap (𝓞 ℚ) ℚ)) := by
  unfold C H Blowup60.patch
  rw [Blowup60.contraction]
  obtain ⟨ρ,_,e,p⟩ := reesSquare A (Blowup60.points _ J) (Blowup60.inside _ J)
    (Blowup60.scalars _ J) a.val
  exact ⟨ρ,e,p⟩

theorem genericSquare :
    IsPullback (generic A J) (projection J ≫ spMap (constants A))
      (projection (H A J) ≫ spMap (integersMap A)) (spMap (algebraMap (𝓞 ℚ) ℚ)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (cover (H A J))
  intro i
  change Index (H A J) at i
  obtain ⟨a,ha,ne⟩ := i
  let v := chart (H A J) a ha ne
  change IsPullback (pullback.snd (generic A J) v)
    (pullback.fst (generic A J) v ≫ projection J ≫ spMap (constants A))
    (v ≫ projection (H A J) ≫ spMap (integersMap A)) _
  obtain ⟨ρ,hρ,p⟩ := localBase A J a
  let e := (square A J a ha ne ρ hρ).flip
  let h := p ((base (H A J) a).comp (integersMap A))
    ((base J (φ A a)).comp (constants A))
  refine h.of_iso e.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,e.isoPullback_hom_snd]
  · erw [Iso.refl_hom,Category.comp_id,← Category.assoc,e.isoPullback_hom_fst,
      ← Category.assoc,toBase J (φ A a) ha ne]
    unfold spMap
    rw [← Spec.map_comp]
    rfl
  · rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp,← Category.assoc]
    unfold v
    rw [toBase]
    unfold spMap
    rw [← Spec.map_comp]
    rfl
  · simp

def above : (blow J).OpenCover.{0} := by
  have ho (u : Index (H A J)) : IsOpenImmersion
      (chart J (φ A u.val) u.property.1 u.property.2) :=
    openChart J _ _ _
  refine Scheme.Cover.mkOfCovers (Index (H A J)) (fun u => sp (C J (φ A u.val)))
    (fun u => chart J (φ A u.val) u.property.1 u.property.2) ?_
  intro x
  obtain ⟨d,hd,nd,h⟩ := covers _ (generic A J x)
  refine ⟨⟨d,hd,nd⟩,?_⟩
  have hh : IsOpenImmersion (chart J (φ A d) hd nd) := openChart J (φ A d) hd nd
  apply Scheme.Hom.mem_opensRange.mp
  change x ∈ (chart J (φ A d) hd nd).opensRange
  change x ∈ generic A J ⁻¹ᵁ (chart (H A J) d hd nd).opensRange at h
  erw [chartRange,generic,Proj.map_preimage_basicOpen,linearMap] at h
  erw [chartRange J (φ A d) hd nd]
  exact h

theorem affineFibre :
    IsPullback (generic A J) (projection J) (projection (H A J)) (spMap (φ A)) := by
  let _ := (φ A).toAlgebra
  let _ := localized A
  refine (genericSquare A J).of_bot ?_ (localizedSquare _ (IsFractionRing.injective _ _)
    (integersMap A) (constants A))
  apply (above A J).hom_ext
  intro i
  change Index (H A J) at i
  obtain ⟨a,ha,ne⟩ := i
  obtain ⟨ρ,hρ,_⟩ := localBase A J a
  let c := chart J (φ A a) ha ne
  let b := chart (H A J) a ha ne
  change c ≫ generic A J ≫ projection (H A J) = c ≫ projection J ≫ spMap (φ A)
  have eq : c ≫ generic A J = spMap ρ ≫ b := (square A J a ha ne ρ hρ).w.symm
  have eb : b ≫ projection (H A J) = spMap (base (H A J) a) := toBase _ _ _ _
  have ec : c ≫ projection J = spMap (base J (φ A a)) := toBase J (φ A a) ha ne
  rw [← Category.assoc c (generic A J),eq,Category.assoc (spMap ρ),eb,
    ← Category.assoc c (projection J),ec]
  unfold spMap
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Subtype.ext (hρ (base (H A J) a r))
end Rees
end Origin62
