import R27Fibre62
import R27Origin62
noncomputable section
namespace Origin62
namespace Integral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta Seat58 Seat59 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues NumberField
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1200000
variable {X Y Z W : Scheme.{0}}

theorem dense {A B : Subring Kxy} (u : A →+* B) (inj : Function.Injective u) :
    DenseRange (spMap u) := by
  let z : PrimeSpectrum B := ⟨⊥,inferInstance⟩
  have eq : (PrimeSpectrum.comap u z).asIdeal = ⊥ := by
    ext x
    exact map_eq_zero_iff u inj
  rw [denseRange_iff_closure_range]
  apply Set.univ_subset_iff.mp
  have c : closure ({spMap u z} : Set (sp A)) = Set.univ := by
    change closure ({PrimeSpectrum.comap u z} : Set (PrimeSpectrum A)) = _
    rw [PrimeSpectrum.closure_singleton,eq,PrimeSpectrum.zeroLocus_bot]
    rfl
  exact c ▸ closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self z))

theorem base [AlgebraicGeometry.IsIntegral X] (r : X.functionField →+* Kxy) (x : X) :
    ∃ (A : Subring Kxy) (i : sp A ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hu : IsAffineOpen U := hU
  have ne : Nonempty U := ⟨x,hx⟩
  let t := r.comp (X.germToFunctionField U).hom
  have hinj : Function.Injective t := r.injective.comp (X.germToFunctionField_injective U)
  let e := RingEquiv.ofBijective t.rangeRestrict
    ⟨fun _ _ eq => hinj (congrArg Subtype.val eq), t.rangeRestrict_surjective⟩
  let i : sp t.range ≅ Spec Γ(X,U) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  refine ⟨_,i.hom ≫ hu.fromSpec,inferInstance,?_⟩
  apply Scheme.Hom.mem_opensRange.mp
  rw [Scheme.Hom.opensRange_comp_of_isIso,hu.opensRange_fromSpec]
  exact hx

theorem neighbourhood [AlgebraicGeometry.IsIntegral X] (r : X.functionField →+* Kxy)
    {I : X.IdealSheafData} {p : Y ⟶ X} (b : Blows I p) (y : Y) :
    ∃ (A : Subring Kxy) (t : sp A ⟶ Y), IsOpenImmersion t ∧ y ∈ Set.range t ∧ DenseRange (t ≫ p) := by
  obtain ⟨R,i,hi,z,hz⟩ := base r (p y)
  let J := Cartier.source (I.comap i)
  let q := Rees.projection J
  have a : Blows (I.comap i) q := Cartier.blows _
  have eff : IsEffectiveCartier (I.comap (q ≫ i)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact a.cartier
  obtain ⟨k,e,_⟩ := b.universal _ (.inr eff)
  have sq := Global.transition i b a k e
  have ok : IsOpenImmersion k := IsOpenImmersion.of_isPullback sq.flip hi
  obtain ⟨w,hy,_⟩ := Scheme.exists_preimage_of_isPullback sq y z hz.symm
  obtain ⟨d,hd,nd,u,hu⟩ := Rees.covers J w
  let t := Rees.chart J d hd nd
  refine ⟨_,t ≫ k,inferInstance,⟨u,?_⟩,?_⟩
  · rw [Scheme.Hom.comp_apply,hu,hy]
  rw [Category.assoc,e,← Category.assoc]
  change DenseRange ((Rees.chart J d hd nd ≫ Rees.projection J) ≫ i)
  rw [Rees.toBase]
  have di : DenseRange i := i.isOpenEmbedding.isOpen_range.dense ⟨_,z,rfl⟩
  exact di.comp (dense _ (Subring.inclusion_injective _)) i.continuous

theorem integral [AlgebraicGeometry.IsIntegral X] [IrreducibleSpace Z]
    (r : X.functionField →+* Kxy) {I : X.IdealSheafData} {p : Y ⟶ X} (b : Blows I p)
    {j : Z ⟶ X} [IsOpenImmersion j] {v : Z ⟶ Y} (sq : IsPullback (𝟙 Z) v j p) :
    AlgebraicGeometry.IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · have d : Dense (Set.range v) := by
      apply dense_iff_inter_open.mpr
      rintro U ho ⟨y,hy⟩
      obtain ⟨A,t,ht,⟨u,hu⟩,dr⟩ := neighbourhood r b y
      have op := j.isOpenEmbedding.isOpen_range
      obtain ⟨z,hz⟩ := dr.exists_mem_open op (Set.range_nonempty _)
      have dd := (op.preimage (t ≫ p).continuous).dense ⟨z,hz⟩
      obtain ⟨w,hw,s,hs⟩ := dense_iff_inter_open.mp dd _ (ho.preimage t.continuous) ⟨u,by change t u ∈ U; rw [hu]; exact hy⟩
      obtain ⟨a,_,ha⟩ := Scheme.exists_preimage_of_isPullback sq s (t w) hs
      exact ⟨_,hw,a,ha⟩
    have im := ((irreducibleSpace_def Z).mp inferInstance).image v v.continuous.continuousOn
    rw [Set.top_eq_univ,Set.image_univ] at im
    rw [irreducibleSpace_def,Set.top_eq_univ,← d.closure_eq]
    exact im.closure
  · have red (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
      obtain ⟨A,t,ht,⟨u,rfl⟩,_⟩ := neighbourhood r b y
      exact isReduced_of_injective (t.stalkMap u).hom (ConcreteCategory.bijective_of_isIso _).1
    exact isReduced_of_isReduced_stalk _

theorem trdeg : Algebra.trdeg ℚ Kxy ≤ 2 := by
  let t : BinaryPolynomial →ₐ[ℚ] Kxy := IsScalarTower.toAlgHom ℚ BinaryPolynomial Kxy
  let x : Fin 2 → Kxy := t ∘ MvPolynomial.X
  let S := Algebra.adjoin ℚ (Set.range x)
  have mem (a : BinaryPolynomial) : inc a ∈ S := by
    unfold S x
    rw [Algebra.adjoin_range_eq_range_aeval,← MvPolynomial.aeval_unique t]
    exact ⟨a,rfl⟩
  have alg (a : BinaryPolynomial) : IsAlgebraic S (inc a) :=
    isAlgebraic_algebraMap (A := Kxy) (⟨inc a,mem a⟩ : S)
  have algS : Algebra.IsAlgebraic S Kxy := by
    rw [Algebra.isAlgebraic_def]
    intro z
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors BinaryPolynomial) z
    have he : inc b.val * z = inc a := (mul_comm _ _).trans e
    apply IsAlgebraic.of_mul _ (alg b.val)
    · rw [he]; exact alg a
    exact (IsLocalization.map_units Kxy b).mem_nonZeroDivisors
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range x)).trans
    (Cardinal.mk_range_le.trans ?_)
  simp

theorem subdim (R : Subring Kxy) [Algebra ℚ R] [Algebra.FiniteType ℚ R] :
    ringKrullDim R ≤ 2 := by
  obtain ⟨s,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg ℚ R
  let P := MvPolynomial (Fin s) ℚ
  let a : Algebra P R := g.toRingHom.toAlgebra
  have mf : Module.Finite P R := fin
  have ig : Algebra.IsIntegral P R := Algebra.IsIntegral.of_finite _ _
  have ht : ringKrullDim R ≤ ringKrullDim P := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap P R))
    intro x y h
    exact Ideal.IsIntegral.under_lt_under (R := P) (show x.asIdeal < y.asIdeal from h)
  let j : R →ₐ[ℚ] Kxy :=
    ⟨R.subtype,fun c => DFunLike.congr_fun (RingHom.ext_rat (R.subtype.comp (algebraMap ℚ R))
      (algebraMap ℚ Kxy)) c⟩
  have ts := (trdeg_le_of_injective (j.comp g) (Subring.subtype_injective R |>.comp inj)).trans trdeg
  have hs : s ≤ 2 := by simpa [MvPolynomial.trdeg_of_isDomain] using ts
  refine ht.trans ?_
  unfold P
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,zero_add]
  exact_mod_cast hs

theorem atlasDim (R : Subring Kxy) (h : sp R ⟶ sp ℚ) [LocallyOfFiniteType h] :
    topologicalKrullDim (sp R) ≤ 2 := by
  have ty : LocallyOfFiniteType h := inferInstance
  obtain ⟨m,hm⟩ := Spec.map_surjective h
  rw [← hm] at ty
  have tf : m.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ty
  let alg : Algebra ℚ R := m.hom.toAlgebra
  have ft : Algebra.FiniteType ℚ R := tf
  change topologicalKrullDim (PrimeSpectrum R) ≤ 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact subdim R

theorem dimension [AlgebraicGeometry.IsIntegral X] (r : X.functionField →+* Kxy)
    {I : X.IdealSheafData} {p : Y ⟶ X} (b : Blows I p)
    (w : sp BinaryPolynomial ⟶ Y) [IsOpenImmersion w] (π : Y ⟶ sp ℚ) [LocallyOfFiniteType π] :
    topologicalKrullDim Y = 2 := by
  apply le_antisymm
  · rw [dimStalk]
    apply iSup_le
    intro y
    obtain ⟨A,t,ht,⟨u,rfl⟩,_⟩ := neighbourhood r b y
    have e := atlasDim A (t ≫ π)
    rw [dimStalk] at e
    apply le_trans _ (le_trans (le_iSup _ u) e)
    exact le_of_eq (ringKrullDim_eq_of_ringEquiv (asIso (t.stalkMap u)).commRingCatIsoToRingEquiv)
  rw [← affineDim]
  exact w.isOpenEmbedding.isInducing.topologicalKrullDim_le

attribute [local instance] IntegralPlane.smooth IntegralPlane.proper IntegralPlane.integral
  IntegralPlane.project IntegralPlane.op Base.openPlane
variable {f : BinaryPolynomial} {x : State f}

theorem models (a : Centre x) :
    ∃ (Y X : Scheme.{0}) (p : Y ⟶ x.G.Y) (g : X ⟶ x.G.X) (j : X ⟶ Y)
      (v : sp (OpenPlane x.G.B) ⟶ Y) (w : sp BinaryPolynomial ⟶ X),
      AlgebraicGeometry.IsIntegral Y ∧ AlgebraicGeometry.IsIntegral X ∧ topologicalKrullDim X = 2 ∧
      IsProper p ∧ Blows (vanishing {x.G.j a.pt}) p ∧
      IsProper g ∧ Blows (vanishing {a.pt}) g ∧ IsPullback j g p x.G.j ∧
      IsOpenImmersion v ∧ IsPullback (𝟙 _) v x.G.u p ∧
      IsOpenImmersion w ∧ IsPullback (𝟙 _) w x.G.base.ι g ∧
      spMap (genericPlane x.G.pos) ≫ v = w ≫ j := by
  obtain ⟨Y,X,p,g,j,hp,b,hg,c,sq,⟨v,hv,sv⟩,⟨w,hw,sw⟩⟩ := Fibre.simultaneous a
  have int := x.total
  obtain ⟨r⟩ := Global.field x.G.u (inc.comp (genericPlane x.G.pos))
    ((IsFractionRing.injective _ _).comp (Global.injectPlane _))
  let i : sp BinaryPolynomial ⟶ x.G.X := x.G.base.ι
  have hi : IsOpenImmersion i := x.G.base.openPlane
  obtain ⟨t⟩ := Global.field i inc (IsFractionRing.injective _ _)
  have sw' : IsPullback (𝟙 _) w i g := sw
  have hvp := sv.w.symm.trans (Category.id_comp _)
  have hwg := sw'.w.symm.trans (Category.id_comp _)
  have alg : IsDomain (OpenPlane x.G.B) :=
    Function.Injective.isDomain (genericPlane x.G.pos) (Global.injectPlane _)
  refine ⟨Y,X,p,g,j,v,w,integral r b sv,integral t c sw',
    dimension t c w (g ≫ x.G.π),hp,b,hg,c,sq,hv,sv,hw,sw,?_⟩
  let d := spMap (genericPlane x.G.pos)
  have h : (vanishing {x.G.j a.pt}).comap (d ≫ x.G.u) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp,closureAway x.G a.pt (x.infinity a.pt a.mem),
      Scheme.IdealSheafData.comap_top]
  apply (b.universal (d ≫ x.G.u) (.inl h)).unique
  · rw [Category.assoc,hvp]
  rw [Category.assoc,sq.w,← Category.assoc,hwg]
  exact x.G.base.square.symm

end Integral
end Origin62
