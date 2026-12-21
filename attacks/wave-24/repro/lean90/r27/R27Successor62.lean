import R27Projective62
noncomputable section
namespace Origin62
namespace Successor
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin
set_option maxHeartbeats 800000

section Closed
variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsClosedImmersion j]

theorem kernel (z : X) : idealAt j.ker (j z) = RingHom.ker (j.stalkMap z).hom := by
  apply le_antisymm
  · refine iSup_le fun U => iSup_le fun h => Ideal.map_le_iff_le_comap.mpr ?_
    rw [Scheme.Hom.ker_apply]
    intro r hr
    have er : (j.app U.val).hom r = 0 := hr
    change (j.stalkMap z).hom ((Y.presheaf.germ _ _ h).hom r) = 0
    erw [Scheme.Hom.germ_stalkMap_apply,er,map_zero]
  intro r hr
  obtain ⟨U,h,t,rfl⟩ := Y.presheaf.exists_germ_eq (x := j z) r
  have ht : (X.presheaf.germ (j ⁻¹ᵁ U) z h).hom ((j.app U).hom t) =
      (X.presheaf.germ (j ⁻¹ᵁ U) z h).hom 0 := by
    rw [map_zero]
    exact (j.germ_stalkMap_apply U z h t).symm.trans hr
  obtain ⟨V,hv,i,k,e⟩ := X.presheaf.germ_eq z h h ((j.app U).hom t) 0 ht
  have ev : (X.presheaf.map i.op).hom ((j.app U).hom t) = 0 :=
    e.trans (map_zero (X.presheaf.map k.op).hom)
  obtain ⟨T,hT,he⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  have mt : j z ∈ T := (show z ∈ j ⁻¹' T by rw [he]; exact hv)
  let B : Y.Opens := ⟨T,hT⟩
  obtain ⟨W,hw,hm,hw'⟩ := exists_isAffineOpen_mem_and_subset
    (show j z ∈ U ⊓ B from ⟨h,mt⟩)
  let a : W ⟶ U := homOfLE (show W ≤ U from hw'.trans inf_le_left)
  let b : j ⁻¹ᵁ W ⟶ V := homOfLE (by
    intro p hp
    change p ∈ (V : Set X)
    rw [← he]
    exact (hw' (show j p ∈ W from hp)).2)
  have res : (j.app W).hom ((Y.presheaf.map a.op).hom t) = 0 := by
    have nat := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (j.naturality a.op)) t
    have eq : (TopologicalSpace.Opens.map j.base).map a.op.unop = b ≫ i := Subsingleton.elim _ _
    refine nat.trans ?_
    erw [eq,op_comp,X.presheaf.map_comp]
    exact (congrArg (X.presheaf.map b.op).hom ev).trans (map_zero _)
  rw [idealAt_affine j.ker _ ⟨W,hw⟩ hm,Scheme.Hom.ker_apply]
  exact (Y.presheaf.germ_res_apply a (j z) hm t) ▸
    Ideal.mem_map_of_mem (Y.presheaf.germ W _ hm).hom
      (show (Y.presheaf.map a.op).hom t ∈ RingHom.ker (j.app W).hom from res)
end Closed

variable {f : BinaryPolynomial} (x : State f)

def spec : sp x.base.A ≅ x.Z.subscheme :=
  let _ := x.affine
  Scheme.Spec.mapIso x.coord.toCommRingCatIso.symm.op ≪≫ x.Z.subscheme.isoSpec.symm

def embed : sp x.base.A ⟶ x.G.X := (spec x).hom ≫ x.Z.subschemeι
instance closed : IsClosedImmersion (embed x) := by unfold embed; infer_instance

theorem kerEmbed : (embed x).ker = x.Z := by
  rw [embed,Scheme.Hom.ker_comp_of_isIso,Scheme.IdealSheafData.ker_subschemeι]

theorem rangeEmbed : Set.range (embed x) = (x.Z.support : Set x.G.X) := by
  rw [← kerEmbed,Scheme.Hom.support_ker,(embed x).isClosedEmbedding.isClosed_range.closure_eq]

abbrev Pts := ↥(x.Z.support : Set x.G.X)
abbrev localRing (z : x.G.X) := O z ⧸ idealAt x.Z z

def points : PrimeSpectrum x.base.A ≃ Pts x :=
  Equiv.ofBijective (fun z => ⟨embed x z,by
    rw [← rangeEmbed]
    exact ⟨z,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => (embed x).isClosedEmbedding.injective (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      rw [← rangeEmbed] at hz
      obtain ⟨w,rfl⟩ := hz
      exact ⟨w,rfl⟩)

def toFactor (p : PrimeSpectrum x.base.A) : localRing x (points x p).val ≃+*
    Localization.AtPrime p.asIdeal := by
  change O (embed x p) ⧸ idealAt x.Z (embed x p) ≃+* _
  have eq : idealAt x.Z (embed x p) = RingHom.ker ((embed x).stalkMap p).hom :=
    (congrArg (fun I => idealAt I (embed x p)) (kerEmbed x).symm).trans (kernel (embed x) p)
  rw [eq]
  exact (RingHom.quotientKerEquivOfSurjective (f := ((embed x).stalkMap p).hom)
    ((embed x).stalkMap_surjective p)).trans (Spec.stalkIso (.of x.base.A) p).commRingCatIsoToRingEquiv

def factors : x.base.A ≃+* ((z : Pts x) → localRing x z.val) := by
  have := IsArtinianRing.of_finite ℚ x.base.A
  let e := RingEquiv.ofBijective (PrimeSpectrum.toPiLocalization x.base.A)
    ⟨PrimeSpectrum.toPiLocalization_injective _,PrimeSpectrum.toPiLocalization_surjective_of_discreteTopology _⟩
  exact (e.trans (RingEquiv.piCongrRight fun p => (toFactor x p).symm)).trans
    (RingEquiv.piCongrLeft (fun z : Pts x => localRing x z.val) (points x))

theorem frameLe {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r : Fin 2 → M) (b c : M ≃ₗ[R] R) :
    Ideal.span (Set.range (fun i => b (r i))) ≤ Ideal.span (Set.range (fun i => c (r i))) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : b (r i) = b (c.symm 1) * c (r i) := by
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,c.symm_apply_apply]
  dsimp only; rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

abbrev rv (z : x.G.X) := fun i => germ x.L (x.s i) z trivial

theorem allFrames (z : x.G.X) (b : stalk x.L z ≃ₗ[O z] O z) :
    idealAt x.Z z = Ideal.span (Set.range (fun i => b (rv x z i))) := by
  obtain ⟨c,hc⟩ := x.ideal z
  exact hc.trans (le_antisymm (frameLe (rv x z) c b) (frameLe (rv x z) b c))

theorem supportTest (z : x.G.X) : z ∈ x.Z.support ↔ idealAt x.Z z ≠ ⊤ := by
  constructor
  · intro hz e
    have h := inMax x z hz
    rw [e] at h
    exact IsLocalRing.maximalIdeal.isMaximal (O z) |>.ne_top (top_unique h)
  · exact fun ne => by_contra fun h => ne (offSupport x.Z z h)

variable {x} {y : State f} (a : Centre x) (m : Modification a y)

open scoped Pointwise in
theorem totalTransform (z : y.G.X) :
    Ideal.map (m.g.stalkMap z).hom (idealAt x.Z (m.g z)) =
      idealAt ((vanishing {a.pt}).comap m.g) z ^ a.k * idealAt y.Z z := by
  obtain ⟨e,b,c,he,h⟩ := m.dividePair z
  rw [allFrames x _ b,allFrames y _ c,he,Ideal.map_span,Ideal.span_singleton_pow,Ideal.span_mul_span]
  congr 1
  ext t
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,rfl,_,⟨i,rfl⟩,(h i).symm⟩
  · rintro ⟨_,rfl,_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,h i⟩

theorem centreSupport :
    ((vanishing ({a.pt} : Set x.G.X)).support : Set x.G.X) = {a.pt} := by
  rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (x.closed a.pt a.mem).closure_eq

theorem offIdeal (z : y.G.X) (h : m.g z ≠ a.pt) :
    idealAt y.Z z = Ideal.map (m.g.stalkMap z).hom (idealAt x.Z (m.g z)) := by
  have out : z ∉ ((vanishing {a.pt}).comap m.g).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change m.g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
    rw [centreSupport]
    exact h
  rw [totalTransform a m z,offSupport _ z out,Ideal.top_pow,Ideal.top_mul]

def away : x.G.X.Opens := ⟨{a.pt}ᶜ,(x.closed a.pt a.mem).isOpen_compl⟩

theorem unchanged : ∃ v : (away a).toScheme ⟶ y.G.X, IsOpenImmersion v ∧
    IsPullback (𝟙 _) v (away a).ι m.g := by
  apply unchangedOpen m.generic
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply bot_unique
  intro z hz
  have h : (away a).ι z ∈ ((vanishing {a.pt}).support : Set x.G.X) := hz
  rw [centreSupport] at h
  exact (z.property h).elim

theorem offPoint (t : x.G.X) (ht : t ≠ a.pt) : ∃! z : y.G.X, m.g z = t := by
  obtain ⟨v,_,pb⟩ := unchanged a m
  let u : (away a).toScheme := ⟨t,ht⟩
  refine ⟨v u,?_,?_⟩
  · have e : v ≫ m.g = (away a).ι := pb.w.symm.trans (Category.id_comp _)
    exact (Scheme.Hom.comp_apply v m.g u).symm.trans (by rw [e]; rfl)
  intro z hz
  obtain ⟨p,hp,hv⟩ := Scheme.exists_preimage_of_isPullback pb u z hz.symm
  have hpu : p = u := hp
  exact hv.symm.trans (congrArg v hpu)

theorem offIso (z : y.G.X) (hz : m.g z ≠ a.pt) : IsIso (m.g.stalkMap z) := by
  obtain ⟨v,hv,pb⟩ := unchanged a m
  let u : (away a).toScheme := ⟨m.g z,hz⟩
  obtain ⟨p,_,hp⟩ := Scheme.exists_preimage_of_isPullback pb u z rfl
  suffices h : ∀ w, IsIso (m.g.stalkMap (v w)) by rw [← hp]; exact h _
  intro w
  have e : v ≫ m.g = (away a).ι := pb.w.symm.trans (Category.id_comp _)
  have op : IsOpenImmersion (v ≫ m.g) := e.symm ▸ inferInstanceAs (IsOpenImmersion (away a).ι)
  have ii : IsIso (v.stalkMap w) := IsOpenImmersion.instIsIsoCommRingCatStalkMap v w
  have jj : IsIso ((v ≫ m.g).stalkMap w) := IsOpenImmersion.instIsIsoCommRingCatStalkMap _ _
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ii jj (Scheme.Hom.stalkMap_comp v m.g w).symm

def same (z : y.G.X) (h : m.g z ≠ a.pt) : O (m.g z) ≃+* O z :=
  (@asIso _ _ _ _ (m.g.stalkMap z) (offIso a m z h)).commRingCatIsoToRingEquiv

theorem offSupportIff (z : y.G.X) (h : m.g z ≠ a.pt) :
    z ∈ y.Z.support ↔ m.g z ∈ x.Z.support := by
  rw [supportTest,supportTest,offIdeal a m z h]
  exact not_congr (Ideal.map_eq_top_of_bijective (m.g.stalkMap z).hom (same a m z h).bijective)

def offLocal (z : y.G.X) (h : m.g z ≠ a.pt) : localRing x (m.g z) ≃+* localRing y z :=
  Ideal.quotientEquiv _ _ (same a m z h) (offIdeal a m z h)

theorem offLocal_mk (z : y.G.X) (h : m.g z ≠ a.pt) (r : O (m.g z)) :
    offLocal a m z h (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ ((m.g.stalkMap z).hom r) :=
  Ideal.quotientEquiv_mk _ _ (same a m z h) (offIdeal a m z h) r

abbrev Rest := {z : Pts x // z.val ≠ a.pt}
abbrev Unchanged := {z : Pts y // m.g z.val ≠ a.pt}
abbrev Affected := {z : Pts y // m.g z.val = a.pt}

def matchPoints : Unchanged a m ≃ Rest a :=
  Equiv.ofBijective (fun z =>
    ⟨⟨m.g z.val.val,(offSupportIff a m _ z.property).mp z.val.property⟩,z.property⟩) (by
    constructor
    · intro p q e
      have h : m.g p.val.val = m.g q.val.val := congrArg (fun t : Rest a => t.val.val) e
      exact Subtype.ext (Subtype.ext ((offPoint a m _ q.property).unique h rfl))
    · intro z
      obtain ⟨w,hw,_⟩ := offPoint a m _ z.property
      have hn : m.g w ≠ a.pt := hw.symm ▸ z.property
      have hs : m.g w ∈ x.Z.support := hw.symm ▸ z.val.property
      exact ⟨⟨⟨w,(offSupportIff a m w hn).mpr hs⟩,hn⟩,Subtype.ext (Subtype.ext hw)⟩)

abbrev W := (z : Rest a) → localRing x z.val.val
abbrev New := (z : Affected a m) → localRing y z.val.val

def old : x.base.A ≃+* localRing x a.pt × W a := by
  classical
  let t : Pts x := ⟨a.pt,a.mem⟩
  let Y := fun z : Pts x => localRing x z.val
  let p := fun z : Pts x => z.val = a.pt
  letI : Unique {z : Pts x // p z} :=
    ⟨⟨⟨t,rfl⟩⟩,fun z => Subtype.ext (Subtype.ext z.property)⟩
  exact ((factors x).trans (RingEquiv.piEquivPiSubtypeProd p Y)).trans
    (RingEquiv.prodCongr (RingEquiv.piUnique _) (RingEquiv.refl _))

def updated : y.base.A ≃+* New a m × W a := by
  classical
  let Y := fun z : Pts y => localRing y z.val
  let p := fun z : Pts y => m.g z.val = a.pt
  let common : ((z : Unchanged a m) → localRing y z.val.val) ≃+* W a :=
    (RingEquiv.piCongrRight (fun z : Unchanged a m => (offLocal a m _ z.property).symm)).trans
      (RingEquiv.piCongrLeft (fun z : Rest a => localRing x z.val.val) (matchPoints a m))
  exact ((factors y).trans (RingEquiv.piEquivPiSubtypeProd p Y)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) common)

section Product
variable {B C D : Type} [CommRing B] [CommRing C] [CommRing D] [Algebra ℚ B]
  [Module.Finite ℚ B] (e : B ≃+* C × D)

@[instance_reducible] def algLeft : Algebra ℚ C :=
  ((RingHom.fst C D).comp (e.toRingHom.comp (algebraMap ℚ B))).toAlgebra

@[instance_reducible] def algRight : Algebra ℚ D :=
  ((RingHom.snd C D).comp (e.toRingHom.comp (algebraMap ℚ B))).toAlgebra

def leftBlock : FiniteRing := by
  letI := algLeft e
  letI := algRight e
  have h := Module.Finite.equiv e.toRatAlgEquiv.toLinearEquiv
  exact ⟨C,inferInstance,inferInstance,
    Module.Finite.of_surjective (LinearMap.fst ℚ C D) LinearMap.fst_surjective⟩

def rightBlock : FiniteRing := by
  letI := algLeft e
  letI := algRight e
  have h := Module.Finite.equiv e.toRatAlgEquiv.toLinearEquiv
  exact ⟨D,inferInstance,inferInstance,
    Module.Finite.of_surjective (LinearMap.snd ℚ C D) LinearMap.snd_surjective⟩
end Product

def untouched : FiniteRing := rightBlock (old a)
def original : FiniteRing := leftBlock (old a)
def residual : FiniteRing := leftBlock (updated a m)

def before : x.base.A ≃ₐ[ℚ] (original a).A × (untouched a).A :=
  RingEquiv.toRatAlgEquiv (R := x.base.A) (S := (original a).A × (untouched a).A) (old a)

def after : y.base.A ≃ₐ[ℚ] (residual a m).A × (untouched a).A :=
  RingEquiv.toRatAlgEquiv (R := y.base.A) (S := (residual a m).A × (untouched a).A) (updated a m)

theorem emptyRest (h : ∀ z ∈ x.Z.support, z = a.pt) :
    Subsingleton (untouched a).A := by
  change Subsingleton (W a)
  constructor
  intro r s
  funext z
  exact (z.property (h z.val.val z.val.property)).elim

theorem beginsWithCentre (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    Nonempty (Centre (projective61 f hn).1) := by
  let o := (projective61 f hn).1
  have h : 0 < mass o := by rw [show o = _ from rfl,projectiveMass]; exact pow_pos hn _
  have nt : Nontrivial o.base.A := Module.nontrivial_of_finrank_pos (R := ℚ) h
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum o.base.A))
  obtain ⟨b,_⟩ := choose61 o _ (points o p).property
  exact ⟨b⟩

def valid (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (v : State f) :=
  Relation.ReflTransGen (fun r s => ∃ d k, step r s d k) (projective61 f hn).1 v

theorem begins (hn : 0 < f.totalDegree) : valid f hn (projective61 f hn).1 := .refl

attribute [local instance] Centre.field Centre.alg Centre.fin

theorem preserves (hn : 0 < f.totalDegree) (hx : valid f hn x) (b : Presentation a m) :
    valid f hn y :=
  .tail hx ⟨Module.finrank ℚ a.K,a.k,a,m,⟨b⟩,rfl,rfl⟩
end Successor
end Origin62
