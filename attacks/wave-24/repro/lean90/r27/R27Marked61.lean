import R27Fibre60
import R27Germs60

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

noncomputable section
namespace R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Classification58 R27Pencil59 R27Fibre60 Polynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues Row27 Seat54
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {f : R} {Y : Seat59.Fixed f}

/-- The extension retained from a free pencil, on exactly the chosen surface.
Only its target chart, structure maps and agreement on the given plane enter. -/
structure Extension (Y : Seat59.Fixed f) where
  T : Scheme.{0}
  π : T ⟶ sp ℚ
  sep : IsSeparated π
  chart : sp ℚ[X] ⟶ T
  op : IsOpenImmersion chart
  g : Y.G.X ⟶ T
  triangle : g ≫ π = Y.G.π
  agree : Y.G.base.ι ≫ g = spMap (atBase f) ≫ chart

attribute [local instance] Extension.op Extension.sep

namespace Extension
variable (P : Extension Y)

abbrev η : sp (E f) ⟶ P.T := spMap (param f) ≫ P.chart
abbrev curve := pullback P.g P.η
abbrev q : P.curve ⟶ Y.G.X := pullback.fst P.g P.η
abbrev p : P.curve ⟶ sp (E f) := pullback.snd P.g P.η

theorem parameter (tr : Transcendental ℚ f) :
    IsPullback (spMap (j f)) (spMap (scalar f)) (Y.G.base.ι ≫ P.g) P.η := by
  rw [P.agree]
  have sq := genericSquare tr
  have eq : spMap (j f) ≫ spMap (atBase f) ≫ P.chart = spMap (scalar f) ≫ P.η := by
    rw [← Category.assoc,sq.w,Category.assoc]
  refine ⟨⟨eq⟩,⟨PullbackCone.IsLimit.mk eq
    (fun s => sq.lift s.fst s.snd ((cancel_mono P.chart).mp ?_)) ?_ ?_ ?_⟩⟩
  · rw [Category.assoc,Category.assoc]
    exact s.condition
  · intro s
    exact sq.lift_fst _ _ _
  · intro s
    exact sq.lift_snd _ _ _
  · intro s m hm hn
    exact sq.hom_ext (hm.trans (sq.lift_fst _ _ _).symm) (hn.trans (sq.lift_snd _ _ _).symm)

variable (tr : Transcendental ℚ f)

def affine : sp (FibreRing f) ⟶ P.curve :=
  pullback.lift (spMap (j f) ≫ Y.G.base.ι) (spMap (scalar f))
    ((Category.assoc _ _ _).trans (P.parameter tr).w)

theorem affine_q : P.affine tr ≫ P.q = spMap (j f) ≫ Y.G.base.ι := pullback.lift_fst _ _ _
theorem affine_p : P.affine tr ≫ P.p = spMap (scalar f) := pullback.lift_snd _ _ _

theorem square : IsPullback (spMap (j f)) (P.affine tr) Y.G.base.ι P.q := by
  have sq : IsPullback (spMap (j f)) (P.affine tr ≫ P.p) (Y.G.base.ι ≫ P.g) P.η := by
    rw [P.affine_p]
    exact P.parameter tr
  exact sq.of_bot (P.affine_q tr).symm (IsPullback.of_hasPullback P.g P.η)

theorem opened : IsOpenImmersion (P.affine tr) :=
  IsOpenImmersion.of_isPullback (P.square tr) Y.G.base.openPlane

theorem properMap : IsProper P.g := by
  have : IsProper (P.g ≫ P.π) := P.triangle.symm ▸ Y.G.proper
  exact IsProper.of_comp P.g P.π

theorem proper : IsProper P.p := by
  let _ := P.properMap
  exact inferInstanceAs (IsProper (pullback.snd P.g P.η))

theorem image : Set.range (P.affine tr) = P.q ⁻¹' Set.range Y.G.base.ι := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨spMap (j f) z,congrArg (fun k : sp (FibreRing f) ⟶ Y.G.X => k z) (P.affine_q tr).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.G.base.ι) (g := P.q) y x hy
  exact ⟨(P.square tr).isoPullback.inv z,by
    rw [← Scheme.Hom.comp_apply,(P.square tr).isoPullback_inv_snd,hz]⟩

end Extension

abbrev delta (Y : Seat59.Fixed f) : Y.G.X.IdealSheafData :=
  Seat59.divisor Y.G.base f Y.r

theorem avoids (Y : Seat59.Fixed f) (z : sp (FibreRing f)) :
    Y.G.base.ι (spMap (j f) z) ∉ (delta Y).support := by
  intro h
  have mem := (Seat59.traceIff Y.G.base f Y.r _).mp h
  have den : f - (Y.r : R) ∈ S f :=
    memS.mpr ⟨Subalgebra.sub_mem _ (Algebra.self_mem_adjoin_singleton ℚ f)
      (Subalgebra.natCast_mem _ _),Y.genuine⟩
  let w : PrimeSpectrum (FibreRing f) := z
  exact w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem
    (show j f (f - (Y.r : R)) ∈ w.asIdeal from mem)
    (IsLocalization.map_units (FibreRing f) (⟨_,den⟩ : S f)))

namespace Extension
variable (P : Extension Y) (tr : Transcendental ℚ f)

theorem omitted :
    (Set.range (P.affine tr))ᶜ = P.q ⁻¹' ((delta Y).support : Set Y.G.X) := by
  ext x
  constructor
  · intro hx
    rw [P.image] at hx
    change P.q x ∈ ((Seat59.divisor Y.G.base f Y.r).support : Set Y.G.base.X)
    rw [Seat59.support]
    rintro ⟨z,_,hz⟩
    exact hx ⟨z,hz⟩
  · rintro h ⟨z,rfl⟩
    apply avoids Y z
    change P.q (P.affine tr z) ∈ (delta Y).support at h
    rw [← Scheme.Hom.comp_apply,P.affine_q] at h
    exact h

def marks : P.curve.IdealSheafData := ((delta Y).comap P.q).radical

theorem support :
    (P.marks.support : Set P.curve) = (Set.range (P.affine tr))ᶜ := by
  rw [P.omitted,marks,Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.support_comap]
  rfl

theorem reduced : P.marks.radical = P.marks := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,marks,
    Scheme.IdealSheafData.support_radical,Scheme.IdealSheafData.vanishingIdeal_support]

open scoped nonZeroDivisors

include tr
theorem flat : Flat P.q := by
  have := parameterFraction tr
  have : Flat (spMap (param f)) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (E f) ℚ[X]⁰))
  have : Flat P.η := Flat.comp _ _
  exact inferInstanceAs (Flat (pullback.fst P.g P.η))

theorem embedding : IsPreimmersion P.q := by
  have := parameterFraction tr
  have : IsPreimmersion (spMap (param f)) := IsPreimmersion.of_isLocalization ℚ[X]⁰
  have : IsPreimmersion P.η := IsPreimmersion.comp _ _
  exact inferInstanceAs (IsPreimmersion (pullback.fst P.g P.η))

theorem genericImage (x : P.curve) :
    P.g (P.q x) = P.chart (⊥ : PrimeSpectrum ℚ[X]) := by
  have bot (w : PrimeSpectrum (E f)) : PrimeSpectrum.comap (param f) w = ⊥ := by
    have hw : w = ⊥ := Subsingleton.elim _ _
    rw [hw]
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ ((RingHom.injective_iff_ker_eq_bot _).mpr (parameterKer tr).2)
  have eq : P.q ≫ P.g = P.p ≫ P.η := pullback.condition
  rw [← Scheme.Hom.comp_apply,eq]
  exact congrArg P.chart (bot (P.p x))

/-- Dominance is expressed as actual coverage of the affine chart.
Properness makes the image of a closed component closed. -/
def dominates (H : Set Y.G.X) : Prop := Set.range P.chart ⊆ P.g '' H

theorem dominant_iff {H : Set Y.G.X} (h : IsClosed H) :
    P.dominates H ↔ (P.q ⁻¹' H).Nonempty := by
  constructor
  · intro hH
    let z : sp (E f) := (⊥ : PrimeSpectrum (E f))
    obtain ⟨u,hu,e⟩ := hH (Set.mem_range_self (spMap (param f) z))
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := P.g) (g := P.η) u z e
    exact ⟨w,show (pullback.fst P.g P.η) w ∈ H by rwa [hw]⟩
  rintro ⟨x,hx⟩
  let _ := P.properMap
  have closed := (P.g.isClosedMap _ h).preimage P.chart.continuous
  have gp : IsGenericPoint (⊥ : PrimeSpectrum ℚ[X]) Set.univ := by
    rw [isGenericPoint_def,PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,
      PrimeSpectrum.zeroLocus_bot]
  rintro _ ⟨y,rfl⟩
  exact (gp.mem_closed_set_iff closed).mp ⟨P.q x,hx,P.genericImage tr x⟩ (Set.mem_univ y)

theorem vertical {H : Set Y.G.X} (h : IsClosed H) (hv : ¬P.dominates H) :
    P.q ⁻¹' H = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt (P.dominant_iff tr h).mpr hv)

def horizontal : Set Y.G.X :=
  {x | ∃ H ∈ irreducibleComponents ↥(delta Y).support,
    P.dominates (Subtype.val '' H) ∧ x ∈ Subtype.val '' H}

theorem horizontal_support :
    (P.marks.support : Set P.curve) = P.q ⁻¹' P.horizontal := by
  rw [P.support tr,P.omitted tr]
  ext x
  constructor
  · intro hx
    let y : ↥(delta Y).support := ⟨P.q x,hx⟩
    have mem : P.q x ∈ Subtype.val '' irreducibleComponent y :=
      ⟨y,mem_irreducibleComponent,rfl⟩
    have closed := (delta Y).support.isClosed.isClosedMap_subtype_val _
      (isClosed_irreducibleComponent (x := y))
    exact ⟨_,irreducibleComponent_mem_irreducibleComponents y,
      (P.dominant_iff tr closed).mpr ⟨x,mem⟩,mem⟩
  rintro ⟨_,_,_,z,_,hz⟩
  exact show P.q x ∈ (delta Y).support by rw [← hz]; exact z.property

/-- On a base-changed localization every local ring is unchanged. -/
theorem stalkBijective (x : P.curve) :
    Function.Bijective (P.q.stalkMap x).hom := by
  let _ := P.flat tr
  let _ := P.embedding tr
  let u := (P.q.stalkMap x).hom
  let _ := u.toAlgebra
  have : Module.Flat (O (P.q x)) (O x) := Flat.stalkMap P.q x
  have : IsLocalHom (algebraMap (O (P.q x)) (O x)) :=
    inferInstanceAs (IsLocalHom (P.q.stalkMap x).hom)
  have : Module.FaithfullyFlat (O (P.q x)) (O x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨RingHom.FaithfullyFlat.injective (f := u) this,
    SurjectiveOnStalks.stalkMap_surjective P.q x⟩

def localIso (tr : Transcendental ℚ f) (x : P.curve) : O (P.q x) ≃+* O x :=
  RingEquiv.ofBijective (P.q.stalkMap x).hom (P.stalkBijective tr x)

omit tr in
theorem fromParameters {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {I : Ideal A} (hI : Crossing I) : IsRegularLocalRing A := by
  obtain ⟨ι,h,z,i,m,d,_⟩ := hI
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [m,d]
  have e := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_range z)
  rw [Set.ncard_range_of_injective i] at e
  exact_mod_cast e

omit tr in
theorem regularSurface (Y : Seat59.Fixed f) (y : Y.G.X) :
    IsRegularLocalRing (O y) := by
  let _ := Y.G.proper
  have : IsLocallyNoetherian Y.G.X := LocallyOfFiniteType.isLocallyNoetherian Y.G.π
  exact fromParameters (Y.C.crossing y)

theorem regular (x : P.curve) : IsRegularLocalRing (O x) := by
  have := regularSurface Y (P.q x)
  exact IsRegularLocalRing.of_ringEquiv (P.localIso tr x)

/-- The generic point of the surface lifts, and its lift specializes to
every point. Flatness supplies the lift, preimmersion its uniqueness. -/
theorem integral : AlgebraicGeometry.IsIntegral P.curve := by
  let _ := Y.G.integral
  let _ := P.flat tr
  let _ := P.embedding tr
  have : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f)
    (toField_injective f)
  let z := P.affine tr (⊥ : PrimeSpectrum (FibreRing f))
  obtain ⟨w,_,hw⟩ := Flat.generalizingMap P.q (genericPoint_specializes (P.q z))
  have spec : IsGenericPoint w Set.univ := by
    apply isGenericPoint_def.mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨v,hv,e⟩ := Flat.generalizingMap P.q (genericPoint_specializes (P.q x))
    have eq := P.q.isEmbedding.injective (e.trans hw.symm)
    exact eq ▸ hv.mem_closure
  have (x : P.curve) : _root_.IsReduced (O x) := by
    have := Function.Injective.isDomain (P.localIso tr x).symm (P.localIso tr x).symm.injective
    infer_instance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨(irreducibleSpace_def _).mpr spec.isIrreducible,isReduced_of_isReduced_stalk _⟩

theorem dense : DenseRange (P.affine tr) := by
  have := P.integral tr
  have := P.opened tr
  have : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f) (toField_injective f)
  exact (P.affine tr).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

open TopologicalSpace

/-- The proper image of a closed point would be closed in the chart. -/
theorem notClosed (x : P.curve) : ¬IsClosed ({P.q x} : Set Y.G.X) := by
  intro h
  have := P.properMap
  have c := P.g.isClosedMap _ h
  rw [Set.image_singleton,P.genericImage tr] at c
  have e := c.preimage P.chart.continuous
  have pre : P.chart ⁻¹' {P.chart (⊥ : PrimeSpectrum ℚ[X])} = {(⊥ : PrimeSpectrum ℚ[X])} := by
    ext y
    exact P.chart.isOpenEmbedding.injective.eq_iff
  rw [pre] at e
  change IsClosed ({⊥} : Set (PrimeSpectrum ℚ[X])) at e
  have all := e.closure_eq
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot] at all
  obtain ⟨I,n,m⟩ := Ring.not_isField_iff_exists_prime.mp (Polynomial.not_isField ℚ)
  have eq : (⟨I,m⟩ : PrimeSpectrum ℚ[X]) ∈ ({⊥} : Set (PrimeSpectrum ℚ[X])) :=
    by rw [← all]; trivial
  exact n (congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp eq))

omit tr in
theorem shortChain {X : Type} [TopologicalSpace X] (dim : topologicalKrullDim X = 2)
    {a b c d : IrreducibleCloseds X} (ab : a < b) (bc : b < c) (cd : c < d) : False := by
  have h : (3 : ℕ∞) ≤ Order.height d := by
    have z : (0 : ℕ∞) ≤ Order.height a := bot_le
    have one := (add_le_add_left z 1).trans (Order.height_add_one_le ab)
    have two := (add_le_add_left one 1).trans (Order.height_add_one_le bc)
    have u := (add_le_add_left two 1).trans (Order.height_add_one_le cd)
    norm_num at u
    exact u
  have up : (Order.height d : WithBot ℕ∞) ≤ 2 := (Order.height_le_krullDim d).trans dim.le
  have dn : (3 : WithBot ℕ∞) ≤ (Order.height d : WithBot ℕ∞) := WithBot.coe_le_coe.mpr h
  exact (by decide : ¬(3 : WithBot ℕ∞) ≤ 2) (dn.trans up)

/-- Any three-term chain would have a further specialization on X. -/
theorem atMostOne : topologicalKrullDim P.curve ≤ 1 := by
  have := P.embedding tr
  apply Order.krullDim_le_one_iff.mpr
  intro b
  by_contra! h
  obtain ⟨a,ab⟩ := not_isMin_iff.mp h.1
  obtain ⟨c,bc⟩ := not_isMax_iff.mp h.2
  let m := IrreducibleCloseds.map P.q P.q.continuous
  have strict : StrictMono m := IrreducibleCloseds.map_strictMono_of_isInducing
    P.q.isEmbedding.isInducing
  obtain ⟨x,hx⟩ := a.isIrreducible.nonempty
  have inA : P.q x ∈ m a := subset_closure (Set.mem_image_of_mem P.q hx)
  have ne : ¬closure ({P.q x} : Set Y.G.X) ⊆ {P.q x} := fun le =>
    P.notClosed tr x ((le.antisymm subset_closure) ▸ isClosed_closure)
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp ne
  let d : IrreducibleCloseds Y.G.X := ⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩
  have lt : d < m a := by
    have le : closure {P.q x} ⊆ (m a : Set Y.G.X) :=
      closure_minimal (Set.singleton_subset_iff.mpr inA) (m a).isClosed
    apply lt_of_le_not_ge (show d ≤ m a from
      closure_minimal (Set.singleton_subset_iff.mpr (le hz)) (m a).isClosed)
    intro back
    exact nz (Set.mem_singleton_iff.mpr ((specializes_iff_mem_closure.mpr (back inA)).antisymm
      (specializes_iff_mem_closure.mpr hz)).eq)
  exact shortChain Y.C.dim lt (strict ab) (strict bc)

omit tr in
theorem compact : CompactSpace P.curve := by
  have := P.proper
  exact QuasiCompact.compactSpace_of_compactSpace P.p

theorem small (H : IrreducibleCloseds P.curve)
    (inside : (H : Set P.curve) ⊆ P.marks.support) :
    ∃ x, (H : Set P.curve) = {x} := by
  have := P.compact
  have := P.integral tr
  have : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f) (toField_injective f)
  let z := P.affine tr (⊥ : PrimeSpectrum (FibreRing f))
  have out : z ∉ P.marks.support := by
    change z ∉ (P.marks.support : Set P.curve)
    rw [P.support tr]
    exact fun e => e ⟨_,rfl⟩
  let whole : IrreducibleCloseds P.curve :=
    ⟨Set.univ,(irreducibleSpace_def _).mp inferInstance,isClosed_univ⟩
  have mn : IsMin H := (Order.krullDim_le_one_iff.mp (P.atMostOne tr) H).resolve_right
    fun mx => out (inside (mx (show H ≤ whole from Set.subset_univ _) (Set.mem_univ z)))
  obtain ⟨x,hx,c⟩ := H.isClosed.exists_closed_singleton H.isIrreducible.nonempty
  let point : IrreducibleCloseds P.curve := ⟨{x},isIrreducible_singleton,c⟩
  have le : point ≤ H := Set.singleton_subset_iff.mpr hx
  exact ⟨x,congrArg SetLike.coe (le_antisymm (mn le) le)⟩

theorem closed (x : P.curve) (hx : x ∈ P.marks.support) :
    IsClosed ({x} : Set P.curve) := by
  let H : IrreducibleCloseds P.curve :=
    ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  obtain ⟨y,e⟩ := P.small tr H (closure_minimal (Set.singleton_subset_iff.mpr hx)
    P.marks.support.isClosed)
  have eq : x = y := Set.mem_singleton_iff.mp (e ▸
    (show x ∈ (H : Set P.curve) from subset_closure (Set.mem_singleton x)))
  rw [eq,← e]
  exact H.isClosed

theorem finite : (P.marks.support : Set P.curve).Finite := by
  let _ := P.proper
  have := P.compact
  have := (isNoetherian_iff P.curve).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian P.p,inferInstance⟩
  let M := ↥P.marks.support
  let v : M → P.curve := Subtype.val
  have : NoetherianSpace P.curve := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : NoetherianSpace M := Topology.IsInducing.subtypeVal.noetherianSpace
  have fin : (irreducibleComponents M).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have each (H : Set M) (hH : H ∈ irreducibleComponents M) : (v '' H).Finite := by
    have c := P.marks.support.isClosed.isClosedMap_subtype_val H
      (isClosed_of_mem_irreducibleComponents H hH)
    let J : IrreducibleCloseds P.curve := ⟨v '' H,hH.1.image v continuous_subtype_val.continuousOn,c⟩
    obtain ⟨x,e⟩ := P.small tr J (by rintro _ ⟨z,_,rfl⟩; exact z.property)
    change (J : Set P.curve).Finite
    rw [e]
    exact Set.finite_singleton x
  apply (fin.biUnion each).subset
  intro x hx
  let z : M := ⟨x,hx⟩
  exact Set.mem_iUnion₂.mpr ⟨_,irreducibleComponent_mem_irreducibleComponents z,
    z,mem_irreducibleComponent,rfl⟩

abbrev residueMap (x : P.curve) : E f →+* P.curve.residueField x :=
  (Spec.preimage (P.curve.fromSpecResidueField x ≫ P.p)).hom

theorem finiteResidue (x : P.curve) (hx : x ∈ P.marks.support) :
    (P.residueMap x).Finite := by
  have := P.proper
  have := LocallyOfFiniteType.jacobsonSpace P.p
  have := isClosed_singleton_iff_locallyOfFiniteType.mp (P.closed tr x hx)
  have e : IsFinite (P.curve.fromSpecResidueField x ≫ P.p) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  apply (IsFinite.SpecMap_iff (Spec.preimage (P.curve.fromSpecResidueField x ≫ P.p))).mp
  rwa [Spec.map_preimage]

theorem residueSplits (x : P.curve) (hx : x ∈ P.marks.support) :
    letI := (P.residueMap x).toAlgebra
    let L := (P.curve.residueField x : Type)
    Module.Finite (E f) L ∧ Algebra.IsSeparable (E f) L ∧
    Nat.card (L →ₐ[E f] AlgebraicClosure (E f)) = Module.finrank (E f) L := by
  let _ := (P.residueMap x).toAlgebra
  have fin : Module.Finite (E f) (P.curve.residueField x) := P.finiteResidue tr x hx
  exact ⟨fin,inferInstance,(Nat.card_eq_fintype_card.trans
    (AlgHom.card (E f) (P.curve.residueField x) (AlgebraicClosure (E f))))⟩

/-- A line seeing a nonconstant restriction contributes a nonzero prime,
by the transcendence degree obstruction to embedding the plane in a line. -/
theorem nonzeroPrime : ∃ I : Ideal (FibreRing f), I ≠ ⊥ ∧ I.IsPrime := by
  have nc : ∀ c, f ≠ MvPolynomial.C c := fun c h => tr (h.symm ▸
    (isAlgebraic_algebraMap (R := ℚ) (A := R) c))
  obtain ⟨l,hl⟩ := lineTest nc
  have hn : l f ≠ 0 := fun e => by simp [e] at hl
  have tv := Polynomial.transcendental (l f) hl.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hn))
  let u := (algebraMap ℚ[X] R27Pencil59.T).comp l.toRingHom
  have good (y : S f) : IsUnit (u y.val) := by
    obtain ⟨m,n⟩ := memS.mp y.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at m
    obtain ⟨b,hb⟩ := m
    change aeval f b = y.val at hb
    apply isUnit_iff_ne_zero.mpr
    intro h
    have zero : l y.val = 0 := RatFunc.algebraMap_injective ℚ
      (h.trans (map_zero (algebraMap ℚ[X] R27Pencil59.T)).symm)
    have e : b = 0 := transcendental_iff_injective.mp tv (by
      rw [aeval_algHom_apply,hb,zero,map_zero])
    exact n (by rw [← hb,e,map_zero])
  let v : FibreRing f →+* R27Pencil59.T := IsLocalization.lift good
  refine ⟨RingHom.ker v,?_,RingHom.ker_isPrime v⟩
  intro e
  have hv := (RingHom.injective_iff_ker_eq_bot v).mpr e
  have inj : Function.Injective l := by
    intro x y eq
    apply j_injective f
    apply hv
    have ev (z : R) : v (j f z) = algebraMap ℚ[X] R27Pencil59.T (l z) := IsLocalization.lift_eq good z
    rw [ev,ev,eq]
  have h := ((MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map
    (f := l) inj.injOn).cardinalMk_le_trdeg
  rw [Cardinal.mk_fin,Polynomial.trdeg_of_isDomain] at h
  norm_num at h

theorem dimension : topologicalKrullDim P.curve = 1 := by
  apply le_antisymm (P.atMostOne tr)
  have : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f) (toField_injective f)
  have := P.opened tr
  obtain ⟨I,n,m⟩ := nonzeroPrime tr
  let Z := PrimeSpectrum (FibreRing f)
  let x : Z := ⟨I,m⟩
  let d : IrreducibleCloseds Z :=
    ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  let whole : IrreducibleCloseds Z :=
    ⟨Set.univ,(irreducibleSpace_def _).mp inferInstance,isClosed_univ⟩
  have lt : d < whole := by
    apply lt_of_le_not_ge (Set.subset_univ _)
    intro h
    have bot : (⊥ : PrimeSpectrum (FibreRing f)) ∈ closure {x} := h (Set.mem_univ _)
    rw [PrimeSpectrum.closure_singleton] at bot
    exact n (le_antisymm (show I ≤ ⊥ from bot) bot_le)
  exact (Order.one_le_krullDim_iff.mpr ⟨_,_,lt⟩).trans
    (P.affine tr).isOpenEmbedding.isInducing.topologicalKrullDim_le

theorem smoothDense :
    letI := P.proper
    Dense (P.p.smoothLocus : Set P.curve) := by
  have := P.proper
  have := P.integral tr
  exact Scheme.Hom.dense_smoothLocus_of_perfectField P.p

theorem punctured : (P.marks.support : Set P.curve).Nonempty := by
  by_contra h
  rw [P.support tr] at h
  have sur : Surjective (P.affine tr) :=
    ⟨fun x => by_contra fun hx => h ⟨x,hx⟩⟩
  have iso := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨P.opened tr,sur⟩
  have := P.proper
  have pr : IsProper (spMap (scalar f)) := by rw [← P.affine_p tr]; infer_instance
  have fin : IsFinite (spMap (scalar f)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨pr,inferInstance⟩
  have : Module.Finite (E f) (FibreRing f) := (IsFinite.SpecMap_iff _).mp fin
  have : IsArtinianRing (FibreRing f) := isArtinian_of_tower (E f) inferInstance
  have : IsDomain (FibreRing f) := Function.Injective.isDomain (toField f) (toField_injective f)
  exact (Ring.not_isField_iff_exists_prime.mpr (nonzeroPrime tr))
    (IsArtinianRing.isField_of_isDomain _)

omit tr in
/-- Actual geometric points with their maps to the fixed curve. -/
def point (x : P.curve) (σ : (P.curve.residueField x : Type) →+* AlgebraicClosure (E f)) :
    sp (AlgebraicClosure (E f)) ⟶ P.curve :=
  Spec.map (CommRingCat.ofHom σ) ≫ P.curve.fromSpecResidueField x

omit tr in
theorem pointOver (x : P.curve) :
    letI := (P.residueMap x).toAlgebra
    ∀ σ : (P.curve.residueField x : Type) →ₐ[E f] AlgebraicClosure (E f),
    P.point x σ.toRingHom ≫ P.p = spMap (algebraMap (E f) (AlgebraicClosure (E f))) := by
  let _ := (P.residueMap x).toAlgebra
  intro σ
  have e : σ.toRingHom.comp (P.residueMap x) = algebraMap (E f) (AlgebraicClosure (E f)) :=
    RingHom.ext fun b => σ.commutes b
  rw [point,Category.assoc,spMap,← e,CommRingCat.ofHom_comp,Spec.map_comp]
  exact congrArg (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ ·)
    (Spec.map_preimage _).symm

omit tr in
theorem pointDistinct (x y : P.curve)
    (σ : (P.curve.residueField x : Type) →+* AlgebraicClosure (E f))
    (τ : (P.curve.residueField y : Type) →+* AlgebraicClosure (E f))
    (eq : P.point x σ = P.point y τ) : x = y ∧ HEq σ τ := by
  have h := congrArg (fun k : sp (AlgebraicClosure (E f)) ⟶ P.curve =>
    k (⊥ : PrimeSpectrum (AlgebraicClosure (E f)))) eq
  let w : sp (AlgebraicClosure (E f)) := (⊥ : PrimeSpectrum (AlgebraicClosure (E f)))
  have t : x = y := (Scheme.fromSpecResidueField_apply x (Spec.map (CommRingCat.ofHom σ) w)).symm.trans
    (h.trans (Scheme.fromSpecResidueField_apply y (Spec.map (CommRingCat.ofHom τ) w)))
  subst y
  have m := (cancel_mono (P.curve.fromSpecResidueField x)).mp eq
  exact ⟨rfl,heq_of_eq (congrArg CommRingCat.Hom.hom (Spec.map_injective m))⟩

omit tr in
theorem exhaust (u : sp (AlgebraicClosure (E f)) ⟶ P.curve)
    (hu : u ≫ P.p = spMap (algebraMap (E f) (AlgebraicClosure (E f))))
    (outside : u (⊥ : PrimeSpectrum (AlgebraicClosure (E f))) ∈ P.marks.support) :
    ∃ x ∈ P.marks.support, letI := (P.residueMap x).toAlgebra
      ∃ σ : (P.curve.residueField x : Type) →ₐ[E f] AlgebraicClosure (E f),
        P.point x σ.toRingHom = u := by
  obtain ⟨⟨x,s⟩,e⟩ := (Scheme.SpecToEquivOfField (AlgebraicClosure (E f)) P.curve).symm.surjective u
  rw [Scheme.SpecToEquivOfField_symm_apply] at e
  change Spec.map s ≫ P.curve.fromSpecResidueField x = u at e
  let w : sp (AlgebraicClosure (E f)) := (⊥ : PrimeSpectrum (AlgebraicClosure (E f)))
  have eq : u w = x := (congrArg (fun k : sp (AlgebraicClosure (E f)) ⟶ P.curve => k w)
    e.symm).trans (Scheme.fromSpecResidueField_apply x (Spec.map s w))
  refine ⟨x,eq ▸ (show u w ∈ P.marks.support from outside),?_⟩
  let _ := (P.residueMap x).toAlgebra
  have base : Spec.preimage (P.curve.fromSpecResidueField x ≫ P.p) ≫ s =
      CommRingCat.ofHom (algebraMap (E f) (AlgebraicClosure (E f))) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,e]
    exact hu
  have act : s.hom.comp (P.residueMap x) = algebraMap (E f) (AlgebraicClosure (E f)) :=
    congrArg CommRingCat.Hom.hom base
  exact ⟨{ s.hom with commutes' := fun c => DFunLike.congr_fun act c },e⟩

omit tr in
/-- Exact formal comparison still needed at the closed points. -/
theorem smoothTest : Smooth P.p ↔ ∀ x : P.curve, IsClosed ({x} : Set P.curve) →
    (P.p.stalkMap x).hom.FormallySmooth := by
  have := P.proper
  have := P.compact
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  constructor
  · intro h x _
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [h]
    trivial
  intro good
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro z
  by_contra hz
  obtain ⟨x,hx,c⟩ := P.p.smoothLocus.isOpen.isClosed_compl.exists_closed_singleton ⟨z,hz⟩
  exact hx (Scheme.Hom.mem_smoothLocus.mpr (good x c))

end Extension

/-- The comparison handed to both residual problems. -/
def Compared (P : Extension Y) (tr : Transcendental ℚ f) : Prop :=
    IsProper P.p ∧ AlgebraicGeometry.IsIntegral P.curve ∧ topologicalKrullDim P.curve = 1 ∧
    (∀ x : P.curve, IsRegularLocalRing (O x)) ∧
    IsOpenImmersion (P.affine tr) ∧ DenseRange (P.affine tr) ∧
    IsPullback (spMap (j f)) (P.affine tr) Y.G.base.ι P.q ∧
    P.affine tr ≫ P.p = spMap (scalar f) ∧
    P.marks.radical = P.marks ∧
    (P.marks.support : Set P.curve) = (Set.range (P.affine tr))ᶜ ∧
    (P.marks.support : Set P.curve) = P.q ⁻¹' P.horizontal ∧
    (P.marks.support : Set P.curve).Finite ∧ (P.marks.support : Set P.curve).Nonempty

theorem marked (P : Extension Y) (tr : Transcendental ℚ f) : Compared P tr :=
  ⟨P.proper,P.integral tr,P.dimension tr,P.regular tr,P.opened tr,P.dense tr,P.square tr,
    P.affine_p tr,P.reduced,P.support tr,P.horizontal_support tr,P.finite tr,P.punctured tr⟩

/-- Unique two-factor support. A split pair still needs its own arithmetic
exclusion on the cone. No whole-plane bound is part of this test. -/
def Two (f : R) : Prop :=
  (∃ b : AlgebraicClosure ℚ, doubleSupport f b 1 1 ∧
    ∀ a : AlgebraicClosure ℚ, doubleSupport f a 1 1 → a = b) ∧
  ¬ ∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w 1 1 ∧
    Prime (extend (AlgebraicClosure ℚ) v) ∧ Prime (extend (AlgebraicClosure ℚ) w) ∧
    ¬Associated (extend (AlgebraicClosure ℚ) v) (extend (AlgebraicClosure ℚ) w)

theorem exchanged (reg : Regular f) (h : Two f) : Exchange f 1 := by
  obtain ⟨⟨b,p,u⟩,no⟩ := h
  exact ((supportDescent reg.1 (by decide) (by decide) p u).resolve_left no).2

def SectorMaps (U : Seat59.Sectors) :=
  ∀ s t f hst hd hi hu ns arc, Extension (U s t f hst hd hi hu ns arc).fix

def PlaneMaps (V : Seat59.Planes) :=
  ∀ cap f hf ns ng np nb nm, Extension (V cap f hf ns ng np nb nm).fix

def Sections (Y : Seat59.Fixed f) : Prop :=
  RestrictionData Y.adj ∨ IndependentRatios Y.adj

def OnSectors {U : Seat59.Sectors} (A : SectorMaps U) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let Y := (U s t f hst hd hi hu ns arc).fix
    let P := A s t f hst hd hi hu ns arc
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Sections Y ∨ Two f

def OnPlanes {V : Seat59.Planes} (B : PlaneMaps V) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let Y := (V cap f hf ns ng np nb nm).fix
    let P := B cap f hf ns ng np nb nm
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) →
    (∀ h : Y.big, Area58.LogFrame (Y.surface h) → ∀ G, Area58.reach G → Faces59.ChartData f G) ∧
    (¬Y.big → (Sections Y ∨ Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f)) ∨
      (∃ v, Coordinate v f) ∨ FromLaurent f) ∨ Saving f)

theorem sectors {U : Seat59.Sectors} (A : SectorMaps U) (work : OnSectors A) :
    Germs60.SectorCases U := by
  intro s t f hst hd hi hu ns arc Y closed
  have reg := domainRegular f _ ns
  have h := work s t f hst hd hi hu ns arc closed (geometric reg)
    (marked (A s t f hst hd hi hu ns arc) (nonconstant reg.1))
  exact h.imp (fun z => Or.imp_left (restrictCross Y.adj reg) z) (exchanged reg)

theorem planes {V : Seat59.Planes} (B : PlaneMaps V) (work : OnPlanes B) :
    Germs60.PlaneWork V := by
  intro cap f hf ns ng np nb nm Y closed
  have reg := domainRegular f _ ns
  obtain ⟨charts,alt⟩ := work cap f hf ns ng np nb nm closed (geometric reg)
    (marked (B cap f hf ns ng np nb nm) (nonconstant reg.1))
  refine ⟨charts,fun no => (alt no).imp_left fun h => casesToPlane reg (M := Y.area) ?_⟩
  exact h.imp_left (fun sec => ⟨Y.adj,sec⟩)

theorem application (tv : TVSpec) (U : Seat59.Sectors) (A : SectorMaps U) (sector : OnSectors A)
    (V : Seat59.Planes) (B : PlaneMaps V) (plane : OnPlanes B) : PolynomialValues.Statement :=
  Germs60.row27 tv U (sectors A sector) V (planes B plane)

end R27Marked61
end
