import SharpMordellConjecture
import AbcInequalityRationals
import Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc
import DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional
import DirectArrow_W12_AllDiscToForms_RemainingPairs

/-!
# The marked projective line in the sharp Mordell and rational abc archives

The scheme is `Proj F[X₀,X₁]`. Its two affine charts give a smooth, proper,
geometrically integral morphism of relative dimension one and archive genus zero.
The marks `0, a, c` and infinity extend disjointly away from the primes dividing
`a*b*c`. On primitive triples the archive disc height is exactly `Real.log c`.

`explicit_pairs_one_six` proves the two forms bounds on every split of the explicit
line. `pair1_disc_of_genusZero` and `pair6_of_genusZero` state the remaining
classification hypothesis for arbitrary archive genus-zero curves.

`abc_of_sharpMordell` gives the rational consequence at the line-height constant.
`literal_iff_finite_decisions` expresses the prescribed tower as one finite
integer test per exponent under the sharp Mordell premise.
-/

/-! ## The homogeneous projective line over a commutative ring -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace SharpMordellP1

attribute [local instance] MvPolynomial.gradedAlgebra
abbrev grading (R : Type) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
abbrev coord (R : Type) [CommRing R] (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i
abbrev chartRing (R : Type) [CommRing R] (i : Fin 2) := Away (grading R) (coord R i)
variable (R : Type) [CommRing R]

theorem coord_mem (i : Fin 2) : coord R i ∈ grading R 1 := MvPolynomial.isHomogeneous_X R i

theorem degreeZero_bijective : Function.Bijective (algebraMap R (grading R 0)) := by
  constructor
  · intro x y h
    exact MvPolynomial.C_injective (σ := Fin 2) R (congrArg Subtype.val h)
  · rintro ⟨p,h⟩
    change p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 0 at h
    rw [MvPolynomial.homogeneousSubmodule_zero,Submodule.mem_one] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩

theorem coords_generate : Algebra.adjoin (grading R 0) (Set.range (coord R)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (algebraMap R (grading R 0) a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)

def constants (i : Fin 2) : R →+* chartRing R i :=
  (fromZeroRingHom (grading R) _).comp (algebraMap R (grading R 0))

/-- The affine coordinate on D₊(Xᵢ) is Xᵢ₊₁/Xᵢ. -/
def ratio (i : Fin 2) : chartRing R i :=
  Away.mk (grading R) (coord_mem R i) 1 (coord R (i+1)) (by simpa using coord_mem R (i+1))

def polToChart (i : Fin 2) : Polynomial R →+* chartRing R i :=
  Polynomial.eval₂RingHom (constants R i) (ratio R i)

private def specialize (i : Fin 2) : MvPolynomial (Fin 2) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j=i then 1 else Polynomial.X)

private theorem specialize_coord (i : Fin 2) : specialize R i (coord R i) = 1 := by
  simp [specialize, coord]

def chartToPol (i : Fin 2) : chartRing R i →+* Polynomial R :=
  (Localization.awayLift (specialize R i) _ (by rw [specialize_coord]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (coord R i)))

theorem chartToPol_constants (i : Fin 2) (a : R) :
    chartToPol R i (constants R i a) = Polynomial.C a := by
  let un : IsUnit (specialize R i (coord R i)) := by rw [specialize_coord]; exact isUnit_one
  change Localization.awayLift (specialize R i) (coord R i) un (algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C a)) = _
  rw [Localization.awayLift, IsLocalization.Away.lift_eq]
  simp [specialize]

theorem chartToPol_ratio (i : Fin 2) : chartToPol R i (ratio R i) = Polynomial.X := by
  have h : i + 1 ≠ i := by fin_cases i <;> decide
  have hu : specialize R i (coord R i) * 1 = 1 := by rw [specialize_coord, mul_one]
  simp only [chartToPol, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, ratio, Away.val_mk]
  rw [Localization.awayLift_mk (specialize R i) (coord R i) _ 1 hu]
  simp [specialize, coord, h]

theorem chart_leftInverse (i : Fin 2) : (chartToPol R i).comp (polToChart R i) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro a
    simpa [polToChart] using chartToPol_constants R i a
  · simpa [polToChart] using chartToPol_ratio R i

theorem polToChart_surjective (i : Fin 2) : Function.Surjective (polToChart R i) := by
  let S : Subalgebra (grading R 0) (chartRing R i) :=
    { (polToChart R i).range with
      algebraMap_mem' := by
        intro a
        obtain ⟨r,rfl⟩ := (degreeZero_bijective R).2 a
        exact ⟨Polynomial.C r, by change polToChart R i _ = constants R i r; simp [polToChart]⟩ }
  have top : ⊤ ≤ S := by
    rw [← Away.adjoin_mk_prod_pow_eq_top (coord_mem R i) (Fin 2) (coord R) (coords_generate R)
      (fun _ => 1) (coord_mem R)]
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨(a : ℕ), (exps : Fin 2 → ℕ), (ha : ∑ j, exps j • (1 : ℕ) = a • 1), _, rfl⟩
    refine ⟨Polynomial.X ^ exps (i+1), ?_⟩
    rw [map_pow]
    change ((polToChart R i) Polynomial.X) ^ _ = _
    rw [show polToChart R i Polynomial.X = ratio R i by simp [polToChart]]
    apply val_injective
    rw [val_pow, ratio, Away.val_mk, Away.val_mk, Localization.mk_pow,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one, Fin.prod_univ_two]
    simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at ha
    rw [← ha, pow_add]
    fin_cases i <;> simp <;> ring
  exact fun x => top (show x ∈ (⊤ : Subalgebra (grading R 0) (chartRing R i)) from trivial)

/-- Both standard affine charts of the homogeneous projective line, over any commutative ring. -/
def chartEquiv (i : Fin 2) : Polynomial R ≃+* chartRing R i :=
  RingEquiv.ofBijective _ ⟨(show Function.LeftInverse (chartToPol R i) (polToChart R i) from
    fun p => RingHom.congr_fun (chart_leftInverse R i) p).injective, polToChart_surjective R i⟩

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped AlgebraicGeometry

namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R]
abbrev line := Proj (grading R)

def hom : line R ⟶ Spec (.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (grading R 0)))

instance proper : IsProper (hom R) := by
  let _ : SMul R (grading R 0) := (inferInstance : Algebra R (grading R 0)).toSMul
  let _ : IsScalarTower R (grading R 0) (MvPolynomial (Fin 2) R) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra.FiniteType (grading R 0) (MvPolynomial (Fin 2) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsIso (CommRingCat.ofHom (algebraMap R (grading R 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (degreeZero_bijective R)
  unfold hom
  infer_instance

private theorem dehom_bijective (i : Fin 2) : Function.Bijective (chartToPol R i) := by
  have e (p : Polynomial R) : chartToPol R i (polToChart R i p) = p :=
    RingHom.congr_fun (chart_leftInverse R i) p
  constructor
  · intro x y h
    obtain ⟨p, rfl⟩ := polToChart_surjective R i x
    obtain ⟨q, rfl⟩ := polToChart_surjective R i y
    rw [e,e] at h
    rw [h]
  · exact fun p => ⟨_, e p⟩

instance (i : Fin 2) : IsIso (CommRingCat.ofHom (chartToPol R i)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (dehom_bijective R i)

def chart (i : Fin 2) : Spec (.of (Polynomial R)) ⟶ line R :=
  Spec.map (CommRingCat.ofHom (chartToPol R i)) ≫ Proj.awayι (grading R) _ (coord_mem R i) (by decide)

instance (i : Fin 2) : IsOpenImmersion (chart R i) := by unfold chart; infer_instance

@[reassoc] theorem chart_over (i : Fin 2) :
    chart R i ≫ hom R = Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  simp only [chart, hom, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact chartToPol_constants R i r

theorem chart_range (i : Fin 2) : (chart R i).opensRange = Proj.basicOpen (grading R) (coord R i) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

theorem charts_cover : ⨆ i, (chart R i).opensRange = ⊤ := by
  simp_rw [chart_range]
  exact Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1,coord_mem R i⟩) (coords_generate R)

def charts : (line R).AffineOpenCover where
  I₀ := Fin 2
  X _ := .of (Polynomial R)
  f := chart R
  idx x := (TopologicalSpace.Opens.mem_iSup.mp ((charts_cover R).ge (Set.mem_univ x))).choose
  covers x := (TopologicalSpace.Opens.mem_iSup.mp ((charts_cover R).ge (Set.mem_univ x))).choose_spec

def affineIso : 𝔸(Unit; Spec (.of R)) ≅ Spec (.of (Polynomial R)) :=
  AffineSpace.SpecIso Unit (.of R) ≪≫ Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingEquiv.toCommRingCatIso.op

theorem affineIso_over : (affineIso R).inv ≫ 𝔸(Unit; Spec (.of R)) ↘ Spec (.of R) =
    Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  rw [affineIso, Iso.trans_inv, Category.assoc, AffineSpace.SpecIso_inv_over]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (MvPolynomial.uniqueAlgEquiv R Unit).commutes r

instance smooth : SmoothOfRelativeDimension 1 (hom R) := by
  let _ : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) := HasRingHomProperty.instIsZariskiLocalAtSource
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) (charts R).openCover).mpr
  intro i
  change Fin 2 at i
  change SmoothOfRelativeDimension 1 (chart R i ≫ _)
  rw [chart_over]
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (IsPullback.of_horiz_isIso (CommSq.mk (by simpa using affineIso_over R) :
      CommSq (affineIso R).inv (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) (𝔸(Unit; Spec (.of R)) ↘ Spec (.of R)) (𝟙 _)))
    (AffineSpace.smoothOfRelativeDimension_of_card_eq _ (by simp))

instance polyGeometricallyIntegral : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (IsPullback.of_horiz_isIso (CommSq.mk (by simpa using affineIso_over R) :
      CommSq (affineIso R).inv (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) (𝔸(Unit; Spec (.of R)) ↘ Spec (.of R)) (𝟙 _)))
    (GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _)

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open scoped AlgebraicGeometry

namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R]

theorem chart_overlap (i : Fin 2) :
    chart R i ⁻¹ᵁ (chart R (i+1)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) := by
  rw [chart_range]
  change Spec.map (CommRingCat.ofHom (chartToPol R i)) ⁻¹ᵁ
    (Proj.awayι _ _ (coord_mem R i) (by decide) ⁻¹ᵁ Proj.basicOpen _ _) = _
  erw [Proj.awayι_preimage_basicOpen (𝒜 := grading R) (coord_mem R i) (by decide) (coord_mem R (i+1)) (by decide)]
  change PrimeSpectrum.basicOpen (chartToPol R i _) = _
  congr 1
  convert chartToPol_ratio R i using 2
  apply val_injective
  simp [Away.isLocalizationElem, ratio, Away.val_mk]

def sectionAt (i : Fin 2) (a : R) : Spec (.of R) ⟶ line R :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ chart R i

@[reassoc] theorem section_over (i : Fin 2) (a : R) : sectionAt R i a ≫ hom R = 𝟙 _ := by
  rw [sectionAt, Category.assoc, chart_over, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  simp

theorem section_in_chart (i : Fin 2) (a : R) (x : Spec (.of R)) :
    sectionAt R i a x ∈ (chart R i).opensRange := ⟨_,rfl⟩

theorem section_in_other (i : Fin 2) (a : R) :
    sectionAt R i a ⁻¹ᵁ (chart R (i+1)).opensRange = PrimeSpectrum.basicOpen a := by
  change Spec.map _ ⁻¹ᵁ (chart R i ⁻¹ᵁ (chart R (i+1)).opensRange) = _
  rw [chart_overlap]
  change PrimeSpectrum.basicOpen ((Polynomial.evalRingHom a) Polynomial.X) = _
  simp

/-- The section [1:1] belongs to both standard charts over every base ring. -/
theorem one_in_charts (x : Spec (.of R)) (i : Fin 2) :
    sectionAt R 0 1 x ∈ (chart R i).opensRange := by
  fin_cases i
  · exact section_in_chart R 0 1 x
  · have h := section_in_other R 0 1
    change x ∈ sectionAt R 0 1 ⁻¹ᵁ (chart R (0+1)).opensRange
    rw [h, PrimeSpectrum.basicOpen_one]
    trivial

/-- Every field fibre is integral. Its two irreducible affine charts meet at [1:1]. -/
instance geomIntegral : GeometricallyIntegral (hom R) := by
  constructor
  intro K _ y Z fst snd sq
  let U : Z.OpenCover := (charts R).openCover.pullback₁ fst
  let _ (i : U.I₀) : IsOpenImmersion (U.f i) := U.map_prop i
  have part (i : Fin 2) : IsIntegral (U.X i) := by
    have p := (IsPullback.of_hasPullback fst (chart R i)).flip.paste_vert sq
    rw [chart_over] at p
    exact GeometricallyIntegral.geometrically_isIntegral (f := Spec.map (CommRingCat.ofHom
      (Polynomial.C : R →+* Polynomial R))) y _ _ p
  have fragments (i : U.I₀) : IsIntegral (U.X i) := part i
  let c := sq.lift (y ≫ sectionAt R 0 1) (𝟙 _) (by simp [section_over])
  let x := c (IsLocalRing.closedPoint K)
  have hx (i : U.I₀) : x ∈ (U.f i).opensRange := by
    change Fin 2 at i
    change x ∈ (pullback.fst fst (chart R i)).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst]
    change fst (c (IsLocalRing.closedPoint K)) ∈ (chart R i).opensRange
    change (c ≫ fst) (IsLocalRing.closedPoint K) ∈ (chart R i).opensRange
    erw [IsPullback.lift_fst]
    exact one_in_charts R _ i
  let _ : PreirreducibleSpace Z := PreirreducibleSpace.of_isOpenCover
    (U := fun i => (U.f i).opensRange) (fun i j _ hd =>
      (disjoint_iff_inf_le.mp hd) (show x ∈ (U.f i).opensRange ⊓ (U.f j).opensRange from ⟨hx i,hx j⟩))
    (Scheme.OpenCover.iSup_opensRange U) (fun i => ((U.f i).isoOpensRange.hom.homeomorph.irreducibleSpace_iff.mp
      (inferInstanceAs (IrreducibleSpace (U.X i)))).toPreirreducibleSpace)
  let _ : IrreducibleSpace Z := { toNonempty := ⟨x⟩ }
  let _ : IsReduced Z := (IsReduced.iff_of_openCover Z U).mpr fun i => inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable (F : Type) [Field F]
/-- The homogeneous projective line as the archive's scheme-theoretic curve. -/
abbrev curve : SmoothCurve F where
  X := line F
  hom := hom F

def point (i : Fin 2) (a : F) : (curve F).Point := ⟨sectionAt F i a, section_over F i a⟩

theorem point_injective (i : Fin 2) : Function.Injective (point F i) := by
  intro a b h
  have he : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ chart F i =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom b)) ≫ chart F i := congrArg Subtype.val h
  have e := Spec.map_injective ((cancel_mono (chart F i)).mp he)
  simpa using ConcreteCategory.congr_hom e Polynomial.X

theorem infinity_off (a : F) : (point F 1 0).centre ≠ (point F 0 a).centre := by
  let p : Spec (.of F) := IsLocalRing.closedPoint F
  change sectionAt F 1 0 p ≠ sectionAt F 0 a p
  intro h
  have no : sectionAt F 1 0 ⁻¹ᵁ (chart F 0).opensRange = ⊥ :=
    (section_in_other F 1 0).trans PrimeSpectrum.basicOpen_zero
  have yes : sectionAt F 1 0 p ∈ (chart F 0).opensRange := h ▸ section_in_chart F 0 a p
  exact (show p ∉ sectionAt F 1 0 ⁻¹ᵁ (chart F 0).opensRange by rw [no]; exact fun h => h) yes

theorem point_closed {C : SmoothCurve F} (x : C.Point) : IsClosed {x.centre} := by
  have : IsClosedImmersion (x.val ≫ C.hom) := by rw [x.property]; infer_instance
  have : IsClosedImmersion x.val := IsClosedImmersion.of_comp x.val C.hom
  convert x.val.isClosedEmbedding.isClosed_range using 1
  ext z
  constructor
  · rintro rfl
    exact ⟨_,rfl⟩
  · rintro ⟨p,rfl⟩
    exact congrArg x.val (Subsingleton.elim p (IsLocalRing.closedPoint F))

def markedPair {n : ℕ} (α : Fin n → F) : Pair F := by
  classical
  exact { C := curve F, x := point F 1 0
          Δ := Finset.univ.image fun i => (point F 0 (α i)).centre
          closed := by simp only [Finset.mem_image]; rintro _ ⟨i,_,rfl⟩; exact point_closed F _
          off := by simpa only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] using
                    fun i => Ne.symm (infinity_off F (α i)) }

theorem markedPair_degree {n : ℕ} (α : Fin n → F) (inj : Function.Injective α) :
    (markedPair F α).degree = n := by
  apply RemainingDiscForms.degree_of_marked_sections (fun i => point F 0 (α i)) ((point_injective F 0).comp inj)
  classical
  ext p
  change (curve F).X at p
  change p ∈ Finset.univ.image (fun i => (point F 0 (α i)).centre) ↔ _
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  rfl

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped AlgebraicGeometry
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def gradedMap : grading R →+*ᵍ grading S :=
  ⟨MvPolynomial.map f, fun h => MvPolynomial.IsHomogeneous.map h f⟩

theorem gradedMap_coord (i : Fin 2) : gradedMap f (coord R i) = coord S i :=
  MvPolynomial.map_X f i

theorem irrelevant_map :
    HomogeneousIdeal.irrelevant (grading S) ≤ (HomogeneousIdeal.irrelevant (grading R)).map (gradedMap f) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn p hp
  have le : Ideal.span (Set.range (coord S)) ≤ ((HomogeneousIdeal.irrelevant (grading R)).map (gradedMap f)).toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro i
    rw [← gradedMap_coord f i]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ (zero_lt_one) (coord_mem R i))
  apply le
  change p ∈ Ideal.span (Set.range (MvPolynomial.X (R := S) (σ := Fin 2)))
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra! h
  have h0 : m = 0 := Finsupp.ext fun i => by simpa using h i
  have deg := (show MvPolynomial.IsHomogeneous p n from hp) (MvPolynomial.mem_support_iff.mp hm)
  simp [h0] at deg
  omega

def baseMap : line S ⟶ line R := Proj.map (gradedMap f) (irrelevant_map f)

theorem baseMap_open (i : Fin 2) :
    baseMap f ⁻¹ᵁ (chart R i).opensRange = (chart S i).opensRange := by
  rw [chart_range, chart_range]
  exact congrArg (Proj.basicOpen (grading S)) (gradedMap_coord f i)

private def evalOnChart (i : Fin 2) (z : MvPolynomial (Fin 2) S) (hz : z ∈ grading S 1) :
    Polynomial S →+* Away (grading S) z :=
  Polynomial.eval₂RingHom ((fromZeroRingHom (grading S) _).comp (algebraMap S (grading S 0)))
    (Away.mk (grading S) hz 1 (coord S (i+1)) (by simpa using coord_mem S (i+1)))

private theorem chartMap_naturality (i : Fin 2)
    (z : MvPolynomial (Fin 2) S) (he : gradedMap f (coord R i) = z) :
    ∃ k : chartRing R i →+* Away (grading S) z,
      k.comp (polToChart R i) =
        (evalOnChart i z (he ▸ (gradedMap f).map_mem (coord_mem R i))).comp (Polynomial.mapRingHom f) ∧
      Proj.awayι (grading S) z (he ▸ (gradedMap f).map_mem (coord_mem R i)) (by decide) ≫ baseMap f =
      Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι (grading R) _ (coord_mem R i) (by decide) := by
  subst z
  refine ⟨Away.map (gradedMap f) _, ?_, Proj.awayι_comp_map _ _ _ _ _⟩
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, polToChart, evalOnChart, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    change HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
    rw [HomogeneousLocalization.map_mk]
    apply val_injective
    simp [val_mk, gradedMap, MvPolynomial.algebraMap_eq]
    change Localization.mk (MvPolynomial.map f (MvPolynomial.C r)) _ = _
    rw [MvPolynomial.map_C]
  · simp [polToChart, evalOnChart, ratio, gradedMap_coord]

theorem chart_baseMap (i : Fin 2) : chart S i ≫ baseMap f =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)) ≫ chart R i := by
  obtain ⟨k,hk,h⟩ := chartMap_naturality f i (coord S i) (gradedMap_coord f i)
  have nat : (chartToPol S i).comp k = (Polynomial.mapRingHom f).comp (chartToPol R i) := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := polToChart_surjective R i x
    have eq : k (polToChart R i a) = polToChart S i (Polynomial.map f a) := RingHom.congr_fun hk a
    change chartToPol S i (k _) = Polynomial.map f (chartToPol R i _)
    have cancel (A : Type) [CommRing A] (b : Polynomial A) : chartToPol A i (polToChart A i b) = b :=
      RingHom.congr_fun (chart_leftInverse A i) b
    rw [eq, cancel, cancel]
  simp only [chart, Category.assoc, h, ← Spec.map_comp_assoc]
  rw [show CommRingCat.ofHom k ≫ CommRingCat.ofHom (chartToPol S i) =
    CommRingCat.ofHom (chartToPol R i) ≫ CommRingCat.ofHom (Polynomial.mapRingHom f) from
    CommRingCat.hom_ext nat]

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace SharpMordellP1
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem polynomial_square :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* Polynomial S)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))
      (Spec.map (CommRingCat.ofHom f)) := by
  apply isPullback_SpecMap_of_isPushout
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    ext1 r
    exact Polynomial.map_C f
  · intro T g h hX hC
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · exact fun r => ConcreteCategory.congr_hom hC r
    · simpa using ConcreteCategory.congr_hom hX Polynomial.X
  · intro T a b w
    refine ⟨CommRingCat.ofHom (Polynomial.eval₂RingHom b.hom (a.hom Polynomial.X)), ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro r
        simpa using (ConcreteCategory.congr_hom w r).symm
      · simp
    · apply CommRingCat.hom_ext
      ext1 r
      simp

theorem baseChange : IsPullback (baseMap f) (hom S) (hom R) (Spec.map (CommRingCat.ofHom f)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (charts R).openCover
  intro i
  change Fin 2 at i
  let m := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))
  have hchart := (IsOpenImmersion.isPullback m (chart S i) (chart R i) (baseMap f)
    (chart_baseMap f i) (baseMap_open f i)).flip
  have hp : IsPullback m (chart S i ≫ hom S) (chart R i ≫ hom R) (Spec.map (CommRingCat.ofHom f)) := by
    rw [chart_over,chart_over]; exact polynomial_square f
  change IsPullback (pullback.snd (baseMap f) (chart R i)) (pullback.fst _ _ ≫ hom S) _ _
  apply hp.of_iso hchart.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [hchart.isoPullback_hom_snd]
  · simp [hchart.isoPullback_hom_fst_assoc]
  · change chart R i ≫ hom R ≫ 𝟙 _ = 𝟙 _ ≫ chart R i ≫ hom R
    simp
  · simp
end SharpMordellP1

end

/-! ## Local rings, differentials and genus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open scoped AlgebraicGeometry
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable (F : Type) [Field F]
instance lineIntegral : AlgebraicGeometry.IsIntegral (line F) := GeometricallyIntegral.isIntegral_of_subsingleton (hom F)

abbrev domainOpen (i : Fin 2) : (curve F).X.Opens := Proj.basicOpen (grading F) (coord F i)
theorem affine_open (i : Fin 2) : IsAffineOpen (domainOpen F i) :=
  Proj.isAffineOpen_basicOpen _ _ (coord_mem F i) (by decide)
instance (i : Fin 2) : Nonempty (domainOpen F i) := by
  have h := section_in_chart F i 0 (IsLocalRing.closedPoint F)
  rw [chart_range] at h
  exact ⟨⟨_,h⟩⟩

def polSections (i : Fin 2) : CommRingCat.of (Polynomial F) ≅ Γ((curve F).X, domainOpen F i) :=
  (chartEquiv F i).toCommRingCatIso ≪≫ Proj.basicOpenIsoAway (grading F) _ (coord_mem F i) (by decide)

theorem chart_as_fromSpec (i : Fin 2) :
    chart F i = Spec.map (polSections F i).inv ≫ (affine_open F i).fromSpec := by
  let U := domainOpen F i
  let h := affine_open F i
  let b := Proj.basicOpenIsoSpec (grading F) _ (coord_mem F i) (by decide)
  let p : CommRingCat.of (chartRing F i) ≅ Γ((curve F).X, U) := Proj.basicOpenIsoAway (grading F) _ (coord_mem F i) (by decide)
  have e : (chartEquiv F i).symm.toRingHom = chartToPol F i := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := polToChart_surjective F i x
    exact ((chartEquiv F i).symm_apply_apply a).trans (RingHom.congr_fun (chart_leftInverse F i) a).symm
  have eq : (chartEquiv F i).toCommRingCatIso.inv = CommRingCat.ofHom (chartToPol F i) := CommRingCat.hom_ext e
  change _ = Spec.map (p.inv ≫ (chartEquiv F i).toCommRingCatIso.inv) ≫ h.isoSpec.inv ≫ U.ι
  rw [eq, Spec.map_comp, Category.assoc]
  change Spec.map _ ≫ b.inv ≫ U.ι = _
  congr 1
  have eb : b.hom = h.isoSpec.hom ≫ Spec.map p.hom := rfl
  have ei : b.inv = Spec.map p.inv ≫ h.isoSpec.inv := by
    rw [←Category.comp_id b.inv]
    apply (Iso.inv_comp_eq b).mpr
    rw [eb]
    erw [Category.assoc, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id,
      Category.id_comp, Iso.hom_inv_id]
  exact congrArg (fun z => z ≫ U.ι) ei

def inField (i : Fin 2) : Polynomial F →+* (curve F).field :=
  ((polSections F i).hom ≫ (curve F).X.germToFunctionField (domainOpen F i)).hom

def variableFn (i : Fin 2) : (curve F).field := inField F i Polynomial.X

theorem field_fractions (i : Fin 2) :
    let _ := (inField F i).toAlgebra
    IsFractionRing (Polynomial F) (curve F).field := by
  let _ := (inField F i).toAlgebra
  let _ := functionField_isFractionRing_of_isAffineOpen (curve F).X (domainOpen F i) (affine_open F i)
  exact IsFractionRing.of_ringEquiv_left (polSections F i).commRingCatIsoToRingEquiv (fun _ => rfl)

theorem read_section {L : Type} [Field L] (i : Fin 2) (φ : Polynomial F →+* L)
    (q : Spec (.of L) ⟶ (curve F).X) (hq : q = Spec.map (CommRingCat.ofHom φ) ≫ chart F i)
    (hqU : q (IsLocalRing.closedPoint L) ∈ domainOpen F i) :
    (polSections F i).hom ≫ (curve F).X.presheaf.germ _ _ hqU ≫ Scheme.stalkClosedPointTo q =
      CommRingCat.ofHom φ := by
  let U := domainOpen F i
  let h := affine_open F i
  let g := (curve F).X.presheaf.germ U _ hqU
  have via : Spec.map (g ≫ Scheme.stalkClosedPointTo q) ≫ h.fromSpec = q := by
    rw [Spec.map_comp, Category.assoc]
    change Spec.map (Scheme.stalkClosedPointTo q) ≫ h.fromSpecStalk hqU = q
    rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have rhs : q = Spec.map ((polSections F i).inv ≫ CommRingCat.ofHom φ) ≫ h.fromSpec :=
    hq.trans (by rw [chart_as_fromSpec, Spec.map_comp, Category.assoc])
  have eq := Spec.map_injective ((cancel_mono h.fromSpec).mp (via.trans rhs))
  change (polSections F i).hom ≫ (g ≫ _) = _
  rw [eq, Iso.hom_inv_id_assoc]

structure StalkValue {L : Type} [Field L] (q : Spec (.of L) ⟶ (curve F).X)
    (f : (curve F).field) (a : L) : Prop where
  witness : ∃ r, algebraMap _ (curve F).field r = f ∧ Scheme.stalkClosedPointTo q r = a

theorem polynomial_value {L : Type} [Field L] (i : Fin 2) (φ : Polynomial F →+* L) (p : Polynomial F) :
    StalkValue F (Spec.map (CommRingCat.ofHom φ) ≫ chart F i) (inField F i p) (φ p) := by
  let q : Spec (.of L) ⟶ (curve F).X := Spec.map (CommRingCat.ofHom φ) ≫ chart F i
  have hx : q (IsLocalRing.closedPoint L) ∈ domainOpen F i := by
    have eq : (chart F i).opensRange = domainOpen F i := chart_range F i
    exact eq.le (show q (IsLocalRing.closedPoint L) ∈ (chart F i).opensRange from ⟨_,rfl⟩)
  refine ⟨⟨(curve F).X.presheaf.germ _ _ hx ((polSections F i).hom p), ?_, ?_⟩⟩
  · exact @Scheme.algebraMap_germ_eq_germToFunctionField (curve F).X _ (domainOpen F i) _ _ hx ((polSections F i).hom p)
  · have e := ConcreteCategory.congr_hom (read_section F i φ q rfl hx) p
    exact e

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open scoped AlgebraicGeometry IntermediateField
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable (F : Type) [Field F]

instance baseAlgebra : Algebra F (line F).functionField := (SmoothCurve.constants (hom F)).toAlgebra

theorem spec_constants {C : SmoothCurve F} :
    Spec.map (CommRingCat.ofHom (algebraMap F C.field)) = C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom := by
  change Spec.map ((Scheme.ΓSpecIso _).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ _) = _
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem generic_chart (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (inField F i)) ≫ chart F i = (curve F).X.fromSpecStalk (genericPoint (curve F).X) := by
  rw [chart_as_fromSpec]
  change Spec.map ((polSections F i).hom ≫ _) ≫ _ = _
  simp only [Spec.map_comp, Category.assoc]
  erw [← Spec.map_comp_assoc (polSections F i).inv (polSections F i).hom, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]
  exact (affine_open F i).fromSpecStalk_eq_fromSpecStalk _

theorem inField_constants (i : Fin 2) : (inField F i).comp Polynomial.C = algebraMap F (curve F).field := by
  apply congrArg CommRingCat.Hom.hom (α := CommRingCat.of F ⟶ CommRingCat.of (curve F).field)
  apply Spec.map_injective
  change Spec.map (CommRingCat.ofHom (Polynomial.C : F →+* Polynomial F) ≫ CommRingCat.ofHom (inField F i)) = _
  rw [Spec.map_comp, ← chart_over F i, ← Category.assoc, generic_chart]
  exact (spec_constants F (C := curve F)).symm

theorem inField_aeval (i : Fin 2) : (Polynomial.aeval (variableFn F i)).toRingHom = inField F i := by
  apply Polynomial.ringHom_ext
  · intro r
    exact (Polynomial.aeval_C _ _).trans (RingHom.congr_fun (inField_constants F i) r).symm
  · exact Polynomial.aeval_X _

theorem generates (i : Fin 2) : F⟮variableFn F i⟯ = ⊤ := by
  let _ := (inField F i).toAlgebra
  let _ := field_fractions F i
  apply top_unique
  intro z _
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (Polynomial F) z
  rw [← e]
  have mem (p : Polynomial F) : inField F i p ∈ F⟮variableFn F i⟯ := by
    rw [← inField_aeval]
    exact (Algebra.adjoin_le (S := (F⟮variableFn F i⟯).toSubalgebra) (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ _))) (p.aeval_mem_adjoin_singleton F _)
  exact div_mem (mem a) (mem b)

private theorem generic_mem (i : Fin 2) : genericPoint (line F) ∈ domainOpen F i :=
  ((genericPoint_spec (line F)).mem_open_set_iff (domainOpen F i).isOpen).mpr (by simpa using (inferInstance : Nonempty (domainOpen F i)))

private theorem homogeneous_variable (i : Fin 2) :
    (Proj.stalkIso (grading F) (genericPoint (line F))).hom (variableFn F i) =
      HomogeneousLocalization.mapId (grading F)
        (Submonoid.powers_le.mpr (generic_mem F i))
        (ratio F i) := by
  let x := genericPoint (line F)
  have hx : x ∈ domainOpen F i := generic_mem F i
  have h := ProjectiveSpectrum.Proj.awayToSection_germ (grading F) (coord F i) x hx
  have e : polToChart F i Polynomial.X = ratio F i := by simp [polToChart]
  change (Proj.stalkIso _ _).hom
    (((Proj.awayToSection _ _ ≫ (line F).presheaf.germ _ x hx)) (polToChart F i Polynomial.X)) = _
  rw [e]
  have e' := ConcreteCategory.congr_hom h (ratio F i)
  exact ((Proj.stalkIso' (grading F) x).symm_apply_eq.mp e'.symm).symm

theorem reciprocal : variableFn F 0 * variableFn F 1 = 1 := by
  let e := (Proj.stalkIso (grading F) (genericPoint (line F))).commRingCatIsoToRingEquiv
  apply e.injective
  rw [map_mul, map_one]
  change (Proj.stalkIso _ _).hom _ * (Proj.stalkIso _ _).hom _ = _
  rw [homogeneous_variable F 0, homogeneous_variable F 1]
  apply val_injective
  let x : ProjectiveSpectrum (grading F) := genericPoint (line F)
  let M := x.asHomogeneousIdeal.toIdeal.primeCompl
  let d (i : Fin 2) : M := ⟨coord F i, generic_mem F i⟩
  rw [val_mul,val_one]
  change Localization.mk (coord F (0+1)) (d 0 ^ 1) *
    Localization.mk (coord F (1+1)) (d 1 ^ 1) = (1 : Localization M)
  rw [Localization.mk_mul]
  rw [← map_one (algebraMap (MvPolynomial (Fin 2) F) (Localization M)), ← Localization.mk_one_eq_algebraMap]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp [d, mul_comm]

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open scoped AlgebraicGeometry
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem local_fractions {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (v : PrimeSpectrum Γ(X,U)) (f : X.functionField) :
    f ∈ localRing (hU.fromSpec v) ↔
      ∃ a b : Γ(X,U), b ∉ v.asIdeal ∧ f = X.germToFunctionField U a * (X.germToFunctionField U b)⁻¹ := by
  have hx : hU.fromSpec v ∈ U := hU.range_fromSpec.le ⟨v,rfl⟩
  let x : U := ⟨hU.fromSpec v,hx⟩
  let A := Γ(X,U)
  let B := X.presheaf.stalk x.1
  let _ : Algebra A B := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  let _ : IsLocalization v.asIdeal.primeCompl B := hU.isLocalization_stalk' v hx
  let _ := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ := functionField_isScalarTower X U x
  let g := Localization.mapToFractionRing X.functionField v.asIdeal.primeCompl B v.asIdeal.primeCompl_le_nonZeroDivisors
  have e : g.toRingHom = algebraMap B X.functionField := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
    ext1 a
    exact (g.commutes a).trans (IsScalarTower.algebraMap_apply A B X.functionField a)
  have hh := Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField X.functionField
    v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors B f
  change f ∈ g.toRingHom.range ↔ _ at hh
  rw [e] at hh
  simp only [exists_prop] at hh
  exact hh

theorem germs_are_regular {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (v : PrimeSpectrum Γ(X,U)) (a : Γ(X,U)) :
    X.germToFunctionField U a ∈ localRing (hU.fromSpec v) := by
  apply (local_fractions hU v _).mpr
  exact ⟨a,1,v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top,by simp⟩

theorem chart_coefficient (i : Fin 2) (v : PrimeSpectrum Γ((curve F).X,domainOpen F i))
    (f : (curve F).field) (hf : f ∈ localRing ((affine_open F i).fromSpec v)) :
    ∃ c ∈ localRing ((affine_open F i).fromSpec v),
      KaehlerDifferential.D F _ f = c • KaehlerDifferential.D F _ (variableFn F i) := by
  let U := domainOpen F i
  let hU := affine_open F i
  let X := (curve F).X
  let K := (curve F).field
  let D := KaehlerDifferential.D F K
  let g := X.germToFunctionField U
  let L := localRing (hU.fromSpec v)
  obtain ⟨a,b,hb,eq⟩ := (local_fractions hU v f).mp hf
  have pol (z : Γ(X,U)) : ∃ d ∈ L, D (g z) = d • D (variableFn F i) := by
    let p := (polSections F i).inv z
    have id : g z = Polynomial.aeval (variableFn F i) p := by
      change g z = (Polynomial.aeval (variableFn F i)).toRingHom p
      rw [inField_aeval]
      change g z = g ((polSections F i).hom ((polSections F i).inv z))
      rw [Iso.inv_hom_id_apply]
    refine ⟨inField F i (Polynomial.derivative p),germs_are_regular hU v _,?_⟩
    rw [id, D.map_aeval]
    exact congrArg (fun z : K => z • D (variableFn F i)) (RingHom.congr_fun (inField_aeval F i) _)
  obtain ⟨da,hda,ea⟩ := pol a
  obtain ⟨db,hdb,eb⟩ := pol b
  have invb : (g b)⁻¹ ∈ L := (local_fractions hU v _).mpr ⟨1,b,hb,by change (g b)⁻¹ = (g 1) * (g b)⁻¹; rw [g.hom.map_one,one_mul]⟩
  refine ⟨(g b)⁻¹ ^ 2 * (g b * da - g a * db),
    L.mul_mem (L.pow_mem invb _) (L.sub_mem (L.mul_mem (germs_are_regular hU v b) hda)
      (L.mul_mem (germs_are_regular hU v a) hdb)), ?_⟩
  change D f = _
  change f = g a * (g b)⁻¹ at eq
  rw [eq,← div_eq_mul_inv, D.leibniz_div,ea,eb]
  rw [← mul_smul,← mul_smul,← sub_smul,← mul_smul]

theorem chart_forms (i : Fin 2) (ω : Ω[(curve F).field⁄F]) (hw : ω ∈ (curve F).forms) :
    ∃ p : Polynomial F, ω = inField F i p • KaehlerDifferential.D F _ (variableFn F i) := by
  let X := (curve F).X
  let K := (curve F).field
  let U := domainOpen F i
  let hU := affine_open F i
  let D := KaehlerDifferential.D F K
  let u := variableFn F i
  have atPrime (v : PrimeSpectrum Γ(X,U)) : ∃ c ∈ localRing (hU.fromSpec v), ω = c • D u := by
    let L := localRing (hU.fromSpec v)
    have hv : ω ∈ formsOn F (localRing (hU.fromSpec v)) := (Submodule.mem_iInf _).mp hw (hU.fromSpec v)
    change ω ∈ Submodule.span F _ at hv
    clear hw
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,hb,f,hf,rfl⟩ := hz
      obtain ⟨c,hc,eq⟩ := chart_coefficient F i v f hf
      exact ⟨b*c,L.mul_mem hb hc,by rw [eq,mul_smul]⟩
    | zero => exact ⟨0,L.zero_mem,(zero_smul K _).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨r,hr,rfl⟩ := ha
      obtain ⟨s,hs,rfl⟩ := hb
      exact ⟨r+s,L.add_mem hr hs,(add_smul _ _ _).symm⟩
    | smul r f _ hf =>
      obtain ⟨s,hs,rfl⟩ := hf
      have hR : algebraMap F K r ∈ L := by
        rw [← RingHom.congr_fun (inField_constants F i) r]
        exact germs_are_regular hU v _
      exact ⟨algebraMap F K r * s, L.mul_mem hR hs, by rw [mul_smul,algebraMap_smul]⟩
  let v₀ := genericPoint (Spec Γ(X,U))
  obtain ⟨c,_,hc⟩ := atPrime v₀
  by_cases hD : D u = 0
  · exact ⟨0,by simpa [hD,u,D] using hc⟩
  let _ := functionField_isFractionRing_of_isAffineOpen X U hU
  have belong : c ∈ (⊥ : Subalgebra Γ(X,U) K) := by
    rw [← PrimeSpectrum.iInf_localization_eq_bot,Algebra.mem_iInf]
    intro v
    obtain ⟨b,hb,he⟩ := atPrime v
    have eq : c=b := smul_left_injective K hD (hc.symm.trans he)
    obtain ⟨a,s,hs,ef⟩ := (local_fractions hU v c).mp (eq ▸ hb)
    exact ⟨a,s,hs,ef⟩
  obtain ⟨s,hs⟩ := Algebra.mem_bot.mp belong
  refine ⟨(polSections F i).inv s, hc.trans ?_⟩
  rw [← hs]
  change X.germToFunctionField U s • D u = X.germToFunctionField U ((polSections F i).hom ((polSections F i).inv s)) • D u
  rw [Iso.inv_hom_id_apply]

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open AlgebraicGeometry CategoryTheory Polynomial
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- A regular differential has polynomial coefficients in both reciprocal coordinates. -/
theorem forms_eq_bot : (curve F).forms = ⊥ := by
  apply bot_unique
  intro ω hω
  change ω = 0
  let u := variableFn F 0
  let v := variableFn F 1
  let D := KaehlerDifferential.D F (curve F).field
  have uv : u*v=1 := reciprocal F
  have un : u ≠ 0 := left_ne_zero_of_mul_eq_one uv
  have vi : v=u⁻¹ := by field_simp [un]; linear_combination uv
  obtain ⟨p,hp⟩ := chart_forms F 0 ω hω
  obtain ⟨q,hq⟩ := chart_forms F 1 ω hω
  change ω = inField F 0 p • D u at hp
  change ω = inField F 1 q • D v at hq
  by_cases dz : D u = 0
  · simpa [dz] using hp
  have dV : D v = -(v^2) • D u := by rw [vi,D.leibniz_inv]
  rw [dV,smul_smul] at hq
  have coef := smul_left_injective (curve F).field dz (hp.symm.trans hq)
  have pr : inField F 1 p.reverse = inField F 0 p * v^p.natDegree := by
    let _ := invertibleOfNonzero un
    have e := Polynomial.eval₂_reverse_mul_pow (algebraMap F (curve F).field) u p
    rw [invOf_eq_inv,← vi] at e
    change Polynomial.aeval v p.reverse * u^p.natDegree = Polynomial.aeval u p at e
    have ae (i : Fin 2) (s : F[X]) : s.aeval (variableFn F i) = inField F i s :=
      RingHom.congr_fun (inField_aeval F i) s
    rw [show Polynomial.aeval v p.reverse = _ from ae 1 p.reverse,show Polynomial.aeval u p = _ from ae 0 p] at e
    rw [← e,mul_assoc,← mul_pow,uv,one_pow,mul_one]
  have eq : inField F 1 p.reverse = inField F 1 (-(q * Polynomial.X^2 * Polynomial.X^p.natDegree)) := by
    rw [pr,coef,map_neg,map_mul,map_mul,map_pow,map_pow]
    change (inField F 1 q * -(v ^ 2)) * v ^ p.natDegree = -((inField F 1 q * v^2) * v^p.natDegree)
    ring
  let _ := (inField F 1).toAlgebra
  let _ := field_fractions F 1
  have same := IsFractionRing.injective (Polynomial F) (curve F).field eq
  have lead := congrArg (Polynomial.eval (0 : F)) same
  have eval0 : p.reverse.eval 0 = 0 := by simpa using lead
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse] at eval0
  have z : p=0 := Polynomial.leadingCoeff_eq_zero.mp eval0
  simpa [z] using hp

theorem genus_zero : (curve F).genus = 0 := by
  rw [SmoothCurve.genus,forms_eq_bot,finrank_bot]
end SharpMordellP1

end

/-! ## The marked integral model and its conductor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem value_zero_iff {L : Type} [Field L] {q : Spec (.of L) ⟶ (curve F).X}
    {f : (curve F).field} {a : L} (h : StalkValue F q f a) :
    VanishesAt (q (IsLocalRing.closedPoint L)) f ↔ a = 0 := by
  obtain ⟨r,hr,e⟩ := h.witness
  let x := q (IsLocalRing.closedPoint L)
  let g := (Scheme.stalkClosedPointTo q).hom
  have en : g r = a := e
  constructor
  · rintro ⟨s,hs,es⟩
    have eq : s=r := IsFractionRing.injective ((curve F).X.presheaf.stalk x) _ (es.trans hr.symm)
    subst s
    by_contra ha
    exact hs (isUnit_of_map_unit g r (isUnit_iff_ne_zero.mpr (en.trans_ne ha)))
  · intro ha
    refine ⟨r, ?_, hr⟩
    intro hu
    exact (hu.map g).ne_zero (en.trans ha)

theorem polynomial_vanishes (i : Fin 2) (a : F) (p : Polynomial F) :
    VanishesAt (point F i a).centre (inField F i p) ↔ p.eval a = 0 :=
  value_zero_iff F (polynomial_value F i (Polynomial.evalRingHom a) p)

theorem variable_pole : variableFn F 0 ∉ localRing (point F 1 0).centre := by
  rintro ⟨r,hr⟩
  have van : VanishesAt (point F 1 0).centre (variableFn F 1) :=
    (polynomial_vanishes F 1 0 Polynomial.X).mpr (by simp)
  obtain ⟨s,hs,es⟩ := van
  have e : r*s=1 := IsFractionRing.injective ((curve F).X.presheaf.stalk (point F 1 0).centre) (curve F).field (by
    rw [map_mul,hr,es,map_one,reciprocal])
  exact hs (isUnit_iff_exists_inv.mpr ⟨r, (mul_comm s r).trans e⟩)

theorem marked_polynomial {n : ℕ} (α : Fin n → F) (hing : Function.Injective α) :
    (markedPair F α).IsPolynomial (variableFn F 0) (∏ i, (Polynomial.X - Polynomial.C (α i))) := by
  classical
  refine ⟨generates F 0, variable_pole F, Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _), ?_⟩
  intro p
  have e : (Polynomial.aeval (variableFn F 0)) p = inField F 0 p :=
    RingHom.congr_fun (inField_aeval F 0) p
  change (∏ i, (Polynomial.X - Polynomial.C (α i))) ∣ p ↔
    ∀ y ∈ Finset.univ.image (fun i => (point F 0 (α i)).centre), @VanishesAt (curve F).X _ y ((Polynomial.aeval (variableFn F 0)) p)
  rw [e]
  constructor
  · rintro h y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    apply (polynomial_vanishes F 0 _ p).mpr
    have dv : Polynomial.X - Polynomial.C (α i) ∣ ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) :=
      Finset.dvd_prod_of_mem (fun j : Fin n => Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ i)
    exact Polynomial.dvd_iff_isRoot.mp (dvd_trans dv h)
  · intro h
    apply Fintype.prod_dvd_of_coprime
    · intro i j ne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hing.ne ne)))
    · intro i
      apply Polynomial.dvd_iff_isRoot.mpr
      apply (polynomial_vanishes F 0 _ p).mp
      exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable {I : Type} [Fintype I] {X : Scheme.{0}} {Y : I → Scheme.{0}}

omit [Fintype I] in
theorem sigma_image (s : ∀ i, Y i ⟶ X) (V : Set (∐ Y :)) :
    Sigma.desc s '' V = ⋃ i, s i '' ((Sigma.ι Y i) ⁻¹' V) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨⟨i,y⟩,rfl⟩ := (sigmaMk Y).surjective z
    rw [sigmaMk_mk] at *
    exact Set.mem_iUnion.mpr ⟨i,y,hz,by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩
  · intro h
    obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨_,hy,by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

theorem closedUnion (s : ∀ i, Y i ⟶ X) [∀ i, IsClosedImmersion (s i)]
    (disj : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    IsClosedImmersion (Sigma.desc s) := by
  have stalks : SurjectiveOnStalks (Sigma.desc s) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) (fun i => inferInstanceAs (SurjectiveOnStalks (s i)))
  refine { toSurjectiveOnStalks := stalks, isClosedEmbedding := ?_ }
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (Sigma.desc s).continuous
  · intro v w h
    obtain ⟨⟨i,p⟩,rfl⟩ := (sigmaMk Y).surjective v
    obtain ⟨⟨j,q⟩,rfl⟩ := (sigmaMk Y).surjective w
    have e : s i p = s j q := by simpa [← Scheme.Hom.comp_apply] using h
    obtain rfl : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (disj ne) ⟨p,rfl⟩ ⟨q,e.symm⟩
    rw [(s i).isClosedEmbedding.injective e]
  · intro V hV
    rw [sigma_image]
    exact isClosed_iUnion_of_finite fun i => (s i).isClosedEmbedding.isClosedMap _
      (hV.preimage (Sigma.ι Y i).continuous)

variable (R : Type) [CommRing R]

instance sectionClosed (i : Fin 2) (a : R) : IsClosedImmersion (sectionAt R i a) := by
  have : IsClosedImmersion (sectionAt R i a ≫ hom R) := by rw [section_over]; infer_instance
  exact IsClosedImmersion.of_comp _ (hom R)

theorem disjoint_finite {a b : R} (hu : IsUnit (a-b)) :
    Disjoint (Set.range (sectionAt R 0 a)) (Set.range (sectionAt R 0 b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,h⟩
  have eq : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom b))) y =
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) x :=
    (chart R 0).isOpenEmbedding.injective h
  change PrimeSpectrum.comap (Polynomial.evalRingHom b) y = PrimeSpectrum.comap (Polynomial.evalRingHom a) x at eq
  have hz : Polynomial.X - Polynomial.C b ∈ (PrimeSpectrum.comap (Polynomial.evalRingHom b) y).asIdeal := by
    change (Polynomial.evalRingHom b) _ ∈ y.asIdeal
    simp
  rw [eq] at hz
  change (Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C b) ∈ x.asIdeal at hz
  simp at hz
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)

theorem disjoint_infinity (a : R) :
    Disjoint (Set.range (sectionAt R 1 0)) (Set.range (sectionAt R 0 a)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,h⟩
  have yes : sectionAt R 1 0 x ∈ (chart R 0).opensRange := h ▸ section_in_chart R 0 a y
  have no : sectionAt R 1 0 ⁻¹ᵁ (chart R 0).opensRange = ⊥ :=
    (section_in_other R 1 0).trans PrimeSpectrum.basicOpen_zero
  exact no.le yes

def markedSections {n : ℕ} (a : Fin n → R) : Fin (n+1) → (Spec (.of R) ⟶ line R) :=
  Fin.cons (sectionAt R 1 0) (fun i => sectionAt R 0 (a i))

theorem markedSections_disjoint {n : ℕ} (a : Fin n → R)
    (units : Pairwise fun i j => IsUnit (a i - a j)) :
    Pairwise fun i j => Disjoint (Set.range (markedSections R a i)) (Set.range (markedSections R a j)) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (hij rfl)
  · exact disjoint_infinity R _
  · exact (disjoint_infinity R _).symm
  · exact disjoint_finite R (units fun e => hij (congrArg Fin.succ e))

theorem markedSections_etale {n : ℕ} (a : Fin n → R) :
    Etale (Sigma.desc (markedSections R a) ≫ hom R) := by
  have e : Sigma.desc (markedSections R a) ≫ hom R =
      Sigma.desc (fun i => markedSections R a i ≫ hom R) := by
    apply Sigma.hom_ext
    intro i
    simp
  rw [e]
  let _ : IsZariskiLocalAtSource (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource
  apply IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
  intro i
  cases i using Fin.cases <;> simp [markedSections,section_over] <;> infer_instance

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem section_baseMap (i : Fin 2) (a : R) :
    sectionAt S i (f a) ≫ baseMap f = Spec.map (CommRingCat.ofHom f) ≫ sectionAt R i a := by
  simp only [sectionAt,Category.assoc,chart_baseMap,← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext <;> simp

theorem section_square (i : Fin 2) (a : R) :
    IsPullback (sectionAt S i (f a)) (Spec.map (CommRingCat.ofHom f)) (baseMap f) (sectionAt R i a) := by
  have outer : IsPullback (sectionAt S i (f a) ≫ hom S) (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom f)) (sectionAt R i a ≫ hom R) := by
    rw [section_over,section_over]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact outer.of_right (section_baseMap f i a) (baseChange f).flip

theorem section_preimage (i : Fin 2) (a : R) :
    baseMap f ⁻¹' Set.range (sectionAt R i a) = Set.range (sectionAt S i (f a)) := by
  let p := section_square f i a
  rw [← Scheme.Pullback.range_fst]
  have h := p.isoPullback_hom_fst
  rw [← h]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,et⟩ := p.isoPullback.hom.homeomorph.surjective z
    exact ⟨t, congrArg (pullback.fst (baseMap f) (sectionAt R i a)) et⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩

theorem marked_reduction {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ}
    (a : Fin n → O) (units : Pairwise fun i j => IsUnit (a i - a j)) :
    (markedPair F (fun i => (a i : F))).IsGoodAt O := by
  classical
  let lifts := markedSections O a
  let Z := ∐ fun _ : Fin (n+1) => Spec (.of O)
  let z : Z ⟶ line O := Sigma.desc lifts
  have each (i : Fin (n+1)) : IsClosedImmersion (lifts i) := by
    cases i using Fin.cases with
    | zero => exact sectionClosed O 1 0
    | succ j => exact sectionClosed O 0 (a j)
  refine ⟨line O,Z,hom O,baseMap O.subtype,z, SmoothOfRelativeDimension.smooth 1 _, inferInstance,
    baseChange O.subtype, closedUnion lifts (markedSections_disjoint O a units), markedSections_etale O a, ?_⟩
  have union : Set.range z = ⋃ i, Set.range (lifts i) := by
    simpa only [Set.image_univ,Set.preimage_univ] using sigma_image lifts Set.univ
  rw [union,Set.preimage_iUnion,Set.iUnion_fin_add_one_eq_iUnion_succ]
  change (baseMap O.subtype ⁻¹' Set.range (sectionAt O 1 0)) ∪
      (⋃ i, baseMap O.subtype ⁻¹' Set.range (sectionAt O 0 (a i))) = _
  simp_rw [section_preimage]
  have single (i : Fin 2) (b : F) : Set.range (sectionAt F i b) = {(point F i b).centre} := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact congrArg (sectionAt F i b) (Subsingleton.elim p _)
    · rintro rfl
      exact ⟨_,rfl⟩
  simp_rw [single]
  ext x
  change _ ↔ x = (point F 1 0).centre ∨ x ∈ Finset.univ.image (fun i => (point F 0 (a i : F)).centre)
  simp [eq_comm]

/-- The underlying projective line has good reduction at every valuation subring. -/
theorem goodReduction (F : Type) [Field F] (O : ValuationSubring F) : (curve F).HasGoodReduction O :=
  ⟨line O,hom O,baseMap O.subtype,SmoothOfRelativeDimension.smooth 1 _,inferInstance,baseChange O.subtype⟩
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Module
open AbcInequalityRationals.AbcStatement
namespace SharpMordellP1
-- The prime classification is the private rational calculation of W4-Le4, reused here.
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


/-- Exactly the finite primes dividing m, with the archive's absolute ideal norms. -/
theorem radical_support (m : ℕ) (hm : 0 < m) : ∃ S : Finset (HeightOneSpectrum (𝓞 ℚ)),
    (∀ v, v ∈ S ↔ Ideal.absNorm v.asIdeal ∣ m) ∧
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) = Real.log (naturalRadical m) := by
  classical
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
  refine ⟨t, fun v => (hmem_t v).trans ?_, ?_⟩
  · exact Nat.mem_primeFactors.trans (by simp [(rat_spectrum_data v).1,hm.ne'])
  · have hsum_t :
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


theorem unit_at_prime (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℕ)
    (h : ¬ Ideal.absNorm v.asIdeal ∣ z) : IsUnit (z : (v.valuation ℚ).valuationSubring) := by
  apply (Valuation.valuationSubring.integers (v.valuation ℚ)).isUnit_iff_valuation_eq_one.mpr
  simpa using (rat_valuation_int_eq_one_iff v (z : ℤ)).mpr (by simpa using h)
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
open NumberField IsDedekindDomain Module Polynomial
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open AbcInequalityRationals.AbcStatement
namespace SharpMordellP1

def three (a c : ℕ) : Fin 3 → ℚ := ![0,(a : ℚ),(c : ℚ)]

abbrev triplePair (a c : ℕ) : Pair ℚ := markedPair ℚ (three a c)

theorem three_injective {a c : ℕ} (ha : 0 < a) (hac : a < c) : Function.Injective (three a c) := by
  intro i j
  have az : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have cz : (c:ℚ) ≠ 0 := by exact_mod_cast (ha.trans hac).ne'
  have ne : (a:ℚ) ≠ c := by exact_mod_cast hac.ne
  fin_cases i <;> fin_cases j <;> simp_all [three,ne_comm]

theorem triple_degree {a c : ℕ} (ha : 0 < a) (hac : a < c) : (triplePair a c).degree = 3 :=
  markedPair_degree ℚ _ (three_injective ha hac)

theorem triple_polynomial {a c : ℕ} (ha : 0 < a) (hac : a < c) :
    (triplePair a c).IsPolynomial (variableFn ℚ 0) (Polynomial.X * (Polynomial.X - C (a : ℚ)) * (Polynomial.X - C (c : ℚ))) := by
  simpa [triplePair,three,Fin.prod_univ_three,mul_assoc] using marked_polynomial ℚ _ (three_injective ha hac)

theorem triple_support {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a+b=c) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 ℚ)), (triplePair a c).IsGoodOutside S ∧
      (∀ v, v ∈ S ↔ Ideal.absNorm v.asIdeal ∣ a*b*c) ∧
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) = Real.log (naturalRadical (a*b*c)) := by
  have hc : 0<c := by omega
  obtain ⟨S,memS,sumS⟩ := radical_support (a*b*c) (by positivity)
  refine ⟨S,?_,memS,sumS⟩
  intro v hv
  let O := (v.valuation ℚ).valuationSubring
  let α : Fin 3 → O := ![0,(a : O),(c : O)]
  have no := mt (memS v).mpr hv
  have ua : IsUnit (a : O) := unit_at_prime v a (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
  have ub : IsUnit (b : O) := unit_at_prime v b (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have uc : IsUnit (c : O) := unit_at_prime v c (fun h => no (dvd_mul_of_dvd_right h _))
  have sub : (c:O) - (a:O) = b := by rw [← habc,Nat.cast_add,add_sub_cancel_left]
  have sub' : (a:O) - (c:O) = -(b:O) := by rw [← neg_sub,sub]
  have sep : Pairwise fun i j => IsUnit (α i - α j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α]
  have e : (fun i : Fin 3 => (α i : ℚ)) = three a c := by funext i; fin_cases i <;> simp [α,three]
  change (markedPair ℚ (three a c)).IsGoodAt O
  rw [← e]
  exact marked_reduction O α sep

theorem triple_conductor {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a+b=c) :
    (triplePair a c).conductor ≤ Real.log (naturalRadical (a*b*c)) := by
  obtain ⟨S,good,_,eq⟩ := triple_support ha hb habc
  simpa [Module.finrank_self,Rat.numberField_discr,eq] using RemainingDiscForms.scaled_conductor_le (triplePair a c) S good

theorem abc_of_lineHeight {r : ℕ} (hr : 1 ≤ r) {ε B : ℝ} (hε : 0 ≤ ε)
    (L : LineHeightWith 3 r (1+ε) (1+ε) B) : NaturalInequalityAt ε (Real.exp B) := by
  apply Wave11SmoothCurve.GenusZero.naturalInequalityAt_of_lineHeightWith r hr ε B hε L
  intro a b c ha hb _ e
  obtain ⟨S,good,_,eq⟩ := triple_support ha hb e
  exact ⟨triplePair a c,variableFn ℚ 0,S,triple_polynomial (a := a) (c := c) ha (by omega),good,eq.le⟩

/-- The quantitative rational consequence of the archive's own line-height conjunct. -/
theorem abc_of_sharpMordell (H : SharpMordellConjecture.Statement) (s : ℕ) (hs : 3 ≤ s) :
    NaturalInequalityAt (1 / (s+1)) (Real.exp (ack 16 (s+5))) := by
  apply abc_of_lineHeight (r := s) (by omega) (by positivity)
  exact (H.2.2.2.2.1.2.2.1 s).1 3 hs

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F] (E : Type) [Field E] [Algebra F E]

theorem field_section_range (i : Fin 2) (b : F) :
    Set.range (sectionAt F i b) = {(point F i b).centre} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact congrArg (sectionAt F i b) (Subsingleton.elim p _)
  · rintro rfl
    exact ⟨_,rfl⟩

theorem marked_divisor {n : ℕ} (α : Fin n → F) :
    ((markedPair F α).Δ : Set (markedPair F α).C.X) = ⋃ i, Set.range (sectionAt F 0 (α i)) := by
  classical
  simp_rw [field_section_range]
  ext x
  change (curve F).X at x
  change x ∈ Finset.univ.image (fun i => (point F 0 (α i)).centre) ↔
    x ∈ (⋃ i, {(point F 0 (α i)).centre} : Set (curve F).X)
  simp [Finset.mem_image,eq_comm]

/-- The literal split of a marked projective line after an arbitrary field extension. -/
def markedSplit {n : ℕ} (α : Fin n → F) (inj : Function.Injective α) :
    (markedPair F α).Split E n where
  C := curve E
  p := baseMap (algebraMap F E)
  x := point E 1 0
  y j := point E 0 (algebraMap F E (α j))
  change := baseChange (algebraMap F E)
  point := by
    have t := section_baseMap (algebraMap F E) 1 0
    rw [map_zero] at t
    exact (congrArg (fun k : Spec (.of E) ⟶ line F => k (IsLocalRing.closedPoint E)) t).trans (congrArg (sectionAt F 1 0) (Subsingleton.elim _ _))
  injective := (point_injective E 0).comp ((algebraMap F E).injective.comp inj)
  divisor := by
    change baseMap (algebraMap F E) ⁻¹' ((markedPair F α).Δ : Set (markedPair F α).C.X) = _
    rw [marked_divisor,Set.preimage_iUnion]
    simp_rw [section_preimage,field_section_range]
    ext x
    simp [eq_comm]
end SharpMordellP1

end

/-! ## Valued points and affine zeroes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]
variable {L : Type} [Field L]

def evaluatedPoint (σ : F →+* L) (a : L) : Spec (.of L) ⟶ (curve F).X :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom σ a)) ≫ chart F 0

theorem evaluated_over (σ : F →+* L) (a : L) :
    evaluatedPoint F σ a ≫ (curve F).hom = Spec.map (CommRingCat.ofHom σ) := by
  change (_ ≫ chart F 0) ≫ hom F = _
  rw [Category.assoc,chart_over,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext1 a
  simp

theorem evaluated_poly (σ : F →+* L) (a : L) (p : Polynomial F) :
    StalkValue F (evaluatedPoint F σ a) (inField F 0 p) (p.eval₂ σ a) :=
  polynomial_value F 0 _ p

theorem evaluated_coordinate (σ : F →+* L) (a : L) :
    StalkValue F (evaluatedPoint F σ a) (variableFn F 0) a := by
  simpa [variableFn] using evaluated_poly F σ a Polynomial.X

theorem value_unique {q : Spec (.of L) ⟶ (curve F).X} {f : (curve F).field} {a b : L}
    (ha : StalkValue F q f a) (hb : StalkValue F q f b) : a=b := by
  obtain ⟨r,hr,ea⟩ := ha.witness
  obtain ⟨s,hs,eb⟩ := hb.witness
  obtain rfl : r=s := IsFractionRing.injective _ (curve F).field (hr.trans hs.symm)
  exact ea.symm.trans eb

private theorem chart_factor (q : Spec (.of L) ⟶ (curve F).X) (i : Fin 2)
    (h : q (IsLocalRing.closedPoint L) ∈ (chart F i).opensRange) :
    ∃ φ : Polynomial F →+* L, q = Spec.map (CommRingCat.ofHom φ) ≫ chart F i := by
  have sub : Set.range q ⊆ Set.range (chart F i) := by
    rintro _ ⟨x,rfl⟩
    exact (Subsingleton.elim x (IsLocalRing.closedPoint L)) ▸ h
  let t := IsOpenImmersion.lift (chart F i) q sub
  obtain ⟨φ,e⟩ := Spec.map_surjective t
  exact ⟨φ.hom, (IsOpenImmersion.lift_fac (chart F i) q sub).symm.trans (congrArg (fun g => g ≫ chart F i) e.symm)⟩

/-- An L-valued point where the affine coordinate has a value lies on its affine chart. -/
theorem chart_of_value {q : Spec (.of L) ⟶ (curve F).X} {a : L}
    (hv : StalkValue F q (variableFn F 0) a) :
    q (IsLocalRing.closedPoint L) ∈ (chart F 0).opensRange := by
  by_contra no
  let x := IsLocalRing.closedPoint L
  have someChart := TopologicalSpace.Opens.mem_iSup.mp ((charts_cover F).ge (Set.mem_univ (q x)))
  obtain ⟨i,hi⟩ := someChart
  have other : q x ∈ (chart F 1).opensRange := by fin_cases i <;> tauto
  obtain ⟨φ,eq⟩ := chart_factor F q 1 other
  have z : φ Polynomial.X = 0 := by
    have hh : q ⁻¹ᵁ (chart F 0).opensRange = PrimeSpectrum.basicOpen (φ Polynomial.X) := by
      rw [eq]
      change Spec.map _ ⁻¹ᵁ (chart F 1 ⁻¹ᵁ (chart F (1+1)).opensRange) = _
      rw [chart_overlap]
      rfl
    have nh : x ∉ q ⁻¹ᵁ (chart F 0).opensRange := no
    rw [hh] at nh
    change ¬ φ Polynomial.X ∉ x.asIdeal at nh
    have hmem := not_not.mp nh
    by_contra hn
    exact hmem (isUnit_iff_ne_zero.mpr hn)
  have van : VanishesAt (q x) (variableFn F 1) := by
    apply (value_zero_iff F (q := q) (a := φ Polynomial.X) ?_).mpr z
    rw [eq]
    exact polynomial_value F 1 φ Polynomial.X
  obtain ⟨r,hr,_⟩ := hv.witness
  obtain ⟨s,hs,es⟩ := van
  have e : r*s=1 := IsFractionRing.injective ((curve F).X.presheaf.stalk (q x)) (curve F).field (by
    rw [map_mul,hr,es,map_one,reciprocal])
  exact hs (isUnit_iff_exists_inv.mpr ⟨r, (mul_comm s r).trans e⟩)

theorem value_determines_point (σ : F →+* L) {q : Spec (.of L) ⟶ (curve F).X} {T : L}
    (hbase : q ≫ (curve F).hom = Spec.map (CommRingCat.ofHom σ)) (val : StalkValue F q (variableFn F 0) T) :
    q = evaluatedPoint F σ T := by
  obtain ⟨φ,e⟩ := chart_factor F q 0 (chart_of_value F val)
  have hconst : φ.comp Polynomial.C = σ := by
    rw [e] at hbase
    change (_ ≫ chart F 0) ≫ hom F = _ at hbase
    rw [Category.assoc,chart_over,← Spec.map_comp] at hbase
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hbase)
  have hu : φ Polynomial.X = T := by
    apply value_unique F (q := q) (f := variableFn F 0) _ val
    rw [e]
    exact polynomial_value F 0 φ Polynomial.X
  have he : φ = Polynomial.eval₂RingHom σ T := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using RingHom.congr_fun hconst r
    · simpa using hu
  exact e.trans (he ▸ rfl)

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
open Polynomial
variable (F : Type) [Field F]

theorem centre_of_linear_factor (i : Fin 2) (v : PrimeSpectrum (Polynomial F)) (a : F)
    (hv : Polynomial.X-C a ∈ v.asIdeal) : chart F i v = (point F i a).centre := by
  let ev := evalRingHom a
  have mx : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev (fun b => ⟨C b,by simp [ev]⟩)
  have hvv : RingHom.ker ev = v.asIdeal := mx.eq_of_le v.isPrime.ne_top (by
    rw [show RingHom.ker ev = Ideal.span {Polynomial.X-C a} from ker_evalRingHom a]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  change chart F i v = chart F i (PrimeSpectrum.comap ev (IsLocalRing.closedPoint F))
  apply congrArg (chart F i)
  apply PrimeSpectrum.ext
  change v.asIdeal = Ideal.comap ev (IsLocalRing.maximalIdeal F)
  rw [IsLocalRing.maximalIdeal_eq_bot,←RingHom.ker_eq_comap_bot,hvv]

theorem away_from_zero {y : (curve F).X} (hy : y ≠ (point F 0 0).centre) :
    y ∈ (chart F 1).opensRange := by
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((charts_cover F).ge (Set.mem_univ y))
  fin_cases i
  · by_contra h
    obtain ⟨v,rfl⟩ := hi
    have bad : v ∉ chart F 0 ⁻¹ᵁ (chart F (0+1)).opensRange := h
    rw [chart_overlap] at bad
    exact hy (centre_of_linear_factor F 0 v 0 (by simpa using not_not.mp bad))
  · exact hi

theorem regular_fraction_at (i : Fin 2) (v : PrimeSpectrum (Polynomial F)) (p d : Polynomial F)
    (hd : d ∉ v.asIdeal) : inField F i p / inField F i d ∈ localRing (chart F i v) := by
  let hU := affine_open F i
  let e := polSections F i
  let w := Spec.map e.inv v
  have eq : chart F i v = hU.fromSpec w := by rw [chart_as_fromSpec]; rfl
  rw [eq]
  apply (local_fractions hU w _).mpr
  refine ⟨e.hom p,e.hom d,?_,div_eq_mul_inv ..⟩
  change e.inv (e.hom d) ∉ v.asIdeal
  rwa [Iso.hom_inv_id_apply]
end SharpMordellP1

end

/-! ## Exact masses of rational differentials -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped ENNReal
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem value_div {L : Type} [Field L] {q : Spec (.of L) ⟶ (curve F).X}
    {f g : (curve F).field} {a b : L}
    (ha : StalkValue F q f a) (hb : StalkValue F q g b) (hn : b ≠ 0) :
    StalkValue F q (f/g) (a/b) := by
  obtain ⟨r,hr,er⟩ := ha.witness
  obtain ⟨s,hs,es⟩ := hb.witness
  let φ := (Scheme.stalkClosedPointTo q).hom
  have unit : IsUnit s := isUnit_of_map_unit φ s (isUnit_iff_ne_zero.mpr (es.trans_ne hn))
  obtain ⟨u,eu⟩ := unit
  refine ⟨⟨r * ↑u⁻¹,?_, ?_⟩⟩
  · rw [map_mul,map_units_inv,eu,hr,hs,div_eq_mul_inv]
  · change φ (r * ↑u⁻¹) = a / b
    rw [map_mul,map_units_inv,eu,show φ r = a from er,show φ s = b from es,div_eq_mul_inv]

/-- Exact pullback of the archive mass to the complex affine coordinate.
Every ordinary fibre off the finitely many denominator roots is a singleton. -/
theorem mass_rational (σ : F →+* ℂ) (m : ℕ) (p d : Polynomial F) (hd : d ≠ 0) :
    (curve F).mass σ m (inField F 0 p / inField F 0 d) (variableFn F 0) =
      ∫⁻ T : ℂ, ‖p.eval₂ σ T / d.eval₂ σ T‖ₑ ^ (2 / m : ℝ) := by
  classical
  let s := inField F 0 p / inField F 0 d
  let u := variableFn F 0
  have ae : ∀ᵐ T : ℂ, d.eval₂ σ T ≠ 0 := by
    apply ae_iff.mpr
    have fin := Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff σ.injective).mpr hd)
    simpa [Polynomial.IsRoot,Polynomial.eval_map] using fin.measure_zero volume
  unfold SmoothCurve.mass
  apply lintegral_congr_ae
  filter_upwards [ae] with T hT
  let z := p.eval₂ σ T / d.eval₂ σ T
  let q := evaluatedPoint F σ T
  let fibre := {y : (Spec (.of ℂ) ⟶ (curve F).X) × ℂ //
       y.1 ≫ (curve F).hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue y.1 u T ∧ HasValue y.1 s y.2}
  have vs : StalkValue F q s z := value_div F (evaluated_poly F σ T p) (evaluated_poly F σ T d) hT
  let one : fibre := ⟨(q,z), evaluated_over F σ T, (evaluated_coordinate F σ T).witness, vs.witness⟩
  change (∑' y : fibre, ‖y.val.2‖ₑ ^ (2 / m : ℝ)) = ‖z‖ₑ ^ (2 / m : ℝ)
  apply tsum_eq_single one
  intro y ne
  exfalso
  apply ne
  have hq := value_determines_point F σ y.property.1 ⟨y.property.2.1⟩
  apply Subtype.ext
  apply Prod.ext hq
  have vu : StalkValue F y.val.1 s y.val.2 := ⟨y.property.2.2⟩
  rw [hq] at vu
  exact value_unique F vu vs


/-- In the three-mark case the quadratic differential du²/[u(u−a)(u−c)] has this literal mass. -/
theorem triple_mass (a c : ℕ) (σ : ℚ →+* ℂ) :
    (triplePair a c).C.mass σ 2
      ((inField ℚ 0 (Polynomial.X * (Polynomial.X - Polynomial.C (a:ℚ)) * (Polynomial.X - Polynomial.C (c:ℚ))))⁻¹)
      (variableFn ℚ 0) = ∫⁻ T : ℂ, ‖(T*(T-a)*(T-c))⁻¹‖ₑ := by
  let d : Polynomial ℚ := Polynomial.X * (Polynomial.X - Polynomial.C (a:ℚ)) * (Polynomial.X - Polynomial.C (c:ℚ))
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
  change (curve ℚ).mass σ 2 ((inField ℚ 0 d)⁻¹) (variableFn ℚ 0) = _
  simpa [d,div_eq_mul_inv] using mass_rational ℚ σ 2 1 d hd
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Asymptotics Filter Topology Metric Set
open scoped ENNReal
namespace SharpMordellP1

private theorem kernel_locally_integrable (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => (z-a)⁻¹) volume := by
  have origin : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1) (by norm_num) (by norm_num)
    · exact Eventually.of_forall fun z => by simp [Real.rpow_neg_one]
    · fun_prop
  rw [locallyIntegrable_iff]
  intro K hk
  let e := Homeomorph.subRight a
  have h := origin.integrableOn_isCompact (hk.image e.continuous)
  have me := ((measurePreserving_sub_right volume a).integrableOn_comp_preimage e.measurableEmbedding).mpr h
  have setEq : (fun x : ℂ => x-a) ⁻¹' (e '' K) = K := e.injective.preimage_image _
  rw [setEq] at me
  exact me

/-- The three distinct simple poles are locally integrable in complex dimension one.
At infinity the cubic denominator gives integrable decay. -/
theorem integrable_three_kernel (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) :
    Integrable (fun z : ℂ => (z*(z-a)*(z-c))⁻¹) volume := by
  let f := fun z : ℂ => (z*(z-a)*(z-c))⁻¹
  have first : LocallyIntegrable f volume := by
    have h := (((kernel_locally_integrable 0).smul (a*c)⁻¹).add
      ((kernel_locally_integrable a).smul (a*(a-c))⁻¹)).add
      ((kernel_locally_integrable c).smul (c*(c-a))⁻¹)
    apply h.congr
    filter_upwards [volume.ae_ne (0:ℂ),volume.ae_ne a,volume.ae_ne c] with z hz hza hzc
    change (a*c)⁻¹ * (z-0)⁻¹ + (a*(a-c))⁻¹ * (z-a)⁻¹ + (c*(c-a))⁻¹ * (z-c)⁻¹ = _
    dsimp only [f]
    simp only [sub_zero]
    field_simp [ha,hc,sub_ne_zero.mpr hac,sub_ne_zero.mpr hac.symm,hz,sub_ne_zero.mpr hza,sub_ne_zero.mpr hzc]
    ring
  let g := fun z : ℂ => (1+‖z‖)^(-(3:ℝ))
  have tail : f =O[cocompact ℂ] g := by
    apply IsBigO.of_bound 64
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1+2*(‖a‖+‖c‖))] with z hz
    have h1 : 1 ≤ ‖z‖ := by linarith [norm_nonneg a,norm_nonneg c]
    have h2 : 1+‖z‖ ≤ 4*‖z-a‖ := by linarith [norm_sub_norm_le z a,norm_nonneg c]
    have h3 : 1+‖z‖ ≤ 4*‖z-c‖ := by linarith [norm_sub_norm_le z c,norm_nonneg a]
    have pos (b : ℂ) (he : 1+‖z‖ ≤ 4*‖b‖) : 0 < ‖b‖ := by linarith
    have comp := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 1+‖z‖ ≤ 4*‖z‖) h2
      (by positivity) (by positivity)) (by positivity : 0 ≤ 1+‖z‖)
    have cube : (1+‖z‖)^3 ≤ 64*(‖z‖*‖z-a‖*‖z-c‖) := by
      calc (1+‖z‖)^3 = ((1+‖z‖)*(1+‖z‖))*(1+‖z‖) := by ring
           _ ≤ (4*‖z‖*(4*‖z-a‖))*(1+‖z‖) := comp
           _ ≤ (4*‖z‖*(4*‖z-a‖))*(4*‖z-c‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
           _ = _ := by ring
    change ‖(z*(z-a)*(z-c))⁻¹‖ ≤ 64 * ‖(1+‖z‖)^(-(3:ℝ))‖
    rw [norm_inv,norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.rpow_neg (by positivity)]
    norm_cast
    have hpos : 0 < ‖z‖*‖z-a‖*‖z-c‖ := mul_pos (mul_pos (by linarith) (pos _ h2)) (pos _ h3)
    rw [← one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ hpos (by positivity)).mpr (by simpa using cube)
  exact first.integrable_of_isBigO_cocompact tail ((integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℂ : ℝ) < 3)).integrableAtFilter _)

theorem triple_mass_pos_finite {a c : ℕ} (ha : 0 < a) (hac : a<c) (σ : ℚ →+* ℂ) :
    let M := (triplePair a c).C.mass σ 2
      ((inField ℚ 0 (Polynomial.X * (Polynomial.X - Polynomial.C (a:ℚ)) * (Polynomial.X - Polynomial.C (c:ℚ))))⁻¹)
      (variableFn ℚ 0)
    0 < M ∧ M < ⊤ := by
  dsimp only
  rw [triple_mass]
  let f := fun z : ℂ => (z*(z-(a:ℂ))*(z-(c:ℂ)))⁻¹
  have inte : Integrable f volume := integrable_three_kernel _ _ (by exact_mod_cast ha.ne') (by exact_mod_cast (ha.trans hac).ne') (by exact_mod_cast hac.ne)
  constructor
  · apply pos_iff_ne_zero.mpr
    intro zero
    have ae := (lintegral_eq_zero_iff' inte.aestronglyMeasurable.enorm).mp zero
    obtain ⟨z,nz⟩ := (ae.and ((volume.ae_ne (0:ℂ)).and ((volume.ae_ne (a:ℂ)).and (volume.ae_ne (c:ℂ))))).exists
    have a0 : f z = 0 := enorm_eq_zero.mp nz.1
    exact (inv_ne_zero (mul_ne_zero (mul_ne_zero nz.2.1 (sub_ne_zero.mpr nz.2.2.1)) (sub_ne_zero.mpr nz.2.2.2))) a0
  · exact inte.hasFiniteIntegral
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set AlgebraicGeometry
open scoped ENNReal
namespace SharpMordellP1

/-- The mass of the symmetric cubic differential on the line punctured at 0, 1, ∞. -/
def cubicPeriod : ℝ≥0∞ := ∫⁻ t : ℂ, ‖((t*(t-1))^2)⁻¹‖ₑ ^ (2/3:ℝ)

theorem cubic_jacobian (d w : ℂ) :
    ENNReal.ofReal (‖d‖^2) * ‖w‖ₑ ^ (2/3:ℝ) = ‖d^3*w‖ₑ ^ (2/3:ℝ) := by
  rw [enorm_mul,enorm_pow,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_natCast_mul,
    show ((3:ℕ):ℝ)*(2/3)=2 by norm_num, ENNReal.rpow_two]
  rw [ENNReal.ofReal_pow (norm_nonneg d),ofReal_norm]

/-- Change variables by the Möbius transformation z ↦ (a−c)z/[a(z−c)].
The only triple-dependent factor is |a c (c−a)| to the power 2/3. -/
theorem normalized_cubic_integral (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) :
    cubicPeriod = ‖a*c*(c-a)‖ₑ ^ (2/3:ℝ) *
      ∫⁻ z : ℂ, ‖((z*(z-a)*(z-c))^2)⁻¹‖ₑ ^ (2/3:ℝ) := by
  let r := (a-c)/a
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hac) ha
  let f := fun z : ℂ => r*z/(z-c)
  let d := fun z : ℂ => -(r*c)/(z-c)^2
  let W := fun t : ℂ => ((t*(t-1))^2)⁻¹
  have deriv (z : ℂ) (hz : z ∈ ({c}ᶜ : Set ℂ)) : HasDerivAt f (d z) z := by
    have he := ((hasDerivAt_id z).const_mul r).div ((hasDerivAt_id z).sub_const c) (sub_ne_zero.mpr hz)
    convert he using 1
    · rfl
    · dsimp [d]; ring
  have inj : InjOn f ({c}ᶜ : Set ℂ) := by
    intro z hz y hy h
    change r*z/(z-c)=r*y/(y-c) at h
    have eq := (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hy)).mp h
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero hr hc) (b:=z-y) (c:=0))
    linear_combination -eq
  have im : f '' ({c}ᶜ : Set ℂ) = {r}ᶜ := by
    ext y
    change (∃ z, z ≠ c ∧ f z=y) ↔ y ≠ r
    constructor
    · rintro ⟨z,hz,e⟩ rfl
      have eq := (div_eq_iff (sub_ne_zero.mpr hz)).mp e
      exact (mul_ne_zero hr hc) (by linear_combination eq)
    · intro h
      let z := y*c/(y-r)
      have yz : y-r ≠ 0 := sub_ne_zero.mpr h
      have nz : z ≠ c := by
        intro e
        have eq := (div_eq_iff yz).mp e
        exact (mul_ne_zero hr hc) (by linear_combination eq)
      refine ⟨z,nz,(div_eq_iff (sub_ne_zero.mpr nz)).mpr ?_⟩
      dsimp [z]
      field_simp
      ring
  have jac := RemainingDiscForms.complex_chart_jacobian (measurableSet_singleton c).compl deriv inj
    (fun t => ‖W t‖ₑ ^ (2/3:ℝ))
  rw [im,restrict_compl_singleton,restrict_compl_singleton] at jac
  change (∫⁻ t : ℂ, ‖W t‖ₑ ^ (2/3:ℝ)) = _
  rw [jac,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (show ‖a*c*(c-a)‖ₑ ≠ ⊤ from enorm_ne_top))]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0:ℂ),volume.ae_ne a,volume.ae_ne c] with z z0 za zc
  have za' := sub_ne_zero.mpr za
  have zc' := sub_ne_zero.mpr zc
  have fone : f z-1= -c*(z-a)/(a*(z-c)) := by
    dsimp [f,r]
    field_simp
    ring
  have fs : f z ≠ 0 := div_ne_zero (mul_ne_zero hr z0) zc'
  have fo : f z-1 ≠ 0 := fone.trans_ne (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) za') (mul_ne_zero ha zc'))
  have algebra : d z ^ 3 * W (f z) = (a*c*(c-a))*((z*(z-a)*(z-c))^2)⁻¹ := by
    dsimp only [W]
    rw [fone]
    dsimp [d,f,r]
    field_simp [sub_ne_zero.mpr hac]
    ring
  rw [cubic_jacobian,algebra,enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- Exact archive mass of the symmetric cubic differential for the specified three marks. -/
theorem triple_cubic_mass {a c : ℕ} (ha : 0<a) (hac : a<c) (σ : ℚ →+* ℂ) :
    ‖(a:ℂ)*c*(c-a)‖ₑ ^ (2/3:ℝ) *
      (triplePair a c).C.mass σ 3
        ((inField ℚ 0 ((Polynomial.X * (Polynomial.X - Polynomial.C (a:ℚ)) * (Polynomial.X - Polynomial.C (c:ℚ)))^2))⁻¹)
        (variableFn ℚ 0) = cubicPeriod := by
  let p : Polynomial ℚ := Polynomial.X * (Polynomial.X - Polynomial.C (a:ℚ)) * (Polynomial.X - Polynomial.C (c:ℚ))
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
  have eq := mass_rational ℚ σ 3 1 (p^2) (pow_ne_zero _ hp)
  change _ * (curve ℚ).mass σ 3 ((inField ℚ 0 (p^2))⁻¹) (variableFn ℚ 0) = _
  rw [show (inField ℚ 0 (p^2))⁻¹ = inField ℚ 0 1 / inField ℚ 0 (p^2) by rw [map_one,one_div],eq]
  have eval (T : ℂ) : (p^2).eval₂ σ T = (T*(T-(a:ℂ))*(T-(c:ℂ)))^2 := by
    dsimp only [p]
    rw [Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.eval₂_mul,Polynomial.eval₂_sub,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_C,map_natCast,map_natCast]
  simp only [Polynomial.eval₂_one,one_div,eval,Nat.cast_ofNat]
  exact (normalized_cubic_integral (a:ℂ) (c:ℂ) (by exact_mod_cast ha.ne') (by exact_mod_cast (ha.trans hac).ne') (by exact_mod_cast hac.ne)).symm
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SharpMordellP1

private def weight (z : ℂ) : ℝ := ‖z‖ ^ (-(4/3):ℝ)

private theorem weight_local (a : ℂ) : LocallyIntegrable (fun z : ℂ => weight (z-a)) volume := by
  have base : LocallyIntegrable weight volume := by
    apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=4/3) (by norm_num) (by norm_num)
    · exact Eventually.of_forall fun z => by simp [weight, Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (continuous_norm.measurable.pow_const (-(4/3):ℝ)).aestronglyMeasurable
  rw [locallyIntegrable_iff]
  intro K hk
  let e := Homeomorph.subRight a
  have me := ((measurePreserving_sub_right volume a).integrableOn_comp_preimage e.measurableEmbedding).mpr
    (base.integrableOn_isCompact (hk.image e.continuous))
  have eq : (fun x : ℂ => x-a) ⁻¹' (e '' K) = K := e.injective.preimage_image K
  rwa [eq] at me

private theorem weight_integrable : Integrable (fun z : ℂ => weight z * weight (z-1)) volume := by
  let d : ℝ := -(4/3)
  have nn (z : ℂ) : 0 ≤ weight z := Real.rpow_nonneg (norm_nonneg _) _
  let A : ℝ := (1/2:ℝ)^d
  have An : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have bound (z : ℂ) (h : 1/2 ≤ ‖z‖) : weight z ≤ A := Real.rpow_le_rpow_of_nonpos (by norm_num) h (by norm_num [d])
  have loc : LocallyIntegrable (fun z : ℂ => weight z * weight (z-1)) volume := by
    have l0 : LocallyIntegrable weight volume := by simpa using weight_local 0
    apply ((l0.add (weight_local 1)).smul A).mono (by unfold weight; fun_prop)
    filter_upwards with z
    change ‖weight z * weight (z-1)‖ ≤ ‖A*(weight z+weight (z-1))‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn _) (nn _)),abs_of_nonneg (mul_nonneg An (add_nonneg (nn _) (nn _)))]
    have sep : 1 ≤ ‖z‖ + ‖z-1‖ := by
      have h := norm_sub_norm_le (1:ℂ) z
      rw [norm_sub_rev,norm_one] at h
      linarith
    rcases le_total (1/2:ℝ) ‖z‖ with h|h
    · nlinarith only [mul_le_mul_of_nonneg_right (bound _ h) (nn (z-1)),mul_nonneg An (nn z)]
    · nlinarith only [mul_le_mul_of_nonneg_left (bound (z-1) (by linarith)) (nn z),mul_nonneg An (nn (z-1))]
  let g := fun z : ℂ => (1+‖z‖)^(-(8/3):ℝ)
  have tail : (fun z : ℂ => weight z * weight (z-1)) =O[cocompact ℂ] g := by
    apply Asymptotics.IsBigO.of_bound ((1/4:ℝ)^d * (1/4:ℝ)^d)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (3:ℝ)] with z hz
    let N := 1+‖z‖
    have Np : 0<N := by dsimp [N]; positivity
    have one (w : ℂ) (h : (1/4)*N ≤ ‖w‖) : weight w ≤ (1/4:ℝ)^d * N^d := by
      rw [←Real.mul_rpow (by norm_num) Np.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) Np) h (by norm_num [d])
    have h0 := one z (by dsimp [N]; linarith)
    have h1 := one (z-1) (by dsimp [N]; have h := norm_sub_norm_le z (1:ℂ); rw [norm_one] at h; linarith)
    have le := mul_le_mul h0 h1 (nn _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg Np.le _))
    have tg : N^(-(8/3):ℝ) = N^d * N^d := by rw [←Real.rpow_add Np]; norm_num [d]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn _) (nn _)),Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg Np.le _),tg]
    linarith only [le,show ((1/4:ℝ)^d*N^d)*((1/4:ℝ)^d*N^d) = ((1/4:ℝ)^d*(1/4:ℝ)^d)*(N^d*N^d) by ring]
  exact loc.integrable_of_isBigO_cocompact tail ((integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℂ : ℝ)<8/3)).integrableAtFilter _)

theorem cubicPeriod_pos_finite : 0 < cubicPeriod ∧ cubicPeriod < ⊤ := by
  let f := fun z : ℂ => weight z * weight (z-1)
  have eq (z : ℂ) : ‖((z*(z-1))^2)⁻¹‖ₑ ^ (2/3:ℝ) = ‖f z‖ₑ := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← ofReal_norm]
    congr 1
    have e : -((2:ℕ):ℝ)*(2/3) = -(4/3:ℝ) := by norm_num
    rw [norm_inv,norm_pow,←Real.rpow_natCast,←Real.rpow_neg (norm_nonneg _),←Real.rpow_mul (norm_nonneg _),show -((2:ℕ):ℝ)*(2/3)=-(4/3:ℝ) from e,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))).symm
  change 0 < (∫⁻ z : ℂ, _) ∧ (∫⁻ z : ℂ, _) < ⊤
  simp_rw [eq]
  refine ⟨pos_iff_ne_zero.mpr ?_,weight_integrable.hasFiniteIntegral⟩
  intro zero
  have ae := (lintegral_eq_zero_iff' weight_integrable.aestronglyMeasurable.enorm).mp zero
  obtain ⟨z,hz,hn,ho⟩ := (ae.and ((volume.ae_ne (0:ℂ)).and (volume.ae_ne (1:ℂ)))).exists
  exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ho)) _)).ne' (enorm_eq_zero.mp hz)
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped ENNReal
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F] {L : Type} [Field L]

theorem chartPoint_over (i : Fin 2) (σ : F →+* L) (a : L) :
    (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom σ a)) ≫ chart F i) ≫ (curve F).hom =
      Spec.map (CommRingCat.ofHom σ) := by
  change (_ ≫ chart F i) ≫ hom F = _
  rw [Category.assoc,chart_over,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext1 c
  simp

theorem reciprocal_value {q : Spec (.of L) ⟶ (curve F).X} {T : L} (hT : T ≠ 0)
    (h : StalkValue F q (variableFn F 1) T) : StalkValue F q (variableFn F 0) T⁻¹ := by
  have one : StalkValue F q 1 1 := ⟨⟨1,map_one _,map_one _⟩⟩
  simpa only [one_div,←eq_inv_of_mul_eq_one_left (reciprocal F)] using value_div F one h hT

theorem reciprocal_point (a : F) (ha : a ≠ 0) :
    point F 1 a⁻¹ = point F 0 a := by
  apply Subtype.ext
  have val := reciprocal_value F (inv_ne_zero ha) (q:=(point F 1 a⁻¹).val)
    (T:=a⁻¹) (by simpa [variableFn,point,sectionAt] using polynomial_value F 1 (Polynomial.evalRingHom a⁻¹) Polynomial.X)
  have eq := value_determines_point F (RingHom.id F) ((point F 1 a⁻¹).property.trans (by simp)) val
  rw [inv_inv] at eq
  exact eq

/-- The archive mass in the local coordinate at infinity, for rational coefficients. -/
theorem mass_at_infinity (σ : F →+* ℂ) (m : ℕ) (p d : Polynomial F) (hd : d ≠ 0) :
    (curve F).mass σ m (inField F 1 p / inField F 1 d) (variableFn F 1) =
      ∫⁻ T : ℂ, ‖p.eval₂ σ T / d.eval₂ σ T‖ₑ ^ (2 / m : ℝ) := by
  classical
  have ae : ∀ᵐ T : ℂ, d.eval₂ σ T ≠ 0 := by
    apply ae_iff.mpr
    have h := Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff σ.injective).mpr hd)
    simpa [Polynomial.IsRoot,Polynomial.eval_map] using h.measure_zero volume
  unfold SmoothCurve.mass
  apply lintegral_congr_ae
  filter_upwards [ae,volume.ae_ne (0:ℂ)] with T hden hT
  let φ := Polynomial.eval₂RingHom σ T
  let q := Spec.map (CommRingCat.ofHom φ) ≫ chart F 1
  let z := p.eval₂ σ T / d.eval₂ σ T
  let u := variableFn F 1
  let s := inField F 1 p / inField F 1 d
  have atq : StalkValue F q u T := by simpa [u,variableFn,φ] using polynomial_value F 1 φ Polynomial.X
  have coeff : StalkValue F q s z := value_div F (polynomial_value F 1 φ p) (polynomial_value F 1 φ d) hden
  let fibre := {w : (Spec (.of ℂ) ⟶ (curve F).X) × ℂ //
    w.1 ≫ (curve F).hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue w.1 u T ∧ HasValue w.1 s w.2}
  let w₀ : fibre := ⟨(q,z),chartPoint_over F 1 σ T,atq.witness,coeff.witness⟩
  change (∑' w : fibre, ‖w.val.2‖ₑ ^ (2/m:ℝ)) = ‖z‖ₑ ^ (2/m:ℝ)
  apply tsum_eq_single w₀
  intro w h
  exfalso
  apply h
  have e := (value_determines_point F σ w.property.1 (reciprocal_value F hT ⟨w.property.2.1⟩)).trans
    (value_determines_point F σ (chartPoint_over F 1 σ T) (reciprocal_value F hT atq)).symm
  apply Subtype.ext
  apply Prod.ext e
  have vw : StalkValue F w.val.1 s w.val.2 := ⟨w.property.2.2⟩
  rw [e] at vw
  exact value_unique F vw coeff
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal
namespace SharpMordellP1

theorem pointed_cubic_integral (a c : ℂ) (ha : a≠0) (hc : c≠0) (ne : a≠c) :
    ‖a*c*(c-a)‖ₑ^(2/3:ℝ) * (∫⁻ t : ℂ, ‖(((1-a*t)*(1-c*t))^2)⁻¹‖ₑ^(2/3:ℝ)) = cubicPeriod := by
  let k := -(a*c)/(c-a)
  let l := c/(c-a)
  let f := fun z : ℂ => k*z+l
  have ca : c-a≠0 := sub_ne_zero.mpr ne.symm
  have kn : k≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hc)) ca
  have hf (t : ℂ) (_ : t∈(univ : Set ℂ)) : HasDerivAt f k t := by
    simpa [f] using ((hasDerivAt_id t).const_mul k).add_const l
  have inj : Function.Injective f := fun x y e => mul_left_cancel₀ kn (add_right_cancel e)
  have sur : Function.Surjective f := fun y => ⟨(y-l)/k,by dsimp [f]; field_simp; ring⟩
  have j := RemainingDiscForms.complex_chart_jacobian MeasurableSet.univ hf inj.injOn
    (fun t => ‖((t*(t-1))^2)⁻¹‖ₑ ^ (2/3:ℝ))
  rw [image_univ,sur.range_eq,Measure.restrict_univ] at j
  change _ = ∫⁻ z : ℂ, _
  rw [j,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (show ‖a*c*(c-a)‖ₑ ≠ ⊤ from enorm_ne_top))]
  apply lintegral_congr
  intro z
  have fe : f z = c*(1-a*z)/(c-a) := by dsimp [f,k,l]; field_simp; ring
  have fe' : f z-1 = a*(1-c*z)/(c-a) := by rw [fe]; field_simp; ring
  have eq : k^3 * ((f z*(f z-1))^2)⁻¹ = -(a*c*(c-a)) * (((1-a*z)*(1-c*z))^2)⁻¹ := by
    by_cases az : 1-a*z=0
    · rw [fe',fe,az]; simp
    by_cases cz : 1-c*z=0
    · rw [fe',cz]; simp
    rw [fe',fe]
    dsimp [k]
    field_simp
  rw [cubic_jacobian,eq]
  simp only [enorm_mul,enorm_neg,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤2/3)]
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory Polynomial MeasureTheory
open scoped ENNReal
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1

def cubicDen (a c : ℚ) : Polynomial ℚ :=
  (1 - Polynomial.C a * Polynomial.X) * (1 - Polynomial.C c * Polynomial.X)

def cubicCoefficient (a c : ℕ) : (curve ℚ).field :=
  (inField ℚ 1 ((cubicDen a c)^2))⁻¹

theorem cubicDen_zero (a c : ℚ) : (cubicDen a c).eval 0 = 1 := by simp [cubicDen]

/-- In the uniformizer at infinity the cubic coefficient takes the value one. -/
theorem cubicCoefficient_value (a c : ℕ) :
    StalkValue ℚ (point ℚ 1 0).val (cubicCoefficient a c) 1 := by
  let q := (point ℚ 1 0).val
  have h : StalkValue ℚ q (inField ℚ 1 ((cubicDen a c)^2)) 1 := by
    have v : StalkValue ℚ q (inField ℚ 1 ((cubicDen a c)^2)) (((cubicDen a c)^2).eval 0) :=
      polynomial_value ℚ 1 (Polynomial.evalRingHom 0) _
    rwa [eval_pow,cubicDen_zero,one_pow] at v
  have one : StalkValue ℚ q 1 1 := ⟨⟨1,map_one _,map_one _⟩⟩
  simpa [cubicCoefficient] using value_div ℚ one h one_ne_zero

theorem pointed_mass {a c : ℕ} (ha : 0<a) (hac : a<c) (σ : ℚ →+* ℂ) :
    ‖(a:ℂ)*c*(c-a)‖ₑ ^ (2/3:ℝ) *
        (triplePair a c).C.mass σ 3 (cubicCoefficient a c) (variableFn ℚ 1) = cubicPeriod := by
  let d := cubicDen (a:ℚ) c
  have dn : d≠0 := by have h := cubicDen_zero a c; intro e; change d.eval 0=1 at h; simp [e] at h
  change _ * (curve ℚ).mass σ 3 ((inField ℚ 1 (d^2))⁻¹) (variableFn ℚ 1) = _
  rw [show (inField ℚ 1 (d^2))⁻¹ = inField ℚ 1 1 / inField ℚ 1 (d^2) by rw [map_one,one_div],
    mass_at_infinity ℚ σ 3 1 (d^2) (pow_ne_zero _ dn)]
  have ev (t : ℂ) : (d^2).eval₂ σ t = ((1-(a:ℂ)*t)*(1-(c:ℂ)*t))^2 := by
    dsimp only [d,cubicDen]
    rw [eval₂_pow,eval₂_mul,eval₂_sub,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_one,eval₂_C,eval₂_C,eval₂_X,map_natCast,map_natCast]
  simp only [eval₂_one,one_div,ev,Nat.cast_ofNat]
  exact pointed_cubic_integral (a:ℂ) (c:ℂ) (by exact_mod_cast ha.ne') (by exact_mod_cast (ha.trans hac).ne') (by exact_mod_cast hac.ne)

end SharpMordellP1

end

/-! ## A parameter and a cubic section at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000
open AlgebraicGeometry CategoryTheory Polynomial
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- Laurent expansion in the reciprocal coordinate at the distinguished point. -/
def expansion : (curve F).field →ₐ[F] F⸨X⸩ := by
  let _ := (inField F 1).toAlgebra
  let _ := field_fractions F 1
  let j : (curve F).field →+* F⸨X⸩ := IsFractionRing.lift (Polynomial.algebraMap_hahnSeries_injective (R:=F) ℤ)
  refine { j with commutes' := ?_ }
  intro a
  rw [← RingHom.congr_fun (inField_constants F 1) a]
  change j (algebraMap (Polynomial F) (curve F).field (C a)) = _
  rw [IsFractionRing.lift_algebraMap]
  change (((Polynomial.C a : Polynomial F) : PowerSeries F) : F⸨X⸩) = _
  rw [Polynomial.coe_C,PowerSeries.coe_C,LaurentSeries.algebraMap_apply]

theorem expansion_pol (p : Polynomial F) :
    expansion F (inField F 1 p) = ((p : PowerSeries F) : F⸨X⸩) := by
  let _ := (inField F 1).toAlgebra
  let _ := field_fractions F 1
  change IsFractionRing.lift (K:=(curve F).field) (Polynomial.algebraMap_hahnSeries_injective (R:=F) ℤ)
    (algebraMap (Polynomial F) (curve F).field p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem expansion_parameter : expansion F (variableFn F 1) = HahnSeries.single 1 1 := by
  rw [variableFn,expansion_pol,Polynomial.coe_X,PowerSeries.coe_X]

theorem expansion_pole : expansion F (variableFn F 0) = RemainingDiscForms.linePole F := by
  have eq := congrArg (expansion F) (reciprocal F)
  rw [map_mul, map_one,expansion_parameter] at eq
  rw [eq_inv_of_mul_eq_one_left eq]
  rw [RemainingDiscForms.linePole,← zpow_neg_one,← RatFunc.single_zpow]

private theorem eval_order {p : Polynomial F} (hn : p ≠ 0) :
    0 ≤ (expansion F (inField F 1 p)).order ∧
      ((expansion F (inField F 1 p)).order = 0 ↔ p.eval 0 ≠ 0) := by
  rw [expansion_pol]
  let s : F⸨X⸩ := ((p : PowerSeries F) : F⸨X⸩)
  have nz : s ≠ 0 := fun h => hn ((Polynomial.algebraMap_hahnSeries_injective (R:=F) ℤ)
    (show algebraMap (Polynomial F) F⸨X⸩ p = algebraMap (Polynomial F) F⸨X⸩ 0 by rw [map_zero]; exact h))
  have low (i : ℤ) (hi : i<0) : s.coeff i=0 := by simp [s, PowerSeries.coeff_coe,hi]
  have c0 : s.coeff 0 = p.eval 0 := by simp [s, PowerSeries.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  have pos : 0 ≤ s.order := le_of_not_gt fun h => (HahnSeries.coeff_order_eq_zero.not.mpr nz) (low _ h)
  refine ⟨pos,?_,?_⟩
  · intro h
    rw [←c0,←h]
    exact HahnSeries.coeff_order_eq_zero.not.mpr nz
  · intro h
    exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (c0.trans_ne h)) pos

/-- A reduced fraction is regular at infinity exactly when its denominator in
the reciprocal coordinate has nonzero constant coefficient. -/
theorem expansion_isExpansion : IsExpansion (point F 1 0) (expansion F) := by
  refine ⟨⟨variableFn F 1,by rw [expansion_parameter,HahnSeries.order_single one_ne_zero]⟩,?_⟩
  intro f
  by_cases z : f=0
  · subst f
    simp [map_zero,localRing]
  let _ := (inField F 1).toAlgebra
  let _ := field_fractions F 1
  obtain ⟨p,q,red,r⟩ := IsFractionRing.exists_reduced_fraction (Polynomial F) f
  rw [IsFractionRing.mk'_eq_div] at r
  change inField F 1 p / inField F 1 q = f at r
  have qn : (q : Polynomial F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  have pn : p ≠ 0 := by intro e; simp [e] at r; exact z r.symm
  have embed : Function.Injective (inField F 1) := IsFractionRing.injective (Polynomial F) (curve F).field
  have mp : expansion F (inField F 1 p) ≠ 0 := (_root_.map_ne_zero _).mpr (fun h => pn (embed (h.trans (map_zero _).symm)))
  have mq : expansion F (inField F 1 q) ≠ 0 := (_root_.map_ne_zero _).mpr (fun h => qn (embed (h.trans (map_zero _).symm)))
  have op := eval_order F pn
  have oq := eval_order F qn
  have val (b : Polynomial F) : StalkValue F (point F 1 0).val (inField F 1 b) (b.eval 0) :=
    polynomial_value F 1 _ b
  have ord : (expansion F f).order = (expansion F (inField F 1 p)).order - (expansion F (inField F 1 q)).order := by
    rw [←r,map_div₀,div_eq_mul_inv,HahnSeries.order_mul mp (inv_ne_zero mq),RemainingDiscForms.ord_inv mq,sub_eq_add_neg]
  by_cases hq : (q:Polynomial F).eval 0 ≠ 0
  · obtain ⟨b,eb,_⟩ := (value_div F (val p) (val q) hq).witness
    exact iff_of_true (by rw [ord,oq.2.mpr hq,sub_zero]; exact op.1) ⟨b,eb.trans r⟩
  · have eq := not_not.mp hq
    have hp : p.eval 0 ≠ 0 := by
      intro e
      apply Polynomial.not_isUnit_X (R:=F)
      exact red (Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])) (Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
    have bad : ¬ f ∈ localRing (point F 1 0).centre := by
      have inv : inField F 1 q / inField F 1 p = f⁻¹ := by rw [←r,inv_div]
      have vanish := (value_zero_iff F (value_div F (val q) (val p) hp)).mpr (by rw [eq,zero_div])
      change VanishesAt (point F 1 0).centre (inField F 1 q / inField F 1 p) at vanish
      rw [inv] at vanish
      obtain ⟨b,hb,eb⟩ := vanish
      rintro ⟨a,ea⟩
      have ab : a*b=1 := IsFractionRing.injective ((curve F).X.presheaf.stalk (point F 1 0).centre) (curve F).field (by rw [map_mul,ea,eb,map_one,mul_inv_cancel₀ z])
      exact hb (isUnit_iff_exists_inv.mpr ⟨a,(mul_comm _ _).trans ab⟩)
    exact iff_of_false (by rw [ord,op.2.mpr hp]; have h := mt oq.2.mp hq; omega) bad

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open AlgebraicGeometry Polynomial
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem infinity_parameter : IsParameter (point F 1 0) (variableFn F 1) := by
  let t := variableFn F 1
  let j := expansion F
  let x := point F 1 0
  have hj : IsExpansion x j := expansion_isExpansion F
  have ot : (j t).order = 1 := by rw [show j t = _ from expansion_parameter F,HahnSeries.order_single one_ne_zero]
  have jn : j t ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at ot; contradiction
  have tn : t≠0 := fun h => jn (h ▸ j.map_zero)
  intro f
  by_cases fn : f=0
  · subst f
    exact iff_of_true ⟨0,(IsLocalRing.maximalIdeal _).zero_mem,map_zero _⟩ ⟨0,(localRing x.centre).zero_mem,(mul_zero _).symm⟩
  rw [RemainingDiscForms.vanishes_order hj fn]
  constructor
  · intro pos
    refine ⟨f/t,(hj.2 _).mp ?_,by change f=t*(f/t); field_simp⟩
    rw [map_div₀,div_eq_mul_inv,HahnSeries.order_mul ((_root_.map_ne_zero _).mpr fn) (inv_ne_zero jn),
      RemainingDiscForms.ord_inv jn,ot]
    omega
  · rintro ⟨b,hb,he⟩
    have bn : b≠0 := by rintro rfl; simp at he; contradiction
    have ho := (hj.2 _).mpr hb
    change f=t*b at he
    rw [he,map_mul,HahnSeries.order_mul jn ((_root_.map_ne_zero _).mpr bn),ot]
    omega

theorem expansion_affine_pol (p : Polynomial F) :
    expansion F (inField F 0 p) = aeval (RemainingDiscForms.linePole F) p := by
  rw [←inField_aeval]
  change expansion F (aeval (variableFn F 0) p) = _
  rw [←aeval_algHom_apply,expansion_pole]

theorem expansion_in_fraction_field (f : (curve F).field) :
    expansion F f ∈ Subfield.closure ((RemainingDiscForms.lineRing F : Subalgebra F F⸨X⸩) : Set F⸨X⸩) := by
  let _ := (inField F 0).toAlgebra
  let _ := field_fractions F 0
  obtain ⟨p,q,_,e⟩ := IsFractionRing.div_surjective (Polynomial F) f
  change inField F 0 p/inField F 0 q = f at e
  rw [←e,map_div₀,expansion_affine_pol,expansion_affine_pol]
  exact div_mem (Subfield.subset_closure ⟨p,rfl⟩) (Subfield.subset_closure ⟨q,rfl⟩)

/-- The finite-place three-point test on the Laurent image of the scheme's own parameter. -/
theorem integral_three_point (m : ℕ) (v : AbsoluteValue F ℝ) (p : Polynomial F)
    (deg : p.natDegree ≤ m) (int : ∀ i, v (p.coeff i) ≤ 1) :
    let t := expansion F (variableFn F 1)
    IsIntegralForm m (RemainingDiscForms.lineRing F)
      ((aeval t p / (t*(1-t))^m) * (LaurentSeries.derivative F t)^m) v := by
  dsimp only
  apply Wave12Pair3.isIntegralForm_three_point _ _ _ _ (expansion_in_fraction_field F _)
  · rw [expansion_parameter]; exact HahnSeries.single_ne_zero one_ne_zero
  · intro eq
    rw [expansion_parameter] at eq
    have h := congrArg HahnSeries.order eq
    simp [HahnSeries.order_single one_ne_zero] at h
  · exact deg
  · exact int
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Polynomial
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1

private theorem reciprocal_linear_factor {F : Type} [Field F] (v : PrimeSpectrum (Polynomial F))
    (a : F) (ha : a ≠ 0) (h : 1-Polynomial.C a * Polynomial.X ∈ v.asIdeal) :
    Polynomial.X-Polynomial.C a⁻¹ ∈ v.asIdeal := by
  have e : Polynomial.C (-a⁻¹) * (1-Polynomial.C a * Polynomial.X) = Polynomial.X-Polynomial.C a⁻¹ := by
    calc _ = -(Polynomial.C a⁻¹) + Polynomial.C (a⁻¹*a)*Polynomial.X := by rw [map_neg,map_mul]; ring
         _ = _ := by rw [inv_mul_cancel₀ ha,map_one,one_mul]; ring
  rw [←e]
  exact v.asIdeal.mul_mem_left _ h

theorem cubic_section {a c : ℕ} (ha : 0<a) (hac : a<c) :
    IsSection (triplePair a c).x ((triplePair a c).Δ : Set (triplePair a c).C.X) 3
      (variableFn ℚ 1) (cubicCoefficient a c) 1 := by
  let P := triplePair a c
  let t := variableFn ℚ 1
  let s := cubicCoefficient a c
  have inmarks (i : Fin 3) : (point ℚ 0 (three a c i)).centre ∈ P.Δ := by
    classical
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨?_,?_,one_ne_zero⟩
  · apply (Submodule.mem_iInf _).mpr
    intro y
    apply (Submodule.mem_iInf _).mpr
    intro hy
    have away (i : Fin 3) : y ≠ (point ℚ 0 (three a c i)).centre := fun e => hy (e ▸ inmarks i)
    obtain ⟨v,ev⟩ := away_from_zero ℚ (y:=y) (away 0)
    have nozero (b : ℚ) (bn : b≠0) (off : y ≠ (point ℚ 0 b).centre) :
        1-Polynomial.C b * Polynomial.X ∉ v.asIdeal := by
      intro bad
      have atRoot := centre_of_linear_factor ℚ 1 v b⁻¹ (reciprocal_linear_factor v b bn bad)
      rw [reciprocal_point ℚ b bn] at atRoot
      exact off (ev.symm.trans atRoot)
    have ea := nozero (a:ℚ) (by exact_mod_cast ha.ne') (away 1)
    have ec := nozero (c:ℚ) (by exact_mod_cast (ha.trans hac).ne') (away 2)
    have nd : cubicDen a c ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ea ec
    have nd2 : (cubicDen a c)^2 ∉ v.asIdeal := by
      rw [pow_two]
      exact fun h => (v.isPrime.mem_or_mem h).elim nd nd
    have reg : s ∈ localRing y := by
      rw [←ev]
      change (inField ℚ 1 ((cubicDen a c)^2))⁻¹ ∈ @localRing (curve ℚ).X _ (chart ℚ 1 v)
      simpa only [map_one, one_div] using regular_fraction_at ℚ 1 v 1 ((cubicDen a c)^2) nd2
    have rt : t ∈ localRing y := by
      rw [←ev]
      change inField ℚ 1 Polynomial.X ∈ @localRing (curve ℚ).X _ (chart ℚ 1 v)
      simpa only [map_one,div_one] using regular_fraction_at ℚ 1 v Polynomial.X 1 (v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top)
    apply Submodule.subset_span
    exact ⟨s,reg,fun _ => t,fun _ => rt,rfl⟩
  · have hv := cubicCoefficient_value a c
    obtain ⟨b,hb,eb⟩ := hv.witness
    rw [map_one]
    apply (value_zero_iff ℚ (q:=(point ℚ 1 0).val) (a:=0) ?_).mpr rfl
    refine ⟨b-1,?_,?_⟩
    · rw [map_sub,hb,map_one]
      rfl
    · change (Scheme.stalkClosedPointTo _).hom (b-1) = 0
      rw [map_sub,map_one]
      exact sub_eq_zero.mpr eb
end SharpMordellP1

end

/-! ## The attained disc height of the primitive triple -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Polynomial
open scoped IntermediateField
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- A generator with a pole at infinity is an affine coordinate. The field-degree
formula bounds both degrees of the reduced fraction by one. -/
theorem affine_of_generator (w : (curve F).field) (gen : F⟮w⟯ = ⊤)
    (pole : w ∉ localRing (point F 1 0).centre) :
    ∃ A B : F, A ≠ 0 ∧ w = algebraMap F _ A * variableFn F 0 + algebraMap F _ B := by
  let K := (curve F).field
  let g := algebraMap F K
  let _ := (inField F 0).toAlgebra
  let _ := field_fractions F 0
  let _ : IsScalarTower F (Polynomial F) K :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (inField_constants F 0) a).symm
  let e₀ := IsLocalization.algEquiv (nonZeroDivisors (Polynomial F)) K (RatFunc F)
  let e := e₀.restrictScalars F
  let W := e w
  have h : F⟮W⟯ = ⊤ := by
    have m := IntermediateField.adjoin_map F {w} e.toAlgHom
    rw [Set.image_singleton,gen] at m
    change (⊤ : IntermediateField F K).map e.toAlgHom = F⟮W⟯ at m
    rw [←m]
    apply top_unique
    intro a _
    obtain ⟨u,rfl⟩ := e.surjective a
    exact ⟨u,trivial,rfl⟩
  have degree := W.finrank_eq_max_natDegree
  rw [h,IntermediateField.finrank_top] at degree
  have maxle : max W.num.natDegree W.denom.natDegree ≤ 1 := degree.ge
  obtain ⟨a,b,hp⟩ := exists_eq_X_add_C_of_natDegree_le_one (max_le_iff.mp maxle).1
  obtain ⟨k,l,hq⟩ := exists_eq_X_add_C_of_natDegree_le_one (max_le_iff.mp maxle).2
  let u := variableFn F 0
  let t := variableFn F 1
  have ein (p : Polynomial F) : e.symm (algebraMap (Polynomial F) (RatFunc F) p) = inField F 0 p := e₀.symm.commutes p
  have e0 (v b : F) : inField F 0 (C v * Polynomial.X+C b) = g v*u+g b := by
    rw [map_add,map_mul]; change inField F 0 (C v)*u+inField F 0 (C b) = _
    rw [← RingHom.comp_apply (inField F 0) C v,← RingHom.comp_apply (inField F 0) C b,inField_constants]
  have form := congrArg e.symm W.num_div_denom
  rw [map_div₀,ein,ein,hp,hq,e0,e0] at form
  rw [show e.symm W = w from e.symm_apply_apply w] at form
  have regConst (z : F) : g z ∈ localRing (point F 1 0).centre := by
    obtain ⟨c,ec⟩ := RemainingDiscForms.constant_lift (C:=curve F) (point F 1 0).centre z
    exact ⟨c,ec⟩
  have kl : k = 0 := by
    by_contra kn
    let q := (point F 1 0).val
    have pv (v b : F) : StalkValue F q (g v + g b*t) v := by
      let p := C v + C b * Polynomial.X
      have vv : StalkValue F q (inField F 1 p) (p.eval 0) := polynomial_value F 1 (evalRingHom 0) p
      have pv : p.eval 0 = v := by simp [p]
      have vx : inField F 1 p = g v + g b*t := by
        change inField F 1 (C v + C b*Polynomial.X) = _
        rw [map_add,map_mul,← RingHom.comp_apply (inField F 1) C v,← RingHom.comp_apply (inField F 1) C b,inField_constants]
        rfl
      rwa [vx,pv] at vv
    have uv : u*t=1 := reciprocal F
    have tn : t≠0 := right_ne_zero_of_mul_eq_one uv
    have rev (v b : F) : (g v*u+g b)*t = g v+g b*t := by rw [add_mul,mul_assoc,uv,mul_one]
    have changed : (g a+g b*t)/(g k+g l*t) = w := by rw [←rev,←rev,mul_div_mul_right _ _ tn,form]
    obtain ⟨r,er,_⟩ := (value_div F (pv a b) (pv k l) kn).witness
    exact pole ⟨r,er.trans changed⟩
  have el : l ≠ 0 := by intro eq; exact W.denom_ne_zero (by simp [hq,kl,eq])
  rw [kl,map_zero,zero_mul,zero_add] at form
  refine ⟨a/l,b/l,?_,?_⟩
  · intro z
    have az := (div_eq_zero_iff.mp z).resolve_right el
    rw [az,map_zero,zero_mul,zero_add,←map_div₀] at form
    exact pole (form ▸ regConst (b/l))
  · rw [←form,map_div₀,map_div₀]
    change (g a*u+g b)/g l = g a/g l*u+g b/g l
    ring
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Polynomial NumberField Module
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood
namespace SharpMordellP1
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- Every permissible polynomial presentation gives roots among an affine image
of the original marks. Their projective difference height cannot increase. -/
theorem marked_diameter_le {n k : ℕ} (α : Fin n → F) {w : (curve F).field} {f : Polynomial F}
    (pol : (markedPair F α).IsPolynomial w f) (γ : Fin k → E)
    (split : f.map (algebraMap F E) = ∏ j, (Polynomial.X-C (γ j))) :
    diffHeight γ ≤ diffHeight (fun i => algebraMap F E (α i)) := by
  classical
  obtain ⟨A,B,hn,hw⟩ := affine_of_generator F w pol.1 pol.2.1
  let L : Polynomial F := C A * Polynomial.X + C B
  let g : Polynomial F := ∏ i, (Polynomial.X - C (A*α i+B))
  have coord : aeval (variableFn F 0) L = w := by simp [L,hw]
  have eval : aeval w g = inField F 0 (g.comp L) := by
    rw [←inField_aeval]
    change _ = aeval (variableFn F 0) (g.comp L)
    rw [aeval_comp,coord]
  have dv : f ∣ g := (pol.2.2.2 g).mpr (by
    intro y hy
    change y ∈ Finset.univ.image (fun i => (point F 0 (α i)).centre) at hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    change @VanishesAt (curve F).X _ (point F 0 (α i)).centre ((Polynomial.aeval w) g)
    apply (congrArg (fun v : (curve F).field => @VanishesAt (curve F).X _ (point F 0 (α i)).centre v) eval).mpr
    apply (polynomial_vanishes F 0 (α i) (g.comp L)).mpr
    rw [eval_comp]
    have el : L.eval (α i)=A*α i+B := by simp [L]
    rw [el]
    have d : Polynomial.X-C (A*α i+B) ∣ g := Finset.dvd_prod_of_mem (fun i => Polynomial.X-C (A*α i+B)) (Finset.mem_univ i)
    exact Polynomial.dvd_iff_isRoot.mp d)
  let φ := algebraMap F E
  have each (j : Fin k) : ∃ i : Fin n, γ j = φ A*φ (α i)+φ B := by
    have lin : Polynomial.X-C (γ j) ∣ f.map φ := split ▸ Finset.dvd_prod_of_mem (fun j => Polynomial.X-C (γ j)) (Finset.mem_univ j)
    have zero := Polynomial.dvd_iff_isRoot.mp (lin.trans (Polynomial.map_dvd φ dv))
    change (g.map φ).eval (γ j)=0 at zero
    simp only [g,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,eval_prod,eval_sub,eval_X,map_add,map_mul] at zero
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp zero
    refine ⟨i,?_⟩
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C] using sub_eq_zero.mp hi
  choose atMark hat using each
  let D := fun p : Fin n × Fin n => φ (α p.1)-φ (α p.2)
  let select := fun q : Fin k × Fin k => (atMark q.1,atMark q.2)
  have eq : (fun p : Fin k × Fin k => γ p.1-γ p.2) = (φ A) • (D ∘ select) := by
    funext ⟨i,j⟩
    change γ i - γ j = φ A*(φ (α (atMark i))-φ (α (atMark j)))
    rw [hat i,hat j]
    ring
  change Height.logHeight _ ≤ Height.logHeight D
  rw [eq,Height.logHeight_smul_eq_logHeight _ ((_root_.map_ne_zero φ).mpr hn)]
  exact Height.logHeight_comp_le select D
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Module Height
open SharpMordellConjecture.Arithmetic.MilnorWood
namespace SharpMordellP1

theorem int_vector_height (E : Type) [Field E] [NumberField E] {I : Type} [Finite I] [Nonempty I]
    (z : I → ℤ) (c : ℕ) (bound : ∀ i, |z i| ≤ c) :
    logHeight (fun i => (z i : E)) ≤ finrank ℚ E * Real.log c := by
  classical
  let x : I → E := fun i => z i
  by_cases zero : x=0
  · change logHeight x ≤ _
    rw [zero,logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have arch (v : InfinitePlace E) : (⨆ i, v (x i)) ≤ (c:ℝ) := by
    apply ciSup_le
    intro i
    rw [show v (x i) = ‖z i‖ from InfinitePlace.map_intCast v (z i),Int.norm_eq_abs]
    exact_mod_cast bound i
  have finite (v : FinitePlace E) : (⨆ i, v (x i)) ≤ 1 := by
    apply ciSup_le
    intro i
    obtain ⟨l,rfl⟩ := (FinitePlace.equivHeightOneSpectrum (K:=E)).symm.surjective v
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding]
    exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one E l (z i)
  have inh (v : InfinitePlace E) : 0 ≤ (⨆ i, v (x i)) := Real.iSup_nonneg_of_nonnegHomClass v.1 _
  have fnh (v : FinitePlace E) : 0 ≤ (⨆ i, v (x i)) := Real.iSup_nonneg_of_nonnegHomClass v.1 _
  let f := fun v : FinitePlace E => ⨆ i, v (x i)
  have finprod : ∏ᶠ v, f v ≤ 1 := by
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f h.coe_toFinset.ge]
      calc ∏ v ∈ h.toFinset, f v ≤ ∏ _v ∈ h.toFinset, (1:ℝ) := Finset.prod_le_prod₀ (fun v _ => fnh v) (fun v _ => finite v)
           _ = _ := by simp
    · rw [finprod_of_infinite_mulSupport h]
  have ap : ∏ v : InfinitePlace E, (⨆ i, v (x i))^v.mult ≤ (c:ℝ)^(finrank ℚ E) := by
    rw [←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (inh v) _) (fun v _ => pow_le_pow_left₀ (inh v) (arch v) _)
  have mulb : mulHeight x ≤ (c:ℝ)^(finrank ℚ E) := by
    rw [NumberField.mulHeight_eq zero]
    exact (mul_le_mul_of_nonneg_left finprod (Finset.prod_nonneg (fun v _ => pow_nonneg (inh v) _))).trans (by simpa using ap)
  change Real.log (mulHeight x) ≤ _
  simpa only [Real.log_pow] using Real.log_le_log (mulHeight_pos x) mulb

theorem three_height_upper (E : Type) [Field E] [NumberField E] {a c : ℕ} (ha : a<c) :
    diffHeight (![(0:E),(a:E),(c:E)]) ≤ finrank ℚ E * Real.log c := by
  let z : Fin 3 → ℤ := ![0,(a:ℤ),(c:ℤ)]
  let zz := fun p : Fin 3 × Fin 3 => z p.1-z p.2
  have h (p) : |zz p| ≤ (c:ℤ) := by
    rcases p with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [zz,z,abs_le] <;> omega
  have f : (fun p : Fin 3 × Fin 3 => ((zz p):E)) =
      (fun p : Fin 3 × Fin 3 => ![(0:E),(a:E),(c:E)] p.1 - ![(0:E),(a:E),(c:E)] p.2) := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [zz,z]
  simpa only [f,diffHeight] using int_vector_height E zz c h
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial NumberField Module
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood AbcInequalityRationals.AbcStatement
namespace SharpMordellP1

/-- All splitting fields and all polynomial coordinates in the definition of DiscLe. -/
theorem triple_discLe_upper {a c : ℕ} (hac : a<c) : (triplePair a c).DiscLe (Real.log c) := by
  constructor
  · intro E _ _ _ u f k γ pol roots
    have d := marked_diameter_le (three a c) pol γ roots
    have eq : (fun i => algebraMap ℚ E (three a c i)) = ![(0:E),(a:E),(c:E)] := by
      funext i
      fin_cases i <;> simp [three]
    rw [eq] at d
    exact d.trans (three_height_upper E hac)
  · intro j I pos
    change 0 < (curve ℚ).genus at pos
    rw [genus_zero] at pos
    omega

/-- Coprimality makes the original rational coordinate attain the bound. -/
theorem triple_discLe_iff {a b c : ℕ} (ha : 0<a) (hb : 0<b) (co : a.Coprime b)
    (e : a+b=c) (h : ℝ) : (triplePair a c).DiscLe h ↔ Real.log c ≤ h := by
  have hac : a<c := by omega
  constructor
  · intro H
    have cop : IsCoprime (a:ℤ) (c:ℤ) := by
      rw [Nat.isCoprime_iff_coprime,←e]
      exact Nat.coprime_self_add_right.mpr co
    have height := Wave11SmoothCurve.GenusZero.diffHeight_three (a:ℤ) (c:ℤ)
      (by exact_mod_cast ha) (by exact_mod_cast hac) cop
    simp only [Int.cast_natCast] at height
    have test := H.1 ℚ (variableFn ℚ 0) _ 3 (three a c) (triple_polynomial ha hac) (by
      rw [show algebraMap ℚ ℚ = RingHom.id ℚ from Subsingleton.elim _ _,Polynomial.map_id,Fin.prod_univ_three]
      simp [three])
    simpa only [three,height,finrank_self,Nat.cast_one,one_mul] using test
  · intro hh
    obtain ⟨split,_⟩ := triple_discLe_upper hac
    refine ⟨?_,?_⟩
    · intro E _ _ _ u f k γ p r
      exact (split E u f k γ p r).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    · intro j I pos
      change 0 < (curve ℚ).genus at pos
      rw [genus_zero] at pos
      omega

/-- The archive infimum is attained at log c on every primitive abc triple. -/
theorem triple_discHeight {a b c : ℕ} (ha : 0<a) (hb : 0<b) (co : a.Coprime b) (e : a+b=c) :
    discHeight ℚ (triplePair a c) = Real.log c := by
  unfold discHeight
  rw [show {h : ℝ | (triplePair a c).DiscLe h} = Set.Ici (Real.log c) from Set.ext fun h => triple_discLe_iff ha hb co e h]
  exact csInf_Ici

/-- The full rational archive is exactly the following disc bound on the explicit test family. -/
theorem literal_iff_triple_disc : AbcInequalityRationals.Statement ↔
    ∀ n a b c : ℕ, 0<a → 0<b → a.Coprime b → a+b=c → (triplePair a c).DiscLe
      (Real.log (tower 3 (12*n+90) : ℝ) + (1+1/((n:ℝ)+1))*Real.log (naturalRadical (a*b*c))) := by
  have test (n a b c : ℕ) (ha : 0<a) (hb : 0<b) (co : a.Coprime b) (e : a+b=c) := triple_discLe_iff ha hb co e
  constructor <;> intro H n a b c ha hb co e
  all_goals
    let K : ℕ := tower 3 (12*n+90)
    let R := naturalRadical (a*b*c)
    let x : ℝ := 1+1/((n:ℝ)+1)
    have hk : 0<K := Nat.two_pow_pos _
    have hr : 0<R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hp : (0:ℝ) < c := by exact_mod_cast (by omega : 0<c)
    have right := mul_pos (Nat.cast_pos.mpr hk) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) x)
    have logs := Real.log_le_log_iff hp right
    rw [Real.log_mul (Nat.cast_pos.mpr hk).ne' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) x).ne',Real.log_rpow (Nat.cast_pos.mpr hr)] at logs
  · exact (test n a b c ha hb co e _).mpr (logs.mpr (H n a b c ha hb co e))
  · exact logs.mp ((test n a b c ha hb co e _).mp (H n a b c ha hb co e))
end SharpMordellP1

end

/-! ## Pole clearing and the area bound for arbitrary parameters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial AlgebraicGeometry KaehlerDifferential
open scoped LaurentSeries TensorProduct
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- Differentiate a rational function given by a univariate quotient. -/
theorem differential_quotient {K M : Type} [Field K] [Algebra F K] [AddCommGroup M] [Module K M] [Module F M]
    (δ : Derivation F K M) (x : K) (p q : Polynomial F) :
    δ (aeval x p / aeval x q) = (aeval x (p.derivative*q-p*q.derivative) / (aeval x q)^2) • δ x := by
  rw [δ.leibniz_div,δ.map_aeval,δ.map_aeval,map_sub,map_mul,map_mul,smul_smul,smul_smul,←sub_smul,smul_smul]
  congr 1
  rw [div_eq_inv_mul,inv_pow]
  ring

/-- The Laurent derivation with its given coefficient field as base. -/
def seriesDerivation : Derivation F F⸨X⸩ F⸨X⸩ where
  toFun := LaurentSeries.derivative F
  map_add' := (LaurentSeries.derivative F).map_add
  map_smul' c a := by
    rw [RingHom.id_apply,Algebra.smul_def]
    ext i
    rw [RemainingDiscForms.D_coeff,RemainingDiscForms.scaled_coeff,HahnSeries.coeff_smul,RemainingDiscForms.D_coeff,smul_eq_mul]
    ring
  leibniz' := RemainingDiscForms.derivative_mul
  map_one_eq_zero' := (RemainingDiscForms.formalD (E:=F)).map_one_eq_zero

theorem fraction_rep (z : (curve F).field) : ∃ p q : Polynomial F, q ≠ 0 ∧ z = inField F 0 p / inField F 0 q := by
  let _ := (inField F 0).toAlgebra
  let _ := field_fractions F 0
  obtain ⟨p,q,hq,e⟩ := IsFractionRing.div_surjective (Polynomial F) z
  exact ⟨p,q,mem_nonZeroDivisors_iff_ne_zero.mp hq,e.symm⟩

theorem polynomial_injective (i : Fin 2) : Function.Injective (inField F i) := by
  let _ := (inField F i).toAlgebra
  let _ := field_fractions F i
  exact IsFractionRing.injective (Polynomial F) (curve F).field

theorem differential_fraction (p q : Polynomial F) :
    D F _ (inField F 0 p / inField F 0 q) =
      (inField F 0 (p.derivative*q-p*q.derivative)/(inField F 0 q)^2) • D F _ (variableFn F 0) := by
  simp_rw [←inField_aeval]
  exact differential_quotient F _ _ _ _

theorem expand_fraction_derivative (p q : Polynomial F) :
    LaurentSeries.derivative F (expansion F (inField F 0 p / inField F 0 q)) =
      expansion F (inField F 0 (p.derivative*q-p*q.derivative)/(inField F 0 q)^2) *
        LaurentSeries.derivative F (RemainingDiscForms.linePole F) := by
  simp only [map_div₀,map_pow,expansion_affine_pol]
  exact differential_quotient F (seriesDerivation F) (RemainingDiscForms.linePole F) p q
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Polynomial KaehlerDifferential PiTensorProduct
open scoped TensorProduct LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem power_smul {K : Type} [Field K] [Algebra F K] (m : ℕ) (c : K) (ω : Ω[K⁄F]) :
    power F m (c • ω) = c^m • power F m ω := by
  unfold power
  rw [(tprod K (s:=fun _ : Fin m => Ω[K⁄F])).map_smul_univ (fun _ => c) (fun _ => ω)]
  simp

theorem affine_tangent_nonzero (m : ℕ) : power F m (D F _ (variableFn F 0)) ≠ 0 := by
  let K := (curve F).field
  let j := expansion F
  let _ : Module F F⸨X⸩ := (inferInstance : Algebra F F⸨X⸩).toModule
  let _ : SMul F F⸨X⸩ := (inferInstance : Algebra F F⸨X⸩).toSMul
  let _ := j.toRingHom.toAlgebra
  let _ : IsScalarTower F K F⸨X⸩ := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let δ : Derivation F K F⸨X⸩ := {
    toFun x := LaurentSeries.derivative F (j x)
    map_add' a b := by rw [map_add,map_add]
    map_smul' c a := by
      rw [RingHom.id_apply,Algebra.smul_def c a,map_mul,j.commutes]
      change LaurentSeries.derivative F (algebraMap F F⸨X⸩ c * j a) = algebraMap F F⸨X⸩ c * LaurentSeries.derivative F (j a)
      ext i; rw [RemainingDiscForms.D_coeff,RemainingDiscForms.scaled_coeff,RemainingDiscForms.scaled_coeff,RemainingDiscForms.D_coeff]; ring
    leibniz' a b := by
      change LaurentSeries.derivative F (j (a*b)) = j a * _ + j b * _
      rw [map_mul,RemainingDiscForms.derivative_mul]; rfl
    map_one_eq_zero' := by change LaurentSeries.derivative F (j 1)=0; rw [map_one]; exact (RemainingDiscForms.formalD (E:=F)).map_one_eq_zero }
  let d := δ.liftKaehlerDifferential
  let L := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) F⸨X⸩).compLinearMap (fun _ => d))
  have eval (ω : Ω[K⁄F]) : L (power F m ω)=(d ω)^m := by
    simp [L,power,PiTensorProduct.lift.tprod,MultilinearMap.mkPiAlgebra_apply]
  intro zero
  have hz := congrArg L zero
  rw [eval,map_zero,show d (D F K (variableFn F 0)) = LaurentSeries.derivative F (expansion F (variableFn F 0)) from δ.liftKaehlerDifferential_comp_D _,expansion_pole] at hz
  apply (pow_ne_zero m ?_) hz
  intro eq
  have h := congrArg (fun y : F⸨X⸩ => y.coeff (-2)) eq
  simp [RemainingDiscForms.linePole] at h

theorem chart_tensor_coefficient (m : ℕ) (v : PrimeSpectrum (Polynomial F)) (ω : ⨂[(curve F).field]^m Ω[(curve F).field⁄F])
    (h : ω ∈ pluriformsOn F m (localRing (chart F 0 v))) :
    ∃ c ∈ localRing (chart F 0 v), ω = c • power F m (D F _ (variableFn F 0)) := by
  let K := (curve F).field
  let L := localRing (chart F 0 v)
  let e := polSections F 0
  let v' := Spec.map e.inv v
  have eq : chart F 0 v = (affine_open F 0).fromSpec v' := by rw [chart_as_fromSpec]; rfl
  have df (a : K) (ha : a∈L) : ∃ c ∈ L, D F K a=c • D F K (variableFn F 0) := by
    unfold L at *
    rw [eq] at ha ⊢
    exact chart_coefficient F 0 v' a ha
  change ω ∈ Submodule.span F _ at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,hb,u,hu,rfl⟩ := hx
    choose c hc ec using fun i => df (u i) (hu i)
    refine ⟨b*∏ i, c i,L.mul_mem hb (L.prod_mem fun i _ => hc i),?_⟩
    change b • tprod K (fun i => D F K (u i)) = _
    rw [show (fun i => D F K (u i)) = (fun i => c i • D F K (variableFn F 0)) from funext ec]
    rw [(tprod K (s:=fun _ : Fin m => Ω[K⁄F])).map_smul_univ,smul_smul]
    rfl
  | zero => exact ⟨0,L.zero_mem,(zero_smul K _).symm⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨r,hr,rfl⟩ := ha
    obtain ⟨s,hs,rfl⟩ := hb
    exact ⟨r+s,L.add_mem hr hs,(add_smul ..).symm⟩
  | smul r f _ hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    obtain ⟨c,hc⟩ := RemainingDiscForms.constant_lift (C:=curve F) (chart F 0 v) r
    exact ⟨algebraMap F K r*s,L.mul_mem ⟨c,hc⟩ hs,by rw [mul_smul,algebraMap_smul]⟩
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory Polynomial
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem local_affine_fraction (v : PrimeSpectrum (Polynomial F)) {w : (curve F).field}
    (hw : w ∈ localRing (chart F 0 v)) : ∃ p q : Polynomial F, q ∉ v.asIdeal ∧
      inField F 0 q * w = inField F 0 p := by
  let e := polSections F 0
  let v' := Spec.map e.inv v
  have eq : chart F 0 v = (affine_open F 0).fromSpec v' := by rw [chart_as_fromSpec]; rfl
  rw [eq] at hw
  obtain ⟨a,b,hb,rep⟩ := (local_fractions (affine_open F 0) v' w).mp hw
  let f := (curve F).X.germToFunctionField (domainOpen F 0)
  have eg (y : Γ((curve F).X,domainOpen F 0)) : inField F 0 (e.inv y) = f y := by
    change f (e.hom (e.inv y)) = _
    rw [Iso.inv_hom_id_apply]
  refine ⟨e.inv a,e.inv b,hb,?_⟩
  have bn : b ≠ 0 := fun h => hb (h ▸ v'.asIdeal.zero_mem)
  let _ := functionField_isFractionRing_of_isAffineOpen (curve F).X _ (affine_open F 0)
  have nz : f b ≠ 0 := fun h => bn (IsFractionRing.injective Γ((curve F).X,domainOpen F 0) (curve F).field (h.trans (map_zero _).symm))
  rw [eg,eg,rep]
  change f b*(f a*(f b)⁻¹)=f a
  field_simp

/-- A single power of the reduced marked polynomial clears a rational coefficient everywhere
on the affine line. The same power works for every polynomial vanishing on the marks. -/
theorem clear_marked_poles {n : ℕ} (α : Fin n → F) (inj : Function.Injective α)
    (w : (curve F).field) (reg : ∀ v : PrimeSpectrum (Polynomial F),
      chart F 0 v ∉ (Set.range fun i => (point F 0 (α i)).centre) → w ∈ localRing (chart F 0 v)) :
    ∃ N : ℕ, ∀ b : Polynomial F, (∀ i, b.eval (α i)=0) →
      ∃ p : Polynomial F, (inField F 0 b)^N * w = inField F 0 p := by
  classical
  let ι := inField F 0
  let I : Ideal (Polynomial F) := {
    carrier := {b | ∃ p, ι b * w = ι p}
    zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
    add_mem' := by rintro x y ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨p+q,by rw [map_add,add_mul,hp,hq,map_add]⟩
    smul_mem' := by rintro r x ⟨p,hp⟩; exact ⟨r*p,by rw [smul_eq_mul,map_mul,mul_assoc,hp,map_mul]⟩ }
  let D : Polynomial F := ∏ i, (Polynomial.X-C (α i))
  have inRad : D ∈ I.radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro P hP
    by_contra no
    let v : PrimeSpectrum (Polynomial F) := ⟨P,hP.2⟩
    have off : chart F 0 v ∉ Set.range (fun i => (point F 0 (α i)).centre) := by
      rintro ⟨i,hi⟩
      have pts : PrimeSpectrum.comap (evalRingHom (α i)) (IsLocalRing.closedPoint F) = v :=
        (chart F 0).isOpenEmbedding.injective hi
      apply no
      change D ∈ v.asIdeal
      rw [←pts]
      change D.eval (α i) ∈ IsLocalRing.maximalIdeal F
      have root : D.eval (α i)=0 := Polynomial.dvd_iff_isRoot.mp
        (Finset.dvd_prod_of_mem (fun j => Polynomial.X-C (α j)) (Finset.mem_univ i))
      rw [root]
      exact Ideal.zero_mem _
    obtain ⟨x,y,hy,e⟩ := local_affine_fraction F v (reg v off)
    exact hy (hP.1 (show y∈I from ⟨x,e⟩))
  obtain ⟨N,hN⟩ := Ideal.mem_radical_iff.mp inRad
  refine ⟨N,fun b hb => ?_⟩
  have dv : D ∣ b := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j ne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (inj.ne ne)))
    · intro i
      exact Polynomial.dvd_iff_isRoot.mpr (hb i)
  have mem := I.mem_of_dvd (pow_dvd_pow_of_dvd dv N) hN
  obtain ⟨p,hp⟩ := mem
  exact ⟨p,by simpa only [map_pow] using hp⟩
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory KaehlerDifferential Polynomial
open scoped TensorProduct LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- Clear the poles of an arbitrary intrinsic pluriform, simultaneously for all affine
polynomials vanishing at the marked points. -/
theorem scheme_polar_clearing {n : ℕ} (α : Fin n → F) (inj : Function.Injective α) (m : ℕ)
    (s t : (curve F).field) (form : s • power F m (D F _ t) ∈ (curve F).pluriforms
      (Set.range (fun i => (point F 0 (α i)).centre)) m) :
    ∃ N : ℕ, ∀ b : lineRing F, (∀ i, lineValue (α i) b = 0) →
      b.val^N * (expansion F s * (LaurentSeries.derivative F (expansion F t))^m) ∈
      Submodule.span (lineRing F) (Set.range fun u : Fin m → lineRing F => ∏ i, LaurentSeries.derivative F (u i).val) := by
  obtain ⟨p,q,_,rfl⟩ := fraction_rep F t
  let d := inField F 0 (p.derivative*q-p*q.derivative)/(inField F 0 q)^2
  let ω := power F m (D F _ (variableFn F 0))
  let w := s*d^m
  have repr : s • power F m (D F _ (inField F 0 p / inField F 0 q)) = w • ω := by
    rw [differential_fraction,power_smul,smul_smul]
  rw [repr] at form
  have localReg (v : PrimeSpectrum (Polynomial F)) (hv : chart F 0 v ∉ Set.range (fun i => (point F 0 (α i)).centre)) :
      w ∈ localRing (chart F 0 v) := by
    have atv := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp form (chart F 0 v)) hv
    obtain ⟨c,reg,e⟩ := chart_tensor_coefficient F m v _ atv
    exact (smul_left_injective (curve F).field (affine_tangent_nonzero F m) e) ▸ reg
  obtain ⟨N,clears⟩ := clear_marked_poles F α inj w localReg
  refine ⟨N,?_⟩
  intro b hb
  let e := lineEquiv F
  let v := e.symm b
  have van (i : Fin n) : v.eval (α i)=0 := by
    simpa only [lineValue,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using hb i
  obtain ⟨h,eq⟩ := clears v van
  have bp : b.val = expansion F (inField F 0 v) := by
    rw [expansion_affine_pol]
    change b.val = (e (e.symm b)).val
    rw [e.apply_symm_apply]
  have coeff : b.val^N * expansion F w = (e h).val := by
    rw [bp,←map_pow,←map_mul,eq,expansion_affine_pol]
    rfl
  let φ := e Polynomial.X
  have gen : (LaurentSeries.derivative F (linePole F))^m ∈ Submodule.span (lineRing F)
      (Set.range fun u : Fin m → lineRing F => ∏ i, LaurentSeries.derivative F (u i).val) := by
    apply Submodule.subset_span
    refine ⟨fun _ => φ,?_⟩
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [show φ.val = linePole F from Polynomial.aeval_X _]
  have scale := (Submodule.span (lineRing F) _).smul_mem (e h) gen
  change (e h).val * (LaurentSeries.derivative F (linePole F))^m ∈ _ at scale
  have eqFinal : b.val^N * (expansion F s * (expansion F d * LaurentSeries.derivative F (linePole F))^m) =
      (e h).val * (LaurentSeries.derivative F (linePole F))^m := by
    rw [←coeff]
    dsimp only [w]
    rw [map_mul,map_pow,mul_pow]
    ring
  rw [expand_fraction_derivative,eqFinal]
  exact scale
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped ENNReal
open SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable (F : Type) [Field F]

/-- The derivative numerator for a quotient of univariate polynomials. -/
def quotientDerivative (p q : Polynomial F) := p.derivative*q-p*q.derivative

/-- The planar area formula counted with branches applies to the literal scheme fibres, even for
arbitrary rational parameters. Denominator roots are negligible and critical points have zero weight. -/
theorem affine_area_le_mass (σ : F →+* ℂ) (m : ℕ) (p q a b : Polynomial F)
    (hq : q ≠ 0) (hb : b ≠ 0) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖(quotientDerivative F p q).eval₂ σ z / (q.eval₂ σ z)^2‖^2) *
      ‖a.eval₂ σ z / b.eval₂ σ z‖ₑ^(2/(m:ℝ))) ≤
    (curve F).mass σ m (inField F 0 a / inField F 0 b) (inField F 0 p / inField F 0 q) := by
  classical
  let ev (r : Polynomial F) := fun z : ℂ => r.eval₂ σ z
  let u := fun z => ev p z / ev q z
  let du := fun z => ev (quotientDerivative F p q) z / (ev q z)^2
  let s := fun z => ev a z / ev b z
  let weight := fun z => ‖s z‖ₑ ^ (2/(m:ℝ))
  let S := {z | ev q z ≠ 0 ∧ ev b z ≠ 0 ∧ du z ≠ 0}
  have cont (r : Polynomial F) : Continuous (ev r) := by
    simp only [ev,Polynomial.eval₂_eq_eval_map]
    exact (r.map σ).continuous
  have meas : MeasurableSet S := by
    apply ((cont q).measurable (measurableSet_singleton (0:ℂ)).compl).inter
    apply ((cont b).measurable (measurableSet_singleton (0:ℂ)).compl).inter
    exact (((cont _).measurable.div ((cont q).measurable.pow_const 2)) (measurableSet_singleton (0:ℂ)).compl)
  have deriv (r : Polynomial F) (z : ℂ) : HasStrictDerivAt (ev r) (ev r.derivative z) z := by
    simpa only [ev,Polynomial.eval₂_eq_eval_map,Polynomial.derivative_map] using (r.map σ).hasStrictDerivAt z
  have d (z : ℂ) (hz : z ∈ S) : HasStrictDerivAt u (du z) z ∧ du z ≠ 0 := by
    refine ⟨?_,hz.2.2⟩
    have h := (deriv p z).div (deriv q z) hz.1
    simpa only [u,du,ev,quotientDerivative,eval₂_sub,eval₂_mul] using! h
  have ae (r : Polynomial F) (hr : r≠0) : ∀ᵐ z : ℂ, ev r z ≠ 0 := by
    apply ae_iff.mpr
    simpa [ev,Polynomial.IsRoot,Polynomial.eval_map] using
      (Polynomial.finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff σ.injective).mpr hr)).measure_zero volume
  have restrictEq : (∫⁻ z, ENNReal.ofReal (‖du z‖^2)*weight z) = ∫⁻ z in S, ENNReal.ofReal (‖du z‖^2)*weight z := by
    rw [← lintegral_indicator meas]
    apply lintegral_congr_ae
    filter_upwards [ae q hq,ae b hb] with z hqz hbz
    by_cases dz : du z=0
    · have out : z∉S := fun h => h.2.2 dz
      simp [indicator_of_notMem out,dz]
    · exact (indicator_of_mem (show z∈S from ⟨hqz,hbz,dz⟩) (fun v => ENNReal.ofReal (‖du v‖^2)*weight v)).symm
  change (∫⁻ z, ENNReal.ofReal (‖du z‖^2)*weight z) ≤ _
  rw [restrictEq]
  apply (RemainingDiscForms.sheet_area S meas d weight).trans
  apply lintegral_mono
  intro T
  let fibre := {y : (Spec (.of ℂ) ⟶ (curve F).X) × ℂ // y.1 ≫ (curve F).hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue y.1 (inField F 0 p / inField F 0 q) T ∧ HasValue y.1 (inField F 0 a / inField F 0 b) y.2}
  let lift (x : {z : ℂ // z∈S ∧ u z=T}) : fibre := ⟨(evaluatedPoint F σ x.val,s x),evaluated_over F σ _,
    (congrArg (fun τ : ℂ => HasValue (evaluatedPoint F σ x.val) (inField F 0 p / inField F 0 q) τ) x.property.2).mp (value_div F (evaluated_poly F σ x.val p) (evaluated_poly F σ x.val q) x.property.1.1).witness,
    (value_div F (evaluated_poly F σ x.val a) (evaluated_poly F σ x.val b) x.property.1.2.1).witness⟩
  have inj : Function.Injective lift := by
    intro x y h
    have eq : evaluatedPoint F σ x.val = evaluatedPoint F σ y.val := congrArg (fun k : fibre => k.val.1) h
    apply Subtype.ext
    exact value_unique F (eq ▸ evaluated_coordinate F σ x.val) (evaluated_coordinate F σ y.val)
  exact ENNReal.tsum_comp_le_tsum_of_injective inj (fun x : fibre => ‖x.val.2‖ₑ^(2/(m:ℝ)))
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Polynomial AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped ENNReal LaurentSeries
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable (F : Type) [Field F]

theorem chart_jacobian_power (m : ℕ) (hm : 0 < m) (d s : ℂ) :
    ENNReal.ofReal (‖d‖^2) * ‖s‖ₑ ^ (2/(m:ℝ)) = ‖s*d^m‖ₑ ^ (2/(m:ℝ)) := by
  rw [enorm_mul,enorm_pow,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_natCast_mul,
    show (m:ℝ)*(2/m)=2 by field_simp,ENNReal.rpow_two,ENNReal.ofReal_pow (norm_nonneg d),ofReal_norm,mul_comm]

/-- The character of the polynomial line is uniquely specified by its coordinate and its base map. -/
theorem line_character_fibre (σ : F →+* ℂ) (z : ℂ) (a b : Polynomial F) (m : ℕ) :
    (∑' χ : {χ : lineRing F →+* ℂ // χ.comp (algebraMap F (lineRing F)) = σ ∧ χ (lineEquiv F Polynomial.X) = z},
      ‖χ.val (lineEquiv F a) / χ.val (lineEquiv F b)‖ₑ ^ (2/(m:ℝ))) =
      ‖a.eval₂ σ z / b.eval₂ σ z‖ₑ^(2/(m:ℝ)) := by
  classical
  let e := lineEquiv F
  let eval := Polynomial.eval₂RingHom σ z
  let χ := eval.comp e.symm.toRingHom
  have wc (r : F) : χ (algebraMap F (lineRing F) r) = σ r := by
    change eval (e.symm (algebraMap F (lineRing F) r)) = _
    rw [e.symm.commutes]
    change eval (Polynomial.C r) = _
    simp [eval]
  have ep (p : Polynomial F) : χ (e p) = p.eval₂ σ z := by
    change eval (e.symm (e p)) = _
    rw [e.symm_apply_apply]
    rfl
  let J := {y : lineRing F →+* ℂ // y.comp (algebraMap F (lineRing F)) = σ ∧ y (e Polynomial.X)=z}
  let one : J := ⟨χ,RingHom.ext wc,by rw [ep]; simp⟩
  have only (y : J) : y = one := by
    have ye : y.val.comp e.toRingHom = eval := by
      apply Polynomial.ringHom_ext
      · intro r
        change y.val (e (algebraMap F (Polynomial F) r)) = _
        rw [e.commutes]
        simpa [eval] using RingHom.congr_fun y.property.1 r
      · simpa [eval] using y.property.2
    apply Subtype.ext
    apply RingHom.ext
    intro r
    obtain ⟨p,rfl⟩ := e.surjective r
    exact (RingHom.congr_fun ye p).trans (ep p).symm
  change (∑' y : J, ‖y.val (e a) / y.val (e b)‖ₑ ^ (2/(m:ℝ))) = _
  rw [tsum_eq_single one fun y h => (h (only y)).elim]
  change ‖χ (e a) / χ (e b)‖ₑ ^ (2/(m:ℝ)) = _
  rw [ep,ep]

/-- Transfer unit mass for every intrinsic section and every rational parameter on the line. -/
theorem unitMass_of_scheme (σ : F →+* ℂ) (m : ℕ) (hm : 0 < m) (s t : (curve F).field)
    (H : (curve F).mass σ m s t ≤ 1) :
    HasUnitMass m (lineRing F) (expansion F s * (LaurentSeries.derivative F (expansion F t))^m) σ := by
  obtain ⟨p,q,hq,rfl⟩ := fraction_rep F t
  obtain ⟨a,b,hb,rfl⟩ := fraction_rep F s
  let A := a*(quotientDerivative F p q)^m
  let B := b*(q^2)^m
  have bn : B≠0 := mul_ne_zero hb (pow_ne_zero _ (pow_ne_zero _ hq))
  have bij (r : Polynomial F) : (lineEquiv F r).val = expansion F (inField F 0 r) := (expansion_affine_pol F r).symm
  refine ⟨lineEquiv F Polynomial.X,lineEquiv F A,lineEquiv F B,fun h => bn ((lineEquiv F).injective (h.trans (map_zero _).symm)),?_,?_⟩
  · rw [show (lineEquiv F Polynomial.X).val = linePole F from Polynomial.aeval_X _,bij,bij,expand_fraction_derivative]
    have eb := (_root_.map_ne_zero (expansion F)).mpr (fun h => hb (polynomial_injective F 0 (h.trans (map_zero _).symm)))
    have eq := (_root_.map_ne_zero (expansion F)).mpr (fun h => hq (polynomial_injective F 0 (h.trans (map_zero _).symm)))
    simp only [A,B,quotientDerivative,map_mul,map_sub,map_div₀,map_pow,mul_pow,div_pow]
    field_simp
  · have area := affine_area_le_mass F σ m p q a b hq hb
    apply le_trans _ (area.trans H)
    apply lintegral_mono
    intro z
    apply (line_character_fibre F σ z A B m).le.trans
    apply le_of_eq
    refine Eq.trans ?_ (chart_jacobian_power m hm ((quotientDerivative F p q).eval₂ σ z / (q.eval₂ σ z)^2) (a.eval₂ σ z / b.eval₂ σ z)).symm
    dsimp only [A,B]
    simp only [eval₂_mul,eval₂_pow,div_pow]
    rw [show eval₂ σ z a * eval₂ σ z (quotientDerivative F p q)^m / (eval₂ σ z b*(eval₂ σ z q^2)^m) =
      eval₂ σ z a / eval₂ σ z b * (eval₂ σ z (quotientDerivative F p q)^m/(eval₂ σ z q^2)^m) from mul_div_mul_comm ..]
end SharpMordellP1

end

/-! ## Canonical height on an explicit marked line -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory NumberField Polynomial Module
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.MilnorWood
open SharpMordellConjecture.Arithmetic.SmoothCurve RemainingDiscForms
namespace SharpMordellP1

theorem extend_self_eq {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : extend A F = A := by
  unfold extend
  have id (y : F⸨X⸩) : y.map (algebraMap F F) = y := by ext i; rfl
  simp_rw [id, Set.image_id',Algebra.adjoin_eq]
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory NumberField Module Polynomial
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField E] in
/-- All intrinsic archimedean and polar comparisons on the explicit marked line. -/
theorem affine_sectionChart {n : ℕ} (α : Fin n → E) (inj : Function.Injective α) :
    SectionChart (point E 1 0) (Set.range fun i => (point E 0 (α i)).centre) (fun i => lineValue (α i)) := by
  refine ⟨expansion E,expansion_isExpansion E,expansion_in_fraction_field E,?_⟩
  intro m hm t _ s a sec
  exact ⟨scheme_polar_clearing E α inj m s t sec.1,fun σ => unitMass_of_scheme E σ m hm s t⟩

omit [NumberField E] in
theorem affine_self_chart {n : ℕ} (α : Fin n → E) (inj : Function.Injective α)
    (χ : Fin n → extend (lineRing E) E →ₐ[E] E) (same : SamePoints (fun i => lineValue (α i)) χ) :
    SectionChart (point E 1 0) (Set.range fun i => (point E 0 (α i)).centre) χ := by
  have transport (B : Subalgebra E E⸨X⸩) (e : B=lineRing E) (γ : Fin n → B →ₐ[E] E)
      (eq : ∀ i (x : lineRing E) (y : B), y.val=x.val → γ i y=lineValue (α i) x) :
      SectionChart (point E 1 0) (Set.range fun i => (point E 0 (α i)).centre) γ := by
    subst B
    have h : γ=fun i => lineValue (α i) := by funext i; ext1 x; exact eq i x x rfl
    rw [h]
    exact affine_sectionChart α inj
  apply transport _ (extend_self_eq _) χ
  intro i x y hv
  have ex : x.val.map (algebraMap E E) = x.val := by ext k; rfl
  simpa only [Algebra.algebraMap_self_apply] using same i x y (hv.trans ex.symm)
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped LaurentSeries
open Polynomial NumberField Module
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F : Type} [Field F]

private theorem atPole_coeff (p : Polynomial F) (k : ℤ) :
    (Polynomial.aeval (linePole F) p).coeff k = if k ≤ 0 then p.coeff (-k).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,HahnSeries.coeff_add,hp,hq,Polynomial.coeff_add]; split <;> simp
  | monomial n c =>
    rw [Polynomial.aeval_monomial,RemainingDiscForms.scaled_coeff,linePole,HahnSeries.single_pow]
    simp only [nsmul_eq_mul,mul_neg,mul_one,one_pow,Polynomial.coeff_monomial]
    by_cases eq : k = -(n:ℤ)
    · subst k; simp
    · rw [HahnSeries.coeff_single_of_ne eq,mul_zero]
      split <;> rename_i hk
      · simp [show n ≠ (-k).toNat by omega]
      · rfl

private theorem atPole_invariants (p : Polynomial F) :
    (aeval (linePole F) p).order = -(p.natDegree : ℤ) ∧ (aeval (linePole F) p).leadingCoeff = p.leadingCoeff := by
  by_cases z : p=0
  · simp [z]
  have h : (aeval (linePole F) p).coeff (-(p.natDegree:ℤ)) = p.leadingCoeff := by simp [atPole_coeff]
  have o := coeffs_give_order _ (h.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr z)) (by
    intro i hi
    simp only [atPole_coeff,show i ≤ 0 by omega,ite_true]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  exact ⟨o,by rw [HahnSeries.leadingCoeff_eq,o,h]⟩

def translateLine (c : F) : lineRing F ≃ₐ[F] lineRing F :=
  (lineEquiv F).symm.trans ((Polynomial.algEquivAevalXAddC c).trans (lineEquiv F))

private theorem translated_invariants (c : F) (b : lineRing F) :
    ((translateLine c b).val).order=b.val.order ∧ (translateLine c b).val.leadingCoeff=b.val.leadingCoeff := by
  obtain ⟨p,rfl⟩ := (lineEquiv F).surjective b
  have eq : translateLine c (lineEquiv F p) = lineEquiv F (p.comp (Polynomial.X+Polynomial.C c)) := by
    simp [translateLine,Polynomial.comp_eq_aeval]
  rw [eq]
  change (aeval (linePole F) (p.comp (Polynomial.X+C c))).order = (aeval (linePole F) p).order ∧ _
  change _ ∧ (aeval (linePole F) (p.comp (Polynomial.X+C c))).leadingCoeff = (aeval (linePole F) p).leadingCoeff
  rw [(atPole_invariants _).1,(atPole_invariants p).1,(atPole_invariants _).2,(atPole_invariants p).2,
    Polynomial.natDegree_comp,Polynomial.leadingCoeff_comp (by simp)]
  simp

private theorem translated_value (a c : F) (b : lineRing F) : lineValue (a-c) (translateLine c b) = lineValue a b := by
  obtain ⟨p,rfl⟩ := (lineEquiv F).surjective b
  simp [translateLine,lineValue,←Polynomial.comp_eq_aeval,Polynomial.eval_comp]

private theorem translate_disc {E : Type} [Field E] [Algebra F E] {n g : ℕ} (α : Fin n → F) (o : Fin n)
    (v : AbsoluteValue E ℝ) (ι : lineRing F →ₐ[F] E⸨X⸩) (μ : E)
    (h : IsMarkedDisc g (fun i => lineValue (α i-α o)) v ι μ) :
    IsMarkedDisc g (fun i => lineValue (α i)) v (ι.comp (translateLine (α o)).toAlgHom) μ := by
  classical
  let e := translateLine (α o)
  refine ⟨h.1,?_,?_⟩
  · intro a
    let c := h.2.1 (e a)
    have a' := translated_invariants (α o) a
    exact ⟨c.1.trans a'.1,by change (ι (e a)).leadingCoeff = _; rw [c.2,a'.1,a'.2]⟩
  · intro k hk
    obtain ⟨c,f,eq,ord,lead,bd,marks⟩ := h.2.2 k hk
    refine ⟨c.mapDomain e.symm,f,?_,ord,lead,bd,?_⟩
    · rw [Finsupp.sum_mapDomain_index_inj e.symm.injective]
      simpa only [e,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using eq
    · intro i
      rw [Finsupp.sum_mapDomain_index_inj e.symm.injective]
      have id (x : lineRing F) : lineValue (α i) (e.symm x) = lineValue (α i-α o) x := by
        rw [←translated_value (α i) (α o) (e.symm x)]
        exact congrArg (fun y => lineValue (α i-α o) y) (e.apply_symm_apply x)
      simpa only [id] using marks i

/-- The marked-disc height equals the available diameter bound in the original affine coordinate. -/
theorem original_marked_height [NumberField F] {n : ℕ} (α : Fin n → F) (hn : 2 ≤ n)
    (inj : Function.Injective α) (o : Fin n) (g : ℕ) : MarkedHeightLe g (fun i => lineValue (α i)) (diffHeight α) := by
  obtain ⟨E,_,_,_,μ,ν,arch,finite,supp,height⟩ := line_marked_height α hn inj o g
  exact ⟨E,inferInstance,inferInstance,inferInstance,μ,ν,
    fun v => (arch v).elim fun ι h => ⟨_,translate_disc α o v.1 ι (μ v) h⟩,
    fun v => (finite v).elim fun ι h => ⟨_,translate_disc α o v.1 ι (ν v) h⟩,supp,height⟩
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped LaurentSeries
open AlgebraicGeometry CategoryTheory NumberField Module Polynomial IsDedekindDomain
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The intrinsic upper bound holds for every parameter, section and place in CanonicalLe. -/
theorem canonical_of_diameter {n : ℕ} (α : Fin n → E) (inj : Function.Injective α) (hn : 2 ≤ n)
    (m : ℕ) (hm : 0 < m) : CanonicalLe (point E 1 0) (Set.range fun i => (point E 0 (α i)).centre) m
      (m*(diffHeight α + Real.log (256/Real.pi)/2 * finrank ℚ E)) := by
  obtain ⟨χ,same⟩ := exists_samePoints (E:=E) (fun i => lineValue (α i))
  apply canonical_of_sectionChart _ _ χ (affine_self_chart α inj χ same) hm
  have H := original_marked_height α hn inj ⟨0,by omega⟩ 1
  have q := marked_disc_to_polar_forms 1 (by decide) E (lineRing E) _ line_order_le _ H E χ same m hm
  simpa only [finrank_self,Nat.cast_one,mul_one] using q

theorem canonical_from_diameter_bound {n r : ℕ} (α : Fin n → E) (inj : Function.Injective α)
    (hn : 2 ≤ n) (S : Finset (HeightOneSpectrum (𝓞 F))) (hr : finrank ℚ F ≤ r) (ε B : ℝ)
    (diam : diffHeight α / finrank F E ≤ bound S (1+ε) (1+ε) B) (m : ℕ) (hm : 0 < m) :
    CanonicalLe (point E 1 0) (Set.range fun i => (point E 0 (α i)).centre) m
      (m * finrank F E * bound S (1+ε) (1+ε) (B+4*r)) := by
  intro t s a u b ht hs hu supp
  have low := canonical_of_diameter α inj hn m hm t s a u b ht hs hu supp
  apply low.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  have degree : (finrank ℚ E:ℝ)=(finrank ℚ F:ℝ)*finrank F E := by exact_mod_cast (finrank_mul_finrank ℚ F E).symm
  have loss := (mul_le_mul_of_nonneg_right half_log_const_le_four (Nat.cast_nonneg (finrank ℚ E))).trans
    (show 4*(finrank ℚ E:ℝ) ≤ 4*(r:ℝ)*finrank F E by
      rw [degree,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)) (Nat.cast_nonneg _))
  have hd := (div_le_iff₀ (show (0:ℝ)<finrank F E by exact_mod_cast Module.finrank_pos)).mp diam
  unfold bound at *
  linarith only [loss,hd]

/-- Pair 6 on every explicit split marked projective line, at its literal loss. -/
theorem marked_line_to_canonical {n r : ℕ} (α : Fin n → F) (inj : Function.Injective α) (hn : 2 ≤ n)
    (ε B : ℝ) (L : LineHeightWith n r (1+ε) (1+ε) B) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hr : finrank ℚ F ≤ r) (good : (markedPair F α).IsGoodOutside S) (m : ℕ) (hm : 0 < m) :
    CanonicalLe (markedSplit F E α inj).x ((markedSplit F E α inj).p ⁻¹' (markedPair F α).Δ) m
      (m*finrank F E*bound S (1+ε) (1+ε) (B+4*r)) := by
  rw [(markedSplit F E α inj).divisor]
  let β := fun i => algebraMap F E (α i)
  apply canonical_from_diameter_bound β ((algebraMap F E).injective.comp inj) hn S hr ε B _ m hm
  apply L F E (markedPair F α) (variableFn F 0) (∏ i, (Polynomial.X-C (α i))) β S hr (marked_polynomial F α inj) _ good
  rw [Polynomial.map_prod]; simp [β]

/-- Pair 1 on the same marked lines, using the archive's smaller disc intercept. -/
theorem marked_disc_to_canonical {n r : ℕ} (α : Fin n → F) (inj : Function.Injective α) (hn : 2 ≤ n) (hnr : n ≤ r)
    (H : DiscMordell fun d => ack 19 (d+5)) (S : Finset (HeightOneSpectrum (𝓞 F))) (hr : finrank ℚ F ≤ r)
    (good : (markedPair F α).IsGoodOutside S) (m : ℕ) (hm : 0 < m) :
    CanonicalLe (markedSplit F E α inj).x ((markedSplit F E α inj).p ⁻¹' (markedPair F α).Δ) m
      (m*finrank F E*bound S (1+1/(r+1)) (1+1/(r+1)) (nestedBound 24 r+4*r)) := by
  rw [(markedSplit F E α inj).divisor]
  let β := fun i => algebraMap F E (α i)
  apply canonical_from_diameter_bound β ((algebraMap F E).injective.comp inj) hn S hr _ _ _ m hm
  have hgen : (markedPair F α).C.genus = 0 := genus_zero F
  have deg := markedPair_degree F α inj
  have hh := (H r F (markedPair F α) hr (by omega)).1 E (variableFn F 0) _ n β (marked_polynomial F α inj)
    (by rw [Polynomial.map_prod]; simp [β])
  have tower : (finrank ℚ E : ℝ) = (finrank ℚ F:ℝ)*finrank F E := by exact_mod_cast (finrank_mul_finrank ℚ F E).symm
  rw [tower] at hh
  have d := scaled_conductor_le (markedPair F α) S good
  have b : (finrank ℚ F : ℝ) * ack 19 (r+5) ≤ nestedBound 24 r := by
    exact_mod_cast (Nat.mul_le_mul_right (ack 19 (r+5)) hr).trans (degree_times_ack19_le_nested r (by omega))
  have pos : 0 ≤ 1+1/((r:ℝ)+1) := add_nonneg zero_le_one (one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg r) zero_le_one))
  have c := mul_le_mul_of_nonneg_left d pos
  have ef : (0:ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  apply (div_le_iff₀ ef).mpr
  have H₀ : diffHeight β / finrank F E ≤ (finrank ℚ F:ℝ)*((1+1/((r:ℝ)+1))*(markedPair F α).conductor+ack 19 (r+5)) :=
    (div_le_iff₀ ef).mpr (by linarith only [hh])
  unfold bound at *
  exact (div_le_iff₀ ef).mp (H₀.trans (by linarith only [b,c]))
end SharpMordellP1

end

/-! ## Transport of the section and mass estimates by isomorphisms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable {F : Type} [Field F] {A B : SmoothCurve F} (e : A.X ≅ B.X)

/-- Pull back rational functions along an isomorphism of the underlying integral schemes. -/
def genericStalkIso : B.X.functionField ≅ A.X.functionField :=
  B.X.presheaf.stalkCongr (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion e.hom).symm) ≪≫
    asIso (e.hom.stalkMap (genericPoint A.X))

theorem genericIso_over : Spec.map (genericStalkIso e).hom ≫ B.X.fromSpecStalk (genericPoint B.X) =
    A.X.fromSpecStalk (genericPoint A.X) ≫ e.hom := by
  rw [genericStalkIso,Iso.trans_hom,Spec.map_comp,Category.assoc]
  have h : e.hom (genericPoint A.X) ⤳ genericPoint B.X := by rw [genericPoint_eq_of_isOpenImmersion e.hom]
  change Spec.map (e.hom.stalkMap _) ≫ Spec.map (B.X.presheaf.stalkSpecializes h) ≫ B.X.fromSpecStalk _ = _
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk e.hom

/-- Over the common base this is an algebra isomorphism on the archive function fields. -/
def coordinatePull (hbase : e.hom ≫ B.hom = A.hom) : B.field ≃ₐ[F] A.field := {
  (genericStalkIso e).commRingCatIsoToRingEquiv with
  commutes' := by
    intro r
    have eq : CommRingCat.ofHom (algebraMap F B.field) ≫ (genericStalkIso e).hom =
        CommRingCat.ofHom (algebraMap F A.field) := by
      apply Spec.map_injective
      rw [Spec.map_comp,spec_constants,spec_constants,←Category.assoc,genericIso_over,Category.assoc,hbase]
    exact ConcreteCategory.congr_hom eq r }

theorem local_pull (hbase : e.hom ≫ B.hom=A.hom) (x : A.X) (a : B.X.presheaf.stalk (e.hom x)) :
    coordinatePull e hbase (algebraMap _ B.field a) = algebraMap _ A.field (e.hom.stalkMap x a) := by
  have g : genericPoint A.X ⤳ x := (genericPoint_spec A.X).specializes trivial
  have ar := e.hom.stalkSpecializes_stalkMap (genericPoint A.X) x g
  have h : e.hom (genericPoint A.X) ⤳ genericPoint B.X := by rw [genericPoint_eq_of_isOpenImmersion e.hom]
  change (((B.X.presheaf.stalkSpecializes ((genericPoint_spec B.X).specializes (Set.mem_univ (e.hom x)))) ≫ B.X.presheaf.stalkSpecializes h ≫ e.hom.stalkMap _) a) = _
  rw [←Category.assoc,TopCat.Presheaf.stalkSpecializes_comp]
  exact ConcreteCategory.congr_hom ar a

theorem local_pull_iff (hbase : e.hom ≫ B.hom = A.hom) (x : A.X) (v : B.field) :
    coordinatePull e hbase v ∈ localRing x ↔ v ∈ localRing (e.hom x) := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap x)).2 a
    exact ⟨b,(coordinatePull e hbase).injective ((local_pull e hbase x b).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e.hom.stalkMap x a,(local_pull e hbase x a).symm⟩

theorem vanishing_pull_iff (hbase : e.hom ≫ B.hom = A.hom) (x : A.X) (v : B.field) :
    VanishesAt x (coordinatePull e hbase v) ↔ VanishesAt (e.hom x) v := by
  constructor
  · rintro ⟨a,h,ha⟩
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap x)).2 a
    exact ⟨b,fun hu => h (hu.map (e.hom.stalkMap x).hom),
      (coordinatePull e hbase).injective ((local_pull e hbase x b).trans ha)⟩
  · rintro ⟨b,h,rfl⟩
    exact ⟨e.hom.stalkMap x b,fun hu => h (isUnit_of_map_unit (e.hom.stalkMap x).hom _ hu),(local_pull e hbase x b).symm⟩

theorem pull_hasValue (hbase : e.hom ≫ B.hom = A.hom) (q : Spec (.of ℂ) ⟶ A.X) {f : B.field} {v : ℂ}
    (hv : HasValue q (coordinatePull e hbase f) v) : HasValue (q ≫ e.hom) f v := by
  obtain ⟨a,ha,ev⟩ := hv
  obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap (q (IsLocalRing.closedPoint ℂ)))).2 a
  refine ⟨b,(coordinatePull e hbase).injective ((local_pull e hbase _ b).trans ha),?_⟩
  rw [Scheme.stalkClosedPointTo_comp]
  exact ev

theorem mass_pull_le (hbase : e.hom ≫ B.hom = A.hom) (σ : F →+* ℂ) (m : ℕ) (s t : B.field) :
    A.mass σ m (coordinatePull e hbase s) (coordinatePull e hbase t) ≤ B.mass σ m s t := by
  apply MeasureTheory.lintegral_mono
  intro T
  let source := {y : (Spec (.of ℂ) ⟶ A.X) × ℂ // y.1 ≫ A.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue y.1 (coordinatePull e hbase t) T ∧ HasValue y.1 (coordinatePull e hbase s) y.2}
  let target := {y : (Spec (.of ℂ) ⟶ B.X) × ℂ // y.1 ≫ B.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue y.1 t T ∧ HasValue y.1 s y.2}
  let f (y : source) : target := ⟨(y.val.1 ≫ e.hom,y.val.2),by simpa only [Category.assoc,hbase] using y.property.1,
    pull_hasValue e hbase _ y.property.2.1,pull_hasValue e hbase _ y.property.2.2⟩
  have inj : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    exact Prod.ext ((cancel_mono e.hom).mp (congrArg (fun x : target => x.val.1) he)) (congrArg (fun x : target => x.val.2) he)
  exact ENNReal.tsum_comp_le_tsum_of_injective inj (fun y : target => ‖y.val.2‖ₑ^(2/(m:ℝ)))
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory NumberField Module KaehlerDifferential PiTensorProduct
open scoped TensorProduct LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {E : Type} [Field E] {A B : SmoothCurve E} (e : A.X ≅ B.X) (hbase : e.hom ≫ B.hom=A.hom)

/-- Pullback of a regular tensor under a scheme isomorphism, checked at every stalk. -/
theorem pull_pluriform (T : Set B.X) (m : ℕ) (s t : B.field)
    (H : s • power E m (D E _ t) ∈ B.pluriforms T m) :
    coordinatePull e hbase s • power E m (D E _ (coordinatePull e hbase t)) ∈ A.pluriforms (e.hom ⁻¹' T) m := by
  let ι := coordinatePull e hbase
  let _ := ι.toRingHom.toAlgebra
  let _ : IsScalarTower E B.field A.field := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  let d := KaehlerDifferential.map E E B.field A.field
  let M := ((tprod A.field (s:=fun _ : Fin m => Ω[A.field⁄E])).restrictScalars B.field).compLinearMap (fun _ => d)
  let L := PiTensorProduct.lift M
  have atGen (c : B.field) (v : Fin m → B.field) : L (c • tprod B.field (fun i => D E _ (v i))) =
      ι c • tprod A.field (fun i => D E _ (ι (v i))) := by
    rw [map_smul,PiTensorProduct.lift.tprod]
    change ι c • tprod A.field (fun i => d (D E _ (v i))) = _
    congr 1
    exact congrArg (PiTensorProduct.tprod A.field (s:=fun _ : Fin m => Ω[A.field⁄E])) (funext fun i => KaehlerDifferential.map_D E E B.field A.field (v i))
  have eq := atGen s (fun _ => t)
  change L (s • power E m (D E _ t)) = coordinatePull e hbase s • power E m (D E _ (coordinatePull e hbase t)) at eq
  rw [←eq]
  apply (Submodule.mem_iInf _).mpr
  intro x
  apply (Submodule.mem_iInf _).mpr
  intro hx
  have H₀ := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp H (e.hom x)) hx
  change _ ∈ Submodule.span E _ at H₀
  generalize hw : s • power E m (D E B.field t) = ω at H₀ ⊢
  clear hw
  induction H₀ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,hc,v,hv,rfl⟩ := hy
    rw [atGen]
    exact Submodule.subset_span ⟨ι c,(local_pull_iff e hbase x c).mpr hc,fun i => ι (v i),fun i => (local_pull_iff e hbase x _).mpr (hv i),rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have sc := (L.restrictScalars E).map_smul r x
    rw [show L (r • x) = r • L x from sc]
    exact Submodule.smul_mem _ _ hx

variable {C : SmoothCurve E} (ι : (curve E).X ≅ C.X) (hb : ι.hom ≫ C.hom = (curve E).hom)

include hb in
theorem iso_section_chart {n : ℕ} (x : C.Point) (T : Set C.X) (α : Fin n → E) (inj : Function.Injective α)
    (hx : ι.hom (point E 1 0).centre=x.centre) (ht : ι.hom ⁻¹' T = Set.range fun i => (point E 0 (α i)).centre) :
    SectionChart x T (fun i => lineValue (α i)) := by
  let f := coordinatePull ι hb
  let j := (expansion E).comp f.toAlgHom
  have he := expansion_isExpansion E
  refine ⟨j,⟨?_,?_⟩,fun v => expansion_in_fraction_field E (f v),?_⟩
  · obtain ⟨u,hu⟩ := he.1
    exact ⟨f.symm u,by change (expansion E (f (f.symm u))).order=1; rwa [f.apply_symm_apply]⟩
  · intro v
    change 0 ≤ (expansion E (f v)).order ↔ _
    rw [he.2,← hx]
    exact local_pull_iff ι hb _ _
  · intro m hm t _ s a sec
    have form := pull_pluriform ι hb T m s t sec.1
    rw [ht] at form
    refine ⟨scheme_polar_clearing E α inj m (f s) (f t) form,?_⟩
    intro σ h
    exact unitMass_of_scheme E σ m hm (f s) (f t) ((mass_pull_le ι hb σ m s t).trans h)
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- A coordinate at the distinguished rational point, independent of the divisor. -/
structure PointedLineIso (C : SmoothCurve F) (x : C.Point) where
  iso : (curve F).X ≅ C.X
  overBase : iso.hom ≫ C.hom = (curve F).hom
  infinity : iso.hom (point F 1 0).centre = x.centre

theorem affine_of_ne_infinity (q : (curve F).Point) (hne : q.centre ≠ (point F 1 0).centre) :
    ∃ a : F, q = point F 0 a := by
  have hi : q.centre ∈ (chart F 0).opensRange := by
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((charts_cover F).ge (Set.mem_univ q.centre))
    fin_cases i
    · exact hi
    · obtain ⟨v,hv⟩ := hi
      by_contra no
      have miss : v ∉ chart F 1 ⁻¹ᵁ (chart F (1+1)).opensRange := fun h => no (hv ▸ h)
      rw [chart_overlap] at miss
      exact hne (hv.symm.trans (centre_of_linear_factor F 1 v 0 (by simpa using not_not.mp miss)))
  let l := IsOpenImmersion.lift (chart F 0) q.val (by
    rintro _ ⟨v,rfl⟩
    exact (Subsingleton.elim v (IsLocalRing.closedPoint F)) ▸ hi)
  obtain ⟨φ,e⟩ := Spec.map_surjective l
  have eq : q.val = Spec.map φ ≫ chart F 0 := (IsOpenImmersion.lift_fac _ _ _).symm.trans (congrArg (fun g => g ≫ chart F 0) e.symm)
  have base := q.property
  rw [eq] at base
  change (Spec.map φ ≫ chart F 0) ≫ hom F = 𝟙 _ at base
  rw [Category.assoc,chart_over,←Spec.map_comp,←Spec.map_id] at base
  have co : φ.hom.comp Polynomial.C = RingHom.id F := congrArg CommRingCat.Hom.hom (Spec.map_injective base)
  refine ⟨φ.hom Polynomial.X,Subtype.ext (eq.trans ?_)⟩
  change Spec.map φ ≫ chart F 0 = Spec.map _ ≫ chart F 0
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c; simpa using RingHom.congr_fun co c
  · simp

variable {P : Pair F} {n : ℕ} (z : P.Split E n) (e : PointedLineIso P.C P.x)

theorem line_change_square : IsPullback (baseMap (algebraMap F E) ≫ e.iso.hom) (hom E)
    P.C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E))) := by
  have h := baseChange (algebraMap F E)
  exact h.of_iso (Iso.refl _) e.iso (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using e.overBase.symm) (by simp)

def splitCoordinateIso : (curve E).X ≅ z.C.X :=
  (line_change_square (E:=E) e).isoPullback ≪≫ z.change.isoPullback.symm

@[reassoc] theorem splitCoordinate_over : (splitCoordinateIso z e).hom ≫ z.C.hom = hom E := by
  simp only [splitCoordinateIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,z.change.isoPullback_inv_snd,
    (line_change_square (E:=E) e).isoPullback_hom_snd]

@[reassoc] theorem splitCoordinate_map : (splitCoordinateIso z e).hom ≫ z.p = baseMap (algebraMap F E) ≫ e.iso.hom := by
  simp only [splitCoordinateIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,z.change.isoPullback_inv_fst,
    (line_change_square (E:=E) e).isoPullback_hom_fst]

theorem splitCoordinate_infinity : (splitCoordinateIso z e).hom (point E 1 0).centre = z.x.centre := by
  let x := (splitCoordinateIso z e).inv z.x.centre
  have p : e.iso.hom (baseMap (algebraMap F E) x) = z.p z.x.centre := by
    exact (congrArg (fun (f : (curve E).X ⟶ P.C.X) => f x) (splitCoordinate_map z e)).symm.trans
      (congrArg z.p (Scheme.inv_hom_apply (splitCoordinateIso z e) _))
  have b : baseMap (algebraMap F E) x = (point F 1 0).centre :=
    e.iso.hom.homeomorph.injective (p.trans (z.point.trans e.infinity.symm))
  have rng : x ∈ baseMap (algebraMap F E) ⁻¹' Set.range (sectionAt F 1 0) := by
    rw [field_section_range]
    exact b
  rw [section_preimage,map_zero,field_section_range] at rng
  exact (congrArg (splitCoordinateIso z e).hom (Set.mem_singleton_iff.mp rng).symm).trans (Scheme.inv_hom_apply (splitCoordinateIso z e) _)

/-- All the marked points in an arbitrary archive split have distinct affine coordinates. -/
theorem split_affine_coordinates : ∃ α : Fin n → E, Function.Injective α ∧
    ∀ i, (splitCoordinateIso z e).hom (point E 0 (α i)).centre = (z.y i).centre := by
  let h := splitCoordinateIso z e
  have hb : h.inv ≫ (curve E).hom = z.C.hom := by
    change h.inv ≫ hom E = z.C.hom
    rw [←splitCoordinate_over z e]; simp [h]
  let q (i : Fin n) : (curve E).Point := ⟨(z.y i).val ≫ h.inv,by simp [Category.assoc,hb,(z.y i).property]⟩
  have pv (i : Fin n) : h.hom (q i).centre = (z.y i).centre := Scheme.inv_hom_apply h _
  have aff (i : Fin n) : ∃ a, q i = point E 0 a := by
    apply affine_of_ne_infinity
    intro equal
    have centres := (pv i).symm.trans ((congrArg h.hom equal).trans (splitCoordinate_infinity z e))
    have div : (z.y i).centre ∈ z.p ⁻¹' (P.Δ : Set P.C.X) := z.divisor ▸ ⟨i,rfl⟩
    exact P.off ((congrArg z.p centres).trans z.point ▸ div)
  choose α ha using aff
  refine ⟨α,?_,fun i => ha i ▸ pv i⟩
  intro i j he
  apply z.injective
  apply RemainingDiscForms.centre_injective
  rw [←pv i,←pv j,ha i,ha j,he]

end SharpMordellP1

end

/-! ## Descent of the complete reduced divisor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory Polynomial
namespace SharpMordellP1
variable {F E K : Type} [Field F] [Field E] [Field K]

def evalPrime (σ : F →+* K) (a : K) : PrimeSpectrum (Polynomial F) :=
  PrimeSpectrum.comap (Polynomial.eval₂RingHom σ a) (IsLocalRing.closedPoint K)

theorem mem_evalPrime (σ : F →+* K) (a : K) (p : Polynomial F) :
    p ∈ (evalPrime σ a).asIdeal ↔ p.eval₂ σ a = 0 := by
  change p.eval₂ σ a ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem evaluated_centre (σ : F →+* K) (a : K) :
    evaluatedPoint F σ a (IsLocalRing.closedPoint K) = chart F 0 (evalPrime σ a) := rfl

theorem point_centre_eq (a : F) : (point F 0 a).centre = chart F 0 (evalPrime (RingHom.id F) a) := by
  rfl

theorem evalPrime_comap (σ : F →+* E) (τ : E →+* K) (a : K) :
    PrimeSpectrum.comap (Polynomial.mapRingHom σ) (evalPrime τ a) = evalPrime (τ.comp σ) a := by
  apply PrimeSpectrum.ext
  ext p
  change p.map σ ∈ (evalPrime τ a).asIdeal ↔ p ∈ (evalPrime _ a).asIdeal
  simp only [mem_evalPrime,Polynomial.eval₂_map]

theorem evalPrime_conjugate [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    (g : K ≃ₐ[F] K) (a : E) :
    evalPrime (algebraMap F K) (g (algebraMap E K a)) = evalPrime (algebraMap F E) a := by
  apply PrimeSpectrum.ext
  ext p
  rw [mem_evalPrime,mem_evalPrime]
  have eq := Polynomial.hom_eval₂ p (algebraMap F E) (g.toRingHom.comp (algebraMap E K)) a
  have co : (g.toRingHom.comp (algebraMap E K)).comp (algebraMap F E) = algebraMap F K := by
    ext1 x
    exact (congrArg g (IsScalarTower.algebraMap_apply F E K x).symm).trans (g.commutes x)
  rw [co] at eq
  change (p.eval₂ (algebraMap F K) ((g.toRingHom.comp (algebraMap E K)) a) = 0) ↔ _
  rw [←eq]
  exact map_eq_zero _

theorem descends_polynomial [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] [IsGalois F K]
    {n : ℕ} (α : Fin n → E) (inj : Function.Injective α)
    (stable : ∀ (g : K ≃ₐ[F] K) (i : Fin n), ∃ j, g (algebraMap E K (α i)) = algebraMap E K (α j)) :
    ∃ f : Polynomial F, f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) := by
  classical
  let β := fun i => algebraMap E K (α i)
  let p : Polynomial K := ∏ i, (Polynomial.X - C (β i))
  have invariant (g : K ≃ₐ[F] K) : p.map g.toRingHom = p := by
    choose t ht using stable g
    have it : Function.Injective t := fun i j eq => inj ((algebraMap E K).injective (g.injective ((ht i).trans ((congrArg β eq).trans (ht j).symm))))
    let π := Equiv.ofBijective t ⟨it,(Finite.injective_iff_surjective.mp it)⟩
    have perm := π.prod_comp (fun i => (Polynomial.X - C (β i) : Polynomial K))
    simp only [p,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    have step (i : Fin n) : g.toRingHom (β i) = β (π i) := ht i
    simp_rw [step]
    exact perm
  have H : p ∈ Polynomial.lifts (algebraMap F K) := p.lifts_iff_coeff_lifts.mpr fun d =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=F) (p.coeff d)).mpr fun g => by
      change g.toRingHom (p.coeff d) = p.coeff d
      simpa only [Polynomial.coeff_map] using congrArg (fun q : Polynomial K => q.coeff d) (invariant g)
  obtain ⟨f,hf⟩ := (p.mem_lifts).mp H
  refine ⟨f,Polynomial.map_injective (algebraMap E K) (algebraMap E K).injective ?_⟩
  rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq F E K,hf]
  simp [p,β,Polynomial.map_prod]

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory NumberField Polynomial IntermediateField
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
variable {F E : Type} [Field F] [Field E] [Algebra F E] {P : Pair F} {n : ℕ}
variable (z : P.Split E n) (e : PointedLineIso P.C P.x) (α : Fin n → E)
variable (marks : ∀ i, (splitCoordinateIso z e).hom (point E 0 (α i)).centre = (z.y i).centre)

theorem chart_prime_maps (v : PrimeSpectrum (Polynomial E)) :
    z.p ((splitCoordinateIso z e).hom (chart E 0 v)) =
    e.iso.hom (chart F 0 (PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap F E)) v)) := by
  exact (congrArg (fun (p : (curve E).X ⟶ P.C.X) => p (chart E 0 v)) (splitCoordinate_map z e)).trans
    (congrArg e.iso.hom (congrArg (fun (p : Spec (.of (Polynomial E)) ⟶ line F) => p v) (chart_baseMap (algebraMap F E) 0)))

include marks in
theorem marked_prime_iff (v : PrimeSpectrum (Polynomial E)) :
    e.iso.hom (chart F 0 (PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap F E)) v)) ∈ P.Δ ↔
    ∃ i, evalPrime (RingHom.id E) (α i) = v := by
  rw [←chart_prime_maps z e v]
  change (splitCoordinateIso z e).hom (chart E 0 v) ∈ z.p ⁻¹' (P.Δ : Set P.C.X) ↔ _
  rw [z.divisor]
  constructor
  · rintro ⟨i,hi⟩
    change (z.y i).centre = _ at hi
    rw [←marks i,point_centre_eq] at hi
    exact ⟨i,(chart E 0).isOpenEmbedding.injective ((splitCoordinateIso z e).hom.homeomorph.injective hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(marks i).symm⟩

include marks in
theorem descended_factorization [NumberField F] [NumberField E] (inj : Function.Injective α) :
    ∃ f : Polynomial F, f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) := by
  let K := AlgebraicClosure E
  apply descends_polynomial (K:=K) α inj
  intro g i
  let a := α i
  let v := evalPrime (algebraMap E K) (g (algebraMap E K a))
  have eq : PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap F E)) v =
      PrimeSpectrum.comap (Polynomial.mapRingHom (algebraMap F E)) (evalPrime (RingHom.id E) a) := by
    rw [evalPrime_comap,evalPrime_comap,RingHom.id_comp,←IsScalarTower.algebraMap_eq F E K]
    exact evalPrime_conjugate g a
  obtain ⟨j,hj⟩ := (marked_prime_iff z e α marks v).mp (eq ▸ (marked_prime_iff z e α marks _).mpr ⟨i,rfl⟩)
  have root : Polynomial.X - C (α j) ∈ v.asIdeal := by
    rw [←hj,mem_evalPrime]
    simp
  exact ⟨j,sub_eq_zero.mp (by simpa only [mem_evalPrime,eval₂_sub,eval₂_X,eval₂_C,v] using root)⟩

include marks in
theorem divisor_image_iff (Q : P.C.X → Prop) :
    (∀ y ∈ P.Δ, Q y) ↔ ∀ i, Q (e.iso.hom (chart F 0 (evalPrime (algebraMap F E) (α i)))) := by
  have pointMap (i : Fin n) : z.p (z.y i).centre = e.iso.hom (chart F 0 (evalPrime (algebraMap F E) (α i))) := by
    rw [←marks i,point_centre_eq,chart_prime_maps,evalPrime_comap,RingHom.id_comp]
  simp_rw [←pointMap]
  constructor
  · intro h i
    exact h _ (show (z.y i).centre ∈ z.p ⁻¹' (P.Δ : Set P.C.X) from z.divisor ▸ ⟨i,rfl⟩)
  · intro h y hy
    obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback z.change y (IsLocalRing.closedPoint E) (Subsingleton.elim _ _)
    have vv : v ∈ z.p ⁻¹' (P.Δ : Set P.C.X) := show z.p v ∈ P.Δ from hv.symm ▸ hy
    rw [z.divisor] at vv
    obtain ⟨i,rfl⟩ := vv
    exact hv ▸ h i

include marks in
theorem descended_isPolynomial (inj : Function.Injective α) (f : Polynomial F)
    (factor : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) :
    P.IsPolynomial ((coordinatePull e.iso e.overBase).symm (variableFn F 0)) f := by
  let ι := coordinatePull e.iso e.overBase
  let u := ι.symm (variableFn F 0)
  have gen : F⟮u⟯ = ⊤ := by
    apply top_unique
    intro v _
    have all : F⟮variableFn F 0⟯ ≤ (F⟮u⟯).comap ι.symm.toAlgHom :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F u))
    exact (ι.symm_apply_apply v) ▸ (all (generates F 0 ▸ (show ι v ∈ (⊤ : IntermediateField F (curve F).field) from trivial)))
  have inf : u ∉ localRing P.x.centre := by
    rw [←e.infinity,←local_pull_iff e.iso e.overBase]
    simpa only [u,ι,AlgEquiv.apply_symm_apply] using variable_pole F
  have mon : f.Monic := Polynomial.monic_map_iff.mp (factor ▸ Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _)
  refine ⟨gen,inf,mon,?_⟩
  intro p
  change f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)
  rw [divisor_image_iff z e α marks,←Polynomial.map_dvd_map' (algebraMap F E),factor]
  have van (i : Fin n) : VanishesAt (e.iso.hom (chart F 0 (evalPrime (algebraMap F E) (α i)))) (aeval u p) ↔
      (p.map (algebraMap F E)).eval (α i) = 0 := by
    rw [←vanishing_pull_iff e.iso e.overBase]
    change VanishesAt _ (ι (aeval u p)) ↔ _
    rw [←aeval_algHom_apply ι,show ι u = variableFn F 0 from ι.apply_symm_apply _,←evaluated_centre]
    have hpoly : (aeval (variableFn F 0)).toRingHom = inField F 0 := inField_aeval F 0
    rw [show aeval (variableFn F 0) p = inField F 0 p from RingHom.congr_fun hpoly p]
    exact (value_zero_iff F (evaluated_poly F _ _ p)).trans (by rw [Polynomial.eval_map])
  simp_rw [van]
  constructor
  · intro h i
    apply Polynomial.dvd_iff_isRoot.mp
    exact (Finset.dvd_prod_of_mem (fun i => Polynomial.X-C (α i)) (Finset.mem_univ i)).trans h
  · intro H
    exact Fintype.prod_dvd_of_coprime (fun i j hij => Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (inj.ne hij)))) fun i => Polynomial.dvd_iff_isRoot.mpr (H i)
end SharpMordellP1

end

/-! ## Changing the origin and the point at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type} [Field F]

theorem section_basic_linear (i : Fin 2) (b : F) (g : MvPolynomial (Fin 2) F) (hg : g ∈ grading F 1) :
    (point F i b).centre ∈ Proj.basicOpen (grading F) g ↔ MvPolynomial.eval (fun j => if j=i then 1 else b) g ≠ 0 := by
  let spec := MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F) (fun j : Fin 2 => if j=i then 1 else Polynomial.X)
  have hu : spec (coord F i) * 1 = 1 := by simp [spec,coord]
  have e : chartToPol F i (Away.isLocalizationElem (coord_mem F i) hg) = spec g := by
    let t := Away.mk (grading F) (coord_mem F i) 1 g (by simpa using hg)
    have eq : Away.isLocalizationElem (coord_mem F i) hg = t := by
      apply val_injective; simp [Away.isLocalizationElem,t,Away.val_mk]
    rw [eq]
    change Localization.awayLift spec (coord F i) (isUnit_iff_exists_inv.mpr ⟨1,hu⟩) (algebraMap _ (Localization.Away (coord F i)) t) = spec g
    simp only [HomogeneousLocalization.algebraMap_apply,t,Away.val_mk]
    rw [Localization.awayLift_mk spec (coord F i) _ 1 hu]
    simp
  change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom b)) (IsLocalRing.closedPoint F)) ∈
    Spec.map (CommRingCat.ofHom (chartToPol F i)) ⁻¹ᵁ (Proj.awayι _ _ (coord_mem F i) (by decide) ⁻¹ᵁ Proj.basicOpen _ _) ↔ _
  erw [Proj.awayι_preimage_basicOpen (𝒜:=grading F) (coord_mem F i) (by decide) hg (by decide)]
  change (chartToPol F i (Away.isLocalizationElem (coord_mem F i) hg)).eval b ∉ IsLocalRing.maximalIdeal F ↔ _
  rw [e,IsLocalRing.maximalIdeal_eq_bot]
  change (spec g).eval b ≠ 0 ↔ _
  have comp : (Polynomial.evalRingHom b).comp spec = MvPolynomial.eval (fun j => if j=i then 1 else b) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [spec]
    · intro j; by_cases hj : j=i <;> simp [spec,hj]
  exact congrArg (fun x : F => x ≠ 0) (RingHom.congr_fun comp g) |>.to_iff

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type} [Field F]
abbrev binary := MvPolynomial (Fin 2) F

/-- A linear substitution of the two homogeneous coordinates. -/
def linearSubstitution (l : Fin 2 → binary (F:=F)) (h : ∀ i, (l i).IsHomogeneous 1) :
    grading F →+*ᵍ grading F :=
  ⟨(MvPolynomial.aeval l).toRingHom,fun {n p} hp => by
    change ((MvPolynomial.aeval l) p).IsHomogeneous n
    simpa only [one_mul] using (show p.IsHomogeneous n from hp).aeval l h⟩

theorem subst_C {l h} (a : F) : linearSubstitution l h (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.aeval_C _ _
theorem subst_X {l h} (i : Fin 2) : linearSubstitution l h (coord F i) = l i := MvPolynomial.aeval_X _ _

def shiftVars (b : F) : Fin 2 → binary (F:=F) := ![coord F 0,coord F 1 + MvPolynomial.C b * coord F 0]

theorem shiftVars_degree (b : F) (i : Fin 2) : (shiftVars b i).IsHomogeneous 1 := by
  fin_cases i
  · exact coord_mem F 0
  · exact (coord_mem F 1).add (by simpa using (MvPolynomial.isHomogeneous_C (Fin 2) b).mul (coord_mem F 0))

def shift (b : F) := linearSubstitution (shiftVars b) (shiftVars_degree b)
def swap (F : Type) [Field F] := linearSubstitution (fun i => coord F (i+1)) (fun i => coord_mem F (i+1))

theorem shift_zero (b : F) : shift b (coord F 0) = coord F 0 := subst_X (h:=shiftVars_degree b) 0
theorem shift_one (b : F) : shift b (coord F 1) = coord F 1 + MvPolynomial.C b * coord F 0 := subst_X (h:=shiftVars_degree b) 1
theorem shift_const (b x : F) : shift b (MvPolynomial.C x) = MvPolynomial.C x := subst_C (h:=shiftVars_degree b) x
theorem swap_coord (i : Fin 2) : swap F (coord F i) = coord F (i+1) := subst_X (h:=fun i => coord_mem F (i+1)) i
theorem swap_const (x : F) : swap F (MvPolynomial.C x) = MvPolynomial.C x := subst_C (h:=fun i => coord_mem F (i+1)) x

private theorem compose_shift (b : F) : (shift (-b)).comp (shift b) = .id (grading F) := by
  apply GradedRingHom.ext; intro p
  exact DFunLike.congr_fun (MvPolynomial.ringHom_ext (f:=((shift (-b)).comp (shift b)).toRingHom) (g:=RingHom.id _)
    (fun x => by change shift (-b) (shift b (.C x)) = .C x; rw [shift_const,shift_const])
    (fun i => by
      change shift (-b) (shift b (coord F i)) = coord F i
      fin_cases i
      · exact (congrArg (shift (-b)) (shift_zero b)).trans (shift_zero (-b))
      · change shift (-b) (shift b (coord F 1)) = coord F 1
        rw [shift_one,map_add,map_mul,shift_one,shift_const,shift_zero,MvPolynomial.C_neg]; ring)) p

private theorem compose_swap : (swap F).comp (swap F) = .id (grading F) := by
  apply GradedRingHom.ext; intro p
  exact DFunLike.congr_fun (MvPolynomial.ringHom_ext (f:=((swap F).comp (swap F)).toRingHom) (g:=RingHom.id _)
    (fun x => by change swap F (swap F (.C x)) = .C x; rw [swap_const,swap_const])
    (fun i => by change swap F (swap F (coord F i)) = coord F i; rw [swap_coord,swap_coord]; congr 1; omega)) p

theorem irrelevant_of_inverse (a b : grading F →+*ᵍ grading F) (ab : a.comp b = .id (grading F)) :
    HomogeneousIdeal.irrelevant (grading F) ≤ (HomogeneousIdeal.irrelevant (grading F)).map a := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro k hk v hv
  have eq : a (b v) = v := DFunLike.congr_fun ab v
  exact eq ▸ Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hk (b.map_mem hv))

private theorem proj_map_id_of_eq {a : grading F →+*ᵍ grading F}
    (irr : HomogeneousIdeal.irrelevant (grading F) ≤ (HomogeneousIdeal.irrelevant (grading F)).map a)
    (he : a = .id (grading F)) : Proj.map a irr = 𝟙 _ := by subst a; exact Proj.map_id

def projectiveSymmetry (a b : grading F →+*ᵍ grading F) (ab : a.comp b = .id (grading F))
    (ba : b.comp a = .id (grading F)) : (curve F).X ≅ (curve F).X where
  hom := Proj.map a (irrelevant_of_inverse a b ab)
  inv := Proj.map b (irrelevant_of_inverse b a ba)
  hom_inv_id := by rw [←Proj.map_comp]; exact proj_map_id_of_eq _ ab
  inv_hom_id := by rw [←Proj.map_comp]; exact proj_map_id_of_eq _ ba

def shiftIso (b : F) := projectiveSymmetry (shift b) (shift (-b)) (by simpa only [neg_neg] using compose_shift (-b)) (compose_shift b)
def swapIso (F : Type) [Field F] := projectiveSymmetry (swap F) (swap F) compose_swap compose_swap

set_option backward.isDefEq.respectTransparency false in
theorem linear_over_base (a : grading F →+*ᵍ grading F)
    (irr : HomogeneousIdeal.irrelevant (grading F) ≤ (HomogeneousIdeal.irrelevant (grading F)).map a)
    (hc : ∀ c : F, a (MvPolynomial.C c) = MvPolynomial.C c) : Proj.map a irr ≫ hom F = hom F := by
  apply (Proj.mapAffineOpenCover a irr).openCover.hom_ext
  intro s
  change Proj.awayι _ (a s.2.1) (a.map_mem s.2.2) s.1.2 ≫ (Proj.map a irr ≫ hom F) = Proj.awayι _ _ _ _ ≫ hom F
  rw [←Category.assoc,Proj.awayι_comp_map a irr s.1.2 s.2.1 s.2.2,Category.assoc]
  simp only [hom,Proj.awayι_toSpecZero_assoc,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext1 c
  have sub : Submonoid.powers s.2.1 ≤ Submonoid.comap a (Submonoid.powers (a s.2.1)) := by
    rintro _ ⟨k,rfl⟩
    exact ⟨k,(map_pow a _ k).symm⟩
  change HomogeneousLocalization.map a sub (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply val_injective
  simp [val_mk]
  change Localization.mk (a (MvPolynomial.C c)) _ = Localization.mk (MvPolynomial.C c) _
  rw [hc]

theorem shift_over (b : F) : (shiftIso b).hom ≫ (curve F).hom = (curve F).hom :=
  linear_over_base _ _ (subst_C (l:=shiftVars b) (h:=shiftVars_degree b))
theorem swap_over : (swapIso F).hom ≫ (curve F).hom = (curve F).hom :=
  linear_over_base _ _ swap_const
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type} [Field F]

def linearEquation (a : F) : binary (F:=F) := coord F 1 - MvPolynomial.C a * coord F 0
theorem linearEquation_degree (a : F) : (linearEquation a).IsHomogeneous 1 :=
  (coord_mem F 1).sub (by simpa using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul (coord_mem F 0))

theorem affine_equation (q : (curve F).Point) (b : F) :
    q.centre ∉ Proj.basicOpen (grading F) (linearEquation b) ↔ q = point F 0 b := by
  by_cases inf : q.centre = (point F 1 0).centre
  · obtain rfl := RemainingDiscForms.centre_injective inf
    have hit := section_basic_linear 1 (0:F) _ (linearEquation_degree b)
    rw [hit]
    simp [linearEquation,coord, show point F 1 0 ≠ point F 0 b from fun h => infinity_off F b (congrArg Point.centre h)]
  · obtain ⟨a,rfl⟩ := affine_of_ne_infinity q inf
    rw [section_basic_linear 0 a _ (linearEquation_degree b)]
    simp [linearEquation,coord,(point_injective F 0).eq_iff,sub_eq_zero]

theorem infinity_equation (q : (curve F).Point) :
    q.centre ∉ Proj.basicOpen (grading F) (coord F 0) ↔ q = point F 1 0 := by
  by_cases inf : q.centre = (point F 1 0).centre
  · obtain rfl := RemainingDiscForms.centre_injective inf
    rw [section_basic_linear 1 (0:F) _ (coord_mem F 0)]
    simp [coord]
  · obtain ⟨a,rfl⟩ := affine_of_ne_infinity q inf
    rw [section_basic_linear 0 a _ (coord_mem F 0)]
    simp [coord, show point F 0 a ≠ point F 1 0 from fun h => inf (congrArg Point.centre h)]

def pushPoint {A B : SmoothCurve F} (h : A.X ⟶ B.X) (hb : h ≫ B.hom = A.hom) (x : A.Point) : B.Point :=
  ⟨x.val ≫ h,by rw [Category.assoc,hb,x.property]⟩

theorem shift_infinity (b : F) : (shiftIso b).hom (point F 1 0).centre = (point F 1 0).centre := by
  let q := pushPoint _ (shift_over b) (point F 1 0)
  refine congrArg Point.centre (a₁:=q) ?_
  apply (infinity_equation q).mp
  change (point F 1 0).centre ∉ Proj.basicOpen (grading F) (shift b (coord F 0))
  rw [shift_zero]
  exact (infinity_equation _).mpr rfl

theorem shift_affine (a b : F) : (shiftIso b).hom (point F 0 a).centre = (point F 0 (a+b)).centre := by
  let q := pushPoint _ (shift_over b) (point F 0 a)
  refine congrArg Point.centre (a₁:=q) ?_
  apply (affine_equation q (a+b)).mp
  have mapped : shift b (linearEquation (a+b)) = linearEquation a := by
    rw [linearEquation,map_sub,map_mul,shift_one,shift_const,shift_zero,MvPolynomial.C_add]
    unfold linearEquation; ring
  change (point F 0 a).centre ∉ Proj.basicOpen (grading F) (shift b (linearEquation (a+b)))
  rw [mapped]
  exact (affine_equation _ a).mpr rfl

theorem swap_infinity : (swapIso F).hom (point F 1 0).centre = (point F 0 0).centre := by
  let q := pushPoint _ (swap_over (F:=F)) (point F 1 0)
  refine congrArg Point.centre (a₁:=q) ?_
  apply (affine_equation q 0).mp
  change (point F 1 0).centre ∉ Proj.basicOpen (grading F) (swap F (linearEquation 0))
  simp only [linearEquation,map_zero,zero_mul,sub_zero,swap_coord]
  exact (infinity_equation _).mpr rfl

/-- Over any field, an isomorphism to the homogeneous line can be chosen to
carry infinity to any specified rational point. -/
theorem pointed_of_unpointed {C : SmoothCurve F} (x : C.Point) (e : (curve F).X ≅ C.X)
    (hb : e.hom ≫ C.hom = (curve F).hom) : Nonempty (PointedLineIso C x) := by
  have hb' : e.inv ≫ (curve F).hom = C.hom := by rw [←hb]; simp
  let q := pushPoint _ hb' x
  have back : e.hom q.centre=x.centre := Scheme.inv_hom_apply e _
  by_cases eq : q.centre = (point F 1 0).centre
  · exact ⟨e,hb,(congrArg e.hom eq.symm).trans back⟩
  · obtain ⟨a,ha⟩ := affine_of_ne_infinity q eq
    refine ⟨swapIso F ≪≫ shiftIso a ≪≫ e,?_,?_⟩
    · simp only [Iso.trans_hom,Category.assoc,hb]
      exact (congrArg (fun t => (swapIso F).hom ≫ t) (shift_over a)).trans (swap_over (F:=F))
    · change e.hom ((shiftIso a).hom ((swapIso F).hom (point F 1 0).centre)) = x.centre
      rw [swap_infinity,shift_affine,zero_add,←ha]
      exact back
end SharpMordellP1

end

/-! ## The two genus-zero rows and their remaining classification -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory NumberField Module Polynomial IsDedekindDomain
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {E : Type} [Field E] {C : SmoothCurve E}
variable (e : (curve E).X ≅ C.X) (hb : e.hom ≫ C.hom = (curve E).hom)

include hb in
theorem iso_canonical_of_diameter [NumberField E] {n : ℕ} (x : C.Point) (T : Set C.X)
    (α : Fin n → E) (inj : Function.Injective α) (hn : 2 ≤ n)
    (hx : e.hom (point E 1 0).centre = x.centre) (ht : e.hom ⁻¹' T = Set.range fun i => (point E 0 (α i)).centre)
    (m : ℕ) (hm : 0 < m) : CanonicalLe x T m (m*(diffHeight α + Real.log (256/Real.pi)/2 * finrank ℚ E)) := by
  obtain ⟨χ,same⟩ := exists_samePoints (E:=E) (fun i => lineValue (α i))
  have tran (B : Subalgebra E E⸨X⸩) (be : B=lineRing E) (γ : Fin n → B →ₐ[E] E)
      (eq : ∀ i (v : lineRing E) (w : B), w.val=v.val → γ i w=lineValue (α i) v) : SectionChart x T γ := by
    subst B
    have ch : γ = fun i => lineValue (α i) := by funext i; ext1 v; exact eq i v v rfl
    rw [ch]
    exact iso_section_chart e hb x T α inj hx ht
  apply canonical_of_sectionChart _ _ χ (tran _ (extend_self_eq _) χ ?_) hm
  · have hh := original_marked_height α hn inj ⟨0,by omega⟩ 1
    have q := marked_disc_to_polar_forms 1 (by decide) E (lineRing E) _ line_order_le _ hh E χ same m hm
    simpa only [finrank_self,Nat.cast_one,mul_one] using q
  · intro i v w hv
    have ex : v.val.map (algebraMap E E) = v.val := by ext k; rfl
    simpa only [Algebra.algebraMap_self_apply] using same i v w (hv.trans ex.symm)

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory NumberField Module Polynomial IsDedekindDomain
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {P : Pair F} {n r : ℕ}

/-- All splits and all reduced closed divisors on a pointed projective line,
including divisors whose individual points are defined only after extension. -/
theorem iso_split_forms (z : P.Split E n) (e : PointedLineIso P.C P.x) (hn : 2 ≤ n)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hr : finrank ℚ F ≤ r) (ε B : ℝ)
    (d : ∀ u f (α : Fin n → E), P.IsPolynomial u f → f.map (algebraMap F E) = ∏ i, (Polynomial.X-C (α i)) →
       diffHeight α / finrank F E ≤ bound S (1+ε) (1+ε) B) (m : ℕ) (hm : 0 < m) :
    CanonicalLe z.x (z.p ⁻¹' P.Δ) m (m*finrank F E*bound S (1+ε) (1+ε) (B+4*r)) := by
  obtain ⟨α,inj,marks⟩ := split_affine_coordinates z e
  obtain ⟨f,factor⟩ := descended_factorization z e α marks inj
  have diam := d _ f α (descended_isPolynomial z e α marks inj f factor) factor
  have T : (splitCoordinateIso z e).hom ⁻¹' (z.p ⁻¹' (P.Δ : Set P.C.X)) = Set.range fun i => (point E 0 (α i)).centre := by
    rw [z.divisor]
    ext a
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,(splitCoordinateIso z e).hom.homeomorph.injective ((marks i).trans hi)⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,(marks i).symm⟩
  have low := iso_canonical_of_diameter (splitCoordinateIso z e) (splitCoordinate_over z e)
    z.x _ α inj hn (splitCoordinate_infinity z e) T m hm
  intro t s a v b ht hs hv supp
  apply (low t s a v b ht hs hv supp).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  have degree : (finrank ℚ E:ℝ)=(finrank ℚ F:ℝ)*finrank F E := by exact_mod_cast (finrank_mul_finrank ℚ F E).symm
  have loss := (mul_le_mul_of_nonneg_right half_log_const_le_four (Nat.cast_nonneg (finrank ℚ E))).trans
    (show 4*(finrank ℚ E:ℝ) ≤ 4*(r:ℝ)*finrank F E by
      rw [degree,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)) (Nat.cast_nonneg _))
  have hd := (div_le_iff₀ (show (0:ℝ)<finrank F E by exact_mod_cast Module.finrank_pos)).mp diam
  unfold bound at *
  linarith only [loss,hd]

theorem pair6_on_pointed_line (z : P.Split E n) (e : PointedLineIso P.C P.x) (hn : 2 ≤ n)
    (ε B : ℝ) (H : LineHeightWith n r (1+ε) (1+ε) B) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hr : finrank ℚ F ≤ r) (good : P.IsGoodOutside S) (m : ℕ) (hm : 0 < m) :
    CanonicalLe z.x (z.p ⁻¹' P.Δ) m (m*finrank F E*bound S (1+ε) (1+ε) (B+4*r)) :=
  iso_split_forms z e hn S hr ε B (fun u f α hu hf => H F E P u f α S hr hu hf good) m hm

theorem pair1_on_pointed_line (z : P.Split E n) (e : PointedLineIso P.C P.x) (hn : 2 ≤ n) (hnr : n ≤ r)
    (gen : P.C.genus = 0) (H : DiscMordell fun d => ack 19 (d+5)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hr : finrank ℚ F ≤ r) (good : P.IsGoodOutside S) (m : ℕ) (hm : 0 < m) :
    CanonicalLe z.x (z.p ⁻¹' P.Δ) m (m*finrank F E*bound S (1+1/(r+1)) (1+1/(r+1)) (nestedBound 24 r+4*r)) := by
  apply iso_split_forms z e hn S hr _ _ _ m hm
  intro u f α pol fac
  have hd := degree_of_split z
  have hh := (H r F P hr (by omega)).1 E u f n α pol fac
  have tower : (finrank ℚ E : ℝ) = (finrank ℚ F:ℝ)*finrank F E := by exact_mod_cast (finrank_mul_finrank ℚ F E).symm
  rw [tower] at hh
  have d := scaled_conductor_le P S good
  have b : (finrank ℚ F : ℝ) * ack 19 (r+5) ≤ nestedBound 24 r := by
    exact_mod_cast (Nat.mul_le_mul_right (ack 19 (r+5)) hr).trans (degree_times_ack19_le_nested r (by omega))
  have pos : 0 ≤ 1+1/((r:ℝ)+1) := add_nonneg zero_le_one (one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg r) zero_le_one))
  have ef : (0:ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  apply (div_le_iff₀ ef).mpr
  have t := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left d pos) b) (Nat.cast_nonneg (finrank F E))
  unfold bound
  nlinarith only [hh,t]
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open AlgebraicGeometry CategoryTheory Module NumberField Polynomial
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {P : Pair F} {n : ℕ}

/-- The exact chart in the earlier reduction, for every split with a projective-line base curve.
The field of definition of the affine translation may be the splitting field. -/
theorem full_line_chart (z : P.Split E n) (e : PointedLineIso P.C P.x) (o : Fin n) : HasLineChart z := by
  obtain ⟨α,inj,marks⟩ := split_affine_coordinates z e
  obtain ⟨f,factor⟩ := descended_factorization z e α marks inj
  let β (i : Fin n) := α i - α o
  let h := shiftIso (α o) ≪≫ splitCoordinateIso z e
  have hb : h.hom ≫ z.C.hom = (curve E).hom := by
    change ((shiftIso (α o)).hom ≫ (splitCoordinateIso z e).hom) ≫ z.C.hom = _
    rw [Category.assoc,splitCoordinate_over]
    exact shift_over (α o)
  have hx : h.hom (point E 1 0).centre = z.x.centre :=
    (congrArg (splitCoordinateIso z e).hom (shift_infinity (α o))).trans (splitCoordinate_infinity z e)
  have mapped (i : Fin n) : h.hom (point E 0 (β i)).centre = (z.y i).centre := by
    change (splitCoordinateIso z e).hom ((shiftIso (α o)).hom (point E 0 (α i-α o)).centre) = _
    rw [shift_affine,sub_add_cancel]
    exact marks i
  have ht : h.hom ⁻¹' (z.p ⁻¹' (P.Δ : Set P.C.X)) = Set.range fun i => (point E 0 (β i)).centre := by
    rw [z.divisor]; ext x
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,h.hom.homeomorph.injective ((mapped i).trans hi)⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,(mapped i).symm⟩
  have ib : Function.Injective β := fun i j hij => inj (sub_left_inj.mp hij)
  obtain ⟨χ,same⟩ := exists_samePoints (E:=E) (fun i => lineValue (β i))
  refine ⟨_,f,α,o,descended_isPolynomial z e α marks inj f factor,factor,inj,χ,same,?_⟩
  have baseChart := iso_section_chart h hb z.x (z.p ⁻¹' P.Δ) β ib hx ht
  have tr (B : Subalgebra E E⸨X⸩) (be : B=lineRing E) (γ : Fin n → B →ₐ[E] E)
      (eq : ∀ i (v : lineRing E) (w : B), w.val=v.val → γ i w=lineValue (β i) v) : SectionChart z.x (z.p ⁻¹' P.Δ) γ := by
    subst B
    have c : γ=fun i => lineValue (β i) := by funext i; ext1 v; exact eq i v v rfl
    rw [c]
    exact baseChart
  apply tr _ (extend_self_eq _) χ
  intro i v w hv
  have ex : v.val.map (algebraMap E E) = v.val := by ext k; rfl
  simpa only [Algebra.algebraMap_self_apply] using same i v w (hv.trans ex.symm)

/-- Every distinguished rational point and every reduced divisor on the displayed Proj. -/
theorem every_explicit_line_chart (z : P.Split E n) (hC : P.C = curve F) (o : Fin n) : HasLineChart z := by
  apply full_line_chart z _ o
  have identify (C : SmoothCurve F) (he : C=curve F) (x : C.Point) : Nonempty (PointedLineIso C x) := by
    subst C
    exact pointed_of_unpointed x (Iso.refl _) (Category.id_comp _)
  exact (identify P.C hC P.x).some

/-- The classical classification still needed for the unrestricted rows. The curve
has a rational point and archive genus zero. The isomorphism is over the base field. -/
def RationalGenusZeroTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (C : SmoothCurve K), C.genus = 0 → Nonempty C.Point →
    ∃ e : (curve K).X ≅ C.X, e.hom ≫ C.hom = (curve K).hom

theorem all_genusZero_charts (G : RationalGenusZeroTheorem) (n r : ℕ) (hn : 2 ≤ n) :
    ForSplits 0 n r fun z _ => HasLineChart z := by
  intro K L _ _ _ _ _ P z _ _ gen _
  obtain ⟨e,hb⟩ := G K P.C gen ⟨P.x⟩
  exact full_line_chart z (pointed_of_unpointed P.x e hb).some ⟨0,by omega⟩

theorem pair1_line_of_genusZero (G : RationalGenusZeroTheorem) (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s)
    (L : LineHeightWith n s (1+1/(s+1)) (1+1/(s+1)) (ack 16 (s+5))) :
    DivisorFormsAt 0 n s (1/(s+1)) (nestedBound 24 s+4*s) :=
  pair1_of_lineCharts s n hn hs L (all_genusZero_charts G n s hn)

theorem pair1_disc_of_genusZero (G : RationalGenusZeroTheorem) (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s)
    (D : DiscMordell fun d => ack 19 (d+5)) :
    DivisorFormsAt 0 n s (1/(s+1)) (nestedBound 24 s+4*s) :=
  pair1_of_discMordell_and_lineCharts s n hn hs D (all_genusZero_charts G n s hn)

theorem pair6_of_genusZero (G : RationalGenusZeroTheorem) (s n : ℕ) (hn : 2 ≤ n) (hs : n ≤ s)
    (L : LineHeightWith n s (1+1/(s+1)) (1+1/(s+1)) (ack 16 (s+5))) :
    DivisorFormsAt 0 n s (1/(s+1)) (ack 16 (s+5)+4*s) :=
  pair6_of_lineCharts s n hn hs L (all_genusZero_charts G n s hn)

end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood RemainingDiscForms
namespace SharpMordellP1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {P : Pair F} {n r : ℕ}

omit [NumberField F] in
private theorem pointed_explicit (hC : P.C = curve F) : Nonempty (PointedLineIso P.C P.x) := by
  have lift (C : SmoothCurve F) (e : C=curve F) (x : C.Point) : Nonempty (PointedLineIso C x) := by
    subst C
    exact pointed_of_unpointed x (Iso.refl _) (Category.id_comp _)
  exact lift P.C hC P.x

/-- The two archive rows on the explicit projective line with arbitrary point,
reduced divisor, splitting field and choice of splitting model. -/
theorem explicit_pairs_one_six (z : P.Split E n) (hC : P.C=curve F) (hn : 2 ≤ n) (hnr : n ≤ r)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hr : finrank ℚ F ≤ r) (good : P.IsGoodOutside S) :
    ((DiscMordell fun s => ack 19 (s+5)) → ∀ m : ℕ, 0 < m → CanonicalLe z.x (z.p ⁻¹' P.Δ) m
      (m*finrank F E*bound S (1+1/(r+1)) (1+1/(r+1)) (nestedBound 24 r+4*r))) ∧
    (LineHeightWith n r (1+1/(r+1)) (1+1/(r+1)) (ack 16 (r+5)) →
      ∀ m : ℕ, 0 < m → CanonicalLe z.x (z.p ⁻¹' P.Δ) m
        (m*finrank F E*bound S (1+1/(r+1)) (1+1/(r+1)) (ack 16 (r+5)+4*r))) := by
  let e := (pointed_explicit hC).some
  exact ⟨fun D => pair1_on_pointed_line z e hn hnr (hC ▸ genus_zero F) D S hr good,
    fun L => pair6_on_pointed_line z e hn _ _ L S hr good⟩

end SharpMordellP1

end

/-! ## Checks on marked values and their collisions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1

/-- Specializing two affine marks to the same residue class makes the sections meet. -/
theorem sections_meet {R K : Type} [CommRing R] [Field K] (φ : R →+* K) {a b : R}
    (h : φ a = φ b) : ¬ Disjoint (Set.range (sectionAt R 0 a)) (Set.range (sectionAt R 0 b)) := by
  intro dis
  let x := IsLocalRing.closedPoint K
  have eqAt (t : R) : baseMap φ (sectionAt K 0 (φ t) x) =
      sectionAt R 0 t (Spec.map (CommRingCat.ofHom φ) x) :=
    congrArg (fun k : Spec (.of K) ⟶ line R => k x) (section_baseMap φ 0 t)
  apply (Set.disjoint_left.mp dis) (Set.mem_range_self (Spec.map (CommRingCat.ofHom φ) x))
  exact ⟨_, (eqAt b).symm.trans (by rw [← h,eqAt])⟩

/-- Unit differences describe exactly the disjointness locus of this standard model. -/
theorem disjoint_iff_unit (R : Type) [CommRing R] (a b : R) :
    Disjoint (Set.range (sectionAt R 0 a)) (Set.range (sectionAt R 0 b)) ↔ IsUnit (a-b) := by
  refine ⟨fun d => ?_,disjoint_finite R⟩
  by_contra hu
  obtain ⟨I,hm,hI⟩ := Ideal.exists_le_maximal (Ideal.span {a-b}) (by simpa using hu)
  let _ : I.IsMaximal := hm
  let _ := Ideal.Quotient.field I
  apply sections_meet (K:=R ⧸ I) (Ideal.Quotient.mk I) ?_ d
  exact Ideal.Quotient.eq.mpr (hI (Ideal.subset_span (Set.mem_singleton _)))

/-- The affine coordinate of an actual complex point has one value and excludes another. -/
theorem exact_value_control (σ : ℚ →+* ℂ) :
    StalkValue ℚ (evaluatedPoint ℚ σ 2) (variableFn ℚ 0) 2 ∧
    ¬ StalkValue ℚ (evaluatedPoint ℚ σ 2) (variableFn ℚ 0) 3 := by
  have h := evaluated_coordinate ℚ σ (2:ℂ)
  exact ⟨h,fun e => (by norm_num : (2:ℂ) ≠ 3) (value_unique ℚ h e)⟩
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry CategoryTheory
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
namespace SharpMordellP1.StalkValue

theorem exists_nontrivial_satisfier (σ : ℚ →+* ℂ) :
    ∃ (q : Spec (.of ℂ) ⟶ (curve ℚ).X) (T : ℂ), T ≠ 0 ∧
      q ≫ (curve ℚ).hom = Spec.map (CommRingCat.ofHom σ) ∧ StalkValue ℚ q (variableFn ℚ 0) T :=
  ⟨evaluatedPoint ℚ σ 2,2,by norm_num,evaluated_over ℚ σ 2,(exact_value_control σ).1⟩

theorem exists_counterexample_without_key_hyp (σ : ℚ →+* ℂ) :
    ∃ q : Spec (.of ℂ) ⟶ (curve ℚ).X, q ≫ (curve ℚ).hom = Spec.map (CommRingCat.ofHom σ) ∧
      StalkValue ℚ q (variableFn ℚ 0) 2 ∧ ¬ StalkValue ℚ q (variableFn ℚ 0) 3 :=
  ⟨evaluatedPoint ℚ σ 2,evaluated_over ℚ σ 2,exact_value_control σ⟩

end SharpMordellP1.StalkValue

end

/-! ## Rational abc and the prescribed tower -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open SharpMordellConjecture.Arithmetic SharpMordellConjecture.Arithmetic.SmoothCurve
open AbcInequalityRationals.AbcStatement
namespace SharpMordellP1

/-- The model in the disc-to-abc theorem is available without an auxiliary premise. -/
theorem abc_of_discMordell (G : ℕ → ℕ) (hG : DiscMordell G) (s : ℕ) (hs : 3 ≤ s) :
    NaturalInequalityAt (1 / (s+1)) (Real.exp (G s)) := by
  apply Wave11SmoothCurve.GenusZero.naturalInequalityAt_of_discMordell G hG s hs
  intro a b c ha hb _ e
  have lt : a<c := by omega
  exact ⟨triplePair a c,variableFn ℚ 0,genus_zero ℚ,triple_degree ha lt,
    triple_polynomial ha lt,triple_conductor ha hb e⟩

/-- Uniform witness for literal rational abc if the logarithmic intercept fits its tower. -/
theorem literal_of_line_bounds (L : ∀ n : ℕ, LineHeightWith 3 1 (1 + 1/((n:ℝ)+1))
    (1 + 1/((n:ℝ)+1)) (Real.log (tower 3 (12*n+90) : ℝ))) : AbcInequalityRationals.Statement := by
  intro n
  let K := tower 3 (12*n+90)
  have hn : 0 < K := Nat.two_pow_pos _
  have he : (0:ℝ) ≤ 1/((n:ℝ)+1) := div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have use := abc_of_lineHeight (r:=1) (ε:=1/((n:ℝ)+1)) (B:=Real.log (K:ℝ)) le_rfl he (L n)
  rw [Real.exp_log (Nat.cast_pos.mpr hn)] at use
  exact use

private theorem power_ack (b : ℕ) : 2 ^ ack 4 b ≤ ack 4 (b+1) := by
  rw [show 4=3+1 by decide,ack_succ_succ,ack_three,pow_add]
  have := Nat.two_pow_pos (ack 4 b)
  omega

/-- The smaller line-height intercept already exceeds the prescribed rational tower. -/
theorem tower_lt_line_intercept {n s : ℕ} (hs : 3 ≤ s) (hn : n ≤ s) :
    (tower 3 (12*n+90) : ℝ) < Real.exp (ack 16 (s+5)) := by
  have growth (k : ℕ) : 12*k+126 ≤ 2^(k+8)-3 := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k+1+8=k+8+1 by omega,pow_succ]; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
  have lin : 12*(3+k)+90 ≤ ack 3 ((3+k)+2) := by
    rw [ack_three,show 3+k+2+3=k+8 by omega,show 12*(3+k)+90=12*k+126 by omega]
    exact growth k
  have start : 12*n+90 ≤ ack 4 (s+2) := (by omega : 12*n+90 ≤ 12*s+90).trans
    ((hk ▸ lin).trans (ack_mono_left _ (by decide : 3 ≤ 4)))
  have step {a b : ℕ} (h : a ≤ ack 4 b) : 2^a ≤ ack 4 (b+1) :=
    (Nat.pow_le_pow_right (by decide) h).trans (power_ack b)
  have small : tower 3 (12*n+90) < ack 16 (s+5) :=
    (step (step (step start))).trans_lt (ack_strictMono_left (s+5) (by decide : 4 < 16))
  exact (show (tower 3 (12*n+90) : ℝ) < (ack 16 (s+5) : ℝ) by exact_mod_cast small).trans_le
    (by linarith [Real.add_one_le_exp ((ack 16 (s+5) : ℕ) : ℝ)])

/-- Usual rational abc with an available positive constant for every positive real exponent. -/
theorem abc_for_every_epsilon (H : SharpMordellConjecture.Statement) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ NaturalInequalityAt ε K := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  let s := max 3 k
  have hs : 3 ≤ s := le_max_left _ _
  have hks : (k:ℝ) ≤ s := Nat.cast_le.mpr (le_max_right _ _)
  have hpow : 1/((s:ℝ)+1) ≤ ε := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [(div_lt_iff₀ hε).mp hk, mul_le_mul_of_nonneg_right hks hε.le])
  refine ⟨Real.exp (ack 16 (s+5)),Real.exp_pos _,?_⟩
  intro a b c ha hb co eq
  have pos : 0 < naturalRadical (a*b*c) := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact (abc_of_sharpMordell H s hs a b c ha hb co eq).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_le_of_lt pos)) (add_le_add_right hpow 1)) (Real.exp_nonneg _))

/-- A finite search bound on c for each fixed target exponent. -/
def exceptionBound (n : ℕ) : ℕ :=
  ⌈Real.exp ((4*((n:ℝ)+1)+1) * (ack 16 (2*n+8) : ℝ))⌉₊

/-- At every target exponent, all triples above the explicit finite search bound
satisfy the requested exponent inequality with constant one. -/
theorem large_triples (H : SharpMordellConjecture.Statement) (n a b c : ℕ)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (e : a+b=c) (big : exceptionBound n < c) :
    (c:ℝ) ≤ (naturalRadical (a*b*c) : ℝ) ^ (1+1/((n:ℝ)+1)) := by
  let B : ℝ := ack 16 (2*n+8)
  let R : ℝ := naturalRadical (a*b*c)
  let t : ℝ := n+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hr : 0 < R := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hc : (0:ℝ) < c := by exact_mod_cast (by omega : 0<c)
  have hb0 : 0 ≤ B := Nat.cast_nonneg _
  have logC : (4*t+1)*B < Real.log c := by
    apply (Real.lt_log_iff_exp_lt hc).mpr
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr big)
  let s := 2*n+3
  have hw := abc_of_sharpMordell H s (by dsimp [s]; omega) a b c ha hb hab e
  have logWeak := Real.log_le_log hc hw
  change Real.log c ≤ Real.log (Real.exp B * R ^ (1+1/((s:ℝ)+1))) at logWeak
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_exp, Real.log_rpow hr] at logWeak
  have logr : 0 ≤ Real.log R := Real.log_nonneg (by dsimp [R] at hr ⊢; exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hr)))
  have hs : 2*t ≤ (s:ℝ)+1 := by dsimp [s,t]; push_cast; linarith
  have small : 1/((s:ℝ)+1) ≤ 1/(2*t) := one_div_le_one_div_of_le (by linarith) hs
  have inv : 1/(2*t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have lC : Real.log c ≤ B+2*Real.log R := by nlinarith [mul_le_mul_of_nonneg_right (small.trans inv) logr]
  have lR : 2*t*B < Real.log R := by linarith only [logC,lC]
  have lb : B ≤ 1/(2*t)*Real.log R := by
    calc B ≤ Real.log R / (2*t) := (le_div_iff₀ (by linarith)).mpr (by nlinarith only [lR])
         _ = 1/(2*t)*Real.log R := by ring
  have twoInv : 1/(2*t)+1/(2*t) = 1/t := by field_simp; norm_num
  apply (Real.log_le_log_iff hc (Real.rpow_pos_of_pos hr _)).mp
  rw [Real.log_rpow hr]
  change Real.log c ≤ (1+1/t) * Real.log R
  nlinarith only [logWeak,lb,mul_le_mul_of_nonneg_right small logr,congrArg (fun z : ℝ => z * Real.log R) twoInv]

/-- Under Sharp Mordell, the full archive target is equivalent to its explicitly
bounded arithmetic checks, separately finite for every n. -/
theorem literal_iff_bounded (H : SharpMordellConjecture.Statement) :
    AbcInequalityRationals.Statement ↔ ∀ n a b c : ℕ, c ≤ exceptionBound n →
      0<a → 0<b → a.Coprime b → a+b=c →
      (c:ℝ) ≤ (tower 3 (12*n+90) : ℝ) * (naturalRadical (a*b*c) : ℝ)^(1+1/((n:ℝ)+1)) := by
  constructor
  · intro abc n a b c _ ha hb h e
    exact abc n a b c ha hb h e
  · intro h n a b c ha hb cop e
    by_cases bound : c ≤ exceptionBound n
    · exact h n a b c bound ha hb cop e
    · have k : 1 ≤ tower 3 (12*n+90) := by change 1 ≤ 2^_; exact Nat.one_le_two_pow
      exact (large_triples H n a b c ha hb cop e (Nat.lt_of_not_ge bound)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by exact_mod_cast k))
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AbcInequalityRationals.AbcStatement
namespace SharpMordellP1

/-- The natural-power inequality equivalent to the archive's fractional exponent. -/
theorem abc_power_iff (c K R n : ℕ) :
    (c:ℝ) ≤ (K:ℝ) * (R:ℝ)^(1+1/((n:ℝ)+1)) ↔
      c^(n+1) ≤ K^(n+1)*R^(n+2) := by
  have en : (1+1/((n:ℝ)+1)) * ((n+1:ℕ):ℝ) = ((n+2:ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  have p := Real.rpow_le_rpow_iff (x:=(c:ℝ)) (y:=(K:ℝ) * (R:ℝ)^(1+1/((n:ℝ)+1)))
    (Nat.cast_nonneg _) (by positivity) (Nat.cast_pos.mpr (Nat.zero_lt_succ n))
  rw [Real.rpow_natCast,Real.rpow_natCast,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg R),en,Real.rpow_natCast] at p
  exact p.symm.trans (by norm_cast)

/-- An integer bound for the finite verification at each target exponent. -/
def checkLimit (n : ℕ) : ℕ := 3^((4*(n+1)+1)*ack 16 (2*n+8))

theorem exceptionBound_le_checkLimit (n : ℕ) : exceptionBound n ≤ checkLimit n := by
  unfold exceptionBound
  apply Nat.ceil_le.mpr
  let k := (4*(n+1)+1)*ack 16 (2*n+8)
  have ee : Real.exp ((4*((n:ℝ)+1)+1)*(ack 16 (2*n+8):ℝ)) = (Real.exp 1)^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp [k]
  rw [ee]
  change (Real.exp 1)^k ≤ ((3^k : ℕ) : ℝ)
  exact_mod_cast pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le k

private theorem small_input {c K R n : ℕ} (hc : c ≤ K) (hR : 0 < R) :
    (c:ℝ) ≤ (K:ℝ) * (R:ℝ)^(1+1/((n:ℝ)+1)) := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast (Nat.succ_le_of_lt hR)
  have h2 : (0:ℝ) ≤ 1+1/((n:ℝ)+1) := by positivity
  exact (Nat.cast_le.mpr hc).trans (le_mul_of_one_le_right (Nat.cast_nonneg K) (Real.one_le_rpow h1 h2))

/-- Exactly the residual integer tests. Both bounds on c are explicit and each
fixed n leaves finitely many ordered positive coprime decompositions. -/
theorem literal_iff_integer_checks (H : SharpMordellConjecture.Statement) :
    AbcInequalityRationals.Statement ↔ ∀ n a b c : ℕ, tower 3 (12*n+90) < c → c ≤ checkLimit n →
      0<a → 0<b → a.Coprime b → a+b=c →
      c^(n+1) ≤ (tower 3 (12*n+90))^(n+1) * (naturalRadical (a*b*c))^(n+2) := by
  constructor
  · intro h n a b c _ _ ha hb co e
    exact (abc_power_iff ..).mp (h n a b c ha hb co e)
  · intro h
    apply (literal_iff_bounded H).mpr
    intro n a b c hc ha hb co e
    let K := tower 3 (12*n+90)
    let R := naturalRadical (a*b*c)
    by_cases small : c ≤ K
    · have pos : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact small_input (n:=n) small pos
    · exact (abc_power_iff c K R n).mpr (h n a b c (Nat.lt_of_not_ge small) (hc.trans (exceptionBound_le_checkLimit n)) ha hb co e)
end SharpMordellP1

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open AbcInequalityRationals.AbcStatement
namespace SharpMordellP1

/-- One finite, integer-only decision for each exponent of the rational archive. -/
def exponentCheck (n : ℕ) : Bool :=
  decide (∀ c : Fin (checkLimit n + 1), ∀ a : Fin (c.val + 1),
    let b := c.val - a.val
    tower 3 (12*n+90) < c.val → 0 < a.val → 0 < b → a.val.Coprime b →
    c.val^(n+1) ≤ tower 3 (12*n+90)^(n+1) * naturalRadical (a.val*b*c.val)^(n+2))

theorem literal_iff_finite_decisions (H : SharpMordellConjecture.Statement) :
    AbcInequalityRationals.Statement ↔ ∀ n : ℕ, exponentCheck n = true := by
  rw [literal_iff_integer_checks H]
  constructor
  · intro h n
    apply decide_eq_true
    intro c a
    dsimp only
    intro large ha hb co
    exact h n a (c.val-a.val) c large (by omega) ha hb co (by omega)
  · intro h n a b c large hc ha hb co eq
    let c' : Fin (checkLimit n+1) := ⟨c,by omega⟩
    let a' : Fin (c'.val+1) := ⟨a,by dsimp [c']; omega⟩
    have all := of_decide_eq_true (h n)
    have atTriple := all c' a'
    change tower 3 (12*n+90) < c → 0 < a → 0 < c-a → a.Coprime (c-a) →
      c^(n+1) ≤ tower 3 (12*n+90)^(n+1)*naturalRadical (a*(c-a)*c)^(n+2) at atTriple
    rw [show c-a=b by omega] at atTriple
    exact atTriple large ha hb co

end SharpMordellP1

end
