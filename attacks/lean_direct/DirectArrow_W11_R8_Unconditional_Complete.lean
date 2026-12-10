import Mathlib
import MordellPlaneCurves
import EffectiveMordell

/-!
# R8 and the genus of a one-variable function field

The archive’s regular differentials are exactly the differentials regular at
every normalized place. The theorem `r8_iff_realization_and_comparison`
identifies the remaining obligations for the literal implication.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace W11R8

section PlanePresentations

open IntermediateField MvPolynomial EffectiveMordell.Arithmetic.PlaneModel
open scoped WithZero

variable {K : Type} [Field K] [Algebra AlgebraicNumbers K] {x y : K}

private theorem independent_pair_iff (hx : Transcendental AlgebraicNumbers x) :
    AlgebraicIndependent AlgebraicNumbers ![x, y] ↔ Transcendental AlgebraicNumbers⟮x⟯ y := by
  have : Subsingleton {j : Fin 2 // j ≠ 1} := ⟨by decide⟩
  have hbase : AlgebraicIndependent AlgebraicNumbers
      (fun i : {j : Fin 2 // j ≠ 1} => (![x, y] : Fin 2 → K) i) :=
    (algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 // j ≠ 1})).2 hx
  have him : (![x, y] : Fin 2 → K) '' ({1}ᶜ : Set (Fin 2)) = {x} := by
    ext a
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2), him,
    and_iff_right hbase]
  exact IntermediateField.transcendental_adjoin_iff.symm

private theorem adjoin_pair_top_iff :
    AlgebraicNumbers⟮x,y⟯ = ⊤ ↔ AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := by
  have he : (AlgebraicNumbers⟮x⟯⟮y⟯).restrictScalars AlgebraicNumbers = AlgebraicNumbers⟮x,y⟯ := by
    rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union]
  constructor
  · intro h
    apply restrictScalars_injective AlgebraicNumbers
    rw [he, h, restrictScalars_top]
  · intro h
    rw [← he, h, restrictScalars_top]

/-- A nonzero equation, a transcendental first coordinate and the two
generators make the field finite over the rational subfield. -/
theorem presentation_finite {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hG : G ≠ 0) (hx : Transcendental AlgebraicNumbers x)
    (hxy : AlgebraicNumbers⟮x, y⟯ = ⊤) (hEq : aeval ![x, y] G = 0) :
    FiniteDimensional AlgebraicNumbers⟮x⟯ K := by
  have hy : IsAlgebraic AlgebraicNumbers⟮x⟯ y := by
    by_contra h
    exact hG (((independent_pair_iff hx).mpr h).eq_zero_of_aeval_eq_zero G hEq)
  let F := AlgebraicNumbers⟮x⟯
  have hgen : F⟮y⟯ = ⊤ := adjoin_pair_top_iff.mp hxy
  have : FiniteDimensional F F⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hgen).trans
    IntermediateField.topEquiv).toLinearEquiv

/-- Every finite extension of a rational coordinate field has an eligible
irreducible plane equation with that same first coordinate. -/
theorem exists_plane_presentation (hx : Transcendental AlgebraicNumbers x)
    (hfin : FiniteDimensional AlgebraicNumbers⟮x⟯ K) :
    ∃ (y : K) (G : MvPolynomial (Fin 2) AlgebraicNumbers),
      Irreducible G ∧ AlgebraicNumbers⟮x,y⟯ = ⊤ ∧ aeval ![x,y] G = 0 := by
  obtain ⟨y, hy⟩ := Field.exists_primitive_element AlgebraicNumbers⟮x⟯ K
  have hdep : ¬ AlgebraicIndependent AlgebraicNumbers ![x,y] :=
    fun hi => (independent_pair_iff hx |>.mp hi) (Algebra.IsAlgebraic.isAlgebraic y)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨p, hp, hne⟩ := hdep
  let f := aeval (R := AlgebraicNumbers) ![x,y]
  have factor (a : MvPolynomial (Fin 2) AlgebraicNumbers) :
      a ≠ 0 → f a = 0 → ∃ G, Irreducible G ∧ f G = 0 := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => (h rfl).elim
    | unit u hu => exact fun _ h => ((hu.map f).ne_zero h).elim
    | mul a q ha hq ih =>
        intro _ h
        rw [map_mul, mul_eq_zero] at h
        exact h.elim (fun hq0 => ⟨q, hq, hq0⟩) (ih ha)
  obtain ⟨G, hG, he⟩ := factor p hne hp
  exact ⟨y, G, hG, adjoin_pair_top_iff.mpr hy, he⟩

/-- The integral closure of the affine coordinate line supplies a normalized
place for every field satisfying the plane-presentation hypotheses. -/
theorem presentation_has_place {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hG : G ≠ 0) (hx : Transcendental AlgebraicNumbers x)
    (hxy : AlgebraicNumbers⟮x, y⟯ = ⊤) (hEq : aeval ![x, y] G = 0) :
    Nonempty (Place K) := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let i := (AlgebraicNumbers⟮x⟯.val).comp e.toAlgHom
  let : Algebra (RatFunc AlgebraicNumbers) K := i.toRingHom.toAlgebra
  let : Algebra (Polynomial AlgebraicNumbers) K :=
    (i.toRingHom.comp (algebraMap _ (RatFunc AlgebraicNumbers))).toAlgebra
  let : IsScalarTower (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) K :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfin := presentation_finite hG hx hxy hEq
  let : FunctionField AlgebraicNumbers K := RingHom.finite_algebraMap.mp
    ((RingHom.finite_algebraMap.mpr hfin).comp
      (RingHom.Finite.of_surjective e.toRingHom e.surjective))
  let A := FunctionField.ringOfIntegers AlgebraicNumbers K
  let v : IsDedekindDomain.HeightOneSpectrum A :=
    (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
      (FunctionField.ringOfIntegers.not_isField AlgebraicNumbers K)).symm
        (Classical.arbitrary (MaximalSpectrum A))
  refine ⟨v.valuation K, v.valuation_surjective K, ?_⟩
  intro a ha
  let c := algebraMap (Polynomial AlgebraicNumbers) A (Polynomial.C a)
  have hc : algebraMap A K c = algebraMap AlgebraicNumbers K a := by
    change algebraMap (Polynomial AlgebraicNumbers) K (Polynomial.C a) = _
    change i (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (Polynomial.C a)) = _
    rw [RatFunc.algebraMap_C]
    exact i.commutes a
  rw [← hc, v.valuation_eq_one_iff_notMem]
  intro hm
  have hunit : IsUnit c := ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map (algebraMap _ A)
  exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hm hunit)

end PlanePresentations

section MarkedFields

open EffectiveMordell.Arithmetic.PlaneModel MvPolynomial
variable {K : Type} [Field K] [Algebra AlgebraicNumbers K] {x y : K}

/-- The polynomial relation generates the full kernel. A larger prime would
be maximal in the affine plane and force the first coordinate to be constant. -/
theorem presentation_ker {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hG : Irreducible G) (hx : Transcendental AlgebraicNumbers x)
    (hEq : aeval ![x,y] G = 0) :
    RingHom.ker (aeval (R := AlgebraicNumbers) ![x,y]) = Ideal.span {G} := by
  let P := RingHom.ker (aeval (R := AlgebraicNumbers) ![x,y])
  let I := Ideal.span {G}
  have hIP : I ≤ P := P.span_singleton_le_iff_mem.mpr hEq
  change P = I
  by_contra! hne
  have hlt : I < P := lt_of_le_of_ne hIP (Ne.symm hne)
  have : I.IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  have : P.IsPrime := RingHom.ker_isPrime _
  have hI : 1 ≤ I.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hG.ne_zero)
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hlow : (2 : ℕ∞) ≤ P.height :=
    (by exact (add_le_add_left hI 1).trans h₂ : 1 + 1 ≤ P.height)
  have hdim : ringKrullDim (MvPolynomial (Fin 2) AlgebraicNumbers) = 2 := by simp
  have : FiniteRingKrullDim (MvPolynomial (Fin 2) AlgebraicNumbers) :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; decide)
  have hm : P.IsMaximal := Ideal.isMaximal_of_height_eq_ringKrullDim
    (le_antisymm Ideal.height_le_ringKrullDim_of_isPrime
      (hdim ▸ WithBot.coe_le_coe.mpr hlow))
  obtain ⟨p, hp⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal AlgebraicNumbers hm
  have hrel : X 0 - C (p 0) ∈ P := by
    rw [hp, mem_vanishingIdeal_singleton_iff]
    simp
  have hx' : x - algebraMap AlgebraicNumbers K (p 0) = 0 := by
    simpa [P, RingHom.mem_ker] using hrel
  exact hx ((sub_eq_zero.mp hx') ▸ isAlgebraic_algebraMap (p 0))
open IntermediateField
private theorem fractionRing_range {K : Type} [Field K] [Algebra AlgebraicNumbers K]
    (z : Fin 2 → K) (hgen : adjoin AlgebraicNumbers (Set.range z) = ⊤) :
    IsFractionRing (aeval (R := AlgebraicNumbers) z).range K := by
  apply IsFractionRing.of_field
  intro a
  have ha : a ∈ adjoin AlgebraicNumbers (Set.range z) := by rw [hgen]; trivial
  obtain ⟨r, s, he⟩ := (mem_adjoin_range_iff AlgebraicNumbers z a).mp ha
  exact ⟨(aeval z).rangeRestrict r, (aeval z).rangeRestrict s, he⟩

/-- Two witnesses for the same irreducible equation are isomorphic as
marked function fields: one isomorphism carries both named coordinates. -/
theorem presentation_equiv {L : Type} [Field L] [Algebra AlgebraicNumbers L]
    {u v : L} {G : MvPolynomial (Fin 2) AlgebraicNumbers} (hG : Irreducible G)
    (hx : Transcendental AlgebraicNumbers x) (hxy : AlgebraicNumbers⟮x,y⟯ = ⊤)
    (he : aeval ![x,y] G = 0)
    (hu : Transcendental AlgebraicNumbers u) (huv : AlgebraicNumbers⟮u,v⟯ = ⊤)
    (he' : aeval ![u,v] G = 0) :
    ∃ e : K ≃ₐ[AlgebraicNumbers] L, e x = u ∧ e y = v := by
  let f := aeval (R := AlgebraicNumbers) ![x,y]
  let g := aeval (R := AlgebraicNumbers) ![u,v]
  have hker : RingHom.ker f = RingHom.ker g :=
    (presentation_ker hG hx he).trans (presentation_ker hG hu he').symm
  have : IsFractionRing f.range K := fractionRing_range _ (by simpa only [Matrix.range_cons_cons_empty] using hxy)
  have : IsFractionRing g.range L := fractionRing_range _ (by simpa only [Matrix.range_cons_cons_empty] using huv)
  let ef := Ideal.quotientKerEquivRange f
  let eg := Ideal.quotientKerEquivRange g
  let j := Ideal.quotientEquivAlgOfEq AlgebraicNumbers hker
  let e := (ef.symm.trans j).trans eg
  let a : K ≃ₐ[AlgebraicNumbers] L := IsFractionRing.algEquivOfAlgEquiv e
  have hmap (r : MvPolynomial (Fin 2) AlgebraicNumbers) : a (f r) = g r := by
    have hf : ef (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r := rfl
    change a (algebraMap f.range K (f.rangeRestrict r)) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap (h := e)]
    change (eg (j (ef.symm (f.rangeRestrict r))) : L) = g r
    rw [← hf, ef.symm_apply_apply]
    rfl
  exact ⟨a, by simpa [f,g] using hmap (X 0), by simpa [f,g] using hmap (X 1)⟩

end MarkedFields

section ValuationTransport

open EffectiveMordell.Arithmetic.PlaneModel
open scoped WithZero

variable {K L : Type} [Field K] [Field L]
  [Algebra AlgebraicNumbers K] [Algebra AlgebraicNumbers L]

/-- Transport normalized places by precomposition with the inverse field map. -/
def placeEquiv (e : K ≃ₐ[AlgebraicNumbers] L) : Place K ≃ Place L where
  toFun v := ⟨v.1.comap e.symm.toRingHom, v.2.1.comp e.symm.surjective,
    fun a ha => by change v.1 (e.symm (algebraMap _ _ a)) = 1; rw [e.symm.commutes]; exact v.2.2 a ha⟩
  invFun w := ⟨w.1.comap e.toRingHom, w.2.1.comp e.surjective,
    fun a ha => by change w.1 (e (algebraMap _ _ a)) = 1; rw [e.commutes]; exact w.2.2 a ha⟩
  left_inv v := by
    apply Subtype.ext
    ext f
    change v.1 (e.symm (e f)) = v.1 f
    rw [e.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    ext f
    change w.1 (e (e.symm f)) = w.1 f
    rw [e.apply_symm_apply]

/-- Isomorphic presentations have the same dimension for every transported
archive divisor, including divisors with negative coefficients. -/
theorem poleSpace_finrank (e : K ≃ₐ[AlgebraicNumbers] L) (D : Place L →₀ ℤ) :
    Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
      {f : K | ∀ v : Place K, v.1 f ≤ WithZero.exp (D (placeEquiv e v))}) =
    Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
      {f : L | ∀ w : Place L, w.1 f ≤ WithZero.exp (D w)}) := by
  apply LinearEquiv.finrank_eq (e.toLinearEquiv.ofSubmodules _ _ ?_)
  rw [Submodule.map_span]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩ w
    exact ha ((placeEquiv e).symm w) |> fun h => by
      rwa [Equiv.apply_symm_apply] at h
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    intro v
    exact hb (placeEquiv e v)

/-- Invariance of the archive's eventual divisor formula under a base-field
algebra equivalence. The same lower threshold works. -/
theorem valuationGenus_map (e : K ≃ₐ[AlgebraicNumbers] L) {g : ℕ}
    (hg : Genus K g) : Genus L g := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, fun D hD => ?_⟩
  let D' := Finsupp.equivMapDomain (placeEquiv e).symm D
  have hd : D'.degree = D.degree := by
    simp [D', Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  have h := hN D' (hd ▸ hD)
  simp only [D', Finsupp.equivMapDomain_apply, Equiv.symm_symm] at h
  rw [← poleSpace_finrank e D]
  exact h.trans (congrArg (· + 1) hd)

theorem valuationGenus_equiv (e : K ≃ₐ[AlgebraicNumbers] L) (g : ℕ) :
    Genus K g ↔ Genus L g :=
  ⟨valuationGenus_map e, valuationGenus_map e.symm⟩

end ValuationTransport

section MarkedCoordinates

open EffectiveMordell.Arithmetic.PlaneModel IntermediateField MvPolynomial
variable {K L : Type} [Field K] [Field L] [Algebra AlgebraicNumbers K] [Algebra AlgebraicNumbers L]

private theorem map_presentation (e : K ≃ₐ[AlgebraicNumbers] L)
    {x y : K} {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hx : Transcendental AlgebraicNumbers x) (hxy : AlgebraicNumbers⟮x,y⟯ = ⊤)
    (he : aeval ![x,y] G = 0) : Transcendental AlgebraicNumbers (e x) ∧
      AlgebraicNumbers⟮e x, e y⟯ = ⊤ ∧ aeval ![e x, e y] G = 0 := by
  refine ⟨fun ha => hx ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp ha), ?_, ?_⟩
  · have him : e.toAlgHom '' ({x,y} : Set K) = {e x,e y} := by simp
    rw [← him, ← adjoin_map, hxy, ← AlgHom.fieldRange_eq_map]
    exact e.fieldRange_eq_top
  · have hv : (fun j => e.toAlgHom ((![x,y] : Fin 2 → K) j)) = ![e x, e y] := by
      funext j
      fin_cases j <;> rfl
    rw [← hv, ← comp_aeval_apply, he, map_zero]

end MarkedCoordinates

section RegularForms

open EffectiveMordell.Arithmetic AlgebraicGeometry CategoryTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The archive's span on a subalgebra is exactly the image of its
ordinary Kähler differentials inside the field differentials. -/
theorem formsOn_eq_range (A : Subalgebra k K) :
    SmoothCurve.formsOn k (A : Set K) =
      LinearMap.range ((KaehlerDifferential.map k k A K).restrictScalars k) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, hc, u, hu, rfl⟩
    refine ⟨(⟨c, hc⟩ : A) • KaehlerDifferential.D k A ⟨u, hu⟩, ?_⟩
    simp only [LinearMap.restrictScalars_apply, LinearMap.map_smul, KaehlerDifferential.map_D]
    exact (IsScalarTower.algebraMap_smul K (⟨c, hc⟩ : A) _).symm
  · rintro _ ⟨η, rfl⟩
    obtain ⟨l, rfl⟩ := KaehlerDifferential.linearCombination_surjective k A η
    simp only [LinearMap.restrictScalars_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, LinearMap.map_smul, KaehlerDifferential.map_D]
    exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨(l u : K), (l u).2, (u : K), u.2,
      (IsScalarTower.algebraMap_smul K (l u) _).symm⟩

/-- Constants factor through each stalk on the specified curve. -/
theorem constant_mem_localRing (C : SmoothCurve k) (p : C.X) (a : k) :
    algebraMap k C.field a ∈ SmoothCurve.localRing p := by
  have : Nonempty (⊤ : C.X.Opens) := ⟨⟨p, trivial⟩⟩
  let s := ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop) a
  refine ⟨C.X.presheaf.germ ⊤ p trivial s, ?_⟩
  exact C.X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := p) trivial s

/-- The archive stalk image with its constant-field algebra structure. -/
def localSubalgebra (C : SmoothCurve k) (p : C.X) : Subalgebra k C.field where
  __ := SmoothCurve.localRing p
  algebraMap_mem' := constant_mem_localRing C p

/-- Membership in the archive's global differential space is exactly
pointwise liftability from Kähler differentials on the embedded local rings. -/
theorem mem_forms_iff_local_differentials (C : SmoothCurve k) (ω : Ω[C.field⁄k]) :
    ω ∈ C.forms ↔ ∀ p : C.X, ∃ η : Ω[localSubalgebra C p⁄k],
        KaehlerDifferential.map k k (localSubalgebra C p) C.field η = ω := by
  rw [SmoothCurve.forms, Submodule.mem_iInf]
  apply forall_congr'
  intro p
  change ω ∈ SmoothCurve.formsOn k (localSubalgebra C p : Set C.field) ↔ _
  rw [formsOn_eq_range]
  rfl

end RegularForms

section Stalks

open IsLocalRing
open scoped TensorProduct

private theorem local_smooth_curve_ring (k B A : Type) [Field k] [PerfectField k]
    [CommRing B] [Nontrivial B] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k B] [Algebra B A] [Algebra k A] [IsScalarTower k B A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k B] (S : Submonoid B)
    [IsLocalization S A] : IsField A ∨ IsDiscreteValuationRing A := by
  have : Algebra.IsStandardSmooth k B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing S A
    (Algebra.FiniteType.isNoetherianRing k B)
  let κ := ResidueField A
  have : Algebra.EssFiniteType B A := .of_isLocalization A S
  have : Algebra.EssFiniteType k A := .comp k B A
  have : Algebra.EssFiniteType k κ := Algebra.EssFiniteType.comp k A (ResidueField A)
  have : Algebra.FormallyEtale B A := Algebra.FormallyEtale.of_isLocalization S
  have : Algebra.FormallySmooth k A := .comp k B A
  have h₁ : Module.finrank B Ω[B⁄k] = 1 := Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) 1)
  let b := Module.finBasisOfFinrankEq B Ω[B⁄k] h₁
  let bA := (b.baseChange A).map (KaehlerDifferential.isBaseChange_of_formallyEtale k B A).equiv
  let bκ := bA.baseChange κ
  have hdim : Module.finrank κ (κ ⊗[A] Ω[A⁄k]) = 1 := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bκ
  have hsub : Subsingleton (Algebra.H1Cotangent k κ) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  have hinj := (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k)
    (residue_surjective (R := A))).mpr hsub
  let e := Ideal.Cotangent.equivOfEq (maximalIdeal A) _ (ker_residue (R := A)).symm
  let l := (KaehlerDifferential.kerCotangentToTensor k A κ).comp e.toLinearMap
  let lκ := l.extendScalarsOfSurjective (residue_surjective (R := A))
  have : Module.Finite κ (κ ⊗[A] Ω[A⁄k]) := Module.Finite.of_basis bκ
  have hle : Module.finrank κ (CotangentSpace A) ≤ 1 := by
    rw [← hdim]
    exact LinearMap.finrank_le_finrank_of_injective (f := lκ) (hinj.comp e.injective)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
  · exact Or.inl (finrank_cotangentSpace_eq_zero_iff.mp h)
  · exact Or.inr (finrank_CotangentSpace_eq_one_iff.mp h)

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel
open AlgebraicGeometry CategoryTheory

/-- For the actual smooth relative-dimension-one morphism, every stalk
is a field or a discrete valuation ring. -/
theorem stalk_field_or_dvr (C : SmoothCurve AlgebraicNumbers) (p : C.X) :
    IsField (C.X.presheaf.stalk p) ∨ IsDiscreteValuationRing (C.X.presheaf.stalk p) := by
  obtain ⟨U, _, V, hV, hp, hVU, hStd⟩ := C.smooth.exists_isStandardSmoothOfRelativeDimension p
  have hU : U = ⊤ := by
    apply top_unique
    intro q _
    have he : q = C.hom p := Subsingleton.elim _ _
    exact he ▸ hVU hp
  subst U
  let R := Γ(Spec (.of AlgebraicNumbers), ⊤)
  let B := Γ(C.X,V)
  let A := C.X.presheaf.stalk p
  let e := (Scheme.ΓSpecIso (.of AlgebraicNumbers)).commRingCatIsoToRingEquiv
  let : Field R := (e.toMulEquiv.isField (Field.toIsField AlgebraicNumbers)).toField
  have : CharZero R := e.toRingHom.charZero
  have : Nonempty V := ⟨⟨p,hp⟩⟩
  let f := (C.hom.appLE ⊤ V hVU).hom
  let : Algebra R B := f.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R B := hStd
  let q : V := ⟨p,hp⟩
  let : Algebra B A := TopCat.Presheaf.algebra_section_stalk C.X.presheaf q
  let : Algebra R A := ((algebraMap B A).comp f).toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' rfl
  have := hV.isLocalization_stalk q
  exact local_smooth_curve_ring R B A (hV.primeIdealOf q).asIdeal.primeCompl

end Stalks

section Centers

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel
open AlgebraicGeometry CategoryTheory

private theorem generic_over_base (C : SmoothCurve AlgebraicNumbers) :
    C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom =
      Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers C.field)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫ C.hom.appTop ≫
    C.X.presheaf.germ ⊤ (genericPoint C.X) trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ]
  simp only [Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Properness puts the embedded local ring at a center of each archive
place inside its valuation ring, via the actual generic-point morphism. -/
theorem place_has_center (C : SmoothCurve AlgebraicNumbers) (v : Place C.field) :
    ∃ p : C.X, SmoothCurve.localRing p ≤ v.1.valuationSubring.toSubring := by
  let A := v.1.valuationSubring
  let inc := CommRingCat.ofHom (algebraMap A C.field)
  let base : AlgebraicNumbers →+* A := (algebraMap AlgebraicNumbers C.field).codRestrict A.toSubring
    (fun a => by
      change v.1 (algebraMap AlgebraicNumbers C.field a) ≤ 1
      by_cases h : a = 0
      · simp [h]
      · exact le_of_eq (v.2.2 a h))
  let sq : ValuativeCommSq C.hom :=
    { R := A, K := C.field, i₁ := C.X.fromSpecStalk (genericPoint C.X),
      i₂ := Spec.map (CommRingCat.ofHom base),
      commSq := ⟨by rw [← Spec.map_comp]; exact generic_over_base C⟩ }
  have hc : UniversallyClosed C.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have : sq.commSq.HasLift := hc.1 sq
  let lift : Spec (.of A) ⟶ C.X := sq.commSq.lift
  have fac : Spec.map inc ≫ lift = C.X.fromSpecStalk (genericPoint C.X) := sq.commSq.fac_left
  let p := lift (IsLocalRing.closedPoint A)
  let θ := Scheme.stalkClosedPointTo lift
  let sp : genericPoint C.X ⤳ p := (genericPoint_spec C.X).specializes trivial
  have hmap : θ ≫ inc = C.X.presheaf.stalkSpecializes sp := by
    apply Spec.map_injective
    apply (cancel_mono (C.X.fromSpecStalk p)).mp
    rw [Spec.map_comp, Category.assoc]
    change Spec.map inc ≫ (Spec.map (Scheme.stalkClosedPointTo lift) ≫ C.X.fromSpecStalk _) = _
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact fac
  refine ⟨p, ?_⟩
  rintro z ⟨b, rfl⟩
  have hv := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmap) b
  change (θ b : C.field) = algebraMap (C.X.presheaf.stalk p) C.field b at hv
  exact hv ▸ (θ b).2

private theorem formsOn_le {k K : Type} [Field k] [Field K] [Algebra k K]
    {A B : Set K} (hab : A ⊆ B) : SmoothCurve.formsOn k A ≤ SmoothCurve.formsOn k B := by
  apply Submodule.span_mono
  rintro _ ⟨c,hc,u,hu,rfl⟩
  exact ⟨c, hab hc, u, hab hu, rfl⟩

private theorem forms_le_local {k : Type} [Field k] (C : SmoothCurve k) (p : C.X) :
    C.forms ≤ SmoothCurve.formsOn (K := C.field) k (SmoothCurve.localRing p : Set C.field) :=
  iInf_le _ p

/-- Every global archive differential is regular in every normalized
valuation ring of the curve field. -/
theorem forms_le_place_forms (C : SmoothCurve AlgebraicNumbers) (v : Place C.field) :
    C.forms ≤ SmoothCurve.formsOn (K := C.field) AlgebraicNumbers
      {f : C.field | v.1 f ≤ 1} := by
  obtain ⟨p, hp⟩ := place_has_center C v
  have hs : (SmoothCurve.localRing p : Set C.field) ⊆ {f : C.field | v.1 f ≤ 1} := hp
  exact (forms_le_local C p).trans (formsOn_le (k := AlgebraicNumbers) hs)

end Centers

section StalkPlaces

open EffectiveMordell.Arithmetic
open EffectiveMordell.Arithmetic.PlaneModel

private theorem mem_localRing_iff_dvr_valuation (C : SmoothCurve AlgebraicNumbers) (p : C.X)
    [IsDiscreteValuationRing (C.X.presheaf.stalk p)] (z : C.field) :
    z ∈ SmoothCurve.localRing p ↔
      (IsDiscreteValuationRing.maximalIdeal (C.X.presheaf.stalk p)).valuation C.field z ≤ 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (IsDiscreteValuationRing.maximalIdeal (C.X.presheaf.stalk p)).valuation_le_one b
  · exact IsDiscreteValuationRing.exists_lift_of_le_one (A := C.X.presheaf.stalk p)

/-- The normalized archive place obtained from the maximal ideal of a DVR stalk. -/
def stalkPlace (C : SmoothCurve AlgebraicNumbers)
    (p : {q : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk q)}) : Place C.field := by
  letI := p.2
  let m := IsDiscreteValuationRing.maximalIdeal (C.X.presheaf.stalk p.1)
  let w := m.valuation C.field
  have hc (a : AlgebraicNumbers) : w (algebraMap AlgebraicNumbers C.field a) ≤ 1 :=
    (mem_localRing_iff_dvr_valuation C p.1 _).mp (constant_mem_localRing C p.1 a)
  refine ⟨w, m.valuation_surjective C.field, ?_⟩
  intro a ha
  apply le_antisymm (hc a)
  have hm := mul_le_mul_of_nonneg_left (hc a⁻¹) (show 0 ≤ w (algebraMap AlgebraicNumbers C.field a) from zero_le)
  simpa only [mul_one, ← map_mul, mul_inv_cancel₀ ha, map_one] using hm

theorem mem_localRing_iff_stalkPlace (C : SmoothCurve AlgebraicNumbers)
    (p : {q : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk q)}) (z : C.field) :
    z ∈ SmoothCurve.localRing p.1 ↔ (stalkPlace C p).1 z ≤ 1 := by
  let := p.2
  exact mem_localRing_iff_dvr_valuation C p.1 z

/-- A discrete valuation stalk realizes an actual normalized archive place
with precisely that embedded local ring. -/
theorem place_of_dvr_stalk (C : SmoothCurve AlgebraicNumbers) (p : C.X)
    [IsDiscreteValuationRing (C.X.presheaf.stalk p)] :
    ∃ v : Place C.field, ∀ z, z ∈ SmoothCurve.localRing p ↔ v.1 z ≤ 1 :=
  ⟨stalkPlace C ⟨p, inferInstance⟩, mem_localRing_iff_stalkPlace C ⟨p, inferInstance⟩⟩

private theorem mem_formsOn_univ {k K : Type} [Field k] [Field K] [Algebra k K]
    (ω : Ω[K⁄k]) : ω ∈ SmoothCurve.formsOn k (Set.univ : Set K) := by
  obtain ⟨l, rfl⟩ := KaehlerDifferential.linearCombination_surjective k K ω
  exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨l u, trivial, u, trivial, rfl⟩

end StalkPlaces

section NormalizedPlaces

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel
open scoped WithZero
open WithZero
variable {K : Type} [Field K] [Algebra AlgebraicNumbers K]

/-- The specified surjections onto the integral value group remove the
usual rescaling ambiguity of equivalent valuations. -/
theorem normalized_place_ext {v w : Place K} (h : v.1.IsEquiv w.1) : v = w := by
  obtain ⟨t, ht⟩ := w.2.1 (exp (1 : ℤ))
  have hp : 1 < v.1 t := h.one_lt_iff_one_lt.mpr (by simp [ht])
  have ht0 : v.1 t ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hlog : 0 < log (v.1 t) := by rwa [← one_lt_exp_iff, exp_log ht0]
  have hpowers (f : K) (hf : f ≠ 0) :
      v.1 f = (v.1 t) ^ log (w.1 f) := by
    rw [← map_zpow₀]
    apply h.eq_iff.mpr
    rw [map_zpow₀, ht]
    simp [exp_log ((map_ne_zero w.1).2 hf)]
  obtain ⟨a, ha⟩ := v.2.1 (exp (1 : ℤ))
  have ha0 : a ≠ 0 := by rintro rfl; exact exp_ne_zero (ha.symm.trans v.1.map_zero)
  have hprod : log (w.1 a) * log (v.1 t) = 1 := by
    simpa [log_zpow, zsmul_eq_mul] using congrArg WithZero.log ((hpowers a ha0).symm.trans ha)
  have hn : log (v.1 t) = 1 :=
    Int.eq_one_of_dvd_one hlog.le ⟨_, by rw [mul_comm, hprod]⟩
  have ht' : v.1 t = exp (1 : ℤ) := (exp_log ht0).symm.trans (congrArg exp hn)
  apply Subtype.ext
  ext f
  by_cases hf : f = 0
  · simp [hf]
  · rw [hpowers f hf, ht']
    simp [exp_log ((map_ne_zero w.1).2 hf)]

/-- Conversely, every normalized place has exactly the valuation ring of
a discrete valuation stalk. -/
theorem exists_stalk_eq_valuationRing (C : SmoothCurve AlgebraicNumbers) (v : Place C.field) :
    ∃ p : C.X, IsDiscreteValuationRing (C.X.presheaf.stalk p) ∧
      SmoothCurve.localRing p = v.1.valuationSubring.toSubring := by
  obtain ⟨p, hp⟩ := place_has_center C v
  obtain ⟨u, hu⟩ := v.2.1 (exp (1 : ℤ))
  have hnu : u ∉ v.1.valuationSubring := by
    change ¬ v.1 u ≤ 1
    simp [hu]
  rcases stalk_field_or_dvr C p with hf | hd
  · have hs := (IsFractionRing.surjective_iff_isField (R := C.X.presheaf.stalk p)
        (K := C.field)).mpr hf
    exact (hnu (hp (hs u))).elim
  · let A := C.X.presheaf.stalk p
    let m := IsDiscreteValuationRing.maximalIdeal A
    let W := (m.valuation C.field).valuationSubring
    have hW : W.toSubring = SmoothCurve.localRing p := by
      ext z
      exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one (A := A),
        fun ⟨b, hb⟩ => hb ▸ m.valuation_le_one b⟩
    have he : W = v.1.valuationSubring := by
      apply ValuationSubring.eq_of_le_of_ne_top
      · exact (hW ▸ hp : W.toSubring ≤ v.1.valuationSubring.toSubring)
      · intro h
        exact hnu (h ▸ ValuationSubring.mem_top u)
    exact ⟨p, hd, hW.symm.trans (congrArg ValuationSubring.toSubring he)⟩

end NormalizedPlaces

section PlacesAndPoints

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel
open AlgebraicGeometry CategoryTheory

private def stalkRangeEquiv (C : SmoothCurve AlgebraicNumbers) (p : C.X) :
    C.X.presheaf.stalk p ≃+* SmoothCurve.localRing p :=
  RingEquiv.ofBijective (algebraMap (C.X.presheaf.stalk p) C.field).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective _ _ (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

/-- On a separated archive curve the embedded local ring determines the point. -/
theorem localRing_injective (C : SmoothCurve AlgebraicNumbers) :
    Function.Injective (fun p : C.X => SmoothCurve.localRing p) := by
  intro p q h
  let e : C.X.presheaf.stalk q ≃+* C.X.presheaf.stalk p :=
    ((stalkRangeEquiv C q).trans (RingEquiv.subringCongr h.symm)).trans (stalkRangeEquiv C p).symm
  let f := CommRingCat.ofHom e.toRingHom
  let ip := CommRingCat.ofHom (algebraMap (C.X.presheaf.stalk p) C.field)
  let iq := CommRingCat.ofHom (algebraMap (C.X.presheaf.stalk q) C.field)
  have hef : f ≫ ip = iq := by
    ext x
    exact congrArg Subtype.val ((stalkRangeEquiv C p).apply_symm_apply
      (RingEquiv.subringCongr h.symm (stalkRangeEquiv C q x)))
  have : IsDominant (Spec.map ip) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap (C.X.presheaf.stalk p) C.field) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (C.X.presheaf.stalk p) C.field)]
    exact bot_le
  have : C.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from C.hom]; infer_instance⟩
  have fac (a : C.X) : Spec.map (CommRingCat.ofHom (algebraMap (C.X.presheaf.stalk a) C.field)) ≫
      C.X.fromSpecStalk a = C.X.fromSpecStalk (genericPoint C.X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec C.X).specializes trivial)
  have heq : C.X.fromSpecStalk p = Spec.map f ≫ C.X.fromSpecStalk q := by
    apply ext_of_isDominant (Spec.map ip)
    rw [← Category.assoc, ← Spec.map_comp, hef]
    exact (fac p).trans (fac q).symm
  have : IsLocalHom f.hom := IsLocalHom.of_surjective f.hom e.surjective
  calc
    p = C.X.fromSpecStalk p (IsLocalRing.closedPoint _) := Scheme.fromSpecStalk_closedPoint.symm
    _ = (Spec.map f ≫ C.X.fromSpecStalk q) (IsLocalRing.closedPoint _) := by rw [heq]
    _ = C.X.fromSpecStalk q (Spec.map f (IsLocalRing.closedPoint _)) := rfl
    _ = q := by rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- Normalized archive places correspond bijectively to the DVR points of
the given curve, with equality of their embedded valuation rings. -/
theorem places_equiv_dvr_points (C : SmoothCurve AlgebraicNumbers) :
    ∃ e : Place C.field ≃ {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)},
      ∀ v, SmoothCurve.localRing (e v).1 = v.1.valuationSubring.toSubring := by
  classical
  let point (v : Place C.field) := Classical.choose (exists_stalk_eq_valuationRing C v)
  have spec (v : Place C.field) : IsDiscreteValuationRing (C.X.presheaf.stalk (point v)) ∧
      SmoothCurve.localRing (point v) = v.1.valuationSubring.toSubring :=
    Classical.choose_spec (exists_stalk_eq_valuationRing C v)
  let f (v : Place C.field) : {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)} :=
    ⟨point v, (spec v).1⟩
  have inj : Function.Injective f := by
    intro v w h
    have hp : point v = point w := congrArg Subtype.val h
    have hs := (spec v).2.symm.trans ((congrArg (fun p : C.X => SmoothCurve.localRing p) hp).trans
      (spec w).2)
    apply normalized_place_ext
    apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    ext z
    exact SetLike.ext_iff.mp hs z
  have sur : Function.Surjective f := by
    rintro ⟨p, hD⟩
    obtain ⟨v, hv⟩ := place_of_dvr_stalk C p
    refine ⟨v, Subtype.ext (localRing_injective C ?_)⟩
    exact (spec v).2.trans (SetLike.ext (fun z => (hv z).symm))
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun v => (spec v).2⟩

/-- The archive's eventual genus formula can be read on divisors indexed by
DVR points, using the canonical valuation of each stalk. All signed divisors
and the same integral threshold occur on both sides. -/
theorem valuationGenus_iff_dvr_divisors (C : SmoothCurve AlgebraicNumbers) (g : ℕ) :
    Genus C.field g ↔ ∃ N : ℤ,
      ∀ D : {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)} →₀ ℤ, N ≤ D.degree →
        (Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
          {z : C.field | ∀ p, (stalkPlace C p).1 z ≤ WithZero.exp (D p)}) : ℤ) + g = D.degree + 1 := by
  obtain ⟨e, he⟩ := places_equiv_dvr_points C
  have ident (v : Place C.field) : stalkPlace C (e v) = v := by
    apply normalized_place_ext
    apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    ext z
    exact ((mem_localRing_iff_stalkPlace C (e v) z).symm.trans (SetLike.ext_iff.mp (he v) z))
  have rank (D : {p : C.X // IsDiscreteValuationRing (C.X.presheaf.stalk p)} →₀ ℤ)
      (E : Place C.field →₀ ℤ) (hDE : ∀ v, D (e v) = E v) :
      Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
        {z : C.field | ∀ p, (stalkPlace C p).1 z ≤ WithZero.exp (D p)}) =
      Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers
        {z : C.field | ∀ v : Place C.field, v.1 z ≤ WithZero.exp (E v)}) := by
    apply congrArg (fun S : Set C.field => Module.finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers S))
    ext z
    constructor
    · intro h v
      have hz := h (e v)
      rwa [ident v, hDE v] at hz
    · intro h p
      obtain ⟨v, rfl⟩ := e.surjective p
      rw [ident v, hDE v]
      exact h v
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N, fun D hD => ?_⟩
    let E := Finsupp.equivMapDomain e.symm D
    have hd : E.degree = D.degree := by
      simp [E, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
    have h := hN E (hd ▸ hD)
    rw [rank D E (fun v => by simp [E, Finsupp.equivMapDomain_apply])]
    exact h.trans (congrArg (· + 1) hd)
  · rintro ⟨N,hN⟩
    refine ⟨N, fun D hD => ?_⟩
    let E := Finsupp.equivMapDomain e D
    have hd : E.degree = D.degree := by
      simp [E, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
    have h := hN E (hd ▸ hD)
    rw [rank E D (fun v => by simp [E, Finsupp.equivMapDomain_apply])] at h
    exact h.trans (congrArg (· + 1) hd)

end PlacesAndPoints

section DifferentialTransport

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

private def differentialMap (e : K ≃ₐ[k] L) : Ω[K⁄k] →ₗ[k] Ω[L⁄k] := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  exact (KaehlerDifferential.map k k K L).restrictScalars k

private theorem differentialMap_smul_D (e : K ≃ₐ[k] L) (c u : K) :
    differentialMap e (c • KaehlerDifferential.D k K u) =
      e c • KaehlerDifferential.D k L (e u) := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  change KaehlerDifferential.map k k K L _ = _
  rw [LinearMap.map_smul, KaehlerDifferential.map_D]
  exact (IsScalarTower.algebraMap_smul L c _).symm

private theorem differentialMap_inverse (e : K ≃ₐ[k] L) (ω : Ω[K⁄k]) :
    differentialMap e.symm (differentialMap e ω) = ω := by
  obtain ⟨l,rfl⟩ := KaehlerDifferential.linearCombination_surjective k K ω
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    differentialMap_smul_D, e.symm_apply_apply]

private theorem differentialMap_mem_formsOn (e : K ≃ₐ[k] L) (B : Set L) {ω : Ω[K⁄k]}
    (hω : ω ∈ SmoothCurve.formsOn k (e ⁻¹' B)) :
    differentialMap e ω ∈ SmoothCurve.formsOn k B := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨c,hc,u,hu,rfl⟩
    rw [differentialMap_smul_D]
    exact Submodule.subset_span ⟨e c,hc,e u,hu,rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

section
variable {F E : Type} [Field F] [Field E] [Algebra AlgebraicNumbers F] [Algebra AlgebraicNumbers E]

private theorem differentialMap_mem_all (e : F ≃ₐ[AlgebraicNumbers] E)
    (ω : Ω[F⁄AlgebraicNumbers]) (hω : ∀ v : Place F,
      ω ∈ SmoothCurve.formsOn AlgebraicNumbers {z : F | v.1 z ≤ 1}) :
    ∀ w : Place E, differentialMap e ω ∈ SmoothCurve.formsOn AlgebraicNumbers {z : E | w.1 z ≤ 1} :=
  fun w => differentialMap_mem_formsOn e _ (hω ((placeEquiv e).symm w))

/-- The dimension of the intersection of all valuation-ring differential
spaces is a function-field invariant over the constant field. -/
theorem valuationForms_finrank_equiv (e : F ≃ₐ[AlgebraicNumbers] E) :
    Module.finrank AlgebraicNumbers ↥(⨅ v : Place F,
      SmoothCurve.formsOn AlgebraicNumbers {z : F | v.1 z ≤ 1}) =
    Module.finrank AlgebraicNumbers ↥(⨅ w : Place E,
      SmoothCurve.formsOn AlgebraicNumbers {z : E | w.1 z ≤ 1}) := by
  let d : Ω[F⁄AlgebraicNumbers] ≃ₗ[AlgebraicNumbers] Ω[E⁄AlgebraicNumbers] :=
    { differentialMap e with
      invFun := differentialMap e.symm
      left_inv := differentialMap_inverse e
      right_inv := differentialMap_inverse e.symm }
  apply LinearEquiv.finrank_eq (d.ofSubmodules _ _ ?_)
  ext η
  constructor
  · rintro ⟨ω,hω,rfl⟩
    exact (Submodule.mem_iInf _).mpr (differentialMap_mem_all e ω ((Submodule.mem_iInf _).mp hω))
  · intro hη
    refine ⟨differentialMap e.symm η, ?_, differentialMap_inverse e.symm η⟩
    exact (Submodule.mem_iInf _).mpr (differentialMap_mem_all e.symm η ((Submodule.mem_iInf _).mp hη))
end

end DifferentialTransport

section AllPlaces

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel

/-- On each archived curve the intersection defining regular differentials
is exactly the intersection over its normalized valuation rings. -/
theorem forms_eq_valuation_forms (C : SmoothCurve AlgebraicNumbers) :
    C.forms = ⨅ v : Place C.field, SmoothCurve.formsOn (K := C.field) AlgebraicNumbers
      {z : C.field | v.1 z ≤ 1} := by
  apply le_antisymm
  · exact le_iInf (forms_le_place_forms C)
  · intro ω hω
    apply (Submodule.mem_iInf _).mpr
    intro p
    rcases stalk_field_or_dvr C p with h | h
    · have hs := (IsFractionRing.surjective_iff_isField (R := C.X.presheaf.stalk p)
        (K := C.field)).mpr h
      have hu : (SmoothCurve.localRing p : Set C.field) = Set.univ := by
        ext z
        exact iff_true_intro (hs z)
      rw [hu]
      exact mem_formsOn_univ ω
    · obtain ⟨v, hv⟩ := place_of_dvr_stalk C p
      have hv' : (SmoothCurve.localRing p : Set C.field) = {z : C.field | v.1 z ≤ 1} :=
        Set.ext hv
      rw [hv']
      exact (Submodule.mem_iInf _).mp hω v

/-- The curve's regular-differential genus is invariant under an isomorphism
of its function field over the archive base. -/
theorem smooth_genus_equiv (C D : SmoothCurve AlgebraicNumbers)
    (e : C.field ≃ₐ[AlgebraicNumbers] D.field) : C.genus = D.genus := by
  unfold SmoothCurve.genus
  rw [forms_eq_valuation_forms C, forms_eq_valuation_forms D]
  exact valuationForms_finrank_equiv e

end AllPlaces

section RationalField

open EffectiveMordell.Arithmetic.PlaneModel
open scoped WithZero
open WithZero

private def infinityPlace : Place (RatFunc AlgebraicNumbers) := by
  classical
  refine ⟨RatFunc.inftyValuation _, ?_, fun a ha => RatFunc.inftyValuation.C _ ha⟩
  intro b
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb]⟩
  · exact ⟨RatFunc.X ^ log b, (RatFunc.inftyValuation.X_zpow _ _).trans (exp_log hb)⟩

private theorem eq_infinity_of_pole (v : Place (RatFunc AlgebraicNumbers))
    (hp : 1 < v.1 RatFunc.X) : v = infinityPlace := by
  classical
  have : v.1.IsTrivialOn AlgebraicNumbers := ⟨v.2.2⟩
  obtain ⟨f, hf⟩ := v.2.1 (exp (1 : ℤ))
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hf.symm.trans v.1.map_zero)
  have hv0 : v.1 RatFunc.X ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hvlog : 0 < log (v.1 RatFunc.X) := by
    rwa [← one_lt_exp_iff, exp_log hv0]
  have hprod : f.intDegree * log (v.1 RatFunc.X) = 1 := by
    have h := congrArg WithZero.log ((RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X hp hf0).symm.trans hf)
    simpa [log_zpow, zsmul_eq_mul] using h
  have hn : log (v.1 RatFunc.X) = 1 :=
    Int.eq_one_of_dvd_one (by omega) ⟨f.intDegree, by rw [mul_comm, hprod]⟩
  have hX : v.1 RatFunc.X = exp (1 : ℤ) := (exp_log hv0).symm.trans (congrArg exp hn)
  apply Subtype.ext
  ext z
  by_cases hz : z = 0
  · simp [hz]
  · rw [RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X hp hz, hX]
    change exp (1 : ℤ) ^ z.intDegree = RatFunc.inftyValuation AlgebraicNumbers z
    simp [RatFunc.inftyValuation_apply, hz]

/-- An eventual archive genus of the rational function field must be zero.
The monomials of degree at most n give n+1 independent functions whose
only possible pole lies at the normalized infinity place. -/
theorem rational_genus_eq_zero {g : ℕ} (hg : Genus (RatFunc AlgebraicNumbers) g) : g = 0 := by
  classical
  obtain ⟨N, hN⟩ := hg
  let n := N.toNat + g
  let D : Place (RatFunc AlgebraicNumbers) →₀ ℤ := Finsupp.single infinityPlace (n : ℤ)
  let V := Submodule.span AlgebraicNumbers {f : RatFunc AlgebraicNumbers |
    ∀ v : Place (RatFunc AlgebraicNumbers), v.1 f ≤ exp (D v)}
  have hdeg : D.degree = (n : ℤ) := Finsupp.degree_single _ _
  have hng : g ≤ n := Nat.le_add_left _ _
  have hNn : N ≤ (n : ℤ) := by dsimp [n]; omega
  have hdim : (Module.finrank AlgebraicNumbers V : ℤ) + g = n + 1 := by
    simpa only [hdeg] using hN D (hdeg ▸ hNn)
  have : Module.Finite AlgebraicNumbers V := Module.finite_of_finrank_pos (by omega)
  let i := IsScalarTower.toAlgHom AlgebraicNumbers (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
  let U := Polynomial.degreeLT AlgebraicNumbers (n + 1)
  have hmem (p : U) : i p ∈ V := by
    apply Submodule.subset_span
    intro v
    by_cases hp : 1 < v.1 RatFunc.X
    · have hv := eq_infinity_of_pole v hp
      subst v
      rw [show D infinityPlace = (n : ℤ) from Finsupp.single_eq_same]
      by_cases h0 : (p : Polynomial AlgebraicNumbers) = 0
      · simp [h0]
      · change RatFunc.inftyValuationDef AlgebraicNumbers (algebraMap _ _ (p : Polynomial AlgebraicNumbers)) ≤ _
        rw [RatFunc.inftyValuation.polynomial _ h0, exp_le_exp]
        have hb := Polynomial.mem_degreeLT.mp p.2
        have hn := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hb
        exact_mod_cast Nat.le_of_lt_succ hn
    · have hv : v ≠ infinityPlace := by
        rintro rfl
        apply hp
        change 1 < RatFunc.inftyValuation _ RatFunc.X
        simp
      have : v.1.IsTrivialOn AlgebraicNumbers := ⟨v.2.2⟩
      rw [show D v = 0 from Finsupp.single_eq_of_ne hv, exp_zero]
      exact Polynomial.valuation_le_one_of_valuation_X_le_one AlgebraicNumbers (not_lt.mp hp) p.val
  let j := (i.toLinearMap.comp U.subtype).codRestrict V hmem
  have hj : Function.Injective j := fun a b h => Subtype.ext
    ((IsFractionRing.injective (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)) (congrArg Subtype.val h))
  have hle := LinearMap.finrank_le_finrank_of_injective hj
  have hU : Module.finrank AlgebraicNumbers U = n+1 := by
    simpa using (Polynomial.degreeLTEquiv AlgebraicNumbers (n+1)).finrank_eq
  change Module.finrank AlgebraicNumbers U ≤ Module.finrank AlgebraicNumbers V at hle
  omega

end RationalField

section ArchiveComparison

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel IntermediateField MvPolynomial

variable {K : Type} [Field K] [Algebra AlgebraicNumbers K]
  {G : MvPolynomial (Fin 2) AlgebraicNumbers} {x y : K}

/-- Fixing any presentation of an irreducible equation removes the
existential choice of field on the valuation side. -/
theorem hasLargeHeight_iff_on_field (hG : Irreducible G)
    (hx : Transcendental AlgebraicNumbers x) (hxy : AlgebraicNumbers⟮x,y⟯ = ⊤)
    (he : aeval ![x,y] G = 0) :
    HasLargeHeight G ↔ ∃ g : ℕ, 2 ≤ g ∧ Genus K g := by
  constructor
  · rintro ⟨_, L, _, _, u, v, g, hu, huv, hL, hg, hv⟩
    obtain ⟨e, _, _⟩ := presentation_equiv hG hu huv hL hx hxy he
    exact ⟨g, hg, valuationGenus_map e hv⟩
  · rintro ⟨g, hg, hv⟩
    exact ⟨hG, K, inferInstance, inferInstance, x, y, g, hx, hxy, he, hg, hv⟩

/-- On the model side the same field isomorphism recovers the marked
coordinates required in the archive. -/
theorem hasModel_iff_on_field (hG : Irreducible G)
    (hx : Transcendental AlgebraicNumbers x) (hxy : AlgebraicNumbers⟮x,y⟯ = ⊤)
    (he : aeval ![x,y] G = 0) :
    EffectiveMordell.HasModel G ↔ ∃ C : SmoothCurve AlgebraicNumbers,
      Nonempty (K ≃ₐ[AlgebraicNumbers] C.field) ∧ 2 ≤ C.genus := by
  constructor
  · rintro ⟨_, C, u, v, hu, huv, hC, hg⟩
    obtain ⟨e, _, _⟩ := presentation_equiv hG hx hxy he hu huv hC
    exact ⟨C, ⟨e⟩, hg⟩
  · rintro ⟨C, ⟨e⟩, hg⟩
    obtain ⟨hu, huv, hC⟩ := map_presentation e hx hxy he
    exact ⟨hG, C, e x, e y, hu, huv, hC, hg⟩

/-- The exact residual ranges over function fields finite over one
transcendental element. Neither side refers to a plane equation. -/
theorem planeGenus_iff_function_fields :
    SmoothCurve.PlaneGenus ↔
    ∀ (L : Type) [Field L] [Algebra AlgebraicNumbers L] (t : L),
      Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ L →
      ((∃ g : ℕ, 2 ≤ g ∧ Genus L g) ↔ ∃ C : SmoothCurve AlgebraicNumbers,
        Nonempty (L ≃ₐ[AlgebraicNumbers] C.field) ∧ 2 ≤ C.genus) := by
  constructor
  · intro h L _ _ t ht hfin
    obtain ⟨u, G, hG, htu, he⟩ := exists_plane_presentation ht hfin
    exact (hasLargeHeight_iff_on_field hG ht htu he).symm.trans
      ((h G).trans (hasModel_iff_on_field hG ht htu he))
  · intro h G
    change HasLargeHeight G ↔ EffectiveMordell.HasModel G
    constructor
    · intro hv
      obtain ⟨hG, L, _, _, t, u, g, ht, htu, he, hg, hvg⟩ := hv
      apply (hasModel_iff_on_field hG ht htu he).mpr
      exact (h L t ht (presentation_finite hG.ne_zero ht htu he)).mp ⟨g,hg,hvg⟩
    · intro hc
      obtain ⟨hG, C, t, u, ht, htu, he, hg⟩ := hc
      apply (hasLargeHeight_iff_on_field hG ht htu he).mpr
      exact (h C.field t ht (presentation_finite hG.ne_zero ht htu he)).mpr
        ⟨C, ⟨AlgEquiv.refl⟩, hg⟩

/-- A genuine plane presentation has normalized places, hence at most one
eventual divisor genus. -/
theorem presentation_genus_unique {g h : ℕ} (hG : G ≠ 0)
    (hx : Transcendental AlgebraicNumbers x) (hxy : AlgebraicNumbers⟮x,y⟯ = ⊤)
    (he : aeval ![x,y] G = 0) (hg : Genus K g) (hh : Genus K h) : g = h := by
  obtain ⟨v⟩ := presentation_has_place hG hx hxy he
  obtain ⟨N,hN⟩ := hg
  obtain ⟨M,hM⟩ := hh
  let D := Finsupp.single v (max N M)
  have hD : D.degree = max N M := Finsupp.degree_single _ _
  have eg := hN D (hD ▸ le_max_left N M)
  have eh := hM D (hD ▸ le_max_right N M)
  omega

/-- The horizontal affine line has a genuine irreducible presentation but
fails the archive's large-height premise. -/
theorem horizontal_line_not_large :
    ¬ HasLargeHeight (X (1 : Fin 2) : MvPolynomial (Fin 2) AlgebraicNumbers) := by
  intro h
  let t : RatFunc AlgebraicNumbers := RatFunc.X
  have ht : Transcendental AlgebraicNumbers t := RatFunc.transcendental_X
  have hgen : AlgebraicNumbers⟮t, (0 : RatFunc AlgebraicNumbers)⟯ = ⊤ := by
    rw [← Set.singleton_union, adjoin_union]
    exact top_unique ((RatFunc.adjoin_X (K := AlgebraicNumbers)).ge.trans le_sup_left)
  have he : aeval ![t, (0 : RatFunc AlgebraicNumbers)] (X (1 : Fin 2) :
      MvPolynomial (Fin 2) AlgebraicNumbers) = 0 := by simp
  obtain ⟨g, hg, hv⟩ := (hasLargeHeight_iff_on_field h.1 ht hgen he).mp h
  have := rational_genus_eq_zero hv
  omega

theorem mordellPlaneCurves_iff_plane :
    MordellPlaneCurves.Statement ↔ CurveHeights.Plane := by
  constructor
  · intro h d δ K _ _ i G H hd hδ hG hH P hP j
    subst d
    have hp : ![P 0, P 1] = P := by funext t; fin_cases t <;> rfl
    have hmax := h δ K i G H hδ hG hH (P 0) (P 1) (hp ▸ hP)
    fin_cases j
    · exact (le_max_left _ _).trans hmax
    · exact (le_max_right _ _).trans hmax
  · intro h δ K _ _ i G H hδ hG hH x y he
    have hpt := h (Module.finrank ℚ K) δ K i G H rfl hδ hG hH ![x,y] he
    exact max_le (hpt 0) (hpt 1)

theorem effectiveMordell_iff_height_and_planeGenus :
    EffectiveMordell.Statement ↔ MordellPlaneCurves.Statement ∧ SmoothCurve.PlaneGenus :=
  and_congr mordellPlaneCurves_iff_plane.symm Iff.rfl

/-- Logical equivalence for the literal arrow, retaining its arithmetic
premise on both sides. -/
theorem r8_iff_function_fields :
    (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
    (MordellPlaneCurves.Statement →
      ∀ (L : Type) [Field L] [Algebra AlgebraicNumbers L] (t : L),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ L →
        ((∃ g : ℕ, 2 ≤ g ∧ Genus L g) ↔ ∃ C : SmoothCurve AlgebraicNumbers,
          Nonempty (L ≃ₐ[AlgebraicNumbers] C.field) ∧ 2 ≤ C.genus)) := by
  constructor
  · exact fun arrow hm => planeGenus_iff_function_fields.mp (arrow hm).2
  · exact fun h hm => ⟨mordellPlaneCurves_iff_plane.mp hm, planeGenus_iff_function_fields.mpr (h hm)⟩

end ArchiveComparison

section Obligations

open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel IntermediateField

/-- Separate high-genus model existence from the numerical comparison on
existing models. Together the obligations are necessary and sufficient. -/
theorem planeGenus_iff_realization_and_comparison :
    SmoothCurve.PlaneGenus ↔
      (∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
        ∀ g : ℕ, 2 ≤ g → Genus K g →
        ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)) ∧
      (∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
        Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
        ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)) := by
  constructor
  · intro h
    have fields := planeGenus_iff_function_fields.mp h
    constructor
    · intro K _ _ t ht hf g hg hv
      obtain ⟨C, e, _⟩ := (fields K t ht hf).mp ⟨g, hg, hv⟩
      exact ⟨C, e⟩
    · intro C t ht hf
      constructor
      · intro hv
        obtain ⟨D, ⟨e⟩, hg⟩ := (fields C.field t ht hf).mp hv
        exact smooth_genus_equiv C D e ▸ hg
      · intro hg
        exact (fields C.field t ht hf).mpr ⟨C, ⟨AlgEquiv.refl⟩, hg⟩
  · rintro ⟨realize, compare⟩ G
    constructor
    · rintro ⟨hG, K, _, _, t, u, g, ht, htu, he, hg, hv⟩
      obtain ⟨C, ⟨e⟩⟩ := realize K t ht (presentation_finite hG.ne_zero ht htu he) g hg hv
      obtain ⟨ht', htu', he'⟩ := map_presentation e ht htu he
      have hdim := presentation_finite hG.ne_zero ht' htu' he'
      exact ⟨hG, C, e t, e u, ht', htu', he',
        (compare C (e t) ht' hdim).mp ⟨g, hg, valuationGenus_map e hv⟩⟩
    · rintro ⟨hG, C, t, u, ht, htu, he, hg⟩
      obtain ⟨g, hg', hv⟩ := (compare C t ht (presentation_finite hG.ne_zero ht htu he)).mpr hg
      exact ⟨hG, C.field, inferInstance, inferInstance, t, u, g, ht, htu, he, hg', hv⟩

/-- The literal archive implication is equivalent to deriving these two
geometric obligations under its original arithmetic hypothesis. -/
theorem r8_iff_realization_and_comparison :
    (MordellPlaneCurves.Statement → EffectiveMordell.Statement) ↔
      (MordellPlaneCurves.Statement →
        (∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
          Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
          ∀ g : ℕ, 2 ≤ g → Genus K g →
          ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)) ∧
        (∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
          Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
          ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus))) := by
  constructor
  · exact fun arrow hm => planeGenus_iff_realization_and_comparison.mp (arrow hm).2
  · exact fun h hm => effectiveMordell_iff_height_and_planeGenus.mpr
      ⟨hm, planeGenus_iff_realization_and_comparison.mpr (h hm)⟩

end Obligations

end W11R8
