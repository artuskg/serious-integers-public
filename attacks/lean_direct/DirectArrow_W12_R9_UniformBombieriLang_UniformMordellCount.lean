import Mathlib
import UniformBombieriLang
import UniformMordellCount
import Wave6_R9_AlgebraicCore_And_W5_Hardening

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

/-!
# Uniform Bombieri–Lang counting on quadratic affine covers

The only additional geometric input in the concluding theorem is the existence
of a bounded quadratic open cover of the archived scheme over its own number
field. The specialization, function-field, differential, valuative and counting
arguments below use the archived definitions throughout.
-/

noncomputable section

namespace W12R9

open MvPolynomial IntermediateField UniformBombieriLang.BirationalTypes
open UniformMordellCount.Arithmetic
open Wave6R9.LagrangeUnion

/-- Inflation of the first iterate survives every jump of an inflationary function. -/
theorem base_le_jump_iterate (G : ℕ → ℕ) (hG : ∀ x, x < G x) (n b : ℕ) :
    G b ≤ (VojtaInequality.EffectiveForm.jump^[n] G) b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    let H := VojtaInequality.EffectiveForm.jump^[n] G
    have hH (a) : a < H a := (hG a).trans_le (ih a)
    have hm := Function.monotone_iterate_of_id_le (f := H) (fun a => (hH a).le)
    have h99 : H b ≤ H^[99] b := hm (show 1 ≤ 99 by decide) b
    have hn : 1 ≤ H^[99] b := by have := hH b; omega
    rw [Function.iterate_succ_apply']
    exact (ih b).trans (hm hn b)

theorem ack_budget (b : ℕ) (hb : 2 ≤ b) :
    ack 23 (5 * b + 1) < ack 27 (b + 5) ∧
    ack 27 (b + 5) ≤ CurveBounds.degreeBound b := by
  constructor
  · exact (ack_mono_right 23 (show 5 * b + 1 ≤ (b + 5 + 1)^2 by nlinarith)).trans_lt
      (ack_add_one_sq_lt_ack_add_four 23 (b + 5))
  · exact (ack_mono_left (b + 5) (show 27 ≤ 4*b+21 by omega)).trans
      (base_le_jump_iterate (fun a => ack (4*a+21) (a+5))
        (fun a => (show a < a+5 by omega).trans (lt_ack_right _ _)) 16 b)

theorem ack_lt_degreeBound (b : ℕ) (hb : 2 ≤ b) :
    ack 23 (5 * b + 1) < CurveBounds.degreeBound b :=
  (ack_budget b hb).1.trans_le (ack_budget b hb).2

/-- Riemann–Roch's numerical tricanonical dimension, the quadratic-generation
degree threshold (with equality precisely at genus two), and the three margins
in the common Count budget. -/
theorem tricanonical_budgets (g d : ℕ) (hg : 2 ≤ g) :
    let M := 5 * g - 6
    let q := M + 1
    let D := 6 * g - 6
    let σ := 5 * (g + d)
    q = 5 * g - 5 ∧ D + 1 - g = q ∧ 2 * g + 2 ≤ D ∧
      (D = 2 * g + 2 ↔ g = 2) ∧ 2 ≤ q ∧
      σ = q + (5 * d + 5) ∧ σ = (q + 1) + (5 * d + 4) ∧
      σ = d + (5 * g + 4 * d) := by
  dsimp
  omega

section Scalars

variable (F k : Type) [Field F] [NumberField F] [Field k] [CharZero k] [Algebra F k]

abbrev rationalBase := adjoin ℚ (∅ : Set k)

def coefficientField : IntermediateField (rationalBase k) k :=
  IntermediateField.extendScalars (E := (IsScalarTower.toAlgHom ℚ F k).fieldRange)
    (show rationalBase k ≤ _ by simp [rationalBase])

theorem coefficientField_mem (a : F) : algebraMap F k a ∈ coefficientField F k :=
  ⟨a, rfl⟩

theorem coefficientField_rank :
    Module.rank (rationalBase k) (coefficientField F k) = Module.finrank ℚ F := by
  let E := (IsScalarTower.toAlgHom ℚ F k).fieldRange
  let K := coefficientField F k
  have hQ : Module.rank ℚ K = Module.finrank ℚ F := by
    change Module.rank ℚ E = _
    rw [← (IsScalarTower.toAlgHom ℚ F k).equivFieldRange.toLinearEquiv.rank_eq,
      Module.finrank_eq_rank]
  have hB : Module.rank ℚ (rationalBase k) = 1 := by
    rw [rationalBase, IntermediateField.adjoin_empty, IntermediateField.rank_bot]
  have ht := rank_mul_rank ℚ (rationalBase k) K
  rw [hB, one_mul] at ht
  exact ht.trans hQ

end Scalars

section Transport

variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]

def transportDerivation (e : E ≃ₐ[k] L) (D : Derivation k E E) : Derivation k L L where
  toLinearMap := e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem regular_transport (e : E ≃ₐ[k] L) {n m : ℕ} {D : Fin n → Derivation k E E}
    {g : E} (h : Regular D m g) :
    Regular (fun i => transportDerivation e (D i)) m (e g) := by
  intro O hO hconst
  let R := O.comap e.toRingHom
  let r : R ≃+* O := {
    toFun := fun a => ⟨e a, a.property⟩
    invFun := fun a => ⟨e.symm a, by change e (e.symm _) ∈ O; rw [e.apply_symm_apply]; exact a.property⟩
    left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun a => Subtype.ext (e.apply_symm_apply _)
    map_mul' := fun a b => Subtype.ext (map_mul e _ _)
    map_add' := fun a b => Subtype.ext (map_add e _ _) }
  let _ := hO
  obtain ⟨a, u, hu⟩ := h R (IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing r.symm)
    (fun c => show e (algebraMap k E c) ∈ O by rw [e.commutes]; exact hconst c)
  refine ⟨r a, fun j => r (u j), ?_⟩
  rw [hu, map_mul, map_pow, e.map_det]
  have hm : e.mapMatrix (Matrix.of fun i j => D i (u j : E)) =
      Matrix.of fun i j => transportDerivation e (D i) (r (u j) : L) := by
    ext i j
    change e (D i (u j)) = e (D i (e.symm (e (u j))))
    rw [e.symm_apply_apply]
  rw [hm]
  rfl

theorem generalType_transport (e : E ≃ₐ[k] L) (h : GeneralType k E) : GeneralType k L := by
  obtain ⟨hfg, n, z, D, m, g, hz, hD, hm, hg, hreg, hmul⟩ := h
  let _ := fg_top_iff.mp hfg
  refine ⟨fg_top_iff.mpr (Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective),
    n, e ∘ z, fun i => transportDerivation e (D i), m, e g, e.isTranscendenceBasis hz,
    ?_, hm, (e.map_ne_zero_iff.mpr hg), regular_transport e hreg, ?_⟩
  · have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) E => A.map e) hD
    rw [Matrix.map_one _ (map_zero e) (map_one e)] at h1
    rw [← h1]
    ext i j
    change e (D i (e.symm (e (z j)))) = e (D i (z j))
    rw [e.symm_apply_apply]
  · intro i
    simpa only [map_mul, Function.comp_apply] using regular_transport e (hmul i)

end Transport

section Specialization

open scoped IntermediateField.algebraAdjoinAdjoin
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {M : ℕ}

abbrev ChartRing (T : Set (MvPolynomial (Fin M) k)) :=
  MvPolynomial (Fin M) k ⧸ Ideal.span T

omit [IsAlgClosed k] in
/-- Before the zero/maximal dichotomy, the residue function field is exactly
the intermediate field inside the actual extension containing the tuple. -/
theorem tuple_residue_fractionField {A : Type} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] L) (ξ : Fin M → L) (hr : f.range = Algebra.adjoin k (Set.range ξ)) :
    Nonempty (FractionRing (A ⧸ RingHom.ker f) ≃ₐ[k] adjoin k (Set.range ξ)) := by
  let e := (Ideal.quotientKerEquivRange f).trans (Subalgebra.equivOfEq _ _ hr)
  exact ⟨IsFractionRing.algEquivOfAlgEquiv e⟩

/-- The field generated by an arbitrary tuple is the fraction field of the image of
the coordinate algebra. Both sides carry their original algebra over the constants. -/
theorem tuple_prime_dichotomy {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    (f : A →ₐ[k] L) (ξ : Fin M → L) (hr : f.range = Algebra.adjoin k (Set.range ξ)) :
    (RingHom.ker f = ⊥ ∧ Nonempty (FractionRing A ≃ₐ[k] adjoin k (Set.range ξ))) ∨
    ((RingHom.ker f).IsMaximal ∧ Nonempty (k ≃ₐ[k] adjoin k (Set.range ξ))) := by
  let p := RingHom.ker f
  let S := Algebra.adjoin k (Set.range ξ)
  let K := adjoin k (Set.range ξ)
  let e : (A ⧸ p) ≃ₐ[k] S := (Ideal.quotientKerEquivRange f).trans (Subalgebra.equivOfEq _ _ hr)
  by_cases hp : p = ⊥
  · have hinj := (RingHom.injective_iff_ker_eq_bot f.toRingHom).2 hp
    let e' : A ≃ₐ[k] S := (AlgEquiv.ofInjective f hinj).trans (Subalgebra.equivOfEq _ _ hr)
    exact Or.inl ⟨hp, ⟨IsFractionRing.algEquivOfAlgEquiv e'⟩⟩
  · have hprime : p.IsPrime := RingHom.ker_isPrime _
    let hmax : p.IsMaximal := hprime.isMaximal_of_ne_bot hp
    let _ := Ideal.Quotient.field p
    let _ := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
    let e₀ : k ≃ₐ[k] (A ⧸ p) := AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e' := e₀.trans e
    have hbottom : K = ⊥ := by
      apply bot_unique
      apply adjoin_le_iff.mpr
      rintro x ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := e'.surjective (⟨ξ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S)
      exact ⟨a, (congrArg Subtype.val (e'.commutes a).symm).trans (congrArg Subtype.val ha)⟩
    exact Or.inr ⟨hmax, ⟨(botEquiv k L).symm.trans (equivOfEq hbottom.symm)⟩⟩

theorem chart_specialization (T : Set (MvPolynomial (Fin M) k))
    [IsDomain (ChartRing T)] [Ring.KrullDimLE 1 (ChartRing T)]
    (hgeneric : GeneralType k (FractionRing (ChartRing T)))
    (ξ : Fin M → L) (hξ : ∀ P, (∀ x : Fin M → k, (∀ A ∈ T, eval x A = 0) →
      eval x P = 0) → aeval ξ P = 0) : GeneralType k (adjoin k (Set.range ξ)) := by
  have hI : Ideal.span T ≤ RingHom.ker (aeval ξ : MvPolynomial (Fin M) k →ₐ[k] L) :=
    Ideal.span_le.mpr fun A hA => hξ A (fun _ hx => hx A hA)
  let f := Ideal.Quotient.liftₐ (Ideal.span T) (aeval ξ) (fun _ h => hI h)
  have hr : f.range = Algebra.adjoin k (Set.range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨P, rfl⟩
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk _ P, rfl⟩
  obtain ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ := tuple_prime_dichotomy f ξ hr
  · exact generalType_transport e hgeneric
  · exact generalType_transport e (Wave6R9.generalType_baseField k)

end Specialization

section Centers
open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] (C : SmoothCurve k)

/-- The constants used in the archive factor through every stalk. -/
theorem constant_mem_localRing (x : C.X) (c : k) :
    algebraMap k C.field c ∈ SmoothCurve.localRing x := by
  let s := ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop) c
  refine ⟨C.X.presheaf.germ ⊤ x trivial s, ?_⟩
  change C.X.presheaf.stalkSpecializes _ (C.X.presheaf.germ ⊤ x trivial s) =
    C.X.presheaf.germ ⊤ (genericPoint C.X) trivial s
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (C.X.presheaf.germ_stalkSpecializes (show x ∈ (⊤ : C.X.Opens) from trivial)
      ((genericPoint_spec C.X).specializes (y := x) trivial))) s

private theorem generic_over_constants :
    C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k C.field)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop ≫
    C.X.presheaf.germ ⊤ (genericPoint C.X) trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- In the actual archived function field, properness gives a *local* factorization
of the canonical stalk map through each valuation ring containing the constants. -/
theorem exists_dominating_center (O : ValuationSubring C.field)
    (hc : ∀ c : k, algebraMap k C.field c ∈ O) :
    ∃ (x : C.X) (s : C.X.presheaf.stalk x →+* O), IsLocalHom s ∧
      O.subtype.comp s = algebraMap (C.X.presheaf.stalk x) C.field := by
  let c : k →+* O := (algebraMap k C.field).codRestrict O.toSubring hc
  let sq : ValuativeCommSq C.hom := {
    R := O
    K := C.field
    i₁ := C.X.fromSpecStalk (genericPoint C.X)
    i₂ := Spec.map (CommRingCat.ofHom c)
    commSq := ⟨by rw [generic_over_constants, ← Spec.map_comp]; rfl⟩ }
  have hp : IsProper C.hom := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have lift := (show ValuativeCriterion C.hom from hp.1.1.1).existence sq
  let f := sq.commSq.lift
  let x := f (IsLocalRing.closedPoint O)
  let s := Scheme.stalkClosedPointTo f
  refine ⟨x, s.hom, inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo f).hom), ?_⟩
  let inc := CommRingCat.ofHom (algebraMap O C.field)
  have hsp := (genericPoint_spec C.X).specializes (y := x) trivial
  have heq : s ≫ inc = C.X.presheaf.stalkSpecializes hsp := by
    apply Spec.map_injective
    apply (cancel_mono (C.X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact sq.commSq.fac_left
  exact congrArg CommRingCat.Hom.hom heq

theorem localRing_le_center (O : ValuationSubring C.field)
    (hc : ∀ c : k, algebraMap k C.field c ∈ O) :
    ∃ x : C.X, SmoothCurve.localRing x ≤ O.toSubring := by
  obtain ⟨x, s, _, hs⟩ := exists_dominating_center C O hc
  refine ⟨x, ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [← hs]
  exact (s a).property

end Centers

section Domination
open AlgebraicGeometry

/-- Equality inside the function field for a valuation stalk dominated by a local map. -/
theorem dominated_stalk_eq {X : Scheme.{0}} [IsIntegral X] (x : X)
    [ValuationRing (X.presheaf.stalk x)] (O : ValuationSubring X.functionField)
    (s : X.presheaf.stalk x →+* O) [hs : IsLocalHom s]
    (h : O.subtype.comp s = algebraMap (X.presheaf.stalk x) X.functionField) :
    SmoothCurve.localRing x = O.toSubring := by
  let R := X.presheaf.stalk x
  let S := SmoothCurve.localRing (X := X) x
  have hi : S ≤ O.toSubring := by
    rintro _ ⟨a, rfl⟩
    rw [← h]; exact (s a).property
  let V : ValuationSubring X.functionField := ValuationSubring.ofSubring S
    (fun z => ValuationRing.isInteger_or_isInteger R z)
  let e : R ≃+* S := RingEquiv.ofLeftInverse (f := algebraMap R X.functionField)
    (Classical.choose_spec (IsFractionRing.injective R X.functionField).hasLeftInverse)
  have localIncl : IsLocalHom (Subring.inclusion hi) := by
    constructor
    intro a ha
    obtain ⟨u, rfl⟩ := e.surjective a
    apply (isUnit_map_iff e _).2
    apply hs.map_nonunit
    have he : s u = Subring.inclusion hi (e u) := Subtype.ext (DFunLike.congr_fun h u)
    rwa [he]
  have heq := V.isMax_toLocalSubring.eq_of_le (b := O.toLocalSubring)
    (show V.toLocalSubring ≤ O.toLocalSubring from ⟨hi, localIncl⟩)
  exact congrArg LocalSubring.toSubring heq

/-- A genuine DVR in the function field cannot have generic centre. -/
theorem dvr_center_ne_generic {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) [IsDiscreteValuationRing O] (x : C.X)
    (hx : SmoothCurve.localRing x ≤ O.toSubring) : x ≠ genericPoint C.X := by
  rintro rfl
  have hr (a : C.field) : a ∈ SmoothCurve.localRing (genericPoint C.X) := by
    refine ⟨a, ?_⟩
    change C.X.presheaf.stalkSpecializes _ a = a
    rw [C.X.presheaf.stalkSpecializes_refl]
    rfl
  let e : O ≃+* C.field := RingEquiv.ofBijective O.subtype ⟨Subtype.val_injective,
    fun a => ⟨⟨a, hx (hr a)⟩, rfl⟩⟩
  exact IsDiscreteValuationRing.not_isField O (e.isField (Field.toIsField _))

open CategoryTheory IsLocalRing

private theorem principal_local_etale {R A : Type} [CommRing R] [IsPrincipalIdealRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.Etale R A] [IsNoetherianRing A]
    (q : Ideal A) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  apply (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 5 2 |>.mp
  rw [← h]
  infer_instance

/-- A smooth curve stalk is a valuation ring, by an étale coordinate over the affine line. -/
theorem curve_stalk_valuation {F : Type} [Field F] (C : SmoothCurve F) (x : C.X) :
    ValuationRing (C.X.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) x
  have htop : U = ⊤ := top_unique (fun y _ => by
    obtain rfl : y = C.hom x := Subsingleton.elim _ _
    exact e hx)
  subst U
  let A := Γ(C.X, V)
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  let r := (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appLE ⊤ V e
  let _ : Algebra F A := r.hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 F A :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2
      _ (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv hs).toAlgebra
  obtain ⟨f, hf⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 F A
  let P := MvPolynomial (Fin 1) F
  let _ : Algebra P A := f.toRingHom.toAlgebra
  have : Algebra.Etale P A := hf.toAlgebra
  let ep := MvPolynomial.uniqueAlgEquiv F (Fin 1)
  have : IsPrincipalIdealRing P := IsPrincipalIdealRing.of_surjective ep.symm.toRingHom ep.symm.surjective
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing P A
  let y : V := ⟨x, hx⟩
  let q := (hV.primeIdealOf y).asIdeal
  have : ValuationRing (Localization.AtPrime q) := principal_local_etale (R := P) q
  let _ := TopCat.Presheaf.algebra_section_stalk C.X.presheaf y
  have := hV.isLocalization_stalk y
  let eqv := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (C.X.presheaf.stalk x)
  exact Function.Surjective.valuationRing eqv.toRingHom eqv.surjective

theorem dvr_eq_localRing {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) [IsDiscreteValuationRing O]
    (hc : ∀ c : F, algebraMap F C.field c ∈ O) :
    ∃ x : C.X, x ≠ genericPoint C.X ∧ SmoothCurve.localRing x = O.toSubring := by
  obtain ⟨x, s, hloc, hs⟩ := exists_dominating_center C O hc
  have := curve_stalk_valuation C x
  have he := dominated_stalk_eq x O s hs
  exact ⟨x, dvr_center_ne_generic C O x he.le, he⟩

theorem curve_coheight_le {F : Type} [Field F] (C : SmoothCurve F) (x : C.X) :
    Order.coheight x ≤ 1 := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let A := C.X.presheaf.stalk x
  have : IsPrincipalIdealRing A :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 2 1).mp (curve_stalk_valuation C x)
  have h := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 A)
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

theorem closed_of_ne_generic {F : Type} [Field F] (C : SmoothCurve F) (x : C.X)
    (hx : x ≠ genericPoint C.X) : IsClosed ({x} : Set C.X) := by
  apply isClosed_of_closure_subset
  intro y hy
  have h : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  by_contra hne
  have hyx : y < x := lt_of_le_not_ge h (fun hxy => hne ((Scheme.le_iff_specializes.mp hxy).antisymm (Scheme.le_iff_specializes.mp h)).eq)
  have hx' : Order.coheight x < (1 : ℕ) := Order.coheight_le_coe_iff.mp (curve_coheight_le C y) x hyx
  have : Order.coheight x = 0 := Order.lt_one_iff.mp hx'
  have hrev : (⊤ : C.X) ≤ x := (Order.coheight_eq_zero.mp this) le_top
  exact hx ((Scheme.le_iff_specializes.mp hrev).antisymm (Scheme.le_iff_specializes.mp (le_top : x ≤ ⊤))).eq

theorem affine_chart_dimension {F A : Type} [Field F] [CommRing A] (C : SmoothCurve F)
    (j : Spec (.of A) ⟶ C.X) [IsOpenImmersion j] : Ring.KrullDimLE 1 A := by
  rw [Ring.krullDimLE_iff, ringKrullDim, Order.krullDim_eq_iSup_height]
  apply iSup_le
  intro p
  have h := curve_coheight_le C (j (p : Spec (.of A)))
  rw [coheight_eq_of_isOpenImmersion (x := (p : Spec (.of A))) j] at h
  have he := idealHeight_eq_coheight (.of A) (p : Spec (.of A))
  rw [PrimeSpectrum.height_eq_orderHeight] at he
  exact_mod_cast he.le.trans h

/-- Every tested DVR is literally the subring of functions regular at a closed centre. -/
theorem dvr_eq_closed_localRing {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) [IsDiscreteValuationRing O]
    (hc : ∀ c : F, algebraMap F C.field c ∈ O) :
    ∃ x : C.X, IsClosed ({x} : Set C.X) ∧ SmoothCurve.localRing x = O.toSubring := by
  obtain ⟨x, hx, he⟩ := dvr_eq_localRing C O hc
  exact ⟨x, closed_of_ne_generic C x hx, he⟩

end Domination

section ValuativeForms
open KaehlerDifferential

variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- In a valuation ring two principal fractional submodules are comparable. -/
private theorem comparable_factors (O : ValuationSubring E) (x y : E) :
    (∃ c : O, x = c * y) ∨ ∃ c : O, y = c * x := by
  by_cases hx : x = 0
  · exact Or.inl ⟨0, by simp [hx]⟩
  by_cases hy : y = 0
  · exact Or.inr ⟨0, by simp [hy]⟩
  rcases O.mem_or_inv_mem (x / y) with h | h
  · exact Or.inl ⟨⟨x / y, h⟩, (div_mul_cancel₀ x hy).symm⟩
  · exact Or.inr ⟨⟨y / x, by simpa only [inv_div] using h⟩, (div_mul_cancel₀ y hx).symm⟩

/-- A finite sum of local multiples of differentials has one local derivative as
a factor after applying any derivation. No chosen uniformizer is needed. -/
theorem factor_formsOn (O : ValuationSubring E) (hc : ∀ c : k, algebraMap k E c ∈ O)
    (d : Derivation k E E) {s : Ω[E⁄k]} (hs : s ∈ SmoothCurve.formsOn k (O : Set E)) :
    ∃ (a u : O), d.liftKaehlerDifferential s = (a : E) * d u := by
  induction hs using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    exact ⟨⟨c, hc⟩, ⟨u, hu⟩, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, u, ha⟩ := hx
    obtain ⟨b, v, hb⟩ := hy
    rw [map_add, ha, hb]
    rcases comparable_factors O (d u) (d v) with ⟨c, h⟩ | ⟨c, h⟩
    · exact ⟨a*c+b, v, by push_cast; rw [h]; ring⟩
    · exact ⟨a+b*c, u, by push_cast; rw [h]; ring⟩
  | smul c x _ hx =>
    obtain ⟨a, u, ha⟩ := hx
    refine ⟨⟨algebraMap k E c, hc c⟩ * a, u, ?_⟩
    rw [← IsScalarTower.algebraMap_smul E c x, map_smul, ha, smul_eq_mul]
    exact (mul_assoc _ _ _).symm

theorem regular_of_valuative_form (d : Derivation k E E) (s : Ω[E⁄k])
    (h : ∀ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) →
      s ∈ SmoothCurve.formsOn k (O : Set E)) :
    Regular ![d] 1 (d.liftKaehlerDifferential s) := by
  intro O _ hc
  obtain ⟨a, u, hu⟩ := factor_formsOn O hc d (h O hc)
  refine ⟨a, fun _ => u, ?_⟩
  rw [Matrix.det_fin_one, pow_one]
  exact hu

end ValuativeForms

section ScalarExtension
open KaehlerDifferential

variable {F k : Type} [Field F] [Field k] [Algebra F k] (C : SmoothCurve F)
variable (E : Type) [Field E] [Algebra k E] [Algebra F E] [Algebra C.field E]
  [IsScalarTower F C.field E] [IsScalarTower F k E]

private theorem form_mem_at (s : C.forms) (x : C.X) :
    s.val ∈ SmoothCurve.formsOn F (K := C.field) (SmoothCurve.localRing (X := C.X) x) := by
  have h := s.property
  unfold SmoothCurve.forms at h
  rw [Submodule.mem_iInf] at h
  exact h x

/-- Pull a tested valuation back to the original proper curve. Local representatives
of an archived form map into the new valuation ring, even for algebraic extensions
where the pullback valuation is trivial. -/
theorem map_form_valuative (s : C.forms) (O : ValuationSubring E)
    (hc : ∀ c : k, algebraMap k E c ∈ O) :
    KaehlerDifferential.map F k C.field E s.val ∈ SmoothCurve.formsOn k (O : Set E) := by
  let R := O.comap (algebraMap C.field E)
  have hF (c : F) : algebraMap F C.field c ∈ R := by
    change algebraMap C.field E (algebraMap F C.field c) ∈ O
    rw [← IsScalarTower.algebraMap_apply F C.field E, IsScalarTower.algebraMap_apply F k E]
    exact hc _
  obtain ⟨x, hx⟩ := localRing_le_center C R hF
  let S := SmoothCurve.localRing (X := C.X) x
  have hs : s.val ∈ SmoothCurve.formsOn F (S : Set C.field) :=
    form_mem_at C s x
  let l := (KaehlerDifferential.map F k C.field E).restrictScalars F
  let W := (SmoothCurve.formsOn k (O : Set E)).restrictScalars F
  have incl : SmoothCurve.formsOn F (S : Set C.field) ≤ W.comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, u, hu, rfl⟩
    change KaehlerDifferential.map F k C.field E (a • D F C.field u) ∈ SmoothCurve.formsOn _ _
    rw [map_smul, map_D, ← IsScalarTower.algebraMap_smul E a]
    exact Submodule.subset_span ⟨_, hx ha, _, hx hu, rfl⟩
  exact incl hs

end ScalarExtension

section Differentials
open KaehlerDifferential

/-- Over a characteristic-zero field the differentials of a transcendence basis
form a basis of the absolute module of relative differentials. -/
theorem differential_basis {k E ι : Type} [Field k] [Field E] [CharZero k] [Algebra k E]
    (z : ι → E) (hz : IsTranscendenceBasis k z) :
    ∃ B : Module.Basis ι E Ω[E⁄k], ∀ i, B i = D k E (z i) := by
  let P := MvPolynomial ι k
  let K := adjoin k (Set.range z)
  let f : P →ₐ[k] K := aeval (fun i => (⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩ : K))
  have he (p : P) : (f p : E) = aeval z p := by
    have h : K.val.comp f = aeval z := by ext; simp [f]
    exact DFunLike.congr_fun h p
  let _ : Algebra P K := f.toRingHom.toAlgebra
  let _ : Algebra P E := (aeval z : P →ₐ[k] E).toRingHom.toAlgebra
  have : IsScalarTower k P E := IsScalarTower.of_algebraMap_eq' (aeval z).comp_algebraMap.symm
  have : IsScalarTower P K E := IsScalarTower.of_algebraMap_eq (fun p => (he p).symm)
  have : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).2 (by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hz.1
    rw [← he, ← he]; exact congrArg Subtype.val (show f a = f b from hab))
  have : IsFractionRing P K := IsFractionRing.of_field P K (fun x => by
    obtain ⟨a,b,hab⟩ := (mem_adjoin_range_iff k z (x : E)).1 x.property
    exact ⟨a, b, Subtype.ext (show (x : E) = (f a : E) / (f b : E) by rwa [he, he])⟩)
  have : Algebra.IsAlgebraic K E := hz.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FormallyEtale P K := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P E := .comp P K E
  let base := isBaseChange_of_formallyEtale k P E
  exact ⟨base.basis (mvPolynomialBasis k ι), fun i => by
    rw [base.basis_apply, mvPolynomialBasis_apply, map_D]
    change D k E (aeval z (X i)) = _
    rw [aeval_X]⟩

end Differentials

section Generic
open KaehlerDifferential Module

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

/-- Two independent valuation-regular differentials on a one-variable function field
produce all the witnesses in the archive's birational predicate. -/
theorem generalType_of_two_forms {E : Type} [Field E] [Algebra k E]
    (w : Fin 2 → Ω[E⁄k]) (hw : LinearIndependent k w)
    (hregular : ∀ i (O : ValuationSubring E), (∀ c : k, algebraMap k E c ∈ O) →
      w i ∈ SmoothCurve.formsOn k (O : Set E))
    (htr : Algebra.trdeg k E ≤ 1) (hfg : (⊤ : IntermediateField k E).FG) :
    GeneralType k E := by
  classical
  have hw0 := hw.ne_zero (0 : Fin 2)
  have hn : Nontrivial Ω[E⁄k] := ⟨⟨_, _, hw0⟩⟩
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis k E
  obtain ⟨B, _⟩ := differential_basis _ hS
  have hdim : Module.rank E Ω[E⁄k] = 1 := by
    apply le_antisymm _ (Cardinal.one_le_iff_pos.mpr rank_pos)
    exact B.mk_eq_rank''.symm.le.trans (hS.cardinalMk_eq_trdeg.le.trans htr)
  have hfin : finrank E Ω[E⁄k] = 1 := by
    simp [finrank, hdim]
  obtain ⟨z, hzw⟩ := exists_smul_eq_of_finrank_eq_one hfin hw0 (w 1 : Ω[E⁄k])
  have ht : Transcendental k z := by
    intro ha
    have hbot : k⟮z⟯ = ⊥ := by
      have := IntermediateField.adjoin.finiteDimensional ha.isIntegral
      exact eq_bot_of_isAlgClosed_of_isAlgebraic _
    obtain ⟨c, hc⟩ : z ∈ (⊥ : IntermediateField k E) :=
      hbot ▸ mem_adjoin_simple_self k z
    change algebraMap k E c = z at hc
    have hwc : w 1 = c • w 0 := by
      rw [← IsScalarTower.algebraMap_smul E, hc, hzw]
    exact hw.notMem_span 1 (hwc ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩))
  have hz : IsTranscendenceBasis k ![z] :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff_transcendental.mpr ht)
      (by simpa using htr)
  obtain ⟨Bz, hBz⟩ := differential_basis _ hz
  let l := Bz.coord (0 : Fin 1)
  let d := l.compDer (D k E)
  have hd : d z = 1 := by
    change l (D k E z) = 1
    rw [show D k E z = Bz 0 from (hBz 0).symm]
    simp [l]
  have hl : d.liftKaehlerDifferential = l := by
    apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.liftKaehlerDifferential_comp _
  have h₀ : l (w 0) ≠ 0 := by
    intro h
    apply hw0
    apply Bz.repr.injective
    apply Finsupp.ext
    intro i
    fin_cases i
    exact h.trans (by simp)
  apply Wave6R9.generalType_of_transcendental_regular_pair k E hfg z hz d hd (l (w 0)) h₀
  · simpa only [hl] using regular_of_valuative_form d (w 0) (hregular 0)
  · have hcoeff := congrArg l hzw
    rw [map_smul, smul_eq_mul, mul_comm] at hcoeff
    rw [hcoeff]
    simpa only [hl] using regular_of_valuative_form d (w 1) (hregular 1)

end Generic

section Dimension
open CategoryTheory AlgebraicGeometry KaehlerDifferential

/-- Compute the generic differential rank using a standard smooth neighborhood
from the archive's relative-dimension-one hypothesis and its actual constants. -/
theorem curve_differential_rank {F : Type} [Field F] (C : SmoothCurve F) :
    Module.rank C.field Ω[C.field⁄F] = 1 := by
  let η := genericPoint C.X
  obtain ⟨U, _, V, hV, hη, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) η
  have htop : U = ⊤ := top_unique (fun y _ => by
    obtain rfl : y = C.hom η := Subsingleton.elim _ _
    exact e hη)
  subst U
  have : Nonempty V := ⟨⟨η, hη⟩⟩
  let A := Γ(C.X, V)
  let r := (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appLE ⊤ V e
  let _ : Algebra F A := r.hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 F A :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2
      _ (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv hs).toAlgebra
  have : IsFractionRing A C.field := functionField_isFractionRing_of_isAffineOpen C.X V hV
  have : IsScalarTower F A C.field := IsScalarTower.of_algebraMap_eq (fun c => by
    let t := C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c)
    exact (C.X.presheaf.germ_res_apply (homOfLE e) η hη t).symm)
  have : Algebra.FormallyEtale A C.field := .of_isLocalization (nonZeroDivisors A)
  rw [(isBaseChange_of_formallyEtale F A C.field).rank_eq,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1]
  rfl

end Dimension

section GeometricGeneric
open KaehlerDifferential Module
open scoped TensorProduct

/-- The original stalk intersection survives scalar extension in the direction
needed for counting. This uses flatness on the ambient differential module. -/
theorem geometric_generic_generalType {F k : Type} [Field F] [Field k] [CharZero k]
    [IsAlgClosed k] [Algebra F k] (C : SmoothCurve F) (hg : 2 ≤ C.genus)
    (E : Type) [Field E] [Algebra k E] [Algebra F E] [Algebra C.field E]
    [IsScalarTower F k E] [IsScalarTower F C.field E] [Algebra.IsPushout F k C.field E]
    (hfg : (⊤ : IntermediateField k E).FG) : GeneralType k E := by
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := C.forms) hg
  let w (i : Fin 2) := KaehlerDifferential.map F k C.field E (s i).val
  have h₁ : LinearIndependent F (fun i => (s i).val) :=
    hs.map' C.forms.subtype (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  have h₂ := Module.Flat.linearIndependent_one_tmul (S := k) h₁
  have h₃ := h₂.map' (tensorKaehlerEquivBase F k C.field E).toLinearMap
    (LinearMap.ker_eq_bot_of_injective (tensorKaehlerEquivBase F k C.field E).injective)
  have hw : LinearIndependent k w := by
    change LinearIndependent k (fun i =>
      tensorKaehlerEquivBase F k C.field E (1 ⊗ₜ[F] (s i).val)) at h₃
    simpa only [tensorKaehlerEquivBase_tmul, one_smul, w] using h₃
  apply generalType_of_two_forms w hw (fun i => map_form_valuative C E (s i)) _ hfg
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis k E
  obtain ⟨B, _⟩ := differential_basis _ hT
  rw [← hT.cardinalMk_eq_trdeg, B.mk_eq_rank'', ← (tensorKaehlerEquiv F k C.field E).rank_eq,
    Module.rank_baseChange, curve_differential_rank C]
  simp

end GeometricGeneric

section Charts
open AlgebraicGeometry CategoryTheory

variable {F : Type} [Field F] {M q : ℕ}

abbrev geometricEquations {k : Type} [Field k] [Algebra F k]
    (T : Set (MvPolynomial (Fin M) F)) : Set (MvPolynomial (Fin M) k) :=
  MvPolynomial.map (algebraMap F k) '' T

/-- Every section comes from a scalar-preserving coordinate evaluation on one
member of an affine open cover defined over its own ground field. -/
theorem section_chart_lift (C : SmoothCurve F) (T : Fin q → Set (MvPolynomial (Fin M) F))
    (j : ∀ i, Spec (.of (ChartRing (T i))) ⟶ C.X)
    [∀ i, IsOpenImmersion (j i)]
    (overF : ∀ i, j i ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F (ChartRing (T i)))))
    (covers : ∀ x : C.X, ∃ i, x ∈ Set.range (j i)) (p : C.Point) :
    ∃ (i : Fin q) (a : ChartRing (T i) →ₐ[F] F),
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j i = p.val := by
  obtain ⟨i, hi⟩ := covers (p.val (IsLocalRing.closedPoint F))
  have hr : Set.range p.val ⊆ Set.range (j i) := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint F)]
  let u := IsOpenImmersion.lift (j i) p.val hr
  let a := Spec.preimage u
  have hu : Spec.map a ≫ j i = p.val := by
    rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _
  have ha : (CommRingCat.ofHom (algebraMap F (ChartRing (T i)))) ≫ a = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← overF i, ← Category.assoc, hu, p.property, Spec.map_id]
  refine ⟨i, { a.hom with commutes' := fun r => ?_ }, hu⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) r

/-- Polynomial coordinates over the section's ground field determine its chart map. -/
private theorem coordinates_injective (T : Set (MvPolynomial (Fin M) F)) :
    Function.Injective (fun a : ChartRing T →ₐ[F] F =>
      fun v => a (Ideal.Quotient.mk (Ideal.span T) (X v))) := by
  intro a b hab
  apply Ideal.Quotient.algHom_ext F
  exact MvPolynomial.algHom_ext (fun i => congrFun hab i)

/-- A section-to-tag injection, including the scalar and chart equations.
The section may lie in several charts. -/
theorem section_embedding {k : Type} [Field k] [CharZero k] [NumberField F] [Algebra F k]
    (C : SmoothCurve F) (T : Fin q → Set (MvPolynomial (Fin M) F))
    (j : ∀ i, Spec (.of (ChartRing (T i))) ⟶ C.X) [∀ i, IsOpenImmersion (j i)]
    (overF : ∀ i, j i ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F (ChartRing (T i)))))
    (covers : ∀ x : C.X, ∃ i, x ∈ Set.range (j i)) :
    Nonempty (C.Point ↪ UniformBombieriLang.UniformBounds.GeneralPosition.points
      (coefficientField F k : Set k) (union (fun i => geometricEquations (T i)))) := by
  classical
  choose index a lift_eq using section_chart_lift C T j overF covers
  let v (p : C.Point) (i : Fin M) := a p (Ideal.Quotient.mk _ (X i))
  let y (p : C.Point) : Fin (M+1) → k :=
    Fin.cons ((index p).val : k) (fun i => algebraMap F k (v p i))
  have hy (p) : y p ∈ UniformBombieriLang.UniformBounds.GeneralPosition.points
      (coefficientField F k : Set k) (union (fun i => geometricEquations (T i))) := by
    constructor
    · refine ⟨index p, rfl, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      have hAE : aeval (v p) = (a p).comp (Ideal.Quotient.mkₐ F _) :=
        MvPolynomial.algHom_ext (by intro i; simp [v])
      have hz : aeval (v p) P = 0 := by
        rw [hAE, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hP), map_zero]
      change eval ((algebraMap F k) ∘ v p) (map (algebraMap F k) P) = 0
      rw [← MvPolynomial.map_eval (algebraMap F k) (v p) P]
      exact (map_eq_zero _).mpr hz
    · intro i
      refine Fin.cases ?_ (fun t => coefficientField_mem F k (v p t)) i
      exact (coefficientField F k).natCast_mem _
  refine ⟨⟨fun p => ⟨y p, hy p⟩, ?_⟩⟩
  intro p p' he
  have h := congrArg Subtype.val he
  have hidx : index p = index p' := by
    apply Fin.ext
    exact Nat.cast_injective (R := k) (congrFun h 0)
  have hv : v p = v p' := funext fun i => (algebraMap F k).injective (congrFun h i.succ)
  let A := Σ i, ChartRing (T i) →ₐ[F] F
  let coords (a : A) := (a.1, fun i => a.2 (Ideal.Quotient.mk _ (X i)))
  have inj : Function.Injective coords := by
    rintro ⟨i, a₁⟩ ⟨j, a₂⟩ hij
    obtain rfl : i = j := congrArg Prod.fst hij
    have ha := coordinates_injective (T i) (a₁ := a₁) (a₂ := a₂) (congrArg Prod.snd hij)
    cases ha
    rfl
  have hdata : (⟨index p, a p⟩ : A) = ⟨index p', a p'⟩ := inj (Prod.ext hidx hv)
  apply Subtype.ext
  exact (lift_eq p).symm.trans ((congrArg
    (fun u : A => Spec.map (CommRingCat.ofHom u.2.toRingHom) ≫ j u.1) hdata).trans (lift_eq p'))

end Charts

section ChartGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

/-- Extending the chart equations extends its coordinate ring by the same scalars. -/
theorem chart_tensor_equiv {F k : Type} [Field F] [Field k] [Algebra F k] {M : ℕ}
    (T : Set (MvPolynomial (Fin M) F)) :
    Nonempty ((k ⊗[F] ChartRing T) ≃ₐ[k] ChartRing (geometricEquations (k := k) T)) := by
  let I := Ideal.span T
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin M) F k
  refine ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := F) k _ k I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)⟩
  dsimp only [I]
  rw [Ideal.map_span, Ideal.map_span, Set.image_image]
  congr 1
  apply Set.image_congr
  intro x _
  exact (MvPolynomial.algebraTensorAlgEquiv_tmul (σ := Fin M) F k 1 x).trans (one_smul _ _) |>.symm

private theorem scalar_chart_open {F k A : Type} [Field F] [Field k] [Algebra F k]
    [CommRing A] [Algebra F A] (C : SmoothCurve F)
    (j : Spec (.of A) ⟶ C.X) [IsOpenImmersion j]
    (hj : j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    ∃ j' : Spec (.of (k ⊗[F] A)) ⟶ pullback C.hom (Spec.map (CommRingCat.ofHom (algebraMap F k))),
      IsOpenImmersion j' := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap F k))
  let s := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct F k A)
  let u := Spec.map (CommRingCat.ofHom (S := k ⊗[F] A) Algebra.TensorProduct.includeRight.toRingHom)
  let v := Spec.map (CommRingCat.ofHom (S := k ⊗[F] A) Algebra.TensorProduct.includeLeftRingHom)
  have h : (u ≫ j) ≫ C.hom = v ≫ f := by rw [Category.assoc, hj]; exact s.w.symm
  let j' := pullback.lift (u ≫ j) v h
  apply Exists.intro j'
  have sq : IsPullback j' u (pullback.fst C.hom f) j := by
    apply IsPullback.of_right (h₁₂ := pullback.snd C.hom f) (v₁₂ := pullback.fst C.hom f)
      (h₂₂ := C.hom) _ (pullback.lift_fst ..) (IsPullback.of_hasPullback C.hom f).flip
    rw [hj, pullback.lift_snd]
    exact s
  exact MorphismProperty.of_isPullback sq.flip (inferInstance : IsOpenImmersion j)

/-- Any nonempty affine open chart has the original function field over the original scalars. -/
theorem open_functionField {F A : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
    (C : SmoothCurve F) (j : Spec (.of A) ⟶ C.X) [IsOpenImmersion j]
    (hj : j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    Nonempty (C.field ≃ₐ[F] FractionRing A) := by
  let V := j ''ᵁ ⊤
  have hV : IsAffineOpen V := by
    rw [show V = j.opensRange from j.image_top_eq_opensRange]
    exact isAffineOpen_opensRange j
  have : Nonempty V := ⟨⟨j (genericPoint (Spec (.of A))), ⟨_, trivial, rfl⟩⟩⟩
  let B := Γ(C.X, V)
  let e := (j.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of A)
  have hVtop : V ≤ C.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let r := (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appLE ⊤ V hVtop
  let _ : Algebra F B := r.hom.toAlgebra
  have hr : r ≫ e.hom = CommRingCat.ofHom (algebraMap F A) := by
    dsimp only [r, e, Iso.trans_hom]
    rw [Category.assoc, j.appIso_hom', Scheme.Hom.appLE_comp_appLE_assoc, hj]
    change (Scheme.ΓSpecIso (.of F)).inv ≫ (Spec.map _).appTop ≫ _ = _
    simp
  let eqv : B ≃ₐ[F] A := { e.commRingCatIsoToRingEquiv with
    commutes' := fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) c }
  have : IsFractionRing B C.field := functionField_isFractionRing_of_isAffineOpen C.X V hV
  have hη := ((genericPoint_spec C.X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have : IsScalarTower F B C.field := IsScalarTower.of_algebraMap_eq (fun c => by
    let t := C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c)
    exact (C.X.presheaf.germ_res_apply (homOfLE hVtop) (genericPoint C.X) hη t).symm)
  exact ⟨IsFractionRing.algEquivOfAlgEquiv eqv⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- After an integral extension of constants, every nonzero denominator divides one
from the old domain. Hence tensoring commutes with passage to the fraction field. -/
theorem tensor_fraction {F k A : Type} [Field F] [Field k] [Algebra F k] [Algebra.IsIntegral F k]
    [CommRing A] [IsDomain A] [Algebra F A] [IsDomain (k ⊗[F] A)] :
    Nonempty ((k ⊗[F] FractionRing A) ≃ₐ[k] FractionRing (k ⊗[F] A)) := by
  let B := k ⊗[F] A
  let i : A →ₐ[F] B := Algebra.TensorProduct.includeRight
  have inj : Function.Injective i := Algebra.TensorProduct.includeRight_injective (algebraMap F k).injective
  have : Algebra.IsIntegral A B := Algebra.IsPushout.isIntegral F A k B
  let M := (nonZeroDivisors A).map i
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact map_mem_nonZeroDivisors i inj ha
  have hs : ∀ n ∈ nonZeroDivisors B, ∃ m ∈ M, n ∣ m := by
    intro n hn
    obtain ⟨a, ha, hd⟩ := (Algebra.IsIntegral.isIntegral (R := A) n).isAlgebraic.exists_nonzero_dvd hn
    exact ⟨i a, ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩, hd⟩
  have : IsLocalization M (FractionRing B) :=
    (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors B) hM hs).mpr inferInstance
  exact ⟨IsLocalization.tensorProductEquivOfMapIncludeRight F k (nonZeroDivisors A)
    (FractionRing A) (FractionRing B)⟩

/-- On each chart reached by a field-valued point, base change supplies all three
generic-fibre properties directly from the open immersion into the archived curve. -/
theorem geometric_chart_properties {F k : Type} [Field F] [Field k] [Algebra F k]
    [Algebra.IsIntegral F k] {M : ℕ} (C : SmoothCurve F) (T : Set (MvPolynomial (Fin M) F))
    (j : Spec (.of (ChartRing T)) ⟶ C.X) [IsOpenImmersion j]
    (hj : j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap F (ChartRing T))))
    [Nontrivial (ChartRing (geometricEquations (k := k) T))] :
    let A := ChartRing (geometricEquations (k := k) T)
    ∃ _ : IsDomain A, Ring.KrullDimLE 1 A ∧ Nonempty ((k ⊗[F] C.field) ≃ₐ[k] FractionRing A) := by
  let A := ChartRing T
  let B := k ⊗[F] A
  let R := ChartRing (geometricEquations (k := k) T)
  obtain ⟨e⟩ := chart_tensor_equiv (k := k) T
  have : Nontrivial B := e.toRingHom.domain_nontrivial
  have : Nontrivial A := (Algebra.TensorProduct.includeRight (R := F) (A := k) (B := A)).toRingHom.domain_nontrivial
  have : Nonempty (Spec (.of A)) := inferInstanceAs (Nonempty (PrimeSpectrum A))
  have : Nonempty (Spec (.of B)) := inferInstanceAs (Nonempty (PrimeSpectrum B))
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp (isIntegral_of_isOpenImmersion j)
  let f := Spec.map (CommRingCat.ofHom (algebraMap F k))
  have : MorphismProperty.IsStableUnderBaseChange (C := Scheme.{0}) (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  let Xk : SmoothCurve k := {
    X := pullback C.hom f
    hom := pullback.snd C.hom f
    smooth := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback C.hom f) C.smooth
    proper := inferInstance
    integral := inferInstance }
  obtain ⟨j', h'⟩ := scalar_chart_open (k := k) C j hj
  have : IsIntegral (Spec (.of B)) := @isIntegral_of_isOpenImmersion _ Xk.X j' h' (inferInstanceAs (IsIntegral Xk.X)) _
  have : IsDomain B := (affine_isIntegral_iff (.of B)).mp this
  have hdom : IsDomain R := e.symm.toMulEquiv.isDomain B
  have hdim := Ring.krullDimLE_iff.mp (affine_chart_dimension Xk j')
  obtain ⟨u⟩ := open_functionField C j hj
  obtain ⟨v⟩ := tensor_fraction (F := F) (k := k) (A := A)
  refine ⟨hdom, Ring.krullDimLE_iff.mpr ?_, ?_⟩
  · rwa [← ringKrullDim_eq_of_ringEquiv (R := B) (S := R) e.toRingEquiv]
  · exact ⟨(Algebra.TensorProduct.congr (.refl : k ≃ₐ[k] k) u).trans
      (v.trans (IsFractionRing.algEquivOfAlgEquiv (A := B) (B := R) e))⟩

end ChartGeometry

section Reduction

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

/-- The affine output needed from a tricanonical model, expressed entirely over
the field of definition of the sections. Empty or overlapping charts are allowed. -/
def HasQuadraticOpenCover (F : Type) [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (M : ℕ) : Prop :=
  ∃ (T : Fin (M + 1) → Set (MvPolynomial (Fin M) F))
    (j : ∀ i, Spec (.of (ChartRing (T i))) ⟶ X),
    (∀ i P, P ∈ T i → P.totalDegree ≤ 2) ∧ (∀ i, IsOpenImmersion (j i)) ∧
    (∀ i, j i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F (ChartRing (T i))))) ∧
    (∀ x : X, ∃ i, x ∈ Set.range (j i))

/-- The single remaining scheme theorem. A tricanonical quadratic embedding gives
this cover by dehomogenizing in its standard affine charts. -/
abbrev TricanonicalQuadraticEmbeddingHypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    HasQuadraticOpenCover F C.hom (5 * C.genus - 6)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem generic_of_tensor_equiv {F k A : Type} [Field F] [Field k] [CharZero k]
    [IsAlgClosed k] [Algebra F k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (C : SmoothCurve F) (hg : 2 ≤ C.genus)
    (e : (k ⊗[F] C.field) ≃ₐ[k] FractionRing A) : GeneralType k (FractionRing A) := by
  let E := FractionRing A
  let _ : Algebra F E := ((algebraMap k E).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k E := .of_algebraMap_eq (fun _ => rfl)
  let i := (e.restrictScalars F).toAlgHom.comp Algebra.TensorProduct.includeRight
  let _ : Algebra C.field E := i.toRingHom.toAlgebra
  have : IsScalarTower F C.field E := .of_algebraMap_eq' i.comp_algebraMap.symm
  have : Algebra.IsPushout F k C.field E := Algebra.IsPushout.of_equiv e rfl
  have : Algebra.EssFiniteType A E := Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors A)
  exact geometric_generic_generalType C hg E (fg_top_iff.mpr (Algebra.EssFiniteType.comp k A E))

/-- A quadratic cover of this one curve is enough for the sharper single-budget count. -/
theorem count_of_quadratic_cover (h : UniformBombieriLang.Statement)
    (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (hg : 2 ≤ C.genus)
    (cover : HasQuadraticOpenCover F C.hom (5 * C.genus - 6)) :
    ENat.card C.Point ≤ ack 23 (5 * (C.genus + Module.finrank ℚ F) + 1) := by
  let k := AlgebraicClosure F
  let M := 5 * C.genus - 6
  let b := C.genus + Module.finrank ℚ F
  obtain ⟨T, j, hdeg, hopen, hover, hcover⟩ := cover
  let _ := hopen
  let S := fun i => geometricEquations (k := k) (T i)
  obtain ⟨f⟩ := section_embedding (k := k) C T j hover hcover
  obtain ⟨_, _, _, _, _, hN, hweight, hrank⟩ := tricanonical_budgets C.genus (Module.finrank ℚ F) hg
  have hd : M + 1 ≤ 5*b := (Nat.le_add_right (M+1) _).trans hN.ge
  have hw : max (M+1) ((M+1)-1+2) ≤ 5*b := max_le hd (by
    rw [show (M+1)-1+2 = (M+1)+1 by omega]
    exact (Nat.le_add_right ((M+1)+1) _).trans hweight.ge)
  have hr : Module.rank (rationalBase k) (coefficientField F k) ≤ (5*b : ℕ) := by
    rw [coefficientField_rank]
    exact_mod_cast (Nat.le_add_right (Module.finrank ℚ F) _).trans hrank.ge
  have hs (i) (P) (hP : P ∈ S i) : P.totalDegree ≤ 2 := by
    obtain ⟨Q, hQ, rfl⟩ := hP
    simpa only [totalDegree, support_map_of_injective Q (algebraMap F k).injective] using hdeg i Q hQ
  have hcount := Wave6R9.LagrangeUnion.lagrangeUnion_points_encard_le h S 2 (5*b) hs hd hw
    ∅ (by simpa using (algebraMap ℚ k).injective) (coefficientField F k) hr (by
      intro i L _ _ ξ hξ
      have hI : Ideal.span (S i) ≤ RingHom.ker (aeval ξ : MvPolynomial (Fin M) k →ₐ[k] L) :=
        Ideal.span_le.mpr (fun P hP => hξ P (fun _ hx => hx P hP))
      have : Nontrivial (ChartRing (S i)) :=
        (Ideal.Quotient.liftₐ (Ideal.span (S i)) (aeval ξ : MvPolynomial (Fin M) k →ₐ[k] L)
          (fun _ ha => hI ha)).toRingHom.domain_nontrivial
      obtain ⟨hdom, hdim, ⟨e⟩⟩ := geometric_chart_properties (k := k) C (T i) (j i) (hover i)
      exact chart_specialization (S i) (generic_of_tensor_equiv C hg e) ξ hξ)
  exact (ENat.card_le_card_of_injective f.injective).trans ((ENat.card_coe_set_eq _).le.trans hcount)

/-- The geometric existence lemma is the sole additional premise. -/
theorem uniformBombieriLang_implies_uniformMordellCount_of_tricanonical :
    UniformBombieriLang.Statement → TricanonicalQuadraticEmbeddingHypothesis →
      UniformMordellCount.Statement := by
  intro h H F _ _ C hg
  exact (count_of_quadratic_cover h F C hg (H F C hg)).trans
    (Nat.cast_le.mpr (ack_lt_degreeBound _ (by omega)).le)

end Reduction

section Controls
open CategoryTheory AlgebraicGeometry

private abbrev parabola : Set (MvPolynomial (Fin 2) ℚ) := {X 1 - X 0 ^ 2}
private abbrev parabolaHom := Spec.map (CommRingCat.ofHom (algebraMap ℚ (ChartRing parabola)))

/-- A nonconstant quadratic, with the actual open charts and the structural map. -/
theorem exists_nontrivial_satisfier : HasQuadraticOpenCover ℚ parabolaHom 2 := by
  refine ⟨fun _ => parabola, fun _ => 𝟙 _, ?_, fun _ => inferInstance,
    fun _ => Category.id_comp _, fun x => ⟨0, x, rfl⟩⟩
  rintro i _ rfl
  exact (totalDegree_sub _ _).trans (by simp)

private def parabolaEval (t : ℚ) : ChartRing parabola →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ (Ideal.span parabola) (aeval ![t, t^2])
    (fun _ h => (show Ideal.span parabola ≤ RingHom.ker (aeval ![t,t^2] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) from Ideal.span_le.mpr (by
        rintro _ rfl; simp [RingHom.mem_ker])) h)

private theorem cover_zero_subsingleton {F : Type} [Field F] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of F)} (h : HasQuadraticOpenCover F f 0) : Subsingleton X := by
  obtain ⟨T,j,_,_,_,covers⟩ := h
  have hunique (i : Fin (0+1)) : Subsingleton (PrimeSpectrum (ChartRing (T i))) := by
    let g := (Ideal.Quotient.mk (Ideal.span (T i))).comp
      (MvPolynomial.isEmptyRingEquiv F (Fin 0)).symm.toRingHom
    have hi := PrimeSpectrum.comap_injective_of_surjective g
      (Ideal.Quotient.mk_surjective.comp (MvPolynomial.isEmptyRingEquiv F (Fin 0)).symm.surjective)
    exact hi.subsingleton
  constructor
  intro x y
  obtain ⟨i,a,rfl⟩ := covers x
  obtain ⟨l,b,rfl⟩ := covers y
  have hil : i = l := Fin.ext (by omega)
  subst l
  exact congrArg (j i) ((hunique i).allEq a b)

/-- The same curve has distinct rational points above 0 and 1, so the chart
existence claim fails if one allows zero affine coordinates here. -/
theorem exists_counterexample_without_key_hyp : ¬ HasQuadraticOpenCover ℚ parabolaHom 0 := by
  intro h
  have hs := cover_zero_subsingleton h
  let p (t : ℚ) : PrimeSpectrum (ChartRing parabola) :=
    ⟨RingHom.ker (parabolaEval t), RingHom.ker_isPrime _⟩
  have eqp := hs.allEq (p 0) (p 1)
  let x := Ideal.Quotient.mk (Ideal.span parabola) (X (0 : Fin 2))
  have hx : x ∈ (p 0).asIdeal := by change aeval ![(0:ℚ),0^2] (X (0 : Fin 2)) = 0; simp
  rw [show p 0 = p 1 from eqp] at hx
  change aeval ![(1:ℚ),1^2] (X (0 : Fin 2)) = 0 at hx
  simp at hx

end Controls

end W12R9
