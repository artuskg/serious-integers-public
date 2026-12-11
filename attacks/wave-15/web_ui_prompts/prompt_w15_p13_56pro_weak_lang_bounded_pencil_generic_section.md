# W15-P13 · From weak surface non-density to a rational section of a bounded plane pencil

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

The task is the single definition BoundedPencilSections in Module 89, reproduced in full below for inspection. Work in Lean 4.34.1 / Mathlib v4.34.1. Its weak input ranges over projective general-type surfaces over ℚ and gives non-density of their ℚ-points. Its pencil f∈ℚ[X,Y] maps ℚ² onto ℚ. One integer N bounds the cardinality of every finite subset of every rational fibre. The required section lies over Spec ℚ(T) and must land in the affine plane. Split this claim according to the geometry of the generic fibre, any finite factor of the pencil, and the behaviour of rational points on a smooth proper model. Identify where each of surjectivity, the uniform fibre bound and surface non-density enters.

From the only allowed non-density input build the concrete projective ideal, function field, independent pluricanonical ratios and regularity at every required divisorial valuation. Translate its exceptional homogeneous equation back to the fibration, handle vertical and horizontal components, descent of multisections, and ensure that a section of a compactification avoids infinity generically. A finite cover of the parameter line with a section upstairs can have degree >1. When using Hilbert irreducibility, specify the covers, thin images and leftover rational parameters. If using the conditional polynomial-maps theorem (arXiv 2101.01090v3, Theorem C and §§3–4), match the needed fibre-bounded implication, ground field and dimension of *each* general-type variety. The application to bijections alone may be weaker than the advertised scheme lemma. A proof for the smaller N=1 case can already close the archive arrow. Assess the general lemma independently.

Read BombieriLangConjecture.lean:31-57, BombieriLangConjecture.lean:79-97, BombieriLangConjecture.lean:217-224, FueterPolyaConjecture.lean:15-40 and FueterPolyaConjecture.lean:257-280. Module 89 already proves T₆(421)<T₈(99082)≤termsConst, gives three archive clauses from PolynomialValues and EffectiveSubspace, and reduces the signed exclusion to every integral polynomial shear. Keep those premises explicit. Its proof that an injective polynomial has no generic section is available below. Dropping onto-ness would conflict with its first admissible odd power-sum pencil, conditionally injective under EffectiveSubspace.

Return the new declaration proving BoundedPencilSections and the consumer yielding BombieriLangConjecture.Statement → FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing, or a complete direct proof of the latter. Give the resulting four-clause theorem under its archive inputs and isolate the signed fifth clause. If an attempted deduction fails, provide a specific model or failed implication with all quantifiers, and state the strongest partial theorem. A paper citation or new axiom named after the target cannot certify a Lean proof. For an archive-only replay copy the definitions at lines 190–195, 247–255 and 283–286 with their namespace opens and prove the standalone declaration. In the support-module environment also apply it to the existing consumers. Record actual proof-checker status for either version.

Verbatim from `DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean:1-537`

```lean
import Mathlib
import PolynomialValues
import BombieriLangConjecture
import EffectiveSubspace
import FueterPolyaExplicit
import FueterPolyaConjecture
import DirectArrow_W10_ClassGroups_PolynomialValues_Collapse
import DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit
import DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction

/-! The exact tower comparison gives three archive clauses without an auxiliary
hypothesis. A fourth follows from the explicitly stated generic-section lemma.
On the signed lattice the remaining exclusion can also use polynomial shears. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace W12FueterPolya

open FueterPolyaConjecture.Arithmetic
open FueterPolyaConjecture.Arithmetic.BoundConstants
open FueterPolyaConjecture.Arithmetic.Roth.Subspace
open FueterPolyaConjecture.Arithmetic.Deduction.RationalValues
open FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues

/-- The iteration used by the explicit archive statement. -/
def tower (h x : ℕ) : ℕ := (fun a : ℕ => 2 ^ a)^[h] x

private theorem tower_mono (h : ℕ) : StrictMono (tower h) :=
  (show StrictMono (fun a : ℕ => 2 ^ a) from
    fun _ _ hab => Nat.pow_lt_pow_right (by decide) hab).iterate h

private theorem self_le_scaled_square (k : ℕ) : k ≤ 5 * k ^ 2 :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem size_le_blockSize (k : ℕ) : k ≤ blockSize k := by
  unfold blockSize
  have hp : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
  exact (Nat.le_succ k).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
      (Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ hp))))

private theorem constantM_lower (s : ℕ) :
    tower 2 s ≤ constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant s := by
  have hd (j : ℕ) : 0 < ConstantFamily.comparisonConstantDiagonal j := by
    unfold ConstantFamily.comparisonConstantDiagonal ConstantFamily.comparisonConstant
    exact Nat.add_pos_right _ (by decide)
  have hs : s ≤ 2 * s * ConstantFamily.comparisonConstantDiagonal (20 * s ^ 4) :=
    (Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_mul_of_pos_right _ (hd _))
  unfold constantM auxiliaryConstant
  apply (tower_mono 2).monotone
  exact hs.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100000)).trans
    (Nat.le_add_right _ _))

private theorem constantC_lower (k : ℕ) :
    tower 5 k ≤ constantC (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant) k := by
  let s := ConstantTuple.constantSizeC k
  have hsize : tower 3 k ≤ s := (tower_mono 3).monotone (Nat.le_add_right k 4)
  have hpos : 0 < s := Nat.pow_pos (by decide)
  calc
    tower 5 k = tower 2 (tower 3 k) := Function.iterate_add_apply _ 2 3 k
    _ ≤ tower 2 s := (tower_mono 2).monotone hsize
    _ ≤ _ := (constantM_lower s).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos))

theorem constantZero_lower (k : ℕ) (hk : 0 < k) : tower 5 k ≤ constantZero k := by
  let F := constantC (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant)
  have harg : k ≤ 1000 * k ^ 8 :=
    (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hpos : 0 < 10 ^ 4 * k ^ 8 := Nat.mul_pos (by decide) (Nat.pow_pos hk)
  calc
    tower 5 k ≤ tower 5 (1000 * k ^ 8) := (tower_mono 5).monotone harg
    _ ≤ F (1000 * k ^ 8) := constantC_lower _
    _ ≤ _ := (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

/-- Only the small exponent calculation is evaluated. -/
theorem selected_kappa10 : kappa10 1 9 143 = 2 ^ 99082 - 1 := by
  have h : (kappa9 1 9 143 + 3 + kappa6 1 9 + 1) / 2 = 49541 := by decide
  rw [kappa10, h, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]

private theorem inner_tower {a m : ℕ} (ha : 0 < a) (hm : m = 2 ^ a - 1) :
    tower 3 a ≤ 2 ^ (4 ^ m) := by
  have ht : 2 ≤ 2 ^ a := (Nat.pow_le_pow_right (by decide : 0 < 2) ha : 2 ^ 1 ≤ 2 ^ a)
  have h : 2 ^ a ≤ 2 * m := by omega
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact (tower_mono 2).monotone h

private theorem pow_le_kappa2 (m D : ℕ) : 2 ^ (4 ^ m) ≤ kappa2 m D := by
  unfold kappa2
  exact (Nat.pow_le_pow_left (Nat.le_add_left 2 _) _).trans (Nat.le_add_right _ _)

attribute [local irreducible] kappa10 kappa14

theorem selected_kappa16 : tower 3 99082 ≤ kappa16 1 9 1 143 :=
  (inner_tower (a := 99082) (m := kappa10 1 9 143) (by decide) selected_kappa10).trans
    (pow_le_kappa2 (kappa10 1 9 143) (kappa14 1 9 1 143))

private theorem kappa16_le_kappa22 (N q d t u : ℕ) :
    kappa16 N q d t ≤ kappa22 N q d t u := by
  unfold kappa22
  apply le_trans _ (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  omega

private theorem block_le_kappa41 (N q d t u : ℕ) :
    constantZero (blockSize (5 * kappa22 N q d t u ^ 2)) ≤ kappa41 N q d t u := by
  unfold kappa41 kappa30 kappa29 kappa31
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))

private theorem tower5_le_kappa41 (N q d t u x : ℕ) (hx : 0 < x)
    (h : x ≤ kappa16 N q d t) : tower 5 x ≤ kappa41 N q d t u := by
  let k := blockSize (5 * kappa22 N q d t u ^ 2)
  have hk : x ≤ k :=
    h.trans ((kappa16_le_kappa22 _ _ _ _ _).trans
      ((self_le_scaled_square _).trans (size_le_blockSize _)))
  calc
    tower 5 x ≤ tower 5 k := (tower_mono 5).monotone hk
    _ ≤ constantZero k := constantZero_lower k (hx.trans_le hk)
    _ ≤ _ := block_le_kappa41 _ _ _ _ _

private theorem tower3_pos (a : ℕ) : 0 < tower 3 a := Nat.pow_pos (by decide)

private theorem tower_eight (a : ℕ) : tower 8 a = tower 5 (tower 3 a) :=
  Function.iterate_add_apply _ 5 3 a

theorem selected_kappa41 : tower 8 99082 ≤ kappa41 1 9 1 143 1295 :=
  (tower_eight 99082).le.trans
    (tower5_le_kappa41 1 9 1 143 1295 _ (tower3_pos 99082) selected_kappa16)

private theorem kappa37_first_term
    (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C E : ℕ → ℕ → ℕ → ℕ) :
    H 1 9 1 143 1295 ≤ kappa37 H C E 2 3 1 11 1295 := by
  unfold kappa37
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change H 1 9 1 143 1295 ≤ 1 + (H 1 9 1 143 1295 + _)
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

private theorem kappa38_selected
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C E S : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ) :
    G 2 3 1 11 1295 ≤ kappa38 G C E S P 2 3 1 2 := by
  unfold kappa38
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.le_succ _

private theorem outer_trace (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    H 1 9 1 143 1295 ≤ sumOfTwoBounds
      (kappa40 (kappa39 H kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)) := by
  unfold sumOfTwoBounds
  apply le_trans _ (Nat.le_add_right _ _)
  unfold kappa40 kappa39
  apply le_trans _ (Nat.le_add_right _ _)
  exact (kappa37_first_term _ _ _).trans (kappa38_selected _ _ _ _ _)

theorem selected_kappa41_le_termsConst : kappa41 1 9 1 143 1295 ≤ termsConst :=
  outer_trace kappa41

theorem termsConst_eight_tower : tower 8 99082 ≤ termsConst :=
  selected_kappa41.trans selected_kappa41_le_termsConst

theorem explicit_threshold_lt_termsConst : (fun x : ℕ => 2 ^ x)^[6] 421 < termsConst := by
  have hh : Monotone (fun h : ℕ => tower h 99082) := fun _ _ hab =>
    Function.monotone_iterate_of_id_le (f := fun x : ℕ => 2 ^ x)
      (fun _ => Nat.lt_two_pow_self.le) hab 99082
  exact ((tower_mono 6) (by decide : 421 < 99082)).trans_le
    ((hh (by decide : 6 ≤ 8)).trans termsConst_eight_tower)

theorem explicit_to_ratInjective (h : FueterPolyaExplicit.Statement) :
    RatInjective (24 + 2 * termsConst) := by
  intro n hn hbound
  apply h n hn
  exact explicit_threshold_lt_termsConst.le.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((Nat.le_add_left _ 24).trans hbound.le))

theorem effectiveSubspace_to_ratInjective (h : EffectiveSubspace.Statement) :
    RatInjective (24 + 2 * termsConst) :=
  explicit_to_ratInjective (W11Power.subspace_to_power h)

section RationalPencils

open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
open Filter MvPolynomial CategoryTheory AlgebraicGeometry

/-- Weak Bombieri–Lang on the archive's projective surfaces over the rationals. -/
def WeakBLSurfaces : Prop :=
  ∀ V : ProjVariety ℚ, @IsGeneralType ℚ V.functionField _ _ V.functionField.algebra' 2 →
    V.PointsNotDense ℚ

theorem weakBLSurfaces_of_archive (h : BombieriLangConjecture.Statement) : WeakBLSurfaces :=
  fun V hV => h.1.1 ℚ V 2 (by decide) hV ℚ

/-- A local parameter expression at a centre maps into every dominating valuation ring.
The coefficient ring may be the two-dimensional local ring of a closed point. -/
theorem regularOn_of_local_parameters {k K A : Type} [Field k] [Field K] [Algebra k K]
    [CommRing A] (j : A →+* K) (O : ValuationSubring K) (hj : ∀ a, j a ∈ O)
    (m : ℕ) (c : A) (z : Fin 2 → A) :
    IsRegularOn k 2 m (O : Set K)
      (j c • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k 2 (j ∘ z))) := by
  refine ⟨1, fun _ => j c, fun _ _ => j ∘ z, fun _ => hj c, fun _ _ i => hj (z i), ?_⟩
  simp

/-- Properness supplies a centre also when it is closed on a surface. Every expression
over that stalk then works in the valuation ring. The generic map fixes the k-structure. -/
theorem regularOn_of_proper_stalks {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    [Algebra k X.functionField] (π : X ⟶ Spec (.of k)) [IsProper π]
    (hπ : X.fromSpecStalk (genericPoint X) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)))
    {m : ℕ} (ω : PluriForm k X.functionField 2 m)
    (hloc : ∀ x : X, IsRegularOn k 2 m
      (Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) ω)
    (O : ValuationSubring X.functionField) (hc : ∀ c : k, algebraMap k X.functionField c ∈ O) :
    IsRegularOn k 2 m (O : Set X.functionField) ω := by
  let c := (algebraMap k X.functionField).codRestrict O.toSubring hc
  let sq : ValuativeCommSq π := {
    R := O, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map (CommRingCat.ofHom c)
    commSq := ⟨by rw [hπ, ← Spec.map_comp]; rfl⟩ }
  have hp : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have lift := (show ValuativeCriterion π from hp.1.1.1).existence sq
  let f := sq.commSq.lift
  let x := f (IsLocalRing.closedPoint O)
  let s := Scheme.stalkClosedPointTo f
  let inc := CommRingCat.ofHom (algebraMap O X.functionField)
  have hsp := (genericPoint_spec X).specializes (y := x) trivial
  have hs : s ≫ inc = X.presheaf.stalkSpecializes hsp := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact sq.commSq.fac_left
  have hfac : O.subtype.comp s.hom = algebraMap (X.presheaf.stalk x) X.functionField :=
    congrArg CommRingCat.Hom.hom hs
  have hmem : Set.range (algebraMap (X.presheaf.stalk x) X.functionField) ⊆ (O : Set X.functionField) := by
    rintro _ ⟨a, rfl⟩
    rw [← hfac]
    exact (s a).property
  obtain ⟨r, a, z, ha, hz, hω⟩ := hloc x
  exact ⟨r, a, z, fun i => hmem (ha i), fun i j l => hmem (hz i j l), hω⟩

/-- Coordinate form of a generic section of the affine plane pencil over Spec ℚ(T). -/
def HasGenericSection (f : BinaryPolynomial) : Prop :=
  ∃ u v : RatFunc ℚ, aeval ![u, v] f = RatFunc.X

/-- Lifting the generic point of the affine line through the polynomial pencil. -/
def HasSchemeSection (f : BinaryPolynomial) : Prop :=
  ∃ s : Spec (CommRingCat.of (RatFunc ℚ)) ⟶ Spec (CommRingCat.of BinaryPolynomial),
    s ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval f).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (RatFunc ℚ)))

theorem schemeSection_iff_genericSection (f : BinaryPolynomial) :
    HasSchemeSection f ↔ HasGenericSection f := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    rw [← Spec.map_comp] at hs
    have hx := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective hs)) Polynomial.X
    change φ.hom ((Polynomial.aeval f) Polynomial.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X at hx
    rw [Polynomial.aeval_X, RatFunc.algebraMap_X] at hx
    let z : Fin 2 → RatFunc ℚ := ![φ.hom (X 0), φ.hom (X 1)]
    have hφ : (aeval z).toRingHom = φ.hom := by
      apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
      intro i
      fin_cases i <;> simp [z]
    exact ⟨_, _, (DFunLike.congr_fun hφ f).trans hx⟩
  · rintro ⟨u, v, h⟩
    refine ⟨Spec.map (CommRingCat.ofHom (aeval ![u, v]).toRingHom), ?_⟩
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change aeval ![u, v] ((Polynomial.aeval f) Polynomial.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X
    simpa only [Polynomial.aeval_X, RatFunc.algebraMap_X] using h

/-- The outstanding geometric implication. The fibre bound can be any finite integer. -/
def BoundedPencilSections : Prop :=
  WeakBLSurfaces → ∀ f : BinaryPolynomial, Function.Surjective (evaluation f) →
    (∃ N : ℕ, ∀ (t : ℚ) (s : Finset (ℚ × ℚ)), (∀ p ∈ s, evaluation f p = t) → s.card ≤ N) →
    HasSchemeSection f

private theorem denom_eventually (u : RatFunc ℚ) :
    ∀ᶠ t in (cofinite : Filter ℚ), u.denom.eval₂ (RingHom.id ℚ) t ≠ 0 :=
  Polynomial.eventually_eval_ne_zero_cofinite (RatFunc.denom_ne_zero u)

/-- Specialize a polynomial identity in ℚ(T) away from the finitely many poles. -/
private theorem specialize_aeval {σ : Type} (s : σ → RatFunc ℚ) (f : MvPolynomial σ ℚ) :
    ∀ᶠ t in (cofinite : Filter ℚ),
      RatFunc.eval (RingHom.id ℚ) t (aeval s f) =
        eval (fun i => RatFunc.eval (RingHom.id ℚ) t (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    apply Eventually.of_forall
    intro t
    simp only [aeval_C, eval_C]
    rw [RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (RatFunc ℚ)) RatFunc.C) a]
    exact RatFunc.eval_C (RingHom.id ℚ) t
  | add p q hp hq =>
    filter_upwards [hp, hq, denom_eventually (aeval s p), denom_eventually (aeval s q)]
      with t ep eq dp dq
    rw [map_add, map_add, RatFunc.eval_add (RingHom.id ℚ) t dp dq, ep, eq]
  | mul_X p i hp =>
    filter_upwards [hp, denom_eventually (aeval s p), denom_eventually (s i)]
      with t ep dp di
    rw [map_mul, map_mul, aeval_X, eval_X, RatFunc.eval_mul (RingHom.id ℚ) t dp di, ep]

/-- A rational section would force its first coordinate to be identically both 0 and 1. -/
theorem no_generic_section_of_injective {f : BinaryPolynomial}
    (hi : Function.Injective (evaluation f)) : ¬ HasGenericSection f := by
  rintro ⟨u, v, huv⟩
  let point (t : ℚ) : ℚ × ℚ :=
    (RatFunc.eval (RingHom.id ℚ) t u, RatFunc.eval (RingHom.id ℚ) t v)
  have good : ∀ᶠ t in (cofinite : Filter ℚ), evaluation f (point t) = t ∧ u.denom.eval t ≠ 0 := by
    filter_upwards [specialize_aeval ![u, v] f, denom_eventually u] with t ht hd
    have hvec : (fun i : Fin 2 => RatFunc.eval (RingHom.id ℚ) t (![u, v] i)) =
        ![(point t).1, (point t).2] := by funext i; fin_cases i <;> rfl
    rw [huv, RatFunc.eval_X, hvec] at ht
    exact ⟨ht.symm, hd⟩
  have row (x : ℚ) : u.num = Polynomial.C x * u.denom := by
    let image := Set.range fun y : ℚ => evaluation f (x, y)
    have hinf : image.Infinite :=
      Set.infinite_range_of_injective fun _ _ h => congrArg Prod.snd (hi h)
    apply Polynomial.eq_of_infinite_eval_eq
    apply (hinf.sdiff (mem_cofinite.mp good)).mono
    rintro t ⟨⟨y, rfl⟩, ht⟩
    obtain ⟨he, hd⟩ : evaluation f (point (evaluation f (x, y))) = evaluation f (x, y) ∧
        u.denom.eval (evaluation f (x, y)) ≠ 0 := by simpa using ht
    have hx := congrArg Prod.fst (hi he)
    change u.num.eval (evaluation f (x, y)) / u.denom.eval (evaluation f (x, y)) = x at hx
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C] using (div_eq_iff hd).mp hx
  exact RatFunc.denom_ne_zero u (by simpa using ((row 1).symm.trans (row 0)))

theorem noRatPairing_of_pencil_sections (sections : BoundedPencilSections)
    (h : BombieriLangConjecture.Statement) : NoRatPairing := by
  intro f hf
  apply no_generic_section_of_injective (f := f) hf.1
  apply (schemeSection_iff_genericSection f).mp
  apply sections (weakBLSurfaces_of_archive h) f hf.2
  exact ⟨1, fun _ _ hs => Finset.card_le_one.mpr fun p hp q hq =>
    hf.1 ((hs p hp).trans (hs q hq).symm)⟩

/-- At the first admissible odd exponent the power-sum pencil is injective and has
no generic section. Injectivity supplies a fibre bound of one. -/
theorem power_pencil_without_section (he : EffectiveSubspace.Statement) :
    ∃ f : BinaryPolynomial, Function.Injective (evaluation f) ∧ ¬ HasSchemeSection f := by
  have first (c : ℕ) : Odd (25 + 2 * c) ∧ 24 + 2 * c < 25 + 2 * c :=
    ⟨⟨12 + c, by omega⟩, by omega⟩
  let n := 25 + 2 * termsConst
  let f : BinaryPolynomial := X 0 ^ n + C 3 * X 1 ^ n
  have hv : evaluation f = fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n := by
    funext z
    simp [FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation, f]
  have hi : Function.Injective (evaluation f) := hv ▸ effectiveSubspace_to_ratInjective he n
    (first termsConst).1 (first termsConst).2
  exact ⟨f, hi, fun hs => no_generic_section_of_injective hi ((schemeSection_iff_genericSection f).mp hs)⟩

end RationalPencils

section SignedLattice

open MvPolynomial

def HighDegrees (f : BinaryPolynomial) : Prop :=
  2 ≤ f.degreeOf 0 ∧ 2 ≤ f.degreeOf 1 ∧ 3 ≤ f.totalDegree

def ShearRestricted : Prop :=
  ∀ f : BinaryPolynomial, (∀ t : ℤ, HighDegrees (W12Signed.shear t f)) →
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

theorem noIntPairing_iff_shearRestricted : NoIntPairing ↔ ShearRestricted :=
  ⟨fun h f _ => h f, fun h f hb => h f (W12Signed.all_shears_of_bijOn f hb) hb⟩

/-- The triangular change of coordinates (x,y) ↦ (x + P(y), y). -/
noncomputable def polynomialShear (P : Polynomial ℤ) (f : BinaryPolynomial) : BinaryPolynomial :=
  aeval ![X 0 + P.eval₂ (Int.castRingHom BinaryPolynomial) (X 1), X 1] f

theorem polynomialShear_linear (t : ℤ) (f : BinaryPolynomial) :
    polynomialShear (Polynomial.C t * Polynomial.X) f = W12Signed.shear t f := by
  simp only [polynomialShear, W12Signed.shear, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  simp

private def latticeShear (P : Polynomial ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + P.eval p.2, p.2)
  invFun p := (p.1 - P.eval p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem polynomialShear_eval (P : Polynomial ℤ) (f : BinaryPolynomial) (p : ℤ × ℤ) :
    integerEvaluation (polynomialShear P f) p = integerEvaluation f (latticeShear P p) := by
  unfold integerEvaluation evaluation polynomialShear
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, aeval_X, eval_X, hf]
    congr 1
    fin_cases i <;> simp [latticeShear]

def PolynomialShearRestricted : Prop :=
  ∀ f : BinaryPolynomial, (∀ P : Polynomial ℤ, HighDegrees (polynomialShear P f)) →
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

theorem all_polynomialShears_of_injective {f : BinaryPolynomial}
    (hi : Function.Injective (integerEvaluation f)) (P : Polynomial ℤ) :
    HighDegrees (polynomialShear P f) := by
  let g := polynomialShear P f
  have h : ¬ (g.degreeOf 0 ≤ 1 ∨ g.degreeOf 1 ≤ 1 ∨ g.totalDegree ≤ 2) := by
    intro hlow
    obtain ⟨p, q, hpq, he⟩ := W12Signed.collision_of_low_degree g hlow
    exact hpq ((latticeShear P).injective (hi (by simpa only [g, polynomialShear_eval] using he)))
  change 2 ≤ g.degreeOf 0 ∧ 2 ≤ g.degreeOf 1 ∧ 3 ≤ g.totalDegree
  omega

theorem noIntPairing_iff_polynomialShearRestricted : NoIntPairing ↔ PolynomialShearRestricted :=
  ⟨fun h f _ => h f, fun h f hb =>
    h f (all_polynomialShears_of_injective (Set.injOn_univ.mp hb.injOn)) hb⟩

/-- An injective quartic survives every polynomial shear and omits −1. -/
theorem folded_control :
    (∀ P : Polynomial ℤ, HighDegrees (polynomialShear P W12Signed.foldedPairing)) ∧
    Function.Injective (integerEvaluation W12Signed.foldedPairing) ∧
    (-1 : ℚ) ∉ Set.range (integerEvaluation W12Signed.foldedPairing) :=
  ⟨all_polynomialShears_of_injective W12Signed.foldedPairing_injective,
    W12Signed.foldedPairing_injective, fun ⟨p, hp⟩ => W12Signed.foldedPairing_misses_negative p hp⟩

/-- A surjective quartic whose quadratic shear exposes its linear coordinate. -/
noncomputable def quarticPencil : BinaryPolynomial := (X 0 - X 1 ^ 2) ^ 2 + X 1

theorem quarticPencil_range :
    Set.range (integerEvaluation quarticPencil) = Set.range (Int.cast : ℤ → ℚ) := by
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x - y ^ 2) ^ 2 + y, by simp [integerEvaluation, evaluation, quarticPencil]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y ^ 2, y), by simp [integerEvaluation, evaluation, quarticPencil]⟩

theorem quarticPencil_quadratic_shear :
    polynomialShear (Polynomial.X ^ 2) quarticPencil = X 0 ^ 2 + X 1 := by
  simp [polynomialShear, quarticPencil, Polynomial.eval₂_pow]

theorem quarticPencil_fails_quadratic_shear :
    ¬ HighDegrees (polynomialShear (Polynomial.X ^ 2) quarticPencil) := by
  rw [quarticPencil_quadratic_shear]
  have h : ((X 0 ^ 2 + X 1 : BinaryPolynomial).degreeOf 1) = 1 := by
    rw [add_comm, degreeOf_add_eq_of_degreeOf_lt, degreeOf_X_self]
    rw [degreeOf_X_pow_of_ne _ (by decide), degreeOf_X_self]
    decide
  intro hd
  have := hd.2.1
  omega

theorem quarticPencil_survives_linear_shears (t : ℤ) : HighDegrees (W12Signed.shear t quarticPencil) := by
  let q : BinaryPolynomial := X 0 + C (t : ℚ) * X 1
  let r : BinaryPolynomial := q - X 1 ^ 2
  have hq0 : q.degreeOf 0 = 1 := by
    have h : ((C (t : ℚ) * X 1 : BinaryPolynomial).degreeOf 0) = 0 := by
      rw [degreeOf_mul_X_of_ne _ (by decide), degreeOf_C]
    dsimp only [q]
    rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h, degreeOf_X_self]; decide), degreeOf_X_self]
  have hq1 : q.degreeOf 1 ≤ 1 := by
    have h := degreeOf_add_le (1 : Fin 2) (X 0 : BinaryPolynomial) (C (t : ℚ) * X 1)
    have ht := degreeOf_mul_le (1 : Fin 2) (C (t : ℚ) : BinaryPolynomial) (X 1)
    rw [degreeOf_C, degreeOf_X_self, zero_add] at ht
    exact h.trans (max_le (by simp [degreeOf_X]) ht)
  have h₂ : ((X 1 ^ 2 : BinaryPolynomial).degreeOf 1) = 2 := by simp
  have hr0 : r.degreeOf 0 = 1 := by
    dsimp [r]
    rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt, hq0]
    rw [degreeOf_neg, degreeOf_X_pow_of_ne _ (by decide), hq0]
    decide
  have hr1 : r.degreeOf 1 = 2 := by
    dsimp [r]
    rw [sub_eq_add_neg, add_comm, degreeOf_add_eq_of_degreeOf_lt, degreeOf_neg, h₂]
    rw [degreeOf_neg, h₂]
    omega
  have hr : r ≠ 0 := ne_zero_of_degreeOf_ne_zero (by omega : r.degreeOf 0 ≠ 0)
  have hs : W12Signed.shear t quarticPencil = r ^ 2 + X 1 := by
    simp [W12Signed.shear, quarticPencil, r, q]
  have h0 : (r ^ 2 + X 1).degreeOf 0 = 2 := by
    have he := degreeOf_pow_eq (0 : Fin 2) r 2 hr
    rw [hr0] at he
    rw [degreeOf_add_eq_of_degreeOf_lt (by simp [degreeOf_X, he]), he]
  have h1 : (r ^ 2 + X 1).degreeOf 1 = 4 := by
    have he := degreeOf_pow_eq (1 : Fin 2) r 2 hr
    rw [hr1] at he
    rw [degreeOf_add_eq_of_degreeOf_lt (by simp [he]), he]
  rw [hs]
  exact ⟨h0.ge, by omega, (by omega : 3 ≤ (r ^ 2 + X 1).degreeOf 1).trans (degreeOf_le_totalDegree _ _)⟩

theorem quarticPencil_collision :
    ((1, 0) : ℤ × ℤ) ≠ (-1, 0) ∧
    integerEvaluation quarticPencil (1, 0) = integerEvaluation quarticPencil (-1, 0) := by
  norm_num [integerEvaluation, evaluation, quarticPencil]

end SignedLattice

theorem three_archive_clauses (hp : PolynomialValues.Statement) (he : EffectiveSubspace.Statement) :
    PairingUnique ∧ NotOntoNat ∧ ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) :=
  ⟨(W10Collapse.polynomialValues_implies_two_integer_conjuncts hp).1,
    (W10Collapse.polynomialValues_implies_two_integer_conjuncts hp).2,
    fun _ hA => hA.symm ▸ effectiveSubspace_to_ratInjective he⟩

theorem statement_iff_two_residuals (hp : PolynomialValues.Statement) (he : EffectiveSubspace.Statement) :
    FueterPolyaConjecture.Statement ↔ ShearRestricted ∧ NoRatPairing := by
  obtain ⟨hu, hn, hi⟩ := three_archive_clauses hp he
  exact ⟨fun h => ⟨noIntPairing_iff_shearRestricted.mp h.1.2.2, h.2.1⟩,
    fun ⟨hs, hr⟩ => ⟨⟨hu, hn, noIntPairing_iff_shearRestricted.mpr hs⟩, hr, hi⟩⟩

theorem four_clauses_of_pencil_sections (sections : BoundedPencilSections)
    (hp : PolynomialValues.Statement) (hb : BombieriLangConjecture.Statement)
    (he : EffectiveSubspace.Statement) :
    PairingUnique ∧ NotOntoNat ∧ FueterPolyaConjecture.RationalCase := by
  obtain ⟨hu, hn, hi⟩ := three_archive_clauses hp he
  exact ⟨hu, hn, noRatPairing_of_pencil_sections sections hb, hi⟩

theorem joint_of_pencil_sections_and_shear (sections : BoundedPencilSections) (hs : ShearRestricted) :
    PolynomialValues.Statement → BombieriLangConjecture.Statement →
      EffectiveSubspace.Statement → FueterPolyaConjecture.Statement := by
  intro hp hb he
  exact (statement_iff_two_residuals hp he).mpr ⟨hs, noRatPairing_of_pencil_sections sections hb⟩

theorem joint_iff_polynomialShearRestricted (sections : BoundedPencilSections)
    (hp : PolynomialValues.Statement) (hb : BombieriLangConjecture.Statement) (he : EffectiveSubspace.Statement) :
    FueterPolyaConjecture.Statement ↔ PolynomialShearRestricted :=
  ⟨fun h => noIntPairing_iff_polynomialShearRestricted.mp h.1.2.2, fun hs =>
    joint_of_pencil_sections_and_shear sections
      (noIntPairing_iff_shearRestricted.mp (noIntPairing_iff_polynomialShearRestricted.mpr hs)) hp hb he⟩

end W12FueterPolya
```

## Python 3.12 + SymPy starter

```python
import sympy as s
x,y,t,u=s.symbols("x y t u")
f=x+y*y
assert s.expand(f.subs({x:t-u*u,y:u})-t)==0
assert len({(2-k*k,k) for k in range(17)})==17
g=x*x+y*y
assert g.subs({x:u,y:0})==u**2
grid=range(-8,9)
assert all(g.subs({x:i,y:j})>=0 for i in grid for j in grid)
for p in [7,11]:
    sizes=[sum((i*i+j*j-h)%p==0 for i in range(p) for j in range(p)) for h in range(p)]
    assert sizes == [1]+[p+1]*(p-1)
    print("prime and residue fibre sizes",p,sizes)
```

Explain why a surjective residue-field shadow cannot certify a rational generic section. Report the extension field, the locus of definition and both rational functions for any constructed section. Four out of five clauses, even if achieved, leave the working graph at 31 generators.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
