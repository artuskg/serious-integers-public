import Mathlib
import BogomolovMiyaokaYau

/-!
# A stable arithmetic model of 277.a.277.1

The two monic plane charts glue over the ring of integers of the rationals. The generic
fibre has two independent global regular differentials. Their integral chart generators
differ from every archive generator by units on the overlaps. The resulting degree-one
sections prove stability and give the witness `Wave11BMY277.globalModel277`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Polynomial charts and their Laurent transition -/
noncomputable section
namespace Wave11BMY277

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- False is the finite chart and true is the chart at infinity. -/
def q (b : Bool) (z : R) : R := (if b then z ^ 4 else z) * (z + 1)

def h (z : R) : R := (z + 1) * (z ^ 2 + 1)

def equation (b : Bool) (z w : R) : R := w ^ 2 + (h z * w + q b z)

def poly (R : Type) [CommRing R] (b : Bool) : R[X][X] :=
  X ^ 2 + (C (h X) * X + C (q b X))

abbrev Chart (R : Type) [CommRing R] (b : Bool) := AdjoinRoot (poly R b)

def x (R : Type) [CommRing R] (b : Bool) : Chart R b := AdjoinRoot.of _ X
def y (R : Type) [CommRing R] (b : Bool) : Chart R b := AdjoinRoot.root _

@[simp] theorem map_equation (f : R →+* S) (b : Bool) (z w : R) :
    f (equation b z w) = equation b (f z) (f w) := by
  cases b <;> simp [equation, h, q]

private theorem eval_poly (b : Bool) (d : R[X] →+* S) (w : S) :
    (poly R b).eval₂ d w = equation b (d X) w := by
  unfold poly equation
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  cases b <;> simp [h, q]

theorem relation (R : Type) [CommRing R] (b : Bool) : equation b (x R b) (y R b) = 0 :=
  (eval_poly b (AdjoinRoot.of _) _).symm.trans (AdjoinRoot.eval₂_root _)

def point (b : Bool) (c : R →+* S) (z w : S) (e : equation b z w = 0) : Chart R b →+* S :=
  AdjoinRoot.lift (eval₂RingHom c z) w (by rw [eval_poly]; simpa using e)

@[simp] theorem point_x (b : Bool) (c : R →+* S) (z w : S) (e) :
    point b c z w e (x R b) = z := by simp [point, x]

@[simp] theorem point_y (b : Bool) (c : R →+* S) (z w : S) (e) :
    point b c z w e (y R b) = w := AdjoinRoot.lift_root ..

@[simp] theorem point_c (b : Bool) (c : R →+* S) (z w : S) (e) (r : R) :
    point b c z w e (algebraMap R _ r) = c r := by
  change point b c z w e (AdjoinRoot.of _ (C r)) = _
  simp [point]

theorem chart_hom_ext {b : Bool} {f g : Chart R b →+* S}
    (hc : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hx : f (x R b) = g (x R b)) (hy : f (y R b) = g (y R b)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hy
  exact Polynomial.ringHom_ext hc hx

theorem quadratic_monic (R : Type) [CommRing R] (b : Bool) : (poly R b).Monic := by
  apply monic_X_pow_add
  exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
    (degree_C_le.trans_lt (by decide)))

instance (R : Type) [CommRing R] (b : Bool) : Module.Free R[X] (Chart R b) :=
  (quadratic_monic R b).free_adjoinRoot

instance (R : Type) [CommRing R] (b : Bool) : Module.Finite R[X] (Chart R b) :=
  (quadratic_monic R b).finite_adjoinRoot

theorem chart_rank_two (R : Type) [CommRing R] [Nontrivial R] (b : Bool) :
    Module.finrank R[X] (Chart R b) = 2 := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (quadratic_monic R b)).basis,
    Fintype.card_fin]
  have hd : (C (h (X : R[X])) * X + C (q b X)).degree < 2 :=
    (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
      (degree_C_le.trans_lt (by decide)))

  change (X ^ 2 + (C (h (X : R[X])) * X + C (q b X))).natDegree = 2
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hd), natDegree_X_pow]

abbrev Loc (R : Type) [CommRing R] (b : Bool) := Localization.Away (x R b)

def lx (R : Type) [CommRing R] (b : Bool) : Loc R b := algebraMap (Chart R b) _ (x R b)
def ly (R : Type) [CommRing R] (b : Bool) : Loc R b := algebraMap (Chart R b) _ (y R b)
def ix (R : Type) [CommRing R] (b : Bool) : Loc R b := IsLocalization.Away.invSelf (x R b)

theorem lx_ix (R : Type) [CommRing R] (b : Bool) : lx R b * ix R b = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem inverted_relation (b : Bool) (z w t : R) (e : equation b z w = 0) (ht : z*t = 1) :
    equation (!b) t (t^3*w) = 0 := by
  cases b <;> simp only [equation, q, h, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.false_eq_true] at e ⊢ <;> grind

def transitionFrom (R : Type) [CommRing R] (b : Bool) : Chart R (!b) →+* Loc R b :=
  point (!b) ((algebraMap (Chart R b) _).comp (algebraMap R _))
    (ix R b) (ix R b ^ 3 * ly R b) (inverted_relation b _ _ _ (by
      simpa only [map_equation, map_zero, lx, ly] using
        congrArg (algebraMap (Chart R b) (Loc R b)) (relation R b)) (lx_ix R b))

def transition (R : Type) [CommRing R] (b : Bool) : Loc R (!b) →+* Loc R b :=
  IsLocalization.Away.lift (x R (!b)) (g := transitionFrom R b) (by
    rw [transitionFrom, point_x]
    exact .of_mul_eq_one (lx R b) (by rw [mul_comm, lx_ix]))

@[simp] theorem transition_lx (R : Type) [CommRing R] (b : Bool) :
    transition R b (lx R (!b)) = ix R b := by
  simp [lx, transition, IsLocalization.Away.lift_eq, transitionFrom]

@[simp] theorem transition_ly (R : Type) [CommRing R] (b : Bool) :
    transition R b (ly R (!b)) = ix R b ^ 3 * ly R b := by
  change transition R b (algebraMap _ _ _) = _
  rw [transition, IsLocalization.Away.lift_eq, transitionFrom, point_y]

@[simp] theorem transition_ix (R : Type) [CommRing R] (b : Bool) :
    transition R b (ix R (!b)) = lx R b := by
  have e := congrArg (transition R b) (lx_ix R (!b))
  rw [map_mul, transition_lx, map_one] at e
  grind [lx_ix R b]

@[simp] theorem transition_c (R : Type) [CommRing R] (b : Bool) (r : R) :
    transition R b (algebraMap (Chart R (!b)) _ (algebraMap R _ r)) =
      algebraMap (Chart R b) _ (algebraMap R _ r) := by
  rw [transition, IsLocalization.Away.lift_eq, transitionFrom, point_c]
  rfl

private theorem loc_hom_id {R : Type} [CommRing R] {b : Bool} (f : Loc R b →+* Loc R b)
    (hc : ∀ r : R, f (algebraMap (Chart R b) _ (algebraMap R _ r)) =
      algebraMap (Chart R b) _ (algebraMap R _ r))
    (hz : f (lx R b) = lx R b) (hw : f (ly R b) = ly R b) : f = RingHom.id _ :=
  IsLocalization.ringHom_ext (Submonoid.powers (x R b)) (chart_hom_ext hc hz hw)

private theorem transition_inverse (R : Type) [CommRing R] :
    (transition R false).comp (transition R true) = RingHom.id _ ∧
    (transition R true).comp (transition R false) = RingHom.id _ := by
  have hf : transition R false (ly R true) = _ := transition_ly R false
  have ht : transition R true (ly R false) = _ := transition_ly R true
  have uf : transition R false (ix R true) = _ := transition_ix R false
  have ut : transition R true (ix R false) = _ := transition_ix R true
  constructor
  · apply loc_hom_id (b := false)
    · intro r
      exact (congrArg (transition R false) (transition_c R true r)).trans (transition_c R false r)
    · exact (congrArg (transition R false) (transition_lx R true)).trans (transition_ix R false)
    · rw [RingHom.comp_apply, ht, map_mul, map_pow, uf,
        hf, ← mul_assoc, ← mul_pow, lx_ix, one_pow, one_mul]
  · apply loc_hom_id (b := true)
    · intro r
      exact (congrArg (transition R true) (transition_c R false r)).trans (transition_c R true r)
    · exact (congrArg (transition R true) (transition_lx R false)).trans (transition_ix R true)
    · rw [RingHom.comp_apply, hf, map_mul, map_pow, ut,
        ht, ← mul_assoc, ← mul_pow, lx_ix, one_pow, one_mul]

def overlapEquiv (R : Type) [CommRing R] : Loc R true ≃+* Loc R false :=
  RingEquiv.ofRingHom (transition R false) (transition R true)
    (transition_inverse R).1 (transition_inverse R).2

end Wave11BMY277
end

/-! ## The scheme pushout and its structure morphism -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

abbrev aff (R : Type) [CommRing R] := Spec (.of R)
abbrev smap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)
abbrev locIn (R : Type) [CommRing R] (b : Bool) :=
  smap (algebraMap (Chart R b) (Loc R b))

variable (R : Type) [CommRing R]

def toInfinity : aff (Loc R false) ⟶ aff (Chart R true) :=
  (Scheme.Spec.mapIso (overlapEquiv R).toCommRingCatIso.op).hom ≫ locIn R true

instance : IsOpenImmersion (toInfinity R) := by unfold toInfinity; infer_instance

/-- The two affine charts glued along the inversion isomorphism of their principal opens. -/
def model : Scheme.{0} := pushout (locIn R false) (toInfinity R)

def incl (b : Bool) : aff (Chart R b) ⟶ model R :=
  match b with
  | false => pushout.inl _ _
  | true => pushout.inr _ _

instance (b : Bool) : IsOpenImmersion (incl R b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span (locIn R false) (toInfinity R)) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span (locIn R false) (toInfinity R)) WalkingSpan.right))

theorem glue_condition : locIn R false ≫ incl R false = toInfinity R ≫ incl R true :=
  pushout.condition

theorem charts_cover (a : model R) : ∃ b, a ∈ Set.range (incl R b) := by
  obtain ⟨j, z, hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (locIn R false) (toInfinity R)) a
  cases j with
  | none =>
    exact ⟨false, locIn R false z, (congr($(colimit.w (span (locIn R false) (toInfinity R))
      WalkingSpan.Hom.fst) z)).trans hz⟩
  | some j =>
    cases j
    · exact ⟨false, z, hz⟩
    · exact ⟨true, z, hz⟩

def cover : (model R).OpenCover where
  I₀ := Bool
  X b := aff (Chart R b)
  f := incl R
  mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).2 ⟨charts_cover R, inferInstance⟩

abbrev chartBase (b : Bool) := smap (algebraMap R (Chart R b))

theorem overlap_constants :
    locIn R false ≫ chartBase R false = toInfinity R ≫ chartBase R true := by
  change smap _ ≫ smap _ = smap (transition R false) ≫ smap _ ≫ smap _
  simp only [← Spec.map_comp]
  congr 1
  ext r
  exact (transition_c R false r).symm

def structureMap : model R ⟶ aff R :=
  pushout.desc (chartBase R false) (chartBase R true) (overlap_constants R)

@[simp, reassoc] theorem incl_structure (b : Bool) :
    incl R b ≫ structureMap R = chartBase R b := by
  cases b
  · exact pushout.inl_desc ..
  · exact pushout.inr_desc ..

instance chartFlat (b : Bool) : Flat (chartBase R b) := by
  apply Flat.SpecMap_iff.mpr
  apply RingHom.flat_algebraMap_iff.mpr
  exact Module.Flat.trans R R[X] _

instance chartFiniteType (b : Bool) : LocallyOfFiniteType (chartBase R b) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.mpr inferInstance)

instance modelFlat : Flat (structureMap R) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (cover R)).mpr
  intro (b : Bool)
  change Flat (incl R b ≫ structureMap R)
  rw [incl_structure]
  infer_instance

instance modelFiniteType : LocallyOfFiniteType (structureMap R) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (cover R)).mpr
  intro (b : Bool)
  change LocallyOfFiniteType (incl R b ≫ structureMap R)
  rw [incl_structure]
  infer_instance

instance : CompactSpace (model R) := by
  let c := cover R
  have : Finite c.I₀ := inferInstanceAs (Finite Bool)
  have (b : c.I₀) : CompactSpace (c.X b) := inferInstanceAs (CompactSpace (aff (Chart R b)))
  exact c.compactSpace

abbrev arithmeticModel := model (𝓞 ℚ)
abbrev f277 := structureMap (𝓞 ℚ)
abbrev rationalBase := smap (algebraMap (𝓞 ℚ) ℚ)
abbrev genericFibre := pullback f277 rationalBase
abbrev genericHom : genericFibre ⟶ aff ℚ := pullback.snd _ _
abbrev genericIncl : genericFibre ⟶ arithmeticModel := pullback.fst _ _

theorem generic_square : IsPullback genericIncl genericHom f277 rationalBase :=
  .of_hasPullback _ _

end Wave11BMY277
end

/-! ## Field fibres and the cartesian affine squares -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem poly_natDegree (R : Type) [CommRing R] [Nontrivial R] (b : Bool) :
    (poly R b).natDegree = 2 := by
  have hd : (C (h (X : R[X])) * X + C (q b X)).degree < 2 :=
    (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
      (degree_C_le.trans_lt (by decide)))
  rw [poly, natDegree_add_eq_left_of_degree_lt (by simpa using hd), natDegree_X_pow]

/-- Eisenstein at x + 1 in every characteristic, including 2 and 277. -/
theorem chart_prime (K : Type) [Field K] (b : Bool) : Prime (poly K b) := by
  let p : K[X] := X + 1
  have hp : Prime p := by simpa [p] using (prime_X_sub_C (-1 : K))
  have hI := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  apply Irreducible.prime
  apply Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {p}) _ hI
    (quadratic_monic K b).isPrimitive (by rw [poly_natDegree]; decide)
  apply (quadratic_monic K b).isEisensteinAt_of_mem_of_notMem hI.ne_top
  · intro n hn
    rw [poly_natDegree] at hn
    interval_cases n
    · cases b <;> simp [poly, Ideal.mem_span_singleton, q, p]
    · simp [poly, Ideal.mem_span_singleton, h, p]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [show (poly K b).coeff 0 = q b X by simp [poly]]
    intro hd
    have div : p ∣ (if b then (X : K[X])^4 else X) := by
      rw [pow_two] at hd
      exact (mul_dvd_mul_iff_right hp.ne_zero).mp hd
    obtain ⟨d, hd⟩ := div
    have eq := congrArg (Polynomial.eval (-1 : K)) hd
    cases b <;> simp [p] at eq

instance chartDomain (K : Type) [Field K] (b : Bool) : IsDomain (Chart K b) :=
  AdjoinRoot.isDomain_of_prime (chart_prime K b)

def coeffMap (b : Bool) (c : R →+* S) : Chart R b →+* Chart S b :=
  point b ((algebraMap S _).comp c) (x S b) (y S b) (relation S b)

@[simp] theorem coeff_x (b : Bool) (c : R →+* S) : coeffMap b c (x R b) = x S b :=
  point_x .. 
@[simp] theorem coeff_y (b : Bool) (c : R →+* S) : coeffMap b c (y R b) = y S b :=
  point_y ..
@[simp] theorem coeff_c (b : Bool) (c : R →+* S) (r : R) :
    coeffMap b c (algebraMap R _ r) = algebraMap S _ (c r) := point_c ..

/-- The affine square is cartesian for an arbitrary change of coefficient ring. -/
theorem chart_cartesian (b : Bool) (c : R →+* S) :
    IsPullback (smap (coeffMap b c)) (chartBase S b) (chartBase R b) (smap c) := by
  apply isPullback_SpecMap_of_isPushout
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (coeff_c b c))⟩, ⟨?_⟩⟩
  apply PushoutCocone.isColimitAux'
  intro t
  let a := t.inl.hom
  let d := t.inr.hom
  have hc (r : R) : a (algebraMap R _ r) = d (c r) := DFunLike.congr_fun (congrArg
    CommRingCat.Hom.hom t.condition) r
  let e : equation b (a (x R b)) (a (y R b)) = 0 := by
    rw [← map_equation, relation, map_zero]
  let l := point b d (a (x R b)) (a (y R b)) e
  refine ⟨CommRingCat.ofHom l, CommRingCat.hom_ext (chart_hom_ext ?_ ?_ ?_),
    CommRingCat.hom_ext (RingHom.ext (fun r => point_c b d _ _ e r)), ?_⟩
  · intro r
    change l (coeffMap b c _) = _
    rw [coeff_c, point_c, hc]
  · change l (coeffMap b c (x R b)) = _
    rw [coeff_x, point_x]
  · change l (coeffMap b c (y R b)) = _
    rw [coeff_y, point_y]
  · intro g h₁ h₂
    apply CommRingCat.hom_ext
    apply chart_hom_ext
    · intro r
      exact (congr($(h₂) r)).trans (point_c b d _ _ e r).symm
    · change g (x S b) = l (x S b)
      have eq := congr($(h₁) (x R b))
      change g (coeffMap b c (x R b)) = a (x R b) at eq
      rw [coeff_x] at eq
      exact eq.trans (point_x b d _ _ e).symm
    · change g (y S b) = l (y S b)
      have eq := congr($(h₁) (y R b))
      change g (coeffMap b c (y R b)) = a (y R b) at eq
      rw [coeff_y] at eq
      exact eq.trans (point_y b d _ _ e).symm

def fibreCover (c : R →+* S) := Scheme.Pullback.openCoverOfLeft (cover R) (structureMap R) (smap c)

def fibreChartIso (c : R →+* S) (b : Bool) :
    aff (Chart S b) ≅ (fibreCover c).X b :=
  (chart_cartesian b c).isoPullback ≪≫
    pullback.congrHom (incl_structure R b).symm rfl

theorem geometric_reduced (R : Type) [CommRing R] : GeometricallyReduced (structureMap R) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let c := algebraMap R K
  apply (IsReduced.iff_of_openCover _ (fibreCover c)).mpr
  intro (b : Bool)
  have : AlgebraicGeometry.IsReduced (aff (Chart K b)) :=
    (affine_isReduced_iff (.of (Chart K b))).mpr (inferInstanceAs (_root_.IsReduced (Chart K b)))
  exact isReduced_of_isOpenImmersion (fibreChartIso c b).inv

end Wave11BMY277
end

/-! ## The Jacobian presentation in the coordinate algebras -/
noncomputable section
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open MvPolynomial
variable {R S : Type} [CommRing R] [CommRing S]

def chart277 {R : Type} [CommRing R] (x y : R) : R :=
  y ^ 2 + (x ^ 3 + x ^ 2 + x + 1) * y + x ^ 2 + x

def chartInfinity {R : Type} [CommRing R] (u v : R) : R :=
  v^2 + (1 + u + u^2 + u^3)*v + u^4 + u^5

private theorem cancel_four {R : Type} [CommRing R] {c z : R} (hz : 2*z = 1) (hc : 4*c = 0) :
    c = 0 := calc
  c = (2*z)^2*c := by rw [hz]; ring
  _ = z^2*(4*c) := by ring
  _ = 0 := by rw [hc, mul_zero]

/-- Integral Jacobian ideal certificate, valid even for test rings with nilpotents. -/
theorem finite_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 22 ∧ y = 101 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chart277 at hf
    let D := x^6 + 2*x^5 + 3*x^4 + 4*x^3 - x^2 - 2*x + 1
    let d := 3*x^5 + 5*x^4 + 6*x^3 + 6*x^2 - x - 1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y + x^3+x^2+x+1)*hy - 4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy - 2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (231*x^4+1312*x^3+1626*x^2+2440*x+1527)*hD +
        (-77*x^5-463*x^4-722*x^3-1234*x^2-1033*x+419)*hd
    let z := -2*x^2-2*x-(x+1)*y^3-(5*x^4+7*x^3+6*x^2+3*x+1)*y^2-
      (6*x^3+7*x^2+4*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+2*x+1)*hx - (x+1)*y^2*hy
    have hp := cancel_four hz h4
    have h22 : x = 22 := by
      dsimp [D, d] at hD hd
      linear_combination (133*x^3+129*x^2+7*x-90)*hD + (48*x^4-27*x^3+97*x^2-23*x-68)*hd -
        (x^9+2*x^8+4*x^7+5*x^6+x^5-2*x^4-4*x^3-x^2+x)*hp
    rw [h22] at hy
    exact ⟨hp, h22, by linear_combination 139*hy-(y+5598)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chart277
    exact ⟨by linear_combination 4106*hp, by linear_combination 546*hp, by linear_combination 41*hp⟩

/-- The other chart has the same reduced singular subscheme in its Laurent overlap. -/
theorem infinity_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chartInfinity x y = 0 ∧ (3*x^2+2*x+1)*y + 4*x^3+5*x^4 = 0 ∧ 2*y+x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 63 ∧ y = 103 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chartInfinity at hf
    let D := x^6-2*x^5-x^4+4*x^3+3*x^2+2*x+1
    let d := 3*x^5-5*x^4-2*x^3+6*x^2+3*x+1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y+x^3+x^2+x+1)*hy-4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy-2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (-2553*x^4+6292*x^3-2998*x^2-3404*x+163)*hD +
        (851*x^5-2381*x^4+942*x^3+2918*x^2+243*x+945)*hd
    let z := -13*x^8-23*x^7-16*x^6-13*x^5-15*x^4-13*x^3-8*x^2-3*x-(x+1)*y^3-
      (5*x^4+7*x^3+6*x^2+3*x+1)*y^2-(15*x^6+23*x^5+18*x^4+14*x^3+10*x^2+5*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+4*x^3+5*x^4)*hx-((x+1)*y^2+(x+1)^5)*hy
    have hp := cancel_four hz h4
    have h63 : x = 63 := by
      dsimp [D, d] at hD hd
      linear_combination (40*x^3+112*x^2+100)*hD+(79*x^4+121*x^3-27*x^2+13*x+114)*hd-
        (x^9-4*x^7+2*x^6+6*x^5+2*x^3+4*x^2+2*x+1)*hp
    rw [h63] at hy
    exact ⟨hp, h63, by linear_combination 139*hy-(y+127499)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chartInfinity
    exact ⟨by linear_combination 3734189*hp, by linear_combination 292435*hp, by linear_combination 918*hp⟩

abbrev Poly₂ (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

def planeRel (R : Type) [CommRing R] (b : Bool) (_ : Fin 1) : Poly₂ R :=
  equation b (X 0) (X 1)

abbrev Plane (R : Type) [CommRing R] (b : Bool) :=
  Poly₂ R ⧸ Ideal.span (Set.range (planeRel R b))

def planeToChart (b : Bool) : Plane R b →ₐ[R] Chart R b :=
  Ideal.Quotient.liftₐ _ (aeval ![x R b, y R b]) (by
    change Ideal.span _ ≤ RingHom.ker _
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change aeval _ (equation b _ _) = 0
    rw [← AlgHom.coe_toRingHom, map_equation]
    simpa using relation R b)

def chartToPlane (b : Bool) : Chart R b →+* Plane R b :=
  let j := Ideal.Quotient.mk (Ideal.span (Set.range (planeRel R b)))
  point b (algebraMap R _) (j (X 0)) (j (X 1)) (by
    rw [← map_equation]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0,rfl⟩))

def planeEquiv (R : Type) [CommRing R] (b : Bool) : Plane R b ≃ₐ[R] Chart R b := by
  let f := planeToChart (R := R) b
  let g : Chart R b →ₐ[R] Plane R b := ⟨chartToPlane b, by intro r; simp [chartToPlane]⟩
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply chart_hom_ext
    · intro r; exact (f.comp g).commutes r
    · change f (chartToPlane b (x R b)) = _
      simp only [chartToPlane, point_x]
      exact aeval_X ..
    · change f (chartToPlane b (y R b)) = _
      simp only [chartToPlane, point_y]
      exact aeval_X ..
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change chartToPlane b (aeval (![x R b, y R b] : Fin 2 → Chart R b) (X 0)) = _
      rw [aeval_X]; change chartToPlane b (x R b) = _; simp [chartToPlane]
    · change chartToPlane b (aeval (![x R b, y R b] : Fin 2 → Chart R b) (X 1)) = _
      rw [aeval_X]; change chartToPlane b (y R b) = _; simp [chartToPlane]

def ham (P : Poly₂ R) : Derivation R (Poly₂ R) (Poly₂ R) :=
  pderiv 1 P • pderiv 0 - pderiv 0 P • pderiv 1

theorem singular_certificate (b : Bool) [Algebra R S] (φ : Poly₂ R →ₐ[R] S)
    (hp : φ (planeRel R b 0) = 0) (hx : φ (pderiv 0 (planeRel R b 0)) = 0)
    (hy : φ (pderiv 1 (planeRel R b 0)) = 0) :
    (277 : S) = 0 ∧ φ (X 0) = (if b then 63 else 22) ∧ φ (X 1) = (if b then 103 else 101) := by
  let z := φ (X 0)
  let w := φ (X 1)
  cases b
  · apply (finite_chart_singular_iff z w).mp ?_
    simp [planeRel, equation, h, q, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      smul_eq_mul] at hp hx hy
    simp only [show φ 2 = 2 from map_ofNat φ.toRingHom 2] at hx hy
    dsimp [z, w, chart277]
    exact ⟨by linear_combination hp, by linear_combination hx, by linear_combination hy⟩
  · apply (infinity_chart_singular_iff z w).mp ?_
    simp [planeRel, equation, h, q, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      smul_eq_mul] at hp hx hy
    simp only [show φ 2 = 2 from map_ofNat φ.toRingHom 2,
      show φ 4 = 4 from map_ofNat φ.toRingHom 4] at hx hy
    dsimp [z, w, chartInfinity]
    exact ⟨by linear_combination hp, by linear_combination hx, by linear_combination hy⟩

/-- A single presentation on the actual target algebra gives both archive predicates. -/
theorem presented_chart_action (b : Bool) [Algebra R S] (e : Plane R b ≃ₐ[R] S) :
    ∃ δ : Derivation R S S, (∀ p : Poly₂ R, δ (e (Ideal.Quotient.mk _ p)) =
      e (Ideal.Quotient.mk _ (ham (planeRel R b 0) p))) ∧
      SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ := by
  classical
  let rel := planeRel R b
  let P := rel 0
  let I := Ideal.span (Set.range rel)
  let j := Ideal.Quotient.mkₐ R I
  let a := e.toAlgHom.comp j
  have hs : Function.Surjective a := e.surjective.comp Ideal.Quotient.mk_surjective
  have hj : j P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0,rfl⟩)
  have ha : a P = 0 := by simp [a, hj]
  have hP : ham P P = 0 := by simp [ham, smul_eq_mul, mul_comm]
  have hh (p : Poly₂ R) (hp : a p = 0) : a (ham P p) = 0 := by
    have hp' : j p = 0 := e.injective (by simpa [a] using hp)
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hp'
    have hi : I = Ideal.span {P} := by
      change Ideal.span (Set.range (fun _ : Fin 1 => P)) = _
      simp
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp (hi ▸ hmem)
    simp [Derivation.leibniz, smul_eq_mul, hP, ha]
  let δ := Derivation.liftOfSurjective (f := a) hs hh
  have acts (p : Poly₂ R) : δ (a p) = a (ham P p) := Derivation.liftOfSurjective_apply _ _ _
  refine ⟨δ, acts, ?_, ?_⟩
  · let pres := (Algebra.Presentation.naive (v := rel)).ofAlgEquiv e
    have hv : aeval pres.val = a := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]; rfl
    refine ⟨1, pres, fun p => ?_⟩
    rw [hv, acts]
    apply congrArg a
    change ham P p = SmoothCurve.jacobianWith rel p
    simp [ham, SmoothCurve.jacobianWith, Matrix.det_fin_two, rel, P, smul_eq_mul, mul_comm]
  · let Q := S ⧸ Ideal.span (Set.range δ)
    let k := Ideal.Quotient.mkₐ R (Ideal.span (Set.range δ))
    let φ := k.comp a
    have vh (p : Poly₂ R) : φ (ham P p) = 0 := by
      change k (a (ham P p)) = 0
      rw [← acts]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a p,rfl⟩)
    have h₀ : φ (pderiv 0 P) = 0 := by
      simpa [ham, pderiv_X, Pi.single_apply, smul_eq_mul] using vh (X 1)
    have h₁ : φ (pderiv 1 P) = 0 := by
      simpa [ham, pderiv_X, Pi.single_apply, smul_eq_mul] using vh (X 0)
    obtain ⟨_,hx,hy⟩ := singular_certificate b φ (by change k (a P) = 0; rw [ha, map_zero]) h₀ h₁
    let ev := aeval (R := R) (![if b then 63 else 22, if b then 103 else 101] : Fin 2 → R)
    let c := Algebra.ofId R Q
    have he : φ = c.comp ev := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> cases b <;> simp_all [ev, c] <;> exact (map_ofNat (algebraMap R Q) _).symm
    apply Algebra.FormallyUnramified.of_surjective c
    intro z
    obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective.comp hs : Function.Surjective φ) z
    exact ⟨ev p, DFunLike.congr_fun he.symm p⟩

theorem presented_chart (b : Bool) [Algebra R S] (e : Plane R b ≃ₐ[R] S) :
    ∃ δ : Derivation R S S, SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ := by
  obtain ⟨δ,_,hd,hn⟩ := presented_chart_action b e
  exact ⟨δ,hd,hn⟩

end Wave11BMY277
end

/-! ## The archive chart on each actual scheme open -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

def coeffEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (b : Bool) :
    Chart R b ≃+* Chart S b :=
  RingEquiv.ofRingHom (coeffMap b e.toRingHom) (coeffMap b e.symm.toRingHom)
    (chart_hom_ext (by intro r; simp) (by simp) (by simp))
    (chart_hom_ext (by intro r; simp) (by simp) (by simp))

private theorem int_base_ext {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* ℤ)
    (f g : A →+* B) : f = g := by
  have h : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := Subsingleton.elim _ _
  ext a
  obtain ⟨n,rfl⟩ := e.symm.surjective a
  exact DFunLike.congr_fun h n

def chartOpen (b : Bool) : arithmeticModel.Opens := (incl (𝓞 ℚ) b) ''ᵁ ⊤

theorem archive_chart (b : Bool) :
    ∃ δ, IsChart f277 (chartOpen b) δ := by
  let U := chartOpen b
  let T := aff (𝓞 ℚ)
  let A := Γ(T, ⊤)
  let B := Γ(arithmeticModel, U)
  have hu : U ≤ f277 ⁻¹ᵁ (⊤ : T.Opens) := by simp
  let : Algebra A B := (f277.appLE ⊤ U hu).hom.toAlgebra
  let e := (Scheme.ΓSpecIso (.of (𝓞 ℚ))).commRingCatIsoToRingEquiv
  let v := ((incl (𝓞 ℚ) b).appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of (Chart (𝓞 ℚ) b))).commRingCatIsoToRingEquiv
  let k : Chart A b ≃+* B := (coeffEquiv e b).trans v.symm
  let l : Chart A b ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := k) fun r =>
    DFunLike.congr_fun (int_base_ext (e.trans Rat.ringOfIntegersEquiv)
      (k.toRingHom.comp (algebraMap A _)) (algebraMap A B)) r
  obtain ⟨d, hd, hn⟩ := presented_chart b ((planeEquiv A b).trans l)
  refine ⟨d, ⊤, hu, ?_, isAffineOpen_top _, d, fun _ => rfl, hd, hn⟩
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

theorem archive_nodes : ∀ z : arithmeticModel, ∃ U δ, z ∈ U ∧ IsChart f277 U δ := by
  intro z
  obtain ⟨b,hb⟩ := charts_cover (𝓞 ℚ) z
  obtain ⟨d,hd⟩ := archive_chart b
  exact ⟨chartOpen b, d, (by rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]; exact hb), hd⟩

end Wave11BMY277
end

/-! ## Geometric integrality of the fibres -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
variable {R K : Type} [CommRing R] [Field K]

private def commonPoint (c : R →+* K) : Loc R false →+* K :=
  let p := point false c (-1) 0 (by simp [equation, h, q])
  IsLocalization.Away.lift (x R false) (g := p) (by simp [p])

private theorem commonPoint_base (c : R →+* K) :
    smap (commonPoint c) ≫ locIn R false ≫ chartBase R false = smap c := by
  simp only [smap, locIn, chartBase, ← Spec.map_comp]
  congr 1
  ext r
  change commonPoint c (algebraMap _ _ (algebraMap R (Chart R false) r)) = _
  rw [commonPoint, IsLocalization.Away.lift_eq, point_c]; rfl

/-- The section on the Laurent overlap with x = -1 and y = 0
    keeps the two integral charts in the same component after every field base change. -/
theorem fibre_common_point (c : R →+* K) :
    ∃ z : ↥(pullback (structureMap R) (smap c)), ∀ b : Bool, z ∈ Set.range ((fibreCover c).f b) := by
  let p := smap (commonPoint c)
  let l := p ≫ locIn R false
  let r := p ≫ toInfinity R
  have hl : l ≫ incl R false ≫ structureMap R = 𝟙 _ ≫ smap c := by
    rw [incl_structure, Category.id_comp]; exact (Category.assoc ..).trans (commonPoint_base c)
  have he : l ≫ incl R false = r ≫ incl R true := by simp only [l, r, Category.assoc, glue_condition]
  have hr : r ≫ incl R true ≫ structureMap R = 𝟙 _ ≫ smap c := by
    rw [← Category.assoc, ← he, Category.assoc, hl]
  let l' := pullback.lift l (𝟙 _) hl
  let r' := pullback.lift r (𝟙 _) hr
  have eq : l' ≫ (fibreCover c).f false = r' ≫ (fibreCover c).f true := by
    apply pullback.hom_ext
    · simpa [fibreCover, cover, l', r', Category.assoc] using he
    · simp [fibreCover, cover, l', r', Category.assoc]
  let z : aff K := IsLocalRing.closedPoint K
  refine ⟨(l' ≫ (fibreCover c).f false) z, ?_⟩
  intro b
  cases b
  · exact ⟨l' z, rfl⟩
  · exact ⟨r' z, congr($(eq.symm) z)⟩

theorem geometric_integral (R : Type) [CommRing R] : GeometricallyIntegral (structureMap R) := by
  let : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e _ => IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let c := algebraMap R K
  let Z := pullback (structureMap R) (smap c)
  let v := fibreCover c
  obtain ⟨z, hz⟩ := fibre_common_point c
  have : Nonempty Z := ⟨z⟩
  have red : AlgebraicGeometry.IsReduced Z :=
    (geometric_reduced R).geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  have hr (b : Bool) : IsPreirreducible (Set.range (v.f b)) := by
    let e := fibreChartIso c b
    have : IsIntegral (aff (Chart K b)) := inferInstanceAs (IsIntegral (Spec (.of (Chart K b))))
    have : IsIntegral (v.X b) := IsIntegral.of_isIso e.hom
    simpa using (PreirreducibleSpace.isPreirreducible_univ (X := v.X b)).image
      (v.f b) (v.f b).continuous.continuousOn
  have : PreirreducibleSpace Z := ⟨IsPreirreducible.of_subset_iUnion
    (U := fun b : Bool => (v.f b).opensRange)
    (fun i j _ => by
      change ¬ Disjoint (v.f i).opensRange (v.f j).opensRange
      rw [← TopologicalSpace.Opens.coe_disjoint]
      exact Set.not_disjoint_iff.mpr ⟨z, hz i, hz j⟩) hr isOpen_univ (by
        intro a _
        obtain ⟨i, y, hy⟩ := v.exists_eq a
        exact Set.mem_iUnion.mpr ⟨i, y, hy⟩)⟩
  have : IrreducibleSpace Z := ⟨⟨z⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end Wave11BMY277
end

/-! ## Smoothness of the rational fibre -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open MvPolynomial Algebra

def presentation (R : Type) [CommRing R] (b : Bool) :=
  (Presentation.naive (v := planeRel R b)).ofAlgEquiv (planeEquiv R b)

def partialPresentation (R : Type) [CommRing R] (b : Bool) (i : Fin 2) :
    PreSubmersivePresentation R (Chart R b) (Fin 2) (Fin 1) where
  __ := presentation R b
  map _ := i
  map_inj := Function.injective_of_subsingleton _

theorem partial_jac (R : Type) [CommRing R] (b : Bool) (i : Fin 2) :
    (partialPresentation R b i).jacobian =
      aeval (presentation R b).val (pderiv i (planeRel R b 0)) := by
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_one,
    PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

theorem jacobians_span (b : Bool) :
    Ideal.span (Set.range fun i => (partialPresentation ℚ b i).jacobian) = ⊤ := by
  let I := Ideal.span (Set.range fun i => (partialPresentation ℚ b i).jacobian)
  by_contra ne
  have : Nontrivial (Chart ℚ b ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ne
  let k := Ideal.Quotient.mkₐ ℚ I
  let a := aeval (R := ℚ) (presentation ℚ b).val
  let φ := k.comp a
  have hp : φ (planeRel ℚ b 0) = 0 := by
    change k (a ((presentation ℚ b).relation 0)) = 0
    rw [show a ((presentation ℚ b).relation 0) = 0 from (presentation ℚ b).aeval_val_relation 0,
      map_zero]
  have zero' (i : Fin 2) : φ (pderiv i (planeRel ℚ b 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, partial_jac ℚ b i⟩)
  have nz := (singular_certificate b φ hp (zero' 0) (zero' 1)).1
  let j := algebraMap ℚ (Chart ℚ b ⧸ I)
  have eq : j 277 = j 0 := (map_ofNat j 277).trans (nz.trans (map_zero j).symm)
  exact (by norm_num : (277 : ℚ) ≠ 0) (j.injective eq)

private theorem localized_smooth (b : Bool) (i : Fin 2) :
    let p := partialPresentation ℚ b i
    let B := Localization.Away p.jacobian
    Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ B := by
  let p := partialPresentation ℚ b i
  let B := Localization.Away p.jacobian
  let q := PreSubmersivePresentation.localizationAway B p.jacobian
  let t : SubmersivePresentation ℚ B (Unit ⊕ Fin 2) (Unit ⊕ Fin 1) :=
    { q.comp p with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit p.jacobian).mul
          (SubmersivePresentation.localizationAway B p.jacobian).jacobian_isUnit }
  exact t.isStandardSmoothOfRelativeDimension (by
    change (q.comp p).dimension = 1
    rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
    simp [Presentation.dimension])

theorem chart_smooth (b : Bool) : SmoothOfRelativeDimension 1 (chartBase ℚ b) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  refine ⟨_, jacobians_span b, ?_⟩
  rintro _ ⟨i,rfl⟩
  let j := (partialPresentation ℚ b i).jacobian
  change ((algebraMap (Chart ℚ b) (Localization.Away j)).comp (algebraMap ℚ (Chart ℚ b))).IsStandardSmoothOfRelativeDimension 1
  rw [← IsScalarTower.algebraMap_eq ℚ (Chart ℚ b) (Localization.Away j)]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr (localized_smooth b i)

theorem generic_smooth : SmoothOfRelativeDimension 1 genericHom := by
  let c := algebraMap (𝓞 ℚ) ℚ
  apply (IsZariskiLocalAtSource.iff_of_openCover (fibreCover c)).mpr
  intro (b : Bool)
  have he : (fibreChartIso c b).hom ≫ (fibreCover c).f b ≫ genericHom = chartBase ℚ b := by
    simp [fibreChartIso, fibreCover, cover, genericHom, f277, rationalBase, c]
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    ((fibreChartIso c b).hom) _).mp
  rw [he]
  exact chart_smooth b

end Wave11BMY277
end

/-! ## The overlap square and extension over valuation rings -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
variable {R V K : Type} [CommRing R] [CommRing V] [Field K]

theorem open_intersection (R : Type) [CommRing R] :
    IsPullback (locIn R false) (toInfinity R) (incl R false) (incl R true) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (glue_condition R).symm
  ext z
  constructor
  · rintro ⟨t, ht⟩
    let F := span (locIn R false) (toInfinity R)
    have hz : colimit.ι F WalkingSpan.left t = colimit.ι F WalkingSpan.right z := ht
    obtain ⟨k, a, d, w, ha, hd⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hz
    change WidePushoutShape.Hom k (some WalkingPair.left) at a
    change WidePushoutShape.Hom k (some WalkingPair.right) at d
    cases k with
    | none =>
      cases a
      cases d
      exact ⟨w,hd⟩
    | some k =>
      cases k
      · cases d
      · cases a
  · rintro ⟨w,rfl⟩
    exact ⟨locIn R false w, congr($(glue_condition R) w)⟩

theorem local_factor [IsLocalRing V] (g : aff V ⟶ model R) :
    ∃ (b : Bool) (p : Chart R b →+* V), smap p ≫ incl R b = g := by
  obtain ⟨b,h⟩ := charts_cover R (g (IsLocalRing.closedPoint V))
  have top : g ⁻¹ᵁ (incl R b).opensRange = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp h
  have hr : Set.range g ⊆ Set.range (incl R b) := by
    rintro _ ⟨z,rfl⟩
    change z ∈ g ⁻¹ᵁ (incl R b).opensRange
    rw [top]; trivial
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (incl R b) g hr)
  refine ⟨b,a.hom,?_⟩
  change Spec.map a ≫ _ = _
  rw [ha, IsOpenImmersion.lift_fac]

theorem across_map (R : Type) [CommRing R] (b : Bool) :
    smap (transition R b) ≫ locIn R (!b) = smap (transitionFrom R b) := by
  rw [smap, locIn, smap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change transition R b (algebraMap _ _ t) = _
  rw [transition, IsLocalization.Away.lift_eq]
  rfl

theorem across_glue (R : Type) [CommRing R] (b : Bool) :
    locIn R b ≫ incl R b = smap (transitionFrom R b) ≫ incl R (!b) := by
  cases b
  · rw [← across_map]
    exact glue_condition R
  · have e := congrArg ((Scheme.Spec.mapIso (overlapEquiv R).toCommRingCatIso.op).inv ≫ ·)
      (glue_condition R)
    change _ = _ at e
    rw [toInfinity, Category.assoc, Iso.inv_hom_id_assoc] at e
    rw [← across_map, Category.assoc]
    exact e.symm

theorem switch_field_chart (b : Bool) (p : Chart R b →+* K) (hx : p (x R b) ≠ 0) :
    ∃ p' : Chart R (!b) →+* K, p' (x R (!b)) = (p (x R b))⁻¹ ∧
      smap p' ≫ incl R (!b) = smap p ≫ incl R b := by
  let l := IsLocalization.Away.lift (S := Loc R b) (x R b) (g := p) (isUnit_iff_ne_zero.mpr hx)
  have hh : l (ix R b) = (p (x R b))⁻¹ := by
    have hh := congrArg l (lx_ix R b)
    change l (algebraMap (Chart R b) _ (x R b) * ix R b) = l 1 at hh
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at hh
    exact eq_inv_of_mul_eq_one_left ((mul_comm ..).trans hh)
  refine ⟨l.comp (transitionFrom R b), ?_, ?_⟩
  · simpa [transitionFrom] using hh
  · change smap ((CommRingCat.ofHom (transitionFrom R b) ≫ CommRingCat.ofHom l).hom) ≫ _ = _
    rw [show smap ((CommRingCat.ofHom (transitionFrom R b) ≫ CommRingCat.ofHom l).hom) =
      smap l ≫ smap (transitionFrom R b) from Spec.map_comp .., Category.assoc, ← across_glue,
      ← Category.assoc]
    congr 1
    rw [locIn, smap, smap, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp (x R b) (isUnit_iff_ne_zero.mpr hx)

private theorem base_unique {X : Scheme.{0}} (f g : X ⟶ aff (𝓞 ℚ)) : f = g := by
  let e := Scheme.Spec.mapIso Rat.ringOfIntegersEquiv.symm.toCommRingCatIso.op
  exact (cancel_mono e.hom).mp (specZIsTerminal.hom_ext _ _)

private theorem base_ring_unique {A : Type} [CommRing A] (f g : 𝓞 ℚ →+* A) : f = g := by
  have h : f.comp Rat.ringOfIntegersEquiv.symm.toRingHom =
      g.comp Rat.ringOfIntegersEquiv.symm.toRingHom := Subsingleton.elim _ _
  ext t
  obtain ⟨n,rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective t
  exact DFunLike.congr_fun h n

section Valuation
variable [IsDomain V] [ValuationRing V] [Algebra V K] [IsFractionRing V K]

private theorem extend_coordinates (b : Bool) (p : Chart (𝓞 ℚ) b →+* K)
    (z : V) (hz : algebraMap V K z = p (x _ b)) :
    ∃ l : Chart (𝓞 ℚ) b →+* V, (algebraMap V K).comp l = p := by
  let w := p (y _ b)
  have rel : equation b (algebraMap V K z) w = 0 := by
    rw [hz]; exact (map_equation ..).symm.trans ((congrArg p (relation _ b)).trans (map_zero p))
  have integ : _root_.IsIntegral V w := by
    refine ⟨X^2 + (C (h z) * X + C (q b z)), monic_X_pow_add ?_, ?_⟩
    · exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
        (degree_C_le.trans_lt (by decide)))
    · cases b <;> simpa [h, q, equation] using rel
  obtain ⟨v,hv⟩ := (isIntegrallyClosed_iff K).mp (inferInstanceAs (IsIntegrallyClosed V)) integ
  let d := (Int.castRingHom V).comp Rat.ringOfIntegersEquiv.toRingHom
  have eq : equation b z v = 0 := (IsFractionRing.injective V K) (by
    rw [map_equation, map_zero, hv]; exact rel)
  let l := point b d z v eq
  refine ⟨l, chart_hom_ext ?_ ?_ ?_⟩
  · exact DFunLike.congr_fun (base_ring_unique (((algebraMap V K).comp l).comp (algebraMap _ _))
      (p.comp (algebraMap _ _)))
  · simpa [l] using hz
  · simpa [l, w] using hv

theorem valuative_exists (s : ValuativeCommSq f277) : s.commSq.HasLift := by
  obtain ⟨b,p,hp⟩ := local_factor s.i₁
  have close (j : Bool) (t : Chart (𝓞 ℚ) j →+* s.K) (e : smap t ≫ incl _ j = s.i₁)
      (v : s.R) (hv : algebraMap s.R s.K v = t (x _ j)) : s.commSq.HasLift := by
    obtain ⟨l,hl⟩ := extend_coordinates j t v hv
    refine ⟨⟨⟨smap l ≫ incl _ j, ?_, base_unique _ _⟩⟩⟩
    rw [← e, ← Category.assoc]
    congr 1
    rw [smap, ← Spec.map_comp]
    exact congrArg (fun d => smap d) hl
  obtain ⟨v,hv | hv⟩ := (ValuationRing.integers s.R s.K).eq_algebraMap_or_inv_eq_algebraMap (p (x _ b))
  · exact close b p hp v hv.symm
  · by_cases hx : p (x _ b) = 0
    · exact close b p hp 0 (by simp [hx])
    · obtain ⟨p',ht,he⟩ := switch_field_chart b p hx
      exact close (!b) p' (he.trans hp) v (hv.symm.trans ht.symm)

end Valuation
end Wave11BMY277
end

/-! ## Uniqueness of valuative lifts and properness -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

private theorem smap_comp' {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (f : B →+* D) (g : A →+* B) : smap f ≫ smap g = smap (f.comp g) := (Spec.map_comp ..).symm

private theorem smap_inj {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B}
    (e : smap f = smap g) : f = g := congrArg CommRingCat.Hom.hom (Spec.map_injective e)

variable {R V K : Type} [CommRing R] [CommRing V] [Field K]
  [Algebra V K] [IsFractionRing V K]

private theorem same_chart (b : Bool) (p q : Chart R b →+* V)
    (h : smap (algebraMap V K) ≫ smap p ≫ incl R b =
         smap (algebraMap V K) ≫ smap q ≫ incl R b) : smap p ≫ incl R b = smap q ≫ incl R b := by
  rw [← Category.assoc, ← Category.assoc, cancel_mono, smap_comp', smap_comp'] at h
  have eq := smap_inj h
  have : p = q := RingHom.ext fun t => IsFractionRing.injective V K (DFunLike.congr_fun eq t)
  rw [this]

private theorem mixed_charts (p : Chart R false →+* V) (q : Chart R true →+* V)
    (h : smap (algebraMap V K) ≫ smap p ≫ incl R false =
         smap (algebraMap V K) ≫ smap q ≫ incl R true) :
    smap p ≫ incl R false = smap q ≫ incl R true := by
  let j := algebraMap V K
  let u := smap j ≫ smap p
  let v := smap j ≫ smap q
  have eq : u ≫ incl R false = v ≫ incl R true :=
    (Category.assoc ..).trans (h.trans (Category.assoc ..).symm)
  let pb := open_intersection R
  obtain ⟨a,ha⟩ := Spec.map_surjective (pb.lift u v eq)
  let l := a.hom
  have e₀ : smap l ≫ locIn R false = u := by change Spec.map a ≫ _ = _; rw [ha, pb.lift_fst]
  have e₁ : smap l ≫ smap (transitionFrom R false) = v := by
    change Spec.map a ≫ _ = _
    have e : toInfinity R = smap (transitionFrom R false) := across_map R false
    rw [← e, ha, pb.lift_snd]
  have el := smap_inj ((smap_comp' l (algebraMap _ _)).symm.trans (e₀.trans (smap_comp' j p)))
  have er := smap_inj ((smap_comp' l (transitionFrom R false)).symm.trans (e₁.trans (smap_comp' j q)))
  have hl : l (lx R false) = j (p (x R false)) := DFunLike.congr_fun el (x R false)
  have hr : l (ix R false) = j (q (x R true)) := by
    have eq := DFunLike.congr_fun er (x R true)
    change l (transitionFrom R false (x R (!false))) = _ at eq
    rw [transitionFrom, point_x] at eq
    exact eq
  have inv : p (x R false) * q (x R true) = 1 := (IsFractionRing.injective V K) (by
    change j _ = j _
    rw [map_mul, map_one, ← hl, ← hr, ← map_mul, lx_ix, map_one])
  have hp : IsUnit (p (x R false)) := .of_mul_eq_one _ inv
  let l' := IsLocalization.Away.lift (S := Loc R false) (x R false) (g := p) hp
  let q' := l'.comp (transitionFrom R false)
  have ep : smap q' ≫ incl R true = smap p ≫ incl R false := by
    rw [show smap q' = smap l' ≫ smap (transitionFrom R false) from (smap_comp' ..).symm,
      Category.assoc]
    change smap l' ≫ smap (transitionFrom R false) ≫ incl R (!false) = _
    have e : smap l' ≫ locIn R false = smap p :=
      (smap_comp' l' (algebraMap _ _)).trans
        (congrArg smap (IsLocalization.Away.lift_comp (x R false) hp))
    exact (congrArg (smap l' ≫ ·) (across_glue R false).symm).trans
      (((Category.assoc ..).symm).trans (congrArg (· ≫ incl R false) e))
  have h' : smap j ≫ smap q' ≫ incl R true = smap j ≫ smap q ≫ incl R true :=
    (congrArg (smap j ≫ ·) ep).trans h
  exact ep.symm.trans (same_chart (K := K) true q' q h')

theorem arithmetic_proper : IsProper f277 := by
  have : IsLocallyNoetherian arithmeticModel := LocallyOfFiniteType.isLocallyNoetherian f277
  apply IsProper.of_valuativeCriterion
  refine ValuativeCriterion.iff.mpr ⟨valuative_exists, ?_⟩
  intro s
  constructor
  intro l m
  apply CommSq.LiftStruct.ext
  obtain ⟨b,p,hp⟩ := local_factor l.l
  obtain ⟨d,q,hq⟩ := local_factor m.l
  have eq := l.fac_left.trans m.fac_left.symm
  rw [← hp, ← hq] at eq ⊢
  cases b <;> cases d
  · exact same_chart false p q eq
  · exact mixed_charts p q eq
  · exact (mixed_charts q p eq.symm).symm
  · exact same_chart true p q eq

end Wave11BMY277
end

/-! ## Basic opens on the two displayed charts -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

/-- The affine coordinate in the section ring used by the archive's basic-open predicate. -/
def chartCoordinate (b : Bool) : Γ(arithmeticModel, chartOpen b) :=
  ((incl (𝓞 ℚ) b).appIso ⊤).inv ((Scheme.ΓSpecIso (.of (Chart (𝓞 ℚ) b))).inv (x _ b))

private theorem preimage_other (b : Bool) :
    incl (𝓞 ℚ) b ⁻¹ᵁ chartOpen (!b) = (locIn (𝓞 ℚ) b).opensRange := by
  let R := 𝓞 ℚ
  have e : Set.range (toInfinity R) = Set.range (locIn R true) := by
    change Set.range (fun z => locIn R true
      ((Scheme.Spec.mapIso (overlapEquiv R).toCommRingCatIso.op).hom z)) = _
    let e := Scheme.Spec.mapIso (overlapEquiv R).toCommRingCatIso.op
    ext t
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨e.hom z,rfl⟩
    · rintro ⟨z,rfl⟩; exact ⟨e.inv z, congrArg (locIn R true) (congr($(e.inv_hom_id) z))⟩
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]
  apply TopologicalSpace.Opens.ext
  cases b
  · change (incl R false) ⁻¹' Set.range (incl R true) = Set.range (locIn R false)
    simpa only [Set.preimage_univ, Set.image_univ] using
      (Scheme.image_preimage_eq_of_isPullback (open_intersection R).flip Set.univ).symm
  · change (incl R true) ⁻¹' Set.range (incl R false) = Set.range (locIn R true)
    have hr := (Scheme.image_preimage_eq_of_isPullback (open_intersection R) Set.univ).symm
    simp only [Set.preimage_univ, Set.image_univ] at hr
    exact hr.trans e

/-- On either opposite chart the other chart is cut out by inverting its coordinate. -/
theorem opposite_basicOpen (b : Bool) :
    chartOpen b ⊓ chartOpen (!b) = arithmeticModel.basicOpen (chartCoordinate b) := by
  let j := incl (𝓞 ℚ) b
  change chartOpen b ⊓ chartOpen (!b) = arithmeticModel.basicOpen
    ((j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (x _ b)))
  have hl : (locIn (𝓞 ℚ) b).opensRange = PrimeSpectrum.basicOpen (x (𝓞 ℚ) b) :=
    Scheme.Hom.opensRange_localizationAway (R := .of _) _
  rw [← Scheme.image_basicOpen, basicOpen_eq_of_affine, ← hl]
  change chartOpen b ⊓ chartOpen (!b) = j ''ᵁ (locIn (𝓞 ℚ) b).opensRange
  rw [← preimage_other, Scheme.Hom.image_preimage_eq_opensRange_inf]
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]

theorem same_basicOpen (b : Bool) :
    chartOpen b ⊓ chartOpen b = arithmeticModel.basicOpen (1 : Γ(arithmeticModel, chartOpen b)) := by
  rw [inf_idem, Scheme.basicOpen_one]

end Wave11BMY277
end

/-! ## The concrete archive model -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped TensorProduct

def curve277 : SmoothCurve ℚ where
  X := genericFibre
  hom := genericHom
  smooth := generic_smooth
  proper := by
    have := arithmetic_proper
    exact inferInstanceAs (IsProper (pullback.snd f277 rationalBase))
  integral := by
    have := geometric_integral (𝓞 ℚ)
    exact inferInstanceAs (GeometricallyIntegral (pullback.snd f277 rationalBase))

theorem generic_embedding : IsPreimmersion genericIncl := by
  have : IsPreimmersion rationalBase :=
    IsPreimmersion.of_isLocalization (R := 𝓞 ℚ) (nonZeroDivisors (𝓞 ℚ)) (S := ℚ)
  infer_instance

/-- All five fields, for the archived curve structure and the concrete arithmetic map. -/
theorem isModel277 : IsModel curve277 f277 genericIncl where
  fibre := generic_square
  proper := arithmetic_proper
  flat := modelFlat _
  reduced := geometric_reduced _
  nodes := archive_nodes

end Wave11BMY277
end

/-! ## The polynomial coefficients on the two actual Laurent charts -/
noncomputable section
namespace Wave11BMY277
open Polynomial
open scoped LaurentPolynomial
variable {R : Type} [CommRing R]

private theorem laurent_nat (p : R[X]) (n : ℕ) : p.toLaurent.coeff n = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private theorem laurent_neg (p : R[X]) (n : ℤ) (hn : n < 0) : p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg a)) hn

/-- A Laurent coefficient matched across the inversion cannot have degree above its twist. -/
private theorem matched_coeff_zero (p r : R[X]) (d : ℤ)
    (eq : p.toLaurent = -(LaurentPolynomial.T d * LaurentPolynomial.invert r.toLaurent))
    (n : ℕ) (hn : d < (n : ℤ)) : p.coeff n = 0 := by
  rw [← laurent_nat, eq]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, LaurentPolynomial.invert_apply]
  rw [laurent_neg _ _ (by omega), neg_zero]

abbrev LaurentCoord (R : Type) [CommRing R] := R[T;T⁻¹]
private abbrev Z (R : Type) [CommRing R] : LaurentCoord R := LaurentPolynomial.T 1
private abbrev QL (R : Type) [CommRing R] :=
  QuadraticAlgebra (LaurentCoord R) (-q false (Z R)) (-h (Z R))

private abbrev embedL (R : Type) [CommRing R] := algebraMap (LaurentCoord R) (QL R)
private abbrev rootL (R : Type) [CommRing R] : QL R := QuadraticAlgebra.omega

private def chartL (R : Type) [CommRing R] : Chart R false →+* QL R :=
  point false ((embedL R).comp LaurentPolynomial.C) (embedL R (Z R)) (rootL R) (by
    have e := QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (R := LaurentCoord R) (a := -q false (Z R)) (b := -h (Z R))
    change rootL R * rootL R = embedL R _ + embedL R _ * rootL R at e
    simpa [equation, h, q, sq, map_neg, add_assoc] using
      (show equation false (embedL R (Z R)) (rootL R) = 0 by
        simp only [equation, sq, e, h, q, Bool.false_eq_true, ite_false, map_neg, map_add,
          map_mul, map_one]
        ring))

private def onLaurent (R : Type) [CommRing R] : Loc R false →+* QL R :=
  IsLocalization.Away.lift (x R false) (g := chartL R) (by
    rw [chartL, point_x]
    exact (LaurentPolynomial.isUnit_T 1).map (embedL R))

private theorem on_lx (R : Type) [CommRing R] :
    onLaurent R (lx R false) = embedL R (LaurentPolynomial.T 1) := by
  rw [lx, onLaurent, IsLocalization.Away.lift_eq, chartL, point_x]

private theorem on_ix (R : Type) [CommRing R] :
    onLaurent R (ix R false) = embedL R (LaurentPolynomial.T (-1)) := by
  have e := congrArg (onLaurent R) (lx_ix R false)
  rw [map_mul, on_lx, map_one] at e
  have f : embedL R (LaurentPolynomial.T 1) * embedL R (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  grind

private theorem on_ly (R : Type) [CommRing R] :
    onLaurent R (ly R false) = rootL R := by
  rw [ly, onLaurent, IsLocalization.Away.lift_eq, chartL, point_y]

def normal (b : Bool) (a c : R[X]) : Chart R b :=
  AdjoinRoot.of _ a + AdjoinRoot.of _ c * y R b

/-- Every section on either affine has a length-two polynomial normal form. -/
theorem exists_normal (b : Bool) [Nontrivial R] (v : Chart R b) :
    ∃ a c : R[X], v = normal b a c := by
  let pb := AdjoinRoot.powerBasis' (quadratic_monic R b)
  let e : Fin pb.dim ≃ Fin 2 := finCongr (poly_natDegree R b)
  let B := pb.basis.reindex e
  refine ⟨B.repr v 0, B.repr v 1, ?_⟩
  have eq := (B.sum_repr v).symm
  rw [Fin.sum_univ_two] at eq
  have hb (i : Fin 2) : B i = y R b ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]; rfl
  rw [hb, hb] at eq
  simpa [normal, Algebra.smul_def] using eq

private theorem eval_normal {S : Type} [CommRing S] (b : Bool) (l : Chart R b →+* S)
    (j : R →+* S) (hc : ∀ r, l (algebraMap R _ r) = j r) (a c : R[X]) :
    l (normal b a c) = a.eval₂ j (l (x R b)) + c.eval₂ j (l (x R b)) * l (y R b) := by
  have eq : l.comp (AdjoinRoot.of (poly R b)) = eval₂RingHom j (l (x R b)) :=
    Polynomial.ringHom_ext (fun t => (hc t).trans (by simp)) (by simp [x])
  simp only [normal, map_add, map_mul]
  rw [show l (AdjoinRoot.of _ a) = _ from DFunLike.congr_fun eq a,
    show l (AdjoinRoot.of _ c) = _ from DFunLike.congr_fun eq c]
  rfl

private theorem eval_laurent (b : Bool) (p : R[X]) :
    let e := if b then LaurentPolynomial.invert.toRingEquiv else RingEquiv.refl (LaurentCoord R)
    p.eval₂ ((embedL R).comp LaurentPolynomial.C) (embedL R (e (Z R))) =
      embedL R (e p.toLaurent) := by
  let e := if b then LaurentPolynomial.invert.toRingEquiv else RingEquiv.refl (LaurentCoord R)
  have he : eval₂RingHom ((embedL R).comp LaurentPolynomial.C) (embedL R (e (Z R))) =
      (embedL R).comp (e.toRingHom.comp Polynomial.toLaurent) := by
    apply Polynomial.ringHom_ext
    · intro c; cases b <;> simp [e]
    · cases b <;> simp [e]
  exact DFunLike.congr_fun he p


/-- Compatibility of the two local coefficients for the degree-one dualising transition. -/
def Matched (s : Chart R false) (t : Chart R true) : Prop :=
  algebraMap _ (Loc R false) s =
    -lx R false * transition R false (algebraMap _ (Loc R true) t)

private theorem finite_eval (a c : R[X]) :
    onLaurent R (algebraMap _ (Loc R false) (normal false a c)) =
      embedL R a.toLaurent + embedL R c.toLaurent * rootL R := by
  let l := (onLaurent R).comp (algebraMap (Chart R false) (Loc R false))
  have hc (r : R) : l (algebraMap R _ r) = (embedL R).comp LaurentPolynomial.C r := by
    change onLaurent R (algebraMap _ _ _) = _
    rw [onLaurent, IsLocalization.Away.lift_eq, chartL, point_c]
  change l _ = _
  rw [eval_normal false l _ hc]
  change a.eval₂ _ (onLaurent R (lx R false)) + c.eval₂ _ (onLaurent R (lx R false)) *
    onLaurent R (ly R false) = _
  rw [on_lx, on_ly]
  exact congrArg₂ (· + ·) (eval_laurent false a)
    (congrArg (· * rootL R) (eval_laurent false c))

private theorem infinity_eval (d e : R[X]) :
    onLaurent R (transition R false (algebraMap _ (Loc R true) (normal true d e))) =
      embedL R (LaurentPolynomial.invert d.toLaurent) +
        embedL R (LaurentPolynomial.invert e.toLaurent) *
          (embedL R (LaurentPolynomial.T (-3)) * rootL R) := by
  let l := (onLaurent R).comp ((transition R false).comp (algebraMap (Chart R true) (Loc R true)))
  have hc (r : R) : l (algebraMap R _ r) = (embedL R).comp LaurentPolynomial.C r := by
    change onLaurent R (transition R false (algebraMap (Chart R true) (Loc R true) _)) = _
    have e : transition R false (algebraMap (Chart R true) (Loc R true) (algebraMap R _ r)) =
        algebraMap (Chart R false) (Loc R false) (algebraMap R _ r) := transition_c R false r
    rw [e, onLaurent, IsLocalization.Away.lift_eq, chartL, point_c]
  change l _ = _
  rw [eval_normal true l _ hc]
  change d.eval₂ _ (onLaurent R (transition R false (lx R true))) +
    e.eval₂ _ (onLaurent R (transition R false (lx R true))) *
      onLaurent R (transition R false (ly R true)) = _
  have ex : transition R false (lx R true) = ix R false := transition_lx R false
  have ey : transition R false (ly R true) = ix R false ^ 3 * ly R false := transition_ly R false
  rw [ex, ey, map_mul, map_pow, on_ix, on_ly]
  have en (p : R[X]) : p.eval₂ ((embedL R).comp LaurentPolynomial.C)
      (embedL R (LaurentPolynomial.T (-1))) = embedL R (LaurentPolynomial.invert p.toLaurent) := by
    have he := eval_laurent true p
    change p.eval₂ _ (embedL R (LaurentPolynomial.invert (LaurentPolynomial.T 1))) =
      embedL R (LaurentPolynomial.invert p.toLaurent) at he
    rwa [LaurentPolynomial.invert_T] at he
  rw [en, en, ← map_pow, LaurentPolynomial.T_pow]
  rfl

private theorem laurent_matched (a c d e : R[X]) (hm : Matched (normal false a c) (normal true d e)) :
    a.toLaurent = -(LaurentPolynomial.T 1 * LaurentPolynomial.invert d.toLaurent) ∧
    c.toLaurent = -(LaurentPolynomial.T (-2) * LaurentPolynomial.invert e.toLaurent) := by
  have eq := congrArg (onLaurent R) hm
  rw [map_mul, map_neg, on_lx, finite_eval, infinity_eval] at eq
  have re := congrArg QuadraticAlgebra.re eq
  have im := congrArg QuadraticAlgebra.im eq
  simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, rootL, embedL] at re im
  exact ⟨re.trans (congrArg Neg.neg (mul_comm ..)), im.trans (congrArg Neg.neg (mul_comm ..))⟩



private theorem swapped (p r : R[X]) (d : ℤ)
    (eq : p.toLaurent = -(LaurentPolynomial.T d * LaurentPolynomial.invert r.toLaurent)) :
    r.toLaurent = -(LaurentPolynomial.T d * LaurentPolynomial.invert p.toLaurent) := by
  rw [eq, map_neg, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.involutive_invert,
    mul_neg, neg_neg, ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel]
  simp

private def lin (a b : R) : R[X] := C a + C b * X

private theorem lin_of_matched (p r : R[X])
    (eq : p.toLaurent = -(LaurentPolynomial.T 1 * LaurentPolynomial.invert r.toLaurent)) :
    p = lin (p.coeff 0) (p.coeff 1) := by
  ext n
  match n with
  | 0 => simp [lin]
  | 1 => simp [lin]
  | n+2 =>
    have ep := matched_coeff_zero p r 1 eq (n+2) (by omega)
    simpa [lin, coeff_C, coeff_X] using ep

private theorem matched_constants (p r : R[X])
    (eq : p.toLaurent = -(LaurentPolynomial.T 1 * LaurentPolynomial.invert r.toLaurent)) :
    r.coeff 0 = -p.coeff 1 ∧ r.coeff 1 = -p.coeff 0 := by
  have at_n (n : ℕ) : p.coeff n = -r.toLaurent.coeff (1 - n) := by
    rw [← laurent_nat, eq]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul, LaurentPolynomial.invert_apply]
    congr 2; omega
  have h0 := at_n 0
  have h1 := at_n 1
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, sub_self] at h0 h1
  rw [show r.toLaurent.coeff (1 : ℤ) = r.coeff 1 from laurent_nat r 1] at h0
  rw [show r.toLaurent.coeff (0 : ℤ) = r.coeff 0 from laurent_nat r 0] at h1
  exact ⟨by simpa using congrArg Neg.neg h1.symm, by simpa using congrArg Neg.neg h0.symm⟩

def linearCoefficient (b : Bool) (a c : R) : Chart R b :=
  algebraMap R _ a + algebraMap R _ c * x R b

private theorem normal_lin (b : Bool) (a c : R) :
    normal b (lin a c) 0 = linearCoefficient b a c := by
  simp [normal, lin, linearCoefficient, x]; rfl

theorem matched_linear (a c : R) :
    Matched (linearCoefficient false a c) (linearCoefficient true (-c) (-a)) := by
  have ex : transition R false (lx R true) = ix R false := transition_lx R false
  have ec (r : R) : transition R false (algebraMap (Chart R true) (Loc R true) (algebraMap R _ r)) =
      algebraMap (Chart R false) (Loc R false) (algebraMap R _ r) := transition_c R false r
  simp only [Matched, linearCoefficient, map_add, map_mul, map_neg]
  change _ = -lx R false * (_ + _ * transition R false (lx R true))
  rw [ec, ec, ex]
  change _ + _ * lx R false = _
  grind [lx_ix R false]

theorem matched_iff [Nontrivial R] (s : Chart R false) (t : Chart R true) :
    Matched s t ↔ ∃ a c : R, s = linearCoefficient false a c ∧
      t = linearCoefficient true (-c) (-a) := by
  constructor
  · obtain ⟨p,q,rfl⟩ := exists_normal false s
    obtain ⟨r,v,rfl⟩ := exists_normal true t
    intro hm
    obtain ⟨hp,hq⟩ := laurent_matched _ _ _ _ hm
    have zero_of_neg (a b : R[X])
        (e : a.toLaurent = -(LaurentPolynomial.T (-2) * LaurentPolynomial.invert b.toLaurent)) :
        a = 0 := Polynomial.ext fun n => by simpa using matched_coeff_zero a b (-2) e n (by omega)
    have hd := matched_constants _ _ hp
    refine ⟨p.coeff 0, p.coeff 1, ?_, ?_⟩
    · rw [zero_of_neg _ _ hq, congrArg (fun v => normal false v 0) (lin_of_matched p r hp)]
      exact normal_lin ..
    · rw [zero_of_neg _ _ (swapped _ _ _ hq), lin_of_matched r p (swapped _ _ _ hp),
        hd.1, hd.2, normal_lin]
  · rintro ⟨a,c,rfl,rfl⟩
    exact matched_linear a c

end Wave11BMY277
end

/-! ## Regularity at every stalk and affine descent -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic
variable {k K A B : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing B]

private abbrev reg (k : Type) [Field k] {K A : Type} [Field K] [Algebra k K] [CommRing A]
    (j : A →+* K) := SmoothCurve.formsOn k (j.range : Set K)

private theorem regular_term (j : A →+* K) (a u : A) :
    j a • D k K (j u) ∈ reg k j := Submodule.subset_span ⟨_, ⟨a,rfl⟩, _, ⟨u,rfl⟩, rfl⟩

theorem regular_smul (j : A →+* K) (a : A) {w : Ω[K⁄k]} (hw : w ∈ reg k j) :
    j a • w ∈ reg k j := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_,⟨c,rfl⟩,_,⟨u,rfl⟩,rfl⟩ := hz
    simpa only [smul_smul, map_mul] using (regular_term (k := k) j (a*c) u)
  | zero => simp
  | add x y _ _ hx hy => simpa only [smul_add] using (reg k j).add_mem hx hy
  | smul c x _ hx =>
    rw [smul_comm]
    exact (reg k j).smul_mem c hx

private def denominators (j : A →+* K) (w : Ω[K⁄k]) : Ideal A where
  carrier := {a | j a • w ∈ reg k j}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; simpa [map_add, add_smul] using (reg k j).add_mem ha hb
  smul_mem' := by
    intro a b hb
    change j (a*b) • w ∈ reg k j
    rw [map_mul, mul_smul]
    exact regular_smul j a hb

private def afterLocalization (k : Type) [Field k] [Algebra k K] (j : A →+* K) (S : Submonoid A) :
    Submodule k Ω[K⁄k] where
  carrier := {w | ∃ s : S, j s • w ∈ reg k j}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro v w ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s*t, ?_⟩
    change j ((s:A)*(t:A)) • (v+w) ∈ _
    rw [map_mul, smul_add, mul_comm (j (s:A)), mul_smul, mul_smul, smul_comm (j (t:A)) (j (s:A)) w]
    exact (reg k j).add_mem (regular_smul j _ hs) (regular_smul j _ ht)
  smul_mem' := by
    rintro r w ⟨s,hs⟩
    refine ⟨s, ?_⟩
    rw [smul_comm (j s) r w]
    exact (reg k j).smul_mem r hs

private theorem localization_clears (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (j : A →+* K) (l : B →+* K) (hc : ∀ a, l (algebraMap A B a) = j a) :
    reg k l ≤ afterLocalization k j S := by
  apply Submodule.span_le.mpr
  rintro w ⟨_,⟨c,rfl⟩,_,⟨u,rfl⟩,rfl⟩
  obtain ⟨p,q,s,hp,hq⟩ := IsLocalization.surj₂ S B c u
  have hp' := congrArg l hp
  have hq' := congrArg l hq
  simp only [map_mul,hc] at hp' hq'
  have hd : j s ≠ 0 := (by simpa only [← hc] using
    ((IsLocalization.map_units B s).map l).ne_zero : j s ≠ 0)
  have eqc := (eq_div_iff hd).mpr hp'
  have equ := (eq_div_iff hd).mpr hq'
  refine ⟨s^3, ?_⟩
  have id : j (↑(s^3) : A) • (l c • D k K (l u)) =
      j (p*s) • D k K (j q) - j (p*q) • D k K (j s) := by
    rw [eqc, equ, Derivation.leibniz_div]
    simp only [SubmonoidClass.coe_pow, map_pow, smul_sub, smul_smul, map_mul]
    congr 1 <;> congr 1 <;> field_simp
  rw [id]
  exact (reg k j).sub_mem (regular_term j (p*s) q) (regular_term j (p*q) s)

/-- The archive's intersection over stalks on a nonempty affine equals the forms made
    from its section ring. Denominators are cleared before using a maximal ideal. -/
theorem affine_forms_iff (C : SmoothCurve k) (U : C.X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (w : Ω[C.field⁄k]) :
    w ∈ SmoothCurve.formsOn k (C.X.germToFunctionField U).hom.range ↔
    ∀ (p : C.X) (_ : p ∈ U), w ∈ SmoothCurve.formsOn k (SmoothCurve.localRing p) := by
  let j := (C.X.germToFunctionField U).hom
  constructor
  · intro hw p hp
    apply Submodule.span_mono (s := {w | ∃ c ∈ j.range, ∃ u ∈ j.range, w = c • D k C.field u}) _ hw
    rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    have hm (a : Γ(C.X,U)) : j a ∈ SmoothCurve.localRing p :=
      ⟨C.X.presheaf.germ U p hp a, C.X.algebraMap_germ_eq_germToFunctionField hp a⟩
    exact ⟨_,hm a,_,hm b,rfl⟩
  · intro hall
    let I := denominators j w
    suffices eq : I = ⊤ by
      have h1 : (1 : Γ(C.X,U)) ∈ I := eq ▸ Submodule.mem_top
      simpa only [map_one, one_smul] using (show j 1 • w ∈ reg k j from h1)
    by_contra hn
    obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hn
    let t : PrimeSpectrum Γ(C.X,U) := ⟨P,hP.isPrime⟩
    let p := hU.fromSpec t
    have hp : p ∈ U := (hU.isoSpec.inv t).2
    let : P.IsPrime := hP.isPrime
    let : Algebra Γ(C.X,U) (C.X.presheaf.stalk p) :=
      TopCat.Presheaf.algebra_section_stalk C.X.presheaf ⟨p,hp⟩
    let : IsLocalization.AtPrime (C.X.presheaf.stalk p) P := hU.isLocalization_stalk' t hp
    have he (a : Γ(C.X,U)) : algebraMap (C.X.presheaf.stalk p) C.field
        (algebraMap Γ(C.X,U) (C.X.presheaf.stalk p) a) = j a :=
      C.X.algebraMap_germ_eq_germToFunctionField hp a
    obtain ⟨s,hs⟩ := localization_clears (k := k) P.primeCompl j
      (algebraMap (C.X.presheaf.stalk p) C.field) he (hall p hp)
    exact s.2 (hIP (show (s : Γ(C.X,U)) ∈ I from hs))

end Wave11BMY277
end

/-! ## Rational sections of the generic fibre -/
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic

abbrev rationalCoefficients := algebraMap (𝓞 ℚ) ℚ

def rationalChart (b : Bool) : aff (Chart ℚ b) ⟶ curve277.X :=
  (fibreChartIso rationalCoefficients b).hom ≫ (fibreCover rationalCoefficients).f b

instance (b : Bool) : IsOpenImmersion (rationalChart b) := by unfold rationalChart; infer_instance

@[reassoc] theorem rationalChart_fst (b : Bool) :
    rationalChart b ≫ genericIncl = smap (coeffMap b rationalCoefficients) ≫ incl (𝓞 ℚ) b := by
  simp [rationalChart, fibreChartIso, fibreCover, cover, genericIncl, f277, rationalBase]

def rationalOpen (b : Bool) : curve277.X.Opens := rationalChart b ''ᵁ ⊤

instance (b : Bool) : Nonempty (rationalOpen b) := by
  rw [rationalOpen, Scheme.Hom.image_top_eq_opensRange]
  let z : aff (Chart ℚ b) := ⟨⊥, inferInstance⟩
  exact ⟨_, Set.mem_range_self z⟩

theorem rational_affine (b : Bool) : IsAffineOpen (rationalOpen b) := by
  rw [rationalOpen, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

theorem rational_cover (z : curve277.X) : ∃ b : Bool, z ∈ rationalOpen b := by
  obtain ⟨b,p,hp⟩ := (fibreCover rationalCoefficients).exists_eq z
  change Bool at b
  refine ⟨b, ?_⟩
  rw [rationalOpen, Scheme.Hom.image_top_eq_opensRange]
  refine ⟨(fibreChartIso rationalCoefficients b).inv p, ?_⟩
  change ((fibreChartIso rationalCoefficients b).inv ≫ (fibreChartIso rationalCoefficients b).hom ≫ (fibreCover rationalCoefficients).f b) p = _
  rw [Iso.inv_hom_id_assoc]; exact hp

def rationalSections (b : Bool) : Γ(curve277.X, rationalOpen b) ≅ CommRingCat.of (Chart ℚ b) :=
  (rationalChart b).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

def coordinateMap (b : Bool) : Chart ℚ b →+* curve277.field :=
  ((rationalSections b).inv ≫ curve277.X.germToFunctionField (rationalOpen b)).hom

theorem coordinateMap_injective (b : Bool) : Function.Injective (coordinateMap b) :=
  (curve277.X.germToFunctionField_injective _).comp (rationalSections b).commRingCatIsoToRingEquiv.symm.injective

theorem chart_fraction_field (b : Bool) :
    letI := (coordinateMap b).toAlgebra
    IsFractionRing (Chart ℚ b) curve277.field := by
  let := (coordinateMap b).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen curve277.X (rationalOpen b) (rational_affine b)
  exact IsFractionRing.of_ringEquiv_left (rationalSections b).commRingCatIsoToRingEquiv.symm
    (fun _ => rfl)

theorem forms_on_charts (w : Ω[curve277.field⁄ℚ]) :
    w ∈ curve277.forms ↔ ∀ b, w ∈ SmoothCurve.formsOn ℚ ((coordinateMap b).range : Set curve277.field) := by
  have hr (b : Bool) : (coordinateMap b).range =
      (curve277.X.germToFunctionField (rationalOpen b)).hom.range := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨(rationalSections b).inv a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(rationalSections b).hom a,
        congrArg (curve277.X.germToFunctionField _) (congr($( (rationalSections b).hom_inv_id ) a))⟩
  simp_rw [hr, affine_forms_iff curve277 _ (rational_affine _) w]
  change w ∈ ⨅ p : curve277.X, _ ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · exact fun h _ p _ => h p
  · intro h p
    obtain ⟨b,hp⟩ := rational_cover p
    exact h b p hp


theorem sections_spec {X : Scheme.{0}} {S : CommRingCat.{0}} (f : Spec S ⟶ X)
    [IsOpenImmersion f] (hu : IsAffineOpen (f ''ᵁ ⊤)) :
    Spec.map ((f.appIso ⊤ ≪≫ Scheme.ΓSpecIso S).hom) ≫ hu.fromSpec = f := by
  rw [Iso.trans_hom, Spec.map_comp, Category.assoc, Scheme.Hom.appIso_hom',
    IsAffineOpen.SpecMap_appLE_fromSpec _ hu (isAffineOpen_top _), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec]
  change (Scheme.Spec.mapIso (Scheme.ΓSpecIso S).op).hom ≫
    (Scheme.Spec.mapIso (Scheme.ΓSpecIso S).op).inv ≫ f = f
  simp

theorem spec_coordinateMap (b : Bool) :
    smap (coordinateMap b) ≫ rationalChart b = curve277.X.fromSpecStalk (genericPoint curve277.X) := by
  let f := rationalChart b
  let U := rationalOpen b
  let S := CommRingCat.of (Chart ℚ b)
  let hu := rational_affine b
  have he : Spec.map (rationalSections b).hom ≫ hu.fromSpec = f := sections_spec f hu
  change Spec.map ((rationalSections b).inv ≫ _) ≫ f = _
  rw [Spec.map_comp, ← he, Category.assoc, ← Category.assoc (Spec.map (rationalSections b).inv),
    ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  exact hu.fromSpecStalk_eq_fromSpecStalk _

end Wave11BMY277
end

/-! ## The common Laurent ring inside the function field -/
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic




private theorem overlap_point {R K : Type} [CommRing R] [Field K] (p : (b : Bool) → Chart R b →+* K)
    (e : smap (p false) ≫ incl R false = smap (p true) ≫ incl R true) :
    ∃ v : Loc R false →+* K, v.comp (algebraMap (Chart R false) (Loc R false)) = p false ∧
      v.comp (transitionFrom R false) = p true := by
  let sq := open_intersection R
  let t := sq.lift (smap (p false)) (smap (p true)) e
  obtain ⟨v,hv⟩ := Spec.map_surjective t
  refine ⟨v.hom, ?_, ?_⟩
  · have E : Spec.map (CommRingCat.ofHom (algebraMap (Chart R false) (Loc R false)) ≫ v) =
        smap (p false) := by rw [Spec.map_comp, hv]; exact sq.lift_fst ..
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective E)
  · have E : Spec.map (CommRingCat.ofHom (transitionFrom R false) ≫ v) = smap (p true) := by
      rw [Spec.map_comp, hv]
      change t ≫ smap (transitionFrom R false) = _
      rw [← across_map]
      exact sq.lift_snd ..
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective E)

theorem coordinateMap_over (b : Bool) :
    smap ((coordinateMap b).comp (coeffMap b rationalCoefficients)) ≫ incl (𝓞 ℚ) b =
      curve277.X.fromSpecStalk (genericPoint curve277.X) ≫ genericIncl := by
  let v := smap (coordinateMap b)
  let j := smap (coeffMap b rationalCoefficients)
  have e : smap ((coordinateMap b).comp (coeffMap b rationalCoefficients)) = v ≫ j :=
    Spec.map_comp (CommRingCat.ofHom (coeffMap b rationalCoefficients)) (CommRingCat.ofHom (coordinateMap b))
  exact (congrArg (· ≫ incl (𝓞 ℚ) b) e).trans <| (Category.assoc v j _).trans <|
    (congrArg (v ≫ ·) (rationalChart_fst b).symm).trans <| (Category.assoc v _ _).symm.trans <|
      congrArg (· ≫ genericIncl) (spec_coordinateMap b)

theorem generic_transition : ∃ l : Loc ℚ false →+* curve277.field,
    Function.Injective l ∧ l.comp (algebraMap (Chart ℚ false) (Loc ℚ false)) = coordinateMap false ∧
    l.comp (transitionFrom ℚ false) = coordinateMap true := by
  let R := 𝓞 ℚ
  let p (b : Bool) := (coordinateMap b).comp (coeffMap b rationalCoefficients)
  obtain ⟨v,ef,ei⟩ := overlap_point p ((coordinateMap_over false).trans (coordinateMap_over true).symm)
  have hx : v (lx R false) = coordinateMap false (x ℚ false) := by
    exact (DFunLike.congr_fun ef (x R false)).trans (congrArg (coordinateMap false) (coeff_x false rationalCoefficients))
  have hy : v (ly R false) = coordinateMap false (y ℚ false) := by
    exact (DFunLike.congr_fun ef (y R false)).trans (congrArg (coordinateMap false) (coeff_y false rationalCoefficients))
  have hu : v (ix R false) = coordinateMap true (x ℚ true) := by
    exact (congrArg v (point_x ..).symm).trans
      ((DFunLike.congr_fun ei (x R true)).trans (congrArg (coordinateMap true) (coeff_x true rationalCoefficients)))
  have hvy : v (ix R false) ^ 3 * coordinateMap false (y ℚ false) = coordinateMap true (y ℚ true) := by
    rw [← hy, ← map_pow, ← map_mul]
    exact (congrArg v (point_y ..).symm).trans
      ((DFunLike.congr_fun ei (y R true)).trans (congrArg (coordinateMap true) (coeff_y true rationalCoefficients)))
  have eunit := congrArg v (lx_ix R false)
  rw [map_mul, map_one, hx, hu] at eunit
  let j := coordinateMap false
  let l := IsLocalization.Away.lift (S := Loc ℚ false) (x ℚ false) (g := j)
    (IsUnit.of_mul_eq_one _ eunit)
  have h0 (a : Chart ℚ false) : l (algebraMap _ (Loc ℚ false) a) = j a := IsLocalization.Away.lift_eq ..
  have hi : l (ix ℚ false) = coordinateMap true (x ℚ true) := by
    have h := congrArg l (lx_ix ℚ false)
    rw [map_mul, map_one, show l (lx ℚ false) = j (x ℚ false) from h0 _] at h
    exact mul_left_cancel₀ (IsUnit.of_mul_eq_one _ eunit).ne_zero (h.trans eunit.symm)
  refine ⟨l, IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (x ℚ false)) (Loc ℚ false) l ?_,
    RingHom.ext h0, chart_hom_ext ?_ ?_ ?_⟩
  · intro a ha
    have az := (coordinateMap_injective false) (((h0 a).symm.trans ha).trans (map_zero j).symm)
    rw [az, map_zero]
  · intro r
    exact DFunLike.congr_fun (Subsingleton.elim
      ((l.comp (transitionFrom ℚ false)).comp (algebraMap ℚ _)) ((coordinateMap true).comp (algebraMap ℚ _))) r
  · exact (congrArg l (show transitionFrom ℚ false (x ℚ true) = ix ℚ false from point_x ..)).trans hi
  · change l (transitionFrom ℚ false (y ℚ true)) = coordinateMap true (y ℚ true)
    rw [show transitionFrom ℚ false (y ℚ true) = ix ℚ false ^ 3 * ly ℚ false from point_y ..,
      map_mul, map_pow, hi, ← hu, show l (ly ℚ false) = coordinateMap false (y ℚ false) from h0 _]
    exact hvy

end Wave11BMY277
end

/-! ## Differential generators over the rational affine rings -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic
variable {K : Type} [Field K] [Algebra ℚ K]

def fx {R : Type} [CommRing R] (b : Bool) (z w : R) : R :=
  ((z^2+1)+(z+1)*(2*z))*w + (if b then 4*z^3*(z+1)+z^4 else 2*z+1)

def fy {R : Type} [CommRing R] (z w : R) : R := 2*w + h z

private theorem pjac (b : Bool) (i : Fin 2) :
    (partialPresentation ℚ b i).jacobian =
      (![fx b (x ℚ b) (y ℚ b), fy (x ℚ b) (y ℚ b)] : Fin 2 → _) i := by
  rw [partial_jac]
  have hv : (presentation ℚ b).val = (![x ℚ b,y ℚ b] : Fin 2 → _) := by
    funext i
    change (MvPolynomial.aeval (![x ℚ b,y ℚ b] : Fin 2 → _) (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  rw [hv]
  fin_cases i <;> cases b <;>
    simp [planeRel, equation, h, q, fx, fy, Derivation.leibniz, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X, smul_eq_mul] <;> ring

private theorem jac_bezout (b : Bool) :
    ∃ a c : Chart ℚ b, a*fx b (x ℚ b) (y ℚ b) + c*fy (x ℚ b) (y ℚ b) = 1 := by
  apply Ideal.mem_span_pair.mp
  have he := jacobians_span b
  have hs : Set.range (fun i => (partialPresentation ℚ b i).jacobian) =
      {fx b (x ℚ b) (y ℚ b),fy (x ℚ b) (y ℚ b)} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; change (partialPresentation ℚ b i).jacobian ∈ _; rw [pjac]; fin_cases i <;> simp
    · rintro (rfl|hz)
      · exact ⟨0,pjac b 0⟩
      · obtain rfl : z = fy (x ℚ b) (y ℚ b) := hz
        exact ⟨1,pjac b 1⟩
  rw [hs] at he
  rw [he]; trivial

theorem fy_nonzero (b : Bool) : fy (x ℚ b) (y ℚ b) ≠ 0 := by
  let e := point b (RingHom.id ℚ) 0 0 (by cases b <;> simp [equation, h, q])
  intro hz
  have h := congrArg e hz
  simp [fy, Wave11BMY277.h, e] at h

def localForm (b : Bool) (j : Chart ℚ b →+* K) : Ω[K⁄ℚ] :=
  (j (fy (x ℚ b) (y ℚ b)))⁻¹ • D ℚ K (j (x ℚ b))

private theorem implicit_differential (b : Bool) (z w : K) (hz : equation b z w = 0) :
    fx b z w • D ℚ K z + fy z w • D ℚ K w = 0 := by
  have eq := congrArg (D ℚ K) hz
  cases b <;> simp [equation, h, q, fx, fy, Derivation.leibniz, Derivation.leibniz_pow,
    add_smul, smul_add, smul_smul] at eq ⊢ <;> linear_combination (norm := module) eq

theorem local_derivatives (b : Bool) (j : Chart ℚ b →+* K) (hj : Function.Injective j) :
    D ℚ K (j (x ℚ b)) = j (fy (x ℚ b) (y ℚ b)) • localForm b j ∧
    D ℚ K (j (y ℚ b)) = -j (fx b (x ℚ b) (y ℚ b)) • localForm b j := by
  have he : equation b (j (x ℚ b)) (j (y ℚ b)) = 0 := by rw [← map_equation, relation, map_zero]
  have hd := implicit_differential b _ _ he
  have hfx : j (fx b (x ℚ b) (y ℚ b)) = fx b (j (x ℚ b)) (j (y ℚ b)) := by cases b <;> simp [fx, map_ofNat]
  have hfy : j (fy (x ℚ b) (y ℚ b)) = fy (j (x ℚ b)) (j (y ℚ b)) := by simp [fy,h,map_ofNat]
  rw [← hfx, ← hfy] at hd
  have nz : j (fy (x ℚ b) (y ℚ b)) ≠ 0 := (map_ne_zero_iff j hj).mpr (fy_nonzero b)
  constructor
  · simp [localForm, smul_smul, nz]
  · have he := eq_neg_of_add_eq_zero_right hd
    calc
      _ = (j (fy (x ℚ b) (y ℚ b)))⁻¹ • (j (fy (x ℚ b) (y ℚ b)) • D ℚ K (j (y ℚ b))) := by
        simp [smul_smul, nz]
      _ = _ := by rw [he]; simp [localForm, smul_smul, mul_comm]

theorem chart_diff_multiple (b : Bool) (j : Chart ℚ b →+* K) (hj : Function.Injective j)
    (s : Chart ℚ b) : ∃ a : Chart ℚ b, D ℚ K (j s) = j a • localForm b j := by
  let a := MvPolynomial.aeval (R := ℚ) (![x ℚ b, y ℚ b] : Fin 2 → _)
  have surj : Function.Surjective a := (planeEquiv ℚ b).surjective.comp (Ideal.Quotient.mk_surjective)
  obtain ⟨p,rfl⟩ := surj s
  have hd := local_derivatives b j hj
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,?_⟩
    simp only [a, MvPolynomial.aeval_C, j.map_rat_algebraMap, Derivation.map_algebraMap, map_zero, zero_smul]
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v, by simp only [map_add,hu,hv,add_smul]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    have hv : ∃ v, D ℚ K (j (a (MvPolynomial.X i))) = j v • localForm b j := by
      fin_cases i
      · exact ⟨_,by simpa [a] using hd.1⟩
      · exact ⟨-fx b (x ℚ b) (y ℚ b),by simpa [a] using hd.2⟩
    obtain ⟨v,hv⟩ := hv
    refine ⟨a p*v+a (MvPolynomial.X i)*u,?_⟩
    simp only [map_add,map_mul,Derivation.leibniz,hu,hv,smul_smul,add_smul]

theorem chart_forms_iff (b : Bool) (j : Chart ℚ b →+* K) (hj : Function.Injective j) (w : Ω[K⁄ℚ]) :
    w ∈ SmoothCurve.formsOn ℚ (j.range : Set K) ↔ ∃ a, w = j a • localForm b j := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_,⟨c,rfl⟩,_,⟨u,rfl⟩,rfl⟩ := hz
      obtain ⟨a,ha⟩ := chart_diff_multiple b j hj u
      exact ⟨c*a, by rw [ha,smul_smul,map_mul]⟩
    | zero => exact ⟨0,by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨u,rfl⟩ := hp; obtain ⟨v,rfl⟩ := hq
      exact ⟨u+v,by rw [map_add,add_smul]⟩
    | smul r p _ hp =>
      obtain ⟨u,rfl⟩ := hp
      exact ⟨algebraMap ℚ _ r*u,by rw [map_mul, j.map_rat_algebraMap, mul_smul, algebraMap_smul]⟩
  · rintro ⟨a,rfl⟩
    apply regular_smul
    obtain ⟨c,d,he⟩ := jac_bezout b
    have hd := local_derivatives b j hj
    have id : localForm b j = j d • D ℚ K (j (x ℚ b)) - j c • D ℚ K (j (y ℚ b)) := by
      rw [hd.1,hd.2,smul_smul,smul_smul,mul_neg,neg_smul,sub_neg_eq_add,← add_smul,
        ← map_mul,← map_mul,add_comm,← map_add,he,map_one,one_smul]
    rw [id]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_,⟨d,rfl⟩,_,⟨_,rfl⟩,rfl⟩)
      (Submodule.subset_span ⟨_,⟨c,rfl⟩,_,⟨_,rfl⟩,rfl⟩)

theorem localForm_ne_zero (b : Bool) (j : Chart ℚ b →+* K) (hj : Function.Injective j)
    (frac : letI := j.toAlgebra; IsFractionRing (Chart ℚ b) K) : localForm b j ≠ 0 := by
  let A := Chart ℚ b
  let : Algebra A K := j.toAlgebra
  have : IsScalarTower ℚ A K := IsScalarTower.of_algebraMap_eq fun r => (j.map_rat_algebraMap r).symm
  have : IsFractionRing A K := frac
  have : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  obtain ⟨δ,hδ,_,_⟩ := presented_chart_action b (planeEquiv ℚ b)
  have hx : δ (x ℚ b) = fy (x ℚ b) (y ℚ b) := by
    have hd := hδ (MvPolynomial.X 0)
    change δ (MvPolynomial.aeval (![x ℚ b,y ℚ b] : Fin 2 → _) (MvPolynomial.X 0)) =
      MvPolynomial.aeval _ (ham (planeRel ℚ b 0) (MvPolynomial.X 0)) at hd
    cases b <;> simpa [ham,planeRel,equation,h,q,fy,Derivation.leibniz,Derivation.leibniz_pow,
      MvPolynomial.pderiv_X,Pi.single_apply,smul_eq_mul] using hd
  let T := ((Algebra.linearMap A K).comp δ.liftKaehlerDifferential).liftBaseChange K
  let Q := tensorKaehlerEquivOfFormallyEtale ℚ A K
  have detects : T (Q.symm (D ℚ K (j (x ℚ b)))) = j (fy (x ℚ b) (y ℚ b)) := by
    change T (Q.symm (D ℚ K (algebraMap A K _))) = _
    dsimp only [Q,T]
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
      one_smul, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D, hx]
    rfl
  intro hzero
  rw [(local_derivatives b j hj).1, hzero, smul_zero, map_zero, map_zero] at detects
  exact fy_nonzero b (hj (detects.symm.trans (map_zero j).symm))

end Wave11BMY277
end

/-! ## The archive genus of the concrete smooth curve -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic
open Polynomial
abbrev rationalForm (b : Bool) := localForm b (coordinateMap b)
abbrev rationalX (b : Bool) := coordinateMap b (x ℚ b)
abbrev rationalY (b : Bool) := coordinateMap b (y ℚ b)

theorem rationalForm_nonzero (b : Bool) : rationalForm b ≠ 0 :=
  localForm_ne_zero b _ (coordinateMap_injective b) (chart_fraction_field b)

theorem transition_values :
    rationalX false ≠ 0 ∧ rationalX true = (rationalX false)⁻¹ ∧
    rationalY true = (rationalX false)⁻¹ ^ 3 * rationalY false := by
  obtain ⟨l,_,h0,h1⟩ := generic_transition
  have ex : l (lx ℚ false) = rationalX false := DFunLike.congr_fun h0 _
  have ey : l (ly ℚ false) = rationalY false := DFunLike.congr_fun h0 _
  have eu : l (ix ℚ false) = rationalX true :=
    (congrArg l (point_x ..).symm).trans (DFunLike.congr_fun h1 (x ℚ true))
  have ev : l (ix ℚ false ^ 3 * ly ℚ false) = rationalY true :=
    (congrArg l (point_y ..).symm).trans (DFunLike.congr_fun h1 (y ℚ true))
  have un := congrArg l (lx_ix ℚ false)
  rw [map_mul,map_one,ex,eu] at un
  have inv : rationalX true = (rationalX false)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm ..).trans un)
  rw [map_mul,map_pow,ey,eu,inv] at ev
  exact ⟨left_ne_zero_of_mul_eq_one un,inv,ev.symm⟩

theorem rationalForm_transition : rationalForm true = -(rationalX false) • rationalForm false := by
  obtain ⟨hx,hu,hv⟩ := transition_values
  have loc (b : Bool) : rationalForm b = (2*rationalY b+h (rationalX b))⁻¹ • D ℚ _ (rationalX b) := by
    simp only [rationalForm,localForm,fy,map_add,map_mul,h,map_pow,map_one,map_ofNat,rationalX,rationalY]
  rw [loc,loc,hu,hv,Derivation.leibniz_inv,smul_smul,smul_smul]
  congr 1
  have eq : 2 * ((rationalX false)⁻¹ ^ 3 * rationalY false) + h (rationalX false)⁻¹ =
      (2 * rationalY false + h (rationalX false)) / rationalX false ^ 3 := by unfold h; field_simp; ring
  rw [eq]
  by_cases hz : 2 * rationalY false + h (rationalX false) = 0
  · simp [hz]
  · field_simp

theorem differential_matches (s : Chart ℚ false) (t : Chart ℚ true) :
    Matched s t ↔ coordinateMap false s • rationalForm false = coordinateMap true t • rationalForm true := by
  obtain ⟨l,hi,h0,h1⟩ := generic_transition
  have e (t : Chart ℚ true) :
      l (transition ℚ false (algebraMap (Chart ℚ true) (Loc ℚ true) t)) = coordinateMap true t := by
    have e (b : Bool) (a : Chart ℚ (!b)) : transition ℚ b (algebraMap _ (Loc ℚ (!b)) a) =
        transitionFrom ℚ b a := IsLocalization.Away.lift_eq ..
    exact (congrArg l (e false t)).trans (DFunLike.congr_fun h1 t)
  rw [Matched, ← hi.eq_iff, map_mul, map_neg, show l (lx ℚ false) = rationalX false from
    DFunLike.congr_fun h0 _, e, show l (algebraMap (Chart ℚ false) (Loc ℚ false) s) = _ from
      DFunLike.congr_fun h0 s, rationalForm_transition,smul_smul,
    (smul_left_injective _ (rationalForm_nonzero false)).eq_iff, mul_comm]

def regularPair : (ℚ × ℚ) →ₗ[ℚ] Ω[curve277.field⁄ℚ] where
  toFun p := coordinateMap false (linearCoefficient false p.1 p.2) • rationalForm false
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add,linearCoefficient,map_add,map_mul,add_smul,add_mul]; module
  map_smul' r p := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,linearCoefficient,map_add,map_mul,
      RingHom.map_rat_algebraMap,RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul curve277.field r]
    simp only [smul_smul]
    congr 1
    ring

theorem regularPair_injective : Function.Injective regularPair := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,c⟩ h
  change coordinateMap false (linearCoefficient false a c) • rationalForm false = 0 at h
  have ez := (smul_eq_zero.mp h).resolve_right (rationalForm_nonzero false)
  have hc := (coordinateMap_injective false) (ez.trans (map_zero _).symm)
  have hd : 0 < (poly ℚ false).degree := by
    rw [Polynomial.degree_eq_natDegree (quadratic_monic ℚ false).ne_zero,poly_natDegree]; decide
  have pzero : (C a+C c*X : ℚ[X]) = 0 := by
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (quadratic_monic ℚ false) hd
    rw [map_add,map_mul,map_zero]
    exact hc
  have e0 := congrArg (fun p : ℚ[X] => p.coeff 0) pzero
  have e1 := congrArg (fun p : ℚ[X] => p.coeff 1) pzero
  exact Prod.ext (by simpa using e0) (by simpa using e1)

theorem forms_eq_range : curve277.forms = regularPair.range := by
  ext w
  have ew : w ∈ curve277.forms ↔
      ∀ b : Bool, ∃ a, w = coordinateMap b a • rationalForm b := by
    rw [forms_on_charts]
    exact forall_congr' fun b => chart_forms_iff _ _ (coordinateMap_injective b) w
  rw [ew]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h false
    obtain ⟨t,ht⟩ := h true
    obtain ⟨a,c,rfl,_⟩ := (matched_iff s t).mp ((differential_matches s t).mpr (hs.symm.trans ht))
    exact ⟨(a,c),hs.symm⟩
  · rintro ⟨⟨a,c⟩,rfl⟩ b
    cases b
    · exact ⟨linearCoefficient false a c,rfl⟩
    · exact ⟨linearCoefficient true (-c) (-a), (differential_matches _ _).mp (matched_linear a c)⟩

/-- The actual archive genus, computed from all stalks of the actual generic fibre. -/
theorem genus277 : curve277.genus = 2 := by
  change finrank ℚ curve277.forms = 2
  rw [forms_eq_range, LinearMap.finrank_range_of_inj regularPair_injective,
    Module.finrank_prod, Module.finrank_self]

end Wave11BMY277
end

/-! ## Restriction from each integral chart to the generic field -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

def integralSections (b : Bool) : Γ(arithmeticModel, chartOpen b) ≅ CommRingCat.of (Chart (𝓞 ℚ) b) :=
  (incl (𝓞 ℚ) b).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

theorem integral_affine (b : Bool) : IsAffineOpen (chartOpen b) := by
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange _

theorem generic_mem_integral (b : Bool) : genericPoint curve277.X ∈ genericIncl ⁻¹ᵁ chartOpen b := by
  change genericIncl (genericPoint curve277.X) ∈ chartOpen b
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange]
  let t := IsLocalRing.closedPoint curve277.field
  have he := congr($(coordinateMap_over b) t)
  change incl (𝓞 ℚ) b _ = genericIncl (curve277.X.fromSpecStalk (genericPoint curve277.X) t) at he
  rw [show curve277.X.fromSpecStalk (genericPoint curve277.X) t = genericPoint curve277.X from
    Scheme.fromSpecStalk_closedPoint] at he
  exact ⟨_,he⟩

private theorem spec_restriction {k : Type} [Field k] (C : SmoothCurve k) {X : Scheme}
    (i : C.X ⟶ X) (U : X.Opens) (hu : IsAffineOpen U) (hg : genericPoint C.X ∈ i ⁻¹ᵁ U) :
    smap (restrict C i U hg) ≫ hu.fromSpec = C.X.fromSpecStalk (genericPoint C.X) ≫ i := by
  change Spec.map (i.app U ≫ C.X.presheaf.germ _ _ hg) ≫ _ = _
  rw [← Scheme.Hom.germ_stalkMap, Spec.map_comp, Category.assoc]
  rw [show Spec.map (X.presheaf.germ U _ hg) ≫ hu.fromSpec = _ from hu.fromSpecStalk_eq_fromSpecStalk hg,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem integral_restriction (b : Bool) :
    (restrict curve277 genericIncl (chartOpen b) (generic_mem_integral b)).comp
      (integralSections b).commRingCatIsoToRingEquiv.symm.toRingHom =
      (coordinateMap b).comp (coeffMap b rationalCoefficients) := by
  let U := chartOpen b
  let j := restrict curve277 genericIncl U (generic_mem_integral b)
  let e := integralSections b
  let a := (coordinateMap b).comp (coeffMap b rationalCoefficients)
  let hu := integral_affine b
  have he : Spec.map e.hom ≫ hu.fromSpec = incl (𝓞 ℚ) b := sections_spec _ hu
  have eq : smap (j.comp e.commRingCatIsoToRingEquiv.symm.toRingHom) ≫ incl (𝓞 ℚ) b =
      smap a ≫ incl (𝓞 ℚ) b := by
    change Spec.map (e.inv ≫ CommRingCat.ofHom j) ≫ _ = _
    rw [Spec.map_comp, ← he, Category.assoc, ← Category.assoc (Spec.map e.inv),
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp, he]
    exact (spec_restriction curve277 genericIncl _ hu _).trans (coordinateMap_over b).symm
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (incl (𝓞 ℚ) b)).mp eq))

end Wave11BMY277
end

/-! ## The two integral archive generators -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open MvPolynomial

private def planeValue {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {b : Bool}
    (e : Plane A b ≃ₐ[A] B) (i : Fin 2) : B := e (Ideal.Quotient.mk _ (X i))

private theorem plane_generates {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Field K] [Algebra ℚ K] (b : Bool) (e : Plane A b ≃ₐ[A] B) (j : B →+* K) (θ : Ω[K⁄ℚ])
    (hc : ∀ a : A, D ℚ K (j (algebraMap A B a)) = 0)
    (hx : D ℚ K (j (planeValue e 0)) = j (fy (planeValue e 0) (planeValue e 1)) • θ)
    (hy : D ℚ K (j (planeValue e 1)) = -j (fx b (planeValue e 0) (planeValue e 1)) • θ) :
    ∃ δ : Derivation A B B, SmoothCurve.IsDualising δ ∧ SmoothCurve.IsNodal δ ∧
      ∀ a, D ℚ K (j a) = j (δ a) • θ := by
  obtain ⟨δ,hδ,hd,hn⟩ := presented_chart_action b e
  let a := e.toAlgHom.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range (planeRel A b))))
  have acts (p : Poly₂ A) : δ (a p) = a (ham (planeRel A b 0) p) := hδ p
  have dx : δ (a (X 0)) = fy (a (X 0)) (a (X 1)) := by
    rw [acts]
    cases b <;> simp [ham,planeRel,equation,h,q,fy,Derivation.leibniz,Derivation.leibniz_pow,
      pderiv_X,smul_eq_mul,map_ofNat]
  have dy : δ (a (X 1)) = -fx b (a (X 0)) (a (X 1)) := by
    rw [acts]
    cases b <;> simp [ham,planeRel,equation,h,q,fx,Derivation.leibniz,Derivation.leibniz_pow,
      pderiv_X,smul_eq_mul,map_ofNat] <;> ring
  refine ⟨δ,hd,hn,?_⟩
  intro w
  obtain ⟨p,rfl⟩ := (e.surjective.comp Ideal.Quotient.mk_surjective : Function.Surjective a) w
  change D ℚ K (j (a p)) = j (δ (a p)) • θ
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show a (C r) = algebraMap A B r from a.commutes r, hc, Derivation.map_algebraMap,
      map_zero,zero_smul]
  | add p q hp hq => simp only [map_add,hp,hq,add_smul]
  | mul_X p i hp =>
    have hv : D ℚ K (j (a (X i))) = j (δ (a (X i))) • θ := by
      fin_cases i
      · change D ℚ K (j (a (X 0))) = j (δ (a (X 0))) • θ
        rw [dx]; exact hx
      · change D ℚ K (j (a (X 1))) = j (δ (a (X 1))) • θ
        rw [dy,map_neg]; exact hy
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hp,hv,smul_smul,add_smul]

/-- Each displayed form satisfies the archive's literal generator predicate on its integral chart. -/
theorem integral_generator (b : Bool) : IsGenerator curve277 f277 genericIncl (chartOpen b)
    (generic_mem_integral b) (rationalForm b) := by
  let U := chartOpen b
  let T := aff (𝓞 ℚ)
  let A := Γ(T, ⊤)
  let B := Γ(arithmeticModel, U)
  have hu : U ≤ f277 ⁻¹ᵁ (⊤ : T.Opens) := by simp
  let : Algebra A B := (f277.appLE ⊤ U hu).hom.toAlgebra
  let base := (Scheme.ΓSpecIso (.of (𝓞 ℚ))).commRingCatIsoToRingEquiv
  let r := (integralSections b).commRingCatIsoToRingEquiv
  let k := (coeffEquiv base b).trans r.symm
  let z := base.trans Rat.ringOfIntegersEquiv
  let l : Chart A b ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := k) fun t => by
    have he : (k.toRingHom.comp (algebraMap A _)).comp z.symm.toRingHom =
        (algebraMap A B).comp z.symm.toRingHom := Subsingleton.elim _ _
    obtain ⟨u,rfl⟩ := z.symm.surjective t
    exact DFunLike.congr_fun he u
  let e := (planeEquiv A b).trans l
  let j := restrict curve277 genericIncl U (generic_mem_integral b)
  have re (t : Chart (𝓞 ℚ) b) :
      j (r.symm t) = coordinateMap b (coeffMap b rationalCoefficients t) :=
    DFunLike.congr_fun (integral_restriction b) t
  have jx : j (planeValue e 0) = rationalX b := by
    have ex : planeValue e 0 = r.symm (x (𝓞 ℚ) b) := by
      change r.symm (coeffMap b base.toRingHom
        (aeval (![x A b,y A b] : Fin 2 → Chart A b) (X 0))) = _
      rw [aeval_X]; exact congrArg r.symm (coeff_x b base.toRingHom)
    rw [ex,re,coeff_x]
  have jy : j (planeValue e 1) = rationalY b := by
    have ey : planeValue e 1 = r.symm (y (𝓞 ℚ) b) := by
      change r.symm (coeffMap b base.toRingHom
        (aeval (![x A b,y A b] : Fin 2 → Chart A b) (X 1))) = _
      rw [aeval_X]; exact congrArg r.symm (coeff_y b base.toRingHom)
    rw [ey,re,coeff_y]
  have hc (a : A) : D ℚ curve277.field (j (algebraMap A B a)) = 0 := by
    obtain ⟨n,rfl⟩ := z.symm.surjective a
    rw [show z.symm n = (n : A) from map_intCast z.symm n, map_intCast, map_intCast,
      Derivation.map_intCast]
  have hh := local_derivatives b (coordinateMap b) (coordinateMap_injective b)
  have hfx : j (fx b (planeValue e 0) (planeValue e 1)) =
      coordinateMap b (fx b (x ℚ b) (y ℚ b)) := by
    cases b <;> simp only [fx,map_add,map_mul,map_pow,map_one,map_ofNat,jx,jy,rationalX,rationalY,
      Bool.false_eq_true,ite_false,ite_true]
  have hfy : j (fy (planeValue e 0) (planeValue e 1)) =
      coordinateMap b (fy (x ℚ b) (y ℚ b)) := by
    simp only [fy,h,map_add,map_mul,map_pow,map_one,map_ofNat,jx,jy,rationalX,rationalY]
  obtain ⟨δ,hd,hn,acts⟩ := plane_generates b e j (rationalForm b) hc
    (by rw [jx,hfy]; exact hh.1) (by rw [jy,hfx]; exact hh.2)
  exact ⟨δ,⟨⊤,hu,integral_affine b,isAffineOpen_top _,δ,fun _ => rfl,hd,hn⟩,acts⟩

end Wave11BMY277
end

/-! ## The degree-one tensor and its two affine nonvanishing loci -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped TensorProduct

abbrev genericIn (U : arithmeticModel.Opens) := genericPoint curve277.X ∈ genericIncl ⁻¹ᵁ U
abbrev res {U : arithmeticModel.Opens} (h : genericIn U) := restrict curve277 genericIncl U h

theorem restrict_injective {U : arithmeticModel.Opens} (h : genericIn U) : Function.Injective (res h) := by
  have : IsDominant rationalBase := by
    constructor
    change DenseRange (PrimeSpectrum.comap rationalCoefficients)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ ℚ)]
    exact bot_le
  have : IsSchemeTheoreticallyDominant rationalBase := .of_isDominant _
  have := genericIncl.app_injective U
  exact (germ_injective_of_isIntegral curve277.X _ h).comp this

theorem res_le {U V : arithmeticModel.Opens} (i : V ≤ U) (hg : genericIn V)
    (a : Γ(arithmeticModel,U)) :
    res hg (arithmeticModel.presheaf.map i.hom.op a) = res (i hg) a := by
  change curve277.X.presheaf.germ _ _ hg (genericIncl.app V (arithmeticModel.presheaf.map i.hom.op a)) = _
  have e := congr($(genericIncl.naturality i.hom.op) a)
  change genericIncl.app V (arithmeticModel.presheaf.map i.hom.op a) =
    curve277.X.presheaf.map _ (genericIncl.app U a) at e
  rw [e]
  exact curve277.X.presheaf.germ_res_apply _ _ _ _

theorem chartCoordinate_res (b : Bool) : res (generic_mem_integral b) (chartCoordinate b) = rationalX b :=
  (DFunLike.congr_fun (integral_restriction b) (x (𝓞 ℚ) b)).trans
    (congrArg (coordinateMap b) (coeff_x b rationalCoefficients))

private theorem negative_basicOpen {X : Scheme} {U : X.Opens} (a : Γ(X,U)) :
    X.basicOpen (-a) = X.basicOpen a := by
  rw [← neg_one_mul, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ isUnit_neg_one,
    inf_eq_right.mpr (X.basicOpen_le a)]

/-- In the chart indexed by src, this is the coefficient of the canonical form indexed by dst. -/
def chartCoefficient (src dst : Bool) : Γ(arithmeticModel,chartOpen src) :=
  if src = dst then 1 else -chartCoordinate src

theorem chart_test (src dst : Bool) :
    rationalForm dst = res (generic_mem_integral src) (chartCoefficient src dst) • rationalForm src ∧
    chartOpen src ⊓ chartOpen dst = arithmeticModel.basicOpen (chartCoefficient src dst) := by
  by_cases e : src = dst
  · subst dst
    rw [show chartCoefficient src src = 1 by simp [chartCoefficient], map_one, one_smul]
    exact ⟨rfl,same_basicOpen src⟩
  · have en : dst = !src := by cases src <;> cases dst <;> simp_all
    rw [show chartCoefficient src dst = -chartCoordinate src by simp [chartCoefficient,e], map_neg, chartCoordinate_res,negative_basicOpen, en]
    refine ⟨?_,opposite_basicOpen src⟩
    cases src
    · exact rationalForm_transition
    · change rationalForm false = -(rationalX true) • rationalForm true
      rw [rationalForm_transition,smul_smul,neg_mul_neg,transition_values.2.1,
        inv_mul_cancel₀ transition_values.1,one_smul]

theorem power_one_smul (c : curve277.field) (w : Ω[curve277.field⁄ℚ]) :
    SmoothCurve.power ℚ 1 (c • w) = c • SmoothCurve.power ℚ 1 w := by
  simpa [SmoothCurve.power] using
    (PiTensorProduct.tprod curve277.field (s := fun _ : Fin 1 => Ω[curve277.field⁄ℚ])).map_smul_univ
      (fun _ => c) (fun _ => w)

end Wave11BMY277
end

/-! ## Descent for arbitrary archive generators -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped TensorProduct

/-- The presentation comparison on intersections: an arbitrary archive generator and a
    displayed chart frame differ there by an invertible regular function. -/
def UnitComparison : Prop := ∀ (U : arithmeticModel.Opens) (h : genericIn U) (θ : Ω[curve277.field⁄ℚ]),
  IsGenerator curve277 f277 genericIncl U h θ → ∀ b : Bool,
    ∃ u : Γ(arithmeticModel, U ⊓ chartOpen b)ˣ,
      rationalForm b = res (show genericIn (U ⊓ chartOpen b) from ⟨h,generic_mem_integral b⟩)
        (u : Γ(arithmeticModel, U ⊓ chartOpen b)) • θ

end Wave11BMY277
end

/-! ## Determinants of square presentations -/
noncomputable section
set_option maxHeartbeats 400000
namespace Wave11BMY277
open Matrix
open scoped Matrix
variable {R M I J : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] [Fintype J]

def rowEval (v : I → M) (x : I → R) : M := ∑ i, x i • v i

theorem rowEval_add (v : I → M) (x y : I → R) :
    rowEval v (x+y) = rowEval v x + rowEval v y := by simp [rowEval,add_smul,Finset.sum_add_distrib]

theorem rowEval_vecMul (v : I → M) (A : Matrix J I R) (x : J → R) :
    rowEval v (x ᵥ* A) = rowEval (fun j => rowEval v (A j)) x := by
  simp only [rowEval, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- A finite matrix presents a module with the indicated generators and relation rows. -/
def RowsPresent (v : I → M) (A : Matrix J I R) : Prop :=
  Function.Surjective (rowEval (R := R) v) ∧
    ∀ x : I → R, rowEval v x = 0 ↔ ∃ y : J → R, y ᵥ* A = x

theorem det_dvd_of_squarePresentations [DecidableEq I] [DecidableEq J] {v : I → M} {w : J → M}
    {A : Matrix I I R} {B : Matrix J J R} (hA : RowsPresent v A) (hB : RowsPresent w B) :
    A.det ∣ B.det := by
  classical
  choose f hf using fun i => hB.1 (v i)
  choose g hg using fun j => hA.1 (w j)
  let F : Matrix I J R := Matrix.of f
  let G : Matrix J I R := Matrix.of g
  let L : Matrix (I ⊕ J) (I ⊕ J) R := Matrix.fromBlocks A 0 (-G) 1
  let N : Matrix (I ⊕ J) (I ⊕ J) R := Matrix.fromBlocks 1 (-F) 0 B
  have evalG (y : J → R) : rowEval v (y ᵥ* G) = rowEval w y := by
    rw [rowEval_vecMul]; exact congrArg (fun q => rowEval q y) (funext hg)
  have liftRow (x : I → R) (y : J → R) (h : rowEval v x + rowEval w y = 0) :
      ∃ d : I ⊕ J → R, d ᵥ* L = Sum.elim x y := by
    obtain ⟨d,hd⟩ := (hA.2 _).mp ((rowEval_add v x (y ᵥ* G)).trans ((congrArg (rowEval v x + ·) (evalG _)).trans h))
    refine ⟨Sum.elim d y, ?_⟩
    change _ ᵥ* Matrix.fromBlocks A 0 (-G) 1 = _
    rw [Matrix.vecMul_fromBlocks]
    simp [Function.comp_def,hd,Matrix.vecMul_neg]
  have allRows (k : I ⊕ J) : ∃ d : I ⊕ J → R, d ᵥ* L = N k := by
    cases k with
    | inl i =>
      have e : rowEval v ((1 : Matrix I I R) i) + rowEval w ((-F) i) = 0 := by
        have eq : rowEval v ((1 : Matrix I I R) i) = v i := by
          simp [rowEval,Matrix.one_apply,ite_smul]
        have en : rowEval w ((-F) i) = -rowEval w (f i) := by simp [F,rowEval,Finset.sum_neg_distrib]
        rw [eq,en,hf,add_neg_cancel]
      exact liftRow _ _ e
    | inr j =>
      have hrow : rowEval w (B j) = 0 :=
        (hB.2 _).mpr ⟨Pi.single j 1,by simp; rfl⟩
      have he : rowEval v ((0 : Matrix J I R) j) + rowEval w (B j) = 0 := by rw [hrow]; simp [rowEval]
      exact liftRow _ _ he
  choose c hc using allRows
  have eq : N = (Matrix.of c) * L := by
    ext i j
    exact congrFun (hc i).symm j
  have e := congrArg Matrix.det eq
  rw [Matrix.det_mul] at e
  simpa [N,L,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁] using
    (show L.det ∣ N.det from ⟨_,e.trans (mul_comm ..)⟩)

/-- Associated determinants for arbitrary square presentations, including different generator counts. -/
theorem det_associated_of_squarePresentations [DecidableEq I] [DecidableEq J] [IsDomain R] {v : I → M} {w : J → M}
    {A : Matrix I I R} {B : Matrix J J R} (hA : RowsPresent v A) (hB : RowsPresent w B) :
    Associated A.det B.det := associated_of_dvd_dvd (det_dvd_of_squarePresentations hA hB)
      (det_dvd_of_squarePresentations hB hA)
end Wave11BMY277
end

/-! ## Jacobian relation matrices for relative differentials -/
noncomputable section
set_option maxHeartbeats 400000
namespace Wave11BMY277
open Matrix Module MvPolynomial KaehlerDifferential
open scoped Matrix
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def augmented {n : ℕ} (v : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of (Fin.cons v A)

private theorem vecMul_augmented {n : ℕ} (v : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R)
    (z : Fin (n+1) → R) :
    z ᵥ* augmented v A = z 0 • v + (z ∘ Fin.succ) ᵥ* A := by
  simp [Matrix.vecMul_eq_sum,augmented,Fin.sum_univ_succ,Function.comp_def]; rfl

theorem rowEval_smul {I : Type} [Fintype I] (v : I → M) (c : R) (x : I → R) :
    rowEval v (c • x) = c • rowEval v x := by simp [rowEval,Finset.smul_sum,smul_smul]

private theorem rowEval_sub {I : Type} [Fintype I] (v : I → M) (x y : I → R) :
    rowEval v (x-y) = rowEval v x - rowEval v y := by simp [rowEval,sub_smul,Finset.sum_sub_distrib]

theorem rowsPresent_quotient_line {n : ℕ} {v : Fin (n+1) → M} {A : Matrix (Fin n) (Fin (n+1)) R}
    (hp : RowsPresent v A) (z : M) (t : Fin (n+1) → R) (ht : rowEval v t = z) :
    RowsPresent (fun i => (Submodule.span R {z}).mkQ (v i)) (augmented t A) := by
  let L := Submodule.span R {z}
  have eval (x : Fin (n+1) → R) : rowEval (fun i => L.mkQ (v i)) x = L.mkQ (rowEval v x) := by
    simp [rowEval]
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := L.mkQ_surjective a
    obtain ⟨x,hx⟩ := hp.1 b
    exact ⟨x,(eval x).trans (congrArg L.mkQ hx)⟩
  · intro x
    rw [eval, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
      have hzero : rowEval v (x-c•t) = 0 := by rw [rowEval_sub,rowEval_smul,ht,hc,sub_self]
      obtain ⟨y,hy⟩ := (hp.2 _).mp hzero
      refine ⟨Fin.cons c y,?_⟩
      rw [vecMul_augmented]
      change c • t + y ᵥ* A = x
      rw [hy]; abel
    · rintro ⟨a,rfl⟩
      have h0 : rowEval v ((a ∘ Fin.succ) ᵥ* A) = 0 := (hp.2 _).mpr ⟨_,rfl⟩
      rw [vecMul_augmented,rowEval_add,rowEval_smul,h0,add_zero,ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem eval_det_augmented {n m : ℕ} [IsDomain R]
    {v : Fin (n+1) → M} {A : Matrix (Fin n) (Fin (n+1)) R}
    {w : Fin (m+1) → M} {B : Matrix (Fin m) (Fin (m+1)) R}
    (hp : RowsPresent v A) (hq : RowsPresent w B) (t : Fin (n+1) → R) (s : Fin (m+1) → R)
    (he : rowEval v t = rowEval w s) :
    Associated (augmented t A).det (augmented s B).det :=
  det_associated_of_squarePresentations (rowsPresent_quotient_line hp _ t he)
    (rowsPresent_quotient_line hq _ s rfl)

private theorem lin_finsupp {I : Type} [Fintype I] (v : I → M) (p : I →₀ R) :
    Finsupp.linearCombination R v p = rowEval v (fun i => p i) :=
  Finsupp.linearCombination_apply_of_mem_supported R (s := Finset.univ) (by simp)

def jacRows {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (P : Algebra.Presentation A B (Fin (n+1)) (Fin n)) : Matrix (Fin n) (Fin (n+1)) B :=
  Matrix.of fun i j => aeval P.val (pderiv j (P.relation i))

theorem jacRows_present {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (P : Algebra.Presentation A B (Fin (n+1)) (Fin n)) :
    RowsPresent (fun i => D A B (P.val i)) (jacRows P) := by
  classical
  let v (i : Fin (n+1)) := D A B (P.val i)
  have h := P.differentialsSolution_isPresentation
  have he := (Module.Relations.Solution.isPresentation_iff _).mp h
  have surj := (Module.Relations.Solution.surjective_π_iff_span_eq_top _).mpr he.1
  have hπ (p : (Fin (n+1)) →₀ B) : P.differentialsSolution.π p = rowEval v (fun i => p i) :=
    lin_finsupp v p
  have hrel (i : Fin n) (j : Fin (n+1)) : P.differentialsRelations.relation i j = jacRows P i j := by
    change (algebraMap P.Ring B) ((mvPolynomialBasis A _).repr (D _ _ (P.relation i)) j) = _
    rw [mvPolynomialBasis_repr_apply, P.algebraMap_eq]; rfl
  constructor
  · intro z
    obtain ⟨p,hp⟩ := surj z
    exact ⟨_,(hπ p).symm.trans hp⟩
  · intro x
    let p := Finsupp.equivFunOnFinite.symm x
    have hmem : rowEval v x = 0 ↔ p ∈ Submodule.span B (Set.range P.differentialsRelations.relation) := by
      rw [← he.2]
      exact (hπ p).symm.congr_left
    let rel : Fin n → (Fin (n+1) →₀ B) := P.differentialsRelations.relation
    change rowEval v x = 0 ↔ p ∈ Submodule.span B (Set.range rel) at hmem
    change ∀ i j, rel i j = jacRows P i j at hrel
    rw [hmem,Submodule.mem_span_range_iff_exists_fun B]
    apply exists_congr
    intro y
    constructor
    · intro hy
      ext j
      have e := congrArg (fun f : Fin (n+1) →₀ B => f j) hy
      simpa [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hrel,p,Matrix.vecMul,dotProduct] using e
    · intro hy
      ext j
      simpa [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hrel,p,Matrix.vecMul,dotProduct] using congrFun hy j

end Wave11BMY277
end

/-! ## Localization of the differential presentation -/
noncomputable section
set_option maxHeartbeats 400000
namespace Wave11BMY277
open Matrix Module KaehlerDifferential
open scoped Matrix
variable {R S M N I J : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [Fintype I] [Fintype J]

theorem rowsPresent_localization (T : Submonoid R) [IsLocalization T S] (f : M →ₗ[R] N)
    [IsLocalizedModule T f] {v : I → M} {A : Matrix J I R} (hp : RowsPresent v A) :
    RowsPresent (fun i => f (v i)) (A.map (algebraMap R S)) := by
  classical
  let j := algebraMap R S
  let w := fun i => f (v i)
  let B := A.map j
  have he (x : I → R) : f (rowEval v x) = rowEval w (j ∘ x) := by
    simp [rowEval,w,j]
  have hm (x : J → R) : (j ∘ (x ᵥ* A)) = (j ∘ x) ᵥ* B := by
    ext i; simp [j,B,Matrix.vecMul,dotProduct]
  have hker (x : J → S) : rowEval w (x ᵥ* B) = 0 := by
    have h (y : J) : rowEval w (B y) = 0 := by
      have hA : rowEval v (A y) = 0 := (hp.2 _).mpr ⟨Pi.single y 1,by simp; rfl⟩
      exact (he (A y)).symm.trans ((congrArg f hA).trans (map_zero f))
    rw [rowEval_vecMul, show (fun y => rowEval w (B y)) = (fun _ => 0) from funext h]; simp [rowEval]
  constructor
  · intro z
    obtain ⟨⟨m,s⟩,hs⟩ := IsLocalizedModule.surj T f z
    obtain ⟨x,hx⟩ := hp.1 m
    let e := (IsLocalization.map_units S s).unit
    have hz : (e:S) • z = rowEval w (j ∘ x) := by
      rw [← he,hx]
      exact (algebraMap_smul S (s:R) z).trans hs
    refine ⟨((e⁻¹ : Sˣ):S) • (j ∘ x), ?_⟩
    rw [rowEval_smul, ← hz,smul_smul,e.inv_mul,one_smul]
  · intro x
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite T x
      choose u hu using hs
      have eq : j ∘ u = (j s) • x := by
        funext i
        exact (hu i).trans (Algebra.smul_def (s:R) (x i))
      have zero : f (rowEval v u) = f 0 := by
        rw [he,eq,rowEval_smul,map_zero]
        change rowEval w x = 0 at hx; rw [hx,smul_zero]
      obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists T f).mp zero
      have hc' : rowEval v ((c:R) • u) = 0 := by
        rw [rowEval_smul]; change (c:R) • rowEval v u = (c:R) • (0:M) at hc
        simpa using hc
      obtain ⟨y,hy⟩ := (hp.2 _).mp hc'
      let e := (IsLocalization.map_units S (c*s)).unit
      have heq : (j ∘ y) ᵥ* B = (e:S) • x := by
        rw [← hm,hy]
        ext i
        change j ((c:R)*u i) = j ((c:R)*(s:R)) * x i
        rw [map_mul,map_mul,show j (u i) = j s * x i from congrFun eq i, mul_assoc]
      refine ⟨((e⁻¹ : Sˣ):S) • (j ∘ y),?_⟩
      rw [Matrix.smul_vecMul,heq,smul_smul,e.inv_mul,one_smul]
    · rintro ⟨y,rfl⟩; exact hker y

private theorem forms_base_equiv (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.FormallyUnramified ℤ A] :
    Function.Bijective (KaehlerDifferential.map ℤ A S S) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,map_surjective ℤ A S⟩
  intro x hx
  obtain ⟨t,ht⟩ := (exact_mapBaseChange_map ℤ A S x).mp hx
  rw [← ht,Subsingleton.elim t 0,map_zero]

theorem jacRows_stalk {A B S : Type} [CommRing A] [CommRing B] [CommRing S] [Algebra A B]
    [Algebra A S] [Algebra B S] [IsScalarTower A B S] [Algebra.FormallyUnramified ℤ A]
    (T : Submonoid B) [IsLocalization T S] {n : ℕ}
    (P : Algebra.Presentation A B (Fin (n+1)) (Fin n)) :
    RowsPresent (fun i => D ℤ S (algebraMap B S (P.val i))) ((jacRows P).map (algebraMap B S)) := by
  have := isLocalizedModule_map A B S T
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map ℤ A S S) (forms_base_equiv A S)
  have hv (i : Fin (n+1)) : e (D ℤ S (algebraMap B S (P.val i))) =
      KaehlerDifferential.map A A B S (D A B (P.val i)) := by simp [e]
  have ht := rowsPresent_localization (S := S) T (KaehlerDifferential.map A A B S) (jacRows_present P)
  have he (x : Fin (n+1) → S) : e (rowEval (fun i => D ℤ S (algebraMap B S (P.val i))) x) =
      rowEval (fun i => KaehlerDifferential.map A A B S (D A B (P.val i))) x := by simp [rowEval,hv]
  constructor
  · intro z
    obtain ⟨x,hx⟩ := ht.1 (e z)
    exact ⟨x,e.injective ((he x).trans hx)⟩
  · intro x
    exact e.map_eq_zero_iff.symm.trans <| (he x).congr_left.trans (ht.2 x)

end Wave11BMY277
end

/-! ## The arithmetic generic point and descent from its stalks -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

private theorem generic_schematic : IsSchemeTheoreticallyDominant genericIncl := by
  have : IsDominant rationalBase := by
    constructor
    change DenseRange (PrimeSpectrum.comap rationalCoefficients)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ ℚ)]
    exact bot_le
  have : IsSchemeTheoreticallyDominant rationalBase := .of_isDominant _
  infer_instance

instance integral_total : IsIntegral arithmeticModel := by
  have := generic_schematic
  have : IsReduced genericFibre := inferInstanceAs (IsReduced curve277.X)
  have : IsReduced arithmeticModel := IsSchemeTheoreticallyDominant.isReduced genericIncl
  have hir := ((IrreducibleSpace.isIrreducible_univ curve277.X).image genericIncl
    genericIncl.continuous.continuousOn).closure
  rw [Set.image_univ, genericIncl.denseRange.closure_eq] at hir
  have : IrreducibleSpace arithmeticModel := (irreducibleSpace_def _).mpr hir
  exact isIntegral_of_irreducibleSpace_of_isReduced _

abbrev arithmeticPoint := genericIncl (genericPoint curve277.X)

theorem arithmeticPoint_generic : IsGenericPoint arithmeticPoint Set.univ := by
  have := generic_schematic
  have he := (genericPoint_spec curve277.X).image genericIncl.continuous
  rw [Set.image_univ, show closure (Set.range fun a : curve277.X => genericIncl a) = Set.univ from genericIncl.denseRange.closure_eq] at he
  exact he

theorem genericIn_of_point {U : arithmeticModel.Opens} {z : arithmeticModel} (hz : z ∈ U) : genericIn U :=
  (arithmeticPoint_generic.mem_open_set_iff U.isOpen).mpr ⟨z,Set.mem_univ _,hz⟩

def stalkToGeneric (z : arithmeticModel) : arithmeticModel.presheaf.stalk z →+* curve277.field :=
  (arithmeticModel.presheaf.stalkSpecializes (arithmeticPoint_generic.specializes (Set.mem_univ z)) ≫
    genericIncl.stalkMap (genericPoint curve277.X)).hom

theorem stalkToGeneric_germ {U : arithmeticModel.Opens} {z : arithmeticModel} (hz : z ∈ U)
    (a : Γ(arithmeticModel,U)) :
    stalkToGeneric z (arithmeticModel.presheaf.germ U z hz a) = res (genericIn_of_point hz) a := by
  change ((arithmeticModel.presheaf.germ U z hz ≫ _ ≫ genericIncl.stalkMap _) a) = _
  rw [← Category.assoc,TopCat.Presheaf.germ_stalkSpecializes,Scheme.Hom.germ_stalkMap]
  rfl

theorem base_unramified (V : (aff (𝓞 ℚ)).Opens) (hV : IsAffineOpen V) :
    Algebra.FormallyUnramified ℤ Γ(aff (𝓞 ℚ),V) := by
  let R := 𝓞 ℚ
  let A := Γ(aff R,V)
  obtain ⟨l,hl⟩ := Spec.map_surjective hV.fromSpec
  let : Algebra R A := l.hom.toAlgebra
  have he : FormallyUnramified (Spec.map l) := hl ▸ inferInstanceAs (FormallyUnramified hV.fromSpec)
  have : Algebra.FormallyUnramified R A := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp he
  have : Algebra.FormallyUnramified ℤ R := Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId ℤ R) (by
      intro z
      refine ⟨Rat.ringOfIntegersEquiv z,Rat.ringOfIntegersEquiv.injective ?_⟩
      simp)
  exact Algebra.FormallyUnramified.comp ℤ R A

/-- A scalar regular at every point of an open descends to its section ring. -/
theorem section_of_stalks (U : arithmeticModel.Opens) (hg : genericIn U) (c : curve277.field)
    (H : ∀ z ∈ U, c ∈ (stalkToGeneric z).range) :
    ∃ a : Γ(arithmeticModel,U), res hg a = c := by
  classical
  let X := arithmeticModel
  have loc (z : U) : ∃ (V : X.Opens) (i : V ≤ U) (hz : z.val ∈ V) (a : Γ(X,V)),
      res (genericIn_of_point hz) a = c := by
    obtain ⟨u,hu⟩ := H z z.2
    obtain ⟨W,hW,s,hs⟩ := X.presheaf.exists_germ_eq u
    let V := W ⊓ U
    have hz : z.val ∈ V := ⟨hW,z.2⟩
    refine ⟨V,inf_le_right,hz,X.presheaf.map (inf_le_left : V ≤ W).hom.op s,?_⟩
    exact (res_le (inf_le_left : V ≤ W) (genericIn_of_point hz) s).trans
      ((stalkToGeneric_germ hW s).symm.trans ((congrArg (stalkToGeneric z) hs).trans hu))
  choose V i hv a ha using loc
  have cov : U ≤ ⨆ z, V z := fun p hp => (le_iSup V ⟨p,hp⟩) (hv ⟨p,hp⟩)
  have comp : TopCat.Presheaf.IsCompatible X.presheaf V a := by
    intro z z'
    have h : genericIn (V z ⊓ V z') := ⟨genericIn_of_point (hv z),genericIn_of_point (hv z')⟩
    apply restrict_injective h
    exact (res_le (inf_le_left : V z ⊓ V z' ≤ V z) h _).trans <|
      (ha z).trans ((ha z').symm.trans (res_le (inf_le_right : V z ⊓ V z' ≤ V z') h _).symm)
  obtain ⟨s,hs,_⟩ := X.sheaf.existsUnique_gluing' V U (fun z => (i z).hom) cov a comp
  let z : U := ⟨arithmeticPoint,hg⟩
  exact ⟨s,(res_le (i z) (genericIn_of_point (hv z)) s).symm.trans
    ((congrArg (res (genericIn_of_point (hv z))) (hs z)).trans (ha z))⟩

end Wave11BMY277
end

/-! ## Jacobian evaluation at an arbitrary affine generator -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory NumberField Matrix Module MvPolynomial KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

def cofactor {S : Type} [CommRing S] {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) S) (j : Fin (n+1)) : S :=
  (-1)^(j:ℕ) * (A.submatrix id j.succAbove).det

theorem det_augmented {S : Type} [CommRing S] {n : ℕ} (t : Fin (n+1) → S)
    (A : Matrix (Fin n) (Fin (n+1)) S) :
    (augmented t A).det = ∑ i, t i * cofactor A i := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  change (-1)^(j:ℕ) * t j * (A.submatrix id j.succAbove).det = t j * _
  rw [cofactor]; ring

theorem map_cofactor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) R) (i : Fin (n+1)) :
    f (cofactor A i) = cofactor (A.map f) i := by
  simp only [cofactor,map_mul,map_pow,map_neg,map_one,RingHom.map_det]
  rfl

theorem jacobian_coordinate {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (P : Algebra.Presentation A B (Fin (n+1)) (Fin n)) (i : Fin (n+1)) :
    aeval P.val (SmoothCurve.jacobianWith P.relation (X i)) = cofactor (jacRows P) i := by
  classical
  rw [SmoothCurve.jacobianWith, AlgHom.map_det]
  have he : (Matrix.of fun k j => pderiv j (Fin.cons (α := fun _ => _) (X i) P.relation k)).map
      (aeval P.val) = augmented (Pi.single i (1:B)) (jacRows P) := by
    ext k j
    refine Fin.cases ?_ (fun l => ?_) k
    · by_cases h : i = j
      · subst j; simp [augmented]
      · simp [augmented,pderiv_X_of_ne h,Ne.symm h]
    · rfl
  calc
    _ = (augmented (Pi.single i (1:B)) (jacRows P)).det := congrArg Matrix.det he
    _ = _ := by rw [det_augmented]; simp [Pi.single_apply,ite_mul]

abbrev stalkRing (z : arithmeticModel) := (arithmeticModel.presheaf.stalk z : Type)
def stalkDiff (z : arithmeticModel) : Ω[stalkRing z⁄ℤ] → Ω[curve277.field⁄ℚ] :=
  letI := (stalkToGeneric z).toAlgebra
  KaehlerDifferential.map ℤ ℚ (stalkRing z) curve277.field

theorem stalkDiff_D (z : arithmeticModel) (a : stalkRing z) :
    stalkDiff z (D ℤ _ a) = D ℚ _ (stalkToGeneric z a) := by
  let := (stalkToGeneric z).toAlgebra
  exact KaehlerDifferential.map_D ℤ ℚ (stalkRing z) curve277.field a

/-- The localized presentation and its determinant evaluate the generic differential
    against the supplied generator. Both use the same absolute stalk differential module. -/
def StalkFrame (z : arithmeticModel) (θ : Ω[curve277.field⁄ℚ]) : Prop :=
  ∃ (n : ℕ) (v : Fin (n+1) → Ω[stalkRing z⁄ℤ]) (A : Matrix (Fin n) (Fin (n+1)) (stalkRing z)),
    RowsPresent v A ∧ ∀ t, stalkDiff z (rowEval v t) = stalkToGeneric z (augmented t A).det • θ

theorem stalkFrame_of_generator {U : arithmeticModel.Opens} {hg : genericIn U}
    {θ : Ω[curve277.field⁄ℚ]} (H : IsGenerator curve277 f277 genericIncl U hg θ)
    {z : arithmeticModel} (hz : z ∈ U) : StalkFrame z θ := by
  obtain ⟨δ,⟨V,leU,ha,hb,δ',hδ,⟨n,P,hP⟩,_⟩,hθ⟩ := H
  let A := Γ(aff (𝓞 ℚ),V)
  let B := Γ(arithmeticModel,U)
  let S := stalkRing z
  let : Algebra A B := (f277.appLE V U leU).hom.toAlgebra
  let : Algebra B S := TopCat.Presheaf.algebra_section_stalk arithmeticModel.presheaf ⟨z,hz⟩
  let : Algebra A S := ((algebraMap B S).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified ℤ A := base_unramified V hb
  let T := (ha.primeIdealOf ⟨z,hz⟩).asIdeal.primeCompl
  have : IsLocalization T S := ha.isLocalization_stalk ⟨z,hz⟩
  let j := algebraMap B S
  let g := stalkToGeneric z
  let v := fun i => D ℤ S (j (P.val i))
  let J := (jacRows P).map j
  refine ⟨n,v,J,jacRows_stalk T P,?_⟩
  let : Algebra S curve277.field := g.toAlgebra
  have hv (i : Fin (n+1)) : stalkDiff z (v i) = g (cofactor J i) • θ := by
    have h := hP (X i)
    rw [aeval_X,jacobian_coordinate] at h
    have hgerm (a : B) : g (j a) = res hg a := stalkToGeneric_germ hz a
    change stalkDiff z (D ℤ _ _) = _
    rw [stalkDiff_D,show stalkToGeneric z (j (P.val i)) = res hg (P.val i) from hgerm _,hθ,
      ← hδ, h, ← hgerm, map_cofactor]
  intro t
  have he (i : Fin (n+1)) : stalkDiff z (v i) = g (cofactor J i) • θ := hv i
  change KaehlerDifferential.map ℤ ℚ S curve277.field (∑ i, t i • v i) = _
  rw [map_sum,det_augmented,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change t i • stalkDiff z (v i) = _
  rw [he,← algebraMap_smul curve277.field (t i),smul_smul,map_mul]
  rfl

end Wave11BMY277
end

/-! ## Unit comparison at all points of a chart intersection -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory NumberField Matrix Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

private theorem nonzero_stalk_test (b : Bool) {z : arithmeticModel} (hz : z ∈ chartOpen b) :
    ∃ ξ : Ω[stalkRing z⁄ℤ], stalkDiff z ξ ≠ 0 := by
  refine ⟨D ℤ _ (arithmeticModel.presheaf.germ _ z hz (chartCoordinate b)),?_⟩
  rw [stalkDiff_D,stalkToGeneric_germ,chartCoordinate_res]
  change D ℚ _ (coordinateMap b (x ℚ b)) ≠ 0
  rw [(local_derivatives b _ (coordinateMap_injective b)).1]
  exact smul_ne_zero ((map_ne_zero_iff _ (coordinateMap_injective b)).mpr (fy_nonzero b)) (rationalForm_nonzero b)

/-- At a common point, adjoining the same differential to the two relation matrices gives
    square presentations of the same quotient. Their associated determinants compare the frames. -/
theorem compare_stalk_frames {z : arithmeticModel} {θ η : Ω[curve277.field⁄ℚ]}
    (hf : StalkFrame z θ) (hh : StalkFrame z η)
    (test : ∃ ξ : Ω[stalkRing z⁄ℤ], stalkDiff z ξ ≠ 0) :
    ∃ u : (stalkRing z)ˣ, θ = stalkToGeneric z (u : stalkRing z) • η := by
  obtain ⟨n,v,A,hA,hf⟩ := hf
  obtain ⟨m,w,B,hB,hh⟩ := hh
  obtain ⟨ξ,hξ⟩ := test
  obtain ⟨t,ht⟩ := hA.1 ξ
  obtain ⟨s,hs⟩ := hB.1 ξ
  obtain ⟨u,hu⟩ := eval_det_augmented hA hB t s (ht.trans hs.symm)
  have h₁ := hf t
  have h₂ := hh s
  rw [ht] at h₁
  rw [hs,← hu,map_mul,mul_smul] at h₂
  have hdet : stalkToGeneric z (augmented t A).det ≠ 0 := by
    intro e
    exact hξ (h₁.trans (by rw [e,zero_smul]))
  exact ⟨u,smul_right_injective _ hdet (h₁.symm.trans h₂)⟩

theorem unitComparison277 : UnitComparison := by
  intro U hg θ hθ b
  let V := U ⊓ chartOpen b
  have hgV : genericIn V := ⟨hg,generic_mem_integral b⟩
  have comp (z : arithmeticModel) (hz : z ∈ V) :
      ∃ u : (stalkRing z)ˣ, rationalForm b = stalkToGeneric z (u : stalkRing z) • θ :=
    compare_stalk_frames (stalkFrame_of_generator (integral_generator b) hz.2)
      (stalkFrame_of_generator hθ hz.1) (nonzero_stalk_test b hz.2)
  obtain ⟨v,hv⟩ := comp arithmeticPoint hgV
  let c := stalkToGeneric arithmeticPoint (v : stalkRing arithmeticPoint)
  have hθn : θ ≠ 0 := by
    intro e; exact rationalForm_nonzero b (hv.trans (by rw [e,smul_zero]))
  have hcn : c ≠ 0 := (v.isUnit.map (stalkToGeneric arithmeticPoint)).ne_zero
  have each (z : arithmeticModel) (hz : z ∈ V) :
      ∃ u : (stalkRing z)ˣ, stalkToGeneric z (u : stalkRing z) = c := by
    obtain ⟨u,hu⟩ := comp z hz
    exact ⟨u,smul_left_injective _ hθn (hu.symm.trans hv)⟩
  obtain ⟨s,hs⟩ := section_of_stalks V hgV c fun z hz => by
    obtain ⟨u,hu⟩ := each z hz
    exact ⟨u,hu⟩
  obtain ⟨t,ht⟩ := section_of_stalks V hgV c⁻¹ fun z hz => by
    obtain ⟨u,hu⟩ := each z hz
    exact ⟨(u⁻¹ : (stalkRing z)ˣ),by rw [map_units_inv,hu]⟩
  have hinv : s*t = 1 := restrict_injective hgV (by rw [map_mul,hs,ht,map_one,mul_inv_cancel₀ hcn])
  refine ⟨⟨s,t,hinv,(mul_comm ..).trans hinv⟩,?_⟩
  change rationalForm b = res hgV s • θ
  rw [hs]
  exact hv

end Wave11BMY277
end

/-! ## The degree-one stability sections and the archive witness -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Wave11BMY277
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped TensorProduct

private theorem point_on_chart (z : arithmeticModel) : ∃ b : Bool, z ∈ chartOpen b := by
  obtain ⟨b,hb⟩ := charts_cover (𝓞 ℚ) z
  exact ⟨b,by rwa [chartOpen,Scheme.Hom.image_top_eq_opensRange]⟩

/-- A positive tensor of degree one works at every arithmetic point. The coefficient and
    its nonvanishing open are supplied for every generator allowed by the archive. -/
theorem degree_one277 (z : arithmeticModel) :
    ∃ (ω : ⨂[curve277.field]^1 Ω[curve277.field⁄ℚ]) (W : arithmeticModel.Opens),
      z ∈ W ∧ IsAffineOpen W ∧ ∀ (U : arithmeticModel.Opens) (hg : genericIn U) (θ : Ω[curve277.field⁄ℚ]),
        IsGenerator curve277 f277 genericIncl U hg θ →
          ∃ a : Γ(arithmeticModel,U), ω = res hg a • SmoothCurve.power ℚ 1 θ ∧
            U ⊓ W = arithmeticModel.basicOpen a := by
  obtain ⟨t,ht⟩ := point_on_chart z
  refine ⟨SmoothCurve.power ℚ 1 (rationalForm t),chartOpen t,ht,integral_affine t,?_⟩
  intro U hg θ hθ
  let V (b : Bool) := U ⊓ chartOpen b
  have hv (b : Bool) : genericIn (V b) := ⟨hg,generic_mem_integral b⟩
  choose u hu using unitComparison277 U hg θ hθ
  have hn : θ ≠ 0 := by
    intro hz
    exact rationalForm_nonzero false ((hu false).trans (by rw [hz,smul_zero]))
  let i (b : Bool) : V b ⟶ U := (inf_le_left : V b ≤ U).hom
  let k (b : Bool) : V b ⟶ chartOpen b := (inf_le_right : V b ≤ chartOpen b).hom
  let a (b : Bool) : Γ(arithmeticModel, V b) :=
    arithmeticModel.presheaf.map (k b).op (chartCoefficient b t) * (u b : Γ(arithmeticModel, V b))
  have eq (b : Bool) : rationalForm t = res (hv b) (a b) • θ := by
    dsimp only [a]
    have trans := res_le (k b).le (hv b) (chartCoefficient b t)
    change res (hv b) (arithmeticModel.presheaf.map (k b).op _) = res (generic_mem_integral b) _ at trans
    rw [map_mul, mul_smul, ← hu b, trans]
    exact (chart_test b t).1
  have compat : TopCat.Presheaf.IsCompatible arithmeticModel.presheaf V a := by
    intro b c
    have hg' : genericIn (V b ⊓ V c) := ⟨hv b,hv c⟩
    apply restrict_injective hg'
    exact (res_le (inf_le_left : V b ⊓ V c ≤ V b) hg' (a b)).trans <|
      (smul_left_injective _ hn ((eq b).symm.trans (eq c))).trans
        (res_le (inf_le_right : V b ⊓ V c ≤ V c) hg' (a c)).symm
  have coverU : U ≤ ⨆ b, V b := by
    intro p hp
    obtain ⟨b,hb⟩ := point_on_chart p
    exact (le_iSup V b) (show p ∈ V b from ⟨hp,hb⟩)
  obtain ⟨s,hs,_⟩ := arithmeticModel.sheaf.existsUnique_gluing' V U i coverU a compat
  change Γ(arithmeticModel,U) at s
  change ∀ b : Bool, arithmeticModel.presheaf.map (i b).op s = a b at hs
  have eqs : rationalForm t = res hg s • θ := by
    have h := ((congrArg (res (hv t)) (hs t)).symm.trans (res_le (i t).le (hv t) s))
    exact (eq t).trans (congrArg (· • θ) h)
  refine ⟨s,(congrArg (SmoothCurve.power ℚ 1) eqs).trans (power_one_smul ..),?_⟩
  have ho (b : Bool) : V b ⊓ arithmeticModel.basicOpen s = V b ⊓ chartOpen t := by
    rw [← arithmeticModel.basicOpen_res s (i b).op, hs b]
    change arithmeticModel.basicOpen (arithmeticModel.presheaf.map (k b).op _ *
        (u b : Γ(arithmeticModel,V b))) = _
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (u b).isUnit,
      Scheme.basicOpen_res, ← (chart_test b t).2]
    dsimp [V]
    simp only [inf_left_comm,inf_comm,inf_idem,inf_left_idem]
  ext p
  constructor
  · rintro ⟨hp,ht⟩
    obtain ⟨b,hb⟩ := point_on_chart p
    have hm : p ∈ V b ⊓ chartOpen t := ⟨⟨hp,hb⟩,ht⟩
    rw [← ho] at hm
    exact hm.2
  · intro hs'
    have hp := arithmeticModel.basicOpen_le s hs'
    obtain ⟨b,hb⟩ := point_on_chart p
    have hm : p ∈ V b ⊓ arithmeticModel.basicOpen s := ⟨⟨hp,hb⟩,hs'⟩
    rw [ho] at hm
    exact ⟨hp,hm.2⟩

/-- Literal stability of the glued model over the ring of integers of the rationals. -/
theorem isStable277 : IsStable curve277 f277 genericIncl :=
  ⟨isModel277,fun z => ⟨1,by decide,degree_one277 z⟩⟩

/-- This specific smooth curve and integral model witness the archive existential. -/
theorem globalModel277 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel :=
  ⟨curve277, arithmeticModel, f277, genericIncl, genus277.ge, isStable277⟩

end Wave11BMY277
end
