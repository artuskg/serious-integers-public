import R27Smooth62

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace R27Line62
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open HomogeneousLocalization Polynomial
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev S := MvPolynomial Bool ℚ
abbrev G := MvPolynomial.homogeneousSubmodule Bool ℚ
abbrev V (i : Bool) : S := MvPolynomial.X i
theorem deg (i : Bool) : V i ∈ G 1 := MvPolynomial.isHomogeneous_X _ _
abbrev U (i : Bool) := Away G (V i)
abbrev L (i : Bool) := Localization.Away (V i)
abbrev j (i : Bool) := algebraMap S (L i)

theorem expansion {A : Type} [CommRing A] (g : S →+* A) (p : S) :
    g p = ∑ d ∈ p.support, g (MvPolynomial.C (p.coeff d)) *
      ∏ i ∈ d.support, g (V i) ^ d i := by
  have e : g = MvPolynomial.eval₂Hom (g.comp MvPolynomial.C) (fun i => g (V i)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    intro i
    rw [MvPolynomial.eval₂Hom_X']
  exact (DFunLike.congr_fun e p).trans (MvPolynomial.eval₂_eq _ _ p)

/-- Scale a homogeneous numerator before clearing a chart denominator. -/
theorem scale {A : Type} [CommRing A] (a b : S →+* A) (u : A)
    (h : ∀ i, a (V i) = b (V i) * u) (n : ℕ) (p : S) (hp : p ∈ G n) :
    a p = b p * u^n := by
  have hom := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
  rw [expansion a,expansion b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have d' : d.degree = n := by
    by_contra bad
    exact (MvPolynomial.mem_support_iff.mp hd) (hom.coeff_eq_zero bad)
  have c : a (MvPolynomial.C (p.coeff d)) = b (MvPolynomial.C (p.coeff d)) :=
    DFunLike.congr_fun (RingHom.ext_rat (a.comp MvPolynomial.C) (b.comp MvPolynomial.C)) _
  have sum : (∑ i ∈ d.support, d i) = n := by
    rw [← d',Finsupp.degree_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  simp only [c,h,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,mul_assoc,sum]

def divide {A : Type} [CommRing A] (w : S) (a : S →+* A) (ha : IsUnit (a w)) :
    Away G w →+* A :=
  (IsLocalization.Away.lift w ha : Localization.Away w →+* A).comp
    (algebraMap (Away G w) (Localization.Away w))

theorem clear {A : Type} [CommRing A] (w : S) {d : ℕ} (hw : w ∈ G d)
    (a : S →+* A) (ha : IsUnit (a w)) (n : ℕ) (p : S) (hp : p ∈ G (n • d)) :
    divide w a ha (Away.mk G hw n p hp) * a w ^ n = a p := by
  let b : Localization.Away w →+* A := IsLocalization.Away.lift w ha
  have e (z : S) : b (algebraMap S (Localization.Away w) z) = a z :=
    IsLocalization.Away.lift_eq w ha z
  rw [divide,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,Away.val_mk,
    Localization.mk_eq_mk'_apply]
  change b _ * _ = _
  rw [← map_pow,← e (w^n),← map_mul,← e p]
  exact congrArg b (IsLocalization.mk'_spec _ _ _)

def sub (i : Bool) : S →+* ℚ[X] :=
  MvPolynomial.eval₂Hom C (fun k => if k = i then 1 else X)
theorem den (i : Bool) : sub i (V i) = 1 := by
  simp [sub,V]
theorem num (i : Bool) : sub i (V (!i)) = X := by
  cases i <;> simp [sub,V]

def dehom (i : Bool) : U i →+* ℚ[X] :=
  divide (V i) (sub i) (by rw [den]; exact isUnit_one)

theorem eval (i : Bool) (n : ℕ) (p : S) (h : p ∈ G (n • 1)) :
    dehom i (Away.mk G (deg i) n p h) = sub i p := by
  unfold dehom
  simpa only [den,one_pow,mul_one] using
    clear (V i) (deg i) (sub i) (by rw [den]; exact isUnit_one) n p h

def ratio (i : Bool) : U i := Away.mk G (deg i) 1 (V (!i)) (by simpa using deg (!i))

theorem evalRatio (i : Bool) : dehom i (ratio i) = X :=
  (eval i _ _ _).trans (num i)

theorem frac (i : Bool) : (ratio i).val * j i (V i) = j i (V (!i)) := by
  rw [ratio,Away.val_mk,Localization.mk_eq_mk'_apply]
  let t : Submonoid.powers (V i) := ⟨V i ^ 1,⟨1,rfl⟩⟩
  exact (congrArg (fun w => IsLocalization.mk' (L i) (V (!i)) t * j i w)
    (pow_one (V i)).symm).trans (IsLocalization.mk'_spec (L i) (V (!i)) t)

theorem injective (i : Bool) : Function.Injective (dehom i) := by
  let inv : ℚ[X] →+* L i := eval₂RingHom ((j i).comp MvPolynomial.C) (ratio i).val
  have h (k : Bool) : j i (V k) = inv.comp (sub i) (V k) * j i (V i) := by
    by_cases e : k = i
    · rw [e,RingHom.comp_apply,den,map_one,one_mul]
    have e' : k = !i := by cases k <;> cases i <;> simp_all
    rw [e',RingHom.comp_apply,num,show inv X = (ratio i).val from eval₂_X _ _,frac]
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective G (deg i) z
  rw [eval] at hz
  have d : p ∈ G n := by simpa using hp
  have e := scale (j i) (inv.comp (sub i)) (j i (V i)) h n p d
  rw [RingHom.comp_apply,hz,map_zero,zero_mul] at e
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [val_zero,Away.val_mk,Localization.mk_eq_mk'_apply]
  let t : Submonoid.powers (V i) := ⟨V i^n,⟨n,rfl⟩⟩
  apply (IsLocalization.map_units (L i) t).mul_right_cancel
  rw [zero_mul]
  exact (IsLocalization.mk'_spec (L i) p t).trans e

def inverse (i : Bool) : ℚ[X] →+* U i :=
  eval₂RingHom ((algebraMap (G 0) (U i)).comp (algebraMap ℚ (G 0))) (ratio i)

theorem bijective (i : Bool) : Function.Bijective (dehom i) := by
  have id : (dehom i).comp (inverse i) = RingHom.id ℚ[X] := by
    apply R27Smooth62.polyEq
    rw [RingHom.comp_apply,show inverse i X = ratio i from eval₂_X _ _,evalRatio]
    rfl
  exact ⟨injective i,fun z => ⟨_,DFunLike.congr_fun id z⟩⟩

def chart (i : Bool) : sp ℚ[X] ⟶ Proj G :=
  spMap (dehom i) ≫ Proj.awayι G (V i) (deg i) one_pos

theorem opened (i : Bool) : IsOpenImmersion (chart i) := by
  let e := (RingEquiv.ofBijective _ (bijective i)).toCommRingCatIso
  have : IsIso (CommRingCat.ofHom (dehom i)) := inferInstanceAs (IsIso e.hom)
  unfold chart spMap
  infer_instance

def π : Proj G ⟶ sp ℚ := Proj.toSpecZero G ≫ spMap (algebraMap ℚ (G 0))
theorem separated : IsSeparated π := by
  have := Proj.isSeparated G
  unfold π
  infer_instance

theorem ratioExt {A : Type} [CommRing A] (i : Bool) (a b : U i →+* A)
    (e : a (ratio i) = b (ratio i)) : a = b := by
  have h : a.comp (inverse i) = b.comp (inverse i) := by
    apply R27Smooth62.polyEq
    rw [RingHom.comp_apply,RingHom.comp_apply,show inverse i X = ratio i from eval₂_X _ _,e]
  have id : (dehom i).comp (inverse i) = RingHom.id ℚ[X] := by
    apply R27Smooth62.polyEq
    rw [RingHom.comp_apply,show inverse i X = ratio i from eval₂_X _ _,evalRatio]
    rfl
  ext z
  have zi : inverse i (dehom i z) = z := injective i (DFunLike.congr_fun id _)
  exact (congrArg a zi.symm).trans ((DFunLike.congr_fun h _).trans (congrArg b zi))

abbrev both := V false * V true
theorem bothDeg : both ∈ G (1+1) := SetLike.mul_mem_graded (deg false) (deg true)
theorem order (i : Bool) : both = V i * V (!i) := by
  cases i
  · rfl
  · exact mul_comm _ _

theorem restrictPoint {A : Type} [CommRing A] (i : Bool) (p : S →+* A)
    (u : IsUnit (p both)) (a : ℚ[X] →+* A) (ha : p (V (!i)) = a X * p (V i)) :
    (divide both p u).comp (awayMap G (deg (!i)) (order i)) = a.comp (dehom i) := by
  apply ratioExt
  rw [RingHom.comp_apply,RingHom.comp_apply,evalRatio,ratio,awayMap_mk]
  apply u.mul_right_cancel
  have eq := clear both bothDeg p u 1 (V (!i) * V (!i)^1)
    (by simpa only [one_smul,pow_one] using SetLike.mul_mem_graded (deg (!i)) (deg (!i)))
  rw [pow_one (p both)] at eq
  refine eq.trans ?_
  rw [order i,map_mul,map_mul,pow_one,ha]
  ring

theorem factor {A : Type} [CommRing A] (i : Bool) (p : S →+* A)
    (u : IsUnit (p both)) (a : ℚ[X] →+* A) (ha : p (V (!i)) = a X * p (V i)) :
    spMap a ≫ chart i =
      spMap (divide both p u) ≫ Proj.awayι G both bothDeg (by decide) := by
  have h := restrictPoint i p u a ha
  rw [chart,← Category.assoc,spMap,spMap,← Spec.map_comp,← CommRingCat.ofHom_comp,← h,
    CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,Proj.SpecMap_awayMap_awayι]

theorem overlap (A : Type) [CommRing A] (a b : ℚ[X] →+* A) (e : a X * b X = 1) :
    spMap a ≫ chart false = spMap b ≫ chart true := by
  let p := a.comp (sub false)
  have f : p (V false) = 1 := by simp [p,den]
  have t : p (V true) = a X :=
    congrArg a (num false)
  have u : IsUnit (p both) := by
    rw [both,map_mul,f,t,one_mul]
    exact isUnit_of_mul_isUnit_left (by rw [e]; exact isUnit_one : IsUnit (a X * b X))
  refine (factor false p u a ?_).trans (factor true p u b ?_).symm
  · exact t.trans (by rw [f,mul_one])
  · exact f.trans (by rw [t,mul_comm,e])

/-- The honest two standard opens of Proj ℚ[U,V]. -/
def line : R27Smooth62.Line := ⟨Proj G,π,separated,chart,opened,overlap⟩

open R27Classification58 R27Pencil59 R27Marked61 R27Smooth62 Blowup60
open Row27 Seat54

theorem onTower {f : R} (T : Blowup60.Tower f) (tr : Transcendental ℚ f) :
    let z := select T
    let P := pencil line z
    Glued z.y line P.g ∧ Compared P tr ∧ Smooth P.p :=
  reachedSmooth line T tr

theorem assembled (tv : TVSpec) (U : Blowup60.SectorTowers)
    (sector : SectorWork line U) (V : Blowup60.PlaneTowers)
    (plane : PlaneWork line V) : PolynomialValues.Statement :=
  R27Smooth62.application line tv U sector V plane

end R27Line62
