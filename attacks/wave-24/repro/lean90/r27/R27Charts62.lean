import Mathlib

/-! Explicit degree-zero localizations for the plane and the moving chart. -/
noncomputable section
namespace Origin62
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1500000

abbrev Tri (R : Type) [CommRing R] := MvPolynomial (Fin 3) R
abbrev Bi (R : Type) [CommRing R] := MvPolynomial (Fin 2) R
abbrev gr (R : Type) [CommRing R] := homogeneousSubmodule (Fin 3) R
abbrev plane (R : Type) [CommRing R] := Proj (gr R)

variable {R : Type} [CommRing R]

theorem rescale {S : Type} [CommRing S] (a b : Tri R →+* S) (t : S)
    (hc : ∀ r, a (C r) = b (C r)) (hx : ∀ i, a (X i) = b (X i) * t)
    {p : Tri R} {n : ℕ} (hp : p.IsHomogeneous n) :
    a p = b p * t ^ n := by
  rw [p.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : monomial d (p.coeff d) =
      C (p.coeff d) * ∏ i ∈ d.support, (X i : Tri R) ^ d i := by
    exact MvPolynomial.monomial_eq
  rw [e, map_mul, map_mul b, hc, map_prod, map_prod, hp.degree_eq_sum_deg_support hd]
  simp only [map_pow, hx, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

/-- A denominator H and two linear numerators, with an explicit dehomogenization. -/
structure Frame (R : Type) [CommRing R] where
  H : Tri R
  lin : H.IsHomogeneous 1
  l : Fin 2 → Tri R
  deg : ∀ j, (l j).IsHomogeneous 1
  d : Tri R →+* Bi R
  hc : ∀ r, d (C r) = C r
  unit : d H = 1
  var : ∀ j, d (l j) = X j
  back : ∀ {S : Type} [CommRing S] (a : Tri R →+* S) (t : S),
    a H * t = 1 → ∀ i, eval₂Hom (a.comp C) (fun j => a (l j) * t) (d (X i)) = a (X i) * t

namespace Frame
variable (F : Frame R)

def incl : Away (gr R) F.H →+* Localization.Away F.H where
  toFun := HomogeneousLocalization.val
  map_zero' := val_zero
  map_add' := val_add
  map_one' := val_one
  map_mul' := val_mul

def read : Away (gr R) F.H →+* Bi R :=
  (IsLocalization.Away.lift F.H (show IsUnit (F.d F.H) by rw [F.unit]; exact isUnit_one)).comp F.incl

def frac {n : ℕ} {p : Tri R} (hp : p.IsHomogeneous n) : Away (gr R) F.H :=
  Away.mk (gr R) F.lin n p (by simpa [smul_eq_mul] using hp)

theorem clearFrac {n : ℕ} {p : Tri R} (hp : p.IsHomogeneous n) :
    let a := algebraMap (Tri R) (Localization.Away F.H)
    F.incl (F.frac hp) * a F.H ^ n = a p := by
  dsimp only
  rw [← map_pow]
  unfold frac incl
  simp only [RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  erw [Away.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

theorem read_frac {n : ℕ} {p : Tri R} (hp : p.IsHomogeneous n) :
    F.read (F.frac hp) = F.d p := by
  let l : Localization.Away F.H →+* Bi R :=
    IsLocalization.Away.lift F.H (show IsUnit (F.d F.H) by rw [F.unit]; exact isUnit_one)
  have h := congrArg l (F.clearFrac hp)
  rw [map_mul, map_pow, show ∀ z, l (algebraMap (Tri R) _ z) = F.d z from
    fun z => IsLocalization.Away.lift_eq _ _ z, F.unit, one_pow, mul_one] at h
  exact h.trans (IsLocalization.Away.lift_eq _ _ _)

theorem injective : Function.Injective F.read := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (gr R) F.lin x
  have h : p.IsHomogeneous n := by simpa [smul_eq_mul] using hp
  change F.read (F.frac h) = 0 at hx
  rw [F.read_frac] at hx
  let a := algebraMap (Tri R) (Localization.Away F.H)
  let t : Localization.Away F.H := IsLocalization.Away.invSelf F.H
  have ht : a F.H * t = 1 := IsLocalization.Away.mul_invSelf _
  let b := eval₂Hom (a.comp C) (fun j => a (F.l j) * t)
  have hz := rescale (b.comp F.d) a t
    (by intro r; rw [RingHom.comp_apply,F.hc]; exact eval₂Hom_C _ _ _)
    (F.back a t ht) h
  rw [RingHom.comp_apply,hx,map_zero,← F.clearFrac h,mul_assoc,← mul_pow,ht,one_pow,mul_one] at hz
  apply HomogeneousLocalization.val_injective (Submonoid.powers F.H)
  rw [val_zero]
  exact hz.symm

theorem surjective : Function.Surjective F.read := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨_,(F.read_frac (isHomogeneous_C _ r)).trans (F.hc r)⟩
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by rw [map_add,ha,hb]⟩
  | mul_X p j ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a * F.frac (F.deg j),by rw [map_mul,ha,F.read_frac,F.var]⟩

def equiv : Away (gr R) F.H ≃+* Bi R :=
  RingEquiv.ofBijective F.read ⟨F.injective,F.surjective⟩

def iso : Spec (.of (Bi R)) ≅ (Proj.basicOpen (gr R) F.H).toScheme :=
  Scheme.Spec.mapIso F.equiv.toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec _ _ F.lin Nat.one_pos).symm

def embed : Spec (.of (Bi R)) ⟶ plane R := F.iso.hom ≫ (Proj.basicOpen (gr R) F.H).ι

instance : IsOpenImmersion F.embed := by unfold embed; infer_instance
end Frame

def std (i : Fin 3) : Frame R where
  H := X i
  lin := isHomogeneous_X _ _
  l j := X (i.succAbove j)
  deg _ := isHomogeneous_X _ _
  d := eval₂Hom C (i.insertNth 1 X)
  hc := eval₂Hom_C _ _
  unit := by rw [eval₂Hom_X', Fin.insertNth_apply_same]
  var := by intro j; rw [eval₂Hom_X', Fin.insertNth_apply_succAbove]
  back := by
    intro S _ a t h k
    rw [eval₂Hom_X']
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i k
    · rw [Fin.insertNth_apply_same, map_one, h]
    · rw [Fin.insertNth_apply_succAbove, eval₂Hom_X']

def infinity (R : Type) [CommRing R] : Frame R := std 2

def moving (c : R) : Frame R where
  H := X 1 - C c * X 0
  lin := (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul c)
  l := ![X 2, X 0]
  deg := by intro i; fin_cases i <;> exact isHomogeneous_X _ _
  d := eval₂Hom C ![X 1, 1 + C c * X 1, X 0]
  hc := eval₂Hom_C _ _
  unit := by simp
  var := by intro j; fin_cases j <;> simp
  back := by
    intro S _ a t h k
    rw [map_sub,map_mul] at h
    fin_cases k <;> simp [eval₂Hom_X']
    linear_combination -h

theorem coordinateOpen (R : Type) [CommRing R] (i : Fin 3) :
    Nonempty (Spec (.of (Bi R)) ≅ (Proj.basicOpen (gr R) (X i)).toScheme) :=
  ⟨(std i).iso⟩
end Origin62
