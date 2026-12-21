import R27Terminal63Critical
import R27Successor63

/-! Controls and Jacobian identities over the actual saturated rings.
No inversion of an exceptional parameter in either chart. -/
noncomputable section
namespace R27Canonical64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem further : Further := by
  intro f hn x hx supp
  obtain ⟨y,_,a,m,p⟩ := Successor63.produce hn x hx supp
  exact ⟨y,a,m,p⟩

theorem zeroMass {f : BinaryPolynomial} {y : State f} {hn : 0 < f.totalDegree}
    (v : Successor.valid f hn y) (h : mass y = 0) : free y := by
  by_contra ne
  obtain ⟨z,a,m,p⟩ := further f hn y v (Set.nonempty_iff_ne_empty.mpr ne)
  have st : step y z (Module.finrank ℚ a.K) a.k := ⟨a,m,p,rfl,rfl⟩
  obtain ⟨d,k,e,_⟩ := stepLaw st
  have pos : 0 < Module.finrank ℚ a.K * a.k ^ 2 := by positivity
  omega

theorem linear :
    let f : BinaryPolynomial := MvPolynomial.X 0
    let x := (projective61 f Origin62.legal).1
    Nonempty (Trace x) ∧ ¬ free x ∧ mass x = 1 ∧ Nonempty (Centre x) ∧
    ∀ a : Centre x, ∃ (y : State f) (m : Modification a y), Nonempty (Presentation a m) ∧
      step x y 1 1 ∧ mass y = 0 ∧ free y ∧
      ∃ p : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) x y,
        let t := Classical.choice (Trace.history Origin62.legal p)
        t.pt = eta y (oldIndex y t) := by
  intro f x
  have beginX : Successor.valid f Origin62.legal x := .refl
  have mx : mass x = 1 := xMass
  refine ⟨Trace.history Origin62.legal beginX,origin_obstruction _ Origin62.legal,mx,
    Successor.beginsWithCentre f Origin62.legal,?_⟩
  intro a
  obtain ⟨y,m,p⟩ := Successor63.atCentre Origin62.legal x beginX a
  have s : step x y (Module.finrank ℚ a.K) a.k := ⟨a,m,p,rfl,rfl⟩
  obtain ⟨d,k,e,_⟩ := stepLaw s
  have le : Module.finrank ℚ a.K * a.k^2 ≤ 1 := by omega
  have dk : Module.finrank ℚ a.K = 1 ∧ a.k = 1 := by
    have dd := Nat.le_mul_of_pos_right (Module.finrank ℚ a.K) (pow_pos k 2)
    have kk := Nat.le_mul_of_pos_left (a.k^2) d
    have kk' : a.k ≤ a.k^2 := by simpa [sq] using Nat.le_mul_of_pos_left a.k k
    omega
  rw [dk.1,dk.2] at s e
  have z : mass y = 0 := by norm_num at e; omega
  have path : Successor.valid f Origin62.legal y := .tail beginX ⟨1,1,s⟩
  exact ⟨y,m,p,s,z,zeroMass path z,path,oldPoint y _⟩

theorem blocked :
    (¬ Nonempty (Σ x : State 0, Origin x)) ∧
      ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree), ¬ free (projective61 f hn).1 :=
  ⟨Origin62.noOrigin,origin_obstruction⟩

namespace Jacobian
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The two orders of the same old pair fix the reciprocal sign. -/
theorem forward (d : R → M) (prod : ∀ x y, d (x*y) = x • d y + y • d x)
    (b : M →ₗ[R] M →ₗ[R] N) (alt : ∀ z, b z z = 0)
    {u v t : R} (e : u*t = v) :
    b (d u) (d v) = u • b (d u) (d t) := by
  rw [← e,prod,map_add,map_smul,map_smul,alt,smul_zero,add_zero]

theorem reverse (d : R → M) (prod : ∀ x y, d (x*y) = x • d y + y • d x)
    (b : M →ₗ[R] M →ₗ[R] N) (alt : ∀ z, b z z = 0)
    {u v s : R} (e : v*s = u) :
    b (d u) (d v) = (-v) • b (d v) (d s) := by
  have a := alt (d u + d v)
  rw [map_add b,LinearMap.add_apply,map_add,map_add,alt,alt,zero_add,add_zero] at a
  rw [eq_neg_of_add_eq_zero_left a,forward d prod b alt e,neg_smul]

theorem overlap (d : R → M) (prod : ∀ x y, d (x*y) = x • d y + y • d x)
    (b : M →ₗ[R] M →ₗ[R] N) (alt : ∀ z, b z z = 0)
    {u v t s : R} (e : u*t = v) (inv : t*s = 1) :
    b (d v) (d s) = (-s) • b (d u) (d t) := by
  have one : d 1 = 0 := by
    have h := prod 1 1
    rw [one_mul,one_smul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  have ds : d s = -(s*s) • d t := by
    have h := prod t s
    rw [inv,one] at h
    have g := congrArg (s • ·) h.symm
    rw [smul_add,smul_smul,smul_smul,mul_comm s t,inv,one_smul,smul_zero] at g
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left g
  have co : t * (-(s*s)) = -s := by rw [mul_neg,← mul_assoc,inv,one_mul]
  rw [← e,prod,ds,map_add b,LinearMap.add_apply,map_smul b,map_smul b,
    LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,alt,
    smul_zero,smul_zero,zero_add,smul_smul,co]

open Origin62.Rees
variable {A : Subring Kxy} (I : Ideal A) (u v : A)
theorem saturatedPair (hu : u ∈ I) (hv : v ∈ I) (nu : u.val ≠ 0) (nv : v.val ≠ 0) :
    base I u u ∈ (C I u)⁰ ∧ base I v v ∈ (C I v)⁰ ∧
    base I u u * coeff I u v hv = base I u v ∧
    base I v v * coeff I v u hu = base I v u ∧
    (∀ z : C I u, ∃ n : ℕ, ∃ a ∈ I ^ n, z * base I u u ^ n = base I u a) ∧
    (∀ z : C I v, ∃ n : ℕ, ∃ a ∈ I ^ n, z * base I v v ^ n = base I v a) :=
  ⟨regular I u nu,regular I v nv,clears I u nu v hv,clears I v nv u hu,
    clearPower I u hu nu,clearPower I v hv nv⟩

theorem reciprocal (hu : u ∈ I) (hv : v ∈ I) (nu : u.val ≠ 0) (nv : v.val ≠ 0)
    (f : A →+* R) (reg : f u ∈ R⁰) (g : C I u →+* R) (h : C I v →+* R)
    (eg : g.comp (base I u) = f) (eh : h.comp (base I v) = f)
    (d : R → M) (prod : ∀ x y, d (x*y) = x • d y + y • d x)
    (b : M →ₗ[R] M →ₗ[R] N) (alt : ∀ z, b z z = 0) :
    let t := g (coeff I u v hv)
    let s := h (coeff I v u hu)
    t*s = 1 ∧ b (d (f u)) (d (f v)) = f u • b (d (f u)) (d t) ∧
    b (d (f u)) (d (f v)) = (-f v) • b (d (f v)) (d s) ∧
    b (d (f v)) (d s) = (-s) • b (d (f u)) (d t) := by
  intro t s
  have it : t*s = 1 := two I u f hu nu reg v hv nv g h eg eh
  have gu (a : A) : g (base I u a) = f a := DFunLike.congr_fun eg _
  have hv' (a : A) : h (base I v a) = f a := DFunLike.congr_fun eh _
  have a := congrArg g (clears I u nu v hv)
  have c := congrArg h (clears I v nv u hu)
  rw [map_mul,gu,gu] at a
  rw [map_mul,hv',hv'] at c
  exact ⟨it,forward d prod b alt a,reverse d prod b alt c,overlap d prod b alt a it⟩

end Jacobian
end R27Canonical64
