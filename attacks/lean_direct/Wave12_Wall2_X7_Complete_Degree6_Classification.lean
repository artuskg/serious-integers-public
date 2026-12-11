import Mathlib
import FourTermEquation

/-! # Low-degree curves on the diagonal Fermat septic

The module proves the symmetric construction, parameter field, Jacobian criterion at
geometric points, line Gram rank, integral pairing certificate, and the cardinalities
of explicit quartic and sextic incidence families. The exhaustive upper bound for all
effective curve classes and the passage from arithmetic pairings to the geometric
Picard group are described in the accompanying report. -/

namespace Wave12.X7

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def e₁ {R : Type*} [CommRing R] (a b c d : R) := a+b+c+d
def e₂ {R : Type*} [CommRing R] (a b c d : R) := a*b+a*c+a*d+b*c+b*d+c*d
def e₃ {R : Type*} [CommRing R] (a b c d : R) := a*b*c+a*b*d+a*c*d+b*c*d
def f {R : Type*} [CommRing R] (s : R) := 7*s^3-7*s^2+1
def powerSum {R : Type*} [CommRing R] (a b c d : R) := a^7+b^7+c^7+d^7
def newton {R : Type*} [CommRing R] (h k l v : R) :=
  h^7-7*h^5*k+7*h^4*l+14*h^3*k^2-7*h^3*v-21*h^2*k*l-7*h*k^3+
  14*h*k*v+7*h*l^2+7*k^2*l-7*l*v

theorem newton_seven {R : Type*} [CommRing R] (a b c d : R) :
    powerSum a b c d = newton (e₁ a b c d) (e₂ a b c d) (e₃ a b c d) (a*b*c*d) := by
  unfold powerSum newton e₁ e₂ e₃
  ring

/-- Equality in every quotient in which the two defining equations hold. -/
theorem restriction {R : Type*} [CommRing R] (s a b c d : R)
    (hq : e₂ a b c d = s*(e₁ a b c d)^2)
    (hk : e₃ a b c d = (2*s-1)*(e₁ a b c d)^3) :
    powerSum a b c d = (e₁ a b c d)^7*f s := by
  rw [newton_seven, hq, hk]
  unfold newton f
  ring

theorem on_septic {R : Type*} [CommRing R] {s a b c d : R} (hs : f s = 0)
    (hq : e₂ a b c d = s*(e₁ a b c d)^2)
    (hk : e₃ a b c d = (2*s-1)*(e₁ a b c d)^3) : powerSum a b c d = 0 := by
  rw [restriction s a b c d hq hk, hs, mul_zero]

open Polynomial

noncomputable def paramPoly : ℚ[X] := 7*X^3-7*X^2+1

theorem param_discr : (⟨7,-7,0,1⟩ : Cubic ℤ).discr = 7^2 := by
  norm_num [Cubic.discr]

theorem param_degree : paramPoly.natDegree = 3 := by unfold paramPoly; compute_degree!

theorem param_no_rat_root (s : ℚ) : f s ≠ 0 := by
  intro hs
  have hn : s ≠ 0 := by rintro rfl; norm_num [f] at hs
  let p : ℤ[X] := X^3-7*X+7
  have hm : p.Monic := by
    unfold p Polynomial.Monic Polynomial.leadingCoeff
    rw [show (X^3-7*X+7 : ℤ[X]).natDegree = 3 by compute_degree!]
    norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_mul_X, coeff_X]
  have hr : aeval s⁻¹ p = 0 := by
    norm_num [p, map_ofNat]
    field_simp [hn]
    unfold f at hs
    linear_combination hs
  obtain ⟨n, heq, _⟩ := exists_integer_of_is_root_of_monic hm hr
  rw [heq] at hr
  have hi : n^3-7*n+7 = 0 := by
    exact_mod_cast (show (n : ℚ)^3-7*n+7 = 0 by simpa [p, map_ofNat] using hr)
  have h2 : (n : ZMod 2)^3-7*(n : ZMod 2)+7 = 0 := by
    simpa using congrArg (Int.castRingHom (ZMod 2)) hi
  exact (show ∀ x : ZMod 2, x^3-7*x+7 ≠ 0 by decide +kernel) _ h2

theorem param_irreducible : Irreducible paramPoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [param_degree]; decide +kernel
  · intro s; simpa [Polynomial.IsRoot, paramPoly, f] using param_no_rat_root s

theorem roots29 : ∀ s : ZMod 29, f s = 0 ↔ s = 2 ∨ s = 7 ∨ s = 21 := by decide +kernel
theorem roots71 : ∀ s : ZMod 71, f s = 0 ↔ s = 7 ∨ s = 28 ∨ s = 37 := by decide +kernel
theorem roots113 : ∀ s : ZMod 113, f s = 0 ↔ s = 37 ∨ s = 92 ∨ s = 98 := by decide +kernel

/-- The other two roots are polynomials in any one root. -/
theorem factor_over_root {R : Type*} [CommRing R] {s : R} (hs : f s = 0) (x : R) :
    f x = 7*(x-s)*(x-(2+2*s-7*s^2))*(x-(7*s^2-3*s-1)) := by
  unfold f at *
  linear_combination (-49*s^2+49*s*x-14*s+14*x+1)*hs

theorem param_splits {K : Type*} [Field K] [Algebra ℚ K] {s : K} (hs : f s = 0) :
    (paramPoly.map (algebraMap ℚ K)).Splits := by
  have hC : f (C s) = 0 := by simpa [f, C_ofNat] using congrArg (C : K →+* K[X]) hs
  have heq := factor_over_root hC (X : K[X])
  replace heq : paramPoly.map (algebraMap ℚ K) =
      C 7*(X-C s)*(X-C (2+2*s-7*s^2))*(X-C (7*s^2-3*s-1)) := by
    simpa [paramPoly, f, C_ofNat] using heq
  rw [heq]
  exact (((Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)).mul (.X_sub_C _)

theorem param_galois : Nat.card paramPoly.Gal = 3 ∧ IsCyclic paramPoly.Gal := by
  let : Fact (Irreducible paramPoly) := ⟨param_irreducible⟩
  let K := AdjoinRoot paramPoly
  have hr : f (AdjoinRoot.root paramPoly) = 0 := by
    have h := AdjoinRoot.mk_self (f := paramPoly)
    change AdjoinRoot.mk paramPoly (7*X^3-7*X^2+1) = 0 at h
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, AdjoinRoot.mk_X, f] using h
  have he := Polynomial.SplittingField.lift paramPoly (param_splits (K := K) hr)
  have hdim : Module.finrank ℚ K = 3 := by
    exact finrank_quotient_span_eq_natDegree.trans param_degree
  let : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis param_irreducible.ne_zero).finite
  have hle : Module.finrank ℚ paramPoly.SplittingField ≤ Module.finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := he.toLinearMap) he.injective
  have hd := Polynomial.Gal.prime_degree_dvd_card param_irreducible
    (by rw [param_degree]; decide +kernel)
  rw [param_degree] at hd
  have hc := Polynomial.Gal.card_of_separable param_irreducible.separable
  have hpos : 0 < Nat.card paramPoly.Gal := Nat.card_pos
  have h : Nat.card paramPoly.Gal = 3 := by omega
  exact ⟨h, isCyclic_of_prime_card h⟩
open scoped IntermediateField

/-- Splitting in the subfield generated by ζ + ζ⁻¹ for every primitive seventh root. -/
theorem real_cyclotomic_splitting {K : Type*} [Field K] [Algebra ℚ K] {ζ : K}
    (hz : IsPrimitiveRoot ζ 7) :
    (paramPoly.map (algebraMap ℚ (ℚ⟮ζ+ζ⁻¹⟯))).Splits := by
  let F := ℚ⟮ζ+ζ⁻¹⟯
  let t : F := ⟨_, IntermediateField.mem_adjoin_simple_self ℚ (ζ+ζ⁻¹)⟩
  have hn := hz.ne_zero (by decide +kernel : 7 ≠ 0)
  have hg := hz.geom_sum_eq_zero (by decide +kernel : 1 < 7)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hg
  have ht : t^3+t^2-2*t-1 = 0 := by
    apply Subtype.ext
    change (ζ+ζ⁻¹)^3+(ζ+ζ⁻¹)^2-2*(ζ+ζ⁻¹)-1=0
    field_simp
    linear_combination hg
  let s := (-2*t^2+t+6)/7
  apply param_splits (s := s)
  unfold f s
  field_simp
  linear_combination -(8*t^3-20*t^2-2*t+13)*ht

/-- Three square coefficients and one mixed coefficient of the quadric after
the last diagonal coordinate and its square coefficient have been normalized. -/
def signature {K : Type*} [Field K] (s : K) (d : Fin 3 → K) : (Fin 3 → K) × K :=
  (fun i => d i^2, (2-s⁻¹)*d 0)

theorem quadric_coefficients {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (a b c d : K) :
    (e₂ a b c d-s*(e₁ a b c d)^2)/(-s) =
    a^2+b^2+c^2+d^2+(2-s⁻¹)*(a*b+a*c+a*d+b*c+b*d+c*d) := by
  unfold e₁ e₂
  field_simp
  ring

theorem signature_injective {K I : Type*} [Field K] {r : I → K} (hr : Function.Injective r)
    {ζ : K} (hz : IsPrimitiveRoot ζ 7) :
    Function.Injective (fun p : I × (Fin 3 → Fin 7) =>
      signature (r p.1) (fun i => ζ^(p.2 i).val)) := by
  rintro ⟨i,d⟩ ⟨j,e⟩ he
  have hm (a : Fin 7) : (ζ^a.val)^7 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hpow (k : Fin 3) : ζ^(d k).val = ζ^(e k).val := by
    have h2 := congrFun (congrArg Prod.fst he) k
    change (ζ^(d k).val)^2 = (ζ^(e k).val)^2 at h2
    calc ζ^(d k).val = ((ζ^(d k).val)^2)^4 := by
           rw [← pow_mul, show 2*4 = 7+1 by decide +kernel, pow_succ, hm, one_mul]
         _ = ((ζ^(e k).val)^2)^4 := by rw [h2]
         _ = ζ^(e k).val := by
           rw [← pow_mul, show 2*4 = 7+1 by decide +kernel, pow_succ, hm, one_mul]
  have de : d = e := funext fun k => Fin.ext (hz.pow_inj (d k).isLt (e k).isLt (hpow k))
  subst e
  have hmix := congrArg Prod.snd he
  change (2-(r i)⁻¹)*ζ^(d 0).val = (2-(r j)⁻¹)*ζ^(d 0).val at hmix
  have hparam := mul_right_cancel₀ (pow_ne_zero _ (hz.ne_zero (by decide +kernel))) hmix
  have hij := hr (inv_injective (sub_right_injective hparam))
  exact Prod.ext hij rfl

theorem distinct_quadrics {K : Type*} [Field K] {r : Fin 3 → K} (hr : Function.Injective r)
    {ζ : K} (hz : IsPrimitiveRoot ζ 7) :
    (Set.range (fun p : Fin 3 × (Fin 3 → Fin 7) =>
      signature (r p.1) (fun i => ζ^(p.2 i).val))).ncard = 1029 := by
  rw [Set.ncard_range_of_injective (signature_injective hr hz)]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod]

/-- The Koszul resolution of a (2,3) complete intersection has this Euler polynomial.
Its linear and constant terms give degree six and arithmetic genus four. -/
theorem koszul_polynomial (n : ℚ) :
    let P := fun t : ℚ => (t+3)*(t+2)*(t+1)/6
    P n-P (n-2)-P (n-3)+P (n-5) = 6*n+(1-4) := by dsimp; ring
/-- A field of characteristic zero containing a primitive seventh root already has all three
parameters. The root set is the one attached to the actual rational polynomial. -/
theorem three_parameters {K : Type*} [Field K] [Algebra ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 7) :
    Fintype.card (paramPoly.rootSet (ℚ⟮ζ+ζ⁻¹⟯)) = 3 :=
  (Polynomial.card_rootSet_eq_natDegree param_irreducible.separable
    (real_cyclotomic_splitting hζ)).trans param_degree

/-- Exact count for the root set of the rational cubic itself. The normalization
and the mixed coefficient live in the ambient field containing the seventh roots. -/
theorem cyclotomic_quadric_count {K : Type*} [Field K] [Algebra ℚ K] {ζ : K}
    (hz : IsPrimitiveRoot ζ 7) :
    let F := ℚ⟮ζ+ζ⁻¹⟯
    (Set.range (fun p : (paramPoly.rootSet F) × (Fin 3 → Fin 7) =>
      signature ((p.1.val : F) : K) (fun i => ζ^(p.2 i).val))).ncard = 1029 := by
  let F := ℚ⟮ζ+ζ⁻¹⟯
  let r : (paramPoly.rootSet F) → K := fun s => (s.val : F)
  have hr : Function.Injective r := fun _ _ h => Subtype.ext (Subtype.ext h)
  change (Set.range (fun p : (paramPoly.rootSet F) × (Fin 3 → Fin 7) =>
    signature (r p.1) (fun i => ζ^(p.2 i).val))).ncard = 1029
  rw [Set.ncard_range_of_injective (signature_injective hr hz), Nat.card_eq_fintype_card,
    Fintype.card_prod, three_parameters hz]
  decide +kernel

/-- An arbitrary extension of a listed finite field has exactly the same three parameter roots. -/
private theorem good_root_transfer {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (hfac : ∀ x : (ZMod p)[X], f x = 7*(x-C a)*(x-C b)*(x-C c))
    {K : Type*} [Field K] [Algebra (ZMod p) K] (h7 : (7 : ZMod p) ≠ 0) (s : K) :
    f s = 0 ↔ s = algebraMap _ _ a ∨ s = algebraMap _ _ b ∨ s = algebraMap _ _ c := by
  have eqn := congrArg (aeval s : (ZMod p)[X] →ₐ[ZMod p] K) (hfac X)
  simp only [f, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X, aeval_C] at eqn
  have hn : (7 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap (ZMod p) K)).mpr h7
  unfold f
  rw [eqn]
  simp [hn, mul_eq_zero, sub_eq_zero, or_assoc]

section SplitPrimes

local instance : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩

theorem roots29_ext {K : Type*} [Field K] [Algebra (ZMod 29) K] (s : K) :
    f s = 0 ↔ s = 2 ∨ s = 7 ∨ s = 21 := by
  have fac (x : (ZMod 29)[X]) : f x = 7*(x-C 2)*(x-C 7)*(x-C 21) := by
    have h0 := congrArg (C : ZMod 29 →+* (ZMod 29)[X])
      (show 7*(2:ZMod 29)*7*21 = -1 by decide +kernel)
    have h1 := congrArg (C : ZMod 29 →+* (ZMod 29)[X])
      (show 7*((2:ZMod 29)*7+2*21+7*21) = 0 by decide +kernel)
    have h2 := congrArg (C : ZMod 29 →+* (ZMod 29)[X])
      (show 7*((2:ZMod 29)+7+21) = 7 by decide +kernel)
    simp only [map_mul, map_add, map_neg, map_zero, map_one, C_ofNat] at h0 h1 h2 ⊢
    unfold f
    linear_combination h0-x*h1+x^2*h2
  simpa only [map_ofNat] using good_root_transfer 2 7 21 fac (by decide +kernel) s

theorem roots71_ext {K : Type*} [Field K] [Algebra (ZMod 71) K] (s : K) :
    f s = 0 ↔ s = 7 ∨ s = 28 ∨ s = 37 := by
  have fac (x : (ZMod 71)[X]) : f x = 7*(x-C 7)*(x-C 28)*(x-C 37) := by
    have h0 := congrArg (C : ZMod 71 →+* (ZMod 71)[X])
      (show 7*(7:ZMod 71)*28*37 = -1 by decide +kernel)
    have h1 := congrArg (C : ZMod 71 →+* (ZMod 71)[X])
      (show 7*((7:ZMod 71)*28+7*37+28*37) = 0 by decide +kernel)
    have h2 := congrArg (C : ZMod 71 →+* (ZMod 71)[X])
      (show 7*((7:ZMod 71)+28+37) = 7 by decide +kernel)
    simp only [map_mul, map_add, map_neg, map_zero, map_one, C_ofNat] at h0 h1 h2 ⊢
    unfold f
    linear_combination h0-x*h1+x^2*h2
  simpa only [map_ofNat] using good_root_transfer 7 28 37 fac (by decide +kernel) s

theorem roots113_ext {K : Type*} [Field K] [Algebra (ZMod 113) K] (s : K) :
    f s = 0 ↔ s = 37 ∨ s = 92 ∨ s = 98 := by
  have fac (x : (ZMod 113)[X]) : f x = 7*(x-C 37)*(x-C 92)*(x-C 98) := by
    have h0 := congrArg (C : ZMod 113 →+* (ZMod 113)[X])
      (show 7*(37:ZMod 113)*92*98 = -1 by decide +kernel)
    have h1 := congrArg (C : ZMod 113 →+* (ZMod 113)[X])
      (show 7*((37:ZMod 113)*92+37*98+92*98) = 0 by decide +kernel)
    have h2 := congrArg (C : ZMod 113 →+* (ZMod 113)[X])
      (show 7*((37:ZMod 113)+92+98) = 7 by decide +kernel)
    simp only [map_mul, map_add, map_neg, map_zero, map_one, C_ofNat] at h0 h1 h2 ⊢
    unfold f
    linear_combination h0-x*h1+x^2*h2
  simpa only [map_ofNat] using good_root_transfer 37 92 98 fac (by decide +kernel) s

end SplitPrimes
section Jacobian

variable {K : Type*} [Field K]

/-- Characteristics for which both repeated-coordinate eliminations and the quadric test work. -/
def Good (K : Type*) [Field K] : Prop :=
  (2 : K) ≠ 0 ∧ (39 : K) ≠ 0 ∧ (10228672 : K) ≠ 0 ∧ (197 : K) ≠ 0

theorem good_zero [CharZero K] : Good K := by unfold Good; norm_num

private theorem good_extension {k : Type*} [Field k] [Algebra k K] (h : Good k) : Good K := by
  rcases h with ⟨a,b,c,d⟩
  exact ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr a,
         by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr b,
         by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr c,
         by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr d⟩

local instance : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩

theorem good29 [Algebra (ZMod 29) K] : Good K := good_extension (k := ZMod 29) (by unfold Good; decide +kernel)
theorem good71 [Algebra (ZMod 71) K] : Good K := good_extension (k := ZMod 71) (by unfold Good; decide +kernel)
theorem good113 [Algebra (ZMod 113) K] : Good K := good_extension (k := ZMod 113) (by unfold Good; decide +kernel)

theorem quadric_parameter_regular (h : Good K) {s : K} (hs : f s = 0) : 8*s-3 ≠ 0 := by
  intro hq
  apply h.2.2.2
  unfold f at hs
  linear_combination 512*hs - (448*s^2-280*s-105)*hq

def qGrad (s h x : K) := (1-2*s)*h-x
def kGrad (s h k x : K) := x^2-h*x+k-3*(2*s-1)*h^2
def minor (s h k x y : K) := qGrad s h x*kGrad s h k y-qGrad s h y*kGrad s h k x

/-- The first-order terms when all four coordinates move in a prescribed direction. -/
theorem defining_differentials (s a b c d u v w z : K) :
    let A := C a+C u*X
    let B := C b+C v*X
    let D := C c+C w*X
    let E := C d+C z*X
    let h := e₁ a b c d
    let k := e₂ a b c d
    ((derivative (e₂ A B D E-C s*(e₁ A B D E)^2)).eval 0 =
      u*qGrad s h a+v*qGrad s h b+w*qGrad s h c+z*qGrad s h d) ∧
    ((derivative (e₃ A B D E-(2*C s-1)*(e₁ A B D E)^3)).eval 0 =
      u*kGrad s h k a+v*kGrad s h k b+w*kGrad s h k c+z*kGrad s h k d) := by
  dsimp only
  constructor <;> simp [e₁, e₂, e₃, qGrad, kGrad, derivative_mul, derivative_pow,
    eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat] <;> ring

private theorem no_three_plus_one {u v : K} (h : Good K)
    (hp : 3*u^7+v^7 = 0) (hc : 10*u^3+6*u^2*v+3*u*v^2+v^3 = 0) : u = 0 ∧ v = 0 := by
  by_cases hu : u = 0
  · exact ⟨hu, by simpa [hu] using hp⟩
  exfalso
  let t := v/u
  have p : t^7+3 = 0 := by dsimp [t]; field_simp; linear_combination hp
  have q : t^3+3*t^2+6*t+10 = 0 := by dsimp [t]; field_simp; linear_combination hc
  apply h.2.2.1
  linear_combination (-8263*t^2+4152*t+21294)*p +
    (8263*t^6-28941*t^5+15951*t^4+43163*t^3+64215*t^2-611133*t+1016479)*q

private theorem no_two_pairs {s u v : K} (h : Good K)
    (hp : 2*(u^7+v^7) = 0) (hc : 2*(u+v)*(2*u^2+u*v+2*v^2) = 0)
    (hq : u^2+4*u*v+v^2 = s*(2*u+2*v)^2) : u = 0 ∧ v = 0 := by
  have hp' := (mul_eq_zero.mp hp).resolve_left h.1
  by_cases hu : u = 0
  · exact ⟨hu, by simpa [hu] using hp'⟩
  exfalso
  rcases mul_eq_zero.mp hc with hh|hh
  · have hv : v = -u := by linear_combination (mul_eq_zero.mp hh).resolve_left h.1
    rw [hv] at hq
    have hz : (2:K)*u^2 = 0 := by linear_combination -hq
    exact (mul_ne_zero h.1 (pow_ne_zero _ hu)) hz
  · let t := v/u
    have p : t^7+1 = 0 := by dsimp [t]; field_simp; linear_combination hp'
    have q : 2*t^2+t+2 = 0 := by dsimp [t]; field_simp; linear_combination hh
    apply h.2.1
    linear_combination (19-2*t)*p + (t^6-10*t^5+4*t^4+8*t^3-8*t^2-4*t+10)*q

/-- Every nonzero geometric solution has a nonzero maximal minor of the actual Jacobian.
All four homogeneous charts are covered at once. -/
theorem jacobian (h : Good K) {s a b c d : K} (hs : f s = 0)
    (hq : e₂ a b c d = s*(e₁ a b c d)^2)
    (hk : e₃ a b c d = (2*s-1)*(e₁ a b c d)^3)
    (hn : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ i j : Fin 4, minor s (e₁ a b c d) (e₂ a b c d) (![a,b,c,d] i) (![a,b,c,d] j) ≠ 0 := by
  by_contra! hm
  have hp := on_septic hs hq hk
  have hr : (e₁ a b c d)^3-2*(e₁ a b c d)*(e₂ a b c d)+e₃ a b c d = 0 := by rw [hq,hk]; ring
  have triples (i j k : Fin 4) :
      let v := ![a,b,c,d]
      v i = v j ∨ v i = v k ∨ v j = v k := by
    let v := ![a,b,c,d]
    have hz : (v i-v j)*(v i-v k)*(v j-v k) = 0 := by
      unfold minor qGrad kGrad at hm
      dsimp only [v]
      linear_combination hm i j + hm j k + hm k i
    simpa [mul_eq_zero, sub_eq_zero, or_assoc, v] using hz
  have ha := triples 0 1 2
  have hb := triples 0 1 3
  have hd := triples 0 2 3
  change a = b ∨ a = c ∨ b = c at ha
  change a = b ∨ a = d ∨ b = d at hb
  change a = c ∨ a = d ∨ c = d at hd
  apply hn
  simp only [e₁, e₂, e₃] at hr hq
  unfold powerSum at hp
  by_cases hab : a = b
  · subst b
    rcases hd with h|h|h <;> first | subst c | subst d
    · obtain ⟨hu,hv⟩ := no_three_plus_one (u := a) (v := d) ‹Good K›
        (by linear_combination hp) (by linear_combination hr)
      exact ⟨hu,hu,hu,hv⟩
    · obtain ⟨hu,hv⟩ := no_three_plus_one (u := a) (v := c) ‹Good K›
        (by linear_combination hp) (by linear_combination hr)
      exact ⟨hu,hu,hv,hu⟩
    · obtain ⟨hu,hv⟩ := no_two_pairs (s := s) (u := a) (v := d) ‹Good K›
        (by linear_combination hp) (by linear_combination hr) (by linear_combination hq)
      exact ⟨hu,hu,hv,hv⟩
  · rcases ha.resolve_left hab with h|h <;> subst c
    all_goals rcases hb.resolve_left hab with h|h <;> subst d
    · obtain ⟨hu,hv⟩ := no_three_plus_one (u := a) (v := b) ‹Good K›
        (by linear_combination hp) (by linear_combination hr)
      exact ⟨hu,hv,hu,hu⟩
    · obtain ⟨hu,hv⟩ := no_two_pairs (s := s) (u := a) (v := b) ‹Good K›
        (by linear_combination hp) (by linear_combination hr) (by linear_combination hq)
      exact ⟨hu,hv,hu,hv⟩
    · obtain ⟨hu,hv⟩ := no_two_pairs (s := s) (u := a) (v := b) ‹Good K›
        (by linear_combination hp) (by linear_combination hr) (by linear_combination hq)
      exact ⟨hu,hv,hv,hu⟩
    · obtain ⟨hu,hv⟩ := no_three_plus_one (u := b) (v := a) ‹Good K›
        (by linear_combination hp) (by linear_combination hr)
      exact ⟨hv,hu,hu,hu⟩

end Jacobian
def planeQuartic {R : Type*} [CommRing R] (a b c : R) :=
  let h := a+b+c
  (h^2-(a*b+a*c+b*c))^2+h*a*b*c

def planePartial {R : Type*} [CommRing R] (a b c : R) :=
  let h := a+b+c
  2*(h^2-(a*b+a*c+b*c))*(h+a)+a*b*c+h*b*c

theorem quartic_differential {K : Type*} [Field K] (a b c u v w : K) :
    (derivative (planeQuartic (C a+C u*X) (C b+C v*X) (C c+C w*X))).eval 0 =
    u*planePartial a b c+v*planePartial b a c+w*planePartial c b a := by
  simp [planeQuartic,planePartial,derivative_mul,derivative_pow,eval_add,eval_sub,eval_mul,eval_pow]
  ring

private theorem quartic_nullstellensatz {R : Type*} [CommRing R] (a b c : R) :
  624*a^7 =
    (156*a^4 - 234*a^3*b - 234*a^3*c + 418*a^2*b^2 + 842*a^2*b*c + 418*a^2*c^2 + 1182*a*b^3 + 2403*a*b^2*c + 2403*a*b*c^2 + 1182*a*c^3 + 484*b^4 + 1976*b^3*c + 2460*b^2*c^2 + 1976*b*c^3 + 484*c^4)*planePartial a b c +
    (-602*a^2*b^2 - 530*a^2*b*c - 642*a*b^3 - 1338*a*b^2*c - 1346*a*b*c^2 - 624*a*c^3 - 242*b^4 - 737*b^3*c - 905*b^2*c^2 - 986*b*c^3)*planePartial b a c +
    (-530*a^2*b*c - 602*a^2*c^2 - 624*a*b^3 - 1346*a*b^2*c - 1338*a*b*c^2 - 642*a*c^3 - 986*b^3*c - 905*b^2*c^2 - 737*b*c^3 - 242*c^4)*planePartial c b a := by
  unfold planePartial
  ring

/-- The three partial derivatives have no common projective zero. -/
theorem quartic_jacobian {K : Type*} [Field K] (hg : Good K) (a b c : K)
    (hn : ¬(a=0 ∧ b=0 ∧ c=0)) :
    planePartial a b c ≠ 0 ∨ planePartial b a c ≠ 0 ∨ planePartial c b a ≠ 0 := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := h
  have H : (624 : K) ≠ 0 := by
    have h₂ := hg.1
    have h₃₉ := hg.2.1
    rw [show (624:K) = 2^4*39 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) h₃₉
  have sym (x y z : K) : planePartial x y z = planePartial x z y := by unfold planePartial; ring
  have fz (x y z : K) (fx : planePartial x y z = 0) (fy : planePartial y x z = 0)
      (fz : planePartial z y x = 0) : x = 0 := by
    have hh := quartic_nullstellensatz x y z
    rw [fx,fy,fz] at hh
    simpa [H] using hh
  exact hn ⟨fz _ _ _ ha hb hc, fz _ _ _ hb ha ((sym _ _ _).trans hc),
    fz _ _ _ hc ((sym _ _ _).trans hb) ha⟩
section ParametrizedOrbits

/-- The common seventh-power scalar has a unique representative with last diagonal entry one. -/
def normalizeDiagonal (v : Fin 4 → ZMod 7) (i : Fin 3) := v i.castSucc - v 3

theorem normalize_eq_iff (v w : Fin 4 → ZMod 7) :
    normalizeDiagonal v = normalizeDiagonal w ↔ ∃ c, ∀ i, w i = v i+c := by
  constructor
  · intro h
    refine ⟨w 3-v 3, ?_⟩
    intro i
    refine Fin.lastCases (by change w 3 = v 3+(w 3-v 3); abel) (fun j => ?_) i
    have he := congrFun h j
    unfold normalizeDiagonal at he
    calc w j.castSucc = (w j.castSucc - w 3) + w 3 := by abel
         _ = _ := by rw [← he]; abel
  · rintro ⟨c,h⟩; funext i; simp [normalizeDiagonal,h]

def symmetricFibre {K : Type*} [Field K] (s : K) (v : Fin 4 → K) : Prop :=
  e₂ (v 0) (v 1) (v 2) (v 3) = s*(e₁ (v 0) (v 1) (v 2) (v 3))^2 ∧
  e₃ (v 0) (v 1) (v 2) (v 3) = (2*s-1)*(e₁ (v 0) (v 1) (v 2) (v 3))^3

theorem permutations_fix_fibre {K : Type*} [Field K] (s : K) (v : Fin 4 → K)
    (σ : Equiv.Perm (Fin 4)) : symmetricFibre s (v ∘ σ) ↔ symmetricFibre s v := by
  have hdistinct (i j : Fin 4) (h : i ≠ j) : σ i ≠ σ j := σ.injective.ne h
  have h₁ := hdistinct 0 1 (by decide +kernel)
  have h₂ := hdistinct 0 2 (by decide +kernel)
  have h₃ := hdistinct 0 3 (by decide +kernel)
  have h₄ := hdistinct 1 2 (by decide +kernel)
  have h₅ := hdistinct 1 3 (by decide +kernel)
  have h₆ := hdistinct 2 3 (by decide +kernel)
  let h (a b c d : Fin 4) :=
    (e₁ (v a) (v b) (v c) (v d),e₂ (v a) (v b) (v c) (v d),e₃ (v a) (v b) (v c) (v d))
  suffices he : h (σ 0) (σ 1) (σ 2) (σ 3) = h 0 1 2 3 by
    change (h (σ 0) (σ 1) (σ 2) (σ 3)).2.1 = s*(h (σ 0) (σ 1) (σ 2) (σ 3)).1^2 ∧
      (h (σ 0) (σ 1) (σ 2) (σ 3)).2.2 = (2*s-1)*(h (σ 0) (σ 1) (σ 2) (σ 3)).1^3 ↔ _
    rw [he]; rfl
  dsimp only [h, e₁, e₂, e₃]
  generalize e0 : σ 0 = a at *
  generalize e1 : σ 1 = b at *
  generalize e2 : σ 2 = c at *
  generalize e3 : σ 3 = d at *
  have n0 : (⟨0, by decide +kernel⟩ : Fin 4) = 0 := rfl
  have n1 : (⟨1, by decide +kernel⟩ : Fin 4) = 1 := rfl
  have n2 : (⟨2, by decide +kernel⟩ : Fin 4) = 2 := rfl
  have n3 : (⟨3, by decide +kernel⟩ : Fin 4) = 3 := rfl
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | exact (h₃ rfl).elim |
      exact (h₄ rfl).elim | exact (h₅ rfl).elim | exact (h₆ rfl).elim | (simp only [n0,n1,n2,n3] <;> exact Prod.ext (by ring) (Prod.ext (by ring) (by ring)))


end ParametrizedOrbits
abbrev Grid := ZMod 7 × ZMod 7
abbrev Label := Fin 3 × Grid

/-- For each family, the two exponents after applying exponents
`(u,v,2u+2v,0)` to the four projective coordinates. -/
def exponents (i : Fin 3) (t : Grid) : Grid :=
  let (u,v) := t
  if i = 0 then (u-v, 2*u+2*v) else if i = 1 then (-u-2*v,v) else (u,-2*u-v)

theorem exponents_bijective (i : Fin 3) : Function.Bijective (exponents i) := by
  apply (Finite.injective_iff_bijective).mp
  revert i
  change ∀ i x y, exponents i x = exponents i y → x = y
  decide +kernel

/-- Agreement of the cyclic product of ratios between different pairings. -/
def cross (i j : Fin 3) (t : Grid) : Bool :=
  let (u,v) := t
  if i ≠ 2 ∧ j ≠ 2 then decide (u+3*v = 0)
  else if i ≠ 1 ∧ j ≠ 1 then decide (3*u+v = 0)
  else decide (u+v = 0)

def lineKernel (i j : Fin 3) (t : Grid) : ℤ :=
  if i = j then
    if t = 0 then -5 else if (exponents i t).1 = 0 ∨ (exponents i t).2 = 0 then 1 else 0
  else if cross i j t then 1 else 0

/-- Translation-invariant blocks. Coordinates index differences in the plane of order seven. -/
def blocks {R : Type*} (a : Fin 3 → Fin 3 → Grid → R) : Matrix Label Label R :=
  fun x y => a x.1 y.1 (y.2-x.2)

def gram : Matrix Label Label ℤ := blocks lineKernel

private def weights (diag parallel diagonal other incident skew : ℤ) (i j : Fin 3) (t : Grid) : ℤ :=
  if i = j then
    if t = 0 then diag
    else if (exponents i t).1 = 0 ∨ (exponents i t).2 = 0 then parallel
    else if (i ≠ 0 && cross i 0 t) || (i ≠ 1 && cross i 1 t) || (i ≠ 2 && cross i 2 t)
      then diagonal else other
  else if cross i j t then incident else skew

private def auxK := weights (-292) (-5) 9 2 (-9) 5
private def projK := weights 182 (-28) (-7) 14 (-16) 5

/-- Convolution on the 49 translations gives the matrix product. -/
private def conv (a b : Fin 3 → Fin 3 → Grid → ℤ) (i j : Fin 3) (d : Grid) : ℤ :=
  ∑ k, ∑ t, a i k t * b k j (d-t)

private theorem blocks_mul (a b : Fin 3 → Fin 3 → Grid → ℤ) :
    blocks a * blocks b = blocks (conv a b) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.mul_apply, blocks, conv]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  apply Fintype.sum_equiv (Equiv.subRight x) _ _
  intro t
  simp [sub_sub_sub_cancel_right]

/-- A bounded sum with one natural-number counter. The summand always receives
the original index, even in deeply nested enumeration certificates. -/
private def rangeSum (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => rangeSum a n + a n

private theorem rangeSum_eq (a : ℕ → ℤ) (n : ℕ) : rangeSum a n = ∑ j ∈ Finset.range n, a j := by
  induction n with
  | zero => simp [rangeSum]
  | succ n h => rw [rangeSum, h, Finset.sum_range_succ]

private def tabSum (n : ℕ) (a : Fin n → ℤ) : ℤ :=
  rangeSum (fun j => if h : j < n then a ⟨j,h⟩ else 0) n

private theorem tabSum_eq (n : ℕ) (a : Fin n → ℤ) : tabSum n a = ∑ j, a j := by
  rw [tabSum, rangeSum_eq, ← Fin.sum_univ_eq_sum_range]
  simp

private def tabConv (a b : Fin 3 → Fin 3 → Grid → ℤ) (i j : Fin 3) (d : Grid) : ℤ :=
  tabSum 3 fun k => tabSum 7 fun u => tabSum 7 fun v => a i k (u,v) * b k j (d-((u,v) : Grid))

private theorem conv_eq (a b : Fin 3 → Fin 3 → Grid → ℤ) (i j : Fin 3) (d : Grid) :
    conv a b i j d = tabConv a b i j d := by
  simp only [conv, tabConv, tabSum_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  apply Fintype.sum_equiv (Equiv.refl _ : ZMod 7 ≃ Fin 7) _ _
  intro u
  apply Fintype.sum_equiv (Equiv.refl _ : ZMod 7 ≃ Fin 7) _ _
  intro v
  rfl
/-- Signed evaluation at a large radix. The strict coefficient bound rules out carries. -/
private def pack (B : ℤ) : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, a => a 0 + B*pack B n (fun i => a i.succ)

private theorem pack_sum (B : ℤ) (n : ℕ) (a : Fin n → ℤ) :
    pack B n a = ∑ j, B^j.val*a j := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, Fin.sum_univ_succ]
    simp [Finset.mul_sum, pow_succ, mul_left_comm, mul_comm]

private theorem pack_zero {B : ℤ} (hB : 0 < B) (n : ℕ) (a : Fin n → ℤ)
    (hv : ∀ j, |a j| < B) (hz : pack B n a = 0) : ∀ j, a j = 0 := by
  induction n with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    rw [pack] at hz
    have h₀ : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨-pack B n (fun j => a j.succ), by linarith⟩ (hv _)
    rw [h₀, zero_add] at hz
    exact Fin.cases h₀ (ih _ (fun j => hv _) ((mul_eq_zero.mp hz).resolve_left hB.ne'))

private theorem packed_inverse {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (T : Matrix (Fin m) (Fin n) ℤ) (B U V : ℤ) (hB : 0 < B)
    (hu : ∀ i k, |A i k| ≤ U) (hv : ∀ k j, |T k j| ≤ V)
    (hsize : (m:ℤ)*U*V+1 < B)
    (hcheck : ∀ i, ∑ k, A i k * pack B n (T k) = B^i.val) : A*T = 1 := by
  ext i j
  let a (j : Fin n) := (A*T) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j
  apply sub_eq_zero.mp
  apply pack_zero hB n a _ _ j
  · intro l
    have hab : |(A*T) i l| ≤ (m:ℤ)*U*V := by
      rw [Matrix.mul_apply]
      calc |∑ k, A i k * T k l| ≤ ∑ k, |A i k * T k l| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _ : Fin m, U*V := Finset.sum_le_sum fun k _ => by
             rw [abs_mul]; exact mul_le_mul (hu i k) (hv k l) (abs_nonneg _) ((abs_nonneg _).trans (hu i k))
           _ = _ := by simp [mul_assoc]
    have he : |(1 : Matrix (Fin n) (Fin n) ℤ) i l| ≤ 1 := by
      by_cases h : i = l <;> simp [Matrix.one_apply, h]
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hab he)) hsize
  · rw [pack_sum]
    simp only [a, mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    calc ∑ j, B^j.val * (A*T) i j = ∑ j, ∑ k, A i k * (B^j.val * T k j) := by
           simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
         _ = ∑ k, A i k * pack B n (T k) := by rw [Finset.sum_comm]; simp [pack_sum, Finset.mul_sum]
         _ = B^i.val := hcheck _
         _ = _ := by simp [Matrix.one_apply]
private def firstSquare (i j : Fin 3) (t : Grid) := projK i j t-2
private def secondSquare (i j : Fin 3) (t : Grid) := 8-42*lineKernel i j t-projK i j t
/-- Common nonzero dilations reduce 49 translation differences to the origin
and eight projective directions. -/
private def dilation (a : Fin 6) (t : Grid) : Grid :=
  (((a.val+1:ℕ):ZMod 7)*t.1, ((a.val+1:ℕ):ZMod 7)*t.2)
private def dir (r : Fin 9) : Grid :=
  if r=0 then (0,0) else if r=1 then (0,1) else (1,((r.val-2:ℕ):ZMod 7))
private theorem dirs_cover : ∀ t : Grid, ∃ (a : Fin 6) (r : Fin 9), dilation a (dir r) = t := by decide +kernel
private theorem dil_inj : ∀ (a : Fin 6) (t u : Grid), dilation a t = dilation a u → t = u := by decide +kernel
private theorem dil_sub (a : Fin 6) (x y : Grid) :
    dilation a (x-y) = dilation a x - dilation a y := by
  ext <;> simp [dilation, mul_sub]

private def Radial (b : Fin 3 → Fin 3 → Grid → ℤ) : Prop :=
  ∀ (i j : Fin 3) (a : Fin 6) (t : Grid), b i j (dilation a t) = b i j t

private theorem conv_radial {b c : Fin 3 → Fin 3 → Grid → ℤ} (hb : Radial b) (hc : Radial c) :
    Radial (conv b c) := by
  intro i j a d
  unfold conv
  apply Finset.sum_congr rfl
  intro k _
  symm
  let e := Equiv.ofBijective (dilation a) (Finite.injective_iff_bijective.mp (dil_inj a))
  apply Fintype.sum_equiv e _ _
  intro t
  change _ = b i k (dilation a t)*c k j (dilation a d-dilation a t)
  rw [← dil_sub, hb, hc]

private def kernelRows : Array ℕ := #[
  0x2018020080200806008020180200806008020080201806008020080200806018020080200806008020180200806008020080201802008020080200801fb,
  0x200806008020080200802008020180200802008020080200806008060080200802008020080201802008020080200802008060080200802008020080201,
  0x200802008060080200806008020080200802008020080201802008020180200802008020080200802008060080200806008020080200802008020080201,
  0x200806008020080200802008020180200802008020080200806008060080200802008020080201802008020080200802008060080200802008020080201,
  0x2008020180200802018020080200802018060080600802008020180200802008060080601802008020080201802008020180200806008020080200801fb,
  0x200802008020080600802008020080600802008020080600802008020080600802008020080600802008020080600802008020080200802008020080201,
  0x200802008060080200806008020080200802008020080201802008020180200802008020080200802008060080200806008020080200802008020080201,
  0x200802008020080600802008020080600802008020080600802008020080600802008020080600802008020080600802008020080200802008020080201,
  0x2008020080201802008020080600802008020180200802008020080200802008020180200802008060080200802018020080200802018060180601805fb,
  0x1fb82602826027ee02825fb80a097ee0280a02809fb7ee0982602826097edfb80a0280a027ee09809fb826027ee0282602825fb80a0280a0280a02808dc,
  0x2057de05816058160581605815f7816058160581605816057de057de05816058160581605815f7816058160581605816057de05816058160581605815f7,
  0x205816057de05816057de0581605816058160581605815f781605815f781605816058160581605816057de05816057de0581605816058160581605815f7,
  0x2057de05816058160581605815f7816058160581605816057de057de05816058160581605815f7816058160581605816057de05816058160581605815f7,
  0x202825fb80a02825fb80a0280a09825fb7ee027ee0282602825fb82602826027ee027edfb8260980a02809fb82602809fb826027ee0280a0280a02808dc,
  0x20581605816057de0581605816057de0581605816057de0581605816057de0581605816057de0581605816057de058160581605816058160581605815f7,
  0x205816057de05816057de0581605816058160581605815f781605815f781605816058160581605816057de05816057de0581605816058160581605815f7,
  0x20581605816057de0581605816057de0581605816057de0581605816057de0581605816057de0581605816057de058160581605816058160581605815f7,
  0x20280a02825fb82602826027ee0282602809fb80a028260980a0280a0982602809fb80a02826027ee0282602825fb8260280a02809fb7edfb7edfb7ecdc,
  0x1e47e60e7e60e7920e7e5e4839f97920e83a0e839e4791f97e60e7e5f9791e483a0e83a0e791f9839e47e60e7920e7e60e7e5e483a0e83a0e83a0e83ab6,
  0x2057c205816058160581605815f0816058160581605816057c2057c205816058160581605815f0816058160581605816057c205816058160581605815f0,
  0x205816057c205816057c20581605816058160581605815f081605815f081605816058160581605816057c205816057c20581605816058160581605815f0,
  0x2057c205816058160581605815f0816058160581605816057c2057c205816058160581605815f0816058160581605816057c205816058160581605815f0,
  0x20e7e5e483a0e7e5e483a0e839f97e5e47920e7920e7e60e7e5e47e60e7e60e7920e791e47e5f983a0e839e47e60e839e47e60e7920e83a0e83a0e83ab6,
  0x20581605816057c20581605816057c20581605816057c20581605816057c20581605816057c20581605816057c2058160581605816058160581605815f0,
  0x205816057c205816057c20581605816058160581605815f081605815f081605816058160581605816057c205816057c20581605816058160581605815f0,
  0x20581605816057c20581605816057c20581605816057c20581605816057c20581605816057c20581605816057c2058160581605816058160581605815f0,
  0x20e83a0e7e5e47e60e7e60e7920e7e60e839e483a0e7e5f983a0e839f97e60e839e483a0e7e60e7920e7e60e7e5e47e60e83a0e839e4791e4791e4792b6,
  0x1e27de0c7de0c78a0c7dde2831f778a0c8320c831e2789f77de0c7ddf7789e28320c8320c789f7831e27de0c78a0c7de0c7dde28320c8320c8320c832b4,
  0x2037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba0380e0380e0380e0380dee,
  0x20380e037ba0380e037ba0380e0380e0380e0380e0380dee80e0380dee80e0380e0380e0380e0380e037ba0380e037ba0380e0380e0380e0380e0380dee,
  0x2037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba0380e0380e0380e0380dee,
  0x20c7dde28320c7dde28320c831f77dde278a0c78a0c7de0c7dde27de0c7de0c78a0c789e27ddf78320c831e27de0c831e27de0c78a0c8320c8320c832b4,
  0x20380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e0380e0380e0380e0380dee,
  0x20380e037ba0380e037ba0380e0380e0380e0380e0380dee80e0380dee80e0380e0380e0380e0380e037ba0380e037ba0380e0380e0380e0380e0380dee,
  0x20380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e0380e0380e0380e0380dee,
  0x20c8320c7dde27de0c7de0c78a0c7de0c831e28320c7ddf78320c831f77de0c831e28320c7de0c78a0c7de0c7dde27de0c8320c831e2789e2789e278ab4,
  0x1fa83dfa83dfa7e9fa83dfa7ea0f7e9fa7e9fa7e9fa7ea0f83dfa83e0f7e9fa7e9fa7e9fa7ea0f7e9fa83dfa7e9fa83dfa83dfa7e9fa7e9fa7e9fa7ea24,
  0x2037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba0380e0380e0380e0380dee,
  0x20380e037ba0380e037ba0380e0380e0380e0380e0380dee80e0380dee80e0380e0380e0380e0380e037ba0380e037ba0380e0380e0380e0380e0380dee,
  0x2037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba037ba0380e0380e0380e0380dee80e0380e0380e0380e037ba0380e0380e0380e0380dee,
  0x1fa83dfa7e9fa83dfa7e9fa7ea0f83dfa7e9fa7e9fa83dfa83dfa83dfa83dfa7e9fa7e9fa83e0f7e9fa7e9fa83dfa7e9fa83dfa7e9fa7e9fa7e9fa7ea24,
  0x20380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e0380e0380e0380e0380dee,
  0x20380e037ba0380e037ba0380e0380e0380e0380e0380dee80e0380dee80e0380e0380e0380e0380e037ba0380e037ba0380e0380e0380e0380e0380dee,
  0x20380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e037ba0380e0380e0380e0380e0380e0380dee,
  0x1fa7e9fa83dfa83dfa83dfa7e9fa83dfa7e9fa7e9fa83e0f7e9fa7ea0f83dfa7e9fa7e9fa83dfa7e9fa83dfa83dfa83dfa7e9fa7e9fa7e9fa7e9fa7ea24]
private def entry (n : ℕ) (i j : Fin 3) (d : Grid) : ℤ :=
  ((kernelRows[9*n+3*i.val+j.val]! >>> (10*(7*d.1.val+d.2.val))) % 1024 : ℕ) - (512 : ℤ)

private def convolutionRows : Array ℕ := #[
  0x1ff3c7ff3e00627ff3e00627fcf200627ff3dff3c80189ffcf7fcf200628018a006280189ff3c7fcf1ffcf7ff3e00627ff3dffcf7fcf1ff3c8018a00628018a00627fcf1ffcf80189ff3c7ff3e00627fcf200627ff3e00627ff3dff3c8018a00628018a00628018a00628018a04fa,
  0x200237fe4200238008e00238008e00238008e00238008dff908008e00238008e00238008e00238008e00237fe4200237fe4200238008e00238008e00238008e00238008dff908008e00238008e00238008e00238008e00237fe4200238008e00238008e00238008e00238008dff90,
  0x200238008e00237fe4200238008e00237fe4200238008e00238008e00238008e00238008e00238008dff908008e00238008dff908008e00238008e00238008e00238008e00238008e00237fe4200238008e00237fe4200238008e00238008e00238008e00238008e00238008dff90,
  0x200237fe4200238008e00238008e00238008e00238008dff908008e00238008e00238008e00238008e00237fe4200237fe4200238008e00238008e00238008e00238008dff908008e00238008e00238008e00238008e00237fe4200238008e00238008e00238008e00238008dff90,
  0x200627ff3dff3c8018a00627ff3dff3c8018a006280189ffcf7ff3dff3c7fcf200627fcf200627ff3e00627ff3dff3c7ff3e00627ff3e00627fcf200627fcf1ff3c7ff3dffcf8018a006280189ff3c7ff3e006280189ff3c7ff3e00627fcf200628018a00628018a00628018a04fa,
  0x200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00238008e00238008e00238008e00238008dff90,
  0x200238008e00237fe4200238008e00237fe4200238008e00238008e00238008e00238008e00238008dff908008e00238008dff908008e00238008e00238008e00238008e00238008e00237fe4200238008e00237fe4200238008e00238008e00238008e00238008e00238008dff90,
  0x200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00237fe4200238008e00238008e00238008e00238008e00238008e00238008dff90,
  0x200628018a00627ff3dff3c7ff3e00627ff3e00627fcf200627ff3e006280189ff3c8018a00627ff3dffcf8018a006280189ffcf7ff3e006280189ff3c8018a00627ff3e00627fcf200627ff3e00627ff3dff3c7ff3e00628018a006280189ff3c7fcf1ff3c7fcf1ff3c7fcf204fa,
  0x201268000200008000200008049a00008000201268000200008049a00008000200008000201268049a00008000200008000200008049a01268000200008000200008049a00008000201268000200008049a000080002000080002012680002000080002000080002000080001fa42,
  0x200008049a00008000200008000200008000200008000201268000200008000200008000200008000200008049a00008049a00008000200008000200008000200008000201268000200008000200008000200008000200008049a0000800020000800020000800020000800020126,
  0x200008000200008049a00008000200008049a00008000200008000200008000200008000200008000201268000200008000201268000200008000200008000200008000200008000200008049a00008000200008049a0000800020000800020000800020000800020000800020126,
  0x200008049a00008000200008000200008000200008000201268000200008000200008000200008000200008049a00008049a00008000200008000200008000200008000201268000200008000200008000200008000200008049a0000800020000800020000800020000800020126,
  0x200008000201268000200008000201268000200008000200008000201268049a00008049a00008000200008000201268000200008000200008049a00008049a01268000200008000200008000201268000200008000201268000200008049a000080002000080002000080001fa42,
  0x200008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a0000800020000800020000800020000800020000800020000800020126,
  0x200008000200008049a00008000200008049a00008000200008000200008000200008000200008000201268000200008000201268000200008000200008000200008000200008000200008049a00008000200008049a0000800020000800020000800020000800020000800020126,
  0x200008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a00008000200008000200008049a0000800020000800020000800020000800020000800020000800020126,
  0x200008000200008000201268000200008000200008049a00008000200008000201268000200008000200008000200008000200008000200008000201268000200008000200008049a00008000200008000201268000200008000200008000201268049a01268049a012680499fa42,
  0x1dd8c7d6aa0dc87d6aa0dc8776320dc87d6a9dd8c83721f5aa776320dc8837220dc883721dd8c77631f5aa7d6aa0dc87d6a9f5aa77631dd8c837220dc8837220dc877631f5aa83721dd8c7d6aa0dc8776320dc87d6aa0dc87d6a9dd8c837220dc8837220dc8837220dc883722ceb8,
  0x203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad5203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad52037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb5480dca037280dc9eb5480dca037280dca037280dca037280dca037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb54,
  0x203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad5203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad52037280dca037280dca037280dca037280dc9eb54,
  0x20dc87d6a9dd8c837220dc87d6a9dd8c837220dc883721f5aa7d6a9dd8c776320dc8776320dc87d6aa0dc87d6a9dd8c7d6aa0dc87d6aa0dc8776320dc877631dd8c7d6a9f5aa837220dc883721dd8c7d6aa0dc883721dd8c7d6aa0dc8776320dc8837220dc8837220dc883722ceb8,
  0x2037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb5480dca037280dc9eb5480dca037280dca037280dca037280dca037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca037280dca037280dca037280dca037280dc9eb54,
  0x20dc8837220dc87d6a9dd8c7d6aa0dc87d6aa0dc8776320dc87d6aa0dc883721dd8c837220dc87d6a9f5aa837220dc883721f5aa7d6aa0dc883721dd8c837220dc87d6aa0dc8776320dc87d6aa0dc87d6a9dd8c7d6aa0dc8837220dc883721dd8c77631dd8c77631dd8c77632ceb8,
  0x1f91c844e9f91c844e9f91c7e471f91c844e9f91c7e472113a7e471f91c7e471f91c7e471f91c7e472113a844e9f91c844ea113a7e471f91c7e471f91c7e471f91c7e472113a7e471f91c844e9f91c7e471f91c844e9f91c844e9f91c7e471f91c7e471f91c7e471f91c7e4722958,
  0x203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad5203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad52037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb5480dca037280dc9eb5480dca037280dca037280dca037280dca037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb54,
  0x203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad5203727ad52037280dca037280dca037280dca037280dc9eb5480dca037280dca037280dca037280dca03727ad52037280dca037280dca037280dca037280dc9eb54,
  0x1f91c844e9f91c7e471f91c844e9f91c7e471f91c7e472113a844e9f91c7e471f91c7e471f91c844e9f91c844e9f91c844e9f91c844e9f91c7e471f91c7e471f91c844ea113a7e471f91c7e471f91c844e9f91c7e471f91c844e9f91c7e471f91c7e471f91c7e471f91c7e4722958,
  0x2037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb5480dca037280dc9eb5480dca037280dca037280dca037280dca037280dca03727ad52037280dca03727ad52037280dca037280dca037280dca037280dca037280dc9eb54,
  0x2037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca03727ad52037280dca037280dca037280dca037280dca037280dca037280dc9eb54,
  0x1f91c7e471f91c844e9f91c844e9f91c844e9f91c7e471f91c844e9f91c7e471f91c7e471f91c844ea113a7e471f91c7e472113a844e9f91c7e471f91c7e471f91c844e9f91c7e471f91c844e9f91c844e9f91c844e9f91c7e471f91c7e471f91c7e471f91c7e471f91c7e4722958,
  0x1fffb8002600028002600027ffee000280025fffb8000a00097ffee00028000a000280009fffb7ffee00098002600028002600097ffedfffb8000a00028000a00027ffee000980009fffb8002600027ffee000280026000280025fffb8000a00028000a00028000a00028000a0033,
  0x200057ffde000580016000580016000580016000580015fff78001600058001600058001600058001600057ffde00057ffde000580016000580016000580016000580015fff78001600058001600058001600058001600057ffde000580016000580016000580016000580015fff7,
  0x200058001600057ffde00058001600057ffde000580016000580016000580016000580016000580015fff780016000580015fff78001600058001600058001600058001600058001600057ffde00058001600057ffde000580016000580016000580016000580016000580015fff7,
  0x200057ffde000580016000580016000580016000580015fff78001600058001600058001600058001600057ffde00057ffde000580016000580016000580016000580015fff78001600058001600058001600058001600057ffde000580016000580016000580016000580015fff7,
  0x2000280025fffb8000a000280025fffb8000a00028000a000980025fffb7ffee00027ffee000280026000280025fffb8002600028002600027ffee00027ffedfffb8002600098000a000280009fffb80026000280009fffb8002600027ffee00028000a00028000a00028000a0033,
  0x200058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde000580016000580016000580016000580016000580016000580015fff7,
  0x200058001600057ffde00058001600057ffde000580016000580016000580016000580016000580015fff780016000580015fff78001600058001600058001600058001600058001600057ffde00058001600057ffde000580016000580016000580016000580016000580015fff7,
  0x200058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde00058001600058001600057ffde000580016000580016000580016000580016000580016000580015fff7,
  0x200028000a000280025fffb8002600028002600027ffee000280026000280009fffb8000a00028002600098000a00028000a000980026000280009fffb8000a00028002600027ffee000280026000280025fffb8002600028000a000280009fffb7ffedfffb7ffedfffb7ffee0033]
private def productEntry (n : ℕ) (i j : Fin 3) (d : Grid) : ℤ :=
  ((convolutionRows[9*n+3*i.val+j.val]! >>> (18*(7*d.1.val+d.2.val))) % 262144 : ℕ) - (131072 : ℤ)

private theorem radial_product {b c o : Fin 3 → Fin 3 → Grid → ℤ}
    (hb : Radial b) (hc : Radial c) (ho : Radial o)
    (chk : ∀ (i j : Fin 3) (r : Fin 9), tabConv b c i j (dir r) = o i j (dir r)) :
    ∀ i j d, conv b c i j d = o i j d := by
  intro i j d
  obtain ⟨a,r,h⟩ := dirs_cover d
  rw [← h, conv_radial hb hc i j a, ho, conv_eq, chk]

private theorem entry_0 : lineKernel = entry 0 := by
  funext i j d; exact (show ∀ i j d, lineKernel i j d = entry 0 i j d by decide +kernel) i j d
private theorem entry_1 : auxK = entry 1 := by
  funext i j d; exact (show ∀ i j d, auxK i j d = entry 1 i j d by decide +kernel) i j d
private theorem entry_2 : projK = entry 2 := by
  funext i j d; exact (show ∀ i j d, projK i j d = entry 2 i j d by decide +kernel) i j d
private theorem entry_3 : firstSquare = entry 3 := by
  funext i j d; exact (show ∀ i j d, firstSquare i j d = entry 3 i j d by decide +kernel) i j d
private theorem entry_4 : secondSquare = entry 4 := by
  funext i j d; exact (show ∀ i j d, secondSquare i j d = entry 4 i j d by decide +kernel) i j d

private theorem conv_0_1 : ∀ i j d, conv lineKernel auxK i j d = productEntry 0 i j d := by
  rw [entry_0, entry_1]
  apply radial_product
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · decide +kernel

private theorem conv_2_0 : ∀ i j d, conv projK lineKernel i j d = productEntry 1 i j d := by
  rw [entry_2, entry_0]
  apply radial_product
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · decide +kernel

private theorem conv_3_3 : ∀ i j d, conv firstSquare firstSquare i j d = productEntry 2 i j d := by
  rw [entry_3]
  apply radial_product
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · decide +kernel

private theorem conv_4_4 : ∀ i j d, conv secondSquare secondSquare i j d = productEntry 3 i j d := by
  rw [entry_4]
  apply radial_product
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · decide +kernel

private theorem conv_0_0 : ∀ i j d, conv lineKernel lineKernel i j d = productEntry 4 i j d := by
  rw [entry_0]
  apply radial_product
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · unfold Radial; decide +kernel
  · decide +kernel
private theorem first_product : ∀ i j d, productEntry 0 i j d = 7*projK i j d := by decide +kernel
private theorem second_product : ∀ i j d, productEntry 1 i j d = 294*lineKernel i j d := by decide +kernel
private theorem products :
    gram * blocks auxK = (7:ℤ) • blocks projK ∧ blocks projK * gram = (294:ℤ) • gram := by
  constructor
  · rw [gram, blocks_mul]
    ext i j
    exact (conv_0_1 _ _ _).trans (first_product _ _ _)
  · rw [gram, blocks_mul]
    ext i j
    exact (conv_2_0 _ _ _).trans (second_product _ _ _)

private theorem rank_of_projection {n : Type*} [Fintype n] [DecidableEq n]
    (G P U : Matrix n n ℚ) (hu : G*U = P) (hp : P*G = G) (ht : P.trace = 91) :
    G.rank = 91 := by
  have hid : IsIdempotentElem P := by
    change P*P = P
    calc P*P = P*(G*U) := by rw [hu]
         _ = P := by rw [← Matrix.mul_assoc, hp, hu]
  have hl : IsIdempotentElem P.toLin' := hid.map Matrix.toLinAlgEquiv'
  have hh := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hl).trace
  rw [Matrix.trace_toLin'_eq, ht] at hh
  have hpr : P.rank = 91 := by exact_mod_cast hh.symm
  have hr : G.rank = P.rank := le_antisymm
    (hp ▸ Matrix.rank_mul_le_left P G) (hu ▸ Matrix.rank_mul_le_left G U)
  exact hr.trans hpr

/-- Rational rank of the integer line-intersection matrix. -/
theorem gram_rank : (gram.map (Int.castRingHom ℚ)).rank = 91 := by
  let φ := Int.castRingHom ℚ
  let G := gram.map φ
  let P := (1/294 : ℚ) • (blocks projK).map φ
  let U := (1/2058 : ℚ) • (blocks auxK).map φ
  have h₁ := congrArg (fun A : Matrix Label Label ℤ => A.map φ) products.1
  have h₂ := congrArg (fun A : Matrix Label Label ℤ => A.map φ) products.2
  have sm (v : ℤ) (A : Matrix Label Label ℤ) : (v • A).map φ = (v : ℚ) • A.map φ := by
    ext i j
    change ((v * A i j : ℤ) : ℚ) = (v : ℚ) * (A i j : ℚ)
    push_cast
    rfl
  simp only [Matrix.map_mul, sm] at h₁ h₂
  apply rank_of_projection G P U
  · dsimp [G,P,U]
    rw [Matrix.mul_smul, h₁, smul_smul]
    norm_num
  · dsimp [G,P]
    rw [Matrix.smul_mul, h₂, smul_smul]
    norm_num
  · have diag (i : Label) : (blocks projK).map φ i i = (182:ℚ) := by
      simp [blocks, Matrix.map_apply, projK, weights, φ]
    change ∑ i : Label, (1/294:ℚ) * ((blocks projK).map φ i i) = 91
    simp only [diag, Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card Label = 147 := by decide +kernel
    rw [hc]
    norm_num
open scoped Matrix
private theorem square_kernel : ∀ i j d,
    productEntry 2 i j d + productEntry 3 i j d =
    1764*(1-7*lineKernel i j d) := by decide +kernel

private def ones : Matrix Label Label ℤ := fun _ _ => 1

private theorem square_decomposition :
    (blocks firstSquare)ᵀ * blocks firstSquare + (blocks secondSquare)ᵀ * blocks secondSquare =
      (1764:ℤ) • (ones - (7:ℤ) • gram) := by
  have h : ∀ i j t, firstSquare j i (-t) = firstSquare i j t ∧
      secondSquare j i (-t) = secondSquare i j t := by decide +kernel
  have sym₁ : (blocks firstSquare)ᵀ = blocks firstSquare := by
    ext x y
    simpa only [blocks, Matrix.transpose_apply, neg_sub] using (h x.1 y.1 (y.2-x.2)).1
  have sym₂ : (blocks secondSquare)ᵀ = blocks secondSquare := by
    ext x y
    simpa only [blocks, Matrix.transpose_apply, neg_sub] using (h x.1 y.1 (y.2-x.2)).2
  rw [sym₁,sym₂,blocks_mul,blocks_mul]
  ext x y
  change conv _ _ _ _ _ + conv _ _ _ _ _ = 1764*(1-7*lineKernel _ _ _)
  simp only [conv_3_3,conv_4_4]
  exact square_kernel _ _ _

/-- The Hodge-index inequality follows here from an integral sum-of-squares
factorization of the explicitly specified Gram matrix. -/
theorem hodge (c : Label → ℤ) : 7*dotProduct c (gram.mulVec c) ≤ (∑ i, c i)^2 := by
  let B := blocks firstSquare
  let D := blocks secondSquare
  have nonneg (M : Matrix Label Label ℤ) : 0 ≤ dotProduct c ((Mᵀ*M).mulVec c) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h := add_nonneg (nonneg B) (nonneg D)
  change 0 ≤ dotProduct c (((blocks firstSquare)ᵀ * blocks firstSquare).mulVec c) +
    dotProduct c (((blocks secondSquare)ᵀ * blocks secondSquare).mulVec c) at h
  rw [← dotProduct_add, ← Matrix.add_mulVec, square_decomposition, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul] at h
  have hj : dotProduct c (ones.mulVec c) = (∑ i, c i)^2 := by
    simp [ones, Matrix.mulVec, dotProduct, sq, Finset.sum_mul]
  rw [hj] at h
  change 0 ≤ 1764*((∑ i, c i)^2-7*dotProduct c (gram.mulVec c)) at h
  omega

/-- Pairing the order-seven translate identity with the class gives the
cost bound once the six intersections of distinct curves are nonnegative. -/
theorem translate_bound {d g sq cost mass : ℤ}
    (adj : sq = 2*g-2-3*d) (pairs : mass = 2*d^2 - (2*cost+7*d) - sq)
    (hn : 0 ≤ mass) : cost ≤ (d-1)^2-g := by nlinarith
private theorem gram_symmetric : gramᵀ = gram := by
  have h : ∀ i j t, lineKernel j i (-t) = lineKernel i j t := by decide +kernel
  ext x y
  simpa only [gram, blocks, Matrix.transpose_apply, neg_sub] using h x.1 y.1 (y.2-x.2)

private theorem norm_certificate :
    (blocks secondSquare)ᵀ*blocks secondSquare =
      (882:ℤ) • (gram*gram + (7:ℤ) • gram - (4:ℤ) • ones) := by
  have h : ∀ i j d, productEntry 3 i j d =
      882*(productEntry 4 i j d+7*lineKernel i j d-4) := by decide +kernel
  have sym : (blocks secondSquare)ᵀ = blocks secondSquare := by
    have hs : ∀ i j t, secondSquare j i (-t) = secondSquare i j t := by decide +kernel
    ext x y
    simpa only [blocks, Matrix.transpose_apply, neg_sub] using hs x.1 y.1 (y.2-x.2)
  rw [sym, gram, blocks_mul, blocks_mul]
  ext x y
  change conv _ _ _ _ _ = 882*(conv _ _ _ _ _+7*lineKernel _ _ _-4*1)
  simp only [conv_4_4,conv_0_0,mul_one]
  exact h _ _ _

/-- Spectral lower bound for the total double-contact cost. -/
theorem contact_lower (c : Label → ℤ) (d g T : ℤ)
    (hd : ∑ i, c i = d) (hadj : dotProduct c (gram.mulVec c) = 2*g-2-3*d)
    (hT : dotProduct (gram.mulVec c) (gram.mulVec c) = 2*T+21*d) :
    2*d^2-7*g+7 ≤ T := by
  let M := blocks secondSquare
  have h : 0 ≤ dotProduct c ((Mᵀ*M).mulVec c) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change 0 ≤ dotProduct c (((blocks secondSquare)ᵀ*blocks secondSquare).mulVec c) at h
  have hs : dotProduct c ((gram*gram).mulVec c) = 2*T+21*d := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← gram_symmetric, Matrix.vecMul_transpose,
      gram_symmetric, hT]
  have ho : dotProduct c (ones.mulVec c) = d^2 := by
    simp [ones, Matrix.mulVec, dotProduct, ← hd, sq, Finset.sum_mul]
  simp only [norm_certificate, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_sub, dotProduct_add, hs, ho, hadj] at h
  change 0 ≤ 882*((2*T+21*d)+7*(2*g-2-3*d)-4*d^2) at h
  nlinarith

/-- The translate upper bound and the computed Gram lower bound exclude
the low-genus strata, including all nondegenerate space quintics by Castelnuovo. -/
theorem excluded_genera {d g T : ℤ}
    (lo : 2*d^2-7*g+7 ≤ T) (hi : T ≤ 3*((d-1)^2-g)) :
    ¬((d = 2 ∧ g ≤ 0) ∨ (d = 3 ∧ g ≤ 1) ∨ (d = 5 ∧ g ≤ 2)) := by
  rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> norm_num at lo hi <;> omega
/-- Packed integer coefficients of the left inverse and its pairing table.
Rows use least-significant digit first and a signed offset. -/
private def dualRows : Array ℕ := #[
  0x1f63fd821055f53ee8130060ac007dafe2053ff7e6fedfd4027f302a024157e6ffe083ef80302df84047df01a063e8810fe205c167d8ff1ffbeb7e10720e42384703a06beb84705611c038010560ac3181d05e0abeb80d001ffc0d8050160bc0c8390920940180d07603c1f80afb606402821005f94088190a20b41a7fafea033f17d7041f942680f062134057fb049ffc0282f025f24398470da16c1780308a0942f81d001f74257ef0460d4027e2d95c93626f4db5bab68,
  0x205bef7e6fb9f6bfe82100a00be980f031f9c0b809015fb3ec7fd029fd40b80efb6003eb7d8fae02bf87fb05a07c1282d02dfa41080afb20b40a81ef91f23f280f056083dd7baf920742a840f91f23f28470e60a4077d70121ac1983efb5e63ce7d900dfbbea770f15ecc09816f6ddb3c279901611bea77cf25ee3f87d702de8be57d4fa6023ff81b0aa12c1a84eff5fac0b81d01607bfa7d2f89fd41c826f85e03cd784faa0b3e3796f51e43f58092364fc748ef2064449e,
  0x207c00817005f8be881b005f93f07f101e0340e800fca003f0808fe9f43e87d50360b40881303208c0980d006054077ff04608c0f7dafadf9c1380b056154238710c607c1c87f1522a44583b01e1c43f8930d20842a8530da1dc318130a60dc1582f0f5fbc2089515229c558690060ec5b8b712e08c2787d11e33c558190a613c2a85b1221340781303e1140c7b50d21c43a88b095f643c8c119231c2b81701613c4d89f065fa42e82f0ae1cc2b7ea75cf81ef3aa7b8f99d0,
  0x1fbc177d3001f8bed7d6fadfc4177defa5f841381f045ff4167fd009fc3f87f2fe5fd41282afbdf53fc7e4fedfebe87d30360b3ef8170160440d810f91eec00800fe5f53f98010720ac11810fe60742a85f042083dd80d07a0dc177eefba023f582afd20a3e67b6fee07406812fd9f73fd8830b216be67f4ffe0fc2b858fb5fcc028330260541b8430fdfd42e81505629c4985d0ae11c1b84b0d60e4227fcffe16c1582504602bed805015f640a7fae1dc239071ad99beb93,
  0x2094037fd02e0bbfb816fa6014167f7055fe3fd819031fd3ea83102a03c1881aff1ff3f07eefc5f54067ff05609bf97e7015f9c007ecfa20c4037fafc9fcc077e501df8beb800fca07406812fc9fcc0e811061fe3f27f0ff207bf382cfbdfe3f67f2fa6073f77f7015f94017fd02a05c03814fde13405821051ff41982501204c2180b01e0cc0d81d03a01c0d82b04613c0b82501610c0282902a02c0381d0aa12c1780cff211beb83f00dfac02804e39cfb9a740e51c53c2,
  0x209c027d6fb1f93ff82afa205c0b7df0560b4147dd03a093fb7e8fa5ffbe97e8ff9febee7e0fbe034007ecfb5f4417828fbe0041881901a05bfc806fadf940080f001f4bf982b07218bff7ed01e0742a8310ca03c0081108e1fc0e7f9042023f184907e0040d81909e16c3a842f89f3c0884b05a0f3ff7e5032114397fb076073f98410b212c218310e622c048330c61c43f8b7072074298971462843383302608c3288301e0abfe7fb01a10c067dcb9192afb5f4c797b2fb,
  0x1f73fa7e302a063f97f1016073ec7d701a0940c7f8fe1f93eb7f6fd20a3f47e8fb608bf283101dfb3ef80f051f83f3820ffdf83f47ff006073e981d01e0e42a82afc9f041588d11a18bf17df08e23446833009ef400807052013dd7d902a1a44689d08a0ac258751de24c3c81b082254628c50da10c108330ee16c2b7f100dfd40a812fc203c248190c21441182b04e1044586f06e0bc308a72063144d8150861ec718e30ca15c1a86517a1ec4183a91d2e24d4e09b52a269,
  0x1fcc0f7fb05dfabef80303a0540a7e5009f7c13824ff9fdc18815011fec02812ff5fc3ef816ffa0c40a7d0fbe0ac057f3045fe41182efb5f93f87e8fadf23c87f2fe5f83f27acf91f5bfa828f59f23eb7defde023f27e8fb60bc0881f075fc3ec801062193cb7a6ea1e7bf47f0fe1e13c07b2f9a0c3e07c6eadee3ee7e90b6013f67f506e123e17bcfe1f1c097cf079ffbdd81d0920bbe6796ee5e43fb7cefc1e6bbd7b2fea033ef7a8eb5ef3fe7e72fa6bcb694f27a69cbf,
  0x20bbfb7fcfa5f8c0e7fafddf5c0581f035fd3fc81efe209c01814ffdfcbf681cfce0bbfa829022044037e3022043f4820faa073ff818fddf7c17808fc9f93cf7e50020a3eb79ef3deb403824f59e7bac7c8fc202c0e7fefddfe42282effdfbbe17a5041f9c0b7f4f19efbf8826f95dabbd766fa9f2bfd7bef05f0bf581101203bdf7fd07a0dbdb7b2f5df1be87b2fa1ebbb87b0fa9f33da7a0ee1ec3f1800f19d93a1788f7df33f578aefdf33ff7d94ae8ad1ea0347290d13,
  0x20b40f7f9021fc3f4801052083e97d3015f540a81b05a0a404812fd1ff41682efb5f43ef81f04609c0382b025fbbfb7f50520340182afb5fd3f1814fe5fcbd680f055ff4077c8fe5f5c0382ef75fcbcf7ccf7201c1c7e0fc603c1a84706e084027d50c6293c579ce59d4bc87d303ddfbbf736f0e01bfd7feea1d3bcd7cf0ca14c2b7bb02a14bd97bcf7deb42d7bcff5f5bb779905e0bba9756df5b43df778f4dd6376746f41eb3f7814e69d2c007dd4968c52da253829ad0f,
  0x20a3fd81902a043f27d8fa9f5bfe81cfae073ed80efc9f94187eefa602c127e5061fd41880104606bfd81503e02c02806fe601c0f830fde034077ff03a11c0e8390020243181d0e20ac15824fe611c1580afe603c0782b04e0b4017fb041fdc1c7f906600c0d85305612c1a7f904dff4468690e60a3f880702a0bc1e82cfddf53f5825019fdbed80afddedbfa7f0fda08415809019f9c028410ca0f41e7f4f8e0e428841085f83ef7fb03e01c037ecdb1a2b5d6b2d09bbb3e,
  0x205bee7f704a053f47d8fedfc4107f2fde043f2825035ff4047e3009f4bee81d035f6bfd828fe606c04815036034157d30160ac0f7e4ff1f64017dd03a0e40781d01df9c1c82b08e03bea7e50560ac077e6f59ef40782f009f7be87cd062043f37eafca01c1085b029fdbe47bf0f222c45852fa604c2c89d0ba09bf57e30ca0c41f801039fc3f97b4fb5edbfc7cd035f5be17d2fbdfb4087eb011f33fb7df07e0d41b82b029f740683f06a0dbf97d8ee1e73c17c0f19ea3a2,
  0x200c1680afea07c0381afb5fd3fa7d301601bee7f0fc1f7bf77fefee0a40380cff9f7c03810fee07beb80cfa1f53f87d0fa9f6bfe7e5022053ff7fb002074157e4fadf1c1583905603be77bb05618c2a7f4ffe00be4811001f03e97d6fee0c41f8670020041b8210b21bc1c8170161742786502e0540681d0720a40e830fe60c402822fea05bfd81303603be0810f820241b826fbdffc0282f0ae11c0781701a1443186501e053e181105a03beb800ee5d43b5780ef9d0bc9,
  0x1f7c0a7dafba08c157f0fde0b4097f501a0c3e87d305df8bf97fb02601beb7f4fea00403824fb1febfd80b00a034117e6fb5fdbf87f2fd1fbbff825002004077d6f3df0c07839001f93f079f0c60ac07820fddf83eb7eaffdf1be0792f81f63ec7f8f05e6c1e8230d20bbe47fcff614c147f6fadeec1782f0c610be87dafd9f740080af91f23fb7dafd9fbbe681efa1ea3ef7ccf75f3c1f82306a0e40782502a0bc1b824fe9f640d83d0f20c3ec8110b61b43788312214c33,
  0x208bf07e505e083ee80304a05c007dd05607c117f5061fcbf3824fc601c0c8310360440d82afe200bf481305604bf681501df73ee7e100e0841081f01dfcc077e4fc9f8c0e80efe5f23ec7e503a073f9800fa5fbc077e6ffdfb3e77eefbdf83fc7a8f31ef40c7f4fedebbb17b500e0840479ef4df2c36853059fc3ee80cff1fa40e7b8f31f0bef7f6fd1f4c0c7fef8dfa3e879efa9febf9820fd1fabfa802fea0a400821015fec0086509e02c0a82d0920543c86d08a12c15,
  0x1febfb7f8fc9fcc137db011fb401825025f4c087f70420bc0381b00606bfa818ff9fac0f7d0fce04bf47f8fba033e9822fcdfb40e82afee0b3fb7faf3deebe47bafe6003e479ef21f5bf982cf91e43dd7d5066084007e6fce0a407845015f0bd37e0fadffbde770ea9e4be47e2f99db3a877cf4a02bd7764ea1de3d67d8fe1f3bd8804f9e063f97f902dff3fa83d015f8bf97eeff60c3e07c6f41e83e9828ff1e8bc47a4fa2153dd78eef5e3bd97f748e92d16a2346a85d41,
  0x1fc40680301200bf4819062004037e101a0bc1683101dfabf282503df4bf17df061f73fc82afbe05c067e2fb5f541282cfe2034097f0ff60741081cfe5f940e80101dfb3f27f303a0e3ff7ef00203c1c80305e02c008050160b40f7eb07a0840785b081fa41481b08e1642f82cfde02c1587906e0ac1b8250721743581d082073f881f0920ac358010be1940c80914a0ac3687b08a034378530ce1a42e82d07e03c3187d08612c207c70560fc2881ab41812be5b2b85712e6,
  0x205c18807041fec0e82d035f6c1881cfd20441282504dfd40482cfea054067f3031f8c0e7d8fddf5c01806fd1ffc047ff005fc3f980d009f83ef7e3001f93f27f2fe5fd3f27c8fadf93f57ecf91f94007d2fa6013f97f4fe6073f3811029fcbfe7deff6083f47f2fb1fbc05803049f93ed7c8fd1febfb802fb9f2bf780304604c1c7e1005ffbf3806fe9f44007f30520cc0c80d09e11bd27acf31e7bde7cf03e013f97d501605bf081afbdf6bf27f910618c408730821d43f,
  0x1f9c12802fb1f441480d05a0741580300606bf380902204c017d704204c0a8110520c40782d04e06c187f904e0240082b021fd40f820fb602c0e81103a003dd7e4fca074007d6f21eb3f87ed001f23c87eef9e0840e7eefb9f14137f6fddfabec7b8fa1f640f7f6f9df0bd47f6f99f43ce77ef91e4c017c8fc9f03ce7fafb9f8bfd7f4fc603c087dcfe1fac0f82cfc5dd3c47a0f79f2c0f7b6fa5f2bf9824fc9ef3d87e0fe1f642c7d903e01c1b84316632c558c119234466,
  0x1ff4127f0ff9f840a81afca00417813042083ec7f304e0abf47e9039febf97fcfb5fac0e7d4fa60a40c7f7025f4c1682704dfbbe882b02e0340480efe5eebf27acfadfcc007d6f05eebd67c9039f5be47df001fac0080cfe201bf6800fa5f53c47a4f39fa4017b4f61dabcc7d8fedfd3be770ee5f44017e6faddd3c97befde01c007eaf5dfdc3380d02e0bc1488eff1f63f17dafce15c097b4f65ecbec84f069fbbe57e6f5209c1081f049f6bef82b1da5bca2955282434b3,
  0x20c411814fddf63f482903605c0d7e2fe1f64007f8fce083ff80700e083f47d6fc6043f07dcfbdf6c05801021f9c0a80afedfebfc7d9031f94117d501e03c0082b072053f982b0560e411808fadf5c0780700dfcc0780b04e0a41e818fcdf53de7f300e01c037def9df9409806fe1fd3ea7e4fe5fdbee7e8fe9f7bee7d501609c0a7f0fedf7c0c82d0461440881304605c0585702209bfb7defb5ffbe27e2ff200bed7d0f61fa402814fb1f93e07cd0821f4278510e207427,
  0x203c167f2fc2083ea81efae05bf6815049ff3eb817005ffbf37d4ff5f6bf67f8fedf7bfb7d8fd20bc0d7e2fd60b3f9814fda003f281cfc9f53e97f1001f5beb7e4f59f1c2386308e073fb7f10e21fc2a7ff055fdc008150060abe07bf072023e9831069fc41c8510ae12c248130561344185303a08407819062104137a70a6034018590b9ffbf57aefedfcbd280aff9fdbf282d03a0440e83506611c2682502a0dc468630220840281f0ba15c037d8da9d339973ae4dcd37f,
  0x1fa40880700a03c1681d0420b3fd7d70220b3f1808ff20c40a7df00e00bee81efea07c0e81700a06bf47f8fde0a3f87dafbe01bf27e6ffa023fd82307203c07800fc9fac1584701e003f87c908e0e407804fa9fa40e804ff9edbf37b4fba07405808fd9f641784709210bf080efbe18c0980afe1ec42585d0a2143f881901e13400822ff200c037fefbe033eb806fb5ef3de7d4fc5f6c0d806ff607bf980b00e07405836fe1f4c2183d08a14c07834ea5d5bc5756f2dd6bac,
  0x20840b81701dfebf87d504e06bf27df0420bbe8801015ffc0481900e00c06814fca0abf87defa60abf481701dfdbfe7f0ffe093f082cfc5f940f82903a00400800fadf7c2383901df93ee7ed002003dd7c8f45ee4157fcfe9fd3fa7ef026053fc7bf001fa40682f009ee3d67d10320940478af35e6c1b84d001fa3e47ab0660841a7e9002013f67c4f79f43fe7f7005f53cc7a8fddfbbf57d4f49efbf67cefb1f8be97f2f61eb412843011fd3f57dd16a3447d8cb1823cc50,
  0x1f93f37f2fa205bf07ecff604bec826fba03bea7d7049fa4038250460b4077eb05609bf27f905a05c0f7dafd1f84177eefba08c0782efc2013f97f508e0ac0e81cfca09c00800fadeebee7b3071fcbf27fcfb6043f97e0fc1f8bf57c90360c41a81900df7c198590ca12402819005fb4107f6fd5e440b80d07214c037fefadf8bf482b07a003fe7f4fa5fc3f97e906df93e67c2fdde742985b072114097fefcdffc1c80f025e742d81d0960e41d806f79eebe77c0f8dfd3c3,
  0x1f540a825041ffbec7f6fedfbc18804ff5f9c1482f049f6c067fb05a073ef81500200c0c816fee00c0c7f8fde083fb806fa5fabff7d1039ff3ff816f75f23e47baf91eebf97d6f75f23ea82ef75eebdd7a4fe5f83dd7bcf85efbde817025f63e1808f5dfd3f87c0f6dea3e77cb04df8be07f2f760f3ea7b2f2ded3d77df07defbdd7f0fba053ef7bf025edbdb7c3011f13fe7fefba053f37b4f89e7bf17f107df93fd7e6fe21b3d7772f79eabe37c93867c4c49bb3866e4f6,
  0x20bc07820fcdfbc157f2fb6073f77d305df940281f051fc402814fddfdbed816fe9fa4137e4fbe00bf580300a063e981505a03c177e4fe1fabf27f2f75fcbdd801001f6beb7e4fe60041481afadf5be480102a0d3f97dafbdfc400808fd5e53c57db00dfdbf478eec5e73fb7f8fbde33c4764f9601c027baf25e0bd47bb079f9bf47bafddfc3d17c1009f4bfd7e4f89eabde7e8fe6003d0774eb5da3ef7dcf65dab9c74ef19fdbd2786eb9d93b97b359aafd4fa8f4feacd51,
  0x1f7c0f7defd9f44127fd03a073eb7ff01dfbc1280701600bed826fe5f73fa81905e054057defedfc3ed821021ff3ed7defcdfcc157f301a09c117e30020ac3f8630aa0e40787f1362dc377f90aa234628d50f615c1c84f0e215c2580f03a0ac1c863071fec0e82b13631438856fca154548bf15600c2385715a33c3a836fe20bc2284b03e04c1483707212c0580b07e1cc47869039f84288b517a2bc1482104e1dc43883069fb41a8550921940780a8c50a22a43e8b10ca26,
  0x1fa3fb80d001fb3f4819021f7405831042043ef80afd606bef7f1021fac017d0fa6003f88010320a3f982504e013f0816fa9f83f0808ff2003f27f901e03c0e80f01e0dc0e80f03a11c0a81d01e0ac0e7fb079fbc1583905608c118430260ac0f81908603c0682b07e0b43282effa03c0d82f04a08be37d6fd1fc40b7e8fea003f98010020942380506a123f5825011fe41e836ffe0ac0481f0ce1041284106e03c35859052134087e105e08c0f81cd85bab5e6e8d89af389,
  0x1f8bfe808fc5fec0d7e6fddf940a811026083fb7ef0220240080b021ff403817051fbbeb816fd9fc3fa7e3012013ef81f03e0bbf580b039f83f380efadf23e47bafae013eb7baf3df5be77fefe5eebcf7e8fc5febeb7f6fc1f63fb80900a014007f8fda01bf87f0fc9f33f780cff9f4bdd7c4fa9fc3f87ccfcdf53f57fafadf7bfc7bb005f93fb7cefe1f94027e0fedf63f57e4fddfdbee7c8f91f4c03801005eb3e97daffdfcbf77bd011ff3fe7fd2ae5349a96d292574ab,
  0x2033f4803025fe413828fe60b3f37d305e0a3f2805059f7c01830fce03c1080f011f6c137d0fd205bfa80b03202bef7f500a08408816fa5f7c157ff01e03c1582b03a073e4800fe60040f7cb03a03c0e837022123f2808fc605c187f2f7de93d97a2fc9f04067bef7df53f27ecf6df43da76afa9de42983708dff3fe800fc5fc3ff7ef009efbf37f4f89fb3f5800f7df13d479af95e3bfa7d8f41efbdb7d0f81f3bbe784f11d840480afb9f2bce7c72f2574bb9392525747b,
  0x1fabf47e703e0bc0c81301e064017df00e00410814ff200bfb80702a08414802fee0bbeb804fae07c09802fc20041780100a00404824fadfdbf180103a003f97e4fc9f33f9800fadf23cb7df03a004157cafadf24077f6fca063ef7ff0460f41282f02a0a40283704dffc027e302e0d3fc7fef720141083903a0040a7e90860ac1182305e13c177e2ff6083ff831091febf281104e0a4187ff01a0740d80508e06c2184f0361041683b04213c2080adc5d4384726ea5c4393,
  0x1fe3ff828fe1fdc0380cfa5f83ff7eb00200bf37ed06206be982f01609bfb82b051f8c007e30060a3fd7e2ff9f44028150360bc158270560ac0c820fca0040e7d7056013f27d6f3dfcbe5800fadeebdd7e8ffe02bf27ecfadffbfe825052053f080afd60a4047daf79ebbed7f5021f43d17c0f21fd4207f6fe1ed3e880d02a0ebff81700e1442080effa07c13821089fdbfa7e8fbdfe4027eef85e83e27f905decbd07d6f0dfc4077caf9de93e87d90da30c4087912a1ec4c,
  0x207c1382aff9f63e97f101df7bff817011fa3ff81afe1f44177d30120bbe9818fe20c3ef7ed04e0bbfc80906207c017e3039fa3ef80cff5f5bf382cf75eeba57d6f75f3c237baf59eb40c84aeb1e4389792f11ed40079cf85eebdd82502df3bfd7c8ffa083e97e8f19e43f3801061e2bd9772fe60abbf752e09d83b379b075e1bf57a2f9e08b9f7aafc1dabf379cf4decbdb7defea0c3a473ae71d33f87a6eddd2bb0780fbe02bbd770f09dc3f57eb75ed7dbdb596b2f45ca,
  0x1f9bf282500201414817036023ed80302e06bf482f019febeb7db00a01c0b7eefc5fbbeb830fc205c007dafbe014167ff062023ee7f9051febfb7d708e003f97d6fc9febf27e4f59eb3c47bb072003f27c2fb1efbf27eaf95eb3df7cafe1ffc0082efddfbc127ed001fc3fa7eb0220b3e47f6f6a03c0b7f0fc9f13d97eb06a07bf27e0fc5fac097cd00a023fc810fd9e83f47ed02e00bfa784f71f9c0d80d025f04027f703a073fe7c30260440d82118e3dc5c9031de3ac6d,
  0x2084037d9051f94077d302202bfd7d8fd608bf580cfb5ff401811029fa3f380f05a0b414824fa206c0e7e8fb5ff4167fefb9f4bff7f6fc206c0981f01e004007c8f59ef41c81cfc9e7bbe7a10aa0e4007b0f31f341c82cfedf83d37ab07a0ebfd808fb1efc37877085ff3d27c70862642d81ef69ed44c8a50ce143f97d908a123fd820fcdfd40579ef59f1be982d035e4bc27aefb9ff43582701a0fc1b86703a1142a87305e0c43485710625425842e4dd93a8786f49da3b3,
  0x202bf681afbe0840a7d701206bef81cffdf44188190620a3f37e102a0abf6824fc2053eb808fe60c4037e1059f93f2818fea084037d7035fb407806fc9fcbeb7e501dfbc0081cfc9f93fa814fe5eebe47defb1f2c007c8fb5ef3f580efd9f7beb7ff005fc3fe7c4fc9f43f57e4ff1f03eb7b8f85ffbf0792f75e3bd47b7011f1be27d2fc204bf47c1025ff3f67ecfd5efbf47f4ff5fdbed7befa1f4c097dcfc1e53da7e4fa2043e87a0f7df03f57d12da634a39713565d4b1,
  0x1f8bff801019f441280eff6043ed7d2ff9fdbea82efba08bec7feff1f740081efd6033fd811001fd4187d1031f73f9802fea02417806fd600bf283103a0740e80101e063eb80efadf93df7df072073f97c6f8dfe40e812f9df2bf17f5062174038390b20b41e835009fcc068030120fbf67ecf95f0c3a84905e01bf77dd06e1bbee81306e0d4257aaf7a023f681f05de43c17cafedfbc1f7ccfa9f3c0982d021edbde7ccf75ff4427eeffe0e41a816fba163ee80706205403,
  0x20bc097fcfee04c187dd035f93e97e103e023e8822fb5ffc02807022023fb7d5029fc414819006044057f8fea0940482f00e0940f7d302e02bef7d703a0e3dd7acf75f441c7e4f91e43c77c101dfcbc8744f15efc157eaf4dde3dc7c3072013ff80affdfbc31836f69ebbd37b90c60d3fa7b8ed9f5423836f9de63bc7930ae103f77d0fbdf73ec790f5df2be87e0fc9d13ab7acfce003ec772f01e3bf67f5005f13e27e8fee0a3fe7d500203bf27d334e734da9e53b66d4dd,
  0x2034037d2fcdf44167df021fdbef7defba08c0682505e03c0b7dafe9f7bf37e2fea063e981104dfd415820fce07bf8820fe200bff7f8fd9fdbff7f301dfcbeb801001f7c00800fe5fcbe27ed01dfcbdd7aafa1f2c0e7f8fadfa3f77e105209bf681505e0e404802fc1efbf17e7075fdbe77d8f7a00c12816fadedbe97ab0be0a4037e8ff203c097a4fd5fdc0e7f6fe5dfbc27befea003ec78ef09e7bfc7db031ed3d97dcfe6044077d4f6df84087d524a56c8b93b25a4749e,
  0x1f5be87d0ff1fb4047fcfe5f63ef81cfd5fcbfe7fd0020c3f3822fee0641481cffdfebef8110020a4067f4ffdfc3fe7fb02a08bf880b00a0b3e97f301e004157f303a0ebf97d6f75f93d77f105603c0780900dff40782d0020240383707a14c1a845042153f87fafcdfb3f87f104dfd3ed806f6e02c0d808fddfa3f67ff00e0e4047ff02a0cc0f7d6fea00c0b7fb049fbbfd7e901e06406813001fbc08819049f7c0580d00e0340780101e0341080af75f4bda7f2f89ed3ec,
  0x1ff4157fb031f840c7e4fa6084087eeffe03401812fbe0c4017eefcdfa4017f6fe202bf97d302df43e97e904a05bff821062064077f103a023f6826f91f5beb81d001f8c0080105618c2584ef920040084d072084007e903a0c40c817001fcbf280108e13be47e4fadf9415834fadeb3eb7fb08e13beb7d0f81fc41280b00dff3fe7f300e094158390560e42a80103e1641884f0860dc0381b00a02c247ecfc5f53d57cef89fb3fa7f4f81f73f77ecf59edbd8786f29eebd9,
  0x1fe3fd7fefb5fe4147d0fadf9bfd7d0fc9f940c7e6fca033f77eefca0c40a7ff03e023f781d03dfc3f581f029f9bf9830fd60c40c826fae00bf47eafae073f981d039fbbf280103a0abfb824fca0040e80703209c0080b0220c4218330760c40d8310ae1640a820ff60141f813035f7c0882303207bfc7f3025fec1e8150120540982508a07c087f902205c0e7f704a03c06819021fcc1283d071fec147e900dfbbfa800fd9f8409808fddfd40e7d2ecddeba6774edddbbb3,
  0x209bfc82d03e02c0a82f041fa3f77f7019f740f8250120a40381cfe5f4c0b81efa2014148110260c3f281f005f44027fcff1f8bf781500df8c1682b05603c0082b0c610bf97bafe5f941c82af75f93eb800fe20b42381302a08c31852fa200bfe79508a063e27c0f09f1bf6820f49e3bbc75efd9f640c80cf4deb401858ff212bfd7d4fee12403830fae04414808fba03bf07c302e073c878ceb5de3d07e6f5de5396786f7df84067f4ea5e4bfc8291de28c788751263345e,
  0x203c1581efee0540f813049fdc0f7eb001f5c0a800fb1f44067f3049ffc0e7d102df83f9808fda0841280d029f6c157e305203c017db0460741781efadf5be47ad01dff4077acf75f5c11816f3de43d67b6fd1fb3f97cefb5f0417822fa9f2c0d80efa1fe3e87a4f4df5bf77f2fcdf53d77fb01a0fbd379af6dea3e680afb1f84037cefbe0640281f0620740c81aff1ff420842ffe0a3ed788f75f0bf07eafddf33d67dd00a0e3d7790f51eabed7ff24646c6b8f32323c4a6,
  0x1fcc00822fb1fb4077e102df53ea7d8fc6063eb800ff9f6be880cfb2003ee7e30160941682704e09beb7f0fa5f740f7e6fa2083f07e2fa1f93f880708e0ac0e838fadfe40e81d01df93f67bb0560e4007ecfb604c007f0ff9f0bf67bb0720d408813059ec43f8810d21bc1883b0020841b7fcfe1e4c3184b06a1cc0880d0860d3f7827099ff3ed7c4fc1f83e57af021f03f77c7015e9c2a8470420b414810f99f9416804fe1e7c297fd07a0ac0780aff5fa4057f2fe60ebe0,
  0x1f9bf482505a09413817026024177fcff5f640182afde00c1580cfc609c0281f03df93e87e6ff204413800fb203c0081d002013fb813021f44167d0fe5fcbf27f3055fe3f27e4fc9fcbe5832f91eb3f27b8fd1f73f280ef8e04409831049f9bf7812fe2103e97dcf09f1bfd7b5046033e6804fc208bf07dcfa5ef3ea7f504e03bf482704a00bf27c6f69f9be17d9035f73e2818fd5febda78ced9e6bc57b1075fabd77e0faa053e87c0f05fabdd7b1246544778f727a3dc7b,
  0x1f4bf8824fe2063fa7f0fb20abeb7f504df4bf181700a06406801019f53f3826fb6093e8801006084017d10620740681304a00403828fb209c0f828fe5f93f982b08e08beb7f2fe60e42e85afc9f23eb85f0da08c007e0ff60dc18826fa1f43dd7ff05a0b3db7a8f3df4411838f2ddebc17d5052113f0798f35fac00810ff1f73cb80700e0cc1380b03611c1c837059febf983b0320940f7e8f75ffc11830fa1debac794f5a0440a794ed1e8bfe8230c62a4288010ae1dc41,
  0x1fc3fd7f8fa201c187e7055fcc0481f0160c40e82d05dfe4107d1039f8bec7ed009f4c0f7d7049fa3eb7f504e0a3f082aff9f9c107f1035f54037d2fe5fcbeb82b01e073eb7d701e11c317f4fc9f23f982f03a06bf27defd9f93fb7d4f3de13d97aafd5edbf97c0fee0941782ef91ee3f67f30c1fcbd67a8fd9fa40280af71dc3e47c6f61e7c0e8470b20b40d82efa1fbc1c800fedfdbeb7c501e02bfe7faff5f7bf17d505a03beb7b2fe9fbbf28271c626c518ad1462fc5e,
  0x1f540e803045fdbf780b03a054177e5051fe41382b05e05c00804fcdfebec82efa5f64147d8ff1f8bfd81305a02c00814fe1f7c027dd02a07bf182cf75f23f9801001f7bf97f30020e413840f75f5bf27f1045fd3f97c2fddffbee834ff9efbd47d6f9608bde79cf09e43d97d1009f4bd87b4f860bbf37d4f29eb3d47cf091fa3fa7dcf9601c06805055ff4017f706a03c1081d012173e67d0f59d8be37df079f93d37a6f56123ec7e8f45e5bd77f12325548c90720e44c9f,
  0x1fdc0f80302206c14813031f94047df02dfdbec7f9016073ef81afae0c3fb80700606bed7eb06204c157f1036063f5807001ff3f580705201c0d82301dfcbeb790fc9f6415800f05eb3ca7f2fadeb3b375cf19e24007c4f31e93d480904e0b4097f4f6e0c40f822f8de23c27bf0960a3d4792e95f4c1d80af95e2bb97b706214c0780efb2114027b8f09f7bef7feff9e73b57b8f9e073db78eea9dbbbf7cf085f43c77f6f2a07c07808fadfb3f37d73367f4f39b7426654f6,
  0x1ff40f7d6fae044117e2ffa03c1682f05dfa40782eff5f9c0d810ffdf540b7f6fc6023eb7ed03e0bbf882b04601bfc808fbe0c4097f4fe9febf681ef3deebc87f2fae00c0e79f00203c34860f21eebc87f1056094077ccff9fe42e855025f840980108a083d57caf3a0041982cf89d03db7b107a11bb975ce79eebfb7eb01deabf67df0aa1bbd67c9041f9bf178efda02c0782afedfe3cf7c4f91edc137baf4de03c07b4fe1ffbba756e85e4bda79f3825b4ad939276634c0,
  0x20c3ee818fddf4c0e828ffa0ac0c7d3012023fe7d901dfcbef827009fb41180efee06407800fb1fc3f880901df440c82cfe1fcc0a808fd1f73eb7f503a03c0082b01e0dbcf7baf75eebf57d301df5bf27f8fee16c0780300a05c19818f9df53d879b021f44097d0f55e83ee806f4debbb8710f3de0425813019eebf2802fe6043fb790ff1f2c007fafde08c0582cfade83cb79cf9df3c007b6f25ec3ec822f91e3bbe75af49ec41e802f99f4be381138271cd79c334674ccc,
  0x20941780300204bfe82702dfd3f17d4fb9ff3ee7f903604c0b7e2fb1fbc0a8210020640d7df03dfcbe982cff608be87d905600412812fe9f8c147d90fe18c2386308e0442387f0fe11c1d7f10721c431856fc206c0e82904e0540d7c6fb604c007c1012063ff81b01e083e97feffa1441c7eb001ef4298830be063fe828ffa16431810fb1fb405856fde03423834f5e093e57c5005fdbe97e6fbdfa3cc7bcfe215bf87f6fa1e3c1189f015fc3e67fae2db9bc570ade9bdb6f,
  0x203bf4831039f43f2820fc9fac12813015f43f37db01e003f580b00dffbf480afb1f84127f905a0ac0d820fe9f73f1812fe5fac0f813041fb414814f92003f97d7056093eb7acf3deebfc83ef59e7bc17a9016073f9802fa9fd41985f009f83d87acfaa01bea784e91d2bda7c8fdde8baa750f05f9bf17acee9d1bc87e4ff2013e57f2fba0bbfa7eef91fa3f17f4f6deabcf79af15f43d6782ee5d0bb77f2fede43a0770eedfebed782eb9d6bca7bb60ec7d78ad35beb5584,
  0x2033fb82afae043e87f2fb204c17805041fbbfd7f6fedf83ec830fddfbc137eefbdfb3fd7e0fa9fdbf382cfc1f8c147dafaa02bf481afbdf9c01830f75f5c0782afe6003f97f30aa1543885cf920041584d0f60d3f97fb0a61cc27851019f93fc80303df6be880f05e16c3483af95eec1983b0d612bd37d8fe61dc4383d029fa41b85b12a123eb82704dfebea7b908626c4d853015fa40588d0d60ec187f6fbe07c227eefe1f9be17f6fa9f53e97c2e6dc3b8d704dddd338a,
  0x20c3ec81b005ffc177ff052063fd7fb019f6413809059fdc1580300203be97ff041fd40680d00200c107e9039f8c177fb045fbbf27f3005f94067eafe5f5bc87e503a05bdd782ee9dd3f97d6f75d63ac7b0f3dffc077baf75f0bfa7faf6de2bda78cf75f43f379aea9ddbcf7e2fb5e23a8732f6dee3fa7b0f29dd3be7e4fc9ef3e4788f65e93cf7def91f0c0b7f8fade6bcd7b4ffe013ca73ce09d33d17e0f25d6380738fb9f73f77beefde93f882f752d95b8b5b6f6e95ad,
  0x2093eb7fb04df73ec802fbdfabf07ecfb5f5be97eefd9fb4057d1045f5c0c7d3026003f8800fb5f8c06811029ff40380901208c157e2ff5f5c0b823002003f27d7002003f27d6f91eb3e780901df5bdd7a4f89fec007fcfb1fdc067f4fedf93d77c4fddf84067c8f11d6bd77bcff9fcbce782f21f94147fefd1e43db7a8fedf83dd7a4f79ecc117dcfc60240a834f81dfbbe7a8f8df8c0677cf35eabf680afa1eabce776f79f8c067bcfc9f33e37c14fab2538aa95229dd2f,
  0x207c047ef04a0740280100df9c03826fd207bff81afea09bea80d061fac077e0fce00bf282703dfb3ea7fcfa9fabf6811045fb3ea82efb9fcbf5830fe5f5be47c8fadf4bf27baf91f23e77fefca003eb7ccf91f7c0e7fcfea05bf77fd02e1cc218050a6103f7831075ffc19837029ffbf47f100e0a3f780efa5f1c2382afea0b41980b01218c2782b02608c3483d0360fbfe7e109a143f17f700a0342381b011fd40583507a0f41a84106204c4f864e59c63aa750e35d1bcc,
  0x2053f581d036064137e7021fd3f57dcfe5fdc0682f011fa3ff81efc9f6c0a7f4fee064077f102a04bf87e6fe9f6c187ed00a053eb81d015fcbf7815055f93f280f002003f97acf91eb3f07eafadf23dd7acf65fdc077c6fa1f93f17faffe06c0e7db06a043fd816fadf8bfa80cfe9f2bdd7a8fc9f9c19824fa1fac0782d0520a3f67e504e094017fcfadfa40d7f704203bf07c907e05bf07b2ee9e8bfa7defa5ea3c37a2fcdfac0c7f6f35f6c0c81b2023a4858c71b24f46d,
  0x1fcbf081101a0bbff7eefddfdc167f6fadf9bf1824fca01bf581f051fb3f27fefc9fdbf97dd03a03c037d9045f5bfc7e2fbdf840a817021ffbf48090020741c81d056053f980103a0e4017f6fe5f94157e0fbdf4bf980efddfc3e2808fea114168390620d40384f0b61543381f05215c2988b08e0c3fc8290920ac26834fca073f783903a1443e83904a10c0485d0aa0dc1b82eff20e4198290ce0f4028290da0dc2384900e1741881102a0d413834cada7323670d359a35f,
  0x1febe87d9029fabed81301207c0c80b00e0541383103e033fb7e8fd1ff414822fa9fa403801059fb3e87ed04a023ee80903df6c117d900e033eb810fc9f5beb82afe604be47acfca0041681cfadfcbf982d0220dbeb7c4fe5fabf5812f89f13eb7c300dffbde792f59f4bf4800f61de3cf79701e063de798f11ebbfa82afbde4be97acf91ffbfc8370c2004227f8f7a0540e7d6ff600be97f1021f6c1c7f0f6def3de7a1011fe3de7c2fa9ee40182d2ee48ca09592065ac9e,
  0x2033fc822fda0ac057f2fd5f440381d025f83f981efc207bed7eefa208bf37d3015fcc007faffdf741580cfadf7bf881efa9f8bec82afd607bf07d4fe603c077d6fe5f6407839056073d880f03a0741c79702deec0e82501208be38190ba15c2188306e084288851021bc438030d21f4488d50761a3f07f104608c237eb05e0f40388d0ae0a4157e501e03bdd8290ce1043088107e16c0d85f10e16c178450da1ec698ab0be2bc078210a61a42e80cb297b2d75f6c216cb08,
  0x1f541582901607c147dcfbdfa4167e9025f540e7eafddf6c1780efda073fd7dcfca0540a7d0fe60ac0d7f8fc1f8c067d5035fdc0c810fa2094047e6f91f93f97e501df73f27d6f9203c0e828f3de44077e90a603bdd7e2fce0340e840fcdf43f4812fbe07bd279af55f8c1a80af71e5bbf7f6fee0f3bd77af0def400808fc9f6be981d0321340a82308208bfd8330761743b88b07215c137fb00a023ec82304e00beb7eefba18bd7794eade73d07eb16a3b44d86316622488,
  0x205c077d3035f7c117eefbe08409809059f9c0c810ff201c0a8030420440580f025fc3e87e0fda0ac117fb062004097eefee06bf08230060c3f480cf05e0bc1790fadf73f9790ee9eb3e3804f75e7bc17a2fc5fac077dcf9a003ff843039fdbf880affe143e47b8ef9ddbe87e3039ea3c97b4f920e3e47aef0de2be37c1031fabfa7df01e0dbeb7b4fd1f4bfc7fd01dfa3dd80500a0e3e17a2ee5e0c0a7f4fd1e63bb7c6fc608bdb7bef35f2c037df3a27b4d89cd3a279501,
  0x1fdbed810fca064117d0fcdffbef82700dfa410809001f740480cfce05bff7d9052034097d9001fe3e87d7025fb416807056053ef82afe5fb418804fadf23eb82b01e063e47bafe603c3681cf91eec0088309e12bf27cd03214418802f75e2bf07ceff9ebbf97d300612c3285af21d7bed80314a03bd6778fb610c2b84ef2dd83d9819015f2bed85505e04c168090261ec4a8490a1fac0f84d05e1cc2680cee9f23e37c1035f1bef7c6fcdfa40c8250a5f740d7d100a15bf1,
  0x20041181103df6bf682efadf8bf07f301e09c0f80afa20340180705e00bf0821005fc40c7ff055fa40c806faa044117f702e00c09811025f7415812fe60740080f071febf28010020740b814f92073f982102203c07822ff20640c80f0560e4077f30720f40783903a004158370720ac1583d0560041c88707a12c2d8370721ac298510aa103ff820f45fc4007ad0360dbeb7e8ff9f6bf980afb1f6be57d702603be97f6fb9f341b840ff606c257ecdc9b73866bcde1bdb70,
  0x1fabef7d103df8c0380efe5fb3f581afa6073f1804ff5f440281d06207c027d8fc9f740b82903e05c0d80efc9fb3f17f3049fe3fe7e504603bee8030020740e7c8fae01bf97baf59e43ca7af03a03beb7b0f5df8beb80ef71e2be17e0ff20ac21840fbe054097d6fe9f4bf07c709e0abed7f0f7dfbc02800fc9e4bd27dafb1fb3f67c4f41fd4037d6fe5f4c037fef39df3e278ef69f8bef794fc9f0bf87f7019f83fa7f302a073ef7bf059f5bff80735e5f4b19cb2da584db,
  0x20240781cfc1fe411822fd5f43f37d0fb1f840682cff5f5bfb7e4ff60940d8290220440d802fa9fac1580104e06c10821031fdc12804fadfbbf581501e03beb7f3001fabf27e4f75eebee80afc9f93eb7c6f89febf97d4f85fabe47feff9f13dd7defd601c167e6f3dea3ed7d705dfdbe47a2f7dffc1d7f4fddeabd57d1099fcbfb7d8fbdf9be77bafb5ee3f4824fb5dd3d17befea07bec75aec5dbbee7f4fd9e83d2770f7e08bf87cafb9ec3ee7f335a7a4c49bb39270cdc,
  0x209c1182afa1f8c017fcffdfa4007e8fd602c1881f02a08c187df009f63f67f7049fabf3808fbdfec0281105a02c0381efe5fdc187db029ff414818fca003f98390c606c0780f0c626c40852f75f940784d08205c0e8170921342982afcdedbe980308e053e77cafb208c2a840f8de53fb83d0e6193e77b8fca01419819021fa3f77c4fe20140b8230b60fc1780d05604c358870560cbec7db002034117fcfc5ee3e67ed01a093e478cf25edbeb7eaebdd7b7f71ce69cf3a9,
  0x20c3f3820ffdf7bf47f7026063ee80b00604409814fedfdc11825055f4bfe813001f63f87e5005f63fe7e5015fac0881efa603c0f824fa6034127d8fe6004078630c6143c87bb01e0ac2f816f75eebf281106a14407806ff611c2f81efe1f53e47bf0da01bef7c2f59f8c1d82af95e4beb7d1091f7bfd802fee05c2e826fe5fd3e67e1085f0403822fee0840c7ed08206be77f1031f23fe7f0f45f53fc7eef79ea3bd764fc5e9c147d8f01f240b8031521f43383d06e2ec2a,
  0x2003fa82700e06bfa7e4fca003fe82300a03bf6805005f740d7f4ffdf43f67d2fb5f4bfe7e4fe5fbc1480504e043fa82afe2033f480cfa206404824f91f5c0780101e00bf27f303a0e42a850fadf23f27df0a9fd3f27eafd20a407818fc5ec3e67f101dfcbe87b8fa9f441c7f2fe9f13f780f07a13bda79cf95f440c7c6fe1e8bd47eeffdf1c097eb02e033f581901dfcc1082d01a054027e4fbdfac0e80f009f43ed7b6fce0d3ea78ef5de83e97e31d646c558b316a3947c,
  0x1fc405830fee01be87ecfd60a4177e700a08c1581903a04be97fd035ffbeb819001f9bf8815009f44107ecff9fa401807059f9c0681d03603c0882af91fcc0e80f039f43f283908e1c411832fca00415841059f73f27f503608bea80102609c0984701a0a3f882d11611c2782106a12c3d8c90de1d3f881f0aa1643983b04604c2986307a14c2c83f0a208c2281110622c4886503a09c1e87d14612c2280b0d61543c87904e14c1782f0960943982ca0552a8453ea8952ab5,
  0x1fbbff7e1025fa3f5818fe9f6c117f0fbdf83fc82d039f7c01813011fec01810ffa09bf77d6fa5fdc007eefbe05c0581cff1ff3f77eaff9fc40981afc9e7be47c8f91f4beb7acf05e7bd7810fadeb3d67aefc9fcbe47c8f8201bec80700df53c37d2f5dfbbfb7a6ec9da3d27c2ff5ef3aa768ee6004097c6f19e4bd07c5075f4bdb7d8fa1ff4057cd015fcbfa81afedec3d67cefbe0abf7782eade53e680101dedbd478af460dbe579af5de8bcf7c55a6cb568add5c6add77,
  0x202bfb82effe00bff7ecfc9fb3fa810fe6074178130620b3fa818fce0c3eb82efbdfec15800fc209c0580f04df93f37fefa9fb3f983105dfebff7e503a1543f84708e0441c88d11a1c3f97f305618c46840ffdf0c0e85b0a20e3eb81b0260941482d04608c1485112a1a4257fd0be1a45c8a307205c1b85f0fa10c1a8110521041783f0060840a7fcffdf8be98050661143783303a093fc85b0fe0ebff7fb0aa1944989b02e0a4058590920ac087f4a554ea9e558ab55029a,
  0x200c167fcfddfdc177eb04a023fc811031f841182cfbdf5bf27f5029ff4007fcff608c0f7db039f540d82b019ffc00814fa2073e9803036084137fefadf5bf27d6fc9fac07800fe5f5c0681afadf93dd7aafe9fbc157cefb1f240681503a05410808fedfa41c821035ff3f87eb08e1042182b05dffc0080b01a03bff7e903a01c11845056013f57ecfb5f73e37ccffa023f47defcdf93f77eefa1f1bf37d102609c007feffa063fd80cffe024137d3011f9c057ed04601409,
  0x207c16807036073f182efb5ffbfc800fddf4413817035ffbea808fc9ffc03831039fb40a7df025fd3ea7e9011fc3fd7d704204be882cfb600c0f806fe5f240082b055fabf981d0560ac29816fe611c3187b05e143f97f104a19c0e80100203bf97e50560b3f980103a0e41c846fe5fcc1c82d0d208c1583307e1443c86d00208c2285509608bfa859029fec2180703e324268250da08c0086300203c077defa60ebfb7f6fcdebc0788501df9c1d81ccdd8fb64646c6da7327,
  0x1fb4167e2fae0c3ff81cff2093ed80d011fa40b81b00e08bf47d9019f6be97f6fa602bf07e8fda073fd7e105e05bf47fcfb205beb82301a073ed81d001f5c0e80f001fbc1c87f0fe1fc248070aa1c446855091f8c0e801072103f87d8ff20c4158810c209c0983d1522bc4a85aff6104468c7136193fb7fb0a21e4357f702a053f985906e0e4268230ca1b3fb84f07e19c3e8a10ce14c1d86f12a2943d82104e104488a10621340c82b0a61542481a96d45a7b4daa2d38a88,
  0x1ff3ee82b05dffbf082b0120b4177d6fd602bf680104df5bef7d9039f9bfe7d902a003f280cfde03c077e8fe5f64107f2fc206c0e830fca00c0c80d039fcc0e801001f9be4800fc9f93e47db039f940e7bcfddfdbeb7e2fc6063fe7d300604bee816ff9f6c1180d05dff40f7ecfc60d3f681afc9fe41881509a0441480b03e013e882905a04c3c81708e14c088610a5fec01816ffdf4c3e80f07e0b40f81b08204c22828ff1ff42b7e304e07c11804e59f3ba0766ef1df3a8,
  0x208bf67ff04a093f3818fa9fcbee82efc1fc3f181f0560940082afb9ffc09829031fdbe97f905df5bea7d8fedf6c027eeffa05c10808fedfcc1380f05607407839072073eb7e5001fcc07806fca003f2824fbe0abf97ecfea06c067f90120a4067df08e0cbf7808fbe02c0782efb9e83ec7b9005fac1a80afbdfe41184efda083ef7fb046093fa824f89fcc1b7cf02611be47d905df83e3802f5df63f57c4f45f0bc0796f9de1406818f4df2c067ef14213c5483d0822440f,
  0x2063f180d04a01c15811035f640b7d2fb20340f81afedf840280cfca01c067eefb209bfd7ed01e013f181105603415830ffdfa41281f045f9c087f70560ac0082b05600bf97c8fe5fcbf4810f3deebeb7b6f79f24007e0fca063f7818fc5f63f87bb012093fd7eaf4deb3f77df021f53d779afa603c0b802f85e43ec805061ff3f17c0f6a05411822ffe09411836fe5f53ed7e4ffa0a3e1774f1dea3de7c501deebc97b8f96083f27dcf29ee3e67e922e4c47e8e322a3f485,
  0x1fc40e7ecfee00c087df01202c15812faa07c0a7f105df5bf27eafba0b401830fa9fe3ea828ff204bf8830fc9f6c0a8310160bbe8828fbdf6410804fadf5bf27f2f75ea40780f001f23df810fca003eb7e6fa9f4be47e4fda004047f505dffbf07e2f9a073f87d0fb1e9bd57a90a200c027aaf55fe3f87e2f91e73d97bf091f741d80b00e003de7a4fd5ea3ff7b4fa1f7be57a4fbdf4bea7d0f55e23f978eff5fabed7e4f81eabe5816fe1e7bec7ab3566acd39bd3066c4b9,
  0x203c157e0fce084087e5029f63f8824fca0c40a7d4fae084087eafc9f53f6821059f94037dd059fa3f87f6fbe023f682102e01c02824fa2033ef7dd01e03c0e82b01e004158470c618c1c8030561543183b0460641583f0520fbff7d709214c2480f0b60bc0387910a1fc2583706e1946188f0edffc0a8650fa2144881cfea0d42d8430a1f9c0682cfe605c0e80d0621fc1582709a06c148990d21c41581705e1fc478850c5fdc248a70e222433848a113a2ad528a494ea93,
  0x1f4c187fafe607c04807025fa3f7809025f8c0a7daff207bed806fca0440980cfa5fac167d506204c1780f04dfac127eafc1fdbfa7ff041fb4177f90560ac2380f0720bc1584703a0ac1a7ff01e0741c825051fe40780b00dfdc0b824ff201c007bcfaa0140281303a01be17f902e0cc1c808fbdedc0985509a0e40080afde11c2185703a04411828f4a013e87e9026114077e4fe9fd40c84b021f83c47e508a17c0080cf75f2c1d88b01606bf67e6e2dcdbbd718ec1c7390,
  0x1fa3ec814fb9f73eb81f055f84037ed039f54137d6fe604bed7e3021fb40d7e300dfd3ed81afa6033f480102a024088190620b3f37f2ffdf6c00808fc9eebe47f30560f3dd7acf7603c1a846fadeb3f28310aa0ac007f504e13c3a850fe5f0bdb7ceff9f93e479af25ec401820f3de23b57a8fc2063dd79af71f84037fefd9f43fd7c1025f7c0c8230b216c1c80903e05c2783f04604c0a7eefedfec0781afc1e73e97b0fe5fe3ff7b0fd5f73fe807196414628eb1a637c6d,
  0x1febf77d4fda0b40f7d4fda04bfd80efedf641081f011fe3f87ed02df940c7f103e0bc0381f025fcbeb7f0fc9f74187d8faa09bf87f106205418817001f5bf27e4fadfa4007d6fe5eebfc7df03a0040081aff2084007cb01df5c087cefb608415814fd9ee4148290aa19bfe830f89fbc0e84b09a02c0680904e1bc2b87af91fabed84104a0ac1084304e064087f700616c217ff015f3c238630ce1cc29812f9a0c413839095fa40080d04210c25814e69b739c710e8dcd380,
  0x1fa3f47ff01e02c007f901a0abf8808fd1fc4127e701e01c0682d041f840f81105e0ac037e6fd20bc1481305df5c017e704df83f980d01e04402823056074388390aa13c1584708e11c1c7f70aa0e43f89103e08c2384d09a0fc11824fc60ac2d81f022013ef82b10616c11818fce11c358630cdfa4198531521c428830f45ffc1f7f4fce034268390260dc1e85706212c3682901a064278710fe20c0b83d0621543387b08206c2e86b0be16c2085c9c13426e4ee9fd3a27b,
  0x20640b7fcfea04bf882cfa6033f37f7051fec0780efcdfcc0a814ffe09c12816fddf540f7defb5ffc0f808ff602c0e7fb00e09c157db031ff3e980cfca03bf27e4fc9fb4077f3001f940180cfca03bf97daffe03bf97e4fc1f73f8813021f5bfd80d01a03bfc7e4f6df7bf67e1035f5bfc7cefaa033fc800fa5f7bee7d307603c0b7ef06a02bd07d8f9df03da79efc9fb3ef7fefedfcbdd7caf6de7bf47bafa1f63e57aaf91fabd27def89f23d579725e4949091d23249c76,
  0x1f93e87ecff1febed7fafd1f8be97e0fb609bed7e4ff1fd4057e2fe5f8c007d6fb20b3f97e103df53fc7e9011fb406800ff9fcbf481f0360bbf37db0e20ac3884703a0b3f982b03a073e67b90aa0ac237fd015f93f280b005febe07c0f9e0f41282102a024178370da0a41081101214411853025fcc178450c20ec2081cf9603be57f8fa1eec498630821c41d87d01608c1480b01608c368470d21e40e84307a14c3b82d03a05c288490ba11c19844d61bc3796f4dd1b1b72,
  0x208c0d81afd5f8c087f2fb20a4127d900a01bef7f4fa5f83f97fafd1ffc0b7e7005fbbe87f303dfa3ff7fb049f9bee7d8fb208bfc7d8fa207bf380cf75f5bf280efe5fdbf27f301e0e423816f91f93f27e90420bbeb7e0fedf7c1581affe01c0c83509a06bfd8050220b433836fb1f440281d0ae083e17bcffa06423814fd5fe3ff7f70c6043ef7f1042013f47c6fea05c08834fe9f3c0882b03603c217eef91f5bef7c8fb1eebe87b8f81f5bf07d51462042a8730ba28c4a,
  0x1f5beb802ff1f73f67f2fba07bec805055fa4177fb03e0bbec7dd01dfc3eb820ff60740a7f8ffe02be97eafe5f9bf380f0220c40a7d302a014027f2fc9fcc0e82b05603be482b01e0e40f8130720742387b0ea1440080704e0541a80d002003dd80f039f54077d703a03c15830f59f5bf2807015fc40e7ef0360bc1780afedfbbe88130460041b8250ae1740d7f10320ec2582d015f3c3587b0ee17c20832ff1fcc0b80efc1f8c137e1026064037f0e4dd33a1736eadcf387]

private def pairRows : Array ℕ := #[
  0x5565555556555555655555565655555565555556555555655555565555565555565555565555565555566666660,
  0x5556555555655555565555556555555655555565555556555555655555655555655555655555655555656666606,
  0x5555655555565555556555555555556555555655555565555556555556555556555556555556555556556666066,
  0x5555565555556555555655555555565555556555555655555565555565555565555565555565555565556660666,
  0x5555556555555655555565555555655555565555556555555655555655555655555655555655555655556606666,
  0x6555555655555565555556555556555555655555565555556555556555556555556555556555556555556066666,
  0x5655555565555556555555655565555556555555655555565555555555555555555555555555555555550666666,
  0x5556555555655555565555555565555556555555655555565555555555565555565555565555566666605555556,
  0x5555655555565555556555555655555565555556555555655555565555655555655555655555656666065555565,
  0x5555565555556555555655556555555655555565555556555555655556555556555556555556556660665555655,
  0x5555556555555655555565555555556555555655555565555556555565555565555565555565556606665556555,
  0x6555555655555565555556555555565555556555555655555565555655555655555655555655556066665565555,
  0x5655555565555556555555655555655555565555556555555655556555556555556555556555550666665655555,
  0x5555655555565555556555555556555555655555565555556555555555565555565555566666605555565555556,
  0x5555565555556555555655555565555556555555655555565555555555655555655555656666065555655555565,
  0x5555556555555655555565555655555565555556555555655555565556555556555556556660665556555555655,
  0x6555555655555565555556556555555655555565555556555555655565555565555565556606665565555556555,
  0x5655555565555556555555655555556555555655555565555556555655555655555655556066665655555565555,
  0x5565555556555555655555565555565555556555555655555565556555556555556555550666666555555655555,
  0x5555565555556555555655555555655555565555556555555655555555565555566666605555565555565555556,
  0x5555556555555655555565555556555555655555565555556555555555655555656666065555655555655555565,
  0x6555555655555565555556555565555556555555655555565555555556555556556660665556555556555555655,
  0x5655555565555556555555655655555565555556555555655555565565555565556606665565555565555556555,
  0x5565555556555555655555566555555655555565555556555555655655555655556066665655555655555565555,
  0x5556555555655555565555555555556555555655555565555556556555556555550666666555556555555655555,
  0x5555556555555655555565555555565555556555555655555565555555566666605555565555565555565555556,
  0x6555555655555565555556555555655555565555556555555655555555656666065555655555655555655555565,
  0x5655555565555556555555655556555555655555565555556555555556556660665556555556555556555555655,
  0x5565555556555555655555565565555556555555655555565555555565556606665565555565555565555556555,
  0x5556555555655555565555555655555565555556555555655555565655556066665655555655555655555565555,
  0x5555655555565555556555556555555655555565555556555555656555550666666555556555556555555655555,
  0x6555555655555565555556555555556555555655555565555556556666605555565555565555565555565555556,
  0x5655555565555556555555655555565555556555555655555565556666065555655555655555655555655555565,
  0x5565555556555555655555565555655555565555556555555655556660665556555556555556555556555555655,
  0x5556555555655555565555555556555555655555565555556555556606665565555565555565555565555556555,
  0x5555655555565555556555555565555556555555655555565555556066665655555655555655555655555565555,
  0x5555565555556555555655555655555565555556555555655555560666666555556555556555556555555655555,
  0x5655556555555555555555565555565555565555565555566666606555555655555565555556555555655555556,
  0x6555555555555555565555655555655555655555655555656666065555556555555655555565555556555555565,
  0x5555555555565555655556555556555556555556555556556660665555565555556555555655555565555555655,
  0x5555565555655556555565555565555565555565555565556606665555655555565555556555555655555556555,
  0x5555655556555565555655555655555655555655555655556066665556555555655555565555556555555565555,
  0x5556555565555655556555556555556555556555556555550666665565555556555555655555565555555655555,
  0x6555555555555555565555655555565555565555566666605555565655555565555556555555655555566555555,
  0x5555555555565555655556555555655555655555656666065555656555555655555565555556555555655555556,
  0x5555565555655556555565555556555556555556556660665556555555556555555655555565555556555555565,
  0x5555655556555565555655555565555565555565556606665565555555565555556555555655555565555555655,
  0x5556555565555655556555555655555655555655556066665655555555655555565555556555555655555556555,
  0x5565555655556555555555556555556555556555550666666555555556555555655555565555556555555565555,
  0x5555555555565555655556555555565555566666605555565555565565555556555555655555565555555655555,
  0x5555565555655556555565555555655555656666065555655555655655555565555556555555655555566555555,
  0x5555655556555565555655555556555556556660665556555556556555555655555565555556555555655555556,
  0x5556555565555655556555555565555565556606665565555565555555556555555655555565555556555555565,
  0x5565555655556555555555555655555655556066665655555655555555565555556555555655555565555555655,
  0x5655556555555555555555566555556555550666666555556555555555655555565555556555555655555556555,
  0x5555565555655556555565555555566666605555565555565555565556555555655555565555556555555565555,
  0x5555655556555565555655555555656666065555655555655555655565555556555555655555565555555655555,
  0x5556555565555655556555555556556660665556555556555556555655555565555556555555655555566555555,
  0x5565555655556555555555555565556606665565555565555565556555555655555565555556555555655555556,
  0x5655556555555555555555565655556066665655555655555655555555556555555655555565555556555555565,
  0x6555555555555555565555656555550666666555556555556555555555565555556555555655555565555555655,
  0x5555655556555565555655556666605555565555565555565555565555655555565555556555555655555556555,
  0x5556555565555655556555556666065555655555655555655555655556555555655555565555556555555565555,
  0x5565555655556555555555556660665556555556555556555556555565555556555555655555565555555655555,
  0x5655556555555555555555566606665565555565555565555565555655555565555556555555655555566555555,
  0x6555555555555555565555656066665655555655555655555655556555555655555565555556555555655555556,
  0x5555555555565555655556550666666555556555556555556555555555556555555655555565555556555555565,
  0x5555565555565555566666605565555655556555555555555555565556555565555655556555555555555555556,
  0x5555655555655555656666065655556555555555555555565555655555655556555565555655556555556555555,
  0x5556555556555556556660666555555555555555565555655556555555565555655556555565555655555655555,
  0x5565555565555565556606665555555555565555655556555565555555555555565555655556555565555565555,
  0x5655555655555655556066665555565555655556555565555655556555555555555555565555655556555556555,
  0x6555556555556555550666665555655556555565555655556555555655556555555555555555565555655555655,
  0x5555565555566666605555565655556555555555555555565555655565555655556555555555555555565555565,
  0x5555655555656666065555656555555555555555565555655556555556555565555655556555555555555555556,
  0x5556555556556660665556555555555555565555655556555565555555655556555565555655556555556555555,
  0x5565555565556606665565555555565555655556555565555655555555565555655556555565555655555655555,
  0x5655555655556066665655555555655556555565555655556555555555555555565555655556555565555565555,
  0x6555556555550666666555555556555565555655556555555555556555555555555555565555655556555556555,
  0x5555566666605555565555566555555555555555565555655556555655556555555555555555565555655555655,
  0x5555656666065555655555655555555555565555655556555565555565555655556555555555555555565555565,
  0x5556556660665556555556555555565555655556555565555655555556555565555655556555555555555555556,
  0x5565556606665565555565555555655556555565555655556555555555655556555565555655556555556555555,
  0x5655556066665655555655555556555565555655556555555555555555565555655556555565555655555655555,
  0x6555550666666555556555555565555655556555555555555555565555555555565555655556555565555565555,
  0x6666605555565555565555565555555555565555655556555565556555555555555555565555655556555556555,
  0x6666065555655555655555655555565555655556555565555655555655556555555555555555565555655555655,
  0x6660665556555556555556555555655556555565555655556555555565555655556555555555555555565555565,
  0x6606665565555565555565555556555565555655556555555555555556555565555655556555555555555555556,
  0x6066665655555655555655555565555655556555555555555555565555655556555565555655556555556555555,
  0x666666555556555556555555655556555555555555555565555655555565555655556555565555655555655555,
  0x5565555555665656556556555665555665555555656556555555575555665565555655655555566565555655655,
  0x5565656655555556555655656555556555555565655655565557556555655665555556565556555555655665555,
  0x5565566555555655656565555566556555555556566555565755555565656556556655555665555555666555556,
  0x6555566565555656555565555566556555555556566555565755556655555665555565556555565556555555665,
  0x5565565565556655555557555565565655656555655555565557555555576655555565555556556555655565565,
  0x5755555556655565565565556555655556555565556655555555575655566555555575555555665556555655655,
  0x5565565655566555555555755565565556556556555665555555755566555655656555655556555565555665555,
  0x6555655555565557556655556556555655655655566555555575555555755665556556555556555565565565556,
  0x5656555565565555665556655555666655555565656565555555556556555555565655655556565565655656555,
  0x6655556555555556655566555555565665555556565656557555555656556565556555565555655655565555665,
  0x6655555555665556655556555555565665555556565656557555555655555555655556566555655566555565556,
  0x5555665556655556556555565555666655555565656565555555556555565556565565655556555665555655565,
  0x5556655565565655566555656556555655655655566555555575556556555565555565565556655755556555556,
  0x5565565655656555655555565565565556556556555665555555755555555556655565565655566555655655655,
  0x5555667555555566555655656555655556555565556655555555575565565565556655555557555555565655565,
  0x6556555655655655566555555565565655656555655555565557555556655555555665556556556555655565556,
  0x6655555565565656555565655566556555555556566555565755555565556555556655555556655555665556556,
  0x5665556555655565566655556555556555555565655655565557556655555565655565565556566555555565565,
  0x6556555655565556656565555665555665555555656556555555575565655555566556555565566555555565655,
  0x5555656556555555576556556556555655565556656565555565555555666556555655565556656565556556555,
  0x5565655655565557555655565655565556555665556555566555655565555655555555666556555655565555665,
  0x6565556555565665555555665565655556555555565555665665556555565655556555655665555556555556565,
  0x5656555655555566555555565556566555656555555555565566555655556555655665555556555565655555656,
  0x5655555555655556566555655556655555666655555665555565555656556555555556656565555565655555557,
  0x5565565555655556565656555566555556656555556655555655565555657555555656555556565665556555556,
  0x6556556565555555565655655565565655555556655556655655555565565556566555555655655556555665555,
  0x5555665656556556556565556555655656555555565555565656556555656555565665555556555655565556655,
  0x6555655655556556555566555655555566555555566565556555565565656565555655556556555555565565565,
  0x6556555566555665555555565555656655555556656555565556566565556555565555655655565556656556555,
  0x5555655655555575555556565555655565566555555655656565555565555665556655555555665556656555655,
  0x6565555557555555655655555555655565566555555655656565556655556555555556655566555565566555565,
  0x5655555656555555756555565565556555565655555656555565655565555656555565565555665556655665555,
  0x5565565555665556656655556655555565656565555555555556565555565655655556565565656565556565555,
  0x5556556555565565555665556555555656555655555555575565655565655656555565566655555556555655556,
  0x5556555665556555566555655556565565555555755565555556565556566555555655655556556655555556565,
  0x6555565556655565556555656565555556555755555556556565555566556555655565555556656555565565556,
  0x6555565555655655565556655566555556655655656565555655565656555556565555556565555565655665555,
  0x5655555555655556566555655566555556655655656565555655565555565565655555657555555656555555656,
  0x6655555565656565555555555565555656555565565555665556656556555555665565556555565655555565655,
  0x5565655555565665555556565565565555655655566655556555556555555655656565555656555556566555565,
  0x6655555655565555655565565555655565655656555565566655555655555566555555566565556555565555575,
  0x6555556655555655565555656555565556565565655556555665556565555556656555555656555655555555557,
  0x5655655565655555566556555555656655555565566555655665555565565655555556655556655655555556556]

private def dual (i : Fin 91) (j : Fin 134) : ℤ :=
  ((dualRows[i.val]! >>> (11*j.val)) % 2048 : ℕ) - (1024 : ℤ)

def pairTable : Matrix (Fin 134) (Fin 91) ℤ := fun i j =>
  ((pairRows[i.val]! >>> (4*j.val)) % 16 : ℕ) - (5 : ℤ)

private def basisIds : Array ℕ := #[0, 16, 32, 48, 8, 24, 40, 31, 47, 7, 23, 39, 6, 13, 22, 38, 5, 14, 30, 37, 4, 20, 29, 45, 12, 19, 28, 44, 11, 27, 36, 43, 10, 26, 35, 2, 18, 49, 85, 72, 59, 95, 82, 91, 78, 65, 52, 88, 75, 84, 71, 58, 94, 81, 68, 77, 64, 51, 87, 74, 61, 70, 57, 93, 80, 67, 54, 98, 104, 103, 102, 101, 100, 110, 109, 108, 107, 106, 105, 115, 114, 113, 112, 118, 117, 120, 119, 125, 124, 123, 122]

private def frameIds : Array (ℕ × ℕ × ℕ) := #[
  (1,13,1),
  (1,107,22),
  (2,19,70),
  (2,118,112),
  (3,4,160),
  (3,97,12),
  (4,10,29),
  (4,95,73),
  (6,24,146),
  (6,101,165),
  (7,32,17),
  (7,104,36),
  (9,28,109),
  (9,100,153),
  (10,62,1),
  (10,105,22),
  (11,35,70),
  (12,54,160),
  (12,134,12),
  (13,29,29),
  (13,153,73),
  (15,56,146),
  (15,126,165),
  (16,83,17),
  (16,137,36),
  (17,68,109),
  (17,139,153),
  (18,88,1),
  (18,167,22),
  (19,58,70),
  (19,151,112),
  (20,58,160),
  (21,15,12),
  (21,94,29),
  (22,13,73),
  (22,107,146),
  (23,26,165),
  (23,99,17),
  (24,7,36),
  (24,93,109),
  (26,23,153),
  (26,117,1),
  (27,57,22)]

private def rootIds : Array ℕ := #[5, 41, 72, 14, 25, 71, 50]
/-- Ordered basis labels in the translation coordinates of the Gram matrix. -/
def basisLine (j : Fin 91) : Label :=
  let n := basisIds[j.val]!
  (⟨n/49%3, Nat.mod_lt _ (by decide +kernel)⟩, ((n/7%7 : ℕ) : ZMod 7), ((n%7 : ℕ) : ZMod 7))

/-- Arithmetic in F₁₃[i], i² = 2, represented in the basis (1,i). -/
abbrev E13 := ZMod 13 × ZMod 13
private def decode13 (n : ℕ) : E13 := ((n%13 : ℕ), (n/13 : ℕ))
private def times (x y : E13) : E13 := (x.1*y.1+2*x.2*y.2, x.1*y.2+x.2*y.1)
private def bar (x : E13) : E13 := (x.1, -x.2)
private def pow13 (x : E13) : ℕ → E13
  | 0 => (1,0)
  | n+1 => times (pow13 x n) x

private def det13 (a b : E13 × E13) := times a.1 b.2-times a.2 b.1
private def diffForm (p q : E13 × E13) (r : E13) : E13 × E13 :=
  (p.1-times r q.1, p.2-times r q.2)

private def frame (i : Fin 43) : E13 × E13 × E13 :=
  let t := frameIds[i.val]!
  (decode13 t.1, decode13 t.2.1, decode13 t.2.2)

private def forms (i : Fin 43) : Fin 4 → E13 × E13 :=
  let (a,c,t) := frame i
  ![((1,0),0), (0,(1,0)), (a,-times t (bar c)), (c,times t (bar a))]

private def roots13 (a : ZMod 7) := decode13 rootIds[a.val]!

/-- Every frame is isotropic, every pair of coordinate forms is independent,
and the two roots in each pulled-back linear equation are distinct. -/
theorem hermitian_frames :
    (∀ j : ZMod 7, times (roots13 j) (roots13 j) = -pow13 (decode13 17) j.val ∧
      roots13 j ≠ -roots13 j) ∧
    (∀ j : Fin 7, pow13 (decode13 17) j.val = (1,0) ↔ j = 0) ∧
    pow13 (decode13 17) 7 = (1,0) ∧
    ∀ i : Fin 43, (times (frame i).1 (bar (frame i).1) +
      times (frame i).2.1 (bar (frame i).2.1) = -(1,0) ∧
      times (frame i).2.2 (bar (frame i).2.2) = (1,0)) ∧
      ∀ j k : Fin 4, j ≠ k → det13 (forms i j) (forms i k) ≠ 0 := by decide +kernel

private def labels4 (i : Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if i = 0 then (0,1,2,3) else if i = 1 then (0,2,1,3) else (0,3,1,2)

private def conicPair (i : Fin 43) (l : Label) : ℤ :=
  let (p,q,r,v) := labels4 l.1
  let (a,b) := exponents l.1 l.2
  let first := fun z => diffForm (forms i p) (forms i q) z
  let second := fun z => diffForm (forms i r) (forms i v) z
  let meet := fun x y => if det13 (first x) (second y) = 0 then (1:ℤ) else 0
  let u := roots13 a
  let w := roots13 b
  meet u w + meet (-u) w + meet u (-w) + meet (-u) (-w)

/-- The integral matrix used for saturation is checked against the actual
line Gram entries and the four determinant tests for every conic-line pair. -/
theorem pair_table_origins :
    (∀ i j : Fin 91, pairTable ⟨i.val, by omega⟩ j = gram (basisLine i) (basisLine j)) ∧
    (∀ (i : Fin 43) (j : Fin 91), pairTable ⟨91+i.val, by omega⟩ j = conicPair i (basisLine j)) := by
  decide +kernel
/-- The first 91 rows are line restrictions. The last 43 are intersections with
squared isotropic graphs over the field of order 169. The integral left inverse
reconstructs each coefficient of a class from its pairings. -/
theorem integral_left_inverse : ∃ A : Matrix (Fin 91) (Fin 134) ℤ, A*pairTable = 1 := by
  refine ⟨dual, packed_inverse dual pairTable 1048576 560 5 (by decide +kernel) ?_ ?_ (by decide +kernel) ?_⟩
  · decide +kernel
  · decide +kernel
  · have h : ∀ i : Fin 91, tabSum 134 (fun k => dual i k * pack 1048576 91 (pairTable k)) =
        (1048576:ℤ)^i.val := by decide +kernel
    simpa only [tabSum_eq] using h

/-- If all the measured pairings of a rational class are integral, its 91 line
coordinates are integral. This is a statement about a saturated lattice. -/
theorem saturation (x : Fin 91 → ℚ) (v : Fin 134 → ℤ)
    (hx : (pairTable.map (Int.castRingHom ℚ)).mulVec x = fun i => (v i : ℚ)) :
    ∃ z : Fin 91 → ℤ, ∀ i, x i = (z i : ℚ) := by
  obtain ⟨A,hA⟩ := integral_left_inverse
  refine ⟨A.mulVec v, ?_⟩
  have hI := congrArg (fun M : Matrix (Fin 91) (Fin 91) ℤ => M.map (Int.castRingHom ℚ)) hA
  simp only [Matrix.map_mul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)] at hI
  have h := congrArg (fun u => (A.map (Int.castRingHom ℚ)).mulVec u) hx
  rw [Matrix.mulVec_mulVec, hI, Matrix.one_mulVec] at h
  intro i
  simpa [Matrix.mulVec, dotProduct] using congrFun h i
private def seedGrids : Array ℕ := #[
  0x282258241890609600a0a00a,
  0x96080292844a1200a2580822,
  0x24184a1082220892849060282]

private def seedCoefficients : Array ℕ := #[
  0x42108422f7bdf0841ef84210842108421084210842108bdef7c2107be108421084210842108421084210842108bdef7c2107be1084e739ce73,
  0x46318c21194a307c6528c2108c6107c210842118c630846528c1f194a3084231841f08421084210842118c630846528c1f194a308294b5a949,
  0x3def7c1f07be108bdef7c2107be10842108420f7bdf07c1ef8422f7bdf0841ef8421084210842108420f7bdf07c1ef8422f7bdf085ad5adad6]
abbrev Diag := ZMod 7 × ZMod 7 × ZMod 7

def physicalLabel (l : Label) : Label := (l.1, exponents l.1 l.2)

private def crossKey (i j : Fin 3) (t : Grid) : ZMod 7 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then t.1-t.2 else t.1+t.2

/-- Gram entries in the exponents of the two ratios defining each physical line. -/
def intersection (x y : Label) : ℤ :=
  if x.1 = y.1 then
    if x.2 = y.2 then -5 else if x.2.1 = y.2.1 ∨ x.2.2 = y.2.2 then 1 else 0
  else if crossKey x.1 y.1 x.2 = crossKey y.1 x.1 y.2 then 1 else 0

theorem line_labels : ∀ x y, gram x y = intersection (physicalLabel x) (physicalLabel y) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩; revert i a b j c d; decide +kernel

private def offset (g : Diag) (i : Fin 3) : Grid :=
  if i = 0 then (g.1-g.2.1,g.2.2) else if i = 1 then (g.1-g.2.2,g.2.1) else (g.1,g.2.1-g.2.2)

/-- Pullback on line labels by a normalized diagonal change of coordinates. -/
def move (g : Diag) (l : Label) : Label := (l.1,l.2+offset g l.1)

private theorem move_add (g h : Diag) (l : Label) : move g (move h l) = move (g+h) l := by
  rcases l with ⟨i,u,v⟩
  fin_cases i <;> simp [move, offset, Prod.ext_iff] <;> abel_nf <;> simp

@[simp] private theorem move_zero (l : Label) : move 0 l = l := by
  rcases l with ⟨i,u,v⟩; fin_cases i <;> simp [move,offset]

def seed (i : Fin 3) (l : Label) : ℤ :=
  ((seedGrids[i.val]! >>> (2*(7*l.2.1.val+l.2.2.val))) % 4 : ℕ)

private def seedCoeff (i : Fin 3) (j : Fin 91) : ℤ :=
  ((seedCoefficients[i.val]! >>> (5*j.val)) % 32 : ℕ) - (16 : ℤ)

theorem seed_classes : ∀ i : Fin 3,
    (∑ j, seedCoeff i j) = 6 ∧
    (∑ j, seedCoeff i j * seed i (physicalLabel (basisLine j))) = -12 ∧
    ∀ l, (∑ j, seedCoeff i j * intersection (physicalLabel (basisLine j)) l) = seed i l := by
  simp only [← tabSum_eq]
  decide +kernel

private theorem seed_separates : ∀ i j g, (∀ l, seed i l = seed j (move g l)) → i = j ∧ g = 0 := by decide +kernel
private theorem seed_bounded : ∀ i l, seed i l ≤ 2 := by decide +kernel
private theorem plane_mark (l k : Label) : 1-intersection l k = 6 ↔ l = k := by
  rcases l with ⟨i,x⟩; rcases k with ⟨j,y⟩
  by_cases hi : i = j
  · subst j
    by_cases h : x = y
    · subst y; simp [intersection]
    · simp [intersection,h]; split <;> decide +kernel
  · simp [intersection,hi]; split <;> decide +kernel

def spaceWord (p : Fin 3 × Diag) (l : Label) := seed p.1 (move p.2 l)
def planeWord (l k : Label) := 1-intersection l k

theorem spaceWord_injective : Function.Injective spaceWord := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  have hcomp (l : Label) := congrFun he (move (-g) l)
  simp only [spaceWord, move_add, add_neg_cancel, move_zero] at hcomp
  obtain ⟨hij,hgh⟩ := seed_separates i j (h+-g) hcomp
  exact Prod.ext hij ((sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hgh)).symm)

def sexticWord : Label ⊕ (Fin 3 × Diag) → Label → ℤ := Sum.elim planeWord spaceWord

/-- An actual set of 1,176 distinct length-147 integer vectors. -/
theorem sextic_words : (Set.range sexticWord).ncard = 1176 := by
  have hp : Function.Injective planeWord := by
    intro i j he
    exact ((plane_mark j i).mp ((congrFun he i).symm.trans ((plane_mark i i).mpr rfl))).symm
  have hd (l : Label) (z : Fin 3 × Diag) : planeWord l ≠ spaceWord z := by
    intro he
    have hs := seed_bounded z.1 (move z.2 l)
    have h := congrFun he l
    change 1-intersection l l = seed z.1 (move z.2 l) at h
    rw [(plane_mark l l).mpr rfl] at h
    omega
  have hi : Function.Injective sexticWord := by
    rintro (l|p) (k|q) h
    · exact congrArg Sum.inl (hp h)
    · exact (hd l q h).elim
    · exact (hd k p h.symm).elim
    · exact congrArg Sum.inr (spaceWord_injective h)
  rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]; decide +kernel

/-- The three coplanar lines in the reference plane have exponents (0,0). -/
def quarticSeed (l : Label) : ℤ :=
  1-intersection (0,0) l-intersection (1,0) l-intersection (2,0) l

def quarticWord (g : Diag) (l : Label) := quarticSeed (move g l)

theorem quartic_words : (Set.range quarticWord).ncard = 343 := by
  have hsep : ∀ g, (∀ l, quarticSeed l = quarticWord g l) → g = 0 := by decide +kernel
  have hi : Function.Injective quarticWord := by
    intro g h hh
    have he (l : Label) := congrFun hh (move (-g) l)
    simp only [quarticWord, move_add, add_neg_cancel, move_zero] at he
    have hz := hsep (h+-g) he
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)).symm
  rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]; decide +kernel
/-- An incidence word is represented by an explicit integer linear combination
of lines of the given hyperplane degree and self-intersection. -/
def Represents (w : Label → ℤ) (d sq : ℤ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℤ) (l : Fin n → Label),
    (∑ j, c j) = d ∧ (∑ j, c j*w (l j)) = sq ∧
    ∀ k, (∑ j, c j*intersection (l j) k) = w k

private theorem cross_add (i j : Fin 3) (a b : Grid) :
    crossKey i j (a+b) = crossKey i j a + crossKey i j b := by
  unfold crossKey; split <;> simp [Prod.fst_add,Prod.snd_add] <;> abel

private theorem move_isometry (g : Diag) (x y : Label) :
    intersection (move g x) (move g y) = intersection x y := by
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  by_cases hij : i = j
  · subst j; simp [move,intersection]
  · have key : ∀ (i j : Fin 3) (g : Diag), i ≠ j →
        crossKey i j (offset g i) = crossKey j i (offset g j) := by decide +kernel
    simp [move,intersection,hij,cross_add,key i j g hij]

private theorem represents_move {w : Label → ℤ} {d sq : ℤ} (h : Represents w d sq) (g : Diag) :
    Represents (fun k => w (move g k)) d sq := by
  obtain ⟨n,c,l,hd,hs,hw⟩ := h
  refine ⟨n,c,fun j => move (-g) (l j),hd,?_,?_⟩
  · simpa only [move_add, add_neg_cancel, move_zero] using hs
  · intro k
    change (∑ j, c j * intersection (move (-g) (l j)) k) = w (move g k)
    rw [← hw (move g k)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← move_isometry g (move (-g) (l j)) k, move_add, add_neg_cancel, move_zero]

theorem space_classes (z : Fin 3 × Diag) : Represents (spaceWord z) 6 (-12) := by
  apply represents_move (w := seed z.1)
  exact ⟨91,seedCoeff z.1,fun j => physicalLabel (basisLine j),seed_classes z.1⟩

private def planeCoeff : Fin 8 → ℤ := Fin.cases (-1) (fun _ => 1)
private def planeLines (k : Label) : Fin 8 → Label :=
  Fin.cases k (fun i => (0,0,(i : ZMod 7)))

theorem plane_classes (k : Label) : Represents (planeWord k) 6 0 := by
  have H : ∀ l : Label, tabSum 7 (fun j => intersection (0,0,(j : ZMod 7)) l) = 1 ∧
      tabSum 7 (fun j => intersection l (0,0,(j : ZMod 7))) = 1 := by decide +kernel
  simp only [tabSum_eq] at H
  refine ⟨8,planeCoeff,planeLines k,?_,?_,?_⟩
  · rw [Fin.sum_univ_succ]; simp [planeCoeff]
  · rw [Fin.sum_univ_succ]
    simp [planeCoeff,planeLines,planeWord,Finset.sum_sub_distrib,H]
    simp [intersection]
  · intro l
    rw [Fin.sum_univ_succ]
    simp [planeCoeff,planeLines,planeWord,H]
    ring

private def quarticCoeff (i : Fin 10) : ℤ := if i.val < 3 then -1 else 1
private def quarticLines (i : Fin 10) : Label :=
  if h : i.val < 3 then (⟨i.val,h⟩,0) else (0,0,((i.val-3 : ℕ) : ZMod 7))

theorem quartic_classes (g : Diag) : Represents (quarticWord g) 4 (-8) := by
  apply represents_move (w := quarticSeed)
  refine ⟨10,quarticCoeff,quarticLines,?_,?_,?_⟩ <;> simp only [← tabSum_eq] <;> decide +kernel

theorem line_classes (k : Label) : Represents (intersection k) 1 (-5) := by
  refine ⟨1,fun _ => 1,fun _ => k,?_,?_,?_⟩ <;> simp [intersection]

/-- Exactly 1,176 distinct words in this exhibited family, each represented by a
degree-six lattice class, with the square identifying the two families. -/
theorem exhibited_sextic_classes :
    (Set.range sexticWord).ncard = 1176 ∧
    (∀ k, Represents (sexticWord (.inl k)) 6 0) ∧
    (∀ z, Represents (sexticWord (.inr z)) 6 (-12)) :=
  ⟨sextic_words,plane_classes,space_classes⟩
/-- Each labelled line lies on the septic. -/
theorem line_equation {R : Type*} [CommRing R] {u v : R} (hu : u^7 = 1) (hv : v^7 = 1)
    (x y : R) : powerSum (-u*x) x (-v*y) y = 0 := by
  unfold powerSum
  linear_combination -x^7*hu-y^7*hv

/-- The plane through the reference triangle cuts out three lines and this quartic. -/
theorem quartic_plane_factor {R : Type*} [CommRing R] (x y z : R) :
    powerSum x y z (-(x+y+z)) =
      -7*(x+y)*(x+z)*(y+z)*(((x+y+z)^2-(x*y+x*z+y*z))^2+(x+y+z)*x*y*z) := by
  unfold powerSum
  ring

section PrimeField

local instance : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩

private def parameter29 (i : Fin 3) : ZMod 29 := ![2,7,21] i

private def onLine29 (i : Fin 3) (a b : ZMod 7) (u v : ZMod 29) : Bool :=
  let s := parameter29 i
  let x := -(7:ZMod 29)^a.val*u
  let y := -(7:ZMod 29)^b.val*v
  let h := e₁ x u y v
  decide (e₂ x u y v = s*h^2 ∧ e₃ x u y v = (2*s-1)*h^3)

private def halfContact (i : Fin 3) (a b : ZMod 7) (u v : ZMod 29) : Bool :=
  let s := parameter29 i
  let A := 1-(7:ZMod 29)^a.val
  let B := 1-(7:ZMod 29)^b.val
  let U := -(7:ZMod 29)^a.val
  let V := -(7:ZMod 29)^b.val
  let h := A*u+B*v
  let du := 2*U*u+A*B*v-2*s*h*A
  let dv := 2*V*v+A*B*u-2*s*h*B
  let ku := 2*U*B*u*v+A*V*v^2-3*(2*s-1)*h^2*A
  let kv := U*B*u^2+2*A*V*u*v-3*(2*s-1)*h^2*B
  decide (du = 0 ∧ dv = 0 ∧ ku = 0 ∧ kv = 0)

private def rationalWeight (i : Fin 3) (a b : ZMod 7) (u v : ZMod 29) : ℤ :=
  if onLine29 i a b u v then if halfContact i a b u v then 2 else 1 else 0

private def extensionPair29 (i : Fin 3) (a b : ZMod 7) : Bool :=
  let s := parameter29 i
  let A := 1-(7:ZMod 29)^a.val
  let B := 1-(7:ZMod 29)^b.val
  let U := -(7:ZMod 29)^a.val
  let V := -(7:ZMod 29)^b.val
  let q₀ := U-s*A^2
  let q₁ := (1-2*s)*A*B
  let q₂ := V-s*B^2
  let v := 2*s-1
  let k₀ := -v*A^3
  let k₁ := U*B-3*v*A^2*B
  let k₂ := A*V-3*v*A*B^2
  let k₃ := -v*B^3
  decide (q₂ ≠ 0 ∧ (∀ t : ZMod 29, q₀+q₁*t+q₂*t^2 ≠ 0) ∧
    q₂^2*k₀-q₂*k₂*q₀+k₃*q₁*q₀ = 0 ∧
    q₂^2*k₁-q₂*k₂*q₁+k₃*(q₁^2-q₀*q₂) = 0)

/-- Common rational branches, including infinity and tangencies, together with
irreducible quadratic factors of the two binary restrictions at 29. -/
theorem prime_field_seeds :
    IsPrimitiveRoot (7 : ZMod 29) 7 ∧
    ∀ i a b, seed i (0,a,b) = rationalWeight i a b 0 1 +
      tabSum 29 (fun t => rationalWeight i a b 1 t) + (if extensionPair29 i a b then 2 else 0) := by
  constructor
  · let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
    have hd : orderOf (7:ZMod 29) = 7 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
    exact hd ▸ IsPrimitiveRoot.orderOf (7:ZMod 29)
  · decide +kernel

end PrimeField

/-- For each paired scaling, the seven translates of a basis line have the
pairings prescribed by the translate identity. Other source labels reduce to
these by simultaneous diagonal translation. -/
private def pairedMove (i : Fin 3) (k : ZMod 7) : Diag :=
  if i=0 then (k,k,0) else if i=1 then (k,0,k) else (0,-k,-k)

theorem translate_on_lines : ∀ (i j : Fin 3) (l : Label),
    tabSum 7 (fun k => intersection (move (pairedMove i k) (j,0)) l) =
    2 - tabSum 7 (fun a => tabSum 7 fun b => intersection (j,0) (i,a,b) * intersection (i,a,b) l) := by
  decide +kernel
private theorem diagonal_transitive (l : Label) :
    ∃ g : Diag, move g (l.1,0) = l := by
  rcases l with ⟨i,a,b⟩
  fin_cases i
  · exact ⟨(a,0,b),by simp [move,offset]⟩
  · exact ⟨(a,b,0),by simp [move,offset]⟩
  · exact ⟨(a,b,0),by simp [move,offset]⟩

/-- The translate formula holds for every pair of physical lines. -/
theorem translate_identity (i : Fin 3) (x y : Label) :
    (∑ k : Fin 7, intersection (move (pairedMove i k) x) y) =
      2 - ∑ t : Grid, intersection x (i,t)*intersection (i,t) y := by
  obtain ⟨g,hx⟩ := diagonal_transitive x
  let x₀ : Label := (x.1,0)
  let y₀ := move (-g) y
  have hy : move g y₀ = y := by simp [y₀, move_add]
  have swap (h : Diag) : move h (move g x₀) = move g (move h x₀) := by rw [move_add,move_add,add_comm]
  have base := translate_on_lines i x.1 y₀
  simp only [tabSum_eq] at base
  have grid_sum (F : Grid → ℤ) : (∑ t : Grid, F t) = ∑ a : Fin 7, ∑ b : Fin 7, F (a,b) := by
    rw [Fintype.sum_prod_type]
    apply Fintype.sum_equiv (Equiv.refl _ : ZMod 7 ≃ Fin 7) _ _
    intro a
    apply Fintype.sum_equiv (Equiv.refl _ : ZMod 7 ≃ Fin 7) _ _
    intro b
    rfl
  have left : (∑ k : Fin 7, intersection (move (pairedMove i k) x) y) =
      ∑ k : Fin 7, intersection (move (pairedMove i k) x₀) y₀ := by
    apply Finset.sum_congr rfl
    intro k _
    calc _ = intersection (move g (move (pairedMove i k) x₀)) (move g y₀) := by rw [hy,← swap,hx]
         _ = _ := move_isometry _ _ _
  have right :
      (∑ t : Grid, intersection x₀ (i,t)*intersection (i,t) y₀) =
      ∑ t : Grid, intersection x (i,t)*intersection (i,t) y := by
    apply Fintype.sum_equiv (Equiv.addRight (offset g i)) _ _
    intro t
    change _ = intersection x (move g (i,t)) * intersection (move g (i,t)) y
    calc _ = intersection (move g x₀) (move g (i,t)) *
             intersection (move g (i,t)) (move g y₀) := by rw [move_isometry,move_isometry]
         _ = _ := by rw [hy]; rw [show move g x₀ = x from hx]
  rw [left,← right,grid_sum]
  exact base

theorem hermitian_coordinates :
    (∀ a : ZMod 13, a^2 ≠ 2) ∧ (∀ x : E13, pow13 x 13 = bar x) := by decide +kernel
section Projection29

local instance : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩

/-- Resultant of A t² + B t + C and D t³ + E t² + F t + G.
Modulo the quadric, A² times the cubic has remainder R₁ t + R₀. -/
private def elim29 (s h k l : ZMod 29) : ZMod 29 :=
  let A := -s
  let B := (1-2*s)*h
  let C₀ := k-s*h^2
  let D := -(2*s-1)
  let E := -3*(2*s-1)*h
  let F := k-3*(2*s-1)*h^2
  let G := l-(2*s-1)*h^3
  let R₀ := A^2*G-A*E*C₀+D*B*C₀
  let R₁ := A^2*F-A*E*B+D*(B^2-A*C₀)
  A*R₀^2-B*R₀*R₁+C₀*R₁^2

private def image29 (s x y z : ZMod 29) := elim29 s (x+y+z) (x*y+x*z+y*z) (x*y*z)

/-- Elimination in the forgotten coordinate over any commutative ring. -/
theorem binary_elimination {R : Type*} [CommRing R] (A B C D E F G t : R)
    (hq : A*t^2+B*t+C = 0) (hk : D*t^3+E*t^2+F*t+G = 0) :
    let u := A^2*G-A*E*C+D*B*C
    let v := A^2*F-A*E*B+D*(B^2-A*C)
    A*u^2-B*u*v+C*v^2 = 0 := by
  intro u v
  have h : u = -v*t := by
    dsimp only [u,v]; linear_combination A^2*hk-(A*D*t+A*E-B*D)*hq
  rw [h]
  linear_combination v^2*hq

theorem projected_equation {s x y z t : ZMod 29}
    (hq : e₂ x y z t = s*(e₁ x y z t)^2)
    (hk : e₃ x y z t = (2*s-1)*(e₁ x y z t)^3) : image29 s x y z = 0 := by
  unfold image29 elim29
  apply binary_elimination (t := t)
  · unfold e₁ e₂ at hq; linear_combination hq
  · unfold e₁ e₃ at hk; linear_combination hk

private def imageGradient29 (s x y z : ZMod 29) : Bool :=
  let coeff : Fin 7 → ZMod 29 := ![28,6,7,26,18,7,24]
  let deriv := fun a b c => ∑ j : Fin 7, coeff j * image29 s (a+j.val) b c
  decide (deriv x y z ≠ 0 ∨ deriv y x z ≠ 0 ∨ deriv z x y ≠ 0)

/-- Derivatives from the seven evaluations at 0 through 6 for a sextic.
The moment equations give the coefficient of X for every monomial of degree at most six. -/
theorem derivative_moments29 : ∀ j : Fin 7,
    (∑ n : Fin 7, (![28,6,7,26,18,7,24] n : ZMod 29)*(n.val : ZMod 29)^j.val) =
      (if j.val = 1 then 1 else 0) := by decide +kernel

/-- Each projected representative has 54 rational zeros, all affine and nonsingular. -/
theorem projection29_counts : ∀ i : Fin 3,
    tabSum 29 (fun x => tabSum 29 (fun y => if image29 (parameter29 i) x y 1 = 0 then 1 else 0)) = 54 ∧
    (∀ t : ZMod 29, image29 (parameter29 i) 1 t 0 ≠ 0) ∧ image29 (parameter29 i) 0 1 0 ≠ 0 ∧
    ∀ x y : ZMod 29, image29 (parameter29 i) x y 1 = 0 → imageGradient29 (parameter29 i) x y 1 = true := by
  decide +kernel

end Projection29
/-- Evaluation of the normalized plane equations on the affine chart Z=1. -/
def model29 (p : Fin 3 × Grid) (x y : ZMod 29) : ZMod 29 :=
  (![4,9,5] p.1 : ZMod 29)*image29 (parameter29 p.1) (7^p.2.1.val*x) (7^p.2.2.val*y) 1

private def modelKey (v : ZMod 29 → ZMod 29 → ZMod 29) : ℕ :=
  (v 1 0).val + 29*(v 0 1).val + 29^2*(v 1 1).val + 29^3*(v 1 2).val

private def modelKeys : Array ℕ := #[57578, 395457, 157947, 107980, 302019, 276586, 269510, 395653, 313873, 176442, 121429, 332288, 540653, 645430, 35722, 371078, 438851, 371223, 643475, 405269, 335959, 181203, 511513, 152058, 603327, 104382, 457399, 667301, 619356, 234816, 644035, 250940, 583744, 395157, 706820, 520140, 247453, 673492, 42394, 687209, 512078, 247656, 635345, 498900, 702074, 106298, 243149, 199214, 621048, 138224, 519574, 118678, 271363, 228530, 317966, 174561, 250931, 304291, 682161, 199050, 557374, 174168, 433602, 94485, 707110, 598882, 298268, 100691, 391967, 536184, 344278, 223551, 566099, 559835, 367304, 423941, 117382, 155055, 313540, 51409, 220914, 427017, 324705, 48422, 391357, 199145, 538329, 34193, 349626, 54725, 227536, 637784, 385020, 682154, 239411, 511953, 80810, 315855, 262001, 644511, 417238, 493305, 121322, 617367, 95396, 522706, 522561, 180071, 484890, 635168, 552605, 309005, 466352, 229045, 365084, 646355, 333242, 563531, 98748, 566444, 167665, 182600, 346972, 702454, 294424, 542809, 438603, 123083, 674576, 166148, 48147, 699777, 575599, 471397, 674774, 685504, 611873, 553583, 74909, 160981, 71091, 504061, 415553, 201475, 234013, 648481, 71004]

/-- Four evaluations distinguish the 147 normalized projected equations at 29. -/
theorem projected_models29 :
    (∀ p, model29 p 0 0 = 1) ∧ (Set.range model29).ncard = 147 := by
  constructor
  · decide +kernel
  · let key (p : Fin 3 × Grid) := modelKeys[49*p.1.val+7*p.2.1.val+p.2.2.val]!
    have hk : ∀ p, modelKey (model29 p) = key p := by decide +kernel
    have hi : Function.Injective key := by
      change ∀ a b, key a = key b → a = b
      decide +kernel
    have h : Function.Injective model29 := by
      intro p q e
      apply hi
      rw [← hk,← hk,e]
    rw [Set.ncard_range_of_injective h, Nat.card_eq_fintype_card]
    decide +kernel
section CharacterCounts

/-- Reduction of the binary Jacobi sum in the indicated embedding at a split prime. -/
private def jacobi (p : ℕ) [NeZero p] (a b : Fin 6) : ZMod p :=
  ∑ x : ZMod p, x^((p-1)/7*(a.val+1))*(1-x)^((p-1)/7*(b.val+1))

theorem jacobi29 : ∀ a b, jacobi 29 a b ≠ 0 ↔ 7 ≤ a.val+b.val+2 := by decide +kernel
theorem jacobi71 : ∀ a b, jacobi 71 a b ≠ 0 ↔ 7 ≤ a.val+b.val+2 := by decide +kernel
theorem jacobi113 : ∀ a b, jacobi 113 a b ≠ 0 ↔ 7 ≤ a.val+b.val+2 := by decide +kernel

abbrev CharacterTriple := Fin 6 × Fin 6 × Fin 6

private def admissible (c : CharacterTriple) : Bool :=
  decide ((c.1.val+c.2.1.val+c.2.2.val+3)%7 ≠ 0)

private def paired (c : CharacterTriple) : Bool :=
  decide (c.1.val+c.2.1.val+2 = 7 ∨ c.1.val+c.2.2.val+2 = 7 ∨ c.2.1.val+c.2.2.val+2 = 7)

private def detects (c : CharacterTriple) (t : Fin 6) : Bool :=
  let a := ((c.1.val+1)*(t.val+1))%7
  let b := ((c.2.1.val+1)*(t.val+1))%7
  let d := ((c.2.2.val+1)*(t.val+1))%7
  decide (7 < a+b ∧ 7 ≤ (a+b)%7+d)

/-- The character count and the existence of a nondivisible embedding for
each of the other 96 character triples. -/
theorem primitive_character_census :
    (Finset.univ.filter (fun c => admissible c = true)).card = 186 ∧
    (Finset.univ.filter (fun c => (admissible c && paired c) = true)).card = 90 ∧
    (Finset.univ.filter (fun c => (admissible c && !paired c) = true)).card = 96 ∧
    ∀ c, admissible c → (!paired c = true ↔ ∃ t, detects c t = true) := by decide +kernel

end CharacterCounts
end Wave12.X7
