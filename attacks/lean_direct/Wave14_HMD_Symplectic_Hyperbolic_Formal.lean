import Mathlib

open scoped BigOperators
open Finset

namespace Wave14

def hmdMap (q : ℕ) {r s : ℕ} (p : Fin r × Fin s) : ℕ :=
  q ^ (p.1 : ℕ) * (2 * (p.2 : ℕ) + 1)

def hmdGrid (r s q : ℕ) : Finset ℕ :=
  Finset.univ.image (hmdMap q : Fin r × Fin s → ℕ)

def addEnergy (U : Finset ℕ) : ℕ :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter
    (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2) |>.card

def mulEnergy (U : Finset ℕ) : ℕ :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter
    (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2) |>.card

 theorem hmdGrid_card (r s q : ℕ) (hq : q.Prime) (hb : 2*s < q) :
    Function.Injective (hmdMap q : Fin r × Fin s → ℕ) ∧
      (hmdGrid r s q).card = r*s := by
  have aux (i k a b : ℕ) (ha : 0 < a) (hb' : 0 < b)
      (haq : a < q) (hbq : b < q)
      (he : q^i*a = q^k*b) : i = k := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hk : k = i + (k-i) := by omega
      have hh : q^i*a = q^i*(q^(k-i)*b) := by
        conv_lhs => rw [he, hk, pow_add, mul_assoc]
      have hp : 0 < q^i := pow_pos hq.pos _
      have hh' : a = q^(k-i)*b := by nlinarith
      have hd : q ∣ a := by
        rw [hh', show k-i = (k-i-1)+1 by omega, pow_succ]
        exact ⟨q^(k-i-1)*b, by ring⟩
      exact (not_le_of_gt haq) (Nat.le_of_dvd ha hd)
    · have hi : i = k + (i-k) := by omega
      have hh : q^k*b = q^k*(q^(i-k)*a) := by
        conv_lhs => rw [← he, hi, pow_add, mul_assoc]
      have hp : 0 < q^k := pow_pos hq.pos _
      have hh' : b = q^(i-k)*a := by nlinarith
      have hd : q ∣ b := by
        rw [hh', show i-k = (i-k-1)+1 by omega, pow_succ]
        exact ⟨q^(i-k-1)*a, by ring⟩
      exact (not_le_of_gt hbq) (Nat.le_of_dvd hb' hd)
  have hinj : Function.Injective (hmdMap q : Fin r × Fin s → ℕ) := by
    intro x y he
    change q^(x.1 : ℕ)*(2*(x.2 : ℕ)+1) =
      q^(y.1 : ℕ)*(2*(y.2 : ℕ)+1) at he
    have hx := x.2.isLt
    have hy := y.2.isLt
    have hi := aux _ _ _ _ (by omega) (by omega) (by omega) (by omega) he
    have hp : 0 < q^(y.1 : ℕ) := pow_pos hq.pos _
    rw [hi] at he
    have hj : (x.2 : ℕ) = (y.2 : ℕ) := by nlinarith
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  refine ⟨hinj, ?_⟩
  rw [hmdGrid, Finset.card_image_of_injective _ hinj]
  simp

 theorem hmdGrid_exists_nontrivial_satisfier :
    Nat.Prime 17 ∧ 4*4 < 17 ∧ (hmdGrid 2 4 17).card = 8 := by decide

 theorem hmdGrid_counterexample_without_prime_bound :
    Nat.Prime 3 ∧ (hmdGrid 2 2 3).card = 3 ∧
      ¬ Function.Injective (hmdMap 3 : Fin 2 × Fin 2 → ℕ) := by decide

-- Finite Cauchy--Schwarz in its collision-count formulation.
 theorem collision_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → B) (V : Finset B)
    (hf : ∀ a ∈ S, f a ∈ V) :
    (S.card : ℝ)^2 ≤ (V.card : ℝ) *
      (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
  classical
  let F := fun b => S.filter (fun a => f a = b)
  have hs : ∑ b ∈ V, (F b).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, F, Finset.mem_filter]
      exact ⟨fun ⟨b, _, ha, _⟩ => ha, fun ha => ⟨f a, hf a ha, ha, rfl⟩⟩
    · intro a ha b hb hab
      exact Finset.disjoint_left.mpr (by
        intro x hx hy
        exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
  have hc : ∑ b ∈ V, (F b).card * (F b).card =
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
    simp_rw [← Finset.card_product]
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, F]
      constructor
      · rintro ⟨b, _, ⟨ha, hfa⟩, hb, hfb⟩
        exact ⟨⟨ha,hb⟩, hfa.trans hfb.symm⟩
      · rintro ⟨⟨ha,hb⟩, he⟩
        exact ⟨f p.1, hf _ ha, ⟨ha,rfl⟩, hb, he.symm⟩
    · intro a ha b hb hab
      exact Finset.disjoint_left.mpr (by
        intro p hp hq
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        exact hab (h1.symm.trans h2))
  have h := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ))
    (fun b => ((F b).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hs' : ∑ b ∈ V, ((F b).card : ℝ) = S.card := by exact_mod_cast hs
  have hc' : ∑ b ∈ V, ((F b).card : ℝ)^2 =
      (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
    simp only [pow_two]
    exact_mod_cast hc
  rw [hs', hc'] at h
  simpa [mul_comm] using h

 theorem hmd_subset_energy_lower_bounds (r s q : ℕ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hq : q.Prime) (hb : 4*s < q)
    (U : Finset ℕ) (hU : U ⊆ hmdGrid r s q) (hne : U.Nonempty) :
    (2*(r : ℝ)^3*s) * addEnergy U ≥ (U.card : ℝ)^4 ∧
    (2*(r : ℝ)*s^2) * mulEnergy U ≥ (U.card : ℝ)^4 := by
  classical
  have hex (a : ℕ) (ha : a ∈ U) : ∃ p : Fin r × Fin s, hmdMap q p = a := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hU ha)
    exact ⟨p,hp⟩
  let row (a : ℕ) : Fin r × Fin s :=
    if ha : a ∈ U then Classical.choose (hex a ha) else
      (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hrow (a : ℕ) (ha : a ∈ U) : hmdMap q (row a) = a := by
    simp only [row, ha, ↓reduceDIte]
    exact Classical.choose_spec (hex a ha)
  let P := (U ×ˢ U).filter (fun p => (row p.1).1 = (row p.2).1)
  have hP : (U.card : ℝ)^2 ≤ (r : ℝ)*P.card := by
    simpa [P] using collision_bound U (fun a => (row a).1)
      (Finset.univ : Finset (Fin r)) (by simp)
  let V := ((Finset.range r) ×ˢ (Finset.range (2*s))).image
    (fun p => 2*q^p.1*(p.2+1))
  have hV : V.card ≤ r*(2*s) := by
    dsimp [V]
    exact Finset.card_image_le.trans (by simp)
  have hf (p : ℕ × ℕ) (hp : p ∈ P) : p.1+p.2 ∈ V := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hm
    apply Finset.mem_image.mpr
    refine ⟨((row p.1).1.val, (row p.1).2.val+(row p.2).2.val), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨(row p.1).1.isLt, by have := (row p.1).2.isLt; have := (row p.2).2.isLt; omega⟩
    · conv_rhs => rw [← hrow p.1 ha, ← hrow p.2 hb']
      simp only [hmdMap, ← he]
      ring
  have hA := collision_bound P (fun p => p.1+p.2) V hf
  have hsub : ((P ×ˢ P).filter (fun p => p.1.1+p.1.2 = p.2.1+p.2.2)).card ≤ addEnergy U := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, P] at hp ⊢
    exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.2⟩
  have hV' : (V.card : ℝ) ≤ (r : ℝ)*(2*s) := by exact_mod_cast hV
  have hsub' : (((P ×ˢ P).filter (fun p => p.1.1+p.1.2 = p.2.1+p.2.2)).card : ℝ) ≤ (addEnergy U : ℝ) := by
    exact_mod_cast hsub
  have hA' := hA.trans (mul_le_mul hV' hsub' (by positivity) (by positivity))
  have hP' := mul_le_mul hP hP (by positivity) (by positivity)
  constructor
  · calc
      (U.card : ℝ)^4 = (U.card : ℝ)^2 * (U.card : ℝ)^2 := by ring
      _ ≤ ((r : ℝ)*P.card)*((r : ℝ)*P.card) := hP'
      _ = (r : ℝ)^2 * (P.card : ℝ)^2 := by ring
      _ ≤ (r : ℝ)^2 * ((r : ℝ)*(2*s)*addEnergy U) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ = 2*(r : ℝ)^3*s*addEnergy U := by ring
  · let W := ((Finset.range (2*r)) ×ˢ ((Finset.range s) ×ˢ (Finset.range s))).image
      (fun p => q^p.1*(2*p.2.1+1)*(2*p.2.2+1))
    have hW : W.card ≤ 2*r*(s*s) := by
      dsimp [W]
      exact Finset.card_image_le.trans (by simp)
    have hw (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) : p.1*p.2 ∈ W := by
      obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hp
      apply Finset.mem_image.mpr
      refine ⟨((row p.1).1.val+(row p.2).1.val, (row p.1).2.val, (row p.2).2.val), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by have := (row p.1).1.isLt; have := (row p.2).1.isLt; omega,
          (row p.1).2.isLt, (row p.2).2.isLt⟩
      · conv_rhs => rw [← hrow p.1 ha, ← hrow p.2 hb']
        simp only [hmdMap, pow_add]
        ring
    have hh := collision_bound (U ×ˢ U) (fun p => p.1*p.2) W hw
    change ((U ×ˢ U).card : ℝ)^2 ≤ (W.card : ℝ)*mulEnergy U at hh
    rw [Finset.card_product, Nat.cast_mul] at hh
    have hW' : (W.card : ℝ) ≤ 2*(r : ℝ)*(s*s) := by exact_mod_cast hW
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hW' (show 0 ≤ (mulEnergy U : ℝ) by positivity))
    simpa only [pow_two, pow_succ, pow_zero, one_mul, mul_assoc] using hh'

 theorem hmd_energy_exists_nontrivial_satisfier :
    ({1,3} : Finset ℕ) ⊆ hmdGrid 2 4 17 ∧
    addEnergy {1,3} = 6 ∧ mulEnergy {1,3} = 6 := by decide

-- Without containment, a singleton already violates the bounds at r = 0;
-- this does not isolate containment. Instead use a large arbitrary interval.
 theorem hmd_energy_counterexample_without_containment :
    ¬ (({1,2,3,4,5} : Finset ℕ) ⊆ hmdGrid 1 1 5) ∧
    2 * addEnergy {1,2,3,4,5} < 5^4 ∧
    2 * mulEnergy {1,2,3,4,5} < 5^4 := by decide

-- Part B

def c (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  ![![1, 0], ![0, -1]]

def T {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![1, t], ![0, 1]]

 theorem symplectic_transvection_commutator {R : Type*} [CommRing R] (t : R) :
    c R * c R = 1 ∧ T t * T (-t) = 1 ∧
      c R * T t * c R * T (-t) = T (-2*t) := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [c, Fin.sum_univ_two]
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [T, Fin.sum_univ_two]
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp [c, T]; try ring)

 theorem symplectic_commutator_surjective_of_isUnit_two {R : Type*}
    [CommRing R] (h : IsUnit (2 : R)) (s : R) :
    ∃ t : R, c R * T t * c R * T (-t) = T s := by
  rcases h with ⟨u, hu⟩
  refine ⟨-((↑(u⁻¹) : R) * s), ?_⟩
  rw [(symplectic_transvection_commutator _).2.2]
  congr 1
  rw [← hu]
  simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, Units.mul_inv, one_mul]

 theorem symplectic_exists_nontrivial_satisfier :
    IsUnit (2 : ZMod 5) ∧
    c (ZMod 5) * T (2 : ZMod 5) * c (ZMod 5) * T (-2 : ZMod 5) = T 1 ∧
    T (1 : ZMod 5) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact IsUnit.of_mul_eq_one (3 : ZMod 5) (by decide)
  · rw [(symplectic_transvection_commutator _).2.2]
    congr 1
  · intro h
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 5) => m 0 1) h
    simp [T] at hh
    exact absurd hh (by decide)

 theorem symplectic_counterexample_without_unit_two :
    ¬ IsUnit (2 : ZMod 2) ∧
    (∀ t : ZMod 2, c (ZMod 2) * T t * c (ZMod 2) * T (-t) = 1) ∧
    ¬ (∃ t : ZMod 2, c (ZMod 2) * T t * c (ZMod 2) * T (-t) = T 1) := by
  have hz : (2 : ZMod 2) = 0 := by decide
  have ht : T (0 : ZMod 2) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have h : ∀ t : ZMod 2, c (ZMod 2) * T t * c (ZMod 2) * T (-t) = 1 := by
    intro t
    rw [(symplectic_transvection_commutator t).2.2, hz]
    simpa using ht
  refine ⟨by rw [hz]; simp, h, ?_⟩
  rintro ⟨t, he⟩
  rw [h t] at he
  have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 2) => m 0 1) he
  simp [T] at hh

-- Part C
 theorem hypersurface_line_contact_dimension (n d : ℕ)
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hb : d ≤ n+1) : d-2 ≤ n-1 := by omega

def fermatCubic (x y z : ℂ) : ℂ := x^3+y^3+z^3

 theorem cubic_complement_two_point_line :
    fermatCubic 1 0 0 = 1 ∧
    (∀ s t : ℂ, fermatCubic s t (-t) = s^3) ∧
    (∀ s t : ℂ, fermatCubic s t (-t) = 0 ↔ s = 0) ∧
    (∀ z : ℂ, fermatCubic 1 z (-z) ≠ 0) := by
  have h (s t : ℂ) : fermatCubic s t (-t) = s^3 := by unfold fermatCubic; ring
  refine ⟨by norm_num [fermatCubic], h, ?_, ?_⟩
  · intro s t; rw [h]; simp
  · intro z; rw [h]; norm_num

 theorem b71_exists_nontrivial_satisfier :
    2 ≤ (3 : ℕ) ∧ 2 ≤ (4 : ℕ) ∧ 4 ≤ 3+1 ∧ 4-2 ≤ 3-1 ∧
    (∀ z : ℂ, fermatCubic 1 z (-z) ≠ 0) := by
  exact ⟨by decide, by decide, by decide, by decide,
    cubic_complement_two_point_line.2.2.2⟩

 theorem b71_counterexample_without_degree_bound :
    2 ≤ (2 : ℕ) ∧ 2 ≤ (4 : ℕ) ∧ ¬ (4-2 ≤ (2 : ℕ)-1) := by decide

#print axioms hmdGrid_card
#print axioms hmdGrid_exists_nontrivial_satisfier
#print axioms hmdGrid_counterexample_without_prime_bound
#print axioms collision_bound
#print axioms hmd_subset_energy_lower_bounds
#print axioms hmd_energy_exists_nontrivial_satisfier
#print axioms hmd_energy_counterexample_without_containment
#print axioms symplectic_transvection_commutator
#print axioms symplectic_commutator_surjective_of_isUnit_two
#print axioms symplectic_exists_nontrivial_satisfier
#print axioms symplectic_counterexample_without_unit_two
#print axioms hypersurface_line_contact_dimension
#print axioms cubic_complement_two_point_line
#print axioms b71_exists_nontrivial_satisfier
#print axioms b71_counterexample_without_degree_bound

end Wave14
