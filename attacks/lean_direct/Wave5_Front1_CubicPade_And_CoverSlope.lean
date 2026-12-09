-- Wave5_Front1_CubicPade_And_CoverSlope.lean
import Mathlib
import AbcInequalityRelative
import EffectiveMordellSharp
import EffectiveRoth
import SharpMordellConjecture

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/- Offline proof candidate. The bivariate theorem uses ordinary derivatives.
   The Pade section formalizes exact finite identities and separation lemmas.
   The cover section is the arithmetic transport layer and archive projections;
   it does not construct the Fermat scheme or formalize local differents. -/

/- Bivariate isotropic contact, represented as Q[X][Y].
   mixedPartialAt uses actual iterated Polynomial.derivative operators.
   Its Taylor-coefficient bridge is proved from coeff_derivative and
   derivative_comp, without invoking a Taylor API or assuming divisibility. -/
noncomputable section

namespace Bivariate
open Polynomial

abbrev BivQ := Polynomial (Polynomial ℚ)
abbrev BivR := Polynomial (Polynomial ℝ)

def diagonalHom (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →+* Polynomial R :=
  Polynomial.evalRingHom Polynomial.X

def translateHom (R : Type*) [CommRing R] (a : R) :
    Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

@[simp] lemma translateHom_apply {R : Type*} [CommRing R]
    (a : R) (p : Polynomial R) :
    translateHom R a p = p.comp (Polynomial.X + Polynomial.C a) := rfl

noncomputable def realBivariateHom : BivQ →+* BivR :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℝ))

noncomputable def baseShift (a : ℝ) : Polynomial ℚ →+* Polynomial ℝ :=
  (translateHom ℝ a).comp (Polynomial.mapRingHom (algebraMap ℚ ℝ))

noncomputable def bivariateShift (a : ℝ) : BivQ →+* BivR :=
  (Polynomial.mapRingHom (translateHom ℝ a)).comp
    ((translateHom (Polynomial ℝ) (Polynomial.C a)).comp realBivariateHom)

noncomputable def reverseShift (a : ℝ) : Polynomial ℝ →+* Polynomial ℝ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C a)

/-- Actual ordinary mixed derivatives: differentiate in Y, substitute Y=a,
    differentiate the resulting X-polynomial, and substitute X=a. -/
noncomputable def mixedPartialAt (P : BivQ) (a : ℝ) (i j : ℕ) : ℝ :=
  ((Polynomial.derivative^[i])
    (((Polynomial.derivative^[j]) (realBivariateHom P)).eval (Polynomial.C a))).eval a

lemma iterate_derivative_eval_zero {R : Type*} [CommRing R]
    (p : Polynomial R) (n : ℕ) :
    ((Polynomial.derivative^[n]) p).eval 0 = (n.factorial : R) * p.coeff n := by
  induction n generalizing p with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, Polynomial.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring

lemma iterate_derivative_translate {R : Type*} [CommRing R]
    (p : Polynomial R) (a : R) (n : ℕ) :
    (Polynomial.derivative^[n]) (p.comp (Polynomial.X + Polynomial.C a)) =
      ((Polynomial.derivative^[n]) p).comp (Polynomial.X + Polynomial.C a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      simp [Polynomial.derivative_comp]

/-- Taylor's exact coefficient identity, proved using ordinary derivatives.
    It holds over every commutative ring, without division by a factorial. -/
lemma iterate_derivative_eval_taylor {R : Type*} [CommRing R]
    (p : Polynomial R) (a : R) (n : ℕ) :
    ((Polynomial.derivative^[n]) p).eval a =
      (n.factorial : R) * (p.comp (Polynomial.X + Polynomial.C a)).coeff n := by
  have hz := iterate_derivative_eval_zero (p.comp (Polynomial.X + Polynomial.C a)) n
  rw [iterate_derivative_translate] at hz
  simpa [Polynomial.eval_comp] using hz

lemma iterate_derivative_C_mul {R : Type*} [CommRing R]
    (p : Polynomial R) (a : R) (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.C a * p) =
      Polynomial.C a * (Polynomial.derivative^[n]) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      simp [Polynomial.derivative_mul]

lemma bivariateShift_coeff (P : BivQ) (a : ℝ) (j : ℕ) :
    ((bivariateShift a) P).coeff j =
      (((realBivariateHom P).comp
        (Polynomial.X + Polynomial.C (Polynomial.C a))).coeff j).comp
          (Polynomial.X + Polynomial.C a) := by
  simp [bivariateShift]

/-- The bridge uses the actual iterated derivatives defined above. -/
lemma mixedPartialAt_eq_taylor (P : BivQ) (a : ℝ) (i j : ℕ) :
    mixedPartialAt P a i j = ((i.factorial * j.factorial : ℕ) : ℝ) *
      (((bivariateShift a) P).coeff j).coeff i := by
  let U : BivR := realBivariateHom P
  let V : BivR := U.comp (Polynomial.X + Polynomial.C (Polynomial.C a))
  have hj : ((Polynomial.derivative^[j]) U).eval (Polynomial.C a) =
      Polynomial.C (j.factorial : ℝ) * V.coeff j := by
    simpa [V] using iterate_derivative_eval_taylor U (Polynomial.C a) j
  have hs : ((bivariateShift a) P).coeff j =
      (V.coeff j).comp (Polynomial.X + Polynomial.C a) := by
    simpa [U, V] using bivariateShift_coeff P a j
  change ((Polynomial.derivative^[i])
    (((Polynomial.derivative^[j]) U).eval (Polynomial.C a))).eval a = _
  rw [hj, iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    iterate_derivative_eval_taylor, hs]
  push_cast
  ring

noncomputable def IsotropicAt (P : BivQ) (a : ℝ) (h : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < h → mixedPartialAt P a i j = 0

noncomputable def degree₀ (P : BivQ) : ℕ :=
  P.support.sup fun j => (P.coeff j).natDegree

def degree₁ (P : BivQ) : ℕ := P.natDegree

lemma diagonal_shift_hom (a : ℝ) :
    (diagonalHom ℝ).comp (bivariateShift a) =
      (baseShift a).comp (diagonalHom ℚ) := by
  ext <;> simp [diagonalHom, bivariateShift, baseShift, realBivariateHom, translateHom]

lemma reverse_base_shift_hom (a : ℝ) :
    (reverseShift a).comp (baseShift a) =
      Polynomial.mapRingHom (algebraMap ℚ ℝ) := by
  ext <;> simp [reverseShift, baseShift, translateHom]

lemma natDegree_sum_bound {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial ℚ) (D : ℕ)
    (hF : ∀ i ∈ s, (F i).natDegree ≤ D) :
    (∑ i ∈ s, F i).natDegree ≤ D := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty => intro hF; simp
  | @insert i s hi ih =>
      intro hF
      rw [Finset.sum_insert hi]
      have hadd : (F i + ∑ j ∈ s, F j).natDegree ≤
          max (F i).natDegree (∑ j ∈ s, F j).natDegree := by
        first
        | exact Polynomial.natDegree_add_le _ _
        | exact Polynomial.natDegree_add_le
      exact hadd.trans
        (max_le (hF i (Finset.mem_insert_self i s))
          (ih fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma diagonal_degree_le (P : BivQ) :
    ((diagonalHom ℚ) P).natDegree ≤ degree₀ P + degree₁ P := by
  classical
  have hdiag : (diagonalHom ℚ) P = ∑ j ∈ P.support, P.coeff j * (Polynomial.X : Polynomial ℚ) ^ j := by
    simp [diagonalHom, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hdiag]
  apply natDegree_sum_bound
  intro j hj
  have hj₀ : (P.coeff j).natDegree ≤ degree₀ P := by
    exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj
  have hj₁ : j ≤ P.natDegree := by
    exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  calc
    (P.coeff j * (Polynomial.X : Polynomial ℚ) ^ j).natDegree
        ≤ (P.coeff j).natDegree + ((Polynomial.X : Polynomial ℚ) ^ j).natDegree :=
      by first | exact Polynomial.natDegree_mul_le | exact Polynomial.natDegree_mul_le _ _
    _ ≤ degree₀ P + degree₁ P := by
      simpa [degree₁] using Nat.add_le_add hj₀ hj₁

lemma diagonal_X_pow_dvd (T : BivR) (h : ℕ)
    (hz : ∀ i j : ℕ, i + j < h → (T.coeff j).coeff i = 0) :
    (Polynomial.X : Polynomial ℝ) ^ h ∣ (diagonalHom ℝ) T := by
  classical
  have hdiag : (diagonalHom ℝ) T = ∑ j ∈ T.support, T.coeff j * (Polynomial.X : Polynomial ℝ) ^ j := by
    simp [diagonalHom, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hdiag]
  apply Finset.dvd_sum
  intro j hj
  by_cases hhj : h ≤ j
  · refine ⟨T.coeff j * Polynomial.X ^ (j - h), ?_⟩
    have hx : (Polynomial.X : Polynomial ℝ) ^ j =
        Polynomial.X ^ h * Polynomial.X ^ (j - h) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hx]
    ring
  · have hlow : (Polynomial.X : Polynomial ℝ) ^ (h - j) ∣ T.coeff j := by
      apply Polynomial.X_pow_dvd_iff.mpr
      intro i hi
      apply hz i j
      omega
    obtain ⟨Q, hQ⟩ := hlow
    refine ⟨Q, ?_⟩
    rw [hQ]
    calc
      Polynomial.X ^ (h - j) * Q * Polynomial.X ^ j =
          (Polynomial.X : Polynomial ℝ) ^ ((h - j) + j) * Q := by
        rw [pow_add]
        ring
      _ = Polynomial.X ^ h * Q := by
        congr 2
        omega

lemma isotropic_diagonal_multiplicity (P : BivQ) (a : ℝ) (h : ℕ)
    (hiso : IsotropicAt P a h) :
    (Polynomial.X - Polynomial.C a) ^ h ∣
      ((diagonalHom ℚ) P).map (algebraMap ℚ ℝ) := by
  have hz : ∀ i j : ℕ, i + j < h →
      (((bivariateShift a) P).coeff j).coeff i = 0 := by
    intro i j hij
    have hp := hiso i j hij
    rw [mixedPartialAt_eq_taylor] at hp
    have hn : (((i.factorial * j.factorial : ℕ) : ℝ)) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp hp).resolve_left hn
  have hd := diagonal_X_pow_dvd ((bivariateShift a) P) h hz
  have he : (diagonalHom ℝ) ((bivariateShift a) P) =
      (baseShift a) ((diagonalHom ℚ) P) := by
    exact congrArg (fun f : BivQ →+* Polynomial ℝ => f P) (diagonal_shift_hom a)
  rw [he] at hd
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨(reverseShift a) Q, ?_⟩
  have hr := congrArg (reverseShift a) hQ
  have hrmap : (reverseShift a) ((baseShift a) ((diagonalHom ℚ) P)) =
      ((diagonalHom ℚ) P).map (algebraMap ℚ ℝ) := by
    exact congrArg (fun f : Polynomial ℚ →+* Polynomial ℝ => f ((diagonalHom ℚ) P))
      (reverse_base_shift_hom a)
  rw [hrmap] at hr
  simpa [reverseShift, map_mul, map_pow] using hr

/-- Descent of root multiplicity from the real root of an irreducible rational
polynomial. The degree-three and nonzero hypotheses are retained to match the
requested interface; this divisibility implication itself needs neither. -/
theorem irreducible_cubic_pow_dvd
    (f N : Polynomial ℚ) (hf : Irreducible f)
    (hdeg : f.natDegree = 3) (hN : N ≠ 0)
    (α : ℝ) (hα : Polynomial.aeval α f = 0) (h : ℕ)
    (hmult : (Polynomial.X - Polynomial.C α) ^ h ∣
      N.map (algebraMap ℚ ℝ)) :
    f ^ h ∣ N := by
  classical
  let i : ℚ →+* ℝ := algebraMap ℚ ℝ
  let l : Polynomial ℝ := Polynomial.X - Polynomial.C α
  have hlne : l ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hz
    simpa [l] using hc
  have hlnu : ¬ IsUnit l := by
    intro hu
    have hz : IsUnit (0 : ℝ) := by
      simpa [l] using hu.map (Polynomial.evalRingHom α)
    exact not_isUnit_zero hz
  have hlprime : Prime l := by
    dsimp [l]
    first
    | exact (Polynomial.irreducible_X_sub_C α).prime
    | exact Polynomial.prime_X_sub_C α
  have root_dvd : ∀ M : Polynomial ℚ,
      Polynomial.aeval α M = 0 → f ∣ M := by
    intro M hM
    have hmu : ¬ IsUnit (minpoly ℚ α) := by
      intro hu
      have hz : IsUnit (0 : ℝ) := by
        simpa using hu.map (Polynomial.aeval α)
      exact not_isUnit_zero hz
    rcases minpoly.dvd ℚ α hα with ⟨g, hg⟩
    have hgu : IsUnit g := by
      apply Or.resolve_left _ hmu
      first
      | exact hf.isUnit_or_isUnit _ _ hg
      | exact hf.isUnit_or_isUnit hg
    rcases hgu with ⟨u, rfl⟩
    rcases minpoly.dvd ℚ α hM with ⟨b, hb⟩
    refine ⟨(↑(u⁻¹) : Polynomial ℚ) * b, ?_⟩
    rw [hb, hg]
    calc
      minpoly ℚ α * b =
          minpoly ℚ α * (((↑u : Polynomial ℚ) * ↑(u⁻¹)) * b) := by simp
      _ = (minpoly ℚ α * ↑u) * (↑(u⁻¹) * b) := by ring
  have hlf : l ∣ f.map i := by
    change (Polynomial.X - Polynomial.C α) ∣ f.map i
    apply Polynomial.dvd_iff_isRoot.mpr
    change (f.map i).eval α = 0
    change Polynomial.eval₂ i α f = 0 at hα
    simpa only [Polynomial.eval_map] using hα
  rcases hlf with ⟨R, hRfac⟩
  have hsep : (f.map i).Separable := hf.separable.map
  have hsq : Squarefree (f.map i) := hsep.squarefree
  have hR : ¬ l ∣ R := by
    rintro ⟨S, hS⟩
    have hll : l * l ∣ f.map i := by
      refine ⟨S, ?_⟩
      rw [hRfac, hS]
      ring
    apply hlnu
    first
    | exact hsq l hll
    | exact hsq hll
  have cancel_extra : ∀ (k : ℕ) (q : Polynomial ℝ),
      l ^ k ∣ R * q → l ^ k ∣ q := by
    intro k
    induction k with
    | zero =>
        intro q hq
        simpa using one_dvd q
    | succ k ih =>
        intro q hq
        rcases hq with ⟨u, hu⟩
        have hlprod : l ∣ R * q := by
          refine ⟨l ^ k * u, ?_⟩
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hu
        rcases (hlprime.dvd_or_dvd hlprod).resolve_left hR with ⟨v, hv⟩
        have hRv : R * v = l ^ k * u := by
          apply mul_left_cancel₀ hlne
          calc
            l * (R * v) = R * q := by rw [hv]; ring
            _ = l ^ (k + 1) * u := hu
            _ = l * (l ^ k * u) := by rw [pow_succ]; ring
        rcases ih v ⟨u, hRv⟩ with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hv, hw, pow_succ]
        ring
  have lift : ∀ (k : ℕ) (M : Polynomial ℚ),
      l ^ k ∣ M.map i → f ^ k ∣ M := by
    intro k
    induction k with
    | zero =>
        intro M hM
        simpa using one_dvd M
    | succ k ih =>
        intro M hM
        have hlM : l ∣ M.map i := by
          rcases hM with ⟨u, hu⟩
          refine ⟨l ^ k * u, ?_⟩
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hu
        have hMeval : Polynomial.aeval α M = 0 := by
          have he := Polynomial.dvd_iff_isRoot.mp hlM
          change (M.map i).eval α = 0 at he
          rw [Polynomial.eval_map] at he
          exact he
        rcases root_dvd M hMeval with ⟨Q, hQ⟩
        rcases hM with ⟨u, hu⟩
        have hRQ : R * Q.map i = l ^ k * u := by
          apply mul_left_cancel₀ hlne
          calc
            l * (R * Q.map i) = M.map i := by
              rw [hQ, Polynomial.map_mul, hRfac]
              ring
            _ = l ^ (k + 1) * u := hu
            _ = l * (l ^ k * u) := by rw [pow_succ]; ring
        have hQmult : l ^ k ∣ Q.map i := cancel_extra k (Q.map i) ⟨u, hRQ⟩
        rcases ih Q hQmult with ⟨S, hS⟩
        refine ⟨S, ?_⟩
        rw [hQ, hS, pow_succ]
        ring
  exact lift h N hmult

/-- The degree cost of contact order h with an irreducible cubic. -/
theorem irreducible_cubic_degree_floor
    (f N : Polynomial ℚ) (hf : Irreducible f)
    (hdeg : f.natDegree = 3) (hN : N ≠ 0)
    (α : ℝ) (hα : Polynomial.aeval α f = 0) (h : ℕ)
    (hmult : (Polynomial.X - Polynomial.C α) ^ h ∣
      N.map (algebraMap ℚ ℝ)) :
    3 * h ≤ N.natDegree := by
  have hdvd := irreducible_cubic_pow_dvd f N hf hdeg hN α hα h hmult
  have hle : (f ^ h).natDegree ≤ N.natDegree := by
    first
    | exact Polynomial.natDegree_le_of_dvd hdvd hN
    | exact Polynomial.natDegree_le_of_dvd hN hdvd
  simpa [Polynomial.natDegree_pow, hdeg, Nat.mul_comm] using hle

/-- Exact diagonal floor. Q[X][Y] includes every integer bivariate polynomial;
    degree₀ and degree₁ are its actual coordinate degrees. -/
theorem bivariate_isotropic_diagonal_floor
    (P : BivQ) (f : Polynomial ℚ) (hf : Irreducible f)
    (hdeg : f.natDegree = 3) (a : ℝ)
    (ha : Polynomial.aeval a f = 0) (h : ℕ)
    (hP : (diagonalHom ℚ) P ≠ 0) (hiso : IsotropicAt P a h) :
    f ^ h ∣ (diagonalHom ℚ) P ∧ 3 * h ≤ degree₀ P + degree₁ P := by
  have hm := isotropic_diagonal_multiplicity P a h hiso
  refine ⟨irreducible_cubic_pow_dvd f ((diagonalHom ℚ) P)
      hf hdeg hP a ha h hm, ?_⟩
  exact (irreducible_cubic_degree_floor f ((diagonalHom ℚ) P)
    hf hdeg hP a ha h hm).trans (diagonal_degree_le P)

/-- A forbidden diagonal polynomial: nonzero bivariately, zero on the diagonal. -/
theorem diagonal_difference_vanishes :
    (diagonalHom ℚ) (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial ℚ)) = 0 := by
  simp [diagonalHom]

/-- A genuine equality-case polynomial, with both variables present. -/
theorem cubic_product_diagonal :
    (diagonalHom ℚ)
      ((Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ 3 - 2)) *
        ((Polynomial.X : BivQ) ^ 3 - 2)) =
      ((Polynomial.X : Polynomial ℚ) ^ 3 - 2) ^ 2 := by
  simp [diagonalHom]
  ring

/-- Both variables occur, and actual ordinary partial derivatives of total
    order below two vanish at each real root of X^3-2. -/
theorem cubic_product_isotropic (a : ℝ) (ha : a ^ 3 = 2) :
    IsotropicAt
      ((Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ 3 - 2)) *
        ((Polynomial.X : BivQ) ^ 3 - 2)) a 2 := by
  intro i j hij
  have hc : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [mixedPartialAt, realBivariateHom, Polynomial.derivative_mul,
      Polynomial.derivative_pow, ha]

/-- The positive witness has a nonzero diagonal of degree exactly six. -/
theorem cubic_product_diagonal_degree :
    ((diagonalHom ℚ)
      ((Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ 3 - 2)) *
        ((Polynomial.X : BivQ) ^ 3 - 2))).natDegree = 6 := by
  rw [cubic_product_diagonal, Polynomial.natDegree_pow]
  have hdeg : ((Polynomial.X : Polynomial ℚ) ^ 3 - 2).natDegree = 3 := by
    have hlt : (2 : Polynomial ℚ).natDegree <
        ((Polynomial.X : Polynomial ℚ) ^ 3).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
    simp
  rw [hdeg]

/-- The forbidden diagonal witness is nevertheless nonzero bivariately. -/
theorem diagonal_difference_ne_zero :
    (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial ℚ) : BivQ) ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : BivQ => p.coeff 1) hz
  norm_num at hc

/-- Its genuine order-one isotropic contact does not rescue its zero diagonal. -/
theorem diagonal_difference_isotropic (a : ℝ) :
    IsotropicAt (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial ℚ)) a 1 := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i
  subst j
  simp [mixedPartialAt, realBivariateHom]

end Bivariate

namespace Wave5PadeRing

def a1 (t : ℚ) : ℚ := 4 * t + 2
def b1 (t : ℚ) : ℚ := 2 * t + 4
def a2 (t : ℚ) : ℚ := 14 * t ^ 2 + 35 * t + 5
def b2 (t : ℚ) : ℚ := 5 * t ^ 2 + 35 * t + 14

theorem first_cubic_remainder (t : ℚ) :
    a1 t ^ 3 - t * b1 t ^ 3 = -8 * (t - 1) ^ 3 * (t + 1) := by
  dsimp [a1, b1]
  ring

theorem second_cubic_remainder (t : ℚ) :
    a2 t ^ 3 - t * b2 t ^ 3 =
      -(t - 1) ^ 5 * (125 * t ^ 2 + 506 * t + 125) := by
  dsimp [a2, b2]
  ring

theorem first_adjacent_determinant (t : ℚ) :
    a1 t * b2 t - a2 t * b1 t = -8 * (t - 1) ^ 3 := by
  dsimp [a1, b1, a2, b2]
  ring

theorem adjacent_nonzero_at_fixed_argument :
    a1 (128 / 125) * b2 (128 / 125) -
      a2 (128 / 125) * b1 (128 / 125) ≠ 0 := by
  norm_num [a1, b1, a2, b2]

theorem fixed_rational_certificate :
    (877 : ℕ) ^ 20 * 5 ^ 39 < 162 ^ 39 ∧
      25 * (877 : ℕ) ^ 2 < 3 * 10 ^ 7 := by
  norm_num

theorem positive_pade_witness :
    (635 : ℤ) ^ 3 - 2 * 504 ^ 3 = -253 := by norm_num

theorem second_pade_witness :
    (96389 : ℤ) ^ 3 - 2 * 76504 ^ 3 = -32259 := by norm_num

theorem no_exact_rational_root_in_first_witness :
    (635 : ℤ) ^ 3 ≠ 2 * 504 ^ 3 := by norm_num

theorem cardano_sound (u v : ℝ) (hs : u ^ 3 + v ^ 3 = 1)
    (hp : 3 * u * v = 1) :
    (u + v) ^ 3 - (u + v) - 1 = 0 := by
  calc
    (u + v) ^ 3 - (u + v) - 1 =
        (u ^ 3 + v ^ 3 - 1) + (3 * u * v - 1) * (u + v) := by ring
    _ = 0 := by rw [hs, hp]; ring

theorem plastic_trace_elimination_identity (a b c : ℚ) :
    (6 * b + 9 * c) ^ 2 - 69 * c ^ 2 =
      18 * (3 * a ^ 2 + 4 * a * c + 2 * b ^ 2 + 6 * b * c + 2 * c ^ 2) -
        (18 * a + 12 * c) * (3 * a + 2 * c) := by ring

theorem plastic_trace_elimination (a b c : ℚ)
    (h1 : 3 * a + 2 * c = 0)
    (h2 : 3 * a ^ 2 + 4 * a * c + 2 * b ^ 2 + 6 * b * c + 2 * c ^ 2 = 0) :
    (6 * b + 9 * c) ^ 2 = 69 * c ^ 2 := by
  have hh := plastic_trace_elimination_identity a b c
  rw [h1, h2] at hh
  linarith

theorem plastic_basis_determinant (a b c : ℚ) :
    b * (b ^ 2 + 2 * a * c + c ^ 2) -
      c * (2 * a * b + 2 * b * c + c ^ 2) =
        b ^ 3 - b * c ^ 2 - c ^ 3 := by ring

end Wave5PadeRing

namespace PadeSoundness

theorem adjacent_cross_nonzero (p q a b c d : ℤ)
    (hq : q ≠ 0) (hd : a * d - c * b ≠ 0) :
    a * q - b * p ≠ 0 ∨ c * q - d * p ≠ 0 := by
  by_contra! hz
  have he : (a * d - c * b) * q = 0 := by
    linear_combination d * hz.1 - b * hz.2
  exact hd ((mul_eq_zero.mp he).resolve_right hq)

theorem integer_abs_one_le (z : ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ |(z : ℝ)| := by
  have hp : (0 : ℤ) < |z| := abs_pos.mpr hz
  have hi : (1 : ℤ) ≤ |z| := by omega
  exact_mod_cast hi

/-- Separation by a nonzero integer determinant, with the actual error term. -/
theorem integer_linear_form_separation
    (gamma : ℝ) (p q a b : ℤ) (hq : 0 < q) (hb : 0 < b)
    (hd : a * q - b * p ≠ 0)
    (he : |(b : ℝ) * gamma - a| < 1 / (25 * (q : ℝ))) :
    (24 : ℝ) / 25 < (q : ℝ) * b * |gamma - (p : ℝ) / q| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hcross : (1 : ℝ) ≤ |(a : ℝ) * q - b * p| := by
    exact_mod_cast integer_abs_one_le (a * q - b * p) hd
  have hid : (a : ℝ) * q - b * p =
      b * ((q : ℝ) * gamma - p) - q * ((b : ℝ) * gamma - a) := by ring
  have hbound : (1 : ℝ) ≤
      b * |(q : ℝ) * gamma - p| + q * |(b : ℝ) * gamma - a| := by
    calc
      (1 : ℝ) ≤ |(a : ℝ) * q - b * p| := hcross
      _ = |b * ((q : ℝ) * gamma - p) -
          q * ((b : ℝ) * gamma - a)| := by rw [hid]
      _ ≤ |(b : ℝ) * ((q : ℝ) * gamma - p)| +
          |(q : ℝ) * ((b : ℝ) * gamma - a)| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hb', abs_of_pos hq']
  have hsmall : (q : ℝ) * |(b : ℝ) * gamma - a| < 1 / 25 := by
    calc
      (q : ℝ) * |(b : ℝ) * gamma - a| <
          q * (1 / (25 * (q : ℝ))) := mul_lt_mul_of_pos_left he hq'
      _ = 1 / 25 := by field_simp [ne_of_gt hq']
  have hscale : |(q : ℝ) * gamma - p| =
      q * |gamma - (p : ℝ) / q| := by
    have hx : (q : ℝ) * gamma - p =
        q * (gamma - (p : ℝ) / q) := by
      field_simp [ne_of_gt hq']
      <;> ring
    rw [hx, abs_mul, abs_of_pos hq']
  rw [hscale] at hbound
  nlinarith

/-- The elementary square completing the integral-remainder bound. -/
theorem saddle_identity (r s : ℝ) :
    1 + (r ^ 2 - 1) * s - (1 + r) ^ 2 * s * (1 - s) =
      (1 - (1 + r) * s) ^ 2 := by ring

theorem saddle_bound (r s : ℝ) (hr : 1 ≤ r)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (1 - s) / (1 + (r ^ 2 - 1) * s) ≤ 1 / (1 + r) ^ 2 := by
  have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hd : 0 < 1 + (r ^ 2 - 1) * s := by
    nlinarith [mul_nonneg hr2 hs]
  have he : 0 < (1 + r) ^ 2 := by
    have hp : 0 < 1 + r := by linarith
    positivity
  apply (div_le_div_iff₀ hd he).mpr
  have hz := sq_nonneg (1 - (1 + r) * s)
  nlinarith [saddle_identity r s]

end PadeSoundness

namespace Wave5PlasticInteger

private theorem even_of_plastic_norm_zero (b c : ℤ)
    (h : b ^ 3 - b * c ^ 2 - c ^ 3 = 0) :
    (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c := by
  have h2 : (b : ZMod 2) ^ 3 - (b : ZMod 2) * (c : ZMod 2) ^ 2 - (c : ZMod 2) ^ 3 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 2) h
    simpa using this
  have hdec : ∀ x y : ZMod 2, x ^ 3 - x * y ^ 2 - y ^ 3 = 0 → x = 0 ∧ y = 0 := by decide
  have hz := hdec (b : ZMod 2) (c : ZMod 2) h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hz.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hz.2⟩

theorem plastic_norm_zero (b c : ℤ)
    (h : b ^ 3 - b * c ^ 2 - c ^ 3 = 0) : b = 0 ∧ c = 0 := by
  classical
  by_contra hbc
  have hex : ∃ n : ℕ, ∃ u v : ℤ,
      u.natAbs + v.natAbs = n ∧ ¬ (u = 0 ∧ v = 0) ∧
        u ^ 3 - u * v ^ 2 - v ^ 3 = 0 :=
    ⟨_, b, c, rfl, hbc, h⟩
  obtain ⟨u, v, hn, huv, heq⟩ := Nat.find_spec hex
  obtain ⟨hu, hv⟩ := even_of_plastic_norm_zero u v heq
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hv
  have hrs : ¬ (r = 0 ∧ s = 0) := by
    rintro ⟨rfl, rfl⟩
    apply huv
    constructor <;> omega
  have hnew : r ^ 3 - r * s ^ 2 - s ^ 3 = 0 := by
    rw [hr, hs] at heq
    nlinarith only [heq]
  have hpos : 0 < r.natAbs + s.natAbs := by
    by_contra hh
    have hz : r.natAbs = 0 ∧ s.natAbs = 0 := by omega
    apply hrs
    exact ⟨Int.natAbs_eq_zero.mp hz.1, Int.natAbs_eq_zero.mp hz.2⟩
  have hlt : r.natAbs + s.natAbs < Nat.find hex := by
    rw [← hn, hr, hs]
    simp only [Int.natAbs_mul]
    norm_num
    omega
  have hmin : Nat.find hex ≤ r.natAbs + s.natAbs :=
    Nat.find_min' hex ⟨r, s, rfl, hrs, hnew⟩
  omega

private theorem third_divisibility (x c : ℤ) (h : x ^ 2 = 69 * c ^ 2) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ c := by
  have hx3 : (x : ZMod 3) ^ 2 = (69 : ZMod 3) * (c : ZMod 3) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    simpa using this
  have hdec1 : ∀ a b : ZMod 3, a ^ 2 = (69 : ZMod 3) * b ^ 2 → a = 0 := by decide
  have hx0 : (x : ZMod 3) = 0 := hdec1 (x : ZMod 3) (c : ZMod 3) hx3
  have hxd : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx0
  obtain ⟨u, hu⟩ := hxd
  have hred : 3 * u ^ 2 = 23 * c ^ 2 := by
    rw [hu] at h
    nlinarith only [h]
  have hc3 : (3 : ZMod 3) * (u : ZMod 3) ^ 2 = (23 : ZMod 3) * (c : ZMod 3) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) hred
    simpa using this
  have hdec2 : ∀ a b : ZMod 3, (3 : ZMod 3) * a ^ 2 = (23 : ZMod 3) * b ^ 2 → b = 0 := by decide
  have hc0 : (c : ZMod 3) = 0 := hdec2 (u : ZMod 3) (c : ZMod 3) hc3
  exact ⟨⟨u, hu⟩, (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc0⟩

theorem square_69_obstruction (x c : ℤ) (h : x ^ 2 = 69 * c ^ 2) : c = 0 := by
  classical
  by_contra hc
  have hex : ∃ n : ℕ, ∃ u v : ℤ,
      v.natAbs = n ∧ v ≠ 0 ∧ u ^ 2 = 69 * v ^ 2 :=
    ⟨_, x, c, rfl, hc, h⟩
  obtain ⟨u, v, hn, hv, heq⟩ := Nat.find_spec hex
  obtain ⟨hu3, hv3⟩ := third_divisibility u v heq
  obtain ⟨r, hr⟩ := hu3
  obtain ⟨s, hs⟩ := hv3
  have hs0 : s ≠ 0 := by
    intro hz
    apply hv
    rw [hs, hz]
    ring
  have hnew : r ^ 2 = 69 * s ^ 2 := by
    rw [hr, hs] at heq
    nlinarith only [heq]
  have hpos : 0 < s.natAbs := by
    have hnz : s.natAbs ≠ 0 := by
      intro hh
      exact hs0 (Int.natAbs_eq_zero.mp hh)
    omega
  have hlt : s.natAbs < Nat.find hex := by
    rw [← hn, hs]
    simp only [Int.natAbs_mul]
    norm_num
    omega
  have hmin : Nat.find hex ≤ s.natAbs :=
    Nat.find_min' hex ⟨r, s, rfl, hs0, hnew⟩
  omega

def cubeLinear (a b c : ℤ) : ℤ :=
  3 * a ^ 2 * b + 6 * a * b * c + 3 * a * c ^ 2 +
    b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2 + 2 * c ^ 3

def cubeQuadratic (a b c : ℤ) : ℤ :=
  3 * a ^ 2 * c + 3 * a * b ^ 2 + 3 * a * c ^ 2 +
    3 * b ^ 2 * c + 3 * b * c ^ 2 + c ^ 3

theorem plastic_cube_coefficients_obstruction (a b c : ℤ)
    (hS : cubeLinear a b c = 0) (hT : cubeQuadratic a b c = 0) :
    b = 0 ∧ c = 0 := by
  let D : ℤ := b ^ 3 - b * c ^ 2 - c ^ 3
  let E : ℤ := 3 * a ^ 2 + 4 * a * c - b ^ 2 - 3 * b * c + c ^ 2
  have hDident : b * cubeQuadratic a b c - c * cubeLinear a b c =
      (3 * a + 2 * c) * D := by dsimp [cubeLinear, cubeQuadratic, D]; ring
  by_cases hD : D = 0
  · exact plastic_norm_zero b c hD
  have htr : 3 * a + 2 * c = 0 := by
    rw [hS, hT] at hDident
    have hp : (3 * a + 2 * c) * D = 0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_right hD
  have hidS : cubeLinear a b c =
      (3 * a + 2 * c) * (2 * a * b + 2 * b * c + c ^ 2) - E * b := by
    dsimp [cubeLinear, E]
    ring
  have hidT : cubeQuadratic a b c =
      (3 * a + 2 * c) * (2 * a * c + b ^ 2 + c ^ 2) - E * c := by
    dsimp [cubeQuadratic, E]
    ring
  have hEb : E * b = 0 := by rw [hS, htr] at hidS; linarith
  have hEc : E * c = 0 := by rw [hT, htr] at hidT; linarith
  have hE : E = 0 := by
    by_cases hb : b = 0
    · have hc : c ≠ 0 := by
        intro hc
        apply hD
        dsimp [D]
        rw [hb, hc]
        ring
      exact (mul_eq_zero.mp hEc).resolve_right hc
    · exact (mul_eq_zero.mp hEb).resolve_right hb
  have hidtrace :
      3 * a ^ 2 + 4 * a * c + 2 * b ^ 2 + 6 * b * c + 2 * c ^ 2 =
        (3 * a + 2 * c) ^ 2 - 2 * E := by dsimp [E]; ring
  have htrace : 3 * a ^ 2 + 4 * a * c + 2 * b ^ 2 + 6 * b * c + 2 * c ^ 2 = 0 := by
    rw [hidtrace, htr, hE]
    ring
  have hidentity : (6 * b + 9 * c) ^ 2 - 69 * c ^ 2 =
      18 * (3 * a ^ 2 + 4 * a * c + 2 * b ^ 2 + 6 * b * c + 2 * c ^ 2) -
        (18 * a + 12 * c) * (3 * a + 2 * c) := by ring
  rw [htrace, htr] at hidentity
  have h69 : (6 * b + 9 * c) ^ 2 = 69 * c ^ 2 := by linarith
  have hc : c = 0 := square_69_obstruction (6 * b + 9 * c) c h69
  have ha : a = 0 := by omega
  have hb3 : b ^ 3 = 0 := by simpa [cubeLinear, ha, hc] using hS
  have hb : b = 0 := by
    by_contra hb
    exact (pow_ne_zero 3 hb) hb3
  exact ⟨hb, hc⟩

end Wave5PlasticInteger

/- Arithmetic part only. This fragment does not formalize the number-field
   different theorem or a construction of the Fermat scheme. -/
namespace Wave5CoverAlgebra

theorem fermat_riemann_hurwitz_polynomial (m : ℚ) :
    2 * ((m - 1) * (m - 2) / 2) - 2 =
      -2 * m ^ 2 + 3 * m * (m - 1) := by
  ring

theorem tame_boundary_conservation (e : ℚ) :
    (1 - 1 / e) + 1 / e = 1 := by
  ring

theorem fermat_discriminant_slope_identity (m C : ℚ) (hm : m ≠ 0) :
    m * C * (1 - 1 / m) = (m - 1) * C := by
  field_simp [hm]
  <;> ring

theorem fermat_coordinate_slope_floor (m C : ℚ)
    (hm : 4 ≤ m) (hC : 1 ≤ C) :
    3 ≤ (m - 1) * C := by
  nlinarith [mul_nonneg (show 0 ≤ m - 1 by linarith)
    (show 0 ≤ C - 1 by linarith)]

theorem fermat_coordinate_slope_excludes_two (m C : ℚ)
    (hm : 4 ≤ m) (hC : 1 ≤ C) :
    ¬ (m - 1) * C ≤ 2 := by
  have h := fermat_coordinate_slope_floor m C hm hC
  linarith

theorem fermat_full_ramification_witness :
    (1 - 1 / (4 : ℚ)) = 3 / 4 ∧
      (4 : ℚ) * (1 - 1 / 4) = 3 := by
  norm_num

theorem fermat_unramified_witness :
    (1 - 1 / (1 : ℚ)) = 0 ∧ (1 : ℚ) / 1 = 1 := by
  norm_num

theorem canonical_ratio_witness :
    ((23 : ℚ) - 1) / (23 - 3) = 11 / 10 := by
  norm_num

theorem archive_mordell_projection
    (h : EffectiveMordellSharp.Statement) :
    EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell := by
  exact h.2.1

theorem archive_sharp_line_projection
    (h : SharpMordellConjecture.Statement) (s n : ℕ) (hn : n ≤ s) :
    SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n s
      (1 + 1 / ((s : ℝ) + 1)) (1 + 1 / ((s : ℝ) + 1))
      (ack 16 (s + 5)) := by
  exact (h.2.2.2.2.1.2.2.1 s).1 n hn

end Wave5CoverAlgebra

namespace Wave5CoverAlgebra

/-- Substitution of a height bound and a discriminant bound; arithmetic layer. -/
theorem fermat_bound_substitution
    (m C h hu d r B : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (hh : h = m * hu) (hu_bound : hu ≤ C * d)
    (hd : d ≤ (1 - 1 / m) * r + B) :
    h ≤ (m - 1) * C * r + m * C * B := by
  calc
    h = m * hu := hh
    _ ≤ m * (C * d) := mul_le_mul_of_nonneg_left hu_bound hm.le
    _ ≤ m * (C * ((1 - 1 / m) * r + B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd hC) hm.le
    _ = (m - 1) * C * r + m * C * B := by
      field_simp [ne_of_gt hm]
      <;> ring

/-- A linear envelope cannot be replaced uniformly by a smaller slope plus a constant. -/
theorem linear_envelope_slope_floor (a A B : ℝ)
    (h : ∀ r : ℝ, 0 ≤ r → a * r ≤ A * r + B) : a ≤ A := by
  by_contra! ha
  have hd : 0 < a - A := sub_pos.mpr ha
  let r : ℝ := (|B| + 1) / (a - A)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : (a - A) * r = |B| + 1 := by dsimp [r]; field_simp [ne_of_gt hd]
  have hh := h r hr
  have hab : B ≤ |B| := le_abs_self B
  nlinarith

theorem gcd_profile_positive_and_negative :
    (1 - (Nat.gcd 4 1 : ℚ) / 4) = 3 / 4 ∧
      (1 - (Nat.gcd 4 4 : ℚ) / 4) = 0 := by
  norm_num

end Wave5CoverAlgebra
