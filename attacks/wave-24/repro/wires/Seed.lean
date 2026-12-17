import Frozen
import SeedData

namespace CWSeed
noncomputable section
open Frozen LaurentPolynomial

/- Binary indexing. Prove the inverse in one direction by reducing 16
   inputs, then the other by equality of cardinalities. -/
def index (a : Word 4) : X :=
  ⟨∑ t, (a t).val * 2 ^ t.val, by
    rw [Fin.sum_univ_four]
    norm_num
    omega⟩

theorem index_bits : ∀ x : X, index (bits x) = x := by decide +kernel

def binary : X ≃ Word 4 :=
  Equiv.ofBijective bits ((Fintype.bijective_iff_injective_and_card bits).mpr
    ⟨Function.LeftInverse.injective (g := index) index_bits, by
      simp [X]⟩)

theorem binary_symm (a : Word 4) : binary.symm a = index a := by
  obtain ⟨x, rfl⟩ := binary.surjective a
  rw [Equiv.symm_apply_apply]
  exact (index_bits x).symm

theorem partition (y : X) : ∃! j : J, group y = j :=
  ⟨group y, rfl, fun _ h => h.symm⟩

variable {L : Type*} [Field L]

def evaluate (ι : L) (h : ι ^ 2 = -1) : GI →+* L :=
  Zsqrtd.lift ⟨ι, by simpa only [sq, Int.cast_neg, Int.cast_one] using h⟩

theorem evaluate_pair (ι : L) (h : ι ^ 2 = -1) (a b : ℤ) :
    evaluate ι h ⟨a, b⟩ = (a : L) + (b : L) * ι := rfl

theorem sign_table (φ : GI →+* L) (x y : X) :
    phase L (bits x, bits y) = C (φ (sign x y)) := by
  simp only [phase, Fin.sum_univ_four, sign, dot, map_pow, map_neg, map_one]

theorem k_bound (k : I) : k.val ≤ 9 := by omega

def rev (k : I) : ℕ := 9 - k.val

theorem rev_add (k : I) : rev k + k.val = 9 := Nat.sub_add_cancel (k_bound k)

variable (φ : GI →+* L)
def Z (x : X) : L := φ (z x) / (dz : L)
def W (x : X) : L := φ (w x) / (dw : L)
def V (y : X) : L := φ (v y) / (dv : L)

def amplitude (j : J) (q : ℕ) : L :=
  ∑ x, W φ x * Z φ x ^ q * (∑ y, if group y = j then φ (sign x y) * V φ y else 0)

theorem transfer (j : J) (q : ℕ) :
    amplitude φ j q =
    φ (∑ x, w x * z x ^ q * (∑ y, if group y = j then sign x y * v y else 0)) /
      ((dw : L) * (dz : L) ^ q * (dv : L)) := by
  have inner (x : X) :
      (∑ y, if group y = j then φ (sign x y) * V φ y else 0) =
      φ (∑ y, if group y = j then sign x y * v y else 0) / (dv : L) := by
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : group y = j <;> simp [hy, V, mul_div_assoc]
  simp only [amplitude, inner, W, Z, div_pow, div_mul_div_comm, ← Finset.sum_div,
    map_sum, map_mul, map_pow]

theorem amplitude_ok [CharZero L] (ι : L) (h : ι ^ 2 = -1) (j : J) (q : ℕ) (hq : q ≤ 9) :
    amplitude (evaluate ι h) j q = if q = 9 then 1 else 0 := by
  rw [transfer, gaussian_moments j q hq, target]
  split
  · subst q
    have hw : (dw : L) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
    have hz : (dz : L) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
    have hv : (dv : L) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
    rw [evaluate_pair]
    push_cast
    field_simp
    ring
  · rw [map_zero, zero_div]

def a : Leg L 4 10 := fun i x => C (Z φ (index x) ^ i.val) * T (i.val : ℤ)
def b (L : Type*) [Field L] : Leg L 4 7 := fun j y => if group (index y) = j then 1 else 0
def cExp (r : I → ℕ) : Leg L 4 10 := fun k x =>
  C (W φ (index x) * Z φ (index x) ^ r k) * T (-(k.val : ℤ))
def c : Leg L 4 10 := cExp φ rev
def d : Leg L 4 7 := fun l y => if group (index y) = l then C (V φ (index y)) else 0

theorem term_eval (r : I → ℕ) (i k : I) (j l : J) (x y : X) :
    term (a φ) (b L) (cExp φ r) (d φ) (i,j) (k,l) (bits x,bits y) =
    if j = l then
      C (W φ x * Z φ x ^ (i.val + r k) *
        (if group y = j then φ (sign x y) * V φ y else 0)) * T ((i.val : ℤ) - k.val)
    else 0 := by
  simp only [term, a, b, cExp, d, index_bits, sign_table φ]
  by_cases hj : group y = j
  · subst j
    by_cases hl : group y = l
    · subst l
      simp only [ite_true, pow_add, sub_eq_add_neg, T_add, map_mul, map_pow]
      ring
    · simp [hl]
  · simp [hj]

theorem entry_eval (r : I → ℕ) (i k : I) (j l : J) :
    entry (a φ) (b L) (cExp φ r) (d φ) (i,j) (k,l) =
    if j = l then C (amplitude φ j (i.val + r k)) * T ((i.val : ℤ) - k.val) else 0 := by
  unfold entry
  rw [Fintype.sum_prod_type, ← binary.sum_comp]
  simp_rw [← binary.sum_comp (fun y => term (a φ) (b L) (cExp φ r) (d φ) (i,j) (k,l) (_, y))]
  change (∑ x : X, ∑ y : X, term _ _ _ _ _ _ (bits x,bits y)) = _
  by_cases h : j = l
  · simp only [term_eval, h, ite_true, amplitude, Finset.mul_sum, map_sum, Finset.sum_mul]
  · simp [term_eval, h]

/- Above degree zero the coefficient is completely unrestricted. -/
theorem monomial_leading (r : L) (e : ℤ) (hr : e ≤ 0 → r = if e = 0 then 1 else 0) :
    Leading (C r * T e) (if e = 0 then 1 else 0) := by
  rw [← single_eq_C_mul_T]
  constructor
  · intro n hn
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases he : e = n
    · subst n
      rw [ite_eq_left rfl, hr hn.le, ite_eq_right hn.ne]
    · rw [ite_eq_right he]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases he : e = 0
    · rw [ite_eq_left he, hr he.le]
    · rw [ite_eq_right he, ite_eq_right he]

theorem block [CharZero L] (ι : L) (h : ι ^ 2 = -1) :
    Block (a (evaluate ι h)) (b L) (c (evaluate ι h)) (d (evaluate ι h)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [c, entry_eval]
  by_cases hj : j = l
  · subst l
    have he : ((i,j) = (k,j)) ↔ ((i.val : ℤ) - k.val = 0) := by
      rw [Prod.mk.injEq]
      omega
    rw [ite_eq_left rfl, if_congr he rfl rfl]
    apply monomial_leading
    intro hn
    have hk := rev_add k
    rw [amplitude_ok ι h j _ (by omega)]
    congr 1
    exact propext (by omega)
  · have he : (i,j) ≠ (k,l) := fun h' => hj (congrArg Prod.snd h')
    rw [ite_eq_right hj, ite_eq_right he]
    simp [Leading]

/- Same dimensions and supports, same a,b,d and scalar weights.
   No other schedule of z exponents in [0,9] works for the third leg. -/
theorem forced_reversal [CharZero L] (ι : L) (h : ι ^ 2 = -1)
    (r : I → ℕ) (hr : ∀ k, r k ≤ 9)
    (ok : Block (a (evaluate ι h)) (b L) (cExp (evaluate ι h) r) (d (evaluate ι h))) :
    r = rev := by
  funext k
  have hk := hr k
  have upper : k.val + r k ≤ 9 := by
    by_contra! high
    let i : I := ⟨9 - r k, by omega⟩
    have hi : i.val + r k = 9 := Nat.sub_add_cancel hk
    have neg : (i.val : ℤ) - k.val < 0 := by omega
    have pole := (ok (i,0) (k,0)).1 _ neg
    rw [entry_eval, ite_eq_left rfl, hi, amplitude_ok ι h _ 9 le_rfl, ite_eq_left rfl,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at pole
    exact one_ne_zero pole
  by_contra bad
  have hk' := rev_add k
  have low : k.val + r k ≠ 9 := by omega
  have wrong := (ok (k,0) (k,0)).2
  rw [entry_eval, ite_eq_left rfl, amplitude_ok ι h _ _ upper, ite_eq_right low,
    sub_self, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, ite_eq_left rfl] at wrong
  exact zero_ne_one wrong

theorem seed [CharZero L] (ι : L) (h : ι ^ 2 = -1) : Realizes L 4 10 7 :=
  ⟨by decide, by decide, by decide, a (evaluate ι h), b L, c (evaluate ι h),
    d (evaluate ι h), block ι h⟩

theorem family [CharZero L] (ι : L) (h : ι ^ 2 = -1) : Family L :=
  familyInSeedField (seed ι h)

/- The actual subfield of ℂ generated by I over ℚ. -/
abbrev QI := ↥(IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ))

theorem qiNumberField : NumberField QI := by
  let _ : FiniteDimensional ℚ QI :=
    IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact NumberField.of_module_finite ℚ QI

theorem irreducible_gaussian :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 + Polynomial.C 1) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_add_C]
    decide
  · intro t ht
    simp [Polynomial.IsRoot.def] at ht
    nlinarith [sq_nonneg t]

theorem qi_degree : Module.finrank ℚ QI = 2 := by
  have hp : (Polynomial.X : Polynomial ℚ) ^ 2 + Polynomial.C 1 = minpoly ℚ Complex.I := by
    apply minpoly.eq_of_irreducible_of_monic irreducible_gaussian
    · simp [Complex.I_sq]
    · exact Polynomial.monic_X_pow_add_C _ (by decide)
  rw [IntermediateField.adjoin.finrank (Complex.isIntegral_I ℚ), ← hp,
    Polynomial.natDegree_X_pow_add_C]

def qi : QI := ⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩

theorem qi_square : qi ^ 2 = -1 := by
  apply Subtype.ext
  exact Complex.I_sq

theorem qi_seed : Realizes QI 4 10 7 := seed qi qi_square

theorem qi_family : Family QI := familyInSeedField qi_seed

/- Exact countercoordinates before division. The negative degree is −9
   for (0,0;9,0), and the constant is tested at (0,0;0,0). -/
def flipped00 : GI :=
  fold16 fun x => w x * (fold16 fun y =>
    if group y = 0 then
      (if x = 0 ∧ y = 0 then -sign x y else sign x y) * v y
    else 0)

set_option maxRecDepth 4096 in
theorem flipped_failure :
    flipped00 = ⟨-27586941097551779649133040062085860675487655188179209600,
      2885086143687384928320917983172356648760680999335397200⟩ ∧ flipped00 ≠ 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem unreversed_failure :
    moment 0 0 = 0 ∧ moment 0 0 ≠ (⟨↑(dw * dv : ℕ), 0⟩ : GI) := by
  decide +kernel

end
end CWSeed
