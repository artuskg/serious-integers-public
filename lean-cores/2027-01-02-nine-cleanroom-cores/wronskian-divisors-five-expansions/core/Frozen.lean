import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.IntervalCases

namespace Frozen

open scoped Classical
noncomputable section

variable {K P : Type} [Field K]

/-- The expansion starts in degree n, including a nonzero coefficient there. -/
def HasOrder (f : PowerSeries K) (n : ℕ) : Prop :=
  (∀ r < n, PowerSeries.coeff r f = 0) ∧ PowerSeries.coeff n f ≠ 0

/-- Ordinary derivatives in a local parameter. The remaining labels keep their order. -/
def W (f : Fin 5 → PowerSeries K) (i : Fin 5) : PowerSeries K :=
  (Matrix.of fun k j : Fin 4 =>
    (PowerSeries.derivative (R := K))^[k.val] (f (i.succAbove j))).det

/-- Local coefficient of the normalized sixth differential in the frame (dz)^6. -/
def D (f : Fin 5 → PowerSeries K) (i : Fin 5) : LaurentSeries K :=
  (W f i : LaurentSeries K) / ∏ j : Fin 4, (f (i.succAbove j) : LaurentSeries K)

/-- Product of later minus earlier orders. No sorting or cofactor sign. -/
def signedV (K : Type) [Field K] (m : Fin 5 → ℕ) (i : Fin 5) : K :=
  ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, ((m (i.succAbove k) : K) - m (i.succAbove j))

def Row (m : Fin 5 → ℕ) (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ (List.ofFn m).Perm [0, 0, a, b, c]

def Strict (m : Fin 5 → ℕ) : Prop := ∃ a b c, Row m a b c

/-- P indexes all geometric points. Each point uses one frame for all five sections.
S is the reduced zero support. T also covers zeros of the ordinary Wronskian. -/
structure Expansions (K P : Type) [Field K] where
  g : ℕ
  d : ℕ
  S : Finset P
  T : Finset P
  f : P → Fin 5 → PowerSeries K
  m : P → Fin 5 → ℕ
  w : P → ℕ

def chi (x : Expansions K P) : ℤ := 2 * (x.g : ℤ) - 2 + x.S.card

def divisorBound (x : Expansions K P) (p : P) (i : Fin 5) : ℤ :=
  if p ∈ x.S then (x.m p i : ℤ) - 6 else 0

/-- Interface from a smooth projective curve after passing to geometric points.
The global inputs are the degrees of L and L^4 tensor K_C^6, and finite order
of the ordinary Wronskian of the first four independent sections. -/
structure Hyp (x : Expansions K P) : Prop where
  positive : 0 < x.d
  sections : ∀ p i, HasOrder (x.f p i) (x.m p i)
  generates : ∀ p, ∃ i, x.m p i = 0
  relation : ∀ p, ∑ i, x.f p i = 0
  support : ∀ p, p ∈ x.S ↔ ∃ i, 0 < x.m p i
  degree : ∀ i, ∑ p ∈ x.S, x.m p i = x.d
  ordinary : ∀ p, HasOrder (W (x.f p) 4) (x.w p)
  covers : x.S ⊆ x.T
  finite : ∀ p, p ∉ x.T → x.w p = 0
  weight : (∑ p ∈ x.T, (x.w p : ℤ)) = 4 * (x.d : ℤ) + 6 * (2 * (x.g : ℤ) - 2)

def Statement : Prop :=
  ∀ (K P : Type) [Field K] [CharZero K] (x : Expansions K P), Hyp x →
    (∀ p i, D (x.f p) i ≠ 0 ∧ divisorBound x p i ≤ (D (x.f p) i).order) ∧
    (x.d : ℤ) ≤ 6 * chi x ∧
    (∀ p ∈ x.S, ¬ Strict (x.m p) →
      (x.d : ℤ) + 1 ≤ 6 * chi x ∧
      ∀ i, divisorBound x p i + 1 ≤ (D (x.f p) i).order) ∧
    (∀ p ∈ x.S, ∀ i, x.m p i = 0 →
      (D (x.f p) i).coeff (-6) = signedV K (x.m p) i) ∧
    ((x.d : ℤ) = 6 * chi x →
      (∀ p i, (D (x.f p) i).order = divisorBound x p i) ∧
      (∀ p ∈ x.S, Strict (x.m p)) ∧
      ∀ p ∈ x.S, ∀ i, x.m p i = 0 → (D (x.f p) i).coeff (-6) ≠ 0)

/-- Saturated row sum and the logarithmic four-column determinant Delta.
Away from the marks its constant term is nonzero. At a mark the logarithmic
frame adds six to the ordinary order. -/
def Consumer : Prop :=
  ∀ (K P : Type) [Field K] [CharZero K] (x : Expansions K P), Hyp x →
    (x.d : ℤ) = 6 * chi x →
    (∃ a b c : P → ℕ, (∀ p ∈ x.S, Row (x.m p) (a p) (b p) (c p)) ∧
      (∑ p ∈ x.S, ((a p : ℤ) + b p + c p)) = 30 * chi x) ∧
    (∀ p ∉ x.S, (D (x.f p) 4).coeff 0 ≠ 0) ∧
    (∀ p ∈ x.S, (D (x.f p) 4).order + 6 = (x.m p 4 : ℤ)) ∧
    ∀ p ∈ x.S, x.m p 4 = 0 →
      (D (x.f p) 4).coeff (-6) = signedV K (x.m p) 4 ∧ signedV K (x.m p) 4 ≠ 0

theorem adapter : Statement → Consumer := by
  intro h K P _ _ x hx sat
  obtain ⟨hD, _, _, lead, eq⟩ := h K P x hx
  obtain ⟨orders, strict, nz⟩ := eq sat
  refine ⟨?_, ?_, ?_, ?_⟩
  · have rows : ∀ p, ∃ a b c, p ∈ x.S → Row (x.m p) a b c := by
      intro p
      by_cases hp : p ∈ x.S
      · obtain ⟨a, b, c, hr⟩ := strict p hp
        exact ⟨a, b, c, fun _ => hr⟩
      · exact ⟨0, 0, 0, fun hmem => (hp hmem).elim⟩
    choose a b c hr using rows
    refine ⟨a, b, c, hr, ?_⟩
    calc
      _ = ∑ p ∈ x.S, ∑ i, (x.m p i : ℤ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hs := (hr p hp).2.2.2.sum_eq
        simp only [List.sum_ofFn, List.sum_cons, List.sum_nil, zero_add, add_zero] at hs
        rw [← Nat.cast_sum, hs]
        simp [add_assoc]
      _ = ∑ _i : Fin 5, (x.d : ℤ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [← Nat.cast_sum, hx.degree i]
      _ = 30 * chi x := by simp [sat]; ring
  · intro p hp
    have ho : (D (x.f p) 4).order = 0 := by simp [orders, divisorBound, hp]
    exact fun hz => (hD p 4).1 (HahnSeries.coeff_order_eq_zero.mp (ho.symm ▸ hz))
  · intro p hp
    simp [orders, divisorBound, hp]
  · intro p hp hu
    exact ⟨lead p hp 4 hu, (lead p hp 4 hu) ▸ nz p hp 4 hu⟩


/-- Cubics on the projective line with homogeneous coordinates [X:Y].
In the chart Y = 1 they are 1, 3X, 3X^2, X^3, -(1+X)^3.
Use X = t + z at a finite point and Y = z in the chart X = 1 at infinity. -/
def cubicCoeff : Option ℂ → ℕ → Fin 5 → ℂ
  | some t, 0 => ![1, 3*t, 3*t^2, t^3, -(1+t)^3]
  | some t, 1 => ![0, 3, 6*t, 3*t^2, -3*(1+t)^2]
  | some t, 2 => ![0, 0, 3, 3*t, -3*(1+t)]
  | some _, 3 => ![0, 0, 0, 1, -1]
  | none, 0 => ![0, 0, 0, 1, -1]
  | none, 1 => ![0, 0, 3, 0, -3]
  | none, 2 => ![0, 3, 0, 0, -3]
  | none, 3 => ![1, 0, 0, 0, -1]
  | _, _ + 4 => 0

def cubicOrder : Option ℂ → Fin 5 → ℕ
  | none => ![3, 2, 1, 0, 0]
  | some t =>
      if t = 0 then ![0, 1, 2, 3, 0]
      else if t = -1 then ![0, 0, 0, 0, 3] else 0

def good : Expansions ℂ (Option ℂ) where
  g := 0
  d := 3
  S := {none, some 0, some (-1)}
  T := {none, some 0, some (-1)}
  f p i := PowerSeries.mk fun n => cubicCoeff p n i
  m := cubicOrder
  w _ := 0

def NontrivialCase (x : Expansions K P) : Prop :=
  0 < chi x ∧ 0 < x.d ∧ (∃ p, p ∉ x.S) ∧
  (∃ p ∈ x.S, Strict (x.m p)) ∧ (∃ p ∈ x.S, ¬ Strict (x.m p))

theorem cubicRows :
    Row (good.m (some 0)) 1 2 3 ∧ ¬ Strict (good.m (some (-1))) := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    simp only [good, cubicOrder, ite_true]
    decide
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    have ht := h.sum_eq
    norm_num [good, cubicOrder, List.ofFn_succ] at ht
    omega

theorem cubicSections (p : Option ℂ) (i : Fin 5) :
    HasOrder (good.f p i) (good.m p i) := by
  cases p with
  | none =>
    fin_cases i <;> norm_num [HasOrder, good, cubicOrder,
      Nat.forall_lt_succ_right, PowerSeries.coeff_mk, cubicCoeff] <;>
        intro r hr <;> interval_cases r <;> norm_num
  | some t =>
    by_cases ht : t = 0
    · subst t
      fin_cases i <;> norm_num [HasOrder, good, cubicOrder,
        Nat.forall_lt_succ_right, PowerSeries.coeff_mk, cubicCoeff] <;>
        intro r hr <;> interval_cases r <;> norm_num
    by_cases hn : t = -1
    · subst t
      fin_cases i <;> norm_num [HasOrder, good, cubicOrder,
        Nat.forall_lt_succ_right, PowerSeries.coeff_mk, cubicCoeff]
      intro r hr
      interval_cases r <;> norm_num
    have hu : 1 + t ≠ 0 := by rw [add_comm, Ne, ← eq_neg_iff_add_eq_zero]; exact hn
    fin_cases i <;> norm_num [HasOrder, good, cubicOrder, ht, hn, hu, PowerSeries.coeff_mk,
      cubicCoeff]

theorem cubicRelation (p : Option ℂ) : ∑ i, good.f p i = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [map_sum, map_zero, good, PowerSeries.coeff_mk]
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    cases p <;> simp [cubicCoeff, Fin.sum_univ_succ] <;> ring

theorem cubicOrdinary (p : Option ℂ) : HasOrder (W (good.f p) 4) 0 := by
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, ?_⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, W, RingHom.map_det]
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k j =>
    (k.val.factorial : ℂ) * cubicCoeff p k.val j.castSucc
  have he : (Matrix.of fun k j : Fin 4 =>
      (PowerSeries.derivative (R := ℂ))^[k.val] (good.f p ((4 : Fin 5).succAbove j))).map
        PowerSeries.constantCoeff = A := by
    ext k j
    rw [Matrix.map_apply, Matrix.of_apply, PowerSeries.constantCoeff_iterate_derivative]
    simp only [good, PowerSeries.coeff_mk, show (4 : Fin 5) = Fin.last 4 from rfl,
      Fin.succAbove_last, A, Matrix.of_apply]
  rw [RingHom.mapMatrix_apply, he, Matrix.det_succ_column_zero]
  cases p <;> norm_num [A, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ, Nat.factorial, cubicCoeff]

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  constructor
  · refine ⟨?_, by decide, ⟨some 1, ?_⟩, ⟨some 0, ?_, 1, 2, 3, cubicRows.1⟩,
      ⟨some (-1), ?_, cubicRows.2⟩⟩ <;> norm_num [chi, good]
  · refine ⟨by decide, cubicSections, ?_, cubicRelation, ?_, ?_, cubicOrdinary,
      Finset.Subset.refl _, fun _ _ => rfl, ?_⟩
    · rintro (_ | t)
      · exact ⟨3, rfl⟩
      · refine ⟨0, ?_⟩
        simp [good, cubicOrder]
        split_ifs <;> rfl
    · rintro (_ | t)
      · exact iff_of_true (by simp [good]) ⟨0, by decide⟩
      · by_cases h : t = 0
        · subst t
          exact iff_of_true (by simp [good]) ⟨1, by norm_num [good, cubicOrder]⟩
        by_cases u : t = -1
        · subst t
          exact iff_of_true (by simp [good]) ⟨4, by norm_num [good, cubicOrder]⟩
        simp [good, cubicOrder, h, u]
    · intro i
      fin_cases i <;> norm_num [good, cubicOrder, Finset.sum_insert]
    · norm_num [good]

example : NontrivialCase good ∧ Hyp good := satisfier

/-- Same orders and ordinary determinant, but with the sign of the fifth section reversed. -/
def bad : Expansions ℂ (Option ℂ) :=
  { good with f := fun p i => if i = 4 then -good.f p i else good.f p i }

theorem excluded : ¬ Hyp bad := by
  intro h
  have he := congrArg (PowerSeries.coeff 0) (h.relation (some 0))
  norm_num [bad, good, map_sum, Fin.sum_univ_succ, PowerSeries.coeff_mk, cubicCoeff] at he

example : ¬ Hyp bad := excluded


/-- Test of the equality interface only. These formal germs at three marks
do not assert that a line bundle with these global sections exists. -/
def edge : Expansions ℚ (Fin 3) where
  g := 0
  d := 6
  S := Finset.univ
  T := Finset.univ
  f := let z : PowerSeries ℚ := PowerSeries.X
       ![![z, z^3, z^6, 1, -(1 + z + z^3 + z^6)],
         ![z^3, 1, -(1 + z + z^3 + z^6), z, z^6],
         ![z^2, z^3, 1, z^5, -(1 + z^2 + z^3 + z^5)]]
  m := ![![1, 3, 6, 0, 0], ![3, 0, 0, 1, 6], ![2, 3, 0, 5, 0]]
  w _ := 4

theorem edgeW (p : Fin 3) :
    W (edge.f p) 4 = ![-540, 540, 180] p * (PowerSeries.X : PowerSeries ℚ)^4 := by
  have hd (n : ℕ) [n.AtLeastTwo] : PowerSeries.derivative (ofNat(n) : PowerSeries ℚ) = 0 :=
    PowerSeries.derivative.map_natCast n
  rw [W, Matrix.det_succ_column_zero]
  fin_cases p <;>
    norm_num [edge, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succAbove, Fin.castSucc, Fin.succ, Function.iterate_succ_apply',
      PowerSeries.derivative_pow, PowerSeries.derivative_one, Derivation.leibniz, smul_eq_mul, hd] <;>
    ring

theorem edgeHyp : Hyp edge := by
  refine ⟨by decide, ?_, by decide, ?_, by decide, ?_, ?_, Finset.Subset.refl _, ?_, ?_⟩
  · intro p i
    fin_cases p <;> fin_cases i <;>
      norm_num [edge, HasOrder, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
        PowerSeries.coeff_one] <;> intro n h <;> interval_cases n <;> norm_num
  · intro p
    fin_cases p <;> simp [edge, Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> norm_num [edge, Fin.sum_univ_succ]
  · intro p
    rw [edgeW]
    fin_cases p <;> norm_num [edge, HasOrder, PowerSeries.coeff_X_pow] <;>
      intro n h <;> interval_cases n <;> norm_num
  · simp [edge]
  · norm_num [edge]

theorem edgeCoefficient : (D (edge.f 0) 4).coeff (-6) = -540 := by
  have den : (∏ j : Fin 4, (edge.f 0 ((4 : Fin 5).succAbove j) : LaurentSeries ℚ)) =
      HahnSeries.single 10 1 := by
    norm_num [edge, Fin.prod_univ_succ, Fin.succAbove, Fin.castSucc, Fin.succ,
      HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single]
  have h : D (edge.f 0) 4 * HahnSeries.single 10 1 = (W (edge.f 0) 4 : LaurentSeries ℚ) := by
    rw [D, den, div_mul_cancel₀ _ (HahnSeries.single_ne_zero one_ne_zero)]
  have hc := congrArg (fun y : LaurentSeries ℚ => y.coeff (↑(4 : ℕ))) h
  rw [HahnSeries.coeff_mul_single, LaurentSeries.coeff_coe_powerSeries, edgeW] at hc
  norm_num [PowerSeries.coeff_X_pow] at hc
  exact hc

theorem boundary :
    Hyp edge ∧ (edge.d : ℤ) = 6 * chi edge ∧
    (D (edge.f 0) 4).coeff (-6) = -540 ∧ signedV ℚ (edge.m 0) 4 = -540 ∧
    signedV ℂ (good.m (some 0)) 4 = 12 ∧ signedV ℂ (good.m (some 0)) 0 = -12 ∧
    signedV ℂ (good.m (some (-1))) 0 = 0 ∧
    signedV ℚ ![0, 0, 0, 1, 2] 0 = 0 := by
  refine ⟨edgeHyp, by norm_num [edge, chi], edgeCoefficient, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [signedV, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_succ,
      Fin.succAbove, Fin.succ, Fin.castSucc, edge, good, cubicOrder]

example : Hyp edge ∧ (edge.d : ℤ) = 6 * chi edge ∧
    (D (edge.f 0) 4).coeff (-6) = -540 ∧ signedV ℚ (edge.m 0) 4 = -540 ∧
    signedV ℂ (good.m (some 0)) 4 = 12 ∧ signedV ℂ (good.m (some 0)) 0 = -12 ∧
    signedV ℂ (good.m (some (-1))) 0 = 0 ∧
    signedV ℚ ![0, 0, 0, 1, 2] 0 = 0 := boundary

end
end Frozen
