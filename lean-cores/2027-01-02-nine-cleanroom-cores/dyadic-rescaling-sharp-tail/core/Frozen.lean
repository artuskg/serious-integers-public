import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Independent numerical interface. The adapter uses the tensor conventions of
   openai/math 25d68c07, constantterm/gln 9924a353 and alpoge-anon-claude d4095ece.
   See REPORT.md for the separate application to the imported declarations. -/
namespace Frozen
open Filter
noncomputable section

-- P, M and the integer-valued exponent even when h exceeds P.
def scale (A w : ℕ) : ℕ := (A + 1) * w
def span (A w b : ℕ) : ℕ := (A + 2) * w + b
def expo (A w h : ℕ) : ℤ := (scale A w : ℤ) - h

structure Data (J : ℕ) where
  A : ℕ
  w : ℕ
  b : ℕ
  h : Fin J → ℕ
  v : Fin J → ℝ
  y : ℝ
  z : ℤ

def Hyp {J : ℕ} (d : Data J) : Prop :=
  1 ≤ d.w ∧ d.b ≤ d.w ∧ J ≤ 2 ^ d.b ∧
  (∀ j, |d.v j| ≤ (2 : ℝ) ^ (2 * d.w)) ∧
  |1 / 2 ^ scale d.A d.w * d.y - (∑ j, d.v j / 2 ^ d.h j) - d.z| ≤
    1 / 2 ^ (2 * (d.A + 1) * d.w)

def part (A w b h : ℕ) (v : ℝ) : ℝ :=
  if h ≤ scale A w + span A w b then (2 : ℝ) ^ expo A w h * v else 0

def Post {J : ℕ} (d : Data J) : Prop :=
  (∑ j, |(2 : ℝ) ^ scale d.A d.w * (d.v j / 2 ^ d.h j) -
    part d.A d.w d.b (d.h j) (d.v j)|) ≤ 1 / 2 ^ (d.A * d.w + 1) ∧
  |d.y - (∑ j, part d.A d.w d.b (d.h j) (d.v j)) -
    (2 : ℝ) ^ (d.A * d.w) * ((2 ^ d.w * d.z : ℤ) : ℝ)| ≤ (2 ^ (d.A * d.w) : ℝ)⁻¹

def Statement : Prop := ∀ (J : ℕ) (d : Data J), Hyp d → Post d

def good : Data 2 := ⟨1, 1, 1, ![1, 6], ![-2, 4], 0, 1⟩
def bad : Data 2 := { good with h := ![1, 5] }
def edge : Data 2 := ⟨1, 1, 1, fun _ => 7, fun _ => 4, 0, 0⟩

def NontrivialCase (d : Data 2) : Prop :=
  d.z ≠ 0 ∧ d.v 0 < 0 ∧ 0 < d.v 1 ∧ d.h 1 = scale d.A d.w + span d.A d.w d.b

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  norm_num [NontrivialCase, Hyp, good, scale, span, Fin.sum_univ_two, Fin.forall_fin_two]
example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  norm_num [Hyp, bad, good, scale, Fin.sum_univ_two, Fin.forall_fin_two]
example : ¬ Hyp bad := excluded

theorem boundary : Hyp edge ∧ Post edge ∧
    (∑ j, |(2 : ℝ) ^ scale edge.A edge.w * (edge.v j / 2 ^ edge.h j) -
      part edge.A edge.w edge.b (edge.h j) (edge.v j)|) = (1 : ℝ) / 4 := by
  norm_num [Hyp, Post, edge, part, scale, span, Fin.sum_univ_two]
example : Post edge := boundary.2.1

abbrev L (w : ℕ) := Fin (2 ^ w)
abbrev Input (w : ℕ) := Fin 4 → L w

def target {w : ℕ} (x : Input w) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

-- One sign square and its image in exact-width integer squares.
structure Square (w : ℕ) where
  p : ℕ
  valid : p ≤ w
  h : ℕ
  f : Fin 4 → L w → L p → L (w - p) → SignType

def native {w : ℕ} (s : Square w) (x : Input w) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, (s.f 0 (x 0) i k : ℝ) * (s.f 1 (x 1) i l : ℝ) *
    (s.f 2 (x 2) j l : ℝ) * (s.f 3 (x 3) j k : ℝ)) / 2 ^ s.h

def Fits (A w J : ℕ) : Prop :=
  ∃ (t : Fin J → Square w) (Z : Input w → ℤ), ∀ x,
    |1 / 2 ^ scale A w * target x - (∑ j, native (t j) x) - Z x| ≤
      1 / 2 ^ (2 * (A + 1) * w)

structure Code (w : ℕ) where
  p : ℕ
  valid : p ≤ w
  e : ℤ
  f : Fin 4 → L w → L p → L (w - p) → ℤ

def evaluate {w : ℕ} (c : Code w) (x : Input w) : ℤ :=
  ∑ i, ∑ j, ∑ l, ∑ k, c.f 0 (x 0) i k * c.f 1 (x 1) i l *
    c.f 2 (x 2) j l * c.f 3 (x 3) j k

def Small {w : ℕ} (c : Code w) (m : ℕ) : Prop :=
  |c.e| ≤ (m : ℤ) ∧ ∀ a x i k, |c.f a x i k| ≤ 1

def Budget (A w b : ℕ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → Code w), J ≤ 2 ^ b ∧
    (∀ j, Small (c j) (span A w b)) ∧
    ∀ x : Input w, ∃ z : ℤ, |(target x : ℝ) -
      (∑ j, (2 : ℝ) ^ (c j).e * evaluate (c j) x) - 2 ^ (A * w) * z| ≤
        (2 ^ (A * w) : ℝ)⁻¹

def Rule : Prop :=
  ∀ A D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop, Budget A w (w / D)

def Lower : Prop :=
  ∃ (δ : ℝ) (A : ℕ), 0 < δ ∧ ∃ᶠ w : ℕ in atTop,
    ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * w) → ¬ Fits A w J

def numerator {w : ℕ} (s : Square w) (x : Input w) : ℝ :=
  ∑ i, ∑ j, ∑ l, ∑ k, (s.f 0 (x 0) i k : ℝ) * (s.f 1 (x 1) i l : ℝ) *
    (s.f 2 (x 2) j l : ℝ) * (s.f 3 (x 3) j k : ℝ)

lemma order {w : ℕ} (s : Square w) (x : Input w) :
    native s x = numerator s x / 2 ^ s.h := by
  unfold native numerator
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

lemma signReal (t : SignType) : |(t : ℝ)| ≤ 1 := by
  cases t <;> norm_num [SignType.cast]

lemma signInt (t : SignType) : |(t : ℤ)| ≤ 1 := by
  cases t <;> norm_num [SignType.cast]

lemma sum_bound {n : ℕ} (f : Fin n → ℝ) (R : ℝ) (h : ∀ i, |f i| ≤ R) :
    |∑ i, f i| ≤ n * R := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, R := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

lemma countBound {w : ℕ} (s : Square w) (x : Input w) :
    |numerator s x| ≤ (2 : ℝ) ^ (2 * w) := by
  let p := s.p
  let q := w - s.p
  have hc : ((↑(2 ^ p : ℕ) : ℝ) * ((↑(2 ^ p : ℕ) : ℝ) *
      ((↑(2 ^ q : ℕ) : ℝ) * ((↑(2 ^ q : ℕ) : ℝ) * 1)))) = 2 ^ (2 * w) := by
    push_cast
    have he : 2 * w = p + (p + (q + q)) := by
      have := s.valid
      unfold p q
      omega
    rw [he, pow_add, pow_add, pow_add, mul_one]
  rw [← hc]
  unfold numerator
  apply sum_bound
  intro i
  apply sum_bound
  intro j
  apply sum_bound
  intro l
  apply sum_bound
  intro k
  simp only [abs_mul]
  have m {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_of_le_one_left hb ha).trans hb'
  exact m (m (m (signReal _) (abs_nonneg _) (signReal _)) (abs_nonneg _) (signReal _))
    (abs_nonneg _) (signReal _)

def encode {w : ℕ} (A b : ℕ) (s : Square w) : Code w :=
  ⟨s.p, s.valid, if s.h ≤ scale A w + span A w b then expo A w s.h else 0,
    fun a x i k => if s.h ≤ scale A w + span A w b then (s.f a x i k : ℤ) else 0⟩

lemma size {w : ℕ} (A b : ℕ) (s : Square w) : Small (encode A b s) (span A w b) := by
  constructor
  · simp only [encode]
    split
    · rw [abs_le]
      have h : scale A w ≤ span A w b := by unfold scale span; nlinarith
      unfold expo
      omega
    · simp
  · intro a x i k
    simp only [encode]
    split
    · exact signInt _
    · simp

lemma value {w : ℕ} (A b : ℕ) (s : Square w) (x : Input w) :
    (2 : ℝ) ^ (encode A b s).e * evaluate (encode A b s) x =
    part A w b s.h (numerator s x) := by
  by_cases h : s.h ≤ scale A w + span A w b
  · simp only [part, encode, h, ite_true, evaluate, numerator, Int.cast_sum, Int.cast_mul,
      SignType.intCast_cast]
    rfl
  · simp [part, encode, h, evaluate]

theorem finiteTransfer (hs : Statement) {w J b A : ℕ} (hw : 1 ≤ w) (hb : b ≤ w)
    (hj : J ≤ 2 ^ b) (hf : Fits A w J) : Budget A w b := by
  obtain ⟨t, Z, ht⟩ := hf
  refine ⟨J, fun j => encode A b (t j), hj, fun j => size _ _ _, ?_⟩
  intro x
  let d : Data J := ⟨A, w, b, fun j => (t j).h, fun j => numerator (t j) x, target x, Z x⟩
  have hd : Hyp d := by
    refine ⟨hw, hb, hj, fun j => countBound (t j) x, ?_⟩
    simpa only [order] using ht x
  refine ⟨2 ^ w * Z x, ?_⟩
  simp only [value]
  exact (hs J d hd).2

theorem frequent (hs : Statement) (hr : ¬ Rule) :
    ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, ∀ J : ℕ, J ≤ 2 ^ (w / D) → ¬ Fits A w J := by
  unfold Rule at hr
  simp only [not_forall, Filter.not_eventually] at hr
  obtain ⟨A, D, hp, hn⟩ := hr
  refine ⟨A, D, hp, ?_⟩
  have h : ∃ᶠ w : ℕ in atTop, ¬ Budget A w (w / D) := by
    exact hn
  apply (h.and_eventually (eventually_ge_atTop 1)).mono
  rintro w ⟨hnw, hw⟩ J hj hf
  exact hnw (finiteTransfer hs hw (Nat.div_le_self w D) hj hf)

lemma floorBudget (w D J : ℕ) (hd : 0 < D) (hw : 2 * D ≤ w)
    (hj : (J : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * (D : ℝ)) * w)) : J ≤ 2 ^ (w / D) := by
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hh : w ≤ w / D * (2 * D) := by
    have hdiv := Nat.div_add_mod w D
    have hlt := Nat.mod_lt w hd
    nlinarith
  have hh' : (w : ℝ) ≤ (w / D : ℕ) * (2 * (D : ℝ)) := by exact_mod_cast hh
  have e : 1 / (2 * (D : ℝ)) * w ≤ (↑(w / D : ℕ) : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h := hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e)
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

def Consumer : Prop := ¬ Rule → Lower

theorem adapter : Statement → Consumer := by
  intro hs hr
  obtain ⟨A, D, hd, hf⟩ := frequent hs hr
  refine ⟨1 / (2 * (D : ℝ)), A, by positivity, ?_⟩
  apply (hf.and_eventually (eventually_ge_atTop (2 * D))).mono
  rintro w ⟨h, hw⟩ J hj
  exact h J (floorBudget w D J hd hw hj)

end
end Frozen
