import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal
import P.Framework.TensorValuations.LiouvilleFlats.NonemptyLiouvilleFlatCertificate

/- Part A only. The binder, table predicate and consumer are the imported ones.
   ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/DimFinal.lean
   ext:alpoge-anon-claude@d4095ece:projects/12-four-term-equation/src/P/Framework/TensorValuations/LiouvilleFlats/NonemptyLiouvilleFlatCertificate.lean -/
namespace Frozen
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

def Statement : Prop :=
  HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → ArithmeticProofFramework.DyadicCycleLowerBound

def Consumer : Prop := Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate

theorem adapter : Statement → Consumer := fun h =>
  ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate
    (h (Dim.final_hasFlat 2))

-- The B1 controls on the actual project-12 table, including its signed contraction.
open ArithmeticProofFramework (DyadicFourCycleTable oppositePairIndicator HasDyadicCycleApproximation)

-- A single negative term at p = 0. The carry is essential already at N = C = 1.
def edgeTable : DyadicFourCycleTable 1 where
  p := 0
  hp := Nat.zero_le _
  h := 4
  table := fun a _ _ _ => if a = 0 then -1 else 1

abbrev Point (n : ℕ) := Fin 4 → Fin (2 ^ n)

def good : Point 1 → ℤ := oppositePairIndicator 1
def bad : Point 1 → ℤ := fun _ => 0

def NontrivialCase (Z : Point 1 → ℤ) : Prop :=
  Z (fun _ => 0) = 1 ∧ Z ![0, 0, 1, 0] = 0 ∧ edgeTable.contract (fun _ => 0) < 0

def Hyp (Z : Point 1 → ℤ) : Prop :=
  ∀ x, |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - Z x| ≤ 1 / 4

lemma edgeValue (x : Point 1) : edgeTable.contract x = -1 / 4 := by
  unfold DyadicFourCycleTable.contract edgeTable
  norm_num [Fin.sum_univ_one, Fin.sum_univ_two]

lemma tight (x : Point 1) :
    |(1 : ℝ) / 2 * oppositePairIndicator 1 x - edgeTable.contract x - good x| = 1 / 4 := by
  rw [edgeValue]
  unfold good oppositePairIndicator
  split <;> norm_num

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨rfl, rfl, ?_⟩, fun x => (tight x).le⟩
  rw [edgeValue]
  norm_num
example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  have e := h (fun _ => 0)
  rw [edgeValue] at e
  norm_num [bad, oppositePairIndicator] at e
example : ¬ Hyp bad := excluded

theorem boundary : HasDyadicCycleApproximation 1 1 (1 / 2) (1 / 4) := by
  refine ⟨fun _ => edgeTable, good, fun x => ?_⟩
  simpa only [Fin.sum_univ_one] using satisfier.2 x
example : HasDyadicCycleApproximation 1 1 (1 / 2 ^ (1 * 1 : ℕ)) (1 / 2 ^ (2 * 1 * 1 : ℕ)) := by
  norm_num
  exact boundary

noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- A functional on the whole plane, realizing the prescribed metric.
def goodFlat : TF Plane ℚ := Classical.choose (Dim.final_hasFlat 2)

theorem flatSatisfier : goodFlat.Modular ∧ goodFlat.dist = dist :=
  Classical.choose_spec (Dim.final_hasFlat 2)

example : HasFlat Plane ℚ ∧ NontrivialCase good ∧ Hyp good :=
  ⟨⟨goodFlat, flatSatisfier⟩, satisfier⟩

example : ∃ a b : Plane, 0 < goodFlat.dist a b := by
  obtain ⟨a, b, h⟩ := exists_pair_ne Plane
  rw [flatSatisfier.2]
  exact ⟨a, b, dist_pos.mpr h⟩

-- The negative control is also a TF on the plane. Use the maximum of the
-- negative 2-adic orders of the entries, with value bottom at zero.
def twoLog : LogVal ℚ where
  toFun x := if x = 0 then ⊥ else ↑(-(padicValRat 2 x : ℝ))
  map_zero := by simp
  map_one := by simp
  map_mul x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), padicValRat.mul hx hy,
      Int.cast_add, neg_add, WithBot.coe_add]
  map_add_le_max x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hs : x + y = 0
    · simp [hs]
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hs, le_max_iff, WithBot.coe_le_coe,
      neg_le_neg_iff, Int.cast_le]
    exact min_le_iff.mp (padicValRat.min_le_padicValRat_add hs)

def peak (t : Ten Plane ℚ) : WithBot ℝ := (full t.I).sup fun i => twoLog (t.val i)

lemma entry (t : Ten Plane ℚ) (i : t.I) : twoLog (t.val i) ≤ peak t :=
  Finset.le_sup (f := fun j => twoLog (t.val j)) (mem_full i)

lemma peak_le {t : Ten Plane ℚ} {a : WithBot ℝ} (h : ∀ i, twoLog (t.val i) ≤ a) :
    peak t ≤ a := Finset.sup_le fun i _ => h i

lemma peak_mul (t u : Ten Plane ℚ) : peak (t * u) = peak t + peak u := by
  apply le_antisymm
  · apply peak_le
    intro i
    rw [Ten.mul_val, twoLog.map_mul]
    exact add_le_add (entry t i.1) (entry u i.2)
  · rcases (full t.I).eq_empty_or_nonempty with ht | ht
    · simp [peak, ht]
    rcases (full u.I).eq_empty_or_nonempty with hu | hu
    · simp [peak, hu]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ ht (fun i => twoLog (t.val i))
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hu (fun j => twoLog (u.val j))
    rw [show peak t = _ from hi, show peak u = _ from hj, ← twoLog.map_mul]
    exact entry (t * u) (i, j)

def badFlat : TF Plane ℚ where
  toFun := peak
  logVal := twoLog
  ne_bot_iff t := by simp [peak, Finset.sup_eq_bot_iff, Ten.nz_iff]
  scalar x := le_antisymm (peak_le fun _ => le_rfl) (entry (Ten.scalar x) ())
  mul := peak_mul
  act_le {b c} k h u := by
    apply peak_le
    intro j
    apply twoLog.finsum_le (fun i => u i * k.val i j)
    intro i
    rw [twoLog.map_mul]
    exact (add_le_add (entry (b.tensor u) i) (h i j)).trans_eq (add_zero _)
  add_bound _ := by
    refine ⟨0, fun b _ u v => ?_⟩
    rw [WithBot.coe_zero, add_zero]
    apply peak_le
    intro i
    exact (twoLog.map_add_le_max (u i) (v i)).trans
      (max_le_max (entry (b.tensor u) i) (entry (b.tensor v) i))

-- Restrict by 1/2 on one site, then push that supply to the plane.
theorem scalarSupply : (Ten.scalar (P := Plane) (2 : ℚ)).Supplies 1 := by
  have e : (2 : ℚ)⁻¹ • Ten.scalar (P := Unit) (2 : ℚ) = 1 := by
    change (Box.unit Unit).tensor (fun _ => (2 : ℚ)⁻¹ * 2) =
      (Box.unit Unit).tensor (fun _ => (1 : ℚ))
    norm_num
  have h := Ten.smul_le (2 : ℚ)⁻¹ (Ten.scalar (P := Unit) (2 : ℚ))
  rw [e] at h
  simpa only [Ten.push_scalar, Ten.push_one] using
    (Ten.supplies_of_le h).push (fun _ => (0 : Plane))

theorem reversedPrice : badFlat (Ten.scalar 2) < badFlat 1 := by
  rw [TF.scalar, TF.apply_one]
  have h : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  change twoLog 2 < 0
  simp only [twoLog, ite_eq_right (by norm_num : (2 : ℚ) ≠ 0), h, Int.cast_one]
  exact WithBot.coe_lt_coe.mpr (neg_lt_zero.mpr zero_lt_one)

theorem flatExcluded :
    ¬ (∀ {x t : Ten Plane ℚ}, x.Supplies t → badFlat t ≤ badFlat x) :=
  fun h => reversedPrice.not_ge (h scalarSupply)

example : ¬ badFlat.Modular := fun h => flatExcluded h.mono

end
end Frozen
