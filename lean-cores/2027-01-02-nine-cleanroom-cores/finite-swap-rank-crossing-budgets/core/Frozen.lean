import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Frozen

/-- Cut 1 has rows (i,j) and columns (i',j'). -/
abbrev Tensor (K : Type) (m : ℕ) := Matrix (Fin m × Fin m) (Fin m × Fin m) K

/-- Rows (i,j') and columns (i',j). An outer product here gives U i j' * V i' j. -/
def cut₂ {K : Type} {m : ℕ} (B : Tensor K m) : Tensor K m :=
  Matrix.of fun r s => B (r.1, s.2) (s.1, r.2)

def Hyp {K : Type} [Field K] {m : ℕ} (B : Tensor K m) : Prop :=
  1 ≤ m ∧ (cut₂ B).rank ≤ 1

def swap (K : Type) [Field K] (m : ℕ) : Tensor K m :=
  Matrix.of fun r s =>
    (if r.1 = s.2 then 1 else 0) * (if s.1 = r.2 then 1 else 0)

/- The integral specialization below is the predicate at
   ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingDefs.lean:14-19.
   CrossesOver also expresses the separate field-valued nonexistence claim. -/
def CrossesOver (R : Type) [CommRing R] (ι κ : Type) (p q : ℕ) : Prop := by
  classical
  exact ∃ (a b : ι → κ → Fin p → R) (c d : ι → κ → Fin q → R),
    ∀ i i' j j',
      (if i = i' ∧ j = j' then 1 else 0) =
        (∑ k, a i j k * b i' j' k) + (∑ k, c i j' k * d i' j k)

abbrev Crosses (ι κ : Type) (p q : ℕ) : Prop := CrossesOver ℤ ι κ p q

def bit (i : Bool) : ℤ := if i then 1 else 0
def delta (i j : Bool) : ℤ := if i = j then 1 else 0

/-- R3. The last field assertion includes the rational attainment in 2B(4). -/
def Statement : Prop :=
  (∀ (K : Type) [Field K] (m : ℕ) (B : Tensor K m),
    Hyp B → m.choose 2 ≤ (1 - B).rank) ∧
  (∀ i i' j j' : Bool, delta i i' * delta j j' =
    (bit i - bit j) * (bit i' - bit j') + delta i j' * delta i' j) ∧
  Crosses Bool Bool 1 1 ∧
  (∀ (K : Type) [Field K], ¬ CrossesOver K (Fin 3) (Fin 3) 2 1 ∧
    Hyp (swap K 3) ∧ (1 - swap K 3).rank = 3) ∧
  ¬ Crosses (Fin 3) (Fin 3) 2 1

def NontrivialCase {K : Type} [Field K] {m : ℕ} (B : Tensor K m) : Prop :=
  2 ≤ m ∧ B ≠ 0 ∧ B ≠ 1

def good : Tensor (ZMod 2) 3 := swap (ZMod 2) 3
def bad : Tensor (ZMod 2) 3 := 1

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  let d : Fin 3 × Fin 3 → ZMod 2 := fun r => if r.1 = r.2 then 1 else 0
  refine ⟨⟨by decide, ?_, ?_⟩, by decide, Matrix.rank_vecMulVec_le d d⟩
  · intro h
    have e := congrArg (fun M : Tensor (ZMod 2) 3 => M (0,1) (1,0)) h
    simp [good, swap] at e
  · intro h
    have e := congrArg (fun M : Tensor (ZMod 2) 3 => M (0,1) (1,0)) h
    simp [good, swap] at e

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  have h : cut₂ bad = (1 : Tensor (ZMod 2) 3) := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp [bad, cut₂, Matrix.one_apply, eq_comm (a := j') (b := j)]
  intro hb
  have e := hb.2
  rw [h, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin] at e
  exact (by decide : ¬ 3 * 3 ≤ 1) e

example : ¬ Hyp bad := excluded

theorem boundary : Hyp (swap ℚ 1) ∧ (1 - swap ℚ 1).rank = Nat.choose 1 2 := by
  have h : swap ℚ 1 = 1 := by
    ext r s
    simp [swap, Matrix.one_apply, Subsingleton.elim r s, Subsingleton.elim s.1 s.2]
  let d : Fin 1 × Fin 1 → ℚ := fun r => if r.1 = r.2 then 1 else 0
  refine ⟨⟨by decide, Matrix.rank_vecMulVec_le d d⟩, ?_⟩
  rw [h, sub_self, Matrix.rank_zero]
  decide

example : Hyp (swap ℚ 1) ∧ (1 - swap ℚ 1).rank = Nat.choose 1 2 := boundary

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingImpl/Route.lean
   Lines 24-36, 96-98, 155-164, 203-208. The consumer uses the input to routed
   and its two-plate identity after casting. The TF cost estimate is outside R3. -/
namespace Route

def side {α : Type} (s : Bool) (x y : α) : α :=
  match s with | false => x | true => y

abbrev Plate (I J K : Type) := ((I × I) × (J × J)) → K

open scoped Classical in
noncomputable def identity (I J K : Type) [Zero K] [One K] : Plate I J K :=
  fun ((i,i'),(j,j')) => if i = i' ∧ j = j' then 1 else 0

def half {I J K : Type} [Field K] (s : Bool) {n : ℕ} (A B : I → J → Fin n → ℤ) :
    Plate I J K :=
  fun ((i,i'),(j,j')) =>
    ∑ k, (A i (side s j j') k : K) * B i' (side s j' j) k

def Split (I J K : Type) [Field K] (p q : ℕ) : Prop :=
  ∃ (a b : I → J → Fin p → ℤ) (c d : I → J → Fin q → ℤ),
    half false a b + half true c d = identity I J K

theorem split_of_crosses {I J K : Type} [Field K] {p q : ℕ} (h : Crosses I J p q) :
    Split I J K p q := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨a,b,c,d,?_⟩
  funext z
  rcases z with ⟨⟨i,i'⟩,j,j'⟩
  simpa [half, side, identity] using congrArg (Int.cast : ℤ → K) (h i i' j j').symm

end Route

def Consumer : Prop :=
  Crosses Bool Bool ⌊Real.exp 0⌋₊ ⌊Real.exp 0⌋₊ ∧
  (∀ (K : Type) [Field K], Route.Split Bool Bool K ⌊Real.exp 0⌋₊ ⌊Real.exp 0⌋₊) ∧
  ¬ Crosses (Fin 3) (Fin 3) ⌊Real.exp (Real.log 2)⌋₊ ⌊Real.exp 0⌋₊ ∧
  (∀ (m : ℕ) (p q : ℝ), 1 ≤ m → ⌊Real.exp q⌋₊ = 1 →
    Crosses (Fin m) (Fin m) ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊ →
    m.choose 2 ≤ ⌊Real.exp p⌋₊)

theorem adapter : Statement → Consumer := by
  rintro ⟨bound, _, yes, _, no⟩
  refine ⟨by simpa using yes, ?_, ?_, ?_⟩
  · intro K _
    simpa using (Route.split_of_crosses (K := K) yes)
  · simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using no
  · intro m p q hm hq h
    rw [hq] at h
    obtain ⟨a,b,c,d,hs⟩ := Route.split_of_crosses (K := ℚ) h
    let A : Matrix (Fin m × Fin m) (Fin ⌊Real.exp p⌋₊) ℚ :=
      Matrix.of fun r k => a r.1 r.2 k
    let D : Matrix (Fin ⌊Real.exp p⌋₊) (Fin m × Fin m) ℚ :=
      Matrix.of fun k s => b s.1 s.2 k
    let u : Fin m × Fin m → ℚ := fun r => c r.1 r.2 0
    let v : Fin m × Fin m → ℚ := fun s => d s.1 s.2 0
    let B := cut₂ (Matrix.vecMulVec u v)
    have hB : Hyp B := ⟨hm, Matrix.rank_vecMulVec_le u v⟩
    have hM : 1 - B = A * D := by
      apply sub_eq_iff_eq_add.mpr
      ext ⟨i,j⟩ ⟨i',j'⟩
      by_cases he : i = i' ∧ j = j' <;>
        simpa [A, D, B, cut₂, u, v, Matrix.one_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, Route.half, Route.identity, Route.side, he] using
          (congrFun hs ((i,i'),(j,j'))).symm
    have hl := bound ℚ m B hB
    rw [hM] at hl
    exact hl.trans ((Matrix.rank_mul_le_left A D).trans
      (A.rank_le_card_width.trans_eq (Fintype.card_fin _)))

end Frozen
