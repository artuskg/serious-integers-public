import Mathlib
import UniformBombieriLang
import UniformMordellCount
import BombieriLangHeights
import EffectiveMordellSharp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-
Offline proof candidate: no compiler or axiom checker was run.
The zero-coefficient result excludes a witness, not GeneralType itself.
The ratio companion explicitly requires a singleton transcendence basis.
-/

noncomputable section

namespace Wave6R9

open scoped BigOperators

open UniformBombieriLang.BirationalTypes

/-- Zero coefficients satisfy the archive's regularity predicate. -/
theorem regular_zero {k K : Type} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) :
    Regular D m (0 : K) := by
  intro O _ _
  refine ⟨0, fun _ => 0, ?_⟩
  simp

/-- A zero coefficient cannot be the nonzero witness required by GeneralType. -/
theorem zero_not_a_generalType_witness {k K : Type}
    [Field k] [Field K] [Algebra k K]
    {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) :
    ¬ ((0 : K) ≠ 0 ∧ Regular D m (0 : K)) := by
  intro h
  exact h.1 rfl

/-- The empty family is a transcendence basis of a field over itself. -/
theorem baseField_empty_transcendenceBasis (k : Type) [Field k] :
    IsTranscendenceBasis k (Fin.elim0 : Fin 0 → k) := by
  refine ⟨algebraicIndependent_empty_type, ?_⟩
  intro w hw _
  ext x
  simp only [Set.mem_range, IsEmpty.exists_iff, false_iff]
  intro hx
  exact (hw.transcendental (⟨x, hx⟩ : w)) (Algebra.IsAlgebraic.isAlgebraic x)

theorem generalType_baseField (k : Type) [Field k] :
    UniformBombieriLang.BirationalTypes.GeneralType k k := by
  classical
  refine ⟨?_, 0, Fin.elim0, Fin.elim0, 1, 1,
    baseField_empty_transcendenceBasis k, ?_, by decide, one_ne_zero, ?_, ?_⟩
  · refine ⟨∅, ?_⟩
    exact Subsingleton.elim _ _
  · ext i
    exact Fin.elim0 i
  · intro O _ _
    refine ⟨1, Fin.elim0, ?_⟩
    simp
  · intro i
    exact Fin.elim0 i

theorem generalType_of_transcendental_regular_pair
    (k K : Type) [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (z : K) (hz : IsTranscendenceBasis k ![z])
    (D : Derivation k K K) (hDz : D z = 1)
    (g : K) (hg : g ≠ 0)
    (hreg1 : Regular ![D] 1 g)
    (hreg2 : Regular ![D] 1 (g * z)) :
    UniformBombieriLang.BirationalTypes.GeneralType k K := by
  refine ⟨hfg, 1, ![z], ![D], 1, g, hz, ?_, by decide, hg, hreg1, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simpa using hDz
  · intro i
    fin_cases i
    exact hreg2

/-- The ratio must be a basis, not merely a transcendental element of a larger field. -/
theorem generalType_of_regular_differential_ratio
    (k K : Type) [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (ω₁ ω₂ : K) (hω₁ : ω₁ ≠ 0)
    (hz : IsTranscendenceBasis k ![ω₂ / ω₁])
    (D : Derivation k K K) (hDz : D (ω₂ / ω₁) = 1)
    (hreg1 : Regular ![D] 1 ω₁)
    (hreg2 : Regular ![D] 1 ω₂) :
    UniformBombieriLang.BirationalTypes.GeneralType k K := by
  have hmul : ω₁ * (ω₂ / ω₁) = ω₂ := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ω₁ ω₂,
      mul_assoc, mul_inv_cancel₀ hω₁, mul_one]
  apply generalType_of_transcendental_regular_pair k K hfg (ω₂ / ω₁) hz D hDz ω₁ hω₁ hreg1
  rw [hmul]
  exact hreg2

/-- In particular, regularity of zero does not imply failure of GeneralType. -/
theorem generalType_and_regular_zero_baseField (k : Type) [Field k] :
    UniformBombieriLang.BirationalTypes.GeneralType k k ∧
      Regular (Fin.elim0 : Fin 0 → Derivation k k k) 1 (0 : k) :=
  ⟨generalType_baseField k, regular_zero Fin.elim0 1⟩

private theorem ack_zero_eq (n : ℕ) : ack 0 n = n + 1 := by
  first
  | rfl
  | apply ack_zero

private theorem ack_succ_zero_eq (m : ℕ) : ack (m + 1) 0 = ack m 1 := by
  first
  | rfl
  | apply ack_succ_zero

private theorem ack_succ_succ_eq (m n : ℕ) :
    ack (m + 1) (n + 1) = ack m (ack (m + 1) n) := by
  first
  | rfl
  | apply ack_succ_succ

private theorem ack_input_lt (m n : ℕ) : n < ack m n := by
  induction m generalizing n with
  | zero =>
      rw [ack_zero_eq]
      omega
  | succ m ih =>
      induction n with
      | zero =>
          rw [ack_succ_zero_eq]
          have h := ih 1
          omega
      | succ n ihn =>
          rw [ack_succ_succ_eq]
          have h := ih (ack (m + 1) n)
          omega

private theorem ack_arg_step (m n : ℕ) : ack m n < ack m (n + 1) := by
  cases m with
  | zero =>
      rw [ack_zero_eq, ack_zero_eq]
      omega
  | succ m =>
      rw [ack_succ_succ_eq]
      exact ack_input_lt m _

private theorem ack_mono_arg (m : ℕ) : Monotone (ack m) := by
  have h : StrictMono (ack m) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact ack_arg_step m n
  exact h.monotone

private theorem ack_row_step (m n : ℕ) : ack m n ≤ ack (m + 1) n := by
  cases n with
  | zero =>
      rw [ack_succ_zero_eq]
      exact ack_mono_arg m (by decide)
  | succ n =>
      rw [ack_succ_succ_eq]
      apply ack_mono_arg m
      have h := ack_input_lt (m + 1) n
      omega

private theorem ack_mono_row (n : ℕ) : Monotone (fun m => ack m n) := by
  apply monotone_nat_of_le_succ
  intro m
  exact ack_row_step m n

private theorem ack_one_eq (n : ℕ) : ack 1 n = n + 2 := by
  induction n with
  | zero => rw [ack_succ_zero_eq, ack_zero_eq]
  | succ n ih =>
      rw [ack_succ_succ_eq, ack_zero_eq, ih]

private theorem ack_two_eq (n : ℕ) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero => rw [ack_succ_zero_eq, ack_one_eq]
  | succ n ih =>
      rw [ack_succ_succ_eq, ack_one_eq, ih]
      omega

private theorem ack_row_compress (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    ack m (2 * n + 1) ≤ ack (m + 1) n := by
  cases n with
  | zero =>
      exact le_of_eq (ack_succ_zero_eq m).symm
  | succ n =>
      rw [ack_succ_succ_eq]
      apply ack_mono_arg m
      have h : ack 2 n ≤ ack (m + 1) n := ack_mono_row n (show 2 ≤ m + 1 by omega)
      rw [ack_two_eq] at h
      omega

private theorem iterate_succ_apply_outer {α : Type*}
    (F : α → α) (n : ℕ) (a : α) :
    F^[n + 1] a = F (F^[n] a) :=
  Function.iterate_succ_apply' F n a

private theorem apply_le_iterate_succ (G : ℕ → ℕ)
    (hG : ∀ a, a ≤ G a) (n b : ℕ) :
    G b ≤ G^[n + 1] b := by
  induction n with
  | zero =>
      change G b ≤ G b
      exact le_rfl
  | succ n ih =>
      rw [iterate_succ_apply_outer]
      exact ih.trans (hG _)

private theorem jump_dominates (G : ℕ → ℕ)
    (hG : ∀ a, a < G a) (b : ℕ) :
    G b ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G b := by
  have hle : ∀ a, a ≤ G a := fun a => (hG a).le
  have h99 : G b ≤ G^[99] b := apply_le_iterate_succ G hle 98 b
  have hpos : 0 < G^[99] b := by
    have h := hG b
    omega
  change G b ≤ G^[G^[99] b] b
  cases hn : G^[99] b with
  | zero =>
      omega
  | succ n =>
      exact apply_le_iterate_succ G hle n b

private theorem le_jump_iterate (G : ℕ → ℕ)
    (hG : ∀ a, a < G a) (n b : ℕ) :
    G b ≤
      (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[n] G) b := by
  have h : ∀ j a,
      G a ≤
        (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] G) a ∧
      a <
        (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] G) a := by
    intro j
    induction j with
    | zero =>
        intro a
        exact ⟨le_rfl, hG a⟩
    | succ j ih =>
        intro a
        rw [iterate_succ_apply_outer]
        have hstep := jump_dominates
          (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] G)
          (fun x => (ih x).2) a
        exact ⟨(ih a).1.trans hstep, (ih a).2.trans_le hstep⟩
  exact (h n b).1

theorem ack_23_le_uniformMordellCount_degreeBound (b : ℕ) (hb : 2 ≤ b) :
    ack 23 (5 * b + 1) ≤
      UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  calc
    ack 23 (5 * b + 1) ≤ ack 23 (8 * b + 47) :=
      ack_mono_arg 23 (by omega)
    _ ≤ ack 24 (4 * b + 23) := by
      have heq : 2 * (4 * b + 23) + 1 = 8 * b + 47 := by omega
      rw [← heq]
      exact ack_row_compress 23 (by decide) (4 * b + 23)
    _ ≤ ack 25 (2 * b + 11) := by
      have heq : 2 * (2 * b + 11) + 1 = 4 * b + 23 := by omega
      rw [← heq]
      exact ack_row_compress 24 (by decide) (2 * b + 11)
    _ ≤ ack 26 (b + 5) := by
      have heq : 2 * (b + 5) + 1 = 2 * b + 11 := by omega
      rw [← heq]
      exact ack_row_compress 25 (by decide) (b + 5)
    _ ≤ ack (4 * b + 21) (b + 5) := ack_mono_row (b + 5) (by omega)
    _ ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
      unfold UniformMordellCount.Arithmetic.CurveBounds.degreeBound
      exact le_jump_iterate (fun a => ack (4 * a + 21) (a + 5))
        (fun a => by have h := ack_input_lt (4 * a + 21) (a + 5); omega) 16 b

open MvPolynomial IntermediateField

namespace LagrangeUnion

variable {k : Type} [Field k] {q M : ℕ}

def chart (T : Fin q → Set (MvPolynomial (Fin M) k)) (i : Fin q) :
    Set (Fin M → k) := {x | ∀ A ∈ T i, eval x A = 0}

def union (T : Fin q → Set (MvPolynomial (Fin M) k)) :
    Set (Fin (M + 1) → k) :=
  {y | ∃ i : Fin q, y 0 = (i.val : k) ∧ (y ∘ Fin.succ) ∈ chart T i}

def selector (k : Type) [Field k] (q M : ℕ) :
    MvPolynomial (Fin (M + 1)) k :=
  ∏ i : Fin q, (X 0 - C (i.val : k))

def basisPolynomial (M : ℕ) (i : Fin q) :
    MvPolynomial (Fin (M + 1)) k :=
  ∏ j ∈ Finset.univ.erase i,
    C (((i.val : k) - (j.val : k))⁻¹) * (X 0 - C (j.val : k))

def lift (A : MvPolynomial (Fin M) k) :
    MvPolynomial (Fin (M + 1)) k := rename Fin.succ A

def family (T : Fin q → Set (MvPolynomial (Fin M) k)) :
    Set (MvPolynomial (Fin (M + 1)) k) :=
  {Q | Q = selector k q M ∨
    ∃ (i : Fin q) (A : MvPolynomial (Fin M) k),
      A ∈ T i ∧ Q = basisPolynomial M i * lift A}

private theorem totalDegree_product_le {α : Type} [DecidableEq α]
    (s : Finset α) (F : α → MvPolynomial (Fin (M + 1)) k)
    (hF : ∀ i ∈ s, (F i).totalDegree ≤ 1) :
    (∏ i ∈ s, F i).totalDegree ≤ s.card := by
  revert hF
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert i s hi ih =>
      intro hF
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hFi := hF i (Finset.mem_insert_self i s)
      have hs := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      calc
        (F i * ∏ j ∈ s, F j).totalDegree ≤
            (F i).totalDegree + (∏ j ∈ s, F j).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + s.card := Nat.add_le_add hFi hs
        _ = s.card + 1 := Nat.add_comm _ _

private theorem totalDegree_linear_le (c : k) :
    (X 0 - C c : MvPolynomial (Fin (M + 1)) k).totalDegree ≤ 1 := by
  calc
    (X 0 - C c : MvPolynomial (Fin (M + 1)) k).totalDegree =
        (X 0 + -C c : MvPolynomial (Fin (M + 1)) k).totalDegree := by
      rw [sub_eq_add_neg]
    _ ≤ max (X 0 : MvPolynomial (Fin (M + 1)) k).totalDegree
        (-C c : MvPolynomial (Fin (M + 1)) k).totalDegree :=
      MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by simp

theorem selector_totalDegree_le : (selector k q M).totalDegree ≤ q := by
  classical
  simpa only [selector, Finset.card_univ, Fintype.card_fin] using
    totalDegree_product_le (Finset.univ : Finset (Fin q))
      (fun i => (X 0 - C (i.val : k) : MvPolynomial (Fin (M + 1)) k))
      (fun i _ => totalDegree_linear_le (i.val : k))

theorem basisPolynomial_totalDegree_le (i : Fin q) :
    (basisPolynomial (k := k) M i).totalDegree ≤ q - 1 := by
  classical
  have hfactor (j : Fin q) :
      (C (((i.val : k) - (j.val : k))⁻¹) *
        (X 0 - C (j.val : k)) : MvPolynomial (Fin (M + 1)) k).totalDegree ≤ 1 := by
    calc
      _ ≤ (C (((i.val : k) - (j.val : k))⁻¹) :
          MvPolynomial (Fin (M + 1)) k).totalDegree +
          (X 0 - C (j.val : k) : MvPolynomial (Fin (M + 1)) k).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simpa using totalDegree_linear_le (M := M) (j.val : k)
  simpa only [basisPolynomial, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] using
    totalDegree_product_le (Finset.univ.erase i)
      (fun j => (C (((i.val : k) - (j.val : k))⁻¹) *
        (X 0 - C (j.val : k)) : MvPolynomial (Fin (M + 1)) k))
      (fun j _ => hfactor j)

private theorem lift_totalDegree_le (A : MvPolynomial (Fin M) k) :
    (lift A).totalDegree ≤ A.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ _

private theorem tag_injective [CharZero k] :
    Function.Injective (fun i : Fin q => (i.val : k)) := by
  intro i j hij
  apply Fin.ext
  exact Nat.cast_injective hij

private theorem tag_sub_ne_zero [CharZero k] (i j : Fin q) (hij : i ≠ j) :
    (i.val : k) - (j.val : k) ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (tag_injective h))

variable {L : Type} [Field L] [Algebra k L]

theorem aeval_selector_eq_zero_iff (ξ : Fin (M + 1) → L) :
    aeval ξ (selector k q M) = 0 ↔
      ∃ i : Fin q, ξ 0 = algebraMap k L (i.val : k) := by
  classical
  simp [selector, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem aeval_basisPolynomial_at [CharZero k]
    (ξ : Fin (M + 1) → L) (i j : Fin q)
    (hj : ξ 0 = algebraMap k L (j.val : k)) :
    aeval ξ (basisPolynomial (k := k) M i) = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    unfold basisPolynomial
    rw [map_prod]
    apply Finset.prod_eq_one
    intro l hl
    have hil : i ≠ l := Ne.symm (Finset.mem_erase.mp hl).1
    have hden := tag_sub_ne_zero (k := k) i l hil
    rw [map_mul, aeval_C, map_sub, aeval_X, aeval_C, hj]
    calc
      algebraMap k L (((i.val : k) - (l.val : k))⁻¹) *
          (algebraMap k L (i.val : k) - algebraMap k L (l.val : k)) =
          algebraMap k L (((i.val : k) - (l.val : k))⁻¹ *
            ((i.val : k) - (l.val : k))) := by rw [map_mul, map_sub]
      _ = 1 := by rw [inv_mul_cancel₀ hden, map_one]
  · simp only [hij, ↓reduceIte]
    unfold basisPolynomial
    rw [map_prod]
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩, ?_⟩
    simp [hj]

theorem aeval_lift (ξ : Fin (M + 1) → L) (A : MvPolynomial (Fin M) k) :
    aeval ξ (lift A) = aeval (ξ ∘ Fin.succ) A :=
  MvPolynomial.aeval_rename Fin.succ ξ A

theorem union_eq_zeroSet [CharZero k]
    (T : Fin q → Set (MvPolynomial (Fin M) k)) :
    union T = {y | ∀ Q ∈ family T, eval y Q = 0} := by
  classical
  ext y
  constructor
  · rintro ⟨i, hi, hx⟩ Q (rfl | ⟨j, A, hA, rfl⟩)
    · change aeval y (selector k q M) = 0
      exact (aeval_selector_eq_zero_iff y).2 ⟨i, hi⟩
    · change aeval y (basisPolynomial M j * lift A) = 0
      rw [map_mul, aeval_basisPolynomial_at y j i hi, aeval_lift]
      by_cases hji : j = i
      · subst j
        simp only [↓reduceIte, one_mul]
        exact hx A hA
      · simp only [hji, ↓reduceIte, zero_mul]
  · intro hy
    have hP : aeval y (selector k q M) = 0 := hy _ (Or.inl rfl)
    obtain ⟨i, hi⟩ := (aeval_selector_eq_zero_iff y).1 hP
    refine ⟨i, hi, ?_⟩
    intro A hA
    have hQ : aeval y (basisPolynomial M i * lift A) = 0 :=
      hy _ (Or.inr ⟨i, A, hA, rfl⟩)
    rw [map_mul, aeval_basisPolynomial_at y i i hi] at hQ
    simp only [↓reduceIte, one_mul, aeval_lift] at hQ
    exact hQ

theorem cutOutInWeight_lagrangeUnion [CharZero k]
    (T : Fin q → Set (MvPolynomial (Fin M) k)) (d : ℕ)
    (hT : ∀ i A, A ∈ T i → A.totalDegree ≤ d) :
    UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight
      (max q (q - 1 + d)) (union T) := by
  refine ⟨family T, ?_, union_eq_zeroSet T⟩
  rintro Q (rfl | ⟨i, A, hA, rfl⟩)
  · exact selector_totalDegree_le.trans (le_max_left _ _)
  · calc
      (basisPolynomial M i * lift A).totalDegree ≤
          (basisPolynomial (k := k) M i).totalDegree + (lift A).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ q - 1 + d := Nat.add_le_add (basisPolynomial_totalDegree_le i)
        ((lift_totalDegree_le A).trans (hT i A hA))
      _ ≤ max q (q - 1 + d) := le_max_right _ _

theorem cutOutInWeight_lagrangeUnion_quadrics [CharZero k]
    (T : Fin q → Set (MvPolynomial (Fin M) k)) (hq : 2 ≤ q)
    (hT : ∀ i A, A ∈ T i → A.totalDegree ≤ 2) :
    UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight
      (q + 1) (union T) := by
  have hbudget : max q (q - 1 + 2) = q + 1 := by omega
  simpa only [hbudget] using cutOutInWeight_lagrangeUnion T 2 hT

theorem adjoin_coordinates_eq_of_tag
    (ξ : Fin (M + 1) → L) (c : k) (hξ : ξ 0 = algebraMap k L c) :
    adjoin k (Set.range ξ) = adjoin k (Set.range (ξ ∘ Fin.succ)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [hξ]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨j.succ, rfl⟩

/-- The extra vanishing-ideal conclusion is needed to apply the archive's `Count`. -/
theorem lagrangeUnion_specialization_factors [CharZero k]
    (T : Fin q → Set (MvPolynomial (Fin M) k)) (ξ : Fin (M + 1) → L)
    (hξ : ∀ P, (∀ y ∈ union T, eval y P = 0) → aeval ξ P = 0) :
    ∃! i : Fin q,
      ξ 0 = algebraMap k L (i.val : k) ∧
      (∀ A ∈ T i, aeval (ξ ∘ Fin.succ) A = 0) ∧
      (∀ P, (∀ x ∈ chart T i, eval x P = 0) → aeval (ξ ∘ Fin.succ) P = 0) ∧
      adjoin k (Set.range ξ) = adjoin k (Set.range (ξ ∘ Fin.succ)) := by
  classical
  have hfamily (P : MvPolynomial (Fin (M + 1)) k) (hP : P ∈ family T) :
      aeval ξ P = 0 := by
    apply hξ P
    intro y hy
    rw [union_eq_zeroSet T] at hy
    exact hy P hP
  obtain ⟨i, hi⟩ := (aeval_selector_eq_zero_iff ξ).1
    (hfamily _ (Or.inl rfl))
  have hchart : ∀ P, (∀ x ∈ chart T i, eval x P = 0) →
      aeval (ξ ∘ Fin.succ) P = 0 := by
    intro P hP
    have hselected : aeval ξ (basisPolynomial M i * lift P) = 0 := by
      apply hξ
      rintro y ⟨j, hj, hx⟩
      change aeval y (basisPolynomial M i * lift P) = 0
      rw [map_mul, aeval_basisPolynomial_at y i j hj, aeval_lift]
      by_cases hij : i = j
      · subst j
        simp only [↓reduceIte, one_mul]
        exact hP _ hx
      · simp only [hij, ↓reduceIte, zero_mul]
    rw [map_mul, aeval_basisPolynomial_at ξ i i hi] at hselected
    simp only [↓reduceIte, one_mul, aeval_lift] at hselected
    exact hselected
  refine ⟨i, ⟨hi, ?_, hchart, adjoin_coordinates_eq_of_tag ξ (i.val : k) hi⟩, ?_⟩
  · intro A hA
    exact hchart A (fun x hx => hx A hA)
  · intro j hj
    apply tag_injective (k := k)
    apply (algebraMap k L).injective
    exact hj.1.symm.trans hi

/-- One invocation of `Count` bounds the full tagged union. -/
theorem lagrangeUnion_points_encard_le
    [IsAlgClosed k] [CharZero k]
    (hStatement : UniformBombieriLang.Statement)
    (T : Fin q → Set (MvPolynomial (Fin M) k)) (d σ : ℕ)
    (hT : ∀ i A, A ∈ T i → A.totalDegree ≤ d)
    (hdim : M + 1 ≤ σ) (hweight : max q (q - 1 + d) ≤ σ)
    (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k)
    (hK : Module.rank (adjoin ℚ t) K ≤ σ)
    (hcharts : ∀ (i : Fin q) (L : Type) [Field L] [Algebra k L]
      (ξ : Fin M → L),
      (∀ P, (∀ x ∈ chart T i, eval x P = 0) → aeval ξ P = 0) →
      UniformBombieriLang.BirationalTypes.GeneralType k (adjoin k (Set.range ξ))) :
    (UniformBombieriLang.UniformBounds.GeneralPosition.points
      (K : Set k) (union T)).encard ≤ ack 23 (σ + 1) := by
  obtain ⟨V, hV, hXV⟩ := cutOutInWeight_lagrangeUnion T d hT
  have hcut : UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight
      σ (union T) := ⟨V, fun P hP => (hV P hP).trans hweight, hXV⟩
  apply hStatement.2.2 k σ (M + 1) hdim t ht K hK (union T) hcut
  intro L _ _ ξ hξ
  obtain ⟨i, hi, _⟩ := lagrangeUnion_specialization_factors T ξ hξ
  rw [hi.2.2.2]
  exact hcharts i L (ξ ∘ Fin.succ) hi.2.2.1

theorem quadrics_weight_budget (q g b : ℕ)
    (hqg : q + 1 ≤ 5 * g - 4) (hgb : g ≤ b) :
    q + 1 ≤ 5 * b := by
  omega

end LagrangeUnion

namespace LagrangeUnion

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {q M : ℕ}

/-- The selector construction and Ackermann comparison combined at the budget `5 * b`. -/
theorem lagrangeUnion_points_encard_le_degreeBound
    (hStatement : UniformBombieriLang.Statement)
    (T : Fin q → Set (MvPolynomial (Fin M) k)) (b : ℕ)
    (hb : 2 ≤ b) (hq : 2 ≤ q)
    (hT : ∀ i A, A ∈ T i → A.totalDegree ≤ 2)
    (hdim : M + 1 ≤ 5 * b) (hweight : q + 1 ≤ 5 * b)
    (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (hK : Module.rank (IntermediateField.adjoin ℚ t) K ≤ 5 * b)
    (hcharts : ∀ (i : Fin q) (L : Type) [Field L] [Algebra k L]
      (ξ : Fin M → L),
      (∀ P, (∀ x ∈ chart T i, MvPolynomial.eval x P = 0) →
        MvPolynomial.aeval ξ P = 0) →
      UniformBombieriLang.BirationalTypes.GeneralType k
        (IntermediateField.adjoin k (Set.range ξ))) :
    (UniformBombieriLang.UniformBounds.GeneralPosition.points
      (K : Set k) (union T)).encard ≤
        UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  have hbudget : max q (q - 1 + 2) ≤ 5 * b := by omega
  have hcount := lagrangeUnion_points_encard_le hStatement T 2 (5 * b)
    hT hdim hbudget t ht K (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hK) hcharts
  apply hcount.trans
  exact_mod_cast ack_23_le_uniformMordellCount_degreeBound b hb

end LagrangeUnion

open BombieriLangHeights.Arithmetic

/-- The explicit parameter used to shrink an entire curve into one disc. -/
def shortDiscParameter (ε : ℝ) : ℝ := ε / (2 * ε + 4)

theorem shortDiscParameter_bounds (ε : ℝ) (hε : 0 < ε) :
    0 < shortDiscParameter ε ∧ shortDiscParameter ε < 1 / 2 ∧
      Real.log ((1 + shortDiscParameter ε) / (1 - shortDiscParameter ε)) < ε := by
  let t : ℝ := shortDiscParameter ε
  change 0 < t ∧ t < 1 / 2 ∧ Real.log ((1 + t) / (1 - t)) < ε
  have hden : 0 < 2 * ε + 4 := by linarith
  have ht : 0 < t := div_pos hε hden
  have ht_half : t < 1 / 2 := by
    change ε / (2 * ε + 4) < 1 / 2
    exact (div_lt_iff₀ hden).2 (by linarith)
  have hmul : t * (2 * ε + 4) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hden)
  have hsub : 0 < 1 - t := by linarith
  have harg : 0 < (1 + t) / (1 - t) := div_pos (by linarith) hsub
  have hratio : (1 + t) / (1 - t) < ε + 1 := by
    apply (div_lt_iff₀ hsub).2
    nlinarith
  refine ⟨ht, ht_half, ?_⟩
  exact lt_of_le_of_lt (Real.log_le_sub_one_of_pos harg) (by linarith)

/-- One step of the archive's actual `Chain`, with arbitrarily small length. -/
theorem entireCurve_shortDisc_chain {N : ℕ} {S : Set (Hyperbolic.Space N)}
    (f : ℂ → Hyperbolic.Space N) (hf : Differentiable ℂ f)
    (hS : ∀ z, f z ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ L < ε, Hyperbolic.Chain S L (f 0) (f 1) := by
  let t : ℝ := shortDiscParameter ε
  obtain ⟨ht, ht_half, hlog⟩ := shortDiscParameter_bounds ε hε
  change 0 < t at ht
  change t < 1 / 2 at ht_half
  change Real.log ((1 + t) / (1 - t)) < ε at hlog
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  have hnorm : ‖(t : ℂ)‖ = t := by
    calc
      ‖(t : ℂ)‖ = |t| := Complex.norm_real t
      _ = t := abs_of_pos ht
  have hdisc : Differentiable ℂ (fun z : ℂ => f (z / (t : ℂ))) :=
    hf.comp (differentiable_id.div_const (t : ℂ))
  have hstart : Hyperbolic.Chain S 0 (f 0) (f ((0 : ℂ) / (t : ℂ))) := by
    simpa using (Hyperbolic.Chain.refl (S := S) (f 0) (1 : ℂ) one_ne_zero)
  have hchain := Hyperbolic.Chain.step (S := S) 0 (f 0)
    (fun z : ℂ => f (z / (t : ℂ))) (t : ℂ) (1 : ℂ)
    hdisc.differentiableOn (by intro z _; exact hS (z / (t : ℂ)))
    (by rw [hnorm]; linarith) one_ne_zero hstart
  refine ⟨Real.log ((1 + t) / (1 - t)), hlog, ?_⟩
  simpa only [zero_add, one_smul, div_self htC, hnorm] using hchain

/-- A nonradial entire curve contradicts the archive's `HyperbolicModulo`. -/
theorem not_hyperbolicModulo_of_entire_curve {N : ℕ}
    {S Δ : Set (Hyperbolic.Space N)} (f : ℂ → Hyperbolic.Space N)
    (hf : Differentiable ℂ f) (hS : ∀ z, f z ∈ S) (hnotΔ : f 0 ∉ Δ)
    (hnonradial : ∀ c : ℂ, f 1 ≠ c • f 0) :
    ¬ Hyperbolic.HyperbolicModulo S Δ := by
  intro h
  rcases h (f 0) (hS 0) (f 1) (hS 1)
      (fun ε hε => entireCurve_shortDisc_chain f hf hS ε hε) with hrad | hexc
  · obtain ⟨c, hc⟩ := hrad
    exact hnonradial c hc
  · exact hnotΔ hexc.1

/-- `![1,z]` lies in the actual cone with no equations and boundary `y₀`. -/
theorem nonradialCurve_mem_brody_cone (z : ℂ) :
    (![1, z] : Hyperbolic.Space 2) ∈
      Brody.cone (M := 1) (0 : ℂ)
        (Fin.elim0 : Fin 0 → MvPolynomial (Option (Fin 2)) ℤ)
        (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2))) := by
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · intro h
    have hzero := congrFun h (0 : Fin 2)
    norm_num at hzero
  · intro i
    exact Fin.elim0 i
  · simp only [Brody.value, MvPolynomial.aeval_X]
    exact one_ne_zero

/-- Concrete negative witness, bound directly to `Brody.cone`. -/
theorem brody_nonradial_cone_not_hyperbolic :
    ¬ Hyperbolic.HyperbolicModulo
      (Brody.cone (M := 1) (0 : ℂ)
        (Fin.elim0 : Fin 0 → MvPolynomial (Option (Fin 2)) ℤ)
        (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2)))) ∅ := by
  refine not_hyperbolicModulo_of_entire_curve
    (fun z : ℂ => (![1, z] : Hyperbolic.Space 2)) ?_
    nonradialCurve_mem_brody_cone (by simp) ?_
  · apply differentiable_pi.2
    intro i
    fin_cases i
    · exact differentiable_const 1
    · exact differentiable_id
  · intro c hc
    have hcoord := congrFun hc (1 : Fin 2)
    simp at hcoord

/-- An exact description of the radial cone in the same archive. -/
theorem mem_brody_radial_cone_iff (y : Hyperbolic.Space 2) :
    y ∈ Brody.cone (M := 1) (0 : ℂ)
      (fun _ : Fin 1 => MvPolynomial.X (some (1 : Fin 2)))
      (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2))) ↔
      y 0 ≠ 0 ∧ y 1 = 0 := by
  constructor
  · intro hy
    constructor
    · obtain ⟨_, hj⟩ := hy.2.2
      simpa only [Brody.value, MvPolynomial.aeval_X, Option.elim_some] using hj
    · simpa only [Brody.value, MvPolynomial.aeval_X, Option.elim_some] using hy.2.1 0
  · rintro ⟨hy0, hy1⟩
    refine ⟨?_, ?_, ⟨0, ?_⟩⟩
    · intro hy
      exact hy0 (congrFun hy (0 : Fin 2))
    · intro _
      simpa only [Brody.value, MvPolynomial.aeval_X, Option.elim_some] using hy1
    · simpa only [Brody.value, MvPolynomial.aeval_X, Option.elim_some] using hy0

theorem brody_radial_cone_points_proportional
    (p q : Hyperbolic.Space 2)
    (hp : p ∈ Brody.cone (M := 1) (0 : ℂ)
      (fun _ : Fin 1 => MvPolynomial.X (some (1 : Fin 2)))
      (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2))))
    (hq : q ∈ Brody.cone (M := 1) (0 : ℂ)
      (fun _ : Fin 1 => MvPolynomial.X (some (1 : Fin 2)))
      (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2)))) :
    ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  obtain ⟨hp0, hp1⟩ := (mem_brody_radial_cone_iff p).1 hp
  obtain ⟨hq0, hq1⟩ := (mem_brody_radial_cone_iff q).1 hq
  refine ⟨q 0 / p 0, div_ne_zero hq0 hp0, ?_⟩
  funext i
  fin_cases i
  · change q 0 = (q 0 / p 0) * p 0
    exact (div_mul_cancel₀ (q 0) hp0).symm
  · change q 1 = (q 0 / p 0) * p 1
    rw [hq1, hp1, mul_zero]

/-- Concrete positive witness: the entire cone is one projective point. -/
theorem brody_radial_cone_hyperbolic :
    Hyperbolic.HyperbolicModulo
      (Brody.cone (M := 1) (0 : ℂ)
        (fun _ : Fin 1 => MvPolynomial.X (some (1 : Fin 2)))
        (fun _ : Fin 1 => MvPolynomial.X (some (0 : Fin 2)))) ∅ := by
  intro p hp q hq _
  obtain ⟨c, _, hc⟩ := brody_radial_cone_points_proportional p q hp hq
  exact Or.inl ⟨c, hc⟩

namespace Pade

abbrev Bivariate := MvPolynomial (Fin 2) ℚ

def diag (P : Bivariate) : Polynomial ℚ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.X] P

private theorem natDegree_finset_sum_le {ι : Type} (s : Finset ι)
    (F : ι → Polynomial ℚ) (B : ℕ)
    (h : ∀ i ∈ s, (F i).natDegree ≤ B) :
    (∑ i ∈ s, F i).natDegree ≤ B := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      apply le_trans (Polynomial.natDegree_add_le _ _)
      apply max_le
      · exact h a (Finset.mem_insert_self a s)
      · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem monomial_diagonal (s : Fin 2 →₀ ℕ) (c : ℚ) :
    diag (MvPolynomial.monomial s c) =
      Polynomial.C c * Polynomial.X ^ (s 0 + s 1) := by
  classical
  rw [diag, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  · simp [Fin.prod_univ_two, pow_add]
  · intro _; simp

private theorem exponent_le_degreeOf (P : Bivariate)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ P.support) (i : Fin 2) :
    s i ≤ P.degreeOf i :=
  MvPolynomial.le_degreeOf_of_mem_support i hs

theorem diagonal_natDegree_le (P : Bivariate) :
    (diag P).natDegree ≤ P.degreeOf 0 + P.degreeOf 1 := by
  classical
  have hexpand : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := by
    exact MvPolynomial.as_sum P
  have hmap : diag P = ∑ s ∈ P.support, diag (MvPolynomial.monomial s (P.coeff s)) := by
    calc
      diag P = diag (∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s)) :=
        congrArg diag hexpand
      _ = ∑ s ∈ P.support, diag (MvPolynomial.monomial s (P.coeff s)) := by
        simp only [diag, map_sum]
  rw [hmap]
  apply natDegree_finset_sum_le
  intro s hs
  rw [monomial_diagonal]
  calc
    (Polynomial.C (P.coeff s) * Polynomial.X ^ (s 0 + s 1)).natDegree ≤
        (Polynomial.C (P.coeff s)).natDegree +
          (Polynomial.X ^ (s 0 + s 1) : Polynomial ℚ).natDegree :=
      Polynomial.natDegree_mul_le
    _ = s 0 + s 1 := by simp
    _ ≤ P.degreeOf 0 + P.degreeOf 1 :=
      Nat.add_le_add (exponent_le_degreeOf P s hs 0) (exponent_le_degreeOf P s hs 1)

theorem diagonal_cubic_floor (f : Polynomial ℚ) (hf : f.natDegree = 3)
    (P : Bivariate) (h : ℕ) (hne : diag P ≠ 0) (hdiv : f ^ h ∣ diag P) :
    3 * h ≤ P.degreeOf 0 + P.degreeOf 1 := by
  calc
    3 * h = (f ^ h).natDegree := by
      rw [Polynomial.natDegree_pow, hf]
      omega
    _ ≤ (diag P).natDegree := Polynomial.natDegree_le_of_dvd hdiv hne
    _ ≤ P.degreeOf 0 + P.degreeOf 1 := diagonal_natDegree_le P

private theorem degreeOf_mul_le (i : Fin 2) (P Q : Bivariate) :
    (P * Q).degreeOf i ≤ P.degreeOf i + Q.degreeOf i :=
  MvPolynomial.degreeOf_mul_le i P Q

private theorem degreeOf_sub_le (i : Fin 2) (P Q : Bivariate) :
    (P - Q).degreeOf i ≤ max (P.degreeOf i) (Q.degreeOf i) :=
  MvPolynomial.degreeOf_sub_le i P Q

private theorem degreeOf_pow_le (i : Fin 2) (P : Bivariate) (n : ℕ) :
    (P ^ n).degreeOf i ≤ n * P.degreeOf i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        (P ^ n * P).degreeOf i ≤ (P ^ n).degreeOf i + P.degreeOf i :=
          degreeOf_mul_le i (P ^ n) P
        _ ≤ n * P.degreeOf i + P.degreeOf i := Nat.add_le_add_right ih _
        _ = (n + 1) * P.degreeOf i := by ring

def cubic : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2

def tightPolynomial (h : ℕ) : Bivariate :=
  (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2) ^ h

theorem cubic_natDegree : cubic.natDegree = 3 := by
  unfold cubic
  apply Nat.le_antisymm
  · calc
      (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ).natDegree ≤
          max (Polynomial.X ^ 3 : Polynomial ℚ).natDegree
            (Polynomial.C 2 : Polynomial ℚ).natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ = 3 := by simp
  · apply Polynomial.le_natDegree_of_ne_zero
    norm_num

theorem tight_diagonal (h : ℕ) : diag (tightPolynomial h) = cubic ^ h := by
  simp [diag, tightPolynomial, cubic]

theorem tight_diagonal_ne_zero (h : ℕ) : diag (tightPolynomial h) ≠ 0 := by
  rw [tight_diagonal]
  apply pow_ne_zero
  intro hz
  have hd := cubic_natDegree
  rw [hz, Polynomial.natDegree_zero] at hd
  omega

theorem tight_diagonal_dvd (h : ℕ) : cubic ^ h ∣ diag (tightPolynomial h) := by
  simpa only [tight_diagonal] using (dvd_rfl : cubic ^ h ∣ cubic ^ h)

private theorem tight_base_degree_zero :
    (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2 : Bivariate).degreeOf 0 ≤ 3 := by
  calc
    (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2 : Bivariate).degreeOf 0 ≤
        max ((MvPolynomial.X 0 ^ 3 : Bivariate).degreeOf 0)
          ((MvPolynomial.C 2 : Bivariate).degreeOf 0) :=
      degreeOf_sub_le 0 _ _
    _ ≤ max (3 * (MvPolynomial.X 0 : Bivariate).degreeOf 0) 0 := by
      apply max_le_max
      · exact degreeOf_pow_le 0 _ 3
      · simp
    _ = 3 := by simp

private theorem tight_base_degree_one :
    (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2 : Bivariate).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2 : Bivariate).degreeOf 1 ≤
        max ((MvPolynomial.X 0 ^ 3 : Bivariate).degreeOf 1)
          ((MvPolynomial.C 2 : Bivariate).degreeOf 1) :=
      degreeOf_sub_le 1 _ _
    _ ≤ max (3 * (MvPolynomial.X 0 : Bivariate).degreeOf 1) 0 := by
      apply max_le_max
      · exact degreeOf_pow_le 1 _ 3
      · simp
    _ = 0 := by simp [MvPolynomial.degreeOf_X]

theorem diagonal_cubic_floor_sharp (h : ℕ) :
    3 * h = (tightPolynomial h).degreeOf 0 + (tightPolynomial h).degreeOf 1 := by
  apply Nat.le_antisymm
  · exact diagonal_cubic_floor cubic cubic_natDegree (tightPolynomial h) h
      (tight_diagonal_ne_zero h) (tight_diagonal_dvd h)
  · have h0 : (tightPolynomial h).degreeOf 0 ≤ h * 3 := by
      exact (degreeOf_pow_le 0 _ h).trans (Nat.mul_le_mul_left h tight_base_degree_zero)
    have h1 : (tightPolynomial h).degreeOf 1 ≤ 0 := by
      have hp := degreeOf_pow_le 1
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.C 2 : Bivariate) h
      unfold tightPolynomial
      simpa only [tight_base_degree_one, Nat.mul_zero] using hp
    omega

def diagonalKernelWitness : Bivariate := MvPolynomial.X 0 - MvPolynomial.X 1

theorem diagonalKernelWitness_diagonal : diag diagonalKernelWitness = 0 := by
  simp [diag, diagonalKernelWitness]

theorem diagonalKernelWitness_ne_zero : diagonalKernelWitness ≠ 0 := by
  intro hzero
  have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) hzero
  norm_num [diagonalKernelWitness] at h

theorem nonzero_diagonal_hypothesis_is_necessary :
    cubic ∣ diag diagonalKernelWitness ∧
      ¬ 3 ≤ diagonalKernelWitness.degreeOf 0 + diagonalKernelWitness.degreeOf 1 := by
  constructor
  · rw [diagonalKernelWitness_diagonal]
    exact dvd_zero cubic
  · have h0 : diagonalKernelWitness.degreeOf 0 ≤ 1 := by
      simpa [diagonalKernelWitness, MvPolynomial.degreeOf_X] using
        degreeOf_sub_le 0 (MvPolynomial.X 0) (MvPolynomial.X 1)
    have h1 : diagonalKernelWitness.degreeOf 1 ≤ 1 := by
      simpa [diagonalKernelWitness, MvPolynomial.degreeOf_X] using
        degreeOf_sub_le 1 (MvPolynomial.X 0) (MvPolynomial.X 1)
    omega

end Pade

namespace Fermat

open NumberField IsDedekindDomain

private theorem real_pow_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)

theorem effectiveMordellSharp_cubic_specialization
    (hM : EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell)
    (K : Type) [Field K] [NumberField K]
    (i : K →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ)
    (hdeg : G.totalDegree ≤ 3)
    (hlarge : EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight
      (MvPolynomial.map i G))
    (hcoeff : ∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H)
    (P : Fin 2 → K) (hP : MvPolynomial.eval P G = 0) (j : Fin 2) :
    EffectiveMordellSharp.AbcStatement.absoluteLogHeight (P j) ≤
      (3 : ℝ) ^ (2 ^ 420) *
        (H + EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm K) := by
  exact hM 3 K i G H hdeg hlarge hcoeff P hP j

theorem effectiveMordellSharp_siegel_cubic_specialization
    (hS : EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel)
    (g n : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hdeg : G.totalDegree ≤ 3)
    (htype : EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'
      (MvPolynomial.map i G) g n)
    (hhyperbolic : 2 < 2 * g + n)
    (hcoeff : ∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H)
    (P : Fin 2 → K) (hP : MvPolynomial.eval P G = 0)
    (hintegral : ∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) (j : Fin 2) :
    EffectiveMordellSharp.AbcStatement.absoluteLogHeight (P j) ≤
      (3 : ℝ) ^ (2 ^ 420) *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K +
          EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm K) := by
  exact hS 3 g n K i G H S hdeg htype hhyperbolic hcoeff P hP hintegral j

theorem slope_gt_base (m : ℤ) (n : ℕ) (hm : 3 ≤ m) :
    (3 : ℝ) ^ n < ((m : ℝ) - 1) * (m : ℝ) ^ n := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) ^ n := pow_pos (by linarith) n
  have hpow : (3 : ℝ) ^ n ≤ (m : ℝ) ^ n :=
    real_pow_le 3 (m : ℝ) (by norm_num) hmR n
  have hm1 : (1 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hm1 hpos
  exact hpow.trans_lt (by simpa only [one_mul] using hmul)

theorem slope_gt_four (m : ℤ) (n : ℕ) (hm : 4 ≤ m) :
    (4 : ℝ) ^ n < ((m : ℝ) - 1) * (m : ℝ) ^ n := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) ^ n := pow_pos (by linarith) n
  have hpow : (4 : ℝ) ^ n ≤ (m : ℝ) ^ n :=
    real_pow_le 4 (m : ℝ) (by norm_num) hmR n
  have hm1 : (1 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hm1 hpos
  exact hpow.trans_lt (by simpa only [one_mul] using hmul)

theorem fermat_cover_slope_worsens (m : ℤ) (hm : 4 ≤ m) :
    (3 : ℝ) ^ (2 ^ 420) < ((m : ℝ) - 1) * (m : ℝ) ^ (2 ^ 420) ∧
      (4 : ℝ) ^ (2 ^ 420) < ((m : ℝ) - 1) * (m : ℝ) ^ (2 ^ 420) := by
  exact ⟨slope_gt_base m (2 ^ 420) (by omega), slope_gt_four m (2 ^ 420) hm⟩

theorem cubic_cover_slope_worsens :
    (3 : ℝ) ^ (2 ^ 420) < 2 * (3 : ℝ) ^ (2 ^ 420) := by
  have hp : 0 < (3 : ℝ) ^ (2 ^ 420) := pow_pos (by norm_num) _
  exact lt_mul_of_one_lt_left hp (by norm_num)

end Fermat

end Wave6R9

#print axioms Wave6R9.regular_zero
#print axioms Wave6R9.zero_not_a_generalType_witness
#print axioms Wave6R9.baseField_empty_transcendenceBasis
#print axioms Wave6R9.generalType_baseField
#print axioms Wave6R9.generalType_of_transcendental_regular_pair
#print axioms Wave6R9.generalType_of_regular_differential_ratio
#print axioms Wave6R9.generalType_and_regular_zero_baseField
#print axioms Wave6R9.ack_23_le_uniformMordellCount_degreeBound
#print axioms Wave6R9.LagrangeUnion.selector_totalDegree_le
#print axioms Wave6R9.LagrangeUnion.basisPolynomial_totalDegree_le
#print axioms Wave6R9.LagrangeUnion.aeval_selector_eq_zero_iff
#print axioms Wave6R9.LagrangeUnion.aeval_basisPolynomial_at
#print axioms Wave6R9.LagrangeUnion.aeval_lift
#print axioms Wave6R9.LagrangeUnion.union_eq_zeroSet
#print axioms Wave6R9.LagrangeUnion.cutOutInWeight_lagrangeUnion
#print axioms Wave6R9.LagrangeUnion.cutOutInWeight_lagrangeUnion_quadrics
#print axioms Wave6R9.LagrangeUnion.adjoin_coordinates_eq_of_tag
#print axioms Wave6R9.LagrangeUnion.lagrangeUnion_specialization_factors
#print axioms Wave6R9.LagrangeUnion.lagrangeUnion_points_encard_le
#print axioms Wave6R9.LagrangeUnion.quadrics_weight_budget
#print axioms Wave6R9.LagrangeUnion.lagrangeUnion_points_encard_le_degreeBound
#print axioms Wave6R9.shortDiscParameter_bounds
#print axioms Wave6R9.entireCurve_shortDisc_chain
#print axioms Wave6R9.not_hyperbolicModulo_of_entire_curve
#print axioms Wave6R9.nonradialCurve_mem_brody_cone
#print axioms Wave6R9.brody_nonradial_cone_not_hyperbolic
#print axioms Wave6R9.mem_brody_radial_cone_iff
#print axioms Wave6R9.brody_radial_cone_points_proportional
#print axioms Wave6R9.brody_radial_cone_hyperbolic
#print axioms Wave6R9.Pade.diagonal_natDegree_le
#print axioms Wave6R9.Pade.diagonal_cubic_floor
#print axioms Wave6R9.Pade.cubic_natDegree
#print axioms Wave6R9.Pade.tight_diagonal
#print axioms Wave6R9.Pade.tight_diagonal_ne_zero
#print axioms Wave6R9.Pade.tight_diagonal_dvd
#print axioms Wave6R9.Pade.diagonal_cubic_floor_sharp
#print axioms Wave6R9.Pade.diagonalKernelWitness_diagonal
#print axioms Wave6R9.Pade.diagonalKernelWitness_ne_zero
#print axioms Wave6R9.Pade.nonzero_diagonal_hypothesis_is_necessary
#print axioms Wave6R9.Fermat.effectiveMordellSharp_cubic_specialization
#print axioms Wave6R9.Fermat.effectiveMordellSharp_siegel_cubic_specialization
#print axioms Wave6R9.Fermat.slope_gt_base
#print axioms Wave6R9.Fermat.slope_gt_four
#print axioms Wave6R9.Fermat.fermat_cover_slope_worsens
#print axioms Wave6R9.Fermat.cubic_cover_slope_worsens
