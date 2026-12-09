import Mathlib

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-!
Stage-B Wave 4L-c3 / Formalization Bundle 7.
Target: Lean 4.34.1 and Mathlib d13f23b7.

Prepared entirely offline; this file has not been kernel-checked in the
preparation environment.  The target harness must elaborate and check it.

Layer 2 is explicit for every main theorem.  The common star-order,
unipotent, and non-normal S3 examples give concrete simultaneous witnesses.
Each main theorem also has declarations ending in
`exists_nontrivial_satisfier` and `exists_counterexample_without_key_hyp`.
For unconditional statements, negative controls perturb a coefficient or
remove a displayed term; they do not assert a nonexistent counterexample
to the unmodified theorem.  Witness declarations are the terminal Layer-2
certificates, not further hypotheses requiring an infinite witness regress.

The effective quotient has dimension one in the non-normal S3 example.
An explicit alternating detector descends to a linear equivalence with ℂ;
the representative formulas give the sign rule for both generators.
All main theorems and Layer-2 certificates are audited by commands below.
-/

noncomputable section

namespace Wave14

open scoped BigOperators

/-! Part A.  The divisibility equivalence itself does not need positivity.
Positivity is used precisely for the existence of a positive denominator. -/

def starOrder {k : ℕ} (u : Fin k → ℕ) : Subring (Fin (k + 1) → ℤ) where
  carrier := {x | ∀ i : Fin k, (u i : ℤ) ∣ x i.succ - x 0}
  zero_mem' := by
    intro i
    simp
  one_mem' := by
    intro i
    simp
  add_mem' := by
    intro x y hx hy i
    change (u i : ℤ) ∣ (x i.succ + y i.succ) - (x 0 + y 0)
    convert dvd_add (hx i) (hy i) using 1 <;> ring
  neg_mem' := by
    intro x hx i
    change (u i : ℤ) ∣ -x i.succ - -x 0
    convert dvd_neg.mpr (hx i) using 1 <;> ring
  mul_mem' := by
    intro x y hx hy i
    change (u i : ℤ) ∣ x i.succ * y i.succ - x 0 * y 0
    have h₁ := dvd_mul_of_dvd_left (hx i) (y i.succ)
    have h₂ := dvd_mul_of_dvd_right (hy i) (x 0)
    convert dvd_add h₁ h₂ using 1 <;> ring

def e₀ (k : ℕ) : Fin (k + 1) → ℤ :=
  fun j => if j = 0 then 1 else 0

theorem starOrder_idempotent_denom_iff {k : ℕ} (u : Fin k → ℕ) (d : ℕ) :
    (fun j => (d : ℤ) * e₀ k j) ∈ starOrder u ↔
      Finset.univ.lcm u ∣ d := by
  change (∀ i : Fin k,
    (u i : ℤ) ∣ (d : ℤ) * e₀ k i.succ - (d : ℤ) * e₀ k 0) ↔ _
  constructor
  · intro h
    apply Finset.lcm_dvd_iff.mpr
    intro i _
    have hz : (u i : ℤ) ∣ -(d : ℤ) := by
      simpa [e₀] using h i
    have hp : (u i : ℤ) ∣ (d : ℤ) := dvd_neg.mp hz
    exact_mod_cast hp
  · intro h i
    have hn : u i ∣ d :=
      (Finset.lcm_dvd_iff.mp h) i (Finset.mem_univ i)
    have hz : (u i : ℤ) ∣ (d : ℤ) := by
      exact_mod_cast hn
    simpa [e₀] using dvd_neg.mpr hz

theorem starOrder_least_denom_eq_lcm {k : ℕ} (u : Fin k → ℕ)
    (hu : ∀ i, 0 < u i) :
    0 < Finset.univ.lcm u ∧
    (fun j => ((Finset.univ.lcm u : ℕ) : ℤ) * e₀ k j) ∈ starOrder u ∧
    ∀ d : ℕ, 0 < d → d • e₀ k ∈ starOrder u → Finset.univ.lcm u ≤ d := by
  have hPpos : 0 < ∏ i, u i := by
    exact Finset.prod_pos (fun i _ => hu i)
  have hLP : Finset.univ.lcm u ∣ ∏ i, u i := by
    apply Finset.lcm_dvd_iff.mpr
    intro i _
    exact Finset.dvd_prod_of_mem u (Finset.mem_univ i)
  have hLpos : 0 < Finset.univ.lcm u := by
    by_contra hnot
    have hzero : Finset.univ.lcm u = 0 := Nat.eq_zero_of_not_pos hnot
    have hpzero : (∏ i, u i) = 0 := by
      simpa [hzero] using hLP
    omega
  refine ⟨hLpos, (starOrder_idempotent_denom_iff u _).mpr (dvd_refl _), ?_⟩
  intro d hd hm
  have hs : d • e₀ k = fun j => (d : ℤ) * e₀ k j := by
    ext j
    simp only [Pi.smul_apply, nsmul_eq_mul]
  rw [hs] at hm
  exact Nat.le_of_dvd hd ((starOrder_idempotent_denom_iff u d).mp hm)

/-- The same explicit object witnesses both main statements in Part A. -/
theorem starOrder_exists_nontrivial_satisfier :
    let u : Fin 3 → ℕ := ![2, 3, 5]
    (∀ i, 0 < u i) ∧
    Finset.univ.lcm u = 30 ∧
    (30 : ℕ) • e₀ 3 ∈ starOrder u ∧
    (15 : ℕ) • e₀ 3 ∉ starOrder u := by
  dsimp only
  have hL : Finset.univ.lcm (![2, 3, 5] : Fin 3 → ℕ) = 30 := by decide
  have hs (d : ℕ) : d • e₀ 3 = fun j => (d : ℤ) * e₀ 3 j := by
    ext j
    simp only [Pi.smul_apply, nsmul_eq_mul]
  refine ⟨?_, hL, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [hs, starOrder_idempotent_denom_iff, hL]
  · rw [hs, starOrder_idempotent_denom_iff, hL]
    decide

/-- Positivity is essential for the positive-denominator assertion. -/
theorem starOrder_counterexample_without_pos :
    let u : Fin 1 → ℕ := ![0]
    (¬ ∀ i, 0 < u i) ∧
    Finset.univ.lcm u = 0 ∧
    ∀ d : ℕ, 0 < d → d • e₀ 1 ∉ starOrder u := by
  dsimp only
  have hL : Finset.univ.lcm (![0] : Fin 1 → ℕ) = 0 := by decide
  refine ⟨?_, hL, ?_⟩
  · intro h
    have h₀ := h 0
    norm_num at h₀
  · intro d hd hm
    have hs : d • e₀ 1 = fun j => (d : ℤ) * e₀ 1 j := by
      ext j
      simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [hs, starOrder_idempotent_denom_iff, hL] at hm
    have hd₀ : d = 0 := by simpa using hm
    omega

/-- The explicit positive moduli also witness the denominator equivalence. -/
theorem starOrder_idempotent_denom_iff_exists_nontrivial_satisfier :
    Finset.univ.lcm (![2, 3, 5] : Fin 3 → ℕ) = 30 ∧
    (30 : ℕ) • e₀ 3 ∈ starOrder (![2, 3, 5] : Fin 3 → ℕ) ∧
    (15 : ℕ) • e₀ 3 ∉ starOrder (![2, 3, 5] : Fin 3 → ℕ) :=
  starOrder_exists_nontrivial_satisfier.2

/-- A concrete positive-modulus witness for the least denominator. -/
theorem starOrder_least_denom_eq_lcm_exists_nontrivial_satisfier :
    let u : Fin 3 → ℕ := ![2, 3, 5]
    (∀ i, 0 < u i) ∧ Finset.univ.lcm u = 30 ∧
    (30 : ℕ) • e₀ 3 ∈ starOrder u ∧ (15 : ℕ) • e₀ 3 ∉ starOrder u :=
  starOrder_exists_nontrivial_satisfier

theorem starOrder_least_denom_eq_lcm_exists_counterexample_without_key_hyp :
    let u : Fin 1 → ℕ := ![0]
    (¬ ∀ i, 0 < u i) ∧ Finset.univ.lcm u = 0 ∧
    ∀ d : ℕ, 0 < d → d • e₀ 1 ∉ starOrder u :=
  starOrder_counterexample_without_pos

/-- The equivalence is unconditional in u.  Its negative control perturbs
    the coefficient of the central vector from one to two: the denominator
    becomes one for u = [2], although the prescribed LCM is two. -/
theorem starOrder_idempotent_denom_iff_exists_counterexample_without_key_hyp :
    (fun j => (1 : ℤ) * (2 * e₀ 1 j)) ∈ starOrder (![2] : Fin 1 → ℕ) ∧
    ¬ Finset.univ.lcm (![2] : Fin 1 → ℕ) ∣ 1 := by
  refine ⟨?_, ?_⟩
  · change ∀ i : Fin 1, ((![2] : Fin 1 → ℕ) i : ℤ) ∣
      (1 : ℤ) * (2 * e₀ 1 i.succ) - (1 : ℤ) * (2 * e₀ 1 0)
    intro i
    fin_cases i
    norm_num [e₀]
  · have hL : Finset.univ.lcm (![2] : Fin 1 → ℕ) = 2 := by decide
    rw [hL]
    norm_num

/-! Part B: a fixed-vector norm floor and the strict unipotent obstruction. -/


def unipotentJ : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 1], ![0, 1]]

def symmetricMetric (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a, b], ![b, c]]

theorem fixed_vector_norm_ge_one
    {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (α : ℝ)
    (hα : 0 ≤ α)
    (hv : A.mulVec v = v)
    (hGpos : 0 < dotProduct v (G.mulVec v))
    (hcontract : dotProduct (A.mulVec v) (G.mulVec (A.mulVec v)) ≤
      α ^ 2 * dotProduct v (G.mulVec v)) :
    1 ≤ α := by
  rw [hv] at hcontract
  have hsq : (1 : ℝ) ≤ α ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hcontract) hGpos
  by_contra h
  have hlt : α < 1 := lt_of_not_ge h
  have hp : 0 < (1 - α) * (1 + α) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/- The determinant premise records the requested positive-definite metric.
   The construction itself needs only the strictly positive leading entry. -/
theorem unipotent_2x2_strict_no_contraction
    (a b c : ℝ) (ha : 0 < a) (_hdet : 0 < a * c - b ^ 2) :
    ∃ w : Fin 2 → ℝ,
      dotProduct w ((symmetricMetric a b c).mulVec w) <
        dotProduct (unipotentJ.mulVec w)
          ((symmetricMetric a b c).mulVec (unipotentJ.mulVec w)) := by
  let x : ℝ := (1 - a - 2 * b) / (2 * a)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hx : 2 * a * x + a + 2 * b = 1 := by
    dsimp [x]
    field_simp [ha0] <;> ring
  refine ⟨![x, 1], ?_⟩
  simp [unipotentJ, symmetricMetric, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  nlinarith [hx]

theorem unipotent_exists_nontrivial_satisfier :
    symmetricMetric 1 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (0 : ℝ) < 1 ∧
    (0 : ℝ) < 1 * 1 - 0 ^ 2 ∧
    (0 : ℝ) ≤ 2 ∧
    unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ) = ![1, 0] ∧
    0 < dotProduct (![1, 0] : Fin 2 → ℝ)
      ((symmetricMetric 1 0 1).mulVec ![1, 0]) ∧
    dotProduct (unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ))
        ((symmetricMetric 1 0 1).mulVec (unipotentJ.mulVec ![1, 0])) ≤
      (2 : ℝ) ^ 2 * dotProduct (![1, 0] : Fin 2 → ℝ)
        ((symmetricMetric 1 0 1).mulVec ![1, 0]) ∧
    dotProduct (![0, 1] : Fin 2 → ℝ)
        ((symmetricMetric 1 0 1).mulVec ![0, 1]) <
      dotProduct (unipotentJ.mulVec (![0, 1] : Fin 2 → ℝ))
        ((symmetricMetric 1 0 1).mulVec (unipotentJ.mulVec ![0, 1])) := by
  have hv : unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ) = ![1, 0] := by
    ext i
    fin_cases i <;>
      norm_num [unipotentJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, hv, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [symmetricMetric, Matrix.one_apply]
  · norm_num [symmetricMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hv]
    norm_num [symmetricMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [unipotentJ, symmetricMetric, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

theorem fixed_vector_norm_ge_one_exists_nontrivial_satisfier :
    (0 : ℝ) ≤ 2 ∧
    unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ) = ![1, 0] ∧
    0 < dotProduct (![1, 0] : Fin 2 → ℝ)
      ((symmetricMetric 1 0 1).mulVec ![1, 0]) ∧
    dotProduct (unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ))
        ((symmetricMetric 1 0 1).mulVec (unipotentJ.mulVec ![1, 0])) ≤
      (2 : ℝ) ^ 2 * dotProduct (![1, 0] : Fin 2 → ℝ)
        ((symmetricMetric 1 0 1).mulVec ![1, 0]) := by
  rcases unipotent_exists_nontrivial_satisfier with
    ⟨_, _, _, hα, hv, hpos, hcontract, _⟩
  exact ⟨hα, hv, hpos, hcontract⟩

/- This separate counterexample is necessary: alpha = 1 in the
   semidefinite example does not refute the fixed-vector floor. -/
theorem fixed_vector_norm_ge_one_exists_counterexample_without_key_hyp :
    (0 : ℝ) ≤ 0 ∧
    unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ) = ![1, 0] ∧
    dotProduct (![1, 0] : Fin 2 → ℝ)
      ((symmetricMetric 0 0 1).mulVec ![1, 0]) = 0 ∧
    dotProduct (unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ))
        ((symmetricMetric 0 0 1).mulVec (unipotentJ.mulVec ![1, 0])) ≤
      (0 : ℝ) ^ 2 * dotProduct (![1, 0] : Fin 2 → ℝ)
        ((symmetricMetric 0 0 1).mulVec ![1, 0]) ∧
    ¬ (1 : ℝ) ≤ 0 := by
  have hv : unipotentJ.mulVec (![1, 0] : Fin 2 → ℝ) = ![1, 0] :=
    fixed_vector_norm_ge_one_exists_nontrivial_satisfier.2.1
  refine ⟨by norm_num, hv, ?_, ?_, by norm_num⟩
  · norm_num [symmetricMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hv]
    norm_num [symmetricMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem unipotent_2x2_strict_no_contraction_exists_nontrivial_satisfier :
    (0 : ℝ) < 1 ∧
    (0 : ℝ) < 1 * 1 - 0 ^ 2 ∧
    dotProduct (![0, 1] : Fin 2 → ℝ)
        ((symmetricMetric 1 0 1).mulVec ![0, 1]) <
      dotProduct (unipotentJ.mulVec (![0, 1] : Fin 2 → ℝ))
        ((symmetricMetric 1 0 1).mulVec (unipotentJ.mulVec ![0, 1])) := by
  norm_num [unipotentJ, symmetricMetric, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

theorem unipotent_counterexample_without_posdef :
    (∀ w : Fin 2 → ℝ,
      dotProduct w ((symmetricMetric 0 0 1).mulVec w) = (w 1) ^ 2) ∧
    (∀ w : Fin 2 → ℝ,
      dotProduct (unipotentJ.mulVec w)
          ((symmetricMetric 0 0 1).mulVec (unipotentJ.mulVec w)) =
        dotProduct w ((symmetricMetric 0 0 1).mulVec w)) ∧
    ¬ (∃ w : Fin 2 → ℝ,
      dotProduct w ((symmetricMetric 0 0 1).mulVec w) <
        dotProduct (unipotentJ.mulVec w)
          ((symmetricMetric 0 0 1).mulVec (unipotentJ.mulVec w))) := by
  have hform : ∀ w : Fin 2 → ℝ,
      dotProduct w ((symmetricMetric 0 0 1).mulVec w) = (w 1) ^ 2 := by
    intro w
    simp [symmetricMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]
  have hpres : ∀ w : Fin 2 → ℝ,
      dotProduct (unipotentJ.mulVec w)
          ((symmetricMetric 0 0 1).mulVec (unipotentJ.mulVec w)) =
        dotProduct w ((symmetricMetric 0 0 1).mulVec w) := by
    intro w
    simp [unipotentJ, symmetricMetric, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  refine ⟨hform, hpres, ?_⟩
  rintro ⟨w, hw⟩
  rw [hpres w] at hw
  exact (lt_irrefl _) hw

theorem unipotent_2x2_strict_no_contraction_exists_counterexample_without_key_hyp :
    ¬ (∃ w : Fin 2 → ℝ,
      dotProduct w ((symmetricMetric 0 0 1).mulVec w) <
        dotProduct (unipotentJ.mulVec w)
          ((symmetricMetric 0 0 1).mulVec (unipotentJ.mulVec w))) :=
  unipotent_counterexample_without_posdef.2.2

/-! Part C: right-invariant functions and the effective quotient. -/

section Compositum

variable {G : Type*} [Group G]

/-- Functions constant on the left cosets `x * S`, equivalently invariant under
right multiplication by the elements of `S`.  No normality is required. -/
def rightInv (S : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ x : G, ∀ s ∈ S, f (x * s) = f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x s hs
    change f (x * s) + g (x * s) = f x + g x
    rw [hf x s hs, hg x s hs]
  smul_mem' := by
    intro a f hf x s hs
    change a * f (x * s) = a * f x
    rw [hf x s hs]

/-- The subgroup fixing a function under right translations. -/
def rightFixer (f : G → ℂ) : Subgroup G where
  carrier := {s | ∀ x, f (x * s) = f x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    calc
      f (x * (a * b)) = f ((x * a) * b) := by rw [mul_assoc]
      _ = f (x * a) := hb (x * a)
      _ = f x := ha x
  inv_mem' := by
    intro a ha x
    have h := ha (x * a⁻¹)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm

theorem rightInv_inf_eq_sup (H J : Subgroup G) :
    rightInv H ⊓ rightInv J = rightInv (H ⊔ J) := by
  ext f
  change ((∀ x s, s ∈ H → f (x * s) = f x) ∧
    (∀ x s, s ∈ J → f (x * s) = f x)) ↔
      (∀ x s, s ∈ H ⊔ J → f (x * s) = f x)
  constructor
  · rintro ⟨hH, hJ⟩
    have hHT : H ≤ rightFixer f := by
      intro s hs x
      exact hH x s hs
    have hJT : J ≤ rightFixer f := by
      intro s hs x
      exact hJ x s hs
    have hsup : H ⊔ J ≤ rightFixer f := sup_le hHT hJT
    intro x s hs
    exact hsup hs x
  · intro h
    exact ⟨fun x s hs => h x s ((le_sup_left : H ≤ H ⊔ J) hs),
      fun x s hs => h x s ((le_sup_right : J ≤ H ⊔ J) hs)⟩

theorem rightInv_sup_le_inf (H J : Subgroup G) :
    rightInv H ⊔ rightInv J ≤ rightInv (H ⊓ J) := by
  refine sup_le ?_ ?_
  · intro f hf x s hs
    exact hf x s hs.1
  · intro f hf x s hs
    exact hf x s hs.2

/-- Explicit descent to left cosets and pullback along the quotient map. -/
def rightInvEquiv (S : Subgroup G) :
    rightInv S ≃ₗ[ℂ] ((G ⧸ S) → ℂ) where
  toFun f := Quotient.lift (fun x => f.1 x) (by
    intro x y hxy
    have hs : x⁻¹ * y ∈ S := QuotientGroup.leftRel_apply.mp hxy
    have h := f.property x (x⁻¹ * y) hs
    simpa only [mul_inv_cancel_left] using h.symm)
  invFun F := ⟨fun x => F (QuotientGroup.mk x), by
    intro x s hs
    apply congrArg F
    symm
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr (by simpa only [inv_mul_cancel_left] using hs)⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv F := by
    funext q
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  map_add' f g := by
    funext q
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  map_smul' a f := by
    funext q
    refine Quotient.inductionOn q ?_
    intro x
    rfl

variable [Fintype G]

theorem rightInv_finrank_eq_index (S : Subgroup G) :
    Module.finrank ℂ (rightInv S) = S.index := by
  classical
  calc
    Module.finrank ℂ (rightInv S) =
        Module.finrank ℂ ((G ⧸ S) → ℂ) := (rightInvEquiv S).finrank_eq
    _ = Fintype.card (G ⧸ S) := by simp
    _ = S.index := by
      simp only [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- The effective quotient is formed inside the intersection-invariant space. -/
abbrev EffectiveQuotient (H J : Subgroup G) :=
  (rightInv (H ⊓ J)) ⧸
    ((rightInv H ⊔ rightInv J).comap (rightInv (H ⊓ J)).subtype)

theorem compositum_dim_identity (H J : Subgroup G) :
    Module.finrank ℂ (rightInv (H ⊓ J)) +
        Module.finrank ℂ (rightInv (H ⊔ J)) =
      Module.finrank ℂ (rightInv H) + Module.finrank ℂ (rightInv J) +
        Module.finrank ℂ (EffectiveQuotient H J) := by
  let U := rightInv H ⊔ rightInv J
  let V := rightInv (H ⊓ J)
  have hUV : U ≤ V := rightInv_sup_le_inf H J
  let e : U.comap V.subtype ≃ₗ[ℂ] U :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hUV x.2⟩, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have he := e.finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank (U.comap V.subtype)
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (rightInv H) (rightInv J)
  rw [rightInv_inf_eq_sup H J] at hl
  change Module.finrank ℂ U + Module.finrank ℂ (rightInv (H ⊔ J)) =
    Module.finrank ℂ (rightInv H) + Module.finrank ℂ (rightInv J) at hl
  change Module.finrank ℂ (EffectiveQuotient H J) +
    Module.finrank ℂ (U.comap V.subtype) = Module.finrank ℂ V at hq
  change Module.finrank ℂ V + Module.finrank ℂ (rightInv (H ⊔ J)) = _
  omega

theorem compositum_index_inequality (H J : Subgroup G) :
    H.index + J.index ≤ (H ⊓ J).index + (H ⊔ J).index := by
  have h := compositum_dim_identity H J
  rw [rightInv_finrank_eq_index, rightInv_finrank_eq_index,
    rightInv_finrank_eq_index, rightInv_finrank_eq_index] at h
  omega

end Compositum

abbrev S3 := Equiv.Perm (Fin 3)

def swap01 : S3 := Equiv.swap 0 1
def swap12 : S3 := Equiv.swap 1 2

def twoElementSubgroup (s : S3) (hss : s * s = 1)
    (hinv : s⁻¹ = s) : Subgroup S3 where
  carrier := {g | g = 1 ∨ g = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (by rw [one_mul, hy])
    · exact Or.inr (by rw [mul_one, hx])
    · exact Or.inl (by rw [hx, hy, hss])
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr hinv

def s3H : Subgroup S3 :=
  twoElementSubgroup swap01 (by decide) (by decide)

def s3J : Subgroup S3 :=
  twoElementSubgroup swap12 (by decide) (by decide)

theorem compositum_exists_nontrivial_nonnormal_witness :
    s3H = Subgroup.zpowers swap01 ∧ s3J = Subgroup.zpowers swap12 ∧
    ¬ s3H.Normal ∧ ¬ s3J.Normal ∧
    s3H ⊓ s3J = ⊥ ∧ s3H ⊔ s3J = ⊤ ∧
    s3H.index = 3 ∧ s3J.index = 3 ∧
    (s3H ⊓ s3J).index = 6 ∧ (s3H ⊔ s3J).index = 1 ∧
    Module.finrank ℂ (EffectiveQuotient s3H s3J) = 1 := by
  have hHz : s3H = Subgroup.zpowers swap01 := by
    apply le_antisymm
    · intro g hg
      change g = 1 ∨ g = swap01 at hg
      rcases hg with rfl | rfl
      · exact (Subgroup.zpowers swap01).one_mem
      · exact ⟨(1 : ℤ), by simp⟩
    · intro g hg
      rcases hg with ⟨n, rfl⟩
      exact s3H.zpow_mem (show swap01 ∈ s3H from Or.inr rfl) n
  have hJz : s3J = Subgroup.zpowers swap12 := by
    apply le_antisymm
    · intro g hg
      change g = 1 ∨ g = swap12 at hg
      rcases hg with rfl | rfl
      · exact (Subgroup.zpowers swap12).one_mem
      · exact ⟨(1 : ℤ), by simp⟩
    · intro g hg
      rcases hg with ⟨n, rfl⟩
      exact s3J.zpow_mem (show swap12 ∈ s3J from Or.inr rfl) n
  have hnH : ¬ s3H.Normal := by
    intro hN
    have hc := hN.conj_mem swap01
      (show swap01 ∈ s3H from Or.inr rfl) swap12
    change swap12 * swap01 * swap12⁻¹ = 1 ∨
      swap12 * swap01 * swap12⁻¹ = swap01 at hc
    exact (by decide : ¬ (swap12 * swap01 * swap12⁻¹ = 1 ∨
      swap12 * swap01 * swap12⁻¹ = swap01)) hc
  have hnJ : ¬ s3J.Normal := by
    intro hN
    have hc := hN.conj_mem swap12
      (show swap12 ∈ s3J from Or.inr rfl) swap01
    change swap01 * swap12 * swap01⁻¹ = 1 ∨
      swap01 * swap12 * swap01⁻¹ = swap12 at hc
    exact (by decide : ¬ (swap01 * swap12 * swap01⁻¹ = 1 ∨
      swap01 * swap12 * swap01⁻¹ = swap12)) hc
  have hInf : s3H ⊓ s3J = ⊥ := by
    apply le_antisymm
    · intro p hp
      change p = 1
      have hpH : p = 1 ∨ p = swap01 := hp.1
      have hpJ : p = 1 ∨ p = swap12 := hp.2
      rcases hpH with hpH | hpH
      · exact hpH
      · rcases hpJ with hpJ | hpJ
        · exact hpJ
        · exact False.elim ((by decide : swap01 ≠ swap12)
            (hpH.symm.trans hpJ))
    · exact bot_le
  have henum (p : S3) :
      p = 1 ∨ p = swap01 ∨ p = swap12 ∨
      p = swap01 * swap12 ∨ p = swap12 * swap01 ∨
      p = swap01 * swap12 * swap01 := by
    revert p
    decide
  have hSup : s3H ⊔ s3J = ⊤ := by
    apply top_unique
    intro p _
    have hs : swap01 ∈ s3H ⊔ s3J :=
      (le_sup_left : s3H ≤ s3H ⊔ s3J) (show swap01 ∈ s3H from Or.inr rfl)
    have ht : swap12 ∈ s3H ⊔ s3J :=
      (le_sup_right : s3J ≤ s3H ⊔ s3J) (show swap12 ∈ s3J from Or.inr rfl)
    rcases henum p with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (s3H ⊔ s3J).one_mem
    · exact hs
    · exact ht
    · exact (s3H ⊔ s3J).mul_mem hs ht
    · exact (s3H ⊔ s3J).mul_mem ht hs
    · exact (s3H ⊔ s3J).mul_mem ((s3H ⊔ s3J).mul_mem hs ht) hs
  let eH : s3H ≃ Fin 2 :=
    { toFun := fun h => if (h : S3) = 1 then 0 else 1
      invFun := fun i => if i = 0 then ⟨1, Or.inl rfl⟩
        else ⟨swap01, Or.inr rfl⟩
      left_inv := by
        rintro ⟨h, hh⟩
        change h = 1 ∨ h = swap01 at hh
        rcases hh with rfl | rfl
        · simp
        · simp [show swap01 ≠ 1 by decide]
      right_inv := by
        intro i
        fin_cases i <;> simp [show swap01 ≠ 1 by decide] }
  let eJ : s3J ≃ Fin 2 :=
    { toFun := fun h => if (h : S3) = 1 then 0 else 1
      invFun := fun i => if i = 0 then ⟨1, Or.inl rfl⟩
        else ⟨swap12, Or.inr rfl⟩
      left_inv := by
        rintro ⟨h, hh⟩
        change h = 1 ∨ h = swap12 at hh
        rcases hh with rfl | rfl
        · simp
        · simp [show swap12 ≠ 1 by decide]
      right_inv := by
        intro i
        fin_cases i <;> simp [show swap12 ≠ 1 by decide] }
  have hcardH : Nat.card s3H = 2 := by
    calc
      Nat.card s3H = Nat.card (Fin 2) := Nat.card_congr eH
      _ = 2 := by simp
  have hcardJ : Nat.card s3J = 2 := by
    calc
      Nat.card s3J = Nat.card (Fin 2) := Nat.card_congr eJ
      _ = 2 := by simp
  have hcardG : Nat.card S3 = 6 := by
    norm_num [S3, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hIH : s3H.index = 3 := by
    have hc : s3H.index * Nat.card s3H = Nat.card S3 := by
      first
      | exact s3H.index_mul_card
      | simpa [Nat.mul_comm] using s3H.card_mul_index
    rw [hcardH, hcardG] at hc
    omega
  have hIJ : s3J.index = 3 := by
    have hc : s3J.index * Nat.card s3J = Nat.card S3 := by
      first
      | exact s3J.index_mul_card
      | simpa [Nat.mul_comm] using s3J.card_mul_index
    rw [hcardJ, hcardG] at hc
    omega
  have hi6 : (s3H ⊓ s3J).index = 6 := by
    simpa [hInf] using hcardG
  have hs1 : (s3H ⊔ s3J).index = 1 := by
    simp [hSup]
  have hW : Module.finrank ℂ (EffectiveQuotient s3H s3J) = 1 := by
    have hd := compositum_dim_identity s3H s3J
    simp only [rightInv_finrank_eq_index, hi6, hs1, hIH, hIJ] at hd
    omega
  exact ⟨hHz, hJz, hnH, hnJ, hInf, hSup, hIH, hIJ, hi6, hs1, hW⟩

theorem compositum_counterexample_without_sup :
    ∃ H J : Subgroup S3,
      (H ⊓ J).index < H.index + J.index := by
  refine ⟨⊤, ⊤, ?_⟩
  norm_num

/-! Layer 2 for Part C.  The structural identities have no normality or
generation hypothesis to remove.  Accordingly, their negative controls are
explicit coefficient/term perturbations, as allowed in the specification. -/

theorem rightInv_inf_eq_sup_exists_nontrivial_satisfier :
    rightInv s3H ⊓ rightInv s3J = rightInv (s3H ⊔ s3J) ∧
    Module.finrank ℂ ↥(rightInv s3H ⊓ rightInv s3J) = 1 ∧
    Module.finrank ℂ (rightInv s3H) = 3 ∧
    Module.finrank ℂ (rightInv s3J) = 3 := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨_, _, _, _, _, _, hH, hJ, _, hsup, _⟩
  refine ⟨rightInv_inf_eq_sup _ _, ?_, ?_, ?_⟩
  · rw [rightInv_inf_eq_sup, rightInv_finrank_eq_index]
    exact hsup
  · simpa only [rightInv_finrank_eq_index] using hH
  · simpa only [rightInv_finrank_eq_index] using hJ

/-- Doubling the right-hand dimension breaks the equality `1 = 1`. -/
theorem rightInv_inf_eq_sup_exists_counterexample_without_key_hyp :
    Module.finrank ℂ ↥(rightInv s3H ⊓ rightInv s3J) ≠
      2 * Module.finrank ℂ (rightInv (s3H ⊔ s3J)) := by
  have h := rightInv_inf_eq_sup_exists_nontrivial_satisfier
  have hj : Module.finrank ℂ (rightInv (s3H ⊔ s3J)) = 1 := by
    rw [← h.1]
    exact h.2.1
  rw [h.2.1, hj]
  norm_num

theorem rightInv_sup_le_inf_exists_nontrivial_satisfier :
    rightInv s3H ⊔ rightInv s3J ≤ rightInv (s3H ⊓ s3J) ∧
    Module.finrank ℂ ↥(rightInv s3H ⊔ rightInv s3J) = 5 ∧
    Module.finrank ℂ (rightInv (s3H ⊓ s3J)) = 6 := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨_, _, _, _, _, _, hH, hJ, hinf, _, _⟩
  have hm := rightInv_inf_eq_sup_exists_nontrivial_satisfier.2.1
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (rightInv s3H) (rightInv s3J)
  rw [hm, rightInv_finrank_eq_index, rightInv_finrank_eq_index, hH, hJ] at hs
  refine ⟨rightInv_sup_le_inf _ _, ?_, ?_⟩
  · omega
  · simpa only [rightInv_finrank_eq_index] using hinf

/-- The rank inequality `5 ≤ 6` fails when the left coefficient is doubled. -/
theorem rightInv_sup_le_inf_exists_counterexample_without_key_hyp :
    ¬ (2 * Module.finrank ℂ ↥(rightInv s3H ⊔ rightInv s3J) ≤
      Module.finrank ℂ (rightInv (s3H ⊓ s3J))) := by
  rcases rightInv_sup_le_inf_exists_nontrivial_satisfier with ⟨_, hU, hV⟩
  rw [hU, hV]
  norm_num

theorem rightInv_finrank_eq_index_exists_nontrivial_satisfier :
    ¬ s3H.Normal ∧ s3H.index = 3 ∧
    Module.finrank ℂ (rightInv s3H) = 3 := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨_, _, hnH, _, _, _, hH, _, _, _, _⟩
  exact ⟨hnH, hH, (rightInv_finrank_eq_index s3H).trans hH⟩

/-- The coefficient of the index is exactly one. -/
theorem rightInv_finrank_eq_index_exists_counterexample_without_key_hyp :
    Module.finrank ℂ (rightInv s3H) ≠ 2 * s3H.index := by
  rcases rightInv_finrank_eq_index_exists_nontrivial_satisfier with ⟨_, hi, hd⟩
  rw [hi, hd]
  norm_num

theorem compositum_dim_identity_exists_nontrivial_satisfier :
    Module.finrank ℂ (rightInv (s3H ⊓ s3J)) = 6 ∧
    Module.finrank ℂ (rightInv (s3H ⊔ s3J)) = 1 ∧
    Module.finrank ℂ (rightInv s3H) = 3 ∧
    Module.finrank ℂ (rightInv s3J) = 3 ∧
    Module.finrank ℂ (EffectiveQuotient s3H s3J) = 1 := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨_, _, _, _, _, _, hH, hJ, hinf, hsup, hW⟩
  exact ⟨(rightInv_finrank_eq_index _).trans hinf,
    (rightInv_finrank_eq_index _).trans hsup,
    (rightInv_finrank_eq_index _).trans hH,
    (rightInv_finrank_eq_index _).trans hJ, hW⟩

/-- Removing the join term from the exact identity changes `7 = 7` to `6 = 7`. -/
theorem compositum_dim_identity_exists_counterexample_without_key_hyp :
    Module.finrank ℂ (rightInv (s3H ⊓ s3J)) ≠
      Module.finrank ℂ (rightInv s3H) + Module.finrank ℂ (rightInv s3J) +
        Module.finrank ℂ (EffectiveQuotient s3H s3J) := by
  rcases compositum_dim_identity_exists_nontrivial_satisfier with
    ⟨hinf, _, hH, hJ, hW⟩
  rw [hinf, hH, hJ, hW]
  norm_num

theorem compositum_index_inequality_exists_nontrivial_satisfier :
    s3H.index + s3J.index < (s3H ⊓ s3J).index + (s3H ⊔ s3J).index := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨_, _, _, _, _, _, hH, hJ, hinf, hsup, _⟩
  rw [hH, hJ, hinf, hsup]
  norm_num

theorem compositum_index_inequality_exists_counterexample_without_key_hyp :
    ∃ H J : Subgroup S3, (H ⊓ J).index < H.index + J.index :=
  compositum_counterexample_without_sup

/-! Explicit sign coordinates for the non-normal S3 example. -/

def s3SignDetector : (S3 → ℂ) →ₗ[ℂ] ℂ where
  toFun f := f 1 - f swap01 - f swap12 +
    f (swap01 * swap12) + f (swap12 * swap01) -
    f (swap01 * swap12 * swap01)
  map_add' f g := by
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def s3LeftTranslate (g : S3) :
    (S3 → ℂ) →ₗ[ℂ] (S3 → ℂ) where
  toFun f x := f (g⁻¹ * x)
  map_add' f h := rfl
  map_smul' c f := rfl

def s3DeltaOne : S3 → ℂ := fun g => if g = 1 then 1 else 0

/- The alternating detector is nonzero, kills the invariant sum, and
   transforms by the sign under both generators. -/
theorem compositum_sign_detector :
    rightInv (Subgroup.zpowers swap01) ⊔
        rightInv (Subgroup.zpowers swap12) ≤ s3SignDetector.ker ∧
    s3SignDetector s3DeltaOne = 1 ∧
    (∀ f : S3 → ℂ,
      s3SignDetector (s3LeftTranslate swap01 f) = -s3SignDetector f) ∧
    (∀ f : S3 → ℂ,
      s3SignDetector (s3LeftTranslate swap12 f) = -s3SignDetector f) := by
  have hgenA : swap01 ∈ Subgroup.zpowers swap01 :=
    ⟨(1 : ℤ), by simp⟩
  have hgenB : swap12 ∈ Subgroup.zpowers swap12 :=
    ⟨(1 : ℤ), by simp⟩
  have hbraid : swap12 * swap01 * swap12 =
      swap01 * swap12 * swap01 := by decide
  have hH : rightInv (Subgroup.zpowers swap01) ≤ s3SignDetector.ker := by
    intro f hf
    have h1 := hf 1 swap01 hgenA
    have hb := hf swap12 swap01 hgenA
    have hab := hf (swap01 * swap12) swap01 hgenA
    simp only [one_mul] at h1
    change f 1 - f swap01 - f swap12 +
      f (swap01 * swap12) + f (swap12 * swap01) -
      f (swap01 * swap12 * swap01) = 0
    rw [h1, hb, hab]
    ring
  have hJ : rightInv (Subgroup.zpowers swap12) ≤ s3SignDetector.ker := by
    intro f hf
    have h1 := hf 1 swap12 hgenB
    have ha := hf swap01 swap12 hgenB
    have hba := hf (swap12 * swap01) swap12 hgenB
    simp only [one_mul] at h1
    rw [hbraid] at hba
    change f 1 - f swap01 - f swap12 +
      f (swap01 * swap12) + f (swap12 * swap01) -
      f (swap01 * swap12 * swap01) = 0
    rw [h1, ha, hba]
    ring
  refine ⟨sup_le hH hJ, ?_, ?_, ?_⟩
  · have ha : swap01 ≠ 1 := by decide
    have hb : swap12 ≠ 1 := by decide
    have hab : swap01 * swap12 ≠ 1 := by decide
    have hba : swap12 * swap01 ≠ 1 := by decide
    have haba : swap01 * swap12 * swap01 ≠ 1 := by decide
    change s3DeltaOne 1 - s3DeltaOne swap01 - s3DeltaOne swap12 +
      s3DeltaOne (swap01 * swap12) +
      s3DeltaOne (swap12 * swap01) -
      s3DeltaOne (swap01 * swap12 * swap01) = 1
    norm_num [s3DeltaOne, ha, hb, hab, hba, haba]
  · intro f
    have h1 : swap01⁻¹ * 1 = swap01 := by decide
    have ha : swap01⁻¹ * swap01 = 1 := by decide
    have hb : swap01⁻¹ * swap12 = swap01 * swap12 := by decide
    have hab : swap01⁻¹ * (swap01 * swap12) = swap12 := by decide
    have hba : swap01⁻¹ * (swap12 * swap01) =
        swap01 * swap12 * swap01 := by decide
    have haba : swap01⁻¹ * (swap01 * swap12 * swap01) =
        swap12 * swap01 := by decide
    change f (swap01⁻¹ * 1) - f (swap01⁻¹ * swap01) -
      f (swap01⁻¹ * swap12) +
      f (swap01⁻¹ * (swap01 * swap12)) +
      f (swap01⁻¹ * (swap12 * swap01)) -
      f (swap01⁻¹ * (swap01 * swap12 * swap01)) =
      -(f 1 - f swap01 - f swap12 +
        f (swap01 * swap12) + f (swap12 * swap01) -
        f (swap01 * swap12 * swap01))
    rw [h1, ha, hb, hab, hba, haba]
    ring
  · intro f
    have h1 : swap12⁻¹ * 1 = swap12 := by decide
    have ha : swap12⁻¹ * swap01 = swap12 * swap01 := by decide
    have hb : swap12⁻¹ * swap12 = 1 := by decide
    have hab : swap12⁻¹ * (swap01 * swap12) =
        swap01 * swap12 * swap01 := by decide
    have hba : swap12⁻¹ * (swap12 * swap01) = swap01 := by decide
    have haba : swap12⁻¹ * (swap01 * swap12 * swap01) =
        swap01 * swap12 := by decide
    change f (swap12⁻¹ * 1) - f (swap12⁻¹ * swap01) -
      f (swap12⁻¹ * swap12) +
      f (swap12⁻¹ * (swap01 * swap12)) +
      f (swap12⁻¹ * (swap12 * swap01)) -
      f (swap12⁻¹ * (swap01 * swap12 * swap01)) =
      -(f 1 - f swap01 - f swap12 +
        f (swap01 * swap12) + f (swap12 * swap01) -
        f (swap01 * swap12 * swap01))
    rw [h1, ha, hb, hab, hba, haba]
    ring

theorem compositum_sign_detector_exists_nontrivial_satisfier :
    s3SignDetector s3DeltaOne = 1 ∧ s3DeltaOne ≠ 0 := by
  have hdet := compositum_sign_detector.2.1
  refine ⟨hdet, ?_⟩
  intro hz
  rw [hz, map_zero] at hdet
  exact zero_ne_one hdet

/- Increase the coefficient of f(1) from one to two.  The resulting
   detector no longer annihilates even the constant invariant function. -/
theorem compositum_sign_detector_exists_counterexample_without_key_hyp :
    (fun _ : S3 => (1 : ℂ)) ∈ rightInv (Subgroup.zpowers swap01) ∧
    (fun _ : S3 => (1 : ℂ)) ∈ rightInv (Subgroup.zpowers swap12) ∧
    s3SignDetector (fun _ : S3 => (1 : ℂ)) + 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x s hs
    rfl
  · intro x s hs
    rfl
  · change ((1 : ℂ) - 1 - 1 + 1 + 1 - 1) + 1 ≠ 0
    norm_num

def rightInvTranslate {G : Type*} [Group G]
    (S : Subgroup G) (g : G) : rightInv S →ₗ[ℂ] rightInv S where
  toFun f := ⟨fun x => f.1 (g⁻¹ * x), by
    intro x s hs
    change f.1 (g⁻¹ * (x * s)) = f.1 (g⁻¹ * x)
    simpa only [mul_assoc] using f.property (g⁻¹ * x) s hs⟩
  map_add' f h := rfl
  map_smul' c f := rfl

abbrev s3EffectiveMk : rightInv (s3H ⊓ s3J) →ₗ[ℂ]
    EffectiveQuotient s3H s3J :=
  ((rightInv s3H ⊔ rightInv s3J).comap
    (rightInv (s3H ⊓ s3J)).subtype).mkQ

/- An actual linear equivalence, together with its exact representative
   formula and the sign rule for both generating transpositions.  Thus the
   rule is asserted on the quotient through a bijective coordinate map,
   rather than inferred merely from its dimension. -/
theorem compositum_sign_quotient_witness :
    ∃ e : EffectiveQuotient s3H s3J ≃ₗ[ℂ] ℂ,
      (∀ f : rightInv (s3H ⊓ s3J),
        e (s3EffectiveMk f) = s3SignDetector (f : S3 → ℂ)) ∧
      (∀ f : rightInv (s3H ⊓ s3J),
        e (s3EffectiveMk (rightInvTranslate (s3H ⊓ s3J) swap01 f)) =
          -e (s3EffectiveMk f)) ∧
      (∀ f : rightInv (s3H ⊓ s3J),
        e (s3EffectiveMk (rightInvTranslate (s3H ⊓ s3J) swap12 f)) =
          -e (s3EffectiveMk f)) := by
  rcases compositum_exists_nontrivial_nonnormal_witness with
    ⟨hHz, hJz, _, _, hInf, _, _, _, _, _, hW⟩
  let U := rightInv s3H ⊔ rightInv s3J
  let V := rightInv (s3H ⊓ s3J)
  let K := U.comap V.subtype
  have hU : U ≤ s3SignDetector.ker := by
    change rightInv s3H ⊔ rightInv s3J ≤ s3SignDetector.ker
    rw [hHz, hJz]
    exact compositum_sign_detector.1
  have hK : K ≤ (s3SignDetector.comp V.subtype).ker := by
    intro f hf
    change s3SignDetector (f : S3 → ℂ) = 0
    exact hU hf
  let q : (V ⧸ K) →ₗ[ℂ] ℂ :=
    K.liftQ (s3SignDetector.comp V.subtype) hK
  have hDelta : s3DeltaOne ∈ V := by
    change s3DeltaOne ∈ rightInv (s3H ⊓ s3J)
    rw [hInf]
    intro x s hs
    have hs1 : s = 1 := hs
    simp only [hs1, mul_one]
  let d : V := ⟨s3DeltaOne, hDelta⟩
  have hqd : q (K.mkQ d) = 1 := by
    change s3SignDetector s3DeltaOne = 1
    exact compositum_sign_detector.2.1
  have hsurj : Function.Surjective q := by
    intro z
    refine ⟨z • K.mkQ d, ?_⟩
    rw [map_smul, hqd]
    simp
  have hrange : q.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank ℂ q.range = 1 := by
    rw [hrange]
    simp
  have hdim : Module.finrank ℂ (V ⧸ K) = 1 := hW
  have hranknull := LinearMap.finrank_range_add_finrank_ker q
  have hkdim : Module.finrank ℂ q.ker = 0 := by
    rw [hrank, hdim] at hranknull
    omega
  have hkbot : q.ker = ⊥ := by
    first
    | simpa only [Submodule.finrank_eq_zero] using hkdim
    | exact Submodule.eq_bot_of_finrank_eq_zero hkdim
  have hinj : Function.Injective q := LinearMap.ker_eq_bot.mp hkbot
  let e : EffectiveQuotient s3H s3J ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofBijective q ⟨hinj, hsurj⟩
  have heval (f : rightInv (s3H ⊓ s3J)) :
      e (s3EffectiveMk f) = s3SignDetector (f : S3 → ℂ) := rfl
  refine ⟨e, heval, ?_, ?_⟩
  · intro f
    rw [heval, heval]
    change s3SignDetector (s3LeftTranslate swap01 (f : S3 → ℂ)) =
      -s3SignDetector (f : S3 → ℂ)
    exact compositum_sign_detector.2.2.1 (f : S3 → ℂ)
  · intro f
    rw [heval, heval]
    change s3SignDetector (s3LeftTranslate swap12 (f : S3 → ℂ)) =
      -s3SignDetector (f : S3 → ℂ)
    exact compositum_sign_detector.2.2.2 (f : S3 → ℂ)


theorem compositum_sign_quotient_witness_exists_nontrivial_satisfier :
    ∃ e : EffectiveQuotient s3H s3J ≃ₗ[ℂ] ℂ,
      ∃ z : EffectiveQuotient s3H s3J, z ≠ 0 ∧ e z = 1 := by
  rcases compositum_sign_quotient_witness with ⟨e, _, _, _⟩
  refine ⟨e, e.symm 1, ?_, e.apply_symm_apply 1⟩
  intro hz
  have h := e.apply_symm_apply (1 : ℂ)
  rw [hz, map_zero] at h
  exact zero_ne_one h

/-- A coefficient perturbation fails on the explicit nonzero quotient. -/
theorem compositum_sign_quotient_witness_exists_counterexample_without_key_hyp :
    ∃ e : EffectiveQuotient s3H s3J ≃ₗ[ℂ] ℂ,
      ∃ z : EffectiveQuotient s3H s3J, e z = 1 ∧ e z ≠ 2 * e z := by
  rcases compositum_sign_quotient_witness_exists_nontrivial_satisfier with
    ⟨e, z, _, hz⟩
  refine ⟨e, z, hz, ?_⟩
  rw [hz]
  norm_num

/-! Kernel dependency audit (executed by the target Lean harness). -/

#print axioms starOrder_idempotent_denom_iff
#print axioms starOrder_least_denom_eq_lcm
#print axioms starOrder_exists_nontrivial_satisfier
#print axioms starOrder_counterexample_without_pos
#print axioms starOrder_idempotent_denom_iff_exists_nontrivial_satisfier
#print axioms starOrder_least_denom_eq_lcm_exists_nontrivial_satisfier
#print axioms starOrder_least_denom_eq_lcm_exists_counterexample_without_key_hyp
#print axioms starOrder_idempotent_denom_iff_exists_counterexample_without_key_hyp
#print axioms fixed_vector_norm_ge_one
#print axioms unipotent_2x2_strict_no_contraction
#print axioms unipotent_exists_nontrivial_satisfier
#print axioms fixed_vector_norm_ge_one_exists_nontrivial_satisfier
#print axioms fixed_vector_norm_ge_one_exists_counterexample_without_key_hyp
#print axioms unipotent_2x2_strict_no_contraction_exists_nontrivial_satisfier
#print axioms unipotent_counterexample_without_posdef
#print axioms unipotent_2x2_strict_no_contraction_exists_counterexample_without_key_hyp
#print axioms rightInv_inf_eq_sup
#print axioms rightInv_sup_le_inf
#print axioms rightInv_finrank_eq_index
#print axioms compositum_dim_identity
#print axioms compositum_index_inequality
#print axioms compositum_exists_nontrivial_nonnormal_witness
#print axioms compositum_counterexample_without_sup
#print axioms rightInv_inf_eq_sup_exists_nontrivial_satisfier
#print axioms rightInv_inf_eq_sup_exists_counterexample_without_key_hyp
#print axioms rightInv_sup_le_inf_exists_nontrivial_satisfier
#print axioms rightInv_sup_le_inf_exists_counterexample_without_key_hyp
#print axioms rightInv_finrank_eq_index_exists_nontrivial_satisfier
#print axioms rightInv_finrank_eq_index_exists_counterexample_without_key_hyp
#print axioms compositum_dim_identity_exists_nontrivial_satisfier
#print axioms compositum_dim_identity_exists_counterexample_without_key_hyp
#print axioms compositum_index_inequality_exists_nontrivial_satisfier
#print axioms compositum_index_inequality_exists_counterexample_without_key_hyp
#print axioms compositum_sign_detector
#print axioms compositum_sign_detector_exists_nontrivial_satisfier
#print axioms compositum_sign_detector_exists_counterexample_without_key_hyp
#print axioms compositum_sign_quotient_witness
#print axioms compositum_sign_quotient_witness_exists_nontrivial_satisfier
#print axioms compositum_sign_quotient_witness_exists_counterexample_without_key_hyp

end Wave14
