import Mathlib

open scoped BigOperators

namespace Wave14

theorem bulk_contraction_iff
    {E C B : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (D : E →ₗ[ℝ] C) (F : E →ₗ[ℝ] B) :
    (∃ L : C →ₗ[ℝ] B, (∀ u, L (D u) = F u) ∧
      (∀ c, ‖L c‖ ≤ ‖c‖)) ↔ ∀ u, ‖F u‖ ≤ ‖D u‖ := by
  constructor
  · rintro ⟨L, hL, h⟩ u
    rw [← hL u]
    exact h (D u)
  · intro h
    have hk : LinearMap.ker D ≤ LinearMap.ker F := by
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      have hh := h u
      rw [hu, norm_zero] at hh
      exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    let G : LinearMap.range D →ₗ[ℝ] B :=
      ((LinearMap.ker D).liftQ F hk).comp D.quotKerEquivRange.symm.toLinearMap
    have hG (u : E) : G (D.rangeRestrict u) = F u := by
      have hq : D.quotKerEquivRange (Submodule.Quotient.mk u) = D.rangeRestrict u := rfl
      change (LinearMap.ker D).liftQ F hk (D.quotKerEquivRange.symm (D.rangeRestrict u)) = F u
      rw [← hq, LinearEquiv.symm_apply_apply]
      rfl
    have hb (v : LinearMap.range D) : ‖G v‖ ≤ ‖v‖ := by
      obtain ⟨u, hu⟩ := v.property
      have he : D.rangeRestrict u = v := Subtype.ext hu
      rw [← he, hG]
      exact h u
    let P := (LinearMap.range D).orthogonalProjectionOnto
    refine ⟨G.comp P.toLinearMap, ?_, ?_⟩
    · intro u
      change G (P (D u)) = F u
      have hp : P (D u) = D.rangeRestrict u := by
        apply Subtype.ext
        exact congrArg Subtype.val
          ((LinearMap.range D).orthogonalProjectionOnto_mem_subspace_eq_self
            (D.rangeRestrict u))
      rw [hp, hG]
    · intro c
      exact (hb (P c)).trans
        ((LinearMap.range D).norm_orthogonalProjectionOnto_apply_le c)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem bulk_contraction_exists_nontrivial_satisfier :
    let D : Plane →ₗ[ℝ] Plane := (2 : ℝ) • LinearMap.id
    let F : Plane →ₗ[ℝ] Plane := LinearMap.id
    let L : Plane →ₗ[ℝ] Plane := (1 / 2 : ℝ) • LinearMap.id
    (∀ u, ‖F u‖ ≤ ‖D u‖) ∧ (∀ u, L (D u) = F u) ∧
      (∀ c, ‖L c‖ ≤ ‖c‖) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [norm_smul]
    norm_num
    linarith [norm_nonneg u]
  · intro u
    rw [smul_smul]
    norm_num
  · intro c
    rw [norm_smul]
    norm_num
    linarith [norm_nonneg c]

theorem bulk_contraction_counterexample_without_bound :
    ¬ ∃ L : ℝ →ₗ[ℝ] ℝ, (∀ u : ℝ, L u = 2 * u) ∧
      (∀ c, ‖L c‖ ≤ ‖c‖) := by
  rintro ⟨L, h, hb⟩
  have hh := hb 1
  rw [h] at hh
  norm_num [Real.norm_eq_abs] at hh

abbrev GInt := ℤ × ℤ

def gmul (x y : GInt) : GInt :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)

def gscale (n : ℤ) (x : GInt) : GInt := (n*x.1, n*x.2)

def classSize : Fin 5 → ℤ := ![1, 15, 20, 12, 12]

def χ : Fin 5 → Fin 5 → GInt :=
  ![![(1,0),(1,0),(1,0),(1,0),(1,0)],
    ![(3,0),(-1,0),(0,0),(0,1),(1,-1)],
    ![(3,0),(-1,0),(0,0),(1,-1),(0,1)],
    ![(4,0),(0,0),(1,0),(-1,0),(-1,0)],
    ![(5,0),(1,0),(-1,0),(0,0),(0,0)]]

theorem a5_order_eq_60 :
    (∑ c : Fin 5, classSize c) = 60 ∧
    (∑ i : Fin 5, (χ i 0).1 ^ 2) = 60 := by decide

theorem a5_schur_orthogonality (i j : Fin 5) :
    (∑ c : Fin 5, gscale (classSize c) (gmul (χ i c) (χ j c))) =
      if i = j then (60, 0) else (0, 0) := by
  fin_cases i <;> fin_cases j <;> decide

def P : Fin 5 → GInt := ![(5,0),(1,0),(2,0),(0,0),(0,0)]
def Q : Fin 5 → GInt := ![(6,0),(2,0),(0,0),(1,0),(1,0)]
def R : Fin 5 → GInt := ![(10,0),(2,0),(1,0),(0,0),(0,0)]
def J : Fin 5 → GInt := ![(12,0),(0,0),(0,0),(2,0),(2,0)]

theorem a5_brauer_artin_identities (c : Fin 5) :
    P c = χ 0 c + χ 3 c ∧
    Q c = χ 0 c + χ 4 c ∧
    R c = χ 0 c + χ 3 c + χ 4 c ∧
    J c = χ 0 c + χ 1 c + χ 2 c + χ 4 c ∧
    P c + J c = R c + χ 0 c + χ 1 c + χ 2 c ∧
    χ 1 c + χ 2 c = J c - Q c := by
  fin_cases c <;> decide

theorem a5_exists_nontrivial_satisfier :
    (χ 1 3).2 ≠ 0 ∧ (χ 2 3).2 ≠ 0 ∧
    ∀ c : Fin 5, (χ 1 c + χ 2 c).2 = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro c
  fin_cases c <;> decide

theorem a5_counterexample_without_conjugate_pair :
    (χ 1 3).2 = 1 ∧ ¬ (∀ c : Fin 5, (χ 1 c).2 = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  have hh := h 3
  exact (by decide : (χ 1 3).2 ≠ 0) hh

theorem unitary_trace_le_dim (d : ℕ) (lam : Fin d → ℂ)
    (h : ∀ i, ‖lam i‖ = 1) : ‖∑ i, lam i‖ ≤ (d : ℝ) := by
  calc
    ‖∑ i, lam i‖ ≤ ∑ i, ‖lam i‖ := norm_sum_le _ _
    _ = (d : ℝ) := by simp [h]

theorem unitary_trace_exists_nontrivial_satisfier :
    ∃ f : Fin 2 → ℂ, (∀ i, ‖f i‖ = 1) ∧ ‖∑ i, f i‖ = 2 := by
  refine ⟨fun _ => 1, by simp, ?_⟩
  norm_num [Fin.sum_univ_two]

theorem unitary_trace_exists_counterexample_without_key_hyp :
    ∃ f : Fin 1 → ℂ, ¬ (‖∑ i, f i‖ ≤ (1 : ℝ)) := by
  refine ⟨fun _ => 2, ?_⟩
  norm_num [Fin.sum_univ_one]

theorem cyclotomic_augmentation_zero (n : ℕ) (_hn : 1 ≤ n)
    (ζ : ℂ) (h : ζ ^ n = 1) (hne : ζ ≠ 1) :
    ∑ k ∈ Finset.range n, ζ ^ k = 0 := by
  have hh := geom_sum_mul ζ n
  rw [h, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

theorem cyclotomic_exists_nontrivial_satisfier :
    1 ≤ (2 : ℕ) ∧ (-1 : ℂ)^2 = 1 ∧ (-1 : ℂ) ≠ 1 ∧
    (∑ k ∈ Finset.range 2, (-1 : ℂ)^k) = 0 := by
  norm_num [Finset.sum_range_succ]

theorem cyclotomic_exists_counterexample_without_key_hyp :
    1 ≤ (2 : ℕ) ∧ (1 : ℂ)^2 = 1 ∧
    (∑ k ∈ Finset.range 2, (1 : ℂ)^k) ≠ 0 := by
  norm_num [Finset.sum_range_succ]

end Wave14

#print axioms Wave14.bulk_contraction_iff
#print axioms Wave14.bulk_contraction_exists_nontrivial_satisfier
#print axioms Wave14.bulk_contraction_counterexample_without_bound
#print axioms Wave14.a5_order_eq_60
#print axioms Wave14.a5_schur_orthogonality
#print axioms Wave14.a5_brauer_artin_identities
#print axioms Wave14.a5_exists_nontrivial_satisfier
#print axioms Wave14.a5_counterexample_without_conjugate_pair
#print axioms Wave14.unitary_trace_le_dim
#print axioms Wave14.unitary_trace_exists_nontrivial_satisfier
#print axioms Wave14.unitary_trace_exists_counterexample_without_key_hyp
#print axioms Wave14.cyclotomic_augmentation_zero
#print axioms Wave14.cyclotomic_exists_nontrivial_satisfier
#print axioms Wave14.cyclotomic_exists_counterexample_without_key_hyp
