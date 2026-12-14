import row31_phasetests.Sampling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Hermite
open Polynomial Matrix

/-- Multiplication on the power basis after extension of scalars to ℂ. -/
def action (T g : ℝ[X]) : Matrix (Fin T.natDegree) (Fin T.natDegree) ℂ :=
  Matrix.of fun i j => (((g * X^(j : ℕ)) %ₘ T).coeff i : ℂ)

lemma evaluation_matrix {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X])
    (z : Fin T.natDegree → ℂ) (hz : ∀ i, aeval (z i) T = 0) :
    vandermonde z * action T g = diagonal (fun i => aeval (z i) g) * vandermonde z := by
  ext i j
  have h₁ : T ≠ 1 := by intro h; simpa [h] using hz i
  have h := congrArg (aeval (z i)) (modByMonic_add_div (g * X^(j : ℕ)) T)
  simp only [map_add,map_mul,map_pow,aeval_X,hz,zero_mul,add_zero] at h
  rw [diagonal_mul,vandermonde_apply,← h,
    aeval_eq_sum_range' (natDegree_modByMonic_lt _ ht h₁),← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mul_apply,vandermonde_apply,action,Matrix.of_apply,Algebra.smul_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Trace at every element of a monic separable quotient, even if the
quotient is not a field. Evaluation on the complex roots diagonalizes the
whole multiplication representation, without choosing real factors. -/
theorem trace_roots {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    (Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) : ℂ) =
      ∑ x : T.rootSet ℂ, aeval (x : ℂ) g := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hs
    (IsAlgClosed.splits (T.map (algebraMap ℝ ℂ))))).symm
  let z := fun i => (e i : ℂ)
  have hz (i) : aeval (z i) T = 0 := (mem_rootSet_of_ne ht.ne_zero).mp (e i).property
  have hi : IsUnit (vandermonde z).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp e.injective))
  have he : (Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) : ℂ) = (action T g).trace := by
    simp [trace_columns ht,Matrix.trace,action]
  rw [he,← e.sum_comp (fun x => aeval (x : ℂ) g)]
  change _ = ∑ i, aeval (z i) g
  rw [← Matrix.trace_diagonal,← Matrix.one_mul (action T g),
    ← Matrix.nonsing_inv_mul _ hi,Matrix.mul_assoc,evaluation_matrix ht g z hz,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]

theorem trace_quadratic {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g u : ℝ[X]) :
    (tracePair T g (AdjoinRoot.mk T u) (AdjoinRoot.mk T u) : ℂ) =
      ∑ x : T.rootSet ℂ, aeval (x : ℂ) g * (aeval (x : ℂ) u)^2 := by
  rw [tracePair,← map_mul,← map_mul,trace_roots ht hs]
  simp only [map_mul,sq,mul_assoc]

end Row31.Hermite
end
