import row31_charts.Bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


open SkolemPositivity.Arithmetic.Roth.Subspace

namespace Affine

def coeffs : Fin 2 → ℤ := ![-1,2]
def P := skolemPeriod 2
lemma pos : 0 < P := Nat.factorial_pos _

def seq (M n : ℕ) : ℤ := n - ((P*M : ℕ) : ℤ)
def datum (M : ℕ) := dataOf coeffs (seq M) 0
def bases : Fin 1 → ℂ := fun _ => 1
def polys (M : ℕ) : Fin 1 → ℂ[X] := fun _ => C (P : ℂ) * X - C ((P*M : ℕ) : ℂ)

lemma recurrent (M : ℕ) : IsRecurrence 2 (P*M+2) coeffs (seq M) := by
  refine ⟨fun n => ?_,?_,fun i => ?_,fun i hi => ?_⟩
  · rw [Fin.sum_univ_two]
    norm_num [seq,coeffs]
    ring
  · norm_num [recurrenceCharPoly,Fin.sum_univ_two,coeffs,coeff_zero_eq_eval_zero]
  · have hpm : 0 ≤ (P : ℤ) * M := by positivity
    fin_cases i <;> norm_num [coeffs] <;> omega
  · rw [seq,abs_le,Int.natCast_add]
    omega

lemma presentation (M : ℕ) : Presented (datum M) bases (polys M) := by
  refine ⟨2,_,coeffs,seq M,0,recurrent M,pos,rfl,
    ⟨fun _ _ _ => Subsingleton.elim _ _,by simp [bases],?_,?_⟩,by decide⟩
  · intro i he
    have ht := congrArg (fun q : ℂ[X] => q.coeff 1) he
    have h₀ : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    simp [polys,h₀] at ht
  · intro m
    change (seq M (P*m+0) : ℂ) = _
    simp [seq,expPolySum,polys,bases]

theorem dom : dominantIndices bases = {0} := by
  ext i
  fin_cases i
  simp [dominantIndices,dominantModulus,bases,Finset.univ_unique]

theorem exact_test (M k m : ℕ) : test (datum M) (k,m) = true ↔ m = M := by
  have he : subIndices bases = ∅ := by simp [subIndices,dom,Finset.univ_unique]
  rw [no_tail_test (presentation M) he,datum,value_dataOf (recurrent M).1]
  change seq M (P*m+0) = 0 ↔ _
  rw [seq,Nat.add_zero,sub_eq_zero,Int.natCast_inj]
  exact ⟨Nat.eq_of_mul_eq_mul_left pos,congrArg (P * ·)⟩

theorem endpoint (M : ℕ) : (seed (datum M)).2 = [] ∧ M ≤ price (datum M) := by
  have hl := singleton_clear (presentation M) dom
  refine ⟨by simp [seed,seedWith,hl],le_of_not_gt fun hm => ?_⟩
  have hv := (test_iff _ _ _).mp ((exact_test M (scale (datum M)) M).mpr rfl)
  exact Bool.false_ne_true (hl.symm.trans (hv.narrow le_rfl hm).1.1.live)

theorem no_uniform : ¬∃ k : ℕ, ∀ d m, k < m → test d (k,m) = false := by
  rintro ⟨k,h⟩
  exact Bool.false_ne_true ((h (datum (k+1)) (k+1) (Nat.lt_succ_self _)).symm.trans
    ((exact_test _ _ _).mpr rfl))

end Affine

end Row31.Ladder
end
