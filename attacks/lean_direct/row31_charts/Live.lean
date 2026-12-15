import row31_charts.Pair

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
open scoped ComplexConjugate

namespace Example

def coeffs : Fin 2 → ℤ := ![-2,1]

def state : ℕ → ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (2,1) (fun _ t => (t.2,t.2 - 2*t.1))

def seq (n : ℕ) : ℤ := (state n).1

lemma step (n : ℕ) : seq (n+2) = seq (n+1) - 2*seq n := rfl

theorem recurrence : IsRecurrence 2 2 coeffs seq := by
  refine ⟨fun n => ?_,?_,fun i => ?_,fun i hi => ?_⟩
  · rw [step,Fin.sum_univ_two]
    norm_num [coeffs]
    ring
  · norm_num [recurrenceCharPoly,Fin.sum_univ_two,coeffs,coeff_zero_eq_eval_zero]
  · fin_cases i <;> norm_num [coeffs]
  · interval_cases i <;> norm_num [seq,state]

lemma odd_tail (n : ℕ) : seq (n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 1 = n+2 from rfl,step]
    omega

def z : ℂ := (1 + Real.sqrt 7 * Complex.I) / 2

lemma quadratic : z ^ 2 = z - 2 := by
  have hi : ((Real.sqrt 7 : ℂ) * Complex.I)^2 = -7 := by
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold z
  linear_combination hi / 4

lemma roots : z + conj z = 1 ∧ conj z ^ 2 = conj z - 2 := by
  constructor
  · simp [z,map_ofNat]
    ring
  · simpa [map_ofNat] using congrArg (starRingEnd ℂ) quadratic

lemma root_ne : z ≠ 0 := by
  intro h
  have := quadratic
  norm_num [h] at this

theorem trace (n : ℕ) : (seq n : ℂ) = z^n + conj z^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [seq,state]
  | one => simpa [seq,state] using roots.1.symm
  | more n h₀ h₁ =>
    rw [step,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h₁,h₀,pow_add z n 2,pow_add (conj z) n 2,quadratic,roots.2,
      pow_succ,pow_succ]
    ring

lemma distinct {n : ℕ} (hn : 0 < n) : z^n ≠ conj z^n := by
  intro he
  have hc : (seq n : ℂ)^2 = 2 * (seq (2*n) : ℂ) := by
    rw [trace,trace,mul_comm 2 n,pow_mul,pow_mul,he]
    ring
  have hz : seq n ^ 2 = 2 * seq (2*n) := by exact_mod_cast hc
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := odd_tail j
  have hx := congrArg (fun x : ℤ => x % 2) hz
  change seq (j+1)^2 % 2 = 2 * seq (2*(j+1)) % 2 at hx
  rw [sq,Int.mul_emod,hu] at hx
  omega

def datum := dataOf coeffs seq 0
def bases (n : ℕ) : Fin 2 → ℂ := ![z^n,conj z^n]

lemma shape (n : ℕ) : dominantIndices (bases n) = Finset.univ := by
  have hc : ∀ i, ‖bases n i‖₊ = ‖z^n‖₊ := by
    intro i
    fin_cases i <;> simp [bases,← map_pow]
  have hr : dominantModulus (bases n) = ‖z^n‖ := by
    unfold dominantModulus
    simp only [hc,Finset.sup_const Finset.univ_nonempty]
    rfl
  exact Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hr.symm ▸ congrArg (fun r : NNReal => (r : ℝ)) (hc i)⟩

lemma presentation : Presented datum (bases (skolemPeriod 2)) (fun _ => 1) := by
  have hp : 0 < skolemPeriod 2 := Nat.factorial_pos _
  refine ⟨2,2,coeffs,seq,0,recurrence,hp,rfl,⟨?_,?_,by simp,?_⟩,by decide⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (distinct hp he).elim
    · exact (distinct hp he.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact pow_ne_zero _ root_ne
    · exact pow_ne_zero _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr root_ne)
  · intro m
    rw [Nat.add_zero,trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
    simp [bases]

/-- An actual persistent fibre, on a nonzero guarded sequence, without
a single sampled zero. This includes indices zero and one. -/
theorem nonempty : CheckP5.guard datum ∧ live datum = true ∧
    (seed datum).2 = [Encodable.encode datum] ∧ ∀ k m, test datum (k,m) = false := by
  have hl := pair_live presentation (shape _) rfl
  refine ⟨(presented_iff.mp presentation).1,hl,by simp [seed,seedWith,hl],fun k m => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => one_ne_zero
    (by simpa using (pair_test presentation (shape _) rfl k m).mp h : (1 : ℂ) = 0)

end Example

end Row31.Ladder
end
