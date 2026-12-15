import row31_charts.Coefficients
import row31_charts.Live

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000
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
namespace Moving

def P := skolemPeriod 4
lemma pos : 0 < P := Nat.factorial_pos _
def coeffs : Fin 4 → ℤ := ![-4,4,-5,2]
def seq (L M n : ℕ) := ((n : ℤ) - ((L*M : ℕ) : ℤ)) * Example.seq n

lemma step (L M : ℕ) : IsLinearRecurrence coeffs (seq L M) := by
  intro n
  rw [Fin.sum_univ_four]
  simp only [coeffs,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.val_zero,Fin.val_one,seq,Nat.add_zero]
  rw [show ((2 : Fin 4) : ℕ) = 2 from rfl,show ((3 : Fin 4) : ℕ) = 3 from rfl]
  change ((_ : ℤ) - _) * Example.seq (n+4) =
    -4 * ((_ - _) * Example.seq n) + 4 * ((_ - _) * Example.seq (n+1)) +
    -5 * ((_ - _) * Example.seq (n+2)) + 2 * ((_ - _) * Example.seq (n+3))
  rw [Example.step (n+2),Example.step (n+1),Example.step n]
  push_cast
  ring

lemma recurrent (L M : ℕ) : ∃ H, IsRecurrence 4 H coeffs (seq L M) := by
  let H := (Finset.univ.sup fun i => (coeffs i).natAbs) +
    ((Finset.range 4).sup fun n => (seq L M n).natAbs)
  refine ⟨H,step L M,?_,fun i => ?_,fun n hn => ?_⟩
  · norm_num [recurrenceCharPoly,Fin.sum_univ_four,coeffs,coeff_zero_eq_eval_zero]
  · have h : (coeffs i).natAbs ≤ H :=
      (Finset.le_sup (f := fun j => (coeffs j).natAbs) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ _)
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)
  · have h : (seq L M n).natAbs ≤ H :=
      (Finset.le_sup (f := fun j => (seq L M j).natAbs) (Finset.mem_range.mpr hn)).trans
        (Nat.le_add_left _ _)
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)

def datum (M : ℕ) := dataOf coeffs (seq P M) 0
def polys (L M : ℕ) : Fin 2 → ℂ[X] := fun _ => C (L : ℂ) * X - C ((L*M : ℕ) : ℂ)

lemma form (L M : ℕ) (hl : 0 < L) :
    IsClassForm (seq L M) L 0 (Example.bases L) (polys L M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (Example.distinct hl he).elim
    · exact (Example.distinct hl he.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact pow_ne_zero _ Example.root_ne
    · exact pow_ne_zero _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr Example.root_ne)
  · intro i he
    have ht := congrArg (fun q : ℂ[X] => q.coeff 1) he
    have h₀ : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    simp [polys,h₀] at ht
  · intro m
    rw [Nat.add_zero,seq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
    simp [polys,Example.bases,mul_add]

theorem presentation (M : ℕ) : Presented (datum M) (Example.bases P) (polys P M) := by
  obtain ⟨H,h⟩ := recurrent P M
  exact ⟨4,H,coeffs,seq P M,0,h,Nat.factorial_pos _,rfl,form P M pos,by decide⟩

lemma root (L M m : ℕ) (hl : 0 < L) : (polys L M 0).eval (m : ℂ) = 0 ↔ m = M := by
  have hn : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  simp [polys,sub_eq_zero,mul_right_inj' hn]

/-- Even after the singleton and empty-fibre filters, the zero index
can be prescribed arbitrarily. The coefficient cutoff handles the family. -/
theorem witness (M : ℕ) :
    live (datum M) = true ∧
    (∀ k m, test (datum M) (k,m) = true ↔ m = M) ∧ M < regularCut (datum M) := by
  have g := presentation M
  have hs := Example.shape P
  have he (k m : ℕ) : test (datum M) (k,m) = true ↔ m = M := by
    rw [pair_test g hs rfl]
    exact root P M m pos
  refine ⟨pair_live g hs rfl,he,lt_of_not_ge fun hh => ?_⟩
  exact Bool.false_ne_true ((pair_clear g hs rfl 0 M hh).symm.trans ((he 0 M).mpr rfl))

theorem no_uniform :
    ¬∃ k : ℕ, ∀ d, live d = true → ∀ m, k < m → test d (k,m) = false := by
  rintro ⟨k,h⟩
  obtain ⟨hl,he,_⟩ := witness (k+1)
  exact Bool.false_ne_true ((h _ hl _ (Nat.lt_succ_self k)).symm.trans ((he k _).mpr rfl))

end Moving

end Row31.Ladder
end
