import row31_phasetests.Queries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Row31List Polynomial

/-- An executable counterpart of the exact nonempty guard. -/
def valid (d : Datum) : Bool :=
  let n := d.1.1.length
  decide (0 < n) && decide (d.1.2.length = n) && decide (d.1.1.headD 0 ≠ 0) &&
    decide (d.2 < skolemPeriod n) && (List.range n).any (fun i => decide (value d i ≠ 0))

theorem valid_iff (d : Datum) : valid d = true ↔ CheckP5.guard d := by
  simp [valid,CheckP5.guard,List.any_eq_true,and_assoc]

theorem valid_comp : Computable valid := by
  have hp := CheckP5.presented_computable.of_eq (fun d => (CheckP5.guard_iff d).symm)
  obtain ⟨dec,h⟩ := hp
  apply h.of_eq
  intro d
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff,valid_iff])

/-- A single family of closed Boolean decisions. Outside the guard the
decision is unrestricted and the search bypasses it. -/
def Correct (test : Datum → ℕ → Bool) : Prop :=
  ∀ d, CheckP5.guard d → ∀ n, test d n = true ↔ query d n

def Decisions : Prop := ∃ test, Computable₂ test ∧ Correct test

variable {test : Datum → ℕ → Bool}

def trial (test : Datum → ℕ → Bool) (d : Datum) (n : ℕ) : Bool :=
  bif valid d then (bif test d 2 then test d (n+4) else true) else true

theorem trial_total (ht : Correct test) (d : Datum) : ∃ n, trial test d n = true := by
  by_cases hv : valid d = true
  · have hg := (valid_iff d).mp hv
    by_cases hs : test d 2 = true
    · obtain ⟨n,hn⟩ := eventually_cut hg ((ht _ hg 2).mp hs)
      exact ⟨n,by simp only [trial,hv,Bool.cond_true,hs]; exact (ht _ hg _).mpr hn⟩
    · exact ⟨0,by simp [trial,hv,Bool.eq_false_iff.mpr hs]⟩
  · exact ⟨0,by simp [trial,Bool.eq_false_iff.mpr hv]⟩

def firstCut (test : Datum → ℕ → Bool) (ht : Correct test) (d : Datum) : ℕ :=
  Nat.find (trial_total ht d)

theorem firstCut_comp (hc : Computable₂ test) (ht : Correct test) :
    Computable (firstCut test ht) := by
  have h : Computable₂ (trial test) :=
    (Computable.cond (valid_comp.comp Computable.fst)
      (Computable.cond (hc.comp Computable.fst (Computable.const 2))
        (hc.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 4)))
        (Computable.const true)) (Computable.const true)).to₂
  apply (Partrec.rfind h.partrec₂).of_eq_tot
  intro d
  refine Nat.mem_rfind.mpr ⟨?_,?_⟩
  · exact Part.mem_some_iff.mpr (Nat.find_spec (trial_total ht d)).symm
  · intro m hm
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (trial_total ht d) hm)).symm

theorem firstCut_spec (ht : Correct test) {d : Datum} (hv : valid d = true)
    (hs : test d 2 = true) : query d (firstCut test ht d + 4) := by
  apply (ht _ ((valid_iff d).mp hv) _).mp
  have h : trial test d (firstCut test ht d) = true := Nat.find_spec (trial_total ht d)
  simpa only [trial,hv,hs,Bool.cond_true] using h

/-- The only search is over natural thresholds, from zero upwards. -/
def route (test : Datum → ℕ → Bool) (cut : Datum → ℕ) (d : Datum) : Bool × ℕ :=
  bif valid d then
    bif test d 0 then (true,0) else
    bif test d 1 then (true,0) else
    bif test d 2 then (false,cut d) else (test d 3,0)
  else (false,0)

def b (test : Datum → ℕ → Bool) (ht : Correct test) : Datum → Bool × ℕ :=
  route test (firstCut test ht)

theorem b_comp (hc : Computable₂ test) (ht : Correct test) : Computable (b test ht) :=
  Computable.cond valid_comp
    (Computable.cond (hc.comp Computable.id (Computable.const 0)) (Computable.const (true,0))
    (Computable.cond (hc.comp Computable.id (Computable.const 1)) (Computable.const (true,0))
    (Computable.cond (hc.comp Computable.id (Computable.const 2))
      ((Computable.const false).pair (firstCut_comp hc ht))
      ((hc.comp Computable.id (Computable.const 3)).pair (Computable.const 0)))))
    (Computable.const (false,0))

def BranchSpec (b : Datum → Bool × ℕ) : Prop :=
    (∀ d, (b d).1 = true → ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q ∧ (¬ FixedTop β Q ∨ IsOscillatingClass β Q ∨
        ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ B ∧
          Irrational ξ ∧ (E < 0 ∨ E = 0 ∧ 7*A ≤ B))) ∧
    (∀ d, (b d).1 = false → ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q →
      (¬ (dominantDegree β Q = 1 ∧ dominantCount β Q = 6) ∧
        ¬IsStableClass β Q ∧ ¬IsOscillatingClass β Q) ∨
      (∀ x : ℝ, (b d).2 ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m) ∨
      ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ E ∧
        ((0 ≤ A*(b d).2+C ∧ B^2 ≤ 2*E*(A*(b d).2+C)) ∨
         (E = 0 ∧ 0 < B ∧ B < 7*A ∧ Irrational ξ ∧ dominantCount β Q = 6)))

theorem b_spec (ht : Correct test) : BranchSpec (b test ht) := by
  constructor
  · intro d h
    cases hv : valid d with
    | false => simp [b,route,hv] at h
    | true =>
      have hg := (valid_iff d).mp hv
      apply true_correct hg
      cases h₀ : test d 0 with
      | true => exact .inl ((ht d hg 0).mp h₀)
      | false =>
        cases h₁ : test d 1 with
        | true => exact .inr (.inl ((ht d hg 1).mp h₁))
        | false =>
          cases h₂ : test d 2 with
          | true => simp [b,route,hv,h₀,h₁,h₂] at h
          | false =>
            exact .inr (.inr ((ht d hg 3).mp (by simpa [b,route,hv,h₀,h₁,h₂] using h)))
  · intro d h s β Q hp
    have hg := (presented_iff.mp hp).1
    have hv := (valid_iff d).mpr hg
    have hn (n : ℕ) (he : test d n = false) : ¬query d n :=
      fun hq => Bool.false_ne_true (he.symm.trans ((ht d hg n).mpr hq))
    cases h₀ : test d 0 with
    | true => simp [b,route,hv,h₀] at h
    | false =>
      cases h₁ : test d 1 with
      | true => simp [b,route,hv,h₀,h₁] at h
      | false =>
        cases h₂ : test d 2 with
        | true =>
          apply Or.inr
          apply Or.inl
          simpa only [b,route,hv,h₀,h₁,h₂,Bool.cond_true,Bool.cond_false] using
            cut_correct hp (firstCut_spec ht hv h₂)
        | false =>
          have h₃ : test d 3 = false := by simpa [b,route,hv,h₀,h₁,h₂] using h
          rcases residual_correct hp (hn 0 h₀) (hn 1 h₁) (hn 2 h₂) (hn 3 h₃) with hres|hres
          · exact .inl hres
          obtain ⟨A,B,C,ξ,τ,cf,ha,hB,hlt,hi,hcount⟩ := hres
          exact .inr (.inr ⟨A,B,C,0,ξ,τ,cf,ha,le_rfl,.inr ⟨rfl,hB,hlt,hi,hcount⟩⟩)

theorem tests_of_decisions (dec : Decisions) : PhaseTests := by
  obtain ⟨test,hc,ht⟩ := dec
  exact ⟨b test ht,b_comp hc ht,b_spec ht⟩

end Row31.Phase
