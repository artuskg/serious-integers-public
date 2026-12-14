import row31_phasetests.Compile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1000

namespace Row31.Phase

def dispatch (next : Datum → Bool × ℕ) (d : Datum) : Bool × ℕ :=
  (early d).getD (next d)

theorem dispatch_comp {f : Datum → Bool × ℕ} (hf : Computable f) : Computable (dispatch f) := by
  have hk : Primrec (fun d : Datum => d.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hn : PrimrecPred (fun d : Datum => d.1.1.length = 1) :=
    Primrec.eq.comp hk (Primrec.const 1)
  apply (Computable.cond valid_comp
    (Computable.cond hn.decide.to_comp simpleAnswer_comp hf) (Computable.const (false,0))).of_eq
  intro d
  cases h : valid d <;> by_cases h₁ : d.1.1.length = 1 <;> simp [dispatch,early,h,h₁]

theorem dispatch_spec {f : Datum → Bool × ℕ} (hf : BranchSpec f) : BranchSpec (dispatch f) := by
  constructor
  · intro d
    cases h : early d with
    | none => simpa only [dispatch,h,Option.getD_none] using hf.1 d
    | some a =>
      simp only [dispatch,h,Option.getD_some]
      intro ht
      obtain ⟨s,β,Q,hp,hn⟩ := (early_spec h).1 ht
      exact ⟨s,β,Q,hp,.inl hn⟩
  · intro d
    cases h : early d with
    | none => simpa only [dispatch,h,Option.getD_none] using hf.2 d
    | some a =>
      simp only [dispatch,h,Option.getD_some]
      intro ht s β Q hp
      exact .inr (.inl (fun x _ => (early_spec h).2 ht s β Q hp x))

/-- The proof parameter only guarantees termination when the general route
is taken. Closed inputs with a fast answer can be executed unconditionally. -/
def Ready (test : Datum → ℕ → Bool) (d : Datum) : Prop :=
  early d = none → ∃ n, trial test d n = true

def runAt (test : Datum → ℕ → Bool) (d : Datum) (h : Ready test d) : Bool × ℕ :=
  match he : early d with
  | some a => a
  | none => route test (fun _ => Nat.find (h he)) d

variable {test : Datum → ℕ → Bool}

def program (ht : Correct test) (d : Datum) : Bool × ℕ :=
  runAt test d (fun _ => trial_total ht d)

theorem program_eq (ht : Correct test) :
    program ht = dispatch (b test ht) := by
  funext d
  unfold program runAt dispatch
  split
  next he => simp [he]
  next he => simp only [he,Option.getD_none]; rfl

theorem program_comp (hc : Computable₂ test) (ht : Correct test) :
    Computable (program ht) := by
  rw [program_eq]
  exact dispatch_comp (b_comp hc ht)

theorem program_spec (ht : Correct test) : BranchSpec (program ht) := by
  rw [program_eq]
  exact dispatch_spec (b_spec ht)

end Row31.Phase
