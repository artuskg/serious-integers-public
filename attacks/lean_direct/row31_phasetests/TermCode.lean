import row31_phasetests.TestsCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def tag (i x : ℕ) := Nat.pair i x + 1
lemma tag_comp (i : ℕ) : Computable (tag i) :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const i) Primrec.id)).to_comp
lemma peel {x n i : ℕ} (h : tag i x ≤ n) : x < n :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.right_le_pair i x)) h

def sizeTerm : Term → ℕ
  | .var a => tag 0 (num a)
  | .lit a => tag 1 (tag 0 (num a))
  | .add a b => tag 1 (tag 1 (tag 0 (Nat.pair (sizeTerm a) (sizeTerm b))))
  | .mul a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeTerm a) (sizeTerm b)))))
  | .neg a => tag 1 (tag 1 (tag 1 (tag 1 (sizeTerm a))))

instance dataTerm : Data Term := ⟨sizeTerm⟩

def viewTerm : Term → (ℕ) ⊕ (ℤ) ⊕ (Term × Term) ⊕ (Term × Term) ⊕ (Term)
  | .var a => .inl (a)
  | .lit a => .inr (.inl (a))
  | .add a b => .inr (.inr (.inl ((a,b))))
  | .mul a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .neg a => .inr (.inr (.inr (.inr (a))))

instance viewTerm_prog : Prog viewTerm := coded Computable.id (by intro x; cases x <;> rfl)
instance term_var : Prog Term.var :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance term_lit : Prog Term.lit :=
  coded ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id))) fun _ => rfl
instance term_add : Prog Term.add :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp)))).to₂ fun _ _ => rfl
instance term_mul : Prog Term.mul :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance term_neg : Prog Term.neg :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : (Term) → (Term) → α) (k3 : (Term) → (Term) → α) (k4 : (Term) → α) (x : Term) :=
  (Sum.elim k0 (Sum.elim k1 (Sum.elim (fun t => k2 t.1 t.2) (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewTerm x)

instance prog_casesTerm [Model α] : Prog (@casesTerm α) := by
  unfold casesTerm
  code_proof

def foldTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) : Term → α
  | .var a => k0 a
  | .lit a => k1 a
  | .add a b => k2 (foldTerm k0 k1 k2 k3 k4 a) (foldTerm k0 k1 k2 k3 k4 b)
  | .mul a b => k3 (foldTerm k0 k1 k2 k3 k4 a) (foldTerm k0 k1 k2 k3 k4 b)
  | .neg a => k4 (foldTerm k0 k1 k2 k3 k4 a)

def stepTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (f : Term → α) :=
  casesTerm k0 k1 (fun a b => k2 (f a) (f b)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepTerm [Model α] : Prog (@stepTerm α) := by
  unfold stepTerm
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : Term) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepTerm k0 k1 k2 k3 k4) n (fun _ => k0 0) x =
    foldTerm k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | var a =>
    obtain _|n := n
    · omega
    rfl
  | lit a =>
    obtain _|n := n
    · omega
    rfl
  | add a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg₂ k2 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | mul a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | neg a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldTerm [Model α] : Prog (@foldTerm α) := by
  have h : Prog (fun (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : Term) =>
    Nat.repeat (stepTerm k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 0) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitTerm k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
