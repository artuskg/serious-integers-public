import row31_phasetests.TermCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def sizeFormula : Formula → ℕ
  | .zero a => tag 0 (num a)
  | .pos a => tag 1 (tag 0 (num a))
  | .neg a => tag 1 (tag 1 (tag 0 (sizeFormula a)))
  | .conj a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeFormula a) (sizeFormula b)))))
  | .ex a => tag 1 (tag 1 (tag 1 (tag 1 (sizeFormula a))))

instance dataFormula : Data Formula := ⟨sizeFormula⟩

def viewFormula : Formula → (Term) ⊕ (Term) ⊕ (Formula) ⊕ (Formula × Formula) ⊕ (Formula)
  | .zero a => .inl (a)
  | .pos a => .inr (.inl (a))
  | .neg a => .inr (.inr (.inl (a)))
  | .conj a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .ex a => .inr (.inr (.inr (.inr (a))))

instance viewFormula_prog : Prog viewFormula := coded Computable.id (by intro x; cases x <;> rfl)
instance formula_zero : Prog Formula.zero :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance formula_pos : Prog Formula.pos :=
  coded ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id))) fun _ => rfl
instance formula_neg : Prog Formula.neg :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id)))) fun _ => rfl
instance formula_conj : Prog Formula.conj :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance formula_ex : Prog Formula.ex :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : (Formula) → α) (k3 : (Formula) → (Formula) → α) (k4 : (Formula) → α) (x : Formula) :=
  (Sum.elim k0 (Sum.elim k1 (Sum.elim k2 (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewFormula x)

instance prog_casesFormula [Model α] : Prog (@casesFormula α) := by
  unfold casesFormula
  code_proof

def foldFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) : Formula → α
  | .zero a => k0 a
  | .pos a => k1 a
  | .neg a => k2 (foldFormula k0 k1 k2 k3 k4 a)
  | .conj a b => k3 (foldFormula k0 k1 k2 k3 k4 a) (foldFormula k0 k1 k2 k3 k4 b)
  | .ex a => k4 (foldFormula k0 k1 k2 k3 k4 a)

def stepFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (f : Formula → α) :=
  casesFormula k0 k1 (fun a => k2 (f a)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepFormula [Model α] : Prog (@stepFormula α) := by
  unfold stepFormula
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (x : Formula) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepFormula k0 k1 k2 k3 k4) n (fun _ => k0 (.lit 0)) x =
    foldFormula k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | zero a =>
    obtain _|n := n
    · omega
    rfl
  | pos a =>
    obtain _|n := n
    · omega
    rfl
  | neg a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg k2 (iha n h)
  | conj a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | ex a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldFormula [Model α] : Prog (@foldFormula α) := by
  have h : Prog (fun (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (x : Formula) =>
    Nat.repeat (stepFormula k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 (.lit 0)) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitFormula k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
