import row31_phasetests.TermCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def sizeQF : QF → ℕ
  | .flag a => tag 0 (num a)
  | .atom a b => tag 1 (tag 0 (Nat.pair (num a) (num b)))
  | .both a b => tag 1 (tag 1 (tag 0 (Nat.pair (sizeQF a) (sizeQF b))))
  | .either a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeQF a) (sizeQF b)))))
  | .flip a => tag 1 (tag 1 (tag 1 (tag 1 (sizeQF a))))

instance dataQF : Data QF := ⟨sizeQF⟩

def viewQF : QF → (Bool) ⊕ (Term × Fin 3) ⊕ (QF × QF) ⊕ (QF × QF) ⊕ (QF)
  | .flag a => .inl (a)
  | .atom a b => .inr (.inl ((a,b)))
  | .both a b => .inr (.inr (.inl ((a,b))))
  | .either a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .flip a => .inr (.inr (.inr (.inr (a))))

instance viewQF_prog : Prog viewQF := coded Computable.id (by intro x; cases x <;> rfl)
instance qf_flag : Prog QF.flag :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance qf_atom : Prog QF.atom :=
  coded₂ ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))).to₂ fun _ _ => rfl
instance qf_both : Prog QF.both :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp)))).to₂ fun _ _ => rfl
instance qf_either : Prog QF.either :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance qf_flip : Prog QF.flip :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : (QF) → (QF) → α) (k3 : (QF) → (QF) → α) (k4 : (QF) → α) (x : QF) :=
  (Sum.elim k0 (Sum.elim (fun t => k1 t.1 t.2) (Sum.elim (fun t => k2 t.1 t.2) (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewQF x)

instance prog_casesQF [Model α] : Prog (@casesQF α) := by
  unfold casesQF
  code_proof

def foldQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) : QF → α
  | .flag a => k0 a
  | .atom a b => k1 a b
  | .both a b => k2 (foldQF k0 k1 k2 k3 k4 a) (foldQF k0 k1 k2 k3 k4 b)
  | .either a b => k3 (foldQF k0 k1 k2 k3 k4 a) (foldQF k0 k1 k2 k3 k4 b)
  | .flip a => k4 (foldQF k0 k1 k2 k3 k4 a)

def stepQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (f : QF → α) :=
  casesQF k0 k1 (fun a b => k2 (f a) (f b)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepQF [Model α] : Prog (@stepQF α) := by
  unfold stepQF
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : QF) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepQF k0 k1 k2 k3 k4) n (fun _ => k0 false) x =
    foldQF k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | flag a =>
    obtain _|n := n
    · omega
    rfl
  | atom a b =>
    obtain _|n := n
    · omega
    rfl
  | both a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg₂ k2 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | either a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | flip a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldQF [Model α] : Prog (@foldQF α) := by
  have h : Prog (fun (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : QF) =>
    Nat.repeat (stepQF k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 false) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitQF k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
