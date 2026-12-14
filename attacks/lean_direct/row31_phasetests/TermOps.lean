import row31_phasetests.TermCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite

def literal : Term → Option ℤ
  | .lit n => some n
  | _ => none

instance lit_prog : Prog literal := by
  have h : Prog (casesTerm (fun _ => none) (fun n => some n) (fun _ _ => none)
      (fun _ _ => none) (fun _ => none)) := by code_proof
  exact h.change (by funext a; cases a <;> rfl)

instance minus_prog : Prog minus := by
  have h : Prog (fun a => opt (literal a) (.neg a) (fun n => Term.lit (-n))) := by code_proof
  exact h.change (by funext a; cases a <;> rfl)

instance plus_prog : Prog plus := by
  have h : Prog (fun a b =>
    opt (literal a)
      (opt (literal b) (Term.add a b) (fun j => if j = 0 then a else .add a b))
      (fun i => opt (literal b) (if i = 0 then b else .add a b) (fun j => .lit (i+j)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (simp only [literal,opt_none,opt_some,plus]; split <;> simp_all)

instance times_prog : Prog times := by
  have h : Prog (fun a b =>
    opt (literal a)
      (opt (literal b) (Term.mul a b) (fun j =>
        if j = 0 then .lit 0 else if j = 1 then a else .mul a b))
      (fun i => opt (literal b) (if i = 0 then .lit 0 else if i = 1 then b else .mul a b)
        (fun j => .lit (i*j)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (simp only [literal,opt_none,opt_some,times]; split_ifs <;> simp_all)

instance val_prog : Prog (Term.val (fun _ => (0 : ℤ))) := by
  have h : Prog (foldTerm (fun _ => (0:ℤ)) (fun n => n) (· + ·) (· * ·) (-·)) := by code_proof
  apply h.change
  funext x
  induction x <;> simp [foldTerm,Term.val, *]

end Row31.Machine
