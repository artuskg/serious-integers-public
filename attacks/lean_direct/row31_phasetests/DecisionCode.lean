import row31_phasetests.InertiaCode
import row31_phasetests.Cells
import row31_phasetests.SentenceCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance alg_tensorClauses : Prog tensorClauses := by
  unfold tensorClauses
  code_proof

instance alg_joint : Prog joint := by
  unfold joint
  simp only [← Bool.cond_decide,d_le]
  code_proof

instance alg_jointOf : Prog jointOf := by
  unfold jointOf
  code_proof

instance alg_rootTest : Prog rootTest := by
  unfold rootTest
  simp only [d_pos]
  code_proof

instance alg_afterTails : Prog afterTails := by
  unfold afterTails
  simp only [← Bool.cond_decide,d_eq,d_and,d_le]
  code_proof

instance alg_testFamily : Prog testFamily := by
  unfold testFamily
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_ready : Prog ready := by
  unfold ready
  code_proof

instance prog_cell : Prog cell := by
  have h : Prog (fun c => ready c testFamily) := by code_proof
  exact h.change (funext fun c => (cell_eq c).symm)

instance prog_anyCell : Prog anyCell := by
  have h : Prog (List.foldr (fun c r => QF.join (cell c) r) (.flag false)) := by code_proof
  apply h.change
  funext cs
  induction cs with
  | nil => rfl
  | cons a cs ih => exact congrArg (QF.join (cell a)) ih

instance prog_clauses : Prog clauses := by
  have h : Prog (foldQF (α := Bool → DNF)
      (fun t b => if t = b then [[]] else [])
      (fun t s b => bif b then [[(t,s)]] else
        (([0,1,2] : List (Fin 3)).filter (· != s)).map fun r => [(t,r)])
      (fun p q b => bif b then tensorClauses (p true) (q true) else p false ++ q false)
      (fun p q b => bif b then p true ++ q true else tensorClauses (p false) (q false))
      (fun p b => p (!b))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext x
  induction x <;> funext b <;> cases b <;> simp only [foldQF,clauses, *] <;> rfl

instance prog_eliminate : Prog eliminate := by
  have h : Prog (foldFormula (fun t => QF.atom t 1) (fun t => QF.atom t 2)
      QF.flip QF.both (fun p => anyCell (clauses p true))) := by code_proof
  apply h.change
  funext x
  induction x <;> simp only [foldFormula,eliminate, *]

instance prog_eval : Prog (QF.eval (fun _ => (0:ℤ))) := by
  have h : Prog (foldQF (fun b => b)
      (fun t s => signOf (t.val (fun _ => (0:ℤ))) == s)
      Bool.and Bool.or Bool.not) := by code_proof
  apply h.change
  funext x
  induction x <;> simp only [foldQF,QF.eval, *]

instance prog_evalBool : Prog evalBool := by unfold evalBool; code_proof

attribute [local instance] sentence_prog

theorem computed : Prog Phase.Encode.run := by
  change Prog (fun d n => evalBool (Phase.Encode.sentence d n))
  code_proof

end Row31.Machine

/-- Totality on the canonical datum codes, including extraneous input data. -/
theorem Row31.Phase.Encode.run_computable : Computable₂ Row31.Phase.Encode.run :=
  Row31.Machine.toComp₂ Row31.Machine.computed
