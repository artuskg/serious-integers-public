import row31_phasetests.QFCode
import row31_phasetests.TermOps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

def flagVal : QF → Option Bool
  | .flag b => some b
  | _ => none

instance flag_prog : Prog flagVal := by
  have h : Prog (casesQF (fun b => some b) (fun _ _ => none)
      (fun _ _ => none) (fun _ _ => none) (fun _ => none)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)

instance meet_prog : Prog QF.meet := by
  have h : Prog (fun a b => opt (flagVal a)
    (opt (flagVal b) (QF.both a b) (fun y => bif y then a else .flag false))
    (fun x => bif x then b else .flag false)) := by code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (casesm* Bool <;> rfl)

instance join_prog : Prog QF.join := by
  have h : Prog (fun a b => opt (flagVal a)
    (opt (flagVal b) (QF.either a b) (fun y => bif y then .flag true else a))
    (fun x => bif x then .flag true else b)) := by code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (casesm* Bool <;> rfl)

instance fracData : Data Frac := ⟨fun a => num (a.num,a.den)⟩
instance mk_prog : Prog Frac.mk := coded₂ Primrec₂.natPair.to_comp fun _ _ => rfl
instance num_prog : Prog Frac.num := by
  apply coded (Computable.fst.comp Computable.unpair)
  intro a
  change (Nat.pair (num a.num) (num a.den)).unpair.1 = _
  rw [Nat.unpair_pair]
instance den_prog : Prog Frac.den := by
  apply coded (Computable.snd.comp Computable.unpair)
  intro a
  change (Nat.pair (num a.num) (num a.den)).unpair.2 = _
  rw [Nat.unpair_pair]

instance branch_model {α : Type} [Model α] : Model (Branch α) :=
  fnModel (α := α → QF) (β := QF)

def give {α : Type} (x : α) : Branch α := fun k => k x
def chain {α β : Type} (x : Branch α) (f : α → Branch β) : Branch β :=
  fun k => x (fun a => f a k)

instance give_prog {α : Type} [Model α] : Prog (@give α) := by
  change Prog (fun (x : α) (k : α → QF) => k x)
  code_proof

instance chain_prog {α β : Type} [Model α] [Model β] : Prog (@chain α β) := by
  change Prog (fun (x : (α → QF) → QF) (f : α → (β → QF) → QF) (k : β → QF) =>
    x (fun a => f a k))
  code_proof

instance branch_prog : Prog branch := by
  have h : Prog (fun (t : Term) (s : Fin 3) (k : Bool → QF) =>
    opt (literal t)
      (QF.join (QF.meet (.atom t s) (k true)) (QF.meet (.flip (.atom t s)) (k false)))
      (fun n => k (signOf n == s))) := by code_proof
  apply h.change
  funext t s k
  cases t <;> rfl

instance sym_scalar : Prog scalar := by
  unfold scalar
  code_proof

instance sym_fadd : Prog fadd := by
  unfold fadd
  code_proof

instance sym_fneg : Prog fneg := by
  unfold fneg
  code_proof

instance sym_fmul : Prog fmul := by
  unfold fmul
  code_proof

instance sym_finv : Prog finv := by
  unfold finv
  code_proof

instance sym_zero : Prog zero := by
  unfold zero
  code_proof

instance sym_positive : Prog positive := by
  unfold positive
  code_proof

instance sym_fsign : Prog fsign := by
  unfold fsign
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance sym_coeff : Prog coeff := by
  unfold coeff
  code_proof

instance sym_add : Prog add := by
  unfold add
  code_proof

instance sym_scale : Prog scale := by
  unfold scale
  code_proof

instance sym_mul : Prog mul := by
  unfold mul
  code_proof

instance sym_deriv : Prog Sym.deriv := by
  unfold Sym.deriv
  code_proof

instance sym_shift : Prog Sym.shift := by
  unfold Sym.shift
  code_proof

instance expansion_prog : Prog expand := by
  have h : Prog (foldTerm (fun i => if i = 0 then [scalar 0,scalar 1] else
      [Frac.mk (.var (i-1)) (.lit 1)])
    (fun n => [scalar n]) add mul (List.map fneg)) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext t
  induction t with
  | var i => cases i <;> rfl
  | _ => simp only [foldTerm,expand, *]

end Row31.Machine
