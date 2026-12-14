import row31_phasetests.BranchCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance trimRev_prog : Prog trimRev := by
  have h : Prog (recList (give ([] : Poly)) (fun a t r =>
      chain (zero a) (fun b => if b then r else give (a::t).reverse))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext p
  induction p with
  | nil => rfl
  | cons a p ih => rw [recList,ih,trimRev]; rfl

instance trim_prog : Prog trim := by unfold trim; code_proof

instance monic_prog : Prog monic := by
  have h : Prog (fun p => chain (trim p) (fun t =>
      opt t.getLast? (give []) (fun a => give (scale (finv a) t)))) := by code_proof
  apply h.change
  funext p k
  change trim p (fun t => opt t.getLast? (give []) (fun a => give (scale (finv a) t)) k) = _
  unfold monic
  apply congrArg (trim p)
  funext t
  dsimp only
  cases t.getLast? <;> rfl

def divStep (q : Poly) (f : Poly → Poly × Poly) (p : Poly) : Poly × Poly :=
  if q.length > p.length ∨ q.length = 0 then ([],p) else
    let a := coeff p (p.length-1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (Sym.shift q e))).take (p.length-1)
    let z := f r
    (add (Sym.shift [a] e) z.1,z.2)

instance divStep_prog : Prog divStep := by
  unfold divStep
  simp only [← Bool.cond_decide,d_or,gt_iff_lt,d_eq,d_lt]
  code_proof

instance divAux_prog : Prog divAux := by
  have h : Prog (fun q n => Nat.repeat (divStep q) n (fun p => ([],p))) := by code_proof
  apply h.change
  funext q n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext p
    rw [divAux]
    rfl

instance divide_prog : Prog divide := by unfold divide; code_proof

def gcdStep (f : Poly → Poly → Branch Poly) (p q : Poly) :=
  chain (monic q) (fun t => if t.isEmpty then monic p else f t (divide p t).2)

instance gcdStep_prog : Prog gcdStep := by
  unfold gcdStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance gcd_prog : Prog Sym.gcd := by
  have h : Prog (fun n => Nat.repeat gcdStep n (fun p _ => monic p)) := by code_proof
  apply h.change
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext p q
    rw [Sym.gcd]
    rfl

instance squarefree_prog : Prog Sym.squarefree := by
  change Prog (fun p => chain (trim p) (fun t => chain (Sym.gcd (t.length+1) t (Sym.deriv t))
    (fun g => monic (divide t g).1)))
  code_proof

instance trace_prog : Prog Sym.trace := by unfold Sym.trace; code_proof
instance atIJ_prog : Prog atIJ := by unfold atIJ; code_proof

instance pick_prog : Prog pick := by
  have h : Prog (fun A => recList (give (none : Option (ℕ × ℕ))) (fun t _ r =>
      chain (zero (atIJ A t.1 t.2)) (fun b => if b then r else give (some t)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext A xs
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨i,j⟩ := t
    rw [recList,ih,pick]
    rfl

end Row31.Machine
