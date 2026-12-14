import row31_phasetests.Codes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Row31List

instance prog_num {α : Type} [Data α] : Prog (@num α _) :=
  coded Computable.id fun _ => rfl

instance conditional {α : Type} [Model α] : Prog (@cond α) := by
  let choose := fun p : (ℕ × ℕ) × ℕ =>
    bif decide (p.1.1 = encode true) then p.1.2 else p.2
  have hc : Computable choose :=
    (Primrec.cond (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const (encode true))).decide (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
  apply track₃ hc.partrec
  intro b x y n i j hn hi hj
  change n = encode b at hn
  subst n
  cases b
  · exact ⟨j,Part.mem_some _,hj⟩
  · exact ⟨i,Part.mem_some _,hi⟩

instance elim {α β γ : Type} [Data α] [Data β] [Model γ] :
    Prog (@Sum.elim α β γ) := by
  let pc (p : (ℕ × ℕ) × ℕ) :=
    call (bif decide (p.2.pred.unpair.1 = 0) then p.1.1 else p.1.2) p.2.pred.unpair.2
  have hd : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2.pred.unpair) :=
    Primrec.unpair.comp (Primrec.pred.comp Primrec.snd)
  have h : Partrec pc := call_part.comp
    (Primrec.cond (Primrec.eq.comp (Primrec.fst.comp hd) (Primrec.const 0)).decide
      (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).to_comp
    (Primrec.snd.comp hd).to_comp
  apply track₃ h
  intro f g s a b n hf hg hs
  change n = num s at hs
  subst n
  cases s with
  | inl x =>
    change ∃ d ∈ pc ((a,b),Nat.pair 0 (num x)+1), Re (f x) d
    simpa [pc] using re_fn.mp hf x (num x) rfl
  | inr x =>
    change ∃ d ∈ pc ((a,b),Nat.pair 1 (num x)+1), Re (g x) d
    simpa [pc] using re_fn.mp hg x (num x) rfl

def loop {α : Type} (base : α) (step : ℕ → α → α) (n : ℕ) : α :=
  Nat.rec base step n

/-- Higher-order primitive recursion via partial recursion on the integer
codes. A step can itself return a continuation, realized by a new code. -/
instance prog_loop {α : Type} [Model α] : Prog (@loop α) := by
  let step := fun (p : (ℕ × ℕ) × ℕ) (s : ℕ × ℕ) => (call p.1.2 s.1).bind fun e => call e s.2
  have hs : Partrec₂ step :=
    ((call_part.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp Computable.snd)).bind
      (call_part.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).to₂
  apply track₃ (Partrec.nat_rec Computable.snd (Computable.fst.comp Computable.fst).partrec hs)
  intro base f n a b c ha hb hc
  change c = n at hc
  subst c
  let run : ℕ → Part ℕ := Nat.rec (Part.some a)
    (fun i t => t.bind fun j => (call b i).bind fun e => call e j)
  change ∃ d ∈ run n, Re (loop base f n) d
  induction n with
  | zero => exact ⟨a,Part.mem_some _,ha⟩
  | succ n ih =>
    obtain ⟨j,hj,hj'⟩ := ih
    obtain ⟨e,he,he'⟩ := re_fn.mp hb n n rfl
    obtain ⟨r,hr,hr'⟩ := re_fn.mp he' _ _ hj'
    exact ⟨r,Part.mem_bind hj (Part.mem_bind he hr),hr'⟩

instance repeat_prog {α : Type} [Model α] : Prog (@Nat.repeat α) := by
  have h : Prog (fun (f : α → α) (n : ℕ) (x : α) => loop x (fun _ => f) n) := by code_proof
  apply h.change
  funext f n x
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

def optView {α : Type} : Option α → Bool ⊕ α
  | none => .inl false
  | some x => .inr x

instance prog_view {α : Type} [Data α] : Prog (@optView α) := by
  let p (n : ℕ) := bif decide (n = 0) then Nat.pair 0 (num false) + 1
    else Nat.pair 1 n.pred + 1
  have h : Computable p :=
    (Primrec.cond (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide (Primrec.const _)
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.pred))).to_comp
  apply coded h
  intro x
  cases x <;> rfl

def opt {α β : Type} (x : Option α) (z : β) (f : α → β) :=
  Sum.elim (fun _ => z) f (optView x)
@[simp] lemma opt_none {α β : Type} (z : β) (f : α → β) : opt none z f = z := rfl
@[simp] lemma opt_some {α β : Type} (x : α) (z : β) (f : α → β) : opt (some x) z f = f x := rfl
instance prog_opt {α β : Type} [Data α] [Model β] : Prog (@opt α β) := by
  unfold opt
  code_proof
instance prog_getD {α : Type} [Data α] : Prog (@Option.getD α) := by
  have h : Prog (fun (x : Option α) (b : α) => opt x b (fun a => a)) := by code_proof
  exact h.change (by funext x b; cases x <;> rfl)
instance prog_isSome {α : Type} [Data α] : Prog (@Option.isSome α) := by
  have h : Prog (fun x : Option α => opt x false (fun _ => true)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)
instance prog_optionMap {α β : Type} [Data α] [Data β] : Prog (@Option.map α β) := by
  have h : Prog (fun (f : α → β) (x : Option α) => opt x none (fun a => some (f a))) := by code_proof
  exact h.change (by funext f x; cases x <;> rfl)

end Row31.Machine
