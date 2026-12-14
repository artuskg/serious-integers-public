import row31_phasetests.Enumerate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable Nat.Partrec

/-! A logical relation for ordinary partial-recursive codes. A function code
need only terminate on codes realizing arguments. No encoding or equality
test for the set of all functions is used. -/

class Data (α : Type) where
  num : α → ℕ
export Data (num)

class Model (α : Type) where
  Re : α → ℕ → Prop
export Model (Re)

instance (priority := low) dataModel {α : Type} [Data α] : Model α :=
  ⟨fun x e => e = num x⟩

def call (e n : ℕ) := (Denumerable.ofNat Code e).eval n

theorem call_part : Partrec₂ call :=
  (Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd).to₂

lemma call_code (c : Code) (x : ℕ) : call (encode c) x = c.eval x := by
  rw [call,Denumerable.ofNat_encode]

instance fnModel {α β : Type} [Model α] [Model β] : Model (α → β) :=
  ⟨fun f e => ∀ x n, Re x n → ∃ m ∈ call e n, Re (f x) m⟩

class Prog {α : Type} [Model α] (x : α) : Prop where
  witness : ∃ e, Re x e

instance dataProg {α : Type} [Data α] (x : α) : Prog x := ⟨num x,rfl⟩

structure Ctx (α β : Type) where
  left : α
  right : β

instance ctxModel {α β : Type} [Model α] [Model β] : Model (Ctx α β) :=
  ⟨fun p n => Re p.left n.unpair.1 ∧ Re p.right n.unpair.2⟩

def specialize (c : Code) (x : ℕ) := encode (c.curry x)

lemma specialize_comp (c : Code) : Computable (specialize c) :=
  Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)

lemma call_specialize (c : Code) (x y : ℕ) :
    call (specialize c x) y = c.eval (Nat.pair x y) := by
  rw [specialize,call_code,Code.eval_curry]

variable {α β γ δ : Type} [Model α] [Model β] [Model γ] [Model δ]

lemma re_fn {f : α → β} {e : ℕ} :
    Re f e ↔ ∀ x n, Re x n → ∃ m ∈ call e n, Re (f x) m := Iff.rfl

theorem track {f : α → β} {p : ℕ →. ℕ} (h : Partrec p)
    (spec : ∀ x a, Re x a → ∃ b ∈ p a, Re (f x) b) : Prog f := by
  obtain ⟨c,he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨encode c,re_fn.mpr fun x a ha => ?_⟩
  rw [call_code,he]
  exact spec x a ha

theorem direct {f : α → β} {p : ℕ → ℕ} (h : Computable p)
    (spec : ∀ x a, Re x a → Re (f x) (p a)) : Prog f :=
  track h.partrec fun x a ha => ⟨p a,Part.mem_some _,spec x a ha⟩

theorem curry (f : α → β → γ) (h : Prog (fun p : Ctx α β => f p.left p.right)) :
    Prog f := by
  obtain ⟨e,he⟩ := h.witness
  let c := Denumerable.ofNat Code e
  refine direct (specialize_comp c) fun x a ha => re_fn.mpr fun y b hb => ?_
  rw [call_specialize]
  exact re_fn.mp he ⟨x,y⟩ (Nat.pair a b) (by
    change Re x (Nat.pair a b).unpair.1 ∧ Re y (Nat.pair a b).unpair.2
    rw [Nat.unpair_pair]
    exact ⟨ha,hb⟩)

theorem app {f : α → β → γ} {g : α → β} (hf : Prog f) (hg : Prog g) :
    Prog (fun a => f a (g a)) := by
  obtain ⟨e,he⟩ := hf.witness
  obtain ⟨d,hd⟩ := hg.witness
  have h₁ : Partrec (call e) := call_part.comp (Computable.const _) Computable.id
  have h₂ : Partrec₂ (fun n i => (call d n).bind (call i)) :=
    ((call_part.comp (Computable.const d) Computable.fst).bind
      (call_part.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂
  apply track (h₁.bind h₂)
  intro x n hx
  obtain ⟨i,hi,hi'⟩ := re_fn.mp he x n hx
  obtain ⟨j,hj,hj'⟩ := re_fn.mp hd x n hx
  obtain ⟨k,hk,hk'⟩ := re_fn.mp hi' _ _ hj'
  exact ⟨k,Part.mem_bind hi (Part.mem_bind hj hk),hk'⟩

theorem constant (α : Type) [Model α] {b : β} (h : Prog b) : Prog (fun _ : α => b) := by
  obtain ⟨n,hn⟩ := h.witness
  exact direct (Computable.const n) fun _ _ _ => hn

instance progId : Prog (fun x : α => x) := direct Computable.id fun _ _ hx => hx
instance progLeft : Prog (@Ctx.left α β) :=
  direct (Computable.fst.comp Computable.unpair) fun _ _ h =>
    (show _ ∧ _ from h).1
instance progRight : Prog (@Ctx.right α β) :=
  direct (Computable.snd.comp Computable.unpair) fun _ _ h =>
    (show _ ∧ _ from h).2

theorem track₂ {f : α → β → γ} {p : ℕ → ℕ →. ℕ} (h : Partrec₂ p)
    (spec : ∀ x y a b, Re x a → Re y b → ∃ c ∈ p a b, Re (f x y) c) : Prog f := by
  apply curry
  apply track (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
  intro x n hx
  exact spec x.left x.right _ _ (And.left hx) (And.right hx)

theorem track₃ {f : α → β → γ → δ} {p : (ℕ × ℕ) × ℕ →. ℕ} (h : Partrec p)
    (spec : ∀ x y z a b c, Re x a → Re y b → Re z c →
      ∃ d ∈ p ((a,b),c), Re (f x y z) d) : Prog f := by
  apply curry
  apply track₂ (h.comp ((Computable.unpair.comp Computable.fst).pair Computable.snd)).to₂
  intro t z n c ht hc
  exact spec t.left t.right z _ _ _ (And.left ht) (And.right ht) hc

theorem direct₂ {f : α → β → γ} {p : ℕ → ℕ → ℕ} (h : Computable₂ p)
    (spec : ∀ x y a b, Re x a → Re y b → Re (f x y) (p a b)) : Prog f :=
  track₂ h.partrec₂ fun x y a b ha hb => ⟨_,Part.mem_some _,spec x y a b ha hb⟩

theorem Prog.change {x y : α} (h : Prog x) (e : x = y) : Prog y := e ▸ h

end Row31.Machine
