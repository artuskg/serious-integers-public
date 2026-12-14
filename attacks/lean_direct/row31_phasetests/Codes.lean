import row31_phasetests.ProgramTactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

instance : Data ℕ := ⟨id⟩
instance : Data ℤ := ⟨encode⟩
instance : Data Bool := ⟨encode⟩
instance {n : ℕ} : Data (Fin n) := ⟨encode⟩

instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨fun p => Nat.pair (num p.1) (num p.2)⟩
instance {α : Type} [Data α] : Data (Option α) :=
  ⟨fun p => match p with | none => 0 | some a => num a + 1⟩
instance {α : Type} [Data α] : Data (List α) :=
  ⟨fun xs => encode (xs.map num)⟩
instance {α β : Type} [Data α] [Data β] : Data (α ⊕ β) :=
  ⟨fun p => match p with
    | .inl a => Nat.pair 0 (num a) + 1
    | .inr b => Nat.pair 1 (num b) + 1⟩

class Standard (α : Type) [Data α] [Primcodable α] : Prop where
  eq : ∀ x : α, num x = encode x

instance : Standard ℕ := ⟨fun _ => rfl⟩
instance : Standard ℤ := ⟨fun _ => rfl⟩
instance : Standard Bool := ⟨fun _ => rfl⟩
instance {n : ℕ} : Standard (Fin n) := ⟨fun _ => rfl⟩

variable {α β γ : Type} [Data α] [Data β] [Data γ]

lemma num_pair (a : α) (b : β) : num (a,b) = Nat.pair (num a) (num b) := rfl
lemma num_cons (a : α) (l : List α) :
    num (a::l) = Nat.pair (num a) (num l) + 1 := rfl

instance [Primcodable α] [Primcodable β] [Standard α] [Standard β] : Standard (α × β) where
  eq := by rintro ⟨a,b⟩; rw [num_pair,Standard.eq a,Standard.eq b,encode_prod_val]
instance [Primcodable α] [Standard α] : Standard (List α) where
  eq := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [num_cons,Standard.eq a,ih,encode_list_cons]

theorem coded {f : α → β} {p : ℕ → ℕ} (h : Computable p) (he : ∀ a, p (num a) = num (f a)) :
    Prog f := by
  apply direct h
  intro x n hn
  exact (congrArg p (show n = num x from hn)).trans (he x)

theorem coded₂ {f : α → β → γ} {p : ℕ → ℕ → ℕ} (h : Computable₂ p)
    (he : ∀ a b, p (num a) (num b) = num (f a b)) : Prog f := by
  apply direct₂ h
  intro x y a b ha hb
  change a = num x at ha
  change b = num y at hb
  subst a b
  exact he _ _

theorem transport {f : α → β} {g : α → γ} (h : Prog f) (e : ∀ a, num (f a) = num (g a)) :
    Prog g := by
  obtain ⟨c,hc⟩ := h.witness
  refine ⟨c,re_fn.mpr fun x n hx => ?_⟩
  obtain ⟨m,hm,he⟩ := re_fn.mp hc x n hx
  exact ⟨m,hm,(show m = num (f x) from he).trans (e x)⟩

theorem fromComp [Primcodable α] [Primcodable β] [Standard α] [Standard β]
    {f : α → β} (h : Computable f) : Prog f := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨encode c,re_fn.mpr fun x n hx => ?_⟩
  change n = num x at hx
  rw [call_code,hc,hx,Standard.eq]
  simp only [encodek]
  exact ⟨encode (f x),Part.mem_bind (Part.mem_some x) (Part.mem_map encode (Part.mem_some _)),
    (Standard.eq _).symm⟩

theorem toComp [Primcodable α] [Primcodable β] [Standard α] [Standard β] [Inhabited β]
    {f : α → β} (h : Prog f) : Computable f := by
  obtain ⟨c,hc⟩ := h.witness
  have h' := call_part.comp (Computable.const c) (Computable.encode (α := α))
  apply (h'.map (Computable.option_getD (Computable.decode.comp Computable.snd)
    (Computable.const (default : β))).to₂).of_eq_tot
  intro x
  obtain ⟨m,hm,he⟩ := re_fn.mp hc x (encode x) (Standard.eq x).symm
  have he' := (show m = num (f x) from he).trans (Standard.eq _)
  rw [he'] at hm
  simpa using Part.mem_map (fun n => (decode (α := β) n).getD default) hm

instance prod_mk : Prog (@Prod.mk α β) := coded₂ Primrec₂.natPair.to_comp fun _ _ => rfl
instance prod_fst : Prog (@Prod.fst α β) :=
  coded (Computable.fst.comp Computable.unpair) (by rintro ⟨x,y⟩; simp [num_pair])
instance prod_snd : Prog (@Prod.snd α β) :=
  coded (Computable.snd.comp Computable.unpair) (by rintro ⟨x,y⟩; simp [num_pair])
instance prog_some : Prog (@Option.some α) := coded Primrec.succ.to_comp fun _ => rfl
instance prog_cons : Prog (@List.cons α) :=
  coded₂ (Primrec.succ.comp Primrec₂.natPair).to_comp.to₂ fun _ _ => rfl
instance prog_inl : Prog (@Sum.inl α β) :=
  coded (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)).to_comp fun _ => rfl
instance prog_inr : Prog (@Sum.inr α β) :=
  coded (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)).to_comp fun _ => rfl

theorem fromComp₂ [Primcodable α] [Primcodable β] [Primcodable γ] [Standard α] [Standard β]
    [Standard γ] {f : α → β → γ} (h : Computable₂ f) : Prog f := by
  have : Prog (Function.uncurry f) := fromComp h
  change Prog (fun x y => Function.uncurry f (x,y))
  code_proof

theorem toComp₂ [Primcodable α] [Primcodable β] [Primcodable γ] [Standard α] [Standard β]
    [Standard γ] [Inhabited γ] {f : α → β → γ} (h : Prog f) : Computable₂ f := by
  have hp : Prog (fun x : α × β => f x.1 x.2) := by code_proof
  exact (toComp hp).to₂

instance nat_add : Prog ((· + ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_add.to_comp
instance nat_mul : Prog ((· * ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_mul.to_comp
instance nat_sub : Prog ((· - ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_sub.to_comp
instance nat_mod : Prog ((· % ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_mod.to_comp
instance nat_max : Prog (max : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_max.to_comp
instance nat_succ : Prog Nat.succ := fromComp Primrec.succ.to_comp

example : Prog (fun (a : ℕ) (b : ℕ) (c : ℕ) => (a + b, [a*b,c])) := by code_proof

end Row31.Machine
