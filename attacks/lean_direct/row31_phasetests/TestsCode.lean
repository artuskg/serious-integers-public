import row31_phasetests.ListCodes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Row31List Hermite

def same {α : Type} [DecidableEq α] (a b : α) := decide (a = b)
def below (a b : ℕ) := decide (a < b)
def atMost (a b : ℕ) := decide (a ≤ b)
def negative (a : ℤ) := decide (a < 0)
def member (a : ℕ) (l : List ℕ) := l.any (fun b => same a b)
def posInt (a : ℤ) := decide (0 < a)

variable {α : Type} [Data α] [Primcodable α] [Standard α] [DecidableEq α]

instance same_prog : Prog (@same α _) := fromComp₂ Primrec.eq.decide.to_comp
instance below_prog : Prog below := fromComp₂ Primrec.nat_lt.decide.to_comp
instance atMost_prog : Prog atMost := fromComp₂ Primrec.nat_le.decide.to_comp
instance negative_prog : Prog negative :=
  fromComp (int_nonneg_primrec.not.decide.to_comp.of_eq (by intro a; simp [negative]))
instance member_prog : Prog member := by unfold member; code_proof
instance posInt_prog : Prog posInt := by
  have h : Prog (fun a : ℤ => !negative a && !same a 0) := by code_proof
  apply h.change
  funext a
  apply Bool.eq_iff_iff.mpr
  simp [negative,same,posInt]
  omega

instance beq_prog [BEq α] [LawfulBEq α] : Prog ((· == ·) : α → α → Bool) := by
  apply (same_prog (α := α)).change
  funext a b
  exact Bool.eq_iff_iff.mpr (by simp [same])

instance bne_prog [BEq α] [LawfulBEq α] : Prog ((· != ·) : α → α → Bool) := by
  have h : Prog (fun a b : α => !(a == b)) := by code_proof
  exact h.change (by funext a b; rfl)

instance natCast_prog : Prog ((↑) : ℕ → ℤ) := fromComp primrec_int_ofNat.to_comp
instance ofNat_prog : Prog Int.ofNat := fromComp primrec_int_ofNat.to_comp
instance int_add : Prog ((· + ·) : ℤ → ℤ → ℤ) := fromComp₂ primrec_int_add.to_comp
instance int_mul : Prog ((· * ·) : ℤ → ℤ → ℤ) := fromComp₂ primrec_int_mul.to_comp
instance int_neg : Prog ((-·) : ℤ → ℤ) := by
  have h : Prog (fun a : ℤ => (-1)*a) := by code_proof
  exact h.change (by funext a; simp)
instance int_sub : Prog ((· - ·) : ℤ → ℤ → ℤ) := by
  have h : Prog (fun a b : ℤ => a + -b) := by code_proof
  exact h.change (by funext a b; rw [sub_eq_add_neg])
instance natAbs_prog : Prog Int.natAbs := fromComp primrec_int_natAbs.to_comp
instance fin_val {n : ℕ} : Prog (@Fin.val n) := fromComp Primrec.fin_val.to_comp

lemma d_eq {α : Type} [DecidableEq α] (a b : α) : decide (a = b) = same a b := rfl
lemma d_lt (a b : ℕ) : decide (a < b) = below a b := rfl
lemma d_le (a b : ℕ) : decide (a ≤ b) = atMost a b := rfl
lemma d_neg (a : ℤ) : decide (a < 0) = negative a := rfl
lemma d_pos (a : ℤ) : decide (0 < a) = posInt a := rfl
lemma d_mem (a : ℕ) (l : List ℕ) : decide (a ∈ l) = member a l := by
  exact Bool.eq_iff_iff.mpr (by simp [member,same])
lemma d_or (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by simp
lemma d_and (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by simp

instance node_prog : Prog node := by unfold node; code_proof
instance sign_prog : Prog (signOf (K := ℤ)) := by
  unfold signOf
  simp only [← Bool.cond_decide,d_eq,d_neg]
  code_proof

instance inv_prog : Prog inv2 := by
  have h : Prog (fun a b : Fin 3 =>
    bif same a 1 then bif same b 0 then (2:ℤ) else bif same b 1 then 0 else -2
    else bif same b 0 then 0 else bif same b 1 then node a else 1) := by code_proof
  apply h.change
  funext a b
  fin_cases a <;> fin_cases b <;> decide

instance radius_prog : Prog Phase.radius := fromComp₂ Phase.radius_prim.to_comp
instance value_prog : Prog value := fromComp₂ value_comp
instance shapes_prog : Prog Phase.Encode.shapes := fromComp₂ Phase.Encode.shapes_prim.to_comp
instance vectors_prog : Prog Phase.Encode.vectors := fromComp₂ Phase.Encode.vectors_prim.to_comp

end Row31.Machine
