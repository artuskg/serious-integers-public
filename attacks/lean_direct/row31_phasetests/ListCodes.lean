import row31_phasetests.Loops

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

variable {α β : Type} [Data α]

instance prog_length : Prog (@List.length α) := by
  apply coded (Primrec.list_length.to_comp.comp (Computable.ofNat (List ℕ)))
  intro l
  change (Denumerable.ofNat (List ℕ) (encode (l.map num))).length = l.length
  rw [Denumerable.ofNat_encode,List.length_map]

instance prog_get : Prog (fun (l : List α) (i : ℕ) => l[i]?) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_getElem?.comp
    ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd)).to_comp.to₂
  intro l i
  change encode ((Denumerable.ofNat (List ℕ) (encode (l.map num)))[i]?) = num (l[i]?)
  rw [Denumerable.ofNat_encode,List.getElem?_map]
  cases l[i]? <;> rfl

instance prog_take : Prog (@List.take α) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_take.comp Primrec.fst
    ((Primrec.ofNat (List ℕ)).comp Primrec.snd))).to_comp.to₂
  intro i l
  change encode ((Denumerable.ofNat (List ℕ) (encode (l.map num))).take i) =
    encode ((l.take i).map num)
  rw [Denumerable.ofNat_encode,List.map_take]

instance prog_append : Prog ((· ++ ·) : List α → List α → List α) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_append.comp
    ((Primrec.ofNat (List ℕ)).comp Primrec.fst)
    ((Primrec.ofNat (List ℕ)).comp Primrec.snd))).to_comp.to₂
  intro l r
  change encode (Denumerable.ofNat (List ℕ) (encode (l.map num)) ++
    Denumerable.ofNat (List ℕ) (encode (r.map num))) = encode ((l++r).map num)
  rw [Denumerable.ofNat_encode,Denumerable.ofNat_encode,List.map_append]

instance prog_reverse : Prog (@List.reverse α) := by
  apply coded (Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.ofNat (List ℕ)))).to_comp
  intro l
  change encode (Denumerable.ofNat (List ℕ) (encode (l.map num))).reverse =
    encode (l.reverse.map num)
  rw [Denumerable.ofNat_encode,List.map_reverse]

instance prog_getLast : Prog (@List.getLast? α) := by
  have h : Prog (fun l : List α => l[l.length - 1]?) := by code_proof
  exact h.change (by funext l; rw [List.getLast?_eq_getElem?])
instance prog_range : Prog List.range := fromComp Primrec.list_range.to_comp
instance prog_replicate : Prog (@List.replicate α) := by
  have h : Prog (fun (n : ℕ) (x : α) => Nat.repeat (List.cons x) n []) := by code_proof
  apply h.change
  funext n x
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,← ih]; rfl

def uncons : List α → Option (α × List α)
  | [] => none
  | a::l => some (a,l)
instance prog_uncons : Prog (@uncons α) := coded Computable.id (by intro x; cases x <;> rfl)

instance prog_empty : Prog (@List.isEmpty α) := by
  have h : Prog (fun l : List α => opt (uncons l) true (fun _ => false)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)

def recList (z : β) (s : α → List α → β → β) : List α → β
  | [] => z
  | a::l => s a l (recList z s l)

instance prog_recList [Model β] : Prog (@recList α β) := by
  let run (z : β) (s : α → List α → β → β) (n : ℕ) :=
    Nat.repeat (fun (f : List α → β) l => opt (uncons l) z (fun t => s t.1 t.2 (f t.2))) n (fun _ => z)
  have h' : Prog (fun (z : β) (s : α → List α → β → β) (l : List α) => run z s l.length l) := by
    unfold run
    code_proof
  apply h'.change
  funext z s l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (s a l) ih

instance prog_foldr [Model β] : Prog (@List.foldr α β) := by
  have h : Prog (fun (f : α → β → β) (z : β) => recList z (fun a _ r => f a r)) := by code_proof
  apply h.change
  funext f z l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

instance prog_foldl [Model β] : Prog (@List.foldl β α) := by
  have h : Prog (fun (f : β → α → β) (z : β) (l : List α) =>
    l.reverse.foldr (fun x y => f y x) z) := by code_proof
  exact h.change (by funext f z l; rw [List.foldr_reverse])

instance prog_map [Data β] : Prog (@List.map α β) := by
  have h : Prog (fun (f : α → β) (l : List α) => l.foldr (fun x xs => f x :: xs) []) := by code_proof
  apply h.change
  funext f l
  induction l <;> simp [*]

instance prog_flatMap [Data β] : Prog (@List.flatMap α β) := by
  have h : Prog (fun (f : α → List β) (l : List α) => l.foldr (fun x xs => f x ++ xs) []) := by
    code_proof
  apply h.change
  funext f l
  induction l <;> simp [*]

instance prog_filter : Prog (@List.filter α) := by
  have h : Prog (fun (f : α → Bool) (l : List α) =>
    l.foldr (fun x xs => bif f x then x :: xs else xs) []) := by code_proof
  apply h.change
  funext f l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.filter_cons]; cases f a <;> rfl

instance prog_or : Prog Bool.or := fromComp₂ Primrec.or.to_comp
instance prog_and : Prog Bool.and := fromComp₂ Primrec.and.to_comp
instance prog_not : Prog Bool.not := fromComp Primrec.not.to_comp
instance prog_any : Prog (@List.any α) := by
  have h : Prog (fun (l : List α) (f : α → Bool) => l.foldr (fun x b => f x || b) false) := by
    code_proof
  apply h.change
  funext l f
  induction l <;> simp [*]

end Row31.Machine
