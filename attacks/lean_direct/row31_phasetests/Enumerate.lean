import row31_phasetests.Scope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase.Encode
open Row31List

theorem int_diff_prim : Primrec₂ (fun x y : ℕ => Int.ofNat x - Int.ofNat y) := by
  apply (primrec_int_add.comp (primrec_int_ofNat.comp Primrec.fst)
    (primrec_int_mul.comp (Primrec.const (-1)) (primrec_int_ofNat.comp Primrec.snd))).to₂.of_eq
  intro x y
  simp [sub_eq_add_neg]

def moreVectors (B : ℕ) (ps : ℕ × List (List ℤ)) :=
  (List.range (2*B+1)).flatMap fun j => ps.2.map ((Int.ofNat j - Int.ofNat B) :: ·)

theorem vectors_prim : Primrec₂ vectors := by
  have h : Primrec₂ moreVectors := by
    unfold moreVectors
    simp only [Primrec₂]
    apply Primrec.list_flatMap
    · exact Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    simp only [Primrec₂]
    apply Primrec.list_map
    · exact Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_cons.comp (int_diff_prim.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd).to₂
  apply (Primrec.nat_rec (Primrec.const [[]]) h).of_eq
  intro B n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => moreVectors B (n,t)) ih

/-- A finite dynamic program for patterns. At level n every residual
capacity up to K is available by an ordinary list lookup. -/
abbrev Table := List (List Pattern)
def extend (t : Table) (k : ℕ) : List Pattern :=
  [] :: (List.range k).flatMap fun j => [true,false].flatMap fun b =>
    (t.getD (k-(j+1)) []).map ((j,b) :: ·)

def layer (K : ℕ) (t : ℕ × Table) := (List.range (K+1)).map (extend t.2)
def initial (K : ℕ) : Table := (List.range (K+1)).map (fun _ => [[]])
def table (K n : ℕ) : Table := Nat.rec (initial K) (fun i t => layer K (i,t)) n

theorem lookup_table (K n k : ℕ) (hk : k ≤ K) : (table K n).getD k [] = shapes n k := by
  induction n generalizing k with
  | zero =>
    change (initial K).getD k [] = _
    simp [initial,List.getD,show k < K+1 by omega,shapes]
  | succ n ih =>
    change (layer K (n,table K n)).getD k [] = _
    simp only [layer,List.getD,List.getElem?_map,List.getElem?_range,
      show k < K+1 by omega,Option.map_some,Option.getD_some]
    rw [extend,shapes]
    have hh (j : ℕ) : (table K n).getD (k-(j+1)) [] = shapes n (k-(j+1)) := ih _ (by omega)
    simp_rw [hh]

theorem extend_prim : Primrec₂ extend := by
  unfold extend
  simp only [Primrec₂]
  apply Primrec.list_cons.comp (Primrec.const [])
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd)
  simp only [Primrec₂]
  apply Primrec.list_flatMap (Primrec.const [true,false])
  simp only [Primrec₂]
  apply Primrec.list_map
  · exact (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  · exact (Primrec.list_cons.comp
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
      Primrec.snd).to₂

theorem shapes_prim : Primrec₂ shapes := by
  have h₀ : Primrec initial :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ) (Primrec.const [[]]).to₂
  have h₁ : Primrec₂ layer :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (extend_prim.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂
  have h : Primrec₂ table := Primrec.nat_rec h₀ h₁
  exact ((Primrec.list_getD []).comp (h.comp Primrec.snd Primrec.fst) Primrec.snd).to₂.of_eq
    (fun n k => lookup_table k n k le_rfl)

theorem box_list_prim :
    Primrec₂ (fun (d : Datum) (s : ℕ) => vectors (radius d s) s) :=
  (vectors_prim.comp radius_prim Primrec.snd).to₂

end Row31.Phase.Encode
