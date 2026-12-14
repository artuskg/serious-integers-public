import row31_phasetests.Polys

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
abbrev Family := List (Poly × Fin 3)
variable (v : ℕ → ℝ)
def last (p : Poly) := p.getLast?.getD (scalar 0)

def Trimmed (p : Poly) : Prop :=
  Plain v p ∧ (p ≠ [] → (last p).num.val v ≠ 0)

def Good (ps : Family) : Prop := ∀ a ∈ ps, Trimmed v a.1

lemma last_coeff (p : Poly) :
    (read v p).coeff (p.length-1) = (last p).num.val v := by
  rw [read_coeff,last,List.getLast?_eq_getElem?]
  rfl

lemma degree {p : Poly} (h : Trimmed v p) : (read v p).natDegree = p.length-1 := by
  by_cases hp : p = []
  · simp [hp,read]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    ((last_coeff v p).symm ▸ h.2 hp)
  intro i hi
  have hl : p.length ≤ i := by omega
  rw [read_coeff]
  simp [coeff,List.getElem?_eq_none hl]

lemma not_zero {p : Poly} (h : Trimmed v p) (hp : p ≠ []) : read v p ≠ 0 := by
  intro he
  apply h.2 hp
  rw [← last_coeff,he,coeff_zero]

lemma read_snoc (p : Poly) (a : Frac) (ha : a.num.val v = 0) :
    read v (p ++ [a]) = read v p := by
  induction p <;> simp [read, *]

lemma trim_rev (p : Poly) (hp : Plain v p) (k : Poly → QF) :
    ∃ t, Trimmed v t ∧ read v t = read v p.reverse ∧
      (trimRev p k).eval v = (k t).eval v := by
  induction p with
  | nil => exact ⟨[],by simp [Trimmed,Plain],rfl,rfl⟩
  | cons a p ih =>
    have eq : trimRev (a::p) k =
        branch a.num 1 (fun b => if b then trimRev p k else k (a::p).reverse) := by
      rw [trimRev]
      unfold zero
      apply congrArg (branch a.num 1)
      funext b
      cases b <;> rfl
    rw [eq,branch_eval]
    by_cases ha : a.num.val v = 0
    · obtain ⟨t,ht,hr,he⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact ⟨t,ht,by rw [List.reverse_cons,read_snoc v _ _ ha,hr],by simpa [ha,signOf] using he⟩
    · have hs : signOf (a.num.val v) ≠ 1 := by unfold signOf; split_ifs <;> decide
      refine ⟨(a::p).reverse,⟨fun x hx => hp x (List.mem_reverse.mp hx),?_⟩,rfl,?_⟩
      · simp [last,ha]
      · simp [hs]

lemma trim_spec (p : Poly) (hp : Plain v p) (k : Poly → QF) :
    ∃ t, Trimmed v t ∧ read v t = read v p ∧ (trim p k).eval v = (k t).eval v := by
  simpa only [List.reverse_reverse,trim] using trim_rev v p.reverse
    (fun x hx => hp x (List.mem_reverse.mp hx)) k

def accepts (ps : Family) (x : ℝ) : Prop :=
  ∀ a ∈ ps, signOf ((read v a.1).eval x) = a.2

def ready (c : Clause) := process (c.map fun a => (expand a.1,a.2))

theorem process_spec (c : Clause) (k : Family → QF) :
    ∃ ps, Good v ps ∧ (∀ x : ℝ, accepts v ps x ↔ matchesAt (fun i => Nat.casesOn i x v) c) ∧
      (ready c k).eval v = (k ps).eval v := by
  induction c generalizing k with
  | nil => exact ⟨[],by simp [Good],by simp [accepts,matchesAt],rfl⟩
  | cons a c ih =>
    let f := fun t => ready c (fun ps => k ((t,a.2)::ps))
    obtain ⟨t,ht,hr,he⟩ := trim_spec v (expand a.1) (plain_expand v a.1) f
    obtain ⟨ps,hps,hx,hk⟩ := ih (fun ps => k ((t,a.2)::ps))
    refine ⟨(t,a.2)::ps,?_,?_,he.trans hk⟩
    · simp only [Good,List.forall_mem_cons]; exact ⟨ht,hps⟩
    · intro x
      have h := hx x
      simp only [accepts,matchesAt,List.forall_mem_cons,hr,read_expand] at h ⊢
      rw [h]

def endSign (neg : Bool) (p : ℝ[X]) : Fin 3 :=
  signOf (if neg then p.leadingCoeff * (-1 : ℝ)^p.natDegree else p.leadingCoeff)

def endMatch (neg : Bool) (ps : Family) : Prop :=
  ∀ a ∈ ps, endSign neg (read v a.1) = a.2

lemma node_inj {s t : Fin 3} : node s = node t ↔ s = t := by
  simp [node,Fin.ext_iff]

lemma flip_node (x : ℝ) : node (signOf (-x)) = -node (signOf x) := by
  rcases lt_trichotomy x 0 with h|h|h
  · norm_num [signOf,node,h,h.ne,h.not_gt]
  · simp [signOf,node,h]
  · norm_num [signOf,node,h,h.ne',h.not_gt]

lemma last_sign {p : Poly} (ht : Trimmed v p) (neg : Bool) :
    (if neg && (p.length-1) % 2 == 1 then -node (signOf ((last p).val v))
     else node (signOf ((last p).val v))) = node (endSign neg (read v p)) := by
  have he : (last p).val v = (read v p).leadingCoeff := by
    rw [leadingCoeff,degree v ht,last_coeff,Frac.val]
    have hd : (last p).den.val v = 1 := by
      rw [last,List.getLast?_eq_getElem?]; exact coeff_den v ht.1 _
    rw [hd,div_one]
  rw [he,endSign,degree v ht]
  cases neg
  · simp
  · rcases Nat.even_or_odd (p.length-1) with h|h
    · simp [h.neg_one_pow,Nat.even_iff.mp h]
    · simp [h.neg_one_pow,Nat.odd_iff.mp h,flip_node]

lemma tail_spec (neg : Bool) (ps : Family) (hps : Good v ps) (k : Bool → QF) :
    ∃ b, (b = true ↔ endMatch v neg ps) ∧ (tail neg ps k).eval v = (k b).eval v := by
  induction ps with
  | nil => exact ⟨true,by simp [endMatch],rfl⟩
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    simp only [Good,List.forall_mem_cons] at hps
    have hd : (last p).den.val v ≠ 0 := by
      rw [last,List.getLast?_eq_getElem?]
      exact (coeff_den v hps.1.1 _).trans_ne one_ne_zero
    let f := fun a : ℤ => if (if neg && (p.length-1) % 2 == 1 then -a else a) = node s
      then tail neg ps k else k false
    have he : tail neg ((p,s)::ps) k = fsign (last p) f := by
      rw [tail]
      apply congrArg (fsign (last p))
      funext b
      dsimp only [f]
      split_ifs <;> rfl
    rw [he,fsign_eval v _ hd]
    unfold f
    simp only [last_sign v hps.1,node_inj]
    by_cases h : endSign neg (read v p) = s
    · obtain ⟨b,hb,hk⟩ := ih hps.2
      exact ⟨b,by simpa [endMatch,h] using hb,by simpa [h] using hk⟩
    · exact ⟨false,by simp [endMatch,h],by simp [h]⟩

end Row31.Hermite.Sym
end
