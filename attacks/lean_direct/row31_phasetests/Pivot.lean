import row31_phasetests.Squarefree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ}

def diagFirst (n : ℕ) := (List.range n).map (fun i => (i,i))
def allPairs (n : ℕ) := (List.range n).flatMap fun i => (List.range n).map (i,·)
def rest (n i : ℕ) := (List.range n).filter (· != i)
def tableOf (l : List ℕ) (f : ℕ → ℕ → Frac) := l.map fun k => l.map (f k)
def column (A : Mat) (i j k : ℕ) :=
  if i = j then atIJ A k i else fadd (atIJ A k i) (atIJ A k j)
def pivot (A : Mat) (i j : ℕ) :=
  if i = j then column A i j i else fadd (column A i j i) (column A i j j)
def schur (A : Mat) (i j k m : ℕ) :=
  fadd (atIJ A k m) (fneg (fmul (fmul (column A i j k) (column A i j m)) (finv (pivot A i j))))

lemma mem_rest (k : ℕ) : k ∈ rest n i ↔ k < n ∧ k ≠ i := by simp [rest]
lemma len_rest (hi : i < n) : (rest n i).length = n-1 := by
  have he : (rest n i).toFinset = (Finset.range n).erase i := by
    ext k
    simp [mem_rest,and_comm]
  have hd : (rest n i).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hd,he,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi),Finset.card_range]

def index (l : List ℕ) (k : ℕ) := l[k]?.getD 0
lemma index_mem {l : List ℕ} (h : i < l.length) : index l i ∈ l := by
  simp only [index,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
lemma index_onto {l : List ℕ} (h : i ∈ l) : ∃ k < l.length, index l k = i := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨k,hk,by simp [index,hk,he]⟩

lemma at_table {l : List ℕ} (f : ℕ → ℕ → Frac) (hi : i < l.length) (hj : j < l.length) :
    atIJ (tableOf l f) i j = f (index l i) (index l j) := by
  simp [atIJ,tableOf,coeff,index,hi,hj]

lemma scan (xs ys : List (ℕ × ℕ)) (k : Option (ℕ × ℕ) → QF)
    (hv : ∀ t ∈ xs, Valid v (atIJ A t.1 t.2)) :
    ((∀ t ∈ xs, (atIJ A t.1 t.2).val v = 0) ∧
       (pick A (xs ++ ys) k).eval v = (pick A ys k).eval v) ∨
    ∃ t ∈ xs, (atIJ A t.1 t.2).val v ≠ 0 ∧
       (pick A (xs ++ ys) k).eval v = (k (some t)).eval v := by
  induction xs with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons t xs ih =>
    obtain ⟨i,j⟩ := t
    rw [List.forall_mem_cons] at hv
    have he : pick A (((i,j)::xs) ++ ys) k =
        zero (atIJ A i j) (fun b => if b then pick A (xs ++ ys) k else k (some (i,j))) := by
      rw [List.cons_append,pick]
      apply congrArg (zero _)
      funext b
      cases b <;> rfl
    rw [he,zero_eval hv.1]
    by_cases h : (atIJ A i j).val v = 0
    · simp only [h,decide_true,↓reduceIte]
      rcases ih hv.2 with ⟨hz,hk⟩|⟨t,ht,hn,hk⟩
      · exact .inl ⟨List.forall_mem_cons.mpr ⟨h,hz⟩,hk⟩
      · exact .inr ⟨t,List.mem_cons_of_mem _ ht,hn,hk⟩
    · exact .inr ⟨(i,j),List.mem_cons_self,h,by simp [h]⟩

def Hit (v : ℕ → ℝ) (A : Mat) (n i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ (atIJ A i j).val v ≠ 0 ∧
    (i ≠ j → ∀ k < n, (atIJ A k k).val v = 0)

theorem pick_spec (k : Option (ℕ × ℕ) → QF) (hv : ∀ i < n, ∀ j < n, Valid v (atIJ A i j)) :
    let e := (pick A (diagFirst n ++ allPairs n) k).eval v
    ((∀ i < n, ∀ j < n, (atIJ A i j).val v = 0) ∧ e = (k none).eval v) ∨
      ∃ i j, Hit v A n i j ∧ e = (k (some (i,j))).eval v := by
  have dm (t : ℕ × ℕ) : t ∈ diagFirst n ↔ t.1 < n ∧ t.1 = t.2 := by
    rcases t with ⟨i,j⟩; simp [diagFirst]; grind
  have am (t : ℕ × ℕ) : t ∈ allPairs n ↔ t.1 < n ∧ t.2 < n := by
    rcases t with ⟨i,j⟩; simp [allPairs]
  rcases scan (diagFirst n) (allPairs n) k
    (fun t ht => hv _ ((dm t).mp ht).1 _ (((dm t).mp ht).2 ▸ ((dm t).mp ht).1)) with
      ⟨hd,he⟩|⟨⟨i,j⟩,ht,hz,he⟩
  · rcases scan (allPairs n) [] k
      (fun t ht => hv _ ((am t).mp ht).1 _ ((am t).mp ht).2) with ⟨ha,hk⟩|⟨⟨i,j⟩,ht,hn,hk⟩
    · rw [List.append_nil] at hk
      exact .inl ⟨fun i hi j hj => ha (i,j) ((am _).mpr ⟨hi,hj⟩),he.trans hk⟩
    · rw [List.append_nil] at hk
      obtain ⟨hi,hj⟩ := (am _).mp ht
      exact .inr ⟨i,j,⟨hi,hj,hn,fun _ l hl => hd (l,l) ((dm _).mpr ⟨hl,rfl⟩)⟩,he.trans hk⟩
  · obtain ⟨hi,hij⟩ := (dm _).mp ht
    change i = j at hij
    subst j
    exact .inr ⟨i,i,⟨hi,hi,hz,fun h => (h rfl).elim⟩,he⟩

def nextPivot (A : Mat) (n : ℕ) (k : ℤ → QF) : Option (ℕ × ℕ) → QF
  | none => k 0
  | some (i,j) => fsign (pivot A i j) fun s =>
    if s = 0 then k 0 else inertia n (tableOf (rest A.length i) (schur A i j)) (fun r => k (s+r))

lemma inertia_step (A : Mat) (n : ℕ) (k : ℤ → QF) :
    inertia (n+1) A k =
    pick A (diagFirst A.length ++ allPairs A.length) (nextPivot A n k) := by
  rw [inertia]
  apply congrArg (pick A (diagFirst A.length ++ allPairs A.length))
  funext t
  rcases t with _|⟨i,j⟩
  · rfl
  · rw [nextPivot]
    change fsign (pivot A i j) (fun s => ((if s = 0 then (pure 0 : Branch ℤ) else
      (do return s + (← inertia n (tableOf (rest A.length i) (schur A i j))))) k)) = _
    apply congrArg (fsign (pivot A i j))
    funext s
    by_cases hs : s = 0 <;> simp only [hs,↓reduceIte] <;> rfl

end Row31.Hermite.Sym
end
