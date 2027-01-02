import Frozen

/- All cancellations below take place over the integers. No upper bound
   on any position cardinality is used until after the channel sum. -/
private theorem coverage {n r t : ℕ} (B : Frozen.Book n r t) {S : Frozen.States B}
    (y : Frozen.Records B S) (h : Frozen.Accept B y) : Frozen.Cover B y := by
  intro x
  let k := Frozen.count B y
  have cancel : (∑ d, ∑ a, (k d : ℤ) * B.flux d a * B.mark a x) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a ha
    rw [← Finset.sum_mul]
    have balance : (∑ d, (k d : ℤ) * B.flux d a) = 0 := h.2.2 a
    rw [balance, zero_mul]
  have tiled : (∑ d, k d * B.hit d x) = ∑ d, k d * B.top d x := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum, Nat.cast_mul]
    calc
      _ = ∑ d, ((k d : ℤ) * (B.top d x : ℤ) +
                ∑ a, (k d : ℤ) * B.flux d a * B.mark a x) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [B.pieces d x, mul_add, Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by rw [Finset.sum_add_distrib, cancel, add_zero]
  refine ⟨tiled, ?_⟩
  calc
    _ = ∑ d, k d * B.top d x := tiled
    _ ≤ ∑ d, k d * B.roots d :=
      Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (B.small d x)
    _ = 1 := h.2.1

private theorem noSheets {n r t : ℕ} (B : Frozen.Book n r t) {S : Frozen.States B}
    (y : Frozen.Records B S) (cov : Frozen.Cover B y) (d : Fin n) :
    Frozen.count B y d ≤ 1 := by
  obtain ⟨x, hx⟩ := B.live d
  calc
    Frozen.count B y d = Frozen.count B y d * 1 := (Nat.mul_one _).symm
    _ ≤ Frozen.count B y d * B.hit d x := Nat.mul_le_mul_left _ hx
    _ ≤ ∑ i, Frozen.count B y i * B.hit i x :=
      Finset.single_le_sum (f := fun i => Frozen.count B y i * B.hit i x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    _ ≤ 1 := (cov x).2

private theorem propagate {n r t : ℕ} (B : Frozen.Book n r t) {S : Frozen.States B}
    (y : Frozen.Records B S) (h : Frozen.Accept B y) (d : Fin n) (p : Fin (B.size d)) :
    (y d p).card = Frozen.count B y d := by
  have path := B.reach d p
  induction path with
  | refl => rfl
  | tail _ edge ih => exact (h.1 d _ _ edge).symm.trans ih

private theorem unpack {n r t : ℕ} (B : Frozen.Book n r t) {S : Frozen.States B}
    (y : Frozen.Records B S) (h : Frozen.Accept B y) (cov : Frozen.Cover B y) :
    ∃ c : Frozen.Picks B S, Frozen.pack B c = y := by
  have localPick : ∀ d, ∃ v : Option ((p : Fin (B.size d)) → S d p),
      ∀ p, (match v with
        | none => (0 : Multiset (S d p))
        | some f => {f p}) = y d p := by
    intro d
    rcases Nat.eq_zero_or_pos (Frozen.count B y d) with ho | ho
    · refine ⟨none, fun p => ?_⟩
      exact (Multiset.card_eq_zero.mp ((propagate B y h d p).trans ho)).symm
    · have one : Frozen.count B y d = 1 := Nat.le_antisymm (noSheets B y cov d) ho
      have each : ∀ p, ∃ v, y d p = {v} := fun p =>
        Multiset.card_eq_one.mp ((propagate B y h d p).trans one)
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
      exact ⟨some f, fun p => (hf p).symm⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice localPick
  refine ⟨c, ?_⟩
  funext d p
  have hp := hc d p
  cases he : c d <;> simp only [Frozen.pack, he] at hp ⊢ <;> exact hp

private theorem packInj {n r t : ℕ} (B : Frozen.Book n r t) {S : Frozen.States B}
    (c c' : Frozen.Picks B S) (he : Frozen.pack B c = Frozen.pack B c') : c = c' := by
  funext d
  have same (p : Fin (B.size d)) := congrFun (congrFun he d) p
  cases ha : c d <;> cases hb : c' d
  · rfl
  · have hp := same (B.anchor d)
    simp only [Frozen.pack, ha, hb] at hp
    exact (Multiset.zero_ne_singleton _ hp).elim
  · have hp := same (B.anchor d)
    simp only [Frozen.pack, ha, hb] at hp
    exact (Multiset.singleton_ne_zero _ hp).elim
  · apply congrArg some
    funext p
    have hp := same p
    simp only [Frozen.pack, ha, hb] at hp
    exact Multiset.singleton_inj.mp hp

theorem frozenCore : Frozen.Statement := by
  intro n r t B S y h
  have cov := coverage B y h
  obtain ⟨c, hc⟩ := unpack B y h cov
  exact ⟨cov, c, hc, fun c' hc' => packInj B c' c (hc'.trans hc.symm)⟩
