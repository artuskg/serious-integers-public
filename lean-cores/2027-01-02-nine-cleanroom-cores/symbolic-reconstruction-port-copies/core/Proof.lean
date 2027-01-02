import Frozen

/- All cancellations below take place over the integers. No upper bound
   on any position cardinality is used until after the channel sum. -/
private theorem coverage {n r t : ℕ} (B : Fibre.Book n r t) {S : Fibre.States B}
    (y : Fibre.Records B S) (h : Fibre.Accept B y) : Fibre.Cover B y := by
  intro x
  let k := Fibre.count B y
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

private theorem noSheets {n r t : ℕ} (B : Fibre.Book n r t) {S : Fibre.States B}
    (y : Fibre.Records B S) (cov : Fibre.Cover B y) (d : Fin n) :
    Fibre.count B y d ≤ 1 := by
  obtain ⟨x, hx⟩ := B.live d
  calc
    Fibre.count B y d = Fibre.count B y d * 1 := (Nat.mul_one _).symm
    _ ≤ Fibre.count B y d * B.hit d x := Nat.mul_le_mul_left _ hx
    _ ≤ ∑ i, Fibre.count B y i * B.hit i x :=
      Finset.single_le_sum (f := fun i => Fibre.count B y i * B.hit i x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    _ ≤ 1 := (cov x).2

private theorem propagate {n r t : ℕ} (B : Fibre.Book n r t) {S : Fibre.States B}
    (y : Fibre.Records B S) (h : Fibre.Accept B y) (d : Fin n) (p : Fin (B.size d)) :
    (y d p).card = Fibre.count B y d := by
  have path := B.reach d p
  induction path with
  | refl => rfl
  | tail _ edge ih => exact (h.1 d _ _ edge).symm.trans ih

private theorem unpack {n r t : ℕ} (B : Fibre.Book n r t) {S : Fibre.States B}
    (y : Fibre.Records B S) (h : Fibre.Accept B y) (cov : Fibre.Cover B y) :
    ∃ c : Fibre.Picks B S, Fibre.pack B c = y := by
  have localPick : ∀ d, ∃ v : Option ((p : Fin (B.size d)) → S d p),
      ∀ p, (match v with
        | none => (0 : Multiset (S d p))
        | some f => {f p}) = y d p := by
    intro d
    rcases Nat.eq_zero_or_pos (Fibre.count B y d) with ho | ho
    · refine ⟨none, fun p => ?_⟩
      exact (Multiset.card_eq_zero.mp ((propagate B y h d p).trans ho)).symm
    · have one : Fibre.count B y d = 1 := Nat.le_antisymm (noSheets B y cov d) ho
      have each : ∀ p, ∃ v, y d p = {v} := fun p =>
        Multiset.card_eq_one.mp ((propagate B y h d p).trans one)
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
      exact ⟨some f, fun p => (hf p).symm⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice localPick
  refine ⟨c, ?_⟩
  funext d p
  have hp := hc d p
  cases he : c d <;> simp only [Fibre.pack, he] at hp ⊢ <;> exact hp

private theorem packInj {n r t : ℕ} (B : Fibre.Book n r t) {S : Fibre.States B}
    (c c' : Fibre.Picks B S) (he : Fibre.pack B c = Fibre.pack B c') : c = c' := by
  funext d
  have same (p : Fin (B.size d)) := congrFun (congrFun he d) p
  cases ha : c d <;> cases hb : c' d
  · rfl
  · have hp := same (B.anchor d)
    simp only [Fibre.pack, ha, hb] at hp
    exact (Multiset.zero_ne_singleton _ hp).elim
  · have hp := same (B.anchor d)
    simp only [Fibre.pack, ha, hb] at hp
    exact (Multiset.singleton_ne_zero _ hp).elim
  · apply congrArg some
    funext p
    have hp := same p
    simp only [Fibre.pack, ha, hb] at hp
    exact Multiset.singleton_inj.mp hp

private theorem fibrePart : Fibre.Statement := by
  intro n r t B S y h
  have cov := coverage B y h
  obtain ⟨c, hc⟩ := unpack B y h cov
  exact ⟨cov, c, hc, fun c' hc' => packInj B c' c (hc'.trans hc.symm)⟩

/- A port has a physical index. This proves positivity without ever
   assuming that a used descriptor was selected only once. -/
private theorem contributes {n r t : ℕ} {B : Fibre.Book n r t} {S : Fibre.States B}
    {L : Frozen.Layout B} {y : Fibre.Records B S} (h : Fibre.Accept B y)
    (a : Frozen.Dart L y) :
    1 ≤ Fibre.count B y a.tag * B.hit a.tag (Frozen.origin a).1 := by
  have pos : 0 < Fibre.count B y a.tag := by
    rw [← propagate B y h a.tag (L.pos a.tag a.port)]
    exact Nat.lt_of_le_of_lt (Nat.zero_le a.copyNo.val) a.copyNo.isLt
  exact Nat.mul_pos pos (L.owned a.tag a.port)

private theorem sharedTag {n r t : ℕ} {B : Fibre.Book n r t} {S : Fibre.States B}
    {L : Frozen.Layout B} {y : Fibre.Records B S} (h : Fibre.Accept B y)
    (a b : Frozen.Dart L y) (he : Frozen.origin a = Frozen.origin b) :
    a.tag = b.tag := by
  apply Classical.byContradiction
  intro hn
  let x := (Frozen.origin a).1
  let g := fun d => Fibre.count B y d * B.hit d x
  have ha : 1 ≤ g a.tag := contributes h a
  have hb : 1 ≤ g b.tag := by
    change 1 ≤ Fibre.count B y b.tag * B.hit b.tag (Frozen.origin a).1
    rw [he]
    exact contributes h b
  have hm : a.tag ∈ (Finset.univ.erase b.tag) :=
    Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
  have twice : 1 + 1 ≤ (1 : ℕ) := by
    calc
      1 + 1 ≤ g a.tag + g b.tag := Nat.add_le_add ha hb
      _ ≤ (∑ d ∈ Finset.univ.erase b.tag, g d) + g b.tag := by
        exact Nat.add_le_add_right (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hm) _
      _ = ∑ d, g d := Finset.sum_erase_add _ g (Finset.mem_univ b.tag)
      _ ≤ 1 := (coverage B y h x).2
  exact (by decide : ¬ 1 + 1 ≤ (1 : ℕ)) twice

private theorem sourceInj {n r t : ℕ} {B : Fibre.Book n r t} {S : Fibre.States B}
    (L : Frozen.Layout B) (y : Fibre.Records B S) (h : Fibre.Accept B y) :
    Function.Injective (Frozen.origin (L := L) (y := y)) := by
  rintro ⟨d, p, i⟩ ⟨e, q, j⟩ he
  have same : d = e := sharedTag (L := L) h ⟨d, p, i⟩ ⟨e, q, j⟩ he
  subst e
  have samePort : p = q := L.separate d he
  subst q
  have bound : (y d (L.pos d p)).card ≤ 1 :=
    (propagate B y h d (L.pos d p)).le.trans (noSheets B y (coverage B y h) d)
  have zero (k : Fin (y d (L.pos d p)).card) : k.val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le k.isLt bound))
  have sameCopy : i = j := Fin.ext ((zero i).trans (zero j).symm)
  cases sameCopy
  rfl

theorem frozenCore : Frozen.Statement := by
  refine ⟨fibrePart, ?_⟩
  intro n r t B S L T y h
  have inj := sourceInj L y h
  refine ⟨inj, ?_⟩
  intro hl
  unfold Frozen.Local at hl
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice hl
  refine ⟨w, ⟨?_, hw⟩, ?_⟩
  · intro a
    exact inj ((hw (w a)).2.1.symm.trans (hw a).2.2.1)
  · intro w' hw'
    funext a
    exact inj ((hw'.2 a).2.1.symm.trans (hw a).2.1)
