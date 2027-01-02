import Frozen

private theorem joinIntervals (a b c n : ℕ) (h : a ≤ b) (k : b ≤ c) :
    Frozen.seg a b n + Frozen.seg b c n = Frozen.seg a c n := by
  unfold Frozen.seg
  split <;> split <;> split <;> omega

private theorem chainLength (n a : ℕ) (xs : List ℕ) :
    Frozen.tiles n a xs = Frozen.seg a (a + xs.sum) n := by
  induction xs generalizing a with
  | nil => simp [Frozen.tiles, Frozen.seg]
  | cons x xs ih =>
    rw [Frozen.tiles, List.sum_cons, ih, ← Nat.add_assoc]
    exact joinIntervals _ _ _ _ (by omega) (by omega)

private theorem localStep {v k : ℕ} (r : Frozen.Rows v k) (i : Fin v) (n : ℕ) :
    (if n = r.name i then 1 else 0) + Frozen.tiles n (r.name i + 1) (r.children i) =
    (if r.root i then Frozen.span r i n else 0) +
    (if r.root i then 0 else Frozen.span r i n) := by
  have atName : (if n = r.name i then 1 else 0) =
      Frozen.seg (r.name i) (r.name i + 1) n := by
    unfold Frozen.seg
    split <;> split <;> omega
  rw [atName, chainLength, joinIntervals _ _ _ _ (by omega) (by omega)]
  cases r.root i <;> simp [Frozen.span]

private theorem byAddress {D A : Type} [Fintype D] [Fintype A] [DecidableEq A]
    (f : D → A) (g : A → ℕ) :
    (∑ d, g (f d)) = ∑ c, (∑ d, if f d = c then 1 else (0 : ℕ)) * g c := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp

private theorem throughKeys {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r) (n : ℕ) :
    (∑ i, Frozen.tiles n (r.name i + 1) (r.children i)) =
    ∑ i, if r.root i then 0 else Frozen.span r i n := by
  have eq : (∑ d : Frozen.Dart r, r.mark (Frozen.key r d) n) =
      ∑ d : Frozen.Dart r, r.mark (Frozen.flip (Frozen.key r d)) n := by
    rw [byAddress (Frozen.key r) (fun c => r.mark c n),
        byAddress (fun d => Frozen.flip (Frozen.key r d)) (fun c => r.mark c n)]
    apply Finset.sum_congr rfl
    intro c _
    exact congrArg (fun t => t * r.mark c n) (h.2 c)
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at eq
  simpa only [Frozen.key, h.1.2.2.1, h.1.2.2.2] using eq

private theorem cover {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r) :
    Frozen.Cover r := by
  intro n
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => localStep r i n)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, throughKeys r h n] at e
  have areas := Nat.add_right_cancel e
  refine ⟨areas, ?_⟩
  rw [areas]
  unfold Frozen.roots
  apply Finset.sum_le_sum
  intro i _
  cases r.root i <;> simp only [Frozen.span, Frozen.seg, Bool.false_eq_true, ite_false, ite_true]
  all_goals first | exact le_rfl | split <;> omega

private theorem names {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r) :
    Function.Injective r.name := by
  intro i j eq
  by_contra ne
  have b : (∑ a ∈ ({i,j} : Finset (Fin v)), if r.name i = r.name a then 1 else (0 : ℕ)) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega))
      (le_trans (cover r h (r.name i)).2 h.1.1)
  rw [Finset.sum_pair ne, ite_eq_left rfl, ite_eq_left eq] at b
  omega

private theorem emptyGroup {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r)
    (none : Frozen.roots r = 0) : v = 0 := by
  by_contra ne
  let i : Fin v := ⟨0, by omega⟩
  have hi := Finset.single_le_sum
    (f := fun a => if r.name i = r.name a then 1 else (0 : ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ite_eq_left rfl] at hi
  have t := le_trans hi (cover r h (r.name i)).2
  rw [none] at t
  omega

private theorem labels {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r) :
    Function.Injective (Frozen.key r) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ e
  have both := (h.1.2.1 ⟨i,p⟩).symm.trans ((congrArg r.source e).trans (h.1.2.1 ⟨j,q⟩))
  have ij : i = j := names r h (congrArg Prod.fst both)
  subst j
  have pq : p = q := Fin.ext (congrArg Prod.snd both)
  subst q
  rfl

private theorem hasMate {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r)
    (d : Frozen.Dart r) : ∃ e, Frozen.key r e = Frozen.flip (Frozen.key r d) := by
  let c := Frozen.flip (Frozen.key r d)
  have hi := Finset.single_le_sum
    (f := fun a => if Frozen.flip (Frozen.key r a) = c then 1 else (0 : ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  rw [ite_eq_left (show Frozen.flip (Frozen.key r d) = c from rfl), ← h.2 c] at hi
  by_contra no
  have absent (a : Frozen.Dart r) : Frozen.key r a ≠ c := fun hc => no ⟨a,hc⟩
  simp [absent] at hi

private theorem onePairing {v k : ℕ} (r : Frozen.Rows v k) (h : Frozen.Hyp r) :
    ∃! w, Frozen.Linked r w := by
  let w (d : Frozen.Dart r) := Classical.choose (hasMate r h d)
  have paired (d : Frozen.Dart r) : Frozen.key r (w d) = Frozen.flip (Frozen.key r d) :=
    Classical.choose_spec (hasMate r h d)
  refine ⟨w, ⟨?_,?_⟩,?_⟩
  · intro d
    apply labels r h
    rw [paired, paired]
    simp [Frozen.flip]
  · intro d
    refine ⟨?_,paired d⟩
    intro fixed
    have e := paired d
    rw [fixed] at e
    have b := congrArg Prod.snd e
    simp [Frozen.flip] at b
  · intro z hz
    funext d
    exact labels r h ((hz.2 d).2.trans (paired d).symm)

theorem frozenCore : Frozen.Statement := by
  intro v k r h
  exact ⟨cover r h, names r h, emptyGroup r h, onePairing r h⟩
