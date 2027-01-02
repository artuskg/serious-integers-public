import Frozen

/- The trivial valuation permits every rational entry. Matching two local maps
is separable because splicing preserves agreement in each coordinate. -/
private lemma actBound (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv)
    (b c : Frozen.Flat.Box Frozen.Plane) (u : b.I → ℚ) (v : c.I → ℚ)
    (f : b.I × c.I → ℚ) (sep : (b.fmt.prod c.fmt).Sep f)
    (hv : ∀ j, (∑ᶠ i, u i * f (i,j)) = v j) :
    F.toFun (c.tensor v) ≤ F.toFun (b.tensor u) := by
  let k : Frozen.Flat.Ker b c ℚ := ⟨fun i j => f (i,j), sep⟩
  have h : k.act u = v := funext hv
  rw [← h]
  apply F.act_le
  intro i j
  rw [show F.logVal = Frozen.Flat.LogVal.trivial ℚ from tr]
  simp only [Frozen.Flat.LogVal.trivial]
  split <;> simp

private lemma matchSep {I J : Type} (b : Frozen.H.Format Frozen.Plane I)
    (c : Frozen.H.Format Frozen.Plane J) (f g : I → J)
    (hf : ∀ p i j, b.agrees p i j → c.agrees p (f i) (f j))
    (hg : ∀ p i j, b.agrees p i j → c.agrees p (g i) (g j))
    [DecidableEq J] :
    b.Sep (fun i => if f i = g i then (1:ℚ) else 0) := by
  intro s i j
  have mix (i j : I) (hi : f i = g i) (hj : f j = g j) :
      f (b.mix s i j) = g (b.mix s i j) := by
    apply c.sep
    intro p
    by_cases hp : p ∈ s
    · exact c.trans ((hi ▸ hf p _ i (b.mix_in hp)) : c.agrees p _ (g i))
        (c.symm (hg p _ i (b.mix_in hp)))
    · exact c.trans ((hj ▸ hf p _ j (b.mix_out hp)) : c.agrees p _ (g j))
        (c.symm (hg p _ j (b.mix_out hp)))
  have back (i j : I) (h : f (b.mix s i j) = g (b.mix s i j))
      (k : f (b.mix s j i) = g (b.mix s j i)) : f i = g i := by
    apply c.sep
    intro p
    by_cases hp : p ∈ s
    · have t := hf p _ i (b.mix_in (j := j) hp)
      rw [h] at t
      exact c.trans (c.symm t) (hg p _ i (b.mix_in hp))
    · have t := hf p _ i (b.mix_out (i := j) hp)
      rw [k] at t
      exact c.trans (c.symm t) (hg p _ i (b.mix_out hp))
  simp only [ite_mul, zero_mul, one_mul, ← ite_and]
  simp only [show (f (b.mix s i j) = g (b.mix s i j) ∧ f (b.mix s j i) = g (b.mix s j i)) ↔
    f i = g i ∧ f j = g j from
      ⟨fun h => ⟨back i j h.1 h.2, back j i h.2 h.1⟩, fun h => ⟨mix i j h.1 h.2, mix j i h.2 h.1⟩⟩]

private lemma readBound (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv)
    (b c : Frozen.Flat.Box Frozen.Plane) (u : b.I → ℚ) (f : c.I → b.I)
    (hf : ∀ p i j, c.fmt.agrees p i j → b.fmt.agrees p (f i) (f j)) :
    F.toFun (c.tensor (fun j => u (f j))) ≤ F.toFun (b.tensor u) := by
  classical
  let fb : Fintype b.I := @Fintype.ofFinite _ b.finite
  apply actBound F tr b c u _ (fun z => if z.1 = f z.2 then 1 else 0)
    (matchSep (b.fmt.prod c.fmt) b.fmt Prod.fst (fun z => f z.2)
      (fun _ _ _ h => h.1) (fun p i j h => hf p _ _ h.2))
  intro j
  simp [finsum_eq_sum_of_fintype, mul_ite]

private lemma contractBound (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv)
    (b c : Frozen.Flat.Box Frozen.Plane) (u : b.I → ℚ) (w : (b.prod c).I → ℚ) :
    F.toFun (c.tensor (fun j => ∑ᶠ i : b.I, u i * w (i,j))) ≤
      F.toFun (b.tensor u) + F.toFun ((b.prod c).tensor w) := by
  classical
  let fb : Fintype b.I := @Fintype.ofFinite _ b.finite
  let fc : Fintype c.I := @Fintype.ofFinite _ c.finite
  rw [← F.mul]
  apply actBound F tr (b.prod (b.prod c)) c (fun z => u z.1 * w z.2) _
    (fun z : (b.I × (b.I × c.I)) × c.I => if z.1.2 = (z.1.1,z.2) then 1 else 0)
    (matchSep ((b.fmt.prod (b.fmt.prod c.fmt)).prod c.fmt) (b.fmt.prod c.fmt) (fun z => z.1.2) (fun z => (z.1.1,z.2))
      (fun _ _ _ h => h.1.2) (fun _ _ _ h => ⟨h.1.1,h.2⟩))
  intro j
  change (∑ᶠ z : b.I × (b.I × c.I),
    u z.1 * w z.2 * (if z.2 = (z.1,j) then 1 else 0)) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  simp [mul_ite]

/- Pulling back along an alphabet embedding gives monotonicity. Regrouping
two independent labels gives the product formula in both directions. -/
private lemma wireVal (x y : Frozen.Plane) {I : Type} [Finite I] [DecidableEq I] (z : I × I) :
    (Frozen.Flat.Ten.wire ℚ x y I).val z = if z.1 = z.2 then 1 else 0 := by
  unfold Frozen.Flat.Ten.wire Frozen.Flat.Box.tensor
  dsimp only
  split <;> split <;> first | rfl | contradiction

private lemma wireReal (F : Frozen.Flat.TF Frozen.Plane ℚ) (x y : Frozen.Plane)
    (I : Type) [Finite I] [Nonempty I] :
    (↑(F.real (Frozen.Flat.Ten.wire ℚ x y I)) : WithBot ℝ) = F.toFun (Frozen.Flat.Ten.wire ℚ x y I) := by
  classical
  have h := (F.ne_bot_iff (Frozen.Flat.Ten.wire ℚ x y I)).mpr (by
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    have hi := congrFun h (i,i)
    erw [wireVal x y (i,i)] at hi
    erw [ite_eq_left rfl] at hi
    exact one_ne_zero hi)
  unfold Frozen.Flat.TF.real
  cases e : F.toFun (Frozen.Flat.Ten.wire ℚ x y I) with
  | bot => exact (h e).elim
  | coe r => rfl

private lemma wireMono (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (x y : Frozen.Plane)
    (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (h : Fintype.card I ≤ Fintype.card J) :
    F.real (Frozen.Flat.Ten.wire ℚ x y I) ≤ F.real (Frozen.Flat.Ten.wire ℚ x y J) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rw [← WithBot.coe_le_coe, wireReal, wireReal]
  let w := Frozen.Flat.Ten.wire ℚ x y J
  have he : (Frozen.Flat.Ten.wire ℚ x y I).val = fun z : I × I => w.val (e z.1,e z.2) := by
    funext z
    rcases z with ⟨i,j⟩
    unfold w
    erw [wireVal x y (I := I) (i,j), wireVal x y (I := J) (e i,e j)]
    split <;> rename_i hij <;> split <;> rename_i heq
    · rfl
    · exact (heq (congrArg e hij)).elim
    · exact (hij (e.injective heq)).elim
    · rfl
  have m := readBound F tr w.toBox (Frozen.Flat.Ten.wire ℚ x y I).toBox w.val
    (fun z => (e z.1,e z.2)) (fun _ _ _ a =>
      ⟨fun b => congrArg e (a.1 b),fun b => congrArg e (a.2 b)⟩)
  erw [← he] at m
  exact m

private lemma wireProd (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (x y : Frozen.Plane)
    (I J : Type) [Finite I] [Finite J] [Nonempty I] [Nonempty J] :
    F.real (Frozen.Flat.Ten.wire ℚ x y (I × J)) =
      F.real (Frozen.Flat.Ten.wire ℚ x y I) + F.real (Frozen.Flat.Ten.wire ℚ x y J) := by
  classical
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, wireReal, wireReal, wireReal, ← F.mul]
  let a := Frozen.Flat.Ten.wire ℚ x y (I × J)
  let b := (Frozen.Flat.Ten.wire ℚ x y I).prod (Frozen.Flat.Ten.wire ℚ x y J)
  let f := fun z : (I × J) × (I × J) => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  let g := fun z : (I × I) × (J × J) => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have h (z : (I × J) × (I × J)) : a.val z = b.val (f z) := by
    rcases z with ⟨⟨i,j⟩,i',j'⟩
    change (Frozen.Flat.Ten.wire ℚ x y (I × J)).val ((i,j),(i',j')) =
      (Frozen.Flat.Ten.wire ℚ x y I).val (i,i') * (Frozen.Flat.Ten.wire ℚ x y J).val (j,j')
    erw [wireVal x y ((i,j),(i',j')), wireVal x y (i,i'), wireVal x y (j,j')]
    by_cases hi : i = i' <;> simp [hi]
  apply le_antisymm
  · have m := readBound F tr b.toBox a.toBox b.val f (fun _ _ _ e =>
      ⟨⟨fun t => congrArg (@Prod.fst I J) (e.1 t), fun t => congrArg (@Prod.fst I J) (e.2 t)⟩,
       ⟨fun t => congrArg (@Prod.snd I J) (e.1 t), fun t => congrArg (@Prod.snd I J) (e.2 t)⟩⟩)
    erw [← funext h] at m
    exact m
  · have m := readBound F tr a.toBox b.toBox a.val g (fun _ _ _ e =>
      ⟨fun t => Prod.ext (e.1.1 t) (e.2.1 t),fun t => Prod.ext (e.1.2 t) (e.2.2 t)⟩)
    have h' : (fun z => a.val (g z)) = b.val := funext fun z => h (g z)
    erw [h'] at m
    exact m

/- Compare tensor powers with powers of the binary wire. Rounding the ratio
of logarithms costs at most one binary wire, independently of the power. -/
private lemma wireEquicard (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (x y : Frozen.Plane)
    (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (h : Fintype.card I = Fintype.card J) :
    F.real (Frozen.Flat.Ten.wire ℚ x y I) = F.real (Frozen.Flat.Ten.wire ℚ x y J) :=
  le_antisymm (wireMono F tr x y I J h.le) (wireMono F tr x y J I h.ge)

private lemma wirePower (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (x y : Frozen.Plane)
    (I : Type) [Fintype I] [Nonempty I] (n : ℕ) :
    F.real (Frozen.Flat.Ten.wire ℚ x y (Fin n → I)) = n * F.real (Frozen.Flat.Ten.wire ℚ x y I) := by
  classical
  induction n with
  | zero =>
    let J := Fin 0 → I
    have he := wireEquicard F tr x y J (J × J) (by simp [J])
    rw [wireProd F tr] at he
    rw [Nat.cast_zero,zero_mul]
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))
  | succ n ih =>
    rw [wireEquicard F tr x y _ ((Fin n → I) × I) (by simp [pow_succ]),
        wireProd F tr,ih,Nat.cast_succ,add_mul,one_mul]

private lemma wireCompare (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (x y : Frozen.Plane)
    (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (m n : ℕ) (h : m * Real.log (Fintype.card I) ≤ n * Real.log (Fintype.card J)) :
    m * F.real (Frozen.Flat.Ten.wire ℚ x y I) ≤ n * F.real (Frozen.Flat.Ten.wire ℚ x y J) := by
  classical
  rw [← wirePower F tr, ← wirePower F tr]
  apply wireMono F tr
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hi := Fintype.card_pos (α := I)
  have hj := Fintype.card_pos (α := J)
  rw [← Real.log_pow, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity)] at h
  exact_mod_cast h

private lemma compareSlopes {w x y t : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) (ht : 0 < t)
    (lo : ∀ m n : ℕ, m*t ≤ n*y → m*(w*t) ≤ n*x)
    (hi : ∀ m n : ℕ, n*y ≤ m*t → n*x ≤ m*(w*t)) :
    x = w*y := by
  by_contra bad
  have hp : 0 < |x-w*y| := abs_pos.mpr (sub_ne_zero.mpr bad)
  obtain ⟨n,hn⟩ := exists_nat_gt (w*t / |x-w*y|)
  let m := ⌊n*y/t⌋₊
  have a : (m:ℝ)*t ≤ n*y := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have b : n*y ≤ ((m:ℝ)+1)*t := (div_le_iff₀ ht).mp (Nat.lt_floor_add_one _).le
  have l := lo m n a
  have r := hi (m+1) n (by simpa)
  push_cast at r
  have bound : |(n:ℝ)*(x-w*y)| ≤ w*t := by
    apply abs_le.mpr
    constructor
    · linarith only [l, mul_le_mul_of_nonneg_left b hw]
    · linarith only [r, mul_le_mul_of_nonneg_left a hw]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n)] at bound
  exact ((div_lt_iff₀ hp).mp hn).not_ge bound

private lemma wireCost (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (hd : F.dist = dist)
    (x y : Frozen.Plane) (I : Type) [Fintype I] [Nonempty I] :
    F.toFun (Frozen.Flat.Ten.wire ℚ x y I) = ↑(dist x y * Real.log (Fintype.card I)) := by
  rw [← wireReal,WithBot.coe_eq_coe]
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : Real.log (Fintype.card Bool) = Real.log 2 := by norm_num
  have he : dist x y * Real.log 2 = F.real (Frozen.Flat.Ten.wire ℚ x y Bool) := by
    rw [← hd, Frozen.Flat.TF.dist,div_mul_cancel₀ _ ht.ne']
  have hc : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  apply compareSlopes dist_nonneg (Real.log_nonneg hc) ht
  · intro m n h
    rw [he]
    exact wireCompare F tr x y Bool I m n (by rwa [hB])
  · intro m n h
    rw [he]
    exact wireCompare F tr x y I Bool n m (by rwa [hB])

/- Transmit four indices through independent wires and contract them against
the old array. The product of the four indicators is the identity kernel. -/
private noncomputable def board (I J : Type) [Finite I] [Finite J]
    (x x' y y' : Frozen.Plane) : Frozen.Flat.Box Frozen.Plane :=
  ((Frozen.Flat.Box.leg x I).prod (Frozen.Flat.Box.leg x' I)).prod ((Frozen.Flat.Box.leg y J).prod (Frozen.Flat.Box.leg y' J))

private lemma movePlate (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (hd : F.dist = dist)
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (C : Frozen.Route.Plate I J ℚ) (x x' y y' a b c d : Frozen.Plane) :
    F.toFun ((board I J x x' y y').tensor C) ≤
    F.toFun ((board I J a b c d).tensor C) +
      ↑(Real.log (Fintype.card I) * (dist x a + dist x' b) +
        Real.log (Fintype.card J) * (dist y c + dist y' d)) := by
  classical
  let B := board I J a b c d
  let D := board I J x x' y y'
  let W := ((Frozen.Flat.Ten.wire ℚ x a I).prod (Frozen.Flat.Ten.wire ℚ x' b I)).prod
    ((Frozen.Flat.Ten.wire ℚ y c J).prod (Frozen.Flat.Ten.wire ℚ y' d J))
  let f := fun z : ((I × I) × (J × J)) × ((I × I) × (J × J)) =>
    (((z.2.1.1,z.1.1.1),(z.2.1.2,z.1.1.2)),((z.2.2.1,z.1.2.1),(z.2.2.2,z.1.2.2)))
  have m := readBound F tr W.toBox (B.prod D) W.val f (fun _ _ _ h =>
    ⟨⟨⟨h.2.1.1,h.1.1.1⟩,⟨h.2.1.2,h.1.1.2⟩⟩,⟨⟨h.2.2.1,h.1.2.1⟩,⟨h.2.2.2,h.1.2.2⟩⟩⟩)
  have delta (i j : (I × I) × (J × J)) :
      W.val (f (i,j)) = if j = i then 1 else 0 := by
    rcases i with ⟨⟨i₁,i₂⟩,i₃,i₄⟩
    rcases j with ⟨⟨j₁,j₂⟩,j₃,j₄⟩
    change ((Frozen.Flat.Ten.wire ℚ x a I).val (j₁,i₁) * (Frozen.Flat.Ten.wire ℚ x' b I).val (j₂,i₂)) *
      ((Frozen.Flat.Ten.wire ℚ y c J).val (j₃,i₃) * (Frozen.Flat.Ten.wire ℚ y' d J).val (j₄,i₄)) = _
    erw [wireVal x a (j₁,i₁), wireVal x' b (j₂,i₂), wireVal y c (j₃,i₃), wireVal y' d (j₄,i₄)]
    simp only [ite_mul, zero_mul, one_mul, ← ite_and, Prod.mk.injEq, and_assoc]
  have eq : (fun j : (I × I) × (J × J) =>
      ∑ᶠ i : (I × I) × (J × J), C i * W.val (f (i,j))) = C := by
    funext j
    simp [finsum_eq_sum_of_fintype, delta, mul_ite]
  have k := contractBound F tr B D C (fun z => W.val (f z))
  erw [eq] at k
  refine k.trans (add_le_add le_rfl (m.trans_eq ?_))
  change F.toFun W = _
  unfold W
  rw [F.mul,F.mul,F.mul,wireCost F tr hd,wireCost F tr hd,wireCost F tr hd,
    wireCost F tr hd,← WithBot.coe_add,← WithBot.coe_add,← WithBot.coe_add]
  congr 1
  ring

/- At the two hubs each half is obtained from one wire by a product
of two local factors. The second cut exchanges the two labels of the second wire. -/
private lemma localFactor {I : Type} (b : Frozen.H.Format Frozen.Plane I)
    (p : Frozen.Plane) (f : I → ℚ) (h : b.Local p f) : b.Sep f := by
  intro s i j
  by_cases hp : p ∈ s
  · rw [h (b.mix_in hp), h (b.mix_in hp)]
  · rw [h (b.mix_out hp), h (b.mix_out hp), mul_comm]

private lemma halfBound (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv)
    {I J : Type} [Finite I] [Finite J] (s : Bool) {n : ℕ}
    (A B : I → J → Fin n → ℤ) (a b : Frozen.Plane) :
    F.toFun ((board I J a b (Frozen.Route.side s a b) (Frozen.Route.side s b a)).tensor
      (Frozen.Route.half s A B)) ≤ F.toFun (Frozen.Flat.Ten.wire ℚ a b (Fin n)) := by
  let w := Frozen.Flat.Ten.wire ℚ a b (Fin n)
  let r := board I J a b (Frozen.Route.side s a b) (Frozen.Route.side s b a)
  let L := fun z : w.I × r.I =>
    (A z.2.1.1 (Frozen.Route.side s z.2.2.1 z.2.2.2) z.1.1 : ℚ)
  let R := fun z : w.I × r.I =>
    (B z.2.1.2 (Frozen.Route.side s z.2.2.2 z.2.2.1) z.1.2 : ℚ)
  have hl : (w.fmt.prod r.fmt).Local a L := by
    intro z z' h
    have e : Frozen.Route.side s z.2.2.1 z.2.2.2 = Frozen.Route.side s z'.2.2.1 z'.2.2.2 := by
      cases s
      · exact h.2.2.1 rfl
      · exact h.2.2.2 rfl
    unfold L
    erw [h.1.1 rfl,h.2.1.1 rfl,e]
    rfl
  have hr : (w.fmt.prod r.fmt).Local b R := by
    intro z z' h
    have e : Frozen.Route.side s z.2.2.2 z.2.2.1 = Frozen.Route.side s z'.2.2.2 z'.2.2.1 := by
      cases s
      · exact h.2.2.2 rfl
      · exact h.2.2.1 rfl
    unfold R
    erw [h.1.2 rfl,h.2.1.2 rfl,e]
    rfl
  refine actBound F tr w.toBox r w.val _ (fun z => L z * R z) ?_ ?_
  · intro t i j
    rw [mul_mul_mul_comm, localFactor _ a _ hl t i j, localFactor _ b _ hr t i j,
      mul_mul_mul_comm]
  · intro z
    change (∑ᶠ i : Fin n × Fin n, (Frozen.Flat.Ten.wire ℚ a b (Fin n)).val i *
      (L (i,z) * R (i,z))) = Frozen.Route.half s A B z
    rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
    rcases z with ⟨⟨i,i'⟩,j,j'⟩
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single_of_mem k hk]
    · erw [wireVal a b (k,k), ite_eq_left rfl, one_mul]
    · intro l _ hne
      erw [wireVal a b (k,l), ite_eq_right (Ne.symm hne), zero_mul]

/- The additive error depends only on the four fixed endpoints. The ranks
and the two input alphabet sizes may all vary. -/
private lemma boardOn {I J : Type} [Finite I] [Finite J]
    (x x' y y' : Frozen.Plane) [DecidableEq Frozen.Plane] :
    (board I J x x' y y').On {x,x',y,y'} := by
  intro p h i j
  change p ∉ ({x,x',y,y'} : Finset Frozen.Plane) at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact ⟨⟨fun e => (h.1 e.symm).elim,fun e => (h.2.1 e.symm).elim⟩,
    ⟨fun e => (h.2.2.1 e.symm).elim,fun e => (h.2.2.2 e.symm).elim⟩⟩

private lemma boardIdentity (I J : Type) [Finite I] [Finite J] (x x' y y' : Frozen.Plane) :
    (board I J x x' y y').tensor (Frozen.Route.identity I J ℚ) =
    (Frozen.Flat.Ten.wire ℚ x x' I).prod (Frozen.Flat.Ten.wire ℚ y y' J) := by
  classical
  refine congrArg (board I J x x' y y').tensor
    (show Frozen.Route.identity I J ℚ = fun z : (I × I) × (J × J) =>
      (Frozen.Flat.Ten.wire ℚ x x' I).val z.1 * (Frozen.Flat.Ten.wire ℚ y y' J).val z.2 from ?_)
  funext z
  rcases z with ⟨⟨i,i'⟩,j,j'⟩
  change (if i = i' ∧ j = j' then (1:ℚ) else 0) =
    (Frozen.Flat.Ten.wire ℚ x x' I).val (i,i') * (Frozen.Flat.Ten.wire ℚ y y' J).val (j,j')
  erw [wireVal x x' (i,i'),wireVal y y' (j,j')]
  by_cases hi : i = i' <;> simp [hi]

private lemma finiteBound (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (hd : F.dist = dist)
    (x x' y y' a b c d : Frozen.Plane) :
    ∃ C : ℝ, ∀ (T U P Q : ℕ) [NeZero T] [NeZero U] [NeZero P] [NeZero Q],
      Frozen.Crosses (Fin T) (Fin U) P Q →
      dist x x' * Real.log T + dist y y' * Real.log U ≤
        max (dist a b * Real.log P + (Real.log T * (dist x a + dist x' b) +
            Real.log U * (dist y a + dist y' b)))
          (dist c d * Real.log Q + (Real.log T * (dist x c + dist x' d) +
            Real.log U * (dist y d + dist y' c))) + C := by
  classical
  obtain ⟨C,hC⟩ := F.add_bound {x,x',y,y'}
  refine ⟨C, ?_⟩
  intro T U P Q it iu ip iq h
  obtain ⟨A,B,D,E,he⟩ := Frozen.Route.split_of_crosses (K := ℚ) h
  have m := hC (board (Fin T) (Fin U) x x' y y') (boardOn x x' y y')
    (Frozen.Route.half false A B) (Frozen.Route.half true D E)
  erw [he,boardIdentity,F.mul] at m
  have l := (movePlate F tr hd (Frozen.Route.half false A B) x x' y y' a b a b).trans
    (add_le_add (halfBound F tr false A B a b) le_rfl)
  have r := (movePlate F tr hd (Frozen.Route.half true D E) x x' y y' c d d c).trans
    (add_le_add (halfBound F tr true D E c d) le_rfl)
  have bound := m.trans (add_le_add (max_le_max l r) le_rfl)
  rw [wireCost F tr hd,wireCost F tr hd,wireCost F tr hd,wireCost F tr hd] at bound
  simp only [Fintype.card_fin, ← WithBot.coe_add, ← WithBot.coe_max, WithBot.coe_le_coe] at bound
  exact bound

/- The ceilings improve the input lower bounds. The floors improve the cut
upper bounds. A sufficiently large crossing overwhelms the fixed error. -/
private lemma budgetLower (n : ℕ) (t : ℝ) :
    n * t ≤ Real.log ⌈Real.exp (n*t)⌉₊ := by
  have h : 0 < ⌈Real.exp (n*t)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _)

private lemma budgetUpper (n : ℕ) (p : ℝ) (hp : 0 < p) :
    Real.log ⌊Real.exp (n*p)⌋₊ ≤ n*p := by
  have h : 0 < ⌊Real.exp (n*p)⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (by positivity))

private lemma beatsCut {t u r A δ p C : ℝ} {n : ℕ}
    (hp : 0 < p) (hd : 0 < δ) (ha : A < r)
    (hC : C < n * (2 * ((t+u)*(r-A) - p*δ))) :
    2*δ * Real.log ⌊Real.exp (n*p)⌋₊ +
      (Real.log ⌈Real.exp (n*t)⌉₊ * (2*A) + Real.log ⌈Real.exp (n*u)⌉₊ * (2*A)) + C <
    2*r * Real.log ⌈Real.exp (n*t)⌉₊ + 2*r * Real.log ⌈Real.exp (n*u)⌉₊ := by
  linarith only [hC, mul_le_mul_of_nonneg_left (budgetUpper n p hp) hd.le,
    mul_le_mul_of_nonneg_left (add_le_add (budgetLower n t) (budgetLower n u)) (sub_pos.mpr ha).le]

private lemma noSmallRates (F : Frozen.Flat.TF Frozen.Plane ℚ) (tr : F.Triv) (hd : F.dist = dist)
    {t u p q r δ A B : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (ha : A < r) (hb : B < r) (gapA : p*δ < (t+u)*(r-A)) (gapB : q*δ < (t+u)*(r-B))
    (x x' y y' a b c d : Frozen.Plane)
    (hx : dist x x' = 2*r) (hy : dist y y' = 2*r)
    (hab : dist a b = 2*δ) (hcd : dist c d = 2*δ)
    (hxa : dist x a + dist x' b = 2*A) (hya : dist y a + dist y' b = 2*A)
    (hxc : dist x c + dist x' d = 2*B) (hyd : dist y d + dist y' c = 2*B)
    (freq : ∃ᶠ n : ℕ in Filter.atTop, Frozen.AtScale t u p q n) : False := by
  obtain ⟨C,hC⟩ := finiteBound F tr hd x x' y y' a b c d
  have ha' := mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr gapA)
  have hb' := mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr gapB)
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (C / (2*((t+u)*(r-A)-p*δ))) (C / (2*((t+u)*(r-B)-q*δ))))
  obtain ⟨n,hn,h⟩ := Filter.frequently_atTop.mp freq N
  have gt := hN.trans_le (Nat.cast_le.mpr hn)
  have l := beatsCut hp hδ ha ((div_lt_iff₀ ha').mp (lt_of_le_of_lt (le_max_left ..) gt))
  have k := beatsCut hq hδ hb ((div_lt_iff₀ hb').mp (lt_of_le_of_lt (le_max_right ..) gt))
  let it : NeZero ⌈Real.exp (n*t)⌉₊ := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let iu : NeZero ⌈Real.exp (n*u)⌉₊ := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let ip : NeZero ⌊Real.exp (n*p)⌋₊ :=
    ⟨(Nat.floor_pos.mpr (Real.one_le_exp (by positivity))).ne'⟩
  let iq : NeZero ⌊Real.exp (n*q)⌋₊ :=
    ⟨(Nat.floor_pos.mpr (Real.one_le_exp (by positivity))).ne'⟩
  have bad := hC ⌈Real.exp (n*t)⌉₊ ⌈Real.exp (n*u)⌉₊ ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊ h
  rw [hx,hy,hab,hcd,hxa,hya,hxc,hyd,← max_add_add_right] at bad
  exact (max_lt l k).not_ge bad

/- Place the endpoints at the sign changes of (p,q). Move each hub a small
positive distance along its axis. Difference of squares gives strict savings
on both cuts whenever the radius is below the sum of the rates. -/
private lemma hubGap {s r δ k A : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hδ : 0 < δ) (hk : 0 < k) (ha : 0 ≤ A)
    (small : s*δ < 2*k*(s-r)) (he : A^2 = r^2 - 2*k*δ + δ^2) :
    A < r ∧ k*δ < s*(r-A) := by
  have gain : 2*r*(k*δ) < s*(r^2 - A^2) := by
    rw [he]
    linarith only [mul_lt_mul_of_pos_right small hδ]
  have hsq : 0 < r^2 - A^2 :=
    pos_of_mul_pos_right (lt_trans (by positivity) gain) hs.le
  have h : A < r := by nlinarith
  refine ⟨h, (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*r)).mp ?_⟩
  apply gain.trans_le
  have comp := mul_le_mul_of_nonneg_left (show r + A ≤ 2*r by linarith)
    (mul_pos hs (sub_pos.mpr h)).le
  linarith only [comp]

private noncomputable def point2 (a b : ℝ) : Frozen.Plane :=
  WithLp.toLp 2 ![a,b]

private lemma distPoint (a b c d : ℝ) :
    dist (point2 a b) (point2 c d) = Real.sqrt ((a-c)^2 + (b-d)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point2, Real.dist_eq]

private lemma diamPoint (a b r : ℝ) (hr : 0 < r) (he : a^2 + b^2 = r^2) :
    dist (point2 a b) (point2 (-a) (-b)) = 2*r := by
  rw [distPoint, show (a - -a)^2 + (b - -b)^2 = (2*r)^2 by linarith only [he],
    Real.sqrt_sq (by positivity)]

private lemma euclideanLower (flat : Frozen.Flat.HasFlat Frozen.Plane ℚ) (t u p q : ℝ)
    (h : Frozen.Hyp ⟨t,u,p,q⟩) : (t+u)^2 ≤ p^2 + q^2 := by
  obtain ⟨F,modular,hd⟩ := flat
  change 0 < t ∧ 0 < u ∧ 0 < p ∧ 0 < q ∧ _ at h
  obtain ⟨ht,hu,hp,hq,freq⟩ := h
  by_contra! bad
  let r := Real.sqrt (p^2 + q^2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = p^2+q^2 := Real.sq_sqrt (by positivity)
  have hs := add_pos ht hu
  have gap : 0 < t+u-r := sub_pos.mpr ((Real.sqrt_lt' hs).mpr bad)
  let δ := min p q * (t+u-r) / (t+u)
  have hδ : 0 < δ := div_pos (mul_pos (lt_min hp hq) gap) hs
  have small (k : ℝ) (hk : min p q ≤ k) : (t+u)*δ < 2*k*(t+u-r) := by
    unfold δ
    rw [mul_div_cancel₀ _ hs.ne']
    exact mul_lt_mul_of_pos_right (by linarith [lt_min hp hq]) gap
  let A := Real.sqrt ((p-δ)^2 + q^2)
  let B := Real.sqrt (p^2 + (q-δ)^2)
  have ha := hubGap hs hr hδ hp (show 0 ≤ A from Real.sqrt_nonneg _)
    (small p (min_le_left ..)) (by unfold A; rw [Real.sq_sqrt (by positivity),hr2]; ring)
  have hb := hubGap hs hr hδ hq (show 0 ≤ B from Real.sqrt_nonneg _)
    (small q (min_le_right ..)) (by unfold B; rw [Real.sq_sqrt (by positivity),hr2]; ring)
  refine noSmallRates F modular.triv hd hp hq hδ ha.1 hb.1 ha.2 hb.2
    (point2 p q) (point2 (-p) (-q)) (point2 p (-q)) (point2 (-p) q)
    (point2 δ 0) (point2 (-δ) 0) (point2 0 δ) (point2 0 (-δ))
    (diamPoint p q r hr hr2.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ freq
  · simpa using diamPoint p (-q) r hr (by simpa using hr2.symm)
  · simpa using diamPoint δ 0 δ hδ (by simp)
  · simpa using diamPoint 0 δ δ hδ (by simp)
  all_goals
    rw [distPoint,distPoint,two_mul]
    first | unfold A | unfold B
    congr 2 <;> ring

/- An injection into either rank budget suffices. The factor four absorbs
both input ceilings. A small positive second rate gives sharpness from above. -/
private lemma cutLeft {T U P : ℕ} (h : T * U ≤ P) (Q : ℕ) :
    Frozen.Crosses (Fin T) (Fin U) P Q := by
  classical
  let e := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let δ := fun i j k => if k = e (i,j) then (1:ℤ) else 0
  refine ⟨δ,δ,0,0,?_⟩
  intro i i' j j'
  simp [δ, e.injective.eq_iff, eq_comm (a := i'), eq_comm (a := j')]

private lemma cutRight {T U Q : ℕ} (h : T * U ≤ Q) (P : ℕ) :
    Frozen.Crosses (Fin T) (Fin U) P Q := by
  classical
  let e := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let δ := fun i j k => if k = e (i,j) then (1:ℤ) else 0
  refine ⟨0,0,δ,δ,?_⟩
  intro i i' j j'
  simp [δ, e.injective.eq_iff, eq_comm (a := i')]

private lemma capacity {t u p : ℝ} (ht : 0 < t) (hu : 0 < u) (hp : t+u < p) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ⌈Real.exp (n*t)⌉₊ * ⌈Real.exp (n*u)⌉₊ ≤ ⌊Real.exp (n*p)⌋₊ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 4 / (p - (t+u)))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hl := (div_lt_iff₀ (sub_pos.mpr hp)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have bound (x : ℝ) (hx : 0 < x) :
      (⌈Real.exp (n*x)⌉₊ : ℝ) ≤ 2 * Real.exp (n*x) := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (n*x)).le,
      Real.one_le_exp (show 0 ≤ n*x by positivity)]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine (mul_le_mul (bound t ht) (bound u hu) (by positivity) (by positivity)).trans ?_
  rw [show 2 * Real.exp (n*t) * (2 * Real.exp (n*u)) =
    Real.exp (Real.log 4 + (n*t + n*u)) by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
      ring]
  exact Real.exp_le_exp.mpr (by linarith only [hl])

private lemma packing {t u p q : ℝ} (ht : 0 < t) (hu : 0 < u)
    (big : t+u < max p q) (pos : 0 < min p q) :
    ∀ᶠ n : ℕ in Filter.atTop, Frozen.Packed t u p q n := by
  obtain ⟨hp,hq⟩ := lt_min_iff.mp pos
  rcases lt_max_iff.mp big with h|h
  · filter_upwards [capacity ht hu h] with n hn
    exact ⟨cutLeft hn _,Or.inl ⟨hn,
      Nat.floor_pos.mpr (Real.one_le_exp (by positivity)),cutLeft hn 0⟩⟩
  · filter_upwards [capacity ht hu h] with n hn
    exact ⟨cutRight hn _,Or.inr ⟨hn,
      Nat.floor_pos.mpr (Real.one_le_exp (by positivity)),cutRight hn 0⟩⟩

private lemma nearBudget {t u ε : ℝ} (ht : 0 < t) (hu : 0 < u) (he : 0 < ε) :
    ∃ p q : ℝ, t+u < max p q ∧ 0 < min p q ∧
      (t+u)^2 < p^2 + q^2 ∧ p^2 + q^2 < (t+u)^2 + ε ∧
      ∀ᶠ n : ℕ in Filter.atTop, Frozen.Packed t u p q n := by
  let p := Real.sqrt ((t+u)^2 + ε/2)
  let q := Real.sqrt (ε/4)
  have h : t+u < p := by
    unfold p
    have k := Real.sqrt_lt_sqrt (sq_nonneg (t+u)) (lt_add_of_pos_right _ (by positivity : 0 < ε/2))
    rwa [Real.sqrt_sq (add_pos ht hu).le] at k
  have big : t+u < max p q := lt_max_of_lt_left h
  have pos := lt_min ((add_pos ht hu).trans h) (show 0 < q by unfold q; positivity)
  have eq : p^2 + q^2 = (t+u)^2 + ε/2 + ε/4 := by
    unfold p q
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact ⟨p,q,big,pos,by linarith,by linarith,packing ht hu big pos⟩

/- Evaluate the two metrics separately at the specified points. -/
private lemma metricGap {X : Type} [PseudoMetricSpace X] (z : Frozen.Points X) (L R : ℝ)
    (a : z.lhs 1 1 = L) (b : z.first 1 1 (29/20) = R) (c : z.second 1 1 (29/20) = R)
    (hlt : R < L) : z.StrictGap L R := by
  refine ⟨a,b,c,hlt,?_⟩
  intro cross
  have h : z.lhs 1 1 ≤ max (z.first 1 1 (29/20)) (z.second 1 1 (29/20)) :=
    cross (t := 1) (u := 1) (p := 29/20) (q := 29/20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      z.x z.x' z.y z.y' z.a z.b z.c z.d
  rw [a,b,c,max_self] at h
  exact hlt.not_ge h

private lemma supGap : Frozen.supPoints.StrictGap 400 (7989/20) := by
  apply metricGap
  all_goals norm_num [Frozen.Points.lhs, Frozen.Points.first, Frozen.Points.second,
    Frozen.supPoints, Prod.dist_eq, Real.dist_eq, max_def, abs_of_neg, abs_of_pos]

private lemma taxiDistance (a b c d : ℝ) :
    dist (WithLp.toLp 1 (a,b)) (WithLp.toLp 1 (c,d)) = |a-c| + |b-d| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [Real.dist_eq, WithLp.fst, WithLp.snd]

private lemma taxiGap : Frozen.taxicabPoints.StrictGap 800 (7989/10) := by
  refine metricGap _ _ _ ?_ ?_ ?_ (by norm_num)
  all_goals
    simp only [Frozen.Points.lhs, Frozen.Points.first, Frozen.Points.second,
      Frozen.taxicabPoints, taxiDistance]
    norm_num [abs_of_neg, abs_of_pos]

theorem frozenCore : Frozen.Statement := by
  refine ⟨euclideanLower, ?_, ?_, ?_, ?_, by norm_num, supGap, taxiGap⟩
  · intro t ht
    refine ⟨by ring, by ring, ?_⟩
    intro ε he
    obtain ⟨p,q,_,pos,lo,hi,ev⟩ := nearBudget ht ht he
    rw [show (t+t)^2 = 4*t^2 by ring] at lo hi
    exact ⟨p,q,(lt_min_iff.mp pos).1,(lt_min_iff.mp pos).2,lo,hi,ev.mono fun _ h => h.1⟩
  · intro supply t p q ht hp hq h
    exact supply ht ht hp hq (by linarith only [h])
  · intro t u p q ht hu _ big pos
    exact packing ht hu big pos
  · intro t u ht hu hne
    have he : 0 < 2*(t^2+u^2) - (t+u)^2 := by
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    obtain ⟨p,q,big,pos,lo,hi,ev⟩ := nearBudget ht hu he
    exact ⟨p,q,big,pos,lo,by linarith only [hi],ev⟩
