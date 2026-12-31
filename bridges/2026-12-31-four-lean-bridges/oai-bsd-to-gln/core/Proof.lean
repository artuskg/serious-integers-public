import Frozen

-- Each table stores its own split p ≤ N, unrestricted height and four signed ports.
private def CycleTable (N : ℕ) :=
  (p : {k : ℕ // k ≤ N}) × ℕ ×
    (Fin 4 → Fin (2 ^ N) → Fin (2 ^ p.val) → Fin (2 ^ (N - p.val)) → SignType)

private def tableSplit {N : ℕ} (t : CycleTable N) : ℕ := t.1.val
private lemma split_le {N : ℕ} (t : CycleTable N) : tableSplit t ≤ N := t.1.property
private def tableHeight {N : ℕ} (t : CycleTable N) : ℕ := t.2.1

private def port {N : ℕ} (t : CycleTable N) :
    Fin 4 → Fin (2 ^ N) → Fin (2 ^ tableSplit t) → Fin (2 ^ (N - tableSplit t)) → SignType :=
  t.2.2

private def atHeight {N : ℕ} (t : CycleTable N) (h : ℕ) : CycleTable N :=
  ⟨t.1, h, t.2.2⟩

private noncomputable def contract {N : ℕ} (t : CycleTable N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, (port t 0 (x 0) i k : ℝ) * (port t 1 (x 1) i l : ℝ) *
    (port t 2 (x 2) j l : ℝ) * (port t 3 (x 3) j k : ℝ)) / 2 ^ tableHeight t

private def oppositePairIndicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

private def HasDyadicCycleApproximation (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → CycleTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ),
    ∀ x, |θ * oppositePairIndicator N x - ∑ j, contract (t j) x - Z x| ≤ acc

private lemma relaxError {N J : ℕ} {θ a b : ℝ}
    (ha : HasDyadicCycleApproximation N J θ a) (hab : a ≤ b) :
    HasDyadicCycleApproximation N J θ b := by
  obtain ⟨t, Z, h⟩ := ha
  exact ⟨t, Z, fun x => (h x).trans hab⟩

private def DyadicCycleLowerBound : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop,
    ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
      ¬ HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

-- From a Euclidean flat to the dyadic obstruction.
-- Two parallel edges with one alphabet. Their endpoints agree independently.
private noncomputable def pairTen (a b c d : Fin 4) (A : Type) [Finite A] :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b A * OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ c d A

private noncomputable def sides (p q : ℕ) : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  pairTen 0 1 2 3 (Fin (2 ^ p)) * pairTen 0 3 1 2 (Fin (2 ^ q))

private def raw {N : ℕ} (s : CycleTable N) (y : Fin 4 → Fin (2 ^ N)) : ℤ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (port s 0 (y 0) i k : ℤ) * (port s 1 (y 1) i l : ℤ) *
    (port s 2 (y 2) j l : ℤ) * (port s 3 (y 3) j k : ℤ)

private lemma raw_contract {N : ℕ} (s : CycleTable N) (y : Fin 4 → Fin (2 ^ N)) :
    contract s y = (raw s y : ℝ) / 2 ^ tableHeight s := by
  simp [contract, raw]

private lemma pair_sum (a b c d : Fin 4) {A : Type} [Fintype A]
    (f : (A × A) × (A × A) → ℚ) :
    (∑ z : (A × A) × (A × A), (pairTen a b c d A).val z * f z) =
      ∑ i, ∑ j, f ((i,i),(j,j)) := by
  classical
  simp only [pairTen, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.mul_val, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val, Fintype.sum_prod_type,
    ite_mul, zero_mul, one_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private lemma sides_sum (p q : ℕ)
    (f : (sides p q).I → ℚ) :
    (∑ᶠ z, (sides p q).val z * f z) =
    ∑ i : Fin (2 ^ p), ∑ j : Fin (2 ^ p), ∑ k : Fin (2 ^ q), ∑ l : Fin (2 ^ q),
      f (((i,i),(j,j)),((k,k),(l,l))) := by
  let A := Fin (2 ^ p)
  let B := Fin (2 ^ q)
  let x := pairTen 0 1 2 3 A
  let y := pairTen 0 3 1 2 B
  change (∑ᶠ z : ((A × A) × (A × A)) × ((B × B) × (B × B)),
    x.val z.1 * y.val z.2 * f z) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine (pair_sum 0 1 2 3 (A := A) (fun i => ∑ j : (B × B) × (B × B), y.val j * f (i,j))).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    pair_sum 0 3 1 2 (A := B) (fun z => f (((i,i),(j,j)),z))

private lemma applyThree {A B C D : Type} (f : A → B → C → D)
    {a a' : A} {b b' : B} {c c' : C} (ha : a = a') (hb : b = b') (hc : c = c') :
    f a b c = f a' b' c' := by rw [ha, hb, hc]

-- A restriction kernel built from the four ports. Each factor only reads
-- the two incident edge ends and the output coordinate at its own vertex.
private lemma raw_restriction {N : ℕ} (s : CycleTable N)
    (b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box (Fin 4)) (y : b.I → (Fin 4 → Fin (2 ^ N)))
    (hy : ∀ (p : Fin 4) (i j : b.I), b.fmt.agrees p i j → y i p = y j p) :
    b.tensor (fun z => (raw s (y z) : ℚ)) ≤ sides (tableSplit s) (N - tableSplit s) := by
  let t := sides (tableSplit s) (N - tableSplit s)
  let fmt := t.fmt.prod b.fmt
  let a : t.I × b.I → ℚ := fun z => port s 0 (y z.2 0) z.1.1.1.1 z.1.2.1.1
  let e : t.I × b.I → ℚ := fun z => port s 1 (y z.2 1) z.1.1.1.2 z.1.2.2.1
  let c : t.I × b.I → ℚ := fun z => port s 2 (y z.2 2) z.1.1.2.1 z.1.2.2.2
  let d : t.I × b.I → ℚ := fun z => port s 3 (y z.2 3) z.1.1.2.2 z.1.2.1.2
  have ha : fmt.Local 0 a := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (port s 0) (hy 0 _ _ h.2) (h.1.1.1.1 rfl) (h.1.2.1.1 rfl))
  have he : fmt.Local 1 e := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (port s 1) (hy 1 _ _ h.2) (h.1.1.1.2 rfl) (h.1.2.2.1 rfl))
  have hc : fmt.Local 2 c := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (port s 2) (hy 2 _ _ h.2) (h.1.1.2.1 rfl) (h.1.2.2.2 rfl))
  have hd : fmt.Local 3 d := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (port s 3) (hy 3 _ _ h.2) (h.1.1.2.2 rfl) (h.1.2.1.2 rfl))
  let k : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker t.toBox b ℚ :=
    ⟨fun i j => a (i,j) * e (i,j) * c (i,j) * d (i,j),
      ((ha.sep.mul he.sep).mul hc.sep).mul hd.sep⟩
  refine ⟨k, ?_⟩
  funext z
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.act_apply, sides_sum (tableSplit s) (N - tableSplit s) (fun i => k.val i z)]
  simp only [raw, k, a, e, c, d, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]

-- Group the 32 binary letters of each block into a single alphabet.
private noncomputable def demand : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  pairTen 0 2 1 3 (Fin 32 → Bool)

private noncomputable def numberWord (n : ℕ) :
    (Fin n → Fin 32 → Bool) ≃ Fin (2 ^ (32 * n)) :=
  Fintype.equivFinOfCardEq (by simp [pow_mul])

private noncomputable def readWord (n : ℕ) (x : (demand ^ n).I) : Fin 4 → Fin (2 ^ (32 * n)) :=
  ![numberWord n (fun i => (x i).1.1), numberWord n (fun i => (x i).2.1),
    numberWord n (fun i => (x i).1.2), numberWord n (fun i => (x i).2.2)]

private lemma readWord_local (n : ℕ) (p : Fin 4) (x y : (demand ^ n).I)
    (h : (demand ^ n).fmt.agrees p x y) : readWord n x p = readWord n y p := by
  fin_cases p
  · exact congrArg (numberWord n) (funext fun i => (h i).1.1 rfl)
  · exact congrArg (numberWord n) (funext fun i => (h i).2.1 rfl)
  · exact congrArg (numberWord n) (funext fun i => (h i).1.2 rfl)
  · exact congrArg (numberWord n) (funext fun i => (h i).2.2 rfl)

private lemma demand_letter {A : Type} [Finite A] [DecidableEq A] (z : (A × A) × A × A) :
    (pairTen 0 2 1 3 A).val z =
    if z.1.1 = z.1.2 ∧ z.2.1 = z.2.2 then (1 : ℚ) else 0 := by
  simp only [pairTen, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.mul_val, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val]
  by_cases h : z.1.1 = z.1.2 <;> simp [h]

private lemma demand_value (n : ℕ) (x : (demand ^ n).I) :
    (demand ^ n).val x = (oppositePairIndicator (32 * n) (readWord n x) : ℚ) := by
  classical
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pow_val]
  have oneBlock (i : Fin n) : demand.val (x i) =
      if (x i).1.1 = (x i).1.2 ∧ (x i).2.1 = (x i).2.2 then (1 : ℚ) else 0 :=
    @demand_letter (Fin 32 → Bool) _ (Classical.typeDecidableEq _) (x i)
  simp only [oneBlock, Fintype.prod_ite_zero, Finset.prod_const_one, forall_and]
  have inj (f g : Fin n → Fin 32 → Bool) :
      numberWord n f = numberWord n g ↔ ∀ i, f i = g i :=
    (numberWord n).injective.eq_iff.trans funext_iff
  simp [oppositePairIndicator, readWord, inj]

private lemma pair_integral (a b c d : Fin 4) (A : Type) [Finite A] :
    (pairTen a b c d A).Integral :=
  (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.integral_wire a b A).mul (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.integral_wire c d A)

private lemma pair_nz (a b c d : Fin 4) (A : Type) [Finite A] [Nonempty A] :
    (pairTen a b c d A).NZ :=
  (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_nz a b A).mul (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_nz c d A)

private noncomputable def blockSource : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  (pairTen 0 1 2 3 Bool ^ (33 : ℕ) + pairTen 0 3 1 2 Bool ^ (33 : ℕ)) *
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.diag ℚ (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full (Fin 4)) Bool

private lemma sum_integral {a b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ}
    (ha : a.Integral) (hb : b.Integral) : (a + b).Integral := by
  obtain ⟨B, e⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.isStack_add a b
  intro i
  rw [e]
  by_cases h : i ∈ Set.range B.index
  · obtain ⟨⟨l, j⟩, rfl⟩ := h
    rw [B.stack_index]
    cases l
    · exact hb j
    · exact ha j
  · rw [B.stack_of_not_mem _ h]
    exact isIntegral_zero

private lemma source_integral : blockSource.Integral := by
  classical
  refine (sum_integral ((pair_integral 0 1 2 3 Bool).pow 33)
    ((pair_integral 0 3 1 2 Bool).pow 33)).mul ?_
  intro i
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.diag_val]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

private lemma source_nz : blockSource.NZ :=
  ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.add_nz ..).mpr (Or.inl ((pair_nz 0 1 2 3 Bool).pow 33))).mul
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.diag_nz _ _)

private noncomputable def price (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (a b c d : Fin 4) : ℝ :=
  (F.dist a b + F.dist c d) * Real.log 2

private noncomputable def larger (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) : ℝ :=
  max (price F 0 1 2 3) (price F 0 3 1 2)

private lemma pair_price (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (a b c d : Fin 4)
    (A : Type) [Finite A] [Nonempty A] (p : ℕ) (hp : Nat.card A = 2 ^ p) :
    F (pairTen a b c d A) = ↑((p : ℝ) * price F a b c d) := by
  rw [pairTen, F.mul, F.wire, F.wire, hp, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    ← WithBot.coe_add]
  unfold price
  congr 1
  ring

private lemma bool_price (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (a b c d : Fin 4) :
    F (pairTen a b c d Bool ^ (33 : ℕ)) = ↑((33 : ℝ) * price F a b c d) := by
  rw [F.pow, pair_price F a b c d Bool 1 (by simp [Nat.card_eq_fintype_card]),
    ← WithBot.coe_nsmul, nsmul_eq_mul]
  norm_num

private lemma sides_le (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) {N : ℕ} (s : CycleTable N) :
    F (sides (tableSplit s) (N - tableSplit s)) ≤ ↑((N : ℝ) * larger F) := by
  rw [sides, F.mul, pair_price F 0 1 2 3 _ (tableSplit s) (Nat.card_fin _),
    pair_price F 0 3 1 2 _ (N - tableSplit s) (Nat.card_fin _), ← WithBot.coe_add, WithBot.coe_le_coe]
  calc
    _ ≤ (tableSplit s : ℝ) * larger F + ((N - tableSplit s : ℕ) : ℝ) * larger F :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (split_le s)]

private lemma source_price (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) :
    F blockSource =
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.lse (F.width (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full (Fin 4))) (fun i : Bool =>
        cond i (↑((33 : ℝ) * price F 0 1 2 3)) (↑((33 : ℝ) * price F 0 3 1 2))) +
      ↑(F.width (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full (Fin 4)) * Real.log 2) := by
  rw [blockSource, F.mul, F.add, F.diag, bool_price, bool_price]
  simp [Nat.card_eq_fintype_card]

private lemma powered_lower (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (hF : F.Normalized) (n : ℕ) :
    ↑(((32 * n : ℕ) : ℝ) * larger F + (n : ℝ) * Real.log 2) ≤ F (blockSource ^ n) := by
  let p := fun i : Bool => cond i (↑((33 : ℝ) * price F 0 1 2 3) : WithBot ℝ)
    (↑((33 : ℝ) * price F 0 3 1 2))
  have hn : 0 ≤ larger F := le_trans
    (mul_nonneg (add_nonneg (F.dist_nonneg 0 1) (F.dist_nonneg 2 3)) OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos.le)
      (le_max_left _ _)
  have hl : ↑((33 : ℝ) * larger F) ≤ OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.lse 1 p := by
    unfold larger
    rcases le_total (price F 0 1 2 3) (price F 0 3 1 2) with h|h
    · rw [max_eq_right h]
      exact OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.le_lse 1 p false
    · rw [max_eq_left h]
      exact OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.le_lse 1 p true
  rw [F.pow, source_price, hF.2, one_mul]
  refine le_trans ?_ (nsmul_le_nsmul_right (add_le_add_left hl (↑(Real.log 2) : WithBot ℝ)) n)
  rw [← WithBot.coe_add, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hn]

-- Truncate by zeroing the scalar, leaving the number of summands unchanged.
private def weight (m H h : ℕ) : ℚ := if h ≤ H then 2 ^ m / 2 ^ h else 0

private def termAt {N : ℕ} (m H : ℕ) (s : CycleTable N)
    (y : Fin 4 → Fin (2 ^ N)) : ℚ := weight m H (tableHeight s) * raw s y

private noncomputable def approxWord {n J : ℕ} (m H : ℕ)
    (s : Fin J → CycleTable (32 * n)) : (demand ^ n).I → ℚ :=
  fun x => ∑ i, termAt m H (s i) (readWord n x)

private lemma log_count {J n : ℕ} (hJ : (J : ℝ) ≤ 2 ^ n) :
    Real.log J ≤ (n : ℝ) * Real.log 2 := by
  by_cases h : J = 0
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos.le
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hJ

private lemma term_price {N : ℕ} (s : CycleTable N)
    (b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box (Fin 4)) (y : b.I → (Fin 4 → Fin (2 ^ N)))
    (hy : ∀ (p : Fin 4) (i j : b.I), b.fmt.agrees p i j → y i p = y j p)
    (m H : ℕ) (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (hF : F.Triv) :
    F (b.tensor (fun z => termAt m H s (y z))) ≤ ↑((N : ℝ) * larger F) := by
  have h := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.smul_le (weight m H (tableHeight s)) (b.tensor (fun z => (raw s (y z) : ℚ)))
  exact (hF.monotone h).trans ((hF.monotone (raw_restriction s b y hy)).trans (sides_le F s))

private lemma dominance {n J : ℕ} (m H : ℕ) (hJ : (J : ℝ) ≤ 2 ^ n)
    (s : Fin J → CycleTable (32 * n))
    (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (hF : F.Normalized) :
    F ((demand ^ n).toBox.tensor (approxWord m H s)) ≤ F (blockSource ^ n) := by
  let b := (demand ^ n).toBox
  let u : Fin J → b.I → ℚ := fun i x => termAt m H (s i) (readWord n x)
  have hu : approxWord m H s = ∑ i, u i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  have h := F.sum_le b.on_full Finset.univ u (fun i _ =>
    term_price (s i) b (readWord n) (readWord_local n) m H F hF.1)
  rw [hF.2, one_mul, Finset.card_univ, Fintype.card_fin, ← WithBot.coe_add] at h
  rw [hu]
  exact h.trans ((WithBot.coe_le_coe.mpr
    (add_le_add_right (log_count hJ) _)).trans (powered_lower F hF n))

-- Evaluate the two matchings and the diagonal matching in a Euclidean square.
private noncomputable def squarePt : Fin 4 → Frozen.Plane :=
  ![WithLp.toLp 2 ![(0 : ℝ),0], WithLp.toLp 2 ![(1 : ℝ),0],
    WithLp.toLp 2 ![(1 : ℝ),1], WithLp.toLp 2 ![(0 : ℝ),1]]

private lemma square_distances (g : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF Frozen.Plane ℚ) (hg : g.dist = dist) :
    let F := g.pull squarePt
    F.dist 0 1 = 1 ∧ F.dist 0 3 = 1 ∧ F.dist 1 2 = 1 ∧ F.dist 2 3 = 1 ∧
    F.dist 0 2 = Real.sqrt 2 ∧ F.dist 1 3 = Real.sqrt 2 := by
  dsimp only
  simp only [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.pull_dist, hg]
  norm_num [squarePt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma square_gap (g : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF Frozen.Plane ℚ) (hg : g.dist = dist) :
    (g.pull squarePt) blockSource < (g.pull squarePt) demand := by
  let F := g.pull squarePt
  obtain ⟨h01, h03, h12, h23, h02, h13⟩ := square_distances g hg
  have hwidth : F.width (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full (Fin 4)) ≤ 4 := by
    have w := F.width_le_sum (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full (Fin 4)) 0
    rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full_eq_univ, Fin.sum_univ_four, F.dist_self, h01, h02, h03] at w
    have hw := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.full_eq_univ]
    nlinarith
  have he : price F 0 1 2 3 = 2 * Real.log 2 := by
    unfold price
    rw [h01, h23]
    ring
  have hv : price F 0 3 1 2 = 2 * Real.log 2 := by
    unfold price
    rw [h03, h12]
    ring
  have hd : price F 0 2 1 3 = 2 * Real.sqrt 2 * Real.log 2 := by
    unfold price
    rw [h02, h13]
    ring
  change F blockSource < F demand
  rw [source_price F, he, hv, demand, pair_price F 0 2 1 3 _ 32 (by
    simp [Nat.card_eq_fintype_card]), hd]
  simp only [Bool.cond_self, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.lse_const Bool (F.width_nonneg _),
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ← WithBot.coe_add,
    WithBot.coe_lt_coe]
  have hs : (5 : ℝ) / 4 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith [mul_le_mul_of_nonneg_right hwidth OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos.le,
    mul_lt_mul_of_pos_right hs OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos]

private lemma sum_abs_bound {J : ℕ} (f : Fin J → ℝ) (r : ℝ)
    (h : ∀ i, |f i| ≤ r) : |∑ i, f i| ≤ J * r :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp))

private lemma sign_le (s : SignType) : |(s : ℝ)| ≤ 1 := by
  cases s <;> norm_num [SignType.cast]

private lemma four_le (a b c d : SignType) :
    |(a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)| ≤ 1 := by
  have step {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
  exact step (step (step (sign_le a) (sign_le b)) (sign_le c)) (sign_le d)

private lemma raw_bound {N : ℕ} (s : CycleTable N) (y : Fin 4 → Fin (2 ^ N)) :
    |(raw s y : ℝ)| ≤ (2 : ℝ) ^ (2 * N) := by
  have size : ((↑(2 ^ (tableSplit s) : ℕ) : ℝ) * ((↑(2 ^ (tableSplit s) : ℕ) : ℝ) *
      ((↑(2 ^ (N - tableSplit s) : ℕ) : ℝ) * ((↑(2 ^ (N - tableSplit s) : ℕ) : ℝ) * 1)))) =
      2 ^ (2 * N) := by
    push_cast
    have eq : 2 * N = (tableSplit s) + ((tableSplit s) + ((N - tableSplit s) + (N - tableSplit s))) := by
      have hp := split_le s
      omega
    rw [eq, pow_add, pow_add, pow_add, mul_one]
  rw [← size]
  simp only [raw, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  apply sum_abs_bound
  intro i
  apply sum_abs_bound
  intro j
  apply sum_abs_bound
  intro k
  apply sum_abs_bound
  intro l
  exact four_le _ _ _ _

-- At the cutoff keep the whole coefficient. Above it charge one unit of 2^(-m).
private lemma tail_one {N : ℕ} (m : ℕ) (s : CycleTable N) (y : Fin 4 → Fin (2 ^ N)) :
    |(2 : ℝ)^m * contract s y - (termAt m (2*m + 2*N) s y : ℝ)| ≤ (2^m : ℝ)⁻¹ := by
  rw [raw_contract]
  by_cases h : tableHeight s ≤ 2*m + 2*N
  · simp only [termAt, weight, ite_eq_left h, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_intCast]
    rw [mul_div_assoc', div_mul_eq_mul_div, sub_self, abs_zero]
    positivity
  · simp only [termAt, weight, ite_eq_right h, zero_mul, Rat.cast_zero, sub_zero]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^m),
      abs_of_pos (by positivity : (0:ℝ) < 2^(tableHeight s)), ← mul_div_assoc,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2 : ℝ)^m * 2^(2*N) * 2^m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (raw_bound s y) (by positivity)) (by positivity)
      _ = 2^(2*m + 2*N) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)

-- The original residual and all discarded tables together cost (1+J)/2^m.
private lemma scaled_error {n J N m r : ℕ} (s : Fin J → CycleTable N)
    (y : Fin 4 → Fin (2 ^ N)) (z : ℤ) (hJ : (J : ℝ) ≤ 2 ^ n) (hm : n + 1 + r ≤ m)
    (h : |(1 : ℝ) / 2^m * oppositePairIndicator N y - (∑ i, contract (s i) y) - z| ≤
      1 / 2^(2*m)) :
    |(oppositePairIndicator N y : ℝ) - (∑ i, (termAt m (2*m+2*N) (s i) y : ℝ)) -
      2^m * z| ≤ (2^r : ℝ)⁻¹ := by
  let S := (2 : ℝ)^m
  let a := (oppositePairIndicator N y : ℝ)
  let f := fun i => contract (s i) y
  let g := fun i => (termAt m (2*m+2*N) (s i) y : ℝ)
  let e := 1 / S * a - (∑ i, f i) - z
  have hS : 0 < S := by unfold S; positivity
  have he : |S * e| ≤ (2^m : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left h hS.le).trans_eq ?_
    change S * (1 / (2 : ℝ)^(2*m)) = S⁻¹
    rw [two_mul, pow_add]
    change S * (1 / (S * S)) = S⁻¹
    field_simp
  have ht : |∑ i, (S * f i - g i)| ≤ (J : ℝ) * (2^m : ℝ)⁻¹ :=
    sum_abs_bound _ _ fun i => tail_one m (s i) y
  have hd : a - (∑ i, g i) - S * z = S * e + ∑ i, (S * f i - g i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold e
    rw [mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hS.ne', one_mul]
    ring
  have hcount : 1 + (J : ℝ) ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  rw [hd]
  refine (abs_add_le _ _).trans ((add_le_add he ht).trans ?_)
  rw [← one_add_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (2 : ℝ)^r)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hm

private lemma word_error {n J m r : ℕ} (s : Fin J → CycleTable (32*n))
    (Z : (Fin 4 → Fin (2 ^ (32*n))) → ℤ) (hJ : (J : ℝ) ≤ 2 ^ n) (hm : n + 1 + r ≤ m)
    (h : ∀ y, |(1 : ℝ) / 2^m * oppositePairIndicator (32*n) y -
      (∑ i, contract (s i) y) - Z y| ≤ 1 / 2^(2*m)) :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Error r ((demand ^ n).val - approxWord m (2*m + 2*(32*n)) s) := by
  apply OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.error_rat
  intro x
  refine ⟨2^(m-r) * Z (readWord n x), ?_⟩
  rw [Pi.sub_apply, demand_value, approxWord]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [← mul_assoc ((2:ℝ)^r) ((2:ℝ)^(m-r)), ← pow_add, Nat.add_sub_of_le (show r ≤ m by omega)]
  exact scaled_error s _ _ hJ hm (h (readWord n x))

private lemma term_integral {N : ℕ} (m H : ℕ) (s : CycleTable N)
    (y : Fin 4 → Fin (2 ^ N)) : IsIntegral ℤ ((2 : ℚ)^H * termAt m H s y) := by
  by_cases h : tableHeight s ≤ H
  · have e : (2 : ℚ)^H * termAt m H s y =
        ((2^(H - tableHeight s) * 2^m * raw s y : ℤ) : ℚ) := by
      unfold termAt weight
      rw [ite_eq_left h]
      push_cast
      conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
      field_simp
    rw [e]
    exact isIntegral_intCast _
  · simp only [termAt, weight, ite_eq_right h, zero_mul, mul_zero]
    exact isIntegral_zero

private lemma word_whole {n J : ℕ} (s : Fin J → CycleTable (32*n))
    (m H : ℕ) : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Whole (((2^H : ℕ) : ℚ) • approxWord m H s) := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, approxWord, Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
  exact IsIntegral.sum _ fun j _ => term_integral m H (s j) _

-- Negating the frequent lower bound supplies approximants at every
-- sufficiently large multiple of 32. The accuracy parameter is chosen first.
private lemma count_relax (n J : ℕ)
    (hJ : (J : ℝ) ≤ 2 ^ ((1 / 64 : ℝ) * ((32 * n : ℕ) : ℝ))) :
    (J : ℝ) ≤ 2 ^ n := by
  rw [← Real.rpow_natCast]
  apply hJ.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma eventually_approx (hn : ¬ DyadicCycleLowerBound) (C : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∃ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / 64 : ℝ) * N) ∧
      HasDyadicCycleApproximation N J (1 / 2^(C*N)) (1 / 2^(2*C*N)) := by
  have h : ¬ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / 64 : ℝ) * N) →
      ¬ HasDyadicCycleApproximation N J (1 / 2^(C*N)) (1 / 2^(2*C*N)) :=
    fun e => hn ⟨1 / 64, C, by norm_num, e⟩
  rw [Filter.not_frequently, Filter.eventually_atTop] at h
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun N hN => ?_⟩
  by_contra he
  exact hM N hN (fun J hJ ha => he ⟨J, hJ, ha⟩)

private lemma build_lift (h : ¬ DyadicCycleLowerBound) :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Liftable blockSource demand := by
  intro c hc j hj
  let C := 32*c + 1
  obtain ⟨M, hM⟩ := eventually_approx h C
  let n := max (max M j) ((2*C + 2)*32*j)
  have hM' : M ≤ n := (le_max_left M j).trans (le_max_left _ _)
  have hj' : j ≤ n := (le_max_right M j).trans (le_max_left _ _)
  have hc' : (2*C + 2)*32*j ≤ n := le_max_right _ _
  obtain ⟨J, hJ, s, Z, hs⟩ := hM (32*n) (by omega)
  have hcount := count_relax n J hJ
  let m := C*(32*n)
  let H := 2*m + 2*(32*n)
  have hprecision : n + 1 + c*n ≤ m := by
    unfold m C
    nlinarith
  have hden : H*j ≤ n*n := by
    calc
      H*j = (2*C + 2)*32*j*n := by unfold H m; ring
      _ ≤ n*n := Nat.mul_le_mul_right n hc'
  refine ⟨n, hj', approxWord m H s, ?_, ⟨2^H, by positivity, ?_, word_whole s m H⟩,
    fun F _ hF => dominance m H hcount s F hF⟩
  · apply word_error s Z hcount hprecision
    simpa only [m, mul_assoc] using hs
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hden

private lemma dyadicOfFlat :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ →
    DyadicCycleLowerBound := by
  intro h
  obtain ⟨g, hg, hd⟩ := h
  by_contra hbad
  have hs := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.supplies_of_liftable source_integral source_nz
    (pair_integral 0 2 1 3 (Fin 32 → Bool)) (build_lift hbad)
  exact (square_gap g hd).not_ge ((hg.pull squarePt).mono hs)

-- From the dyadic obstruction to the crossing claim.
-- At an unused block position the padded port is zero, even for an empty leg.
private noncomputable def padPort {I J X Y : Type} (i : I ↪ X) (j : J ↪ Y)
    (f : I → J → Bool) (x : X) (y : Y) : SignType :=
  Function.extend (i.prodMap j) (fun z => if f z.1 z.2 then 1 else 0) (fun _ => 0) (x, y)

private lemma portHit {I J X Y : Type} (i : I ↪ X) (j : J ↪ Y) (f : I → J → Bool)
    (a : I) (b : J) : padPort i j f (i a) (j b) = if f a b then 1 else 0 :=
  (i.prodMap j).injective.extend_apply (fun z => if f z.1 z.2 then 1 else 0) (fun _ => 0) (a, b)

private lemma portRange {I J X Y : Type} {i : I ↪ X} {j : J ↪ Y} {f : I → J → Bool}
    {x : X} {y : Y} (h : (padPort i j f x y : ℝ) ≠ 0) :
    ∃ a b, i a = x ∧ j b = y := by
  have mem : ∃ z, (i.prodMap j) z = (x, y) := by
    by_contra hn
    apply h
    unfold padPort
    rw [Function.extend_apply' _ _ _ hn]
    simp
  obtain ⟨⟨a, b⟩, e⟩ := mem
  exact ⟨a, b, congrArg Prod.fst e, congrArg Prod.snd e⟩

private lemma fourBits (a b c d : Bool) :
    ((if a ∧ b ∧ c ∧ d then 1 else 0 : ℤ) : ℝ) =
      ((if a then 1 else 0 : SignType) : ℝ) * ((if b then 1 else 0 : SignType) : ℝ) *
      ((if c then 1 else 0 : SignType) : ℝ) * ((if d then 1 else 0 : SignType) : ℝ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

-- The outer index is (ab block, cd block, da block, bc block, ac, bd).
-- The inner one has exactly the contraction order (ab, cd, da, bc).
private lemma blockSum {I J K L M N U V P Q : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
    [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
    (i : I ↪ M × U) (j : J ↪ N × V) (k : K ↪ M × U) (l : L ↪ N × V)
    (A : L → I → P → Bool) (B : I → J → Q → Bool)
    (C : J → K → P → Bool) (D : K → L → Q → Bool) :
    ((∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
      if A d a p ∧ B a b q ∧ C b c p ∧ D c d q then 1 else 0 : ℤ) : ℝ) =
    ∑ z : M × M × N × N × P × Q, ∑ u, ∑ w, ∑ v, ∑ t,
      (padPort l i (fun d a => A d a z.2.2.2.2.1) (z.2.2.1,v) (z.1,u) : ℝ) *
      (padPort i j (fun a b => B a b z.2.2.2.2.2) (z.1,u) (z.2.2.2.1,t) : ℝ) *
      (padPort j k (fun b c => C b c z.2.2.2.2.1) (z.2.2.2.1,t) (z.2.1,w) : ℝ) *
      (padPort k l (fun c d => D c d z.2.2.2.2.2) (z.2.1,w) (z.2.2.1,v) : ℝ) := by
  let pack : I × J × K × L × P × Q → (M × M × N × N × P × Q) × U × U × V × V :=
    fun ⟨a,b,c,d,p,q⟩ => (((i a).1,(k c).1,(l d).1,(j b).1,p,q),
      (i a).2,(k c).2,(l d).2,(j b).2)
  have inj : Function.Injective pack := by
    rintro ⟨a,b,c,d,p,q⟩ ⟨a',b',c',d',p',q'⟩ e
    simp only [pack, Prod.mk.injEq] at e
    rcases e with ⟨⟨ia,kc,ld,jb,rfl,rfl⟩,ia',kc',ld',jb'⟩
    have ea := i.injective (Prod.ext ia ia')
    have eb := j.injective (Prod.ext jb jb')
    have ec := k.injective (Prod.ext kc kc')
    have ed := l.injective (Prod.ext ld ld')
    rw [ea, eb, ec, ed]
  let f : I × J × K × L × P × Q → ℝ := fun ⟨a,b,c,d,p,q⟩ =>
    ((if A d a p ∧ B a b q ∧ C b c p ∧ D c d q then 1 else 0 : ℤ) : ℝ)
  let g : (M × M × N × N × P × Q) × U × U × V × V → ℝ :=
    fun ⟨⟨r,s,y,z,p,q⟩,u,w,v,t⟩ =>
      (padPort l i (fun d a => A d a p) (y,v) (r,u) : ℝ) *
      (padPort i j (fun a b => B a b q) (r,u) (z,t) : ℝ) *
      (padPort j k (fun b c => C b c p) (z,t) (s,w) : ℝ) *
      (padPort k l (fun c d => D c d q) (s,w) (y,v) : ℝ)
  have outside : ∀ z ∉ Set.range pack, g z = 0 := by
    rintro ⟨⟨r,s,y,z,p,q⟩,u,w,v,t⟩ h
    by_contra ne
    dsimp only [g] at ne
    have left := left_ne_zero_of_mul ne
    obtain ⟨d,a,hd,ha⟩ := portRange (left_ne_zero_of_mul (left_ne_zero_of_mul left))
    obtain ⟨b,c,hb,hc⟩ := portRange (right_ne_zero_of_mul left)
    exact h ⟨(a,b,c,d,p,q), by simp only [pack, ha, hb, hc, hd]⟩
  have inside : ∀ z, f z = g (pack z) := by
    rintro ⟨a,b,c,d,p,q⟩
    simp only [f, g, pack, Prod.mk.eta, portHit]
    exact fourBits _ _ _ _
  have eq := Fintype.sum_of_injective pack inj f g outside inside
  simpa only [Fintype.sum_prod_type, f, g, Int.cast_sum] using eq

private lemma realizeBlocks {n p m r ab bc cd da ac bd : ℕ} (hp : p ≤ n)
    (i : Fin ab ↪ Fin m × Fin (2 ^ p)) (j : Fin bc ↪ Fin r × Fin (2 ^ (n - p)))
    (k : Fin cd ↪ Fin m × Fin (2 ^ p)) (l : Fin da ↪ Fin r × Fin (2 ^ (n - p)))
    {F : (Fin 4 → Fin (2 ^ n)) → ℤ} (sq : GaussianFoundations.Seed.IsSquare ab bc cd da ac bd F) :
    ∃ T : Fin (m * (m * (r * (r * (ac * bd))))) → CycleTable n,
      ∀ (h : ℕ) (x : Fin 4 → Fin (2 ^ n)),
        (∑ z, contract (atHeight (T z) h) x) =
          (F x : ℝ) / 2 ^ h := by
  classical
  obtain ⟨A,B,C,D,eq⟩ := sq
  let S := Fin m × Fin m × Fin r × Fin r × Fin ac × Fin bd
  let t : S → CycleTable n := fun z =>
    ⟨⟨p, hp⟩, 0, fun a x u v =>
      ![padPort l i (fun d a => A x d a z.2.2.2.2.1) (z.2.2.1,v) (z.1,u),
        padPort i j (fun a b => B x a b z.2.2.2.2.2) (z.1,u) (z.2.2.2.1,v),
        padPort j k (fun b c => C x b c z.2.2.2.2.1) (z.2.2.2.1,v) (z.2.1,u),
        padPort k l (fun c d => D x c d z.2.2.2.2.2) (z.2.1,u) (z.2.2.1,v)] a⟩
  let e : Fin (m * (m * (r * (r * (ac * bd))))) ≃ S :=
    (Fintype.equivFinOfCardEq (α := S) (by simp [S])).symm
  refine ⟨t ∘ e, fun h x => ?_⟩
  refine (e.sum_comp (fun z => contract (atHeight (t z) h) x)).trans ?_
  simp only [contract, atHeight, tableHeight, ← Finset.sum_div]
  rw [eq x]
  exact congrArg (fun y : ℝ => y / 2 ^ h)
    (blockSum i j k l (A (x 0)) (B (x 1)) (C (x 2)) (D (x 3))).symm

private lemma squareBound {n ab bc cd da ac bd : ℕ} {F : (Fin 4 → Fin (2 ^ n)) → ℤ}
    (sq : GaussianFoundations.Seed.IsSquare ab bc cd da ac bd F) (x : Fin 4 → Fin (2 ^ n)) :
    |(F x : ℝ)| ≤ (ab : ℝ) * (bc * (cd * (da * (ac * (bd : ℝ))))) := by
  obtain ⟨A,B,C,D,eq⟩ := sq
  let S := Fin ab × Fin bc × Fin cd × Fin da × Fin ac × Fin bd
  let f : S → ℝ := fun ⟨a,b,c,d,p,q⟩ =>
    ((if A (x 0) d a p ∧ B (x 1) a b q ∧ C (x 2) b c p ∧ D (x 3) c d q then 1 else 0 : ℤ) : ℝ)
  have h : (F x : ℝ) = ∑ z, f z := by
    rw [eq x]
    simp only [f, S, Int.cast_sum, Fintype.sum_prod_type]
  rw [h]
  apply (Finset.abs_sum_le_sum_abs f _).trans
  have le := Finset.sum_le_card_nsmul Finset.univ (fun z => |f z|) (1 : ℝ) (by
    rintro ⟨a,b,c,d,p,q⟩ _
    dsimp only [f]
    split <;> norm_num)
  simpa [S] using le

private lemma embedLeg {s m p : ℕ} (h : (s : ℝ) ≤ m * (2 : ℝ) ^ p) :
    Nonempty (Fin s ↪ Fin m × Fin (2 ^ p)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast h

private lemma splitSizes {θ η : ℝ} {n : ℕ} (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    ∃ p : ℕ, p ≤ n ∧
      (2 : ℝ) ^ ((θ + η) * n) ≤ (⌈2 * (2 : ℝ) ^ (η * n)⌉₊ : ℝ) * (2 : ℝ) ^ p ∧
      (2 : ℝ) ^ ((1 - θ + η) * n) ≤ (⌈(2 : ℝ) ^ (η * n)⌉₊ : ℝ) * (2 : ℝ) ^ (n - p) := by
  let p := ⌊θ * n⌋₊
  have hp : p ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ht')
  have h1 : θ * n < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (p : ℝ) ≤ θ * n := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg _))
  have pos : (0 : ℝ) < 2 := by norm_num
  refine ⟨p, hp, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [← Real.rpow_natCast]
    rw [show (2 : ℝ) * 2 ^ (η * n) = 2 ^ (1 + η * n) by
      rw [Real.rpow_add pos, Real.rpow_one], ← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h1])
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [← Real.rpow_natCast, Nat.cast_sub hp, ← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h2])

private lemma blockCount {u : ℝ} (hu : 1 ≤ u) {ac bd : ℕ}
    (hc : (ac : ℝ) ≤ u) (hd : (bd : ℝ) ≤ u) :
    let m := ⌈2 * u⌉₊
    let r := ⌈u⌉₊
    ((m * (m * (r * (r * (ac * bd)))) : ℕ) : ℝ) ≤ 36 * u ^ 6 := by
  have h : 0 ≤ u := zero_le_one.trans hu
  have h1 : (⌈2 * u⌉₊ : ℝ) ≤ 3 * u := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * u by positivity)]
  have h2 : (⌈u⌉₊ : ℝ) ≤ 2 * u := by linarith [Nat.ceil_lt_add_one h]
  dsimp only
  push_cast
  calc
    _ ≤ (3 * u) * (3 * u * (2 * u * (2 * u * (u * u)))) := by gcongr
    _ = _ := by ring

private lemma thinBlocks {η : ℝ} (hη : 0 < η) {n : ℕ} {F : (Fin 4 → Fin (2 ^ n)) → ℤ}
    (ht : GaussianFoundations.Seed.IsThin η n F) :
    let u := (2 : ℝ) ^ (η * n)
    (∀ x, |(F x : ℝ)| ≤ (2 : ℝ) ^ (2 * n) * u ^ 6) ∧
    ∃ J : ℕ, (J : ℝ) ≤ 36 * u ^ 6 ∧
      ∃ T : Fin J → CycleTable n, ∀ (h : ℕ) (x : Fin 4 → Fin (2 ^ n)),
        (∑ z, contract (atHeight (T z) h) x) =
          (F x : ℝ) / 2 ^ h := by
  obtain ⟨θ,ab,bc,cd,da,ac,bd,hθ,hθ',sq,ha,hc,hb,hd,he,hf⟩ := ht
  let u := (2 : ℝ) ^ (η * n)
  have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) (mul_nonneg hη.le (Nat.cast_nonneg _))
  constructor
  · intro x
    let a := (2 : ℝ) ^ ((θ + η) * n)
    let b := (2 : ℝ) ^ ((1 - θ + η) * n)
    have area : a * b = (2 : ℝ) ^ n * u ^ 2 := by
      unfold a b u
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) n,
        _root_.sq ((2 : ℝ) ^ (η * n)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    calc
      _ ≤ _ := squareBound sq x
      _ ≤ a * (b * (a * (b * (u * u)))) := by
        have ha' : (ab : ℝ) ≤ a := ha
        have hb' : (bc : ℝ) ≤ b := hb
        have hc' : (cd : ℝ) ≤ a := hc
        have hd' : (da : ℝ) ≤ b := hd
        have he' : (ac : ℝ) ≤ u := he
        have hf' : (bd : ℝ) ≤ u := hf
        gcongr
      _ = (a * b) ^ 2 * u ^ 2 := by ring
      _ = _ := by rw [area, mul_comm 2 n, pow_mul]; ring
  · obtain ⟨p,hp,h1,h2⟩ := splitSizes (η := η) (n := n) hθ hθ'
    obtain ⟨i⟩ := embedLeg (ha.trans h1)
    obtain ⟨j⟩ := embedLeg (hb.trans h2)
    obtain ⟨k⟩ := embedLeg (hc.trans h1)
    obtain ⟨l⟩ := embedLeg (hd.trans h2)
    exact ⟨_, blockCount hu he hf, realizeBlocks hp i j k l sq⟩

private noncomputable def bitValue (b : Bool) (h : ℕ) : ℝ := if b then 1 / 2 ^ h else 0

private lemma bitNext (b : Bool) (h : ℕ) :
    bitValue b (h + 1) = bitValue b h / 2 := by
  cases b <;> simp [bitValue, pow_succ, div_eq_mul_inv, mul_comm]

private lemma dyadicDigits (H : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ b : Fin H → Bool,
      |x - ∑ i, bitValue (b i) (i.val + 1)| ≤ 1 / (2 : ℝ) ^ H := by
  induction H generalizing x with
  | zero =>
    exact ⟨fun _ => false, by simpa [abs_of_nonneg hx] using hx'.le⟩
  | succ H ih =>
    have step : ∃ a : Bool, 0 ≤ 2 * (x - bitValue a 1) ∧ 2 * (x - bitValue a 1) < 1 := by
      by_cases h : x < 1 / 2
      · refine ⟨false, ?_⟩
        norm_num [bitValue]
        constructor <;> linarith
      · refine ⟨true, ?_⟩
        norm_num [bitValue]
        constructor <;> linarith
    obtain ⟨a,hy,hy'⟩ := step
    obtain ⟨b,hb⟩ := ih _ hy hy'
    refine ⟨Fin.cons a b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, zero_add, Fin.cons_succ, Fin.val_succ]
    have shift (i : Fin H) : bitValue (b i) (i.val + 1 + 1) = bitValue (b i) (i.val + 1) / 2 :=
      bitNext _ _
    rw [Finset.sum_congr rfl (fun i _ => shift i), ← Finset.sum_div, pow_succ]
    rw [abs_le] at hb ⊢
    rw [← div_div]
    constructor <;> linarith

private def atBit {n : ℕ} (b : Bool) (h : ℕ) (t : CycleTable n) :
    CycleTable n :=
  if b then atHeight t h else ⟨t.1, tableHeight t, fun _ _ _ _ => 0⟩

private lemma bitSum {n J : ℕ} {F : (Fin 4 → Fin (2 ^ n)) → ℤ}
    {T : Fin J → CycleTable n}
    (ht : ∀ (h : ℕ) (x : Fin 4 → Fin (2 ^ n)),
        (∑ z, contract (atHeight (T z) h) x) =
          (F x : ℝ) / 2 ^ h) (b : Bool) (h : ℕ) (x : Fin 4 → Fin (2 ^ n)) :
    (∑ z, contract (atBit b h (T z)) x) = bitValue b h * F x := by
  cases b
  · simp [atBit, contract, port, bitValue]
  · simpa [atBit, bitValue, div_eq_mul_inv, mul_comm] using ht h x

private lemma encodeSquare {η : ℝ} (hη : 0 < η) {n : ℕ} {F : (Fin 4 → Fin (2 ^ n)) → ℤ}
    (ht : GaussianFoundations.Seed.IsThin η n F) (H : ℕ) (c : ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 6 ∧
      ∃ T : Fin J → CycleTable n, ∀ x,
        |c * F x - ∑ j, contract (T j) x - ((⌊c⌋ * F x : ℤ) : ℝ)| ≤
          1 / (2 : ℝ) ^ H * ((2 : ℝ) ^ (2 * n) * u ^ 6) := by
  classical
  obtain ⟨hf,J,hJ,T,hT⟩ := thinBlocks hη ht
  obtain ⟨b,hb⟩ := dyadicDigits H (Int.fract c) (Int.fract_nonneg _) (Int.fract_lt_one _)
  rw [← Int.self_sub_floor] at hb
  let e : Fin (H * J) ≃ Fin H × Fin J := finProdFinEquiv.symm
  let t := fun z : Fin H × Fin J => atBit (b z.1) (z.1.val + 1) (T z.2)
  refine ⟨H * J, ?_, t ∘ e, fun x => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg H)).trans_eq (by ring)
  · have eq : (∑ z, contract ((t ∘ e) z) x) =
        (∑ i, bitValue (b i) (i.val + 1)) * F x := by
      refine (e.sum_comp (fun z => contract (t z) x)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => bitSum hT (b i) (i.val + 1) x
    rw [eq, Int.cast_mul,
      show c * (F x : ℝ) - (∑ i, bitValue (b i) (i.val + 1)) * F x - (⌊c⌋ : ℝ) * F x =
        (c - (⌊c⌋ : ℝ) - ∑ i, bitValue (b i) (i.val + 1)) * F x by ring, abs_mul]
    exact mul_le_mul hb (hf x) (abs_nonneg _) (by positivity)

-- Nearest integers give the half factor before the dimensional loss.
private lemma nearestPoint {ι : Type} {ε : ℝ} {S : Finset (ι → ℤ)} {Z : ι → ℤ}
    (hε : 0 ≤ ε) (hz : GaussianFoundations.Seed.Near ε S (GaussianFoundations.Seed.ofInt ℝ Z)) :
    GaussianFoundations.Seed.Rounds (1 / 2 * ε) S (GaussianFoundations.Seed.ofInt ℝ Z) := by
  intro μ
  refine ⟨round μ • Z, ?_⟩
  have eq : μ • GaussianFoundations.Seed.ofInt ℝ Z - GaussianFoundations.Seed.ofInt ℝ (round μ • Z) =
      (μ - (round μ : ℝ)) • GaussianFoundations.Seed.ofInt ℝ Z := by
    ext x
    simp [sub_mul]
  rw [eq]
  exact (hz.smul _).mono (mul_le_mul_of_nonneg_right (abs_sub_round μ) hε) (Finset.Subset.refl _)

private lemma nearestSpan {ι : Type} [Fintype ι] {ε : ℝ} {S : Finset (ι → ℤ)} {D : ι → ℤ}
    (hε : 0 ≤ ε) (hd : GaussianFoundations.Seed.ofInt ℚ D ∈ GaussianFoundations.Seed.nearSpan ℚ ε S) :
    GaussianFoundations.Seed.Rounds (Fintype.card ι * (1 / 2 * ε)) S
      (GaussianFoundations.Seed.ofInt ℝ D) := by
  classical
  have h := (GaussianFoundations.Seed.ofInt_mem_nearSpan (K := ℝ)).mpr hd
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ
    (GaussianFoundations.Seed.ofInt ℝ '' {Z | GaussianFoundations.Seed.Near ε S
      (GaussianFoundations.Seed.ofInt ℝ Z)})
  lift b to Finset (ι → ℝ) using hl.setFinite
  rw [GaussianFoundations.Seed.nearSpan, ← hs, Submodule.mem_span_finset] at h
  obtain ⟨c, -, eq⟩ := h
  rw [← eq]
  apply GaussianFoundations.Seed.Rounds.mono (ε := b.card * (1 / 2 * ε)) (𝓕 := S)
  · apply GaussianFoundations.Seed.Rounds.sum
    intro u hu
    obtain ⟨Z,hZ,rfl⟩ := hb hu
    exact (nearestPoint hε hZ).smul _
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (by simpa using LinearIndependent.finset_card_le_finrank hl)
  · exact Finset.Subset.refl _

-- Each square chooses its own split and number of blocks.
private lemma encodeFamily {ι : Type} [Fintype ι] {η : ℝ} (hη : 0 < η) {n : ℕ}
    (F : ι → (Fin 4 → Fin (2 ^ n)) → ℤ) (hf : ∀ i, GaussianFoundations.Seed.IsThin η n (F i))
    (hc : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ (η * n)) (H : ℕ) (c : ι → ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 7 ∧
      ∃ (T : Fin J → CycleTable n) (Z : (Fin 4 → Fin (2 ^ n)) → ℤ),
        ∀ x, |(∑ i, c i * F i x) - ∑ j, contract (T j) x - Z x| ≤
          (2 : ℝ) ^ (2 * n) * u ^ 7 / 2 ^ H := by
  classical
  let u := (2 : ℝ) ^ (η * n)
  choose J hJ T hT using fun i => encodeSquare hη (hf i) H (c i)
  let S := (i : ι) × Fin (J i)
  let e := (Fintype.equivFin S).symm
  let t := fun z : S => T z.1 z.2
  let Z := fun x => ∑ i, ⌊c i⌋ * F i x
  refine ⟨Fintype.card S, ?_, t ∘ e, Z, fun x => ?_⟩
  · simp only [S, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      _ ≤ ∑ _i : ι, 36 * (H : ℝ) * u ^ 6 := Finset.sum_le_sum fun i _ => hJ i
      _ = Fintype.card ι * (36 * (H : ℝ) * u ^ 6) := by simp
      _ ≤ u * (36 * (H : ℝ) * u ^ 6) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  · have sumT : (∑ z, contract ((t ∘ e) z) x) = ∑ i, ∑ j, contract (T i j) x := by
      refine (e.sum_comp (fun z => contract (t z) x)).trans ?_
      exact Fintype.sum_sigma (fun z => contract (t z) x)
    rw [sumT]
    simp only [Z, Int.cast_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let err := 1 / (2 : ℝ) ^ H * ((2 : ℝ) ^ (2 * n) * u ^ 6)
    calc
      _ ≤ ∑ _i : ι, err := Finset.sum_le_sum fun i _ => hT i x
      _ = Fintype.card ι * err := by simp
      _ ≤ u * err := mul_le_mul_of_nonneg_right hc (by unfold err; positivity)
      _ = _ := by unfold err; ring

private lemma transfer {n H : ℕ} {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    {S : Finset ((Fin 4 → Fin (2 ^ n)) → ℤ)} (hs : (S.card : ℝ) ≤ 2 ^ (η * n))
    (ht : ∀ F ∈ S, GaussianFoundations.Seed.IsThin η n F)
    (hd : GaussianFoundations.Seed.ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ n)) ∈
      GaussianFoundations.Seed.nearSpan ℚ ε S) (μ : ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 7 ∧
      HasDyadicCycleApproximation n J μ
        ((2 : ℝ) ^ (4 * n) * (1 / 2 * ε) + (2 : ℝ) ^ (2 * n) * u ^ 7 / 2 ^ H) := by
  classical
  obtain ⟨Y,hy⟩ := nearestSpan hε hd μ
  obtain ⟨c,hc⟩ := GaussianFoundations.Seed.near_iff.mp hy
  have size : (Fintype.card (Fin 4 → Fin (2 ^ n)) : ℝ) = (2 : ℝ) ^ (4 * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm 4 n, pow_mul]
  obtain ⟨J,hJ,T,Z,hz⟩ := encodeFamily hη (fun F : S => F.val) (fun F => ht _ F.property)
    (by simpa using hs) H (fun F => c F.val)
  refine ⟨J, hJ, T, Y + Z, fun x => ?_⟩
  have a := hc x
  rw [size, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    GaussianFoundations.Seed.ofInt_apply, GaussianFoundations.Seed.ofInt_apply] at a
  have b := hz x
  rw [Finset.sum_coe_sort S (fun F => c F * F x)] at b
  rw [Pi.add_apply, Int.cast_add]
  change |μ * GaussianFoundations.Seed.crossing (2 ^ n) x - ∑ j, contract (T j) x -
    ((Y x : ℝ) + Z x)| ≤ _
  apply le_trans _ (add_le_add a b)
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  ring

private lemma sevenExp (a : ℝ) : ((2 : ℝ) ^ a) ^ 7 = 2 ^ (7 * a) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rw [mul_comm a]

private noncomputable def digitsNeeded (η : ℝ) (C n : ℕ) : ℕ :=
  ⌈(2 * (C : ℝ) + 2 + 7 * η) * n⌉₊ + 1

private lemma errorBudget (η : ℝ) (C n : ℕ) :
    (2 : ℝ) ^ (4 * n) * (1 / 2 * 2 ^ (-((2 * (C : ℝ) + 5) * n))) +
      (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (η * n)) ^ 7 / 2 ^ digitsNeeded η C n ≤
      1 / (2 : ℝ) ^ (2 * C * n) := by
  have pos : (0 : ℝ) < 2 := by norm_num
  have first : (2 : ℝ) ^ (4 * n) * (1 / 2 * 2 ^ (-((2 * (C : ℝ) + 5) * n))) ≤
      1 / 2 * (1 / (2 : ℝ) ^ (2 * C * n)) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.rpow_natCast _ (4 * n), ← Real.rpow_add pos,
      one_div, ← Real.rpow_natCast _ (2 * C * n), ← Real.rpow_neg pos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have second : (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (η * n)) ^ 7 / 2 ^ digitsNeeded η C n ≤
      1 / 2 * (1 / (2 : ℝ) ^ (2 * C * n)) := by
    calc
      _ = (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) + 7 * (η * n) - (digitsNeeded η C n : ℝ)) := by
        rw [Real.rpow_sub pos, Real.rpow_add pos, Real.rpow_natCast, Real.rpow_natCast, sevenExp]
      _ ≤ (2 : ℝ) ^ (-(1 + ((2 * C * n : ℕ) : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold digitsNeeded
        push_cast
        linarith only [Nat.le_ceil ((2 * (C : ℝ) + 2 + 7 * η) * n)]
      _ = _ := by
        rw [Real.rpow_neg pos.le, Real.rpow_add pos, Real.rpow_one, Real.rpow_natCast]
        simp [one_div, mul_comm]
  exact (add_le_add first second).trans_eq (by ring)

private lemma countBudget {δ η : ℝ} (hη : 0 < η) (gap : 7 * η < δ) (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      36 * (digitsNeeded η C n : ℝ) * ((2 : ℝ) ^ (η * n)) ^ 7 ≤ 2 ^ (δ * n) := by
  let D : ℝ := 2 * (C : ℝ) + 2 + 7 * η
  let r := (2 : ℝ) ^ (δ - 7 * η)
  have hr : 1 < r := Real.one_lt_rpow one_lt_two (sub_pos.mpr gap)
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul
    (36 * (D + 2))).eventually_le_const (u := 1) (by simp)
  filter_upwards [small, Filter.eventually_ge_atTop 1] with n hs hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < D := by unfold D; positivity
  have hheight : (digitsNeeded η C n : ℝ) ≤ (D + 2) * n := by
    change ((⌈D * n⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hn', Nat.ceil_lt_add_one (show 0 ≤ D * n by positivity)]
  have hcost : 36 * (digitsNeeded η C n : ℝ) ≤ r ^ n := by
    have rpos : 0 < r := zero_lt_one.trans hr
    simp only [pow_one, ← mul_div_assoc, div_le_iff₀ (pow_pos rpos n), one_mul] at hs
    exact (mul_le_mul_of_nonneg_left hheight (by norm_num : (0 : ℝ) ≤ 36)).trans
      (by rw [← mul_assoc]; exact hs)
  refine (mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ ((2 : ℝ) ^ (η * n)) ^ 7)).trans_eq ?_
  unfold r
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), sevenExp,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma claimOfDyadic : DyadicCycleLowerBound → GaussianFoundations.Seed.Claim := by
  rintro ⟨δ,C,hδ,often⟩ built
  let η := δ / 8
  have hη : 0 < η := by unfold η; positivity
  have gap : 7 * η < δ := by unfold η; linarith
  obtain ⟨n, fail, ⟨S,hs,ht,hd⟩, cost⟩ :=
    (often.and_eventually ((built η hη (2 * (C : ℝ) + 5)).and (countBudget hη gap C))).exists
  obtain ⟨J,hJ,ha⟩ := transfer (H := digitsNeeded η C n) hη (by positivity) hs ht hd
    (1 / (2 : ℝ) ^ (C * n))
  exact fail J (hJ.trans cost) (relaxError ha (errorBudget η C n))

theorem frozenCore : Frozen.Statement := by
  exact fun h => claimOfDyadic (dyadicOfFlat h)
