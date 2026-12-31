import Frozen

-- Two parallel edges with one alphabet. Their endpoints agree independently.
private noncomputable def pairTen (a b c d : Fin 4) (A : Type) [Finite A] :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b A * OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ c d A

private noncomputable def sides (p q : ℕ) : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  pairTen 0 1 2 3 (Fin (2 ^ p)) * pairTen 0 3 1 2 (Fin (2 ^ q))

private def raw {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N) (y : Frozen.Point N) : ℤ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (s.table 0 (y 0) i k : ℤ) * (s.table 1 (y 1) i l : ℤ) *
    (s.table 2 (y 2) j l : ℤ) * (s.table 3 (y 3) j k : ℤ)

private lemma raw_contract {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N) (y : Frozen.Point N) :
    s.contract y = (raw s y : ℝ) / 2 ^ s.h := by
  simp [ArithmeticProofFramework.DyadicFourCycleTable.contract, raw]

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
private lemma raw_restriction {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N)
    (b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box (Fin 4)) (y : b.I → Frozen.Point N)
    (hy : ∀ (p : Fin 4) (i j : b.I), b.fmt.agrees p i j → y i p = y j p) :
    b.tensor (fun z => (raw s (y z) : ℚ)) ≤ sides s.p (N - s.p) := by
  let t := sides s.p (N - s.p)
  let fmt := t.fmt.prod b.fmt
  let a : t.I × b.I → ℚ := fun z => s.table 0 (y z.2 0) z.1.1.1.1 z.1.2.1.1
  let e : t.I × b.I → ℚ := fun z => s.table 1 (y z.2 1) z.1.1.1.2 z.1.2.2.1
  let c : t.I × b.I → ℚ := fun z => s.table 2 (y z.2 2) z.1.1.2.1 z.1.2.2.2
  let d : t.I × b.I → ℚ := fun z => s.table 3 (y z.2 3) z.1.1.2.2 z.1.2.1.2
  have ha : fmt.Local 0 a := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (s.table 0) (hy 0 _ _ h.2) (h.1.1.1.1 rfl) (h.1.2.1.1 rfl))
  have he : fmt.Local 1 e := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (s.table 1) (hy 1 _ _ h.2) (h.1.1.1.2 rfl) (h.1.2.2.1 rfl))
  have hc : fmt.Local 2 c := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (s.table 2) (hy 2 _ _ h.2) (h.1.1.2.1 rfl) (h.1.2.2.2 rfl))
  have hd : fmt.Local 3 d := by
    intro i j h
    exact congrArg (fun u : SignType => (u : ℚ))
      (applyThree (s.table 3) (hy 3 _ _ h.2) (h.1.1.2.2 rfl) (h.1.2.1.2 rfl))
  let k : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker t.toBox b ℚ :=
    ⟨fun i j => a (i,j) * e (i,j) * c (i,j) * d (i,j),
      ((ha.sep.mul he.sep).mul hc.sep).mul hd.sep⟩
  refine ⟨k, ?_⟩
  funext z
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.act_apply, sides_sum s.p (N - s.p) (fun i => k.val i z)]
  simp only [raw, k, a, e, c, d, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]

-- Group the 32 binary letters of each block into a single alphabet.
private noncomputable def demand : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  pairTen 0 2 1 3 (Fin 32 → Bool)

private noncomputable def numberWord (n : ℕ) :
    (Fin n → Fin 32 → Bool) ≃ Fin (2 ^ (32 * n)) :=
  Fintype.equivFinOfCardEq (by simp [pow_mul])

private noncomputable def readWord (n : ℕ) (x : (demand ^ n).I) : Frozen.Point (32 * n) :=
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
    (demand ^ n).val x = (ArithmeticProofFramework.oppositePairIndicator (32 * n) (readWord n x) : ℚ) := by
  classical
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pow_val]
  have oneBlock (i : Fin n) : demand.val (x i) =
      if (x i).1.1 = (x i).1.2 ∧ (x i).2.1 = (x i).2.2 then (1 : ℚ) else 0 :=
    @demand_letter (Fin 32 → Bool) _ (Classical.typeDecidableEq _) (x i)
  simp only [oneBlock, Fintype.prod_ite_zero, Finset.prod_const_one, forall_and]
  have inj (f g : Fin n → Fin 32 → Bool) :
      numberWord n f = numberWord n g ↔ ∀ i, f i = g i :=
    (numberWord n).injective.eq_iff.trans funext_iff
  simp [ArithmeticProofFramework.oppositePairIndicator, readWord, inj]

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

private lemma sides_le (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N) :
    F (sides s.p (N - s.p)) ≤ ↑((N : ℝ) * larger F) := by
  rw [sides, F.mul, pair_price F 0 1 2 3 _ s.p (Nat.card_fin _),
    pair_price F 0 3 1 2 _ (N - s.p) (Nat.card_fin _), ← WithBot.coe_add, WithBot.coe_le_coe]
  calc
    _ ≤ (s.p : ℝ) * larger F + ((N - s.p : ℕ) : ℝ) * larger F :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le s.hp]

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

private def termAt {N : ℕ} (m H : ℕ) (s : ArithmeticProofFramework.DyadicFourCycleTable N)
    (y : Frozen.Point N) : ℚ := weight m H s.h * raw s y

private noncomputable def approxWord {n J : ℕ} (m H : ℕ)
    (s : Fin J → ArithmeticProofFramework.DyadicFourCycleTable (32 * n)) : (demand ^ n).I → ℚ :=
  fun x => ∑ i, termAt m H (s i) (readWord n x)

private lemma log_count {J n : ℕ} (hJ : (J : ℝ) ≤ 2 ^ n) :
    Real.log J ≤ (n : ℝ) * Real.log 2 := by
  by_cases h : J = 0
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.log_two_pos.le
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hJ

private lemma term_price {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N)
    (b : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box (Fin 4)) (y : b.I → Frozen.Point N)
    (hy : ∀ (p : Fin 4) (i j : b.I), b.fmt.agrees p i j → y i p = y j p)
    (m H : ℕ) (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (hF : F.Triv) :
    F (b.tensor (fun z => termAt m H s (y z))) ≤ ↑((N : ℝ) * larger F) := by
  have h := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.smul_le (weight m H s.h) (b.tensor (fun z => (raw s (y z) : ℚ)))
  exact (hF.monotone h).trans ((hF.monotone (raw_restriction s b y hy)).trans (sides_le F s))

private lemma dominance {n J : ℕ} (m H : ℕ) (hJ : (J : ℝ) ≤ 2 ^ n)
    (s : Fin J → ArithmeticProofFramework.DyadicFourCycleTable (32 * n))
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

private lemma raw_bound {N : ℕ} (s : ArithmeticProofFramework.DyadicFourCycleTable N) (y : Frozen.Point N) :
    |(raw s y : ℝ)| ≤ (2 : ℝ) ^ (2 * N) := by
  have size : ((↑(2 ^ s.p : ℕ) : ℝ) * ((↑(2 ^ s.p : ℕ) : ℝ) *
      ((↑(2 ^ (N - s.p) : ℕ) : ℝ) * ((↑(2 ^ (N - s.p) : ℕ) : ℝ) * 1)))) =
      2 ^ (2 * N) := by
    push_cast
    have eq : 2 * N = s.p + (s.p + ((N - s.p) + (N - s.p))) := by
      have hp := s.hp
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
private lemma tail_one {N : ℕ} (m : ℕ) (s : ArithmeticProofFramework.DyadicFourCycleTable N) (y : Frozen.Point N) :
    |(2 : ℝ)^m * s.contract y - (termAt m (2*m + 2*N) s y : ℝ)| ≤ (2^m : ℝ)⁻¹ := by
  rw [raw_contract]
  by_cases h : s.h ≤ 2*m + 2*N
  · simp only [termAt, weight, ite_eq_left h, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_intCast]
    rw [mul_div_assoc', div_mul_eq_mul_div, sub_self, abs_zero]
    positivity
  · simp only [termAt, weight, ite_eq_right h, zero_mul, Rat.cast_zero, sub_zero]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^m),
      abs_of_pos (by positivity : (0:ℝ) < 2^s.h), ← mul_div_assoc,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2 : ℝ)^m * 2^(2*N) * 2^m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (raw_bound s y) (by positivity)) (by positivity)
      _ = 2^(2*m + 2*N) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)

-- The original residual and all discarded tables together cost (1+J)/2^m.
private lemma scaled_error {n J N m r : ℕ} (s : Fin J → ArithmeticProofFramework.DyadicFourCycleTable N)
    (y : Frozen.Point N) (z : ℤ) (hJ : (J : ℝ) ≤ 2 ^ n) (hm : n + 1 + r ≤ m)
    (h : |(1 : ℝ) / 2^m * ArithmeticProofFramework.oppositePairIndicator N y - (∑ i, (s i).contract y) - z| ≤
      1 / 2^(2*m)) :
    |(ArithmeticProofFramework.oppositePairIndicator N y : ℝ) - (∑ i, (termAt m (2*m+2*N) (s i) y : ℝ)) -
      2^m * z| ≤ (2^r : ℝ)⁻¹ := by
  let S := (2 : ℝ)^m
  let a := (ArithmeticProofFramework.oppositePairIndicator N y : ℝ)
  let f := fun i => (s i).contract y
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

private lemma word_error {n J m r : ℕ} (s : Fin J → ArithmeticProofFramework.DyadicFourCycleTable (32*n))
    (Z : Frozen.Point (32*n) → ℤ) (hJ : (J : ℝ) ≤ 2 ^ n) (hm : n + 1 + r ≤ m)
    (h : ∀ y, |(1 : ℝ) / 2^m * ArithmeticProofFramework.oppositePairIndicator (32*n) y -
      (∑ i, (s i).contract y) - Z y| ≤ 1 / 2^(2*m)) :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Error r ((demand ^ n).val - approxWord m (2*m + 2*(32*n)) s) := by
  apply OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.error_rat
  intro x
  refine ⟨2^(m-r) * Z (readWord n x), ?_⟩
  rw [Pi.sub_apply, demand_value, approxWord]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [← mul_assoc ((2:ℝ)^r) ((2:ℝ)^(m-r)), ← pow_add, Nat.add_sub_of_le (show r ≤ m by omega)]
  exact scaled_error s _ _ hJ hm (h (readWord n x))

private lemma term_integral {N : ℕ} (m H : ℕ) (s : ArithmeticProofFramework.DyadicFourCycleTable N)
    (y : Frozen.Point N) : IsIntegral ℤ ((2 : ℚ)^H * termAt m H s y) := by
  by_cases h : s.h ≤ H
  · have e : (2 : ℚ)^H * termAt m H s y =
        ((2^(H - s.h) * 2^m * raw s y : ℤ) : ℚ) := by
      unfold termAt weight
      rw [ite_eq_left h]
      push_cast
      conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
      field_simp
    rw [e]
    exact isIntegral_intCast _
  · simp only [termAt, weight, ite_eq_right h, zero_mul, mul_zero]
    exact isIntegral_zero

private lemma word_whole {n J : ℕ} (s : Fin J → ArithmeticProofFramework.DyadicFourCycleTable (32*n))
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

private lemma eventually_approx (hn : ¬ ArithmeticProofFramework.DyadicCycleLowerBound) (C : ℕ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∃ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / 64 : ℝ) * N) ∧
      ArithmeticProofFramework.HasDyadicCycleApproximation N J (1 / 2^(C*N)) (1 / 2^(2*C*N)) := by
  have h : ¬ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / 64 : ℝ) * N) →
      ¬ ArithmeticProofFramework.HasDyadicCycleApproximation N J (1 / 2^(C*N)) (1 / 2^(2*C*N)) :=
    fun e => hn ⟨1 / 64, C, by norm_num, e⟩
  rw [Filter.not_frequently, Filter.eventually_atTop] at h
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun N hN => ?_⟩
  by_contra he
  exact hM N hN (fun J hJ ha => he ⟨J, hJ, ha⟩)

private lemma build_lift (h : ¬ ArithmeticProofFramework.DyadicCycleLowerBound) :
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

theorem frozenCore : Frozen.Statement := by
  intro h
  obtain ⟨g, hg, hd⟩ := h
  by_contra hbad
  have hs := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.supplies_of_liftable source_integral source_nz
    (pair_integral 0 2 1 3 (Fin 32 → Bool)) (build_lift hbad)
  exact (square_gap g hd).not_ge ((hg.pull squarePt).mono hs)
