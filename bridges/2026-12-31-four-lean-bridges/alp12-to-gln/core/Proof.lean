import Frozen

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
    {F : Frozen.Point n → ℤ} (sq : GaussianFoundations.Seed.IsSquare ab bc cd da ac bd F) :
    ∃ T : Fin (m * (m * (r * (r * (ac * bd))))) → ArithmeticProofFramework.DyadicFourCycleTable n,
      ∀ (h : ℕ) (x : Frozen.Point n),
        (∑ z, ({ T z with h := h } : ArithmeticProofFramework.DyadicFourCycleTable n).contract x) =
          (F x : ℝ) / 2 ^ h := by
  classical
  obtain ⟨A,B,C,D,eq⟩ := sq
  let S := Fin m × Fin m × Fin r × Fin r × Fin ac × Fin bd
  let t : S → ArithmeticProofFramework.DyadicFourCycleTable n := fun z =>
    { p := p
      hp := hp
      h := 0
      table := fun a x u v =>
        ![padPort l i (fun d a => A x d a z.2.2.2.2.1) (z.2.2.1,v) (z.1,u),
          padPort i j (fun a b => B x a b z.2.2.2.2.2) (z.1,u) (z.2.2.2.1,v),
          padPort j k (fun b c => C x b c z.2.2.2.2.1) (z.2.2.2.1,v) (z.2.1,u),
          padPort k l (fun c d => D x c d z.2.2.2.2.2) (z.2.1,u) (z.2.2.1,v)] a }
  let e : Fin (m * (m * (r * (r * (ac * bd))))) ≃ S :=
    (Fintype.equivFinOfCardEq (α := S) (by simp [S])).symm
  refine ⟨t ∘ e, fun h x => ?_⟩
  refine (e.sum_comp (fun z => ({ t z with h := h } :
    ArithmeticProofFramework.DyadicFourCycleTable n).contract x)).trans ?_
  simp only [ArithmeticProofFramework.DyadicFourCycleTable.contract, ← Finset.sum_div]
  rw [eq x]
  exact congrArg (fun y : ℝ => y / 2 ^ h)
    (blockSum i j k l (A (x 0)) (B (x 1)) (C (x 2)) (D (x 3))).symm

private lemma squareBound {n ab bc cd da ac bd : ℕ} {F : Frozen.Point n → ℤ}
    (sq : GaussianFoundations.Seed.IsSquare ab bc cd da ac bd F) (x : Frozen.Point n) :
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

private lemma thinBlocks {η : ℝ} (hη : 0 < η) {n : ℕ} {F : Frozen.Point n → ℤ}
    (ht : GaussianFoundations.Seed.IsThin η n F) :
    let u := (2 : ℝ) ^ (η * n)
    (∀ x, |(F x : ℝ)| ≤ (2 : ℝ) ^ (2 * n) * u ^ 6) ∧
    ∃ J : ℕ, (J : ℝ) ≤ 36 * u ^ 6 ∧
      ∃ T : Fin J → ArithmeticProofFramework.DyadicFourCycleTable n, ∀ (h : ℕ) (x : Frozen.Point n),
        (∑ z, ({ T z with h := h } : ArithmeticProofFramework.DyadicFourCycleTable n).contract x) =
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

private def atBit {n : ℕ} (b : Bool) (h : ℕ) (t : ArithmeticProofFramework.DyadicFourCycleTable n) :
    ArithmeticProofFramework.DyadicFourCycleTable n :=
  if b then { t with h := h } else { t with table := fun _ _ _ _ => 0 }

private lemma bitSum {n J : ℕ} {F : Frozen.Point n → ℤ}
    {T : Fin J → ArithmeticProofFramework.DyadicFourCycleTable n}
    (ht : ∀ (h : ℕ) (x : Frozen.Point n),
        (∑ z, ({ T z with h := h } : ArithmeticProofFramework.DyadicFourCycleTable n).contract x) =
          (F x : ℝ) / 2 ^ h) (b : Bool) (h : ℕ) (x : Frozen.Point n) :
    (∑ z, (atBit b h (T z)).contract x) = bitValue b h * F x := by
  cases b
  · simp [atBit, ArithmeticProofFramework.DyadicFourCycleTable.contract, bitValue]
  · simpa [atBit, bitValue, div_eq_mul_inv, mul_comm] using ht h x

private lemma encodeSquare {η : ℝ} (hη : 0 < η) {n : ℕ} {F : Frozen.Point n → ℤ}
    (ht : GaussianFoundations.Seed.IsThin η n F) (H : ℕ) (c : ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 6 ∧
      ∃ T : Fin J → ArithmeticProofFramework.DyadicFourCycleTable n, ∀ x,
        |c * F x - ∑ j, (T j).contract x - ((⌊c⌋ * F x : ℤ) : ℝ)| ≤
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
  · have eq : (∑ z, ((t ∘ e) z).contract x) =
        (∑ i, bitValue (b i) (i.val + 1)) * F x := by
      refine (e.sum_comp (fun z => (t z).contract x)).trans ?_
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
    (F : ι → Frozen.Point n → ℤ) (hf : ∀ i, GaussianFoundations.Seed.IsThin η n (F i))
    (hc : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ (η * n)) (H : ℕ) (c : ι → ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 7 ∧
      ∃ (T : Fin J → ArithmeticProofFramework.DyadicFourCycleTable n) (Z : Frozen.Point n → ℤ),
        ∀ x, |(∑ i, c i * F i x) - ∑ j, (T j).contract x - Z x| ≤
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
  · have sumT : (∑ z, ((t ∘ e) z).contract x) = ∑ i, ∑ j, (T i j).contract x := by
      refine (e.sum_comp (fun z => (t z).contract x)).trans ?_
      exact Fintype.sum_sigma (fun z => (t z).contract x)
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
    {S : Finset (Frozen.Point n → ℤ)} (hs : (S.card : ℝ) ≤ 2 ^ (η * n))
    (ht : ∀ F ∈ S, GaussianFoundations.Seed.IsThin η n F)
    (hd : GaussianFoundations.Seed.ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ n)) ∈
      GaussianFoundations.Seed.nearSpan ℚ ε S) (μ : ℝ) :
    let u := (2 : ℝ) ^ (η * n)
    ∃ J : ℕ, (J : ℝ) ≤ 36 * H * u ^ 7 ∧
      ArithmeticProofFramework.HasDyadicCycleApproximation n J μ
        ((2 : ℝ) ^ (4 * n) * (1 / 2 * ε) + (2 : ℝ) ^ (2 * n) * u ^ 7 / 2 ^ H) := by
  classical
  obtain ⟨Y,hy⟩ := nearestSpan hε hd μ
  obtain ⟨c,hc⟩ := GaussianFoundations.Seed.near_iff.mp hy
  have size : (Fintype.card (Frozen.Point n) : ℝ) = (2 : ℝ) ^ (4 * n) := by
    simp only [Frozen.Point, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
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
  change |μ * GaussianFoundations.Seed.crossing (2 ^ n) x - ∑ j, (T j).contract x -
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

theorem frozenCore : Frozen.Statement := by
  rintro ⟨δ,C,hδ,often⟩ built
  let η := δ / 8
  have hη : 0 < η := by unfold η; positivity
  have gap : 7 * η < δ := by unfold η; linarith
  obtain ⟨n, fail, ⟨S,hs,ht,hd⟩, cost⟩ :=
    (often.and_eventually ((built η hη (2 * (C : ℝ) + 5)).and (countBudget hη gap C))).exists
  obtain ⟨J,hJ,ha⟩ := transfer (H := digitsNeeded η C n) hη (by positivity) hs ht hd
    (1 / (2 : ℝ) ^ (C * n))
  exact fail J (hJ.trans cost) (ha.mono (errorBudget η C n))
