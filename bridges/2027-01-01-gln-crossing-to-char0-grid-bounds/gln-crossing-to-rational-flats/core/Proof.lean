import Frozen

-- Common coordinates for the word and for the crossing demand.
private noncomputable def pair (a b c d : Fin 4) (n : ℕ) : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b (Fin (2^n)) * OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ c d (Fin (2^n))

private noncomputable def menu (j : Bool) : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten (Fin 4) ℚ :=
  if j then pair 0 1 2 3 1 else pair 0 3 1 2 1

private noncomputable def cross (n : ℕ) := pair 0 2 1 3 n

private noncomputable def edges (p q : ℕ) := pair 0 1 2 3 p * pair 0 3 1 2 q

private noncomputable def wireIso (a b : Fin 4) (I : Type) [Fintype I] (p : ℕ)
    (hp : Fintype.card I = p) :
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pi (fun _ : I => OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b (Fin 2))).Iso (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b (Fin (2^p))) := by
  classical
  let e : (I → Fin 2) ≃ Fin (2^p) := Fintype.equivFinOfCardEq (by simp [hp])
  let u := (Equiv.arrowProdEquivProdArrow I (fun _ => Fin 2) (fun _ => Fin 2)).trans (e.prodCongr e)
  refine ⟨⟨u, ?_⟩, ?_⟩
  · intro x i j
    change ((a = x → e (fun l => (i l).1) = e (fun l => (j l).1)) ∧
      (b = x → e (fun l => (i l).2) = e (fun l => (j l).2))) ↔
      ∀ l, (a = x → (i l).1 = (j l).1) ∧ (b = x → (i l).2 = (j l).2)
    simp only [e.injective.eq_iff, funext_iff, forall_and]
    exact and_congr forall_comm forall_comm
  · intro i
    rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pi_val, finprod_eq_prod_of_fintype]
    simp only [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val]
    change (if e (fun l => (i l).1) = e (fun l => (i l).2) then (1:ℚ) else 0) = _
    simp only [e.injective.eq_iff, funext_iff]
    split
    · rename_i h
      exact (Finset.prod_eq_one fun x _ => ite_eq_left (h x)).symm
    · rename_i h
      push Not at h
      obtain ⟨l, hl⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)).symm

private noncomputable def pairIso (a b c d : Fin 4) (I : Type) [Fintype I] (p : ℕ)
    (hp : Fintype.card I = p) :
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.pi (fun _ : I => pair a b c d 1)).Iso (pair a b c d p) :=
  (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.Iso.piMul (fun _ : I => OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ a b (Fin 2))
    (fun _ : I => OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire ℚ c d (Fin 2))).trans
      ((wireIso a b I p hp).mul (wireIso c d I p hp))

private lemma splitWord {n : ℕ} (w : Fin n → Bool) :
    ∃ p q : ℕ, p + q = n ∧ Nonempty ((OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.wordProduct menu w).Iso (edges p q)) := by
  let P : Fin n → Prop := fun i => w i = true
  let A := {i // P i}
  let B := {i // ¬ P i}
  classical
  let e := Equiv.sumCompl P
  have h := (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.Iso.piReindex (fun i => menu (w i)) e).trans
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.Iso.piSum (fun i => menu (w (e i))))
  have ha : (fun i : A => menu (w (e (.inl i)))) = (fun _ => pair 0 1 2 3 1) := by
    funext i
    change menu (w i.val) = _
    exact ite_eq_left i.property
  have hb : (fun i : B => menu (w (e (.inr i)))) = (fun _ => pair 0 3 1 2 1) := by
    funext i
    change menu (w i.val) = _
    exact ite_eq_right i.property
  rw [ha, hb] at h
  refine ⟨Fintype.card A, Fintype.card B, ?_, ⟨h.trans ((pairIso 0 1 2 3 A _ rfl).mul
    (pairIso 0 3 1 2 B _ rfl))⟩⟩
  simpa [A, B] using Fintype.card_congr e

private lemma pairSum (a b c d : Fin 4) (p : ℕ) (f : (Fin (2^p) × Fin (2^p)) × Fin (2^p) × Fin (2^p) → ℚ) :
    (∑ z : (Fin (2^p) × Fin (2^p)) × Fin (2^p) × Fin (2^p), (pair a b c d p).val z * f z) =
      ∑ i : Fin (2^p), ∑ j : Fin (2^p), f ((i,i),(j,j)) := by
  simp only [pair, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.mul_val, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val, Fintype.sum_prod_type,
    ite_mul, zero_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_eq_single j]
    · simp
    · intro a ha
      simp [Ne.symm ha]
  · intro a ha
    simp [Ne.symm ha]

private lemma edgesSum (p q : ℕ) (f : (edges p q).I → ℚ) :
    (∑ᶠ z, (edges p q).val z * f z) =
    ∑ i : Fin (2 ^ p), ∑ j : Fin (2 ^ p), ∑ k : Fin (2 ^ q), ∑ l : Fin (2 ^ q),
      f (((i,i),(j,j)),((k,k),(l,l))) := by
  let A := Fin (2 ^ p)
  let B := Fin (2 ^ q)
  let x := pair 0 1 2 3 p
  let y := pair 0 3 1 2 q
  change (∑ᶠ z : ((A × A) × (A × A)) × ((B × B) × (B × B)),
    x.val z.1 * y.val z.2 * f z) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine (pairSum 0 1 2 3 p (fun i => ∑ j : (B × B) × (B × B), y.val j * f (i,j))).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    pairSum 0 3 1 2 q (fun z => f (((i,i),(j,j)),z))

private def outIndex {n : ℕ} (x : Fin 4 → Fin (2^n)) : (cross n).I :=
  ((x 0, x 2), (x 1, x 3))

private lemma crossVal {n : ℕ} (x : Fin 4 → Fin (2^n)) :
    (cross n).val (outIndex x) = (GaussianFoundations.Seed.crossing (2^n) x : ℚ) := by
  simp only [cross, outIndex, pair, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.mul_val, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_val, GaussianFoundations.Seed.crossing]
  by_cases e : x 0 = x 2 <;> simp [e]

private def Port (n p q : ℕ) :=
  Fin 4 → Fin (2^n) → Fin (2^p) → Fin (2^q) → ℚ

private def grid {p q : ℕ} (i j : Fin (2^p)) (k l : Fin (2^q)) : (edges p q).I :=
  (((i,i),(j,j)),((k,k),(l,l)))

private def contraction {n p q : ℕ} (A : Port n p q) (x : Fin 4 → Fin (2^n)) : ℚ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    A 0 (x 0) i k * A 1 (x 1) i l * A 2 (x 2) j l * A 3 (x 3) j k

private lemma pairAgree (a b c d r : Fin 4) (p : ℕ) (x y : (pair a b c d p).I) :
    (pair a b c d p).fmt.agrees r x y ↔
    ((a = r → x.1.1 = y.1.1) ∧ (b = r → x.1.2 = y.1.2)) ∧
    ((c = r → x.2.1 = y.2.1) ∧ (d = r → x.2.2 = y.2.2)) := Iff.rfl

private lemma gridAgree {p q : ℕ} (r : Fin 4) (i j : Fin (2^p)) (k l : Fin (2^q)) :
    (edges p q).coord r (grid i j k l) =
      (edges p q).coord r (grid (![i,i,j,j] r) (![i,i,j,j] r) (![k,l,l,k] r) (![k,l,l,k] r)) := by
  apply OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.coord_eq.mpr
  change (pair 0 1 2 3 p).fmt.agrees r ((i,i),(j,j)) _ ∧
    (pair 0 3 1 2 q).fmt.agrees r ((k,k),(l,l)) _
  refine ⟨(pairAgree 0 1 2 3 r p _ _).mpr ?_,(pairAgree 0 3 1 2 r q _ _).mpr ?_⟩ <;>
    fin_cases r <;> norm_num [grid]

private lemma outAgree {n : ℕ} (r : Fin 4) (x : Fin 4 → Fin (2^n)) :
    (cross n).coord r (outIndex x) = (cross n).coord r (outIndex (fun _ => x r)) := by
  apply OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.coord_eq.mpr
  refine (pairAgree 0 2 1 3 r n _ _).mpr ?_
  fin_cases r <;> norm_num [outIndex]

private lemma makePorts {p q n : ℕ} (u : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker (edges p q).toBox (cross n).toBox ℚ)
    (hu : u.Digital) :
    ∃ A : Port n p q, (∀ r a i k, A r a i k ∈ OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate.digital ℚ) ∧
      ∀ x, u.act (edges p q).val (outIndex x) = contraction A x := by
  obtain ⟨f,hf,rfl⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.In.factor hu
  let A : Port n p q := fun r a i k =>
    f r ((edges p q).coord r (grid i i k k)) ((cross n).coord r (outIndex (fun _ => a)))
  refine ⟨A, fun _ _ _ _ => hf .., fun x => ?_⟩
  rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.act_apply, edgesSum p q (fun i => (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.ofFactors f).val i (outIndex x))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  refine (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ker.ofFactors_val f (grid i j k l) (outIndex x)).trans ?_
  have eq (r : Fin 4) : f r ((edges p q).coord r (grid i j k l)) ((cross n).coord r (outIndex x)) =
      A r (x r) (![i,i,j,j] r) (![k,l,l,k] r) :=
    congrArg₂ (f r) (gridAgree r i j k l) (outAgree r x)
  exact (Finset.prod_congr rfl (fun r _ => eq r)).trans (Fin.prod_univ_four _)

-- Expand each digital factor as a difference of two Boolean indicators.
private def polarity (b : Bool) : ℚ := if b then 1 else -1

private lemma signExpand (z : Fin 4 → ℚ) (hz : ∀ r, z r ∈ OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate.digital ℚ) :
    z 0 * z 1 * z 2 * z 3 =
      ∑ s : Fin 4 → Bool, (∏ r, polarity (s r)) *
        (if z 0 = polarity (s 0) ∧ z 1 = polarity (s 1) ∧ z 2 = polarity (s 2) ∧
          z 3 = polarity (s 3) then 1 else 0) := by
  have dig (r) : z r = ∑ b, if z r = polarity b then polarity b else 0 := by
    rcases show z r = 0 ∨ z r = 1 ∨ z r = -1 from hz r with h|h|h <;>
      norm_num [Fintype.sum_bool, polarity, h]
  rw [← Fin.prod_univ_four z]
  refine (Finset.prod_congr rfl (fun i _ => dig i)).trans ?_
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_ite_zero]
  simp [Fin.forall_fin_succ]

private def cell {n p q : ℕ} (A : Port n p q) (s : Fin 4 → Bool) (x : Fin 4 → Fin (2^n)) : ℤ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    if A 0 (x 0) i k = polarity (s 0) ∧ A 1 (x 1) i l = polarity (s 1) ∧
       A 2 (x 2) j l = polarity (s 2) ∧ A 3 (x 3) j k = polarity (s 3) then 1 else 0

private lemma cellSquare {n p q : ℕ} (A : Port n p q) (s : Fin 4 → Bool) :
    GaussianFoundations.Seed.IsSquare (2^p) (2^q) (2^p) (2^q) 1 1 (cell A s) := by
  refine ⟨fun a k i _ => decide (A 0 a i k = polarity (s 0)),
    fun b i l _ => decide (A 1 b i l = polarity (s 1)),
    fun c l j _ => decide (A 2 c j l = polarity (s 2)),
    fun d j k _ => decide (A 3 d j k = polarity (s 3)), fun x => ?_⟩
  simp only [cell, Fin.sum_univ_one, decide_eq_true_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private lemma cellThin {n p q : ℕ} (hn : 0 < n) (hpq : p + q = n)
    {δ : ℝ} (hδ : 0 < δ) (A : Port n p q) (s : Fin 4 → Bool) :
    GaussianFoundations.Seed.IsThin δ n (cell A s) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (p:ℝ) + q = n := by exact_mod_cast hpq
  have size (r : ℕ) (t : ℝ) (ht : t * n = r) :
      ((2 ^ r : ℕ) : ℝ) ≤ 2 ^ ((t + δ) * n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [add_mul,ht]
    exact le_add_of_nonneg_right (by positivity)
  have a := size p (p / (n:ℝ)) (div_mul_cancel₀ _ hn'.ne')
  have b := size q (1 - p / (n:ℝ)) (by rw [sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne']; linarith)
  have c : ((1:ℕ):ℝ) ≤ 2 ^ (δ*n) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by positivity)
  refine ⟨p / (n:ℝ), _, _, _, _, _, _, by positivity, (div_le_one hn').mpr ?_, cellSquare A s,
    a, a, b, b, c, c⟩
  linarith [(Nat.cast_nonneg (α := ℝ) q)]

private lemma expandCell {n p q : ℕ} (A : Port n p q)
    (hA : ∀ r a i k, A r a i k ∈ OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate.digital ℚ) (x : Fin 4 → Fin (2^n)) :
    contraction A x = ∑ s : Fin 4 → Bool, (∏ r, polarity (s r)) * (cell A s x : ℚ) := by
  simp only [contraction, cell, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact signExpand (fun r => A r (x r) (![i,i,j,j] r) (![k,l,l,k] r)) (fun _ => hA ..)

private lemma wordRep {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {v : (cross n).I → ℚ} (hv : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.WordTerm menu n (cross n).toBox v) :
    ∃ T : (Fin 4 → Bool) → (Fin 4 → Fin (2^n)) → ℤ, (∀ s, GaussianFoundations.Seed.IsThin δ n (T s)) ∧
      ∃ b : (Fin 4 → Bool) → ℝ, ∀ x, (v (outIndex x) : ℝ) = ∑ s, b s * (T s x : ℝ) := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨p,q,hpq,⟨e⟩⟩ := splitWord w
  obtain ⟨u,c,hu,rfl⟩ := hw.src e
  obtain ⟨A,hA,h⟩ := makePorts u hu
  refine ⟨cell A,cellThin hn hpq hδ A,fun s => (c : ℝ) * ↑(∏ r, polarity (s r)),fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, h, expandCell A hA]
  push_cast
  simp only [Finset.mul_sum, mul_assoc]

private lemma familyRep {J : Type} [Fintype J] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (v : J → (cross n).I → ℚ) (hv : ∀ j, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.WordTerm menu n (cross n).toBox (v j)) :
    ∃ S : Finset ((Fin 4 → Fin (2^n)) → ℤ), S.card ≤ Fintype.card J * 16 ∧
      (∀ F ∈ S, GaussianFoundations.Seed.IsThin δ n F) ∧
      (fun x => (((∑ j, v j) (outIndex x) : ℚ) : ℝ)) ∈
        Submodule.span ℝ (GaussianFoundations.Seed.ofInt ℝ '' (S : Set ((Fin 4 → Fin (2^n)) → ℤ))) := by
  classical
  choose T hT r using fun j => wordRep hn hδ (hv j)
  choose b hb using r
  let S := Finset.univ.image (fun z : J × (Fin 4 → Bool) => T z.1 z.2)
  let U := Submodule.span ℝ (GaussianFoundations.Seed.ofInt ℝ '' (S : Set ((Fin 4 → Fin (2^n)) → ℤ)))
  refine ⟨S, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro F hF
    obtain ⟨⟨j,s⟩,_,rfl⟩ := Finset.mem_image.mp hF
    exact hT j s
  · have mem (j : J) (s : Fin 4 → Bool) : GaussianFoundations.Seed.ofInt ℝ (T j s) ∈ U :=
      Submodule.subset_span ⟨T j s, Finset.mem_image.mpr ⟨(j,s), Finset.mem_univ _,rfl⟩,rfl⟩
    have eq : (fun x => (((∑ j, v j) (outIndex x) : ℚ) : ℝ)) =
        ∑ j, ∑ s, b j s • GaussianFoundations.Seed.ofInt ℝ (T j s) := by
      funext x
      simp only [Finset.sum_apply, Rat.cast_sum, hb, Pi.smul_apply, smul_eq_mul, GaussianFoundations.Seed.ofInt_apply]
    rw [eq]
    exact U.sum_mem fun j _ => U.sum_mem fun s _ => U.smul_mem _ (mem j s)

-- At a single reciprocal integer, both rounding errors have the same dictionary.
private lemma twoGenerators {I : Type} {S : Finset (I → ℤ)} (D Z : I → ℤ)
    (hD : ∀ i, |(D i : ℝ)| ≤ 1) (m : ℕ) (hm : 0 < m)
    (u : I → ℝ) (hu : u ∈ Submodule.span ℝ (GaussianFoundations.Seed.ofInt ℝ '' (S : Set (I → ℤ))))
    (he : ∀ i, |(m : ℝ)⁻¹ * D i - u i - Z i| ≤ ((m : ℝ)⁻¹)^2)
    {ε : ℝ} (hε : 2 * (m : ℝ)⁻¹ ≤ ε) :
    GaussianFoundations.Seed.ofInt ℚ D ∈ GaussianFoundations.Seed.nearSpan ℚ ε S := by
  have mp : (0 : ℝ) < m := by positivity
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ip : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  have hi : ((m : ℝ)⁻¹)^2 ≤ (m : ℝ)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right ip.le (inv_le_one_of_one_le₀ m1)
  have small : GaussianFoundations.Seed.Near ε S (GaussianFoundations.Seed.ofInt ℝ Z) := by
    refine ⟨-u,neg_mem hu,fun i => ?_⟩
    rw [GaussianFoundations.Seed.ofInt_apply,Pi.neg_apply]
    have a := (abs_le.mp (he i))
    have b := abs_le.mp (hD i)
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left b.1 ip.le, mul_le_mul_of_nonneg_left b.2 ip.le]
  let Y : I → ℤ := fun i => D i - (m:ℤ) * Z i
  have large : GaussianFoundations.Seed.Near ε S (GaussianFoundations.Seed.ofInt ℝ Y) := by
    refine ⟨(m : ℝ) • u, Submodule.smul_mem _ _ hu,fun i => ?_⟩
    have mul := mul_le_mul_of_nonneg_left (he i) mp.le
    rw [← abs_of_pos mp, ← abs_mul] at mul
    simp only [abs_of_pos mp] at mul
    have e : GaussianFoundations.Seed.ofInt ℝ Y i - ((m : ℝ) • u) i =
        (m : ℝ) * ((m : ℝ)⁻¹ * D i - u i - Z i) := by
      simp only [Y, GaussianFoundations.Seed.ofInt_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Pi.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ mp.ne', one_mul]
      ring
    rw [e]
    refine mul.trans ?_
    rw [sq,← mul_assoc,mul_inv_cancel₀ mp.ne',one_mul]
    linarith
  have combine : GaussianFoundations.Seed.ofInt ℚ D = GaussianFoundations.Seed.ofInt ℚ Y + (m:ℚ) • GaussianFoundations.Seed.ofInt ℚ Z := by
    funext i
    simp [Y]
  rw [combine]
  exact add_mem large.mem (Submodule.smul_mem _ _ small.mem)

private lemma oneScale {δ C : ℝ} (hδ : 0 < δ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a : ℝ} (ha : 16 * a ≤ 2 ^ (δ * n)) (he : 2 * (m : ℝ)⁻¹ ≤ 2 ^ (-(C * n)))
    (h : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.MenuApprox menu n (cross n) a ((m : ℝ)⁻¹ ^ 2)) : Frozen.Fits Frozen.good δ C n := by
  obtain ⟨J,inst,v,hJ,hv,E,hZ,hE⟩ := h (m : ℚ)⁻¹
  obtain ⟨S,hS,thin,hu⟩ := familyRep hn hδ v hv
  choose Z hz using (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.whole_rat _).mp hZ
  refine ⟨S, ?_, thin, twoGenerators (GaussianFoundations.Seed.crossing (2^n)) (fun x => Z (outIndex x))
    ?_ m hm _ hu ?_ he⟩
  · have hc : (S.card : ℝ) ≤ Fintype.card J * (16 : ℝ) := by exact_mod_cast hS
    linarith
  · intro x
    unfold GaussianFoundations.Seed.crossing
    split <;> norm_num
  · intro x
    have hsmall := hE (outIndex x) (algebraMap ℚ ℂ)
    rw [eq_ratCast (algebraMap ℚ ℂ), Complex.norm_ratCast] at hsmall
    have eq := congrArg (fun t : ℚ => (t : ℝ)) (hz (outIndex x))
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,crossVal] at eq
    push_cast at eq
    exact (show |(m:ℝ)⁻¹ * ↑(GaussianFoundations.Seed.crossing (2^n) x) - ↑((∑ j, v j) (outIndex x)) -
        ↑(Z (outIndex x))| = |(E (outIndex x) : ℝ)| from by
      congr 1
      linarith).le.trans hsmall

private lemma builtOfSupply (h : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.MenuSupply menu (cross 1)) : GaussianFoundations.Seed.CrossingBuilt := by
  intro δ hδ C
  obtain ⟨b,hb⟩ := exists_nat_gt C
  let a := (2:ℝ) ^ (δ/2)
  let r := ((2:ℝ) ^ b)⁻¹
  have a1 : 1 < a := Real.one_lt_rpow one_lt_two (by positivity)
  have ad : a < 2 ^ δ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have rp : 0 < r := by unfold r; positivity
  have rc : r < (2:ℝ) ^ (-C) := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  filter_upwards [h a a1 (r^2) (by positivity), OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.rate_gap 16 (zero_lt_one.trans a1) ad,
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.rate_gap 2 rp rc, Filter.eventually_gt_atTop 0] with n hn cnt err pos
  have approx := (hn n le_rfl).iso (pairIso 0 2 1 3 (Fin n) n (Fintype.card_fin n))
  refine oneScale hδ pos (m := (2^b)^n) (by positivity) (a := a^n) ?_ ?_ ?_
  · rwa [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  · rw [← neg_mul, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat,inv_pow] using err
  · rw [← pow_mul, Nat.mul_comm 2 n,pow_mul] at approx
    simpa only [cross,r,Nat.cast_pow,Nat.cast_ofNat,inv_pow] using approx

private def StrictFour {X : Type} (d : X → X → ℝ) (a b c y : X) : Prop :=
  d a b + d c y < d a c + d b y ∧ d a y + d b c < d a c + d b y

private lemma pairPrice (F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ) (a b c d : Fin 4) :
    F (pair a b c d 1) = ↑((F.dist a b + F.dist c d) * Real.log 2) := by
  rw [pair, F.mul, F.wire, F.wire, ← WithBot.coe_add, add_mul]
  simp

private lemma nonTree (h : GaussianFoundations.Seed.Claim) :
    ∃ F : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (Fin 4) ℚ, F.Modular ∧ StrictFour F.dist 0 1 2 3 := by
  by_contra hno
  apply h
  apply builtOfSupply
  have nz : (menu true).NZ :=
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_nz _ _ _).mul (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ten.wire_nz _ _ _)
  refine OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.menu_complete nz fun F hF _ => ?_
  have logp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have neg : ¬StrictFour F.dist 0 1 2 3 := fun hs => hno ⟨F,hF,hs⟩
  rcases not_and_or.mp neg with h1|h2
  · refine ⟨true, ?_⟩
    change F (pair 0 2 1 3 1) ≤ F (pair 0 1 2 3 1)
    rw [pairPrice,pairPrice,WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h1) logp
  · refine ⟨false, ?_⟩
    change F (pair 0 2 1 3 1) ≤ F (pair 0 3 1 2 1)
    rw [pairPrice,pairPrice,WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h2) logp

-- Extend modular data to complete CAT(0) spaces. Closedness fills cubes at all scales.
private lemma metric_extend {P : Type}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in TF P ℚ)}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in F.Modular)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.CAT0 X)
      (G : TF X ℚ) (f : P → X), G.Modular ∧ G.dist = dist ∧ G.pull f = F :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
    obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := ClassTF.Midpoint.extend (ClassTF.modular_midpoint ℚ) h
    exact ⟨X,‹_›,‹_›,‹_›,G,f,hG,by funext p q; exact e p q,rfl⟩

private lemma metric_realize {P : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.CAT0 X),
      Allowed (dist : X → X → ℝ) ∧
      ∃ f : P → X, ∀ p q, dist (f p) (f q) = d p q :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := metric_extend hF
  exact ⟨X,‹_›,‹_›,‹_›,(allowed_iff _).mpr ⟨G,hG,e⟩,f,by simp [TF.pull_dist,e]⟩

private lemma metric_pull {P : Type} {Q : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed d))
    (f : Q → P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed (fun a b => d (f a) (f b)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  exact (allowed_iff _).mpr ⟨_,hF.pull f, by funext p q; rw [TF.pull_dist]⟩

private lemma metric_scale {P : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed d))
    {r : ℝ} (hr : 0 ≤ r) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed (fun a b => r * d a b) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  rcases hr.eq_or_lt with rfl|hr
  · obtain ⟨X,_,_,_,hX,f,e⟩ := metric_realize h
    cases isEmpty_or_nonempty P
    · convert h
    · obtain ⟨p⟩ := ‹Nonempty P›
      simpa using metric_pull hX (fun _ : P => f p)
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  exact (allowed_iff _).mpr ⟨_,hF.scale r hr, by funext p q; rw [TF.scale_dist]⟩

private lemma metricsClosed (P : Type) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in IsClosed {d : P → P → ℝ | Allowed d} :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  rw [isClosed_iff_frequently]
  intro d hd
  let D (F : {F : TF P ℚ // F.Modular}) := F.val.dist
  have : (comap D (nhds d)).NeBot := comap_neBot (fun s hs => by
    obtain ⟨d',ha,hb⟩ := (hd.and_eventually (eventually_mem_set.mpr hs)).exists
    obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp ha
    exact ⟨⟨F,hF⟩,hb⟩)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (comap D (nhds d))
  have h : Tendsto D ↑u (nhds d) := map_le_iff_le_comap.mpr hu
  have hp (p q) : Tendsto (fun F => D F p q) ↑u (nhds (d p q)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p) q
  obtain ⟨F,hF⟩ := TF.ultralimit u Subtype.val
    (fun x => ⟨LogVal.trivial ℚ x, .of_forall fun G => by
      rw [show G.val.logVal = _ from G.property.triv]⟩)
    (fun p q => ⟨_, (hp p q).eventually (ge_mem_nhds (lt_add_one _))⟩)
  refine (allowed_iff _).mpr ⟨F,
    TF.isClosed_setOf_modular.mem_of_tendsto hF (.of_forall Subtype.property), ?_⟩
  funext p q
  exact tendsto_nhds_unique (((TF.continuous_dist p q).tendsto F).comp hF) (hp p q)

private lemma metric_extend_plane {P : Type} [Nonempty P]
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in TF P ℚ)}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in F.Modular))
    {k : ℕ}
    (j : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in P → Plane k))
    {r : ℝ} (hr : 0 ≤ r)
    (hj : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in ∀ p q, F.dist p q ≤ r * euclid (j p) (j q))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in ∃ G : TF (Plane k) ℚ, G.Modular ∧ G.pull j = F ∧ ∀ x y, G.dist x y ≤ r * euclid x y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := metric_extend h
  simp only [TF.pull_dist,e] at hj
  have : Nonempty X := Nonempty.map f inferInstance
  obtain ⟨g,hg,he⟩ := Plane.extend j f hr hj
  exact ⟨_,hG.pull g, by rw [TF.pull_pull,show (fun x => g (j x)) = f from funext he], by simpa [TF.pull_dist,e]⟩

private lemma metric_of_cube {k : ℕ} (hk : 0 < k)
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in (Fin k → Bool) → (Fin k → Bool) → ℝ)}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed d))
    {r : ℝ} (hr : 0 < r)
    (he : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in ∀ x y, d x y ^ 2 = ∑ i, if x i = y i then 0 else r)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in Allowed (@euclid k) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Topology in by
  obtain ⟨X,_,_,_,hX,c,e⟩ := metric_realize hd
  have aux (R : ℝ) : ∃ d : Plane k → Plane k → ℝ,
      0 < R → Allowed d ∧ ∀ x y, Plane.Inside R x → Plane.Inside R y → d x y = euclid x y := by
    by_cases hR : 0 < R
    · obtain ⟨s,hs,f,hf⟩ := Plane.inside_cube hk c hr (by simp [e,he]) hR
      exact ⟨_,fun _ => ⟨metric_scale (metric_pull hX f) hs.le,hf⟩⟩
    · exact ⟨euclid,fun hh => (hR hh).elim⟩
  choose D hD using aux
  have hD' : Tendsto D atTop (nhds euclid) := tendsto_pi_nhds.mpr fun x =>
    tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0, Plane.eventually_inside x, Plane.eventually_inside y]
        with R hR hx hy
      exact ((hD _ hR).2 x y hx hy).symm)
  exact (metricsClosed _).mem_of_tendsto hD' ((eventually_gt_atTop 0).mono fun _ hR => (hD _ hR).1)

-- Interpret the certificate calculus by tensor restriction and message passing.
private lemma bound_closed_sep {P A B : Type}
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in open Classical in Format P A))
    (s : B → A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in open Classical in f.Sep (fun a => if ∀ p, ∃ b, f.agrees p a (s b) then (1:ℚ) else 0) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in open Classical in by
  classical
  let good a := ∀ p, ∃ b, f.agrees p a (s b)
  intro t i j
  have h {x y} (hx : good x) (hy : good y) : good (f.mix t x y) := by
    intro p
    by_cases hp : p ∈ t
    · exact (hx p).imp fun _ => f.trans (f.mix_in hp)
    · exact (hy p).imp fun _ => f.trans (f.mix_out hp)
  have e : good (f.mix t i j) ∧ good (f.mix t j i) ↔ good i ∧ good j :=
    ⟨fun ⟨x,y⟩ => by simpa using And.intro (h x y) (h y x),
     fun ⟨x,y⟩ => ⟨h x y,h y x⟩⟩
  have w (x y) :
      (if good x then (1:ℚ) else 0) * (if good y then 1 else 0) =
      if good x ∧ good y then 1 else 0 := by
    by_cases hx : good x <;> simp [hx]
  rw [w,w]
  simp only [e]

private lemma bound_restrict {P A B : Type} [Finite A] [Finite B]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P A)}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P B)} (x : B → ℚ) (u : A → B)
    (det : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ a b, x b ≠ 0 → (∀ p, ∃ a', g.agrees p b (u a') ∧ f.agrees p a a') → b = u a)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Ten.of f (fun a => x (u a)) ≤ Ten.of g x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  classical
  let ker b a : ℚ :=
    if ∀ p, ∃ a', g.agrees p b (u a') ∧ f.agrees p a a' then 1 else 0
  refine ⟨⟨ker, bound_closed_sep (g.prod f) (fun a => (u a,a))⟩, ?_⟩
  funext a
  change ∑ᶠ b, x b * ker b a = x (u a)
  unfold ker
  rw [finsum_eq_single _ (u a)]
  · rw [_root_.ite_eq_left, mul_one]
    exact fun p => ⟨a,g.refl ..,f.refl ..⟩
  · intro b h
    split
    · rename_i hb
      rw [show x b = 0 from by_contra fun h' => h (det a b h' hb), zero_mul]
    · exact mul_zero _

private lemma bound_send_le {P A B : Type} [Finite A] [Finite B]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P A)}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P B)} (x : B → ℚ) (u : A → B)
    {ι : Type} [Finite ι] (s t : ι → P)
    {W : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ι → Type)}
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ i, Finite (W i))] (msg : ∀ i, A → W i)
    (source : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ i, f.Local (s i) (msg i)))
    (det : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ p a b, f.agrees p a b → (∀ i, t i = p → msg i a = msg i b) →
      g.agrees p (u a) (u b))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Ten.of f (fun a => x (u a)) ≤ Ten.of g x * Ten.wires ℚ s t W :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  let w := Ten.wires ℚ s t W
  let v (a) : B × w.I := (u a, fun i => (msg i a,msg i a))
  let y (b : B × w.I) := x b.1 * w.val b.2
  have he : (fun a => x (u a)) = fun a => y (v a) := by
    funext a
    exact (show y (v a) = x (u a) from by
      simp [v,y,w, Ten.wires_diagonal s t W (fun i => msg i a)]).symm
  rw [he]
  apply bound_restrict (g:=g.prod w.fmt)
  intro a b hn h
  have bm (i) : b.2 i = (msg i a,msg i a) := by
    have d := Ten.wires_diagonal_of_ne s t W b.2 (mul_ne_zero_iff.mp hn).2 i
    obtain ⟨a',hp,ha⟩ := h (s i)
    have e : (b.2 i).1 = msg i a' := (hp.2 i).1 rfl
    rw [← source i ha] at e
    exact Prod.ext e (d.symm.trans e)
  apply Prod.ext _ (funext bm)
  apply g.sep
  intro p
  obtain ⟨a',hp,ha⟩ := h p
  apply g.trans hp.1
  apply g.symm
  apply det p a a' ha
  intro i hi
  have e : (b.2 i).2 = msg i a' := (hp.2 i).2 hi
  simpa [bm] using e

private lemma bound_sep_le {P A : Type} [Finite A]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P A)} {x : A → ℚ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in f.Sep x)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Ten.of f x ≤ 1 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  refine ⟨⟨fun _ a => x a, h.snd⟩, ?_⟩
  funext a
  change ∑ᶠ _ : Unit, 1 * x a = x a
  simp [finsum_eq_sum_of_fintype]

private lemma bound_mul_bound {P A : Type} [Finite A]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P A)}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF P ℚ)} (x y : A → ℚ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.on f (fun a => x a * y a) ≤ F.on f x + F.on f y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  unfold TF.on
  rw [← F.mul]
  exact F.read_le (b:=Box.of f) (c:=Box.of (f.prod f)) (fun a => x a.1 * y a.2)
    (fun a => (a,a)) (fun _ _ _ h => ⟨h,h⟩)

private lemma bound_hide_le {P A B : Type} [Finite A]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P A)}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format P B)} [Fintype B]
    (x : A × B → ℚ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Ten.of f (fun a => ∑ b, x (a,b)) ≤ Ten.of (f.prod g) x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  classical
  refine ⟨⟨fun p a => if p.1 = a then 1 else 0,
    Format.Sep.delta (G:=f) _ _ (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2)⟩, ?_⟩
  funext a
  change ∑ᶠ p, x p * (if p.1 = a then 1 else 0) = ∑ b, x (a,b)
  let := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]
  simp

private lemma bound_log_card_le {ι : Type} [Fintype ι] {n : ℕ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Fintype.card ι ≤ 2 ^ n)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Real.log (Nat.card ι) ≤ n * Real.log 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  rw [Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0|hp
  · rw [h0,Nat.cast_zero,Real.log_zero]; exact mul_nonneg (by positivity) log_two_pos.le
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

private lemma bound_wire_le {P : Type}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF P ℚ)) (p q : P) {ι : Type}
    [Fintype ι] {n : ℕ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Fintype.card ι ≤ 2 ^ n)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F (Ten.wire ℚ p q ι) ≤ ↑(F.dist p q * (n * Real.log 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  cases isEmpty_or_nonempty ι
  · rw [(F.eq_bot_iff _).mpr (by rw [Ten.wire_nz_iff]; exact not_nonempty_iff.mpr ‹_›)]
    exact bot_le
  rw [F.wire,WithBot.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (bound_log_card_le h) (F.dist_nonneg ..)

private lemma bound_wires_bound {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF (Plane k) ℚ)} {r : ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ p q, F.dist p q ≤ r * euclid p q))
    {ι : Type} [Fintype ι] (s t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ι → Plane k))
    {W : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ι → Type)}
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ i, Fintype (W i))] (w : ι → ℕ)
    (hw : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ i, Fintype.card (W i) ≤ 2 ^ w i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F (Ten.wires ℚ s t W) ≤ ↑((∑ i, w i * euclid (s i) (t i)) * (r * Real.log 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  rw [Ten.wires,F.pi,finsum_eq_sum_of_fintype,Finset.sum_mul,WithBot.coe_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (bound_wire_le _ _ _ (hw i)).trans
  rw [WithBot.coe_le_coe]
  calc
    _ ≤ r * euclid (s i) (t i) * (w i * Real.log 2) :=
      mul_le_mul_of_nonneg_right (hd ..) (mul_nonneg (by positivity) log_two_pos.le)
    _ = _ := by ring

private lemma bound_sum_bound {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF (Plane k) ℚ)} {r : ℝ} {A : Type}
    [Finite A] {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format (Plane k) A)} {c : ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ p q, F.dist p q ≤ r * euclid p q))
    {ι J : Type} [Fintype ι] [Fintype J]
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in J → Plane k))
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Plane k))
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in f.On (Set.range s))) {n : ℕ}
    (hn : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Fintype.card ι ≤ 2 ^ n))
    {x : ι → A → ℚ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ i, F.on f (x i) ≤ ↑(c * (r * Real.log 2)))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.on f (fun a => ∑ i, x i a) ≤
      ↑((c + n * ∑ j, euclid (s j) p) * (r * Real.log 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  classical
  let t := Finset.univ.image s
  have ht : (Box.of f).On t := by
    change f.On ↑t
    simpa [t]
  rw [show (fun a => ∑ i, x i a) = ∑ᶠ i, x i from by funext; simp [finsum_eq_sum_of_fintype]]
  apply (F.finsum_le ht x h).trans
  rw [add_mul,WithBot.coe_add]
  apply add_le_add le_rfl
  rw [WithBot.coe_le_coe]
  have hw : F.width t ≤ r * ∑ j, euclid (s j) p := by
    apply (F.width_le_sum t p).trans
    apply (Finset.sum_image_le_of_nonneg (fun q _ => F.dist_nonneg p q)).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (F.dist_comm _ _).trans_le (hd ..)
  exact (mul_le_mul hw (bound_log_card_le hn) (log_card_nonneg _) ((F.width_nonneg t).trans hw)).trans
    (le_of_eq (by ring))

private lemma bound_sound {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF (Plane k) ℚ)} {r : ℝ} {A : Type}
    [Finite A] {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Format (Plane k) A)} {c : ℝ}
    {x : A → ℚ} (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Cheap f c x))
    (hF : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.Triv)) (hr : 0 ≤ r)
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ p q, F.dist p q ≤ r * euclid p q)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.on f x ≤ ↑(c * (r * Real.log 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  induction h generalizing F r with
  | mono _ h ih =>
    apply (ih hF hr hd).trans
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right h (mul_nonneg hr log_two_pos.le))
  | @zero A _ f c => exact (F.tensor_zero (Box.of f)).trans_le bot_le
  | sep h =>
    apply (hF.monotone (bound_sep_le h)).trans
    simp
  | @send A B _ _ f g c x _ u _ _ s t _ _ w msg card source det ih =>
    apply (hF.monotone (bound_send_le x u s t msg source det)).trans
    rw [F.mul, add_mul, WithBot.coe_add]
    exact add_le_add (ih hF hr hd) (bound_wires_bound hd s t w card)
  | mul _ _ ih jh =>
    apply (bound_mul_bound ..).trans
    rw [add_mul, WithBot.coe_add]
    exact add_le_add (ih hF hr hd) (jh hF hr hd)
  | hide _ ih => exact (hF.monotone (bound_hide_le _)).trans (ih hF hr hd)
  | sum s p hs hn _ ih => exact bound_sum_bound hd s p hs hn (fun i => ih i hF hr hd)
  | @map A _ f c x _ u t ht hu ih =>
    rw [show t*c*(r*Real.log 2) = c*(r*t*Real.log 2) from by ring]
    apply ih (F := F.pull u) hF (mul_nonneg hr ht)
    intro p q
    rw [F.pull_dist,mul_assoc]
    exact (hd _ _).trans (mul_le_mul_of_nonneg_left (hu ..) hr)

private lemma metric_nonneg {P : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Allowed d)) (p q : P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in 0 ≤ d p q :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  obtain ⟨_,_,_,_,_,f,e⟩ := metric_realize h
  rw [← e]
  exact dist_nonneg

private lemma metric_self {P : Type} {d : P → P → ℝ} (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Allowed d)) (p : P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in d p p = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  obtain ⟨_,_,_,_,_,f,e⟩ := metric_realize h
  rw [← e, dist_self]

private lemma metric_comm {P : Type} {d : P → P → ℝ} (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Allowed d)) (p q : P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in d p q = d q p :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  obtain ⟨_,_,_,_,_,f,e⟩ := metric_realize h
  rw [← e, ← e]
  exact dist_comm ..

private lemma metric_triangle {P : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Allowed d)) (p q r : P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in d p r ≤ d p q + d q r :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  obtain ⟨_,_,_,_,_,f,e⟩ := metric_realize h
  rw [← e, ← e, ← e]
  exact dist_triangle ..

private lemma vectorSize (n : ℕ) [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Fintype (BitVec n))] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Fintype.card (BitVec n) = 2^n :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by rw [Fintype.card_congr (bitVecEquiv n), Fintype.card_fin]

-- Price the signed endpoints at a fixed width. Pack powers of the demand into rail slots.
private noncomputable def rail_tip {k : ℕ} (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Plane k :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in ray 1 p.1 p.2

private noncomputable def rail_dist0 {k : ℕ} (p q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in euclid (rail_tip p) (rail_tip q)

private lemma rail_dist_pos {k : ℕ} (p q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool))) (hne : p ≠ q) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in 0 < rail_dist0 p q :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  apply Plane.pos
  rintro h
  apply hne
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  replace h := congrFun h i
  by_cases e : j = i <;> cases b <;> cases c <;> norm_num [rail_tip,e] at h <;> simp [e]

private lemma rail_dist_le {k : ℕ} (p q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in rail_dist0 p q ≤ 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  apply (Plane.triangle _ 0 _).trans
  rw [Plane.comm 0]
  norm_num [rail_tip]

private noncomputable def rail_demand (k : ℕ) (B : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten ((Fin k × Bool)) ℚ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten.wires ℚ (fun i => (i,false)) (fun i => (i,true)) (fun _ => BitVec B)

private lemma rail_int_demand {k : ℕ} (B) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (rail_demand k B).Integral :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten.Integral.pi (fun _ => Ten.integral_wire _ _ _)

private lemma rail_price_demand {k : ℕ} (B)
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in TF ((Fin k × Bool)) ℚ))
    (hf : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in F.dist = rail_dist0)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in F (rail_demand k B) = ↑(2 * k * B * Real.log 2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  rw [rail_demand,Ten.wires,F.pi,finsum_eq_sum_of_fintype]
  simp_rw [F.wire,Nat.card_eq_fintype_card,vectorSize,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,hf,rail_dist0,rail_tip,Plane.ray_dist]
  rw [← WithBot.coe_sum]
  congr 1
  simp; ring

private noncomputable def rail_count {k : ℕ} (M : ℝ)
    (a : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool) × (Fin k × Bool))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in ℕ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in ⌈M / rail_dist0 a.1 a.2⌉₊

private noncomputable def rail_alt {k : ℕ} (M : ℝ)
    (a : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Fin k × Bool) × (Fin k × Bool))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten ((Fin k × Bool)) ℚ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten.wire ℚ a.1 a.2 (BitVec (rail_count M a))

private noncomputable def rail_supply (k : ℕ) (M : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten ((Fin k × Bool)) ℚ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Ten.dsum (full _) (rail_alt M)

private lemma rail_int_supply {k : ℕ} (M) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (rail_supply k M).Integral :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  intro i
  simp only [rail_supply,Ten.dsum, Box.tensor, Function.extend]
  split
  · exact Ten.integral_wire _ _ _ _
  · exact isIntegral_zero

private lemma rail_nz_supply {k : ℕ} [NeZero k] (M) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (rail_supply k M).NZ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in (Ten.isStack_dsum (full_nonempty _) (rail_alt M) (fun _ => Box.on_full _)).nz_iff.mpr
    ⟨Classical.ofNonempty, Ten.wire_nz _ _ _⟩

private lemma rail_supply_formula {k : ℕ} [NeZero k]
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in TF (Fin k × Bool) ℚ)) (M) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in F (rail_supply k M) = lse (F.width (full _)) (fun a : (Fin k × Bool) × (Fin k × Bool) =>
      ↑(F.dist a.1 a.2 * (rail_count M a * Real.log 2))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  rw [rail_supply,F.dsum (full_nonempty _) _ (fun _ => Box.on_full _)]
  simp [rail_alt,F.wire,Nat.card_eq_fintype_card,vectorSize,Real.log_pow]

private lemma rail_upper {k : ℕ} [NeZero k]
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in TF (Fin k × Bool) ℚ))
    (hf : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in F.dist = rail_dist0)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in ∃ C : ℝ, ∀ M, 0 < M → F (rail_supply k M) ≤ ↑(M * Real.log 2 + C) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  set L := Real.log 2
  let w := F.width (full _)
  let N := Nat.card ((Fin k × Bool) × (Fin k × Bool))
  refine ⟨2*L + w * Real.log N, fun M hM => ?_⟩
  rw [rail_supply_formula,← add_assoc, ← add_mul, WithBot.coe_add]
  refine lse_le (F.width_nonneg _) ?_
  rintro ⟨p,q⟩
  dsimp only
  rw [WithBot.coe_le_coe,hf,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ log_two_pos.le
  by_cases h : p = q
  · subst q
    rw [rail_dist0,euclid_self,zero_mul]
    positivity
  have hp := rail_dist_pos p q h
  calc
    _ ≤ rail_dist0 p q * (M/rail_dist0 p q + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le hp.le
    _ ≤ M + 2 := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
      exact add_le_add le_rfl (rail_dist_le ..)

private lemma rail_lower {k : ℕ} [NeZero k]
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in TF (Fin k × Bool) ℚ))
    (hf : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in F.Triv)) {M} (hM : 0 < M) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in ∃ t : ℝ, 0 ≤ t ∧
      (∀ p q, F.dist p q ≤ t * rail_dist0 p q) ∧
      M * (t * Real.log 2) = F.real (rail_supply k M) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in by
  have hl := log_two_pos
  have hm : 0 < M * Real.log 2 := by positivity
  refine ⟨F.real (rail_supply k M) / (M*Real.log 2),
    div_nonneg (hf.real_nonneg _) hm.le, ?_, by field_simp⟩
  intro p q
  by_cases h : p = q
  · subst q; simp [rail_dist0]
  have hp := rail_dist_pos p q h
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have he : F.dist p q * (rail_count M (p,q) * Real.log 2) ≤ F.real (rail_supply k M) := by
    rw [← WithBot.coe_le_coe,F.coe_real (rail_nz_supply _),rail_supply_formula]
    exact le_lse _ (fun a => ↑(F.dist a.1 a.2 * (rail_count M a * Real.log 2))) (p,q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hp.le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (F.dist_nonneg ..)
  rw [mul_right_comm (rail_count M (p,q) : ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp (Nat.le_ceil _)) hl.le

private lemma rail_pack {k : ℕ} (S : Type) [Fintype S] {n B : ℕ}
    (hc : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in B*n ≤ Fintype.card S)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in let t := rail_demand k B ^ n
    ∃ u : t.I → Rail k S,
      ((t.push rail_tip).fmt.Morph (railFmt k S) u) ∧
      ∀ x, railId (u x) = t.val x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  classical
  intro t
  obtain ⟨e⟩ : Nonempty ((Fin n → BitVec B) ↪ (S → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [vectorSize, ← pow_mul] using Nat.pow_le_pow_right (show 0 < 2 from by decide) hc
  let left (x : t.I) i j := (x j i).1
  let right (x : t.I) i j := (x j i).2
  refine ⟨fun x i b => if b then e (right x i) else e (left x i), ?_, ?_⟩
  · intro p a b h
    apply (railFmt_agrees ..).mpr
    rintro i (_|_) hi <;> simp <;> funext j
    · exact (h (i,false) hi j i).1 rfl
    · exact (h (i,true) hi j i).2 rfl
  intro (x : Fin n → Fin k → BitVec B × BitVec B)
  simp only [railId_eq,t,Ten.pow_val,rail_demand,Ten.wires,Ten.pi_val,
    finprod_eq_prod_of_fintype,Ten.wire_val]
  simp [left,right]
  split
  · rename_i h
    have hh i j : (x j i).1 = (x j i).2 := congrFun (h i) j
    simp [hh]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_univ i) (_root_.ite_eq_right hj))).symm

private lemma rail_dominated {k : ℕ} [NeZero k] {M : ℝ} (hM : 0 < M) {n : ℕ}
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Ten ((Fin k × Bool)) ℚ))
    (hc : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Cheap (t.push rail_tip).fmt (n*M) t.val))
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF ((Fin k × Bool)) ℚ))
    (hF : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.Modular)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F t ≤ F (rail_supply k M ^ n) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  obtain ⟨r,hr,hd,e⟩ := rail_lower F hF.triv hM
  have h : F t ≤ ↑(n*M * (r * Real.log 2)) := by
    obtain ⟨G,hG,rfl,bd⟩ := metric_extend_plane hF rail_tip hr hd
    exact bound_sound hc hG.triv hr bd
  rw [← F.coe_real ((rail_nz_supply M).pow n), F.real_pow]
  rwa [mul_assoc,e] at h

private noncomputable def rail_Saved (k : ℕ) (q : ℝ) (N : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∃ (S : Type) (_ : Fintype S), N ≤ Fintype.card S ∧
    ∃ l : ℕ, N * l ≤ (Fintype.card S)^2 ∧
      Approx (k:=k) (q*Fintype.card S) l ((N*Fintype.card S : ℕ) : ℤ)
        (railId (Slot:=S)) (fun _ => 0)

private noncomputable def rail_Plenty (k : ℕ) (q : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∀ N : ℕ, 0 < N → rail_Saved k q N

private lemma rail_rates {q M : ℝ} (hM : 0 < M) {B : ℕ} (hB : 0 < B) (h : q*B < M) (c j : ℕ) (hj : 0 < j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ∃ N : ℕ, 0 < N ∧ ∀ s l : ℕ, N ≤ s → N*l ≤ s^2 →
      ∃ n : ℕ, j ≤ n ∧ B*n ≤ s ∧ c*n ≤ N*s ∧ l*j ≤ n*n ∧ q*s ≤ n*M :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  have gap : 0 < M - q*B := sub_pos.mpr h
  obtain ⟨a,ha⟩ := exists_nat_gt (q*B / (M - q*B))
  let N := j * (2*B)^2 + j*B + a*B + c
  refine ⟨N, by unfold N; positivity, ?_⟩
  intro s l hs hl
  let n := s / B
  have nj : j ≤ n := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have na : a ≤ n := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have sn : s ≤ (n+1)*B := le_of_lt ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self n))
  refine ⟨n,nj,Nat.mul_div_le _ _,Nat.mul_le_mul (by omega) (Nat.div_le_self ..), ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (2*B)^2 by positivity)
    calc
      _ = (j*(2*B)^2)*l := by ring
      _ ≤ N*l := Nat.mul_le_mul_right _ (by omega)
      _ ≤ s^2 := hl
      _ ≤ (2*n*B)^2 := Nat.pow_le_pow_left (sn.trans (Nat.mul_le_mul_right _ (by omega))) _
      _ = _ := by ring
  · by_cases hq : q < 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hq.le (by positivity)).trans (by positivity)
    have t := (div_lt_iff₀ gap).mp (ha.trans_le (show (a:ℝ) ≤ n by exact_mod_cast na))
    have u : (s:ℝ) ≤ (n+1)*B := by exact_mod_cast sn
    linarith only [t, mul_le_mul_of_nonneg_left u (not_lt.mp hq)]

private lemma rail_liftable {k : ℕ} [NeZero k] {q M : ℝ} (hM : 0 < M) {B : ℕ} (hB : 0 < B) (h : q*B < M) (hp : rail_Plenty k q) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Lift.Liftable (rail_supply k M) (rail_demand k B) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  intro c _ j hj
  obtain ⟨N,hN,hr⟩ := rail_rates hM hB h c j hj
  obtain ⟨S,_,hs,l,hl,z,hz,den,err⟩ := hp N hN
  obtain ⟨n,hj',hc,he,hd,hb⟩ := hr _ _ hs hl
  obtain ⟨u,hu,eq⟩ := rail_pack (k:=k) S hc
  refine ⟨n,hj',fun x => z (u x), ?_, ⟨2^l, by positivity, ?_, ?_⟩, ?_⟩
  · apply Lift.error_rat
    intro x
    obtain ⟨_,⟨i,rfl⟩,b⟩ := (err (u x)).mono (Int.ofNat_le.mpr he)
    refine ⟨i,?_⟩
    simpa only [Pi.sub_apply,eq,sub_zero,PowBd,zpow_neg,zpow_natCast] using b
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (Lift.whole_rat _).mpr
    intro x
    obtain ⟨i,e⟩ := den (u x)
    exact ⟨i, by
      rw [Pi.smul_apply, smul_eq_mul, ← e, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
      field_simp⟩
  · intro F hF _
    exact rail_dominated hM _ ((hz.pre u hu).mono hb) F hF

private lemma rail_impossible {k : ℕ} [NeZero k]
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in TF ((Fin k × Bool)) ℚ))
    (hF : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.Modular))
    (e : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in F.dist = rail_dist0)) {q : ℝ}
    (hq : q < 2*k) (hp : rail_Plenty k q) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in False :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  obtain ⟨C,hC⟩ := rail_upper F e
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨r,hl,hr⟩ := exists_between (max_lt (show 0 < (2:ℝ)*k from by positivity) hq)
  obtain ⟨rpos,rq⟩ := max_lt_iff.mp hl
  have gap := mul_pos (sub_pos.mpr hr) log_two_pos
  obtain ⟨B,hB⟩ := exists_nat_gt (max 0 (C / (((2:ℝ)*k - r) * Real.log 2)))
  obtain ⟨bp,bc⟩ := max_lt_iff.mp hB
  replace bc := (div_lt_iff₀ gap).mp bc
  have mp : 0 < r*B := mul_pos rpos bp
  have comp := Ten.supplies_of_liftable (rail_int_supply _) (rail_nz_supply _) (rail_int_demand B)
    (rail_liftable mp (by exact_mod_cast bp) (mul_lt_mul_of_pos_right rq bp) hp)
  have hi := (hF.mono comp).trans (hC _ mp)
  rw [rail_price_demand _ _ e, WithBot.coe_le_coe] at hi
  linarith only [hi, bc]

private lemma rail_no_rail_saving {k : ℕ} (hk : 0 < k)
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in Allowed (@euclid k))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in ¬ RailSaving k :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open H in by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨F,hF,e⟩ := (allowed_iff _).mp (metric_pull h rail_tip)
  rintro ⟨d,hd,hp⟩
  exact rail_impossible F hF e
    (mul_lt_mul_of_pos_right (sub_lt_self 2 hd) (by positivity)) hp

-- Finite averages and permutation inequalities.
private noncomputable def exp_av {X : Type} [Finite X] (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in letI := Fintype.ofFinite X
  (∑ x, f x) / Fintype.card X

private lemma exp_av_eq {X : Type} [Fintype X] (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f = Finset.expect Finset.univ f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  rw [Fintype.expect_eq_sum_div_card, exp_av]
  congr 1 <;> congr!

private lemma exp_sum_eq {X : Type} [Fintype X] (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∑ x, f x = Fintype.card X * exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  rw [exp_av_eq, Fintype.card_mul_expect]

private lemma exp_av_mono {X : Type} [Finite X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f ≤ exp_av g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  rw [exp_av_eq, exp_av_eq]
  exact expect_le_expect fun _ _ => h _

private lemma exp_av_congr {X : Type} [Finite X] {f g : X → ℝ} (h : ∀ x, f x = g x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f = exp_av g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in congrArg _ (funext h)

private lemma exp_av_eq_of_le {X : Type} [Finite X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (e : exp_av g ≤ exp_av f) (x : X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in f x = g x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  refine (h x).eq_or_lt.resolve_right fun hx => e.not_gt ?_
  let := Fintype.ofFinite X
  rw [exp_av_eq, exp_av_eq]
  exact expect_lt_expect (fun _ _ => h _) ⟨x, mem_univ _, hx⟩

private lemma exp_av_const {X : Type} [Finite X] [Nonempty X] (r : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun _ : X => r) = r :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  rw [exp_av_eq, Fintype.expect_const]

private lemma exp_av_le {X : Type} [Finite X] {f : X → ℝ} [Nonempty X] {r : ℝ} (h : ∀ x, f x ≤ r) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f ≤ r :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av_mono h).trans_eq (exp_av_const _)

private lemma exp_le_av {X : Type} [Finite X] {f : X → ℝ} [Nonempty X] {r : ℝ} (h : ∀ x, r ≤ f x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in r ≤ exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av_const _).symm.trans_le (exp_av_mono h)

private lemma exp_av_exists {X : Type} [Finite X] [Nonempty X] (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ x, f x ≤ exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  rw [exp_av_eq]
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty
    (le_refl (Finset.expect Finset.univ f))
  exact ⟨x, hx⟩

private lemma exp_av_add {X : Type} [Finite X] (f g : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => f x + g x) = exp_av f + exp_av g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  rw [exp_av_eq, exp_av_eq, exp_av_eq, expect_add_distrib]

private lemma exp_av_mul {X : Type} [Finite X] (r : ℝ) (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => r * f x) = r * exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  rw [exp_av_eq, exp_av_eq, mul_expect]

private lemma exp_av_sum {X : Type} [Finite X] {I : Type} [Fintype I] (f : X → I → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => ∑ i, f x i) = ∑ i, exp_av fun x => f x i :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  simp only [exp_av_eq, expect_sum_comm]

private lemma exp_av_comm {X Y : Type} [Finite X] [Finite Y] (f : X → Y → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => exp_av fun y => f x y) = exp_av fun y => exp_av fun x => f x y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [exp_av_eq]
  exact expect_comm ..

private lemma exp_av_equiv {X Y : Type} [Finite X] [Finite Y] {f : X → ℝ} (e : X ≃ Y) {g : Y → ℝ} (h : ∀ x, f x = g (e x)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f = exp_av g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [exp_av_eq, exp_av_eq]
  exact Fintype.expect_equiv e _ _ h

private lemma exp_av_map {X Y : Type} [Finite X] [Finite Y] (e : X ≃ Y) (f : Y → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => f (e x)) = exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av_equiv e fun _ => rfl

private lemma exp_av_add_left {X : Type} [Finite X] [AddGroup X] (x : X) (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun y => f (x + y)) = exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av_map (Equiv.addLeft x) _

private lemma exp_av_add_right {X : Type} [Finite X] [AddGroup X] (x : X) (f : X → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun y => f (y + x)) = exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av_map (Equiv.addRight x) _

private lemma exp_av_prod {X Y : Type} [Finite X] [Finite Y] (f : X × Y → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f = exp_av fun x => exp_av fun y => f (x,y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [exp_av_eq]
  simpa only [univ_product_univ] using expect_product univ univ f

private lemma exp_av_eval {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] (i : X) (f : Y → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun g : X → Y => f (g i)) = exp_av f :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  classical
  refine (exp_av_map (Equiv.piSplitAt i (fun _ => Y)) (fun p => f p.1)).trans ?_
  rw [exp_av_prod]
  simp only [exp_av_const]

private lemma exp_av_bool (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Bool → ℝ)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av f = (f true + f false) / 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  rw [exp_av_eq, Fintype.expect_eq_sum_div_card]
  simp

private lemma exp_continuous_av {X : Type} [Finite X] {M : Type} [TopologicalSpace M] {f : M → X → ℝ}
    (hf : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ x, Continuous fun a => f a x)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Continuous fun a => exp_av (f a) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  unfold exp_av
  exact (continuous_finsetSum _ fun x _ => hf x).div_const _

private noncomputable def exp_total {V : Type} [Finite V] (d : V → V → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun x => exp_av fun y => d x y ^ 2

private noncomputable def exp_edge {V A : Type} [Finite V] [Finite A]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (d : V → V → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun x => exp_av fun a => d x (g a x) ^ 2

private noncomputable def exp_PI {V A : Type} [Finite V] [Finite A]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (K : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ d : V → V → ℝ, Allowed d → exp_total d ≤ K * exp_edge g d

private lemma exp_edge_nonneg {V A : Type} [Finite V] [Finite A] [Nonempty V] [Nonempty A]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (d : V → V → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in 0 ≤ exp_edge g d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_le_av fun _ => exp_le_av fun _ => sq_nonneg _

private lemma exp_PI_mono {V A : Type} [Finite V] [Finite A]
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)} {K : ℝ}
    {K' : ℝ} [Nonempty V] [Nonempty A] (h : exp_PI g K) (hK : K ≤ K') :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PI g K' :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun d hd => (h d hd).trans (mul_le_mul_of_nonneg_right hK (exp_edge_nonneg ..))

private lemma exp_equiv_card {V W : Type} [Finite V] [Finite W]
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nat.card V = Nat.card W)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nonempty (V ≃ W) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ⟨Fintype.equivOfCardEq h⟩

private lemma exp_PI_repeat_degree {V A : Type} [Finite V] [Finite A]
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)} {K : ℝ}
    (h : exp_PI g K) {B : Type} [Finite B] [Nonempty B]
    (hB : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nat.card A ∣ Nat.card B)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ g' : B → Equiv.Perm V, exp_PI g' K :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  obtain ⟨n, hn⟩ := hB
  obtain ⟨e⟩ : Nonempty (B ≃ A × Fin n) := exp_equiv_card (by rw [hn, Nat.card_prod, Nat.card_fin])
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have : Nonempty (Fin n) := ⟨(e b).2⟩
  refine ⟨fun a => g (e a).1, fun d hd => (h d hd).trans_eq ?_⟩
  refine congrArg _ (exp_av_congr fun x => ?_)
  symm
  rw [exp_av_map e (fun a => d x (g a.1 x) ^ 2), exp_av_prod]
  simp only [exp_av_const]

private lemma exp_PI_rename {V A : Type} [Finite V] [Finite A]
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)} {K : ℝ}
    (h : exp_PI g K) {W : Type} [Finite W]
    (hW : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nat.card V = Nat.card W)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ g' : A → Equiv.Perm W, exp_PI g' K :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  obtain ⟨e⟩ := exp_equiv_card hW
  refine ⟨fun a => e.symm.trans ((g a).trans e), fun d hd =>
    le_trans (le_of_eq ?_) ((h _ (metric_pull hd e)).trans_eq ?_)⟩
  · symm
    exact exp_av_equiv e fun _ => exp_av_equiv e fun _ => rfl
  · refine congrArg _ (exp_av_equiv e fun x => exp_av_congr fun a => ?_)
    simp

private lemma exp_pi_trivial {V A : Type} [Finite V] [Finite A] [Unique V] [Nonempty A]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (K : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PI g K :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  intro d hd
  have h (x y : V) : d x y = 0 := by rw [Subsingleton.elim y x, metric_self hd]
  simp [exp_total, exp_edge, h, exp_av_const]

private lemma exp_PI_sums {K : ℝ} {V A : Type} [Fintype V] [Fintype A] [Nonempty V] [Nonempty A]
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)}
    (h : exp_PI g K) (hK : 0 ≤ K) (d : V → V → ℝ)
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (∑ x, ∑ y, d x y ^ 2) ≤ K * Nat.card V * ∑ a, ∑ x, d x (g a x) ^ 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  simp_rw [exp_sum_eq]
  rw [Nat.card_eq_fintype_card, exp_av_mul, exp_av_mul, exp_av_comm (X := A)]
  have he := exp_edge_nonneg g d
  have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hp : exp_total d ≤ Fintype.card A * (K * exp_edge g d) :=
    (h d hd).trans (le_mul_of_one_le_left (mul_nonneg hK he) hA)
  calc
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card A * (K * exp_edge g d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by unfold exp_edge; ring

private lemma exp_double {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] (x : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in x + x = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fact.out (p := ∀ y : G, y + y = 0) x

private lemma binDouble :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ x : (ZMod 2), x + x = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by decide +kernel

-- Only the target size enters the excluded cube argument.
private noncomputable def missing (n : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in 0 < n ∧ ¬Allowed (@euclid n)

private lemma exp_double_left {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] (x y : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in x + (x + y) = y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by rw [← add_assoc, exp_double, zero_add]

private lemma exp_double_right {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] (x y : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in x + y + y = x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by rw [add_assoc, exp_double, add_zero]

private lemma exp_bin_cases (x : (ZMod 2)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in x = 0 ∨ x = 1 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  revert x
  decide +kernel

private noncomputable def exp_cost {G : Type} [AddCommGroup G] [Finite G] (d : G → G → ℝ) (u : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun x => d x (x + u) ^ 2

private lemma exp_cost_nonneg {G : Type} [AddCommGroup G] [Finite G] (d : G → G → ℝ) (u : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in 0 ≤ exp_cost d u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_le_av fun _ => sq_nonneg _

private lemma exp_cost_zero {G : Type} [AddCommGroup G] [Finite G] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d 0 = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by simp [exp_cost, metric_self hd, exp_av_const]

private lemma exp_cost_quad {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (u v : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (u+v) + exp_cost d (u+v) +
      (exp_av fun x => (d x (x+u) - d (x+v) (x+v+u)) ^ 2) ≤
      exp_cost d v + exp_cost d v + exp_cost d u + exp_cost d u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  obtain ⟨Y, _, _, _, _, f, hf⟩ := metric_realize hd
  have point (x : G) :
      d x (x+(u+v)) ^ 2 + d (x+u) (x+u+(u+v)) ^ 2 +
          (d x (x+u) - d (x+v) (x+v+u)) ^ 2 ≤
        d (x+u) (x+u+v) ^ 2 + d x (x+v) ^ 2 + d x (x+u) ^ 2 + d (x+v) (x+v+u) ^ 2 := by
    have h := CAT.quad (f x) (f (x+u)) (f (x+u+v)) (f (x+v))
    simp only [hf] at h
    rw [metric_comm hd (x+u+v) (x+v)] at h
    rw [add_right_comm x v u, add_assoc _ u (u+v), exp_double_left, ← add_assoc]
    linarith only [h]
  have h := exp_av_mono point
  simp only [exp_av_add] at h
  rw [exp_av_add_right u (fun x => d x (x+(u+v)) ^ 2),
    exp_av_add_right u (fun x => d x (x+v) ^ 2),
    exp_av_add_right v (fun x => d x (x+u) ^ 2)] at h
  exact h

private lemma exp_cost_add {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (u v : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (u+v) ≤ exp_cost d u + exp_cost d v :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h := (le_add_of_nonneg_right (exp_le_av fun _ => sq_nonneg _)).trans (exp_cost_quad hd u v)
  linarith only [h]

private lemma exp_periodic {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) {u v : G}
    (h : exp_cost d (u+v) = exp_cost d u + exp_cost d v) (x : G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in d x (x+u) = d (x+v) (x+v+u) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine (exp_av_eq_of_le (f := fun _ => 0) (fun x => sq_nonneg (d x (x+u) - d (x+v) (x+v+u))) ?_ x).symm
  rw [exp_av_const]
  linarith only [exp_cost_quad hd u v, h]

private lemma exp_cost_sum {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) {I : Type}
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Finset I)) (f : I → G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, exp_cost d (f i) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  classical
  induction s using Finset.induction with
  | empty => simp [exp_cost_zero hd]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (exp_cost_add hd ..).trans (by gcongr)

private noncomputable def exp_cell {I : Type} [DecidableEq I] (a b : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (I → I → (ZMod 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun i j =>
  if a = i then if b = j then 1 else 0 else 0

private lemma exp_cell_induction {I : Type} [DecidableEq I] [Fintype I]
    {P : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (I → I → (ZMod 2)) → Prop)}
    (hz : P 0) (hc : ∀ i j, P (exp_cell i j)) (ha : ∀ x y, P x → P y → P (x+y)) (x : (I → I → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in P x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have e : (∑ a, ∑ b, if x a b = 0 then 0 else exp_cell a b) = x := by
    funext i j
    have h (a b : I) :
        (if x a b = 0 then (0 : (I → I → (ZMod 2))) else exp_cell a b) i j =
        if b = j then if a = i then x a b else 0 else 0 := by
      rcases exp_bin_cases (x a b) with h|h <;>
        by_cases ha' : a = i <;> by_cases hb : b = j <;>
        rw [h] <;> simp [exp_cell, ha', hb]
    simp [Finset.sum_apply, h]
  rw [← e]
  refine sum_induction _ _ ha hz fun i _ => sum_induction _ _ ha hz fun j _ => ?_
  split
  · exact hz
  · apply hc

private noncomputable def exp_row {I : Type} [DecidableEq I] {G : Type} [Add G] (exp_T : I → I → G) (a b : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in I → I → G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun i j => if i = a then exp_T i j + exp_T b j else exp_T i j

private noncomputable def exp_col {I : Type} [DecidableEq I] {G : Type} [Add G] (exp_T : I → I → G) (a b : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in I → I → G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun i j => if j = a then exp_T i j + exp_T i b else exp_T i j

-- Boards are the least family closed under the two binary shears.
private noncomputable def exp_Board {I : Type} [DecidableEq I] (exp_T : I → I → (I → I → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ P : (I → I → (I → I → (ZMod 2))) → Prop, P exp_cell →
    (∀ exp_T a b, a ≠ b → P exp_T → P (exp_row exp_T a b)) →
    (∀ exp_T a b, a ≠ b → P exp_T → P (exp_col exp_T a b)) → P exp_T

private lemma exp_bBase {I : Type} [DecidableEq I] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_Board (exp_cell (I := I)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun _ h _ _ => h

private lemma exp_bRows {I : Type} [DecidableEq I] {exp_T : I → I → (I → I → (ZMod 2))} {a b : I} (hb : exp_Board exp_T) (h : a ≠ b) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_Board (exp_row exp_T a b) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun P c r t => r exp_T a b h (hb P c r t)

private lemma exp_bCols {I : Type} [DecidableEq I] {exp_T : I → I → (I → I → (ZMod 2))} {a b : I} (hb : exp_Board exp_T) (h : a ≠ b) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_Board (exp_col exp_T a b) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun P c r t => t exp_T a b h (hb P c r t)

private noncomputable def exp_Sat {I : Type} [DecidableEq I] [Fintype I] (d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d ∧ ∀ {exp_T}, exp_Board exp_T → exp_cost d (∑ i, exp_T i i) = ∑ i, exp_cost d (exp_T i i)

private lemma exp_sub_sum {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {exp_T : I → I → (I → I → (ZMod 2))} (b : exp_Board exp_T)
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Finset I)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (∑ i ∈ s, exp_T i i) = ∑ i ∈ s, exp_cost d (exp_T i i) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  let t := univ \ s
  have h₁ := exp_cost_add h.1 (∑ i ∈ t, exp_T i i) (∑ i ∈ s, exp_T i i)
  rw [sum_sdiff (subset_univ _), h.2 b, ← sum_sdiff (subset_univ s)] at h₁
  apply le_antisymm (exp_cost_sum h.1 ..)
  exact le_of_add_le_add_left (h₁.trans (add_le_add_left (exp_cost_sum h.1 ..) _))

private lemma exp_diag_add {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {exp_T : I → I → (I → I → (ZMod 2))} {i j : I} (b : exp_Board exp_T) (n : i ≠ j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (exp_T i i + exp_T j j) = exp_cost d (exp_T i i) + exp_cost d (exp_T j j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  simpa [n] using exp_sub_sum h b {i,j}

private lemma exp_shear_add {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {exp_T : I → I → (I → I → (ZMod 2))} {i j : I} (b : exp_Board exp_T) (n : i ≠ j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (exp_T i i + exp_T i j) = exp_cost d (exp_T i i) ∧
    exp_cost d (exp_T j j + exp_T i j) = exp_cost d (exp_T j j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  have h₀ := exp_diag_add h b n
  have h₁ := exp_diag_add h (exp_bCols b n) n
  have h₂ := exp_diag_add h (exp_bRows b n.symm) n
  have h₃ := exp_diag_add h (exp_bCols (exp_bRows b n.symm) n) n
  simp only [exp_row, exp_col, _root_.ite_eq_left, _root_.ite_eq_right n, _root_.ite_eq_right n.symm] at h₁ h₂ h₃
  rw [add_right_comm, add_assoc] at h₁
  rw [add_add_add_comm, exp_double, add_zero] at h₃
  constructor <;> linarith only [h₀, h₁, h₂, h₃]

private lemma exp_cells {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {exp_T : I → I → (I → I → (ZMod 2))} (b : exp_Board exp_T) (i j : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (exp_T i j) = exp_cost d (exp_T i i) ∧ exp_cost d (exp_T i j) = exp_cost d (exp_T j j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  by_cases n : i = j
  · subst i; exact ⟨rfl, rfl⟩
  change i ≠ j at n
  constructor
  · have g := (exp_shear_add h (exp_bCols b n.symm) n).1
    simp only [exp_col, _root_.ite_eq_left, _root_.ite_eq_right n] at g
    rw [add_comm (exp_T i j) _, exp_double_left] at g
    exact g
  · have g := (exp_shear_add h (exp_bRows b n) n).2
    simp only [exp_row, _root_.ite_eq_left, _root_.ite_eq_right n.symm] at g
    rw [add_comm (exp_T i j) _, exp_double_left] at g
    exact g

private lemma exp_cell_cost {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) (k i j : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (exp_cell i j) = exp_cost d (exp_cell k k) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_cells h exp_bBase i j).1.trans ((exp_cells h exp_bBase i k).1.symm.trans (exp_cells h exp_bBase i k).2)

private lemma exp_periodic_all {I : Type} [DecidableEq I] [Fintype I]
    {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ} (h : exp_Sat d)
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Finset I)) (k : I) (n : k ∉ s) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in let u := ∑ i ∈ s, exp_cell i i
    ∀ v x, d x (x+u) = d (x+v) (x+v+u) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  intro u
  let P v := ∀ x, d x (x+u) = d (x+v) (x+v+u)
  have add (a b) (ha : P a) (hb : P b) : P (a+b) := by
    intro x
    rw [ha x, hb (x+a), ← add_assoc]
  have cancel (a b) (ha : P a) (h' : P (a+b)) : P b := by
    simpa only [exp_double_left] using add _ _ ha h'
  have kk {exp_T} (b : exp_Board exp_T) (e : ∑ i ∈ s, exp_T i i = u) : P (exp_T k k) := by
    refine exp_periodic h.1 ?_
    have g := exp_sub_sum h b (insert k s)
    rw [sum_insert n, sum_insert n, ← exp_sub_sum h b, e] at g
    rwa [add_comm, add_comm (exp_cost d u)]
  have ik {exp_T} (b : exp_Board exp_T) (e : ∑ i ∈ s, exp_T i i = u) (i) : P (exp_T i k) := by
    by_cases p : k = i
    · rw [← p]; exact kk b e
    refine cancel _ _ (kk b e) ?_
    have er : ∑ j ∈ s, exp_row exp_T k i j j = u := by
      refine Eq.trans (sum_congr rfl fun j hj => ?_) e
      exact _root_.ite_eq_right (by rintro rfl; exact n hj)
    simpa [exp_row] using kk (exp_bRows b p) er
  refine exp_cell_induction (P := P) (fun x => by rw [add_zero]) ?_ add
  intro i j
  by_cases p : k = j
  · rw [← p]; exact ik exp_bBase rfl _
  refine cancel _ _ (ik exp_bBase rfl i) ?_
  have ec : ∑ r ∈ s, exp_col exp_cell k j r r = u := by
    refine sum_congr rfl fun r hr => ?_
    exact _root_.ite_eq_right (by rintro rfl; exact n hr)
  simpa [exp_col] using ik (exp_bCols exp_bBase p) ec i

private lemma exp_dist_diag {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Finset I)) (k : I)
    (n : k ∉ s) (x : (I → I → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in d x (x + ∑ i ∈ s, exp_cell i i) ^ 2 = ∑ _i ∈ s, exp_cost d (exp_cell k k) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  let u := ∑ i ∈ s, exp_cell i i
  calc
    _ = exp_cost d u := by
      refine Eq.trans (exp_av_const _).symm (exp_av_congr fun y => ?_)
      rw [exp_periodic_all h s k n (x+y) x, exp_double_left]
    _ = _ := (exp_sub_sum h exp_bBase s).trans (sum_congr rfl fun _ _ => exp_cell_cost h ..)

-- Inject all target coordinates away from an unused diagonal entry.
private lemma exp_cost_cube {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {k : ℕ} (exp_step : missing k)
    (e : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fin k ↪ I)) (t : I)
    (ne : ∀ i, e i ≠ t) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (exp_cell t t) ≤ 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  by_contra! pos
  let z i := exp_cell (e i) (e i)
  let f (x : Fin k → Bool) := ∑ i, if x i then z i else 0
  apply exp_step.2 (metric_of_cube exp_step.1 (metric_pull h.1 f) pos ?_)
  intro x y
  let s := (univ.filter fun i => x i ≠ y i).map e
  have n : t ∉ s := by simp [s, ne]
  have he : f x + f y = ∑ j ∈ s, exp_cell j j := by
    simp only [f, ← sum_add_distrib, s, sum_map, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> simp [exp_double, z]
  have g := exp_dist_diag h s t n (f x)
  rw [← he, exp_double_left] at g
  refine g.trans ?_
  simp only [s, sum_map, sum_filter, Ne, ite_not]

private lemma exp_sat_zero {I : Type} [DecidableEq I] [Fintype I] {d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ}
    (h : exp_Sat d) {k : ℕ} (exp_step : missing k)
    (e : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fin k ↪ I)) (t : I)
    (ne : ∀ i, e i ≠ t) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in d = 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  funext x y
  change d x y = 0
  have hz : ∀ u, exp_cost d u ≤ 0 :=
    exp_cell_induction (P := fun u => exp_cost d u ≤ 0)
      (exp_cost_zero h.1).le
      (fun _ _ => (exp_cell_cost h t ..).trans_le (exp_cost_cube h exp_step e t ne))
      (fun _ _ hx hy => (exp_cost_add h.1 ..).trans (add_nonpos hx hy))
  have hy := exp_av_eq_of_le (f := fun _ => 0)
    (fun a => sq_nonneg (d a (a+(x+y))))
    ((hz _).trans_eq (exp_av_const _).symm) x
  rw [exp_double_left] at hy
  exact sq_eq_zero_iff.mp hy.symm

private lemma exp_compact_gap {P : Type} [Fintype P] (f g : (P → P → ℝ) → ℝ)
    (cf : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Continuous f))
    (cg : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Continuous g))
    (sf : ∀ (a : ℝ) d, f (a • d) = a^2 * f d) (sg : ∀ (a : ℝ) d, g (a • d) = a^2 * g d) (nn : ∀ d, 0 ≤ f d)
    (lt : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ {d}, Allowed d → d ≠ 0 → f d < g d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d, Allowed d → f d ≤ q * g d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let S := Metric.sphere (0 : P → P → ℝ) 1 ∩ {d | Allowed d}
  have c : IsCompact S := (isCompact_sphere ..).inter_right (metricsClosed P)
  have lt' (d) (hd : d ∈ S) : f d < g d := by
    refine lt hd.2 ?_
    rintro rfl
    simpa [Metric.mem_sphere] using hd.1
  have pos (d) (hd : d ∈ S) : 0 < g d := (nn d).trans_lt (lt' d hd)
  obtain ⟨q, q₀, q₁, h⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d ∈ S, f d ≤ q * g d := by
    by_cases ne : S.Nonempty
    · obtain ⟨d, hd, m⟩ := c.exists_isMaxOn ne
        (cf.continuousOn.div cg.continuousOn fun x hx => (pos x hx).ne')
      exact ⟨_, div_nonneg (nn d) (pos d hd).le,
        (div_lt_one (pos d hd)).mpr (lt' d hd),
        fun x hx => (div_le_iff₀ (pos x hx)).mp (m hx)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun x hx => (ne ⟨x,hx⟩).elim⟩
  refine ⟨q, q₀, q₁, fun d hd => ?_⟩
  by_cases dz : d = 0
  · rw [dz, ← zero_smul ℝ d, sf, sg]; simp
  have dn : 0 < ‖d‖ := norm_pos_iff.mpr dz
  let a := ‖d‖⁻¹
  have ap : 0 < a := inv_pos.mpr dn
  have sph : a • d ∈ S := by
    refine ⟨?_, metric_scale hd ap.le⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ap.le]
    exact inv_mul_cancel₀ dn.ne'
  have h' := h _ sph
  rw [sf, sg, mul_left_comm q] at h'
  exact le_of_mul_le_mul_left h' (sq_pos_of_pos ap)

private noncomputable def exp_Gap (I : Type) [DecidableEq I] [Fintype I] (q : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ d, Allowed d →
    (exp_av fun exp_T : {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T} => exp_cost d (∑ i, exp_T.val i i)) ≤
      q * exp_av fun exp_T : {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T} => ∑ i, exp_cost d (exp_T.val i i)

private lemma exp_gap {I : Type} [DecidableEq I] [Fintype I] {k : ℕ} (exp_step : missing k)
    (e : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fin k ↪ I)) (t : I)
    (ne : ∀ i, e i ≠ t) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ q, 0 ≤ q ∧ q < 1 ∧ exp_Gap I q :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (I → I → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  have : Nonempty ({exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T}) := ⟨⟨exp_cell, exp_bBase⟩⟩
  have cont (x : (I → I → (ZMod 2))) : Continuous fun d => exp_cost d x := by
    refine exp_continuous_av fun y => ?_
    fun_prop
  have sc (x : (I → I → (ZMod 2))) (a : ℝ) (d : (I → I → (ZMod 2)) → (I → I → (ZMod 2)) → ℝ) :
      exp_cost (a • d) x = a^2 * exp_cost d x := by
    simp only [exp_cost, Pi.smul_apply, smul_eq_mul, mul_pow, exp_av_mul]
  apply exp_compact_gap
  · exact exp_continuous_av fun _ => cont _
  · exact exp_continuous_av fun _ => continuous_finsetSum _ fun _ _ => cont _
  · intro a d; simp only [sc, exp_av_mul]
  · intro a d; simp only [sc, ← mul_sum, exp_av_mul]
  · exact fun _ => exp_le_av fun _ => exp_cost_nonneg ..
  · intro d hd dz
    by_contra! le
    refine dz (exp_sat_zero ⟨hd, fun {exp_T} hT => ?_⟩ exp_step e t ne)
    exact exp_av_eq_of_le (fun _ => exp_cost_sum hd ..) le ⟨exp_T,hT⟩

private noncomputable def exp_pulled {G : Type} [AddCommGroup G] {I : Type} (d : G → G → ℝ)
    (f : (I → I → (ZMod 2)) →+ G) (x : G) (a b : (I → I → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in d (x + f a) (x + f b)

private lemma exp_av_cost_pulled {G : Type} [AddCommGroup G] [Finite G] {I : Type} [Fintype I] (d : G → G → ℝ)
    (f : (I → I → (ZMod 2)) →+ G) (m : (I → I → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun x => exp_cost (exp_pulled d f x) m) = exp_cost d (f m) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  unfold exp_cost exp_pulled
  simp only [map_add, ← add_assoc]
  rw [exp_av_comm]
  simp only [exp_av_add_right _ (fun x => d x (x + f m) ^ 2), exp_av_const]

private lemma exp_pull {G : Type} [AddCommGroup G] [Finite G] {I : Type} [DecidableEq I] [Fintype I] {q : ℝ}
    {d : G → G → ℝ} (h : exp_Gap I q)
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d))
    (f : (I → I → (ZMod 2)) →+ G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun exp_T : {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T} => exp_cost d (∑ i, f (exp_T.val i i))) ≤
    q * exp_av fun exp_T : {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T} => ∑ i, exp_cost d (f (exp_T.val i i)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have e (x : G) : Allowed (exp_pulled d f x) := metric_pull hd _
  have g := exp_av_mono fun x => h _ (e x)
  rw [exp_av_mul, exp_av_comm, exp_av_comm (X := G)] at g
  simpa only [exp_av_sum, exp_av_cost_pulled, map_sum] using g

-- Transport the strict averaged inequality by bilinear evaluation.
private noncomputable def exp_evalBoard {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] {I : Type} [Fintype I] (F : I → I → G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (I → I → (ZMod 2)) →+ G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in {
  toFun m := ∑ i, ∑ j, if m i j = 0 then 0 else F i j
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases exp_bin_cases (x i j) with hx|hx <;> rcases exp_bin_cases (y i j) with hy|hy <;>
      simp [hx, hy, exp_double, binDouble] }

private lemma exp_eval_cell {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] {I : Type} [DecidableEq I]
    [Fintype I] (F : I → I → G) (i j : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_evalBoard F (exp_cell i j) = F i j :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h (a b) :
      (if exp_cell i j a b = 0 then 0 else F a b) =
      if j = b then if i = a then F a b else 0 else 0 := by
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [exp_cell, ha, hb]
  simp [exp_evalBoard, h]

private noncomputable def exp_Bi {G : Type} [AddCommGroup G] {A : Type} [AddCommGroup A] (B : A → A → G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (∀ u u' v, B (u + u') v = B u v + B u' v) ∧
  (∀ u v v', B u (v + v') = B u v + B u v')

private noncomputable def exp_grid {G A I : Type} (B : A → A → G) (u v : I → A) (i j : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B (u i) (v j)

private noncomputable def exp_shift {A : Type} [AddCommGroup A] {I : Type} [DecidableEq I] (a b : I) (u : I → A) (i : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in if i = a then u i + u b else u i

private noncomputable def exp_shiftPerm {A : Type} [AddCommGroup A] [Fact (∀ x : A, x + x = 0)] {I : Type}
    [DecidableEq I] {a b : I} (n : a ≠ b) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Equiv.Perm (I → A) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Function.Involutive.toPerm (exp_shift a b) <| by
    intro u
    funext i
    by_cases h : i = a <;> simp [exp_shift, h, n.symm, exp_double_right]

private lemma exp_eval_grid {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] {A : Type} [AddCommGroup A]
    [Fact (∀ x : A, x + x = 0)] {I : Type} [DecidableEq I] [Fintype I] {B : A → A → G} (hb : exp_Bi B)
    {exp_T : I → I → (I → I → (ZMod 2))} (ht : exp_Board exp_T) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ σ τ : Equiv.Perm (I → A), ∀ u v i j,
      exp_evalBoard (exp_grid B u v) (exp_T i j) = B (σ u i) (τ v j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  refine ht (fun exp_T => ∃ σ τ : Equiv.Perm (I → A), ∀ u v i j,
    exp_evalBoard (exp_grid B u v) (exp_T i j) = B (σ u i) (τ v j)) ?_ ?_ ?_
  · exact ⟨.refl _, .refl _, fun _ _ => exp_eval_cell _⟩
  · intro exp_T a b n ih
    obtain ⟨σ, τ, h⟩ := ih
    refine ⟨σ.trans (exp_shiftPerm n), τ, fun u v i j => ?_⟩
    change _ = B (exp_shift a b (σ u) i) _
    unfold exp_row exp_shift
    split
    · rw [map_add, h, h, hb.1]
    · rw [h]
  · intro exp_T a b n ih
    obtain ⟨σ, τ, h⟩ := ih
    refine ⟨σ, τ.trans (exp_shiftPerm n), fun u v i j => ?_⟩
    change _ = B _ (exp_shift a b (τ v) j)
    unfold exp_col exp_shift
    split
    · rw [map_add, h, h, hb.2]
    · rw [h]

private lemma exp_transfer {G : Type} [AddCommGroup G] [Fact (∀ x : G, x + x = 0)] {A : Type} [AddCommGroup A]
    [Fact (∀ x : A, x + x = 0)] [Finite A] {I : Type} [DecidableEq I] [Fintype I] {B : A → A → G} (hb : exp_Bi B)
    (f : (I → G) → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (exp_av fun u => exp_av fun v => exp_av fun exp_T : {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T} =>
      f fun i => exp_evalBoard (exp_grid B u v) (exp_T.val i i)) =
      (exp_av fun u : I → A => exp_av fun v : I → A => f fun i => B (u i) (v i)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Nonempty ({exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T}) := ⟨⟨exp_cell, exp_bBase⟩⟩
  simp_rw [exp_av_comm (X := I → A) (Y := {exp_T : I → I → (I → I → (ZMod 2)) // exp_Board exp_T})]
  refine Eq.trans (exp_av_congr fun exp_T => ?_) (exp_av_const _)
  obtain ⟨σ, τ, h⟩ := exp_eval_grid hb exp_T.property
  exact exp_av_equiv σ fun _ => exp_av_equiv τ fun _ => congrArg f (funext fun i => h ..)

private noncomputable def exp_mean {G : Type} [AddCommGroup G] [Finite G] {A : Type} [Finite A] (d : G → G → ℝ) (B : A → A → G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun u => exp_av fun v => exp_cost d (B u v)

private noncomputable def exp_block {G : Type} [AddCommGroup G] {A : Type} (I : Type) [Fintype I] (B : A → A → G) (u v : I → A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∑ i, B (u i) (v i)

private lemma exp_Bi_block_bi {G : Type} [AddCommGroup G] {A : Type} [AddCommGroup A] {I : Type} [Fintype I]
    {B : A → A → G} (hb : exp_Bi B) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_Bi (exp_block I B) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  constructor <;> intros <;> simp only [exp_block, Pi.add_apply, hb.1, hb.2, sum_add_distrib]

private lemma exp_step {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {A : Type} [AddCommGroup A]
    [Fact (∀ x : A, x + x = 0)] [Finite A] {I : Type} [DecidableEq I] [Fintype I] {q : ℝ} {d : G → G → ℝ}
    {B : A → A → G} (h : exp_Gap I q)
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (hb : exp_Bi B) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_mean d (exp_block I B) ≤ (q * Fintype.card I) * exp_mean d B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have e := exp_av_mono fun u => exp_av_mono fun v => exp_pull h hd (exp_evalBoard (exp_grid B u v))
  simp only [exp_av_mul] at e
  rw [exp_transfer hb (fun x => exp_cost d (∑ i, x i)),
      exp_transfer hb (fun x => ∑ i, exp_cost d (x i))] at e
  have marg (i : I) :
      (exp_av fun u : I → A => exp_av fun v : I → A => exp_cost d (B (u i) (v i))) = exp_mean d B := by
    refine Eq.trans (exp_av_congr fun u => exp_av_eval i (fun y => exp_cost d (B (u i) y))) ?_
    exact exp_av_eval i (fun x => exp_av fun y => exp_cost d (B x y))
  simp only [exp_av_sum, marg, sum_const, card_univ, nsmul_eq_mul] at e
  rw [mul_assoc]
  exact e

private lemma exp_twice {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {A : Type}
    [AddCommGroup A] [Fact (∀ x : A, x + x = 0)] [Finite A] {d : G → G → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (f : A → G)
    (hf : ∀ x y, f (x+y) = f x + f y) (x : A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (f x) ≤ (exp_av fun y => exp_cost d (f y)) + exp_av fun y => exp_cost d (f y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h (y) := exp_cost_add hd (f (x+y)) (f y)
  simp_rw [← hf, exp_double_right] at h
  have e := exp_le_av h
  rwa [exp_av_add, exp_av_add_left x (fun z => exp_cost d (f z))] at e

private lemma exp_max_cost {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {A : Type}
    [AddCommGroup A] [Fact (∀ x : A, x + x = 0)] [Finite A] {d : G → G → ℝ} {B : A → A → G}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (hb : exp_Bi B)
    (u v : A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (B u v) ≤ 4 * exp_mean d B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h := exp_twice hd (B · v) (fun x y => hb.1 ..) u
  have g := exp_av_mono fun x => exp_twice hd (B x) (hb.2 x) v
  rw [exp_av_add] at g
  unfold exp_mean
  linarith only [h,g]

private lemma exp_iter {G : Type} [AddCommGroup G] [Finite G] [Fact (∀ x : G, x + x = 0)] {A : Type} [AddCommGroup A]
    [Fact (∀ x : A, x + x = 0)] [Finite A] {I : Type} [DecidableEq I] [Fintype I] {q : ℝ} {d : G → G → ℝ}
    {B : A → A → G} (h : exp_Gap I q) (hq : 0 ≤ q)
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (n : ℕ) {J : Type}
    [Fintype J]
    (card : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fintype.card J = Fintype.card I ^ n))
    (hb : exp_Bi B) (u v : J → A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_cost d (∑ j, B (u j) (v j)) ≤
      4 * (q * Fintype.card I) ^ n * exp_mean d B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  induction n generalizing J A with
  | zero =>
    rw [pow_zero] at card
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp card
    let : Unique J := ⟨⟨x⟩,hx⟩
    rw [Fintype.sum_unique, pow_zero, mul_one]
    exact exp_max_cost hd hb _ _
  | succ n ih =>
    have : Fact (∀ x : (I → A), x + x = 0) := ⟨fun x => funext fun _ => exp_double _⟩
    let e : Fin (Fintype.card I ^ n) × I ≃ J :=
      Fintype.equivOfCardEq (by rw [card, Fintype.card_prod, Fintype.card_fin, pow_succ])
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine (ih (Fintype.card_fin _) (exp_Bi_block_bi hb (I := I))
      (fun j i => u (e (j,i))) (fun j i => v (e (j,i)))).trans ?_
    refine (mul_le_mul_of_nonneg_left (exp_step h hd hb) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

private noncomputable def exp_translations {G : Type} [AddCommGroup G] {A : Type} (B : A → A → G) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A × A → Equiv.Perm G :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun a => Equiv.addRight (B a.1 a.2)

private lemma exp_translations_pi {G : Type} [AddCommGroup G] [Finite G] {A : Type} [Finite A] (B : A → A → G)
    (K : ℝ)
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ d, Allowed d → ∀ u, exp_cost d u ≤ K * exp_mean d B)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PI (exp_translations B) K :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  intro d hd
  have em : exp_edge (exp_translations B) d = exp_mean d B := by
    unfold exp_edge
    rw [exp_av_comm, exp_av_prod]
    rfl
  have et : (exp_av fun u => exp_cost d u) = exp_total d := by
    unfold exp_cost
    rw [exp_av_comm]
    exact exp_av_congr fun x => exp_av_add_left x (fun y => d x y ^ 2)
  rw [em, ← et]
  exact exp_av_le (h d hd)

private lemma exp_card_vtx (m : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nat.card ((Fin m → Fin m → (ZMod 2))) = 2 ^ (m*m) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul]

private lemma exp_card_label (m : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Nat.card (((Fin m → (ZMod 2)) × (Fin m → (ZMod 2)))) = 2 ^ (2*m) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  simp [Nat.card_eq_fintype_card, ZMod.card, two_mul, pow_add]

private noncomputable def exp_outer {m : ℕ}
    (u v : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Fin m → (ZMod 2))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (Fin m → Fin m → (ZMod 2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun i j => u i * v j

private noncomputable def exp_seed (m : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ((Fin m → (ZMod 2)) × (Fin m → (ZMod 2))) → Equiv.Perm ((Fin m → Fin m → (ZMod 2))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_translations exp_outer

private lemma exp_seed_pi {I : Type} [DecidableEq I] [Fintype I] {q : ℝ} (h : exp_Gap I q) (hq : 0 ≤ q) (n : ℕ)
    (m : ℕ) (hm : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in m = Fintype.card I ^ n)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PI (exp_seed m) (4 * q ^ n * m) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have : Fact (∀ x : (Fin m → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => binDouble _⟩
  have : Fact (∀ x : (Fin m → Fin m → (ZMod 2)), x + x = 0) := ⟨fun x => funext fun _ => funext fun _ => binDouble _⟩
  have hb : exp_Bi (@exp_outer m) := by
    constructor
    · intro u u' v; funext i j; exact add_mul ..
    · intro u v v'; funext i j; exact mul_add ..
  apply exp_translations_pi
  intro d hd x
  let e (i j : Fin m) : (ZMod 2) := if i = j then 1 else 0
  have hx : ∑ i, exp_outer (e i) (x i) = x := by
    funext i j
    simp [Finset.sum_apply, exp_outer, e]
  rw [← hx]
  have hK : (4 : ℝ) * q ^ n * m = 4 * (q * Fintype.card I)^n := by
    rw [mul_pow, hm, Nat.cast_pow, mul_assoc]
  rw [hK]
  exact exp_iter h hq hd n ((Fintype.card_fin _).trans hm) hb e x

private lemma exp_seed_arbitrarily_good {k : ℕ} (s : missing k) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ m : ℕ, N ≤ m ∧ exp_PI (exp_seed m) (ε * m) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let e : Fin k ↪ Fin (k+N+1) := Fin.castLEEmb (by omega)
  obtain ⟨q, hq, q1, h⟩ := exp_gap s e (Fin.last _) (by
    intro i hi
    have he : i.val = k+N := congrArg Fin.val hi
    omega)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < min 1 (ε / 4) by positivity) q1
  obtain ⟨hn, hε'⟩ := lt_min_iff.mp hn
  have nz : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨(k+N+1)^n, le_trans (by omega) (Nat.le_self_pow nz _),
    exp_PI_mono (exp_seed_pi h hq n _ (by simp)) ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hε']) (by positivity)

-- Amplify the permutation estimate, keeping the degree fixed.
private lemma exp_three {X : Type} {d : X → X → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (x y u v : X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in d x y ^ 2 ≤ 3 * (d u x ^ 2 + d v y ^ 2 + d u v ^ 2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h : d x y ≤ d u x + d v y + d u v := by
    linarith only [metric_triangle hd x u y, metric_triangle hd u v y, metric_comm hd x u]
  refine (pow_le_pow_left₀ (metric_nonneg hd ..) h _).trans ?_
  linarith only [sq_nonneg (d u x - d v y), sq_nonneg (d u x - d u v), sq_nonneg (d v y - d u v)]

private lemma exp_perturb {V : Type} [Finite V] [Nonempty V] {X : Type} {d : X → X → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (f g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_total (fun x y => d (f x) (f y)) ≤
    6 * (exp_av fun x => d (g x) (f x) ^ 2) + 3 * exp_total (fun x y => d (g x) (g y)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h := exp_av_mono fun x => exp_av_mono fun y => exp_three hd (f x) (f y) (g x) (g y)
  simp only [exp_av_mul, exp_av_add, exp_av_const] at h
  unfold exp_total
  linarith only [h]

private noncomputable def exp_idle {V A : Type}
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Bool × A → Equiv.Perm V :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun
  | (true, a) => p a
  | (false, _) => .refl _

private noncomputable def exp_concat {V A B : Type}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm V))
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B × A → Equiv.Perm V :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun a => (q a.1).trans (p a.2)

private noncomputable def exp_weight (I : Type) [Finite I] [Nonempty I] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in CAT.Weight I :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in {
  avg := exp_av
  avg_const := exp_av_const
  avg_mono := exp_av_mono
  avg_add := exp_av_add
  avg_const_mul := exp_av_mul
  continuous_avg := exp_continuous_av (fun i => continuous_apply i) }

private noncomputable def exp_C {V : Type} [Finite V] {A : Type} [Finite A] {X : Type} [MetricSpace X]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (f g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun a => exp_av fun x => dist (g (p a x)) (f x) ^ 2

private noncomputable def exp_T {V : Type} [Finite V] {X : Type} [MetricSpace X] (g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_total fun x y => dist (g x) (g y)

private lemma exp_T_le {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A] {X : Type}
    [MetricSpace X]
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed (dist : X → X → ℝ)))
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (f g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_T f ≤ 6 * exp_C p f g + 3 * exp_T g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have u (a) :
      exp_T f ≤ 6 * (exp_av fun x => dist (g (p a x)) (f x) ^ 2) + 3 * exp_T g := by
    refine (exp_perturb h f (g ∘ p a)).trans_eq ?_
    have e : exp_total (fun x y => dist ((g ∘ p a) x) ((g ∘ p a) y)) = exp_T g :=
      exp_av_equiv (p a) fun _ => exp_av_equiv (p a) fun _ => rfl
    rw [e]
    rfl
  have v := exp_le_av u
  rwa [exp_av_add, exp_av_mul, exp_av_const] at v

private lemma exp_smooth {V : Type} [Finite V] {A : Type} [Finite A] [Nonempty A] {B : Type} [Finite B] [Nonempty B]
    {X : Type} [MetricSpace X] [CompleteSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in CAT.CAT0 X)]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm V)) (f g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ g' : V → X, exp_C p g' g + exp_C q f g' ≤ exp_C (exp_concat q p) f g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let g' x := (exp_weight A).bar fun a => g (p a x)
  use g'
  let r x := exp_av fun a => dist (g (p a x)) (g' x) ^ 2
  have v (b) (x) :
      r (q b x) + dist (g' (q b x)) (f x) ^ 2 ≤
      exp_av fun a => dist (g (p a (q b x))) (f x) ^ 2 :=
    (exp_weight A).variance (fun a => g (p a (q b x))) _
  have h := exp_av_mono fun b => exp_av_mono (v b)
  simp only [exp_av_add, exp_av_map _ r, exp_av_const, exp_av_comm (X := V) (Y := A)] at h
  unfold exp_C
  rw [exp_av_comm, exp_av_prod]
  exact h

private lemma exp_idle_edge {V : Type} [Finite V] {A : Type} [Finite A] {X : Type} [MetricSpace X]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (g g' : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_edge p (fun x y => dist (g x) (g y)) ≤ 4 * exp_C (exp_idle p) g' g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h (x y z : X) : dist x y ^ 2 ≤ 2 * (dist y z ^ 2 + dist x z ^ 2) := by
    refine (pow_le_pow_left₀ dist_nonneg (dist_triangle x z y) _).trans ?_
    rw [dist_comm z y]
    linarith only [sq_nonneg (dist x z - dist y z)]
  have v := exp_av_mono fun a => exp_av_mono fun x => h (g x) (g (p a x)) (g' x)
  simp only [exp_av_mul, exp_av_add] at v
  unfold exp_edge exp_C
  rw [exp_av_comm, exp_av_prod, exp_av_bool]
  simp only [exp_idle, Equiv.refl_apply]
  linarith only [v]

private lemma exp_C_nonneg {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A] {X : Type}
    [MetricSpace X] (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (f g : V → X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in 0 ≤ exp_C p f g :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_le_av fun _ => exp_le_av fun _ => sq_nonneg _

private noncomputable def exp_PowerOK {V : Type} [Finite V] {A : Type} [Finite A]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) (K : ℝ) (n : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] [CAT.CAT0 Y],
    Allowed (dist : Y → Y → ℝ) →
    ∀ f g : V → Y, n * exp_T f ≤ (6 * n + 12 * K) * exp_C p f g

private lemma exp_power_step {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A] {B : Type}
    [Finite B] [Nonempty B]
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)}
    {q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm V)} {K : ℝ}
    (hK : 0 ≤ K) (hp : exp_PI p K) {n : ℕ} (ih : exp_PowerOK q K n) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PowerOK (exp_concat q (exp_idle p)) K (n+1) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  intro Y m c cat h f g
  obtain ⟨g',j⟩ := exp_smooth (exp_idle p) q f g
  have pg : exp_T g ≤ K * (4 * exp_C (exp_idle p) g' g) :=
    (hp _ (metric_pull h g)).trans (mul_le_mul_of_nonneg_left (exp_idle_edge ..) hK)
  have j' := mul_le_mul_of_nonneg_left j hK
  have yn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have jn := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (exp_C_nonneg ..)).trans j) yn
  rw [Nat.cast_succ]
  linarith only [pg, j', jn, ih Y h f g', exp_T_le h (exp_concat q (exp_idle p)) f g]

private lemma exp_power {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A]
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)} {K : ℝ}
    (hK : 0 ≤ K) (hp : exp_PI p K) (n : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ (I : Type) (_ : Finite I) (_ : Nonempty I),
      Nat.card I = (2 * Nat.card A) ^ n ∧
      ∃ q : I → Equiv.Perm V, exp_PowerOK q K n :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, by simp, fun _ => .refl _, ?_⟩
    intro Y m c cat h f g
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (exp_C_nonneg ..)
  | succ n ih =>
    obtain ⟨I, _, _, card, q, hq⟩ := ih
    refine ⟨_, _, inferInstance, ?_, _, exp_power_step hK hp hq⟩
    have : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [Nat.card_prod, Nat.card_prod, card, this, pow_succ]

private lemma exp_PI_amplify {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A] {B : Type}
    [Finite B] [Nonempty B]
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)} {n : ℕ}
    (hn : 0 < n) (hp : exp_PI p n)
    (card : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in (2 * Nat.card A)^n ∣ Nat.card B)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ q : B → Equiv.Perm V, exp_PI q 18 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  have h : (0 : ℝ) < n := by positivity
  obtain ⟨I, _, _, c, q, hq⟩ := exp_power h.le hp n
  refine exp_PI_repeat_degree (g := q) ?_ (by rwa [c])
  intro d hd
  obtain ⟨Y, _, _, _, hY, f, e⟩ := metric_realize hd
  have eg : exp_C q f f = exp_edge q d := by
    unfold exp_C exp_edge
    rw [exp_av_comm]
    refine exp_av_congr fun x => exp_av_congr fun a => ?_
    rw [dist_comm, e]
  have u := hq Y hY f f
  rw [eg, exp_T, show (fun x y => dist (f x) (f y)) = d from funext fun _ => funext (e _)] at u
  exact le_of_mul_le_mul_left (u.trans_eq (by ring)) h

private noncomputable def exp_jump {V A : Type}
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Equiv.Perm (V × A) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in {
  toFun x := (p x.2 x.1, x.2)
  invFun x := ((p x.2).symm x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp }

private noncomputable def exp_replace {V A B : Type}
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm A)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Bool × B → Equiv.Perm (V × A) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in fun
  | (true, b) => Equiv.prodCongr (.refl _) (q b)
  | (false, _) => exp_jump p

private noncomputable def exp_outerEdge {V : Type} [Finite V] {A : Type} [Finite A]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (d : V × A → V × A → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun x => d x (exp_jump p x) ^ 2

private noncomputable def exp_innerEdge {V : Type} [Finite V] {A : Type} [Finite A] {B : Type} [Finite B]
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm A))
    (d : V × A → V × A → ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun v => exp_edge q (fun a b => d (v,a) (v,b))

private lemma exp_edge_replace {V : Type} [Finite V] {A : Type} [Finite A] {B : Type} [Finite B] [Nonempty B]
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm A)) (d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_edge (exp_replace p q) d = (exp_innerEdge q d + exp_outerEdge p d) / 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  unfold exp_edge
  rw [exp_av_comm, exp_av_prod, exp_av_bool]
  simp only [exp_replace, exp_av_const]
  rw [exp_av_comm, exp_av_prod]
  rfl

private noncomputable def exp_dev {V : Type} [Finite V] {A : Type} [Finite A] (d : V × A → V × A → ℝ) (r : V → V × A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_av fun x => d (r x.1) x ^ 2

private lemma exp_repr_exists {V : Type} [Finite V] {A : Type} [Finite A] [Nonempty A] {B : Type} [Finite B]
    {q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm A)}
    {d : V × A → V × A → ℝ} {J : ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (hq : exp_PI q J) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ r, exp_dev d r ≤ J * exp_innerEdge q d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let D v (a b : A) := d (v,a) (v,b)
  choose a ha using fun v => exp_av_exists (fun a => exp_av fun b => D v a b ^ 2)
  refine ⟨fun v => (v, a v), ?_⟩
  rw [exp_dev, exp_av_prod, exp_innerEdge, ← exp_av_mul]
  exact exp_av_mono fun v => (ha v).trans (hq (D v) (metric_pull hd _))

private lemma exp_repr_edge {V : Type} [Finite V] {A : Type} [Finite A] {d : V × A → V × A → ℝ}
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V))
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in Allowed d)) (r : V → V × A) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_edge p (fun x y => d (r x) (r y)) ≤ 6 * exp_dev d r + 3 * exp_outerEdge p d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  let f (x : V × A) := r x.1
  let j := exp_jump p
  have h (x) :
      d (f x) (f (j x)) ^ 2 ≤
        3 * (d (f x) x ^ 2 + d (f (j x)) (j x) ^ 2 + d x (j x) ^ 2) := by
    rw [metric_comm hd (f x) x, metric_comm hd (f (j x)) (j x)]
    exact exp_three hd ..
  have u := exp_av_mono h
  rw [exp_av_mul, exp_av_add, exp_av_add, exp_av_map j (fun x => d (f x) x ^ 2), exp_av_prod] at u
  refine u.trans_eq ?_
  change 3 * (exp_dev d r + exp_dev d r + exp_outerEdge p d) = _
  ring

private lemma exp_PI_replacement {V : Type} [Finite V] [Nonempty V] {A : Type} [Finite A] [Nonempty A] {B : Type}
    [Finite B] [Nonempty B]
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in A → Equiv.Perm V)}
    {q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in B → Equiv.Perm A)} {J : ℝ}
    (hp : exp_PI p 18) (hq : exp_PI q J) (hJ : 1 ≤ J) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in exp_PI (exp_replace p q) (660 * J) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  intro d hd
  obtain ⟨r, hr⟩ := exp_repr_exists hd hq
  have ht : exp_total d ≤ 6 * exp_dev d r + 3 * exp_total (fun x y => d (r x) (r y)) := by
    refine (exp_perturb hd id (fun x => r x.1)).trans_eq ?_
    congr 2
    simp only [exp_total, exp_av_prod (X := V) (Y := A), exp_av_const]
  rw [exp_edge_replace]
  have ho : 0 ≤ exp_outerEdge p d := exp_le_av fun _ => sq_nonneg _
  linarith only [hp _ (metric_pull hd r), exp_repr_edge p hd r, hr, ht,
    ho, mul_le_mul_of_nonneg_right hJ ho]

private lemma exp_bootstrap {m n : ℕ} {J : ℝ} (hn : 0 < n) (card : (2*m+2)*n ≤ m*m) (good : exp_PI (exp_seed m) J)
    (pos : 1 ≤ J) (save : 660 * J ≤ n) (t : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ g : Bool × ((Fin m → (ZMod 2)) × (Fin m → (ZMod 2))) → Equiv.Perm (Fin (2^(m*m*t))), exp_PI g n :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  induction t with
  | zero =>
    rw [mul_zero, pow_zero]
    exact ⟨fun _ => .refl _, exp_pi_trivial _ _⟩
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih
    have div : (2 * Nat.card (Bool × ((Fin m → (ZMod 2)) × (Fin m → (ZMod 2))))) ^ n ∣ Nat.card ((Fin m → Fin m → (ZMod 2))) := by
      have b : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
      rw [Nat.card_prod, b, exp_card_label, exp_card_vtx,
        show 2 * (2 * 2^(2*m)) = (2:ℕ)^(2*m+2) by ring, ← pow_mul]
      exact pow_dvd_pow _ card
    obtain ⟨q,hq⟩ := exp_PI_amplify hn hg div
    refine exp_PI_rename (exp_PI_mono (exp_PI_replacement hq good pos) save) ?_
    rw [Nat.card_prod, exp_card_vtx, Nat.card_fin, Nat.card_fin, Nat.mul_succ, pow_add]

private lemma exp_expansions {k : ℕ} (h : missing k) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in ∃ (K : ℝ) (c : ℕ), 0 < K ∧ 0 < c ∧
      ∀ n : ℕ, ∃ m ≥ n, ∃ g : Fin c → Equiv.Perm (Fin (2^m)), ∀ d, Allowed d →
        (∑ u, ∑ v, d u v ^ 2) ≤ K * (2:ℝ)^m * ∑ i, ∑ u, d u (g i u) ^ 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Finset in by
  obtain ⟨m, hm, good⟩ := exp_seed_arbitrarily_good h 4000
    (show (0:ℝ) < 1/4000 by norm_num)
  let n := m / 4
  have hn : 0 < n := by dsimp [n]; omega
  have upper : 4*n ≤ m := by dsimp [n]; omega
  have lower : m ≤ 5*n := by dsimp [n]; omega
  have card : (2*m+2)*n ≤ m*m := by
    calc
      _ ≤ (m*4)*n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ upper
  have hr : (4000 : ℝ) ≤ m := by exact_mod_cast hm
  have lr : (m : ℝ) ≤ 5*n := by exact_mod_cast lower
  let c := Nat.card (Bool × ((Fin m → (ZMod 2)) × (Fin m → (ZMod 2))))
  have cp : 0 < c := Nat.card_pos
  have : NeZero c := ⟨cp.ne'⟩
  refine ⟨n, c, by positivity, cp, fun t => ?_⟩
  obtain ⟨g,hg⟩ := exp_bootstrap hn card good (by linarith only [hr])
    (by linarith only [lr,hr]) t
  obtain ⟨q,hq⟩ := exp_PI_repeat_degree hg (B := Fin c) (by rw [Nat.card_fin])
  have mt : t ≤ m*m*t := by
    have mp : 0 < m := by omega
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos mp mp)
  refine ⟨_, mt, q, fun d hd => ?_⟩
  simpa only [Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat] using exp_PI_sums hq (by positivity) d hd

-- Supply regular ports from the permutation estimate.
private noncomputable def port_Good (m : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Motif)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∀ d, Allowed d → m.GoodFor d

private lemma port_six (m : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Six)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in port_Good m.motif :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  change ∀ d : m.Point → m.Point → ℝ, Allowed d → m.motif.GoodFor d
  intro d h
  apply m.good d (metric_self h) (metric_comm h)
  intro j
  obtain ⟨X,_,_,_,_,f,hf⟩ := metric_realize h
  have h := CAT.six_point (f m.A) (f m.B) (f (m.C j)) (f (m.D j))
    (f (m.middle false j)) (f (m.middle true j))
  simp only [hf] at h
  exact h

private lemma port_repair {V : Type} [Fintype V]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Equiv.Perm V)) (x : V)
    (hx : g x ≠ x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∃ h : Equiv.Perm V, (∀ u, h u ≠ u) ∧ (∀ u, g u ≠ u → u ≠ x → h u = g u) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  let F : Set V := {u | g u = u} ∪ {x}
  obtain ⟨c,hc,hs⟩ := F.to_countable.exists_cycleOn
  refine ⟨c.trans g, ?_, ?_⟩
  · intro u h
    change g (c u) = u at h
    by_cases hu : g u = u
    · have ux : u ≠ x := by rintro rfl; contradiction
      have hF : u ∈ F := .inl hu
      exact hc.apply_ne ⟨u,hF,x,.inr rfl,ux⟩ hF
        (g.injective (h.trans hu.symm))
    have hcu : c u ≠ u := by intro e; rw [e] at h; contradiction
    have hcu' : g (c u) ≠ c u := by rwa [h,ne_comm]
    have hF : u ∈ F := hs hcu
    have ux : u = x := Or.resolve_left hF hu
    have vx : c u = x := Or.resolve_left (hc.apply_mem_iff.mpr hF) hcu'
    exact hcu (vx.trans ux.symm)
  · intro u hu ux
    have he : c u = u := by
      by_contra e
      exact ux (Or.resolve_left (hs e) hu)
    exact congrArg g he

private lemma port_cover {V : Type} [Fintype V]
    (g r : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Equiv.Perm V))
    (hr : ∀ u, r u ≠ u) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∃ h : Bool → Equiv.Perm V, (∀ b u, h b u ≠ u) ∧
      ∀ u, g u ≠ u → h false u = g u ∨ h true u = g u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  by_cases hn : ∃ x, g x ≠ x
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h,hd,hk⟩ := port_repair g x hx
    obtain ⟨h',hd',hk'⟩ := port_repair g (g x) (g.injective.ne hx)
    refine ⟨fun b => if b then h' else h, ?_, ?_⟩
    · rintro (_|_)
      · exact hd
      · exact hd'
    · intro u hu
      by_cases ux : u = x
      · subst u
        exact .inr (hk' x hx hx.symm)
      · exact .inl (hk u hu ux)
  · exact ⟨fun _ => r, fun _ => hr, fun u hu => (hn ⟨u,hu⟩).elim⟩

private lemma port_augment {V : Type} [Fintype V] [Nontrivial V] {I : Type} [Fintype I]
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in I → Equiv.Perm V)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∃ e : Option (I × Bool) → Equiv.Perm V,
      (∀ i u, e i u ≠ u) ∧
      (∀ f : V → Bool, (∀ i u, f u = f (e i u)) → ∀ x y, f x = f y) ∧
      (∀ d, Allowed d →
        (∑ i, ∑ u, d u (g i u)^2) ≤
        (∑ i, ∑ u, d u (e i u)^2)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  obtain ⟨r,hc,-⟩ := (Set.univ : Set V).to_countable.exists_cycleOn
  have hr (u) : r u ≠ u := hc.apply_ne Set.nontrivial_univ (Set.mem_univ u)
  choose h hd hk using fun i => port_cover (g i) r hr
  refine ⟨fun i => i.elim r (fun j => h j.1 j.2), ?_, ?_, ?_⟩
  · rintro (_|⟨i,b⟩)
    · exact hr
    · exact hd i b
  · intro f hf x y
    obtain ⟨n,rfl⟩ := hc.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ y)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      exact ih.trans (hf none _)
  · intro d hd
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    refine le_trans ?_ (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    change _ ≤ d u (h i true u)^2 + d u (h i false u)^2
    by_cases hu : g i u = u
    · rw [hu, metric_self hd]
      norm_num
      positivity
    rcases hk i u hu with hh|hh
    · rw [hh]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [hh]
      exact le_add_of_nonneg_right (sq_nonneg _)

private lemma port_port_good
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Port))
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∀ d, Allowed d →
      (∑ u, ∑ v, d u v ^ 2) ≤
        p.K * (2:ℝ)^p.m * ∑ i, ∑ u, d u (p.edge i u)^2)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in port_Good p.motif :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  intro d hd
  change (∑ t : p.Dem, 1 * d t.2.1 t.2.2 ^ 2) ≤
    (2 * p.K * p.deg) * (∑ e : p.Edge, d e.2 (p.edge e.1 e.2)^2)
  simp only [Fintype.sum_prod_type, one_mul, Fintype.sum_bool, Port.deg, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← two_mul, mul_assoc 2, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (h d hd) zero_le_two

private lemma port_port_family {k : ℕ} (step : missing k) (minimum : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in ∃ (i : ℕ) (ρ : ℝ), minimum ≤ i ∧ 0 < ρ ∧
      ∀ N : ℕ, ∃ p : Port, N ≤ p.m ∧ p.d = 2^i ∧
        2 * (4*p.K+3) * p.d = ρ ∧ port_Good p.motif :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  obtain ⟨K,c,hK,-,h⟩ := exp_expansions step
  let C := Option (Fin c × Bool)
  let i := max minimum (Fintype.card (Option C))
  have slots : Fintype.card (Option C) ≤ 2^i :=
    (le_max_right ..).trans Nat.lt_two_pow_self.le
  refine ⟨i,2 * (4*K+3) * (2^i:ℕ),le_max_left ..,by positivity,?_⟩
  obtain ⟨pad⟩ := Padding.exists_of_card slots
  intro N
  obtain ⟨m,hm,g,hg⟩ := h (N+1)
  have hh : 1 < 2^m := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have : Nontrivial (Fin (2^m)) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hh)
  obtain ⟨e,hd,hc,he⟩ := port_augment g
  let p : Port := {
    m := m
    K := K
    pos := hK
    d := 2^i
    C := C
    edge := e
    derange := hd
    connected := hc
    pad := pad
  }
  refine ⟨p,Nat.le_of_succ_le hm,rfl,rfl,port_port_good p (fun d h => ?_)⟩
  exact (hg d h).trans (mul_le_mul_of_nonneg_left (he d h) (by positivity))

private lemma port_port_regular
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Port))
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in port_Good p.motif)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Regular port_Good p.deg p.d (2 * (4*p.K+3) * p.d) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  obtain ⟨C,hC⟩ := port_reads p
  let T := C + p.d + p.m + 1
  have cle : C ≤ T := by unfold T; omega
  have dle : p.d ≤ T := by unfold T; omega
  have mle : p.m ≤ T := by unfold T; omega
  refine ⟨p.motif,p.price,T,h,?_⟩
  intro b hb q S hd hh hs hn
  obtain ⟨f⟩ := p.build_exists S hd (mle.trans hh)
  have fit : FitsFrame T p.d f.frame := by
    constructor
    · rfl
    · change f.plane.t ≤ S.h
      have := f.high; omega
    · change S.h ≤ f.plane.t + T
      have := f.high; omega
    · exact f.arcs.trans (Nat.mul_le_mul_right _ dle)
    · change 1 ≤ T; unfold T; omega
  exact ⟨f.frame,fit,f.factor.le,f.layout,f.pays,
    (hC b (cle.trans hb) S hs hn f).mono (b.tier_mono cle)⟩

private lemma port_shrink_regular (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Shrink)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in Regular port_Good p.d p.d' Six.factor :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  obtain ⟨C,hC⟩ := shrink_reads p
  let T := C + p.six.ratio + p.d + p.cost
  have cle : C ≤ T := by unfold T; omega
  have rle : p.six.ratio ≤ T := by unfold T; omega
  have dle : p.d ≤ T := by unfold T; omega
  have mle : p.cost ≤ T := by unfold T; omega
  refine ⟨p.six.motif,Six.price,T,port_six _,?_⟩
  intro b hb q S hd hh hs hn
  obtain ⟨f⟩ := p.build_exists S hd (mle.trans hh)
  have fit : FitsFrame T p.d' f.frame := by
    constructor
    · rfl
    · change f.plane.t ≤ S.h
      have := f.high; omega
    · change S.h ≤ f.plane.t + T
      have := f.high; omega
    · exact f.arcs.le.trans (Nat.mul_le_mul_right _ rle)
    · exact dle
  exact ⟨f.frame,fit,f.factor.le,f.layout,f.pays,
    (hC b (cle.trans hb) S hs hn f).mono (b.tier_mono cle)⟩

private lemma port_shrink :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in HasShrink port_Good :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  refine ⟨Six.factor,Six.factor_pos,Six.factor_lt,fun i _ => ⟨Shrink.threshold i, ?_⟩⟩
  intro j hj
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact port_shrink_regular ⟨i,r⟩

private lemma port_ports {k : ℕ} (step : missing k) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in HasPorts port_Good :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Shuffle in by
  intro minimum
  obtain ⟨i,ρ,h₁,h₂,h⟩ := port_port_family step minimum
  refine ⟨i,ρ,h₁,h₂,?_⟩
  intro N
  obtain ⟨p,hN,hd,rfl,hg⟩ := h N
  refine ⟨p.m,hN,?_⟩
  rw [← hd]
  exact port_port_regular p hg

-- Build one compression round at arbitrary precision.
private lemma script_Supported_books
    {m : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Motif)}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Supported m)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ∃ D : ℕ, ∀ᶠ R in atTop, ∀ᶠ M in atTop, ∃ k : Book m, k.Ok D R M :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  classical
  obtain ⟨D,hD⟩ := (MomentImpl.energy_templates m.dem m.sup m.connected m.p_pos
    m.J_pos.le m.slack h).exists
  refine ⟨D, hD.mono fun _ h => h.mono fun _ g => ?_⟩
  choose t ht using g
  exact ⟨⟨t⟩,ht⟩

private lemma script_supported_point :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Supported Motif.point :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  intro d hd
  have : Subsingleton Motif.point.P := show Subsingleton Unit from inferInstance
  have zero (x y : Motif.point.P) : d x y = 0 := by rw [Subsingleton.elim x y, metric_self hd]
  simp [Motif.GoodFor, zero]

private lemma script_Regular_rule {d d' : ℕ} {ρ : ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Regular Supported d d' ρ))
    (hr : 0 < ρ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ∃ L : ℝ, 1 ≤ L ∧ ∀ u v : Checkpoint, u.d = d → v.d = d' →
      ρ * u.y + L * u.t < v.y → v.r = L * u.r → L * u.t ≤ v.t →
        Nonempty (Rule u v) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  obtain ⟨m,p,C,supp,info⟩ := h
  obtain ⟨D,books⟩ := script_Supported_books supp
  obtain ⟨K,cap⟩ := Bid.cap_exists m p C D
  refine ⟨K^20, one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans cap.two),
    fun u v ud vd hv rad ht => ?_⟩
  subst d d'
  obtain ⟨B,Bpos,Ble⟩ : ∃ B : ℕ, 1 ≤ B ∧ ρ*u.y + K^20*(u.r/B + u.t) ≤ v.y := by
    obtain ⟨B,hB⟩ := exists_nat_gt (max 0 (K^20*u.r / (v.y-(ρ*u.y+K^20*u.t))))
    obtain ⟨Bp,Bq⟩ := max_lt_iff.mp hB
    refine ⟨B, Nat.succ_le_of_lt (by exact_mod_cast Bp), ?_⟩
    rw [div_lt_iff₀ (sub_pos.mpr hv), mul_comm (B:ℝ), ← div_lt_iff₀ Bp, mul_div_assoc] at Bq
    linarith only [Bq]
  refine ⟨⟨m,C,D,B,Bpos,books,?_⟩⟩
  intro q S b Ω P Z a n X R M k hC hd hh hs gn _ _ room ok hold _
  obtain ⟨f,fit,factor,lay,pay,read⟩ := info b hC q S hd hh hs gn
  obtain ⟨g⟩ := gn
  refine ⟨f,.none S,fit,.none ..,⟨g,⟨lay g⟩⟩,fun ω => lay (n ω).g,?_,?_⟩
  · exact ((Reads.wired (fun ω => request (.none S) (n ω)) Wired.id.fst).trans
      (read.pull (fun ω => (n ω).g))).mono (by simp)
  · intro ω j t ht'
    constructor
    · exact ((j.bid t).stress_energy cap ok (pay _) fit.arcs (hold ω) room Bpos
        hr factor ht').trans (mul_le_mul_of_nonneg_right Ble (sq_nonneg _))
    · rw [rad]
      exact ((j.bid t).stress_tail cap ok (pay _) fit.arcs (hold ω) room Bpos).trans
        (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

private lemma script_point_out {q : ℕ}
    {S : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Shape q)}
    {P Z : Type}
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Frame Motif.point S)}
    {a : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ISA S.Slot Z)}
    {k : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Book Motif.point)}
    (b : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Bid f P a k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in b.outWidth = b.r.direct b.n.w :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  funext e
  rw [Bid.outWidth,Routing.width]
  rw [Finset.sum_eq_zero, add_zero]
  rintro ⟨⟨z,_⟩,_⟩
  exact Empty.elim z

private lemma script_Repack_rule {d d' : ℕ} {A t : ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Repack d d' A t))
    (hA : 0 < A) (ht : 0 < t) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ∃ (r : ℝ) (hr : 1 ≤ r), Nonempty (Rule (Checkpoint.base d) ⟨d',A,t,r,hA,ht,hr⟩) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  obtain ⟨C,info⟩ := h
  obtain ⟨D,books⟩ := script_Supported_books script_supported_point
  refine ⟨max 1 C, le_max_left .., ⟨⟨Motif.point,C,D,1,le_rfl,books,?_⟩⟩⟩
  intro q S b Ω P Z a n X R M k hC hd hh hs gn xp xs _ _ hold width
  obtain ⟨f,p,fit,pfit,lay,pack,read⟩ := info b hC q S hd hh hs gn X xp xs
  obtain ⟨g⟩ := gn
  let i (ω : Ω) : ToPack S X b := ⟨(n ω).g,(n ω).w,
    by simpa [Checkpoint.base] using (hold ω).energy, width ω⟩
  refine ⟨f,p,fit,pfit,⟨g,⟨lay (.dummy X b g)⟩⟩,fun ω => lay (i ω),read.pull i,?_⟩
  intro ω j t _
  rw [script_point_out]
  obtain ⟨en,ta⟩ := pack (i ω) (j.bid t).pick
  exact ⟨en, (Checkpoint.tail_mono _ _
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) X.cast_nonneg) (Nat.cast_nonneg _))).trans ta⟩

private noncomputable def script_Viable (dest d : ℕ) (y : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ∃ (hy : 0 < y) (t : ℝ) (ht : 0 < t), ∀ (r : ℝ) (hr : 1 ≤ r),
    ∃ v, v.Goal dest ∧ Nonempty (Script ⟨d,y,t,r,hy,ht,hr⟩ v)

private lemma script_viable_end (d : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in script_Viable d d (1/4) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ⟨by norm_num,1,one_pos,fun _ _ => ⟨_,⟨rfl,le_rfl⟩,⟨.nil _⟩⟩⟩

private lemma script_viable_hop {d d' : ℕ} {ρ : ℝ} {dest : ℕ} {y z : ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in Regular Supported d d' ρ))
    (hr : 0 < ρ) (hy : 0 < y) (hz : ρ*y < z) (next : script_Viable dest d' z) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in script_Viable dest d y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  obtain ⟨L,L1,hrule⟩ := script_Regular_rule h hr
  have Lp : 0 < L := zero_lt_one.trans_le L1
  obtain ⟨zp,s,sp,ns⟩ := next
  obtain ⟨t,tp,ht⟩ := exists_between
    (lt_min (div_pos (sub_pos.mpr hz) Lp) (div_pos sp Lp))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  rw [lt_div_iff₀' Lp] at ht₁ ht₂
  refine ⟨hy,t,tp, fun r r1 => ?_⟩
  obtain ⟨v,hv,⟨sv⟩⟩ := ns (L*r) (one_le_mul_of_one_le_of_one_le L1 r1)
  refine ⟨v,hv,⟨.cons (Classical.choice (hrule _ _ rfl rfl ?_ rfl ht₂.le)) sv⟩⟩
  change ρ*y + L*t < z
  linarith only [ht₁]

private lemma script_viable_all {dest : ℕ} {P : ℝ} (p : 0 < P)
    (ports : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in ∀ N : ℕ, ∃ j, N ≤ j ∧ Regular Supported (2^j) dest P))
    (shrink : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in HasShrink Supported))
    {i : ℕ} (hi : 1 ≤ i) {y : ℝ} (hy : 0 < y) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in script_Viable dest (2^i) y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  obtain ⟨ρ,rp,r1,shrink⟩ := shrink
  obtain ⟨σ,rs,s1⟩ := exists_between r1
  have sp := rp.trans rs
  suffices many : ∀ n : ℕ, ∀ i, 1 ≤ i → ∀ y : ℝ, 0 < y →
      P * (σ^(n+1) * y) < 1/4 → script_Viable dest (2^i) y by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < 1/4/P/y/σ by positivity) s1
    rw [lt_div_iff₀ sp, lt_div_iff₀ hy, lt_div_iff₀' p, ← pow_succ] at hn
    exact many n i hi y hy hn
  intro n
  induction n with
  | zero =>
    intro i hi y hy h
    obtain ⟨N,hN⟩ := shrink i hi
    obtain ⟨j,hj,jp⟩ := ports N
    simp only [zero_add, pow_one] at h
    exact script_viable_hop (hN j hj) rp hy (mul_lt_mul_of_pos_right rs hy)
      (script_viable_hop jp p (mul_pos sp hy) h (script_viable_end _))
  | succ n ih =>
    intro i hi y hy h
    obtain ⟨N,hN⟩ := shrink i hi
    rw [pow_succ, mul_assoc _ σ] at h
    exact script_viable_hop (hN (max 1 N) (le_max_right ..)) rp hy (mul_lt_mul_of_pos_right rs hy)
      (ih (max 1 N) (le_max_left ..) _ (mul_pos sp hy) h)

private lemma script_round_exists
    (shrink : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in HasShrink Supported))
    (ports : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in HasPorts Supported))
    (packs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in HasRepacks)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in RoundExists :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress _root_.Filter Filter in open scoped Classical in by
  obtain ⟨i,P,hi,p,out⟩ := ports 3
  obtain ⟨j,A,hj,ha,pack⟩ := packs i (by omega)
  obtain ⟨_,t,ht,plan⟩ := script_viable_all p out shrink hj ha
  obtain ⟨r,hr,⟨first⟩⟩ := script_Repack_rule (pack t ht) ha ht
  obtain ⟨v,hv,⟨s⟩⟩ := plan r hr
  exact ⟨2^i,Nat.pow_le_pow_right (show 2 > 0 by decide) hi,v,hv,⟨.cons first s⟩⟩

-- Choose the noncatalytic scales at a separately specified positive width.
private noncomputable def clock_Pace (τ : ℕ) (a : ℚ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in 0 < a ∧ a < 1 / 100000 ∧ (τ:ℚ)^2 * a ≤ 1/10000000

private lemma clock_pace {τ : ℕ} (h : 16 ≤ τ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∃ a, clock_Pace τ a :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  have t : 16 ≤ (τ:ℚ) := by exact_mod_cast h
  have u : 0 < (τ:ℚ)^2 := by positivity
  refine ⟨1/10000000/τ^2,by positivity,(div_lt_iff₀ u).mpr ?_, (le_div_iff₀' u).mp le_rfl⟩
  nlinarith

private noncomputable def clock_high
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in hpow p.n 100

private noncomputable def clock_span
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in 2^((length p).log2 / 128)

private noncomputable def clock_space
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in Params))
    (i : ℕ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in clock_high p ^ i * clock_span p ^ (i/128)

private lemma clock_board {k s c : ℕ} {a : ℚ} (ha : 0 < a ∧ a < 1 / 100000) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∀ᶠ n in large,
      let p := Params.mk k a s c n
      ∃ b : Board, b.H = clock_high p ∧ b.W = clock_space p :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  abegin n =>
    intro p
    exact ⟨Board.ofDiv (clock_high p) 128 (clock_span p)
      (by grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]) le_rfl (by grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]) (by rw [show 16511/128 = 128 by rfl, show (16511 : ℕ) = 128*128+127 by decide, pow_add, pow_mul]; grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]), Board.ofDiv_H .., rfl⟩

private lemma clock_slow {k τ s c : ℕ} {a : ℚ} (ha : clock_Pace τ a) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∀ᶠ n in large,
      let p := Params.mk k a s c n
      growth p τ (τ * rounds p) ≤ peak p ∧
      τ * (τ * rounds p) ≤ p.rHi :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  obtain ⟨ap,_,tiny⟩ := ha
  have : 0 < -640 * (τ:ℚ) * τ * a + 9/10000 := by linarith
  have : 0 < -20 * (τ:ℚ) * τ * a + 1/25 := by linarith
  change Filter.Eventually _ _
  abegin n =>
    intro p
    constructor
    · unfold growth boost
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _)).trans ?_
      rw [←pow_mul,←pow_mul]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]
    · grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]

private lemma clock_room {k s c : ℕ} {a : ℚ} (ha : 0 < a ∧ a < 1/100000) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∀ᶠ n in large,
      let p := Params.mk k a s c n
      ∀ b : Board, b.H = clock_high p → b.W = clock_space p → PlateRoom p b :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  abegin n =>
    intro p b hh ww
    constructor
    · rw [Nat.card_eq_fintype_card,Binary.card,Board.K,ww,clock_space,show 128/128 = 1 by rfl]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]
    · rw [Nat.card_fin,hh]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]
    all_goals
      first
      | rw [hh]
      | apply le_trans _ (b.mono (show 128 ≤ 16511 by decide))
        rw [ww,clock_space,show 128/128 = 1 by rfl]
    all_goals grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]

private lemma clock_wall {k τ s c R M : ℕ} {a : ℚ} (kpos : 1 ≤ k) (cpos : 1 ≤ c) (ha : clock_Pace τ a) (big : 16 ≤ τ)
    (r : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in Expansion.rate (τ^4) (rate τ (ratio c k s)) τ ≤ R)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∀ᶠ n in large,
      ∃ b, Wall (Params.mk k a s c n) b τ (ratio c k s) R M :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  have ar : 0 < a ∧ a < 1/100000 := ⟨ha.1,ha.2.1⟩
  change Filter.Eventually _ _
  abegin n 48 =>
    let p := Params.mk k a s c n
    obtain ⟨b,hh,ww⟩ : ∃ b : Board, b.H = clock_high p ∧ b.W = clock_space p := by
      abig; exact clock_board ar
    have rooms : ∀ b : Board, b.H = clock_high p → b.W = clock_space p → PlateRoom p b := by
      abig; exact clock_room ar
    obtain ⟨stop,time⟩ :
        growth p τ (τ * rounds p) ≤ peak p ∧ τ * (τ * rounds p) ≤ p.rHi := by
      abig; exact clock_slow ha
    refine ⟨b,?_⟩
    change Wall p _ _ _ _ _
    constructor
    case big => exact big
    case rate_ok => exact r
    case stop => exact stop
    case high => exact time
    case tick_lo =>
      unfold base tick Params.E
      exact (Nat.div_le_self ..).trans
        ((Nat.le_mul_of_pos_left _ kpos).trans (Nat.le_mul_of_pos_left _ cpos))
    case tick_hi =>
      change c * (k * (p.T * p.P)) ≤ _
      rw [ratio,mul_assoc,mul_assoc,base,Nat.mul_div_cancel' (by grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost])]
    case finalCost =>
      unfold base
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (by decide : 10 ≤ 30) _))).trans (Nat.mul_div_le ..)
    case room => exact rooms b hh ww
    case planner =>
      rw [toll,Board.tier,hh,Board.L,ww,clock_space,show 16511/128 = 128 by rfl, show (16511 : ℕ) = 128*128+127 by decide, pow_add, pow_mul, show (10000 : ℕ) = 100*100 by decide, pow_mul]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]
    case board_rows =>
      rw [Board.M,ww,clock_space,show 16384/128 = 128 by rfl, show (16384 : ℕ) = 128*128 by decide, pow_mul]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]
    all_goals
      try rw [hh]
      grow [clock_high,clock_span,clock_space,length,rounds,growth,seed,peak,base,vault,radius,tick,trim,memBits,Params.portCount,Params.statMax,Params.headerBits,Params.wordMax,Params.compressCost]

private lemma clock_conclude {k : ℕ} {N : ℕ} (step : missing N) (positive : 0 < k) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in ∃ a : ℚ, 0 < a ∧ a < 1/100000 ∧
    ∀ s c : ℕ, 1 ≤ c → ∀ᶠ n in large, (Params.mk k a s c n).Noncat :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Compress Clock Filter in open scoped Classical in by
  obtain ⟨d,eight,u,goal,⟨m⟩⟩ :=
    script_round_exists port_shrink (port_ports step) hasRepacks
  obtain ⟨τ,hτ,big,small,short⟩ :=
    (m.eventually_ready.and ((eventually_ge_atTop 16).and
      ((eventually_ge_atTop d).and (eventually_ge_atTop m.length)))).exists
  obtain ⟨a,ha⟩ := clock_pace big
  refine ⟨a,ha.1,ha.2.1,fun s c pos => ?_⟩
  obtain ⟨R,hR,le⟩ := (hτ.and (eventually_ge_atTop
    (Expansion.rate (τ^4) (rate τ (ratio c k s)) τ))).exists
  obtain ⟨M,ready⟩ := hR.exists
  filter_upwards [clock_wall (M:=M) positive pos ha big le] with n wn
  obtain ⟨b,w⟩ := wn
  exact Init.noncat w eight small m short ready goal

-- Two parallel isometries have a common perpendicular displacement.
private noncomputable def axis_Straight {k : ℕ} {X : Type} [MetricSpace X]
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in ∀ x y, dist (f x) (f y) = euclid x y

private lemma axis_Straight_blend {k : ℕ} {X : Type} [MetricSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in CAT0 X)]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)} (hf : axis_Straight f)
    {t} (ht : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in t ∈ Set.Icc (0:ℝ) 1)) (x y) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in f ((1-t) • x + t • y) = mix t (f x) (f y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane.mix_of_dist (fun x y => (hf x y).le) (hf ..) ht

private lemma axis_Straight_shift {k : ℕ} {X : Type} [MetricSpace X]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)} (hf : axis_Straight f)
    (z) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in axis_Straight (fun x => f (z+x)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in fun x y => (hf ..).trans (Plane.add_left z x y)

private lemma axis_parallel_eq {k : ℕ} {X : Type} [MetricSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in CAT0 X)]
    {f g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)}
    (hf : axis_Straight f) (hg : axis_Straight g) {C} (h : ∀ x, dist (f x) (g x) ≤ C) (x y) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in dist (f x) (g x) = dist (f y) (g y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in by
  let d z := dist (f z) (g z)
  have b : BddAbove (Set.range d) := ⟨C, by rintro _ ⟨z,rfl⟩; exact h z⟩
  have eq (x) : d x = iSup d := by
    have s : iSup d ≤ 1/2*d x + 1/2*iSup d := by
      apply ciSup_le
      intro z
      let w := z+z-x
      have e : (1-(1/2:ℝ)) • x + (1/2:ℝ) • w = z := by
        ext i; simp [w]; ring
      unfold d
      rw [← e, axis_Straight_blend hf in_half, axis_Straight_blend hg in_half]
      apply (dist_mix_mix_le in_half ..).trans
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup b w) (by norm_num))
    linarith only [s,le_ciSup b x]
  exact (eq x).trans (eq y).symm

private lemma axis_parallel_translate {k : ℕ} {X : Type} [MetricSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in CAT0 X)]
    {f g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)}
    (hf : axis_Straight f) (hg : axis_Straight g) (h : ∀ x, dist (f x) (g x) ≤ 1) (x y) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in dist (f x) (g y) = dist (f 0) (g (-x + y)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in by
  let z := -x + y
  have bd (w) : dist (f w) (g (z+w)) ≤ 1 + euclid 0 z := by
    apply (dist_triangle _ (g w) _).trans
    refine add_le_add (h w) (le_of_eq ?_)
    rw [hg,add_comm z w]
    simpa using Plane.add_left w 0 z
  simpa [show z+x = y by dsimp [z]; abel] using axis_parallel_eq hf (axis_Straight_shift hg z) bd x 0

private lemma axis_projection {k : ℕ} {X : Type} [MetricSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in CAT0 X)] [CompleteSpace X]
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)} (hg : axis_Straight g)
    (p : X) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in ∃ z, ∀ x, dist p (g z)^2 + euclid z x ^ 2 ≤ dist p (g x)^2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in by
  have convex : MixClosed (Set.range g) := by
    constructor
    rintro t ht _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_, axis_Straight_blend hg ht x y⟩
  have e : Isometry (g ∘ Plane.emb.symm) :=
    isometry_iff_dist_eq.mpr fun x y => (hg ..).trans (Plane.symm_dist ..)
  have closed : IsClosed (Set.range g) := by
    simpa [Set.range_comp] using e.isClosedEmbedding.isClosed_range
  obtain ⟨_,⟨z,rfl⟩,h⟩ := convex.exists_project closed (Set.range_nonempty _) p
  exact ⟨z,fun x => by rw [← hg]; exact h _ ⟨x,rfl⟩⟩

private lemma axis_parallel_layers {k : ℕ} {X : Type} [MetricSpace X]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in CAT0 X)] [CompleteSpace X]
    {f g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k → X)}
    (hf : axis_Straight f) (hg : axis_Straight g) (h : ∀ x, dist (f x) (g x) ≤ 1) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in ∃ z, ∀ x y, dist (f x) (g (z+y)) ^ 2 = dist (f 0) (g z)^2 + euclid x y ^ 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in by
  obtain ⟨z,hz⟩ := axis_projection hg (f 0)
  have ge x y : dist (f 0) (g z)^2 + euclid x y ^ 2 ≤ dist (f x) (g (z+y)) ^ 2 := by
    rw [axis_parallel_translate hf hg h x (z+y)]
    have e := Plane.add_left (-x + z) x y
    rw [show -x+z+x = z from by abel,add_assoc] at e
    rw [← e]
    exact hz _
  have diag x : dist (f x) (g (z+x)) = dist (f 0) (g z) := by
    rw [axis_parallel_translate hf hg h,show -x+(z+x) = z by abel]
  refine ⟨z,fun x y => le_antisymm ?_ (ge x y)⟩
  have q := quad_strong (f x) (f y) (g (z+y)) (g (z+x))
  rw [diag,dist_comm _ (f x),diag,hf,hg,Plane.add_left] at q
  linarith only [q, ge y x,
    sq_nonneg (dist (mid (f x) (g (z+y))) (mid (f y) (g (z+x))))]

-- At a minimizing tuple with a clash, the parallel sheets must intersect.
private noncomputable def rigid (k : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in 0 < k ∧ ∀ {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X] {f g : Plane k → X},
  Allowed (dist : X → X → ℝ) → axis_Straight f → axis_Straight g →
  (∀ x, dist (f x) (g x) ≤ 1) → ∃ z, f 0 = g z

private lemma axis_ray_gap {k : ℕ} [NeZero k]
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in Plane k)) {m : ℝ} (hm : 0 ≤ m) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in ∃ (i : Fin k) (b : Bool), euclid x 0 + k*m ≤ k * euclid x (ray m i b) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open CAT in by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
  have u : euclid x 0 ≤ k*|x i| := by
    rw [← sq_le_sq₀ Plane.nonneg (by positivity),Plane.sq,mul_pow]
    apply le_trans (Finset.sum_le_sum fun j _ => show (x j - (0 : Plane k) j)^2 ≤ |x i|^2 by
      rw [Pi.zero_apply,sub_zero,← sq_abs (x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ _)) _)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hk]) (sq_nonneg _)
  have step (b) (hb : |x i| + m = |x i - ray m i b i|) :
      euclid x 0 + k*m ≤ k * euclid x (ray m i b) := by
    apply (add_le_add u le_rfl).trans
    rw [← mul_add,hb]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_le_sq₀ (abs_nonneg _) Plane.nonneg,sq_abs,Plane.sq]
    exact Finset.single_le_sum (f:=fun j => (x j - ray m i b j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rcases le_total 0 (x i) with hi|hi
  · exact ⟨i,false,step false (by simp [abs_of_nonneg hi,abs_of_nonneg (add_nonneg hi hm)])⟩
  · exact ⟨i,true,step true (by
      simp [abs_of_nonpos hi, abs_of_nonpos (sub_nonpos.mpr (hi.trans hm))]
      ring)⟩

-- Compactness upgrades rigidity to a uniform directional gain.
private noncomputable def axis_center {k : ℕ}
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in d (false,0) (true,0)

private noncomputable def axis_arrow {k : ℕ} (m : ℝ)
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ)))
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Fin k))
    (b : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Bool)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in d (false,0) (true,ray m i b)

private noncomputable def axis_Good {k : ℕ}
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Allowed d ∧ (∀ b x y, d (b,x) (b,y) ≤ euclid x y) ∧ axis_center d ≤ 1

private noncomputable def axis_IdealOn {k : ℕ}
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Set (Plane k)))
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in (∀ b, ∀ x ∈ s, ∀ y ∈ s, d (b,x) (b,y) = euclid x y) ∧
  (∀ x ∈ s, d (false,x) (true,x) ≤ 1)

private lemma axis_ideal_arrow {k : ℕ} (hs : rigid k)
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Allowed d))
    (hi : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in axis_IdealOn Set.univ d))
    {m : ℝ} (hm : 0 ≤ m) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∃ i b, axis_center d + k*m ≤ k * axis_arrow m d i b :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  have : NeZero k := ⟨(Nat.ne_of_gt hs.1)⟩
  obtain ⟨X,_,_,_,hx,f,e⟩ := metric_realize hd
  have line b x y := (e ..).trans (hi.1 b x trivial y trivial)
  obtain ⟨z,hz⟩ := hs.2 hx (f:=fun x => f (false,x))
    (g:=fun x => f (true,x)) (line _) (line _)
    (fun x => (e ..).trans_le (hi.2 x trivial))
  obtain ⟨i,b,h⟩ := axis_ray_gap z hm
  exact ⟨i,b,by rw [axis_center, axis_arrow, ← e, ← e,hz,line,line]; exact h⟩

private lemma axis_compact {k : ℕ} :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in IsCompact {d : ((Bool × Plane k) → (Bool × Plane k) → ℝ) | axis_Good d} :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  let u : ((Bool × Plane k) → (Bool × Plane k) → ℝ) := fun x y => euclid x.2 0 + (1 + euclid 0 y.2)
  apply (isCompact_Icc (a:=0) (b:=u)).of_isClosed_subset
  · simp only [axis_Good,_root_.Set.ofPred_and]
    refine (metricsClosed _).inter (IsClosed.inter ?_ (isClosed_le ?_ continuous_const))
    · simp only [_root_.Set.ofPred_forall]
      refine isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (by fun_prop) continuous_const
    · unfold axis_center
      fun_prop
  rintro d ⟨hd,l,c⟩
  refine ⟨fun x y => metric_nonneg hd ..,?_⟩
  rintro ⟨a,x⟩ ⟨b,y⟩
  refine (metric_triangle hd _ (a,0) _).trans (add_le_add (l ..)
    ((metric_triangle hd _ (b,0) _).trans (add_le_add ?_ (l ..))))
  cases a <;> cases b <;> first | exact c | rw [metric_self hd]; norm_num | rw [metric_comm hd]; exact c

private lemma axis_ideal_closed {k : ℕ}
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Set (Plane k))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in IsClosed {d | axis_IdealOn s d} :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  simp only [axis_IdealOn,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

private noncomputable def axis_Bad {k : ℕ} (m ε : ℝ)
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∀ i b, k * axis_arrow m d i b + ε ≤ axis_center d + k*m

private lemma axis_bad_compact {k : ℕ} (m ε : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in IsCompact {d : ((Bool × Plane k) → (Bool × Plane k) → ℝ) | axis_Good d ∧ axis_Bad m ε d} :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  simp only [axis_Bad,axis_arrow,axis_center,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact axis_compact.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop))

private lemma axis_bounded {k : ℕ} (hs : rigid k) {m ε : ℝ} (hm : 0 ≤ m) (he : 0 < ε) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∃ M : ℕ, m < M ∧ ∀ d : ((Bool × Plane k) → (Bool × Plane k) → ℝ), axis_Good d → axis_Bad m ε d →
      ¬ axis_IdealOn {x | Plane.Inside M x} d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  let U (r : ℝ) := {d : ((Bool × Plane k) → (Bool × Plane k) → ℝ) | axis_IdealOn {x | Plane.Inside r x} d}ᶜ
  have mo : Monotone U := by
    intro r s h d hn hi
    have up (x : Plane k) (hx : Plane.Inside r x) : Plane.Inside s x := fun i => (hx i).trans h
    exact hn ⟨fun b x hx y hy => hi.1 b x (up _ hx) y (up _ hy),
      fun x hx => hi.2 x (up _ hx)⟩
  have cv : {d : ((Bool × Plane k) → (Bool × Plane k) → ℝ) | axis_Good d ∧ axis_Bad m ε d} ⊆ ⋃ r, U r := by
    rintro d ⟨g,b⟩
    rw [Set.mem_iUnion]
    by_contra h
    have all (r) : axis_IdealOn {x | Plane.Inside r x} d := by_contra fun hn => h ⟨r, hn⟩
    have full : axis_IdealOn Set.univ d := by
      constructor
      · intro i x _ y _
        obtain ⟨r,hx,hy⟩ := ((Plane.eventually_inside x).and (Plane.eventually_inside y)).exists
        exact (all r).1 i _ hx _ hy
      · intro x _
        obtain ⟨r,hx⟩ := (Plane.eventually_inside x).exists
        exact (all r).2 _ hx
    obtain ⟨i,j,hij⟩ := axis_ideal_arrow hs g.1 full hm
    linarith only [hij,b i j,he]
  obtain ⟨r,hr⟩ := (axis_bad_compact m ε).elim_directed_cover U
    (fun _ => (axis_ideal_closed _).isOpen_compl) cv mo.directed_le
  obtain ⟨M,hM⟩ := exists_nat_gt (max m r)
  obtain ⟨mm,rm⟩ := max_lt_iff.mp hM
  exact ⟨M,mm,fun _ g b => mo rm.le (hr ⟨g,b⟩)⟩

private noncomputable def axis_deficit {k : ℕ} (M : ℝ)
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∑ p : Bool × Fin k, (2*M - d (p.1, ray M p.2 false) (p.1, ray M p.2 true))

private noncomputable def axis_Close {k : ℕ} (M : ℝ)
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∀ i b, d (false,ray M i b) (true, ray M i b) ≤ 1

private lemma axis_entry {k : ℕ} {M : ℝ}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))}
    (hM : 0 < M) (g : axis_Good d) (b i) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in 0 ≤ 2*M - d (b, ray M i false) (b, ray M i true) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in sub_nonneg.mpr ((g.2.1 ..).trans_eq (by rw [Plane.ray_dist,abs_of_pos hM]))

private lemma axis_nonneg {k : ℕ} {M : ℝ}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))}
    (hM : 0 < M) (g : axis_Good d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in 0 ≤ axis_deficit M d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in Finset.sum_nonneg fun _ _ => axis_entry hM g _ _

private lemma axis_ideal {k : ℕ} {M : ℝ}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ((Bool × Plane k) → (Bool × Plane k) → ℝ))}
    (hk : 0 < k) (hM : 0 < M) (g : axis_Good d) (hc : axis_Close M d) (hz : axis_deficit M d = 0) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in axis_IdealOn {x | Plane.Inside M x} d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  obtain ⟨X,_,_,_,_,p,e⟩ := metric_realize g.1
  let f b x := p (b,x)
  have lip b x y : dist (f b x) (f b y) ≤ euclid x y :=
    (e ..).trans_le (g.2.1 ..)
  have rays b i t : ray M i t ∈ Plane.sat (f b) := by
    change dist (f _ _) _ = _
    rw [← Plane.ray_opposite]
    have eq : d (b, ray M i false) (b, ray M i true) = 2*M := by
      unfold axis_deficit at hz
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => axis_entry hM g ..)] at hz
      exact (sub_eq_zero.mp (hz (b,i) (Finset.mem_univ _))).symm
    have sf : dist (f b (ray M i false)) (f b (ray M i true)) =
        euclid (ray M i false) (ray M i true) := by
      rw [Plane.ray_dist,abs_of_pos hM]
      exact (e ..).trans eq
    cases t
    · exact sf
    · rw [dist_comm,Plane.comm]; exact sf
  have inner b {x} (hx : Plane.Inside M x) : x ∈ Plane.sat (f b) :=
    Plane.convex_inside hk (Plane.convex_sat (lip b)) hM (rays b) hx
  constructor
  · exact fun b x hx y hy =>
      (e ..).symm.trans (Plane.dist_of_sat (lip b) (inner b hx) (inner b hy))
  · intro x hx
    rw [← e]
    exact (Plane.convex_inside hk (Plane.convex_near (lip false) (lip true) 1) hM
      (fun i b => ⟨rays .., rays .., (e ..).trans_le (hc i b)⟩) hx).2.2

private lemma axis_choose {k : ℕ} (hs : rigid k) {m ε : ℝ} (hm : 0 ≤ m) (he : 0 < ε) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in ∃ M : ℕ, m < M ∧ ∀ᶠ r : ℝ in atTop, ∀ d : ((Bool × Plane k) → (Bool × Plane k) → ℝ), axis_Good d → axis_Close M d →
      ∃ i b, axis_center d + k*m ≤ k * axis_arrow m d i b + ε + r * axis_deficit M d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open _root_.Filter Filter Set in by
  obtain ⟨M,hM,hn⟩ := axis_bounded hs hm he
  have mp := hm.trans_lt hM
  let s := {d : ((Bool × Plane k) → (Bool × Plane k) → ℝ) | axis_Good d ∧ axis_Bad m ε d} ∩ {d | axis_Close M d}
  obtain ⟨c,hc,bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ d ∈ s, c ≤ axis_deficit M d := by
    by_cases sne : s.Nonempty
    swap
    · exact ⟨1,zero_lt_one,fun d hd => (sne ⟨d,hd⟩).elim⟩
    have comp : IsCompact s := by
      refine (axis_bad_compact ..).inter_right ?_
      simp only [axis_Close,_root_.Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun b => isClosed_le
        (by fun_prop) continuous_const
    have cont : Continuous (axis_deficit (k:=k) M) := by unfold axis_deficit; fun_prop
    obtain ⟨d,⟨⟨g,b⟩,cl⟩,h⟩ := comp.exists_isMinOn sne cont.continuousOn
    have pos : 0 < axis_deficit M d := (axis_nonneg mp g).lt_of_ne (fun z =>
      hn d g b (axis_ideal hs.1 mp g cl z.symm))
    exact ⟨_,pos,fun _ hx => h hx⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop ((1+k*m)/c)] with r hr rb
  intro d g cl
  by_cases b : axis_Bad m ε d
  · let i : Fin k := ⟨0,hs.1⟩
    have a : 0 ≤ axis_arrow m d i false := metric_nonneg g.1 ..
    refine ⟨i,false,?_⟩
    calc
      _ ≤ 1 + k*m := add_le_add g.2.2 le_rfl
      _ ≤ r*c := (div_le_iff₀ hc).mp rb
      _ ≤ r*axis_deficit M d := mul_le_mul_of_nonneg_left (bound d ⟨⟨g,b⟩,cl⟩) hr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · unfold axis_Bad at b
    push Not at b
    obtain ⟨i,b,h⟩ := b
    exact ⟨i,b,h.le.trans (le_add_of_nonneg_right (mul_nonneg hr (axis_nonneg mp g)))⟩

private lemma addIndex {n : ℕ} [NeZero n] (a : ℕ) :
    Fin.ofNat n (a+1) = Fin.ofNat n a + 1 := by
  apply Fin.ext
  exact Nat.add_mod a 1 n

-- Use the directional gain and a cyclic distance estimate to price both menus.
private lemma col_pw_pos {n : ℕ} (h : ∃ a, n = 2^a) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < n :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨_,rfl⟩ := h
  positivity

private lemma col_mp {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (F.m : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by exact_mod_cast F.m_pos

private lemma col_mp' {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (F.M : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by exact_mod_cast F.m_pos.trans F.m_lt

private lemma col_Dp {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (F.D : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by exact_mod_cast col_pw_pos F.D_pow

private lemma col_rp {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (F.r : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by exact_mod_cast col_pw_pos F.r_pow

private lemma col_Lp {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (F.L : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne F.L)

private lemma col_ray_inj {k : ℕ} {r : ℝ} (hr : 0 < r) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Function.Injective (fun d : Dir k => ray r d.1 d.2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  replace h := congrFun h i
  by_cases e : j = i <;> cases b <;> cases c <;> simp [e] at h ⊢ <;> linarith

private lemma col_pos_inj {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Function.Injective F.pos :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  intro x y h
  have e := congrArg (euclid · 0) h
  have hlt := F.m_lt
  have hm := F.m_pos
  cases x <;> cases y <;> simp at e ⊢
  all_goals first | exact col_ray_inj (col_mp F) h | exact col_ray_inj (col_mp' F) h | (norm_cast at e; omega)

private noncomputable def col_rate {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Link k → ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in fun
  | .inl (_,(x,y)) => if x=y then 1 else euclid (F.pos x) (F.pos y)
  | .inr _ => 1

private noncomputable def col_joinRate {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k))
    (j : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Fin F.L)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in if j+1 = 0 then 1 else (F.L:ℝ)⁻¹

private noncomputable def col_rate' {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Supply₂ k F.L → ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in fun
  | (_, .inl e) => (col_rate F) e
  | (j, .inr _) => (col_joinRate F) j

private lemma col_rate_pos {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (col_rate F) e :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨b,x,y⟩ | x
  · rw [col_rate]
    split
    · exact zero_lt_one
    · exact Plane.pos ((col_pos_inj F).ne ‹_›)
  · exact zero_lt_one

private lemma col_join_pos {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (col_joinRate F) j :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  unfold col_joinRate
  split
  · exact zero_lt_one
  · exact inv_pos.mpr (col_Lp F)

private lemma col_rate'_pos {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 < (col_rate' F) e :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨_,e|x⟩
  · exact (col_rate_pos F) _
  · exact (col_join_pos F) _

private lemma col_join_le {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (col_joinRate F) j ≤ 1 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  have h : 1 ≤ (F.L : ℝ) := by linarith [show 2 ≤ (F.L:ℝ) by exact_mod_cast F.L_two]
  unfold col_joinRate
  split <;> simp [inv_le_one_of_one_le₀ h]

private lemma col_rate_bound {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in F.length₁ e + (if dynamic e then 1 else 0) ≤ (col_rate F) e :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨_,x,y⟩|x
  · by_cases h : x = y <;> simp [length₁,dynamic,col_rate,linkLoc,h]
  · simp [length₁,dynamic,col_rate,linkLoc]

private lemma col_rate'_bound {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in F.length₂ e + (if dynamic₂ e then 1 else 0) ≤ (col_rate' F) e :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨j,e|x⟩
  · exact (col_rate_bound F) e
  · simp [length₂,sup₂,dynamic₂,col_rate',col_joinRate]
    split <;> simp

private noncomputable def col_cap {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (2:ℝ)*F.M + 1

private lemma col_cap_one {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 1 ≤ (col_cap F) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by unfold col_cap; linarith [(col_mp' F)]

private lemma col_rate_cap {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (col_rate F) e ≤ (col_cap F) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨_,x,y⟩|x
  · rw [col_rate]; split
    · exact (col_cap_one F)
    · apply (Plane.triangle _ 0 _).trans
      rw [Plane.comm 0]
      unfold col_cap
      linarith only [pos_bound F x,pos_bound F y]
  · exact (col_cap_one F)

private lemma col_rate'_cap {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (e) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (col_rate' F) e ≤ (col_cap F) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rcases e with ⟨_,e|x⟩
  · exact (col_rate_cap F) _
  · exact ((col_join_le F) _).trans (col_cap_one F)

private noncomputable def col_catSum {k : ℕ}
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∑ c, d (catLoc c false) (catLoc c true)

private noncomputable def col_cross {k : ℕ}
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ)))
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Dir k)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (dirLoc i false) (dirLoc i true)

private noncomputable def col_base {k : ℕ}
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (false, center) (true, center)

private noncomputable def col_Gain (k : ℕ) (m M r ε : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∀ d : ((Bool × Plane k) → (Bool × Plane k) → ℝ), axis_Good d → axis_Close M d →
    ∃ i b, axis_center d + k*m ≤ k * axis_arrow m d i b + ε + r * axis_deficit M d

private noncomputable def col_Fast (L m : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in L * (2^2 + (2*L)^2) ≤ 2*m

private noncomputable def col_TileMetric {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k))
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Allowed d) ∧
  (∀ (e), d (linkLoc e false) (linkLoc e true) ≤ (col_rate F) e)

private lemma col_vert {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) (a x y) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (a,x) (a,y) ≤ euclid (F.pos x) (F.pos y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  by_cases e : x = y
  · subst y; simp [metric_self h.1]
  simpa [col_rate,e,linkLoc] using h.2 (.inl (a,x,y))

private lemma col_across {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) (x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (false,x) (true,x) ≤ 1 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in h.2 (.inr x)

private lemma col_radial {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) (a i) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (a,center) (a,inner i) ≤ F.m :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  apply (col_vert h _ _ _).trans
  rw [Plane.comm]
  simp

private lemma col_cat {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in col_catSum d ≤ 4*k*F.M :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  have v (c : CatIdx k) : d (catLoc c false) (catLoc c true) ≤ 2 * F.M :=
    (col_vert h _ _ _).trans (by rw [pos_tip,pos_tip,Plane.ray_dist]; simp)
  apply (Finset.sum_le_sum (fun c _ => v c)).trans
  simp [CatIdx]
  exact le_of_eq (by ring)

private lemma col_extend {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∃ e : ((Bool × Plane k) → (Bool × Plane k) → ℝ), axis_Good e ∧ axis_Close F.M e ∧
    ∀ a x b y, e (a,F.pos x) (b,F.pos y) = d (a,x) (b,y) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨X,_,_,_,hx,p,eq⟩ := metric_realize h.1
  have : Nonempty X := ⟨p (false, center)⟩
  choose f hf he using fun a =>
    Plane.extend F.pos (fun x => p (a,x)) zero_le_one (by simpa [eq] using (col_vert h) a)
  let g (x : (Bool × Plane k)) := f x.1 x.2
  let e (x y) := dist (g x) (g y)
  have r a x b y : e (a,F.pos x) (b,F.pos y) = d (a,x) (b,y) := by simp [e,g,he,eq]
  refine ⟨e, ⟨metric_pull hx g, ?_, ?_⟩, ?_,r⟩
  · simpa [e,g] using hf
  · exact (r _ center _ center).trans_le ((col_across h) _)
  · exact fun i b => (r _ (tip (i,b)) _ (tip (i,b))).trans_le ((col_across h) _)

private lemma col_oriented {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ))}
    (h : (col_TileMetric F) d) {ε}
    (gain : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in col_Gain k F.m F.M F.r ε)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∃ i, F.r * col_catSum d + col_base d ≤ k * col_cross d i +
      (4*k*F.M*F.r - k*F.m + ε : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨e,g,cl,r⟩ := (col_extend h)
  obtain ⟨j,b,z⟩ := gain e g cl
  have df : axis_deficit F.M e = 4*k*F.M - col_catSum d := by
    rw [axis_deficit,Finset.sum_sub_distrib]
    congr 1
    · simp; ring
    · exact Finset.sum_congr rfl fun p _ =>
        r _ (tip (p.2,false)) _ (tip (p.2,true))
  have c : axis_center e = col_base d := r _ center _ center
  have a : axis_arrow F.m e j b = col_cross d (j,b) := r false center true (inner (j,b))
  rw [df,c,a] at z
  exact ⟨(j,b), by linarith only [z]⟩

private noncomputable def col_edge {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k))
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ)))
    (j : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Fin F.L)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₁ k → Party₁ k → ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in fun x y => d (j,x) (j,y)

private noncomputable def col_PathMetric {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k))
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Allowed d) ∧
  (∀ (e), d (sup₂ e false) (sup₂ e true) ≤ (col_rate' F) e)

private lemma col_quad {P : Type} {d : P → P → ℝ}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Allowed d))
    (a b c t : P) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d a c ^ 2 ≤ d b c ^ 2 + (d a t ^ 2 - d b t ^ 2) + (d a b ^ 2 + d c t ^ 2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨X,_,_,_,_,p,e⟩ := metric_realize h
  have q := CAT.quad_strong (p a) (p b) (p c) (p t)
  rw [dist_comm (p t) (p a)] at q
  simp only [e] at q
  linarith only [q,sq_nonneg (dist (CAT.mid (p a) (p c)) (CAT.mid (p b) (p t)))]

private lemma col_tile {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d) (j) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (col_TileMetric F) ((col_edge F) d j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ⟨metric_pull h.1 _,fun e => h.2 (j,.inl e)⟩

private noncomputable def col_start {k : ℕ} {L : ℕ}
    (j : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Fin L))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Level k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Party₂ k L :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (j,false,x)

private lemma col_join {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d) (j x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (j,true,x) (col_start (j+1) x) ≤ (col_joinRate F) j :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in h.2 (j,.inr x)

private lemma col_step {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d) (j x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (col_start j x) (col_start (j+1) x) ≤ 2 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  have v : d (col_start j x) (j,true,x) ≤ 1 := col_across (col_tile h j) x
  exact (metric_triangle h.1 _ (j,true,x) _).trans
    ((add_le_add v (((col_join h) j x).trans ((col_join_le F) j))).trans (by norm_num))

private lemma col_diameter {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d) (j x) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in d (col_start j x) (col_start 0 x) ≤ 2*F.L :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rw [metric_comm h.1]
  have bd (n : ℕ) : d (col_start (L:=F.L) 0 x) (col_start (Fin.ofNat F.L n) x) ≤ 2 * n := by
    induction n with
    | zero => simp [metric_self h.1]
    | succ n ih =>
      simp only [addIndex,Nat.cast_succ,mul_add,mul_one]
      exact (metric_triangle h.1 ..).trans (add_le_add ih (col_step h _ _))
  have h' := bd j.val
  have hj : (Fin.ofNat F.L j.val) = j := by simp
  rw [hj] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) (by norm_num))

private lemma col_diagonal {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d)
    (fast : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in col_Fast F.L F.m))
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Dir k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∑ j : Fin F.L, d (col_start j center) (col_start (j+1) (inner i)) ≤ (F.m:ℝ) * F.L + 1 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  let φ j := d (col_start j center) (col_start 0 (inner i))^2
  let err := 2^2 + (2*(F.L:ℝ))^2
  have one (j) :
      (2*(F.m:ℝ)) * (d (col_start j center) (col_start (j+1) (inner i)) - F.m) ≤
      (φ j - φ (j+1)) + err := by
    let a := col_start j (center (k:=k))
    let b := col_start (j+1) (center (k:=k))
    let c := col_start (j+1) (inner i)
    let t := col_start (L:=F.L) 0 (inner i)
    change _ * (d a c - _) ≤ (d a t ^ 2 - d b t ^ 2) + _
    have qa : d a b ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (metric_nonneg h.1 ..) ((col_step h) _ _) _
    have qb : d b c ^ 2 ≤ (F.m:ℝ)^2 :=
      pow_le_pow_left₀ (metric_nonneg h.1 ..) (col_radial (col_tile h (j+1)) false i) _
    have qc : d c t ^ 2 ≤ (2*(F.L:ℝ))^2 :=
      pow_le_pow_left₀ (metric_nonneg h.1 ..) ((col_diameter h) _ _) _
    unfold err
    linarith only [col_quad h.1 a b c t,qa,qb,qc,sq_nonneg (d a c - F.m)]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  have cyc : ∑ j, φ (j+1) = ∑ j, φ j := Equiv.sum_comp (Equiv.addRight 1) φ
  rw [← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib,cyc] at all
  simp only [sub_self,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at all
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) (col_mp F))
  linarith only [all.trans fast]

private lemma col_path {k : ℕ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)}
    {d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Party₂ k F.L → Party₂ k F.L → ℝ))}
    (h : (col_PathMetric F) d)
    (fast : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in col_Fast F.L F.m))
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Dir k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∑ j, col_cross ((col_edge F) d j) i ≤ (F.m:ℝ) * F.L + 3 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  have local_bd (j) :
      col_cross ((col_edge F) d j) i ≤ d (col_start j center) (col_start (j+1) (inner i)) +
        ((if j+1=0 then (1:ℝ) else 0) + (F.L:ℝ)⁻¹) := by
    change d _ _ ≤ _
    apply (metric_triangle h.1 _ (col_start (j+1) (inner i)) _).trans
    apply add_le_add le_rfl
    rw [metric_comm h.1]
    apply ((col_join h) j (inner i)).trans
    unfold col_joinRate
    split
    · apply le_add_of_nonneg_right; positivity
    · simp
  apply (Finset.sum_le_sum (fun j _ => local_bd j)).trans
  have a : ∑ j : Fin F.L, (if j+1 = 0 then (1:ℝ) else 0) = 1 := by
    simp [← eq_neg_iff_add_eq_zero]
  simp [Finset.sum_add_distrib,a,mul_inv_cancel₀ (col_Lp F).ne']
  linarith only [(col_diagonal h) fast i]

private lemma col_linkConn {k : ℕ} :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in WireConn (linkLoc (k:=k)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  intro f h
  have same a x : f (a,x) = f (false,center) := by
    refine (show f (a,x) = f (a,center) from h (.inl (a,x,center))).trans ?_
    cases a
    · rfl
    · exact (h (.inr center)).symm
  rintro ⟨_,_⟩ ⟨_,_⟩
  exact (same ..).trans (same ..).symm

private lemma col_pathConn {k : ℕ} (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in WireConn (sup₂ (k:=k) (L:=F.L)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  intro f h
  let v j := f (j,false,center)
  have col_tile (j) (x) : f (j,x) = v j :=
    col_linkConn (fun x => f (j,x)) (fun e => h (j,.inl e)) x _
  have col_step j : v j = v (j+1) :=
    (col_tile j (true,center)).symm.trans (h (j,.inr center))
  have c (n : ℕ) : v (Fin.ofNat F.L n) = v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [addIndex,← col_step]; exact ih
  have e (p : Party₂ k F.L) : f p = v 0 := by
    apply (col_tile p.1 p.2).trans
    simpa using c p.1.val
  exact fun p q => (e p).trans (e q).symm

private noncomputable def col_over (M : ℕ) (S : Type) [Fintype S] :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (Fintype.card S + 1) * (2*(M:ℝ)+1)

private lemma col_over_nonneg (M : ℕ) (S : Type) [Fintype S] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 ≤ col_over M S :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  unfold col_over
  positivity

private noncomputable def col_tileBudget {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (ε : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (4*k*F.M*F.r - k*F.m + ε)*F.D

private noncomputable def col_pathBudget {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k))
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Option F.Profile)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ℝ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (4*k*F.M*F.r) * (F.L:ℝ) * F.D + (∑ i, (F.wt p i : ℝ)) * (F.m*F.L + 3:ℝ)

private noncomputable def col_Funded {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (ε θ : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in (0 < ε) ∧
  (F.b₁ + F.b₂ ≤ 8*(k:ℝ)*F.M*F.r + θ) ∧
  (col_Fast F.L F.m) ∧
  (col_Gain k F.m F.M F.r ε) ∧
  ((col_tileBudget F) ε + col_over F.M (Link k) ≤ F.b₁ * F.D) ∧
  (∀ (p), (col_pathBudget F) (some p) + col_over F.M (Supply₂ k F.L) ≤ F.b₂ * F.L * F.D) ∧
  (0 ≤ F.b₂)

private lemma col_tile_nonneg {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) {ε}
    (he : 0 < ε) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 ≤ (col_tileBudget F) ε :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  have h : (F.m:ℝ) ≤ F.M := by exact_mod_cast F.m_lt.le
  have r : (1:ℝ) ≤ F.r := by exact_mod_cast col_pw_pos F.r_pow
  have a : (k:ℝ)*F.m ≤ 4*k*F.M*F.r := by
    calc
      _ = (1:ℝ)*k*F.m*1 := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold col_tileBudget
  exact mul_nonneg (by linarith) (col_Dp F).le

private lemma col_path_nonneg {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) (p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 ≤ (col_pathBudget F) p :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  unfold col_pathBudget
  exact add_nonneg (by positivity) (mul_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))

private lemma col_firstNonneg {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Frame k)) {ε θ}
    (h : (col_Funded F) ε θ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in 0 ≤ F.b₁ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  apply le_of_mul_le_mul_right _ (col_Dp F)
  rw [zero_mul]
  exact (add_nonneg ((col_tile_nonneg F) h.1) (col_over_nonneg ..)).trans h.2.2.2.2.1

private noncomputable def col_weight {k : ℕ} (D : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Option ({f : Dir k → Fin (k*D+1) // (∑ i, (f i).val) ≤ k*D + 2*k}) → Dir k → ℕ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in fun
  | none, _ => k*D
  | some p, i => (p.val i).val

private lemma col_cover_pattern {k : ℕ} (D : ℕ) {u : ℕ}
    {w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in Dir k → ℕ)}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∑ i, w i ≤ k * (D*u))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∃ p, ∀ i, w i ≤ col_weight D (some p) i * u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  rw [← mul_assoc] at h
  have wi (i) : w i ≤ k*D*u :=
    (Finset.single_le_sum (f:=w) (fun _ _ => by omega) (Finset.mem_univ i)).trans h
  by_cases hu : u = 0
  · refine ⟨⟨fun _ => 0, by simp⟩,fun i => ?_⟩
    simpa [hu] using wi i
  have qu := Nat.pos_of_ne_zero hu
  have s : ∑ i, w i/u ≤ k*D := by
    apply le_of_mul_le_mul_right _ qu
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans h
  let v i := min (k*D) (w i/u + 1)
  have cnt : ∑ i, v i ≤ k*D+2*k := by
    apply (Finset.sum_le_sum fun i _ => show v i ≤ w i/u+1 from min_le_right _ _).trans
    simpa [Finset.sum_add_distrib, Dir,mul_comm] using Nat.add_le_add_right s (2*k)
  refine ⟨⟨fun i => ⟨v i,Nat.lt_succ_of_le (min_le_left ..)⟩,cnt⟩,fun i => ?_⟩
  change w i ≤ min (k*D) (w i/u+1) * u
  rcases min_choice (k*D) (w i/u+1) with e|e <;> rw [e]
  · exact wi i
  · exact ((Nat.div_lt_iff_lt_mul qu).mp (Nat.lt_succ_self _)).le

private lemma col_power (b : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∃ n : ℕ, b ≤ n ∧ (∃ a, n = 2^a) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt b (show (1:ℝ) < 2 by norm_num)
  exact ⟨2^a,by simpa using h.le,a,rfl⟩

private lemma col_parameters {k : ℕ} (hs : rigid k) {θ : ℝ} (ht : 0 < θ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in ∃ (F : Frame k) (ε : ℝ), (col_Funded F) ε θ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame in by
  obtain ⟨ε,he,t⟩ : ∃ ε : ℝ, 0 < ε ∧ 4*ε ≤ θ := ⟨θ/4,by positivity,by linarith⟩
  obtain ⟨L,hL,lp⟩ := col_power (max 2 (3*k/ε))
  obtain ⟨lt,gap⟩ := max_le_iff.mp hL
  replace gap : 3*k ≤ ε*(L:ℝ) := (div_le_iff₀' he).mp gap
  obtain ⟨m,col_mp,fast⟩ : ∃ m : ℕ, 0 < (m:ℝ) ∧ col_Fast L m := by
    obtain ⟨m,h⟩ := exists_nat_gt ((L:ℝ) * (2^2 + (2*L)^2))
    have p := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) h
    exact ⟨m,p,by unfold col_Fast; linarith only [p,h]⟩
  obtain ⟨M,hm,g⟩ := axis_choose hs col_mp.le he
  obtain ⟨x,hx⟩ := g.exists_forall_of_atTop
  obtain ⟨r,rh,col_rp⟩ := col_power x
  obtain ⟨D,hD,dp⟩ := col_power (max (col_over M (Link k)/ε)
    ((2*(k:ℝ)*(m*(L:ℝ)+3)+col_over M (Supply₂ k L))/ε))
  let F : Frame k := {
    L := L
    m := m
    M := M
    r := r
    D := D
    C := 0
    b₁ := 4*k*M*r - k*m + 2*ε
    b₂ := 4*k*M*r + k*m + 2*ε
    L_two := by exact_mod_cast lt
    L_pow := lp
    r_pow := col_rp
    D_pow := dp
    m_pos := by exact_mod_cast col_mp
    m_lt := by exact_mod_cast hm
    Profile := {f : Dir k → Fin (k*D+1) // (∑ i, (f i).val) ≤ k*D + 2*k}
    wt := col_weight D
    wt_le := by
      rintro (_|p) i
      · exact le_rfl
      · exact Nat.le_of_lt_succ (p.val i).isLt
    wt_none := fun _ => rfl
    cover := col_cover_pattern D }
  refine ⟨F, ε, he, by dsimp only [F]; linarith only [t], fast, hx _ rh,
    ?_, ?_, by dsimp only [F]; positivity⟩
  · dsimp only [col_tileBudget,F]
    linarith only [(div_le_iff₀' he).mp (max_le_iff.mp hD).1]
  · intro p
    dsimp only [col_pathBudget,F]
    have vol : (∑ i, (col_weight D (k:=k) (some p) i : ℝ)) ≤ k*(D:ℝ)+2*k := by
      exact_mod_cast p.property
    have t' := (div_le_iff₀' he).mp (max_le_iff.mp hD).2
    have slack : ε*D ≤ ε*D*(L:ℝ) := le_mul_of_one_le_right (by positivity) (by linarith only [lt])
    linarith only [t',slack, mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_right vol (by positivity : (0:ℝ) ≤ m*(L:ℝ)+3)]

-- Lift the two menus and choose the common size bound.
private lemma pay_some_edge {P I : Type}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in I → Bool → P)}
    (conn : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in WireConn g))
    {d : P → P → ℝ}
    (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Allowed d))
    (hn : d ≠ 0) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∃ i, 0 < d (g i false) (g i true) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  by_contra! h
  obtain ⟨X,_,_,_,_,p,e⟩ := metric_realize hd
  have l (i : I) : p (g i false) = p (g i true) := by
    rw [← dist_le_zero, e]; exact h i
  have hc : Connected g (fun _ => true) := fun f hf => conn f (fun i => hf i rfl)
  exact hn (funext fun x => funext fun y => (e x y).symm.trans
    (dist_eq_zero.mpr (hc.same p (fun i _ => l i) x y)))

private lemma pay_price_scale {P D : Type} [Fintype D]
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in D → Bool → P))
    (w) (d : P → P → ℝ) (s : ℝ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in price (fun a b => s * d a b) f w = s * price d f w :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  simp [price, Finset.mul_sum, mul_left_comm s]

private lemma pay_compare {P D I J S : Type} [Fintype D] [Fintype S] [Fintype I] [Nonempty J]
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in D → Bool → P)}
    {w : D → ℕ}
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in S → Bool → P)}
    {menu : J → S → ℕ}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in I → Bool → P)}
    (conn : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in WireConn g))
    {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ d : P → P → ℝ, Allowed d →
      (∀ i, d (g i false) (g i true) ≤ r i) →
      ∀ i, d (g i false) (g i true) = r i →
      ∃ j, price d f w ≤ price d s (menu j))) (d) (hd : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Allowed d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∃ j, price d f w ≤ price d s (menu j) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  by_cases hn : d = 0
  · exact ⟨Classical.ofNonempty,by simp [hn, price]⟩
  obtain ⟨i,hi⟩ := pay_some_edge conn hd hn
  let ratio a := d (g a false) (g a true) / r a
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image ratio ⟨i,Finset.mem_univ _⟩
  have p : 0 < ratio b := (div_pos hi (hr i)).trans_le (hb i (Finset.mem_univ _))
  have pp := inv_pos.mpr p
  obtain ⟨j,hj⟩ := h _ (metric_scale hd pp.le)
    (fun a => (inv_mul_le_iff₀ p).mpr ((div_le_iff₀ (hr a)).mp (hb a (Finset.mem_univ _)))) b
    ((inv_mul_eq_iff_eq_mul₀ p.ne').mpr (div_mul_cancel₀ _ (hr b).ne').symm)
  rw [pay_price_scale,pay_price_scale] at hj
  exact ⟨j,le_of_mul_le_mul_left hj pp⟩

private noncomputable def pay_spend {I : Type} [DecidableEq I] (r : I → ℝ) (B : ℝ) (i j : I) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ℕ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in if j = i then ⌈B/r i⌉₊ else 0

private lemma pay_obtain_price {I : Type} [DecidableEq I] [Fintype I] {r : I → ℝ} (hr : ∀ i, 0 < r i) {B : ℝ}
    (d : I → ℝ) {i : I} (h : d i = r i) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in B ≤ ∑ j, pay_spend r B i j * d j :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  simp [pay_spend, h]
  exact (div_le_iff₀ (hr i)).mp (Nat.le_ceil _)

private lemma pay_spend_plus {k : ℕ} {I : Type} [DecidableEq I] [Fintype I] {r : I → ℝ} (hr : ∀ i, 0 < r i) {B : ℝ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k)}
    (hc : ∀ i, r i ≤ (col_cap F)) (hB : 0 ≤ B) (i) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (∑ j, (pay_spend r B i j + 1 : ℝ) * r j) ≤ B + col_over F.M I :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have c : ∑ j, r j ≤ (Fintype.card I:ℝ)*(col_cap F) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hc j)
  have a : (⌈B/r i⌉₊:ℝ) * r i ≤ B + (col_cap F) := by
    have h := Nat.ceil_lt_add_one (div_nonneg hB (hr i).le)
    apply (mul_le_mul_of_nonneg_right h.le (hr i).le).trans
    rw [add_mul,div_mul_cancel₀ _ (hr i).ne', one_mul]
    exact add_le_add le_rfl (hc i)
  simp [pay_spend,add_mul,Finset.sum_add_distrib]
  change _ ≤ B + (Fintype.card I + 1:ℝ)*(col_cap F)
  linarith only [a,c]

private lemma pay_pay {k : ℕ} {I : Type} [DecidableEq I] [Fintype I] {r : I → ℝ} (hr : ∀ i, 0 < r i) {B : ℝ}
    {F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k)}
    {l : I → ℝ} (hl : ∀ j, l j ≤ r j) (hc : ∀ i, r i ≤ (col_cap F)) (hB : 0 ≤ B) {b}
    (hb : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in B + col_over F.M I ≤ b * F.D))
    (w : I → ℕ) {u : ℕ}
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Fin u → I))
    (hw : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ j, w j ≤ ∑ a, (pay_spend r B (i a) j + 1))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∑ j, w j * l j ≤ b * ((F.D*u : ℕ) : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  calc
    _ ≤ ∑ j, (∑ a, (pay_spend r B (i a) j+1 : ℝ)) * r j :=
      Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hl j) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hw j) (hr j).le)
    _ ≤ ∑ _a : Fin u, b * (F.D:ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun a _ => (pay_spend_plus hr hc hB (i a)).trans hb
    _ = _ := by simp; ring

private noncomputable def pay_trunk {k : ℕ} :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Supply₁ k → Bool :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Sum.elim (fun _ => true) (fun _ => false)

private lemma pay_tc {k : ℕ} :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Connected sup₁ (pay_trunk (k:=k)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in fun f h => col_linkConn f (fun e => h (.inl e) rfl)

private lemma pay_pc {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Connected (sup₂ (k:=k) (L:=F.L)) (fun _ => true) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in fun f h => (col_pathConn F) f (fun e => h e rfl)

private noncomputable def pay_menu1 {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    (ε : ℝ)
    (z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Link k × Dir k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Supply₁ k → ℕ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Sum.elim (pay_spend (col_rate F) ((col_tileBudget F) ε) z.1) (fun i => if i=z.2 then k*F.D else 0)

private noncomputable def pay_menu2 {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    (p) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in pay_spend (col_rate' F) ((col_pathBudget F) p)

private lemma pay_compare_tile {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} [NeZero k] (h : (col_Funded F) ε θ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ d, Allowed d → ∃ z, price d dem₁ (F.w₁ 1) ≤ price d sup₁ ((pay_menu1 F) ε z) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have : Nonempty (Level k) := ⟨center⟩
  apply pay_compare col_linkConn (col_rate_pos F)
  intro d hd hl e he
  obtain ⟨i,hi⟩ := col_oriented (show (col_TileMetric F) d from ⟨hd,hl⟩) h.2.2.2.1
  refine ⟨(e,i),?_⟩
  have v : price d dem₁ (F.w₁ 1) = F.r * (F.D:ℝ) * col_catSum d + F.D * col_base d := by
    simp [price,Fintype.sum_sum_type,w₁,dem₁,col_catSum,col_base,Finset.mul_sum]
  rw [v,price,Fintype.sum_sum_type]
  have u : (col_tileBudget F) ε ≤ ∑ j, (pay_menu1 F) ε (e,i) (.inl j) *
      d (sup₁ (.inl j) false) (sup₁ (.inl j) true) :=
    pay_obtain_price (col_rate_pos F) (fun j => d (linkLoc j false) (linkLoc j true)) he
  apply le_trans _ (add_le_add u le_rfl)
  simp [pay_menu1,sup₁]
  unfold col_tileBudget
  unfold col_cross at hi
  linarith only [mul_le_mul_of_nonneg_right hi (col_Dp F).le]

private lemma pay_compare_path {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} (h : (col_Funded F) ε θ) (p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ d, Allowed d → ∃ z, price d dem₂ (F.w₂ p 1) ≤ price d sup₂ ((pay_menu2 F) p z) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have : Nonempty (Level k) := ⟨center⟩
  apply pay_compare (col_pathConn F) (col_rate'_pos F)
  intro d hd hl e he
  refine ⟨e,le_trans (b := (col_pathBudget F) p) ?_
    (pay_obtain_price (col_rate'_pos F) (fun j => d (sup₂ j false) (sup₂ j true)) he)⟩
  have g : (col_PathMetric F) d := ⟨hd,hl⟩
  rw [price,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, w₂, dem₂, mul_one, Finset.sum_add_distrib, Nat.cast_mul]
  rw [col_pathBudget]
  apply add_le_add
  · simp_rw [← Finset.mul_sum]
    have cats : ∑ j, col_catSum ((col_edge F) d j) ≤ F.L * (4*k*F.M:ℝ) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col_cat (col_tile g j))
    exact (mul_le_mul_of_nonneg_left cats (by positivity)).trans_eq (by ring)
  · rw [Finset.sum_mul,Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (col_path g h.2.2.1 i) (by positivity)

private noncomputable def pay_Works {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    (ε : ℝ) (A R u : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (∃ t : F.Tile u, Quality ((pay_menu1 F) ε) pay_trunk F.D A R u t) ∧
  (∀ p, ∃ t : F.Path p u, Quality ((pay_menu2 F) p) (fun _ => true) F.D A R u t)

private lemma pay_works {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} [NeZero k] (h : (col_Funded F) ε θ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∃ A, ∀ᶠ R in atTop, ∀ᶠ u in atTop, (pay_Works F) ε A R u :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have : Nonempty (Level k) := ⟨center⟩
  have dt := col_pw_pos F.D_pow
  have ht := Wire.templates _ pay_tc ((pay_compare_tile F) h) dt
  have hp := eventually_all.mpr fun p => Wire.templates _ (pay_pc F) ((pay_compare_path F) h p) dt
  obtain ⟨A,h₁,h₂⟩ := (ht.and hp).exists
  refine ⟨A,?_⟩
  filter_upwards [h₁,eventually_all.mpr h₂] with R t p
  filter_upwards [t,eventually_all.mpr p] with u x y
  refine ⟨x _ ?_,fun z => y z _ ?_⟩
  · rintro (_|_) <;> apply le_of_eq <;> rw [w₁,w₁] <;> ring
  · rintro ⟨_,_|_⟩ <;> apply le_of_eq <;> rw [w₂,w₂] <;> ring

private lemma pay_cards {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    (A : ℕ) {s : ℕ} (hs : 0 < s) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ᶠ u in atTop, u^A ≤ 2^(F.D*u/s) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have v := (tendsto_pow_const_div_const_pow_of_one_lt (A*s)
    (show (1:ℝ) < 2 by norm_num)).eventually
      (ge_mem_nhds (show (0:ℝ) < (2^s)⁻¹ by positivity))
  filter_upwards [v] with u h
  have g : u^(A*s) * 2^s ≤ 2^u := by
    have t := (le_inv_mul_iff₀' (by positivity)).mp ((div_le_iff₀ (by positivity)).mp h)
    exact_mod_cast t
  apply le_of_pow_le_pow_left₀ hs.ne' (Nat.zero_le _)
  rw [← pow_mul,← pow_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℕ)<2^s by positivity)
  apply g.trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (col_pw_pos F.D_pow)).trans (Nat.lt_div_mul_add hs).le)

private noncomputable def pay_Wide {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    (A : ℕ) (I : Type) [Fintype I] :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Fintype.card I * A * (col_cap F) ≤ (F.C : ℝ)

private lemma pay_crude {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {A u : ℕ} {I : Type} [Fintype I] (h : (pay_Wide F) A I) {w : I → ℕ} (hw : ∀ i, w i ≤ A*u) {l : I → ℝ}
    (hl : ∀ i, l i ≤ (col_cap F)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∑ i, w i * l i ≤ F.C * ((F.D*u : ℕ) : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  calc
    _ ≤ ∑ _ : I, ((A*u:ℕ):ℝ) * (col_cap F) := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw i) (zero_le_one.trans (col_cap_one F)))
    _ = (Fintype.card I * A * (col_cap F)) * u := by simp; ring
    _ ≤ (F.C : ℝ) * u := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_mul_of_pos_left u (col_pw_pos F.D_pow)) (Nat.cast_nonneg _)

private lemma pay_micro {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {A R u s : ℕ} {I : Type} [Fintype I] (h : (pay_Wide F) A I) {P D J : Type} [Fintype P] [DecidableEq I]
    {menu : J → I → ℕ} {t}
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in D → Bool → P)}
    {g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in I → Bool → P)}
    {w}
    {v : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Template f g w)}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Quality menu t F.D A R u v))
    (card : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in u^A ≤ 2^(F.D*u/s))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.Micro s R (F.D*u) v :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  refine ⟨q.size,q.valid,q.card.trans card,q.power,fun j => ?_⟩
  have c := (pay_crude F) h (q.width j) (l:=fun _ => 1) (fun _ => (col_cap_one F))
  simp only [mul_one] at c
  exact_mod_cast c

private lemma pay_charge
    {t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Expansion)}
    {j : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in t.Choice)}
    (hn : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in t.corr j ≠ none)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∑ b, t.charge j b = t.size :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hn
  cases b <;> simp [Expansion.charge,hb]

private lemma pay_tile {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} {A R u s : ℕ} (h : (col_Funded F) ε θ)
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Supply₁ k)))
    (hl : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Link k)))
    (card : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in u^A ≤ 2^(F.D*u/s)))
    {t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.Tile u)}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Quality ((pay_menu1 F) ε) pay_trunk F.D A R u t)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.GoodTile s R t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  refine ⟨(pay_micro F) hs q card, ?_, ?_⟩
  · intro j
    by_cases n : t.corr j = none
    · obtain ⟨f,w⟩ := q.ordinary j n
      apply (Finset.sum_le_sum (fun i _ => w (.inr i))).trans
      rw [Finset.sum_comm]
      simp [plus,pay_menu1,pay_trunk]
      exact le_of_eq (by ring)
    · simp [fun i => q.trunk j n (.inr i) rfl]
  · intro j
    by_cases n : t.corr j = none
    · obtain ⟨f,w⟩ := q.ordinary j n
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact pay_pay (col_rate_pos F) (col_rate_bound F) (col_rate_cap F) ((col_tile_nonneg F) h.1) h.2.2.2.2.1
        (fun e => (t.move j).width (.inl e)) (fun a => (f a).1) (fun e => w (.inl e))
    · rw [pay_charge n,q.size]
      apply le_add_of_nonneg_of_le (mul_nonneg (col_firstNonneg F h) (by positivity))
      exact (pay_crude F) hl (fun e => q.width j (.inl e)) (fun e => ((col_rate_bound F) e).trans ((col_rate_cap F) e))

private lemma pay_path {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} {A R u s : ℕ} (h : (col_Funded F) ε θ)
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Supply₂ k F.L)))
    (card : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in u^A ≤ 2^(F.D*u/s)))
    {p}
    {t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.Path p u)}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Quality ((pay_menu2 F) p) (fun _ => true) F.D A R u t)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.GoodPath s R t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  refine ⟨(pay_micro F) hs q card,fun j => ?_⟩
  have coarse : F.cost₂ (t.move j).width ≤ F.C * ((F.D*u : ℕ) : ℝ) :=
    (pay_crude F) hs (q.width j) (fun e => ((col_rate'_bound F) e).trans ((col_rate'_cap F) e))
  have b := h.2.2.2.2.2.2
  rcases p with _|p
  · rw [_root_.ite_eq_left rfl]
    exact le_add_of_nonneg_of_le (by positivity) coarse
  rw [_root_.ite_eq_right (by simp), add_zero]
  by_cases n : t.corr j = none
  · obtain ⟨f,w⟩ := q.ordinary j n
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact pay_pay (col_rate'_pos F) (col_rate'_bound F) (col_rate'_cap F) ((col_path_nonneg F) _) (h.2.2.2.2.2.1 p) _ f w
  · rw [pay_charge n,q.size]
    exact le_add_of_nonneg_of_le (by positivity) coarse

private lemma pay_ready {k : ℕ}
    (F : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in Frame k))
    {ε θ : ℝ} {A : ℕ} (h : (col_Funded F) ε θ)
    (w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∀ᶠ R in atTop, ∀ᶠ u in atTop, (pay_Works F) ε A R u))
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Supply₁ k)))
    (hl : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Link k)))
    (hp : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in (pay_Wide F) A (Supply₂ k F.L))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in F.Ready θ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  refine ⟨h.2.1,fun s hpos => ?_⟩
  filter_upwards [w] with R r
  filter_upwards [r,(pay_cards F) A hpos] with u m c
  obtain ⟨⟨t,q⟩,v⟩ := m
  refine ⟨⟨t,(pay_tile F) h hs hl c q⟩,fun p => ?_⟩
  obtain ⟨x,good⟩ := v p
  exact ⟨x,(pay_path F) h hp c good⟩

private lemma pay_getReady {k : ℕ} (hs : rigid k) {θ : ℝ} (ht : 0 < θ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in ∃ F : Frame k, F.Ready θ :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Motif Motif.Frame _root_.Filter Filter Wire in by
  have : NeZero k := ⟨Nat.ne_of_gt hs.1⟩
  obtain ⟨F,ε,h⟩ := col_parameters hs ht
  obtain ⟨A,w⟩ := (pay_works F) h
  let b (I : Type) [Fintype I] := Fintype.card I * A * (col_cap F)
  obtain ⟨C,hC⟩ := exists_nat_ge (max (b (Supply₁ k)) (max (b (Link k)) (b (Supply₂ k F.L))))
  obtain ⟨s,r⟩ := max_le_iff.mp hC
  obtain ⟨l,p⟩ := max_le_iff.mp r
  let G := { F with C := C }
  have g : (col_Funded G) ε θ := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  have eqrate : (col_rate' G) = (col_rate' F) := by funext ⟨_,x⟩; cases x <;> rfl
  have eq₂ : (pay_menu2 G) = (pay_menu2 F) := by unfold pay_menu2; rw [eqrate]; rfl
  have eqv : G.w₂ = F.w₂ := by funext _ _ ⟨_,x⟩; cases x <;> rfl
  refine ⟨G,pay_ready G (A:=A) g ?_ s l p⟩
  unfold pay_Works Frame.Path
  rw [eq₂,eqv]
  exact w

-- Combine the menus with the radix decomposition.
private lemma device_short
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Kit)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Nonempty (Short s.toBase) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in by
  obtain ⟨m⟩ := Kit.haveMaterial s
  obtain ⟨p⟩ := Kit.havePlanner s
  obtain ⟨b,c,h⟩ := m.pathResults
  let f : s.Factory := ⟨m,p⟩
  exact f.make h (f.lower b c)

private lemma device_surround
    (c : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Config))
    (p z C : ℕ)
    (hC : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in C ≤ c.B))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in TagTape c.g c.v × (Fin z → TagTape c.g' p) → ℚ))
    (easy : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Easy (C * 2^c.g * c.v) x))
    (rad : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in ∀ a : TagTape c.g c.v, a.wt = ∑ t, x (a,t) * ∏ i, (t i).wt)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in ∃ X : c.Parent × (Fin c.s × Fin z → TagTape c.g' p) → ℚ,
      Easy (c.B*c.w) X ∧
      ∀ a : c.Parent, ∏ j, (a j).wt = ∑ t, X (a,t) * ∏ i, (t i).wt :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in by
  refine ⟨fun a ↦ ∏ j, x (a.1 j, fun i ↦ a.2 (j,i)), ?_, ?_⟩
  · have h := Easy.pi (fun _ : Fin c.s ↦ easy)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    refine (h.mono ?_).pull (u:=fun a j ↦ (a.1 j, fun i ↦ a.2 (j,i)))
      (v:=fun b ↦ (fun j ↦ (b j).1, fun i ↦ (b i.1).2 i.2))
      (.pi fun j ↦ (Wired.id.fst.app j).pair (.pi fun i ↦ Wired.id.snd.app (j,i)))
      (.pair (.pi fun j ↦ (Wired.id.app j).fst) (.pi fun i ↦ (Wired.id.app i.1).snd.app i.2))
      (fun _ ↦ rfl)
    rw [Config.w,Config.R,mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_right _ hC
  · intro a
    simp_rw [rad]
    erw [Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib]
    symm
    refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun t ↦ ?_)
    rw [Fintype.prod_prod_type]
    rfl

private noncomputable def device_ratio (t K r : ℕ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in 4*r*(K*t)*256

private noncomputable def device_calls (t g g' : ℕ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in 256*t * (2^g / 2^g')

private lemma device_assemble
    (c : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Config))
    (t K r C : ℕ)
    (ratio_eq : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.C₀ = device_ratio t K r))
    (tp : 1 ≤ t) (Kp : 1 ≤ K)
    (hub : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in K*t ≤ c.B))
    (cb : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in C ≤ c.B))
    (k_le : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.k ≤ c.B))
    (m_le : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.M ≤ c.B))
    (big : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in 2^20 ≤ c.B))
    (bn : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.B ≤ c.n))
    (ge : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.g = t*c.g'))
    (gp : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.n^2 ≤ c.g'))
    (width : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.B^400 ≤ c.F))
    (sp : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in 0 < c.s))
    (box_width : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in c.n*c.w < 2^((2^c.n)^2)))
    (sub : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Short (c.base r (K*c.v))))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in TagTape c.g c.v × (Fin (device_calls t c.g c.g') → TagTape c.g' (K*c.v)) → ℚ))
    (easy : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Easy (C * 2^c.g * c.v) x))
    (rad : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in ∀ a : TagTape c.g c.v, a.wt = ∑ y, x (a,y) * ∏ i, (y i).wt)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in Nonempty (Device c) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter in open Fintype (card) in by
  obtain ⟨X,e,k⟩ := device_surround c _ _ C cb x easy rad
  let U := Fin c.s × Fin (device_calls t c.g c.g')
  have v : c.v = t*c.v' := by rw [Config.v,ge,Config.v',mul_assoc]
  have height : c.g' ≤ c.g := ge.symm ▸ Nat.le_mul_of_pos_left _ tp
  have size : card U * c.R' = 256*c.w := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,device_calls,
      Config.R',Config.w,Config.R,v]
    have d : 2^c.g / 2^c.g' * 2^c.g' = 2^c.g :=
      Nat.div_mul_cancel (pow_dvd_pow 2 height)
    rw [mul_assoc,mul_assoc, ← mul_assoc (_ / _) _ _,d]
    ring
  have q : (2^c.n)^2 ≤ 2^c.g' := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by trop)
  exact Box.device {
    r := r
    p := K*c.v
    sub := sub
    U := U
    X := X
    easy := e
    surround := k
    size_eq := size
    cat_eq := by
      calc
        _ = 4*r*(K*t)*(card U * c.R') := by
          simp only [Base.cats,Base.N,Config.R']
          rw [v]
          ring
        _ = _ := by rw [size,ratio_eq,device_ratio]; ring
    k_le := k_le
    M_le := m_le
    big := big
    n_ge := bn
    width := by trop (unfold := [Config.v'])
    width_le := by rw [v]; exact (Nat.le_mul_of_pos_left _ tp).trans (Nat.le_mul_of_pos_left _ Kp)
    width_cap := by rw [v, ← mul_assoc]; exact Nat.mul_le_mul_right _ hub
    w_pos := by
      trop (unfold := [Config.w,Config.R,Config.v]) [show 1 ≤ 2^c.g from Nat.one_le_two_pow]
    q := (2^c.n)^2
    q_pos := Nat.one_le_pow _ _ Nat.one_le_two_pow
    q_width := box_width
    q_cost := Nat.mul_le_mul q (by trop (unfold := [Config.v']))
  }

private lemma device_eventual_hpow {a : ℚ} (a_pos : 0 < a) (a_lt : a < 1) (m : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∀ᶠ n in large, m ≤ hpow n a ∧ hpow n a ≤ 2^n ∧ Dy (hpow n a) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in by
  obtain ⟨N,h⟩ := exists_nat_gt ((m:ℚ)/a)
  filter_upwards [large_le_atTop (eventually_ge_atTop N)] with n hn
  have low : m ≤ ⌊a*n⌋₊ := Nat.le_floor <|
    (div_le_iff₀' a_pos).mp (h.le.trans (Nat.cast_le.mpr hn))
  have high : ⌊a*n⌋₊ ≤ n := calc
    _ ≤ ⌊(1:ℚ)*n⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right a_lt.le (Nat.cast_nonneg _))
    _ = _ := by simp
  have eq : hpow n a = 2^⌊a*n⌋₊ := by simp [hpow,powS,logS_def]
  rw [eq]
  exact ⟨low.trans Nat.lt_two_pow_self.le,
    Nat.pow_le_pow_right (by decide) high,_,rfl⟩

private noncomputable def device_Covers (k t K C : ℕ)
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Frame k))
    (B : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in (2^20 ≤ B) ∧
  (k ≤ B) ∧
  (K*t ≤ B) ∧
  (f.L ≤ B) ∧
  (f.M ≤ B) ∧
  (f.r ≤ B) ∧
  (f.D ≤ B) ∧
  (f.C ≤ B) ∧
  (card (Level k) ≤ B) ∧
  (card f.Profile ≤ B) ∧
  (matchConst ≤ B) ∧
  (C ≤ B)

private lemma device_covers (k t K C)
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Frame k)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∀ᶠ B in atTop, device_Covers k t K C f B :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in by
  filter_upwards [eventually_ge_atTop (2^20), eventually_ge_atTop k, eventually_ge_atTop (K*t),
    eventually_ge_atTop f.L, eventually_ge_atTop f.M, eventually_ge_atTop f.r,
    eventually_ge_atTop f.D, eventually_ge_atTop f.C, eventually_ge_atTop (card (Level k)),
    eventually_ge_atTop (card f.Profile), eventually_ge_atTop matchConst, eventually_ge_atTop C]
  exact fun _ ↦ fun a b c d e f g h i j m n ↦ ⟨a,b,c,d,e,f,g,h,i,j,m,n⟩

private noncomputable def device_Rad (t K C g₀ : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∀ g', g₀ ≤ g' → Dy g' → ∀ g v, g = t*g' → g ≤ v →
    ∃ x : TagTape g v × (Fin (device_calls t g g') → TagTape g' (K*v)) → ℚ,
      Easy (C*2^g*v) x ∧
      ∀ p : TagTape g v, p.wt = ∑ y, x (p,y) * ∏ i, (y i).wt

private lemma device_templates {k : ℕ}
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Frame k)}
    {θ B}
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in f.Ready θ))
    (pos : 1 ≤ B) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∃ R₁ R₂ : ℕ, Expansion.rate (B^8) (B^1010) (B^200) ≤ R₁ ∧
      Expansion.rate (B^8) (2 * late B R₁) (B^200) ≤ R₂ ∧
      ∃ u : ℕ, Dy u ∧ ∃ (T : f.Tile u) (P : ∀ c, f.Path c u),
        f.GoodTile (B^200) R₁ T ∧ ∀ c, f.GoodPath (B^200) R₂ (P c) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in by
  obtain ⟨r,h⟩ := eventually_atTop.mp (h.templates (B^200) (pow_pos pos _))
  let r₁ := Expansion.rate (B^8) (B^1010) (B^200)
  let r₂ := Expansion.rate (B^8) (2 * late B (max r₁ r)) (B^200)
  obtain ⟨u,q⟩ := eventually_atTop.mp <|
    (h (max r₁ r) (le_max_right ..)).and (h (max r₂ r) (le_max_right ..))
  obtain ⟨⟨⟨tile,kt⟩,_⟩,_,kp⟩ := q (2^u) Nat.lt_two_pow_self.le
  choose path kp using kp
  exact ⟨max r₁ r,max r₂ r,le_max_left ..,le_max_left ..,2^u,⟨_,rfl⟩,tile,path,kt,kp⟩

private lemma device_available {k t K C g₀ B n F}
    {f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Frame k)}
    (cov : device_Covers k t K C f B) (kp : 1 ≤ k) (tp : 1 ≤ t) (Kp : 1 ≤ K) (rad : device_Rad t K C g₀)
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in f.Ready (1/((K*t : ℕ) : ℝ))))
    {R₁ R₂ : ℕ}
    (rate₁ : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Expansion.rate (B^8) (B^1010) (B^200) ≤ R₁))
    (rate₂ : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Expansion.rate (B^8) (2 * late B R₁) (B^200) ≤ R₂))
    {u : ℕ}
    (dyu : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Dy u))
    {T : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in f.Tile u)}
    {P : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∀ c, f.Path c u)}
    (kt : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in f.GoodTile (B^200) R₁ T))
    (kp' : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in ∀ c, f.GoodPath (B^200) R₂ (P c)))
    (fixed : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in (2^(B^1000 * (f.D*u + R₁ + R₂ + 1)^100)) ≤ n))
    (nb : B ≤ n) (ng : g₀ ≤ n) (fw : B^400 ≤ F) (cap : F ≤ 2^n)
    (dv : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in f.D*u ∣ F)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Available k (device_ratio t K f.r) f.M B n F t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in by
  intro g g' s c ge upper lower dy sp box
  have bp : 1 ≤ B := (by decide : 1 ≤ 2^20).trans cov.1
  have np := bp.trans nb
  have fp : 1 ≤ F := (Nat.one_le_pow _ _ bp).trans fw
  have tn := (Nat.le_mul_of_pos_left t Kp).trans (cov.2.2.1.trans nb)
  have height : n^2 ≤ g' := by
    refine le_of_mul_le_mul_left ?_ np
    calc
      n * n^2 = n^3 := by ring
      _ ≤ t*g' := ge ▸ lower.le
      _ ≤ n*g' := Nat.mul_le_mul_right _ tn
  have ng' : n ≤ g' := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans height
  have height' : g' ≤ 2^n :=
    (Nat.le_mul_of_pos_left _ tp).trans (ge ▸ upper)
  have ld : f.L ∣ 2^g' :=
    Dy.dvd f.L_pow ⟨_,rfl⟩
      (le_trans (cov.2.2.2.1.trans (nb.trans ng')) Nat.lt_two_pow_self.le)
  have wl : B^400 * g' ≤ g' * F := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ fw
  have wu : g' * F ≤ 2^(3*n) := by
    refine (Nat.mul_le_mul height' cap).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pe : K*(g*F) = K*t*(g'*F) := by rw [ge]; ring
  let kit : Kit := {
    toBase := c.base f.r (K*c.v)
    H := K*t
    F := f
    u := u
    R₁ := R₁
    R₂ := R₂
    tile := T
    path := P
    radius := rfl
    copies_eq := rfl
    tile_ok := kt
    path_ok := kp'
    combined := h.combined
    rate₁ := by dsimp only [Config.base,c]; exact rate₁
    rate₂ := by dsimp only [Config.base,c]; exact rate₂
    big := cov.1
    kpos := kp
    Hpos := Nat.mul_pos Kp tp
    upos := dyu.pos
    k_le := cov.2.1
    H_le := cov.2.2.1
    L_le := cov.2.2.2.1
    M_le := cov.2.2.2.2.1
    r_le := cov.2.2.2.2.2.1
    D_le := cov.2.2.2.2.2.2.1
    C_le := cov.2.2.2.2.2.2.2.1
    level_le := cov.2.2.2.2.2.2.2.2.1
    profile_le := cov.2.2.2.2.2.2.2.2.2.1
    match_le := cov.2.2.2.2.2.2.2.2.2.2.1
    fixed := by dsimp only [Config.base,c]; exact fixed
    p_eq := pe
    length_div := ld
    micro_div := dv.trans (dvd_mul_of_dvd_right (dvd_mul_left F g) K)
    width_lb := by dsimp only [Config.base,c]; exact wl
    width_ub := wu
    height := height
  }
  obtain ⟨sub⟩ := device_short kit
  obtain ⟨x,e,r⟩ := rad g' (ng.trans ng') (dy_iff.mpr dy) g (g*F) ge
    (Nat.le_mul_of_pos_right _ fp)
  exact device_assemble c t K f.r C rfl tp Kp cov.2.2.1 cov.2.2.2.2.2.2.2.2.2.2.2 cov.2.1 cov.2.2.2.2.1
    cov.1 nb ge height (by dsimp only [c]; exact fw) sp box sub x e r

private lemma device_proveClaim {k : ℕ} (step : rigid k) {a : ℚ} (ha : 0 < a) (ha' : a < 1) {t : ℕ} (ht : 2^20 ≤ t)
    (tp : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in t.isPowerOfTwo)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in Claim k a t :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Layer Motif Filter Cataly.Assemble in open Fintype (card) in by
  have dt := dy_iff.mpr tp
  obtain ⟨K,C,dK,_,hr⟩ := eventually_radix t dt ht
  obtain ⟨g₀,rad⟩ := eventually_atTop.mp hr
  change Dy K at dK
  have hk : (0 : ℝ) < ↑(K*t : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos dK.pos dt.pos)
  obtain ⟨f,h⟩ := pay_getReady step (one_div_pos.mpr hk)
  have dr : Dy (device_ratio t K f.r) :=
    ((Dy.mul (show Dy 4 from ⟨2,rfl⟩) f.r_pow).mul (dK.mul dt)).mul (show Dy 256 from ⟨8,rfl⟩)
  refine ⟨_,f.M,dy_iff.mp dr,f.m_pos.trans f.m_lt,?_⟩
  filter_upwards [device_covers k t K C f] with B cov
  obtain ⟨R₁,R₂,rate₁,rate₂,u,dyu,T,P,kt,kp'⟩ := device_templates h (le_trans (by decide) cov.1)
  filter_upwards [device_eventual_hpow ha ha' (B^400), device_eventual_hpow ha ha' (f.D*u),
    large_le_atTop (eventually_ge_atTop (2^(B^1000 * (f.D*u + R₁ + R₂ + 1)^100))),
    large_le_atTop (eventually_ge_atTop B),
    large_le_atTop (eventually_ge_atTop g₀)]
    with n width size fixed nb ng
  exact device_available cov step.1 dt.pos dK.pos rad h rate₁ rate₂ dyu kt kp' fixed nb ng width.1 width.2.1
    ((Dy.mul f.D_pow dyu).dvd size.2.2 size.1)

-- Iterate on tag height and account for each precision loss.
private lemma kit_Size_Going_device
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    (g : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.Going i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Nonempty (Layer.Device (s.cfg i)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.layer _ _ _ g.height (s.g_le i) g.tall
    (dy_iff.mp (s.dy_g (i+1))) g.cap_pos g.space

private noncomputable def kit_Reached
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in z.W → ℚ)) (i : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i ∧ ∃ h : Hard z i, ∃ q : Plan h, ∀ v : Fin s.T → z.A,
    s.Err (s.T^600 + i)
      (fun a => ∏ k, x (z.deal v a k)) (fun a => q.val (z.deal v a))

private lemma kit_iterate
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in z.W → ℚ))
    (hx : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Tagged (s.g 0) (s.v 0) (s.w 0) x)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∃ i, kit_Reached x i ∧ s.g i ≤ s.n^3 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  classical
  have a : kit_Reached x 0 := by
    obtain ⟨h,q,e⟩ := start x hx
    exact ⟨s.ok_zero,h,q,fun _ => by simp_rw [e]; exact .refl _⟩
  let i := Nat.findGreatest (kit_Reached x) s.n
  have b : kit_Reached x i := Nat.findGreatest_spec (Nat.zero_le _) a
  refine ⟨i,b, le_of_not_gt fun tall => ?_⟩
  obtain ⟨ok,h,q,e⟩ := b
  have g : s.Going i := ⟨ok,tall⟩
  refine Nat.findGreatest_is_greatest (Nat.lt_succ_self i) g.next.bound ?_
  obtain ⟨box⟩ := kit_Size_Going_device g
  obtain ⟨h',q',e'⟩ := step q g box
  exact ⟨g.next,h',q',fun v => ((e v).trans (e' v)).mono (by omega)⟩

private noncomputable def kit_Align
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size))
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in (p.k = s.k) ∧
  (p.T = s.T) ∧
  (p.P = s.P) ∧
  (p.n = s.n) ∧
  (hpow p.n p.a = s.F) ∧
  (hpow p.n (3*p.a) = s.F^3) ∧
  (hpow p.n (7*p.a) = s.F^7) ∧
  (hpow p.n (10*p.a) = s.F^10) ∧
  (hpow p.n (20*p.a) = s.F^20) ∧
  (p.H * s.D^s.n ∣ s.T) ∧
  (s.T^600 ≤ p.tiny) ∧
  (4 ≤ s.δ * (s.n : ℝ)) ∧
  (∀ g v, 1 ≤ g → g ≤ v →
    Easy (s.n * 2^g * v * g) (TagTape.wt (g := g) (w := v)))

private lemma kit_init
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in z.W → ℚ))
    (hx : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Tagged p.h (p.h * hpow p.n p.a) (p.P * hpow p.n (3*p.a)) x)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Tagged (s.g 0) (s.v 0) (s.w 0) x :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  rw [a.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1, show p.h = s.g 0 by simp [Params.h,a.2.2.2.1,Size.g]] at hx
  obtain ⟨y,hw,e⟩ := hx
  refine ⟨y,hw.mono ?_,e⟩
  simp only [Size.w,Size.x,Size.j,pow_zero,mul_one]
  trop [s.basic]

private lemma kit_easy
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Hard z i))
    (short : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.g i ≤ s.n^3)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Easy (s.n^2001 * s.w i) h.closed :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  apply h.easy_closed short
  rw [Size.R, ← mul_assoc s.n]
  exact a.2.2.2.2.2.2.2.2.2.2.2.2 _ _ (s.g_pos i) (s.g_le_v i)

private lemma kit_S
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in p.S = s.T * s.P * s.F^10 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by rw [Params.S,a.2.1,a.2.2.1,a.2.2.2.2.2.2.2.1]

private lemma kit_S_bits
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in p.S < 2^s.T :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by rw [kit_S a]; trop [s.highT,s.basic]

private lemma kit_S_load
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.n * s.W i ≤ p.S :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by rw [kit_S a]; trop [s.basic,ok.vol]

private lemma kit_parallel
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in p.H ∣ s.r i :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  have h : p.H * s.j i ∣ s.r i * s.j i :=
    (mul_dvd_mul_left _ ok.j_dvd).trans (ok.shape.symm ▸ a.2.2.2.2.2.2.2.2.2.1)
  exact (Nat.mul_dvd_mul_iff_right (s.dy_j i).pos).mp h

private lemma kit_total
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Fintype.card (s.Blk i) * (s.n^2001 * s.w i) ≤
    p.T * p.P * hpow p.n (7*p.a) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  rw [s.card_Blk,a.2.1,a.2.2.1,a.2.2.2.2.2.2.1]
  trop [s.basic,ok.vol]

private lemma kit_thin
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i))
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Hard z i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Thin p.tiny h.O :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in h.thin.mono (by trop [s.Tbig,ok.shape,a.2.2.2.2.2.2.2.2.2.2.1])

private lemma kit_planner
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ((i+1)*s.T^500 + (i+1)*s.T^500) + (i+1)*s.T^500 ≤ p.tiny :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  trop [s.basic,ok.bound,a.2.2.2.2.2.2.2.2.2.2.1]

private lemma kit_relax
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i))
    {Slot : Type} [Finite Slot]
    {x y : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Rail s.k Slot → ℚ)}
    (e : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.Err (s.T^600 + i) x y)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Approx ((2-s.δ/2)*p.E)
      ((p.T*p.P*hpow p.n (20*p.a) : ℕ) : ℤ) ((p.T*p.P*hpow p.n p.a : ℕ) : ℤ) x y :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  refine Approx.mono e ?_ ?_ ?_
  · have d : 0 < s.δ := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) a.2.2.2.2.2.2.2.2.2.2.2.1)
      (Nat.cast_nonneg _)
    have h : ((s.T^600 + i : ℕ) : ℝ) * (2 * s.k) ≤
        s.δ/2 * s.k * ((s.T*s.P : ℕ) : ℝ) := by
      trop only [s.basic,ok.bound,d,a.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [Size.priceBase,Params.E,a.1,a.2.1,a.2.2.1,Nat.cast_mul s.k]
    linarith only [h]
  · rw [Size.denom,a.2.1,a.2.2.1,a.2.2.2.2.2.2.2.2.1]
    trop [s.basic]
  · rw [Size.prec,a.2.1,a.2.2.1,a.2.2.2.2.1,le_sub_iff_add_le]
    trop [s.basic,ok.bound]

private lemma kit_count
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    (ok : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in s.OK i))
    (h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Hard z i)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Fintype.card (Desc p (s.Blk i) h.J h.O) ≤ 2^p.tiny :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  let D := Desc p (s.Blk i) h.J h.O
  have t : Thin s.T (Fin p.T) :=
    .fin (by rw [a.2.1]; exact Nat.lt_two_pow_self.le)
  have e : Fits (s.T+s.T) (fun d : D => d.exponent) := by
    have b (d : D) := d.abs_exponent.trans_lt (kit_S_bits a)
    exact Fits.of_comap _ _ ((Fits.nat fun d => by have := b d; omega).pair
      (.nat fun d => by have := b d; omega))
  refine Thin.card (Fits.of_comap Desc.raw Desc.inj ?_)
  have v := (Thin.pi fun _ => t).fits (fun d : D => d.perm)
  have o := (Thin.pi fun _ => h.thin).fits (fun d : D => d.opt)
  refine (v.pair (o.pair e)).mono ?_
  rw [Fintype.card_prod,s.card_Blk,h.card]
  trop [s.Tbig,ok.shape,a.2.2.2.2.2.2.2.2.2.2.1]

private noncomputable def kit_Size_reframe
    (s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)) (k T : ℕ)
    (hk : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in k = s.k))
    (ht : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in T = s.T)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in { s with
    k := k
    T := T
    basic := by rw [hk,ht]; exact s.basic
    mid := by rw [ht]; exact s.mid
    dyT := by rw [ht]; exact s.dyT
    linkage := by rw [hk]; exact s.linkage
    room := by rw [ht]; exact s.room
    layer := by rw [hk]; exact s.layer
    splice := by rw [hk]; exact s.splice }

private lemma kit_Size_reframe_eq
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {k T : ℕ}
    (hk : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in k = s.k))
    (ht : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in T = s.T)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in kit_Size_reframe s k T hk ht = s :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by subst k T; rfl

private lemma kit_Plan_dispatch
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port s)}
    {h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Hard z i)}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Plan h))
    {D : Type} [Fintype D]
    [(open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in View D)]
    {label : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in q.Path → D)}
    (w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Runs ((i+1)*s.T^500) label)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∃ desc : D → ℚ,
      Easy ((i+1)*s.T^500 + (i+1)*s.T^500 + (i+1)*s.T^500) desc ∧
      ∀ f : D → ℚ, ∑ d, desc d * f d =
        ∑ y, if q.act y then f (label y) else 0 :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  classical
  have r : Runs ((i+1)*s.T^500) (fun y => decide (q.act y = true)) := by
    simp only [Bool.decide_eq_true]
    exact Reads.map q.run Wired.id.fst
  refine ⟨_,(q.box.easy.filter_runs r).map_runs w,fun f => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

private noncomputable def kit_frame
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in kit_Size_reframe s p.k p.T a.1 a.2.1

private lemma kit_normalized
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in kit_Align (kit_frame a) p :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by rw [kit_frame,kit_Size_reframe_eq]; exact a

private lemma kit_blocks
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)} {i : ℕ}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p)
    {z : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Port (kit_frame a))}
    {h : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Hard z i)}
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Plan h))
    (ok : (kit_frame a).OK i) (short : (kit_frame a).g i ≤ (kit_frame a).n^3) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∃ b : Blocks p z.W, b.val = q.val :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  let D := Desc p ((kit_frame a).Blk i) h.J h.O
  let label (y : q.Path) : D :=
    ⟨Function.uncurry (q.atW y),q.opt y,q.exp y,q.perm y,
      (q.bound y).trans (kit_S_load (kit_normalized a) ok)⟩
  have w : Runs ((i+1)*(kit_frame a).T^500) label := by
    exact reads_comap Desc.raw Desc.inj (Reads.map q.run
      (.pair (.pi fun t : (kit_frame a).Blk i × h.J =>
        (Wired.id.snd.snd.app t.1).snd.snd.app t.2)
        (.pair (.pi fun b => (Wired.id.snd.snd.app b).snd.fst) Wired.id.snd.fst)))
  obtain ⟨desc,e,k⟩ := kit_Plan_dispatch q w
  let b : Blocks p z.W := {
    I := (kit_frame a).Blk i
    J := h.J
    O := h.O
    dvd := by rw [Size.card_Blk]; exact kit_parallel (kit_normalized a) ok
    shape := by rw [Size.card_Blk,h.card]; exact ok.shape
    ker := h.closed
    cost := _
    easy := kit_easy (kit_normalized a) h short
    size := kit_total (kit_normalized a) ok
    desc := desc
    easy_desc := e.mono (kit_planner (kit_normalized a) ok)
    thin := kit_thin (kit_normalized a) ok h
    count := kit_count (kit_normalized a) ok h
  }
  refine ⟨b,funext fun x => ?_⟩
  exact k (fun d => 2^d.exponent * ∏ i, h.closed (d.opt i,fun j => x (d.perm (i,j))))

private lemma kit_elim
    {s : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Size)}
    {p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Params)}
    (a : kit_Align s p) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in Elim p (s.δ/2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  rename_i Slot A _ _ _
  intro slot x hx
  classical
  let z : Port (kit_frame a) := {
    Slot := Slot
    A := A
    card := slot.trans (kit_normalized a).2.2.1
  }
  obtain ⟨j,⟨ok,h,q,e⟩,short⟩ := kit_iterate (z := z) x (kit_init (z := z) (kit_normalized a) x hx)
  obtain ⟨b,w⟩ := kit_blocks a q ok short
  refine ⟨b,fun v => ?_⟩
  erw [w]
  exact kit_relax (kit_normalized a) ok (e v)

private lemma kit_scales (k C B b : ℕ) {a : ℚ} (ha : 0 < a) (ha' : a < 1) (hb : 100 < (b:ℚ)*a) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∀ᶠ n in large,
      let p : Params := ⟨k,a,0,0,n⟩
      let F := hpow n a
      let D : ℕ := 2^(n^2)
      n ≤ F ∧ ((n^100)^40 ≤ F ∧ F ≤ p.T ∧ (p.T^100)^40 ≤ p.P) ∧
      (p.P^8 < 2^((2^n)^2) ∧ (2^n)^2 ≤ p.T ∧
        2^(2^n) * (2^n * F) ≤ p.P * F^3) ∧
      (16 * B^100 * (C * F^5)^k ≤ D ∧ 2^(100*n) ≤ F^b) ∧
      (p.H * 2^(n^3) ∣ p.T ∧ (p.T^100)^6 ≤ p.tiny) ∧
      (hpow n (3*a) = F^3 ∧ hpow n (7*a) = F^7 ∧ hpow n (10*a) = F^10 ∧
        hpow n (20*a) = F^20) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  grow

private lemma kit_large_ge (x : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∀ᶠ n in large, x ≤ n :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in (eventually_ge_atTop x).filter_mono large_le_atTop

private lemma kit_large_slack {δ : ℝ} (hd : 0 < δ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∀ᶠ n : ℕ in large, 4 ≤ δ * (n:ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  obtain ⟨m,h⟩ := exists_nat_gt (4 / δ)
  exact (kit_large_ge m).mono fun _ t =>
    ((div_lt_iff₀' hd).mp (h.trans_le (Nat.cast_le.mpr t))).le

private lemma kit_catalytic (k : ℕ) (h : rigid k) (a : ℚ) (ha : 0 < a) (ha' : a < 1) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in large, ∀ s c, Elim ⟨k,a,s,c,n⟩ d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Cataly Assemble Filter in by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (20:ℚ) (100/a))
  rw [max_lt_iff,div_lt_iff₀ ha] at hb
  have b20 : 20 ≤ b := by exact_mod_cast hb.1.le
  have bp : 0 < b := lt_of_lt_of_le (by decide) b20
  obtain ⟨C,M,powC,pm,ev⟩ :=
    device_proveClaim h ha ha' (Nat.pow_le_pow_right (by decide) b20)
      (dy_iff.mp (.bit b))
  have dyC := dy_iff.mpr powC
  obtain ⟨δ,hd,L,splice⟩ := Splice.existence h.1 pm dyC.pos
  obtain ⟨K,tag⟩ := easy_tag
  obtain ⟨B,evB,kB,CB,ZB⟩ := (ev.and ((eventually_ge_atTop k).and
    ((eventually_ge_atTop C).and (eventually_ge_atTop (2^100))))).exists
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [kit_scales k C B b ha ha' hb.2, evB,
    kit_large_ge B, kit_large_ge L, kit_large_ge K, kit_large_ge matchConst,
    large_dvd bp, kit_large_slack hd] with n hy layer Bn Ln Kn mat dvd slack
  obtain ⟨NF,sep,⟨high,mid,kit_init⟩,⟨link,rate⟩,⟨room,tiny⟩,third,seventh,tenth,twentieth⟩ := hy
  intro t c
  let p : Params := ⟨k,a,t,c,n⟩
  have room' : p.H * (2^(n^2))^n ∣ p.T := by
    rw [← pow_mul]; exact room
  have LF : L ≤ hpow n a := Ln.trans NF
  have separate : n^4000 ≤ hpow n a ∧ hpow n a ≤ p.T ∧ p.T^4000 ≤ p.P := by
    simp only [p,Params.T,Params.P,← pow_mul] at sep ⊢
    simpa only [mul_assoc, show 100 * 40 = (4000:ℕ) by decide] using sep
  have scaleTiny : p.T^600 ≤ p.tiny := by
    simp only [p,Params.T,Params.tiny,← pow_mul] at tiny ⊢
    simpa only [mul_assoc, show 100 * 6 = (600:ℕ) by decide] using tiny
  let s : Size := {
    k := k
    C := C
    M := M
    B := B
    Z := 2^100
    b := b
    δ := δ
    n := n
    T := p.T
    P := p.P
    F := hpow n a
    D := 2^(n^2)
    basic := ⟨⟨⟨h.1,kB⟩,dyC.pos,CB⟩,⟨⟨le_rfl,ZB⟩,Bn⟩,separate⟩
    high := high
    mid := mid
    initial := kit_init
    dyT := .bit _
    dyP := .bit _
    dyF := .bit _
    dyD := .bit _
    dyC := dyC
    dyZ := .bit _
    linkage := link
    room := (dvd_mul_left ..).trans room'
    pos := bp
    aligned := dvd
    rate := by rw [← pow_mul]; exact rate
    layer := layer
    splice := fun ℓ hℓ => splice ℓ (LF.trans hℓ)
    matcher := mat
  }
  refine @kit_elim s p
    ⟨rfl,rfl,rfl,rfl,rfl,third,seventh,tenth,twentieth,room',(by dsimp only [s]; exact scaleTiny),slack,?_⟩
  exact fun g v h1 h2 => (tag g v h1 h2).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Kn)))

-- Sum over assignments, exponents and cables on the original side of the comparison.
private noncomputable def diag_logFix
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in 2*p.B + card p.CableRows * p.H

private noncomputable def diag_coeff
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape))
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in (p.Call × p.Cables))) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in f.score t q.1 * 2 ^ q.1.1.2.val

private noncomputable def diag_coeffSize
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.D * p.h + 10*p.c*p.E

private noncomputable def diag_den
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.T*p.P*hpow p.n (20*p.a) + diag_coeffSize p

private lemma diag_play_eq
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Kernel))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Rails)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.play w (f.score t) t x =
      ∑ q ∈ (@Finset.univ _ (instFintypeProd p.Call p.Cables)), diag_coeff p f t q * ∏ i, w (p.setupWorker t x q.1 q.2 i) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  classical
  rw [play, Fintype.sum_prod_type (α₁ := p.Call)]
  simp_rw [emit, agg, ← mul_assoc, Finset.mul_sum]
  rfl

private lemma diag_replay_eq
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (b : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Blocks))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Rails)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.replay b f t x = ∑ q ∈ (@Finset.univ _ (instFintypeProd p.Call p.Cables)), diag_coeff p f t q * b.val (p.setupWorker t x q.1 q.2) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  classical
  rw [replay, Fintype.sum_prod_type,
    Fintype.sum_prod_type (α₁ := p.Call), Fintype.sum_prod_type (α₂ := p.Instr)]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  simp only [Cataly.Blocks.val,body,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun c ↦ Fintype.sum_congr _ _ fun d ↦ ?_
  simp only [diag_coeff,adjustExp,chunk]
  rw [zpow_add₀ (by decide)]
  ac_rfl

private lemma diag_count
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (head : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Headroom)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in @Fintype.card _ (instFintypeProd p.Call p.Cables) ≤ 2 ^ diag_logFix p :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  classical
  rw [Fintype.card_prod, diag_logFix, pow_add]
  refine Nat.mul_le_mul head.calls.card ?_
  rw [Fintype.card_fun,Fintype.card_fun,p.card_lanes,Fintype.card_bool,pow_mul]

private lemma diag_coeff_ok
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape))
    (q : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in (p.Call × p.Cables))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in High (-(diag_coeffSize p : ℤ)) (diag_coeff p f t q) ∧ PowBd (diag_coeffSize p) (diag_coeff p f t q) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  have := Set.mem_Icc.mp q.1.1.2.property
  unfold diag_coeff diag_coeffSize
  exact ⟨((f.intVal _ _).high.mul High.two_zpow).mono (by omega),
    ((f.bound _ _).mul PowBd.two_zpow).mono (by omega)⟩

private noncomputable def diag_sockets
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (y : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Assign))
    (x : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Rails)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Rail p.k (p.Worker × p.RailSlot) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in fun i d s ↦ p.railVal y x s.1 i d s.2

private lemma diag_local_sockets
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (y : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Assign))
    (i : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Fin p.k))
    (d : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Bool))
    (x x' : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Rails))
    (h : x i d = x' i d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in diag_sockets p y x i d = diag_sockets p y x' i d :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  funext ⟨w,s,hi,l,o⟩
  simp only [diag_sockets, railVal,h]

private noncomputable def diag_loss
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params)) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in diag_coeffSize p + diag_logFix p

private noncomputable def diag_price
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (d : ℝ) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in (2-d)*p.E + diag_logFix p * (2*(p.k : ℝ))

private lemma diag_approx
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (head : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Headroom))
    (w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Kernel))
    (b : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Blocks))
    (d : ℝ)
    (acc : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in b.Accurate d w))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Approx (diag_price p d) (diag_den p) (((p.T*p.P*hpow p.n p.a : ℕ) : ℤ) - diag_loss p)
      (p.play w (f.score t) t) (p.replay b f t) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  classical
  let : Fintype (p.Call × p.Cables) := instFintypeProd p.Call p.Cables
  rw [funext (diag_play_eq p w f t), funext (diag_replay_eq p b f t),
    diag_loss, diag_den, Int.natCast_add, Int.natCast_add, ← sub_sub]
  refine Approx.sum (diag_count p head) fun q ↦ ?_
  obtain ⟨hc,bc⟩ := diag_coeff_ok p f t q
  exact ((acc (p.privateVal t q.1.2 q.2)).pre _ (diag_local_sockets p q.1.1.1)).scale hc bc

private noncomputable def diag_Room
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in (p.c ≤ card p.ExtSlot) ∧
  (p.c * diag_den p ≤ (card p.ExtSlot)^2) ∧
  (2*p.c*p.E + diag_loss p ≤ p.T*p.P*hpow p.n p.a) ∧
  (p.c * card p.ExtSlot + 1 ≤ 2*p.c*p.E) ∧
  (2^p.s * (diag_logFix p + p.D + 1) ≤ 2 * (p.T*p.P))

private lemma diag_room :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in EventuallySized diag_Room :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  intro k a s c hk ha ha' hc
  abegin n =>
    intro p h
    have ext : card p.ExtSlot = p.T*p.P - p.D := by have := h.ext; omega
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [ext]
      grow
    · rw [ext]
      grow [diag_den,diag_coeffSize]
    · unfold diag_loss diag_logFix
      simp only [CableRows, Worker, CableBase, Fintype.card_prod, Fintype.card_fin]
      grow [cableRows, diag_coeffSize]
    · have e : card p.ExtSlot ≤ p.E :=
        (Nat.le_add_right _ p.D).trans (by rw [h.ext]; exact Nat.le_mul_of_pos_left _ hk)
      have g : 1 ≤ p.c * p.E := by grow
      rw [mul_assoc, two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ e) g
    · have e : 2^p.s * (2*p.B+p.D+1) ≤ p.T*p.P := by grow
      rw [two_mul (p.T*p.P)]
      refine le_trans ?_ (Nat.add_le_add e h.cable.le)
      rw [← mul_add]
      unfold diag_logFix
      exact le_of_eq (by ac_rfl)

private lemma diag_gap_arith (tp ext D k log d factor : ℝ) (split : ext + D = tp) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hl : 0 ≤ log) (small : factor * (log + D + 1) ≤ 2 * tp) (hd : 0 < d) (rate : 8 ≤ factor * d) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in (2-d)*(k*tp) + log * (2*k) + 2*k ≤ (2-d/2)*k*ext :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  subst tp
  have h : 4*(log+D+1) ≤ d*(ext+D) := by
    have hn : 0 ≤ log+D+1 := by linarith
    linarith [mul_le_mul_of_nonneg_right rate hn,
      mul_le_mul_of_nonneg_right small hd.le]
  have e : (2-d)*(ext+D) + log*2 + 2 ≤ (2-d/2)*ext := by
    linarith [mul_nonneg hd.le hD]
  linarith [mul_le_mul_of_nonneg_right e hk]

private lemma diag_gap
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.SocketSizes))
    (hr : diag_Room p) (d : ℝ) (hd : 0 < d)
    (rate : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in 8 ≤ (2:ℝ)^p.s * d)) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in diag_price p d + 2*p.k ≤ (2-d/2)*p.k*(card p.ExtSlot) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  rw [diag_price,E,Nat.cast_mul]
  exact diag_gap_arith _ _ p.D _ _ _ _
    (by exact_mod_cast hs.ext) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hr.2.2.2.2) hd rate

private lemma diag_saved
    (p : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Params))
    (hs : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.SocketSizes))
    (hr : diag_Room p) (d : ℝ) (hd : 0 < d)
    (rate : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in 8 ≤ (2:ℝ)^p.s * d))
    (head : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Headroom))
    (w : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Kernel))
    (b : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Blocks))
    (acc : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in b.Accurate d w))
    (f : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Front))
    (t : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in p.Tape))
    (through : (open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in ∀ x, Through (2*p.c*p.E) (p.replay b f t x)
      (p.play w (f.score t) t x - railId x))) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in Approx (k := p.k) ((2-d/2)*p.k*(card p.ExtSlot)) (diag_den p)
      ((p.c * card p.ExtSlot : ℕ) : ℤ)
      (railId (Slot := p.ExtSlot)) (fun _ ↦ 0) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  have endgame :=
    ((diag_approx p head w b d acc f t).mono le_rfl le_rfl
      (show (2:ℤ)*p.c*p.E ≤ _ by rw [le_sub_iff_add_le]; exact_mod_cast hr.2.2.1)).trans
        (Approx.of_through through)
  exact (endgame.mono (diag_gap p hs hr d hd rate) le_rfl
    (show ((p.c * card p.ExtSlot : ℕ) : ℤ) ≤ _ by
      rw [le_sub_iff_add_le]; exact_mod_cast hr.2.2.2.1)).congr (by intro; simp)

-- Only the ports use the missing target. Only the catalytic estimate needs rigidity.
private lemma gapAtWidth {N k : ℕ} (hole : missing N) (frame : rigid k) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in RailSaving k :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD Flat Dim in open Params Filter in open Fintype (card) in open scoped Classical in by
  classical
  obtain ⟨a, ha, ha', noncat⟩ := clock_conclude hole frame.1
  obtain ⟨d,hd,elim⟩ := kit_catalytic k frame a ha
    (ha'.trans (by norm_num))
  refine ⟨d/2, half_pos hd, ?_⟩
  intro c hc
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (8/d) (show (1:ℝ) < 2 by norm_num)
  have rate := (div_le_iff₀ hd).mp hs.le
  have r := eventually_reflection k a s c ha (ha'.trans (by norm_num))
  have nc := noncat s c hc
  have head := eventually_headroom k a s c frame.1 ha ha' hc
  have ready := eventually_static k a s c frame.1 ha ha' hc
  have diag := eventually_diagonal k a s c frame.1 ha ha' hc
  have scale := diag_room k a s c frame.1 ha ha' hc
  obtain ⟨n,h⟩ := ((((((r.and nc).and head).and ready).and diag).and scale).and elim).exists
  let p := Params.mk k a s c n
  rcases h with ⟨⟨⟨⟨⟨⟨⟨sizes,side,w,tag,ref⟩,nc⟩,head⟩,ready⟩,diag⟩,scale⟩,elim⟩
  obtain ⟨b,acc⟩ := elim s c sizes.rail w tag
  obtain ⟨f⟩ := getFront sizes (head sizes) side
  obtain ⟨t,through⟩ := diag sizes (head sizes) w ref nc b f (ready sizes b f)
  have hr := scale sizes
  exact ⟨p.ExtSlot, inferInstance, hr.1, diag_den p, hr.2.1,
    diag_saved p sizes hr d hd rate (head sizes) w b acc f t through⟩

-- A positive distance already starts the family of admissible tuples.
private lemma firstLine (seed : GaussianFoundations.Seed.Claim) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in Allowed (@euclid 1) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in by
  obtain ⟨F,hF,strict⟩ := nonTree seed
  have pos : ∃ a b, 0 < F.dist a b := by
    by_contra! h
    linarith only [strict.1, h 0 2, h 1 3, F.dist_nonneg 0 1, F.dist_nonneg 2 3]
  obtain ⟨a,b,p⟩ := pos
  let f (x : Fin 1 → Bool) := if x 0 then a else b
  have ok := metric_pull ((allowed_iff _).mpr ⟨F,hF,rfl⟩) f
  refine metric_of_cube zero_lt_one ok (pow_pos p 2) ?_
  intro x y
  rw [Fin.sum_univ_one]
  unfold f
  cases x 0 <;> cases y 0 <;> simp [F.dist_comm b a]

-- Minimize the number of ordered off-diagonal nonzero Gram entries.
-- The ambient coordinate count is just one part of a witness.
private noncomputable def frameDot {k : ℕ} (v w : Fin k → ℝ) : ℝ :=
  ∑ t, v t * w t

private noncomputable def clashes {N k : ℕ} (v : Fin N → Fin k → ℝ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ frameDot (v p.1) (v p.2) ≠ 0

private def attainable (N m : ℕ) : Prop :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in
  ∃ k : ℕ, 0 < k ∧ Allowed (@euclid k) ∧ ∃ v : Fin N → Plane k,
    (∀ i, frameDot (v i) (v i) = 1) ∧ (clashes v).card = m

private lemma frameNorm {N k : ℕ} (v : Fin N → Fin k → ℝ)
    (unit : ∀ i, frameDot (v i) (v i) = 1)
    (ortho : ∀ i j, i ≠ j → frameDot (v i) (v j) = 0) (x : Fin N → ℝ) :
    (∑ t, (∑ i, x i * v i t)^2) = ∑ i, (x i)^2 := by
  calc
    _ = ∑ t, ∑ i, ∑ j, (x i * x j) * (v i t * v j t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (x i * x j) * frameDot (v i) (v j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_eq_single i, unit, mul_one, pow_two]
      exact fun j h => by rw [ortho i j (Ne.symm h), mul_zero]

private lemma framePull {N k : ℕ} (v : Fin N → Fin k → ℝ)
    (unit : ∀ i, frameDot (v i) (v i) = 1)
    (ortho : ∀ i j, i ≠ j → frameDot (v i) (v j) = 0) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in
      Allowed (@euclid k) → Allowed (@euclid N) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in by
  intro h
  let f (x : Plane N) (t : Fin k) := ∑ i, x i * v i t
  have eq : (fun x y => euclid (f x) (f y)) = @euclid N := by
    funext x y
    rw [← sq_eq_sq₀ Plane.nonneg Plane.nonneg, Plane.sq, Plane.sq]
    simp only [f, ← Finset.sum_sub_distrib, ← sub_mul]
    exact frameNorm v unit ortho (fun i => x i - y i)
  exact eq ▸ metric_pull h f

-- Use a transverse direction for exactly one member of a clashing pair.
private lemma fewerClashes {N k : ℕ} (v : Fin N → Fin k → ℝ)
    (unit : ∀ i, frameDot (v i) (v i) = 1)
    (i j : Fin N) (ne : i ≠ j) (bad : frameDot (v i) (v j) ≠ 0) :
    ∃ w : Fin N → Fin (k+1) → ℝ, (∀ a, frameDot (w a) (w a) = 1) ∧
      (clashes w).card < (clashes v).card := by
  let w (a : Fin N) : Fin (k+1) → ℝ :=
    if a = i then Fin.cons 1 (fun _ => 0) else Fin.cons 0 (v a)
  have dot (a b : Fin N) : frameDot (w a) (w b) =
      if a = i then (if b = i then 1 else 0)
      else (if b = i then 0 else frameDot (v a) (v b)) := by
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [w, ha, hb, frameDot, Fin.sum_univ_succ]
  refine ⟨w, fun a => by rw [dot]; by_cases ha : a = i <;> simp [ha,unit], ?_⟩
  apply Finset.card_lt_card
  constructor
  · rintro ⟨a,b⟩ h
    simp only [clashes, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨hab,h⟩ := h
    rw [dot] at h
    by_cases ha : a = i
    · have hb : b ≠ i := by rintro rfl; exact hab ha
      simp [ha,hb] at h
    by_cases hb : b = i
    · simp [ha,hb] at h
    exact ⟨hab,by simpa [ha,hb] using h⟩
  · intro sub
    have old : (i,j) ∈ clashes v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,bad⟩
    have q := (Finset.mem_filter.mp (sub old)).2.2
    exact q (by simp [dot,Ne.symm ne])

-- Parallel sheets in an allowed space give two faces of a cube. Its filled
-- metric realizes the improved tuple, contradicting minimality of its cost.
private lemma rigidAtMinimum {N k : ℕ} (hk : 0 < k) (v : Fin N → Fin k → ℝ)
    (unit : ∀ i, frameDot (v i) (v i) = 1)
    (minim : ∀ m, attainable N m → (clashes v).card ≤ m)
    (i j : Fin N) (ne : i ≠ j) (bad : frameDot (v i) (v j) ≠ 0) :
    rigid k :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in by
  refine ⟨hk, ?_⟩
  intro X mx cx complete f g allowed hf hg h
  obtain ⟨z,e⟩ := axis_parallel_layers hf hg h
  refine ⟨z, ?_⟩
  by_contra hne
  obtain ⟨w,uw,lt⟩ := fewerClashes v unit i j ne bad
  apply (minim (clashes w).card ?_).not_gt lt
  refine ⟨_, Nat.succ_pos k, ?_, w, uw, rfl⟩
  let r := dist (f 0) (g z)
  let face (b : Bool) : Plane k → X := if b then fun x => g (z+x) else f
  have d (a b : Bool) x y : dist (face a x) (face b y)^2 =
      (if a=b then 0 else r^2) + euclid x y ^ 2 := by
    cases a <;> cases b <;> simp [face,hf _,hg _,e,r]
    rw [dist_comm,e,Plane.comm y x]
  let c (x : Fin (k+1) → Bool) :=
    face (x 0) (Plane.corner (r/2) (fun a => x a.succ))
  refine metric_of_cube (Nat.succ_pos k) (metric_pull allowed c) (pow_pos (dist_pos.mpr hne) 2) ?_
  intro x y
  rw [Fin.sum_univ_succ,d,Plane.corner_dist,show 2*(r/2) = r by ring]

private lemma allDirections (seed : GaussianFoundations.Seed.Claim) (N : ℕ) :
    open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in Allowed (@euclid N) :=
  open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in by
  classical
  have start : ∃ m, attainable N m := by
    let v : Fin N → Plane 1 := fun _ _ => 1
    exact ⟨_,1,zero_lt_one,firstLine seed,v,fun _ => by simp [v,frameDot],rfl⟩
  obtain ⟨k,hk,ok,v,unit,eq⟩ := Nat.find_spec start
  have minim (m) (hm : attainable N m) : (clashes v).card ≤ m :=
    eq.trans_le (Nat.find_min' start hm)
  by_cases orth : ∀ i j, i ≠ j → frameDot (v i) (v j) = 0
  · exact framePull v unit orth ok
  push Not at orth
  obtain ⟨i,j,ne,bad⟩ := orth
  have frame := rigidAtMinimum hk v unit minim i j ne bad
  by_contra no
  exact rail_no_rail_saving hk ok (gapAtWidth (N := N) ⟨Nat.zero_lt_of_lt i.isLt,no⟩ frame)

theorem frozenCore : Frozen.Statement := by
  intro seed N
  exact open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat Dim in by
    change ∃ G : TF (Plane.E N) ℚ, G.Modular ∧ G.dist = dist
    apply (allowed_iff _).mp
    simpa using metric_pull (allDirections seed N) Plane.emb.symm
