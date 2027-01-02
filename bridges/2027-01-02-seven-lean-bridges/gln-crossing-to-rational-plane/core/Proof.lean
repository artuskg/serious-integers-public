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

-- Parametrize the diagonal by arclength, clipping beyond its endpoints.
private lemma segmentData {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] (a c : X) (h : 0 < dist a c) :
    ∃ σ : ℝ → X, σ 0 = a ∧ σ (dist a c) = c ∧ LipschitzWith 1 σ ∧
      (∀ u ∈ Set.Icc 0 (dist a c), ∀ v ∈ Set.Icc 0 (dist a c), dist (σ u) (σ v) = |u-v|) ∧
      (∀ z, ConvexOn ℝ (Set.Icc 0 (dist a c)) (fun t => dist (σ t) z)) := by
  let L := dist a c
  have hp : 0 < L := h
  let σ (t : ℝ) := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix (t / L) a c
  have mem (t : ℝ) (ht : t ∈ Set.Icc 0 L) : t / L ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  have norm (u v : ℝ) : |u/L - v/L| * dist a c = |u-v| := by
    rw [← sub_div,abs_div,abs_of_pos hp]
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨σ, by simp [σ], by simp [σ,L,h.ne'], ?_, ?_, ?_⟩
  · have clip : LipschitzWith 1 OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.clip := by
      unfold OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.clip
      simpa using (LipschitzWith.const (α := ℝ) (0:ℝ)).max
        ((LipschitzWith.const (1:ℝ)).min LipschitzWith.id)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have e := clip.dist_le_mul (u/L) (v/L)
    simp only [Real.dist_eq, NNReal.coe_one,one_mul] at e
    unfold σ
    rw [← OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix_clip (u/L), ← OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix_clip (v/L), OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_mix (OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.clip_mem _) (OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.clip_mem _),
      NNReal.coe_one,one_mul,Real.dist_eq]
    exact (mul_le_mul_of_nonneg_right e h.le).trans_eq (norm u v)
  · intro u hu v hv
    exact (OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_mix (mem u hu) (mem v hv) a c).trans (norm u v)
  · intro z
    refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv r s hr hs hrs
    have h' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs, by linarith⟩
    have eq : σ (r • u + s • v) = OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix s (σ u) (σ v) := by
      unfold σ
      rw [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix_mix (mem u hu) (mem v hv) h']
      congr 1
      simp only [smul_eq_mul, show 1-s=r by linarith]
      ring
    dsimp only
    rw [eq,smul_eq_mul,smul_eq_mul,dist_comm _ z,dist_comm (σ u),dist_comm (σ v),show r = 1-s by linarith]
    exact OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_le h' z (σ u) (σ v)

-- At the balance point of b, at least one vertex strictly clears both cones.
private lemma strictGap {X : Type} [MetricSpace X] {a b c y : X} (h : StrictFour dist a b c y)
    (σ : ℝ → X) (ha : σ 0 = a) (hc : σ (dist a c) = c) :
    ∃ z : X, ∃ t ∈ Set.Ioo 0 (dist a c),
      dist (σ 0) z - t < dist (σ t) z ∧ dist (σ (dist a c)) z - (dist a c - t) < dist (σ t) z := by
  let t := (dist a c + dist a b - dist b c) / 2
  have ht : 0 ≤ t := by
    unfold t
    linarith [dist_triangle b a c,dist_comm a b]
  have ht' : t ≤ dist a c := by
    unfold t
    linarith [dist_triangle a c b,dist_comm b c]
  have balance : dist a b - t = dist c b - (dist a c - t) := by
    rw [dist_comm c b]
    unfold t
    ring
  have existsGap : ∃ z, dist a z - t < dist (σ t) z ∧
      dist c z - (dist a c - t) < dist (σ t) z := by
    by_cases yes : dist a b - t < dist (σ t) b
    · exact ⟨b,yes,balance ▸ yes⟩
    have tri := dist_triangle b (σ t) y
    rw [dist_comm b (σ t)] at tri
    obtain ⟨h1,h2⟩ := h
    have e := dist_comm b c
    exact ⟨y,by linarith,by linarith⟩
  obtain ⟨z,u,v⟩ := existsGap
  have left : 0 < t := ht.lt_of_ne fun eq => by
    rw [← eq,ha,sub_zero] at u
    exact lt_irrefl _ u
  have right : t < dist a c := ht'.lt_of_ne fun eq => by
    rw [eq,hc,sub_self,sub_zero] at v
    exact lt_irrefl _ v
  exact ⟨z,t,⟨left,right⟩,by rwa [ha],by rwa [hc]⟩

private lemma pickSlope {L : ℝ} {h : ℝ → ℝ} (hlip : LipschitzWith 1 h)
    (hc : ConvexOn ℝ (Set.Icc 0 L) h) (hn : ∀ u, 0 ≤ h u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 L) (hl : h 0 - t < h t) (hr : h L - (L - t) < h t)
    (hL : L ≤ h 0 + h L) :
    ∃ u ∈ Set.Ioo 0 L, ∃ s : ℝ, HasDerivAt h s u ∧ 0 < h u ∧ -1 < s ∧ s < 1 := by
  let V := Set.Ioo 0 L ∩ ({u | h 0 - u < h u} ∩ {u | h L - (L-u) < h u})
  have op : IsOpen V := isOpen_Ioo.inter ((isOpen_lt (by fun_prop) hlip.continuous).inter
    (isOpen_lt (by fun_prop) hlip.continuous))
  obtain ⟨u,hu,hv⟩ := (MeasureTheory.Measure.dense_of_ae hlip.ae_differentiableAt_real).exists_mem_open
    op ⟨t,ht,hl,hr⟩
  change DifferentiableAt ℝ h u at hu
  obtain ⟨⟨u0,uL⟩,l,r⟩ := hv
  change h 0 - u < h u at l
  change h L - (L-u) < h u at r
  have inside : u ∈ Set.Icc 0 L := ⟨u0.le,uL.le⟩
  have pos : 0 < L := u0.trans uL
  have lo := hc.slope_le_of_hasDerivAt ⟨le_rfl,pos.le⟩ inside u0 hu.hasDerivAt
  have hi := hc.le_slope_of_hasDerivAt inside ⟨pos.le,le_rfl⟩ uL hu.hasDerivAt
  rw [slope_def_field,sub_zero] at lo
  rw [slope_def_field] at hi
  refine ⟨u,⟨u0,uL⟩,_,hu.hasDerivAt,?_,?_,?_⟩
  · exact (hn u).lt_of_ne fun e => by linarith
  · exact lt_of_lt_of_le ((lt_div_iff₀ u0).mpr (by linarith)) lo
  · exact lt_of_le_of_lt hi ((div_lt_iff₀ (sub_pos.mpr uL)).mpr (by linarith))

private lemma findSegment {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {a b c y : X}
    (h : StrictFour dist a b c y) :
    ∃ (σ : ℝ → X) (z : X) (L u s : ℝ), u ∈ Set.Ioo 0 L ∧
      (∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) ∧
      HasDerivAt (fun t => dist (σ t) z) s u ∧ 0 < dist (σ u) z ∧ -1 < s ∧ s < 1 := by
  have pos : 0 < dist a c := by
    apply dist_pos.mpr
    rintro rfl
    have e := h.1
    rw [dist_self] at e
    linarith [dist_triangle b a y,dist_comm b a]
  obtain ⟨σ,ha,hc,hlip,hiso,conv⟩ := segmentData a c pos
  obtain ⟨z,t,ht,hl,hr⟩ := strictGap h σ ha hc
  have lip : LipschitzWith 1 (fun t => dist (σ t) z) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq]
    exact (abs_dist_sub_le (σ u) (σ v) z).trans (hlip.dist_le_mul u v)
  have le : dist a c ≤ dist (σ 0) z + dist (σ (dist a c)) z := by
    rw [ha,hc,dist_comm c z]
    exact dist_triangle _ _ _
  obtain ⟨u,hu,s,hs⟩ := pickSlope lip (conv z) (fun _ => dist_nonneg) ht hl hr le
  exact ⟨σ,z,_,u,s,hu,hiso,hs⟩

-- Use the interpolation fraction itself as the scale parameter.
private noncomputable def rightZero : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

private lemma toZero : Filter.Tendsto (fun e => e) rightZero (nhds (0:ℝ)) :=
  Filter.tendsto_id.mono_left nhdsWithin_le_nhds

private lemma scales : ∀ᶠ e in rightZero, 0 < e ∧ e ≤ 1 := by
  have he : ∀ᶠ e in rightZero, e ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  exact he.and (toZero.eventually (ge_mem_nhds zero_lt_one))

private lemma shift (u a : ℝ) :
    Filter.Tendsto (fun e => u + e*a) rightZero (nhds u) := by
  simpa using (toZero.mul_const a).const_add u

private lemma inRange {u L : ℝ} (hu : u ∈ Set.Ioo 0 L) (a : ℝ) :
    ∀ᶠ e in rightZero, u + e*a ∈ Set.Icc 0 L :=
  (shift u a).eventually (Icc_mem_nhds hu.1 hu.2)

private noncomputable def secantBound (h : ℝ → ℝ) (u a b e : ℝ) : ℝ :=
  (1-e)*(a-b)^2 + e⁻¹ * (h (u+e*a)^2 - h (u+e*b)^2) + h (u+e*b)^2

private noncomputable def profile (r s a b : ℝ) : ℝ :=
  (a-b)^2 + 2*r*s*(a-b) + r^2

private lemma heightLimit {h : ℝ → ℝ} {u s : ℝ} (hs : HasDerivAt h s u) (b : ℝ) :
    Filter.Tendsto (fun e => h (u+e*b)^2) rightZero (nhds (h u ^ 2)) :=
  (hs.continuousAt.tendsto.comp (shift u b)).pow 2

private lemma boundLimit {h : ℝ → ℝ} {u s : ℝ} (hs : HasDerivAt h s u) (a b : ℝ) :
    Filter.Tendsto (secantBound h u a b) rightZero (nhds (profile (h u) s a b)) := by
  have slope (c : ℝ) : HasDerivAt (fun e => h (u+e*c)) (s*c) 0 := by
    have d : HasDerivAt (fun e : ℝ => u + e*c) c 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).const_add u
    exact (show HasDerivAt h s (u+0*c) by simpa using hs).comp 0 d
  have diff : HasDerivAt (fun e => h (u+e*a)^2 - h (u+e*b)^2) (2*h u*s*(a-b)) 0 := by
    convert ((slope a).pow 2).sub ((slope b).pow 2) using 1
    norm_num
    ring
  have lim : Filter.Tendsto (fun e => e⁻¹ * (h (u+e*a)^2 - h (u+e*b)^2))
      rightZero (nhds (2*h u*s*(a-b))) := by
    simpa [smul_eq_mul, rightZero] using diff.tendsto_slope_zero_right
  unfold secantBound profile
  simpa only [sub_zero,one_mul] using
    ((((toZero.const_sub 1).mul_const ((a-b)^2)).add lim).add (heightLimit hs b))

private noncomputable def basePt {X : Type} (σ : ℝ → X) (u a e : ℝ) := σ (u+e*a)

private noncomputable def raised {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X]
    (σ : ℝ → X) (z : X) (u a e : ℝ) := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix e (basePt σ u a e) z

private noncomputable def zoomSq {X : Type} [MetricSpace X] (e : ℝ) (x y : X) :=
  (e⁻¹ * dist x y)^2

private lemma baseDist {X : Type} [MetricSpace X] {σ : ℝ → X} {L u : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) (a b : ℝ) :
    ∀ᶠ e in rightZero, dist (basePt σ u a e) (basePt σ u b e) = |e*(a-b)| := by
  filter_upwards [inRange hu a,inRange hu b] with e ha hb
  unfold basePt
  rw [iso _ ha _ hb,add_sub_add_left_eq_sub, mul_sub]

private lemma baseSq {X : Type} [MetricSpace X] {σ : ℝ → X} {L u : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) (a b : ℝ) :
    ∀ᶠ e in rightZero, zoomSq e (basePt σ u a e) (basePt σ u b e) = (a-b)^2 := by
  filter_upwards [scales,baseDist hu iso a b] with e he hd
  rw [zoomSq,hd,abs_mul,abs_of_pos he.1,inv_mul_cancel_left₀ he.1.ne',sq_abs]

private lemma upperZoom {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {σ : ℝ → X} {L u : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) (z : X) (a b : ℝ) :
    ∀ᶠ e in rightZero, zoomSq e (basePt σ u a e) (raised σ z u b e) ≤
      secantBound (fun t => dist (σ t) z) u a b e := by
  filter_upwards [scales,baseDist hu iso a b] with e he hd
  have h := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_sq_le (t := e) ⟨he.1.le,he.2⟩ (basePt σ u a e) (basePt σ u b e) z
  rw [hd,sq_abs] at h
  rw [zoomSq,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (e⁻¹))).trans_eq ?_
  unfold secantBound basePt
  dsimp only
  have pos := he.1
  field_simp
  ring

private lemma zoomMid {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] (e : ℝ) (x y z : X) :
    2 * zoomSq e (OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mid x y) z + zoomSq e x y / 2 ≤ zoomSq e x z + zoomSq e y z := by
  have h := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mid_sq_le z x y
  rw [dist_comm z,dist_comm z,dist_comm z] at h
  simp only [zoomSq,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (e⁻¹))]

private lemma reflected {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {σ : ℝ → X} {L u : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) (z : X) (a b : ℝ) :
    ∀ᶠ e in rightZero, 2 * dist (σ (u+e*b)) z ^ 2 + 2 * (a-b)^2 -
        secantBound (fun t => dist (σ t) z) u (2*b-a) b e ≤
        zoomSq e (basePt σ u a e) (raised σ z u b e) := by
  filter_upwards [scales,baseDist hu iso a b,baseDist hu iso b (2*b-a),baseDist hu iso a (2*b-a),
    baseSq hu iso a (2*b-a),upperZoom hu iso z (2*b-a) b] with e he ab bc ac ac2 up
  have hm : basePt σ u b e = OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mid (basePt σ u a e) (basePt σ u (2*b-a) e) := by
    refine OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.IsMix.eq_mix ?_ OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.in_half
    unfold OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.IsMix
    rw [ab,bc,ac,show e*(b-(2*b-a))=e*(a-b) by ring,
      show e*(a-(2*b-a))=2*(e*(a-b)) by ring,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    constructor <;> linarith
  have hm' := zoomMid e (basePt σ u a e) (basePt σ u (2*b-a) e) (raised σ z u b e)
  have eq : zoomSq e (basePt σ u b e) (raised σ z u b e) = dist (σ (u+e*b)) z ^ 2 := by
    rw [zoomSq,raised,OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_left (t := e) ⟨he.1.le,he.2⟩,inv_mul_cancel_left₀ he.1.ne']
    rfl
  rw [← hm,eq,ac2] at hm'
  linarith only [hm',up]

private lemma crossZoom {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {σ : ℝ → X} {L u s : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) {z : X}
    (hs : HasDerivAt (fun t => dist (σ t) z) s u) (a b : ℝ) :
    Filter.Tendsto (fun e => zoomSq e (basePt σ u a e) (raised σ z u b e))
      rightZero (nhds (profile (dist (σ u) z) s a b)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ (boundLimit hs a b)
    (reflected hu iso z a b) (upperZoom hu iso z a b)
  have lim := (((heightLimit hs b).const_mul 2).add_const (2*(a-b)^2)).sub (boundLimit hs (2*b-a) b)
  convert lim using 2
  unfold profile
  ring

private lemma roofBounds {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X]
    {e : ℝ} (he : 0 < e ∧ e ≤ 1) (x y z : X) :
    let u := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix e x z
    let v := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.mix e y z
    zoomSq e x v + zoomSq e y u - zoomSq e x y - zoomSq e y v - zoomSq e x u ≤ zoomSq e u v ∧
      zoomSq e u v ≤ zoomSq e x y := by
  intro u v
  constructor
  · have h := OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.quad_strong x y v u
    rw [dist_comm v u,dist_comm u x] at h
    have q : dist x v ^ 2 + dist y u ^ 2 ≤
        dist x y ^ 2 + dist y v ^ 2 + dist u v ^ 2 + dist x u ^ 2 := by
      exact le_trans (le_add_of_nonneg_right (by positivity)) h
    simp only [zoomSq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (e⁻¹))]
  · have h : dist u v ≤ dist x y := by
      refine (OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.dist_mix_mix_le (t := e) ⟨he.1.le,he.2⟩ x z y z).trans ?_
      rw [dist_self,mul_zero,add_zero]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ he.1.le)
    simp only [zoomSq,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h _) (sq_nonneg _)

private lemma roofZoom {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {σ : ℝ → X} {L u s : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) {z : X}
    (hs : HasDerivAt (fun t => dist (σ t) z) s u) (a b : ℝ) :
    Filter.Tendsto (fun e => zoomSq e (raised σ z u a e) (raised σ z u b e))
      rightZero (nhds ((a-b)^2)) := by
  have base : Filter.Tendsto (fun e => zoomSq e (basePt σ u a e) (basePt σ u b e))
      rightZero (nhds ((a-b)^2)) :=
    tendsto_const_nhds.congr' ((baseSq hu iso a b).mono fun _ h => h.symm)
  have ca := crossZoom hu iso hs
  have low := ((((ca a b).add (ca b a)).sub base).sub (ca b b)).sub (ca a a)
  have val (r : ℝ) : profile r s a b + profile r s b a - (a-b)^2 -
      profile r s b b - profile r s a a = (a-b)^2 := by unfold profile; ring
  rw [val] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low base
    (scales.mono fun e he => (roofBounds he (basePt σ u a e) (basePt σ u b e) z).1)
    (scales.mono fun e he => (roofBounds he (basePt σ u a e) (basePt σ u b e) z).2)

private noncomputable def squareCost (l : ℝ) (x y : Fin 2 → Bool) :=
  ∑ i : Fin 2, if x i = y i then (0 : ℝ) else l^2

private noncomputable def horizontal (l : ℝ) (x : Fin 2 → Bool) : ℝ :=
  if x 0 then l else 0

private noncomputable def vertex {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X]
    (σ : ℝ → X) (z : X) (u l v e : ℝ) (x : Fin 2 → Bool) : X :=
  if x 1 then raised σ z u (horizontal l x + v) e else basePt σ u (horizontal l x) e

private lemma squareLimit {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X] {σ : ℝ → X} {L u s : ℝ}
    (hu : u ∈ Set.Ioo 0 L)
    (iso : ∀ t ∈ Set.Icc 0 L, ∀ v ∈ Set.Icc 0 L, dist (σ t) (σ v) = |t-v|) {z : X}
    (hs : HasDerivAt (fun t => dist (σ t) z) s u) {l : ℝ}
    (hl : l^2 = dist (σ u) z ^ 2 - (dist (σ u) z * s)^2) (x y : Fin 2 → Bool) :
    let f := vertex σ z u l (dist (σ u) z * s)
    Filter.Tendsto (fun e => zoomSq e (f e x) (f e y)) rightZero (nhds (squareCost l x y)) := by
  intro f
  let v := dist (σ u) z * s
  have hor : (horizontal l x - horizontal l y)^2 = if x 0 = y 0 then (0 : ℝ) else l^2 := by
    unfold horizontal
    cases x 0 <;> cases y 0 <;> simp
  have diag (a b : ℝ) : profile (dist (σ u) z) s a (b + v) = (a-b)^2 + l^2 := by
    rw [hl]
    unfold v profile
    ring
  unfold squareCost
  rw [Fin.sum_univ_two, ← hor]
  cases hx : x 1 <;> cases hy : y 1 <;> simp only [f,vertex,hx,hy,Bool.false_eq_true,
    Bool.true_eq_false,↓reduceIte,add_zero]
  · exact tendsto_const_nhds.congr' ((baseSq hu iso _ _).mono fun _ h => h.symm)
  · rw [← diag]
    exact crossZoom hu iso hs _ _
  · rw [sub_sq_comm (horizontal l x),← diag]
    have h := crossZoom hu iso hs (horizontal l y) (horizontal l x + v)
    exact h.congr' (Filter.Eventually.of_forall fun e => by unfold zoomSq; rw [dist_comm])
  · have h := roofZoom hu iso hs (horizontal l x + v) (horizontal l y + v)
    rw [add_sub_add_right_eq_sub] at h
    exact h

private lemma cubeOfLimit {X : Type} [MetricSpace X] (hd : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed (dist : X → X → ℝ))
    (f : ℝ → (Fin 2 → Bool) → X) (l : ℝ) (hl : 0 < l)
    (h : ∀ x y, Filter.Tendsto (fun e => zoomSq e (f e x) (f e y))
        rightZero (nhds (squareCost l x y))) :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed (@OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.euclid 2) := by
  have nz : rightZero.NeBot := by unfold rightZero; infer_instance
  let d := fun x y => Real.sqrt (squareCost l x y)
  have lim : Filter.Tendsto (fun e x y => e⁻¹ * dist (f e x) (f e y)) rightZero (nhds d) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
    refine (h x y).sqrt.congr' (scales.mono fun e he => ?_)
    exact Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr he.1.le) dist_nonneg)
  have allowed : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed d :=
    (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.closed _).mem_of_tendsto lim (scales.mono fun e he =>
      OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.scale (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.pull hd (f e)) (inv_nonneg.mpr he.1.le))
  refine OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.of_cube (k := 1) allowed (r := l^2) (by positivity) ?_
  intro x y
  exact Real.sq_sqrt (show 0 ≤ squareCost l x y by unfold squareCost; positivity)

private lemma planeOfFour {X : Type} [MetricSpace X] [OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CAT0 X]
    (hd : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed (dist : X → X → ℝ)) {a b c y : X} (h : StrictFour dist a b c y) :
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed (@OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.euclid 2) := by
  obtain ⟨σ,z,L,u,s,hu,iso,hs,hr,sm,sp⟩ := findSegment h
  let r := dist (σ u) z
  let l := Real.sqrt (r^2 - (r*s)^2)
  have pos : 0 < r^2 - (r*s)^2 := by
    rw [mul_pow,← mul_one (r^2)]
    nlinarith [mul_pos (sq_pos_of_pos (show 0 < r from hr))
      (mul_pos (sub_pos.mpr sp) (sub_pos.mpr sm))]
  exact cubeOfLimit hd (vertex σ z u l (r*s)) l (Real.sqrt_pos.mpr pos)
    (squareLimit hu iso hs (Real.sq_sqrt pos.le))

theorem frozenCore : Frozen.Statement := by
  intro h
  obtain ⟨F,hF,strict⟩ := nonTree h
  have allowed : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allowed F.dist := (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.allowed_iff _).mpr ⟨F,hF,rfl⟩
  obtain ⟨X,ms,cs,cat,hd,f,hf⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.realize allowed
  have gap : StrictFour dist (f 0) (f 1) (f 2) (f 3) := by
    simpa only [StrictFour,hf] using strict
  have plane := planeOfFour hd gap
  change ∃ G : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plane.E 2) ℚ, G.Modular ∧ G.dist = dist
  apply (OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.allowed_iff _).mp
  simpa using OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl.pull plane OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plane.emb.symm
