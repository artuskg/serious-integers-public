import ResidueSlices

noncomputable section
namespace GoodResidue
open Polynomial Filter LevelCount PolynomialValues.Arithmetic.Deduction.BinaryValues

-- Correspondence with Row27 v2:1986–1987,2033–2045.
def Levels (f : BinaryPolynomial) (N : ℝ) (T : Finset ℚ) : Prop :=
  ∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N

theorem residue_eq (D p : ℕ) (r : ℚ) :
    residue D p r = ((D * r.num : ℤ) / (r.den : ℤ) % (p : ℤ)).toNat := rfl

def ResidueLevels (f : BinaryPolynomial) : Prop :=
  ∃ (D : ℕ) (C η : ℝ), 0 < D ∧ 0 < C ∧ 0 < η ∧ η < 1 ∧
    (∀ z, ∃ a : ℤ, (D : ℚ)*integerEvaluation f z = a) ∧
    ∀ᶠ N : ℝ in atTop, ∃ (p : ℕ) (bad : Set ℚ), Nat.Prime p ∧
      (p : ℝ) ≤ C*N^(1-η) ∧
      (∀ T, Levels f N T → (∀ r ∈ T, r ∈ bad) →
        (T.card : ℝ) ≤ C * (N^(1-η) * N^(3*η/4))) ∧
      ∀ c < p, ∀ T : Finset ℚ, Levels f N T →
        (∀ r ∈ T, r ∉ bad ∧ residue D p r = c) → (T.card : ℝ) ≤ C * N^(3*η/4)

def Clears (f : BinaryPolynomial) (D : ℕ) (G : Form) : Prop :=
  ∀ x y : ℤ, (D:ℚ) * integerEvaluation f (x,y) = atXY G x y

def cost (G : Form) (D : ℕ) (K : ℝ) : ℝ :=
  max 2 (max ((G.leadingCoeff.natDegree:ℝ) * (2*D + 1)) (G.natDegree * (2*K+1)^2))

theorem lift_cost {N a η K : ℝ} {p : ℕ} (hn : 1 ≤ N) (hk : 1 ≤ K)
    (hw : N^(1-η) ≤ (p:ℝ)) :
    ((2*⌊K*N^a⌋₊/p+1:ℕ):ℝ) ≤ (2*K+1)*N^max 0 (a-1+η) := by
  have hn' : 0 < N := by linarith
  have hk' : 0 < K := by linarith
  have hp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hw
  let t := max 0 (a-1+η)
  have h1 : 1 ≤ N^t := Real.one_le_rpow hn (le_max_left _ _)
  have ha : N^a ≤ N^t * p := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ N^t))
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [show a-1+η ≤ t from le_max_right _ _])
  have hq : ((2*⌊K*N^a⌋₊/p:ℕ):ℝ) ≤ 2*K*N^t := by
    apply le_trans Nat.cast_div_le
    rw [div_le_iff₀ hp, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2 * (K*N^a) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ = 2*K*N^a := by ring
      _ ≤ 2*K*(N^t * p) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ (2*K+1)*N^t
  linarith

def Covered (f : BinaryPolynomial) (N K a : ℝ) (S : Finset (ℤ × ℤ)) (r : ℚ) : Prop :=
  ∃ s ∈ S, ∃ x : ℤ, |((x - s.2 : ℤ):ℝ)| ≤ K*N^a ∧ integerEvaluation f (x,s.1) = r

theorem good {f : BinaryPolynomial} {G : Form} {D p : ℕ} [Fact p.Prime]
    (hD : 0 < D) (hd : 0 < G.natDegree) (hg : Clears f D G)
    (hp : G.leadingCoeff.leadingCoeff.natAbs < p)
    {N K a b η : ℝ} (hn : 1 ≤ N) (hk : 1 ≤ K) (hw : N^(1-η) ≤ (p:ℝ))
    (hex : b + max 0 (a-1+η) ≤ 3*η/4)
    (S : Finset (ℤ × ℤ)) (hs : (S.card:ℝ) ≤ (2*K+1)*N^b)
    {c : ℕ} (hc : c < p) (T : Finset ℚ)
    (ht : ∀ r ∈ T, residue D p r ∉ deleted G p ∧ residue D p r = c ∧ Covered f N K a S r) :
    (T.card:ℝ) ≤ G.natDegree * (2*K+1)^2 * N^(3*η/4) := by
  have hn' : 0 < N := by linarith
  have hk' : 0 < K := by linarith
  have hv : (c:ZMod p).val = c := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  rcases T.eq_empty_or_nonempty with he|⟨r,hr⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
  have hgood : (c:ZMod p).val ∉ deleted G p := by
    rw [hv, ← (ht r hr).2.1]
    exact (ht r hr).1
  have ht' : T.card ≤ G.natDegree * (2*⌊K*N^a⌋₊/p+1) * S.card := by
    refine slice_bound hd hD hp S T hgood ?_
    intro v hv'
    obtain ⟨_,he,s,hs',x,hx,hv''⟩ := ht v hv'
    refine ⟨he.trans hv.symm,s,hs',x,?_,by rw [← hv'',hg]⟩
    rw [← Int.natCast_natAbs]
    have h : ((x-s.2).natAbs:ℝ) ≤ K*N^a := by rw [Nat.cast_natAbs,Int.cast_abs]; exact hx
    exact_mod_cast Nat.le_floor h
  calc
    _ ≤ (G.natDegree:ℝ) * ((2*⌊K*N^a⌋₊/p+1:ℕ):ℝ) * S.card := by exact_mod_cast ht'
    _ ≤ (G.natDegree:ℝ) * ((2*K+1)*N^max 0 (a-1+η)) * ((2*K+1)*N^b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (lift_cost hn hk hw) (by positivity))
        hs (by positivity) (by positivity)
    _ = (G.natDegree:ℝ) * (2*K+1)^2 * (N^b * N^max 0 (a-1+η)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hn']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hex) (by positivity)

/-- The interval indices may depend on the good residue. Even an additional
    set of leftover levels of bounded cardinality may be discarded first. -/
theorem of_slices {f : BinaryPolynomial} {G : Form} {D : ℕ}
    (hD : 0 < D) (hd : 0 < G.natDegree) (hg : Clears f D G)
    {K a b η L : ℝ} (hk : 1 ≤ K) (hl : 0 ≤ L) (he : 0 < η) (he' : η ≤ 4/5)
    (hex : b + max 0 (a-1+η) ≤ 3*η/4)
    (cover : ∀ᶠ N : ℝ in atTop, ∀ p : ℕ, ∀ _ : Fact p.Prime,
      N^(1-η) ≤ (p:ℝ) → (p:ℝ) ≤ 2*N^(1-η) →
      ∃ E : Finset ℚ, (E.card:ℝ) ≤ L * (N^(1-η) * N^(3*η/4)) ∧
      ∀ c < p, c ∉ deleted G p → ∃ S : Finset (ℤ × ℤ), (S.card:ℝ) ≤ (2*K+1)*N^b ∧
      ∀ r ∈ Set.range (integerEvaluation f), |(r:ℝ)| ≤ N → r ∉ E →
        residue D p r = c → Covered f N K a S r) :
    ResidueLevels f := by
  classical
  let C₀ := cost G D K
  have h2 : 2 ≤ C₀ := le_max_left _ _
  have h1 : η < 1 := by linarith
  refine ⟨D,C₀+L,η,hD,by linarith,he,h1,fun z => ⟨_,hg z.1 z.2⟩,?_⟩
  filter_upwards [cover, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < 1-η by linarith)).eventually
      (eventually_gt_atTop (G.leadingCoeff.leadingCoeff.natAbs:ℝ))] with N hcov hn hlarge
  have hn' : 0 < N := by linarith
  obtain ⟨p,pp,hw,hw'⟩ := window hn h1
  have : Fact p.Prime := ⟨pp⟩
  have hp : G.leadingCoeff.leadingCoeff.natAbs < p := by exact_mod_cast hlarge.trans_le hw
  obtain ⟨E,hE,hS⟩ := hcov p ⟨pp⟩ hw hw'
  let B := deleted G p
  refine ⟨p,{r | residue D p r ∈ B ∨ r ∈ E},pp,
    hw'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_,?_⟩
  · intro T hT ht
    let U := T.filter fun r => residue D p r ∈ B
    have sub : T ⊆ U ∪ E := by
      intro r hr
      exact Finset.mem_union.mpr ((ht r hr).imp_left fun h => Finset.mem_filter.mpr ⟨hr,h⟩)
    have hb : (B.card:ℝ) ≤ (G.leadingCoeff.natDegree:ℝ)*N^(1-5*η/4) :=
      (Nat.cast_le.mpr deleted_card).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn (by linarith)))
    have hu := uniformBad hD pp.pos hn he hw B hb U (by
      intro r hr
      obtain ⟨hr',hrb⟩ := Finset.mem_filter.mp hr
      obtain ⟨⟨z,hz⟩,hh⟩ := hT r hr'
      exact ⟨⟨_,hz ▸ hg z.1 z.2⟩,hh,hrb⟩)
    have hbc : (G.leadingCoeff.natDegree:ℝ)*(2*D+1) ≤ C₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [add_mul]
    calc
      _ ≤ (U.card:ℝ) + E.card := by
        exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le U E)
      _ ≤ _ := add_le_add (hu.trans (mul_le_mul_of_nonneg_right hbc (by positivity))) hE
  · intro c hc T hT ht
    rcases T.eq_empty_or_nonempty with h|⟨r,hr⟩
    · rw [h,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
    have hh (v : ℚ) (hv : v ∈ T) : residue D p v ∉ B ∧ v ∉ E :=
      not_or.mp (ht v hv).1
    have hc' : c ∉ B := (ht r hr).2 ▸ (hh r hr).1
    obtain ⟨S,hs,hcov'⟩ := hS c hc hc'
    have hgc : (G.natDegree:ℝ)*(2*K+1)^2 ≤ C₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine (good hD hd hg hp hn hk hw hex S hs hc T ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro v hv
    exact ⟨(hh v hv).1,(ht v hv).2,hcov' v (hT v hv).1 (hT v hv).2 (hh v hv).2 (ht v hv).2⟩

/-- The centre may vary arbitrarily with y and N. No relation between the
    centres or bound on their heights is needed. -/
theorem translated_box {f : BinaryPolynomial} {G : Form} {D : ℕ}
    (hD : 0 < D) (hd : 0 < G.natDegree) (hg : Clears f D G)
    {K a b η : ℝ} (hk : 1 ≤ K) (hb : 0 ≤ b) (he : 0 < η) (he' : η ≤ 4/5)
    (hex : b + max 0 (a-1+η) ≤ 3*η/4)
    (box : ∀ᶠ N : ℝ in atTop, ∃ w : ℤ → ℤ,
      ∀ r ∈ Set.range (integerEvaluation f), |(r:ℝ)| ≤ N →
        ∃ x y : ℤ, |((x-w y:ℤ):ℝ)| ≤ K*N^a ∧ |(y:ℝ)| ≤ K*N^b ∧ integerEvaluation f (x,y) = r) :
    ResidueLevels f := by
  refine of_slices hD hd hg hk (le_refl 0) he he' hex ?_
  filter_upwards [box, eventually_ge_atTop (1:ℝ)] with N hn' hn
  obtain ⟨w,hw⟩ := hn'
  intro p _ _ _
  refine ⟨∅,by simp,?_⟩
  intro c _ _
  let Y := ⌊K*N^b⌋₊
  let I := Finset.Icc (-(Y:ℤ)) (Y:ℤ)
  refine ⟨I.image (fun y => (y,w y)),?_,?_⟩
  · have hi : I.card = 2*Y+1 := by unfold I; rw [Int.card_Icc]; omega
    apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
    rw [hi, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hk' : 0 ≤ K := by linarith
    have hn'' : 0 < N := by linarith
    have hy : (Y:ℝ) ≤ K*N^b := Nat.floor_le (by positivity)
    linarith [Real.one_le_rpow hn hb]
  · intro r hr hr' _ _
    obtain ⟨x,y,hx,hy,heq⟩ := hw r hr hr'
    have hy' : y.natAbs ≤ Y :=
      Nat.le_floor (by rw [Nat.cast_natAbs,Int.cast_abs]; exact hy)
    have hy'' : |y| ≤ (Y:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hy'
    exact ⟨(y,w y),Finset.mem_image.mpr ⟨y,Finset.mem_Icc.mpr (abs_le.mp hy''),rfl⟩,x,hx,heq⟩

theorem box {f : BinaryPolynomial} {G : Form} {D : ℕ}
    (hD : 0 < D) (hd : 0 < G.natDegree) (hg : Clears f D G)
    {K a b η : ℝ} (hk : 1 ≤ K) (hb : 0 ≤ b) (he : 0 < η) (he' : η ≤ 4/5)
    (hex : b + max 0 (a-1+η) ≤ 3*η/4)
    (h : ∀ᶠ N : ℝ in atTop,
      ∀ r ∈ Set.range (integerEvaluation f), |(r:ℝ)| ≤ N →
        ∃ x y : ℤ, |(x:ℝ)| ≤ K*N^a ∧ |(y:ℝ)| ≤ K*N^b ∧ integerEvaluation f (x,y) = r) :
    ResidueLevels f := by
  refine translated_box hD hd hg hk hb he he' hex ?_
  filter_upwards [h] with N hn
  exact ⟨fun _ => 0, by simpa only [sub_zero] using hn⟩

/-- Every integral shear of a positive quadratic in x with quartic floor in y.
    The hypothesis relates the input directly to the imported evaluation. -/
theorem sheared {f : BinaryPolynomial} (A W : ℤ[X])
    (ha : ∀ y : ℤ, 1 ≤ A.eval y)
    (hf : ∀ x y : ℤ, integerEvaluation f (x,y) =
      ((A.eval y * (x-W.eval y)^2 + y^4 : ℤ):ℚ)) : ResidueLevels f := by
  let G : Form := C A * (X - C W)^2 + C (X^4)
  have ha' : A ≠ 0 := by
    intro h
    have h0 := ha 0
    simp [h] at h0
  have hd : 0 < G.natDegree := by
    unfold G
    rw [natDegree_add_C,natDegree_C_mul ha',natDegree_pow,natDegree_X_sub_C]
    norm_num
  have hg : Clears f 1 G := by
    intro x y
    rw [hf]
    simp only [atXY,G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,
      eval_sub,eval_X,Nat.cast_one,one_mul]
    change _ = ((A.eval y * (x-W.eval y)^2 + (X^4:ℤ[X]).eval y : ℤ):ℚ)
    rw [eval_pow,eval_X]
  refine translated_box (by decide : 0 < 1) hd hg (K := 1) (a := 1/2) (b := 1/4) (η := 1/2)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  have hn : 0 ≤ N := by linarith
  refine ⟨fun y => W.eval y,?_⟩
  rintro r ⟨⟨x,y⟩,rfl⟩ hr
  have hl := (abs_le.mp hr).2
  rw [hf] at hl
  push_cast at hl
  have hy : 0 ≤ (y:ℝ)^4 := by positivity
  have hm : (1:ℝ) ≤ A.eval y := by exact_mod_cast ha y
  have hq : ((x:ℝ) - W.eval y)^2 ≤ (↑(A.eval y):ℝ) * ((x:ℝ) - W.eval y)^2 :=
    le_mul_of_one_le_left (sq_nonneg _) hm
  refine ⟨x,y,?_,?_,rfl⟩
  · rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [sq_abs,Int.cast_sub,← Real.rpow_mul_natCast hn]
    norm_num
    linarith
  · rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [Even.pow_abs (by decide : Even 4),← Real.rpow_mul_natCast hn]
    norm_num
    linarith [sq_nonneg ((x:ℝ) - W.eval y)]

def quartic : BinaryPolynomial :=
  (1 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 4

theorem quartic_levels : ResidueLevels quartic := by
  refine sheared (1 + X^2) 0 ?_ ?_
  · intro y
    simp [sq_nonneg]
  · intro x y
    simp [integerEvaluation,evaluation,quartic]

def escape (k : ℕ) : BinaryPolynomial :=
  2 * (MvPolynomial.X 0 - MvPolynomial.X 1 ^ k)^2 + MvPolynomial.X 1 ^ 4

theorem escape_levels (k : ℕ) : ResidueLevels (escape k) := by
  refine sheared 2 (X^k) ?_ ?_
  · intro y
    norm_num
  · intro x y
    simp [integerEvaluation,evaluation,escape]

theorem collapsed (x : ZMod 5) :
    (1 + (2:ZMod 5)^2) * x^2 + 2^4 = 1 := by
  have h : ∀ z : ZMod 5, (1 + (2:ZMod 5)^2)*z^2 + 2^4 = 1 := by decide
  exact h x

theorem five_divides {u v : ℤ} (h : (5:ℤ) ∣ 2*u^2 + v^2) : 5 ∣ u ∧ 5 ∣ v := by
  have test : ∀ a b : ZMod 5, 2*a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*u^2 + v^2) 5).mpr h
  push_cast at hz
  obtain ⟨hu,hv⟩ := test _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hu,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hv⟩

theorem inert_descent (n : ℕ) (u y : ℤ) (h : 2*u^2 + y^4 = (5^n)^4) : u = 0 := by
  induction n generalizing u y with
  | zero =>
    norm_num at h
    by_contra hne
    have h1 : 0 < u^2 := sq_pos_of_ne_zero hne
    have h2 : 0 ≤ y^4 := by positivity
    omega
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨hu,hy⟩ := five_divides (u := u) (v := y^2) (by
      refine ⟨(5^n)^4 * 125,?_⟩
      linear_combination h)
    have hy' : (5:ℤ) ∣ y := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow hy
    obtain ⟨w,rfl⟩ := hy'
    obtain ⟨t,rfl⟩ := hu
    have ht : (5:ℤ) ∣ t := (five_divides (u := t) (v := 0) (by
      refine ⟨5*((5^n)^4 - w^4),?_⟩
      apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
      linear_combination h)).1
    obtain ⟨q,rfl⟩ := ht
    have hq : q = 0 := ih q w (by
      apply mul_left_cancel₀ (by decide : (625:ℤ) ≠ 0)
      linear_combination h)
    rw [hq,mul_zero,mul_zero]

theorem forced_witness (k n : ℕ) (x y : ℤ)
    (h : integerEvaluation (escape k) (x,y) = ((5:ℚ)^n)^4) :
    x = y^k ∧ y^4 = ((5:ℤ)^n)^4 := by
  have he : 2*(x-y^k)^2 + y^4 = ((5:ℤ)^n)^4 := by
    simp [integerEvaluation,evaluation,escape] at h
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact h
  have hu := inert_descent n _ _ he
  exact ⟨sub_eq_zero.mp hu,by simpa [hu] using he⟩

end GoodResidue
