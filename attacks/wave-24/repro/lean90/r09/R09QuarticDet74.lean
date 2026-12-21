import R09QuarticDet74Freeze
open Matrix Finset
namespace R09
noncomputable section

theorem floorSum (s : Finset ℕ) :
    ∑ i ∈ range s.card, i ≤ ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    let a := s.max' h
    have ha : a ∈ s := s.max'_mem h
    have hc : (s.erase a).card ≤ a := by
      apply le_trans _ (card_range a).le
      apply card_le_card
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      exact mem_range.mpr (lt_of_le_of_ne (s.le_max' i hi) hne)
    have he : s.card = (s.erase a).card + 1 := by
      rw [card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr h)]
    rw [he, sum_range_succ, ← sum_erase_add _ _ ha]
    exact Nat.add_le_add (ih _ (erase_ssubset ha)) hc

theorem triangular {l : ℕ} (hl : 2 ≤ l) (f : Col l → ℕ) (hf : Function.Injective f) :
    q l ≤ ∑ i, f i := by
  have h := floorSum (univ.image f)
  rw [card_image_of_injective _ hf, card_univ, cardCol hl, sum_image hf.injOn] at h
  have ht := sum_range_id_mul_two (2*l)
  have he : (∑ i ∈ range (2*l), i) = q l := by
    unfold q
    rw [mul_assoc, mul_comm 2 (l * _)] at ht
    omega
  exact he ▸ h

theorem seriesDet {l p : ℕ} (hl : 2 ≤ l)
    (t : Col l → R p l) (ht : ∀ i, (p : R p l) ∣ t i)
    (C : Col l → Polynomial (R p l)) :
    (Matrix.of fun i j => (C j).eval (t i)).det = 0 := by
  let d := (univ.sup fun j => (C j).natDegree) + 1
  let v : ℕ → Col l → R p l := fun k j => (C j).coeff k
  let D := (Matrix.detRowAlternating (n := Col l) (R := R p l))
  have hs : (fun i j => (C j).eval (t i)) =
      fun i => ∑ k ∈ range d, (t i)^k • v k := by
    funext i j
    have hj : (C j).natDegree < d :=
      Nat.lt_succ_of_le (le_sup (f := fun j => (C j).natDegree) (mem_univ j))
    rw [Polynomial.eval_eq_sum_range' hj, Finset.sum_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [hs]
  change D.toMultilinearMap (fun i => ∑ k ∈ range d, (t i)^k • v k) = 0
  rw [MultilinearMap.map_sum_finset]
  apply sum_eq_zero
  intro f _
  rw [MultilinearMap.map_smul_univ]
  by_cases hi : Function.Injective f
  · have hz : (p : R p l)^q l = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self _
    have hd : (p : R p l)^q l ∣ ∏ i, (t i)^f i := by
      apply dvd_trans (pow_dvd_pow _ (triangular hl f hi))
      rw [← prod_pow_eq_pow_sum]
      exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (ht i) _
    rw [hz, zero_dvd_iff] at hd
    rw [hd, zero_smul]
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
    have hz : D.toMultilinearMap (fun k => v (f k)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hij) hne
    rw [hz, smul_zero]

theorem divides {l p : ℕ} (hl : 2 ≤ l) (X : Col l → Point) (hc : Chart p l X) :
    (p : ℤ)^q l ∣ (mat l X).det := by
  obtain ⟨u,t,C,hu,ht,hs⟩ := hc
  let f := Int.castRingHom (R p l)
  have he : (Matrix.of fun i j => (C j).eval (t i)) =
      Matrix.of fun i j => u i ^ l * f.mapMatrix (mat l X) i j := by
    ext i j
    exact (hs i j).symm
  have hz := seriesDet hl t ht C
  rw [he, det_mul_column, ← RingHom.map_det] at hz
  have hunit : IsUnit (∏ i, (u i)^l) := by
    apply prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    exact fun i _ => (hu i).pow _
  have heq : ((mat l X).det : R p l) = 0 := hunit.mul_right_eq_zero.mp hz
  simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heq

def major (l : ℕ) (A B Z : ℝ) : Col l → ℝ
  | .inl j => A ^ j.val * B ^ (l-j.val)
  | .inr j => A ^ j.val * B ^ (l-2-j.val) * Z

theorem block (n : ℕ) (A B : ℝ) :
    (∏ i : Fin n, A ^ i.val * B ^ (n-1-i.val)) = (A*B)^(∑ k ∈ range n, k) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => A^i * B^(n-1-i)), prod_mul_distrib,
      prod_range_reflect (fun i => B^i), prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, mul_pow]

theorem majorProd {l : ℕ} (hl : 2 ≤ l) (A B Z : ℝ) :
    ∏ i, major l A B Z i = (A*B)^e l * Z^(l-1) := by
  rw [Fintype.prod_sum_type]
  simp only [major]
  rw [prod_mul_distrib (f := fun i : Fin (l-1) => A^i.val * B^(l-2-i.val)),
    prod_const, card_univ, Fintype.card_fin, ← mul_assoc]
  have hu := block (l+1) A B
  have hv := block (l-1) A B
  rw [Nat.add_sub_cancel] at hu
  rw [Nat.sub_sub] at hv
  rw [hu, hv, ← pow_add]
  have he : (∑ i ∈ range (l+1), i) + (∑ i ∈ range (l-1), i) = e l := by
    have h1 := sum_range_id_mul_two (l+1)
    have h2 := sum_range_id_mul_two (l-1)
    rw [Nat.add_sub_cancel] at h1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    simp only [e, show 2+k-1 = k+1 by omega, Nat.add_sub_cancel] at *
    have h3 : 2+k ≤ (2+k)^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel h3]
  rw [he]

theorem prodBound {I : Type} (s : Finset I) (f g : I → ℝ)
    (h : ∀ i, 0 ≤ f i) (hg : ∀ i, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hg _) ih (prod_nonneg fun i _ => h i) ((h _).trans (hg _))

theorem entryBound {l : ℕ} {x : Point} {A B Z : ℝ} (h : Box A B Z x) (j : Col l) :
    |(mon l x j : ℝ)| ≤ major l A B Z j := by
  obtain ⟨ha,hb,hz⟩ := h
  have hab (m n : ℕ) : |(x.a : ℝ)|^m * |(x.b : ℝ)|^n ≤ A^m * B^n :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (pow_le_pow_left₀ (abs_nonneg _) hb _)
      (by positivity) (pow_nonneg ((abs_nonneg _).trans ha) _)
  cases j with
  | inl i =>
    simp only [mon, major, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    exact hab _ _
  | inr i =>
    simp only [mon, major, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    exact mul_le_mul (hab _ _) hz (abs_nonneg _) (le_trans (by positivity) (hab _ _))

theorem arch {l : ℕ} (hl : 2 ≤ l) (X : Col l → Point) {A B Z : ℝ}
    (box : ∀ i, Box A B Z (X i)) :
    |((mat l X).det : ℝ)| ≤ bound l A B Z := by
  let M := (Int.castRingHom ℝ).mapMatrix (mat l X)
  change |(Int.castRingHom ℝ) (mat l X).det| ≤ _
  rw [RingHom.map_det, det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have h (σ : Equiv.Perm (Col l)) :
      |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, M (σ i) i| ≤ ∏ i, major l A B Z i := by
    have hs : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, abs_prod]
    exact prodBound _ _ _ (fun _ => abs_nonneg _) (fun j => entryBound (box (σ j)) j)
  apply (sum_le_card_nsmul _ _ _ (fun σ _ => h σ)).trans
  rw [card_univ, Fintype.card_perm, cardCol hl, nsmul_eq_mul, majorProd hl, ← mul_assoc]
  exact le_rfl

theorem certificate : Target := by
  intro l p hl _ X
  refine ⟨divides hl X, ?_⟩
  intro A B Z _ _ _ box
  have h := arch hl X box
  refine ⟨h, fun hc hs => ?_⟩
  by_contra hn
  have hd := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (divides hl X hc))
  exact (h.trans_lt hs).not_ge (by exact_mod_cast hd)

section Lifting
open Polynomial

theorem slope {S : Type} [CommRing S] (H : Polynomial S) (y : S) :
    ∃ G : Polynomial S, (∀ z, H.eval z - H.eval y = (z-y) * G.eval z) ∧
      G.eval y = (derivative H).eval y := by
  have h : X - C y ∣ H - C (H.eval y) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨G,hG⟩ := h
  refine ⟨G, ?_, ?_⟩
  · intro z
    simpa using congrArg (eval z) hG
  · simpa [derivative_mul] using (congrArg (eval y) (congrArg derivative hG)).symm

theorem reduceZero {p l : ℕ} (ρ : R p l →+* ZMod p) {a : R p l} :
    ρ a = 0 ↔ (p : R p l) ∣ a := by
  constructor
  · obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨k,rfl⟩
    simp
  · rintro ⟨k,rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem liftUnit {p l : ℕ} (ρ : R p l →+* ZMod p)
    (sur : Function.Surjective ρ) {a : R p l} (ha : IsUnit (ρ a)) : IsUnit a := by
  obtain ⟨v,hv⟩ := ha.exists_right_inv
  obtain ⟨b,rfl⟩ := sur v
  have hd : (p : R p l) ∣ 1-a*b := (reduceZero ρ).mp (by simp [hv])
  have hn : IsNilpotent (1-a*b) := by
    refine ⟨q l, ?_⟩
    have hz := pow_dvd_pow_of_dvd hd (q l)
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at hz
    exact hz
  exact isUnit_of_mul_isUnit_left (show IsUnit (a*b) by simpa using hn.isUnit_one_sub)

/-- A single polynomial for all actual solutions in a smooth residue disk.
The error gains one factor of p per correction, over the finite ring itself. -/
theorem solveCoordinate {I : Type} {p l : ℕ} (ρ : R p l →+* ZMod p)
    (sur : Function.Surjective ρ) (H K : Polynomial (R p l))
    (t y : I → R p l) (a : ZMod p) (hy : ∀ i, ρ (y i) = a)
    (smooth : IsUnit (((derivative H).map ρ).eval a))
    (eqn : ∀ i, H.eval (y i) = K.eval (t i)) :
    ∃ P : Polynomial (R p l), ∀ i, P.eval (t i) = y i := by
  obtain ⟨v,hv⟩ := smooth.exists_left_inv
  obtain ⟨b,rfl⟩ := sur v
  obtain ⟨c,hc⟩ := sur a
  have step (n : ℕ) : ∃ P : Polynomial (R p l),
      ∀ i, (p : R p l)^(n+1) ∣ P.eval (t i) - y i := by
    induction n with
    | zero =>
      refine ⟨C c, fun i => ?_⟩
      rw [pow_one, ← reduceZero ρ, eval_C, map_sub, hc, hy, sub_self]
    | succ n ih =>
      obtain ⟨P,hP⟩ := ih
      refine ⟨P - C b * (H.comp P - K), fun i => ?_⟩
      let z := P.eval (t i)
      obtain ⟨G,hG,hD⟩ := slope H (y i)
      have hzy : ρ z = ρ (y i) := by
        apply sub_eq_zero.mp
        rw [← map_sub, reduceZero ρ]
        exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) (hP i)
      have hg : (p : R p l) ∣ 1-b*G.eval z := by
        rw [← reduceZero ρ, map_sub, map_one, map_mul, ← eval_map_apply, hzy, eval_map_apply,
            hD, ← eval_map_apply, hy, hv, sub_self]
      rw [eval_sub, eval_mul, eval_C, eval_sub, eval_comp, ← eqn i, hG, pow_succ]
      convert mul_dvd_mul (hP i) hg using 1
      dsimp [z]
      ring
  obtain ⟨P,hP⟩ := step (q l)
  refine ⟨P, fun i => sub_eq_zero.mp ?_⟩
  have hd := hP i
  rw [pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, zero_dvd_iff] at hd
  exact hd

theorem parametrize {I : Type} {p l : ℕ} (ρ : R p l →+* ZMod p)
    (sur : Function.Surjective ρ) (F : Polynomial (R p l))
    (x y : I → R p l) (a b : ZMod p) (hx : ∀ i, ρ (x i) = a) (hy : ∀ i, ρ (y i) = b)
    (curve : ∀ i, y i ^ 2 = F.eval (x i))
    (smooth : IsUnit (2*b) ∨ IsUnit ((derivative (F.map ρ)).eval a)) :
    ∃ (t : I → R p l) (P Q : Polynomial (R p l)), (∀ i, (p : R p l) ∣ t i) ∧
      (∀ i, P.eval (t i) = x i) ∧ (∀ i, Q.eval (t i) = y i) := by
  rcases smooth with h | h
  · obtain ⟨c,hc⟩ := sur a
    let t := fun i => x i - c
    have ht (i) : (p : R p l) ∣ t i := by
      rw [← reduceZero ρ, show t i = x i - c from rfl, map_sub, hx, hc, sub_self]
    obtain ⟨Q,hQ⟩ := solveCoordinate ρ sur (X^2) (F.comp (X + C c)) t y b hy
      (by simpa [derivative_X_pow, one_add_one_eq_two, map_ofNat] using h) (fun i => by simp [eval_comp, t, curve])
    exact ⟨t,X+C c,Q,ht,fun i => by simp [t],hQ⟩
  · obtain ⟨c,hc⟩ := sur b
    let t := fun i => y i - c
    have ht (i) : (p : R p l) ∣ t i := by
      rw [← reduceZero ρ, show t i = y i - c from rfl, map_sub, hy, hc, sub_self]
    rw [derivative_map] at h
    obtain ⟨P,hP⟩ := solveCoordinate ρ sur F ((X + C c)^2) t x a hx h
      (fun i => by simp [t, curve])
    exact ⟨t,P,X+C c,ht,hP,fun i => by simp [t]⟩

def quartic (f : Fin 5 → ℤ) (w : Point) : ℤ :=
  ∑ j, f j * w.a ^ j.val * w.b ^ (4-j.val)

/-- With r = true, a is the unit denominator. Otherwise b is. -/
def den (r : Bool) (w : Point) : ℤ := if r then w.a else w.b
def num (r : Bool) (w : Point) : ℤ := if r then w.b else w.a

def dehom (S : Type) [CommRing S] (f : Fin 5 → ℤ) (r : Bool) : Polynomial S :=
  ∑ j, C (f j : S) * (if r then 1 else X) ^ j.val * (if r then X else 1) ^ (4-j.val)

def SmoothClass {I : Type} (p : ℕ) (W : I → Point) (f : Fin 5 → ℤ)
    (r : Bool) (a b : ZMod p) :=
  (∀ i, IsUnit (den r (W i) : ZMod p) ∧
    (num r (W i) : ZMod p) = a * den r (W i) ∧
    ((W i).z : ZMod p) = b * (den r (W i) : ZMod p)^2) ∧
  (IsUnit (2*b) ∨ IsUnit ((derivative (dehom (ZMod p) f r)).eval a))

theorem homScale {S : Type} [CommRing S] (u a b : S) (j d : ℕ) (hj : j ≤ d) :
    u^d * (a^j * b^(d-j)) = (u*a)^j * (u*b)^(d-j) := by
  rw [mul_pow, mul_pow, show u^d = u^j * u^(d-j) from by rw [← pow_add, Nat.add_sub_of_le hj]]
  ring

theorem curveScale {S : Type} [CommRing S] (w : Point) (f : Fin 5 → ℤ) (r : Bool)
    (u : S) (hu : u * den r w = 1) (h : w.z^2 = quartic f w) :
    (u^2 * w.z)^2 = (dehom S f r).eval (u * num r w) := by
  rw [mul_pow, ← pow_mul, ← Int.cast_pow, h]
  simp only [quartic, dehom, Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.mul_sum,
    eval_finsetSum, eval_mul, eval_C, eval_pow]
  apply sum_congr rfl
  intro j _
  have he : u^(2*2) * (f j * (w.a : S)^j.val * (w.b : S)^(4-j.val)) =
      f j * ((u*w.a)^j.val * (u*w.b)^(4-j.val)) := by
    rw [← homScale u (w.a : S) (w.b : S) j.val 4 (by omega)]
    ring
  rw [he]
  cases r <;> simp [den, num] at hu ⊢ <;> rw [hu] <;> ring

theorem chartOfPolys {I : Type} {l p : ℕ} (hl : 2 ≤ l) (W : I → Point)
    (u t : I → R p l) (hu : ∀ i, IsUnit (u i)) (ht : ∀ i, (p : R p l) ∣ t i)
    (A B Z : Polynomial (R p l))
    (ha : ∀ i, A.eval (t i) = u i * (W i).a) (hb : ∀ i, B.eval (t i) = u i * (W i).b)
    (hz : ∀ i, Z.eval (t i) = u i ^ 2 * (W i).z) : Chart p l W := by
  refine ⟨u,t,Sum.elim (fun j => A^j.val * B^(l-j.val))
    (fun j => A^j.val * B^(l-2-j.val) * Z),hu,ht,?_⟩
  intro i j
  cases j with
  | inl j =>
    simp only [mon, Int.cast_mul, Int.cast_pow, Sum.elim_inl, eval_mul, eval_pow, ha, hb]
    exact homScale _ _ _ _ _ (by omega)
  | inr j =>
    simp only [mon, Int.cast_mul, Int.cast_pow, Sum.elim_inr, eval_mul, eval_pow, ha, hb, hz]
    rw [← homScale _ _ _ j.val (l-2) (by omega),
      show u i ^ l = u i ^ (l-2) * u i ^ 2 from by rw [← pow_add, Nat.sub_add_cancel hl]]
    ring

theorem smoothChart {I : Type} {l p : ℕ} (hl : 2 ≤ l) (W : I → Point) (f : Fin 5 → ℤ)
    (r : Bool) (a b : ZMod p) (h : SmoothClass p W f r a b)
    (curve : ∀ i, (W i).z ^ 2 = quartic f (W i)) : Chart p l W := by
  have hd : p ∣ p ^ q l := dvd_pow_self _ (by unfold q; exact Nat.mul_ne_zero (by omega) (by omega))
  let ρ := ZMod.castHom hd (ZMod p)
  have sur : Function.Surjective ρ := ZMod.castHom_surjective hd
  have hunit (i : I) : IsUnit (den r (W i) : R p l) :=
    liftUnit ρ sur (by rw [map_intCast]; exact (h.1 i).1)
  choose u hu using fun i => (hunit i).exists_left_inv
  have units (i) : IsUnit (u i) :=
    isUnit_of_mul_isUnit_left (show IsUnit (u i * den r (W i)) from (hu i).symm ▸ isUnit_one)
  let x := fun i => u i * (num r (W i) : R p l)
  let y := fun i => u i ^ 2 * ((W i).z : R p l)
  have hr (i) : ρ (u i) * den r (W i) = 1 := by
    simpa only [map_mul, map_intCast, map_one] using congrArg ρ (hu i)
  have hx (i) : ρ (x i) = a := by
    dsimp only [x]
    rw [map_mul, map_intCast, (h.1 i).2.1, mul_left_comm, hr, mul_one]
  have hy (i) : ρ (y i) = b := by
    dsimp only [y]
    rw [map_mul, map_pow, map_intCast, (h.1 i).2.2, mul_left_comm, ← mul_pow, hr, one_pow, mul_one]
  have hm : (dehom (R p l) f r).map ρ = dehom (ZMod p) f r := by
    cases r <;> simp [dehom, Polynomial.map_sum]
  obtain ⟨t,P,Q,ht,hP,hQ⟩ := parametrize ρ sur (dehom (R p l) f r) x y a b hx hy
    (fun i => curveScale _ _ _ _ (hu i) (curve i)) (hm.symm ▸ h.2)
  cases r with
  | false => exact chartOfPolys hl W u t units ht P 1 Q hP (fun i => by rw [eval_one]; exact (hu i).symm) hQ
  | true => exact chartOfPolys hl W u t units ht 1 P Q (fun i => by rw [eval_one]; exact (hu i).symm) hP hQ

end Lifting
end
end R09
