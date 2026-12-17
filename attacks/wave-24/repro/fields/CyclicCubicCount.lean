import CubicResolvent
import CubicEmbeddingIndex

noncomputable section
namespace CubicFields
open NumberField Module ClassGroupsAndFields.CountingFields

theorem code_size {F : Subfields} {a b : ℕ} (h : Encodes F a b) :
    7 ≤ Real.sqrt ((discr F.1).natAbs : ℝ) ∧
    (b : ℝ)^2 + 27*(a : ℝ)^2 = 4 * Real.sqrt ((discr F.1).natAbs : ℝ) := by
  obtain ⟨ha, hb, m, _, _, _, hD, hm, _⟩ := h
  have he : (4 : ℝ)*m = (b : ℝ)^2 + 27*(a : ℝ)^2 := by exact_mod_cast hm
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h7 : (7 : ℝ) ≤ m := by nlinarith
  rw [Frozen.cast_discr, hD, Int.cast_pow, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)]
  exact ⟨h7, he.symm⟩

/-- Exact finite rectangle, valid even for real X below the first field. -/
theorem cyclic_box (X : ℝ) (s : Set Subfields)
    (hs : ∀ F ∈ s, F ∈ Frozen.cubic X ∧ IsGalois ℚ F.1 ∧ IsCyclic (F.1 ≃ₐ[ℚ] F.1)) :
    s.ncard ≤ ⌊Real.sqrt (4 * Real.sqrt X / 27)⌋₊ * ⌊Real.sqrt (4 * Real.sqrt X)⌋₊ := by
  classical
  let A := Set.Icc 1 ⌊Real.sqrt (4 * Real.sqrt X / 27)⌋₊
  let B := Set.Icc 1 ⌊Real.sqrt (4 * Real.sqrt X)⌋₊
  have exists_code (F : s) : ∃ p : ℕ × ℕ, Encodes F.1 p.1 p.2 := by
    obtain ⟨hd, hg, hc⟩ := hs _ F.property
    obtain ⟨a,b,h⟩ := code_exists F.1 hd.1
    exact ⟨(a,b), h⟩
  choose f hf using exists_code
  have hmem (F : s) : f F ∈ A ×ˢ B := by
    have h := hf F
    have hb := (code_size h).2
    have hle := Real.sqrt_le_sqrt (show ((discr F.1.1).natAbs : ℝ) ≤ X from
      (hs _ F.property).1.2)
    refine ⟨⟨h.1, Nat.le_floor (Real.le_sqrt_of_sq_le ?_)⟩,
      ⟨h.2.1, Nat.le_floor (Real.le_sqrt_of_sq_le ?_)⟩⟩
    · nlinarith [sq_nonneg ((f F).2 : ℝ)]
    · nlinarith [sq_nonneg ((f F).1 : ℝ)]
  let g : s → ↥(A ×ˢ B) := fun F => ⟨f F, hmem F⟩
  have hinj : Function.Injective g := by
    intro F G e
    have he : f F = f G := congrArg Subtype.val e
    apply Subtype.ext
    exact code_unique (hs _ F.property).1.1 (hs _ G.property).1.1 (hf F) (by rw [he]; exact hf G)
  have hfinite : (A ×ˢ B).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let _ := hfinite.fintype
  have hn := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_prod] at hn
  simpa only [A, B, Set.ncard_Icc_nat, Nat.add_sub_cancel] using hn

private theorem box_cost (Y : ℝ) (hY : 0 ≤ Y) :
    (↑(⌊Real.sqrt (4 * Y / 27)⌋₊ * ⌊Real.sqrt (4 * Y)⌋₊) : ℝ) ≤ Y := by
  rw [Nat.cast_mul]
  refine (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.floor_le (Real.sqrt_nonneg _))
    (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
  exact ⟨hY, by nlinarith [sq_nonneg Y]⟩


/-- At index two there is no logarithmic loss. -/
theorem indexed_sqrt (X : ℝ) : ((Frozen.indexed X 2).ncard : ℝ) ≤ Real.sqrt X := by
  have h := cyclic_box X (Frozen.indexed X 2) (by
    intro F hF
    rw [EmbeddingIndex.cubic_two] at hF
    exact hF)
  exact (Nat.cast_le.mpr h).trans (box_cost _ (Real.sqrt_nonneg X))

theorem indexed_two (X : ℝ) (hX : 1 ≤ X) :
    ((Frozen.indexed X 2).ncard : ℝ) ≤ 3 * Real.sqrt X * (1 + Real.log (Real.sqrt X)) := by
  refine (indexed_sqrt X).trans ?_
  have h1 := Real.one_le_sqrt.mpr hX
  nlinarith [Real.log_nonneg h1]

theorem no_cyclic_below_49 (X : ℝ) (hX : X < 49) : Frozen.indexed X 2 = ∅ := by
  rw [EmbeddingIndex.cubic_two]
  apply Set.eq_empty_of_forall_notMem
  rintro F ⟨h, hg, hc⟩
  obtain ⟨a,b,hc'⟩ := code_exists F h.1
  have h7 := (code_size hc').1
  have hx : ((discr F.1).natAbs : ℝ) < 7^2 := lt_of_le_of_lt h.2 (by norm_num; exact hX)
  exact (Real.sqrt_lt (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 7) |>.mpr hx).not_ge h7

open Polynomial
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem cubic_integral {u : K} (a b : ℤ) (he : u^3 = (a : K)*u - b) :
    IsIntegral ℤ u := by
  refine ⟨X^3 - (C a * X - C b), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_add_left degree_C_le 1) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  · simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, he]
    simp

private theorem area_multiple (r : Rotation K) (hd : finrank ℚ K = 3)
    {m : ℤ} (hD : discr K = m^2) (t : K) (hi : IsIntegral ℤ t) :
    ∃ d : ℤ, r.area t = (d : K)*m := by
  obtain ⟨x,n,hx,hn,_,gen⟩ := r.integral_orbit
  obtain ⟨a,b,c,he⟩ := gen t hi
  have hm : n^2 = m^2 := (r.area_discr hd hx hn gen).symm.trans hD
  have he' : r.area t = ((b^2-b*c+c^2 : ℤ) : K)*n := by
    rw [he, hn]
    simp only [Rotation.area, Rotation.diff, map_add, map_sub, map_mul, map_intCast, r.cube,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with h|h
  · exact ⟨_, by rw [he', h]⟩
  · exact ⟨-(b^2-b*c+c^2), by rw [he', h, Int.cast_neg, Int.cast_neg]; ring⟩

/-- No integral further scaling of the trace-zero root is possible. -/
private theorem indivisible_root (r : Rotation K) (hd : finrank ℚ K = 3)
    {m c : ℤ} (hD : discr K = m^2) (u : K)
    (hw : r.s (r.s u) = -u-r.s u) (hq : (m : K) = u^2 + u*r.s u + r.s u^2)
    (he : u^3 = (m : K)*u - c*m) (p : ℕ) (hp : p.Prime)
    (hm : (p : ℤ)^2 ∣ m) (hc : (p : ℤ)^3 ∣ c*m) : False := by
  have h0 : (m : K) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    intro e
    exact discr_ne_zero K (by rw [hD, e]; norm_num)
  have hn : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hc
  have ha' : (m : K) = (p : K)^2 * a := by exact_mod_cast ha
  have hb' : (c : K)*m = (p : K)^3 * b := by exact_mod_cast hb
  have hi : IsIntegral ℤ (u/p) := by
    apply cubic_integral a b
    rw [div_pow, he, hb', ha']
    field_simp
  obtain ⟨d,hd'⟩ := area_multiple r hd hD (u/p) hi
  have h3 : (p : ℤ)^2*d = 3 := by
    suffices (p : K)^2*d = 3 by exact_mod_cast this
    apply mul_right_cancel₀ h0
    rw [mul_assoc, ← hd', hq]
    simp only [Rotation.area, Rotation.diff, map_div₀, map_sub, map_natCast, hw]
    field_simp
    ring
  have hdv : p^2 ∣ 3 := by exact_mod_cast (show (p : ℤ)^2 ∣ 3 from ⟨d,h3.symm⟩)
  have := Nat.le_of_dvd (by decide : 0 < 3) hdv
  nlinarith [hp.two_le]

private theorem square_factor (r : Rotation K) (hd : finrank ℚ K = 3)
    {m c : ℤ} (hD : discr K = m^2) (u : K)
    (hw : r.s (r.s u) = -u-r.s u) (hq : (m : K) = u^2 + u*r.s u + r.s u^2)
    (he : u^3 = (m : K)*u - c*m) (p : ℕ) (hp : p.Prime)
    (hm : (p : ℤ)^2 ∣ m) : p = 3 := by
  have h0 : (m : K) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    intro e
    exact discr_ne_zero K (by rw [hD, e]; norm_num)
  have hn : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : IsIntegral ℤ u := cubic_integral m (c*m) (by rw [Int.cast_mul, he])
  have hv : IsIntegral ℤ (u^2/p) := by
    obtain ⟨a,ha⟩ := hm
    have ha' : (m : K) = (p : K)^2 * a := by exact_mod_cast ha
    apply IsIntegral.of_pow (show 0 < 3 by decide)
    have e : (u^2/(p : K))^3 = ((p*a^2 : ℤ) : K) * (u-c)^2 := by
      rw [div_pow, pow_right_comm, he, ha']
      push_cast
      field_simp
    rw [e]
    have hi (z : ℤ) : IsIntegral ℤ (z : K) := by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K z))
    exact (hi _).mul ((hu.sub (hi c)).pow 2)
  obtain ⟨a,ha⟩ := area_multiple r hd hD u hu
  obtain ⟨b,hb⟩ := area_multiple r hd hD _ hv
  obtain ⟨d,hd'⟩ := area_multiple r hd hD _ (hu.add hv)
  have hcross : (p : K)*(r.area (u + u^2/p) - r.area u - r.area (u^2/p)) =
      -9*(c : K)*m := by
    have he' : u*r.s u*(-u-r.s u) = -(c : K)*m := by
      linear_combination he + u*hq
    rw [show -9*(c : K)*m = 9*(-(c : K)*m) by ring, ← he']
    simp only [Rotation.area, Rotation.diff, map_add, map_div₀, map_pow, map_sub, map_natCast, hw]
    field_simp
    ring
  rw [hd', ha, hb] at hcross
  have hdiv : (p : ℤ) ∣ 9*c := by
    refine ⟨-(d-a-b), ?_⟩
    suffices (9 : K)*c = p*(-((d : K)-a-b)) by exact_mod_cast this
    apply mul_right_cancel₀ h0
    linear_combination hcross
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with h|h
  · have hh : p ∣ 3^2 := by norm_num; exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hh)
  · exact (indivisible_root r hd hD u hw hq he p hp hm (by
      rw [show (p : ℤ)^3 = (p : ℤ)*p^2 by ring]
      exact mul_dvd_mul h hm)).elim

private theorem no_inert {m k c : ℤ} (hk : 4*m = k^2 + 27*c^2)
    (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (hm : (p : ℤ) ∣ m)
    (hsq : ¬ (p : ℤ)^2 ∣ m) : p % 3 = 1 := by
  have h2 : p ≠ 2 := by
    intro e
    subst p
    norm_num at hm hsq
    have he : (4 : ZMod 16)*(m : ZMod 16) = (k : ZMod 16)^2 + 27*(c : ZMod 16)^2 := by
      simpa using congrArg (Int.castRingHom (ZMod 16)) hk
    have hh : ∀ a b : ZMod 16, a^2 + 27*b^2 ≠ 8 := by decide
    obtain ⟨z, hz⟩ : ∃ z : ℤ, m = 4*z+2 := by exact ⟨m/4, by omega⟩
    apply hh k c
    rw [← he, hz]
    push_cast
    have h16 : (16 : ZMod 16) = 0 := by decide
    linear_combination (z : ZMod 16) * h16
  have hnc : ¬ (p : ℤ) ∣ c := by
    intro hc
    have hk' : (p : ℤ) ∣ k^2 := by
      rw [show k^2 = 4*m - 27*c^2 by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right (dvd_pow hc (by decide)) _)
    have hd := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hk'
    have hf : (p : ℤ)^2 ∣ 4*m := by
      rw [hk]
      exact dvd_add (pow_dvd_pow_of_dvd hd _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc _) _)
    have h4 : ¬ (p : ℤ) ∣ 4 := by
      intro h
      have h' : p ∣ 2^2 := by norm_num; exact_mod_cast h
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
    exact hsq ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ h4 hf)
  let _ : Fact p.Prime := ⟨hp⟩
  have hn (q : ℕ) (hq : q.Prime) (hnq : p ≠ q) : (q : ZMod p) ≠ 0 := by
    intro h
    exact hnq ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h2' : (2 : ZMod p) ≠ 0 := by simpa using hn _ Nat.prime_two h2
  have h3' : (3 : ZMod p) ≠ 0 := by simpa using hn _ Nat.prime_three h3
  have hc' : (c : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hnc
  have he : (4 : ZMod p)*(m : ZMod p) = (k : ZMod p)^2 + 27*(c : ZMod p)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) hk
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm, mul_zero] at he
  let z : ZMod p := (k - 3*c) / (2*3*c)
  have hpoly : z^2+z+1 = 0 := by
    unfold z
    field_simp
    linear_combination -he
  have hz : z^3 = 1 := by linear_combination (z-1)*hpoly
  have hne : z ≠ 1 := by
    intro e
    apply h3'
    rw [e] at hpoly
    linear_combination hpoly
  have hpow : z^(p%3) = z := by
    have hh := congrArg (fun n : ℕ => z^n) (Nat.mod_add_div p 3)
    simpa only [pow_add, pow_mul, hz, one_pow, mul_one, ZMod.pow_card] using hh
  have hlt := Nat.mod_lt p (by decide : 0 < 3)
  by_contra h
  rcases (show p%3 = 0 ∨ p%3 = 2 by omega) with e|e
  · rw [e, pow_zero] at hpow
    exact hne hpow.symm
  · rw [e] at hpow
    apply hne
    linear_combination hz - (z+1)*hpow

/-- The square root has precisely the allowed exponents. No appeal to
Kronecker–Weber or to the conductor–discriminant formula. -/
theorem local_support (hd : finrank ℚ K = 3) [IsGalois ℚ K] [IsCyclic (K ≃ₐ[ℚ] K)] :
    ∃ m : ℤ, discr K = m^2 ∧ 7 ≤ m ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ m →
        (p = 3 ∧ 9 ∣ m ∧ ¬ 27 ∣ m) ∨ (p % 3 = 1 ∧ ¬ (p : ℤ)^2 ∣ m)) := by
  obtain ⟨r⟩ := rotation_exists hd
  obtain ⟨m,c,k,u,hD,hk,hc,hn,_,hw,hq,hp⟩ := r.resolvent hd
  have he : u^3 = (m : K)*u - c*m := by
    rw [hw] at hp
    linear_combination -u*hq + hp
  refine ⟨m, hD, ?_, fun p hpr hm => ?_⟩
  · have h (n : ℤ) (h : n ≠ 0) : 1 ≤ n^2 := by
      rcases lt_or_gt_of_ne h with h|h <;> nlinarith
    nlinarith [h c hc, h k hn]
  by_cases e : p = 3
  · subst p
    norm_num at hm
    have hk' : 3 ∣ k := by
      have h : (3 : ℤ) ∣ k^2 := by
        rw [show k^2 = 4*m-27*c^2 by linarith]
        exact dvd_sub (dvd_mul_of_dvd_right hm _)
          (dvd_mul_of_dvd_left (by norm_num : (3 : ℤ) ∣ 27) _)
      exact (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow h
    obtain ⟨d,hd'⟩ := hk'
    rw [hd'] at hk
    have h9 : 9 ∣ m := by exact ⟨(m-2*d^2-6*c^2), by linarith⟩
    refine Or.inl ⟨rfl,h9,fun h27 => ?_⟩
    exact indivisible_root r hd hD u hw hq he 3 hpr (by norm_num; exact h9)
      (by norm_num; exact dvd_mul_of_dvd_right h27 _)
  · have hs : ¬(p : ℤ)^2 ∣ m := fun hh => e (square_factor r hd hD u hw hq he p hpr hh)
    exact Or.inr ⟨no_inert hk p hpr e hm hs,hs⟩

end CubicFields
