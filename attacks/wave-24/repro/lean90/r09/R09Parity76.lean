import R09Parity76Freeze

namespace R09Parity76
noncomputable section

namespace Row
variable {M L Ω : Type} [Field M] [Field L] [Field Ω] (r : Row M L Ω)

theorem twoTraces (h : r.Good) :
    r.b r.T * r.s r.U = r.pj * r.pk * (r.y r.tj - r.y r.tk) ^ 2 := by
  unfold U
  rw [map_sub, map_mul, map_mul, map_ofNat]
  change r.b r.T * (2 * (r.s r.p * r.s r.yi) - r.b r.T) = _
  rw [h.marked]
  linear_combination r.s r.p * h.traceQ -
    (r.pj * r.y r.tj ^ 2 + r.pk * r.y r.tk ^ 2) * h.traceP

theorem difference (h : r.Good) :
    r.y r.tj - r.y r.tk = (r.tj - r.tk) * r.s r.w := by
  unfold w
  rw [map_add, map_mul, map_sub]
  change _ = _ * (r.b r.c₁ + r.b r.c₂ * (r.b r.tr - r.s r.t))
  rw [h.sum]
  unfold y
  ring

theorem derivativeAt (h : r.Good) :
    r.s r.df = (r.s r.t - r.tj) * (r.s r.t - r.tk) := by
  unfold df
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  change 3 * r.s r.t ^ 2 - 2 * r.b r.tr * r.s r.t + r.b r.pair = _
  rw [h.sum, h.sym]
  ring

theorem vandermonde (h : r.Good) :
    (r.tj - r.tk) ^ 2 * r.s r.df ^ 2 = r.b r.disc := by
  rw [r.derivativeAt h]
  unfold disc
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, h.sum, h.sym, h.prod]
  ring

/-- Clear both denominators upstairs, and use injectivity only after
everything on both sides is the image of an element of L. -/
theorem descendCleared (h : r.Good) :
    r.i r.T * r.U * r.p * r.df ^ 2 = r.i (r.N * r.disc) * r.w ^ 2 := by
  apply r.s.injective
  simp only [map_mul, map_pow]
  change r.b r.T * r.s r.U * r.s r.p * r.s r.df ^ 2 =
    r.b r.N * r.b r.disc * r.s r.w ^ 2
  rw [r.twoTraces h, r.difference h, h.norm, ← r.vandermonde h]
  ring

theorem descend (h : r.Good) : r.Descent := by
  have hN := (map_ne_zero r.b).mpr h.nonzero
  rw [h.norm, mul_ne_zero_iff, mul_ne_zero_iff] at hN
  have hp := (map_ne_zero r.s).mp hN.1.1
  have hu : r.b r.T * r.s r.U ≠ 0 := by
    rw [r.twoTraces h]
    exact mul_ne_zero (mul_ne_zero hN.1.2 hN.2) (pow_ne_zero 2 (sub_ne_zero.mpr h.distinct))
  obtain ⟨ht, hu'⟩ := mul_ne_zero_iff.mp hu
  have hf : r.df ≠ 0 := by
    apply (map_ne_zero r.s).mp
    rw [r.derivativeAt h]
    exact mul_ne_zero (sub_ne_zero.mpr h.sepij) (sub_ne_zero.mpr h.sepik)
  have hd : r.disc ≠ 0 := by
    apply (map_ne_zero r.b).mp
    rw [← r.vandermonde h]
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h.sepjk))
      (pow_ne_zero 2 ((map_ne_zero r.s).mpr hf))
  have hw : r.w ≠ 0 := by
    intro he
    have hy := r.difference h
    rw [he, map_zero, mul_zero] at hy
    exact h.distinct (sub_eq_zero.mp hy)
  have hq : r.s r.w = (r.y r.tj - r.y r.tk) / (r.tj - r.tk) := by
    apply (eq_div_iff (sub_ne_zero.mpr h.sepjk)).mpr
    rw [r.difference h, mul_comm]
  refine ⟨r.twoTraces h, hq, ?_, r.derivativeAt h, r.vandermonde h,
    ⟨(map_ne_zero r.b).mp ht, (map_ne_zero r.s).mp hu', hp, hf,
      div_ne_zero hw hf, mul_ne_zero h.nonzero hd⟩, r.descendCleared h, ?_⟩
  · rw [hq, ← neg_sub (r.y r.tj), ← neg_sub r.tj, neg_div_neg_eq]
  · unfold z
    rw [div_pow, div_mul_div_comm]
    apply (eq_div_iff (mul_ne_zero hp (pow_ne_zero 2 hf))).mpr
    rw [← mul_assoc]
    exact r.descendCleared h

theorem signedSquare {d : ℤ} {n idx : ℕ} (a : r.SignedIndex d n idx) :
    (r.N * r.disc) ^ 2 = (((n : M) * (idx : M)) ^ 2) ^ 2 := by
  rw [a.indexSquare, ← mul_assoc, mul_comm r.N]
  rcases a.signedNorm with he | he <;> rw [he] <;> ring

end Row

theorem algebra : Algebra := by
  intro M L Ω _ _ _ r h
  exact r.descend h

theorem evenVal {F : Type} [Field F] {v : F → ℤ} (hv : Normalized v)
    {x y : F} (hx : x ≠ 0) (he : x ^ 2 = (y ^ 2) ^ 2) : v x = 2 * v y := by
  have hy : y ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hx
    rw [he, h]
    norm_num
  have eq := congrArg v he
  simp only [sq, hv.1 x x hx hx, hv.1 (y * y) (y * y) (mul_ne_zero hy hy)
    (mul_ne_zero hy hy), hv.1 y y hy hy] at eq
  omega

/-- No valuation on Ω occurs in this computation. -/
theorem exactValuation {M L Ω : Type} [Field M] [Field L] [Field Ω]
    {r : Row M L Ω} {v : M → ℤ} {u : L → ℤ} {e : ℕ} {δ : ℤ}
    (g : r.Descent) (h : Transport r v u e δ) :
    (e : ℤ) * v r.T + u r.U + u r.p =
      (e : ℤ) * v (r.N * r.disc) + 2 * u r.z := by
  obtain ⟨ht, hu, hp, _, hz, hn⟩ := g.regular
  have hi := (map_ne_zero r.i).mpr ht
  have hprod : r.i r.T * r.U * r.p = r.i (r.N * r.disc) * (r.z * r.z) := by
    rw [g.inside, mul_right_comm, div_mul_cancel₀ _ hp, sq]
  have he := congrArg u hprod
  rw [h.factor.1 _ _ (mul_ne_zero hi hu) hp, h.factor.1 _ _ hi hu,
    h.factor.1 _ _ ((map_ne_zero r.i).mpr hn) (mul_ne_zero hz hz),
    h.factor.1 _ _ hz hz, h.restriction _ ht, h.restriction _ hn] at he
  rw [two_mul]
  exact he

theorem localParity : LocalParity := by
  intro M L Ω _ _ _ r d n idx v u e δ g a h
  have t := r.descend g
  have hn := evenVal h.base t.regular.2.2.2.2.2 (r.signedSquare a)
  have htwo : (e : ℤ) * v (r.N * r.disc) = 2 * ((e : ℤ) * v ((n : M) * (idx : M))) := by
    rw [hn]; ring
  have he := exactValuation t h
  rw [htwo] at he
  have hd := h.different
  exact ⟨t, by omega, by omega⟩

theorem uniqueParity : UniqueParity := by
  intro ℓ J a δ e hp
  obtain ⟨M, fM, T, v, _, _, _, ⟨j₀, _, _, hj₀⟩, rows⟩ := hp
  have hb : Bit a δ e (v T % 2) := by
    refine ⟨by omega, ?_⟩
    intro j
    rcases rows j with ⟨ha, hd, he⟩ | ⟨L, Ω, fL, fΩ, r, d, n, idx, u, e', δ',
      ht, g, sn, tr, ha, hd, he⟩
    · simp [ha, hd, he]
    · have h := (localParity r d n idx v u e' δ' g sn tr).2.2
      rw [ha, hd, he, h, ht, Int.mul_emod, Int.mul_emod (e' : ℤ) (v T % 2), Int.emod_emod]
  exact ⟨_, hb, fun _ h => Controls.pin j₀ hj₀ h hb⟩

theorem productExponent (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (ℓ : ℕ) :
    (∏ p ∈ P, p).factorization ℓ = if ℓ ∈ P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
  by_cases h : ℓ ∈ P
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single ℓ]
    · simp [(hp ℓ h).factorization]
    · intro p h' hn
      simp [(hp p h').factorization, hn]
    · exact fun hn => (hn h).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p h'
    have hn : p ≠ ℓ := fun he => h (he ▸ h')
    simp [(hp p h').factorization, hn]

theorem halve {a δ : ℤ} {e q : ℕ} (hi : 0 ≤ a + δ)
    (he : (a + δ) % 2 = ((e : ℤ) * (q : ℤ)) % 2) :
    ∃ k : ℕ, a + δ + (e : ℤ) * (q : ℤ) = 2 * (k : ℤ) := by
  have hz : 0 ≤ (e : ℤ) * (q : ℤ) := by positivity
  refine ⟨((a + δ + (e : ℤ) * (q : ℤ)) / 2).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem correction : Correction := by
  classical
  intro S D hs bits
  let P := S.filter fun ℓ => Bit (D.a ℓ) (D.δ ℓ) (D.e ℓ) 1
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (hs p (Finset.mem_filter.mp h).1).1
  let m := ∏ p ∈ P, p
  have hm : 0 < m := Finset.prod_pos fun p h => (hp p h).pos
  have exp : ∀ ℓ, m.factorization ℓ = if ℓ ∈ P then 1 else 0 := productExponent P hp
  have sf : Squarefree m := by
    apply (Nat.squarefree_iff_factorization_le_one hm.ne').mpr
    intro ℓ
    rw [exp]
    split <;> decide
  have away : ∀ ℓ ∉ S, m.factorization ℓ = 0 := by
    intro ℓ h
    have out : ℓ ∉ P := fun h' => h (Finset.mem_filter.mp h').1
    simp only [exp, out, ↓reduceIte]
  have bit : ∀ ℓ ∈ S, Bit (D.a ℓ) (D.δ ℓ) (D.e ℓ) (m.factorization ℓ) := by
    intro ℓ h
    rw [exp]
    split
    · next h' => exact_mod_cast (Finset.mem_filter.mp h').2
    · next h' =>
        obtain ⟨b, hb, _⟩ := bits ℓ h
        rcases hb.1 with z | o
        · rw [z] at hb
          exact_mod_cast hb
        · rw [o] at hb
          exact (h' (Finset.mem_filter.mpr ⟨h, hb⟩)).elim
  have halves : ∀ ℓ ∈ S, Halves D m ℓ :=
    fun ℓ h j => halve ((hs ℓ h).2 j) ((bit ℓ h).2 j)
  refine ⟨m, ⟨hm, sf, away, fun ℓ h => ⟨bit ℓ h, halves ℓ h⟩, ?_⟩, ?_⟩
  · intro h ℓ
    by_cases hl : ℓ ∈ S
    · exact halves ℓ hl
    · intro j
      exact ⟨0, by rw [h ℓ hl j, away ℓ hl]; norm_num⟩
  · intro m' sol
    apply Nat.eq_of_factorization_eq sol.1.ne' hm.ne'
    intro ℓ
    by_cases hl : ℓ ∈ S
    · have he := (bits ℓ hl).unique (sol.2.2.2.1 ℓ hl).1 (bit ℓ hl)
      exact_mod_cast he
    · rw [sol.2.2.1 ℓ hl, away ℓ hl]

theorem target : Target := ⟨algebra, localParity, uniqueParity, correction⟩

end
end R09Parity76
