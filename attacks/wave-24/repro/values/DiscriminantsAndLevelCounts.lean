import Mathlib

namespace QuarticDiscriminant
open NumberField NumberField.InfinitePlace Module

variable (K : Type) [Field K] [NumberField K]

theorem support (m : ℕ) :
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ discr K → p ∣ m) ↔
    ∀ p : ℕ, p.Prime → ¬ p ∣ m →
    ∀ (P : Ideal (𝓞 K)) (_hP : P.IsMaximal), P.LiesOver (Ideal.span {(p:ℤ)}) →
      Algebra.IsUnramifiedAt ℤ P := by
  constructor
  · intro h p hp hm
    exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp (mt (h p hp) hm)
  · intro h p hp hd
    by_contra hn
    exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mpr (h p hp hn) hd

theorem signed (D : ℕ) (h : (discr K).natAbs = D) :
    discr K = (-1)^nrComplexPlaces K * (D:ℤ) := by
  rw [← h,← sign_discr,Int.sign_mul_natAbs]

theorem signature (h : finrank ℚ K = 4) :
    (discr K < 0 ↔ nrRealPlaces K = 2) ∧
    (0 < discr K ↔ nrRealPlaces K = 4 ∨ nrRealPlaces K = 0) := by
  have e := card_add_two_mul_card_eq_rank K
  have s := signed K _ rfl
  have hn := discr_ne_zero K
  have ha := abs_nonneg (discr K)
  have l : nrComplexPlaces K ≤ 2 := by omega
  interval_cases nrComplexPlaces K <;> norm_num at s <;> omega

end QuarticDiscriminant

namespace LevelCount

def scaled (D : ℕ) (r : ℚ) := (D * r.num : ℤ) / (r.den : ℤ)
def residue (D p : ℕ) (r : ℚ) : ℕ := (scaled D r % (p : ℤ)).toNat

theorem clearDen {D : ℕ} {r : ℚ} (h : ∃ a : ℤ, (D:ℚ)*r = a) :
    (scaled D r : ℚ) = D*r := by
  obtain ⟨a,ha⟩ := h
  have hq : (D:ℚ)*r.num = r.den * (a:ℚ) := by
    rw [← Rat.num_div_den r,← mul_div_assoc] at ha
    rw [mul_comm (r.den:ℚ)]
    exact (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp ha
  have hi : (D:ℤ)*r.num = r.den * a := by exact_mod_cast hq
  rw [scaled, Int.ediv_eq_of_eq_mul_right (by exact_mod_cast r.den_ne_zero) hi, ha]

theorem badCard {D p H : ℕ} (hD : 0 < D) (hp : 0 < p) (B : Finset ℕ) (T : Finset ℚ)
    (ht : ∀ r ∈ T, (∃ a : ℤ, (D:ℚ)*r = a) ∧ |scaled D r| ≤ (H:ℤ) ∧ residue D p r ∈ B) :
    T.card ≤ B.card * (2*H / p + 1) := by
  let f (r : ℚ) := (residue D p r, ((scaled D r + H) / (p:ℤ)).toNat)
  have pp : (0:ℤ) < p := by exact_mod_cast hp
  have bounds (r : ℚ) (hr : r ∈ T) : 0 ≤ (scaled D r + H) / (p:ℤ) ∧
      (scaled D r + H) / (p:ℤ) ≤ (2*(H:ℤ))/p := by
    obtain ⟨hl,hu⟩ := abs_le.mp (ht r hr).2.1
    exact ⟨Int.ediv_nonneg (by omega) pp.le,Int.ediv_le_ediv pp (by omega)⟩
  have eqRem (x : ℤ) :
      (x+H)%(p:ℤ) = (x%(p:ℤ)+H)%(p:ℤ) := by simp
  have hm : Set.MapsTo f (↑T) (↑(B ×ˢ Finset.range (2*H/p+1))) := by
    intro r hr
    refine Finset.mem_product.mpr ⟨(ht r hr).2.2,Finset.mem_range.mpr ?_⟩
    change ((scaled D r + H)/(p:ℤ)).toNat < 2*H/p+1
    obtain ⟨h₀,h⟩ := bounds r hr
    have h' : (2*(H:ℤ))/(p:ℤ) = ((2*H/p : ℕ):ℤ) := by push_cast; rfl
    rw [h'] at h
    omega
  have inj : Set.InjOn f (↑T) := by
    intro r hr s hs h
    obtain ⟨hrm,hq⟩ := Prod.mk.inj h
    unfold residue at hrm
    have r₀ := Int.emod_nonneg (scaled D r) pp.ne'
    have s₀ := Int.emod_nonneg (scaled D s) pp.ne'
    have re : scaled D r % (p:ℤ) = scaled D s % (p:ℤ) := by omega
    have qr := (bounds r hr).1
    have qs := (bounds s hs).1
    have qe : (scaled D r + H) / (p:ℤ) = (scaled D s + H) / (p:ℤ) := by omega
    have e := Int.emod_add_ediv_mul (scaled D r + H) (p:ℤ)
    rw [eqRem,re,← eqRem,qe,Int.emod_add_ediv_mul] at e
    have v : scaled D s = scaled D r := by omega
    apply mul_left_cancel₀ (show (D:ℚ) ≠ 0 by positivity)
    rw [← clearDen (ht r hr).1,← clearDen (ht s hs).1,v]
  have hc := Finset.card_le_card_of_injOn f hm inj
  rw [Finset.card_product,Finset.card_range] at hc
  exact hc


theorem height {D : ℕ} {N : ℝ} {r : ℚ} (hr : ∃ a : ℤ, (D:ℚ)*r = a)
    (hs : |(r:ℝ)| ≤ N) : |scaled D r| ≤ (⌊(D:ℝ)*N⌋₊:ℤ) := by
  have e : (scaled D r:ℝ) = D * (r:ℝ) := by exact_mod_cast clearDen hr
  have he : ((scaled D r).natAbs : ℝ) ≤ (D:ℝ)*N := by
    rw [Nat.cast_natAbs,Int.cast_abs,e,abs_mul,abs_of_nonneg (Nat.cast_nonneg D)]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.le_floor he

theorem window {N η : ℝ} (hn : 1 ≤ N) (he : η < 1) :
    ∃ p : ℕ, p.Prime ∧ N^(1-η) ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N^(1-η) := by
  let x := N^(1-η)
  have h : 1 ≤ x := Real.one_le_rpow hn (by linarith)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.ne_of_gt ((Nat.one_le_floor_iff x).mpr h))
  have h' : (⌊x⌋₊:ℝ)+1 ≤ p := by exact_mod_cast hl
  have hu' : (p:ℝ) ≤ 2*⌊x⌋₊ := by exact_mod_cast hu
  exact ⟨p,hp,(Nat.lt_floor_add_one x).le.trans h',hu'.trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ x)) (by norm_num))⟩

theorem uniformBad {D p : ℕ} {N η A : ℝ} (hD : 0 < D) (hp : 0 < p)
    (hn : 1 ≤ N) (he : 0 < η) (hw : N^(1-η) ≤ (p:ℝ)) (B : Finset ℕ)
    (hb : (B.card:ℝ) ≤ A*N^(1-5*η/4)) (T : Finset ℚ)
    (ht : ∀ r ∈ T, (∃ a : ℤ, (D:ℚ)*r = a) ∧ |(r:ℝ)| ≤ N ∧ residue D p r ∈ B) :
    (T.card:ℝ) ≤ (A*(2*D+1))*(N^(1-η)*N^(3*η/4)) := by
  let H := ⌊(D:ℝ)*N⌋₊
  have h₀ : 0 < N := by linarith
  have cnt := badCard (H := H) hD hp B T (fun r hr =>
    ⟨(ht r hr).1, height (ht r hr).1 (ht r hr).2.1, (ht r hr).2.2⟩)
  have scale : N ≤ N^η * p := by
    calc
      N = N^η * N^(1-η) := by rw [← Real.rpow_add h₀]; ring_nf; rw [Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have bd : ((2*H/p:ℕ):ℝ) ≤ 2*D*N^η := by
    apply le_trans Nat.cast_div_le
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p), Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 2 * ((D:ℝ)*N) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ = 2*D*N := by ring
      _ ≤ 2*D*(N^η * p) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ = _ := by ring
  have b' : ((2*H/p+1:ℕ):ℝ) ≤ (2*D+1)*N^η := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Real.one_le_rpow hn he.le]
  have z : 0 ≤ A*N^(1-5*η/4) := le_trans (Nat.cast_nonneg _) hb
  calc
    _ ≤ (B.card:ℝ) * ((2*H/p+1:ℕ):ℝ) := by exact_mod_cast cnt
    _ ≤ A*N^(1-5*η/4)*((2*D+1)*N^η) := mul_le_mul hb b' (Nat.cast_nonneg _) z
    _ = A*(2*D+1)*(N^(1-5*η/4)*N^η) := by ring
    _ = _ := by
      rw [← Real.rpow_add h₀,← Real.rpow_add h₀, show 1-5*η/4+η = 1-η+3*η/4 by ring]


theorem polynomialBad {D p : ℕ} [Fact p.Prime] {N η A : ℝ} (hD : 0 < D)
    (hn : 1 ≤ N) (he : 0 < η) (hw : N^(1-η) ≤ (p:ℝ)) (P : Polynomial (ZMod p))
    (hP : P ≠ 0) (hd : (P.natDegree:ℝ) ≤ A*N^(1-5*η/4)) (T : Finset ℚ)
    (ht : ∀ r ∈ T, (∃ a : ℤ, (D:ℚ)*r = a) ∧ |(r:ℝ)| ≤ N ∧ P.IsRoot (scaled D r : ZMod p)) :
    (T.card:ℝ) ≤ (A*(2*D+1))*(N^(1-η)*N^(3*η/4)) := by
  let B := P.roots.toFinset.image ZMod.val
  have hb : B.card ≤ P.natDegree :=
    Finset.card_image_le.trans (P.roots.toFinset_card_le.trans P.card_roots')
  refine uniformBad hD (Fact.out (p := p.Prime)).pos hn he hw B
    ((Nat.cast_le.mpr hb).trans hd) T ?_
  intro r hr
  obtain ⟨hc,hs,hz⟩ := ht r hr
  refine ⟨hc,hs,Finset.mem_image.mpr ⟨(scaled D r : ZMod p),
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz),?_⟩⟩
  unfold residue
  rw [← ZMod.val_intCast,Int.toNat_natCast]

end LevelCount
