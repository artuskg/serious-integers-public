import Mathlib

noncomputable section
open NumberField Module
namespace CubicFields

variable {K : Type} [Field K] [NumberField K]

/-- Data of a cyclic cubic generator. -/
structure Rotation (K : Type) [Field K] [NumberField K] where
  s : K ≃ₐ[ℚ] K
  cube (x : K) : s (s (s x)) = x
  fixed (x : K) : s x = x → ∃ q : ℚ, (q : K) = x
  moves : ∃ x : K, s x ≠ x

theorem rotation_exists (hd : finrank ℚ K = 3) [IsGalois ℚ K]
    [IsCyclic (K ≃ₐ[ℚ] K)] : Nonempty (Rotation K) := by
  have hc : Nat.card (K ≃ₐ[ℚ] K) = 3 := (IsGalois.card_aut_eq_finrank ℚ K).trans hd
  obtain ⟨s, hs⟩ := IsCyclic.exists_monoid_generator (α := K ≃ₐ[ℚ] K)
  have cyc : s ^ 3 = 1 := by rw [← hc]; exact pow_card_eq_one'
  have fixed (x : K) (hx : s x = x) : ∃ q : ℚ, (q : K) = x := by
    suffices x ∈ (⊥ : IntermediateField ℚ K) by
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp this
      exact ⟨q, by simpa using hq⟩
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro g
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hs g)
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed hx n
  refine ⟨s, ?_, fixed, ?_⟩
  · intro x
    have h := DFunLike.congr_fun cyc x
    simpa [pow_succ, AlgEquiv.mul_apply] using h
  · by_contra! hn
    have ht : (⊥ : IntermediateField ℚ K) = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨q, hq⟩ := fixed x (hn x)
      exact IntermediateField.mem_bot.mpr ⟨q, by simpa using hq⟩
    have hh := IntermediateField.finrank_eq_one_iff.mpr ht.symm
    rw [IntermediateField.finrank_top', hd] at hh
    contradiction

namespace Rotation

variable (r : Rotation K)
def diff (x : K) : K := x - r.s x
def area (x : K) : K :=
  r.diff x ^ 2 + r.diff x * r.s (r.diff x) + r.s (r.diff x) ^ 2

theorem rotate (x : K) : r.s (r.s (r.diff x)) = -r.diff x - r.s (r.diff x) := by
  simp only [diff, map_sub, r.cube]
  ring

theorem int_fixed {x : K} (hi : IsIntegral ℤ x) (he : r.s x = x) :
    ∃ z : ℤ, (z : K) = x := by
  obtain ⟨q, rfl⟩ := r.fixed _ he
  have hi' : IsIntegral ℤ ((algebraMap ℚ K) q) := by simpa using hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi')
  refine ⟨n, ?_⟩
  rw [← hn]
  simp

theorem area_int {x : K} (hx : IsIntegral ℤ x) : ∃ z : ℤ, (z : K) = r.area x := by
  have hu : IsIntegral ℤ (r.diff x) := hx.sub (hx.map r.s)
  have hv := hu.map r.s
  apply r.int_fixed (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2))
  simp only [map_add, map_mul, map_pow, rotate]
  ring

theorem area_ne {x : K} (hx : r.diff x ≠ 0) : r.area x ≠ 0 := by
  intro h
  unfold area at h
  have hs : r.s (r.s (r.diff x) / r.diff x) = r.s (r.diff x) / r.diff x := by
    rw [map_div₀, rotate]
    have hv : r.s (r.diff x) ≠ 0 := (map_ne_zero r.s).mpr hx
    apply (div_eq_div_iff hv hx).mpr
    linear_combination -h
  obtain ⟨q, hq⟩ := r.fixed _ hs
  have eq : (q : K) ^ 2 + q + 1 = 0 := by
    rw [hq]
    field_simp
    linear_combination h
  have eq' : q ^ 2 + q + 1 = 0 := by exact_mod_cast eq
  nlinarith [sq_nonneg (2*q+1)]

theorem coordinates {x : K} (h : r.area x ≠ 0) (y : K) :
    ∃ b c : ℚ, r.diff y = b * r.diff x + c * r.s (r.diff x) := by
  have hs : r.s (r.area x) = r.area x := by
    simp only [area, map_add, map_mul, map_pow, rotate]
    ring
  obtain ⟨b, hb⟩ := r.fixed
    ((r.s (r.diff x) * r.s (r.diff y) - r.s (r.s (r.diff x)) * r.diff y) / r.area x) (by
      rw [map_div₀, hs, map_sub, map_mul, map_mul, r.cube, rotate, rotate]
      ring)
  obtain ⟨c, hc⟩ := r.fixed
    ((r.s (r.diff x) * r.diff y - r.diff x * r.s (r.diff y)) / r.area x) (by
      rw [map_div₀, hs, map_sub, map_mul, map_mul, rotate, rotate]
      ring)
  refine ⟨b, c, ?_⟩
  rw [hb, hc, rotate]
  field_simp
  unfold area
  ring

private theorem small (a b : ℚ) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    |a^2 - a*b + b^2| < 1 := by
  have ha' : a^2 ≤ 1/4 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb' : b^2 ≤ 1/4 := by nlinarith [sq_abs b, abs_nonneg b]
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]

omit [NumberField K] in
private theorem int_cast_integral (n : ℤ) : IsIntegral ℤ (n : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K n))

theorem minimal : ∃ (x : K) (m : ℤ), IsIntegral ℤ x ∧ (m : K) = r.area x ∧
    r.area x ≠ 0 ∧ ∀ y : K, IsIntegral ℤ y → ∀ n : ℤ, (n : K) = r.area y →
      r.area y ≠ 0 → m.natAbs ≤ n.natAbs := by
  classical
  let P (d : ℕ) := ∃ (x : K) (m : ℤ), IsIntegral ℤ x ∧ (m : K) = r.area x ∧
    r.area x ≠ 0 ∧ d = m.natAbs
  have hex : ∃ d, P d := by
    obtain ⟨z, hz⟩ := r.moves
    obtain ⟨k, hk, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z)).exists_integral_multiple
    obtain ⟨m, hm⟩ := r.area_int hi
    refine ⟨_, _, _, hi, hm, r.area_ne ?_, rfl⟩
    rw [diff, zsmul_eq_mul, map_mul, map_intCast, ← mul_sub]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hk) (sub_ne_zero.mpr (Ne.symm hz))
  obtain ⟨x, m, hi, hm, hn, he⟩ := Nat.find_spec hex
  refine ⟨x, m, hi, hm, hn, fun y hy n he' hn' => ?_⟩
  rw [← he]
  exact Nat.find_min' hex ⟨y, n, hy, he', hn', rfl⟩

/-- Euclidean reduction in the two orbit directions modulo integers. -/
theorem integral_orbit : ∃ (x : K) (m : ℤ), IsIntegral ℤ x ∧ (m : K) = r.area x ∧
    r.area x ≠ 0 ∧ ∀ y : K, IsIntegral ℤ y →
      ∃ a b c : ℤ, y = a + b * x + c * r.s x := by
  obtain ⟨x, m, hi, hm, hn, hmin⟩ := r.minimal
  refine ⟨x, m, hi, hm, hn, fun y hy => ?_⟩
  obtain ⟨b, c, hc⟩ := r.coordinates hn y
  let w := y - round b * x - round c * r.s x
  have hw : IsIntegral ℤ w := (hy.sub ((int_cast_integral _).mul hi)).sub
    ((int_cast_integral _).mul (hi.map r.s))
  let p := b - (round b : ℚ)
  let q := c - (round c : ℚ)
  have hd : r.diff w = (p : K) * r.diff x + (q : K) * r.s (r.diff x) := by
    simp only [w, p, q, diff, map_sub, map_mul, map_intCast, Rat.cast_sub, Rat.cast_intCast] at hc ⊢
    linear_combination hc
  have ha : r.area w = ((p ^ 2 - p*q + q ^ 2 : ℚ) : K) * r.area x := by
    simp only [area, hd, map_add, map_mul, map_ratCast, rotate, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_pow]
    ring
  have he : r.s w = w := by
    by_contra hne
    obtain ⟨n, hneg⟩ := r.area_int hw
    have hle := hmin w hw n hneg (r.area_ne (sub_ne_zero.mpr (Ne.symm hne)))
    have hq : (n : ℚ) = (p ^ 2 - p*q + q ^ 2) * (m : ℚ) := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, hneg, hm, ha]
    have hlt : |(n : ℚ)| < |(m : ℚ)| := by
      rw [hq, abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr (by
        have h : m ≠ 0 := by intro h; rw [h, Int.cast_zero] at hm; exact hn hm.symm
        exact_mod_cast h)) (small p q (abs_sub_round _) (abs_sub_round _))
    have : |m| ≤ |n| := by
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast hle
    exact hlt.not_ge (by exact_mod_cast this)
  obtain ⟨a, ha'⟩ := r.int_fixed hw he
  refine ⟨a, round b, round c, ?_⟩
  rw [ha']
  unfold w
  ring

end Rotation
end CubicFields
