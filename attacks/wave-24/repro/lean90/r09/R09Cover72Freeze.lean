import Mathlib

noncomputable section
namespace R09Cover72
open Finset Real

abbrev Vec := ℤ × ℤ × ℤ
def dot (a n : Vec) : ℤ := a.1 * n.1 + a.2.1 * n.2.1 + a.2.2 * n.2.2
def vol (A B C : ℝ) := A * B * C
def cut (A B C : ℝ) := 2 * √(vol A B C)
def side (A : ℝ) : Finset ℤ := Icc (-⌊A⌋) ⌊A⌋
def box (A B C : ℝ) : Finset Vec := side A ×ˢ side B ×ˢ side C
def inside (A B C : ℝ) (n : Vec) : Prop :=
  |(n.1 : ℝ)| ≤ A ∧ |(n.2.1 : ℝ)| ≤ B ∧ |(n.2.2 : ℝ)| ≤ C
def primitive (a : Vec) : Prop :=
  ∀ k : ℤ, k ∣ a.1 → k ∣ a.2.1 → k ∣ a.2.2 → |k| ≤ 1
def ranges (A B C : ℝ) (a : Vec) : Prop :=
  if A ≤ 4 * B * C then
    inside (cut A B C / A) (cut A B C / B) (cut A B C / C) a
  else a.1 = 0 ∧ inside 0 C B a
def legal (A B C : ℝ) (a : Vec) := a ≠ 0 ∧ primitive a ∧ ranges A B C a
def plane (s : Finset Vec) (a : Vec) := s.filter fun n => dot a n = 0
def incidences (s F : Finset Vec) : ℕ := ∑ a ∈ F, (plane s a).card
def cost (s F : Finset Vec) : ℝ := ∑ a ∈ F, √((plane s a).card : ℝ)
def ordered (A B C : ℝ) := 9 ≤ C ∧ C ≤ B ∧ B ≤ A
def divisorBound (X : ℝ) (d : ℕ) :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X → m.divisors.card ≤ d

def certificate (A B C : ℝ) (d : ℕ) (F : Finset Vec) : Prop :=
  (∀ a ∈ F, legal A B C a) ∧
  (∀ n : Vec, inside A B C n → ∃ a ∈ F, dot a n = 0) ∧
  (F.card : ℝ) ≤ 216 * √(vol A B C) ∧
  (incidences (box A B C) F : ℝ) ≤ 1100 * vol A B C * (d : ℝ)^3 ∧
  (4 * B * C < A → (F.card : ℝ) ≤ 9 * B * C ∧
    (incidences (box A B C) F : ℝ) ≤ 54 * vol A B C)

def Target : Prop := ∀ (A B C : ℝ) (d : ℕ), ordered A B C →
  divisorBound (cut A B C) d → ∃ F : Finset Vec, certificate A B C d F

def Conclusion : Prop := ∀ (A B C : ℝ) (d : ℕ), ordered A B C →
  divisorBound (cut A B C) d → ∃ F : Finset Vec, certificate A B C d F ∧
    cost (box A B C) F ≤ 488 * √((d : ℝ)^3 * vol A B C * √(vol A B C))

theorem side_iff (A : ℝ) (z : ℤ) : z ∈ side A ↔ |(z : ℝ)| ≤ A := by
  rw [side, mem_Icc, abs_le, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, neg_le]

theorem box_iff (A B C : ℝ) (n : Vec) : n ∈ box A B C ↔ inside A B C n := by
  simp only [box, mem_product, side_iff, inside]

theorem unit_primitive : primitive (1,0,0) := by
  intro k h _ _
  change k ∣ 1 at h
  exact Int.le_of_dvd (by decide : (0 : ℤ) < 1) (by
    rcases le_total 0 k with h0 | h0
    · rwa [abs_of_nonneg h0]
    · rwa [abs_of_nonpos h0, neg_dvd])

theorem boundary : ordered 324 9 9 ∧ (324 : ℝ) = 4 * 9 * 9 ∧
    cut 324 9 9 / 324 = 1 ∧ legal 324 9 9 (1,0,0) := by
  have h : cut 324 9 9 = 324 := by
    unfold cut vol
    rw [show (324 : ℝ) * 9 * 9 = 162 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨by norm_num [ordered], by norm_num, by rw [h]; norm_num,
    by simp, unit_primitive, ?_⟩
  norm_num [ranges, inside, h]

theorem satisfier : legal 324 9 9 (1,0,0) ∧
    (0,9,-9) ∈ plane (box 324 9 9) (1,0,0) ∧
    (0,10,-9) ∉ plane (box 324 9 9) (1,0,0) := by
  refine ⟨boundary.2.2.2, ?_, ?_⟩ <;> norm_num [plane, box_iff, inside, dot]

theorem excluded : ranges 324 9 9 0 ∧ dot 0 (0,9,-9) = 0 ∧ ¬ legal 324 9 9 0 := by
  refine ⟨?_, by simp [dot], fun h => h.1 rfl⟩
  norm_num [ranges, inside, cut, vol]

theorem multiple : legal 9 9 9 (1,0,0) ∧ ranges 9 9 9 (2,0,0) ∧
    (2,0,0) ≠ (0 : Vec) ∧ dot (2,0,0) (0,9,-9) = 0 ∧
    ¬ primitive (2,0,0) ∧ ¬ legal 9 9 9 (2,0,0) := by
  have h : cut 9 9 9 = 54 := by
    unfold cut vol
    rw [show (9 : ℝ) * 9 * 9 = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have bad : ¬ primitive (2,0,0) := by
    intro hp
    have := hp 2 (dvd_refl 2) (dvd_zero _) (dvd_zero _)
    norm_num at this
  refine ⟨⟨by simp, unit_primitive, ?_⟩, ?_, by norm_num, by norm_num [dot],
    bad, fun t => bad t.2.1⟩ <;> norm_num [ranges, inside, h]

theorem just_over : ¬ ranges 325 9 9 (1,0,0) ∧ ranges 325 9 9 (0,1,0) := by
  norm_num [ranges, inside]

theorem fractional : (9 : ℤ) ∈ side (19 / 2) ∧ (10 : ℤ) ∉ side (19 / 2) ∧
    (-9 : ℤ) ∈ side (19 / 2) ∧ (-10 : ℤ) ∉ side (19 / 2) := by
  norm_num [side_iff]

theorem cauchy (s F : Finset Vec) (W : ℝ) (d : ℕ) (hW : 0 ≤ W)
    (hc : (F.card : ℝ) ≤ 216 * √W)
    (hi : (incidences s F : ℝ) ≤ 1100 * W * (d : ℝ)^3) :
    cost s F ≤ 488 * √((d : ℝ)^3 * W * √W) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ))
    (fun a => √((plane s a).card : ℝ))
  have hs : cost s F ^ 2 ≤ (F.card : ℝ) * (incidences s F : ℝ) := by
    simpa [cost, incidences, Real.sq_sqrt] using cs
  have h : cost s F ^ 2 ≤ (488 * √((d : ℝ)^3 * W * √W)) ^ 2 := by
    refine hs.trans ((mul_le_mul hc hi (by positivity) (by positivity)).trans ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [show 0 ≤ (d : ℝ)^3 * W * √W by positivity]
  exact le_of_sq_le_sq h (by positivity)

theorem consume (proof : Target) : Conclusion := by
  intro A B C d h hd
  obtain ⟨F, hF⟩ := proof A B C d h hd
  have hW : 0 ≤ vol A B C := by
    obtain ⟨hc, hb, ha⟩ := h
    unfold vol
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  exact ⟨F, hF, cauchy _ F _ d hW hF.2.2.1 hF.2.2.2.1⟩
end R09Cover72
