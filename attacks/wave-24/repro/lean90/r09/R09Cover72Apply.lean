import R09Cover72

noncomputable section
namespace R09Cover72
open Finset Real

theorem application : Conclusion := by
  exact consume target

theorem powers (W : ℝ) (d : ℕ) (hw : 0 < W) :
    √((d : ℝ)^3 * W * √W) = (d : ℝ)^((3:ℝ)/2) * W^((3:ℝ)/4) := by
  rw [mul_assoc,Real.sqrt_eq_rpow,Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (d:ℝ))]
    norm_num
  · have e : W * √W = W ^ ((3:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hw, Real.rpow_one]
    rw [e,← Real.rpow_mul hw.le]
    norm_num

theorem strongest (A B C : ℝ) (d : ℕ) (h : ordered A B C)
    (hd : divisorBound (cut A B C) d) :
    ∃ F : Finset Vec, Improved A B C d F ∧
      cost (box A B C) F ≤ 242 * (d:ℝ)^((3:ℝ)/2) * (vol A B C)^((3:ℝ)/4) := by
  obtain ⟨F,hF⟩ := improved A B C d h hd
  have hw : 0 < vol A B C := by
    obtain ⟨hc,hbc,hab⟩ := h
    have hb : 9 ≤ B := by linarith
    have ha : 9 ≤ A := by linarith
    unfold vol
    positivity
  refine ⟨F,hF,?_⟩
  rw [mul_assoc, ← powers _ _ hw]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ))
    (fun a => √((plane (box A B C) a).card : ℝ))
  have hs : cost (box A B C) F ^ 2 ≤ (F.card : ℝ) * (incidences (box A B C) F : ℝ) := by
    simpa [cost, incidences, Real.sq_sqrt] using cs
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ((mul_le_mul hF.2.1 hF.2.2 (by positivity) (by positivity)).trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [show 0 ≤ (d : ℝ)^3 * vol A B C * √(vol A B C) by positivity]
end R09Cover72
