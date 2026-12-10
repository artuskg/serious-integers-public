import Mathlib
import SzpiroConjectureSharp
import ZilberPinkConjecture
import SharpMordellConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

/-
W7-06: UNCOMPILED PARTIAL DEVELOPMENT.

Archive SHA-256:
fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8

The declarations below bind to the original archive definitions.
No local Lean compiler was available; this file is not a certified build.
The global integrability implication from nonzero discriminant is not included.
Accordingly, the area and height theorems explicitly assume integrability.
The full form classification, cutout degree bound, OptimalBound, and proper
rational-coefficient cutout evasion theorem are not included.
The genus-zero disc results retain the first two archive clauses.
-/

noncomputable section

namespace DirectArrowWave7

theorem twoCubic_depressed_eq (W : WeierstrassCurve ℂ) (x : ℂ) :
    SzpiroConjectureSharp.Corollaries.twoCubic W x =
      4 * (x + W.b₂ / 12) ^ 3 -
        (W.c₄ / 12) * (x + W.b₂ / 12) - W.c₆ / 216 := by
  dsimp [SzpiroConjectureSharp.Corollaries.twoCubic,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem norm_twoCubic_le_on_disk
    (W : WeierstrassCurve ℂ) (X : ℝ) (x : ℂ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X)
    (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hx : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ)) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
      (4 + 1 / 12 + 1 / 216 : ℝ) * X ^ (1 / 2 : ℝ) := by
  let z : ℂ := x + W.b₂ / 12
  change ‖z‖ ≤ X ^ (1 / 6 : ℝ) at hx
  have h4root : ‖W.c₄‖ ≤ X ^ (1 / 3 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg W.c₄) hX.le
      (by norm_num : (0 : ℝ) < 3)).2
    simpa using h4
  have h6root : ‖W.c₆‖ ≤ X ^ (1 / 2 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg W.c₆) hX.le
      (by norm_num : (0 : ℝ) < 2)).2
    simpa using h6
  have hz3 : ‖z‖ ^ 3 ≤ (X ^ (1 / 6 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg z) hx 3
  have hr3 : (X ^ (1 / 6 : ℝ)) ^ 3 = X ^ (1 / 2 : ℝ) := by
    calc
      (X ^ (1 / 6 : ℝ)) ^ 3 = X ^ ((1 / 6 : ℝ) * (3 : ℝ)) :=
        (Real.rpow_mul_natCast hX.le (1 / 6) 3).symm
      _ = X ^ (1 / 2 : ℝ) := by norm_num
  have hprod : X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ) =
      X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX]
    norm_num
  have h4term : (‖W.c₄‖ / 12) * ‖z‖ ≤
      (X ^ (1 / 3 : ℝ) / 12) * X ^ (1 / 6 : ℝ) :=
    mul_le_mul (div_le_div_of_nonneg_right h4root (by norm_num)) hx
      (norm_nonneg z) (by positivity)
  have h6term : ‖W.c₆‖ / 216 ≤ X ^ (1 / 2 : ℝ) / 216 :=
    div_le_div_of_nonneg_right h6root (by norm_num)
  have hnorm : ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
      4 * ‖z‖ ^ 3 + (‖W.c₄‖ / 12) * ‖z‖ + ‖W.c₆‖ / 216 := by
    rw [twoCubic_depressed_eq]
    change ‖4 * z ^ 3 - (W.c₄ / 12) * z - W.c₆ / 216‖ ≤ _
    calc
      ‖4 * z ^ 3 - (W.c₄ / 12) * z - W.c₆ / 216‖ ≤
          ‖4 * z ^ 3 - (W.c₄ / 12) * z‖ + ‖W.c₆ / 216‖ :=
        norm_sub_le _ _
      _ ≤ (‖4 * z ^ 3‖ + ‖(W.c₄ / 12) * z‖) + ‖W.c₆ / 216‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ = _ := by norm_num [norm_mul, norm_div, norm_pow]
  calc
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ ≤
        4 * ‖z‖ ^ 3 + (‖W.c₄‖ / 12) * ‖z‖ + ‖W.c₆‖ / 216 := hnorm
    _ ≤ 4 * (X ^ (1 / 6 : ℝ)) ^ 3 +
        (X ^ (1 / 3 : ℝ) / 12) * X ^ (1 / 6 : ℝ) +
        X ^ (1 / 2 : ℝ) / 216 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hz3 (by norm_num))
        h4term) h6term
    _ = 4 * X ^ (1 / 2 : ℝ) +
        (X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ)) / 12 +
        X ^ (1 / 2 : ℝ) / 216 := by
      rw [hr3]
      ring
    _ = (4 + 1 / 12 + 1 / 216 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [hprod]
      ring

theorem norm_twoCubic_lt_five_on_disk
    (W : WeierstrassCurve ℂ) (X : ℝ) (x : ℂ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hx : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ)) :
    ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ <
      5 * X ^ (1 / 2 : ℝ) := by
  exact (norm_twoCubic_le_on_disk W X x hX h4 h6 hx).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num)
      (Real.rpow_pos_of_pos hX (1 / 2)))

theorem twoCubic_eq_eval_twoTorsionPolynomial
    (W : WeierstrassCurve ℂ) (x : ℂ) :
    SzpiroConjectureSharp.Corollaries.twoCubic W x =
      W.twoTorsionPolynomial.toPoly.eval x := by
  simpa only [SzpiroConjectureSharp.Corollaries.twoCubic] using
    (W.eval_toPoly_twoTorsionPolynomial x).symm

theorem twoCubic_zero_set_finite (W : WeierstrassCurve ℂ) :
    {x : ℂ | SzpiroConjectureSharp.Corollaries.twoCubic W x = 0}.Finite := by
  have hp : W.twoTorsionPolynomial.toPoly ≠ 0 :=
    Cubic.ne_zero_of_a_ne_zero (by norm_num [WeierstrassCurve.twoTorsionPolynomial])
  simpa only [Polynomial.IsRoot, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
    SzpiroConjectureSharp.Corollaries.twoCubic] using
    (Polynomial.finite_setOfPred_isRoot hp)

open MeasureTheory in
theorem integrableOn_inv_norm_ball (r : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.ball 0 r) := by
  rw [MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure ℂ)]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 r) :=
    integrableOn_const (by simp)
  refine hconst.congr_fun ?_ measurableSet_Ioo
  intro x hx
  simp [Complex.finrank_real_complex, smul_eq_mul, hx.1.ne']

theorem faltingsHeightInt_le_of_area
    (W : WeierstrassCurve ℤ) (X : ℝ) (hX : 0 < X)
    (hArea : X ^ (-(1 / 6 : ℝ)) ≤
      SzpiroConjectureSharp.Corollaries.curveArea
        (W.map (Int.castRingHom ℂ))) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log X := by
  have hlog := Real.log_le_log
    (Real.rpow_pos_of_pos hX (-(1 / 6 : ℝ))) hArea
  rw [Real.log_rpow hX] at hlog
  unfold SzpiroConjectureSharp.Corollaries.faltingsHeightInt
  linarith

/- This theorem assumes global integrability; it does not establish it. -/
open MeasureTheory in
theorem curveArea_ge_elementary_of_integrable
    (W : WeierstrassCurve ℂ) (X : ℝ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hInt : Integrable
      (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)) :
    (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) ≤
      SzpiroConjectureSharp.Corollaries.curveArea W := by
  let B : Set ℂ := Metric.closedBall (-(W.b₂ / 12)) (X ^ (1 / 6 : ℝ))
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBfinite : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hR : 0 ≤ X ^ (1 / 6 : ℝ) := Real.rpow_nonneg hX.le _
  have hvol : volume.real B = (X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR]
    simp
  have hconst : IntegrableOn
      (fun _ : ℂ => (5 * X ^ (1 / 2 : ℝ))⁻¹) B :=
    integrableOn_const hBfinite
  have hne : ∀ᵐ x : ℂ,
      SzpiroConjectureSharp.Corollaries.twoCubic W x ≠ 0 :=
    (twoCubic_zero_set_finite W).countable.ae_notMem volume
  have hcmp : (∫ x : ℂ in B, (5 * X ^ (1 / 2 : ℝ))⁻¹) ≤
      ∫ x : ℂ in B, ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹ := by
    apply setIntegral_mono_on_ae hconst hInt.integrableOn hB
    filter_upwards [hne] with x hx
    intro hxB
    have hx' : ‖x + W.b₂ / 12‖ ≤ X ^ (1 / 6 : ℝ) := by
      simpa only [B, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hxB
    have hup := (norm_twoCubic_lt_five_on_disk W X x hX h4 h6 hx').le
    have hp : 0 < ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖ :=
      norm_pos_iff.mpr hx
    simpa only [one_div] using
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hp hup)
  have hglobal : (X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi *
      (5 * X ^ (1 / 2 : ℝ))⁻¹ ≤
      ∫ x : ℂ, ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, hvol] at hcmp
    exact hcmp.trans (setIntegral_le_integral hInt
      (Filter.Eventually.of_forall fun x => inv_nonneg.mpr (norm_nonneg _)))
  have hratio : (X ^ (1 / 6 : ℝ)) ^ 2 *
      (X ^ (1 / 2 : ℝ))⁻¹ = X ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hX.le (1 / 6) 2,
      ← div_eq_mul_inv, ← Real.rpow_sub hX]
    norm_num
  have hscale : 2 * ((X ^ (1 / 6 : ℝ)) ^ 2 * Real.pi *
      (5 * X ^ (1 / 2 : ℝ))⁻¹) =
      (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) := by
    rw [← hratio]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hX (1 / 2))]
  rw [← hscale]
  exact mul_le_mul_of_nonneg_left hglobal (by norm_num)

open MeasureTheory in
theorem curveArea_gt_elementary_of_integrable
    (W : WeierstrassCurve ℂ) (X : ℝ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X)
    (hInt : Integrable
      (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)) :
    X ^ (-(1 / 6 : ℝ)) < SzpiroConjectureSharp.Corollaries.curveArea W := by
  have hc : (1 : ℝ) < 2 * Real.pi / 5 := by
    linarith [Real.pi_gt_three]
  calc
    X ^ (-(1 / 6 : ℝ)) = 1 * X ^ (-(1 / 6 : ℝ)) := by ring
    _ < (2 * Real.pi / 5) * X ^ (-(1 / 6 : ℝ)) :=
      mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hX _)
    _ ≤ SzpiroConjectureSharp.Corollaries.curveArea W :=
      curveArea_ge_elementary_of_integrable W X hX h4 h6 hInt

open MeasureTheory in
theorem faltingsHeightInt_le_elementary_of_integrable
    (W : WeierstrassCurve ℤ)
    (hInt : Integrable (fun x : ℂ =>
      ‖SzpiroConjectureSharp.Corollaries.twoCubic
        (W.map (Int.castRingHom ℂ)) x‖⁻¹)) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log
        (max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))) := by
  let X : ℝ := max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ X := by
    rw [WeierstrassCurve.map_c₄]
    change ‖(W.c₄ : ℂ)‖ ^ 3 ≤ X
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h6 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ X := by
    rw [WeierstrassCurve.map_c₆]
    change ‖(W.c₆ : ℂ)‖ ^ 2 ≤ X
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact faltingsHeightInt_le_of_area W X hX
    (curveArea_gt_elementary_of_integrable
      (W.map (Int.castRingHom ℂ)) X hX h4 h6 hInt).le

open Matrix ZilberPinkConjecture
open scoped MatrixGroups

def solvable2Lattice : PureShimura.LieLattice 2 where
  c := ![!![0, 0; 0, 2], !![0, 0; -2, 0]]
  alt := by decide
  jac := by decide

theorem solvable2_adjointMatrix (R : Type) [CommRing R]
    (x : Fin 2 → R) :
    PureShimura.adjointMatrix solvable2Lattice R x =
      !![0, 0; -2 * x 1, 2 * x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PureShimura.adjointMatrix, solvable2Lattice,
      Fin.sum_univ_two] <;> ring

theorem solvable2_killingMatrix (R : Type) [CommRing R] :
    PureShimura.killingMatrix solvable2Lattice R =
      !![4, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PureShimura.killingMatrix, solvable2Lattice,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

def solvable2Datum : MixedShimura.Datum 2 where
  L := solvable2Lattice
  w := ![1, 0]
  u := ⊥
  deg := by
    have hdiag : PureShimura.adjointMatrix solvable2Lattice ℚ ![1, 0] = Matrix.diagonal ![0, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [solvable2_adjointMatrix]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal (fun _ => (1 : ℚ)) :=
      Matrix.diagonal_one.symm
    have h2 : (2 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal (fun _ => (2 : ℚ)) := by
      have h11 : (2 : Matrix (Fin 2) (Fin 2) ℚ) = 1 + 1 := one_add_one_eq_two.symm
      rw [h11, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
    have hs1 : Matrix.diagonal (![0, 2] : Fin 2 → ℚ) - Matrix.diagonal (fun _ => (1 : ℚ)) =
        Matrix.diagonal (fun i => (![0, 2] : Fin 2 → ℚ) i - 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hs2 : Matrix.diagonal (![0, 2] : Fin 2 → ℚ) - Matrix.diagonal (fun _ => (2 : ℚ)) =
        Matrix.diagonal (fun i => (![0, 2] : Fin 2 → ℚ) i - 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, h1, h2, hs1, hs2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  cen := by
    intro x hx hpair s _
    have hx1 : x 1 = 0 := by
      have h := congrFun hx (1 : Fin 2)
      norm_num [MixedShimura.gradedPart, MixedShimura.cast,
        solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at h
      linarith
    have hx0 : x 0 = 0 := by
      norm_num [solvable2_killingMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at hpair
      linarith
    ext i
    fin_cases i <;>
      simp [solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hx0, hx1]
  low := by
    intro x hx
    have h : x = 0 := by simpa using hx
    subst x
    simp [MixedShimura.gradedPart]

theorem solvable2_small : MixedShimuraBounds.Small solvable2Datum 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> norm_num [solvable2Datum, MixedShimuraBounds.HeightAtMost]
  · exact bot_le

theorem solvable2_pure_zero :
    MixedShimura.Pure solvable2Datum (0 : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MixedShimura.gradedPart]
  · intro x hx
    refine ⟨?_, ?_⟩
    · simp [PureShimura.adjointMatrix]
    · intro hne hpair
      have hx1 : x 1 = 0 := by
        have h := congrFun hx (1 : Fin 2)
        norm_num [solvable2Datum, MixedShimura.cast,
          solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] at h
        linarith
      have hx0 : x 0 = 0 := by
        norm_num [solvable2Datum, MixedShimura.cast,
          solvable2_killingMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] at hpair
        linarith
      apply False.elim
      apply hne
      ext i
      fin_cases i
      · simpa using hx0
      · simpa using hx1
  · refine ⟨0, ?_⟩
    intro v hv
    have h0 := congrFun hv (0 : Fin 2)
    have h1 := congrFun hv (1 : Fin 2)
    norm_num [solvable2Datum, MixedShimura.cast,
      solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0 h1
    have heq : v = 0 := by
      ext i
      fin_cases i <;> dsimp <;> linarith
    subst v
    simp [PureShimura.adjointMatrix]
  · intro s _
    simp [PureShimura.adjointMatrix]

theorem solvable2_pure_iff (J : Fin 2 → ℝ) :
    MixedShimura.Pure solvable2Datum J ↔ J = 0 := by
  constructor
  · intro h
    have h1 := congrFun h.1 (1 : Fin 2)
    norm_num [solvable2Datum, MixedShimura.cast,
      solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h1
    have hs : (![0, 1] : Fin 2 → ℝ) ∈
        MixedShimura.gradedPart solvable2Datum.L solvable2Datum.w ℝ 2 := by
      change PureShimura.adjointMatrix solvable2Datum.L ℝ
        (MixedShimura.cast ℝ solvable2Datum.w) *ᵥ ![0, 1] =
        (2 : ℝ) • ![0, 1]
      ext i
      fin_cases i <;>
        norm_num [solvable2Datum, MixedShimura.cast,
          solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    have h0 := congrFun (h.2.2.2 ![0, 1] hs) (1 : Fin 2)
    norm_num [solvable2Datum, solvable2_adjointMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    ext i
    fin_cases i <;> dsimp <;> linarith
  · intro h
    subst J
    exact solvable2_pure_zero

def solvable2PeriodPoint (z : ℂ) : Fin 2 → ℂ := ![-(1 / 2), z]

theorem solvable2PeriodPoint_mem (z : ℂ) :
    solvable2PeriodPoint z ∈ MixedShimura.periodPoints solvable2Datum := by
  refine ⟨0, 0, ![0, z], solvable2_pure_zero, ?_, ?_, ?_⟩
  · simp [MixedShimura.gradedPart]
  · change PureShimura.adjointMatrix solvable2Datum.L ℂ
      (MixedShimura.cast ℂ solvable2Datum.w) *ᵥ ![0, z] =
      (2 : ℂ) • ![0, z]
    ext i
    fin_cases i <;>
      norm_num [solvable2Datum, MixedShimura.cast,
        solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      (norm_num [solvable2PeriodPoint, solvable2Datum,
        solvable2_adjointMatrix, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fin.sum_univ_two, pow_two]; try ring)

theorem solvable2_mem_periodPoints_iff (μ : Fin 2 → ℂ) :
    μ ∈ MixedShimura.periodPoints solvable2Datum ↔
      μ 0 = -(1 / 2 : ℂ) := by
  constructor
  · rintro ⟨J, v, s, hJ, _hv, _hs, hμ⟩
    have hJ0 := (solvable2_pure_iff J).mp hJ
    subst J
    simpa [solvable2Datum, solvable2_adjointMatrix,
      Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two, pow_two] using congrFun hμ (0 : Fin 2)
  · intro h
    have hμ : μ = solvable2PeriodPoint (μ 1) := by
      ext i
      fin_cases i
      · simpa [solvable2PeriodPoint] using h
      · rfl
    rw [hμ]
    exact solvable2PeriodPoint_mem _

theorem solvable2_periodPoints_eq :
    MixedShimura.periodPoints solvable2Datum =
      {μ : Fin 2 → ℂ | μ 0 = -(1 / 2 : ℂ)} := by
  ext μ
  exact solvable2_mem_periodPoints_iff μ

theorem solvable2_periodPoints_eq_range :
    MixedShimura.periodPoints solvable2Datum =
      Set.range solvable2PeriodPoint := by
  ext μ
  constructor
  · intro h
    refine ⟨μ 1, ?_⟩
    ext i
    fin_cases i
    · simpa [solvable2PeriodPoint] using
        ((solvable2_mem_periodPoints_iff μ).mp h).symm
    · rfl
  · rintro ⟨z, rfl⟩
    exact solvable2PeriodPoint_mem z

theorem solvable2PeriodPoint_continuous : Continuous solvable2PeriodPoint := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [solvable2PeriodPoint] using
      (continuous_const : Continuous (fun _ : ℂ => (-(1 / 2) : ℂ)))
  · exact continuous_id

theorem solvable2_periodPoints_isPreconnected :
    IsPreconnected (MixedShimura.periodPoints solvable2Datum) := by
  rw [solvable2_periodPoints_eq_range]
  exact isPreconnected_range solvable2PeriodPoint_continuous

theorem solvable2_hermitianDomain_eq (z : ℂ) :
    MixedShimura.hermitianDomain solvable2Datum (solvable2PeriodPoint z) =
      MixedShimura.periodPoints solvable2Datum := by
  exact solvable2_periodPoints_isPreconnected.connectedComponentIn
    (solvable2PeriodPoint_mem z)

theorem solvable2_complexDimension_eq_one :
    MixedShimura.complexDimension solvable2Datum (solvable2PeriodPoint 0) = 1 := by
  classical
  have hm : PureShimura.adjointMatrix solvable2Datum.L ℂ
      (solvable2PeriodPoint 0) + 1 =
      Matrix.diagonal (![1, 0] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [solvable2Datum, solvable2PeriodPoint,
        solvable2_adjointMatrix, Matrix.diagonal, Matrix.one_apply]
  change 2 - (PureShimura.adjointMatrix solvable2Datum.L ℂ
    (solvable2PeriodPoint 0) + 1).rank = 1
  rw [hm, Matrix.rank_diagonal]
  let _ : Unique {i : Fin 2 // (![1, 0] : Fin 2 → ℂ) i ≠ 0} :=
    { default := ⟨0, by norm_num⟩
      uniq := by
        rintro ⟨i, hi⟩
        apply Subtype.ext
        fin_cases i
        · rfl
        · exact False.elim (hi rfl) }
  simp

def solvable2Frame (z b : ℂ) :
    MixedShimura.FrameMatrix solvable2Datum (solvable2PeriodPoint 0) :=
  fun i _ => ![2 * z * b, b] i

theorem solvable2Frame_isFrame (z b : ℂ) (hb : b ≠ 0) :
    MixedShimura.IsFrame solvable2Datum (solvable2PeriodPoint 0)
      (solvable2PeriodPoint z) (solvable2Frame z b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [solvable2_hermitianDomain_eq]
    exact solvable2PeriodPoint_mem z
  · ext i j
    fin_cases i <;>
      norm_num [solvable2Datum, solvable2PeriodPoint, solvable2Frame,
        solvable2_adjointMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · have hdim : 0 < MixedShimura.complexDimension solvable2Datum
        (solvable2PeriodPoint 0) := by
      rw [solvable2_complexDimension_eq_one]
      decide
    let j0 : Fin (MixedShimura.complexDimension solvable2Datum
        (solvable2PeriodPoint 0)) := ⟨0, hdim⟩
    have hle : (Matrix.of (solvable2Frame z b)).rank ≤
        MixedShimura.complexDimension solvable2Datum (solvable2PeriodPoint 0) := by
      simpa using Matrix.rank_le_width (Matrix.of (solvable2Frame z b))
    have hpos : 0 < (Matrix.of (solvable2Frame z b)).rank := by
      unfold Matrix.rank
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨(Matrix.of (solvable2Frame z b)).mulVecLin (Pi.single j0 1),
        LinearMap.mem_range_self _ _⟩, ?_⟩
      intro hzero
      have h1 : (Matrix.of (solvable2Frame z b)).mulVecLin (Pi.single j0 1) 1 = 0 :=
        congrFun (congrArg Subtype.val hzero) 1
      simp [solvable2Frame] at h1
      exact hb h1
    have hd : MixedShimura.complexDimension solvable2Datum (solvable2PeriodPoint 0) = 1 :=
      solvable2_complexDimension_eq_one
    omega

theorem solvable2_isFrame_row_relation
    (μ : Fin 2 → ℂ)
    (B : MixedShimura.FrameMatrix solvable2Datum (solvable2PeriodPoint 0))
    (h : MixedShimura.IsFrame solvable2Datum (solvable2PeriodPoint 0) μ B)
    (j : Fin (MixedShimura.complexDimension solvable2Datum (solvable2PeriodPoint 0))) :
    B 0 j = 2 * μ 1 * B 1 j := by
  have he := congrFun (congrFun h.2.1 (0 : Fin 2)) j
  norm_num [solvable2Datum, solvable2_adjointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at he
  exact he.symm

theorem solvable2_isForm_exp_restriction
    (Γ : Subgroup (GL (Fin 2) ℤ)) (k : ℕ) (χ : Fin 2 → ℚ)
    (f : MixedShimura.FrameMatrix solvable2Datum (solvable2PeriodPoint 0) → ℂ)
    (hf : MixedShimura.IsForm solvable2Datum (solvable2PeriodPoint 0) Γ k χ f)
    (z b : ℂ) (hb : b ≠ 0) :
    f (solvable2Frame z b) =
      OptimalSubvarieties.exponentialCharacter (-(χ 1 : ℂ) * z) *
        f (solvable2Frame 0 b) := by
  have hs : (![0, -z] : Fin 2 → ℂ) ∈
      MixedShimura.gradedPart solvable2Datum.L solvable2Datum.w ℂ 2 := by
    change PureShimura.adjointMatrix solvable2Datum.L ℂ
      (MixedShimura.cast ℂ solvable2Datum.w) *ᵥ ![0, -z] =
      (2 : ℂ) • ![0, -z]
    ext i
    fin_cases i <;>
      norm_num [solvable2Datum, MixedShimura.cast,
        solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hmat :
      (1 + PureShimura.adjointMatrix solvable2Datum.L ℂ ![0, -z])ᵀ *
        Matrix.of (solvable2Frame 0 b) = Matrix.of (solvable2Frame z b) := by
    ext i j
    fin_cases i <;>
      norm_num [solvable2Datum, solvable2Frame, solvable2_adjointMatrix,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hi := hf.index ![0, -z] hs (solvable2PeriodPoint 0)
    (solvable2Frame 0 b) (solvable2Frame_isFrame 0 b hb)
  have hf_eq : f ((1 + PureShimura.adjointMatrix solvable2Datum.L ℂ ![0, -z])ᵀ *
      Matrix.of (solvable2Frame 0 b)) = f (solvable2Frame z b) :=
    congrArg f hmat
  rw [hf_eq] at hi
  simpa [MixedShimura.cast, dotProduct, Fin.sum_univ_two,
    mul_neg, neg_mul] using hi

theorem solvable2_isAut_iff (a : Matrix (Fin 2) (Fin 2) ℝ) :
    MixedShimura.IsAut solvable2Datum (solvable2PeriodPoint 0) a ↔
      ∃ q : ℝ, a = !![1, 0; q, 1] := by
  constructor
  · intro ha
    have hZ : (![0, 1] : Fin 2 → ℝ) ∈
        MixedShimura.gradedPart solvable2Datum.L solvable2Datum.w ℝ 2 := by
      change PureShimura.adjointMatrix solvable2Datum.L ℝ
        (MixedShimura.cast ℝ solvable2Datum.w) *ᵥ ![0, 1] =
        (2 : ℝ) • ![0, 1]
      ext i
      fin_cases i <;>
        norm_num [solvable2Datum, MixedShimura.cast,
          solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    have hfix := ha.2.2.1 ![0, 1] hZ
    have ha01 : a 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hfix (0 : Fin 2)
    have ha11 : a 1 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hfix (1 : Fin 2)
    have hb := congrFun (congrFun (ha.2.1 ![1, 0]) (1 : Fin 2)) (1 : Fin 2)
    norm_num [solvable2Datum, solvable2_adjointMatrix,
      Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ha01, ha11] at hb
    have ha00 : a 0 0 = 1 := by linarith
    refine ⟨a 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha11]
  · rintro ⟨q, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [Matrix.det_fin_two]
    · intro x
      ext i j
      fin_cases i <;> fin_cases j <;>
        (norm_num [solvable2Datum, solvable2_adjointMatrix,
          Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]; try ring)
    · intro s hs
      have hs0 : s 0 = 0 := by
        have h := congrFun hs (0 : Fin 2)
        norm_num [solvable2Datum, MixedShimura.cast,
          solvable2_adjointMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] at h
        linarith
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs0]
    · rw [solvable2_hermitianDomain_eq]
      ext μ
      constructor
      · rintro ⟨ν, hν, rfl⟩
        apply (solvable2_mem_periodPoints_iff _).mpr
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          (solvable2_mem_periodPoints_iff ν).mp hν
      · intro hμ
        refine ⟨solvable2PeriodPoint (μ 1 + (q : ℂ) / 2),
          solvable2PeriodPoint_mem _, ?_⟩
        have hμ0 := (solvable2_mem_periodPoints_iff μ).mp hμ
        ext i
        fin_cases i
        · simpa [solvable2PeriodPoint, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] using hμ0.symm
        · norm_num [solvable2PeriodPoint, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring

theorem solvable2_periodPoints_not_countable :
    ¬ (MixedShimura.periodPoints solvable2Datum).Countable := by
  intro hc
  have himage : (fun μ : Fin 2 → ℂ => (μ 1).re) ''
      MixedShimura.periodPoints solvable2Datum = Set.univ := by
    ext r
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨solvable2PeriodPoint (r : ℂ), solvable2PeriodPoint_mem _, by simp [solvable2PeriodPoint]⟩
  have hc' := hc.image (fun μ : Fin 2 → ℂ => (μ 1).re)
  rw [himage] at hc'
  exact Set.not_countable_univ hc'

def solvable2IntegralTranslation (q : ℤ) : GL (Fin 2) ℤ where
  val := !![1, 0; q, 1]
  inv := !![1, 0; -q, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem solvable2IntegralTranslation_zero : solvable2IntegralTranslation 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [solvable2IntegralTranslation, Matrix.one_apply]

theorem solvable2IntegralTranslation_add (p q : ℤ) :
    solvable2IntegralTranslation (p + q) =
      solvable2IntegralTranslation p * solvable2IntegralTranslation q := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [solvable2IntegralTranslation, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem solvable2IntegralTranslation_neg (q : ℤ) :
    solvable2IntegralTranslation (-q) = (solvable2IntegralTranslation q)⁻¹ := by
  apply Units.ext
  rfl

def solvable2Gamma : Subgroup (GL (Fin 2) ℤ) where
  carrier := Set.range solvable2IntegralTranslation
  one_mem' := ⟨0, solvable2IntegralTranslation_zero⟩
  mul_mem' := by
    rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, solvable2IntegralTranslation_add p q⟩
  inv_mem' := by
    rintro a ⟨q, rfl⟩
    exact ⟨-q, solvable2IntegralTranslation_neg q⟩

theorem solvable2Gamma_mem_iff (γ : GL (Fin 2) ℤ) :
    γ ∈ solvable2Gamma ↔ MixedShimura.IsAut solvable2Datum
      (solvable2PeriodPoint 0) (γ.1.map (Int.cast : ℤ → ℝ)) := by
  constructor
  · rintro ⟨q, rfl⟩
    apply (solvable2_isAut_iff _).mpr
    refine ⟨(q : ℝ), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [solvable2IntegralTranslation]
  · intro ha
    obtain ⟨q, hq⟩ := (solvable2_isAut_iff _).mp ha
    have h00 : γ.1 0 0 = 1 := by
      have h := congrFun (congrFun hq (0 : Fin 2)) (0 : Fin 2)
      norm_num at h
      exact_mod_cast h
    have h01 : γ.1 0 1 = 0 := by
      have h := congrFun (congrFun hq (0 : Fin 2)) (1 : Fin 2)
      norm_num at h
      exact_mod_cast h
    have h11 : γ.1 1 1 = 1 := by
      have h := congrFun (congrFun hq (1 : Fin 2)) (1 : Fin 2)
      norm_num at h
      exact_mod_cast h
    refine ⟨γ.1 1 0, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [solvable2IntegralTranslation, h00, h01, h11]

theorem solvable2_arithmetic : MixedShimura.Arithmetic solvable2Datum
    (solvable2PeriodPoint 0) solvable2Gamma := by
  refine ⟨?_, {1}, Set.finite_singleton _, ?_⟩
  · intro γ hγ
    exact (solvable2Gamma_mem_iff γ).mp hγ
  · intro γ hγ
    refine ⟨1, by simp, ?_⟩
    simpa using (solvable2Gamma_mem_iff γ).mpr hγ

theorem solvable2_index (s : ℕ) (hs : 1 ≤ s) :
    MixedShimuraBounds.Index solvable2Datum
      (solvable2PeriodPoint 0) solvable2Gamma s := by
  classical
  refine ⟨?_, {1}, ?_, ?_⟩
  · intro γ hγ
    exact (solvable2Gamma_mem_iff γ).mp hγ
  · simpa using hs
  · intro γ hγ
    refine ⟨1, by simp, ?_⟩
    simpa using (solvable2Gamma_mem_iff γ).mpr hγ

theorem zero_mem_formsLe {n : ℕ} (D : MixedShimura.Datum n)
    (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) :
    (fun _ : Fin n → ℂ => (0 : ℂ)) ∈
      MixedShimuraBounds.formsLe D μ₀ Γ δ := by
  classical
  refine ⟨0, Nat.zero_le δ, ∅, fun _ _ => 0, ?_, ?_⟩
  · simp
  · intro _ _ _
    simp

theorem formsLe_congr_zero {n : ℕ} (D : MixedShimura.Datum n)
    (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ)
    {F G : (Fin n → ℂ) → ℂ}
    (h : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀,
      F μ = 0 ↔ G μ = 0) :
    F ∈ MixedShimuraBounds.formsLe D μ₀ Γ δ ↔
      G ∈ MixedShimuraBounds.formsLe D μ₀ Γ δ := by
  constructor
  · rintro ⟨k, hk, s, f, hf, hz⟩
    refine ⟨k, hk, s, f, hf, ?_⟩
    intro μ B hB
    exact (h μ hB.1).symm.trans (hz μ B hB)
  · rintro ⟨k, hk, s, f, hf, hz⟩
    refine ⟨k, hk, s, f, hf, ?_⟩
    intro μ B hB
    exact (h μ hB.1).trans (hz μ B hB)

theorem all_formsLe_evasion_eq_empty {n : ℕ} (D : MixedShimura.Datum n)
    (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) :
    {μ | μ ∈ MixedShimura.hermitianDomain D μ₀ ∧
      ∀ F ∈ MixedShimuraBounds.formsLe D μ₀ Γ δ, F μ ≠ 0} = ∅ := by
  ext μ
  constructor
  · intro h
    exact h.2 (fun _ => 0) (zero_mem_formsLe D μ₀ Γ δ) rfl
  · intro h
    exact False.elim h

open SharpMordellConjecture.Arithmetic.MilnorWood
open scoped LaurentSeries BigOperators

section Discs

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩} {n : ℕ}

theorem isDisc_zero_third_clause
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) :
    ∀ k ∈ Set.Icc (2 * (0 : ℕ)) (4 * 0),
      ∃ f ∈ Submodule.span E (Set.range ι),
        f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
          ∀ m, v (f.coeff m) ≤ 1 := by
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk.2
  subst k
  refine ⟨(1 : E⸨X⸩), ?_, ?_, ?_, ?_⟩
  · exact Submodule.subset_span ⟨(1 : A), map_one ι⟩
  · simp
  · simp
  · intro m
    by_cases hm : m = 0 <;> simp [hm]

theorem isDisc_zero_iff
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc 0 v ι μ ↔
      μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
        (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hμ, hι⟩
    exact ⟨hμ, hι, isDisc_zero_third_clause v ι⟩

theorem isMarkedDisc_zero_third_clause
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) :
    ∀ k ∈ Set.Icc (2 * (0 : ℕ)) (4 * 0),
      ∃ (c : A →₀ E) (f : E⸨X⸩),
        f = (c.sum fun a e => e • ι a) ∧
        f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
        (∀ m, v (f.coeff m) ≤ 1) ∧
        ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1 := by
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk.2
  subst k
  refine ⟨Finsupp.single (1 : A) (1 : E), (1 : E⸨X⸩), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro m
    by_cases hm : m = 0 <;> simp [hm]
  · intro i
    simp

theorem isMarkedDisc_zero_eval_bound
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (i : Fin n) :
    v ((Finsupp.single (1 : A) (1 : E)).sum
      fun a e => e * algebraMap F E (χ i a)) = 1 := by
  simp

theorem isMarkedDisc_zero_iff
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsMarkedDisc 0 χ v ι μ ↔
      μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
        (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hμ, hι⟩
    exact ⟨hμ, hι, isMarkedDisc_zero_third_clause χ v ι⟩

theorem isMarkedDisc_zero_iff_isDisc_zero
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsMarkedDisc 0 χ v ι μ ↔ IsDisc 0 v ι μ := by
  rw [isMarkedDisc_zero_iff, isDisc_zero_iff]

theorem not_isDisc_scale_zero
    (g : ℕ) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) :
    ¬ IsDisc g v ι (0 : E) := by
  intro h
  exact h.1 rfl

theorem not_isMarkedDisc_scale_zero
    (g : ℕ) (χ : Fin n → A →ₐ[F] F)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) :
    ¬ IsMarkedDisc g χ v ι (0 : E) := by
  intro h
  exact h.1 rfl

theorem isMarkedDisc_implies_isDisc
    {g : ℕ} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ) : IsDisc g v ι μ := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro k hk
  obtain ⟨c, f, hf, ho, hl, hv, _⟩ := h.2.2 k hk
  refine ⟨f, ?_, ho, hl, hv⟩
  rw [hf]
  change (∑ a ∈ c.support, c a • ι a) ∈ Submodule.span E (Set.range ι)
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- A unique support element contributes to the lowest coefficient.  All
    hypotheses are on the literal witness and the actual Laurent series. -/
theorem isMarkedDisc_leading_witness_coefficient
    {g k : ℕ} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ)
    (c : A →₀ E) (f : E⸨X⸩) (a₀ : A)
    (hf : f = c.sum fun a e => e • ι a)
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1)
    (hao : a₀.1.order = -(k : ℤ)) (hal : a₀.1.leadingCoeff = 1)
    (hother : ∀ a, c a ≠ 0 → a ≠ a₀ → -(k : ℤ) < a.1.order) :
    c a₀ = μ ^ k := by
  have ha_coeff : (ι a₀).coeff (-(k : ℤ)) = (μ ^ k)⁻¹ := by
    calc
      (ι a₀).coeff (-(k : ℤ)) = (ι a₀).leadingCoeff := by
        rw [HahnSeries.leadingCoeff_eq, (h.2.1 a₀).1, hao]
      _ = (μ ^ k)⁻¹ := by
        rw [(h.2.1 a₀).2, hao, hal]
        simp
  have hsum :
      (c.sum fun a e => e * (ι a).coeff (-(k : ℤ))) =
        c a₀ * (ι a₀).coeff (-(k : ℤ)) := by
    apply Finsupp.sum_eq_single a₀
    · intro a hca hne
      have hz : (ι a).coeff (-(k : ℤ)) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order
          (by rw [(h.2.1 a).1]; exact hother a hca hne)
      rw [hz, mul_zero]
    · intro _
      exact zero_mul _
  have hprod : c a₀ * (μ ^ k)⁻¹ = 1 := by
    calc
      c a₀ * (μ ^ k)⁻¹ =
          c.sum (fun a e => e * (ι a).coeff (-(k : ℤ))) := by
        rw [hsum, ha_coeff]
      _ = f.coeff (-(k : ℤ)) := by
        rw [hf]
        simp only [Finsupp.sum, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
      _ = f.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, hfo]
      _ = 1 := hfl
  have hμk : μ ^ k ≠ 0 := pow_ne_zero k h.1
  calc
    c a₀ = (c a₀ * (μ ^ k)⁻¹) * μ ^ k := by
      rw [mul_assoc, inv_mul_cancel₀ hμk, mul_one]
    _ = μ ^ k := by rw [hprod, one_mul]

/-- The sharp inequality retains the valuation of the remainder. -/
theorem isMarkedDisc_collision_ineq
    {g k : ℕ} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ)
    (hNA : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (c : A →₀ E) (f : E⸨X⸩) (a₀ : A)
    (hf : f = c.sum fun a e => e • ι a)
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1)
    (hao : a₀.1.order = -(k : ℤ)) (hal : a₀.1.leadingCoeff = 1)
    (hother : ∀ a, c a ≠ 0 → a ≠ a₀ → -(k : ℤ) < a.1.order)
    (heval : ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1)
    (i : Fin n) :
    (v μ) ^ k * v (algebraMap F E (χ i a₀)) ≤
      max 1 (v ((c.erase a₀).sum fun a e => e * algebraMap F E (χ i a))) := by
  have hc : c a₀ = μ ^ k :=
    isMarkedDisc_leading_witness_coefficient h c f a₀ hf hfo hfl hao hal hother
  let S : E := c.sum fun a e => e * algebraMap F E (χ i a)
  let R : E := (c.erase a₀).sum fun a e => e * algebraMap F E (χ i a)
  have hsplit : μ ^ k * algebraMap F E (χ i a₀) + R = S := by
    simpa only [S, R, hc] using
      (Finsupp.add_sum_erase' c a₀
        (fun a e => e * algebraMap F E (χ i a)) (fun _ => zero_mul _))
  have hsolve : μ ^ k * algebraMap F E (χ i a₀) = S + -R := by
    calc
      μ ^ k * algebraMap F E (χ i a₀) =
          (μ ^ k * algebraMap F E (χ i a₀) + R) + -R := by ring
      _ = S + -R := by rw [hsplit]
  calc
    (v μ) ^ k * v (algebraMap F E (χ i a₀)) =
        v (μ ^ k * algebraMap F E (χ i a₀)) := by rw [map_mul, map_pow]
    _ = v (S + -R) := congrArg v hsolve
    _ ≤ max (v S) (v (-R)) := hNA S (-R)
    _ = max (v S) (v R) := by rw [v.map_neg]
    _ ≤ max 1 (v R) := max_le_max_right _ (heval i)

theorem isMarkedDisc_collision_ineq_of_remainder_le_one
    {g k : ℕ} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ)
    (hNA : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (c : A →₀ E) (f : E⸨X⸩) (a₀ : A)
    (hf : f = c.sum fun a e => e • ι a)
    (hfo : f.order = -(k : ℤ)) (hfl : f.leadingCoeff = 1)
    (hao : a₀.1.order = -(k : ℤ)) (hal : a₀.1.leadingCoeff = 1)
    (hother : ∀ a, c a ≠ 0 → a ≠ a₀ → -(k : ℤ) < a.1.order)
    (heval : ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1)
    (i : Fin n)
    (hR : v ((c.erase a₀).sum fun a e => e * algebraMap F E (χ i a)) ≤ 1) :
    (v μ) ^ k * v (algebraMap F E (χ i a₀)) ≤ 1 := by
  exact (isMarkedDisc_collision_ineq h hNA c f a₀ hf hfo hfl hao hal hother heval i).trans
    (max_le (le_refl 1) hR)

/-- The actual witnesses are obtained from the archive's final conjunction. -/
theorem isMarkedDisc_collision_witness
    {g : ℕ} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ}
    {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ)
    (hNA : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (k : ℕ) (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ (c : A →₀ E) (f : E⸨X⸩),
      f = (c.sum fun a e => e • ι a) ∧
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
      (∀ m, v (f.coeff m) ≤ 1) ∧
      (∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1) ∧
      ∀ a₀ : A, a₀.1.order = -(k : ℤ) → a₀.1.leadingCoeff = 1 →
        (∀ a, c a ≠ 0 → a ≠ a₀ → -(k : ℤ) < a.1.order) →
        ∀ i : Fin n,
          (v μ) ^ k * v (algebraMap F E (χ i a₀)) ≤
            max 1 (v ((c.erase a₀).sum fun a e => e * algebraMap F E (χ i a))) := by
  obtain ⟨c, f, hf, hfo, hfl, hcoeff, heval⟩ := h.2.2 k hk
  refine ⟨c, f, hf, hfo, hfl, hcoeff, heval, ?_⟩
  intro a₀ hao hal hother i
  exact isMarkedDisc_collision_ineq h hNA c f a₀ hf hfo hfl hao hal hother heval i

end Discs

section PositiveWitnesses

variable {F : Type} [Field F] (A : Subalgebra F F⸨X⸩)

theorem isDisc_zero_subtype (v : AbsoluteValue F ℝ) :
    IsDisc 0 v A.val (1 : F) := by
  apply (isDisc_zero_iff v A.val 1).2
  refine ⟨one_ne_zero, ?_⟩
  intro f
  exact ⟨rfl, by simp⟩

theorem isMarkedDisc_zero_subtype {n : ℕ}
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) :
    IsMarkedDisc 0 χ v A.val (1 : F) := by
  apply (isMarkedDisc_zero_iff_isDisc_zero χ v A.val 1).2
  exact isDisc_zero_subtype A v

end PositiveWitnesses

section IsolationWitnesses

def poleOne : (⊤ : Subalgebra ℚ ℚ⸨X⸩) :=
  ⟨HahnSeries.single (-1 : ℤ) (1 : ℚ), by simp⟩

def poleTwo : (⊤ : Subalgebra ℚ ℚ⸨X⸩) :=
  ⟨HahnSeries.single (-1 : ℤ) (2 : ℚ), by simp⟩

theorem poleOne_order_leadingCoeff :
    poleOne.1.order = -(1 : ℤ) ∧ poleOne.1.leadingCoeff = 1 := by
  simp [poleOne]

theorem poleTwo_ne_poleOne : poleTwo ≠ poleOne := by
  intro h
  have hcoeff := congrArg
    (fun a : (⊤ : Subalgebra ℚ ℚ⸨X⸩) => a.1.coeff (-1 : ℤ)) h
  norm_num [poleTwo, poleOne] at hcoeff

theorem leading_isolation_positive :
    ∀ a : (⊤ : Subalgebra ℚ ℚ⸨X⸩),
      (Finsupp.single poleOne (1 : ℚ)) a ≠ 0 →
        a ≠ poleOne → -(1 : ℤ) < a.1.order := by
  classical
  intro a hca hne
  simp [hne] at hca

theorem leading_isolation_negative :
    ¬ (∀ a : (⊤ : Subalgebra ℚ ℚ⸨X⸩),
      (Finsupp.single poleTwo (1 / 2 : ℚ)) a ≠ 0 →
        a ≠ poleOne → -(1 : ℤ) < a.1.order) := by
  intro h
  have hbad := h poleTwo (by norm_num) poleTwo_ne_poleOne
  simp [poleTwo] at hbad

end IsolationWitnesses

end DirectArrowWave7

end
