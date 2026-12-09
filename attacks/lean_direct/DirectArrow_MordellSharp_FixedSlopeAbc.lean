/-
W5-02: partial source reduction, prepared offline.

The locked theorem is not proved or declared in this file. The exact
geometric and arithmetic witnesses remain explicit hypotheses of the
conditional helper. In particular, no proof of the cubic Type' predicate
or the rational-function Genus predicate is supplied here.
-/

import EffectiveMordellSharp
import AbcInequalityRelative

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain
open scoped BigOperators

namespace W502ArithmeticHelpers

def cubic (F : Type) [Field F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 * (1 - MvPolynomial.X 0) * MvPolynomial.X 1 - 1

theorem map_cubic
    {F K : Type} [Field F] [Field K] (i : F →+* K) :
    MvPolynomial.map i (cubic F) = cubic K := by
  simp [cubic]

theorem eval_cubic
    {F : Type} [Field F] (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    MvPolynomial.eval ![x, (x * (1 - x))⁻¹] (cubic F) = 0 := by
  have hone : (1 : F) - x ≠ 0 := by
    intro h
    exact hx1 (sub_eq_zero.mp h).symm
  simp only [cubic, map_sub, map_mul, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  field_simp [hx0, hone]
  ring

theorem height_agree (F : Type) [Field F] [NumberField F] (x : F) :
    EffectiveMordellSharp.AbcStatement.absoluteLogHeight x =
      AbcInequalityRelative.AbcStatement.absoluteLogHeight x := rfl

theorem siegel_of_statement (h : EffectiveMordellSharp.Statement) :
    EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel :=
  h.2.2

/-- Proved with abstract natural parameters so the proof never evaluates them. -/
theorem pointwise_of_factor_bound (a e E : ℕ)
    (height radical discriminantTerm base : ℝ)
    (hbound : height ≤ (a : ℝ) ^ e *
      (radical + (discriminantTerm + base ^ E))) :
    height ≤ (a : ℝ) ^ e * radical +
      (a : ℝ) ^ e * discriminantTerm + ((a ^ e : ℕ) : ℝ) * base ^ E := by
  simpa only [Nat.cast_pow, mul_add, add_assoc] using hbound

/-- The exact application of the archive's Siegel conjunct to supplied witnesses. -/
theorem raw_cubic_siegel_bound_of_witness
    (h : EffectiveMordellSharp.Statement)
    (F : Type) [Field F] [NumberField F]
    (x : F)
    (i : F →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) F)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (P : Fin 2 → F)
    (hdegree : G.totalDegree ≤ 3)
    (htype : EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'
      (MvPolynomial.map i G) 0 3)
    (hcoeff : ∀ m,
      EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ 0)
    (hroot : MvPolynomial.eval P G = 0)
    (hintegral : ∀ v ∉ S, ∀ j, v.valuation F (P j) ≤ 1)
    (hP0 : P 0 = x)
    (hradical :
      (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F =
        AbcInequalityRelative.AbcStatement.logarithmicRadical x) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (3 : ℝ) ^ (2 ^ 420) *
        (AbcInequalityRelative.AbcStatement.logarithmicRadical x +
          EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm F) := by
  have hbound := (siegel_of_statement h) 3 0 3 F i G 0 S
    hdegree htype (show 2 < 2 * 0 + 3 from Nat.lt_succ_self 2)
    hcoeff P hroot hintegral (0 : Fin 2)
  rw [hP0, height_agree F x, zero_add, hradical] at hbound
  exact hbound

/-- The requested pointwise constants, conditional on the explicit curve data. -/
theorem cubic_siegel_pointwise_of_witness
    (h : EffectiveMordellSharp.Statement)
    (F : Type) [Field F] [NumberField F]
    (x : F)
    (i : F →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) F)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (P : Fin 2 → F)
    (hdegree : G.totalDegree ≤ 3)
    (htype : EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'
      (MvPolynomial.map i G) 0 3)
    (hcoeff : ∀ m,
      EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ 0)
    (hroot : MvPolynomial.eval P G = 0)
    (hintegral : ∀ v ∉ S, ∀ j, v.valuation F (P j) ≤ 1)
    (hP0 : P 0 = x)
    (hradical :
      (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F =
        AbcInequalityRelative.AbcStatement.logarithmicRadical x) :
    AbcInequalityRelative.AbcStatement.absoluteLogHeight x ≤
      (3 : ℝ) ^ (2 ^ 420) *
        AbcInequalityRelative.AbcStatement.logarithmicRadical x +
      (3 : ℝ) ^ (2 ^ 420) *
        (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
      ((3 ^ (2 ^ 420) : ℕ) : ℝ) *
        (1 + Real.log (Module.finrank ℚ F)) ^ (2 ^ 55) := by
  have hbound := raw_cubic_siegel_bound_of_witness h F x i G S P
    hdegree htype hcoeff hroot hintegral hP0 hradical
  unfold EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm at hbound
  exact pointwise_of_factor_bound 3 (2 ^ 420) (2 ^ 55)
    (AbcInequalityRelative.AbcStatement.absoluteLogHeight x)
    (AbcInequalityRelative.AbcStatement.logarithmicRadical x)
    (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F)
    (1 + Real.log (Module.finrank ℚ F)) hbound

end W502ArithmeticHelpers

#print axioms W502ArithmeticHelpers.cubic_siegel_pointwise_of_witness
