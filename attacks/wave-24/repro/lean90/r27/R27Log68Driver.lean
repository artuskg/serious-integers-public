import R27Log68
import R27Log68Lock
import R27Transverse67Driver

noncomputable section
namespace R27Log68
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67
open Polynomial
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

namespace Driver
open Lock

theorem normalization : Lock.Normalized := @R27Log68.normalized
theorem pole : Lock.Infinity := @R27Log68.infinity

/-- Exercise the full rational local criterion on the x-pencil. -/
theorem line : RationalOpen x := by
  obtain ⟨e⟩ := R27Transverse67.lineFibre R27Transverse67.Driver.legal.2.2
  let φ := (intoRat (k := E x)).comp e.toRingEquiv.toRingHom
  refine ⟨φ,(RatFunc.algebraMap_injective _).comp e.injective,fun c => ?_,fun w => ?_⟩
  · exact congrArg (intoRat (k := E x)) (e.commutes c)
  rw [denominatorCriterion one_ne_zero]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨e z,0,by simp [φ]⟩
  rintro ⟨p,n,rfl⟩
  exact ⟨e.symm p,by simp [φ]⟩

theorem finitePole (a : ℚ) :
    let w := 1 / intoRat (X - C a : ℚ[X])
    w.intDegree = -1 ∧ FiniteOK (X - C a) w ∧ ¬FiniteOK 1 w := by
  intro w
  have nz := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
  have d : w.intDegree = -1 := by
    unfold w
    rw [RatFunc.intDegree_div (one_ne_zero : (1 : RatFunc ℚ) ≠ 0) nz,RatFunc.intDegree_one,
      RatFunc.intDegree_polynomial,natDegree_X_sub_C]
    norm_num
  refine ⟨d,(denominatorCriterion (X_sub_C_ne_zero a) _).mpr ⟨1,1,by simp [w]⟩,?_⟩
  intro h
  obtain ⟨p,n,e⟩ := (denominatorCriterion one_ne_zero w).mp h
  rw [e,one_pow,map_one,div_one,RatFunc.intDegree_polynomial] at d
  omega

theorem legal : Lock.Legal := by
  have n : y ≠ 0 := MvPolynomial.X_ne_zero _
  have t : inc (x*y) / inc y = inc x := (div_eq_iff (Seat59.inc_ne n)).mpr (map_mul _ _ _)
  refine ⟨rationalMark line,n,?_,t,?_,fun a => ⟨by simp,(finitePole a).1⟩⟩
  · intro a b
    rw [map_add,map_mul,baseC,baseC,baseX]
    ring
  intro k
  rw [t,Seat59.Old.line.power (Seat59.inc_ne (show x ≠ 0 from MvPolynomial.X_ne_zero _))]
  have d : Seat59.Old.line.v (inc x) = -1 := by
    rw [show Seat59.Old.line.v (inc x) = -(x.totalDegree:ℤ) from
      Seat59.Old.polynomial _ (MvPolynomial.X_ne_zero _)]
    simp [x]
  rw [d,mul_neg_one]

theorem splitTest :
    TwoOpen R27Sector66.Driver.cubic ∧ SplitMarks R27Sector66.Driver.cubic ∧
    ∀ s t : ℝ, s < t → ¬ArcPair s t (liftRat R27Sector66.Driver.cubic) := by
  obtain ⟨_,⟨u,base⟩,_,bad⟩ := R27Sector66.Driver.cubicTest
  obtain ⟨e,inj,ep,range⟩ := laurentImage
  have h : TwoOpen R27Sector66.Driver.cubic := by
    refine ⟨e.comp u.toRingHom,inj.comp u.injective,fun p => ?_,.inl fun w => ?_⟩
    · change e (u _) = _
      rw [base,← toLaurent_C,ep]
    rw [← range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨u z,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨u.symm z,congrArg e (u.apply_symm_apply z)⟩
  exact ⟨h,(twoMarks h).resolve_right (noQuadraticOpen _),bad⟩

theorem evenDegree (u : Kt) : u^2 ≠ parameter := by
  intro h
  have ne : parameter ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have nu : u ≠ 0 := fun e => ne (by rw [← h,e]; simp)
  have d : parameter.intDegree = 1 := RatFunc.intDegree_X
  rw [← h,pow_two,RatFunc.intDegree_mul nu nu] at d
  omega

theorem quadratic : Irreducible conjugate ∧ conjugate.natDegree = 2 := by
  have d : conjugate.natDegree = 2 := by rw [conjugate,natDegree_X_pow_add_C]
  refine ⟨irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide) ?_,d⟩
  intro u h
  apply evenDegree u
  simpa [IsRoot,conjugate,← sub_eq_add_neg,sub_eq_zero] using h

theorem finiteOnly :
    FiniteOK conjugate (intoRat X) ∧
    ¬ (intoRat (X : Kt[X])).intDegree ≤ 0 ∧
    FiniteOK conjugate (1 / intoRat conjugate) ∧
    (1 / intoRat conjugate).intDegree = -2 := by
  obtain ⟨h,d⟩ := quadratic
  have nq := RatFunc.algebraMap_ne_zero h.ne_zero
  refine ⟨(denominatorCriterion h.ne_zero _).mpr ⟨X,0,by simp⟩,?_,
    (denominatorCriterion h.ne_zero _).mpr ⟨1,1,by simp⟩,?_⟩
  · rw [RatFunc.intDegree_polynomial,natDegree_X]
    norm_num
  rw [RatFunc.intDegree_div (one_ne_zero : (1 : RatFunc Kt) ≠ 0) nq,RatFunc.intDegree_one,RatFunc.intDegree_polynomial,d]
  norm_num

theorem near : Lock.Near := by
  obtain ⟨ir,d⟩ := quadratic
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap Kt (AlgebraicClosure Kt) parameter) (by decide : 0 < 2)
  have nz : u ≠ 0 := by
    intro z
    have n : parameter ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
    exact ((map_ne_zero_iff _ (algebraMap Kt (AlgebraicClosure Kt)).injective).mpr n)
      (by rw [← h,z]; simp)
  have ne : u ≠ -u := by
    intro e
    have a : (2:AlgebraicClosure Kt)*u = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e
    exact nz ((mul_eq_zero.mp a).resolve_left two_ne_zero)
  refine ⟨ir,d,evenDegree,⟨u,ne,h,by rw [neg_sq,h]⟩,
    (denominatorCriterion ir.ne_zero _).mp finiteOnly.1,?_⟩
  exact fun bad => finiteOnly.2.1 ((quadraticCriterion ir.ne_zero d _).mpr bad).2

theorem typed (tails : Tails) (data : R27Log68.Input tails) : Lock.Target tails :=
  R27Log68.payment tails data

theorem consumer : Lock.Consumer := by
  intro tails pay
  refine ⟨R27Composed67.last tails,R27Composed67.composed tails pay,fun trans => ?_⟩
  have h := R27Composed67.frontier tails trans pay
  exact ⟨h,fun tv => R27Real66.finalApplication tv tails (sectorFromFrontier tails h)⟩

theorem original : Lock.Application :=
  fun pay trans tv planes => R27Composed67.finalApplication tv trans pay planes

theorem strongest (data : R27Log68.Input R27Composed67.tails67)
    (trans : R27Composed67.TransverseInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  ((consumer R27Composed67.tails67 (typed _ data)).2.2 trans).2 tv planes

theorem splice (data : R27Log68.Input R27Composed67.tails67)
    (trans : R27Composed67.TransverseInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement := original (typed _ data) trans tv planes

end Driver
end R27Log68
end
