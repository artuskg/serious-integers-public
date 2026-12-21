import Growth68Freeze
import R27Growth68

noncomputable section
namespace Growth68Apply
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

#check (@R27Growth68.cancelBase : Growth68Freeze.Cancellation)
#check (@R27Growth68.inverse : Growth68Freeze.Inverse)
#check (@R27Growth68.oneMark : Growth68Freeze.One)
#check (@R27Growth68.terminal : Growth68Freeze.Stalk)
#check (@R27Growth68.sectionBound : Growth68Freeze.SectionBound)
#check (@R27Growth68.reduce : Growth68Freeze.Reduction)
#check (@R27Growth68.alternatives : Growth68Freeze.Geometric)
#check (@R27Growth68.application : Growth68Freeze.Application)

theorem axes : ¬ Associated (MvPolynomial.X 0 : A) (MvPolynomial.X 1) := by
  rintro ⟨u,e⟩
  have eq := congrArg (MvPolynomial.eval ![(0:L),1]) e
  simp at eq

theorem marked : R27Composed67.SplitMarks R27Sector66.Driver.cubic := by
  obtain ⟨e,h⟩ := R27Sector66.Driver.cubicTest.2.1
  exact ⟨e.toRingHom,e.injective,h,e.surjective _,e.surjective _⟩

theorem legal : Growth68Freeze.LegalCase := by
  have mult := R27Composed67.splitLaurent marked
  have tor := R27Growth68.inverse _ mult
  refine ⟨R27Tails67.legal67,?_,mult,tor,?_⟩
  · apply R27Growth68.anchor
    refine ⟨1,one_ne_zero,fun z _ => ⟨Polynomial.X,Polynomial.C z.2,z.1,1,0,
      by simp,by simp,one_ne_zero,fun a => ?_⟩⟩
    simp [PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation]
  apply tor (MvPolynomial.X 0) (MvPolynomial.X 1) 0 1 2 1 (by decide) one_pos one_ne_zero
  · simp [R27Sector66.Driver.cubic,product]
  · rw [extend,MvPolynomial.map_X]; exact MvPolynomial.X_prime
  · rw [extend,MvPolynomial.map_X]; exact MvPolynomial.X_prime
  · rw [extend,MvPolynomial.map_X,MvPolynomial.map_X]; exact axes

/-- Both repeated ordinary and repeated distinguished factors in one clearing. -/
theorem repeated :
    let f := R27Sector66.Driver.cubic
    let H : A := MvPolynomial.X 0
    let q := (lin 1)^2 * (lin 0)^3
    q ≠ 0 ∧
    Polynomial.eval₂ (pol f) H (Polynomial.C q * Polynomial.X) = pol f q * H ∧
    ∃ k : ℕ, ∃ Q : Polynomial (Polynomial L),
      Polynomial.eval₂ (pol f) H Q = R27Sector66.level f 0 ^ k * H := by
  intro f H q
  have nq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have evaluate : Polynomial.eval₂ (pol f) H (Polynomial.C q * Polynomial.X) =
      pol f q * H := by rw [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X]
  refine ⟨nq,evaluate,?_⟩
  let W : A := MvPolynomial.X 1
  have fact : R27Sector66.level f 0 = MvPolynomial.C 1 * H^2 * W^1 := by
    simp [f,H,W,R27Sector66.level,R27Sector66.Driver.cubic,extend]
  have db : doubleSupport f (0:L) 2 1 := by
    refine ⟨H,W,MvPolynomial.X_prime,MvPolynomial.X_prime,axes,Associated.of_eq ?_⟩
    change _ = R27Sector66.level f 0
    rw [fact,map_one,one_mul]
  obtain ⟨b,_,_,_,_,_,_,away⟩ := R27Sector66.Driver.cubicChart.classified
  have eq := uniqueValue (by decide : 0 < (2:ℕ)) one_pos away db
  have pr (a : L) (ha : a ≠ 0) : Prime (R27Sector66.level f a) :=
    away a (fun h => ha (h.trans eq.symm))
  apply R27Growth68.cancelBase f 0 H H pr _ q nq _ evaluate
  intro a ha x
  simpa only [pow_one,pow_zero,mul_one] using
    R27Growth68.noConstant (i := 1) (j := 0) (by decide : 0 < (2:ℕ)) one_pos
      MvPolynomial.X_prime MvPolynomial.X_prime one_ne_zero fact (by decide) a ha (pr a ha) x

theorem near : Growth68Freeze.NearMiss := by
  refine ⟨?_,R27Composed67.noQuadraticOpen,by decide,?_⟩
  · intro h
    have bad := h (-1,0)
    norm_num [integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation] at bad
  rintro ⟨D,h⟩
  nlinarith [h (D+2)]

/-- On the actual legal linear pencil a K+F section is impossible. -/
theorem linearTest (tails : Tails) :
    let f : R := MvPolynomial.X 0
    let T := assemble further (endGoal tails) f Origin62.legal
    ∃ z : Reached T, LinearGrowth z ∧ ¬R27Growth68.AdjSection z.y := by
  intro f T
  obtain ⟨z,_,_,lin,van,_⟩ := R27Tails67.legal67 tails
  refine ⟨z,lin,fun sec => ?_⟩
  let t := Classical.choice (Trace.history Origin62.legal z.valid)
  let m := meet z t Origin62.legal
  obtain ⟨c,hc,box⟩ := R27Growth68.sectionBound z t Origin62.legal z.valid m sec
  have e := (box 1).2.1
  rw [van _ (Nat.mul_pos hc (by decide))] at e
  exact (by decide : ¬ (1+1:ℕ)^2 ≤ 0) e

theorem consumer : Growth68Freeze.Final :=
  fun cases tv h l => R27Tails67.viaClassification tv h l cases

theorem viaReduced (a : Growth68Freeze.WithoutInverse R27Tails67.tails67)
    (tv : TVSpec) (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    PolynomialValues.Statement :=
  consumer (R27Growth68.reduce R27Tails67.tails67 a) tv h l

theorem strongest : Growth68Freeze.Application :=
  fun a tv h l => R27Growth68.application a tv h l

end Growth68Apply
end
