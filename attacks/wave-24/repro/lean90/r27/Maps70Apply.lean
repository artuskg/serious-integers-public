import Maps70Freeze
import R27Maps70
import Adjoint69Apply

noncomputable section
namespace Maps70Apply
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks
open R27Composed67 (intoRat)
open R27Intersection68 (Numerical realized)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
open Polynomial
local instance ratAlg70 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

#check (@R27Maps70.one : Maps70Freeze.One)
#check (@R27Maps70.two : Maps70Freeze.Two)
#check (@R27Maps70.present : Maps70Freeze.Present)
#check (R27Maps70.maps : Maps70Freeze.Reach)
#check (R27Maps70.application : Maps70Freeze.Applied)
#check (Maps70Freeze.consume : Maps70Freeze.Final)
#check (R27Maps70.equivalent R27Tails67.tails67 : R27Maps70.Residual R27Tails67.tails67 ↔ Maps70Freeze.Exact)
#check (R27Maps70.residualApplication : R27Maps70.Residual R27Tails67.tails67 → Row27.TVSpec → R27Sector66.Frontier R27Tails67.tails67 → R27Tails67.Lists R27Tails67.tails67 → Maps70Freeze.Result)

theorem final : Maps70Freeze.Applied :=
  fun w tv h l => Maps70Freeze.consume (R27Maps70.maps w) tv h l

theorem exactSupply (r : R27Maps70.Residual R27Tails67.tails67) :
    R27Growth68.Inputs R27Tails67.tails67 :=
  R27Adjoint69.reduce R27Tails67.tails67
    (R27Adjoint69Marks.lower R27Tails67.tails67 ((R27Maps70.equivalent _).mp r))

theorem strongest (r : R27Maps70.Residual R27Tails67.tails67) (tv : TVSpec)
    (h : Frontier R27Tails67.tails67) (l : Lists R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement :=
  R27Growth68.application (exactSupply r) tv h l

open R27Maps70

theorem linear : LineSolve (MvPolynomial.X 0) ∧ Param (MvPolynomial.X 0) := by
  let x : Fin 2 → RatFunc Kt := ![intoRat (C (ci70 X)),intoRat (X^2)]
  have e : Equation (MvPolynomial.X 0) x := by
    rw [Equation,MvPolynomial.map_X,at70,MvPolynomial.eval₂Hom_X']
    rfl
  have pos : 0 < (x 1).intDegree := by
    change 0 < (intoRat (X^2 : Kt[X])).intDegree
    rw [RatFunc.intDegree_polynomial,natDegree_X_pow]
    decide
  have ok (q : Kt[X]) (nq : q ≠ 0) (i : Fin 2) : R27Log68.FiniteOK q (x i) := by
    apply (R27Log68.denominatorCriterion nq _).mpr
    fin_cases i
    · exact ⟨C (ci70 X),0,by simp [x]⟩
    exact ⟨X^2,0,by simp [x]⟩
  exact ⟨⟨x,e,⟨1,pos⟩,ok 1 one_ne_zero⟩,⟨x,e,⟨1,pos⟩,ok X X_ne_zero⟩⟩

open Seat58 in
theorem legal : Maps70Freeze.Legal := by
  unfold Maps70Freeze.Legal
  intro f
  refine ⟨linear.2,?_⟩
  intro T
  obtain ⟨z,_,_,_,van,_⟩ := R27Tails67.legal67 R27Tails67.tails67
  let t := Classical.choice (Trace.history Origin62.legal z.valid)
  let m := meet z t Origin62.legal
  let A := Meeting.A z t m
  have all (j : ℕ) (hj : 0 < j) (Q : R) (hq : Q ∈ A.adj.W j) : Q = 0 := by
    let _ := boxFinite (A.adj.D * j)
    let _ := Module.Finite.of_injective (Submodule.inclusion (A.adj.limit j))
      (Submodule.inclusion_injective _)
    have zero : Module.finrank ℚ (A.adj.W j) = 0 :=
      (rankAt z t Origin62.legal m j).trans (van j hj)
    rw [Submodule.finrank_eq_zero.mp zero] at hq
    exact hq
  exact ⟨z,m,fun _ j hj Q hq n => (n (all j hj Q hq)).elim,all⟩

theorem emptyOrder :
    let f := Adjoint69Apply.cubic
    ∃ hd : 0 < f.totalDegree,
      let z := select (assemble further (endGoal R27Tails67.tails67) f hd)
      let t := Classical.choice (Trace.history hd z.valid)
      ∃ m : Meeting z t, ¬ ∃ i, FixedOrder (Meeting.A z t m) i := by
  intro f
  obtain ⟨_,hd,go⟩ := Adjoint69Apply.legal
  refine ⟨hd,?_⟩
  intro z t
  exact ⟨meet z t hd,go.2.2 _⟩

open IntermediateField in
theorem near : Maps70Freeze.Near := by
  unfold Maps70Freeze.Near Maps70Freeze.Equation Maps70Freeze.at70
  let x : Fin 2 → RatFunc Kt := ![intoRat (C (ci70 X)),0]
  refine ⟨⟨x,?_,?_,?_⟩,by decide,?_,fun Y hd big h => (fixedIffSmall Y hd).mp h big⟩
  · rw [MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    rfl
  · rintro ⟨i,hi⟩
    fin_cases i
    · change 0 < (intoRat (C (ci70 X))).intDegree at hi
      rw [RatFunc.intDegree_polynomial,natDegree_C] at hi
      contradiction
    change 0 < (0 : RatFunc Kt).intDegree at hi
    simp at hi
  · intro inj
    apply MvPolynomial.X_ne_zero (R := L) (1 : Fin 2)
    apply inj
    rw [map_zero,MvPolynomial.eval₂Hom_X']
    rfl
  intro u
  constructor
  · apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (ℚ⟮u⟯.inv_mem (mem_adjoin_simple_self _ _))
    apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using ℚ⟮u⁻¹⟯.inv_mem (mem_adjoin_simple_self _ _)
  rintro ⟨p,hp⟩
  have d := congrArg RatFunc.intDegree hp
  unfold u at d
  rw [RatFunc.intDegree_polynomial,RatFunc.intDegree_inv,RatFunc.intDegree_polynomial,natDegree_X] at d
  omega

def cross : R := MvPolynomial.X 0 * MvPolynomial.X 1

theorem separates : Solve cross ∧ ¬LineSolve cross := by
  constructor
  · let x : Fin 2 → LP := ![mon (-1),lc (ci70 X) * mon 1]
    refine ⟨x,?_,0,?_⟩
    · rw [cross,map_mul,MvPolynomial.map_X,MvPolynomial.map_X,map_mul,
        MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
      change mon (-1) * (lc (ci70 X) * mon 1) = _
      rw [mul_left_comm,mon,← LaurentPolynomial.T_add,neg_add_cancel,
        LaurentPolynomial.T_zero,mul_one]
    intro c h
    change LaurentPolynomial.T (-1) = LaurentPolynomial.C c at h
    have e := congrArg LaurentPolynomial.invert h
    rw [LaurentPolynomial.invert_T,neg_neg,LaurentPolynomial.invert_C] at e
    have bad : (X : Kt[X]) = C c := toLaurent_injective (by rw [toLaurent_X,toLaurent_C,e])
    have d := congrArg natDegree bad
    rw [natDegree_X,natDegree_C] at d
    contradiction
  rintro ⟨x,eq,⟨i,hi⟩,ok⟩
  obtain ⟨p,n,a⟩ := (R27Log68.denominatorCriterion one_ne_zero _).mp (ok 0)
  obtain ⟨q,m,b⟩ := (R27Log68.denominatorCriterion one_ne_zero _).mp (ok 1)
  simp only [one_pow,map_one,div_one] at a b
  rw [Equation,cross,map_mul,MvPolynomial.map_X,MvPolynomial.map_X,map_mul,at70,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',a,b,← map_mul] at eq
  have prod := RatFunc.algebraMap_injective Kt eq
  have ne : p*q ≠ 0 := prod.symm ▸ C_ne_zero.mpr (RatFunc.algebraMap_ne_zero X_ne_zero)
  obtain ⟨np,nq⟩ := mul_ne_zero_iff.mp ne
  have d := congrArg natDegree prod
  rw [natDegree_mul np nq,natDegree_C] at d
  fin_cases i
  · change 0 < (x 0).intDegree at hi
    rw [a,RatFunc.intDegree_polynomial] at hi
    omega
  change 0 < (x 1).intDegree at hi
  rw [b,RatFunc.intDegree_polynomial] at hi
  omega

theorem crossingMap : ¬ R27Adjoint69Marks.AffineMap cross ∧ LaurentMap cross := by
  let r : R →+* ℚ[X] := MvPolynomial.eval₂Hom C ![1,X]
  have val : r cross = X := by simp [r,cross]
  have reg : R27Classification58.Regular cross := by
    constructor
    · intro c h
      rw [h,show r (MvPolynomial.C c) = C c from MvPolynomial.eval₂Hom_C _ _ _] at val
      have d := congrArg natDegree val
      rw [natDegree_C,natDegree_X] at d
      contradiction
    intro v p deg h
    have e : r.comp (atBase v) = compRingHom (r v) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [r]
      simp
    have k : p.comp (r v) = X := (DFunLike.congr_fun e p).symm.trans (by rw [RingHom.comp_apply,← h,val])
    have d := congrArg natDegree k
    rw [natDegree_comp,natDegree_X] at d
    have le := (Nat.eq_one_of_mul_eq_one_right d)
    omega
  have na : ¬ R27Adjoint69Marks.AffineMap cross := by
    intro a
    obtain ⟨e⟩ := R27Growth68.oneMark cross reg (oneParam a)
    obtain ⟨w,co⟩ := lineCoordinate (nonconstant reg.1) e
    exact separates.2 (solveLine co)
  exact ⟨na,(R27Maps70.two (orientPair separates.1)).resolve_left na⟩

/-- An actual path with simultaneous equality, at the starting state. -/
theorem sharp :
    let f : R := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    ∃ hd : 0 < f.totalDegree, CostPath hd (Origin62.projective61 f hd).1 0 0 ∧
      ordSize f.totalDegree = 0 ∧ logSize f.totalDegree = 0 + 2 := by
  intro f
  have d : f.totalDegree = 2 := by
    unfold f
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [MvPolynomial.totalDegree_X_pow,MvPolynomial.totalDegree_X]; decide),
        MvPolynomial.totalDegree_X_pow]
  exact ⟨by rw [d]; decide,.refl,by rw [d]; decide⟩

end Maps70Apply
end
