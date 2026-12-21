import Maps70Apply
import R27Sector66Driver
import R27Apply67
import Germs70Apply

noncomputable section
namespace R27Reached71Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks R27Maps70
open R27Composed67 (intoRat)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
open Polynomial
local instance ratAlg71 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

/-- Original quantifier order, expanded at the required tail. -/
def Target : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal R27Tails67.tails67) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       (Composed A → (∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) →
          Solve f) ∧
       (GenericPair A → RigidPole A → Factor (onMeeting z t m P)))

theorem exactType : Target = R27Maps70.Residual R27Tails67.tails67 := rfl

theorem lists : Lists R27Tails67.tails67 := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t
  exact R27Lists67.Scalar.selectOne z t (meet z t hd)
    (((R27Model68.selectedIff R27Tails67.tails67).mpr
      (Germs70Apply.allEach R27Tails67.tails67)) cap f hf ns ng np nb nm cl gi cmp sm)

theorem consume (r : Target) (tv : TVSpec) (sec : Frontier R27Tails67.tails67) :
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement := by
  have w := Maps70Apply.exactSupply r
  have e := R27Growth68.escape R27Tails67.tails67 w
  exact ⟨e,(cofinal R27Tails67.tails67).mp e,consumer R27Tails67.tails67 e tv sec lists⟩

/-- Concrete Laurent coordinates used by Solve. -/
def reads (f : R) (x : Fin 2 → LP) : Prop :=
  MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) x (extend L f) = lc (ci70 X) ∧
  ∃ i, ∀ c : Kt, x i ≠ lc c

theorem moving (c : Kt) : mon 1 ≠ lc c := by
  intro h
  have e : (X : Kt[X]) = C c := toLaurent_injective (by rw [toLaurent_X,toLaurent_C]; exact h)
  have n := congrArg natDegree e
  rw [natDegree_X,natDegree_C] at n
  contradiction

/-- Coordinate and selected history are genuine. The plane exclusion
hypotheses are deliberately absent from this component test. -/
theorem legal :
    let f : R := MvPolynomial.X 0
    let x : Fin 2 → RatFunc Kt := ![intoRat (C (ci70 X)),intoRat X]
    let z := select (assemble further (endGoal R27Tails67.tails67) f Origin62.legal)
    let t := Classical.choice (Trace.history Origin62.legal z.valid)
    let m := meet z t Origin62.legal
    Equation f x ∧ 0 < (x 1).intDegree ∧ Function.Injective (at70 x) ∧
    reads f ![lc (ci70 X),mon 1] ∧ Solve f ∧ LineSolve f ∧
    z.fixed.r < m.r ∧ Squarefree (f - (m.r : R)) ∧
    (onMeeting z t m (pencil target z)).g = (pencil target z).g ∧
    (∃ j l, CostPath Origin62.legal z.y j l) := by
  intro f x z t m
  have e : Equation f x := by
    rw [Equation,show extend L f = MvPolynomial.X 0 from MvPolynomial.map_X _ _,at70,
      MvPolynomial.eval₂Hom_X']
    rfl
  have pos : 0 < (x 1).intDegree := by
    change 0 < (intoRat (X : Kt[X])).intDegree
    rw [RatFunc.intDegree_polynomial,natDegree_X]
    decide
  have a : reads f ![lc (ci70 X),mon 1] := by
    refine ⟨?_,1,moving⟩
    rw [show extend L f = MvPolynomial.X 0 from MvPolynomial.map_X _ _,MvPolynomial.eval₂Hom_X']
    rfl
  refine ⟨e,pos,R27Maps70.dominant e 1 pos,a,⟨_,a⟩,⟨x,e,⟨1,pos⟩,?_⟩,m.later,
    m.reduced,rfl,paths Origin62.legal z.y z.valid⟩
  intro i
  apply (R27Log68.denominatorCriterion one_ne_zero _).mpr
  fin_cases i
  · exact ⟨C (ci70 X),0,by simp [x]⟩
  exact ⟨X,0,by simp [x]⟩

/-- In addition, exhibit a reached model where all fixed orders hold. -/
theorem fixedWitness :
    let f : R := MvPolynomial.X 0
    let T := assemble further (endGoal R27Tails67.tails67) f Origin62.legal
    ∃ z : Reached T, let t := Classical.choice (Trace.history Origin62.legal z.valid)
      ∃ m : Meeting z t, Solve f ∧ ∀ i, FixedOrder (Meeting.A z t m) i := by
  intro f T
  obtain ⟨z,m,ord,_⟩ := Maps70Apply.legal.2
  exact ⟨z,m,legal.2.2.2.2.1,ord⟩

theorem near :
    let f : R := MvPolynomial.X 0
    let x : Fin 2 → RatFunc Kt := ![intoRat (C (ci70 X)),0]
    let y : Fin 2 → LP := ![lc (ci70 X),0]
    Equation f x ∧ (¬ ∃ i, 0 < (x i).intDegree) ∧ ¬ Function.Injective (at70 x) ∧
    MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) y (extend L f) = lc (ci70 X) ∧
    ¬ reads f y := by
  intro f x y
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Equation,show extend L f = MvPolynomial.X 0 from MvPolynomial.map_X _ _,at70,
      MvPolynomial.eval₂Hom_X']
    rfl
  · rintro ⟨i,h⟩
    fin_cases i
    · change 0 < (intoRat (C (ci70 X))).intDegree at h
      rw [RatFunc.intDegree_polynomial,natDegree_C] at h
      contradiction
    change 0 < (0 : RatFunc Kt).intDegree at h
    simp at h
  · intro inj
    apply MvPolynomial.X_ne_zero (R := L) (1 : Fin 2)
    apply inj
    rw [map_zero,at70,MvPolynomial.eval₂Hom_X']
    rfl
  · rw [show extend L f = MvPolynomial.X 0 from MvPolynomial.map_X _ _,MvPolynomial.eval₂Hom_X']
    rfl
  rintro ⟨_,i,hi⟩
  fin_cases i
  · exact hi (ci70 X) rfl
  exact hi 0 (map_zero lc).symm

open R27Sector66.Driver in
/-- Equality component at the exact cost threshold, with the actual
Laurent map. The cost numeral test does not assert a path has these bills. -/
theorem boundary :
    let f := cubic
    let y : Fin 2 → LP := ![mon 1,lc (ci70 X) * mon (-2)]
    f.totalDegree = 3 ∧ ordSize f.totalDegree = 2 ∧
      logSize f.totalDegree = 4 + 2 ∧ ¬ logSize f.totalDegree ≤ 3 + 2 ∧
      ¬ 4 + 2 < logSize f.totalDegree ∧
      MvPolynomial.eval₂Hom (lc.comp (ci70.comp C)) y = toLP ∧
      Function.Injective toLP ∧ reads f y ∧ Solve f ∧
      (∀ hd : 0 < f.totalDegree,
        let z := select (assemble further (endGoal R27Tails67.tails67) f hd)
        let t := Classical.choice (Trace.history hd z.valid)
        ∃ m : Meeting z t, z.fixed.r < m.r ∧ (∃ j l, CostPath hd z.y j l) ∧
          (Composed (Meeting.A z t m) →
            (∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) → Solve f)) := by
  intro f y
  have d : f.totalDegree = 3 := cubicTest.1
  have r : reads f y := by
    refine ⟨?_,0,moving⟩
    change toLP (extend L cubic) = _
    rw [show extend L cubic = pol cubic X from (eval₂_X _ _).symm,parameter]
  have s : Solve f := ⟨y,r⟩
  refine ⟨d,by rw [d]; decide,by rw [d]; decide,by rw [d]; decide,by rw [d]; decide,
    rfl,planeInj,r,s,?_⟩
  intro hd z t
  let m := meet z t hd
  exact ⟨m,m.later,paths hd z.y z.valid,fun _ _ => s⟩

open IntermediateField in
/-- Same generated field, shifted parameter, wrong base equation. -/
theorem mismatch :
    let u := ci70 X
    let y : Fin 2 → LP := ![lc (u+1),mon 1]
    L⟮u+1⟯ = L⟮u⟯ ∧ (∀ c, y 1 ≠ lc c) ∧ ¬ reads (MvPolynomial.X 0) y ∧
    (let w := intoRat (X : ℚ[X])
     ℚ⟮w⁻¹⟯ = ℚ⟮w⟯ ∧ ¬ ∃ p : ℚ[X], intoRat p = w⁻¹) := by
  intro u y
  refine ⟨le_antisymm (adjoin_simple_le_iff.mpr
    (L⟮u⟯.add_mem (mem_adjoin_simple_self _ _) (one_mem _)))
    (adjoin_simple_le_iff.mpr ?_),moving,?_,Maps70Apply.near.2.2.1⟩
  · simpa only [add_sub_cancel_right] using
      L⟮u+1⟯.sub_mem (mem_adjoin_simple_self _ _) (one_mem _)
  rintro ⟨e,_⟩
  rw [MvPolynomial.map_X,MvPolynomial.eval₂Hom_X'] at e
  change lc (u+1) = lc u at e
  rw [map_add,map_one] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero (lc u)).symm))

theorem pathBoundary :
    let f : R := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    ∃ hd : 0 < f.totalDegree, CostPath hd (Origin62.projective61 f hd).1 0 0 ∧
      ordSize f.totalDegree = 0 ∧ logSize f.totalDegree = 0 + 2 :=
  Maps70Apply.sharp

end R27Reached71Freeze
end
