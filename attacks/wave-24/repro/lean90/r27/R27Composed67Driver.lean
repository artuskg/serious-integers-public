import R27Composed67
import R27Composed67Freeze
import R27Sector66Driver

noncomputable section
namespace R27Composed67.Driver
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64
open R27Composed67.Frozen
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

theorem legal : R27Composed67.Frozen.Legal := by
  obtain ⟨h,a,b,d,g,s⟩ := R27Sector66.Driver.legal
  exact ⟨h,a,b,d,Or.inr ⟨x,g⟩,s,noLastStep h s⟩

theorem near : R27Composed67.Frozen.Near := by
  have dx : (x^3).totalDegree = 3 := by
    rw [powDegree x (MvPolynomial.X_ne_zero _)]; simp [x]
  have d : cube.totalDegree = 3 := by
    rw [cube,MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by rw [dx]; simp [y]),dx]
  have pair : Generates x cube 1 := by
    intro i
    fin_cases i
    · exact ⟨Polynomial.C Polynomial.X,by simp [x]⟩
    exact ⟨Polynomial.X-Polynomial.C (Polynomial.X^3),by simp [cube,x,y]⟩
  have n (i : Fin 2) (a : ℚ) : MvPolynomial.X i ≠ MvPolynomial.C a := by
    intro eq
    have := congrArg MvPolynomial.totalDegree eq
    simp at this
  have step : LastStep 0 t₀ cube := by
    refine ⟨x,y,Polynomial.X^3,1,n _,n _,one_pos,by simp [cube],by simp,Or.inl ⟨by simp,?_⟩⟩
    intro z hz
    obtain ⟨i,j,le,rfl⟩ := R27Sector66.Driver.wedgePoints z hz
    simp [x,y,integerEvaluation,evaluation]
    linarith [(Nat.cast_le (α := ℝ)).mpr le]
  exact ⟨by omega,Or.inr ⟨x,pair⟩,step,fun arc =>
    noLastStep (Real.arctan_pos.mpr one_pos) arc step⟩

/-- Both block degrees are two. The outer degree guard requires the
square bound, even at a point on the bottom ray. -/
theorem twoBlocks :
    let u := y + x^2
    let f := x + u^2
    f.totalDegree = 4 ∧ PlaneCoordinate f ∧ LastStep 0 t₀ f ∧ ¬ArcPair 0 t₀ (liftRat f) := by
  intro u f
  have d : (x^2).totalDegree = 2 := by
    rw [powDegree x (MvPolynomial.X_ne_zero _)]; simp [x]
  have du : u.totalDegree = 2 := by
    unfold u
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by rw [d]; simp [y]),d]
  have du' : (u^2).totalDegree = 4 := by
    rw [powDegree u (nz (by omega)),du]
  have degree : f.totalDegree = 4 := by
    unfold f
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by rw [du']; simp [x]),du']
  have g : Generates x y 1 := by
    intro i
    fin_cases i
    · exact ⟨Polynomial.C Polynomial.X,by simp [x]⟩
    exact ⟨Polynomial.X,by simp [y]⟩
  have a : Generates x u 1 := by
    have H := genShear g (-(Polynomial.X^2))
    rw [map_neg,map_pow,baseX,sub_neg_eq_add] at H
    exact H
  have b : Generates u f 1 := by
    have H := genShear (genSwap a) (-(Polynomial.X^2))
    rw [map_neg,map_pow,baseX,sub_neg_eq_add] at H
    exact H
  have step : LastStep 0 t₀ f := by
    refine ⟨u,x,Polynomial.X^2,1,?_,?_,one_pos,by simp [f],by simp,Or.inr ?_⟩
    · intro c e; simp [e] at du
    · intro c e
      have h := congrArg MvPolynomial.totalDegree e
      simp [x] at h
    intro z hz
    obtain ⟨i,j,_,rfl⟩ := R27Sector66.Driver.wedgePoints z hz
    simp [x,u,y,integerEvaluation,evaluation]
    nlinarith [le_abs_self ((j:ℝ)+(i:ℝ)^2),Nat.cast_nonneg (α := ℝ) j]
  exact ⟨degree,Or.inr ⟨u,b⟩,step,fun arc => noLastStep (Real.arctan_pos.mpr one_pos) arc step⟩

theorem splitExample :
    SplitMarks R27Sector66.Driver.cubic ∧
    Multiplicative R27Sector66.Driver.cubic ∧
    ¬ArcPair 0 t₀ (liftRat R27Sector66.Driver.cubic) := by
  obtain ⟨_,m,_,n⟩ := R27Sector66.Driver.cubicTest
  refine ⟨?_,m,n _ _ (Real.arctan_pos.mpr one_pos)⟩
  obtain ⟨e,fix⟩ := m
  exact ⟨e.toRingHom,e.injective,fix,e.surjective _,e.surjective _⟩

theorem lineExample : OneMark x := by
  refine ⟨j x y,fun i => ?_⟩
  fin_cases i
  · change j x x ∈ _
    have e : scalar x (param x Polynomial.X) = j x x := by
      rw [commute,baseX]
    rw [← e]
    exact (Algebra.adjoin (E x) {j x y}).algebraMap_mem _
  exact Algebra.subset_adjoin (Set.mem_singleton _)

theorem typedLast (tails : Tails) : R27Composed67.Frozen.Last tails := last tails
theorem typedComposed (tails : Tails) (pay : GeometricInput tails) :
    R27Composed67.Frozen.ComposedRuling tails := composed tails pay
theorem typedGoal (tails : Tails) (pay : GeometricInput tails) :
    R27Composed67.Frozen.Goal tails :=
  ⟨typedLast tails,typedComposed tails pay⟩

theorem consume : R27Composed67.Frozen.Consumer := by
  intro tails goal transverse
  have h : Frontier tails := by
    intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res bad neg
    refine ⟨?_,goal.1 s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg⟩
    by_cases comp : Composed z.fixed
    · exact goal.2 s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg comp
    exact transverse s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg comp
  exact ⟨h,fun tv => R27Real66.finalApplication tv tails (sectorFromFrontier tails h)⟩

theorem selected : R27Composed67.Frozen.SelectedConsumer :=
  fun goal transverse => (consume tails67 goal transverse).2

theorem strongest (tv : TVSpec) (trans : R27Composed67.Frozen.Transverse tails67)
    (pay : GeometricInput tails67) (planes : R27Real66.Residual tails67) :
    PolynomialValues.Statement :=
  selected (typedGoal tails67 pay) trans tv planes

theorem original (tv : TVSpec) (trans : R27Composed67.Frozen.Transverse tails67)
    (pay : GeometricInput tails67) (planes : R27Real66.Residual tails67) :
    PolynomialValues.Statement := finalApplication tv trans pay planes

end R27Composed67.Driver
end
