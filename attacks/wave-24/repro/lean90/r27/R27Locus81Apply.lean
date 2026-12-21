import R27Locus81

/-! Literal applications. Both versions preserve the full quantifier order of Grid. -/
noncomputable section
namespace R27Locus81Apply
open R27Locus81Freeze R27Locus81 TopologicalSpace Set
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 9500

theorem exactGrid (b : Bool) : TestGrid b ↔ R27Height77Freeze.Grid :=
  rival frozen b

theorem exactTV (b : Bool) : TestGrid b ↔ Row27.TVOne :=
  (exactGrid b).trans R27Height77.gridIff

theorem fromLocus : TestGrid false → PolynomialValues.Statement :=
  consumer frozen false

theorem fromSplit : TestGrid true → PolynomialValues.Statement :=
  consumer frozen true

section Abstract
variable {X P T : Type*} [TopologicalSpace X] [NoetherianSpace X]
  {S : Set X} {s : P → X} {E : T → P → ℝ}

/-- Each row may choose an additional exception independently. -/
theorem separateIff : Separate S s E ↔ ∀ t, row S s (E t) ≠ univ := by
  constructor
  · intro h t eq
    obtain ⟨Z,cl,pr,b⟩ := h t
    exact pr (eq_univ_of_univ_subset (eq.ge.trans (rowInside cl b)))
  · intro h t
    exact ⟨_,closedRow S s (E t),h t,offRow S s (E t)⟩

omit [NoetherianSpace X] in
theorem locusContains : S ∪ ⋃ t, row S s (E t) ⊆ locus S s E := subset_closure

theorem commonToSeparate (hp : locus S s E ≠ univ) : Separate S s E := by
  apply separateIff.mpr
  intro t eq
  apply hp
  exact eq_univ_of_univ_subset fun x _ =>
    locusContains (Or.inr (mem_iUnion.mpr ⟨t,eq.symm ▸ mem_univ x⟩))

variable [IrreducibleSpace X]

theorem compareIff (cl : IsClosed S) (hp : S ≠ univ) (c : Compared s E) :
    locus S s E ≠ univ ↔ Separate S s E :=
  ⟨commonToSeparate, fun h => comparison cl hp c (separateIff.mp h)⟩

theorem noAccumulation (cl : IsClosed S) (hp : S ≠ univ) (c : Compared s E) :
    ¬ Accumulation S s E := by
  intro h
  have noFull : ∀ t, row S s (E t) ≠ univ := by
    intro t eq
    have all : (univ : Set X) ∈ pieces (univ : Set X) := by
      let : IrreducibleSpace (univ : Set X) :=
        Subtype.irreducibleSpace (IrreducibleSpace.isIrreducible_univ X)
      refine ⟨univ, ?_, ?_⟩
      · rw [irreducibleComponents_eq_singleton]
        exact mem_singleton _
      · exact (image_univ.trans Subtype.range_coe)
    have mem : (univ : Set X) ∈ allPieces S s E :=
      mem_iUnion.mpr ⟨t, by rw [eq]; exact all⟩
    exact (h.1 _ mem).2.2.1 rfl
  apply comparison cl hp c noFull
  apply eq_univ_of_univ_subset
  refine h.2.1.ge.trans (closure_minimal ?_ isClosed_closure)
  rintro x ⟨U,hu,hx⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hu
  exact locusContains (Or.inr (mem_iUnion.mpr ⟨t,(pieceData (closedRow S s (E t)) ht).1 hx⟩))
end Abstract

section Literal
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  (π : X ⟶ sp K) [IsProper π] [IsIntegral X]
  (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π) (ε : ℝ)

/-- In dimension at most one, separate exceptions force the least locus to be
exactly the support, even if presentations are absent. -/
theorem curveLeast (d : topologicalKrullDim X ≤ 1)
    (a : Separate D.support (point π) (excess π D A M ε)) :
    Z₀ π D A M ε = (D.support : Set X) ∧
      ∀ t, BoundedOff (point π) (excess π D A M ε t) D.support := by
  let : NoetherianSpace X := noetherian π
  have b := curveRows (sameSupport π) d a
  have le := (leastIff (point π) (excess π D A M ε) D.support.isClosed Subset.rfl).mp b
  exact ⟨le.antisymm (result π D A M ε).2.2.1,b⟩

theorem curveTest (d : topologicalKrullDim X ≤ 1) :
    R27Height77Freeze.FormulaTest π D A M ε ↔
      (D.support : Set X) ≠ univ ∧ Separate D.support (point π) (excess π D A M ε) := by
  refine (result π D A M ε).2.2.2.2.2.trans ?_
  exact ⟨fun h => h.1 d, fun h => ⟨fun _ => h,fun hn => (hn d).elim⟩⟩

theorem denseCurveTest (d : topologicalKrullDim X ≤ 1) (t : Metrics π D A) :
    ¬ BoundedOff (point π) (excess π D A M ε t) D.support ↔
      ∀ k, closure (high D.support (point π) (excess π D A M ε t) k) = univ := by
  let : NoetherianSpace X := noetherian π
  exact (badCurve _ (sameSupport π) _ d).trans (rowFull _ _ _)

theorem withComparison (hp : (D.support : Set X) ≠ univ)
    (c : Compared (point π) (excess π D A M ε)) :
    R27Height77Freeze.FormulaTest π D A M ε ↔
      Separate D.support (point π) (excess π D A M ε) := by
  let : NoetherianSpace X := noetherian π
  exact (formulaIff π D A M ε).trans (compareIff D.support.isClosed hp c)
end Literal
end R27Locus81Apply
end
