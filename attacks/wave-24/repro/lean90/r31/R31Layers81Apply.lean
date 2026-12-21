import R31Layers81

/-! Two-layer requests at the original observation and the exact residual guard. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Layers81.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69 R31Seven70
open R31Repair67 (Sq)
open R31Supply72.Apply (Pivots)
open R31Newton67 (Lat axis chi)
open R31Pivots76 (Collision Simple AllCollide PresentedCusp IsSeed)
open scoped Classical
variable {K k : Type} [Field K] [Field k] {α : K} {q : Request} {σ : K →+* ℂ}

/-- A single qualified presentation already contradicts the universal obstruction. -/
theorem excludes [CharZero K] (hd : dimQ q = 3) (data : Presented α q) :
    ¬ AllCollide α q := by
  obtain ⟨D,eq,ok⟩ := data
  intro h
  exact D.noCollision ok (h 3 hd 0 D.b D.hb _ D.ig D.G D.coef D.coefficients
    D.nonnegative (eq.trans D.identity))

theorem pivots [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hd : dimQ q = 3) (fit : Fits (dimQ q) (graphP q)) (data : Presented α q) :
    Pivots α q [1] :=
  Freeze.pivot target hc hd fit data

theorem request [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c) (data : Presented α q) :
    Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q :=
  Freeze.consumer target hi hd miss data

theorem certifiedRequest [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c)
    (D : Layers K) (eq : readP α (graphP q) = D.graph) (cert : D.Certificate) :
    Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q :=
  request hi hd miss ⟨D,eq,D.certified cert⟩

/-- For every common nonzero shift. The presentation itself comes from support. -/
theorem originalRequest [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c)
    (a b : K) (n : ℕ) (P Q : Polynomial K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : 0 < n) (hp : P.eval 0 ≠ 0) (hq : Q.eval 0 ≠ 0)
    (cop : IsCoprime P Q) (sp : Squarefree P) (sq : Squarefree Q)
    (eq : readP α (graphP q) = originalGraph a n P Q) :
    Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q := by
  obtain ⟨D,_,_,_,_,_,graph,cert⟩ := original a b n P Q ha hb hn hp hq cop sp sq
  exact certifiedRequest hi hd miss D (eq.trans graph.symm) cert

theorem residual : Remaining ↔ R31Pivots76.Apply.Remaining := Freeze.adapter target

theorem exactGuard : Remaining ↔ Guarded @Pivots :=
  residual.trans R31Pivots76.Apply.iffOriginal

theorem supplyIff : Remaining ↔ Guarded @R31Incidence71.Supply :=
  residual.trans R31Pivots76.Apply.supplyIff

theorem application (rest : Remaining) : Guarded @R31Incidence71.Supply ∧
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  R31Pivots76.Apply.application (residual.mp rest)

/-- The other inputs are wholly independent of the two-layer calculation. -/
theorem endpoint (roots : R31Image68.OnRoots @R31Roots72.Apply.Remaining)
    (children : R31Children72.Residual) (rest : Remaining)
    (frames : R31Frames72.Construction) (spec : solveSpec) : R31Pivots76.Apply.Endpoint :=
  R31Pivots76.Apply.direct roots children (residual.mp rest) frames spec

end R31Layers81.Apply
end
