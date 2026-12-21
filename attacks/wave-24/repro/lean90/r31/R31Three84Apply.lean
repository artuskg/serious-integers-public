import R31Three84

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
noncomputable section
namespace R31Three84.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Centres67 R31Plane68 R31Rows69 R31Seven70
open R31Supply72.Apply (Pivots)
variable {K : Type} [Field K] {α : K} {q : Request} {σ : K →+* ℂ}

theorem applied : Consumer := Freeze.consumer answer

theorem notAll [CharZero K] (hd : dimQ q = 3) (pres : PresentedThree α q) :
    ¬ R31Pivots76.AllCollide α q := by
  obtain ⟨D,sep,tests,eq⟩ := pres
  obtain ⟨nz,nn,id⟩ := D.encoding
  exact fun ac => D.exclude sep tests (ac 3 hd 0 D.b D.hb _ D.g D.G D.coeff nz nn (eq.trans id))

theorem pivots [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (pres : PresentedThree α q) : Pivots α q [1] :=
  applied.1 hc hd fit pres

theorem widths [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c) (pres : PresentedThree α q) :
    Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q :=
  applied.2.1 hi hd miss pres

theorem remainingIff : Remaining ↔ R31Pivots76.Apply.Remaining := applied.2.2.1
theorem globalIff : Remaining ↔ Guarded @Pivots := applied.2.2.2.1
theorem supplyIff : Remaining ↔ Guarded @R31Incidence71.Supply := applied.2.2.2.2.1
theorem endpoint (rest : Remaining) : Guarded @R31Incidence71.Supply ∧ Guarded @Incidence ∧
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside := applied.2.2.2.2.2 rest

end R31Three84.Apply
