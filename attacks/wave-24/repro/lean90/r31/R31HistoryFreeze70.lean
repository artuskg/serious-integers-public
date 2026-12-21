import R31GraphData70
import R31ModelTests69
import R31ModelApply69
import R31Rows69
import R31Tail69
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Histories70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69

namespace Freeze
def Literal : Prop :=
  R31Image68.Freeze.RootsLiteral @AtModification ∧
  R31Image68.Freeze.ChildrenLiteral @AtModification
def LegalCase : Prop := R31Model69.Legal ∧ R31Image68.Escapes ∧
  ∀ d : ℕ, 0 < d → ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (σ : K →+* ℂ) (α : K) (q : Request), Isolates (fieldQ q) (σ α) ∧
      dimQ q = d ∧ readP α q.2.2.2.1.1 = 0 ∧ Resolved α q ∧ Modification α q
def NearMiss : Prop := R31Model69.Near ∧ R31Model69.Tests.splitTest
def Result70 : Prop := SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full
def Consumer : Prop := Joint → R31Rows69.Need → R31Tail69.Supply → solveSpec → Result70
def Strong : Prop := OnRoots @AtResolution → OnChildren @AtResolution →
  R31Rows69.Need → R31Tail69.Supply → solveSpec → Result70
def Target70 : Prop := Geometry ∧ Histories ∧ CoordinateFamily ∧ LegalCase ∧ NearMiss

theorem consume (target : OnRoots @AtModification ∧ OnChildren @AtModification)
    (need : R31Rows69.Need) (supply : R31Tail69.Supply) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Model69.Apply.combined target.1 target.2 (R31Rows69.assemble need).2
    (R31Tail69.remaining supply) spec

#check (consume : Consumer)
#check (fun h : Joint => (h : Literal))
#check (fun h : Literal => (h : Joint))
#check (fun h : Histories => (h :
  R31Image68.Freeze.RootsLiteral @AtResolution →
  R31Image68.Freeze.ChildrenLiteral @AtResolution → Literal))
#check (fun p : Target70 => (fun r c => consume (p.2.1 r c) : Strong))
#check (R31Model69.Tests.legal : R31Model69.Legal)
#check (R31Model69.Tests.near : R31Model69.Near)
#check (R31Model69.Tests.noDescent : R31Model69.Tests.splitTest)
#check (R31Image68.Control.escapes : R31Image68.Escapes)
#check (R31Model69.Apply.combined : R31Model69.Final)
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @R31Image68.Freeze.RootsLiteral
#print R31Image68.Freeze.RootsLiteral
#print axioms R31Image68.Freeze.RootsLiteral
#check @R31Image68.Freeze.ChildrenLiteral
#print R31Image68.Freeze.ChildrenLiteral
#print axioms R31Image68.Freeze.ChildrenLiteral
#check @R31Image68.OnRoots
#print R31Image68.OnRoots
#print axioms R31Image68.OnRoots
#check @R31Image68.OnChildren
#print R31Image68.OnChildren
#print axioms R31Image68.OnChildren
#check @R31Model69.Modification
#print R31Model69.Modification
#print axioms R31Model69.Modification
#check @R31Model69.AtModification
#print R31Model69.AtModification
#print axioms R31Model69.AtModification
#check @R31Model69.Strict
#print R31Model69.Strict
#print axioms R31Model69.Strict
#check @R31Model69.Branches
#print R31Model69.Branches
#print axioms R31Model69.Branches
#check @R31Model69.RegularTuple
#print R31Model69.RegularTuple
#print axioms R31Model69.RegularTuple
#check @R31Model69.PairChart
#print R31Model69.PairChart
#print axioms R31Model69.PairChart
#check @R31Rows69.Need
#print R31Rows69.Need
#print axioms R31Rows69.Need
#check @R31Tail69.Supply
#print R31Tail69.Supply
#print axioms R31Tail69.Supply
#check @OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print axioms OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#check @SkolemPositivity.Statement
#print SkolemPositivity.Statement
#print axioms SkolemPositivity.Statement
#check @R31ShiftFreeze66.Full
#print R31ShiftFreeze66.Full
#print axioms R31ShiftFreeze66.Full
#check @Parameters
#print Parameters
#print axioms Parameters
#check @PrimeHere
#print PrimeHere
#print axioms PrimeHere
#check @Crosses
#print Crosses
#print axioms Crosses
#check @support
#print support
#print axioms support
#check @pairMap
#print pairMap
#print axioms pairMap
#check @ChartTest
#print ChartTest
#print axioms ChartTest
#check @Cover
#print Cover
#print axioms Cover
#check @Resolved
#print Resolved
#print axioms Resolved
#check @AtResolution
#print AtResolution
#print axioms AtResolution
#check @Geometry
#print Geometry
#print axioms Geometry
#check @CoordinateFamily
#print CoordinateFamily
#print axioms CoordinateFamily
#check @Joint
#print Joint
#print axioms Joint
#check @Histories
#print Histories
#print axioms Histories
#check @Literal
#print Literal
#print axioms Literal
#check @LegalCase
#print LegalCase
#print axioms LegalCase
#check @NearMiss
#print NearMiss
#print axioms NearMiss
#check @Target70
#print Target70
#print axioms Target70
#check @Result70
#print Result70
#print axioms Result70
#check @Consumer
#print Consumer
#print axioms Consumer
#check @Strong
#print Strong
#print axioms Strong
#check @consume
#print consume
#print axioms consume
end Freeze
end R31Histories70
end
