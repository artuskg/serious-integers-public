import R31FanData67
import R31Shift66
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Fan67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65 R31Faces66
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace

def testQ : Request := ((movingQ 1).1,[],1,([],[]),0)
def middle : List Words := [[],[0]]
def LegalTest : Prop := Legal testQ middle ∧
  columns testQ middle = [[],[0],[0],[0,0]] ∧
  Data testQ {0} middle ∧ ¬ Data testQ ∅ middle ∧
  ¬ Legal testQ [[1]]

def SeedTest (d : Datum) (bad : Prop) : Prop :=
  live d = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 d →
    Required f (seedState d k) ∧ Away (seedState d k) ∧
    ∀ req : Required f (seedState d k), Realized req ∧ (Bad req ↔ bad)

def NearMiss : Prop := SeedTest offGrid True ∧ Miss
def Tests : Prop := LegalTest ∧ SeedTest fixed False ∧ SeedTest zeroD False ∧ NearMiss

def FinalConsumer : Prop := Produce → UseFan ∧ Tests

#check Produce
#check LegalTest
#check NearMiss
#check FinalConsumer
#check (Produce → UseFan ∧ Tests)
#check R31Shift66.application
#check R31Faces66.terminate
#check R31Faces66.normalized
#check R31Faces66.menu
#print Data
#print Sparse
#print Regular
#print Produce
#print Realized
#print Clearing
#print UseFan
#print FinalConsumer

end R31Fan67
end
