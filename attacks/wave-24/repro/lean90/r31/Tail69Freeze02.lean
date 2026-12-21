import R31ArrangementControls68
import R31ImageControl68
import R31Apply68
import R31Plane68
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Tail69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67 R31Arrangement68

namespace Freeze69

def Target : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∃ L S, splitList r.α (ask a) L ∧ Schedule (dimQ (ask a)-1) L S ∧
        Tail r.α (ask a) (grow (ask a) (startRows (ask a) L) (S.map (packet (ask a))))

def SimultaneousGoal : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∃ L S, splitList r.α (ask a) L ∧ Schedule (dimQ (ask a)-1) L S ∧
        let W := grow (ask a) (startRows (ask a) L) (S.map (packet (ask a)))
        ∃ B : List (Rows r.K (ask a)), (∀ G ∈ B, PowerRow (ask a) G) ∧
          OnImages r.α (ask a) (grow (ask a) W B)

/-- A repeated affine hyperplane meets the coordinate boundary in dimension three.
    Both charts retain the correct order of the graph. -/
def Legal : Prop :=
  let p : RingP ℚ := X 0 - 1
  let y : RingP ℚ := X 1
  marked 3 [p,p,p] [y,p] ∧
    (∀ e w : ℚ, e*w + ((1+e)-1)^3 = e*(w + e^2)) ∧
    (∀ e w : ℚ, e + ((1+e*w)-1)^3 = e*(1 + e^2*w^3)) ∧
    (∃ x t : ℚ, x ≠ 0 ∧ t ≠ 0 ∧ t + (x-1)^3 = 0)

/-- A raw exceptional multiple may vanish while the relation is a unit.
    An identically zero generator has no proper joined chart. -/
def Near : Prop :=
  (∃ e x y w : ℚ, e = 0 ∧ e^3 * (x*w-y) = 0 ∧ x*w-y ≠ 0) ∧
  (∀ {K : Type} [Field K] (α : K) (q : R31Query57.Request)
    (H : Rows K q) (a j : ℕ), a < H.length → j < dimQ q+1 →
    ∀ J, ImageIdeal α q (tensorRows q H [1,0]) (joined 2 (a,j) 1) J → J = ⊤)

def EndType : Prop :=
  R31Plane68.Outside → HighRoots → HighChildren → solveSpec →
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

theorem consume (h : Target) : Strong ∧ SplitFallback ∧ EndType :=
  let m := ofTail h
  ⟨m.1,m.2,fun outside roots children hs =>
    let r := finalUse m.2 (R31Plane68.planeIff.mp outside)
      (R31Faces66.criterion R31NewtonJoin68.newton) roots children hs
    ⟨r.1.2.2.2,r⟩⟩

set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 20000000

#check (consume : Remaining → Strong ∧ SplitFallback ∧ EndType)
#check (ofTail : Target → Strong ∧ SplitFallback)
#check (prefixLaw : PrefixLaw)
#check tailIff
#check atStep
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check (R31Image68.fibres : R31Image68.Fibres)
#check R31Repair67.conormal
#print Target
#print Remaining
#print SimultaneousGoal
#print PrefixLaw
#print Tail
#print R31Centres67.Extend
#print R31Centres67.Move
#print Correction
#print OnImages
#print LocalData
#print SplitFallback
#print Legal
#print Near
#print EndType
#print consume
#print axioms consume
#print R31Plane68.Outside
#print HighRoots
#print HighChildren
#print solveSpec
#print R31ShiftFreeze66.Full
end Freeze69
end R31Tail69
end
