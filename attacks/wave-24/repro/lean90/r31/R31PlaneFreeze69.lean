import R31RowsData69
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Plane69Private
open R31Rows69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion Singular)
open R31Centres67
open R31Repair67 (Sq)
open R31Plane68
open R31Faces66 (Star Edge gap)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
variable {K F R : Type} [Field K] [Field F] [CommRing R] {α : K} {σ : K →+* ℂ}
  {q : Request} {a : State} {f : Solver} {H G : Rows K q}

def Objective : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

def Cover : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] (c : Bool) (h x y s t : A),
    (IsUnit h ∨ IsUnit x ∨ IsUnit y) → (IsUnit s ∨ IsUnit t) → PatchOK c h x y s t
def PointCharts : Prop :=
  ∀ {A : Type} [CommRing A] (c : Bool) (d : ℕ) (x y t e : A),
    e ∈ [t,centreU c x,y-1,x*y*t] → e ∣ t → e ∣ centreU c x → e ∣ y-1 →
      rowIdeal c d 1 x y 1 t = Ideal.span {e}
def SplitCentre : Prop :=
  ∀ {A : Type} [CommRing A] (i x y t : A), i^2+1 = 0 → IsUnit (2*i) →
    pointIdeal true 1 x y t =
      Ideal.span ({t,x-i,y-1} : Set A) * Ideal.span ({t,x+i,y-1} : Set A)
def NoChart : Prop :=
  ∀ {L E : Type} [Field L] [Field E] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → ∀ W : Rows L u, ∀ τ : RingP L →+* E,
    RingHom.ker τ = ideal β [torusEq u] →
    ∀ v : Pivot, v.1 < W.length → v.2 < dimQ u+1 →
      τ (R31Repair67.entryAt (W.map inc) (dimQ u) (slot u v)) = 0 →
      ∀ I, ImageIdeal β u W v I → (1 : RingP L) ∈ I
def Stress : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → dimQ u = 3 → ∀ c, readP β (graphP u) = cuspPoly L c →
      Prepared β u c ∧
      (FinishWith β u (pointRows L u c) →
        Tower β u (pointRows L u c) ∧ ProjectiveData β u ∧ Simultaneous β u ∧ LocalProblem β u)
def LocalLaw : Prop :=
  ∀ c d, Factor c d ∧ Resolution c d (initialTable c d) Root
def Legal : Prop :=
  ∃ d : Datum, live d = true ∧ 0 < period56 d ∧
    let a := seedState d 0
    Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
      ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ ¬ Sq req ∧ ¬ SmallBox req
def Near : Prop := R31Plane68.LegalCase
def Arcs : Prop :=
  ∀ c : Bool, ∀ n : ℕ, ∀ h : ℚ,
    let d := n+3
    let l := if c then n+1 else n+2
    let norm := fun j : ℕ => [1,h^l * up c h (h^(j+2)),h^(n+2)*(1-h),h^j]
    let proj := fun j : ℕ => [h^d,h^(n+2)*h^(j+2),h^(n+2),1]
    (∀ j : ℕ, sections c d h (h^(j+2)) 1 1 1 = (norm j).map (fun a => h^2*a)) ∧
    (h = 0 → norm 0 = [1,0,0,1] ∧ norm 1 = [1,0,0,0] ∧ norm 0 ≠ norm 1 ∧
      proj 0 = [0,0,0,1] ∧ proj 1 = proj 0)
def Control : Prop := Legal ∧ Near ∧ Arcs
def Schedule : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → dimQ u = 3 → Missing β u → Surface β u
def Interface : Prop := Need → SurfaceInput ∧ Objective
def Application : Prop := Objective → SplitFallback → HighRoots → HighChildren → solveSpec →
  R31ShiftFreeze66.Full ∧ SkolemPositivity.Statement
def Final : Prop := Need → SplitFallback → HighRoots → HighChildren → solveSpec →
  R31ShiftFreeze66.Full ∧ SkolemPositivity.Statement
#check (R31Plane68.planeIff : Objective ↔ PlaneFallback)
#check (R31Plane68.fromSurface : SurfaceInput → PlaneFallback)
#check (R31Centres67.towerLaw : TowerLaw)
#check (R31Plane68.strongest : Objective → SplitFallback → Criterion → HighRoots →
  HighChildren → solveSpec → R31ShiftFreeze66.Full)
#check (R31NewtonJoin68.newton : R31Faces66.NewtonStep)
#check R31Plane68.terminal
#check R31Plane68.cutTest
#check R31Plane68.quadraticOrbit
#check R31Image68.denseKernel
#check R31Image68.fibres
#check R31Faces66.dropPeak
set_option pp.universes true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#print Objective
#print R31Plane68.Outside
#print R31Plane68.SurfaceInput
#print R31Plane68.Initial
#print R31Plane68.Successors
#print R31Plane68.Pairs
#print R31Plane68.Fibres
#print R31Centres67.Actual
#print R31Centres67.Extend
#print R31Plane68.pointRows
#print R31Plane68.after
#print R31Rows69.FrameLaw
#print R31Rows69.Factor
#print R31Rows69.Leaf
#print R31Rows69.Resolution
#print R31Rows69.Prepared
#print R31Rows69.OrderedCharts
#print R31Rows69.Missing
#print R31Rows69.Need
#print Cover
#print PointCharts
#print SplitCentre
#print NoChart
#print Stress
#print LocalLaw
#print Legal
#print Near
#print Arcs
#print Control
#print Schedule
#print Interface
#print Application
#print Final
#print R31ShiftFreeze66.Full
#print R31Centres67.SplitFallback
#print R31Centres67.HighRoots
#print R31Centres67.HighChildren
#print solveSpec
end R31Plane69Private
end
