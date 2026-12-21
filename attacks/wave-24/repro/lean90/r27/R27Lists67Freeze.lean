import R27Lists67Data
noncomputable section
namespace R27Lists67.Frozen
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin ringTopology
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
local instance : NumberField ground := ⟨⟩

def Goal : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  Squarefree (f - (Y.r:BinaryPolynomial)) → Needs Y

def OnPlane (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    AtOne z t (meet z t hd)

def ChartTarget : Prop :=
  ∀ {f : BinaryPolynomial} {s : Surface f} (F : LogFrame s) (T : Tests) (P : Piece s)
    (v : InfinitePlace ground) (q : P.R →+* ℂ), LocalChart F T P v q →
      BoundaryWord F start.p T P v q

def LocalTarget : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  Squarefree (f - (Y.r:BinaryPolynomial)) → Family Y → Needs Y

def crossing : Axes := ⟨true,true⟩
def planeMap := blow ∘ (turn ∘ (Prod.swap ∘ (blow ∘ id)))
def Legal : Prop :=
  (∃ C : Parameters crossing 0, C.Route planeMap ∧
    C.Pencil (fun t => (planeMap t).1 * (planeMap t).2)) ∧
  (∃ J, Word crossing 0 planeMap J ∧ Sound crossing 0 planeMap J) ∧
  Cleared crossing 0 (fun t => (planeMap t).1 * (planeMap t).2) ∧
  AxisUnit crossing 0 (fun t => (1 + t.1) * t.1 * t.2) ∧
  (∀ t, crossing.ok t → (planeMap t).1 * (planeMap t).2 * t.1 * t.2^2 = 1)

def Near : Prop :=
  (∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f) (s : Surface f),
    Squarefree (f - (Y.r:BinaryPolynomial)) → s.r ≠ Y.r → ¬ Above Y s) ∧
  (∀ {f : BinaryPolynomial} {U : Blowup60.Tower f} (z : Reached U) (t : Trace z.y)
    (m : Meeting z t) (h : (Meeting.A z t m).big),
    Squarefree (f - (z.fixed.r:BinaryPolynomial)) → ¬ Above z.fixed ((Meeting.A z t m).surface h))

def Consumer : Prop := ∀ (_ : TVSpec) (tails : Tails), R27Sector66.Frontier tails →
  Escape tails → Goal → PolynomialValues.Statement
def Conditional : Prop := ∀ (_ : TVSpec) (tails : Tails), R27Sector66.Frontier tails →
  Escape tails → Guarded tails → PolynomialValues.Statement
def Assemble : Prop := ∀ tails : Tails, R27Sector66.Frontier tails → Residual tails →
  TVSpec → PolynomialValues.Statement
def Split : Prop := ∀ tails : Tails, SectorPart tails true → SectorPart tails false →
  R27Sector66.Frontier tails

set_option pp.universes true
set_option pp.proofs true
#check Goal
#print Goal
#print OnPlane
#print ChartTarget
#print LocalTarget
#print Legal
#print Near
#print Consumer
#print Conditional
#print Assemble
#print Split
#print Geometry
#print Family
#print GeometryAt
#print RealCharts
#print LocalChart
#print Chosen
#print Escape
#print Guarded
#print SectorPart
#check R27Canonical64.Tails
#check R27Real66.finishOne
#check R27Real66.finalPlanes
#check R27Sector66.sectorFromFrontier
end R27Lists67.Frozen
end
