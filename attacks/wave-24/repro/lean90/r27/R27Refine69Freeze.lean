import R27Model68Driver
import R27Step66
noncomputable section
namespace R27Refine69.Lock
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Lists67 R27Model68 EndCharts64
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

def Target : Prop := ∀ tails : R27Canonical64.Tails,
  OnChoice tails (fun Y => SimultaneousAt Y → Each Y)
def Direct : Prop := ∀ tails : R27Canonical64.Tails, OnChoice tails (@Each)
def Branches : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f), Each Y →
  ∀ (_ : Y.big) (G : Lattice), Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ),
    |k| = 1 → elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    (OrbitList (axesList f A B) → Supply Y (axesList f A B)) ∧
    ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
      Coefficients D → OrbitList (productList f A B D) → Supply Y (productList f A B D)
def Consumer : Prop := ∀ tails : R27Canonical64.Tails,
  OnChoice tails (fun Y => SimultaneousAt Y → Each Y) → Scalar.Selected tails
def Application : Prop := ∀ (_ : TVSpec) (_ : R27Sector66.Frontier R27Lists67.tails67)
    (_ : R27Lists67.Escape R27Lists67.tails67),
    OnChoice R27Lists67.tails67 (fun Y => SimultaneousAt Y → Each Y) → PolynomialValues.Statement

def Legal : Prop :=
  (∀ i, Chart.C.Pencil (axesList Chart.sumSq Chart.X₁ Chart.X₀ i ∘ Chart.g)) ∧
  (∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
    ∀ i, Chart.C.Pencil (productList Chart.sumSq Chart.X₁ Chart.X₀ D i ∘ Chart.g)) ∧
  ∀ c : ℕ, ∀ z₀ : Plane, ∃ᶠ t in 𝓝 ((0,(c:ℝ)) : XY), Chart.edge.ok t ∧
    (∃ z : Plane, z ≠ z₀ ∧ Chart.g t = Area58.start.p z) ∧
      volume Chart.edge (fun u => (fderiv ℝ Chart.g u).det) t * t.1 = -1

def Near : Prop :=
  (∀ (R : Type) [CommRing R] (u : R), ¬ IsUnit u →
    ¬ ∃ v : R, IsUnit v ∧ v * u^(2-1:ℕ) = u^(2-2:ℕ)) ∧
  (∃ c : ℝ, Irrational c ∧ c^2 = 2 ∧ c ≠ -c ∧
    ¬ Chart.C.Pencil (fun t => (t.2 + c) / t.1 - c * t.1⁻¹))

def Point : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  AlgebraicGeometry.IsIntegral Y.G.Y → ∀ p : Y.G.X, IsClosed ({p} : Set Y.G.X) →
  p ∉ Set.range Y.G.base.ι →
    ∃ M : Joint Y.G (vanishing {p}), Smooth (M.a ≫ Y.G.π) ∧
      HasSimpleNormalCrossings (M.boundary f Y.r) ∧
      M.boundary f Y.r = ((Seat59.divisor Y.G.base f Y.r).comap M.a).radical

def Finite : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f)
    {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)
    (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    (pres : M.Present (Joint.log Y M)),
    Pull.FinitePowers (Joint.surfaceBase Y M sm nc pres)

set_option pp.universes true
set_option pp.proofs true
#check (@R27Model68.Driver.viaGraph : Consumer)
#check (@R27Model68.Driver.composed : Application)
#print OnChoice
#print Each
#print Supply
#print SimultaneousAt
#print Germs
#print GermAt
#print Ranks
#print Scalar.Selected
#check Target
#print Target
#print axioms Target
#check Direct
#print Direct
#print axioms Direct
#check Branches
#print Branches
#print axioms Branches
#check Consumer
#print Consumer
#print axioms Consumer
#check Application
#print Application
#print axioms Application
#check Legal
#print Legal
#print axioms Legal
#check Near
#print Near
#print axioms Near
#check Point
#print Point
#print axioms Point
#check Finite
#print Finite
#print axioms Finite
end R27Refine69.Lock
end
