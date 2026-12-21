import R27Refine69Driver
noncomputable section
namespace Germs70Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter R27Lists67 R27Model68
open R27Refine69
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

def Target (tails : R27Canonical64.Tails) : Prop :=
  OnChoice tails (@R27Refine69.Paths.Charts)

def Both {f : BinaryPolynomial} (Y : Seat59.Fixed f) : Prop :=
  ∀ (geom : Paths.Geometry Y) (s : Selected.Start Y) (h : SimultaneousAt Y) (_ : Y.big)
    (G : Area58.Lattice), Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (Selected.inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), Paths.ChartAt geom h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), Paths.ChartAt geom h.1 s (make _ o).choose

def AtSample {f A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}
    (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) : Prop :=
  let D := (geom.2 A B T U).choose
  let W := Selected.tuple (Travel.carry Y one s.1 s.2 D.path)
  ∀ big : Big D.X.G.π D.X.bundle, let X : Surface f := ⟨Travel.area D.X,big⟩
    let F := Seat59.comparison X W.W W.atlas W.metric
    ∀ (L : Boxes X) (v : InfinitePlace ground) (i : L.I) (q : (L.P i).R →+* ℂ),
      q ∈ (L.P i).K → supp ((spMap q ≫ (L.P i).i) ≫ D.a) ∉ R27Tail65.Affine.U Y.G.base.ι →
      (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (L.P i) v y z ∧ z ≠ z₀) →
      Graph.Local U.resolved D.g F (L.P i) v q

def Legal : Prop :=
  R27Refine69.Lock.Legal ∧
  Area58.reach Area58.start.swap ∧
  elementary (fun x => (plain Chart.X₁ x,plain Chart.X₀ x)) (-1) ∧
  OrbitList (axesList Chart.sumSq Chart.X₁ Chart.X₀) ∧
  Chart.C.Route (Prod.swap ∘ blow) ∧ Chart.edge.ok (1,0) ∧
  (∀ t : XY, volume Chart.edge (fun p => (fderiv ℝ (Prod.swap ∘ blow) p).det) t = -(t.1^2)) ∧
  level Chart.X₀ (0,1) = 0
def Near : Prop :=
  let a := volume Chart.edge (fun p => (fderiv ℝ (Prod.swap ∘ blow) p).det) (1,0)
  let b := volume Chart.edge (fun p => (fderiv ℝ blow p).det) (1,0)
  |a| = |b| ∧ a ≠ b ∧ ¬ (Axes.mk true true).ok (1,0) ∧
  ¬ Chart.C.Pencil (fun t => (t.2 + Real.sqrt 2) / t.1 - Real.sqrt 2 * t.1⁻¹)

def Reduce : Prop := ∀ tails : R27Canonical64.Tails, Target tails → OnChoice tails (@Selected.Work)
def Direct : Prop := ∀ tails : R27Canonical64.Tails, Target tails → OnChoice tails (@Each)
def Final : Prop := ∀ (_ : TVSpec) (_ : R27Sector66.Frontier R27Lists67.tails67)
    (_ : R27Lists67.Escape R27Lists67.tails67) (_ : Target R27Lists67.tails67), PolynomialValues.Statement

example (tails : R27Canonical64.Tails) : Target tails = OnChoice tails (@Both) := rfl
example : @AtSample = @Paths.ChartAt := rfl
example : Reduce := Paths.reduce
example : Direct := Paths.direct
example : Final := R27Refine69.Driver.finalDirect
#check @Paths.Charts
#check @Paths.ChartAt
#check @Selected.Samples
#check @Graph.Local
#check @Paths.reduce
#check @Paths.direct
#check @R27Refine69.Driver.finalDirect
end Germs70Freeze
end
