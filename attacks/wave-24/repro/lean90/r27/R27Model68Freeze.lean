import R27Lists67BaseChange
noncomputable section
namespace R27Model68
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54 R27Lists67
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

namespace Interface
def Goal : Prop := ∀ tails : R27Canonical64.Tails, Scalar.Selected tails
def AtLevel : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f), Scalar.Build Y →
  ∀ (h : Y.big) (G : Lattice), Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ),
    |k| = 1 → elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) →
    (OrbitList (axesList f A B) → Scalar.ModelAt Y h (Y.strip h) (axesList f A B)) ∧
    ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
      Coefficients D → OrbitList (productList f A B D) →
        Scalar.ModelAt Y h (Y.strip h) (productList f A B D)
def Consumer : Prop := ∀ (_ : TVSpec) (tails : R27Canonical64.Tails),
  R27Sector66.Frontier tails → R27Lists67.Escape tails → Scalar.Selected tails →
    PolynomialValues.Statement

/-- Actual identity arm on any big fixed surface. -/
def Near : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f) (h : Y.big),
  ∃ G : Lattice, Area58.reach G ∧ ∃ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 ∧
    elementary (fun x => (plain A x,plain B x)) k ∧
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) ∧
    OrbitList (axesList f A B) ∧
    ¬ Scalar.Patches (Y := Y) (Y.strip h) (𝟙 Y.G.X) (axesList f A B)

/-- At s=0 the two rays now land at distinct finite coordinates.
The local control is independent of the global arithmetic guards. -/
def Legal : Prop :=
  let I : Axes := ⟨true,false⟩
  let g : XY → XY := turn ∘ id
  let X : BinaryPolynomial := MvPolynomial.X 0
  let Y : BinaryPolynomial := MvPolynomial.X 1
  let f := X^2 + Y^2
  ∃ C : R27Lists67.Parameters I 0, C.Route g ∧
    (∀ i, C.Pencil (axesList f Y X i ∘ g)) ∧
    (∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c →
      IsAlgebraic ℚ D.c' → ∀ i, C.Pencil (productList f Y X D i ∘ g)) ∧
    (∃ J, Word I 0 g J ∧ Sound I 0 g J) ∧
    ∀ t : XY, I.ok t → volume I (fun u => (fderiv ℝ g u).det) t * t.1 = -1

/-- The simultaneous centre on the projective plane. Constants have no base locus. -/
def ideal (Q : BinaryPolynomial) : Origin62.model.X.IdealSheafData :=
  if h : 0 < Q.totalDegree then (Origin62.projective61 Q h).1.Z else ⊤

def First : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  Squarefree (f - (Y.r : BinaryPolynomial)) → Y.big → AlgebraicGeometry.IsIntegral Y.G.Y →
  ∀ ρ : Y.G.X ⟶ Origin62.model.X, Y.G.base.ι ≫ ρ = Origin62.model.base.ι →
  ∀ A B : BinaryPolynomial, let I := ((ideal A * ideal B) * ideal f).comap ρ
    ∃ (S T : Scheme.{0}) (a : S ⟶ Y.G.X) (p : T ⟶ Y.G.Y)
      (j : S ⟶ T) (w : sp BinaryPolynomial ⟶ S) (v : sp (Seat58.OpenPlane Y.G.B) ⟶ T),
      IsProper a ∧ IsProper p ∧ Blowup60.Blows I a ∧ Blowup60.Blows (I.map Y.G.j) p ∧
      IsPullback j a p Y.G.j ∧ IsPullback (𝟙 _) w Y.G.base.ι a ∧ IsPullback (𝟙 _) v Y.G.u p ∧
      IsOpenImmersion w ∧ IsOpenImmersion v ∧ AlgebraicGeometry.IsIntegral S ∧
      AlgebraicGeometry.IsIntegral T ∧ topologicalKrullDim S = 2 ∧
      w ≫ a = Y.G.base.ι ∧ spMap (Seat58.genericPlane Y.G.pos) ≫ v = w ≫ j ∧
      ∀ Q ∈ [A,B,f], ∀ z : S, ∃ e : O z, e ≠ 0 ∧
        idealAt ((ideal Q).comap (a ≫ ρ)) z = Ideal.span {e}

set_option pp.universes true
set_option pp.proofs true
#check Scalar.Selected
#print Scalar.Selected
#print Scalar.Build
#print Scalar.ModelAt
#print Scalar.Patches
#print Scalar.PatchAt
#print Goal
#print AtLevel
#print Consumer
#print Legal
#print Near
#print First
#check (@Scalar.applyAt : Consumer)
#check Scalar.residualOf
end Interface
end R27Model68
end
