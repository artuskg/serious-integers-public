import R27Lists67
import R27Lists67Freeze
noncomputable section
namespace R27Lists67.ScalarFrozen
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
local instance : NumberField ground := ⟨⟩

/-- A scalar-extended regular function, expressed by a finite sum of pure
tensors. No assertion of injectivity of this presentation is needed. -/
def read {R : Type} [CommRing R] (l : List (ℂ × R)) (y : R →+* ℂ) :=
  (l.map (fun p => p.1 * y p.2)).sum

variable {f : BinaryPolynomial} {s : Surface f}
def PatchAt (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (C : Parameters I w) (g : XY → XY)
    (u : (P.R →+* ℂ) → XY) (K : Set (P.R →+* ℂ)) (a b : List (ℂ × P.R)),
    C.Route g ∧ (∀ i, C.Pencil (T i ∘ g)) ∧
    IsCompact K ∧ K ∈ 𝓝 q ∧ ContinuousOn u K ∧ u q = w ∧
    (∀ y ∈ K, RealPoint y → u y = w → y = q) ∧ read b q ≠ 0 ∧
    ∀ᶠ y in 𝓝 q, RealPoint y → ∀ z, Over P v y z →
      I.ok (u y) ∧ g (u y) = start.p z ∧
      ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * read b y =
        (volume I (fun t => (fderiv ℝ g t).det) (u y) : ℂ) * read a y * frameValue F P y

def Patches {Y : Seat59.Fixed f} (F : LogFrame s) (a : s.X ⟶ Y.G.X) (T : Tests) : Prop :=
  ∀ (A : Boxes s) (v : InfinitePlace ground) (i : A.I) (q : (A.P i).R →+* ℂ),
    q ∈ (A.P i).K → supp ((spMap q ≫ (A.P i).i) ≫ a) ∉ R27Tail65.Affine.U Y.G.base.ι →
    (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P i) v y z ∧ z ≠ z₀) →
    RealPoint q → PatchAt F T (A.P i) v q

/-- Old surface first. On a refinement choose the integral model before
all places and boxes. The level is unchanged. -/
def ModelAt (Y : Seat59.Fixed f) (h : Y.big) (F : LogFrame (Y.surface h)) (T : Tests) : Prop :=
  Patches (Y := Y) F (𝟙 Y.G.X) T ∨
  ∃ (X : Area58.Base f) (a : X.X ⟶ Y.G.X), X.r = Y.r ∧ X.ι ≫ a = Y.G.base.ι ∧
    a ≫ Y.G.π = X.π ∧ Extends Y X ∧
    ∃ (m : Model X.π (logCanonicalBundle X.π X.Δ))
      (b : StalkCoordinates (logCanonicalBundle X.π X.Δ))
      (W : Seat59.Whole m X.ι) (D : Seat58.Atlas m b) (H : Hermitian X.π b),
      ∀ B : Big X.π (logCanonicalBundle X.π X.Δ),
        Patches (Y := Y) (Seat59.comparison ⟨X,B⟩ W D H) a T

/-- A single frame at the selected level suffices. The finite invariant
polynomial families are supplied to the constructor, not owed by it. -/
def Build (Y : Seat59.Fixed f) : Prop :=
  ∀ (h : Y.big), let F := Y.strip h
    ∀ G : Lattice, Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) →
    (OrbitList (axesList f A B) → ModelAt Y h F (axesList f A B)) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
      Coefficients D → OrbitList (productList f A B D) → ModelAt Y h F (productList f A B D)

def Selected (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    let Y := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t (meet z t hd)
    Squarefree (f - (Y.r:BinaryPolynomial)) → Build Y

def Chart : Prop :=
  ∀ {f : BinaryPolynomial} {s : Surface f} (F : LogFrame s) (T : Tests) (P : Piece s)
    (v : InfinitePlace ground) (q : P.R →+* ℂ), PatchAt F T P v q →
      BoundaryWord F start.p T P v q
def LocalGoal : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  Squarefree (f - (Y.r:BinaryPolynomial)) → Build Y → Needs Y
def Consumer : Prop := ∀ (_ : TVSpec) (tails : Tails), R27Sector66.Frontier tails →
  Escape tails → Selected tails → PolynomialValues.Statement
def Legal : Prop := ∀ {R : Type} [CommRing R] (q : R →+* ℂ) (c : ℂ) (a : R),
  read [(c,a)] q = c * q a
def Near : Prop := R27Lists67.Frozen.Near
def Pointwise : Prop := ∀ tails : Tails, Selected tails → R27Lists67.Frozen.OnPlane tails
set_option pp.universes true
set_option pp.proofs true
#print Chart
#print LocalGoal
#print Consumer
#print Legal
#print Near
#print Pointwise
#print Build
#print PatchAt
#print Selected
end R27Lists67.ScalarFrozen
end
