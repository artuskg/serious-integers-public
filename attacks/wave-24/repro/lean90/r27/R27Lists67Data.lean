import R27Real66
import R27Sector66Places
import R27Initial66
import R27Step66

/-! Data before applying the word calculus. A single local ring, centre,
parameter pair and plane map serve the whole list. -/
noncomputable section
namespace R27Lists67
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
local instance : NumberField ground := ⟨⟩

/-- Only the multiplicative germs of regular functions are needed. Evaluation
is local, so the neighbourhood in the product law can depend on both factors. -/
structure Parameters (I : Axes) (w : XY) where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  x : R
  y : R
  px : IsUnit x ∨ Prime x
  py : IsUnit y ∨ Prime y
  val : R → XY → ℝ
  cont : ∀ a, ContinuousAt (val a) w
  one : ∀ᶠ t in 𝓝 w, val 1 t = 1
  mul : ∀ a b, ∀ᶠ t in 𝓝 w, val (a*b) t = val a t * val b t
  left : ∀ᶠ t in 𝓝 w, val x t = (I.a t).1
  right : ∀ᶠ t in 𝓝 w, val y t = (I.a t).2
attribute [instance] Parameters.ring Parameters.dom

variable {I : Axes} {w : XY}
namespace Parameters
variable (C : Parameters I w)
def Supported (a : C.R) : Prop := ∃ m n : ℕ, a ∣ C.x^m * C.y^n
def Ratio (h : XY → ℝ) (a b : C.R) : Prop :=
  ∀ᶠ t in 𝓝 w, I.ok t → h t * C.val b t = C.val a t
def Vertical (h : XY → ℝ) : Prop :=
  ∃ a b, C.Supported a ∧ C.Supported b ∧ C.Ratio h a b
def Pencil (h : XY → ℝ) : Prop :=
  ∃ a b, (IsUnit a ∨ IsUnit b) ∧ C.Supported b ∧ C.Ratio h a b

/-- Read back the actual changes of coordinates. No Jacobian or unit
factorization is attached to a step. -/
inductive Route : (XY → XY) → Prop where
  | origin : Route id
  | shift {g} (c : ℝ) : Route g → Route ((fun p : XY => (p.1-c,p.2)) ∘ g)
  | swap {g} : Route g → Route (Prod.swap ∘ g)
  | reciprocal {g} : Route g → C.Vertical (fun t => (g t).1) → Route (turn ∘ g)
  | exceptional {g} : Route g → C.Vertical (fun t => (g t).1) → Route (blow ∘ g)
end Parameters

variable {f : BinaryPolynomial} {s : Surface f}
def RealPoint {R : Type} [CommRing R] (q : R →+* ℂ) : Prop :=
  ∀ a, star (q a) = q a

/-- The raw real chart only has to separate the centre on a compact
neighbourhood. No parametrized inverse is required. -/
def LocalChart (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (C : Parameters I w) (g : XY → XY)
    (u : (P.R →+* ℂ) → XY) (K : Set (P.R →+* ℂ)) (a b : P.R),
    C.Route g ∧ (∀ i, C.Pencil (T i ∘ g)) ∧
    IsCompact K ∧ K ∈ 𝓝 q ∧ ContinuousOn u K ∧ u q = w ∧
    (∀ y ∈ K, RealPoint y → u y = w → y = q) ∧ q b ≠ 0 ∧
    ∀ᶠ y in 𝓝 q, RealPoint y → ∀ z, Over P v y z →
      I.ok (u y) ∧ g (u y) = start.p z ∧
      ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * y b =
        (volume I (fun t => (fderiv ℝ g t).det) (u y) : ℂ) * y a * frameValue F P y

def RealCharts {Y : Seat59.Fixed f} (F : LogFrame s) (a : s.X ⟶ Y.G.X) (T : Tests) : Prop :=
  ∀ (A : Boxes s) (v : InfinitePlace ground) (i : A.I) (q : (A.P i).R →+* ℂ),
    q ∈ (A.P i).K → supp ((spMap q ≫ (A.P i).i) ≫ a) ∉ R27Tail65.Affine.U Y.G.base.ι →
    (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P i) v y z ∧ z ≠ z₀) →
    RealPoint q → LocalChart F T (A.P i) v q

/-- At each power a section is read in the plane trivialization. The new
section need only exist for each old polynomial, with no linear lift chosen. -/
def Extends (Y : Seat59.Fixed f) (X : Area58.Base f) : Prop :=
  topologicalKrullDim X.X = topologicalKrullDim Y.G.X ∧
  ∀ j : ℕ, let L := tensorPow (logCanonicalBundle X.π X.Δ) j
    letI := globals X.π L
    Module.Finite ℚ Γ(L,⊤) ∧
    ∃ read : Γ(L,⊤) →+ BinaryPolynomial, Function.Injective read ∧
      ∀ p ∈ Y.adj.W j, ∃ σ, read σ = p

/-- The selected model may already work. A refinement must supply a single
integral generator and one map for the entire list. Bigness of X is a
consequence of Extends and will be provided by the caller. -/
def GeometryAt (Y : Seat59.Fixed f) (h : Y.big) (F : LogFrame (Y.surface h)) (T : Tests) : Prop :=
  RealCharts (Y := Y) F (𝟙 Y.G.X) T ∨
  ∃ (X : Area58.Base f) (a : X.X ⟶ Y.G.X), X.r = Y.r ∧ X.ι ≫ a = Y.G.base.ι ∧
    a ≫ Y.G.π = X.π ∧ Extends Y X ∧
    ∃ (m : Model X.π (logCanonicalBundle X.π X.Δ))
      (b : StalkCoordinates (logCanonicalBundle X.π X.Δ))
      (W : Seat59.Whole m X.ι) (D : Seat58.Atlas m b) (H : Hermitian X.π b),
      ∀ B : Big X.π (logCanonicalBundle X.π X.Δ),
        RealCharts (Y := Y) (Seat59.comparison ⟨X,B⟩ W D H) a T

def Coefficients (D : PairData) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ Normal ℚ K ∧
    (D.c : ℂ) ∈ K ∧ (D.c' : ℂ) ∈ K ∧ (D.r : ℂ) ∈ K

def Family (Y : Seat59.Fixed f) : Prop :=
    ∀ (h : Y.big) (F : LogFrame (Y.surface h)),
    ∀ G : Lattice, Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) →
    GeometryAt Y h F (axesList f A B) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
      Coefficients D → GeometryAt Y h F (productList f A B D)

def Geometry : Prop := ∀ {f : BinaryPolynomial} (Y : Seat59.Fixed f),
  Squarefree (f - (Y.r:BinaryPolynomial)) → Family Y

open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54

def Escape (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬Y.big → Low Y → ¬LinearGrowth z

def Chosen {U : Blowup60.Tower f} (z : Reached U) (t : Trace z.y) (m : Meeting z t) : Prop :=
  if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then Family z.fixed
  else Family (Meeting.A z t m)

def Guarded (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    Chosen z t (meet z t hd)

open R27Sector65 R27Sector66

def SectorPart (tails : Tails) (composed : Bool) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      if composed then (Composed z.fixed → Ruled f) ∧ (PlaneCoordinate f → LastStep s t f)
      else (¬Composed z.fixed → Ruled f)

end R27Lists67
end
