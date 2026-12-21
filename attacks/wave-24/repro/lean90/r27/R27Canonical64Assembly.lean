import R27Canonical64Charts

/-! Separating the two canonical fields without strengthening the terminal obligation. -/
noncomputable section
namespace R27Canonical64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {f : BinaryPolynomial} (y : State f) (hy : free y)

theorem pass (t : Trace y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i) :
    ∀ i, r ∉ three y hy i := by
  intro i
  fin_cases i
  · exact hr 0
  · exact fun h => (show r ∉ excluded y t hy from hr 1) (.inl h)
  exact hr 2

theorem levels (t : Trace y) (K : y.G.X.Modules) (k : Canonical y.G.π K) :
    t.pt = eta y (oldIndex y t) ∧ (∀ i, (exceptions y hy t i).Finite) ∧
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) →
      IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) ∧
      ∀ i, (inc (f-r))⁻¹ ∈ ((boundary y t).v i).R :=
  ⟨oldPoint y t,(family y hy t).1,fun r hr =>
    ⟨selectedLog y hy r (pass y hy t r hr) K k,((family y hy t).2 r hr).2.1⟩⟩

structure Tail (D : Boundary) (r : ℕ) where
  a : D.I → Kxy
  old : a D.old ≠ 0
  E : ChartSystem y.G.π (logLine y.G f r) D a
  frames : LocalFrames (logLine y.G f r)
  trivialize : ∀ x, Nonempty
    (SheafOfModules.over (logLine y.G f r) (frames.U x) ≅ SheafOfModules.unit _)
  ext : y.G.Y.Modules
  line : IsLine ext
  ident : pb y.G.j ext ≅ logLine y.G f r
  transport : Transport (y.G.height ext line ident) frames.basis
  metric : Gauge y.G.π frames.basis
  patches : Archimedean y.G.π (logLine y.G f r)
  whole : Whole (y.G.height ext line ident) y.G.base.ι
  equations : Equations E transport.atlas patches whole

def fill {D : Boundary} {r : ℕ} (K : y.G.X.Modules) (k : Canonical y.G.π K)
    (a : Tail y D r) : Remaining y D r :=
  ⟨K,k,a.a,a.old,a.E,a.frames,a.trivialize,a.ext,a.line,a.ident,a.transport,
    a.metric,a.patches,a.whole,a.equations⟩

def drop {D : Boundary} {r : ℕ} (a : Remaining y D r) : Tail y D r :=
  ⟨a.a,a.old,a.E,a.frames,a.trivialize,a.ext,a.line,a.ident,a.transport,
    a.metric,a.patches,a.whole,a.equations⟩

theorem sameCharts (t : Trace y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i)
    (K : y.G.X.Modules) (k : Canonical y.G.π K) :
    Nonempty (Tail y (boundary y t) r) ↔ Nonempty (Charts y.G (boundary y t) f r) :=
  Iff.trans ⟨Nonempty.map (fill y K k),Nonempty.map (drop y)⟩
    (restIff y hy _ r (pass y hy t r hr))

def Lines : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (_hy : free y)
    (_path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y),
    ∃ K : y.G.X.Modules, Canonical y.G.π K

def Tails : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y),
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
      Nonempty (Tail y (boundary y t) r)

/-- Even the reverse implication is valid: the good levels are cofinal. -/
theorem splitWork : ChartWork ↔ Lines ∧ Tails := by
  constructor
  · intro work
    constructor
    · intro g hn z hz path
      let t := Classical.choice (Trace.history hn path)
      obtain ⟨r,_,hr,_⟩ := arbitrarilyLarge z hz t 0
      obtain ⟨a⟩ := work g hn z hz path r hr (everyLevel g hn r).1
      exact ⟨a.K,a.canonical⟩
    intro g hn z hz path t r hr ne
    exact (work g hn z hz path r hr ne).map (drop z)
  rintro ⟨lines,tails⟩ g hn z hz path
  obtain ⟨K,k⟩ := lines g hn z hz path
  intro t r hr ne
  exact (tails g hn z hz path r hr ne).map (fill z K k)

theorem terminal (lines : Lines) (tails : Tails) : EndGoal :=
  endFromData (splitWork.mpr ⟨lines,tails⟩)

theorem consume (tv : Row27.TVSpec) (lines : Lines) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (terminal lines tails)))
    (planes : R27Smooth62.PlaneWork target (planeT further (terminal lines tails))) :
    PolynomialValues.Statement :=
  applicationAtLine tv further (splitWork.mpr ⟨lines,tails⟩) sectors planes
end R27Canonical64
