import R27Blowup60

noncomputable section
namespace Count62
open Row27 Seat54 Seat56 Seat57 Seat58 Seat59 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical Topology
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000

abbrev K := ↥(algebraicClosure ℚ ℝ)
abbrev Pol := MvPolynomial (Fin 2) K
abbrev CP := MvPolynomial (Fin 2) ℂ
abbrev Family := List (Pol × Pol)
abbrev x : Pol := MvPolynomial.X 0
abbrev y : Pol := MvPolynomial.X 1
abbrev dx := MvPolynomial.pderiv (R := K) (σ := Fin 2) 0
abbrev dy := MvPolynomial.pderiv (R := K) (σ := Fin 2) 1
def jac (P Q : Pol) : Pol := dx P * dy Q - dy P * dx Q
def ev (z : Plane) : Pol →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap K ℝ) ![(z.1 : ℝ),(z.2 : ℝ)]
def H (z : Plane) : ℝ := max 2 (max |(z.1:ℝ)| |(z.2:ℝ)|)
def supH (z : Plane) : ℝ := max 1 (max |(z.1:ℝ)| |(z.2:ℝ)|)
def bracket (a : ℝ) : ℝ := max 1 |a|
def sub (u v : Pol) : Pol →+* Pol := MvPolynomial.eval₂Hom MvPolynomial.C ![u,v]
def jet (F u v : Pol) (i : ℕ) : Pol := sub u v (dx^[i] F)
def derivatives (F u v : Pol) (k : ℕ) : Family :=
  (List.range k).map (fun i => (jet F u v i,v))
def member (L : Family) (P : Pol) : Prop := P ∈ L.map Prod.fst ∨ P ∈ L.map Prod.snd
def Orbit (L : Family) (T : Finset CP) : Prop :=
  ∀ Q, Q ∈ T ↔ ∃ P, member L P ∧ ∃ σ : K →ₐ[ℚ] ℂ, MvPolynomial.map σ.toRingHom P = Q

/-- A completed local calculation for one orbit of incidences of a pencil
and a centre. Unaffected summands go into the residual length. -/
structure Block where
  E : Type
  [field : Field E]
  [alg : Algebra ℚ E]
  [fin : Module.Finite ℚ E]
  k : ℕ
  p : Polynomial (PowerSeries E)
  z : Polynomial (PowerSeries E)
  q : Polynomial (PowerSeries E)
  w : Polynomial (PowerSeries E)
  monic : p.Monic
  deg : p.natDegree = k
  first : Blowup60.chart PowerSeries.X p = Polynomial.C (PowerSeries.X ^ k) * q
  second : Blowup60.chart PowerSeries.X z = Polynomial.C (PowerSeries.X ^ k) * w
  finite : Module.Finite ℚ (Blowup60.Common p z)

attribute [instance] Block.field Block.alg Block.fin

def Block.old (b : Block) := Module.finrank ℚ (Blowup60.Common b.p b.z)
def Block.next (b : Block) := Module.finrank ℚ (Blowup60.Common b.q b.w)
def Block.loss (b : Block) := Module.finrank ℚ b.E * b.k ^ 2

/-- The divisor of 1 at level 0 has empty affine trace. -/
abbrev bd (G : IntegralPlane) := Seat59.divisor G.base 1 0
abbrev logL (G : IntegralPlane) := logCanonicalBundle G.π (bd G)
abbrev pt (G : IntegralPlane) (z : Plane) := point G.base.ι G.base.baseEq z

/-- One integral section, its comparison atlas and its metric on the same tower. -/
structure Framed (G : IntegralPlane) (L : G.X.Modules) where
  ext : G.Y.Modules
  line : IsLine ext
  ident : pb G.j ext ≅ L
  b : StalkCoordinates L
  met : Hermitian G.π b
  whole : Whole (G.height ext line ident) G.base.ι
  atlas : Atlas (G.height ext line ident) b

variable {G : IntegralPlane} {L : G.X.Modules}
abbrev Framed.model (F : Framed G L) := G.height F.ext F.line F.ident
abbrev Framed.a (F : Framed G L) := F.whole.coeff G.base.baseEq F.b
def Framed.norm (F : Framed G L) (z : Plane) (v : InfinitePlace ground) :=
  F.met.scale (spMap v.embedding ≫ (pt G z).val) * ‖v.embedding (F.a z)‖
def Framed.W (F : Framed G L) (z : Plane) :=
  Real.exp (∑ v : InfinitePlace ground, (v.mult:ℝ) * Real.log (F.norm z v))
abbrev Framed.ht (F : Framed G L) := exactHeight F.model F.b F.met

/-- Pullbacks of the square of monomials of separate degrees at most n
in degree 2n. The polynomial readback must actually split this map. -/
def Sections (G : IntegralPlane) (A : G.X.Modules) : Prop :=
  ∀ n : ℕ, let M := tensorPow A (2*n)
    letI := globals G.π M
    Module.Finite ℚ Γ(M,⊤) ∧ ∃ (s : Box n →ₗ[ℚ] Γ(M,⊤)) (r : Γ(M,⊤) →ₗ[ℚ] BinaryPolynomial),
      ∀ p, r (s p) = p.val

structure Surface where
  base : IntegralPlane
  allPrimes : base.B = 1
  snc : HasSimpleNormalCrossings (bd base)
  canonical : ∃ K B, Canonical base.π K ∧ LineOf (bd base) B
  dim : topologicalKrullDim base.X = 2
  projectivePlane : Scheme.{0}
  projection : base.X ⟶ projectivePlane
  O1 : projectivePlane.Modules
  line : IsLine (pb projection O1)
  sections : Sections base (pb projection O1)
  hyp : Framed base (pb projection O1)
  supMetric : ∀ z v, hyp.norm z v = (supH z)⁻¹
  omega : Framed base (logL base)

abbrev Dir := ℝ × ℝ
def along (P : Pol) (z : Plane) (d : Dir) (t : ℝ) :=
  MvPolynomial.eval₂Hom (algebraMap K ℝ)
    ![(z.1:ℝ)+t*d.1,(z.2:ℝ)+t*d.2] P

/-- Either ordinary smooth evaluation, or a local factorization of 1/P.
The two axis velocities are logarithmic, and may be zero. -/
def Germ (P : Pol) (z : Plane) (d : Dir) (c a b : ℝ) (m n : ℕ) : Prop :=
  HasDerivAt (along P z d) c 0 ∨
    ∃ U S T : ℝ → ℝ, HasDerivAt U (U 0*c) 0 ∧ HasDerivAt S (S 0*a) 0 ∧
      HasDerivAt T (T 0*b) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), along P z d t * (U t * S t ^ m * T t ^ n) = 1

/-- Compact closures of finitely many patches can be taken in disjoint
union. Each lift uses the same two log tangent vectors for the whole list. -/
structure LogCharts (S : Surface) (L : Family) where
  I : Type
  [top : TopologicalSpace I]
  [compact : CompactSpace I]
  scale : C(I,ℝ)
  c : C(I,ℝ)
  a : C(I,ℝ)
  b : C(I,ℝ)
  m : C(I,ℕ)
  n : C(I,ℕ)
  lift : ∀ z : Plane, ∃ (d e : Dir) (i : I),
    S.omega.W z = |d.1*e.2 - d.2*e.1| * scale i ∧
    ∀ P, member L P → ∀ v, v = d ∨ v = e →
      ∃ j, Germ P z v (c j) (a j) (b j) (m j) (n j)

attribute [instance] LogCharts.top LogCharts.compact

/-- Only one-step presentations, with no descent or termination hypothesis.
Each step uses one residual length and every affected closed orbit. -/
structure Tower (L : Family) (T : Finset CP) where
  State : Type 1
  mass : State → ℕ
  start : State
  initial : mass start = ∑ Q ∈ T, Q.totalDegree ^ 2
  free : State → Prop
  step : ∀ s, ¬ free s → ∃ (t : State) (r : ℕ) (bs : List Block),
    (∃ b ∈ bs, 0 < b.k) ∧ mass s = r + (bs.map Block.old).sum ∧
    mass t = r + (bs.map Block.next).sum
  finish : ∀ s, free s → ∃ S : Surface, Nonempty (LogCharts S L)

def Construction : Prop := ∀ L T, Orbit L T → Nonempty (Tower L T)

def Estimate (P Q : Pol) (η C : ℝ) (z : Plane) : Prop :=
  |ev z (jac P Q)| ≤ C * H z ^ η * bracket (ev z P) * bracket (ev z Q)
def Simultaneous : Prop := ∀ (L : Family) (η : ℝ), 0 < η →
  ∃ (B : BinaryPolynomial) (C : ℝ), B ≠ 0 ∧ 1 ≤ C ∧
    ∀ z, integerEvaluation B z ≠ 0 → ∀ p ∈ L, Estimate p.1 p.2 η C z
def JetsOn (F u v : Pol) (Δ : K) (k : ℕ) (η C : ℝ) (B : BinaryPolynomial) : Prop :=
  ∀ z, integerEvaluation B z ≠ 0 →
    (∀ p ∈ derivatives F u v k, Estimate p.1 p.2 η C z) ∧
    ∀ i ≤ k, bracket (ev z (jet F u v i)) ≤
      max 1 (C / |(algebraMap K ℝ) Δ|) ^ i * H z ^ ((i:ℝ)*η) *
      bracket (ev z (sub u v F)) * bracket (ev z v) ^ i
def JetsTarget : Prop := Capture → Construction →
  ∀ (F u v : Pol) (Δ : K), Δ ≠ 0 → jac u v = MvPolynomial.C Δ →
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (B : BinaryPolynomial) (C : ℝ), B ≠ 0 ∧ 1 ≤ C ∧ JetsOn F u v Δ k η C B
def PaidJets (f : BinaryPolynomial) : Prop :=
  ∀ (F u v : Pol) (Δ : K), Δ ≠ 0 → jac u v = MvPolynomial.C Δ →
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (B : BinaryPolynomial) (C : ℝ), B ≠ 0 ∧ 1 ≤ C ∧
      JetsOn F u v Δ k η C B ∧ Split55.BoundOn f {z | integerEvaluation B z = 0}
def ArithmeticTail : Prop :=
  ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬ SingleParameter Set.univ (Row27.value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ ParityLevels f → PaidJets f → Saving f

def Legal : Prop := (1 : BinaryPolynomial) ≠ 0 ∧ jac x y = 1 ∧
  ∀ η : ℝ, 0 < η → ∀ z, integerEvaluation 1 z ≠ 0 ∧ Estimate x y η 1 z
def Exclusion : Prop := ∀ C : ℝ, ∃ t : ℤ, 2 ≤ t ∧
  ¬ Estimate (x^2-y^3) y (1/6) C (t^3,t^2)
def Target : Prop := Capture → Construction → Simultaneous
def Adapter : Prop := TVSpec → Geometry → Construction → ArithmeticTail → PolynomialValues.Statement

end Count62
end
