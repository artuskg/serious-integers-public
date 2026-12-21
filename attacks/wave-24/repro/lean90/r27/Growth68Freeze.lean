import R27Apply67
import R27Composed67
import R27Transverse67Incidence
import R27Sector66Driver

noncomputable section
namespace Growth68Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

def Goal (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      SectionAtGrid f ∨ Ruled f ∨ (Multiplicative f ∧ Torus f)

def Final : Prop :=
  ∀ (_cases : Goal R27Tails67.tails67) (_tv : TVSpec),
    Frontier R27Tails67.tails67 → Lists R27Tails67.tails67 → PolynomialValues.Statement

def LegalCase : Prop :=
  R27Tails67.Legal ∧ SectionAtGrid (MvPolynomial.X 0) ∧
  Multiplicative R27Sector66.Driver.cubic ∧ Torus R27Sector66.Driver.cubic ∧
  LaurentInverse (MvPolynomial.X 0) (MvPolynomial.X 1)

def NearMiss : Prop :=
  (¬ ∀ z, 0 ≤ integerEvaluation (MvPolynomial.X 0) z) ∧
  (∀ f, ¬ R27Composed67.QuadraticModel Kt (R27Sector66.generic f)) ∧
  ((1 : ℕ)^2 ≤ 1 + 1 ∧ ¬ ∃ D : ℕ, ∀ j : ℕ, j^2 ≤ D*j + 1)

def Inverse : Prop := ∀ f : R, Multiplicative f → Torus f
def Cancellation : Prop :=
  ∀ (f : R) (b : L) (H Z : A),
    (∀ a : L, a ≠ b → Prime (level f a)) →
    (∀ a : L, a ≠ b → ∀ c : L, ¬level f a ∣ H - MvPolynomial.C c) →
    ∀ (q : Polynomial L), q ≠ 0 → ∀ P : Polynomial (Polynomial L),
      Polynomial.eval₂ (pol f) H P = pol f q * Z →
      ∃ k : ℕ, ∃ Q : Polynomial (Polynomial L),
        Polynomial.eval₂ (pol f) H Q = level f b ^ k * Z
def One : Prop := ∀ f : R, R27Classification58.Regular f → R27Composed67.OneMark f →
    Nonempty (FibreRing f ≃ₐ[E f] Polynomial (E f))

/-- The same pencil, with only the index of the ambient fixed data changed. -/
def onMeeting {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t)
    (P : Extension z.fixed) : Extension (Meeting.A z t m) :=
  ⟨P.T,P.π,P.sep,P.chart,P.op,P.g,P.triangle,P.agree⟩

def AdjSection {f : R} (y : State f) : Prop :=
  ∃ s : Γ(tensor (R27Canonical64.K y) y.L,⊤), s ≠ 0

/-- Affine parameter on good rational leaves. Its slope may vary with the point. -/
def Leaves (f : R) : Prop :=
  ∃ B : R, B ≠ 0 ∧ ∀ z : ℚ × ℚ, evaluation B z ≠ 0 →
    ∃ (p q : Polynomial ℚ) (b u v : ℚ), p.eval b = z.1 ∧ q.eval b = z.2 ∧ u ≠ 0 ∧
      ∀ a : ℚ, evaluation f (p.eval a,q.eval a) = u*a + v

def Surface {f : R} {Y : Seat59.Fixed f} (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, ∃ I : R27Transverse67.Intersection p,
    (∀ x, R27Transverse67.PrincipalPair p I.frame x) →
    ∃ S : R27Transverse67.Stein P I, S.ComparesPoints ∧
      (S.self = 0 → S.logDegree = 0 → S.genus = 0 → S.hits = 1 → S.infinity = 1 → Leaves f)

def Inputs (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      AdjSection z.y ∨ R27Composed67.Alternatives (Meeting.A z t m) ∧ Composed (Meeting.A z t m) ∨
      R27Composed67.OneMark f ∨ R27Composed67.SplitMarks f ∨
      R27Composed67.QuadraticModel Kt (R27Sector66.generic f) ∨
      (GenericPair (Meeting.A z t m) ∧ Surface (onMeeting z t m P))

def WithoutInverse (tails : Tails) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      SectionAtGrid f ∨ Ruled f ∨ Multiplicative f

def Reduction : Prop := ∀ tails, WithoutInverse tails → Goal tails
def Geometric : Prop := ∀ tails, Inputs tails → Goal tails
def Application : Prop :=
  ∀ (_work : Inputs R27Tails67.tails67) (_tv : TVSpec),
    Frontier R27Tails67.tails67 → Lists R27Tails67.tails67 →
    Escape R27Tails67.tails67 ∧ Degrees R27Tails67.tails67 ∧ PolynomialValues.Statement

def SectionBound : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (_path : Origin62.Successor.valid f hd z.y) (m : Meeting z t), AdjSection z.y →
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ,
      (letI := globals z.y.G.π (tensorPow (R27Line65.fixed z.y) (c*(2*n)))
       ∃ F : Seat58.Box n →ₗ[ℚ] Γ(tensorPow (R27Line65.fixed z.y) (c*(2*n)),⊤),
         Function.Injective F) ∧
      (n+1)^2 ≤ dimensionOfSections z.y.G.π (tensorPow (R27Line65.fixed z.y) (c*(2*n))) ∧
      (n+1)^2 ≤ Module.finrank ℚ ((Meeting.A z t m).adj.W (c*(2*n)))

def Stalk : Prop :=
  ∀ {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t),
    Glued z.y target (pencil target z).g ∧
    Nonempty ((Meeting.A z t m).bundle ≅ R27Line65.fixed z.y) ∧
    ∀ x : z.y.G.X, ∃ e : stalk z.y.L x ≃ₗ[O x] O x,
      let a := e (R27Smooth62.val z.y x false)
      let b := e (R27Smooth62.val z.y x true)
      Function.Surjective (fun p : O x × O x => p.1*a+p.2*b) ∧
      ∀ p : O x × O x, p.1*a+p.2*b = 0 ↔ ∃! d : O x, p = (-d*b,d*a)

#check (R27Tails67.viaClassification : TVSpec → Frontier R27Tails67.tails67 →
  Lists R27Tails67.tails67 → Goal R27Tails67.tails67 → PolynomialValues.Statement)
#check (fun (cases : Goal R27Tails67.tails67) (tv : TVSpec) (s : Frontier R27Tails67.tails67)
    (l : Lists R27Tails67.tails67) => R27Tails67.viaClassification tv s l cases : Final)
#check (@R27Tails67.escapeOfAlternatives : ∀ t, Goal t → Escape t)
#check R27Tails67.cofinal
#check R27Marked61.Extension.nonzeroPrime
#check R27Composed67.noPositive
#check R27Transverse67.Stein.hit
#check EndCharts64.coordUnit
#check EndCharts64.splitGen
#check EndCharts64.posIff
#check EndCharts64.ModelData.charts
#check R27Line65.levelIso
#check R27Tails67.legal67
#check R27Sector66.Driver.cubicTest
#check Polynomial.C_dvd_iff_dvd_coeff
#check Polynomial.dvd_iff_isRoot
#check R27Pencil59.splitDivisor
#check R27Sector66.unitForm
set_option pp.universes true
set_option pp.explicit true
#print Goal
#print Final
#print LegalCase
#print NearMiss
#print Inverse
#print Cancellation
#print One
#print Inputs
#print WithoutInverse
#print SectionBound
#print Stalk
#print Reduction
#print Geometric
#print Application
#print axioms R27Tails67.viaClassification
end Growth68Freeze
end
