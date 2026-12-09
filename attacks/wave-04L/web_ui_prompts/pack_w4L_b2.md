# Verified Lean 4.34.1 + Mathlib Context Package (`w4L_b2_mordell_fueter`)

- **Pinned Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`)
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Imported Unmodified Archive Modules:** `EffectiveMordell.lean`, `MordellPlaneCurves.lean`, `FueterPolyaExplicit.lean`, `FueterPolyaConjecture.lean`

## 1. Strict Specification Integrity Rules
1. **Direct Archive Imports ONLY:** Import the unmodified `statements_only` modules verbatim (`import EffectiveMordell; import MordellPlaneCurves; import FueterPolyaExplicit; import FueterPolyaConjecture`). Never edit them and never re-declare copies of `Statement`.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `*.statement`. Take `Foo.Statement` as an explicit hypothesis.
3. **Mandatory Non-Vacuity & Falsifiability Witnesses** for any newly introduced structure or predicate (`exists_nontrivial_satisfier` & `exists_counterexample_without_key_hyp`).
4. **No External Connectors / GitHub Actions:** NEVER invoke any GitHub connector, external tool, PR, branch, or remote repository action. Write local deliverable files only.
5. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do NOT attempt to invoke `lake`, `elan`, or `curl` (this sandbox has no Lean binary or outbound network). Write the cleanest complete Lean 4.34.1 proof directly using the verified signatures below; the host will compile it locally in ~10s against full Mathlib `v4.34.1` and return exact compiler diagnostics if a Turn-2 refinement is needed.

## 2. Cross-File Duplicate-Definition Diff Table

- **`AlgebraicNumbers` — IDENTICAL verbatim** across `EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers` (EffectiveMordell:L24), `MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers` (MordellPlaneCurves:L32).
- **`Genus` — IDENTICAL verbatim** across `EffectiveMordell.Arithmetic.PlaneModel.Genus` (EffectiveMordell:L31), `MordellPlaneCurves.Arithmetic.PlaneModel.Genus` (MordellPlaneCurves:L40).
- **`HasLargeHeight` — IDENTICAL verbatim** across `EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight` (EffectiveMordell:L35), `MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight` (MordellPlaneCurves:L45).
- **`Place` — IDENTICAL verbatim** across `EffectiveMordell.Arithmetic.PlaneModel.Place` (EffectiveMordell:L29), `MordellPlaneCurves.Arithmetic.PlaneModel.Place` (MordellPlaneCurves:L38).
- **`absoluteLogHeight` — IDENTICAL verbatim** across `EffectiveMordell.AbcStatement.absoluteLogHeight` (EffectiveMordell:L15), `MordellPlaneCurves.AbcStatement.absoluteLogHeight` (MordellPlaneCurves:L18).

## 3. Verbatim Archived Module Sources

### `EffectiveMordell.lean` (`123` lines, SHA-256 `ce2d991133cb7bb2`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordell

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial

def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights

end

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

end SmoothCurve
end Arithmetic

end

namespace Arithmetic.SmoothCurve
open PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus

open Arithmetic Arithmetic.PlaneModel MvPolynomial IntermediateField in
def HasModel (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop := Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

open NumberField Polynomial in
def JointStatement : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    HasModel (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

theorem statement : Statement := sorry

end EffectiveMordell
```

### `MordellPlaneCurves.lean` (`72` lines, SHA-256 `c13055d5ae5ec9e3`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace MordellPlaneCurves

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

end

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module

open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

namespace ExplicitBounds.CurveHeights

open NumberField Module Arithmetic AbcStatement

def mordell_height_max_le : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (absoluteLogHeight x) (absoluteLogHeight y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

end ExplicitBounds.CurveHeights

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le

theorem statement : Statement := sorry

end MordellPlaneCurves
```

### `FueterPolyaExplicit.lean` (`21` lines, SHA-256 `86a32ddbafe5c734`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

theorem statement : Statement := sorry

end FueterPolyaExplicit
```

### `FueterPolyaConjecture.lean` (`284` lines, SHA-256 `6263827cc42b657f`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace FueterPolyaConjecture

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNat : Prop := ∀ f : BinaryPolynomial, Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

end Arithmetic.Deduction.BinaryValues

end

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjective (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

end Arithmetic.Deduction.RationalValues

end

namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

end Arithmetic.ConstantTuple

namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.BoundConstants.ConstantFamily

namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

end Arithmetic.BoundConstants

namespace Arithmetic.BoundConstants

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant

end Arithmetic.BoundConstants

namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.Roth.Subspace

def kappa2 (m Ds : ℕ) : ℕ := (2 * Ds + 2) ^ 4 ^ m + (m + 1) * Ds

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)

def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2

def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1

def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q

def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4

def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)

def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1

def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1

def kappa12 (N q d t : ℕ) : ℕ := (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5

def kappa13 (N q d t : ℕ) : ℕ := d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)

def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t

def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t

def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)

def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
    2 * kappa16 N q d t * N)

def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)

def kappa19 (N q d t u j : ℕ) : ℕ := 4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u

def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N

def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t + kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4

def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10) ^ 8

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa23 (cI cN cP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (cI N q d t u + cN N q d t u + cP N q d t u + 1)

def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1

def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa30 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  heightThreshold N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa32 (d : ℕ) : ℕ := 2 * d * (d + 1)

def kappa33 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def kappa34 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def kappa35 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def kappa36 (d : ℕ) : ℕ := 2 * d + 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa37 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, heightThreshold (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa39 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 heightThreshold C₃ Cₑ) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open Arithmetic.BoundConstants

def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 constantZero blockSize) kappa28)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Deduction.RationalValues

open Arithmetic.Roth.Subspace in
def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

def termsConst : ℕ := sumOfTwoBounds subspaceConstant

end Arithmetic.Deduction.RationalValues

def IntegerStatement : Prop :=
  Arithmetic.Deduction.BinaryValues.PairingUnique ∧
  Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
  Arithmetic.Deduction.BinaryValues.NoIntPairing

def RationalStatement (c : ℕ) : Prop :=
  Arithmetic.Deduction.RationalValues.NoRatPairing ∧
  ∀ A : ℕ, A = c → Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)

def RationalCase : Prop :=
  RationalStatement Arithmetic.Deduction.RationalValues.termsConst

def Statement : Prop :=
  IntegerStatement ∧ RationalCase

theorem statement : Statement := sorry

end FueterPolyaConjecture
```

## 5. Compiler-Verified `#check` Types (Lean 4.34.1)

```lean
@MvPolynomial.eval_map : ∀ {R : Type u_1} {S₁ : Type u_2} {σ : Type u_3} [inst : CommSemiring R]
  [inst_1 : CommSemiring S₁] (f : R →+* S₁) (g : σ → S₁) (p : MvPolynomial σ R),
  (MvPolynomial.eval g) ((MvPolynomial.map f) p) = MvPolynomial.eval₂ f g p
@Fin.forall_fin_two : ∀ {p : Fin 2 → Prop}, (∀ (i : Fin 2), p i) ↔ p 0 ∧ p 1
@max_le : ∀ {α : Type u_1} [inst : LinearOrder α] {a b c : α}, a ≤ c → b ≤ c → max a b ≤ c
@Nat.pow_le_pow_right : ∀ {n : ℕ}, n > 0 → ∀ {i j : ℕ}, i ≤ j → n ^ i ≤ n ^ j
@Function.iterate_succ_apply' : ∀ {α : Type u_1} (f : α → α) (n : ℕ) (x : α), f^[n.succ] x = f (f^[n] x)
```
