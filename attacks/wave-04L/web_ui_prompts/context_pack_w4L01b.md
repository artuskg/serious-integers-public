# Verified Lean 4.34.1 + Mathlib Context Package (`w4L01b-abcrel-erdos`)

- **Pinned Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`)
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Imported Unmodified Archive Modules:** `AbcInequalityRelative.lean`, `AbcInequalityFields.lean`, `ErdosSzemeredi.lean`

## 1. Strict Specification Integrity Rules
1. **Direct Archive Imports ONLY:** Import the unmodified `statements_only` modules verbatim (`import AbcInequalityRelative; import AbcInequalityFields; import ErdosSzemeredi`). Never edit them and never re-declare copies of `Statement`.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `*.statement`. Take `Foo.Statement` as an explicit hypothesis.
3. **Mandatory Non-Vacuity & Falsifiability Witnesses** for any newly introduced structure or predicate (`exists_nontrivial_satisfier` & `exists_counterexample_without_key_hyp`).
4. **No External Connectors / GitHub Actions:** NEVER invoke any GitHub connector, external tool, PR, branch, or remote repository action. Write local deliverable files only.
5. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do NOT attempt to invoke `lake`, `elan`, or `curl` (this sandbox has no Lean binary or outbound network). Write the cleanest complete Lean 4.34.1 proof directly using the verified signatures below; the host will compile it locally in ~10s against full Mathlib `v4.34.1` and return exact compiler diagnostics if a Turn-2 refinement is needed.

## 2. Cross-File Duplicate-Definition Diff Table

- **`absoluteLogHeight` — IDENTICAL verbatim** across `AbcInequalityRelative.AbcStatement.absoluteLogHeight` (AbcInequalityRelative:L14), `AbcInequalityFields.AbcStatement.absoluteLogHeight` (AbcInequalityFields:L17).
- **`logarithmicRadical` — IDENTICAL verbatim** across `AbcInequalityRelative.AbcStatement.logarithmicRadical` (AbcInequalityRelative:L16), `AbcInequalityFields.AbcStatement.logarithmicRadical` (AbcInequalityFields:L19).
- **`tower` — IDENTICAL verbatim** across `AbcInequalityFields.AbcStatement.tower` (AbcInequalityFields:L31), `ErdosSzemeredi.AbcStatement.tower` (ErdosSzemeredi:L29).

## 3. Verbatim Archived Module Sources

### `AbcInequalityRelative.lean` (`72` lines, SHA-256 `1f5db0c4b60c98dc`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AbcInequalityRelative

namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

end Arithmetic.RelativeForm

namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

end Arithmetic.FixedDegree

namespace Arithmetic.ConstantSlope
open NumberField Module

def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.absoluteLogHeight x ≤ A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

end Arithmetic.ConstantSlope

namespace Arithmetic.ConstantSlope

def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.ConstantSlope

def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree

def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit

def Statement : Prop :=
  RelativeForm ∧ AllDegrees

theorem statement : Statement := sorry

end AbcInequalityRelative
```

### `AbcInequalityFields.lean` (`89` lines, SHA-256 `6a7762e74cba930f`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityFields

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

end AbcStatement

end

section

namespace AbcStatement

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement

end

namespace Arithmetic.FixedDegree

open AbcStatement NumberField

def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

end Arithmetic.FixedDegree

namespace Arithmetic.AllDegreesForm.BoundedDegree

open NumberField Module AbcStatement

def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree

def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree

theorem statement : Statement := sorry

end AbcInequalityFields
```

### `ErdosSzemeredi.lean` (`65` lines, SHA-256 `2d5088decf56c641`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

theorem statement : Statement := sorry

end ErdosSzemeredi
```

## 4. Pinned Mathlib `v4.34.1` API Signatures (Source Index)

### Keyword: `discr_rat`
- _(no direct declaration name match)_

### Keyword: `finrank_self`
- `Mathlib.LinearAlgebra.Dimension.StrongRankCondition` (L476): `theorem finrank_self : finrank R R = 1`
- `Mathlib.LinearAlgebra.Dimension.Finrank` (L108): `theorem CommSemiring.finrank_self (R) [CommSemiring R] : Module.finrank R R = 1`
- `Mathlib.FieldTheory.Relrank` (L91): `theorem relfinrank_self : relfinrank A A = 1`
- `Mathlib.FieldTheory.Relrank` (L334): `theorem relfinrank_self : relfinrank A A = 1`

### Keyword: `tower`
- `Mathlib.Algebra.Algebra.Hom` (L340): `theorem map_smul_of_tower {R'} [SMul R' A] [SMul R' B] [LinearMap.CompatibleSMul A B R' R] (r : R') (x : A) : φ (r • x) = r • φ x`
- `Mathlib.Algebra.Algebra.Tower` (L150): `theorem _root_.AlgHom.comp_algebraMap_of_tower (f : A →ₐ[S] B) : (f : A →+* B).comp (algebraMap R A) = algebraMap R B`
- `Mathlib.Algebra.Algebra.Tower` (L428): `theorem span_algebraMap_image_of_tower {S T : Type*} [CommSemiring S] [Semiring T] [Module R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (a : Set S) : Submodule.span R (algebraMap S T '' a) = (Submodule.span R a).map ((Algebra.linearMap S T).restrictScalars R)`
- `Mathlib.Algebra.Module.LinearMap.Defs` (L367): `theorem map_smul_of_tower [CompatibleSMul M M₂ R S] (fₗ : M →ₗ[S] M₂) (c : R) (x : M) : fₗ (c • x) = c • fₗ x`
- `Mathlib.Algebra.Module.LinearMap.Defs` (L371): `theorem _root_.LinearMapClass.map_smul_of_tower {F : Type*} [CompatibleSMul M M₂ R S] [FunLike F M M₂] [LinearMapClass F S M M₂] (fₗ : F) (c : R) (x : M) : fₗ (c • x) = c • fₗ x`
- `Mathlib.Algebra.Module.Submodule.Defs` (L217): `theorem smul_of_tower_mem [SMul S R] [SMul S M] [IsScalarTower S R M] (r : S) (h : x ∈ p) : r • x ∈ p`

### Keyword: `log_one`
- `Mathlib.Analysis.SpecialFunctions.Log.Basic` (L107): `theorem log_one : log 1 = 0`
- `Mathlib.Analysis.SpecialFunctions.Complex.Log` (L106): `theorem log_one : log 1 = 0`
- `Mathlib.Data.Int.Log` (L125): `theorem log_one_right (b : ℕ) : log b (1 : R) = 0`
- `Mathlib.Data.Int.Log` (L135): `theorem log_one_left (r : R) : log 1 r = 0`
- `Mathlib.Data.Int.Log` (L254): `theorem clog_one_right (b : ℕ) : clog b (1 : R) = 0`
- `Mathlib.Data.Int.Log` (L266): `theorem clog_one_left (r : R) : clog 1 r = 0`

### Keyword: `absNorm_eq_one_iff`
- `Mathlib.RingTheory.Ideal.Norm.AbsNorm` (L300): `theorem absNorm_eq_one_iff {I : Ideal S} : absNorm I = 1 ↔ I = ⊤`

## 5. Compiler-Verified `#check` Types (Lean 4.34.1)

```lean
AbcInequalityRelative.Statement : Prop
AbcInequalityFields.Statement : Prop
ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets : Prop
ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms : Prop
```
