# Verified Lean 4.34.1 + Mathlib Context Package (`w4L_b1_abc_erdos_faltings`)

- **Pinned Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`)
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Imported Unmodified Archive Modules:** `AbcInequalityRelative.lean`, `AbcInequalityFields.lean`, `ErdosSzemeredi.lean`, `EffectiveFaltingsCosets.lean`, `EffectiveFaltings.lean`

## 1. Strict Specification Integrity Rules
1. **Direct Archive Imports ONLY:** Import the unmodified `statements_only` modules verbatim (`import AbcInequalityRelative; import AbcInequalityFields; import ErdosSzemeredi; import EffectiveFaltingsCosets; import EffectiveFaltings`). Never edit them and never re-declare copies of `Statement`.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `*.statement`. Take `Foo.Statement` as an explicit hypothesis.
3. **Mandatory Non-Vacuity & Falsifiability Witnesses** for any newly introduced structure or predicate (`exists_nontrivial_satisfier` & `exists_counterexample_without_key_hyp`).
4. **No External Connectors / GitHub Actions:** NEVER invoke any GitHub connector, external tool, PR, branch, or remote repository action. Write local deliverable files only.
5. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do NOT attempt to invoke `lake`, `elan`, or `curl` (this sandbox has no Lean binary or outbound network). Write the cleanest complete Lean 4.34.1 proof directly using the verified signatures below; the host will compile it locally in ~10s against full Mathlib `v4.34.1` and return exact compiler diagnostics if a Turn-2 refinement is needed.

## 2. Cross-File Duplicate-Definition Diff Table

- **`AbelianVariety` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety` (EffectiveFaltingsCosets:L18), `EffectiveFaltings.AbelianSetting.AbelianVariety` (EffectiveFaltings:L18).
- **`AbelianVariety.Charts.IsLawOn` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts.IsLawOn` (EffectiveFaltingsCosets:L293), `EffectiveFaltings.AbelianSetting.AbelianVariety.Charts.IsLawOn` (EffectiveFaltings:L89).
- **`AdditionLawsExist` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist` (EffectiveFaltingsCosets:L311), `EffectiveFaltings.AbelianSetting.AdditionLawsExist` (EffectiveFaltings:L107).
- **`Algebraic` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.Algebraic` (EffectiveFaltingsCosets:L14), `EffectiveFaltings.AbelianSetting.Algebraic` (EffectiveFaltings:L14).
- **`Charts` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts` (EffectiveFaltingsCosets:L38), `EffectiveFaltings.AbelianSetting.AbelianVariety.Charts` (EffectiveFaltings:L38).
- **`Charts.Coordinates` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts.Coordinates` (EffectiveFaltingsCosets:L53), `EffectiveFaltings.AbelianSetting.AbelianVariety.Charts.Coordinates` (EffectiveFaltings:L53).
- **`Ground` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.Ground` (EffectiveFaltingsCosets:L16), `EffectiveFaltings.AbelianSetting.Ground` (EffectiveFaltings:L16).
- **`Homogeneous` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous` (EffectiveFaltingsCosets:L107), `EffectiveFaltings.Corollaries.LogCotangent.Homogeneous` (EffectiveFaltings:L67).
- **`OffCosetsWith` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith` (EffectiveFaltingsCosets:L299), `EffectiveFaltings.AbelianSetting.OffCosetsWith` (EffectiveFaltings:L95).
- **`Point` — DIFFERS** across `EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Point` (EffectiveFaltingsCosets:L33), `EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.Point` (EffectiveFaltingsCosets:L152), `EffectiveFaltings.AbelianSetting.AbelianVariety.Point` (EffectiveFaltings:L33):
  ```diff
  --- EffectiveFaltingsCosets:EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Point
  +++ EffectiveFaltingsCosets:EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.Point
  @@ -1,4 +1,2 @@
  -abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  -  Over.mk (specMap i) ⟶ A.X
  -
  -variable (A : AbelianVariety K)
  +def Point (L : Type) [Field L] [Algebra k L] : Type :=
  +  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}
  ```
- **`absoluteLogHeight` — IDENTICAL verbatim** across `AbcInequalityRelative.AbcStatement.absoluteLogHeight` (AbcInequalityRelative:L14), `AbcInequalityFields.AbcStatement.absoluteLogHeight` (AbcInequalityFields:L17).
- **`coeffHeight` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight` (EffectiveFaltingsCosets:L270), `EffectiveFaltings.Corollaries.LogCotangent.coeffHeight` (EffectiveFaltings:L78).
- **`logarithmicRadical` — IDENTICAL verbatim** across `AbcInequalityRelative.AbcStatement.logarithmicRadical` (AbcInequalityRelative:L16), `AbcInequalityFields.AbcStatement.logarithmicRadical` (AbcInequalityFields:L19).
- **`specMap` — IDENTICAL verbatim** across `EffectiveFaltingsCosets.AbelianSetting.specMap` (EffectiveFaltingsCosets:L24), `EffectiveFaltings.AbelianSetting.specMap` (EffectiveFaltings:L24).
- **`tower` — IDENTICAL verbatim** across `AbcInequalityFields.AbcStatement.tower` (AbcInequalityFields:L31), `ErdosSzemeredi.AbcStatement.tower` (ErdosSzemeredi:L29).
- **`value` — DIFFERS** across `EffectiveFaltingsCosets.AbelianSetting.value` (EffectiveFaltingsCosets:L28), `EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.value` (EffectiveFaltingsCosets:L136), `EffectiveFaltings.AbelianSetting.value` (EffectiveFaltings:L28):
  ```diff
  --- EffectiveFaltingsCosets:EffectiveFaltingsCosets.AbelianSetting.value
  +++ EffectiveFaltingsCosets:EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.value
  @@ -1,2 +1,2 @@
  -noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  -  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0
  +def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  +  ∑ l, aeval x (ω.c a o l) * D (x l)
  ```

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

### `EffectiveFaltingsCosets.lean` (`433` lines, SHA-256 `51fd4eed0ad55569`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveFaltingsCosets

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
      value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section
namespace Arithmetic.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

end Arithmetic.AmpleCotangent

end

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

end Corollaries.GeneratedCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure LogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent ρ x y → Interior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y

namespace LogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

def InChart (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def Spanning : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

def Closed : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x (⁅D, D'⁆ : Derivation k L L)

def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def Point (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

def Point.Has {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.Point L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def Point.On {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.Point L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure GroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y z o o' o'', P.Has x → Q.Has y →
    ((group L).sub P Q).Has z → ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
      ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D

def GroupLaw.Point {ω : LogForms ρ} (_ : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : Type := ω.Point L

instance {ω : LogForms ρ} (G : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.Point L) :=
  G.group L

end LogForms

def Sized (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧ GeneratedCotangent.specialise θ q = p

def DataOfSize (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : LogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic.VojtaInequality.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized g θ (ρ i)) ∧ ∀ a b l, Sized g θ (ω.c a b l)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace LogForms
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
  {K : Type} [Field K] [Algebra k K]

def IsGenericPoint (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

namespace LogForms

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.Point K) (p : ω.Point L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.SizedSubgroup {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.Point L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.Has b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p

def LogForms.GroupLaw.LawsOfSize {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → DataOfSize g θ ρ ω → G.LawsOfSize g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup (A g) H ∧ Q.Has (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).On σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount z + ∑ i, coeffHeight (ρ i) + ∑ i, coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law

end AbelianSetting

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

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.VojtaInequality.EffectiveForm

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaEffective

open Arithmetic Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def vojtaConst : ℕ → ℕ := vojtaBound BoundConstants.constantZero blockSize

end Arithmetic.VojtaEffective

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.IsCutOut {F : Ground} {A : AbelianVariety F} {r : ℕ} (c : A.Charts (r + 1)) (e : ℕ)
    (S : Set (A.Point (algebraMap F Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic), Homogeneous τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.Coordinates b y)

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ c.IsCutOut (e g) H ∧
        c.IsCutOut (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting

def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)

def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)

def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)

def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight

theorem statement : Statement := sorry

end EffectiveFaltingsCosets
```

### `EffectiveFaltings.lean` (`124` lines, SHA-256 `ae802dc4960fcbc4`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveFaltings

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
      value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law

end AbelianSetting

def StatementWith (a : ℕ → ℕ) : Prop :=
  Computable a ∧ (AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ∧ ∀ b, a b ≤ ack 17 (b + 5)

def Statement : Prop :=
  (∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist

theorem statement : Statement := sorry

end EffectiveFaltings
```

## 5. Compiler-Verified `#check` Types (Lean 4.34.1)

```lean
NumberField.rootDiscr_def : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K],
  NumberField.rootDiscr K = ↑|NumberField.discr K| ^ (↑(Module.finrank ℚ K))⁻¹
NumberField.rootDiscr_rat : NumberField.rootDiscr ℚ = 1
NumberField.discr_ne_zero : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K], NumberField.discr K ≠ 0
Module.finrank_self : ∀ (R : Type u_1) [inst : Semiring R] [StrongRankCondition R], Module.finrank R R = 1
Real.log_one : Real.log 1 = 0
@Real.log_nonneg : ∀ {x : ℝ}, 1 ≤ x → 0 ≤ Real.log x
ack_mono_left : ∀ (n : ℕ), Monotone fun m => ack m n
ack_mono_right : ∀ (m : ℕ), Monotone (ack m)
lt_ack_right : ∀ (m n : ℕ), n < ack m n
@Finset.card_image_le : ∀ {α : Type u_1} {β : Type u_2} {s : Finset α} {f : α → β} [inst : DecidableEq β],
  (Finset.image f s).card ≤ s.card
@Finset.card_erase_of_mem : ∀ {α : Type u_1} {s : Finset α} {a : α} [inst : DecidableEq α],
  a ∈ s → (s.erase a).card = s.card - 1
```
