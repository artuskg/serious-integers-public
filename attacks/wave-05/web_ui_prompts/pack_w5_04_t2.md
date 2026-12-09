# Verified Lean 4.34.1 + Mathlib Context Package (`w5_04_t2`)

- **Pinned Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`)
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Imported Unmodified Archive Modules:** `BombieriLangHeights.lean`, `BombieriLangConjecture.lean`, `BombieriLangHypersurface.lean`

## 1. Strict Specification Integrity Rules
1. **Direct Archive Imports ONLY:** Import the unmodified `statements_only` modules verbatim (`import BombieriLangHeights; import BombieriLangConjecture; import BombieriLangHypersurface`). Never edit them and never re-declare copies of `Statement`.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `*.statement`. Take `Foo.Statement` as an explicit hypothesis.
3. **Mandatory Non-Vacuity & Falsifiability Witnesses** for any newly introduced structure or predicate (`exists_nontrivial_satisfier` & `exists_counterexample_without_key_hyp`).
4. **No External Connectors / GitHub Actions:** NEVER invoke any GitHub connector, external tool, PR, branch, or remote repository action. Write local deliverable files only.
5. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do NOT attempt to invoke `lake`, `elan`, or `curl` (this sandbox has no Lean binary or outbound network). Write the cleanest complete Lean 4.34.1 proof directly using the verified signatures below; the host will compile it locally in ~10s against full Mathlib `v4.34.1` and return exact compiler diagnostics if a Turn-2 refinement is needed.

## 2. Cross-File Duplicate-Definition Diff Table

- **`AlgOfSize` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize` (BombieriLangHeights:L19), `BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize` (BombieriLangConjecture:L19), `BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize` (BombieriLangHypersurface:L19).
- **`BigDivisorial` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial` (BombieriLangConjecture:L132), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial` (BombieriLangHypersurface:L110).
- **`Bounded` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded` (BombieriLangHeights:L13), `BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded` (BombieriLangConjecture:L13), `BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded` (BombieriLangHypersurface:L13).
- **`Exceptional` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional` (BombieriLangHeights:L16), `BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional` (BombieriLangConjecture:L16), `BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional` (BombieriLangHypersurface:L16).
- **`FracField` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.FracField` (BombieriLangConjecture:L44), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.FracField` (BombieriLangHypersurface:L44).
- **`FromEquations` — DIFFERS** across `BombieriLangHeights.FromEquations` (BombieriLangHeights:L418), `BombieriLangHypersurface.FromEquations` (BombieriLangHypersurface:L186):
  ```diff
  --- BombieriLangHeights:BombieriLangHeights.FromEquations
  +++ BombieriLangHypersurface:BombieriLangHypersurface.FromEquations
  @@ -1,3 +1,3 @@
   def FromEquations : Prop :=
  -  Arithmetic.ProjectiveHeights.Level ∧ Arithmetic.ProjectiveHeights.General ∧ Arithmetic.ProjectiveHeights.Special ∧ Arithmetic.ProjectiveHeights.Hyperbolic ∧
  -    Arithmetic.LogarithmicHeights.General ∧ Arithmetic.LogarithmicHeights.Special ∧ Arithmetic.LogarithmicHeights.Hyperbolic
  +  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
  +    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)
  ```
- **`HasTrdeg` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg` (BombieriLangHeights:L48), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg` (BombieriLangConjecture:L85), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg` (BombieriLangHypersurface:L74).
- **`IndependentRatios` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios` (BombieriLangHeights:L54), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios` (BombieriLangConjecture:L91), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios` (BombieriLangHypersurface:L80).
- **`IsDivisorial` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial` (BombieriLangHeights:L50), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial` (BombieriLangConjecture:L87), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial` (BombieriLangHypersurface:L76).
- **`IsGeneralType` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType` (BombieriLangHeights:L58), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType` (BombieriLangConjecture:L95), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType` (BombieriLangHypersurface:L84).
- **`IsLogGeneralType` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType` (BombieriLangHeights:L265), `BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType` (BombieriLangConjecture:L201).
- **`IsLogOn` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn` (BombieriLangHeights:L260), `BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn` (BombieriLangConjecture:L196).
- **`IsPoint` — DIFFERS** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.IsPoint` (BombieriLangConjecture:L52), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.IsPoint` (BombieriLangHypersurface:L52):
  ```diff
  --- BombieriLangConjecture:BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.IsPoint
  +++ BombieriLangHypersurface:BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.IsPoint
  @@ -1,2 +1,5 @@
   def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
     x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0
  +
  +instance [CharZero k] : CharZero V.functionField :=
  +  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective
  ```
- **`IsRegularOn` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn` (BombieriLangHeights:L42), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn` (BombieriLangConjecture:L79), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn` (BombieriLangHypersurface:L68).
- **`OffBoundary` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary` (BombieriLangHeights:L257), `BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary` (BombieriLangConjecture:L193).
- **`PluriForm` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm` (BombieriLangHeights:L40), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm` (BombieriLangConjecture:L77), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm` (BombieriLangHypersurface:L66).
- **`ProjVariety` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety` (BombieriLangConjecture:L31), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety` (BombieriLangHypersurface:L31).
- **`QuotOfSize` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize` (BombieriLangHeights:L22), `BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize` (BombieriLangConjecture:L22), `BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize` (BombieriLangHypersurface:L22).
- **`WithForms` — DIFFERS** across `BombieriLangHeights.WithForms` (BombieriLangHeights:L415), `BombieriLangHypersurface.WithForms` (BombieriLangHypersurface:L184):
  ```diff
  --- BombieriLangHeights:BombieriLangHeights.WithForms
  +++ BombieriLangHypersurface:BombieriLangHypersurface.WithForms
  @@ -1,2 +1 @@
  -def WithForms : Prop :=
  -  (Arithmetic.DivisorialModels.LangVojtaWith fun g => ack 17 (g + 5)) ∧ LogFormsAreDivisorial
  +def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)
  ```
- **`coord` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.coord` (BombieriLangConjecture:L46), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.coord` (BombieriLangHypersurface:L46).
- **`functionField` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.functionField` (BombieriLangConjecture:L49), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.functionField` (BombieriLangHypersurface:L49).
- **`indeterminateValues` — IDENTICAL verbatim** across `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues` (BombieriLangConjecture:L118), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues` (BombieriLangHypersurface:L96).
- **`wedgeD` — IDENTICAL verbatim** across `BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD` (BombieriLangHeights:L36), `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD` (BombieriLangConjecture:L73), `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD` (BombieriLangHypersurface:L62).

## 3. Verbatim Archived Module Sources

### `BombieriLangHeights.lean` (`428` lines, SHA-256 `4d776d2ffe2acb5f`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangHeights

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module MvPolynomial

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  der : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair

variable (P : Pair)

def chart (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def RegularAt (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (y : P.K) : Prop :=
  ∃ s : P.chart b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chart b

def UnitOff (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.RegularAt b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.RegularAt b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def logJacobian (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.der j (u i) / u i).det

def IsLogForm (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.RegularAt b q (c a)) ∧ (∀ a e i, P.UnitOff b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.logJacobian (u a e)

noncomputable def truncCount {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Pair

end AbcStatement

noncomputable section

namespace Arithmetic.VojtaInequality.EffectiveForm

open AbcStatement NumberField Height MvPolynomial Module

def PairBounded (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded g (P.g j)

end Arithmetic.VojtaInequality.EffectiveForm

end

noncomputable section

namespace Arithmetic.ExplicitHeights

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def FormsBounded (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  PairBounded g P T ∧ m + k + N ≤ g ∧ ∀ i, QuotOfSize g P.x (f i / P.logJacobian (P.x ∘ T) ^ m)

def LangBound (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), FormsBounded g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.truncCount y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

end Arithmetic.ExplicitHeights

end

noncomputable section

namespace Arithmetic.DivisorialModels

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting Arithmetic.ExplicitHeights

def IsDivisorialForm (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.logJacobian u ≠ 0 ∧ f / (P.x b ^ k * P.logJacobian u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

variable (G : ℕ → ℕ)

def LangVojtaWith : Prop :=
  LangBound (fun _ P m f => ∀ i, IsDivisorialForm P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

end Arithmetic.DivisorialModels

end

noncomputable section

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField Module Height IsDedekindDomain VojtaInequality.SchemeSetting VojtaInequality.EffectiveForm

structure Site (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] Site.field Site.charZero

variable {M r : ℕ}

def Site.Size (X : Site M) (g : ℕ) : Prop := ∀ b, AlgOfSize g (X.x ∘ X.T) (X.x b)

def Site.volume (X : Site M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det

def Site.IsSection (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), IsDivisorial ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.volume u ≠ 0 ∧ f / (X.x b ^ k * X.volume u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def count (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def Data (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ Bounded g (B j)) ∧ ∀ i, Bounded g (p i)

end Arithmetic.HeightTransfer

end

namespace Arithmetic.Hyperbolic

abbrev Space (n : ℕ) : Type := Fin n → ℂ

end Arithmetic.Hyperbolic

namespace Arithmetic.Hyperbolic

def NoEntireCurve {N : ℕ} (S : Set (Space N)) : Prop := ∀ f : ℂ → Space N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

end Arithmetic.Hyperbolic

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

variable {N : ℕ}

inductive Chain (S : Set (Space N)) : ℝ → Space N → Space N → Prop
  | refl (p : Space N) (c : ℂ) : c ≠ 0 → Chain S 0 p (c • p)
  | step (L : ℝ) (p : Space N) (X : ℂ → Space N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → Chain S L p (X 0) →
        Chain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def HyperbolicModulo (S Δ : Set (Space N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, Chain S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

end Arithmetic.Hyperbolic

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

end Arithmetic.Hyperbolic.Log

end

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height IsDedekindDomain Filter VojtaInequality.EffectiveForm HeightTransfer Hyperbolic

variable {M r s : ℕ}

def value {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def IsForm (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ Bounded g P

def cone {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, value θ y (E i) = 0) ∧ ∃ j, value θ y (B j) ≠ 0}

def boundary {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (value θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.Brody

end

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial NumberField Module Height VojtaInequality.SchemeSetting VojtaInequality.EffectiveForm HeightTransfer Hyperbolic Brody

def zerosAt {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, value θ y P = 0}

variable (G : ℕ → ℕ)

def LevelWith : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M)
  (f : Fin (X.n + 1) → X.K), Data g B e ![] → X.Size g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.IsSection B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def GeneralWith : Prop := ∀ (g M : ℕ) (X : Site M), M ≤ g → X.Size g → IsGeneralType ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SpecialWith : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : Site M, 0 < X.n ∧ X.Size (G g) ∧
    Specialises X.x y ∧ (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsGeneralType ℚ X.K X.n

def HyperbolicWith : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, IsForm g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), Exceptional g ![θ] →
    ∀ y ∈ zerosAt θ E, (NoEntireCurve (zerosAt (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      IsForm s a h ∧ value θ y h ≠ 0 ∧ HyperbolicModulo (zerosAt (σ θ) E) {x | value (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Level : Prop := LevelWith fun g => ack 19 (g + 5)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 6)

end Arithmetic.ProjectiveHeights

end

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial NumberField Module Height VojtaInequality.SchemeSetting VojtaInequality.EffectiveForm HeightTransfer Hyperbolic Brody

def LogGeneral {M r : ℕ} (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log.IsLogGeneralType (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def GeneralWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M),
  Data g B (fun _ => e) ![] → X.Size g → (∃ j, aeval X.x (B j) ≠ 0) → LogGeneral X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : Site M, 0 < X.n ∧ X.Size (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ LogGeneral X B e

def HyperbolicWith : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm g (a i) (E i)) → (∀ j, IsForm g e (B j)) → IsForm t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Exceptional g ![(θ : F)] →
    HyperbolicModulo (cone (σ θ) E B) {x | value (σ θ) x h = 0} → ∀ y ∈ cone (θ : F) E B, value (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 5)

end Arithmetic.LogarithmicHeights

end

namespace Arithmetic.VojtaInequality.SchemeSetting

abbrev SearchProcedure : Type := List (Bool × List ℕ)

namespace SearchProcedure

def val {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum

end SearchProcedure

end Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.SearchHeights

open NumberField Module Height VojtaInequality.SchemeSetting

def zerosOf {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List SearchProcedure) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def HyperbolicAlgorithm : Prop := ∃ f : (ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : SearchProcedure) (G H : List SearchProcedure) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G) →
    (∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H) →
    Hyperbolic.HyperbolicModulo (zerosOf θ N G \ {0}) (zerosOf θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ zerosOf t N G \ zerosOf t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SearchHeights

def LogFormsAreDivisorial : Prop := ∀ (P : AbcStatement.Pair) (m k : ℕ) (f : P.K),
  P.IsLogForm m k f → Arithmetic.DivisorialModels.IsDivisorialForm P m k f

def WithForms : Prop :=
  (Arithmetic.DivisorialModels.LangVojtaWith fun g => ack 17 (g + 5)) ∧ LogFormsAreDivisorial

def FromEquations : Prop :=
  Arithmetic.ProjectiveHeights.Level ∧ Arithmetic.ProjectiveHeights.General ∧ Arithmetic.ProjectiveHeights.Special ∧ Arithmetic.ProjectiveHeights.Hyperbolic ∧
    Arithmetic.LogarithmicHeights.General ∧ Arithmetic.LogarithmicHeights.Special ∧ Arithmetic.LogarithmicHeights.Hyperbolic

def ExplicitlyComputed : Prop := Arithmetic.SearchHeights.HyperbolicAlgorithm

def Statement : Prop := WithForms ∧ FromEquations ∧ ExplicitlyComputed

theorem statement : Statement := sorry

end BombieriLangHeights
```

### `BombieriLangConjecture.lean` (`228` lines, SHA-256 `9ce019f156c1238c`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangConjecture

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting NumberField Module

namespace Arithmetic.Special

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsPointOf (Y : Model k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

end Arithmetic.Special

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic

def HyperbolicFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

end Arithmetic.Hyperbolic

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | Special.IsPointOf Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

end Arithmetic.Hyperbolic.Log

end

def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧ Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)

def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite

def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness

theorem statement : Statement := sorry

end BombieriLangConjecture
```

### `BombieriLangHypersurface.lean` (`194` lines, SHA-256 `656d1e474e1d75ad`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangHypersurface

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

end

namespace Arithmetic.DivisorialModels

open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def OneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.DivisorialModels

namespace Arithmetic.ProjectiveHeights

open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def GeneralOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x →
        x b = 0 ∨ (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      IsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.ProjectiveHeights

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

end Arithmetic.VojtaInequality.SchemeSetting

def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)

def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)

def Statement : Prop := WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist

theorem statement : Statement := sorry

end BombieriLangHypersurface
```

## 5. Compiler-Verified `#check` Types (Lean 4.34.1)

```lean
BombieriLangHeights.Arithmetic.HeightTransfer.Site : ℕ → Type 1
BombieriLangHypersurface.Statement : Prop
Field.exists_primitive_element : ∀ (F : Type u_1) (E : Type u_2) [inst : Field F] [inst_1 : Field E]
  [inst_2 : Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E], ∃ α, F⟮α⟯ = ⊤
```
