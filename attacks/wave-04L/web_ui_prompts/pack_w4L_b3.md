# Verified Lean 4.34.1 + Mathlib Context Package (`w4L_b3_subspace_polyabc`)

- **Pinned Toolchain:** `Lean 4.34.1` (`commit 5045d0056413266e57c625dcd7c365b10e377c52`)
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Imported Unmodified Archive Modules:** `EffectiveSubspace.lean`

## 1. Strict Specification Integrity Rules
1. **Direct Archive Imports ONLY:** Import the unmodified `statements_only` modules verbatim (`import EffectiveSubspace`). Never edit them and never re-declare copies of `Statement`.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `*.statement`. Take `Foo.Statement` as an explicit hypothesis.
3. **Mandatory Non-Vacuity & Falsifiability Witnesses** for any newly introduced structure or predicate (`exists_nontrivial_satisfier` & `exists_counterexample_without_key_hyp`).
4. **No External Connectors / GitHub Actions:** NEVER invoke any GitHub connector, external tool, PR, branch, or remote repository action. Write local deliverable files only.
5. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do NOT attempt to invoke `lake`, `elan`, or `curl` (this sandbox has no Lean binary or outbound network). Write the cleanest complete Lean 4.34.1 proof directly using the verified signatures below; the host will compile it locally in ~10s against full Mathlib `v4.34.1` and return exact compiler diagnostics if a Turn-2 refinement is needed.

## 2. Cross-File Duplicate-Definition Diff Table

_No shared local definition names across the selected modules._

## 3. Verbatim Archived Module Sources

### `EffectiveSubspace.lean` (`77` lines, SHA-256 `6d271723b7914849`)
```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace EffectiveSubspace

section

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end Arithmetic.Roth.Subspace

end

end

namespace Arithmetic.Roth.Subspace

def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

end Arithmetic.Roth.Subspace

namespace ExplicitBounds.SubspaceTheorem

open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

open _root_.NumberField Module

def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)

end ExplicitBounds.SubspaceTheorem

def Statement : Prop :=
  ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound

theorem statement : Statement := sorry

end EffectiveSubspace
```

## 5. Compiler-Verified `#check` Types (Lean 4.34.1)

```lean
NumberField.rootDiscr_def : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K],
  NumberField.rootDiscr K = ↑|NumberField.discr K| ^ (↑(Module.finrank ℚ K))⁻¹
NumberField.rootDiscr_rat : NumberField.rootDiscr ℚ = 1
Rat.ringOfIntegersEquiv : NumberField.RingOfIntegers ℚ ≃+* ℤ
Rat.ringOfIntegersEquiv_apply_coe : ∀ (z : NumberField.RingOfIntegers ℚ),
  ↑(Rat.ringOfIntegersEquiv z) = (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) z
Rat.ringOfIntegersEquiv_symm_apply_coe : ∀ (x : ℤ), ↑(Rat.ringOfIntegersEquiv.symm x) = ↑x
Rat.infinitePlace : NumberField.InfinitePlace ℚ
Rat.infinitePlace_apply : ∀ (v : NumberField.InfinitePlace ℚ) (x : ℚ), v x = ↑|x|
Rat.isReal_infinitePlace : Rat.infinitePlace.IsReal
@NumberField.InfinitePlace.IsReal.mult_eq_one : ∀ {K : Type u_1} [inst : Field K] {w : NumberField.InfinitePlace K},
  w.IsReal → w.mult = 1
@NumberField.FinitePlace.equivHeightOneSpectrum : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      NumberField.FinitePlace K ≃ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)
@NumberField.FinitePlace.mk_apply : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : K),
  (NumberField.FinitePlace.mk v) x = ‖(NumberField.FinitePlace.embedding v) x‖
@NumberField.FinitePlace.norm_embedding : ∀ {K : Type u_1} [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : K),
  ‖(NumberField.FinitePlace.embedding v) x‖ = (NumberField.HeightOneSpectrum.adicAbv K v) x
NumberField.FinitePlace.norm_le_one : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ ≤ 1
NumberField.FinitePlace.norm_eq_one_iff_notMem : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ = 1 ↔ x ∉ v.asIdeal
NumberField.FinitePlace.norm_lt_one_iff_mem : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ < 1 ↔ x ∈ v.asIdeal
@NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (v : NumberField.FinitePlace K) {x : NumberField.RingOfIntegers K},
  x ≠ 0 → v ↑x * ↑(Ideal.absNorm v.maximalIdeal.asIdeal) ^ multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) = 1
@NumberField.FinitePlace.prod_eq_inv_abs_norm : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K] {x : K},
  x ≠ 0 → ∏ᶠ (w : NumberField.FinitePlace K), w x = ↑|(Algebra.norm ℚ) x|⁻¹
@NumberField.prod_abs_eq_one : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K] {x : K},
  x ≠ 0 → (∏ w, w x ^ w.mult) * ∏ᶠ (w : NumberField.FinitePlace K), w x = 1
Module.finrank_self : ∀ (R : Type u_1) [inst : Semiring R] [StrongRankCondition R], Module.finrank R R = 1
@Real.log_prod : ∀ {α : Type u_1} {s : Finset α} {f : α → ℝ},
  (∀ x ∈ s, f x ≠ 0) → Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i)
Real.log_exp : ∀ (x : ℝ), Real.log (Real.exp x) = x
@Real.exp_le_exp : ∀ {x y : ℝ}, Real.exp x ≤ Real.exp y ↔ x ≤ y
```
