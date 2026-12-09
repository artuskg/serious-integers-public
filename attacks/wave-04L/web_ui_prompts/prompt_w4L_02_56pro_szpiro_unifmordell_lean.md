# W4L-02 — Direct Lean 4.34.1 Proofs Importing `statements_only`: `SzpiroConjectureSharp ⇒ SzpiroConjecture` & `UniformMordellCountSharp ⇒ UniformMordellCount`

You have the attached `statements_only.tar` containing 41 unmodified Lean 4 statement files (`statements_only/statements_only/*.lean`).

## Mission (Strict Zero-Spec-Drift Lean 4.34.1 Formalization)

Build a Lean 4.34.1 + full Mathlib Lake project that places the **exact, byte-for-byte unmodified** archived files:
- `SzpiroConjectureSharp.lean`
- `SzpiroConjecture.lean`
- `UniformMordellCountSharp.lean`
- `UniformMordellCount.lean`

directly as importable modules (do NOT edit a single character of those files), and write a single file **`DirectArrow_Szpiro_UnifMordell.lean`** that directly imports them:

```lean
import SzpiroConjectureSharp
import SzpiroConjecture
import UniformMordellCountSharp
import UniformMordellCount
```

and proves **BOTH** of the following exact verbatim full-file theorems directly against the imported `statements_only` definitions:

1. **`szpiroSharp_implies_szpiro`:**
   ```lean
   theorem szpiroSharp_implies_szpiro :
       SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement
   ```
   Prove both conjuncts (`OverField` and `OverRationals`, checking every single conjunct inside `SzpiroConjecture.Statement`), including exact Lean proofs identifying all duplicated definitions between `SzpiroConjectureSharp` and `SzpiroConjecture` (`WeierstrassCurve` invariants, `IsGloballyMinimal`, `conductor`, `faltingsHeightInt`, `tamagawaProduct`, `sizeRoot`, and the exact monotonicity/domination of the explicit constants across all `n : ℕ` and all number fields `F`).

2. **`uniformMordellSharp_implies_uniformMordell`:**
   ```lean
   theorem uniformMordellSharp_implies_uniformMordell :
       UniformMordellCountSharp.Statement → UniformMordellCount.Statement
   ```
   Prove exact equivalence between the `SmoothCurve` structures/point cardinalities in `UniformMordellCountSharp` and `UniformMordellCount` (if identical/transportable) and the exact Ackermann/jump domination `ack 11 (b + 5) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b` for every `b : ℕ`!

## Strict Formal Verification Rules
1. **NO dummy wrappers, NO re-declared copies of `Statement`, NO `sorry`, NO `admit`, NO custom `axiom`.**
2. **NEVER reference `*.statement`** (those are `sorry` placeholders). Your theorems must take the premise `Statement` as a hypothesis so `#print axioms` on both main theorems contains **ONLY** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and **ZERO `sorryAx`**!
3. Compile `DirectArrow_Szpiro_UnifMordell.lean` in your sandbox with Lean 4.34.1 + full Mathlib, run `#print axioms` on every theorem, and verify **exit 0, 0 errors, 0 `sorryAx`**.
4. If either theorem hits a genuine Mathlib 4.34.1 API blocker (or a subtle definitional mismatch between the two archived files' duplicate definitions), DO NOT use `sorry` or fake wrappers: diagnose the exact Lean type obstruction, prove the maximum possible without `sorry`, and isolate any missing bridge as an explicit named hypothesis parameter.

## Individual Deliverables ONLY (CRITICAL: NO `.zip` BUNDLES!)
Do NOT package outputs into any `.zip` or `.tar` archive (`.zip` downloads are blocked by browser policy). Produce **only individual downloadable files**:
1. `DirectArrow_Szpiro_UnifMordell.lean` — complete Lean 4.34.1 source importing the exact unmodified archive files.
2. `DirectArrow_Szpiro_UnifMordell.setup.json` — toolchain, Mathlib commit/version, compile exit code, and `#print axioms` output.
3. `W4L_02_DirectLean_Report.md` — concise summary of exact compiled theorems, axiom audit, any definitional-transport lemmas proved, and exact compiler output.
