# W4L-01 — Direct Lean 4.34.1 Proofs Importing `statements_only`: `AbcInequalityRelative ⇒ AbcInequalityFields` & `ErdosSzemeredi.ThreeSets ⇒ ManyTerms`

You have the attached `statements_only.tar` containing 41 unmodified Lean 4 statement files (`statements_only/statements_only/*.lean`).

## Mission (Strict Zero-Spec-Drift Lean 4.34.1 Formalization)

Build a Lean 4.34.1 + full Mathlib Lake project that places the **exact, byte-for-byte unmodified** archived files:
- `AbcInequalityRelative.lean`
- `AbcInequalityFields.lean`
- `ErdosSzemeredi.lean`

directly as importable modules (do NOT edit a single character of those files), and write a single file **`DirectArrow_AbcRel_Erdos.lean`** that directly imports them:

```lean
import AbcInequalityRelative
import AbcInequalityFields
import ErdosSzemeredi
```

and proves **BOTH** of the following exact verbatim theorems directly against the imported `statements_only` definitions:

1. **`abcRelative_implies_abcFields`:**
   ```lean
   theorem abcRelative_implies_abcFields :
       AbcInequalityRelative.Statement → AbcInequalityFields.Statement
   ```
   Prove all three conjuncts of `AbcInequalityFields.Statement`:
   - `AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees`
   - `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree`
   - `AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`
   by specializing `AbcInequalityRelative.RelativeForm` (to base field `ℚ` where `|discr ℚ| = 1`, `finrank ℚ ℚ = 1`) and `AbcInequalityRelative.AllDegrees` (`SlopeOneExplicit`), including exact Lean proofs that the duplicate height/radical/tower definitions in the two namespaces agree on all inputs!

2. **`erdos_threeSets_implies_manyTerms`:**
   ```lean
   theorem erdos_threeSets_implies_manyTerms :
       ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets →
       ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms
   ```
   Prove the telescoping proof for `A_0 = A \ {0}` (`m = |A_0|`): if both `h`-fold growth bounds fail, telescope additive and multiplicative ratios separately to pick bottleneck indices `i, j` (which may differ), apply `ThreeSets` to `(A_0, i A_0, A_0^(j))` with `N = m^(h-1)` and `n' + 1 = (h - 1)^2 * (n + 1)`, handle `A = {0}` and `m < T` cleanly, and prove the exact `tower 9` constant domination (`10^9 * h^4 * (n+1)^2 + d + 1`)!

## Strict Formal Verification Rules
1. **NO dummy wrappers, NO re-declared copies of `Statement`, NO `sorry`, NO `admit`, NO custom `axiom`.**
2. **NEVER reference `AbcInequalityRelative.statement`, `AbcInequalityFields.statement`, or `ErdosSzemeredi.statement`** (those are `sorry` placeholders). Your theorems must take the premise `Statement` as a hypothesis so `#print axioms abcRelative_implies_abcFields` and `#print axioms erdos_threeSets_implies_manyTerms` contain **ONLY** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and **ZERO `sorryAx`**!
3. Compile `DirectArrow_AbcRel_Erdos.lean` in your sandbox with Lean 4.34.1 + full Mathlib, run `#print axioms` on both main theorems (and every helper theorem), and verify **exit 0, 0 errors, 0 `sorryAx`**.
4. If either theorem hits a genuine Mathlib 4.34.1 API blocker that cannot be closed cleanly within your run, DO NOT use `sorry` or fake wrappers: finish the other theorem completely, prove every exact helper lemma cleanly, and state the remaining theorem with the minimal missing Mathlib lemma as an explicit hypothesis parameter (clearly documented in your report).

## Individual Deliverables ONLY (CRITICAL: NO `.zip` BUNDLES!)
Do NOT package outputs into any `.zip` or `.tar` archive (`.zip` downloads are blocked by browser policy). Produce **only individual downloadable files**:
1. `DirectArrow_AbcRel_Erdos.lean` — complete Lean 4.34.1 source importing the exact unmodified archive files.
2. `DirectArrow_AbcRel_Erdos.setup.json` — toolchain, Mathlib commit/version, compile exit code, and `#print axioms` output.
3. `W4L_01_DirectLean_Report.md` — concise summary of exact compiled theorems, axiom audit, any bridge lemmas proved, and exact compiler output.
