# W4L-04 — Direct Lean 4.34.1 Proofs Importing `statements_only`: `EffectiveSubspace ⇒ poly-abc` & `EffectiveSubspace ⇒ EffectiveRidout`

You have the attached `statements_only.tar` containing 41 unmodified Lean 4 statement files (`statements_only/statements_only/*.lean`).

## Mission (Strict Zero-Spec-Drift Lean 4.34.1 Formalization)

Build a Lean 4.34.1 + full Mathlib Lake project that places the **exact, byte-for-byte unmodified** archived files:
- `EffectiveSubspace.lean`
- `EffectiveRidout.lean`

directly as importable modules (do NOT edit a single character of those files), and write a single file **`DirectArrow_Subspace_Ridout_PolyAbc.lean`** that directly imports them:

```lean
import EffectiveSubspace
import EffectiveRidout
```

and proves **BOTH** of the following exact theorems directly against the imported `statements_only` definitions:

1. **`effectiveSubspace_implies_polyAbc` (Fable's Theorem 1.1 directly from `EffectiveSubspace.Statement`):**
   ```lean
   theorem effectiveSubspace_implies_polyAbc :
       EffectiveSubspace.Statement →
       ∀ a b c : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b = c →
         Real.log (b : ℝ) ≤
           max 144 ((EffectiveSubspace.ExplicitBounds.SubspaceTheorem.singleBound 2 3 1 0 : ℝ) *
             (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ))))
   ```
   **Proof outline (already verified):** Apply `EffectiveSubspace.Statement` over `K = ℚ` (`finrank ℚ ℚ = 1`, `|discr ℚ| = 1`) with `r = 2`, `R = 3`, `n = 0`, linear forms `L = [X, Y, X + Y]` (so `listHeight L = 0`), moving finite places `T = {v_p : p ∣ a b c}`, point `x = (a, b)`, and place assignments choosing `(X, Y)` at `∞` (or the optimal pair) and at each `p ∈ T` choosing the two forms among `{X, Y, X + Y}` where the prime `p` divides the unique form (coprimality ensures `p` divides at most one of `a, b, c`, giving `leftHandSide = 1 / (b^2 * c) ≤ exp(-3 * log b)`!). Any nonzero hyperplane `y ⬝ᵥ (a, b) = 0` over `ℚ` has `affineHeight y = log b`, contradicting `affineHeight y ≤ 4^2 * 3^2 * 1 = 144` whenever `log b > 144`!

2. **`effectiveSubspace_implies_effectiveRidout` (`R7`, full-file implication):**
   ```lean
   theorem effectiveSubspace_implies_effectiveRidout :
       EffectiveSubspace.Statement → EffectiveRidout.Statement
   ```
   **Proof outline (already verified):** For any degree `d ≥ 2` irreducible `f ∈ ℤ[X]`, real root `α`, finite set of primes `S`, and coprime `x ≠ 0, y > 0` violating `EffectiveRidout`, pass to the splitting field `K` of `f` (`[K:ℚ] ≤ d!`), apply `EffectiveSubspace.Statement` with `r = 2`, `n' = 2t + 1`, forms including `X - σ_w^{-1}(α) Y` at infinite places and coordinate forms at primes above `S`, verify `H = max(|x|, y) ≤ 2 (‖f‖_1 + 1) y`, verify `singleBound` + discriminant + form heights fit under `EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t`, and derive the hyperplane height contradiction!

## Strict Formal Verification Rules
1. **NO dummy wrappers, NO re-declared copies of `Statement`, NO `sorry`, NO `admit`, NO custom `axiom`.**
2. **NEVER reference `EffectiveSubspace.statement` or `EffectiveRidout.statement`** (those are `sorry` placeholders). Your theorems must take `EffectiveSubspace.Statement` as an explicit hypothesis so `#print axioms` contains **ONLY** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and **ZERO `sorryAx`**!
3. Compile `DirectArrow_Subspace_Ridout_PolyAbc.lean` in your sandbox with Lean 4.34.1 + full Mathlib and run `#print axioms` on every theorem.
4. **Priority & Honest Partial-Progress Rule:** Prioritize closing **`effectiveSubspace_implies_polyAbc`** 100% unconditionally first (it works purely over `K = ℚ` — NO splitting fields needed!), and then close as much of **`effectiveSubspace_implies_effectiveRidout`** as possible with zero `sorry` (if a splitting-field valuation/discriminant lemma hits a genuine Mathlib 4.34.1 API blocker, isolate that exact lemma as an explicit named hypothesis rather than using `sorry`!).

## Individual Deliverables ONLY (CRITICAL: NO `.zip` BUNDLES!)
Do NOT package outputs into any `.zip` or `.tar` archive (`.zip` downloads are blocked by browser policy). Produce **only individual downloadable files**:
1. `DirectArrow_Subspace_Ridout_PolyAbc.lean` — complete Lean 4.34.1 source importing the exact unmodified archive files.
2. `DirectArrow_Subspace_Ridout_PolyAbc.setup.json` — toolchain, Mathlib commit/version, compile exit code, and `#print axioms` output.
3. `W4L_04_DirectLean_Report.md` — concise summary of exact compiled theorems, axiom audit, honest boundary of what compiled unconditionally, and exact compiler output.
