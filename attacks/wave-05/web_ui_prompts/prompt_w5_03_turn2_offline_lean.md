# W5-03 Turn-2 Continuation — Offline-Sandbox Authorization (`DirectArrow_Subspace_Ridout.lean`)

**OFFLINE SANDBOX MODE AUTHORIZED:** Thank you for respecting the no-download rule — AND **excellent mathematical catch** on the weighted-approximation repair (`P ≥ 1 / (|x| y) ⇒ e ≤ |x/y| y^(-ε) ≤ 2 · coefficientNorm(f) · y^(-ε)`, giving `H ≤ y^2` and `leftHandSide = (e P · y^2 / H^2)^D ≤ (H^(-2) y^(-ε))^D ≤ H^(-(2 + ε/2) D)` matching `n' = 2t + 1`)!

Our host environment runs **pinned Lean `4.34.1` (`5045d005`) + full Mathlib `v4.34.1` (`d13f23b7`)** with precompiled unmodified `statements_only` `.oleans` locally in ~15 seconds and will return exact compiler diagnostics in Turn 3 if any minor Mathlib API repair is needed!

### Strict Turn-2 Rules
1. **Do NOT attempt to run `lean`, `lake`, `elan`, or `curl`**, and **NEVER** invoke any GitHub connector or external repository action. Do NOT decline for lack of a local Lean binary.
2. **Direct Archive Imports ONLY:** `import EffectiveSubspace` and `import EffectiveRidout`. Never edit archived modules, never re-declare copies of `Statement`, never reference `*.statement`.
3. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` on the locked theorem.
4. **CRITICAL KERNEL RULE:** Never trigger Lean 4's kernel `reduce_nat` on huge closed powers inside `singleBound` or `ridoutExplicit` (`16000`, `70`, `64`, etc.)! Prove all `Nat` threshold inequalities (`singleBound ... ≤ ridoutExplicit d t`) using **abstract `ℕ` helper lemmas** and `Nat.pow_le_pow_right` / `Nat.pow_le_pow_left`.
5. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** Print the **ENTIRE, COMPLETE, VERBATIM** `DirectArrow_Subspace_Ridout.lean` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/DirectArrow_Subspace_Ridout.lean`). Never use `.zip` bundles.

### Locked Target Signature (Prove Verbatim)
```lean
theorem effectiveSubspace_implies_effectiveRidout :
    EffectiveSubspace.Statement → EffectiveRidout.Statement
```

### Complete Proof Architecture (Incorporating Your Turn-1 Repair!)
1. Given `d ≥ 2`, `t : ℕ`, `f : Polynomial ℤ` (`f.natDegree = d`, irreducible over `ℚ`), `α : ℝ` (`aeval α f = 0`), `S : Finset ℕ` (`∀ l ∈ S, l.Prime`), coprime `x y : ℤ` (`x ≠ 0`, `0 < y`), and the large-`y` hypothesis `ridoutExplicit d t * (1 + log (coefficientNorm f) + logSum S) ≤ log y`:
2. Suppose for contradiction that `|α - x / y| * ∏ l ∈ S, (padicNorm l x * padicNorm l y) ≤ y ^ (-2 - 1 / (t + 1))`.
3. **Your repaired height bound (`H ≤ y^2`):** From `padicNorm l n ≥ 1 / |n|` (or product formula `∏ l ∈ S, padicNorm l x ≥ 1 / |x|` and `∏ l ∈ S, padicNorm l y ≥ 1 / y`), deduce `P ≥ 1 / (|x| * y)`, hence `e := |α - x / y| ≤ |x/y| * y^(-ε)`. Since `y^ε ≥ 2` (easily from `log y ≥ ridoutExplicit d t ≥ 2^16000`), `|α| ≤ coefficientNorm f` (Cauchy root bound) gives `|x/y| ≤ 2 * coefficientNorm f` and hence `max |x| y ≤ y^2` (even `|x| ≤ 2 * coefficientNorm f * y ≤ y^2`, so `H := max |x| y ≤ y^2`!).
4. **Construct the `EffectiveSubspace` input over `K = ℚ(α)` (dimension `n = 2`, degree `D = [K : ℚ] = d`):**
   - Build `K` in `Type 0` as `AdjoinRoot (f.map (Int.castRingHom ℚ))` with `[Field K]`, `[NumberField K]`, `finrank ℚ K = d`, and real embedding `σ₀ : K →+* ℝ` sending `AdjoinRoot.root` to `α`!
   - Take the 2 linear forms `L₀(X, Y) = X - α Y` and `L₁(X, Y) = Y` at `σ₀` (and `X, Y` at all other places / embeddings in `S_K = {v_∞} ∪ {v ∣ l : l ∈ S}`), with `R := 2` (or exact number of active places/forms needed in `EffectiveSubspace.lean` — match the exact signature of `EffectiveSubspace.Arithmetic.Roth.Subspace.ThresholdConclusion` in the attached TAR!).
   - Verify non-degeneracy (`det ≠ 0`), height bound on forms (`h_forms`), `n' = 2 * t + 1`, and your exact product estimate:
     `leftHandSide = (e * P * y^2 / H^2)^D ≤ (H^(-2) * y^(-ε))^D ≤ H^(-(2 + ε/2) * D)`!
5. **Symbolic threshold comparison:** Prove cleanly (without `reduce_nat`) that `singleBound ... * (1 + ... + logSum S) ≤ ridoutExplicit d t * (1 + log (coefficientNorm f) + logSum S) ≤ log y` so `EffectiveSubspace` fires and produces a proper subspace `V ⊂ K^2` (`dim V = 1`) containing `(x, y)` with `coeffHeight ≤ ...` — contradicting `α ∉ ℚ` (irreducibility of `f` of degree `d ≥ 2`) or bounding `y` below `ridoutExplicit d t`!

Print the **entire** `.lean` file verbatim inside ONE ```` ```lean ```` fence in your reply!
