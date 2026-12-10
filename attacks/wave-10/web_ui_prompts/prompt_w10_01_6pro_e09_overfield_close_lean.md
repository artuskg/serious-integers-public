# Stage-B Wave 10 Campaign W10-01 (`6 Pro`, Live Lean `4.34.1` Formalization): Close `E09-Joint` `OverField` Unconditionally (`AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField`)

## 0. Custody, Environment & Strict Delivery Contract
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
- **Verify the TAR SHA-256 first**, extract read-only, and keep all 41 extracted `.lean` files byte-for-byte unchanged throughout.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke any external repo connector; NEVER deliver `.zip` bundles.
- **Live Lean `4.34.1` compilation:** Use the local pinned Lean `4.34.1` + Mathlib environment in your sandbox to compile your module against unmodified `AbcInequalityFields.lean` and `SzpiroConjectureSharp.lean` with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `maxHeartbeats 0`**.
- **Single-fence inline delivery (MANDATORY):** End your reply with **EXACTLY ONE** closed ```` ```lean ```` code block containing the complete, self-contained Lean file `DirectArrow_W10_E09_OverField_Complete.lean`, including `#print axioms` commands for every exported main theorem. Verify every theorem depends ONLY on subsets of `{propext, Classical.choice, Quot.sound}` and NEVER on `AbcInequalityFields.statement` or `SzpiroConjectureSharp.statement`.

---

## 1. Exact Mission & Locked `[lean-direct]` Target Signature

Wave 9 (`W9-05`) already verified all algebraic and real-variable ingredients of the `OverField` branch of `E09-Joint`:
- `AbcInequalityFields.AbcStatement.absoluteLogHeight` and `SzpiroConjectureSharp.AbcStatement.absoluteLogHeight` are definitionally equal (`rfl`).
- `GeneralisedSzpiroFieldSharpWith C → SzpiroFieldSharpWith C` holds immediately because `logMinDisc W ≤ naiveCurveHeight W`.
- The exact parameter specialization `n = 36 * m + 40` (`n + 2 = 36 * m + 42`) in `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` aligns the tower `2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)` and gives `6 * (1 + ε) / (1 - 5 * ε) = 6 + 1 / (m + 1)` with `6 / (1 - 5 * ε) ≤ 41 / 6 < 7` and `(5/2) log 1728 + (7/2) log 2 ≤ 67/2 < 72`.
- The **unified tame + wild integer inequality** holds with NO disjointness assumption on `e₂, e₃`:
  for nonnegative integers `A, B, D, e₂, e₃` with `T = 6 e₂ + 3 e₃`, short-model minimality `A < 4 + 4 e₂ + e₃ ∨ B < 6 + 5 e₂ + 3 e₃`, and ultrametric alternatives (`D + T = 3A ≤ 2B`, `D + T = 2B ≤ 3A`, or `3A = 2B ≤ D + T`),
  $$D - c + 6 r - 2 a - 3 b \le 6 f + T,$$
  where `a = max 0 (3A - D - T)`, `b = max 0 (2B - D - T)`, `c = max 0 (D + T - 3A)`, `r = if 3A = D + T ∧ 2B = D + T then 0 else 1`, and `f = if D = 0 then 0 else if A = 0 then 1 else 2`.
- The exceptional integer bounds hold unconditionally:
  - `c₄ = 0`: `B < 6 + 5 e₂ + 3 e₃ ∧ D + T = 2 B → D ≤ 6 (if D = 0 then 0 else 2) + 4 e₂ + 3 e₃`.
  - `c₆ = 0`: `A < 4 + 4 e₂ + e₃ ∧ D + T = 3 A → D ≤ 6 (if D = 0 then 0 else 2) + 6 e₂`.

**Your mission is to close the remaining local-model and `Height.logHeight₁` bridge and prove the FULL UNCONDITIONAL `[lean-direct]` theorem against the unmodified archive:**

```lean
theorem abcFields_implies_szpiroSharp_overField
    (habc : AbcInequalityFields.Statement) :
    SzpiroConjectureSharp.OverField
```

Together with its three component theorems at the exact archive constant `C d m := 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72`:
1. `abcFields_implies_generalisedSzpiroFieldSharp`
2. `abcFields_implies_szpiroFieldSharp`
3. `abcFields_implies_jInvariantHeightFieldSharp`

---

## 2. Pre-Flight Verified Proof Architecture (Zero Known Obstructions!)

Every step below has been pre-flight checked against unmodified `SzpiroConjectureSharp.lean`, `AbcInequalityFields.lean`, and Mathlib `v4.34.1`:

### Step A: Local Minimal Model Existence at EVERY `v : HeightOneSpectrum (𝓞 F)` (Including `minDiscOrd v W = 0`)
- Recall the literal archive definitions in `SzpiroConjectureSharp.Corollaries`:
  - `DivAt v x n := v.valuation F x ≤ WithZero.exp (-(n : ℤ))`
  - `IntegralAt v W := DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0`
  - `IsModelAt v W W' := (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'`
  - `minDiscOrd v W := sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}`
- Because `IsModelAt v W W'` is **purely local at `v`** and `W.Δ ≠ 0`:
  1. Produce a uniformizer-like element `π ∈ Fˣ` with `v.valuation F π = WithZero.exp (-1)` (e.g. from `v.intValuation_exists_uniformizer` / `IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer`).
  2. Scaling `W` by `C = ⟨π⁻ᵏ, 0, 0, 0⟩` for sufficiently large `k : ℕ` clears the finite `v`-denominators of `a₁, a₂, a₃, a₄, a₆`, giving an integral model `W₀` with `IsModelAt v W W₀` and `W₀.Δ ≠ 0`.
  3. Because `W₀.Δ ≠ 0` and `IntegralAt v W₀` implies `v.valuation F W₀.Δ ≤ 1`, its `v`-valuation is `WithZero.exp (-(m : ℤ))` for a finite `m : ℕ`, so `¬ DivAt v W₀.Δ (m + 1)`. Hence the `sInf` set in `minDiscOrd v W` is **ALWAYS NONEMPTY**!
  4. Therefore, for EVERY `v` and EVERY `W` with `W.Δ ≠ 0`, there exists a `v`-minimal model `W'` satisfying:
     - `IsModelAt v W W'`,
     - `v.valuation F W'.Δ = WithZero.exp (-(minDiscOrd v W : ℤ))`,
     - and if `minDiscOrd v W > 0` and `condExp v W = 1`, we can choose `W'` ALSO satisfying `¬ DivAt v W'.c₄ 1` (directly from the literal `if` branch of `condExp`!).
  5. Moreover, prove finite support: for all but finitely many `v`, `IntegralAt v W` and `v.valuation F W.Δ = 1`, hence `minDiscOrd v W = 0` and `condExp v W = 0`.

### Step B: Exact Short-Model Minimality Inequality (`A < 4 + 4 e₂ + e₃ ∨ B < 6 + 5 e₂ + 3 e₃`)
- Let `W'` be a `v`-minimal model of `W` (`v.valuation F W'.Δ = exp(-D)` with `D = minDiscOrd v W`), and let `A, B, e₂, e₃ : ℕ` be the `v`-adic orders of `W'.c₄`, `W'.c₆`, `(2 : F)`, `(3 : F)` (when `W'.c₄ ≠ 0`, `W'.c₆ ≠ 0`).
- **Pre-flight verified exact `WeierstrassCurve.VariableChange`:** In Mathlib `v4.34.1`, `C • W'` uses:
  - `a₁' = C.u⁻¹ * (W'.a₁ + 2 * C.s)`
  - `a₂' = C.u⁻¹ ^ 2 * (W'.a₂ - C.s * W'.a₁ + 3 * C.r - C.s ^ 2)`
  - `a₃' = C.u⁻¹ ^ 3 * (W'.a₃ + C.r * W'.a₁ + 2 * C.t)`
  - `a₄' = C.u⁻¹ ^ 4 * (W'.a₄ - C.s * W'.a₃ + 2 * C.r * W'.a₂ - (C.t + C.r * C.s) * W'.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t)`
  - `a₆' = C.u⁻¹ ^ 6 * (W'.a₆ + C.r * W'.a₄ + C.r ^ 2 * W'.a₂ + C.r ^ 3 - C.t * W'.a₃ - C.t ^ 2 - C.r * C.t * W'.a₁)`
- Take `C : WeierstrassCurve.VariableChange F` with `C.u = π` (`v.valuation F π = exp(-1)`), `C.r = -W'.b₂ / 12`, `C.s = -W'.a₁ / 2`, `C.t = -(W'.a₃ + (-W'.b₂ / 12) * W'.a₁) / 2`.
- Algebraically (checked symbolically, `char F = 0`), `C • W' = ⟨0, 0, 0, -π⁻⁴ * W'.c₄ / 48, -π⁻⁶ * W'.c₆ / 864⟩` and `(C • W').Δ = π⁻¹² * W'.Δ`!
- Therefore:
  - If `W'.c₄ ≠ 0 ∧ W'.c₆ ≠ 0` and BOTH `A ≥ 4 + 4 e₂ + e₃` AND `B ≥ 6 + 5 e₂ + 3 e₃`, then `IntegralAt v (C • W')` holds while `v.valuation F (C • W').Δ = exp(-(D - 12))` (note `D ≥ 12` follows from `c₄³ - c₆² = 1728 Δ` since `3 A ≥ 12 + 12 e₂ + 3 e₃ ≥ 12 + 6 e₂ + 3 e₃` and `2 B ≥ 12 + 10 e₂ + 6 e₃ ≥ 12 + 6 e₂ + 3 e₃`), contradicting `minDiscOrd v W = D`!
  - Same argument when `W'.c₄ = 0` (`B < 6 + 5 e₂ + 3 e₃`) and when `W'.c₆ = 0` (`A < 4 + 4 e₂ + e₃`)!
- Also verify `f ≤ condExp v W` directly from the literal definition of `condExp`:
  - `D = 0 → f = 0 = condExp v W`.
  - `D > 0 ∧ A = 0`: then `¬ DivAt v W'.c₄ 1`, so `condExp v W = 1 = f`.
  - `D > 0 ∧ A > 0`: if `condExp v W = 1`, we chose `W'` with `¬ DivAt v W'.c₄ 1`, so `A = 0` — contradiction! Hence `condExp v W = 2 = f`! (Note: this cleanly avoids any ambiguity about whether `W'` has `A = 0` vs `A > 0` when choosing the `v`-minimal model!)

### Step C: Exact Mathlib `v4.34.1` `Height.logHeight₁` & Place-Sum Decomposition
- In Mathlib `v4.34.1`, `Mathlib.NumberTheory.Height.NumberField.logHeight₁_eq` gives:
  `logHeight₁ x = (∑ v : InfinitePlace F, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace F, log⁺ (v x)`
- Verify and prove the exact identities connecting `Height.logHeight₁` to `SzpiroConjectureSharp.Corollaries` and `AbcInequalityFields.AbcStatement`:
  1. **Archimedean match:** `(∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) = ∑ v : InfinitePlace F, v.mult * log⁺ (v x)` (note `log⁺ r = Real.log (max 1 r)` for `r ≥ 0`).
  2. **Finite-place match:** Each `v : HeightOneSpectrum (𝓞 F)` corresponds to a `FinitePlace F` with `log⁺ (finitePlace(v) x) = (max 0 (-ord_v x) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)`.
  3. **Prime-norm sum formula:** For any `k : ℕ` (`k = 2` or `3`),
     `(∑ᶠ v : HeightOneSpectrum (𝓞 F), (ord_v (k : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = Real.log (k : ℝ)`.
     Hence `(∑ᶠ v, (6 * e₂ v + 3 * e₃ v : ℝ) * log (absNorm v)) / d = Real.log 1728`.
  4. **`h(jInv W) ≤ naiveCurveHeight W`:** At every finite `v`, on a `v`-minimal model `W'`, `v.valuation F W'.c₄ ≤ 1` and `jInv W = jInv W' = W'.c₄^3 / W'.Δ`, so `max(0, -ord_v (jInv W)) ≤ minDiscOrd v W`. Adding the identical archimedean sum gives `absoluteLogHeight (jInv W) ≤ naiveCurveHeight W`!
     - **Immediate payoff:** `GeneralisedSzpiroFieldSharpWith C → JInvariantHeightFieldSharpWith C` (in addition to `SzpiroFieldSharpWith C`)!
  5. **Comparison `h(x) ≤ naiveCurveHeight W + log 1728`** for `x = W.c₄^3 / (1728 * W.Δ) = jInv W / 1728`: from `logHeight₁_mul_le` + `logHeight₁ (1728⁻¹) / d = log 1728` + `h(jInv W) ≤ naiveCurveHeight W`.
  6. **Global summed local inequality** for `W.c₄ ≠ 0 ∧ W.c₆ ≠ 0`:
     Summing `wild_local_absorption` over the finite set of places where any term is nonzero, dividing by `d = finrank ℚ F > 0`, using `h_fin(x⁻¹) ≤ h(x)`, `h_fin((x-1)⁻¹) ≤ h(x - 1) ≤ h(x) + log 2`, and `h_∞(jInv W) = h_∞(1728 * x) ≤ h_∞(x) + log 1728` yields:
     `naiveCurveHeight W ≤ 6 * (h(x) - logarithmicRadical x) + 6 * logTameCond W + 2 * Real.log 1728 + 3 * Real.log 2`.
  7. **Apply `abc_on_curve` + `absorption_with_archive_budget`:** Closes `GeneralisedSzpiroFieldSharpWith C` for all `W` with `W.c₄ ≠ 0 ∧ W.c₆ ≠ 0`!

### Step D: Unconditional Closure of Exceptional Cases (`W.c₄ = 0` and `W.c₆ = 0`)
- Note `Real.log |(discr F : ℝ)| / d ≥ 0` (since `discr F : ℤ` is nonzero, so `|discr F| ≥ 1`, and `d = finrank ℚ F > 0`), `logTameCond W ≥ 0`, and `72 ≤ C d m`.
- If `W.c₄ = 0`: `jInv W = 0`, `h_∞(0) = 0`, `exceptional_c4_zero_orders` gives `naiveCurveHeight W = logMinDisc W ≤ 6 * logTameCond W + 4 * log 2 + 3 * log 3 ≤ (6 + 1/(m+1)) * (logTameCond W + log |discr F| / d) + C d m`.
- If `W.c₆ = 0`: `jInv W = 1728`, `h_∞(1728) = log 1728`, `exceptional_c6_zero_orders` gives `naiveCurveHeight W = logMinDisc W + log 1728 ≤ 6 * logTameCond W + 6 * log 2 + log 1728 ≤ (6 + 1/(m+1)) * (logTameCond W + log |discr F| / d) + C d m`.
- Combining `W.c₄ = 0`, `W.c₆ = 0`, and `W.c₄ ≠ 0 ∧ W.c₆ ≠ 0` closes `GeneralisedSzpiroFieldSharpWith C`, and hence ALL THREE conjuncts of `SzpiroConjectureSharp.OverField`!

---

## 3. Quality, Verification & Formatting Checklist
1. Keep your proof modular and fast (`maxHeartbeats 1600000` maximum; NEVER `maxHeartbeats 0`).
2. Compile cleanly with `0` errors and `0` warnings on your sandbox's Lean `4.34.1` + Mathlib `d13f23b7` against unmodified `AbcInequalityFields.lean` and `SzpiroConjectureSharp.lean`.
3. Run `#print axioms` on `abcFields_implies_szpiroSharp_overField` and all key exported theorems, verifying zero `sorryAx` and zero archive placeholder dependencies.
4. Keep your prose concise and factual (verify TAR SHA-256, report exact compiler & axiom-audit results), and include the complete compiled Lean module inside **EXACTLY ONE** closed ```` ```lean ```` fence at the end of your response.
