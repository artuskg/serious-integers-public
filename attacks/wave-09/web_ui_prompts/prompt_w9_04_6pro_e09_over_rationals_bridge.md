# Wave 9 Batch 2 — W9-04: Closing the Remaining `E09-Joint` Rational Bridges (`IsTateForm → W.Δ ≠ 0`, Local Radical `36·|c₄|·|c₆|·N`, Exceptional `c₄=0`/`c₆=0`, and `localIndex ≤ max 1 (v_p Δ)`)

You are attached to the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Hard Constraints
1. **Unmodified archive only:** Verify the attached TAR's SHA-256 (`fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) and leave all 41 extracted `.lean` files byte-for-byte untouched.
2. **NO external network/repo actions:** Do NOT run `lake`, `elan`, or `curl`, do NOT invoke any external repository connector, and do NOT emit `.zip` bundles.
3. **Inline Lean delivery:** Include ONE complete, self-contained, closed ```` ```lean ```` block for `DirectArrow_W9_E09_OverRationals_Bridge.lean` at the end of your reply. Use `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, and `set_option maxHeartbeats 1600000` (NEVER `maxHeartbeats 0`). Zero `sorry`, zero `admit`, zero custom `axiom`, and never reference `*.statement`.
4. **Honesty & precision:** If Lean is not installed in your sandbox, state explicitly that the module is uncompiled source; if Lean 4.34.1 + Mathlib (`d13f23b7`) is available, compile and run `#print axioms` on every public theorem. If any requested sub-claim hits a genuine mathematical or formalization boundary, prove what holds and state the exact remaining obstruction cleanly.

---

## Context: Exact State of `E09-Joint` (`AbcInequalityRationals → SzpiroConjectureSharp.OverRationals`)

We have already kernel-verified on Lean 4.34.1 + Mathlib (`d13f23b7`) against unmodified `SzpiroConjectureSharp.lean` and `AbcInequalityRationals.lean`:
- **Conjunct 1 → Conjunct 2 (unconditional):** `overRationals_conj1_implies_conj2` proves `max(|W.c₄|^3, W.c₆^2, 1728*|W.Δ|) ≤ B^12 → faltingsHeightInt W ≤ Real.log B` for every nonsingular `W : WeierstrassCurve ℤ`.
- **Conjunct 1 from single local radical bridge (`c₄ ≠ 0, c₆ ≠ 0`):** `abcRationals_implies_overRationals_conj1_of_local_bridge` proves that if `g = gcd(|W.c₄|^3, W.c₆^2)` satisfies
  $$g \cdot \operatorname{rad}\!\left(\frac{|W.c_4|^3}{g} \cdot \frac{W.c_6^2}{g} \cdot \frac{1728\,|W.\Delta|}{g}\right) \le 36 \, |W.c_4| \, |W.c_6| \, \operatorname{conductor}(W_{\mathbb{Q}}),$$
  then `AbcInequalityRationals.Statement` implies Conjunct 1 of `SzpiroConjectureSharp.OverRationals` at `B = sizeRoot (1 / ((n+5)+1)) (integerConstant (n+5)) (conductor (W.baseChange ℚ))`.
- **Wild minimality ceilings (unconditional):** For globally minimal nonsingular `W : WeierstrassCurve ℤ` with `W.c₄ ≠ 0, W.c₆ ≠ 0`, we already kernel-proved `¬ (2^22 ∣ g)` and `¬ (3^17 ∣ g)` (sharp at `W₂ = [0,0,0,8,64]` and `W₃ = [0,0,0,729,243]`).
- **Conjunct 3 arithmetic step (unconditional):** `tamagawa_divisor_bound_of_B` proves that if `∀ p prime, localIndex (W.baseChange ℤ_[p]) ≤ max 1 (|W.Δ|.factorization p)` and `localIndex = 1` at primes not dividing `Δ`, then `|W.Δ| ≤ B^12` implies `(tamagawaProduct W : ℝ) ≤ (2 * k)^(2^k) * B^(12 / k)` for all `k ≥ 1`. (Note: replacing `max 1` by `max 4` FAILS at `k = 8`; the true bound `c_p ≤ max 1 (v_p Δ)` holds for EVERY Kodaira type because `c_p = 4` only occurs for `I_n^*`, which has `v_p(Δ) ≥ 6 ≥ 4`!)

---

## Mission: Prove ALL Four Remaining Rational `E09-Joint` Bridges in `[lean-direct]` Lean 4.34.1

Import ONLY `Mathlib`, `SzpiroConjectureSharp`, and `AbcInequalityRationals`. Target the exact literal definitions in `SzpiroConjectureSharp.Corollaries` and `SzpiroConjectureSharp.Corollaries.ConductorCount` with ZERO proxy structs.

### Target 1: Complete Unconditional `IsTateForm W κ → W.Δ ≠ 0` Across ALL 9 Kodaira Symbols and ALL Primes `p ≥ 2`
Prove directly against `SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm`:
```lean
theorem isTateForm_disc_ne_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol)
    (h : SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W κ) :
    W.Δ ≠ 0
```
Also prove the exact upper bounds on `W.Δ.valuation` (or `(p : ℤ_[p]) ^ M ∤ W.Δ`) for every symbol, noting our verified sharp ceilings:
- `typeI n`: exact valuation `n` (all `p ≥ 2`).
- `typeII`: `v_p(Δ) ≤ 2` (`p ≥ 5`), `≤ 3` (`p = 3`), `≤ 4` (`p = 2`) — check exact values via explicit `ℤ_[p]` identities / finite `ZMod` trees!
- `typeIII`, `typeIV`, `typeIStar 0`, `typeIStar (n+1)` (`I_1^*: ≤ 8`, `I_2^*: ≤ 13`, `I_3^*: ≤ 12`, `I_n^*: ≤ n+10` at `p = 2`; `n + 6` at odd `p` — verify carefully at `p = 3` as well!), `typeIVStar`, `typeIIIStar`, `typeIIStar`.
- **Important computational care:** Avoid huge `decide` loops over `ZMod` that time out; factor polynomial identities cleanly (like the `I_2^*` identity `Δ = 4096 * H(y + 2x^2, t + 2xz, z^2 + 2w)`) so every case compiles in `< 5s`!
- Deduce the unrestricted all-symbol Ogg inequality `conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1` (and `1 ≤ conductorExponent E` whenever every integral model is singular mod `p`, plus `2 ≤ conductorExponent E` for additive reduction!).

### Target 2: Complete Local Radical Bridge `g · rad(abc) ≤ 36 · |c₄| · |c₆| · conductor(W)` for Globally Minimal Nonsingular `W` (`c₄ ≠ 0, c₆ ≠ 0`)
For globally minimal nonsingular `W : WeierstrassCurve ℤ` with `W.c₄ ≠ 0` and `W.c₆ ≠ 0`, prove the exact prime-by-prime valuation inequality:
Let `a = |W.c₄|^3 / g`, `b = W.c₆^2 / g`, `d = 1728 * |W.Δ| / g`, `g = Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)`.
At every prime `p`, with `g_p = v_p(g)`, `r_p = 1` if `p ∣ a * b * d` else `0`, `A_p = v_p(c₄)`, `B_p = v_p(c₆)`, `f_p = conductorExponent (W.baseChange ℚ_[p])`:
- **Tame primes (`p ≥ 5`):** Prove `g_p + r_p ≤ A_p + B_p + f_p`!
  - Good (`p ∤ Δ`): `g_p = 0`; if `p ∣ c₄ c₆` then `A_p + B_p ≥ 1 ≥ r_p`, else `p ∤ a b d` so `r_p = 0`.
  - Multiplicative (`p ∣ Δ, p ∤ c₄`): `g_p = 0, r_p = 1`; prove `1 ≤ f_p` directly from `oggValues` (`IsTateForm` with `W.Δ ≠ 0` and `W` minimal!).
  - Additive (`p ∣ Δ, p ∣ c₄`): prove `¬ (p^4 ∣ c₄ ∧ p^6 ∣ c₆)` from `IsGloballyMinimal W` (for `p ≥ 5`, scale by `u = p` after completing square/cube!), and prove `2 ≤ f_p` directly from `oggValues` (every Tate form of a curve with `p ∣ c₄ ∧ p ∣ Δ` has `f ≥ 2`!). Then finite case arithmetic gives `min(3 A_p, 2 B_p) + 1 ≤ A_p + B_p + 2`!
- **Wild primes (`p = 2` and `p = 3`):** Check AND prove the exact inequality `g_p + r_p ≤ A_p + B_p + f_p + 2` (since `36 = 2^2 · 3^2`)!
  - **CRITICAL CHECK:** Test EVERY minimal `(A_2, B_2)` with `g_2 ≤ 21` and `(A_3, B_3)` with `g_3 ≤ 16`! For instance, at `p = 2`, if `A_2 = 7, B_2 = 11` (`g_2 = 21, r_2 = 1`), we need `22 ≤ 18 + f_2 + 2`, i.e. `f_2 ≥ 2`. Does EVERY globally minimal curve with `A_2 + B_2 + 2 < g_2 + r_2` satisfy `f_2 ≥ g_2 + r_2 - A_2 - B_2 - 2` (specifically check `A_2 = 6, B_2 = 9 → g_2 = 18`, `A_2 = 7, B_2 = 10 → g_2 = 20`, `A_2 = 7, B_2 = 11 → g_2 = 21`, and similarly at `p = 3` for `A_3 = 5, B_3 = 8`, `A_3 = 6, B_3 = 8`, `A_3 = 7, B_3 = 8`)? Prove the exact required lower bounds on `conductorExponent` directly from `oggValues`!
  - Combine with `abcRationals_implies_overRationals_conj1_of_local_bridge`!

### Target 3: Unconditional Exceptional Cases `W.c₄ = 0` and `W.c₆ = 0` for `OverRationals` Conjunct 1
Prove directly (NO abc hypothesis needed!) that for globally minimal nonsingular `W : WeierstrassCurve ℤ`:
- If `W.c₄ = 0` (`j = 0`): bound `1728 * |W.Δ| = W.c₆^2` directly in terms of `conductor (W.baseChange ℚ)` (e.g. `1728 * |W.Δ| ≤ 6^12 * (36 * N)^6 ≤ B^12`!), verifying exact prime-by-prime exponents at `p = 2, 3` and `p ≥ 5`!
- If `W.c₆ = 0` (`j = 1728`): bound `1728 * |W.Δ| = |W.c₄|^3` directly in terms of `conductor (W.baseChange ℚ)` (`≤ B^12`)!

### Target 4: Audit & Prove Local Tamagawa Index Bound `localIndex (W.baseChange ℤ_[p]) ≤ max 1 (|W.Δ|.factorization p)`
Directly inspect `SzpiroConjectureSharp.Corollaries.nonsingularPoints` and `SzpiroConjectureSharp.Corollaries.localIndex` (lines 221–227 of `SzpiroConjectureSharp.lean`):
1. Prove `localIndex (W.baseChange ℤ_[p]) = 1` whenever `p ∤ W.Δ` (good reduction: every point is nonsingular, so `nonsingularPoints W = Set.univ`!).
2. Prove `localIndex (W.baseChange ℤ_[p]) ≤ max 1 (|W.Δ|.factorization p)` for multiplicative reduction (and as many additive Kodaira types as cleanly formalize in Lean 4.34.1!), OR if the full Néron component-group / Kodaira-Néron index theorem for `localIndex` requires deeper Hensel/filtration machinery, formalize the exact proved cases (good reduction, `I_1`, `I_n` split/nonsplit via `p`-adic valuation of the singular point, etc.) and state the exact formal boundary clearly!
3. If Targets 1 + 2 + 3 + 4 all close, assemble the COMPLETE `[lean-direct]` theorem:
   ```lean
   theorem abcRationals_implies_overRationals :
       AbcInequalityRationals.Statement → SzpiroConjectureSharp.OverRationals
   ```
   (or if Target 4 remains partial, assemble the COMPLETE unconditional theorem proving Conjunct 1 ∧ Conjunct 2 of `OverRationals` for ALL globally minimal nonsingular `W : WeierstrassCurve ℤ`, PLUS the conditional Conjunct 3 bridge!).

Include explicit `#print axioms` commands for every public theorem at the bottom of `DirectArrow_W9_E09_OverRationals_Bridge.lean`.
