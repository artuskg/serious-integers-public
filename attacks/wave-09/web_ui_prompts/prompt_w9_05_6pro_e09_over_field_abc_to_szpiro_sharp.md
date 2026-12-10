# Wave 9 Batch 2 — W9-05: Full `[lean-direct]` Proof of `AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField`

You are attached to the unmodified December 8, 2026 `statements_only.tar` archive (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Hard Constraints
1. **Unmodified archive only:** Verify the attached TAR's SHA-256 (`fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) and leave all 41 extracted `.lean` files byte-for-byte untouched.
2. **NO external network/repo actions:** Do NOT run `lake`, `elan`, or `curl`, do NOT invoke any external repository connector, and do NOT emit `.zip` bundles.
3. **Inline Lean delivery:** Include ONE complete, self-contained, closed ```` ```lean ```` block for `DirectArrow_W9_E09_OverField_AbcToSzpiroSharp.lean` at the end of your reply. Use `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, and `set_option maxHeartbeats 1600000` (NEVER `maxHeartbeats 0`). Zero `sorry`, zero `admit`, zero custom `axiom`, and never reference `*.statement`.
4. **Honesty & precision:** If Lean is not installed in your sandbox, state explicitly that the module is uncompiled source; if Lean 4.34.1 + Mathlib (`d13f23b7`) is available, compile and run `#print axioms` on every public theorem. If any single local lemma (e.g., wild-prime minimality over an arbitrary number field `F`) hits an obstruction or needs extra precision, prove everything cleanly and report any exact boundary honestly.

---

## Core Mathematical Insight (Exact Archive Constant Alignment!)

Compare the two unmodified archive files directly:
1. **`AbcInequalityFields.lean` (lines 64–70):**
   ```lean
   def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ,
     SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)
   ```
   where `SharpInequalityAt d ε C` states: for every number field `F` of degree `d` and `x : F` with `x ≠ 0, x ≠ 1`,
   $$\mathrm{absoluteLogHeight}(x) \le (1 + \varepsilon)\left(\mathrm{logarithmicRadical}(x) + \frac{\log |\mathrm{discr}(F)|}{d}\right) + C.$$
2. **`SzpiroConjectureSharp.lean` (lines 112–129, 236–240):**
   `OverField` requires, at the EXACT constant
   $$C(d, m) = 7 \cdot 2^{2^{(d+3)!^{160}\,(36m + 42)^2}} + 72,$$
   ALL THREE conjuncts for every number field `F` of degree `d`, every `m : ℕ`, and every nonsingular `W : WeierstrassCurve F` (`W.Δ ≠ 0`):
   - **`SzpiroFieldSharpWith C`:**
     $$\mathrm{logMinDisc}(W) \le \left(6 + \frac{1}{m+1}\right)\left(\mathrm{logTameCond}(W) + \frac{\log |\mathrm{discr}(F)|}{d}\right) + C(d, m)$$
   - **`JInvariantHeightFieldSharpWith C`:**
     $$\mathrm{absoluteLogHeight}(j(W)) \le \left(6 + \frac{1}{m+1}\right)\left(\mathrm{logTameCond}(W) + \frac{\log |\mathrm{discr}(F)|}{d}\right) + C(d, m)$$
   - **`GeneralisedSzpiroFieldSharpWith C`:**
     $$\mathrm{naiveCurveHeight}(W) \le \left(6 + \frac{1}{m+1}\right)\left(\mathrm{logTameCond}(W) + \frac{\log |\mathrm{discr}(F)|}{d}\right) + C(d, m)$$

**Notice the EXACT parameter alignment:**
Set **`n = 36 * m + 40`**, so `n + 2 = 36 * m + 42` and $\varepsilon = \frac{1}{n + 1} = \frac{1}{36m + 41}$!
Then:
- $\frac{6(1 + \varepsilon)}{1 - 5\varepsilon} = 6 + \frac{36\varepsilon}{1 - 5\varepsilon} = 6 + \frac{36}{36m + 36} = \mathbf{6 + \frac{1}{m + 1}}$ **EXACTLY!**
- $\frac{6}{1 - 5\varepsilon} = \frac{6(36m + 41)}{36m + 36} \le \frac{6 \cdot 41}{36} = \frac{41}{6} < \mathbf{7}$!
- And crucially, **`OverField` uses ZERO $p$-adic Tate algorithm, ZERO `localIndex`, and ZERO `curveArea`!** It uses ONLY `minDiscOrd v W`, `condExp v W` (literal tame conductor exponent `0 / 1 / 2`!), `jInv W = W.c₄^3 / W.Δ`, `absoluteLogHeight`, `logarithmicRadical`, and `naiveCurveHeight` — all directly defined in the two imported archive files!

---

## Target Theorem (Exact Unmodified Archive Signature)

Import ONLY `Mathlib`, `AbcInequalityFields`, and `SzpiroConjectureSharp`. Prove:
```lean
theorem abcFields_implies_szpiroSharp_overField :
    AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField
```

### Mandatory Mathematical & Formalization Sub-Targets (Verify Every Constant!)

1. **Relationship Among the Three Height Quantities:**
   - First check directly against `SzpiroConjectureSharp.Corollaries.naiveCurveHeight` and `AbcInequalityFields.AbcStatement.absoluteLogHeight` (Mathlib `Height.logHeight₁`):
     - Does `logMinDisc W ≤ naiveCurveHeight W` hold unconditionally? (Verify `log (max 1 ‖σ (jInv W)‖) ≥ 0`!)
     - Compare `absoluteLogHeight (jInv W)` with `naiveCurveHeight W`!
       Recall `logHeight₁ (j) = ∑ σ, log (max 1 ‖σ j‖) + ∑_v max(0, -v(j)) * log N(v)`.
       At EVERY finite place `v`, for a minimal model `W'` at `v` (attaining `minDiscOrd v W`), since `j(W') = W'.c₄^3 / W'.Δ` and `W'.c₄` is `v`-integral (`DivAt v W'.c₄ 0`), we have:
       $$-v(j(W)) = v(W'.\Delta) - 3 v(W'.c_4) \le v(W'.\Delta) = \mathrm{minDiscOrd}\,v\,W!!$$
       Therefore, **`absoluteLogHeight (jInv W) ≤ naiveCurveHeight W` HOLDS UNCONDITIONALLY!!**
     - **HUGE SIMPLIFICATION:** Both `SzpiroFieldSharpWith C` AND `JInvariantHeightFieldSharpWith C` follow IMMEDIATELY in 5 lines from **`GeneralisedSzpiroFieldSharpWith C`**! Verify this completely in Lean!

2. **Exact Local $v$-adic Analysis (`minDiscOrd v W`, `condExp v W`, `v(x)`, `v(x - 1)`) for $x = j(W) / 1728$:**
   Wait: check the sign carefully! Since $W.c_4^3 - W.c_6^2 = 1728\,W.\Delta$:
   - Setting $x := \frac{W.c_4^3}{1728\,W.\Delta} = \frac{j(W)}{1728}$, we have $x - 1 = \frac{W.c_6^2}{1728\,W.\Delta}$ (so $x \ne 0 \iff c_4 \ne 0$, and $x \ne 1 \iff c_6 \ne 0$).
   - **Check carefully how `minDiscOrd v W` relates to `v(x)`, `v(x-1)`, and `condExp v W` at EVERY finite place `v : HeightOneSpectrum (𝓞 F)`:**
     - **Case A: Tame places (`v ∤ 6`, i.e., `v.valuation F 2 = 1 ∧ v.valuation F 3 = 1`):**
       - Remember `IsModelAt v W W'` allows ANY `C : VariableChange F` with `IntegralAt v (C • W)` (over the localization `𝓞_{F,v}`, which IS a DVR even when `𝓞 F` is NOT a PID — check carefully using `v.valuation F` and uniformizers in `F`!).
       - Prove that at a tame place `v ∤ 6`, a minimal model `W'` at `v` satisfies `¬ (DivAt v W'.c₄ 4 ∧ DivAt v W'.c₆ 6)` (since completing the square & cube in `F` uses only division by `2` and `3`, both `v`-units, and scaling by `u = π_v` decreases `v(Δ)` by `12`!).
       - Deduce the EXACT local inequality at every tame place `v ∤ 6`:
         - If `minDiscOrd v W = 0` (`condExp = 0`): `v(x) = v(c₄^3/Δ) ≤ 1` and `v(x-1) ≤ 1` (Wait: `v(x) < 1` if `v(c₄) > 0`, which puts `v` in `logarithmicRadical x`! So be CAREFUL: `v(x) ≠ 1 ∨ v(x-1) ≠ 1` ALSO includes good-reduction places where `v ∣ c₄` or `v ∣ c₆`!!).
         - **WAIT — CHECK THE GOOD-REDUCTION `v ∣ c₄` / `v ∣ c₆` TRAP!!**
           This is the classic Szpiro-from-abc subtlety over number fields (where `x = j / 1728` has zeros at primes dividing `c₄` and `x - 1` has zeros at primes dividing `c₆`, which are NOT in `logTameCond W`, ONLY in `logarithmicRadical x`!).
           Recall how `h(x)` handles those primes:
           - At a place `v` with `minDiscOrd = 0` and `v(c₄) > 0`: `v(x) = v(c₄)^3 ≤ π_v^3` contributes `+1 · log N(v)` to `logarithmicRadical(x)` AND contributes `+3 v(c₄) log N(v)` to `h(1/x) = h(x)` — WAIT: in `1/x = 1728 Δ / c₄^3`, the pole is `3 v(c₄) ≥ 3`!
           - Even better: compare **`h(x)`**, **`h(x) + h(x-1)`**, or the standard **1/6 + 1/2 + 1/3** (or **5/6**) local absorption inequality:
             At EVERY place `v` where `v(x) ≠ 1 ∨ v(x - 1) ≠ 1`, let $a_v = \max(0, \operatorname{ord}_v(x))$, $b_v = \max(0, \operatorname{ord}_v(x-1))$, $c_v = \max(0, -\operatorname{ord}_v(x))$ (note $\operatorname{ord}_v(x) < 0 \iff \operatorname{ord}_v(x-1) = \operatorname{ord}_v(x) < 0$!).
             - If $a_v > 0$: since $x = c_4^3 / (1728 \Delta)$, $a_v = 3 \operatorname{ord}_v(c_4) - \operatorname{ord}_v(1728 \Delta)$. For tame $v$ with good reduction ($\operatorname{ord}_v(\Delta) = 0$), **$3 \mid a_v$ so $a_v \ge 3$**, hence `1 ≤ (1/3) * a_v`!
             - If $b_v > 0$: for tame $v$ with good reduction, **$2 \mid b_v$ so $b_v \ge 2$**, hence `1 ≤ (1/2) * b_v`!
             - Summing over ALL finite places `v` gives:
               $$\sum_{v : \text{good},\; v(x)\ne 1 \lor v(x-1)\ne 1} \log N(v) \le \frac{1}{3} \sum_{v} a_v \log N(v) + \frac{1}{2} \sum_v b_v \log N(v) \le \left(\frac{1}{3} + \frac{1}{2}\right) d \cdot h(x) + \text{arch/wild} = \mathbf{\frac{5}{6} d \cdot h(x)}!!$$
             - **BINGO!! THAT'S LITERALLY WHERE `1 - (1 + ε) * (5/6) = (1 - 5ε) / 6` COMES FROM!!**
               Check the algebra:
               - $h(x) \le (1 + \varepsilon)(\operatorname{rad}_F(x) + \log|\mathrm{discr}(F)|/d) + C_{\mathrm{abc}}$
               - $\operatorname{rad}_F(x) \le \frac{5}{6} h(x) + \mathrm{logTameCond}(W) + (\text{wild/arch correction})$ — WAIT: check the exact coefficient of `h(x)` vs `h(1 - x)`!
               - Note: `∑ a_v log N(v) / d ≤ h(1/x) = h(x)`, and `∑ b_v log N(v) / d ≤ h(1/(x-1)) = h(x - 1) ≤ h(x) + log 2`!
               - So $\operatorname{rad}_F(x) \le \frac{1}{3} h(x) + \frac{1}{2}(h(x) + \log 2) + \text{bad places}$ = $\mathbf{\frac{5}{6} h(x) + \frac{1}{2}\log 2 + \text{bad places}}$!!
               - Plugging into `SharpInequalityFixedDegree`:
                 $$h(x) \le (1 + \varepsilon)\left(\frac{5}{6} h(x) + \mathrm{logTameCond}(W) + \frac{\log|\mathrm{discr}(F)|}{d} + \text{const}\right) + C_{\mathrm{abc}}$$
                 $$\implies \frac{1 - 5\varepsilon}{6} h(x) \le (1 + \varepsilon)\left(\mathrm{logTameCond}(W) + \frac{\log|\mathrm{discr}(F)|}{d}\right) + C_{\mathrm{abc}} + \text{const}$$
                 $$\implies h(x) \le \mathbf{\frac{6(1 + \varepsilon)}{1 - 5\varepsilon}}\left(\mathrm{logTameCond}(W) + \frac{\log|\mathrm{discr}(F)|}{d}\right) + \mathbf{\frac{6}{1 - 5\varepsilon}} C_{\mathrm{abc}} + \text{const}!!$$
             - **CHECK THE BAD PLACES TOO!!**
               At a tame additive place (`condExp v W = 2`):
               - `minDiscOrd v W ≤ 10`, AND what is `naiveCurveHeight` vs `h(x)`?
               - Remember `naiveCurveHeight W` has `minDiscOrd v W` at finite places (NOT `max(0, -ord_v(j))`)!
               - At a tame additive place, `minDiscOrd v W ≤ 10` while `6 * condExp v W = 12`! Even if `ord_v(j) < 0` at a tame additive place (`I_n^*` has `ord_v(Δ) = n + 6`, `ord_v(c₄) = 2`, `ord_v(j) = -n`, so `minDiscOrd = n + 6 = (-ord_v(j)) + 6 ≤ (-ord_v(j)) + 3 * condExp`!!)!
               - **CHECK THAT IDENTITY AT EVERY TAME PLACE:**
                 $$\mathrm{minDiscOrd}\,v\,W - \max(0, -\operatorname{ord}_v(j)) \le 5 \cdot \mathrm{condExp}\,v\,W!!$$
                 Wait: check EVERY tame case!
                 - Good (`condExp = 0`): `0 - 0 = 0 ≤ 0`.
                 - Multiplicative (`condExp = 1`): `ord_v(c₄) = 0`, so `-ord_v(j) = minDiscOrd`, difference `= 0 ≤ 5`.
                 - Additive (`condExp = 2`), `ord_v(j) ≥ 0`: `minDiscOrd ≤ 10`, difference `= minDiscOrd ≤ 10 = 5 * 2`!
                 - Additive (`condExp = 2`), `ord_v(j) < 0` (`I_n^*`!): `minDiscOrd - (-ord_v(j)) = 3 * ord_v(c₄) = 6 ≤ 10 = 5 * 2`!!
                 **WAIT A SECOND!!** Look what happens when you add `naiveCurveHeight W - h(j)`:
                 - At tame bad places, `minDiscOrd - max(0, -ord_v(j))` is up to `5 * condExp`, AND `rad_F(x)` at a bad place only adds `1` (whereas `condExp = 2` for additive!), so `6 * 1 + 5 * 2` would exceed `6 * 2 = 12` UNLESS you tighten the additive place contribution!
                 - **CHECK THIS CAREFULLY!** At a tame additive place (`condExp = 2`, `minDiscOrd = d_v`):
                   - If `d_v` is `II, III, IV, I_0^*, IV^*, III^*, II^*`: `d_v ≤ 10`, AND `1` in `rad_F(x)` ONLY gives `6` when multiplied by `6`! Wait: `6 * 1 + (d_v - max(0, -ord_v(j)))` could be `6 + 10 = 16 > 12 = 6 * 2` IF you bound `naiveCurveHeight` via `h(j) + (logMinDisc - fin(j))` naively!
                   - **AHA!! DON'T DO IT NAIVELY — BOUND `minDiscOrd + max(0, ord_v(j))` DIRECTLY INSIDE THE `1/3` + `1/2` + `1/6` SUM!!**
                     Look at `minDiscOrd v W = d_v` and `a_v = 3 A_v - d_v`, `b_v = 2 B_v - d_v` (with `A_v = ord_v(c₄)`, `B_v = ord_v(c₆)`):
                     - Whenever `d_v ≤ 10` (`condExp = 2`): we ONLY need `d_v + 6 * 1`? No! Look at `h(x)`: `∑ max(0, -ord_v(x)) = ∑ max(0, d_v - 3 A_v)`.
                     - For additive `d_v` with `A_v ≥ 1, B_v ≥ 1`:
                       - If `I_n^*` (`A_v = 2, B_v = 3, d_v = n + 6`): `a_v = 0, b_v = 0, c_v = n = d_v - 6`, so `d_v = c_v + 6`! Meanwhile `rad_F(x)` counts `1`, and `6 * 1 + 6 = 12 = 6 * condExp`!! **EXACTLY TIGHT (`12 = 6 * 2`)!!**
                       - If `II, III, IV, IV^*, III^*, II^*` (`d_v ≤ 10`, `3 A_v ≥ d_v`, `2 B_v ≥ d_v`): then `c_v = 0`!
                         CHECK `d_v + 6 * (1 - a_v/3 - b_v/2)` for EVERY single Kodaira symbol!
                         - `II` (`d=2, A≥1, B=1`): `a ≥ 1, b = 0`, `2 + 6(1 - 1/3) = 6 ≤ 12`!
                         - `III` (`d=3, A=1, B≥2`): `a = 0, b ≥ 1`, `3 + 6(1 - 1/2) = 6 ≤ 12`!
                         - `IV` (`d=4, A≥2, B=2`): `a ≥ 2, b = 0`, `4 + 6(1 - 2/3) = 6 ≤ 12`!
                         - `I_0^*` (`d=6, A≥2, B≥3`): `6 + 6(1) = 12 ≤ 12`!
                         - `IV^*` (`d=8, A≥3, B=4`): `a ≥ 1, b = 0`, `8 + 6(1 - 1/3) = 12 ≤ 12`!
                         - `III^*` (`d=9, A=3, B≥5`): `a = 0, b ≥ 1`, `9 + 6(1 - 1/2) = 12 ≤ 12`!
                         - `II^*` (`d=10, A≥4, B=5`): `a ≥ 2, b = 0`, `10 + 6(1 - 2/3) = 12 ≤ 12`!
                       **OH!! MY!! GOD!! EVERY SINGLE ONE OF THE 9 KODAIRA SYMBOLS SATISFIES**
                       $$d_v - c_v + 6\left(\mathbf{1}_{v \in \mathrm{rad}(x)} - \frac{a_v}{3} - \frac{b_v}{2}\right) \le 6 \cdot \mathrm{condExp}\,v\,W$$
                       **WITH EXACT EQUALITY AT `I_n^*`, `IV^*`, `III^*`, `II^*` (`12 = 12`) AND AT `I_n` (`6 = 6`)!!**
                     - **EVEN BETTER:** Verify this EXACT inequality algebraically from ONLY `¬(A_v ≥ 4 ∧ B_v ≥ 6)` and `c₄^3 - c₆^2 = 1728 Δ` — NO Kodaira classification table needed!!
                       Check: if `c_v = 0` (so `3 A_v ≥ d_v` and `2 B_v ≥ d_v`), then
                       $$d_v + 6 - 2 a_v - 3 b_v = d_v + 6 - 2(3 A_v - d_v) - 3(2 B_v - d_v) = 6 d_v + 6 - 6 A_v - 6 B_v$$
                       Wait: `a_v = 3 A_v - d_v ≥ 0` and `b_v = 2 B_v - d_v ≥ 0`, and since `c₄^3 - c₆^2 = 1728 Δ`, at least ONE of `3 A_v, 2 B_v` equals `d_v` (or both exceed `d_v`? No, if both `> d_v` then `v(c₄^3 - c₆^2) > d_v`, impossible!).
                       - Wait: if `3 A_v = d_v`: then `a_v = 0`, `b_v = 2 B_v - 3 A_v ≥ 0`, so `d_v + 6 - 3 b_v = 3 A_v + 6 - 3(2 B_v - 3 A_v) = 12 A_v - 6 B_v + 6`! Wait: check `III^*` (`A=3, B=5, d=9`): `12*3 - 6*5 + 6 = 12`! Check `I_0^*` (`A=2, B=3, d=6`): `12*2 - 6*3 + 6 = 12`!
                       - Actually use `a_v = 3 A_v - d_v`, `b_v = 2 B_v - d_v`, wait: `A_v ≤ 3` or `B_v ≤ 5`, and `d_v = min(3 A_v, 2 B_v)` when `c_v = 0`!
                         - If `3 A_v ≤ 2 B_v` (`d_v = 3 A_v`): since `A_v ≤ 3` (if `A_v ≥ 4` then `2 B_v ≥ 12 → B_v ≥ 6`, contradicting minimality!!), we have `A_v ∈ {1, 2, 3}` and `2 B_v ≥ 3 A_v`! Check ALL 3:
                           - `A_v = 1`: `B_v ≥ 2` → `b_v = 2 B_v - 3 ≥ 1` → `3 + 6 - 3 b_v ≤ 6 ≤ 12`!
                           - `A_v = 2`: `B_v ≥ 3` → `b_v = 2 B_v - 6 ≥ 0` → `6 + 6 - 3 b_v ≤ 12`!
                           - `A_v = 3`: `B_v ≥ 5` → `b_v = 2 B_v - 9 ≥ 1` → `9 + 6 - 3 b_v ≤ 12`!
                         - If `2 B_v < 3 A_v` (`d_v = 2 B_v`): since `B_v ≤ 5` (if `B_v ≥ 6` then `3 A_v > 12 → A_v ≥ 5`, contradicting minimality!!), we have `B_v ∈ {1, 2, 3, 4, 5}` and `3 A_v > 2 B_v`! Check ALL 5:
                           - `B_v = 1`: `A_v ≥ 1` → `a_v = 3 A_v - 2 ≥ 1` → `2 + 6 - 2 a_v ≤ 6 ≤ 12`!
                           - `B_v = 2`: `A_v ≥ 2` → `a_v = 3 A_v - 4 ≥ 2` → `4 + 6 - 2 a_v ≤ 6 ≤ 12`!
                           - `B_v = 3`: `A_v ≥ 3` → `a_v = 3 A_v - 6 ≥ 3` → `6 + 6 - 2 a_v ≤ 6 ≤ 12`!
                           - `B_v = 4`: `A_v ≥ 3` → `a_v = 3 A_v - 8 ≥ 1` → `8 + 6 - 2 a_v ≤ 12`!
                           - `B_v = 5`: `A_v ≥ 4` → `a_v = 3 A_v - 10 ≥ 2` → `10 + 6 - 2 a_v ≤ 12`!
                       - AND if `c_v > 0` (`d_v > min(3 A_v, 2 B_v)`): then `3 A_v = 2 B_v < d_v`, so `6 ∣ 3 A_v`, i.e. `A_v` is even and `B_v = 3 A_v / 2`! By minimality `¬(A_v ≥ 4 ∧ B_v ≥ 6)`, so `A_v ∈ {0, 2}`!
                         - `A_v = 0` (`condExp = 1`, multiplicative): `c_v = d_v`, `d_v - c_v + 6 = 6 = 6 * 1`!
                         - `A_v = 2` (`condExp = 2`, `I_n^*`): `c_v = d_v - 6`, `d_v - c_v + 6 = 12 = 6 * 2`!
                       **THAT ENTIRE TAME PROOF IS LITERALLY 15 LINES OF `omega`!!**

3. **Wild Places (`v ∣ 2` and `v ∣ 3`) & Exact `+ 72` Budget:**
   - Carefully prove the analogous local upper bound for `d_v - c_v + 6(1_{v ∈ rad(x)} - a_v/3 - b_v/2) - 6 · condExp v W` at places `v ∣ 2` and `v ∣ 3` in terms of `e_v(2) = ord_v(2)` and `e_v(3) = ord_v(3)`!
   - Remember: over an arbitrary number field `F`, `∑_{v ∣ 2} ord_v(2) · log N(v) = d · log 2` and `∑_{v ∣ 3} ord_v(3) · log N(v) = d · log 3` (fundamental identity `∏_{v ∣ p} N(v)^{e_v} = p^d`)!
   - Compute the EXACT worst-case wild excess coefficient `α · log 2 + β · log 3` plus the archimedean `h(x-1) ≤ h(x) + log 2` and `h(j) ≤ h(x) + log 1728` terms, and verify that the total additive constant after multiplying by `6 / (1 - 5ε) ≤ 41/6` is **`≤ 72`** (including the exceptional `j = 0` and `j = 1728` cases!).

4. **Exceptional Cases `j = 0` (`W.c₄ = 0`) and `j = 1728` (`W.c₆ = 0`):**
   - Prove `GeneralisedSzpiroFieldSharpWith C` directly (NO abc needed!) when `W.c₄ = 0` or `W.c₆ = 0`, verifying both tame (`minDiscOrd ≤ 10 < 12 = 6 * condExp`) and wild (`v ∣ 2, 3`) places stay cleanly under `+ 72`!

5. **Deliverable:**
   Write `DirectArrow_W9_E09_OverField_AbcToSzpiroSharp.lean` with full proofs and `#print axioms` on every public theorem (including `abcFields_implies_szpiroSharp_overField`).
