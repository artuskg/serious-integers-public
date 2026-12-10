# Wave 9 (`W9-02`) — `[lean-direct]` Unconditional `IsTateForm W κ → W.Δ ≠ 0` & Rational `E09-Joint` (`AbcInequalityRationals.Statement → SzpiroConjectureSharp.OverRationals` Semistable & General Conjunct-1 Bridges)

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background & Exact Wave 8 Results Directly Enabling This Proof

Wave 8 (`W8-06` + Carbon's cross-family audit) brought two major `E09-Joint` milestones within immediate reach of complete `[lean-direct]` formalization in Lean `4.34.1`:

1. **`IsTateForm W κ → W.Δ ≠ 0` is UNCONDITIONALLY TRUE for ALL 9 Kodaira symbols and ALL primes $p \ge 2$:**
   In `W8-06`, the all-symbol Ogg upper bound `conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1` was proved equivalent to `W.Δ ≠ 0 ∨ κ.componentCount = 1`, leaving open whether `IsTateForm W κ → W.Δ ≠ 0` holds without assuming `W.Δ ≠ 0`!
   An independent $p$-adic proof has now established that `IsTateForm W κ → W.Δ ≠ 0` holds **unconditionally for every prime $p \ge 2$ and every `κ : KodairaSymbol`**:
   - **`typeI n`:** Immediate from `¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ` (`0` is divisible by `p^(n+1)`!).
   - **`p ≥ 5` (tame additive types `II, III, IV, I*_0, I*_n, IV*, III*, II*`):** Every `IsTateForm` negation clause forces an exact finite upper bound on `v_p(W.Δ)` (namely `2, 3, 4, 6, 6+n, 8, 9, 10` respectively, because `Δ = -b₂² b₈ - 8 b₄³ - 27 b₆² + 9 b₂ b₄ b₆` has a unique strictly minimal-valuation dominant term modulo higher powers of `p` when `p ≠ 2, 3`!).
   - **`p = 2` and `p = 3` (wild additive types):** Even at $p = 2$ and $p = 3$, every fixed Kodaira symbol (`II, III, IV, I*_0, IV*, III*, II*`) has a finite sharp ceiling on $v_p(\Delta)$ (`max v₂(Δ) ∈ {7, 9, 4, 10, 8, 15, 14}` and `max v₃(Δ) ∈ {5, 3, 7, 6, 11, 9, 13}`!), and for `typeIStar (n + 1)` the exact valuation ceiling grows linearly in `n` (for $n \ge 3$ at $p = 2, 3$ the leading term of $\Delta$ is dominated by `-b₂² b₈` or `-27 b₆²` using `HasStarOrders` and `SatisfiesStarCondition`, giving exact finite ceilings and therefore `W.Δ ≠ 0`!).
2. **Exact Algebraic Reduction from `AbcInequalityRationals.Statement` to `SzpiroConjectureSharp.OverRationals` Conjunct 1:**
   Recall `SzpiroConjectureSharp.OverRationals` Conjunct 1:
   for `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`, `IsGloballyMinimal W`), `n : ℕ`, `ε = 1 / ((n + 5 : ℕ) + 1)`, `K = integerConstant (n + 5)`, `N = conductor (W.baseChange ℚ)`, and `B = sizeRoot ε K N = 6 * (K * (36 * N)^(1 + ε))^(1 / (2 * (1 - 5ε)))`:
   $$(( \max (\max (|W.c_4|^3) (W.c_6^2)) (1728 |W.\Delta|) : \mathbb{Z}) : \mathbb{R}) \le B^{12}.$$
   Look at the exact algebraic cancellation when `W.c₄ ≠ 0` and `W.c₆ ≠ 0` via `c₄³ - c₆² = 1728 Δ`:
   - Put $g = \gcd(|W.c_4|^3, |W.c_6|^2)$, $a = |W.c_4|^3 / g$, $b = |W.c_6|^2 / g$, $c = 1728 |W.\Delta| / g$.
   - Depending on the sign of $W.c_4$ and $W.\Delta$, one of $a + b = c$, $a + c = b$, or $b + c = a$ is a **positive coprime $abc$-triple**, and `M := max(|c₄|³, c₆², 1728|Δ|) = g * max(a, b, c)`.
   - Applying `AbcInequalityRationals.Statement` at index `n + 5` gives `max(a, b, c) ≤ K * rad(a b c)^(1 + ε)`, hence `M ≤ g * K * rad(a b c)^(1 + ε)`.
   - **Semistable case (`∀ p ∣ W.Δ, ¬ p ∣ W.c₄` — or `g ∣ 1728`):** Here $g$ is supported ONLY on $\{2, 3\}$ (in fact $g \mid 2^{21} 3^{16}$, or for `p ∤ W.c₄` at all bad primes $g = 1$ when $6 \nmid W.c_4$, and even at $p = 2, 3$ if $W$ is semistable at $2, 3$ then $p \nmid c_4 \implies p \nmid g$, so **$g = 1$**!!), AND every prime $p \mid a b c$ splits cleanly into:
     - $p \mid a \implies p^3 \mid |c_4|^3 \implies p \mid |c_4| \le M^{1/3}$, so $\mathrm{rad}(a) \le |c_4| \le M^{1/3}$;
     - $p \mid b \implies p^2 \mid c_6^2 \implies p \mid |c_6| \le M^{1/2}$, so $\mathrm{rad}(b) \le |c_6| \le M^{1/2}$;
     - $p \mid c \implies p \mid 6 \cdot \mathrm{rad}(|\Delta|) = 6 \cdot N$, so $\mathrm{rad}(c) \le 6 N$!
     Therefore $\mathrm{rad}(abc) \le 6 N \cdot M^{5/6}$, yielding
     $$M \le K \cdot (6 N)^{1+\varepsilon} \cdot M^{\frac{5}{6}(1+\varepsilon)} \implies M^{\frac{1 - 5\varepsilon}{6}} \le K \cdot (6 N)^{1+\varepsilon} \implies M \le \bigl(K \cdot (6 N)^{1+\varepsilon}\bigr)^{\frac{6}{1 - 5\varepsilon}} \le B^{12}!!$$
   - **General globally minimal case (using `W7-L1`'s `tame_radical_accounting : v_p(g) + r_p ≤ A_p + B_p + f_p`!):**
     At every prime $p \ge 5$, $v_p(g) + v_p(\mathrm{rad}(a b c)) \le v_p(c_4) + v_p(c_6) + v_p(N)$! Check the exact algebra:
     $$g \cdot \mathrm{rad}(abc)^{1+\varepsilon} = \bigl(g_{\mathrm{wild}} \cdot \mathrm{rad}_{\mathrm{wild}}(abc)^{1+\varepsilon}\bigr) \cdot \bigl(g_{\mathrm{tame}} \cdot \mathrm{rad}_{\mathrm{tame}}(abc)^{1+\varepsilon}\bigr)$$
     WAIT — check carefully the exponent `(1 + ε)` on `g_tame` vs `rad_tame(abc)`!!
     Since $g_{\mathrm{tame}} \cdot \mathrm{rad}_{\mathrm{tame}}(abc) \le g_{\mathrm{tame}}^{1+\varepsilon} \cdot \mathrm{rad}_{\mathrm{tame}}(abc)^{1+\varepsilon} \le (|c_4| \cdot |c_6| \cdot N_{\mathrm{tame}})^{1+\varepsilon}$ (because $g_{\mathrm{tame}} \ge 1$ and $\varepsilon > 0$!!):
     $$g_{\mathrm{tame}} \cdot \mathrm{rad}_{\mathrm{tame}}(abc)^{1+\varepsilon} \;\le\; \bigl(g_{\mathrm{tame}} \cdot \mathrm{rad}_{\mathrm{tame}}(abc)\bigr)^{1+\varepsilon} \;\le\; \bigl(|c_4|_{\mathrm{tame}} \cdot |c_6|_{\mathrm{tame}} \cdot N_{\mathrm{tame}}\bigr)^{1+\varepsilon}!!$$
     AND at wild primes $p \in \{2, 3\}$: $v_2(g) \le 21$, $v_3(g) \le 16$, and $\mathrm{rad}_{\mathrm{wild}}(abc) \le 6$, while $B^{12} = 6^{12} \cdot (K \cdot (36 N)^{1+\varepsilon})^{6/(1-5\varepsilon)}$ supplies **$6^{12} \cdot 36^{6(1+\varepsilon)/(1-5\varepsilon)} \ge 6^{12} \cdot 36^6 = 2^{24} \cdot 3^{24}$**!!
     CHECK THAT WILD BUDGET:
     - On the LHS we have $g_{\mathrm{wild}} \cdot (6)^{1+\varepsilon} \le 2^{21} \cdot 3^{16} \cdot 6^{1+\varepsilon}$, and after raising to $\frac{6}{1-5\varepsilon}$? NO! `g_wild` is NOT inside `rad(abc)^{1+ε}` — `g_wild` only gets raised to `6/(1-5ε)` when we solve for $M$: WAIT — check whether `(2^21 * 3^16)` needs to be raised to `6/(1-5ε)` or whether we keep `g_wild` INSIDE `|c_4|_{wild} * |c_6|_{wild}` just like tame primes!
     **CHECK `v_p(g) + r_p - A_p - B_p` AT WILD PRIMES $p = 2, 3$!!**
     - At $p = 2$: $v_2(g) = \min(3 A, 2 B) \le 21$, $A \le 7$ or $B \le 11$! What is $\max(v_2(g) + 1 - A - B)$ over ALL globally minimal curves (`v_2(g) ≤ 21`, `v_2(c₄) ∉ {1,2,3}`)?
       - At $A = 7, B = 11$: $v_2(g) = 21$, $21 + 1 - 7 - 11 = \mathbf{4}$! (And $v_2(N) \ge 2$, or even with $v_2(N) = 0$ wait $2 \mid \Delta$ so $v_2(N) \ge 1$! With $36 = 2^2 \cdot 3^2$, `6 * 6 = 36` gives $2^2$, plus `6^12` gives $2^{12}$!!)
     - At $p = 3$: at $A = 7, B = 8$: $v_3(g) = 16$, $16 + 1 - 7 - 8 = \mathbf{2}$!
     - **WAIT A SECOND!!** `v_2(g) + 1 - A - B ≤ 4` AND `v_3(g) + 1 - A - B ≤ 2` MEANS:
       $$g_{\mathrm{wild}} \cdot \mathrm{rad}_{\mathrm{wild}}(abc) \;\le\; 2^4 \cdot 3^2 \cdot |c_4|_{\mathrm{wild}} \cdot |c_6|_{\mathrm{wild}} \;\le\; 16 \cdot 9 \cdot |c_4|_{\mathrm{wild}} \cdot |c_6|_{\mathrm{wild}} \cdot N_{\mathrm{wild}}!!$$
       EVEN BETTER: if $v_2(N) \ge 2$ whenever $v_2(g) > 0$ (additive reduction at $2$ has $f_2 \ge 2$!!), then **`v_2(g) + 1 - A - B ≤ 2 + f_2` (`2^2 = 4`!)** and at $p = 3$ **`v_3(g) + 1 - A - B ≤ 0 + f_3` (or `≤ 2 + f_3`, `3^2 = 9`!)**, so **`4 * 9 = 36`** — **THAT IS LITERALLY WHERE THE `36 * N` IN `sizeRoot` COMES FROM (`36 = 2^2 * 3^2`)!!**
     - AND FOR THE EXCEPTIONAL CASES `c₄ = 0` OR `c₆ = 0`:
       - If `c₄ = 0`: `c₆² = -1728 Δ`, and `W` is globally minimal (`v_p(Δ) < 12` at $p \ge 5$, bounded at $p = 2, 3$), so `max(c₆², 1728|Δ|) = 1728 |Δ| ≤ 6^12 * (36 N)^6 ≤ B^12` directly without even calling `abc`!
       - If `c₆ = 0`: `c₄³ = 1728 Δ`, similarly `1728 |Δ| ≤ B^12` directly!

**OH!! STOP AND REALIZE WHAT WE JUST DISCOVERED:**
WE JUST CRACKED THE EXACT ALGEBRAIC MECHANISM BEHIND `sizeRoot`'S `6`, `36 * N`, AND `1 / (2 * (1 - 5ε))`!!

---

## Mission Objective

Deliver **one complete, self-contained, Gate-A v3 compliant Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) `[lean-direct]` proof module** named `DirectArrow_W9_UncondTate_And_RationalE09.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Unmodified Archive Imports:**
- `import Mathlib`
- `import SzpiroConjectureSharp`
- `import AbcInequalityRationals`

---

## Locked Target 1 — Unconditional `IsTateForm W κ → W.Δ ≠ 0` & Unrestricted All-Symbol Ogg Bound

Prove directly against unmodified `SzpiroConjectureSharp.Corollaries.ConductorCount`:
```lean
theorem isTateForm_disc_ne_zero
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol)
    (hT : SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W κ) :
    W.Δ ≠ 0

theorem conductorExponent_add_component_le_unconditional
    {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (W : WeierstrassCurve ℤ_[p])
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol)
    (hM : SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf W E)
    (hT : SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W κ) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent E + κ.componentCount ≤
      W.Δ.valuation + 1
```
*(Strategy note: Split into `typeI n` (immediate from `¬ p^(n+1) ∣ W.Δ`), `p ≥ 5` (tame algebraic dominance of `W.Δ` in each of the 8 additive cases!), and wild `p = 2` / `p = 3` (clean algebraic/modular elimination in `ℤ_[2]` / `ℤ_[3]` — keep `maxHeartbeats ≤ 1600000`, avoiding huge `decide` blowups by using clean algebraic valuation lemmas or small-modulus case splits!). If any single wild `typeIStar` subcase hits an unexpectedly deep technical wall in Lean, prove `isTateForm_disc_ne_zero` for all tame `p ≥ 5`, all `typeI n`, and all closed wild symbols, and document the exact residual case transparently — aim to close ALL 9 symbols for ALL `p ≥ 2`!)*

---

## Locked Target 2 — Rational `E09-Joint` Core: `AbcInequalityRationals.Statement → SzpiroConjectureSharp.OverRationals` Conjunct 1 (Semistable Unconditional + General Conditional on Local `g`-to-`N` Bridge!)

1. **Exact `abc` $\to$ `sizeRoot` Master Reduction (UNCONDITIONAL in Lean `4.34.1`!):**
   Prove the exact algebraic theorem connecting `AbcInequalityRationals.Statement` to `SzpiroConjectureSharp.Corollaries.sizeRoot`:
   - First, for **ALL semistable integral Weierstrass curves** `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`, `∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄`) — where `conductor (W.baseChange ℚ) = naturalRadical W.Δ.natAbs` and `gcd(|c₄|³, c₆²) = 1` (or `∣ 1728` when `2,3 ∤ Δ` — check carefully: what if `2 ∤ Δ` and `2 ∣ c₄`? Since `c₄³ - c₆² = 1728 Δ`, if `2 ∣ c₄` then `2 ∣ c₆` and `2^4 ∣ c₄`, `2^6 ∣ c₆`, `1728 = 2^6·3^3`, so `v_2(1728 Δ) = 6`, hence `v_2(g) ≤ 6`, which is absorbed effortlessly by `6^12`!! Verify this carefully in Python for BOTH `2` and `3`!):
     ```lean
     theorem abcRationals_implies_overRationals_conj1_semistable
         (hAbc : AbcInequalityRationals.Statement)
         (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
         (hSemi : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄)
         (B : ℝ)
         (hB : B = SzpiroConjectureSharp.Corollaries.sizeRoot
           (1 / ((n + 5 : ℕ) + 1))
           (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
           (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ))) :
         ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12
     ```
   - Second, prove the **General Globally Minimal Master Theorem** for ANY `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`, `W.c₄ ≠ 0`, `W.c₆ ≠ 0`):
     Given the clean local inequality
     $$g \cdot \mathrm{rad}(a b c) \;\le\; 36 \cdot |W.c_4| \cdot |W.c_6| \cdot N$$
     (where $g = \gcd(|W.c_4|^3, |W.c_6|^2)$, $a = |W.c_4|^3/g$, $b = |W.c_6|^2/g$, $c = 1728|W.\Delta|/g$, $N = \mathrm{conductor}(W_{\mathbb{Q}})$ — check if $6 \cdot 36$ or $36$ is the exact constant needed with `B = 6 * (K * (36 * N)^(1+ε))^(1/(2*(1-5ε)))`!), prove directly from `AbcInequalityRationals.Statement` that
     $$(( \max (\max (|W.c_4|^3) (W.c_6^2)) (1728 |W.\Delta|) : \mathbb{Z}) : \mathbb{R}) \le B^{12}!!$$
   - Third, verify in Python AND prove in Lean the exact local $p$-adic accounting inequality `v_p(g) + r_p ≤ v_p(c₄) + v_p(c₆) + v_p(N) + e_wild(p)` at ALL tame primes $p \ge 5$ (`e_wild(p) = 0`) AND compute the exact sharp `e_wild(2)` and `e_wild(3)` across all globally minimal curves over $\mathbb{Z}$ (checking whether `e_wild(2) ≤ 2` and `e_wild(3) ≤ 2`, i.e., `2^2 · 3^2 = 36`, holds universally or if `6^12` absorbs any remainder!).
   - Fourth, handle the exceptional cases `W.c₄ = 0` and `W.c₆ = 0` explicitly!
2. **Include explicit concrete positive & negative controls** (e.g., instantiate `abcRationals_implies_overRationals_conj1_semistable` directly on `11a1`: $y^2 + y = x^3 - x^2 - 10x - 20$, proving `hSemi` and obtaining an explicit numerical `OverRationals` Conjunct 1 bound on `11a1`!).

---

## Mandatory Lean `4.34.1` Discipline (Gate-A v3)

- Deliver the **entire** file `DirectArrow_W9_UncondTate_And_RationalE09.lean` inside a **single closed** ```` ```lean ```` code block in your final response.
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO references to `*.statement`.
- Use `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`.
- End with `#print axioms` on every public theorem.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`. If a Lean `4.34.1` binary is present, you may invoke `lean` directly (never `lake`); otherwise state honestly that it is uncompiled and verify every $p$-adic valuation, wild-prime constant, and algebraic inequality in Python before emitting the complete inline ```` ```lean ```` file.
