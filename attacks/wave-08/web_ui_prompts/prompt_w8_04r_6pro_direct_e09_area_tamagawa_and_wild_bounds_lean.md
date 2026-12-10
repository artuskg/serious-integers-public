# Wave 8 (`W8-04r`) — Repaired `[lean-direct]` `E09-Joint` Core: Unconditional Bochner `curveArea`, Exact Tamagawa Divisor Bound, Sharp Wild Maxima (`hΔ : W.Δ ≠ 0`) & Repaired Exceptional-$j$ Bounds

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background & Exact Corrections Incorporated from `W8-04`

An earlier specification check (`W8-04`) caught three exact edge-case obstructions that are **now repaired in this prompt** (note also that `R3: SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement` is already formalized in our corpus, so it is omitted here):
1. `SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W` does **not** exclude singular models (`W.Δ = 0` satisfies `0 ≤ |W'.Δ|` trivially, e.g. $y^2 = x^3 - 3888x + 93312$ has $v_2(g) = 24, v_3(g) = 18$). Both global wild-bound theorems below therefore **explicitly include `hΔ : W.Δ ≠ 0`**.
2. For `c_p ≤ max 4 (v_p Δ)` with `c_p = 1` at good primes, the inequality $\prod c_p \le (2k)^{2^k} \Delta^{1/k}$ still holds at $k = 1$ ($\le 8/3 < 4$) and $k = 2$ ($\le 4^6/\sqrt{30030} < 256$), and **first fails at $k = 8$** (e.g. squarefree $\Delta = \prod_{p \le 23581} p$, $2623$ primes). The negative control below therefore permits **$k = 8$** (or any $k \ge 8$).
3. At $p = 2$, excluding $v_2(g) \ge 22$ (`3 * v_2(c₄) ≥ 22` and `2 * v_2(c₆) ≥ 22`) requires handling **$v_2(c_4) \ge 8 \land v_2(c_6) \ge 11$** (`256 ∣ c₄ ∧ 2048 ∣ c₆`), where completing the square to $x^3 + A_2 x^2 + A_4 x + A_6$ and shifting by $r = A_2 \bmod 4$ gives $4 \mid A_2 + 3r$, $16 \mid A_4 + 2A_2 r + 3r^2$, $64 \mid A_6 + rA_4 + r^2 A_2 + r^3$, yielding an integral model with $u = 2$ and $|\Delta'| = |\Delta|/2^{12} < |\Delta|$ when $\Delta \neq 0$!
4. For exceptional $j \in \{0, 1728\}$, at **every** tame place $D_v \le 6 f_v$, and at every **bad** tame place $D_v \le 10 < 12 = 6 f_v$.

---

## Mission Objective

Deliver **one complete, self-contained, Gate-A v3 compliant Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) `[lean-direct]` proof module** named `DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Unmodified Archive Imports:**
- `import Mathlib`
- `import SzpiroConjectureSharp`
- `import AbcInequalityRationals`

---

## Locked Target 1 — Unconditional Global Bochner Integrability & `faltingsHeightInt` Bound

Prove directly against unmodified `SzpiroConjectureSharp.lean`:
```lean
theorem integrable_inv_norm_twoCubic (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    MeasureTheory.Integrable (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic W x‖⁻¹)

theorem curveArea_pos_of_disc_ne_zero (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    0 < SzpiroConjectureSharp.Corollaries.curveArea W

theorem faltingsHeightInt_le_elementary_unconditional (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤
      (1 / 12 : ℝ) * Real.log (max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2)))

theorem overRationals_conj1_implies_conj2
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (B : ℝ) (hB : 1 ≤ B)
    (h1 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12) :
    SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B
```
Plus the **singular negative control** on `cusp : WeierstrassCurve ℂ := ⟨0, 0, 0, 0, 0⟩`:
```lean
theorem cusp_nonintegrable :
    ¬ MeasureTheory.Integrable (fun x : ℂ => ‖SzpiroConjectureSharp.Corollaries.twoCubic ⟨0, 0, 0, 0, 0⟩ x‖⁻¹)
```
*(Clean Mathlib route: `W.twoTorsionPolynomial` splits over `ℂ` into three roots `a, b, c` with `Cubic.discr_ne_zero_iff_roots_ne` using `W.twoTorsionPolynomial_discr` and `hΔ`; `LocallyIntegrable` via local radial integrability `integrableOn_fun_norm_addHaar` + `integrable_of_isBigO_cocompact` against `integrable_one_add_norm` `(1 + ‖z‖)^(-3 : ℝ)`!)*

---

## Locked Target 2 — Exact Arithmetic Tamagawa Divisor Bound + Repaired $k = 8$ Negative Control

Prove directly:
```lean
theorem tamagawa_divisor_bound
    (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k)
    (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 1 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) * (Δ : ℝ) ^ ((1 : ℝ) / (k : ℝ))

theorem tamagawa_divisor_bound_of_B
    (Δ : ℕ) (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B)
    (hΔB : (Δ : ℝ) ≤ B ^ 12)
    (c : ℕ → ℕ)
    (hc_le : ∀ p : ℕ, p.Prime → c p ≤ max 1 (Δ.factorization p))
    (hc_good : ∀ p : ℕ, p.Prime → Δ.factorization p = 0 → c p = 1) :
    (∏ᶠ p : Nat.Primes, (c p : ℝ)) ≤
      ((2 * (k : ℝ)) ^ (2 ^ k)) * B ^ ((12 : ℝ) / (k : ℝ))
```
AND prove the **repaired negative control** showing that replacing `max 1` by `max 4` fails at **`k = 8`** (or for an explicitly exhibited `k ≥ 8` and `Δ > 0`, e.g., proving `∃ k ≥ 1, ∃ Δ > 0, ∃ c : ℕ → ℕ, (∀ p, p.Prime → c p ≤ max 4 (Δ.factorization p)) ∧ (∀ p, p.Prime → Δ.factorization p = 0 → c p = 1) ∧ ((2 * (k : ℝ)) ^ (2 ^ k)) * (Δ : ℝ) ^ ((1 : ℝ) / k) < (∏ᶠ p : Nat.Primes, (c p : ℝ))` — you may choose whichever clean `k ≥ 8` and prime-product proof compiles fastest within `maxHeartbeats 1600000`!). Also prove that `max 4` DOES survive at `k = 1` and `k = 2`!

---

## Locked Target 3 — Repaired Sharp Wild-Prime Global Upper Bounds (`hΔ : W.Δ ≠ 0`) & Sharpness Witnesses

With `def invariantGcd (W : WeierstrassCurve ℤ) : ℕ := Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)`:
1. **Universal modular obstructions (for EVERY `W : WeierstrassCurve ℤ`):**
   - `theorem c4_two_adic_gap (W : WeierstrassCurve ℤ) : ¬ ((2 : ℤ) ∣ W.c₄ ∧ ¬ (16 : ℤ) ∣ W.c₄)`
   - `theorem c4_c6_three_adic_implication (W : WeierstrassCurve ℤ) : (3 : ℤ) ∣ W.c₄ → (27 : ℤ) ∣ W.c₆`
2. **Repaired global upper bounds (explicitly WITH `hΔ : W.Δ ≠ 0`):**
   ```lean
   theorem globallyMinimal_two_adic_gcd_bound
       (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
       (hmin : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
       (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
       ¬ (2 ^ 22 ∣ invariantGcd W)

   theorem globallyMinimal_three_adic_gcd_bound
       (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
       (hmin : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
       (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
       ¬ (3 ^ 17 ∣ invariantGcd W)
   ```
   *(Route for $p = 2$: `2^22 ∣ gcd(|c₄|^3, |c₆|^2) → 256 ∣ W.c₄ ∧ 2048 ∣ W.c₆`; complete the square integrally with `s = a₁/2`? Wait — handle odd `a₁` too! If `2 ∣ c₄`, then `b₂ = a₁^2 + 4 a₂` is even so `2 ∣ a₁`, hence `s = -(a₁/2)` IS integral, and `t = -(a₃/2)`? Check carefully: completing `y^2 + a₁ xy + a₃ y` integrally shifts `(x, y)` by `(r, s, t)` with `u = 2`, giving a literal `VariableChange ℚ` with `u = 2` producing an integral `W' : WeierstrassCurve ℤ` with `W'.Δ * 2^12 = W.Δ`, contradicting `hmin` since `W.Δ ≠ 0`! Same for $p = 3$: `3^17 ∣ gcd(|c₄|^3, |c₆|^2) → 3^6 ∣ W.c₄ ∧ 3^9 ∣ W.c₆` gives a literal `VariableChange ℚ` with `u = 3` producing an integral `W'` with `W'.Δ * 3^12 = W.Δ`! Verify BOTH complete `a₁, a₂, a₃, a₄, a₆` variable-change formulas carefully — not just `a₁ = a₃ = 0`!)*
3. **Exact Sharpness Witnesses (globally minimal AND achieving `2^21` and `3^16`!):**
   - `W₂ : WeierstrassCurve ℤ := ⟨0, 0, 0, 8, 64⟩` ($y^2 = x^3 + 8x + 64$, `Δ = -2^15·5·11`): prove `W₂.Δ ≠ 0`, `IsGloballyMinimal W₂`, `2^21 ∣ invariantGcd W₂`, and `¬ (2^22 ∣ invariantGcd W₂)`!
   - `W₃ : WeierstrassCurve ℤ := ⟨0, 0, 0, 729, 243⟩` ($y^2 = x^3 + 729x + 243$, `Δ = -2^4·3^13·7·139`): prove `W₃.Δ ≠ 0`, `IsGloballyMinimal W₃`, `3^16 ∣ invariantGcd W₃`, and `¬ (3^17 ∣ invariantGcd W₃)`!
   *(Note: for `W₂`, `|Δ| = 2^15·5·11` only has `2^12 ∣ Δ`, so to prove `IsGloballyMinimal W₂` you only need to rule out a `u = 2` rescaling, which fails immediately because `v_2(c₄) = 7` and `2^4 = 16` divides `c₄` only to `2^7`, wait `2^7 / 2^4 = 2^3` is integral, `c₄' = -24` has `v_2(c₄') = 3`, which VIOLATES `c4_two_adic_gap`!! GENIUS ONE-LINE PROOF OF GLOBAL MINIMALITY OF `W₂`!! And for `W₃`, `|Δ| = 2^4·3^13·7·139` only has `3^12 ∣ Δ`, and scaling by `u = 3` gives `c₄' = c₄ / 81` (`v_3(c₄') = 3`) and `c₆' = c₆ / 729` (`v_3(c₆') = 2`), which VIOLATES `c4_c6_three_adic_implication` (`3 ∣ c₄' → 27 ∣ c₆'`)!! WHAT AN UNBELIEVABLY CLEAN PAIR OF PROOFS!!)*

---

## Locked Target 4 — Repaired Exceptional-$j$ Family Bound ($W_p : y^2 = x^3 + p$)

Prove directly against unmodified `SzpiroConjectureSharp.lean`:
- On the explicit $j = 0$ family `W_p : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (p : ℚ)⟩` for any prime `p ≥ 5`:
  - `W_p.Δ = -432 * p^2 ≠ 0`, `W_p.c₄ = 0`, `jInv W_p = 0`;
  - Exact repaired tame local inequality: at every tame prime `q ≥ 5`, `minDiscOrd ≤ 6 * condExp`, and at every **bad** tame prime (`q = p`), `minDiscOrd = 2 ≤ 10 < 12 = 6 * condExp`;
  - Global bound `SzpiroConjectureSharp.Corollaries.logMinDisc W_p ≤ 6 * SzpiroConjectureSharp.Corollaries.logTameCond W_p`!

---

## Mandatory Lean `4.34.1` Discipline (Gate-A v3)

- Deliver the **entire** file `DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean` inside a **single closed** ```` ```lean ```` code block in your final response.
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO references to `*.statement`.
- Use `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`.
- End with `#print axioms` on every public theorem.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`. If a Lean `4.34.1` binary is available, you may invoke `lean` directly (never `lake`); otherwise state honestly that it is uncompiled and verify all algebra/divisibility/prime checks in Python first.
