# Stage-B Wave 10 Campaign W10-02 (`6 Pro`, Live Lean `4.34.1` Formalization): Close `E09-Joint` `OverRationals` (Global→Local Minimality, Tate Termination, Additive `f ≥ 2`, Conjuncts 1–2, & Tamagawa `localIndex`)

## 0. Custody, Environment & Strict Delivery Contract
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
- **Verify the TAR SHA-256 first**, extract read-only, and keep all 41 extracted `.lean` files byte-for-byte unchanged throughout.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke any external repo connector; NEVER deliver `.zip` bundles.
- **Live Lean `4.34.1` compilation:** Use the local pinned Lean `4.34.1` + Mathlib environment in your sandbox to compile your module against unmodified `AbcInequalityRationals.lean` and `SzpiroConjectureSharp.lean` with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `maxHeartbeats 0`**.
- **Single-fence inline delivery (MANDATORY):** End your reply with **EXACTLY ONE** closed ```` ```lean ```` code block containing the complete, self-contained Lean file `DirectArrow_W10_E09_OverRationals_Complete.lean`, including `#print axioms` commands for every exported main theorem. Verify zero `sorryAx` and zero dependency on `AbcInequalityRationals.statement` or `SzpiroConjectureSharp.statement`.

---

## 1. Exact Mission & Prior Verified Baseline

In Waves 8–9, we already kernel-verified on Lean `4.34.1`:
- **Semistable Conjunct 1:** `AbcInequalityRationals.Statement` implies `OverRationals` Conjunct 1 (`max(|c₄|³, c₆², 1728 |Δ|) ≤ B¹²`) for every nonsingular semistable globally minimal `W : WeierstrassCurve ℤ`.
- **Conjunct 1 → Conjunct 2 (Unconditional):** For every `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and `B > 0`, `1728 |W.Δ| ≤ B¹²` and `max(|W.c₄|³, W.c₆², 1728 |W.Δ|) ≤ B¹²` imply `faltingsHeightInt W ≤ Real.log B` (including global Bochner `Integrable (fun x : ℂ => ‖twoCubic W x‖⁻¹)` for every nonsingular complex Weierstrass curve).
- **Universal wild exponent arithmetic (`W9-04`):** Writing `g = min(3A, 2B)` and `r ≤ 1`:
  - `g ≤ 21 ∧ f ≥ 2 → g + r ≤ A + B + f + 2` (covers ALL `p = 2` globally minimal models, since `v₂(g) ≤ 21`!).
  - `g ≤ 16 ∧ f ≥ 1 → g + r ≤ A + B + f + 2` (covers ALL `p = 3` globally minimal models, since `v₃(g) ≤ 16`!).
- **Conjunct 3 arithmetic envelope (`W8-04r`):** Given `1728 |W.Δ| ≤ B¹²` and the local inequality `∀ p : Nat.Primes, localIndex (W.baseChange ℤ_[p]) ≤ max 1 (W.Δ.natAbs.factorization p)`, the literal Conjunct 3 bound `∀ k ≥ 1, (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)` follows unconditionally!

**Your mission has two clear priority tiers (zero `sorry` in all cases!):**

### Priority A (MANDATORY): Close Conjunct 1 ∧ Conjunct 2 of `SzpiroConjectureSharp.OverRationals` UNCONDITIONALLY for ALL Globally Minimal `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`)!
Prove the literal `[lean-direct]` theorem:
```lean
theorem abcRationals_implies_overRationals_conj1_and_conj2
    (habc : AbcInequalityRationals.Statement) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W)
      (B : ℝ)
      (_hB : B = SzpiroConjectureSharp.Corollaries.sizeRoot
        (1 / ((n + 5 : ℕ) + 1))
        (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
        (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ))),
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧
      SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B
```
This covers ALL globally minimal `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` — **including ALL additive reductions, wild primes `p = 2, 3`, and exceptional curves `c₄ = 0` or `c₆ = 0`!**

### Priority B (STRETCH — CLOSE ALL OF `OverRationals`!): Local Index (`tamagawaProduct`) Bridge
1. Prove `localIndex_eq_one_of_good`: for every prime `p` with `¬ (p : ℤ) ∣ W.Δ`, `nonsingularPoints (W.baseChange ℤ_[p]) = Set.univ` and hence `localIndex (W.baseChange ℤ_[p]) = 1`. (Pre-flight note: use the algebraic certificate `q^2 ∣ Δ` from an affine singular point mod `p` — in fact `q ∣ Δ` suffices! — plus showing `‖x‖ ≤ 1` forces `‖y‖ ≤ 1` for integral `W`.)
2. If feasible cleanly within budget, prove `localIndex (W.baseChange ℤ_[p]) ≤ W.Δ.natAbs.factorization p` for bad primes `p ∣ W.Δ` and thereby close the FULL literal theorem:
   ```lean
   theorem abcRationals_implies_overRationals
       (habc : AbcInequalityRationals.Statement) :
       SzpiroConjectureSharp.OverRationals
   ```
3. **Honest fallback for Priority B:** If bounding `AddSubgroup.index (AddSubgroup.closure (nonsingularPoints (W.baseChange ℤ_[p])))` for bad `p ∣ W.Δ` against Mathlib's `WeierstrassCurve.Affine.Point` group law exceeds budget, DO NOT weaken Priority A or introduce `sorry`! Instead cleanly export:
   - full unconditional `abcRationals_implies_overRationals_conj1_and_conj2`,
   - unconditional `localIndex_eq_one_of_good` (finiteness of the `tamagawaProduct` `finprod`), AND
   - `abcRationals_implies_overRationals_of_bad_localIndex_le_val` (reducing full `OverRationals` to the single remaining bad-prime `localIndex ≤ v_p(Δ)` inequality!), plus a precise technical diagnosis of the exact Mathlib API needed to close bad-prime `localIndex`.

---

## 2. Pre-Flight Verified Mathematical Roadmap for Priority A (Every Premise Checked!)

All four steps below have been symbolically pre-flight verified against the literal definitions in `SzpiroConjectureSharp.lean`:

### Step 1: Global Minimality over `ℤ` Implies Local Minimality at Every Prime `p` AND Tame `p ≥ 5` Reduction WITHOUT `2, 3`-Denominators!
- **Tame `p ≥ 5` integral shift (exact CRT proof, ZERO denominators at `2` or `3`):**
  Suppose `p ≥ 5` is prime, `p ^ 4 ∣ W.c₄`, and `p ^ 6 ∣ W.c₆`. Since `gcd(12, p ^ 6) = 1`, choose integers `s, r, t ∈ ℤ` satisfying:
  - `a₁ + 2 * s ≡ 0 (mod p ^ 6)`,
  - `12 * r + b₂ ≡ 0 (mod p ^ 6)`,
  - `a₃ + r * a₁ + 2 * t ≡ 0 (mod p ^ 6)`.
  Let `W₁ = ⟨1, r, s, t⟩ • W : WeierstrassCurve ℤ` (exact integral change of variables!). Then:
  - `p ^ 6 ∣ W₁.a₁`,
  - `W₁.b₂ = W₁.a₁ ^ 2 + 4 * W₁.a₂ = 12 * r + W.b₂` is divisible by `p ^ 6`, so `p ^ 6 ∣ W₁.a₂` (since `p ≠ 2`),
  - `p ^ 6 ∣ W₁.a₃`,
  - `W₁.b₂ ^ 2 - 24 * W₁.b₄ = W.c₄` gives `p ^ 4 ∣ W₁.b₄ = 2 * W₁.a₄ + W₁.a₁ * W₁.a₃`, hence `p ^ 4 ∣ W₁.a₄`,
  - `-W₁.b₂ ^ 3 + 36 * W₁.b₂ * W₁.b₄ - 216 * W₁.b₆ = W.c₆` gives `p ^ 6 ∣ W₁.b₆ = W₁.a₃ ^ 2 + 4 * W₁.a₆`, hence `p ^ 6 ∣ W₁.a₆`.
  Dividing `W₁.a_i` by `p ^ i` yields a **globally integral** `W₂ : WeierstrassCurve ℤ` isomorphic to `W` over `ℚ` with `|W₂.Δ| = |W.Δ| / p ^ 12 < |W.Δ|`, contradicting `IsGloballyMinimal W`!
- **Global → Local minimality at EVERY prime `p` (including `p = 2, 3`):**
  For any prime `p` and any `W' : WeierstrassCurve ℤ_[p]` with `IsModelOf W' (W.baseChange ℚ_[p])` (say `C • (W.baseChange ℚ_[p]) = W'.baseChange ℚ_[p]`), prove `v_p(W.Δ) ≤ v_p(W'.Δ)`!
  - Proof sketch over the PID `ℤ`: write `C.u = p ^ k * u₀` with `u₀ ∈ ℤ_[p]ˣ`. If `k ≥ 1` (meaning `v_p(W'.Δ) = v_p(W.Δ) - 12 k < v_p(W.Δ)`), note `W'.a_i ∈ ℤ_[p]` forces `r, s, t ∈ ℚ_[p]` to actually have bounded `p`-denominators — in fact, `C.r, C.s, C.t ∈ ℤ_[p]`! Wait: verify whether `C.r, C.s, C.t ∈ ℤ_[p]` automatically when `W, W'` are both `ℤ_[p]`-integral and `k ≥ 1` (yes: Silverman Prop. VII.1.3(b): if `C • W = W'` with `W, W' ∈ WeierstrassCurve ℤ_[p]` and `v_p(C.u) ≥ 0`, then `C.r, C.s, C.t ∈ ℤ_[p]` because `v_p(s) < 0` gives strict negative valuation in `a₂' = u⁻²(a₂ - s a₁ + 3r - s²)`, etc.!). Approximating `C.r, C.s, C.t ∈ ℤ_[p]` mod `p ^ (6k)` by integers `r₀, s₀, t₀ ∈ ℤ` produces an integral shift `W₁ = ⟨1, r₀, s₀, t₀⟩ • W` with `p ^ (i * k) ∣ W₁.a_i`, so scaling by `u = p ^ k` produces `W₂ : WeierstrassCurve ℤ` with `|W₂.Δ| = |W.Δ| / p ^ (12k) < |W.Δ|`, contradicting `IsGloballyMinimal W`!
  - **BONUS PAYOFF:** This IMMEDIATELY yields the exact wild bounds `v₂(gcd(c₄³, c₆²)) ≤ 21` and `v₃(gcd(c₄³, c₆²)) ≤ 16` (or reuse `W8-04r` / Gate B #15's clean proof from `IsGloballyMinimal` + `W.Δ ≠ 0` alone!), AND forbids any `IsModelOf W' E` from having `v_p(W'.Δ) < v_p(W.Δ)`!

### Step 2: Every Additive `IsTateForm W' κ` Forces `p ^ (κ.componentCount + 1) ∣ W'.Δ` (Verified Symbolically for ALL Primes Including `2, 3`!)
- Notice we do **NOT** need any false upper ceiling on `v_p(W'.Δ)` (such as the refuted `typeII` upper bounds from `W9-04`)! We ONLY need the **LOWER BOUND** `p ^ (κ.componentCount + 1) ∣ W'.Δ`!
- Pre-flight symbolic check confirmed that for **EVERY prime `p` (INCLUDING `p = 2` and `p = 3`!)** and EVERY additive constructor `κ`:
  - `typeII` (`c = 1`): `p ^ 2 ∣ W'.Δ` (at `p = 2`, `HasCuspAtOrigin` implies `2 ∣ a₁, a₃, a₄, a₆`, giving `16 ∣ W'.Δ`; at odd `p`, `4 a₂ = b₂ - a₁²` with `p ∣ b₂, a₃, a₄, a₆` gives `p ^ 2 ∣ 16 W'.Δ`, hence `p ^ 2 ∣ W'.Δ`).
  - `typeIII` (`c = 2`): `p ^ 3 ∣ W'.Δ` (at `p = 2`, `16 ∣ W'.Δ`; at odd `p`, `p ^ 3 ∣ 16 W'.Δ`).
  - `typeIV` (`c = 3`): `p ^ 4 ∣ W'.Δ` (at `p = 2`, `16 ∣ W'.Δ`; at odd `p`, `4 b₈ = b₂ b₆ - b₄²` with `p³ ∣ b₈, p ∣ b₂, p² ∣ b₆` gives `p² ∣ b₄`, hence `p⁴ ∣ W'.Δ`).
  - `typeIStar 0` (`c = 5`): `p ^ 6 ∣ W'.Δ` directly from `HasCoefficientOrders W' 1 1 2 2 3`.
  - `typeIStar (n + 1)` (`c = n + 6`): `p ^ (n + 7) ∣ W'.Δ` directly from `HasStarOrders W' (n + 1)` (note `((n+1)+4)/2 ≥ ...`, check even/odd `n` cleanly!).
  - `typeIVStar` (`c = 7`): `p ^ 8 ∣ W'.Δ` directly from `HasCoefficientOrders W' 1 2 2 3 4`.
  - `typeIIIStar` (`c = 8`): `p ^ 9 ∣ W'.Δ` directly from `HasCoefficientOrders W' 1 2 3 3 5`.
  - `typeIIStar` (`c = 9`): `p ^ 10 ∣ W'.Δ` directly from `HasCoefficientOrders W' 1 2 3 4 5`.
- Consequently, whenever `W'.Δ ≠ 0` and `IsTateForm W' κ` with additive `κ`, any `f` satisfying `f + κ.componentCount = W'.Δ.valuation + 1` MUST satisfy **`f ≥ 2`**!
- Combined with Step 1 (local minimality of `W`):
  - If `p ∣ W.Δ`: no `IsModelOf W' E` can have `κ = .typeI 0`, so every `f ∈ oggValues E` satisfies `f ≥ 1`.
  - If `p ∣ W.Δ ∧ p ∣ W.c₄`: no `IsModelOf W' E` can have `κ = .typeI n` (since `v_p(W'.Δ) ≥ v_p(W.Δ)` forces `v_p(C.u) ≤ 0`, hence `v_p(W'.c₄) ≥ v_p(W.c₄) ≥ 1`, ruling out `¬ p ∣ W'.c₄`!), so every `f ∈ oggValues E` comes from an additive `κ` and therefore satisfies **`f ≥ 2`**!

### Step 3: Nonemptiness of `oggValues (W.baseChange ℚ_[p])` (Tate's Algorithm Termination over `ℤ_[p]`)
- Remember `conductorExponent E = sInf (oggValues E)` in `ℕ` (`sInf ∅ = 0`!). So proving `m ≤ conductorExponent E` REQUIRES proving **`(oggValues E).Nonempty`**!
- Prove by strong induction on `W₀.Δ.valuation` (for any `W₀ : WeierstrassCurve ℤ_[p]` with `W₀.Δ ≠ 0`) that there exists `(W', κ)` with `IsModelOf W' (W₀.baseChange ℚ_[p])` and `IsTateForm W' κ`:
  - If `¬ p ∣ W₀.Δ`: take `κ = .typeI 0`.
  - If `p ∣ W₀.Δ ∧ ¬ p ∣ W₀.c₄`: take `κ = .typeI W₀.Δ.valuation`.
  - If `p ∣ W₀.Δ ∧ p ∣ W₀.c₄`: translate the singular point mod `p` (a double/cuspidal root in `ZMod p` — exists explicitly in `ZMod p` because `p ∣ Δ` and `p ∣ c₄` forces the cubic / partial derivatives mod `p` to have a unique singular point `(x₀, y₀) ∈ (ZMod p)²`!) to `(0, 0)`, obtaining `HasCuspAtOrigin W₁`.
  - Then walk the literal `IsTateForm` decision tree:
    - `typeII` (`¬ p² ∣ a₆`), `typeIII` (`¬ p³ ∣ b₈`), `typeIV` (`¬ p³ ∣ b₆`).
    - Otherwise translate `s, t` mod `p` / `p²` to get `HasCoefficientOrders 1 1 2 2 3` (since `p³ ∣ b₆` makes the quadratic `y² + (a₃/p)y - (a₆/p²)` have a double root mod `p`!).
    - Check `typeIStar 0` (`¬ p⁷ ∣ cubicDisc`); otherwise the cubic `x³ + (a₂/p)x² + (a₄/p²)x + (a₆/p³) mod p` has a multiple root `x₁ ∈ ZMod p`!
      - If it is a **double** root (`¬ p² ∣ a₂` after shifting `r = p x₁`): run the finite `typeIStar (n+1)` loop (bounded by `W.Δ.valuation` since each step increases `v_p(a₃), v_p(a₄), v_p(a₆)` and forces `p^(n+7) ∣ W.Δ`!).
      - If it is a **triple** root (`p² ∣ a₂` after shifting `r = p x₁`): we have `HasCoefficientOrders 1 2 2 3 4`, check `typeIVStar`, `typeIIIStar`, `typeIIStar`; if all three fail, we get `HasCoefficientOrders 1 2 3 4 6` and divide by `u = p`, strictly decreasing `W.Δ.valuation` by `12` and invoking the strong induction hypothesis!
- **Verify `f + κ.componentCount = W'.Δ.valuation + 1` has a solution `f : ℕ`:** Immediate because `κ.componentCount ≤ W'.Δ.valuation + 1` for EVERY `IsTateForm` case (by Step 2 for additive cases, and directly `max n 1 ≤ n + 1` for `typeI n`)!

### Step 4: Global Assembly (`OverRationals` Conjuncts 1 & 2, Including Exceptional Curves `c₄ = 0` and `c₆ = 0`)
- Using Steps 1–3, prove `rad(a * b * c) ∣ 36 * conductor (W.baseChange ℚ)` (for the reduced coprime triple from `c₄³ - c₆² = 1728 Δ` when `c₄ ≠ 0 ∧ c₆ ≠ 0`) via `W9-04`'s universal wild exponent bounds `g ≤ 21 ∧ f ≥ 2` at `p = 2` and `g ≤ 16 ∧ f ≥ 1` at `p = 3` and tame minimality at `p ≥ 5`.
- Close the exceptional cases `W.c₄ = 0` and `W.c₆ = 0` directly (without even needing `habc`! Check: when `c₄ = 0`, `1728 |Δ| = c₆²` with `v_p(c₆) < 6` for `p ≥ 5`, `v₂(c₆) ≤ 10`, `v₃(c₆) ≤ 8` → `|c₆|` is bounded by a small power of `conductor` times a small constant, well inside `B¹²` since `B ≥ 6 * (integerConstant 5)^(1/2) ≫ 1`!).
- Apply `habc` + the exact `sizeRoot` algebra (`W9-02`) to conclude Conjunct 1, and apply the unconditional area/Bochner integrability bound (`W8-04r` / Gate B #13) to conclude Conjunct 2!

---

## 3. Quality, Verification & Formatting Checklist
1. Zero `sorry`, zero `admit`, zero custom `axiom`, zero `maxHeartbeats 0`, zero warnings, zero errors on Lean `4.34.1` + Mathlib `d13f23b7`.
2. Keep the proof cleanly structured and fast. Run `#print axioms` on every exported main theorem.
3. Keep your prose concise and factual (verify TAR SHA-256, state clearly whether Priority A alone or Priority A + B closed, report exact compiler & axiom-audit results), and put the complete compiled module inside **EXACTLY ONE** closed ```` ```lean ```` fence at the end of your response.
