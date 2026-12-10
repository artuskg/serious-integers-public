# Wave 6 Formalization Batch `W6-L4` (`6 Pro`) — Exact `R9` Algebraic Core (`UniformBombieriLang` → `UniformMordellCount`), Concrete `Brody.cone`, & `W5-05` Hardening in Lean `4.34.1`

## Objective (Zero Proxy Structs — Direct Archive Binding!)
Offload a major, self-contained **Lean `4.34.1` (`Mathlib v4.34.1`)** formalization directly against **four unmodified archive files** from the attached `statements_only.tar` (`UniformBombieriLang.lean`, `UniformMordellCount.lean`, `BombieriLangHeights.lean`, `EffectiveMordellSharp.lean`). Every theorem must bind directly to the literal unmodified definitions in `statements_only/` OR concrete Mathlib objects (`MvPolynomial`, `Polynomial`, `IntermediateField`, `ValuationSubring`, `Derivation`, `Fin`, `ℂ`, `ℝ`, `ℕ`) — **ZERO uncoupled abstract proxy structs**!

## Strict Execution & Offline Sandbox Rules (Mandatory)
1. **Offline Sandbox Mode:** Your sandbox has Python/SymPy/mpmath, **NO `lean`/`lake` binary**, and **NO internet access**. Do NOT attempt external downloads, connectors, or `.zip` archives.
2. **Lean `4.34.1` + Mathlib `v4.34.1` Discipline:**
   - Use `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, `set_option maxHeartbeats 1600000` (NEVER `maxHeartbeats 0`).
   - **ZERO `sorry`**, **ZERO `admit`**, **ZERO custom `axiom`**, **ZERO `native_decide`**, **ZERO references to `*.statement` placeholders**, and **ZERO linter warnings** (no unused variables, no unused `simp` args, no deprecated names).
   - Inspect the **EXACT** definitions inside `statements_only.tar` in `/mnt/data` before writing a single line of Lean so every namespace, argument order, implicit/explicit binder, and type matches character-for-character!
3. **Mandatory Delivery Format:** Print the **ENTIRE** Lean file `Wave6_R9_AlgebraicCore_And_W5_Hardening.lean` verbatim inside **ONE single ```` ```lean ```` fenced code block** in your response. Immediately after the Lean block, include a concise checklist of any Mathlib `v4.34.1` lemma names you are uncertain about so our local host compiler loop can compile and `leanchecker -v`-verify it in one fast pass.

## Exact Formalization Targets (Formalize ALL THREE Parts Completely in One File!)

### Part A — Exact Algebraic/Birational Core of `R9` (`UniformBombieriLang` → `UniformMordellCount`)
Inspect `UniformBombieriLang.lean` (`BirationalTypes.Regular`, `BirationalTypes.GeneralType`, `UniformBounds.GeneralPosition.CutOutInWeight`, `UniformPoints.PointBounds.Count`, `UniformPoints.PointBounds.Uniformly`) and `UniformMordellCount.lean` (`Arithmetic.CurveBounds.degreeBound`, `Arithmetic.VojtaInequality.EffectiveForm.jump`) in `/mnt/data/statements_only.tar`:
1. **Unconditional Closed-Point `GeneralType` (`n = 0, m = 1`):**
   Prove **with ZERO extra hypotheses**:
   ```lean
   theorem generalType_baseField (k : Type) [Field k] :
       UniformBombieriLang.BirationalTypes.GeneralType k k
   ```
   *(Witness: `n = 0`, `z = Fin.elim0`, `D = Fin.elim0`, `m = 1`, `g = 1`. Check that `(⊤ : IntermediateField k k).FG`, `IsTranscendenceBasis k (Fin.elim0 : Fin 0 → k)`, `Matrix.of (fun i j : Fin 0 => ...) = 1`, `det = 1`, and `Regular Fin.elim0 1 (1 : k)` all follow cleanly from `Subsingleton` / `Fin.elim0`!)*
2. **Function-Field `GeneralType` from Two Independent Regular $1$-Forms (`n = 1, m = 1`):**
   Prove directly against unmodified `UniformBombieriLang.BirationalTypes.GeneralType`:
   ```lean
   theorem generalType_of_transcendental_regular_pair
       (k K : Type) [Field k] [Field K] [Algebra k K]
       (hfg : (⊤ : IntermediateField k K).FG)
       (z : K) (hz : IsTranscendenceBasis k ![z])
       (D : Derivation k K K) (hDz : D z = 1)
       (g : K) (hg : g ≠ 0)
       (hreg1 : UniformBombieriLang.BirationalTypes.Regular ![D] 1 g)
       (hreg2 : UniformBombieriLang.BirationalTypes.Regular ![D] 1 (g * z)) :
       UniformBombieriLang.BirationalTypes.GeneralType k K
   ```
   *(Plus prove a clean companion helper converting a pair of regular differentials `ω₁, ω₂` with `ω₁ ≠ 0` and `z = ω₂ / ω₁` transcendental over `k` into this exact form, AND include a concrete **negative witness** showing `GeneralType` fails when `g = 0` or when `K = k(t)` has no nonzero globally regular $1$-form — e.g., at `n = 1, m = 1`, `Regular` fails at `∞` for `1 : k(t)` if a pole valuation is tested!)*
3. **Exact Disjoint-Union Lagrange-Selector Affine Encoding (`CutOutInWeight` + `Count` with ZERO Chart-Count Multiplier!):**
   Let `k` be a field of characteristic `0` (`[CharZero k]`), `q ≥ 1`, and let `T : Fin q → Set (MvPolynomial (Fin M) k)` be `q` families of polynomials of `totalDegree ≤ d` cutting out affine sets `X_i = {x : Fin M → k | ∀ A ∈ T i, eval x A = 0}`.
   In `N = M + 1` coordinates `(t, x_0, ..., x_{M-1}) : Fin (M + 1) → k` (identifying index `0` with selector `t` and `Fin.succ j` with `x_j`):
   - Define explicitly the selector polynomial $P_q(t) = \prod_{i : \mathrm{Fin}\,q} (X_0 - (i : k))$ of `totalDegree ≤ q` and the exact Lagrange basis polynomials $e_i(t) = \prod_{j \neq i} \frac{X_0 - (j : k)}{(i : k) - (j : k)}$ of `totalDegree ≤ q - 1` (well-defined since `[CharZero k]` gives `(i : k) ≠ (j : k)` for `i ≠ j`!).
   - Define the single unified defining family `T_union` consisting of `P_q` together with `{ e_i * lift A | i : Fin q, A ∈ T i }`, cutting out the disjoint union `X_union = ⋃ i : Fin q, { y | y 0 = (i : k) ∧ (y ∘ Fin.succ) ∈ X_i }`.
   - **Prove ALL FOUR theorems directly against unmodified `UniformBombieriLang` definitions:**
     1. `cutOutInWeight_lagrangeUnion`: `UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight (max q (q - 1 + d)) X_union` (in particular, for quadrics `d = 2` and `q ≥ 2`, `CutOutInWeight (q + 1) X_union`, matching `W5-08`'s exact `q + 1 ≤ 5g - 4 ≤ 5b` budget!).
     2. `lagrangeUnion_specialization_factors`: For **every** field extension `L / k` (`[Field L] [Algebra k L]`) and **every** `ξ : Fin (M + 1) → L` annihilating the vanishing ideal of `X_union`, there exists a **unique** `i : Fin q` such that `ξ 0 = algebraMap k L (i : k)`, and `ξ ∘ Fin.succ` annihilates `T i` (and `adjoin k (Set.range ξ) = adjoin k (Set.range (ξ ∘ Fin.succ))`)!
     3. `lagrangeUnion_points_encard_le`: Whenever every specialization of every chart `X_i` has `GeneralType k (adjoin k (Set.range ξ'))`, **one single application** of `UniformBombieriLang.UniformPoints.PointBounds.Count` (from `UniformBombieriLang.Statement`) bounds the **entire union** of `K`-points across all `q` charts by `ack 23 (σ + 1)` with **NO multiplication by `q`**!
     4. `ack_23_le_uniformMordellCount_degreeBound`: For every `b ≥ 2`, prove directly against unmodified `UniformMordellCount.Arithmetic.CurveBounds.degreeBound`:
        ```lean
        theorem ack_23_le_uniformMordellCount_degreeBound (b : ℕ) (hb : 2 ≤ b) :
            ack 23 (5 * b + 1) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b
        ```
        *(Verify the exact row-shift chain `ack 23 (5b+1) ≤ ack 23 (8b+47) ≤ ack 24 (4b+23) ≤ ack 25 (2b+11) ≤ ack 26 (b+5) ≤ ack (4b+21) (b+5) ≤ jump^[16] ...` cleanly with `0` warnings!)*

### Part B — Concrete `BombieriLangHeights.Brody.cone` Short-Disc Chain Obstruction & Positive Radial Witness
Inspect `BombieriLangHeights.lean` (`Arithmetic.Hyperbolic.Space`, `Arithmetic.Hyperbolic.Chain`, `Arithmetic.Hyperbolic.HyperbolicModulo`, `Arithmetic.Brody.value`, `Arithmetic.Brody.cone`) in `/mnt/data/statements_only.tar`:
1. **Exact Short-Disc Chain Lemma (`t = ε / (2 * ε + 4)`):** Prove directly against unmodified `BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo` that for any nonradial holomorphic curve `f : ℂ → Space N` lying in `S` with `f 0 ∉ Δ` and `∀ c : ℂ, f 1 ≠ c • f 0` (so `f 0` and `f 1` are linearly independent in `Space N`), `¬ BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ`! (Using the explicit 1-step disc `z ↦ f (z / t)` with `t = ε / (2 * ε + 4) ∈ (0, 1/2)` and `Real.log ((1 + t) / (1 - t)) < ε`.)
2. **Concrete Nonradial Negative Witness on `Brody.cone`:** For `M = 1`, `s = 0` (`E = Fin.elim0`), `r = 1`, `B 0 = MvPolynomial.X (some 0)` (cutting out `y 0 ≠ 0`), exhibit `f (z) = ![1, z]` inside `BombieriLangHeights.Arithmetic.Brody.cone 0 Fin.elim0 B` and prove `¬ HyperbolicModulo (cone ...) ∅`!
3. **Concrete Positive Radial Witness on `Brody.cone`:** Adding `E 0 = MvPolynomial.X (some 1)` (`y 1 = 0`), prove **positively** that `HyperbolicModulo (BombieriLangHeights.Arithmetic.Brody.cone 0 E B) ∅` **DOES hold** (every two points `p, q` in the cone are nonzero multiples of `![1, 0]`, so `∃ c : ℂ, q = c • p` holds identically!).

### Part C — Zero-Warning Concrete Hardening of `W5-05` Diagonal Padé Floor & Fermat-Cover Slope Obstruction
1. **Sharp Bivariate Isotropic Diagonal Floor (Concrete `MvPolynomial (Fin 2) ℚ`, Zero Warnings):**
   Prove that for any irreducible cubic `f : Polynomial ℚ` (or concrete `f = X^3 - 2` / `X^3 - X - 1`) and any `P : MvPolynomial (Fin 2) ℚ` whose diagonal specialization `diag P = MvPolynomial.aeval ![Polynomial.X, Polynomial.X] P` is nonzero and divisible by `f ^ h`, we have
   `3 * h ≤ P.degreeOf 0 + P.degreeOf 1`,
   together with **both** a sharp tightness witness (`P = (X₀^3 - 2)^h` achieving `3 * h = deg₀ + deg₁`) AND a concrete negative control (`P = X₀ - X₁` where `diag P = 0` escapes the floor)!
2. **Exact Fermat-Cover Slope Worsening vs. `EffectiveMordellSharp`:**
   Directly referencing `EffectiveMordellSharp.lean`'s exact constant `3 ^ (2 ^ 420)`, prove for every integer `m ≥ 4` that the Fermat-cover slope `A_m = (m - 1) * m ^ (2 ^ 420)` strictly exceeds `3 ^ (2 ^ 420)` (and `4 ^ (2 ^ 420)`), while at `m = 3` (`A_3 = 2 * 3 ^ (2 ^ 420)`) it STILL strictly exceeds `3 ^ (2 ^ 420)` — certifying that fixed-degree Fermat covers can NEVER lower the `EffectiveMordellSharp` slope!

End the Lean file with `#print axioms` on EVERY major theorem!
