# Stage-B Wave 5 · Slot `W5-02` (`GPT-6-Pro` `[lean-direct]` Tier-B: `EffectiveMordellSharp.Statement → Uniform Fixed-Slope abc` via Degree-3 `Siegel`)

## 0. Sandbox, Specification Integrity & Safety Rules (MANDATORY)
1. **Direct Archive Compilation (`[lean-direct]`):** Extract the attached `statements_only.tar`, import the **unmodified** `EffectiveMordellSharp` and `AbcInequalityRelative` modules verbatim:
   ```lean
   import EffectiveMordellSharp
   import AbcInequalityRelative
   ```
   and **actually compile your Lean `4.34.1` file against unmodified `statements_only` inside your sandbox using Lean `4.34.1` + Mathlib** before finalizing!
   - **NEVER** modify `statements_only/*.lean`, re-declare `Statement` or `AllFieldsAt`, reference `*.statement` (`sorry`), or use `sorry`, `admit`, or custom `axiom`.
   - **NEVER** invoke any GitHub connector, external repository action, or outbound write tool.
   - **NO `.zip` bundles!** Return ONLY individual downloadable files: `/mnt/data/DirectArrow_MordellSharp_FixedSlopeAbc.lean` (plus optional `.md` report).
2. **Gate-A Locked Target Signature (MUST APPEAR VERBATIM AT TOP LEVEL & PASS `#print axioms` WITH ONLY STANDARD AXIOMS):**
   ```lean
   theorem effectiveMordellSharp_implies_uniformFixedSlopeAbc :
       EffectiveMordellSharp.Statement →
       AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt
         ((3 : ℝ) ^ (2 ^ 420))
         ((3 : ℝ) ^ (2 ^ 420))
         (3 ^ 2 ^ 420)
         (2 ^ 55)
   ```
   *(Double-check the exact parameter types of `AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt (A B : ℝ) (C E : ℕ)` in the attached `AbcInequalityRelative.lean`! Avoid unfolding `3 ^ 2 ^ 420` via `decide`/`norm_num` — keep `(3 : ℕ) ^ (2 ^ 420)` completely symbolic!)*

## 1. Audited Mathematical Proof Blueprint (Carbon `W4-06` Zero-Cover Sharpening!)

This is the cleanest, sharpest cross-cluster arrow in the entire corpus — **zero branched covers, zero Fermat quartic, zero ramification**:
1. Extract `hSiegel : EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel := h.2.2`.
2. Fix any number field `(F : Type) [Field F] [NumberField F]` and `x : F` with `hx0 : x ≠ 0`, `hx1 : x ≠ 1`.
   - Choose a field embedding `i : F →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers` (`IsAlgClosed.lift` from `Algebra.IsAlgebraic ℚ F`!).
   - Define the degree-`3` polynomial over `F`:
     `G : MvPolynomial (Fin 2) F := MvPolynomial.X 0 * (1 - MvPolynomial.X 0) * MvPolynomial.X 1 - 1`
     (check `G.totalDegree ≤ 3`!).
   - Set `δ := 3`, `g := 0`, `n := 3` (clearly `2 < 2 * 0 + 3`), and `H := (0 : ℝ)`.
   - Verify `∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ 0` (every nonzero coefficient of `G` is `±1`, whose `logHeight₁` is `0`!).
3. **Prove `Type' (MvPolynomial.map i G) 0 3` over `k := AlgebraicClosure ℚ`:**
   - **Irreducibility of `G_k := X 0 * (1 - X 0) * X 1 - 1` in `MvPolynomial (Fin 2) k`:** Linear in `X 1` with leading coefficient `X 0 * (1 - X 0)` coprime to constant term `-1`! (View via `MvPolynomial.finSuccEquiv` or polynomial in `X 1` over `k[X 0]`.)
   - **Function field witness:** Take `Ω := RatFunc k` (the rational function field `k(t)` in `Type 0`!), with `t := RatFunc.X : RatFunc k` and `u := (t * (1 - t))⁻¹ : RatFunc k`.
     - `Transcendental k t` (standard for `RatFunc.X`).
     - `k⟮t, u⟯ = ⊤` (since `t ∈ k⟮t, u⟯` already generates `RatFunc k`).
     - `aeval ![t, u] G_k = t * (1 - t) * (t * (1 - t))⁻¹ - 1 = 0`.
   - **Prove `Genus (RatFunc k) 0` (`EffectiveMordellSharp.Arithmetic.PlaneModel.Genus`):**
     - Classify ALL surjective valuations `v : Place (RatFunc k)` trivial on `k^\times`: each corresponds bijectively to either an irreducible monic linear polynomial `X - c` (`c : k`, since `k` is algebraically closed!) OR the degree valuation `v_∞` at infinity (`v_∞(P/Q) = exp(deg P - deg Q)`).
     - Prove Riemann–Roch for `ℙ¹` (`Genus (RatFunc k) 0`, with `N = 0` or `N = -1`): for any `D : Place (RatFunc k) →₀ ℤ` with `0 ≤ D.degree`, `L(D) = {f | ∀ v, v f ≤ exp(D v)}` is linearly isomorphic to `{P : Polynomial k | P.natDegree ≤ D.degree}` (multiply `f` by `∏_{c ∈ k} (X - c)^{D(v_c)}`!) of dimension `D.degree + 1`, so `(finrank k L(D) : ℤ) + 0 = D.degree + 1`!
   - **Prove `{v : Place (RatFunc k) | 1 < v.1 t ∨ 1 < v.1 u}.encard = 3`:**
     - The ONLY places where `t` or `(t * (1 - t))⁻¹` has valuation `> 1` (i.e., a pole!) are the 3 distinct places `v_0` (vanishing at `t = 0`), `v_1` (vanishing at `t = 1`), and `v_∞` (pole of `t` at `∞`)!
4. **Apply `hSiegel` at `P := ![x, (x * (1 - x))⁻¹]` and `S := support` of `logarithmicRadical x`:**
   - Clearly `eval P G = x * (1 - x) * (x * (1 - x))⁻¹ - 1 = 0`.
   - Define `S : Finset (HeightOneSpectrum (𝓞 F))` as the finite support of `{v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}` (prove this set is finite because `x ≠ 0` and `x - 1 ≠ 0` have finitely many primes with `v ≠ 1`!).
   - For every `v ∉ S`, `v.valuation F x = 1` AND `v.valuation F (x - 1) = 1`, hence `v.valuation F (1 - x) = 1` and `v.valuation F (x * (1 - x))⁻¹ = 1`, so `∀ j : Fin 2, v.valuation F (P j) ≤ 1`!
   - Also `(∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = AbcInequalityRelative.AbcStatement.logarithmicRadical x` (by `finsum_eq_sum` over `S`!).
   - Applying `hSiegel` at `j = 0` (`P 0 = x`) yields verbatim:
     `absoluteLogHeight x ≤ 3^(2^420) * (0 + logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55)`
     which distributes by `ring` / `linarith` into `AllFieldsAt (3^(2^420)) (3^(2^420)) (3^2^420) (2^55)`!

## 2. Verification Requirements
1. Compile `/mnt/data/DirectArrow_MordellSharp_FixedSlopeAbc.lean` against unmodified `statements_only` on Lean `4.34.1` with **exit `0`**, **0 errors**, **0 `sorryAx`**, and **0 custom axioms** via `#print axioms`.
2. Return `/mnt/data/DirectArrow_MordellSharp_FixedSlopeAbc.lean` (NO `.zip`!) plus exact compiler + `#print axioms` output.
