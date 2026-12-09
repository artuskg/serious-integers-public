# Stage-B Wave 4L-e4 (`GPT-5.6-Pro`) — Direct Archive `[lean-direct]` Proofs: `AbcRationals ⇒ AbcFields|_ℚ`, `SmoothPlane ⇒ Plane` & Fueter–Pólya 9-Tower Sandwich

### CRITICAL EXECUTION & DELIVERY RULES (READ FIRST)
1. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do **NOT** run `lake`, `elan`, or `curl`. This sandbox has no Lean binary or outbound network.
2. **NO External Connectors:** NEVER invoke any GitHub connector, external repository, PR, or branch action.
3. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** You **MUST** print the **entire, complete, verbatim** Lean `4.34.1` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean`). Never use `.zip` bundles.
4. **Direct Archive Imports ONLY:** `import FueterPolyaConjecture`, `import EffectiveMordell`, `import EffectiveMordellSharp`, `import AbcInequalityRationals`, `import AbcInequalityFields`. NEVER edit archived modules, NEVER re-declare copies of `Statement`, NEVER reference `*.statement`.
5. **CRITICAL KERNEL RULE (NO `reduce_nat` ON GIANT POWERS):** Never let Lean's kernel evaluate closed `Nat.pow` expressions with exponents `> 256` (like `tower 6`, `tower 9`, `10^16`, `2^16`, `160`!). Always prove inequalities/equalities in a `private` helper lemma with **abstract `ℕ` variables**, proving small arithmetic facts (`by decide` / `by omega`) separately!

---

### Exact Locked `[lean-direct]` Theorem Signatures to Prove

Your file `DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean` MUST prove ALL FOUR of the following locked theorems directly against the unmodified `statements_only` declarations (exact names and types, zero `sorryAx`, zero custom axioms):

1. **`abcRationals_implies_abcFields_at_Q`** (`W4-06` Partial Arrow #4 — `AbcInequalityRationals.Statement` implies `AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree` specialized to `F = ℚ`):
```lean
theorem abcRationals_implies_abcFields_at_Q :
    AbcInequalityRationals.Statement →
    ∀ (t : ℕ) (x : ℚ), x ≠ 0 → x ≠ 1 →
      AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤
        (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityFields.AbcStatement.logarithmicRadical x +
        (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
          (Real.log |(NumberField.discr ℚ : ℝ)| / Module.finrank ℚ ℚ +
            (1 + Real.log (Module.finrank ℚ ℚ)) ^ 2 ^ (2 ^ 13 * (t + 2)))
```
*(Hint: For `x : ℚ`, `x ≠ 0`, `x ≠ 1`, write `x = x.num / x.den` with `x.den > 0`, `Nat.Coprime x.num.natAbs x.den`. Sort the three positive coprime integers `(|x.num|, |x.den - x.num|, x.den)` so the largest is the sum of the other two: `a + b = c`, `a.Coprime b`, `0 < a`, `0 < b`. Show `absoluteLogHeight x = Real.log (max x.num.natAbs x.den)` ≤ `Real.log c` (using `Height.mulHeight₁` / `Rat.height` or unfolding `logHeight₁`), show `Real.log (naturalRadical (a * b * c)) ≤ logarithmicRadical x` (every prime `p ∣ a*b*c` gives a prime ideal `v` of `𝓞 ℚ ≃ ℤ` where `v (x) ≠ 1` or `v (1 - x) ≠ 1` and `Real.log (Ideal.absNorm v.asIdeal) = Real.log p`), and show `Real.log (tower 3 (12 * t + 90) : ℕ) ≤ (tower 2 (2 ^ 16 * (t + 2)) : ℕ)` cleanly using `Real.log (2 ^ m) = m * Real.log 2 ≤ m` since `Real.log 2 ≤ 1`, and `12 * t + 90 ≤ 2 ^ 16 * (t + 2)`! Also `Module.finrank ℚ ℚ = 1`, `Real.log 1 = 0`, `NumberField.discr ℚ = 1`, so the RHS additive term simplifies to `(tower 2 (2 ^ 16 * (t + 2)) : ℕ) * 1`!)*

2. **`mordellSharp_smoothPlane_const_domination`** & **`mordellSharp_smoothPlane_implies_effectiveMordell_bound`** (`W4-06` Partial Arrow #2 — exact constant & bound domination of `EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane` over `EffectiveMordell.Arithmetic.CurveHeights.Plane` for smooth plane curves of degree `4 ≤ N`):
```lean
theorem mordellSharp_smoothPlane_implies_effectiveMordell_bound :
    EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane →
    ∀ (N d : ℕ), 4 ≤ N → 1 ≤ d →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : MvPolynomial (Fin 3) F), EffectiveMordellSharp.Arithmetic.D.Smooth N G →
    ∀ (H : ℝ), (∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ (P : Fin 3 → F), MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      EffectiveMordell.AbcStatement.absoluteLogHeight (P j / P i) ≤
        (15 * N * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(NumberField.discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 16 * d)
```
*(Hint: Remember `hP G` in `EffectiveMordellSharp.lean` is `∑ m ∈ G.support, absoluteLogHeight (G.coeff m)`. Every monomial `m ∈ G.support` of a homogeneous degree-`N` polynomial in `Fin 3` has `∑ k, m k = N`, so `G.support.card ≤ (N + 1) ^ 3 ≤ (15 * N * d) ^ 3`! Hence `hP G ≤ (N + 1)^3 * H`, and `(15 * N * d)^(2*10^8*d) * (1 + (N+1)^3 * H + log |discr F|) ≤ (15 * N * d)^(2*10^9*d) * (1 + H + log |discr F|)` because `2*10^8*d + 3 ≤ 2*10^9*d` and `15 * N * d ≥ 60 ≥ 1`! Note `absoluteLogHeight` is identical across `EffectiveMordell` and `EffectiveMordellSharp`!)*

3. **`abcFields_sharpAllDegrees_implies_fixedDegree_at_1`** (exact constant domination between `AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees` and `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` at `d = 1`? WAIT — check direction! At `d = 1`:
   - `SharpInequalityAllDegrees` has `2 ^ 2 ^ 2 ^ (4! ^ 160 * (n + 2)^2)` (tower height 3!)
   - `SharpInequalityFixedDegree` has `2 ^ 2 ^ (4! ^ 160 * (n + 2)^2)` (tower height 2, SMALLER constant!)
   So **`SharpInequalityFixedDegree` is STRONGER than `SharpInequalityAllDegrees` at `d = 1` (and for every `d ≥ 1` where `(d+3)!^160 * (n+2)^2 ≤ 2 ^ ((d+3)!^(80*(d+1)) * (n+2)^(d+1))`)**! Prove the EXACT proved direction `abcFields_fixedDegree_implies_allDegrees_for_d_ge_1`!):
```lean
theorem abcFields_fixedDegree_implies_allDegrees_at_d
    (d n : ℕ) (hd : 1 ≤ d) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d (1 / (n + 1))
      (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) →
    AbcInequalityFields.AbcStatement.SharpInequalityAt d (1 / (n + 1))
      (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
```
*(Hint: Since `d ≥ 1`, `80 * (d + 1) ≥ 160` and `d + 1 ≥ 2`, so `M := (d+3)!^160 * (n+2)^2 ≤ (d+3)!^(80*(d+1)) * (n+2)^(d+1) =: N`, and `M < 2 ^ M ≤ 2 ^ N` by `Nat.lt_two_pow_self`, so `2^2^M ≤ 2^2^(2^N)` cleanly via abstract monotonicity with ZERO `reduce_nat`! And `SharpInequalityAt` is monotone in its constant `K`!)*

4. **`fueterPolya_termsConst_lower_bound_tower6`** & **`fueterPolya_constantZero_pos_growth`** (`B66` — clean direct bounds on `FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero` and `FueterPolyaConjecture.Arithmetic.FueterPolya.termsConst`!):
```lean
theorem fueterPolya_constantZero_ge_tower6 (k : ℕ) (hk : 1 ≤ k) :
    AbcInequalityFields.AbcStatement.tower 6 (1000 * k ^ 8 + 4) <
      FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero k
```
*(Hint: Unfold `constantZero = derivativeConstant comparisonConstantDiagonal auxiliaryConstant = constantH (constantC (constantM comparisonConstantDiagonal auxiliaryConstant))`.
Let `m = 1000 * k ^ 8`. Note `constantSizeC m = 2 ^ 2 ^ 2 ^ (m + 4) = tower 3 (m + 4)`.
Then `constantM D P (constantSizeC m) = auxiliaryConstant (2 * s * D (20 * s^4))` where `s = constantSizeC m`, and `auxiliaryConstant x = 2 ^ 2 ^ (100000 * x + 100000) > 2 ^ 2 ^ (2 ^ s)`? Wait: let's check the exact tower height of `constantZero k`!
- `s = constantSizeC m = 2 ^ 2 ^ 2 ^ (m + 4) = tower 3 (m + 4)`.
- `D (20 * s^4) = comparisonConstantDiagonal (20 * s^4) ≥ H ^ (2 * b) ≥ 3 ^ ... ≥ 2 ^ s`!
- Wait: `comparisonConstantDiagonal r = comparisonConstant (r^2) r r` has `E ≥ (2 * r^2) ^ (r^2) ≥ 2 ^ r` for `r ≥ 1`!
- Therefore `2 * s * D (20 * s^4) ≥ 2 ^ (20 * s^4) ≥ 2 ^ s = tower 4 (m + 4)`!
- Then `auxiliaryConstant (2 * s * D (20 * s^4)) = 2 ^ 2 ^ (100000 * (...) + 100000) > 2 ^ 2 ^ (tower 4 (m + 4)) = tower 6 (m + 4)`!
- And `constantH` and `constantC` strictly increase it (`> (F m + 1)^2 > F m`)!
SO `tower 6 (1000 * k^8 + 4) < constantZero k` FOR EVERY `k ≥ 1`! Every step uses ONLY abstract `Nat.pow` monotonicity, ZERO `reduce_nat`!)*

Also include the exact **`fueterPolya_termsConst_gt_tower6`** corollary if cleanly derivable, or `#print axioms` on all 4 locked theorems!

---

### Full Verified Lean 4.34.1 Context Pack (Archive Signatures)

Read the attached `statements_only.tar` for the exact complete definitions of `FueterPolyaConjecture.lean`, `EffectiveMordell.lean`, `EffectiveMordellSharp.lean`, `AbcInequalityRationals.lean`, and `AbcInequalityFields.lean` (note `AbcInequalityFields.AbcStatement.logarithmicRadical`, `AbcInequalityFields.AbcStatement.SharpInequalityAt`, `EffectiveMordellSharp.Arithmetic.D.hP`, and `FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero`).

End with `#print axioms` on EVERY public theorem. Print the **ENTIRE** `.lean` file inside ONE ```` ```lean ```` fenced code block in your main reply!
