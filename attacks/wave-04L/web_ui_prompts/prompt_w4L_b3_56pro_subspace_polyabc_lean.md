# Stage-B Wave 4L-b3 (`GPT-5.6-Pro` `[lean-direct]` Bundle #3: Unconditional `EffectiveSubspace.Statement → Poly-Abc` (`B46`))

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Read `EffectiveSubspace.lean` from the attached `statements_only.tar` locally, write the complete self-contained `.lean` file to `/mnt/data/DirectArrow_Subspace_PolyAbc.lean`, and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness will compile your file unchanged and return exact compiler diagnostics if a Turn-2 repair is needed.
2. **Zero Spec Drift (`[lean-direct]`):** Import the unmodified archive module verbatim:
   ```lean
   import EffectiveSubspace
   ```
   - **UNCONDITIONAL ONLY:** Do NOT leave a `RationalAbcBridge` assumption! Discharge every single height, place, frame, discriminant, and product-formula obligation directly over `K = ℚ` using the verified Mathlib `v4.34.1` APIs provided in Section 3 below!
   - **NEVER** reference `EffectiveSubspace.statement`, `sorry`, `admit`, or any custom `axiom`.
   - Avoid `whnf` blowup: treat `singleBound 2 3 1 0` symbolically (NEVER unfold `2 ^ (96 ^ 76 * ...)`!).
   - Include `#print axioms effectiveSubspace_implies_polyAbc` at the bottom of the file.

## 1. Gate-A Locked Target Signature (MUST APPEAR VERBATIM AT TOP LEVEL)

```lean
theorem effectiveSubspace_implies_polyAbc
    (h : EffectiveSubspace.Statement)
    (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b) (hcop : Nat.Coprime a b) (heq : a + b = c) :
    Real.log (b : ℝ) ≤
      max 144
        ((EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 : ℝ) *
          (1 + Real.log (∏ p ∈ (a * b * c).primeFactors, (p : ℝ))))
```

## 2. Complete Mathematical Proof Architecture Over `K = ℚ`

Let `x : Fin 2 → ℚ := ![(a : ℚ), (b : ℚ)]`, `r = 2`, `R = 3`, `n = 0`, and
`L : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![1, 1]]`.
Note the three dot products are `L 0 ⬝ᵥ x = a`, `L 1 ⬝ᵥ x = b`, `L 2 ⬝ᵥ x = a + b = c`!

### Step A: Rational Place Computations (using verified Section 3 signatures!)
1. **`finrank ℚ ℚ = 1`:** `Module.finrank_self ℚ`.
2. **`Real.log |(NumberField.discr ℚ : ℝ)| = 0`:** From `NumberField.rootDiscr_def ℚ` and `NumberField.rootDiscr_rat`, we get `|(NumberField.discr ℚ : ℝ)| ^ (1 : ℝ)⁻¹ = 1`, hence `|(NumberField.discr ℚ : ℝ)| = 1` and `Real.log |(NumberField.discr ℚ : ℝ)| = 0`.
3. **Unique infinite place of `ℚ`:** `Rat.infinitePlace : InfinitePlace ℚ`, with `Unique (InfinitePlace ℚ)` (so `∏ w : InfinitePlace ℚ, f w = f Rat.infinitePlace`), `Rat.infinitePlace_apply w q : w q = |(q : ℝ)|`, and `Rat.isReal_infinitePlace.mult_eq_one : Rat.infinitePlace.mult = 1`.
4. **Finite places of `ℚ` and integer norms:**
   - For any `v : FinitePlace ℚ` and `m : ℤ`, `v (m : ℚ) ≤ 1` (by `NumberField.FinitePlace.mk_apply`, `norm_le_one` applied to `Rat.ringOfIntegersEquiv.symm m`, and `Rat.ringOfIntegersEquiv_symm_apply_coe`).
   - For any `v : FinitePlace ℚ`, if `Nat.Coprime a b`, then `max (v (a : ℚ)) (v (b : ℚ)) = 1`:
     - Both `v (a : ℚ) ≤ 1` and `v (b : ℚ) ≤ 1`.
     - If both were `< 1`, then both `Rat.ringOfIntegersEquiv.symm a` and `Rat.ringOfIntegersEquiv.symm b` would lie in `v.maximalIdeal.asIdeal` (by `norm_lt_one_iff_mem`), so by Bezout's identity (`Nat.Coprime` gives `u * a + w * b = 1` in `ℤ`), `1 ∈ v.maximalIdeal.asIdeal`, contradicting `v.maximalIdeal.isPrime.ne_top`!
   - Consequently, **`finiteNorm v x = 1`** for EVERY `v : FinitePlace ℚ`! (Use `ciSup_eq_of_forall_le_of_forall_lt_exists_gt` or `Fin.sup` / explicit `Fin 2` characterization of `⨆ i : Fin 2, v (x i)`!)
   - Similarly, for every `k : Fin 3`, `L k` has entries in `{0, 1}` with at least one entry equal to `1` (and `Fin.cons 1 (L k)` has `0`-th entry `1`), so **`formHeight (L k) = 0`** and **`listHeight L = 0`**!
   - And for `x = ![(a : ℚ), (b : ℚ)]` with `0 < a ≤ b`:
     - `infiniteNorm Rat.infinitePlace x = (b : ℝ)` (since `|(a : ℝ)| = a ≤ b = |(b : ℝ)|`).
     - `∏ᶠ v : FinitePlace ℚ, finiteNorm v x = ∏ᶠ v, (1 : ℝ) = 1`.
     - Therefore `relativeLogHeight x = (b : ℝ)` and **`affineHeight x = Real.log (b : ℝ)`**!

### Step B: Prime Set `T` and Local Frames `fI`, `fF`
Let `S_abc := (a * b * c).primeFactors`.
- Show how each prime `p ∈ S_abc` corresponds to a finite place `v_p : FinitePlace ℚ` via `Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ` (specifically, `Ideal.span {(p : ℤ)}` is a nonzero prime ideal of `ℤ` when `p.Prime`; pull it back along `Rat.ringOfIntegersEquiv` to get `P_p : HeightOneSpectrum (𝓞 ℚ)` with `Ideal.absNorm P_p.asIdeal = p`!).
  - Define `T : Finset (FinitePlace ℚ) := S_abc.image v_of_prime` (or filter over the finite set of `v : FinitePlace ℚ` with `v (a * b * c : ℚ) < 1`!).
  - **SUPER CLEAN TRICK (avoids needing `Ideal.absNorm` computation from scratch!):**
    - Wait: we STILL need `∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) = Real.log (∏ p ∈ S_abc, (p : ℝ))` (or `≤`! Notice `hlt` only needs `∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ Real.log (∏ p ∈ S_abc, (p : ℝ))`!).
    - For ANY `v : FinitePlace ℚ`, `v.maximalIdeal.asIdeal` corresponds via `Rat.ringOfIntegersEquiv` to a nonzero prime ideal of `ℤ`, hence `Ideal.span {(p : ℤ)}` for a unique prime `p : ℕ` with `Ideal.absNorm v.maximalIdeal.asIdeal = p` (since `𝓞 ℚ ⧸ P ≃+* ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* ZMod p` has `Nat.card = p`)!
    - And `v (m : ℚ) < 1 ↔ (p : ℤ) ∣ m` (via `norm_lt_one_iff_mem`)! So `T = {v : FinitePlace ℚ | v ((a * b * c : ℕ) : ℚ) < 1}` is finite and bijects with `(a * b * c).primeFactors` with `Ideal.absNorm v.maximalIdeal.asIdeal = p`!
- **Frames (`fI` and `fF`):**
  - At `Rat.infinitePlace`: choose `fI w := ![0, 1]` (forms `L 0 = ![1, 0]` and `L 1 = ![0, 1]`, visibly linearly independent!). Wait: their dot products are `a` and `b`, whereas we want the SMALLEST two out of `a, b, c`? Wait: `a ≤ b < c`, so `a * b / b^2 = a / b`!
  - Even better: check the exact product!
    - At `∞`: choose `fI w := ![0, 1]` → product is `(a / b) * (b / b) = a / b`! Wait: check `a * b * c`!
    - At EVERY `v ∈ T`: since `Nat.Coprime a b` and `a + b = c`, `a, b, c` are pairwise coprime! So at each `v ∈ T`, **AT MOST ONE** of `a, b, c` has `v(·) < 1` (the other two have `v(·) = 1`)!
    - Wait: if we choose `fF v` to ALWAYS include the ONE form `i_v ∈ {0, 1, 2}` with `v(L i_v ⬝ᵥ x) < 1` PLUS one other form `j_v ∈ {0, 1, 2} \ {i_v}` (note EVERY pair of distinct forms from `{![1, 0], ![0, 1], ![1, 1]}` is linearly independent over `ℚ`!), then:
      - `v(L j_v ⬝ᵥ x) = 1` and `finiteNorm v x = 1`, so the local factor at `v ∈ T` is `v(L i_v ⬝ᵥ x) * 1 = v(a) * v(b) * v(c)`!!
    - Multiply over ALL `v ∈ T`: since `v(a * b * c) = 1` for all `v ∉ T`, we get:
      $$\prod_{v \in T} \prod_{i=0}^1 \frac{v(L(f_F(v, i)) \cdot x)}{\|x\|_v} = \prod_{v \in T} v(abc) = \prod_v^{\mathrm{fin}} v(abc) = \frac{1}{abc}$$
      by **`NumberField.FinitePlace.prod_eq_inv_abs_norm`** applied to `((a * b * c : ℕ) : ℚ)`!!
    - Multiply by the infinite place factor `(a / b) * (b / b) = a / b`? WAIT A SECOND!
      - `(a / b) * (1 / (a * b * c)) = 1 / (b^2 * c) ≤ 1 / b^3 = exp(-3 * log b)` (since `b < a + b = c`!!)!!
      - WHOA!! CHECK THAT AGAIN!!
        - At `∞`, `fI w := ![0, 1]` gives `L 0 ⬝ᵥ x = a`, `L 1 ⬝ᵥ x = b`, `infiniteNorm w x = b`, so the `∞`-factor is `(a / b) * (b / b) = a / b`!
        - At `T`, the finite-place product is `1 / (a * b * c)`!
        - Total `leftHandSide L T fI fF x = (a / b) * (1 / (a * b * c)) = 1 / (b^2 * c)`!
        - Since `0 < a` and `a + b = c`, we have `b < c`, so `b ^ 3 ≤ b ^ 2 * c`, hence **`1 / (b^2 * c) ≤ 1 / b^3 = Real.exp (-3 * Real.log b)`**!!
        - And in `EffectiveSubspace.Statement` at `r = 2, R = 3, n = 0, K = ℚ`:
          `-(r + 1 / (n + 1)) * finrank ℚ ℚ * affineHeight x = -(2 + 1 / 1) * 1 * Real.log b = -3 * Real.log b`!!
        - **IT MATCHES `-3 * Real.log b` TO THE EXACT CONSTANT!!**

### Step C: Orthogonal-Vector Height Obstruction (`affineHeight y = Real.log b`)
- Suppose by contradiction `Real.log b > max 144 (singleBound 2 3 1 0 * (1 + Real.log (∏ p ∈ S_abc, p)))`.
- Apply `h 2 3 0 ℚ L T fI fF (by decide) hFrames x hx hle hlt` to obtain `y : Fin 2 → ℚ` with `y ≠ 0`, `y ⬝ᵥ x = 0`, and `affineHeight y ≤ 4 ^ 2 * (2 + 1) ^ 2 * (1 + 0) = 144`.
- Since `y ⬝ᵥ ![(a : ℚ), (b : ℚ)] = 0` and `y ≠ 0`, we have `y 0 * a + y 1 * b = 0`, so `y = c_0 • ![-(b : ℚ), (a : ℚ)]` for some `c_0 : ℚ`, `c_0 ≠ 0` (explicitly `c_0 = y 1 / a`, since `a ≠ 0`!).
- By **`NumberField.prod_abs_eq_one`** (projective scale invariance of `relativeLogHeight`!):
  `relativeLogHeight (c_0 • u) = ((∏ w, w c_0 ^ w.mult) * ∏ᶠ v, v c_0) * relativeLogHeight u = 1 * relativeLogHeight u`!
- For `u = ![-(b : ℚ), (a : ℚ)]`: `infiniteNorm Rat.infinitePlace u = max |-b| |a| = b`, and `finiteNorm v u = 1` for every `v` (same coprimality proof as `x`!).
- Hence `affineHeight y = affineHeight u = Real.log b ≤ 144`, contradicting `144 < Real.log b`! QED!!

## 3. Compiler-Verified Mathlib `v4.34.1` Signatures (Live `#check` Output)

```lean
NumberField.rootDiscr_def : ∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K],
  NumberField.rootDiscr K = ↑|NumberField.discr K| ^ (↑(Module.finrank ℚ K))⁻¹
NumberField.rootDiscr_rat : NumberField.rootDiscr ℚ = 1
Rat.ringOfIntegersEquiv : NumberField.RingOfIntegers ℚ ≃+* ℤ
Rat.ringOfIntegersEquiv_apply_coe : ∀ (z : NumberField.RingOfIntegers ℚ),
  ↑(Rat.ringOfIntegersEquiv z) = (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) z
Rat.ringOfIntegersEquiv_symm_apply_coe : ∀ (x : ℤ), ↑(Rat.ringOfIntegersEquiv.symm x) = ↑x
Rat.infinitePlace : NumberField.InfinitePlace ℚ
Rat.infinitePlace_apply : ∀ (v : NumberField.InfinitePlace ℚ) (x : ℚ), v x = ↑|x|
Rat.isReal_infinitePlace : Rat.infinitePlace.IsReal
@NumberField.InfinitePlace.IsReal.mult_eq_one : ∀ {K : Type u_1} [inst : Field K] {w : NumberField.InfinitePlace K},
  w.IsReal → w.mult = 1
@NumberField.FinitePlace.equivHeightOneSpectrum : {K : Type u_1} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      NumberField.FinitePlace K ≃ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)
@NumberField.FinitePlace.mk_apply : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : K),
  (NumberField.FinitePlace.mk v) x = ‖(NumberField.FinitePlace.embedding v) x‖
@NumberField.FinitePlace.norm_embedding : ∀ {K : Type u_1} [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : K),
  ‖(NumberField.FinitePlace.embedding v) x‖ = (NumberField.HeightOneSpectrum.adicAbv K v) x
NumberField.FinitePlace.norm_le_one : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ ≤ 1
NumberField.FinitePlace.norm_eq_one_iff_notMem : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ = 1 ↔ x ∉ v.asIdeal
NumberField.FinitePlace.norm_lt_one_iff_mem : ∀ (K : Type u_1) [inst : Field K] {R : Type u_2} [inst_1 : CommRing R]
  [inst_2 : Algebra R K] [inst_3 : IsDedekindDomain R] [inst_4 : IsFractionRing R K]
  (v : IsDedekindDomain.HeightOneSpectrum R) [inst_5 : Ring.HasFiniteQuotients R] [inst_6 : Infinite R] (x : R),
  ‖(NumberField.FinitePlace.embedding v) ((algebraMap R K) x)‖ < 1 ↔ x ∈ v.asIdeal
@NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
  (v : NumberField.FinitePlace K) {x : NumberField.RingOfIntegers K},
  x ≠ 0 → v ↑x * ↑(Ideal.absNorm v.maximalIdeal.asIdeal) ^ multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) = 1
@NumberField.FinitePlace.prod_eq_inv_abs_norm : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K] {x : K},
  x ≠ 0 → ∏ᶠ (w : NumberField.FinitePlace K), w x = ↑|(Algebra.norm ℚ) x|⁻¹
@NumberField.prod_abs_eq_one : ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K] {x : K},
  x ≠ 0 → (∏ w, w x ^ w.mult) * ∏ᶠ (w : NumberField.FinitePlace K), w x = 1
Module.finrank_self : ∀ (R : Type u_1) [inst : Semiring R] [StrongRankCondition R], Module.finrank R R = 1
@Real.log_prod : ∀ {α : Type u_1} {s : Finset α} {f : α → ℝ},
  (∀ x ∈ s, f x ≠ 0) → Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i)
Real.log_exp : ∀ (x : ℝ), Real.log (Real.exp x) = x
@Real.exp_le_exp : ∀ {x y : ℝ}, Real.exp x ≤ Real.exp y ↔ x ≤ y
```

## 4. Deliverables (NO `.zip` files!)
1. `/mnt/data/DirectArrow_Subspace_PolyAbc.lean` — complete, self-contained, unconditional, zero-`sorry`, zero-custom-axiom Lean `4.34.1` proof of `effectiveSubspace_implies_polyAbc` + `#print axioms`.
2. Short summary in your reply listing all proved helper lemmas and confirming zero bridges/assumptions and zero external connectors.
