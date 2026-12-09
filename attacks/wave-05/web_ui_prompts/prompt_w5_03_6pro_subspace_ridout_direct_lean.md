# Stage-B Wave 5 · Slot `W5-03` (`GPT-6-Pro` `[lean-direct]` Tier-B: `EffectiveSubspace.Statement → EffectiveRidout.Statement` (`R7`))

## 0. Sandbox, Specification Integrity & Safety Rules (MANDATORY)
1. **Direct Archive Compilation (`[lean-direct]`):** Extract the attached `statements_only.tar`, import the **unmodified** `EffectiveSubspace` and `EffectiveRidout` modules verbatim:
   ```lean
   import EffectiveSubspace
   import EffectiveRidout
   ```
   and **actually compile your Lean `4.34.1` file against unmodified `statements_only` inside your sandbox using Lean `4.34.1` + Mathlib** before finalizing!
   - **NEVER** modify `statements_only/*.lean`, re-declare `Statement`, reference `*.statement` (`sorry`), or use `sorry`, `admit`, or custom `axiom`.
   - **NEVER** invoke any GitHub connector, external repository action, or outbound write tool.
   - **NO `.zip` bundles!** Return ONLY individual downloadable files: `/mnt/data/DirectArrow_Subspace_Ridout.lean` (plus optional `.md` report).
2. **Gate-A Locked Target Signature (MUST APPEAR VERBATIM AT TOP LEVEL & PASS `#print axioms` WITH ONLY STANDARD AXIOMS):**
   ```lean
   theorem effectiveSubspace_implies_effectiveRidout :
       EffectiveSubspace.Statement → EffectiveRidout.Statement
   ```

## 1. Audited Mathematical Blueprint (`B35` / `R7`)
Given `h : EffectiveSubspace.Statement`, `d t : ℕ` (`2 ≤ d`), `f : Polynomial ℤ` (`f.natDegree = d`, `Irreducible (f.map (Int.castRingHom ℚ))`), `α : ℝ` (`Polynomial.aeval α f = 0`), `S : Finset ℕ` (`∀ l ∈ S, l.Prime`), `x y : ℤ` (`x ≠ 0`, `0 < y`, `IsCoprime x y`) with `ridoutExplicit d t * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y`, assume for contradiction:
`|α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) ≤ (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1))`.

1. **Number field `K` (no full `d!`-degree splitting field even needed — `K = ℚ(α)` of degree `d` ALREADY suffices!!):**
   - Wait — CHECK THIS! Does `K := AdjoinRoot (f.map (Int.castRingHom ℚ))` (of degree `d`, NOT `d!`) already suffice?!
   - Let `α_K : K := AdjoinRoot.root _` with real embedding `φ_0 : K →+* ℝ` sending `α_K ↦ α` (hence infinite place `w_0 : InfinitePlace K` with `w_0 (x - y * α_K) = |x - y * α|`).
   - At `w_0`, choose the two linear forms `L_0 = ![1, -α_K]` and `L_1 = ![0, 1]` (`L_0 ⬝ᵥ ![x, y] = x - y * α_K`, `L_1 ⬝ᵥ ![x, y] = y`)!
   - At every OTHER infinite place `w ≠ w_0` of `K`, choose the coordinate frame `L_2 = ![1, 0]` and `L_1 = ![0, 1]`!
     - Wait: check the infinite-place contribution of `L_2, L_1` at `w ≠ w_0`! At `w ≠ w_0`, `(w(x)/max(w(x), w(y))) * (w(y)/max(w(x), w(y))) = (|x| * |y|) / H^2 ≤ 1`!
     - Whereas at `w_0` (which is REAL, `w_0.mult = 1`!), `(w_0(x - y α_K) / H) * (w_0(y) / H) = |x - y α| * y / H^2`!
     - WAIT A SECOND! To get `exp(-(2 + 1/(n'+1)) * [K:ℚ] * affineHeight ![x, y])` = `H ^ (-(2 + 1/(n'+1)) * d)`, the product over ALL infinite places needs `|x - y α|` at EVERY infinite place (multiplicity sum `d`) — OR `K = ℚ(α)` only gives `|x - y α|` with exponent `1`, NOT `d`!!
     - **YES! THAT'S WHY `B35` USES A FIELD `K` WHERE `α_K` ONLY NEEDS `w_0`, OR USES `K = ℚ(α)`? NO — WAIT:**
       - Check the exponent of `affineHeight ![x, y]` in `EffectiveSubspace.lean`:
         `affineHeight ![x, y] = Real.log H` (since `relativeLogHeight ![x, y] = H ^ d` and `affineHeight` divides by `d = finrank ℚ K`!).
         Then `-(r + 1/(n+1)) * finrank ℚ K * affineHeight ![x, y] = -(2 + 1/(n+1)) * d * log H`!
       - So the LHS product MUST be `≤ H ^ (-(2 + 1/(n+1)) * d)` — which requires **splitting-field / conjugate invariance** (or choosing `L_σ = ![1, -σ(α)]` at each complex embedding `w`? No, if `K` is a Galois closure / splitting field of `f` over `ℚ`, then for EVERY infinite place `w` of `K` with embedding `φ_w : K →+* ℂ`, `φ_w(K)` contains `α`, so there exists a root `β_w ∈ K` of `f` with `φ_w(β_w) = α`!! Wait: `β_w = φ_w⁻¹(α)` is a root of `f` in `K`, so `w(x - y * β_w) = |x - y * α|` at **EVERY SINGLE** infinite place `w` of `K`, giving `∏_w (w(x - y β_w) * w(y) / H^2)^{w.mult} = (|x - y α| * y / H^2)^d` where `d_K = [K : ℚ] ≤ d!`!!).
   - **EXACTLY!** Using the splitting field `K = (f.map (Int.castRingHom ℚ)).SplittingField` (`[NumberField K]`, `finrank ℚ K ≤ d.factorial`):
     - Let `L` consist of `![1, 0]`, `![0, 1]`, plus `![1, -β]` for each root `β ∈ K` of `f` (`R ≤ d + 2`)!
     - At EVERY `w : InfinitePlace K`, pick the root `β_w ∈ K` whose image under `w`'s embedding into `ℂ` equals `(α : ℂ)`! Then `w(x - y β_w) = |x - y α|`, and since `∑_w w.mult = [K : ℚ]`, the infinite-place product equals `(|x - y α| * y / H^2) ^ [K : ℚ]`!
     - Let `T : Finset (FinitePlace K)` be all finite places of `K` lying over primes `l ∈ S`. At each `v ∈ T`, pick `![1, 0]` and `![0, 1]`: their local product is `(v(x) * v(y)) / 1 = v(x) * v(y)` (since `IsCoprime x y` implies `finiteNorm v ![x, y] = 1`!). Multiplying over all `v | l` gives `(padicNorm l x * padicNorm l y) ^ [K : ℚ]`!
     - Hence `leftHandSide = ((|α - x/y| * (y/H)^2) * ∏_{l ∈ S} padicNorm l x * padicNorm l y) ^ [K : ℚ] ≤ (y ^ (-2 - 1/(t+1))) ^ [K : ℚ]`.
     - Bound `H = max |x| y ≤ 2 * (coefficientNorm f + 1) * y` (using `|α| ≤ coefficientNorm f` since `f(α) = 0`, and `|α - x/y| ≤ 1` when `y` is large), and choose `n' := 2 * t + 1` so `y ^ (-2 - 1/(t+1)) ≤ H ^ (-2 - 1/(n'+1))`!
2. **Compare constants (keep giant powers symbolic — zero `whnf` blowup!):**
   - Bound `listHeight L`, `Real.log |(discr K : ℝ)|`, and `∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ [K : ℚ] * logSum S`, and show `singleBound 2 R [K : ℚ] (2 * t + 1) * (1 + listHeight L + log |discr K| + ...) < Real.log H` from `ridoutExplicit d t * (1 + log (coefficientNorm f) + logSum S) ≤ Real.log y`!
   - Apply `h` (`EffectiveSubspace.Statement`) to obtain `z ≠ 0` with `z ⬝ᵥ ![x, y] = 0` and `affineHeight z ≤ 4^2 * 3^2 * (1 + listHeight L) = 144 * (1 + listHeight L)`.
   - By projective invariance (`NumberField.prod_abs_eq_one`), `affineHeight z = affineHeight ![-y, x] = Real.log H`, contradicting `144 * (1 + listHeight L) < Real.log H`!

## 2. Verification Requirements
1. Compile `/mnt/data/DirectArrow_Subspace_Ridout.lean` against unmodified `statements_only` on Lean `4.34.1` with **exit `0`**, **0 errors**, **0 `sorryAx`**, and **0 custom axioms** via `#print axioms`.
2. Return `/mnt/data/DirectArrow_Subspace_Ridout.lean` (NO `.zip`!) plus exact compiler + `#print axioms` output.
