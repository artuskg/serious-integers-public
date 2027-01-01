# Specification Audit Report: Claim C1 (Cross-Tree Bridge Formal Core)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Packet Integrity and Target Definition
- **Input verification**: SHA-256 digests of `CLAIM.md`, `Frozen.lean`, and `TYPES.txt` match `SHA256SUMS` (`d2dee9ed...`, `cf3b903b...`, `a1844b30...`).
- **Target proposition**:
  ```lean
  def Frozen.Statement : Prop :=
    ArithmeticProofFramework.DyadicCycleLowerBound → GaussianFoundations.Seed.Claim
  ```
  Both sides are imported directly from `P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound` and `GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Main` without local redefinition or wrapper aliases.

## 2. Semantic Equivalence with `CLAIM.md`
1. **Direct form**: `CLAIM.md` §"Statement in Words" (paragraph 1) asks for the exact implication `ArithmeticProofFramework.DyadicCycleLowerBound -> GaussianFoundations.Seed.Claim`, which is byte-for-byte `Frozen.Statement`.
2. **Contrapositive form**: `TYPES.txt` gives `GaussianFoundations.Seed.Claim := ¬GaussianFoundations.Seed.CrossingBuilt` and
   ```lean
   def ArithmeticProofFramework.DyadicCycleLowerBound : Prop :=
     ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ (N : ℕ) in Filter.atTop,
       ∀ (J : ℕ), ↑J ≤ 2 ^ (δ * ↑N) →
         ¬ArithmeticProofFramework.HasDyadicCycleApproximation N J
           (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))
   ```
   Classically (`P → ¬Q ↔ Q → ¬P`), pushing negation across `∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ...`, `∃ᶠ N in Filter.atTop` (`¬∃ᶠ ↔ ∀ᶠ ¬`), and `∀ J, ↑J ≤ ... → ¬...` yields:
   ```lean
   GaussianFoundations.Seed.CrossingBuilt →
     ∀ (δ : ℝ) (C : ℕ), 0 < δ → ∀ᶠ (N : ℕ) in Filter.atTop,
       ∃ (J : ℕ), (J : ℝ) ≤ 2 ^ (δ * (N : ℝ)) ∧
         HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))
   ```
   This matches `CLAIM.md` paragraph 2 verbatim ("from `GaussianFoundations.Seed.CrossingBuilt`, for every `delta > 0` and every natural number `C`, eventually in `N` there exists a dyadic four-cycle approximation modulo integers with at most `2^(delta * N)` tables"), where `HasDyadicCycleApproximation` supplies `t : Fin J → DyadicFourCycleTable N` (`J` tables) and integer shift `Z : (Fin 4 → Fin (2 ^ N)) → ℤ` ("modulo integers") at scale `θ = 1 / 2 ^ (C * N)` and accuracy `acc = 1 / 2 ^ (2 * C * N)`.
3. **Cross-tree structural alignment**:
   - **Target indicator**: At `N = k`, `oppositePairIndicator N` and `Seed.crossing (2 ^ k)` have identical domain `(Fin 4 → Fin (2 ^ N)) → ℤ` and body `if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0`.
   - **Cycle topology**: `DyadicFourCycleTable.contract` pairs `(0,1)` via `hAbel : Fin (2^p)`, `(2,3)` via `i₂₃ : Fin (2^p)`, `(1,2)` via `signType_9 : Fin (2^(N-p))`, and `(3,0)` via `signType_10 : Fin (2^(N-p))`. `Seed.IsSquare` + `Seed.IsThin` uses the exact same cyclic edge assignment `(0,1): ab ≤ 2^((θ+δ')k)`, `(2,3): cd ≤ 2^((θ+δ')k)`, `(1,2): bc ≤ 2^((1-θ+δ')k)`, `(3,0): da ≤ 2^((1-θ+δ')k)`, plus small diagonals `(0,2): ac ≤ 2^(δ' k)` and `(1,3): bd ≤ 2^(δ' k)`.
   - **Bridge reduction**: If `crossing (2^k) ∈ nearSpan ℚ (2^(-C' k)) 𝓕`, choosing an `ℝ`-basis `Z₁,…,Zₘ` (`m ≤ 2^(4k)`) of `span_ℝ {Z ∈ ℤ^ι | dist_∞(Z, span_ℝ 𝓕) ≤ 2^(-C' k)}`, expanding `θ · crossing = ∑ αᵣ Zᵣ`, and splitting `αᵣ = round(αᵣ) + βᵣ` (`|βᵣ| ≤ 1/2`) places `θ · crossing` within `(m/2)·2^(-C' k) ≤ 2^(-(C'-4)k)` of `span_ℝ(𝓕) + ℤ^ι`. Reducing `span_ℝ(𝓕)` coefficients mod `ℤ`, binary-expanding `[0,1)` coefficients to `O(C k)` dyadic places (absorbed into `1 / 2 ^ t.h`), pulling out `ac · bd` diagonals, block-partitioning `ab, cd` into `2^p`-blocks (`p = min(k, ⌊θ k⌋)`) and `bc, da` into `2^(k-p)`-blocks, and zero-padding inactive indices via `SignType.zero` yields `J ≤ O(C k) · 2^(7 δ' k + 8) ≤ 2^(δ k)` tables for `δ' = δ / 10` and large `k = N`.

## 3. Adversarial Vector Audit
- **Casts and coercions**:
  - `↑J ≤ 2 ^ (δ * ↑N)` casts `J, N : ℕ` to `ℝ` and uses `Real.rpow` on positive base `2 : ℝ`.
  - `(1 / 2 ^ (C * N))` and `(1 / 2 ^ (2 * C * N))` in `DyadicCycleLowerBound` have expected type `ℝ` from `HasDyadicCycleApproximation : ℕ → ℕ → ℝ → ℝ → Prop`; `#print` shows no outer `↑(...)`, and `Frozen.lean:64` reduces `1 / 2 ^ (1 * 1 : ℕ)` and `1 / 2 ^ (2 * 1 * 1 : ℕ)` to `1/2` and `1/4` in `ℝ` via `norm_num`.
  - `SignType → ℝ` in `contract` maps `{.neg, .zero, .pos} ↦ {-1, 0, 1}` in `ℝ` before multiplication and summation.
  - `nearSpan ℚ ε 𝓕` spans integer vectors `S ⊆ ℤ^ι` over `ℚ`; for `crossing (2^k) ∈ ℤ^ι` on finite `ι`, membership in `span_ℚ(S)` and `span_ℝ(S)` coincide.
- **Truncated subtraction and division**:
  - `N - self.p` in `DyadicFourCycleTable` (`Fin (2 ^ (N - self.p))`) is guarded by field `hp : self.p ≤ N`, preventing `ℕ` truncation.
  - `1 - θ + δ` (`IsThin`), `-(C * ↑k)` (`CrossingBuilt`), `|θ * ... - ∑ ... - ↑(Z x)|`, and `|v i - u i|` are `ℝ` subtractions; every `/` divides in `ℝ` by `(2 : ℝ) ^ m > 0`.
- **Quantifier order, filter polarity, and uniformity**:
  - `DyadicCycleLowerBound` binds uniform `(δ, C)` before `N` under `∃` with conjunction `0 < δ ∧ ...` (no `0 < δ → ...` vacuity trap).
  - `∃ᶠ N in Filter.atTop` (`DyadicCycleLowerBound`) meets `∀ᶠ k in Filter.atTop` (`CrossingBuilt`) infinitely often since `Filter.atTop` on `ℕ` is `NeBot`.
  - Per-element `∃ θ ∈ [0,1]` in `IsThin δ k F` matches per-table `(t j).p ≤ N` in `Fin J → DyadicFourCycleTable N`.
- **Implicit class assumptions**:
  - `Frozen.Statement`, `Frozen.Consumer`, and `Frozen.adapter` take zero type or typeclass parameters; internal `[Field ℚ]`, `[IntCast ℚ]`, `[IntCast ℝ]`, `[DecidableEq Bool]`, `[Fintype Bool]`, and `[CommRing ℤ]` are canonical concrete instances.
- **Vacuity and unfolding checks**:
  - `DyadicCycleLowerBound` is inhabited (`ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound`) and nontrivial (at `J = 0` and `C, N ≥ 1`, `dist(2^(-CN), ℤ) = 2^(-CN) > 2^(-2CN)`, so `J = 0` never satisfies the approximation; at `C = 0`, `θ = acc = 1` holds trivially for `J = 0, Z = 0`, forcing any witness to have `C ≥ 1` while keeping `∀ C : ℕ` valid in the contrapositive).
  - `CrossingBuilt` is non-vacuously false: replacing `crossing (2^k)` (`x 0 = x 2 ∧ x 1 = x 3`) with adjacent matching `x 0 = x 1 ∧ x 2 = x 3` satisfies every clause of `CrossingBuilt` using singleton `𝓕`, `θ = 1`, `ab = cd = 2^k`, `bc = da = ac = bd = 1`, and zero approximation error. Thus `Seed.Claim` holds specifically because of opposite-pair crossing topology, not a malformed constraint. *(Erratum, 2027-01-01: corrected `cd = 1` to `cd = 2^k` so both adjacent pairs `x 0 = x 1` and `x 2 = x 3` carry full rank `2^k`; the locked Lean implication in `Frozen.lean` / `Proof.lean` is unchanged.)*
- **Consumer feeding**:
  - `Frozen.Consumer := GaussianFoundations.Cost.SwapArrayLowerBound` is the exact conclusion of `swapArrayLowerBound_of_claim` (referred to in `CLAIM.md` prose as `GaussianFoundations.SwapArrayLowerBound`).
  - `Frozen.adapter` is the explicit proof term `fun bridge => swapArrayLowerBound_of_claim (bridge dyadicCycleLowerBound)`, routing `dyadicCycleLowerBound` through `Statement` into `swapArrayLowerBound_of_claim` without invoking `GaussianFoundations.Seed.claim`.
  - `SwapArrayLowerBound` itself is non-vacuous: `swapArray Bool` is realizable at excess cost `x = 2 ρ log 2` (`p = q = 2, s = 4, s' = 1`), and the conclusion `c * ρ ^ 2 ≤ x` for `ρ ∈ (0, ρ₀)` is a genuine quadratic communication/entanglement price lower bound.

## 4. Controls and Custom Instance Tests
All checks were executed with exact `Fraction` arithmetic in `sanity_check.py` under `python3 -B` and `python3 -B -O` (logged in `sanity_check.log`):
1. **`Frozen.satisfier` (`N = 1, p = 0, h = 4`)**: `edgeTable` sums `(-1)·1·1·1 = -1` over `1·1·2·2 = 4` index tuples, giving `edgeTable.contract x = -4/16 = -1/4 < 0` on all 16 points of `Point 1`. With `good = oppositePairIndicator 1`, `good(0000) = 1`, `good(0010) = 0`, error on the 4 opposite-pair points (`0000, 0101, 1010, 1111`) is `|(1/2)·1 - (-1/4) - 1| = |-1/4| = 1/4`, and error on the remaining 12 points is `|0 - (-1/4) - 0| = 1/4`.
2. **`Frozen.excluded`**: With zero-carry `bad = 0` at `x = 0000`, `|(1/2)·1 - (-1/4) - 0| = 3/4 > 1/4`, refuting `Hyp bad`.
3. **`Frozen.boundary` (`N = C = J = 1`, `θ = 1/2, acc = 1/4`)**: `(fun _ => edgeTable, good)` witnesses `HasDyadicCycleApproximation 1 1 (1/2) (1/4)`. Across all `Z : Point 1 → ℤ`, `min_{z ∈ ℤ} |3/4 - z| = 1/4` (uniquely `z = 1`) and `min_{z ∈ ℤ} |1/4 - z| = 1/4` (uniquely `z = 0`), confirming `acc = 1/4` is tight for `edgeTable` and uniquely forces `Z = good`.
4. **Custom instance (`N = k = 2, C = 1`, `θ = 1/4, acc = 1/16`, all `4^4 = 256` points)**:
   - *Constant-table failure*: Unlike `N = 1` (where `-1/4` sits distance `1/4` from both `0` and `1/2` mod `1`), at `N = 2, C = 1` any constant table `c` incurs error `≥ 1/8 > 1/16` because `|(1/4 - c) - (-c)| = 1/4 > 2·(1/16)`.
   - *Explicit cross-tree bridge witness*: Defining `Seed.IsSquare 2 2 2 2 1 4 F` (splitting `x 0` into 2 bits across `ab = 2, da = 2`, forwarding through `bc = 2, cd = 2` to `x 2`, and matching `x 1 = x 3` via `bd = 4`) reproduces `crossing 4` on all 256 points. Expanding the `bd = 4` diagonal into `J = 4` tables of `DyadicFourCycleTable 2` (`p = 1, h = 2`, using `{SignType.zero, SignType.pos}`) yields `∑_{j=0}^3 (t j).contract x = (1/4) · oppositePairIndicator 2 x` identically across all 256 points (`Z = 0`, error `0 ≤ 1/16`).
