# Specification Alignment Audit: Equality Wires and Fixed Cuts in Characteristic Zero (`C1`)

> **AI disclosure:** This specification check and its supporting script were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

- **Packet audited**: [path withheld] (all 12 entries verified `OK` against packet `SHA256SUMS`).
- **Audit question**: Does `Frozen.Statement` say what `CLAIM.md` says under `## C1`, no weaker and no narrower?
- **Result**: **`spec_aligned`**. `Frozen.Statement` accurately encodes every hypothesis, quantifier, algebraic structure, rank condition, Zariski closure condition, and strict inequality of the fixed-cut lower bound in `CLAIM.md`, without hidden narrowing assumptions or weakening shortcuts. Furthermore, `Frozen.lean` provides complete, `sorry`-free, kernel-checked derivations of the universe-polymorphic cut bound (`Frozen.cutForField`), fixed-grid hardness (`Frozen.gridHard`), universe-polymorphic grid separation (`Frozen.gridForField`), and the closed grid proposition (`Frozen.adapter : Frozen.Statement → Frozen.Consumer`). Consequently, proving `Frozen.Statement` against the exact bytes of `Frozen.lean` establishes the entirety of `CLAIM.md` across all universes.

---

## 2. Clause-by-Clause Alignment (`CLAIM.md` vs. `Frozen.lean` & `TYPES.txt`)

| `CLAIM.md` Prose | Lean Formalization (`Frozen.lean` / `TYPES.txt`) | Alignment Verdict |
|---|---|---|
| "Assume that in every finite dimension N there is a modular tensor functional over ℚ on real Euclidean N-space whose induced distance is the Euclidean distance." | `RationalFlats := ∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ`, unfolding to `∀ N : ℕ, ∃ F : TF (EuclideanSpace ℝ (Fin N)) ℚ, F.Modular ∧ F.dist = dist`. | Exact: `EuclideanSpace ℝ (Fin N)` is `PiLp 2 (Fin N → ℝ)` with `L^2` metric `dist`; `TF ... ℚ` with `F.Modular` is a modular tensor functional over `ℚ`; `F.dist = dist` matches induced and Euclidean distances. |
| "The same assumption is made for both conclusions below. It is independent of the coefficient field." | Both `Frozen.Statement` and `Frozen.Consumer` begin with `RationalFlats → ∀ (F/K : Type) [Field _] [CharZero _], ...`; `cutForField`, `gridHard`, and `gridForField` take `(supply : RationalFlats)` independent of `F` and `K`. | Exact: no flat or price structure is assumed over `F` or `K`. |
| "Let F be any field of characteristic zero." | `∀ (F : Type) [Field F] [CharZero F]` in `Statement`, lifted to `∀ (F : Type u) [Field F] [CharZero F]` in `cutForField.{u}`. | Exact (`CharZero F ↔ CharP F 0` for any `Field F`; universe convention explicitly stated in `CLAIM.md` §6). |
| "Fix a finite loopless incidence graph G with a nonempty edge set. Parallel edges are distinct." | `(G : IncidenceGraph) [Nonempty G.E]`, where `IncidenceGraph` has `V E : Type`, `[Fintype V]`, `[Fintype E]`, `left right : E → V`, `loopless : ∀ e, left e ≠ right e`. | Exact: `E` is an edge index type with endpoint maps `left, right`, so parallel edges are distinct elements of `G.E`, loops are forbidden, and `[Nonempty G.E]` enforces `G.E ≠ ∅`. |
| "Fix a finite set C of subsets of its vertices, and natural numbers b and k." | `(C : Finset (Finset G.V)) (b k : ℕ)` under `open scoped Classical`. | Exact: `G.V` is finite (`Fintype G.V`), so `Finset G.V` canonically represents all subsets of `G.V`, and `Finset (Finset G.V)` represents all finite families of vertex subsets. |
| "Suppose that every U in C has at least b edges with exactly one endpoint in U, and that k + 1 < √b in ℝ." | `(∀ U ∈ C, b ≤ (G.boundaryEdges U).card) → (k : ℝ) + 1 < Real.sqrt b →`, where `G.boundaryEdges U = {e : G.E \| ¬(G.left e ∈ U ↔ G.right e ∈ U)}`. | Exact: because `G.left e ≠ G.right e`, `¬(left e ∈ U ↔ right e ∈ U)` holds iff exactly one endpoint of `e` lies in `U`; `(k : ℝ) + 1 < Real.sqrt (b : ℝ)` is evaluated in `ℝ`. |
| "There is a natural number N such that for every natural n ≥ N and every natural t, the following implication holds." | `∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, ... → n ^ k < t`. | Exact quantifier nesting; `N` precedes both `n` and `t`. |
| "Give each of the two ends of every edge an independent label in Fin n. The equality tensor is 1 when the labels match on each edge and 0 otherwise." | `(equalityWireRaw G.E F n).coeff : (G.E × Bool → Fin n) → F`, defined as `fun x => ∏ e : G.E, if x (e, false) = x (e, true) then 1 else 0`. | Exact: evaluates to `1 : F` iff `x (e, false) = x (e, true)` for all `e : G.E`, and `0 : F` otherwise. |
| "For every U in C, split the ends according to whether their incident vertex belongs to U. A summand for U may be any tensor whose matrix for that split has rank at most t over F." | `legsOfCut G.portOwner U.val = {p : G.E × Bool \| G.portOwner p ∈ U.val}` with `portOwner (e, false) = G.left e` and `portOwner (e, true) = G.right e`; `(flatten (legsOfCut G.portOwner U.val) (t_U)).rank ≤ t` where `Matrix.rank A = Module.finrank F ↥A.mulVecLin.range`. | Exact: `flatten` forms the `Inside × Outside` matrix over `F`, and `Module.finrank F` of its column space is exact linear-algebraic matrix rank over `F`. |
| "If the equality tensor belongs to the affine Zariski closure over F of the sums of one such summand per U, then n^k < t. Closure means satisfaction of every polynomial equation over F that vanishes on all those sums." | `(equalityWireRaw G.E F n).coeff ∈ affineZariskiClosure (rankSumsOn (fun U : C => legsOfCut G.portOwner U.val) t) → n ^ k < t`, with `affineZariskiClosure S = {x \| ∀ p : MvPolynomial ι F, (∀ y ∈ S, eval y p = 0) → eval x p = 0}`. | Exact: `rankSumsOn` sums `∑ c : ↥C, t c a` (one summand per `U ∈ C`), and `affineZariskiClosure` tests vanishing of all `F`-polynomials vanishing on `S`. |
| "For every field K of characteristic zero, the grid consequence is the following. For each natural k there exist a fixed square grid of side h and a threshold N such that for every n ≥ N its contraction with edge alphabet Fin n has no border circuit of size at most n^k in the degree-component model over the algebraic closure of K." | `FixedGridCircuitHardness K := ∀ k : ℕ, ∃ h N : ℕ, ∀ n ≥ N, ¬GraphBorderAtMost (circuitModel (AlgebraicClosure K)) (SquareGrid.graph h) n (n ^ k)` inside `Consumer` and `gridHard`/`gridForField`. | Exact: unfolds to non-membership of the degree-`\|V\|` coefficient vector of `(SquareGrid.graph h).contraction K n` (mapped to `AlgebraicClosure K`) in the `imageClosure` of degree-`\|V\|` coefficient vectors of `AlgebraicClosure K`-circuits of `circuitSize ≤ n ^ k`. |
| "The growing family with side and alphabet size both n belongs to VNP over K, does not belong to VP over K and has no polynomial border-circuit bound in that model." | `IsVNP (contractionFamily K SquareGrid.graph) ∧ ¬IsVP (contractionFamily K SquareGrid.graph) ∧ ¬GraphFamily.PolynomialBorderCircuit SquareGrid.graph K` where `contractionFamily K SquareGrid.graph n = (SquareGrid.graph n).contraction K n`. | Exact: side and alphabet size are both `n`. |
| "The closed Lean propositions quantify over fields in Type. The conditional theorems cutForField, gridHard and gridForField give the cut and grid conclusions for fields in any universe. The grid witness uses fixed-grid hardness over the bottom subfield of K." | `Statement` and `Consumer` quantify over `(F : Type)` and `(K : Type)`; `cutForField.{u}`, `gridHard.{u}`, `gridForField.{u}` quantify over `Type u`; `gridForField` invokes `grid_witness_of_fixed K (gridHard h supply (⊥ : Subfield K))`. | Exact structural match. |


---

## 3. Adversarial Attack-Surface Audit

### 3.1 Casts and Numeric Coercions
- **Slope inequality `(k : ℝ) + 1 < Real.sqrt b`**: `TYPES.txt` confirms elaboration as `↑k + 1 < √↑b` in `ℝ`. Both `k : ℕ` and `b : ℕ` coerce to non-negative reals via `Nat.cast : ℕ → ℝ` prior to `+ (1 : ℝ)`, `Real.sqrt`, and `<`. Because `(b : ℝ) ≥ 0`, `Real.sqrt (b : ℝ)` never hits Mathlib's `Real.sqrt x = 0` convention for negative inputs.
- **Field homomorphisms**: `algebraMap ℚ F` in `extendEquation`/`cutForField` is injective by `[CharZero F]`, and `algebraMap K (AlgebraicClosure K)` in `DegreeBorderAtMost` is injective for every `[Field K]`.
- **Conclusion `n ^ k < t`**: Evaluated in `ℕ` with exact natural exponentiation (`HPow.hPow : ℕ → ℕ → ℕ`) and strict `<`.

### 3.2 Truncated Subtraction and Division
- **`Frozen.Statement`**: Contains **zero** `ℕ`-subtractions and **zero** `ℕ`-divisions.
- **`Frozen.Consumer` (`SquareGrid.graph n`)**: The edge set `Fin n × Fin (n - 1) ⊕ Fin n × Fin (n - 1)` uses `n - 1` on `ℕ`. At `n = 1`, `1 - 1 = 0` gives `1` vertex and `0` edges (the exact `1 × 1` grid). At `n = 0`, `0 - 1 = 0` gives `Fin 0 × Fin 0` (`0` vertices and `0` edges, the exact `0 × 0` grid). For all `n ≥ 2`, `n - 1` is un-truncated (`2 * n * (n - 1)` horizontal and vertical edges). Moreover, neither `h = 0` nor `h = 1` can ever vacuously satisfy `FixedGridCircuitHardness K`: `(SquareGrid.graph 0).contraction K n = 1` and `(SquareGrid.graph 1).contraction K n = X x₀`, both having circuit size `≤ 1 ≤ n^k` for `n ≥ 1` (`gridHard` explicitly selects `h = 3 * (k + 3)^2 ≥ 27`).
- **Functional geometry (`TF.dist`, `TF.width`)**: Divisions `/ Real.log 2` occur in `ℝ` with `Real.log 2 > 0`, converting natural-logarithm tensor functional values (`TF.wire`) to base-2 bit distances without truncation.

### 3.3 Quantifier Order and Uniformity of Constants
- **Global hypothesis**: `RationalFlats` sits outside `∀ F` in `Statement` and outside `∀ K` in `Consumer`, matching "The same assumption is made for both conclusions below. It is independent of the coefficient field."
- **Threshold `N` in `Statement`**: Quantified as `∀ F G C b k, crosses → slope → ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, closure → n ^ k < t`. Thus `N` is uniform across all `n ≥ N` and all `t : ℕ` ("The threshold precedes the choice of t"). In fact, `cutForField` proves `N` obtained at `F = ℚ` works uniformly for every characteristic-zero field `F : Type u`.
- **Grid quantifiers in `Consumer`**:
  - `FixedGridCircuitHardness K` quantifies `∀ k : ℕ, ∃ h N : ℕ, ∀ n ≥ N, ¬GraphBorderAtMost ... (SquareGrid.graph h) n (n ^ k)`: `h` and `N` depend on `k`, and are uniform across `n ≥ N`.
  - `PolynomiallyBounded f` quantifies `∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d`, which is equivalent to global polynomial growth `f(n) = n^{O(1)}`.
  - In `GraphFamily.PolynomialBorderCircuit`, requiring `∀ n : ℕ, DegreeBorderAtMost ... (s n) ...` for some `PolynomiallyBounded s` is equivalent to eventual satisfaction for `n ≥ N₀`, because for each individual `n < N₀` the polynomial `(SquareGrid.graph n).contraction K n` has a finite exact circuit size over `AlgebraicClosure K` that can overwrite `s(n)` on `n < N₀` without affecting `PolynomiallyBounded s`.

### 3.4 Implicit Class Assumptions and Universe Scope
- Inspection of raw binders in `TYPES.txt` confirms `Frozen.Statement` takes **only** `[Field F]`, `[CharZero F]`, and `[Nonempty G.E]`, while `Frozen.Consumer` takes **only** `[Field K]` and `[CharZero K]`. Because `open scoped Classical` is active, no caller-supplied `[DecidableEq G.V]` or `[DecidableEq G.E]` instances are required.
- Universe polymorphism is transparently addressed: `Statement` and `Consumer` are closed propositions (`Prop`) quantifying over `F, K : Type` (`Type 0`), while `cutForField.{u}`, `gridHard.{u}`, and `gridForField.{u}` prove the arbitrary-universe (`Type u`) versions from `Statement` alone (by pulling equations down to `ℚ : Type 0` via `factorLabels` and `extendEquation`). Thus restricting `F : Type` inside `Statement` loses zero mathematical strength.

### 3.5 Vacuous Hypotheses and Edge Cases
- **`RationalFlats` at `N = 0`**: `EuclideanSpace ℝ (Fin 0)` is a 1-point metric space `{0}` with `dist 0 0 = 0`, for which the trivial functional (`0` on `t.NZ`, `⊥` otherwise, with `LogVal.trivial ℚ`) satisfies `TF`, `TF.Modular` (since `x.Supplies t` entails `t.NZ → x.NZ`), and `F.dist = dist`. Hence `N = 0` introduces no hidden impossibility.
- **Degenerate cuts `U = ∅` or `U = univ`**: Since `k : ℕ`, `(k : ℝ) + 1 ≥ 1`, so `(k : ℝ) + 1 < Real.sqrt b` forces `b > (k + 1)^2 ≥ 1`, i.e., `b ≥ 2`. Any `U ∈ C` has `(G.boundaryEdges U).card ≥ b ≥ 2`, automatically excluding `0`-crossing cuts `∅` and `univ`.
- **Empty cut family `C = ∅`**: Explicitly allowed by `CLAIM.md` ("The set C may be empty"). When `C = ∅`, `↥C` is empty, `rankSumsOn` evaluates every empty sum `∑ c : ↥C, t c a` to `0`, yielding `rankSumsOn ... t = {0}` and `affineZariskiClosure {0} = {0}` (tested via coordinate monomials `X i`). For `n ≥ 1` (choosing `N ≥ 1`), `(equalityWireRaw G.E F n).coeff (fun _ => 0) = 1 ≠ 0`, so membership in `{0}` is false for all `t : ℕ` in both `CLAIM.md` and `Frozen.Statement`.
- **Duplicate end-splits**: `rankSumsOn` indexes summands over `(fun U : ↥C => legsOfCut G.portOwner U.val)`, NOT over the deduplicated image `C.image (legsOfCut G.portOwner)`. When distinct `U₁ ≠ U₂` in `C` differ by isolated vertices and induce the same port split, `rankSumsOn` grants one rank-`≤ t` summand to each `U ∈ C`, matching "the sums of one such summand per U" and "different vertex subsets may yield the same split of ends".

### 3.6 Unfolding Audit and Consumer Linkage (`Statement → Consumer`)
- Every custom constant in `Frozen.Statement` and `Frozen.Consumer` was unfolded in `TYPES.txt` and the 9 referenced `OAI` files:
  - `EuclideanSpace ℝ (Fin N)` is `WithLp 2 (Fin N → ℝ)` (`L^2` Euclidean norm/metric, confirmed by `EuclideanSpace.norm_eq` in `OrthogonalCutLoad.lean`, never `Pi`'s `L^∞` distance).
  - `Matrix.rank` over `[Field F]` with finite row/column index types `Inside` and `Outside` (`Module.finrank F ↥A.mulVecLin.range`) equals exact column/row/determinantal rank over `F` even in zero-row or zero-column cases.
  - `affineZariskiClosure` (`SpectralBooks`) and `imageClosure` (`BorderVNP`) are definitionally identical: `{x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0}`.
- **Consumer linkage**: `Frozen.adapter : Frozen.Statement → Frozen.Consumer` is completely proved in `Frozen.lean` without `sorry`:
  1. `factorLabels` + `extendEquation` + `cutForField` lift `Statement` instantiated at `ℚ` to any characteristic-zero field `F : Type u`.
  2. `gridHard` instantiates `cutForField` at `AlgebraicClosure F` on `G = SquareGrid.graph (3 * (k + 3)^2)` with `C = CircuitSlot.balancedFamily G.V`, `b = (k + 3)^2`, exponent `k + 1`, and threshold `max N (4 * (d + 1))`, combining `SquareGrid.balanced_cut` with `IncidenceGraph.border_circuit_wire_cut_sums` to establish `FixedGridCircuitHardness F`.
  3. `gridForField` pairs `gridHard h supply K` with `grid_witness_of_fixed K (gridHard h supply (⊥ : Subfield K))`, directly proving all four conjuncts of `Consumer`.


---

## 4. Instance and Independent Computational Verification

An independent exact Python verification script (`verify_c21.py`, free of bare `assert` statements and using exact `fractions.Fraction` over `ℚ` and exact arithmetic modulo `2` over `ZMod 2`) was executed under `nice -n 19` in both `python3 -B` (`__debug__=True`) and `python3 -B -O` (`__debug__=False`) modes (`verify_c21.log`).

### 4.1 Given Satisfier (`Frozen.satisfier`)
- **Instance**: `good = ℚ`, `G = parallel (Fin 9)` (`V = Bool`, `E = Fin 9`, 9 loopless parallel edges `false → true`), `C = {leftVertex (Fin 9)} = {{false}}`, `b = 9`, `k = 1`.
- **Verification**: `[Field ℚ]` and `[CharZero ℚ]` hold; `[Nonempty (Fin 9)]` holds; `(G.boundaryEdges {false}).card = 9 ≥ 9`; `(1 : ℝ) + 1 = 2 < 3 = √9`. At `n = 2`, `NontrivialCase ℚ` evaluates `equalityWireRaw` to `1` on the all-`0` assignment and `0` on `(e, z) ↦ z ? 1 : 0`. Exhaustive evaluation of all `512 × 512 = 262,144` entries of `flatten (legsOfCut G.portOwner {false}) W` yields the exact `512 × 512` identity matrix (`512` diagonal ones, `261,632` off-diagonal zeros), confirming `oneCut ℚ G {false} n (n ^ 9)` for `n ≥ 2` and `n ^ 1 < t` whenever `t ≥ n ^ 9` (`N = 2`).

### 4.2 Given Excluded Case (`Frozen.excluded`)
- **Instance**: `bad = ZMod 2` (`𝔽₂`, characteristic `2 > 0`) on the same graph and cut data.
- **Verification**: `ZMod 2` satisfies `NontrivialCase (ZMod 2)` and `CutData (ZMod 2)` (`testData bad`), confirming the equality tensor and single-cut rank `n ^ 9` remain nontrivial over `𝔽₂`, while `[CharZero (ZMod 2)]` fails (`1 + 1 = 0`, `positiveExcluded`), so `¬Hyp (ZMod 2)`. Over positive characteristic, `ℚ` has no ring homomorphism into `F`, blocking `cutForField` and properly matching `CLAIM.md`'s characteristic-zero scope.

### 4.3 Given Boundary Case (`Frozen.boundary` and `Frozen.squareTest`)
- **Rank boundary (`t = 512` vs. `t = 511`)**: On `G = parallel (Fin 9)`, `U = {false}`, `n = 2`, `oneCut ℚ G U 2 t ↔ 2 ^ 9 ≤ t`. At `t = 512`, `W ∈ rankSumsOn ⊆ affineZariskiClosure` (`2 ^ 1 = 2 < 512`). At `t = 511`, the degree-`512` determinant polynomial `det(X_{join(r(a), c(b))})` vanishes identically on every tensor of cut-rank `≤ 511` (and thus on `affineZariskiClosure`), yet evaluates to `det(I_{512}) = 1 ≠ 0` on `W` (`fullMinor`), refuting `oneCut ℚ G U 2 511`.
- **Slope boundary (`k + 1 < √b`)**: At `b = 9` (`√b = 3`), `k = 1` satisfies `1 + 1 = 2 < 3`, whereas the boundary value `k = 2` (`2 + 1 = 3 ≮ 3`) is strictly excluded.
- **Zariski closure vs. rational points (`squareTest`)**: Verified `(-1) = i^2` lies in the `ℂ`-range of `z ↦ z^2`, has no rational preimage `q ∈ ℚ` with `q^2 = -1`, and satisfies `coordinatePower m (-1) = (-1)^m • coordinatePower m (1^2)` over `ℚ`.

### 4.4 Own Multi-Cut and Edge-Case Instances
- **Multi-cut graph with distinct splits and internal edges**: Let `V = {0, 1, 2}`, `E = {e₀: 0→2, e₁: 0→2, e₂: 0→1, e₃: 1→2}` (`|E| = 4`, loopless, parallel edges `e₀, e₁`), `C = {U₁ = {0}, U₂ = {0, 1}}`, `b = 3`, `k = 0` (`0 + 1 = 1 < √3 ≈ 1.732`).
  - `U₁` crosses `{e₀, e₁, e₂}` (`3 ≥ b`) with `e₃` internal to `U₁ᶜ`; `U₂` crosses `{e₀, e₁, e₃}` (`3 ≥ b`) with `e₂` internal to `U₂`; `legsOfCut(U₁) ≠ legsOfCut(U₂)`.
  - At `n = 2`, exact Gaussian elimination over `ℚ` confirms internal edges cancel on each cut (`rank_{U₁}(W) = rank_{U₂}(W) = 2^3 = 8`).
  - **Exclusion of `t = 1` from `affineZariskiClosure(rankSumsOn(C, 1))`**: Fixing `(e₂, ·) = (e₃, ·) = 0` projects onto a `4 × 4` submatrix on `(e₀, e₁)` where `W` restricts to `I₄` (`det = 1`), while any `T₁ + T₂ ∈ rankSumsOn(C, 1)` restricts to a sum of two rank-`≤ 1` matrices on `(e₀, e₁)` (rank `≤ 2`, `4 × 4` determinant `0`). Thus this degree-`4` determinant polynomial over `ℚ` vanishes on all of `rankSumsOn(C, 1)` and its Zariski closure, forcing `t > 1 = 2^0`.
  - **Explicit `t = 4` decomposition**: Splitting `W = h₀ + h₁` by `e₀`-label `0` vs. `1` achieves `rank_{U₁}(h₀) = 4` and `rank_{U₂}(h₁) = 4`, satisfying `W ∈ rankSumsOn(C, 4)` with `2^0 = 1 < 4`.
- **Duplicate end-splits & empty `C`**: Adding isolated vertex `2` to `3` parallel edges `0 → 1` gives `U_a = {0} ≠ U_b = {0, 2}` with identical `legsOfCut`, reaching `W` at `n = 2` with `t = 4` (`2t = 8 = 2^3`, `2^0 = 1 < 4`) versus single-cut `t = 8`. For `C = ∅`, `W(0) = 1 ≠ 0` excludes `W` from `affineZariskiClosure {0} = {0}` for all `n ≥ 1`.
- **Consumer arithmetic (`gridHard`)**: Verified `b = (k + 3)^2`, `m = 3b ≥ 27`, balanced-cut cardinality bounds, `(k + 1) + 1 < √b`, and `(3 n^k + 1)(m^2 + 1) ≤ n^{k+1}` for all `n ≥ 4(m^2 + 1)` across `k = 0..5`.
