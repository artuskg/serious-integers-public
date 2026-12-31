# Specification Alignment Report: Planar Crossing Obstruction to Liouville Flat Certificate

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

`Frozen.Statement` (together with `Frozen.Consumer`, `Frozen.sourceIdentical`, `Frozen.repack`, `Frozen.realRoot`, and `Frozen.adapter` in `Frozen.lean`) states what `CLAIM.md` states, neither weaker nor narrower:

1. **Exact Premise Parity (`Frozen.Claim`)**: `Frozen.ofInt`, `Frozen.Near`, `Frozen.nearSpan`, `Frozen.crossing`, `Frozen.IsSquare`, `Frozen.IsThin`, `Frozen.CrossingBuilt`, and `Frozen.Claim` match both the prose specification in `CLAIM.md` and the verbatim upstream definitions in `UPSTREAM_REF/PlanarCrossing_Defs.lean`. `Frozen.sourceIdentical` proves `GaussianFoundations.Seed.Claim = Frozen.Claim` by kernel `rfl` (definitional equality, including `nearSpan ℚ`).
2. **Exact Conclusion Parity (`Frozen.DyadicCycleLowerBound`)**: `Frozen.oppositePairIndicator`, `Frozen.DyadicFourCycleTable`, `Frozen.DyadicFourCycleTable.contract`, `Frozen.HasDyadicCycleApproximation`, and `Frozen.DyadicCycleLowerBound` match the prose specification in `CLAIM.md` and mirror `UPSTREAM_REF/DyadicFourCycleTable.lean` field-for-field and token-for-token.
3. **Genuine End-to-End Bridge (`Frozen.adapter : Frozen.Statement → Frozen.Consumer`)**: `Frozen.realRoot` applies a proof `h : Frozen.Statement` to the imported theorem `GaussianFoundations.Seed.claim` (`UPSTREAM_REF/PlanarCrossing_Main.lean`) via `sourceIdentical.mp` and transports the negated dyadic approximation predicate across the distinct table structure types via `Frozen.repack` (preserving $\delta$, $C$, and the infinite set of excluded widths). `Frozen.adapter` feeds `Frozen.realRoot h` directly into `ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate` (`UPSTREAM_REF/NonemptyLiouvilleFlatCertificate.lean`) to yield `Frozen.Consumer`, which is the unaltered upstream `Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate`. No extra hypothesis or native dyadic lower-bound proof is imported or assumed.

---

## 2. Clause-by-Clause Alignment (`CLAIM.md` vs `Frozen.lean` & `UPSTREAM_REF/`)

### 2.1 Domain, Target Array, and Scalar Casts

| `CLAIM.md` Clause | `Frozen.lean` Formalization | Alignment Verification |
| :--- | :--- | :--- |
| `[m]` = integers $0 \le z < m$; naturals include $0$; width-$n$ label $x \in [2^n]^4$ | `Fin 4 → Fin (2 ^ k)` / `Fin 4 → Fin (2 ^ N)` with `k, N : ℕ` | `Fin m` is $\{0, \dots, m-1\}$; `ℕ` includes $0$; `2 ^ n ≥ 1` so `Fin (2 ^ n)` has $2^n$ elements. |
| Integer array $D_n(x) = 1$ if $x_0 = x_2 \land x_1 = x_3$, else $0$; equals both `crossing (2^n)` and `oppositePairIndicator n` | `crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0`; `oppositePairIndicator (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0` | Return type is `ℤ`; at `N = 2 ^ n` vs `n`, `crossing (2 ^ n)` and `oppositePairIndicator n` are definitionally equal. |
| Cast arrays entry by entry when changing scalars | `def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i` | Pointwise canonical ring cast `Int.cast : ℤ → K` for `K = ℝ` and `K = ℚ`. |

### 2.2 The Planar Premise (`Frozen.CrossingBuilt` and `Frozen.Claim`)

- **Six-edge square counting (`IsSquare`)**:
  `CLAIM.md` assigns natural sizes to `(ab, bc, cd, da, ac, bd)` with independent indices `(i, j, k, l, r, s)` and counts assignments where
  `A(x₀, l, i, r)`, `B(x₁, i, j, s)`, `C(x₂, j, k, r)`, and `D(x₃, k, l, s)` are all true.
  In `Frozen.IsSquare`:
  - `A : Fin N → Fin da → Fin ab → Fin ac → Bool`, invoked as `A (x 0) l i p` (`l : Fin da`, `i : Fin ab`, `p : Fin ac`),
  - `B : Fin N → Fin ab → Fin bc → Fin bd → Bool`, invoked as `B (x 1) i j q` (`i : Fin ab`, `j : Fin bc`, `q : Fin bd`),
  - `C : Fin N → Fin bc → Fin cd → Fin ac → Bool`, invoked as `C (x 2) j k p` (`j : Fin bc`, `k : Fin cd`, `p : Fin ac`),
  - `D : Fin N → Fin cd → Fin da → Fin bd → Bool`, invoked as `D (x 3) k l q` (`k : Fin cd`, `l : Fin da`, `q : Fin bd`).
  Bound variables `(i, j, k, l, p, q)` match `(i, j, k, l, r, s)` in exact index position and range. Because `F x : ℤ`, the 6-fold sum evaluates in `ℤ` without overflow or wraparound, and `∀ x` lies inside `∃ A B C D`, fixing the four Boolean tests across all $x$.
- **Thinness bounds (`IsThin`)**:
  `∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F` with `(ab : ℝ) ≤ 2 ^ ((θ + δ) * k)`, `(cd : ℝ) ≤ 2 ^ ((θ + δ) * k)`, `(bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k)`, `(da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k)`, `(ac : ℝ) ≤ 2 ^ (δ * k)`, `(bd : ℝ) ≤ 2 ^ (δ * k)`. Here `δ` and `k` alpha-rename $\eta$ and $n$; `IsThin δ k F` sits inside `∀ F ∈ 𝓕`, allowing tests, sizes, and $\theta$ to vary with $F$.
- **Real approximation and rational span (`Near` and `nearSpan ℚ`)**:
  `Near ε 𝓕 (ofInt ℝ Z)` requires `∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |(ofInt ℝ Z) i - u i| ≤ ε` — a single vector $u$ in the $\mathbb{R}$-span of $\mathcal{F}$ approximating $Z$ within $\varepsilon$ at every entry. `nearSpan ℚ ε 𝓕` takes `Submodule.span ℚ (ofInt ℚ '' {Z | Near ε 𝓕 (ofInt ℝ Z)})`, matching the $\mathbb{Q}$-span of the $\mathbb{Q}$-cast integer arrays $Z$.
- **Asymptotic assembly and negation (`CrossingBuilt` and `Claim`)**:
  `CrossingBuilt` quantifies `∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ), (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧ ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕` (with `δ, C, k` alpha-renaming $\eta, B, n$). On `ℕ`, `∀ᶠ k in Filter.atTop` unfolds to `∃ N₀ : ℕ, ∀ k ≥ N₀, ...` ("for all sufficiently large natural $n$"), with $\mathcal{F}$ allowed to depend on $(\eta, B, n)$. `Claim` is `¬ CrossingBuilt`.

### 2.3 The Dyadic Conclusion (`Frozen.DyadicCycleLowerBound`)

- **Table structure and contraction (`DyadicFourCycleTable` and `contract`)**:
  `DyadicFourCycleTable N` bundles `p : ℕ`, `hp : p ≤ N`, `h : ℕ` (unbounded above), and `table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType`. `SignType` has exactly three inhabitants (`neg`, `zero`, `pos`), which cast to `{-1, 0, 1} ⊂ ℝ`.
  In `contract`:
  - `hAbel : Fin (2 ^ p)` corresponds to $i \in [2^p]$ (shared by $T_0, T_1$),
  - `i₂₃ : Fin (2 ^ p)` corresponds to $k \in [2^p]$ (shared by $T_2, T_3$),
  - `signType_10 : Fin (2 ^ (N - p))` corresponds to $l \in [2^{n-p}]$ (shared by $T_0, T_3$),
  - `signType_9 : Fin (2 ^ (N - p))` corresponds to $j \in [2^{n-p}]$ (shared by $T_1, T_2$).
  Summing `(T₀(x₀,i,l) : ℝ) * (T₁(x₁,i,j) : ℝ) * (T₂(x₂,k,j) : ℝ) * (T₃(x₃,k,l) : ℝ)` over all four independent indices and dividing in `ℝ` by `2 ^ t.h` matches `CLAIM.md` verbatim.
- **Family approximation (`HasDyadicCycleApproximation`)**:
  `∃ (t : Fin J → DyadicFourCycleTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x, |θ * oppositePairIndicator N x - ∑ j, (t j).contract x - Z x| ≤ acc`. Each `t j` carries its own `(p, hp, h, table)`, while one integer array `Z` works simultaneously for all $x$.
- **Lower bound (`DyadicCycleLowerBound`)**:
  `∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) → ¬ HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))`. On `ℕ`, `∃ᶠ N in Filter.atTop` unfolds to `∀ N₀ : ℕ, ∃ N ≥ N₀, ...` ("for arbitrarily large natural $n$"). `J : ℕ` includes `0`. Negating `HasDyadicCycleApproximation` asserts that every allowed $J$-table family and every integer array $Z$ has at least one label $x$ with error strictly exceeding $\varepsilon = 1/2^{2CN}$.

### 2.4 Bridge Theorems and `Frozen.Consumer`

- `Frozen.sourceIdentical : GaussianFoundations.Seed.Claim = Claim := rfl` confirms definitional equality with the imported planar theorem's type (`UPSTREAM_REF/PlanarCrossing_Defs.lean` and `UPSTREAM_REF/PlanarCrossing_Main.lean`).
- `Frozen.repack` converts `ArithmeticProofFramework.HasDyadicCycleApproximation N J θ acc` into `Frozen.HasDyadicCycleApproximation N J θ acc` by copying `(p, hp, h, table)` field-for-field; the contraction sums are definitionally identical, so proof term `ht` transfers unmodified. Because `DyadicCycleLowerBound` negates `HasDyadicCycleApproximation`, this contrapositive direction transfers `¬ Frozen.HasDyadicCycleApproximation ...` to `¬ ArithmeticProofFramework.HasDyadicCycleApproximation ...` at the exact same $(\delta, C, N, J)$.
- `Frozen.realRoot (h : Statement) : ArithmeticProofFramework.DyadicCycleLowerBound` applies `h (sourceIdentical.mp GaussianFoundations.Seed.claim)` and maps `hf.mono` via `repack`.
- `Frozen.Consumer` is `Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate`, the exact return type of `ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate` (`UPSTREAM_REF/NonemptyLiouvilleFlatCertificate.lean`).
- `Frozen.adapter : Statement → Consumer` applies `nonempty_liouvilleFlatCertificate` to `realRoot h` with no side assumptions.

---

## 3. Adversarial Attack Audit

| Attack Vector | Audit Finding | Status |
| :--- | :--- | :--- |
| **Casts** | `ofInt ℝ` and `ofInt ℚ` use pointwise `Int.cast`; edge sizes, `𝓕.card`, and `J` cast via `Nat.cast : ℕ → ℝ`; `SignType` casts to `{-1, 0, 1} ⊂ ℝ`; `Bool` conditions coerce via `(· = true)`. | Clean |
| **Truncated subtraction** | `1 - θ` in `IsThin` is `ℝ`-subtraction (`θ : ℝ`); `-(C * k)` in `CrossingBuilt` is `ℝ`-negation (`C : ℝ`); error expressions in `Near` and `HasDyadicCycleApproximation` are in `ℝ`. The sole `ℕ`-subtraction `N - p` in `DyadicFourCycleTable` is guarded by structure field `hp : p ≤ N`, so `Nat.sub N p = N - p` exactly for every table inhabitant. | Clean |
| **Truncated division & `rpow`** | In `contract`, the numerator is typed `: ℝ` and the return type is `: ℝ`, so `/ 2 ^ t.h` is real division by $2^{t.h} \ge 1$. In `DyadicCycleLowerBound`, `1 / 2 ^ (C * N)` and `1 / 2 ^ (2 * C * N)` occupy `(θ acc : ℝ)` argument slots of `HasDyadicCycleApproximation`, elaborating as real division `(1 : ℝ) / (2 : ℝ) ^ (...)` (corroborated by `example` on line 113 of `Frozen.lean` and `e1` on line 75 of `UPSTREAM_REF/DyadicFourCycleTable.lean`). All real-exponent powers `2 ^ (...)` have positive base `(2 : ℝ)`, where `Real.rpow 2 x = exp(x * log 2) = 2^x` for all $x \in \mathbb{R}$. | Clean |
| **Quantifier order & uniformity** | In `Near`, `∃ u` precedes `∀ i` (single $u$ across all $x$). In `CrossingBuilt`, `∀ δ > 0, ∀ C : ℝ, ∀ᶠ k` precedes `∃ 𝓕`, and `∀ F ∈ 𝓕` precedes `∃ θ ab..bd` and `∃ A..D`. In `DyadicCycleLowerBound`, `∃ δ > 0, ∃ C : ℕ` precedes `∃ᶠ N` and `∀ J ≤ 2^(δ N)`, ensuring uniform $(\delta, C)$, while `HasDyadicCycleApproximation` gives each table its own `(p, h, table)` and shares one `Z` across `∀ x`. Leaving `h : ℕ` unbounded creates no integer-carry loophole because each table's numerator has magnitude $\le 2^{2N}$, so large $h$ forces $|(t_j).\text{contract}(x)| \le 2^{2N-h} \to 0$. | Clean |
| **Implicit class assumptions** | `variable {ι : Type*}` applies only to polymorphic helpers `ofInt`, `ofInt_apply`, `Near`, `nearSpan`, `Rounds`. `Claim`, `DyadicCycleLowerBound`, `Statement`, `Consumer`, `sourceIdentical`, `realRoot`, and `adapter` take zero implicit or typeclass arguments; `nearSpan ℚ` uses standard `Mathlib` `[Field ℚ]`. | Clean |
| **Vacuous hypotheses** | Premise `Claim` of `Statement` is inhabited by imported `GaussianFoundations.Seed.claim`, so `Statement` cannot hold vacuously in a consistent kernel. `Filter.atTop` on `ℕ` satisfies `NeBot`. For $\delta > 0$, $2^{\delta N} \ge 1$, so `J = 0` and `J = 1` always satisfy `(J : ℝ) ≤ 2 ^ (δ * N)`. Zero edge sizes (`Fin 0`) in `IsSquare` appear in contravariant function domains (`Fin 0 → ... → Bool`), which remain inhabited and yield sum `0`. Witnessing `C = 0` in `DyadicCycleLowerBound` is impossible because `J = 0, Z = D_N` trivially satisfies `HasDyadicCycleApproximation N 0 1 1` with error $0 \le 1$, automatically forcing $C \ge 1$. | Clean |
| **Unfolding surprises** | `Fin 4` literals `0, 1, 2, 3` are distinct indices; `Submodule.span K` is finite $K$-linear combinations; `∀ᶠ` and `∃ᶠ` on `(ℕ, Filter.atTop)` unfold to `∃ N₀, ∀ n ≥ N₀` and `∀ N₀, ∃ n ≥ N₀`. | Clean |
| **Consumer feeding** | The native dyadic lower-bound module is not imported; `adapter` genuinely consumes `h : Statement` via `realRoot h` and targets the full imported `Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate`. | Clean |

---

## 4. Concrete Instance Testing

All four test suites were verified using exact rational arithmetic (`fractions.Fraction`) in `verify_instances.py` (output recorded in `verify_instances_output.txt`), producing identical results under both `python3 -B` and `python3 -B -O`.

### 4.1 Given Satisfier (`Frozen.satisfier`: `N = 1, C = 1, J = 1`, `edgeTable`, `Z = good`)

- At width $N = 1$, `[2^1]^4 = {0, 1}^4` has $16$ labels: $4$ diagonal-pair points with $D_1(x) = 1$ — $(0,0,0,0), (0,1,0,1), (1,0,1,0), (1,1,1,1)$ — and $12$ off-diagonal points with $D_1(x) = 0$.
- `edgeTable` chooses $p = 0 \le 1$, $h = 4$, $T_0 \equiv -1$, and $T_1 = T_2 = T_3 \equiv +1$. Over $i, k \in [1]$ and $j, l \in [2]$ ($4$ index tuples), every product is $-1$, so `edgeTable.contract(x) = -4 / 2^4 = -1/4` for all $16$ labels.
- Setting `good = D₁`:
  - `NontrivialCase good` holds: `good(0,0,0,0) = 1`, `good(0,0,1,0) = 0`, and `edgeTable.contract(0,0,0,0) = -1/4 < 0`.
  - `Hyp good` (`λ = 1/2, ε = 1/4`) holds with tight equality at all $16$ points:
    - When $D_1(x) = 1$: $|\frac{1}{2}(1) - (-\frac{1}{4}) - 1| = |-\frac{1}{4}| = \frac{1}{4} \le \frac{1}{4}$.
    - When $D_1(x) = 0$: $|\frac{1}{2}(0) - (-\frac{1}{4}) - 0| = |\frac{1}{4}| = \frac{1}{4} \le \frac{1}{4}$.

### 4.2 Given Excluded Case (`Frozen.excluded`: `N = 1, C = 1, J = 1`, `edgeTable`, `Z = bad = 0`)

- Without the integer carry (`bad(x) = 0` everywhere), the $12$ off-diagonal points still have error $|0 - (-1/4) - 0| = 1/4 \le 1/4$, but all $4$ diagonal-pair points violate the bound with error $|\frac{1}{2} - (-\frac{1}{4}) - 0| = \frac{3}{4} > \frac{1}{4}$. Thus `¬ Hyp bad` holds, confirming that the integer shift `Z` is already essential at $N = C = 1$.

### 4.3 Given Boundary Case (`Frozen.boundary`: `HasDyadicCycleApproximation 1 J (1/2) (1/4)`)

- At $N = 1, C = 1$ ($\lambda = 1/2^{1 \cdot 1} = 1/2$, $\varepsilon = 1/2^{2 \cdot 1 \cdot 1} = 1/4$):
  - For $J = 0$ ($L \equiv 0$), minimizing over all $Z \in \mathbb{Z}^{16}$ gives $\max_x \min_{z \in \mathbb{Z}} |\frac{1}{2} D_1(x) - z| = \frac{1}{2} > \frac{1}{4}$ (attained on the $4$ diagonal-pair points), so $J = 0$ fails.
  - For $J = 1$, `edgeTable` with `Z = good` achieves error $\frac{1}{4} = \varepsilon$ right on the `≤ acc` boundary (any strict tolerance $\varepsilon < 1/4$ excludes `edgeTable` for every $Z \in \mathbb{Z}^{16}$). Because $J = 1 \le 2^{\delta \cdot 1}$ for every $\delta > 0$, $(N = 1, C = 1)$ is not an excluded width for any $\delta > 0$, demonstrating why `DyadicCycleLowerBound` requires larger $C$ and/or arbitrarily large $N$ (`∃ᶠ N in Filter.atTop`).

### 4.4 Custom Instances (`verify_instances.py` Sections `[4A]` and `[4B]`)

1. **Instance 4A — Exhaustive exclusion at $N = 1, C = 2, J = 1$ ($\lambda = 1/4, \varepsilon = 1/16$)**:
   - Stepping $C$ from $1$ to $2$ at width $N = 1$ and $J = 1$ flips `HasDyadicCycleApproximation 1 1 (1/2^(C*1)) (1/2^(2*C*1))` from **true** to **false**.
   - At $N = 1$, any single table's numerator factors as $S(x_0, x_1, x_2, x_3) = A(x_0, x_3) B(x_1, x_2)$ (for $p = 0$) or $A(x_0, x_1) B(x_2, x_3)$ (for $p = 1$), where $A, B \in [-2, 2]^{2 \times 2}$ range over the $313$ pairwise inner-product matrices achievable by `SignType` tables (covering all $3^{32}$ tables).
   - For all $h \ge 6$, $|S(x)| \le 4$ implies $|L(x)| \le 4/2^h \le 1/16$, forcing error at $(0,0,0,0)$ to be at least $\frac{1}{4} - \frac{1}{16} = \frac{3}{16} > \frac{1}{16}$ for every $Z \in \mathbb{Z}^{16}$.
   - Exhaustive search over both splits $p \in \{0, 1\}$, all $h \in \{0, 1, 2, 3, 4, 5\}$, all $313^2$ factor pairs $(A, B)$, and optimal $Z(x) \in \mathbb{Z}$ establishes that the exact global minimax error is **$\frac{1}{8} > \frac{1}{16}$** (attained at $p = 0, h = 3, Z \equiv 0$ by Hadamard-type factors $A = \begin{psmallmatrix}1 & 1\\ -1 & 1\end{psmallmatrix}$ and $B = \begin{psmallmatrix}1 & -1\\ 1 & 1\end{psmallmatrix}$, which evaluate to $+1/8$ on all $4$ diagonal-pair points and $\pm 1/8$ off-diagonal). Hence `¬ HasDyadicCycleApproximation 1 1 (1/4) (1/16)` holds unconditionally.
2. **Instance 4B — Width $N = 2$ ($[4]^4$, $256$ labels) nontrivial split $p = 1$ & `IsSquare` / `IsThin` verification**:
   - *Dyadic $p = 1$ Walsh-parity table*: At $N = 2, p = 1, h = 4$, both index dimensions $2^p = 2$ and $2^{N-p} = 2$ are nontrivial, simultaneously exercising all four summation loops $(i, k, l, j)$ via $T_r(x_r, u, v) = (-1)^{\text{bit}_0(x_r) u + \text{bit}_1(x_r) v}$. Across all $256$ labels in $[4]^4$, `contract(x)` evaluates to the exact indicator of $\{\text{bit}_0(x_0)=\text{bit}_0(x_1) \land \text{bit}_0(x_2)=\text{bit}_0(x_3) \land \text{bit}_1(x_1)=\text{bit}_1(x_2) \land \text{bit}_1(x_0)=\text{bit}_1(x_3)\}$ ($16$ points), overlapping $D_2$ only on the $4$ constant quadruples while vanishing on the $12$ remaining points of $D_2$ (such as $(1, 0, 1, 0)$).
   - *Planar `IsSquare` / `IsThin` check*: Evaluating `IsSquare` across all $256$ labels confirms that diagonal routing (`ab = bc = cd = da = 1, ac = bd = 4` with equality tests $x_0 = r = x_2$ and $x_1 = s = x_3$) reproduces `crossing 4` on all $256/256$ labels — satisfying `IsThin δ 2` iff $4 \le 2^{2\delta}$ ($\delta \ge 1$) — whereas thin perimeter routing (`ab = cd = 4, bc = da = ac = bd = 1` at $\theta = 1$, valid for any $\delta > 0$) computes $\mathbf{1}_{x_0 = x_1 \land x_2 = x_3}$ and differs from `crossing 4` on $24/256$ labels.
