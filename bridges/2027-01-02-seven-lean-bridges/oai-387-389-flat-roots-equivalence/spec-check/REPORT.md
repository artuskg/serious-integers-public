# Specification Alignment Audit: Rational Modular Flats (`C1`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

`Frozen.Statement` says what `CLAIM.md` says, neither weaker nor narrower.

In `CLAIM.md`, let $E(N) = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;N)$ for $N \in \mathbb{N}$ (including $N = 0$):

- Proposition $A$ asserts that for every $N \in \mathbb{N}$ there exists a tensor functional on $E(N)$ over $\mathbb{Q}$ satisfying modularity whose distance is the Euclidean distance.
- Proposition $B$ asserts that for every $N \in \mathbb{N}$ there exists a price on $E(N)$ over $\mathbb{Q}$ satisfying the metric law for the trivial tariff and respecting the modular comparison.
- `Statement` is the forward universal-to-universal implication $A \to B$ (while `Converse` is $B \to A$), and `Statement` feeds `euclideanHeight_of_rational` (given its nine API instances) to yield `EuclideanHeight`.

In `Frozen.lean` and `TYPES.txt`, `Frozen.Statement` unfolds definitionally to:

```lean
(∀ N : ℕ, ∃ F : TF (EuclideanSpace ℝ (Fin N)) ℚ, F.Modular ∧ F.dist = dist) →
  (∀ k : ℕ, ∃ p : Price (EuclideanSpace ℝ (Fin k)) ℚ,
    p.MetricLaw Tariff.trivial ∧ p.Respects (Modular (K := ℚ)))
```

Every quantifier, domain, field, metric instance, modularity predicate, tariff, comparison relation, and consumer connection aligns exactly with `CLAIM.md`.

---

## 2. Token-by-Token Unfolding of `CLAIM.md` vs `Frozen.lean`

### 2.1 Ambient Space and Dimension Domain

- **Prose (`CLAIM.md`)**: *"Let E(N) be the real Euclidean space indexed by Fin N. All dimensions N range over the natural numbers, including zero."*
- **Lean (`Frozen.lean`, `TYPES.txt`, `Langlands/Tensor/Flats.lean`)**:
  - $E(N)$ is `EuclideanSpace ℝ (Fin N)` (`WithLp 2 (Fin N → ℝ)` from `Mathlib.Analysis.InnerProductSpace.PiL2`), equipped with the real $\ell_2$ inner-product metric $\operatorname{dist}(x, y) = \sqrt{\sum_{i \in \mathrm{Fin}\,N} (x_i - y_i)^2}$.
  - Both $A$ (`∀ N : ℕ, ...`) and $B$ (`∀ k : ℕ, ...`) quantify over all of `ℕ` starting at `0`, with no `0 < N`, `NeZero N`, or `N + 1` restriction.

### 2.2 Antecedent $A$

- **Prose (`CLAIM.md`)**: *"A means that for every N there exists a tensor functional on E(N) over ℚ satisfying modularity whose distance is the Euclidean distance."*
- **Lean (`Frozen.lean`, `TYPES.txt`, `BSD/Flat/Modular.lean`)**:
  - Written `∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ`.
  - From `TYPES.txt`, `HasFlat` unfolds as:
    `fun P K [Dist P] [Field K] => ∃ F, F.Modular ∧ F.dist = dist`
    where `F : TF P K` (verified definitionally in `Frozen.lineFlat` via `change ∃ G : TF (EuclideanSpace ℝ (Fin 1)) ℚ, G.Modular ∧ G.dist = dist`).
  - Specializing $P = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;N)$ and $K = \mathbb{Q}$ gives:
    `∀ N : ℕ, ∃ F : TF (EuclideanSpace ℝ (Fin N)) ℚ, F.Modular ∧ F.dist = dist`,
    where `[Dist (EuclideanSpace ℝ (Fin N))]` synthesizes the standard Euclidean $\ell_2$ distance and `[Field ℚ]` synthesizes `Rat.instField`.

### 2.3 Consequent $B$

- **Prose (`CLAIM.md`)**: *"B means that for every N there exists a price on E(N) over ℚ with the metric law for the trivial tariff and respect for the modular comparison."*
- **Lean (`Frozen.lean`, `TYPES.txt`, `Langlands/Tensor/Flats.lean`, `Langlands/Tensor/Limit.lean`)**:
  - Written `Comparisons.Flats (Modular (K := ℚ))` (pretty-printed in `TYPES.txt` as `Modular.Flats`).
  - From `Flats.lean` and `TYPES.txt`, `Comparisons.Flats R` unfolds to:
    `∀ k : ℕ, ∃ p : Price (EuclideanSpace ℝ (Fin k)) K, p.MetricLaw Tariff.trivial ∧ p.Respects R`.
  - By `Comparisons.realizes_dist_iff` (`Limit.lean`), `p.MetricLaw Tariff.trivial` holds if and only if `p.Law Tariff.trivial` holds and `∀ x y, p.gap Tariff.trivial x y = dist x y` for the `[PseudoMetricSpace (EuclideanSpace ℝ (Fin k))]` Euclidean $\ell_2$ distance.
  - `Modular (K := ℚ) : Comparisons ℚ` is the modular comparison relation on finite nonempty site tests over $\mathbb{Q}$:
    `∀ ⦃α β : Type⦄ [Finite α] [Finite β] ⦃A : Format x α⦄ ⦃B : Format x β⦄ ⦃t : α → ℚ⦄ ⦃u : β → ℚ⦄, x_3 = Test.mk A t → y = Test.mk B u → Modular.Relation A t B u`.

### 2.4 Implication Direction (`Statement` vs `Converse`)

- **Prose (`CLAIM.md`)**: *"The two proposed implications are B → A (`Converse`) and A → B (`Statement`). Each implication relates the two universal propositions."*
- **Lean (`Frozen.lean`)**:
  - `Frozen.Converse` is `Comparisons.Flats (Modular (K := ℚ)) → ∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ` ($B \to A$).
  - `Frozen.Statement` is `(∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ) → Comparisons.Flats (Modular (K := ℚ))` ($A \to B$).

---

## 3. Systematic Attack Vector Analysis

### 3.1 Casts, Truncated Subtraction, and Division

- **No truncated arithmetic in `Statement` or its unfolded definitions**: `Frozen.Statement`, `HasFlat`, and `Comparisons.Flats` involve no `ℕ`-subtraction or integer division. Distances `F.dist`, `dist`, and `p.gap` take values in `ℝ`; tensor functionals `TF` and prices `Price` evaluate in `WithBot ℝ`; scalar arrays take values in the exact field `ℚ`.
- **Asymptotic slopes in `Modular`**: In `Langlands/Tensor/Modular/Boolean.lean`, `SoftRate` passes `(-c * n)` and `(ε * n)` in `ℝ` (with `c, ε : ℝ` and `(n : ℝ)` coerced from `ℕ`), using exact negation and multiplication in `ℝ`.
- **Upstream helper arithmetic**: `BSD/Flat/DirectSum.lean` uses `n := 2^(j+j) - 1` only alongside `hn : n + 1 = 2^(j+j)` (valid since $2^{2j} \ge 1$); `BSD/Flat/Lift/Seed.lean` computes `(1/2 : ℚ)` and `(v i : ℚ) / 2` in `ℚ` and `(n + 1 - -n).toNat` in `ℤ` with `n ≥ 0`; `Langlands/Tensor/Height.lean` performs `((H.eval A t).unbotD 0 - δ)` and `(v.logF t - a v)` in `ℝ`. No cast or truncation defect exists.

### 3.2 Quantifier Order

- `CLAIM.md` explicitly defines $A$ and $B$ first as universal propositions over $N \in \mathbb{N}$ and states: *"Each implication relates the two universal propositions."*
- `Frozen.Statement` parenthesizes `(∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ) → Comparisons.Flats (Modular (K := ℚ))`, which is $(\forall N, A_N) \to (\forall k, B_k)$, matching $A \to B$ rather than the strictly stronger dimension-wise proposition $\forall N, (A_N \to B_N)$ or a reversed $\exists/\forall$ order.
- Within $A$ and $B$, the existentials `∃ F` and `∃ p` are scoped inside `∀ N : ℕ` and `∀ k : ℕ` respectively (and their types depend on `N` and `k`), matching *"for every N there exists..."*.

### 3.3 Implicit Class Assumptions

- `TYPES.txt` confirms `Frozen.Statement : Prop` takes **zero** implicit parameters or `[...]` typeclass hypotheses. In particular, the nine `*API` typeclasses belong strictly to `Frozen.Consumer` and `euclideanHeight_of_rational`, not to `Frozen.Statement`.
- The synthesized instances inside `Frozen.Statement` are `[Field ℚ]` (`Rat.instField`), `[Dist (EuclideanSpace ℝ (Fin N))]`, and `[PseudoMetricSpace (EuclideanSpace ℝ (Fin k))]`. On `EuclideanSpace ℝ (Fin N)`, `PseudoMetricSpace.toDist` is definitionally the same Euclidean $\ell_2$ `Dist` instance used by `HasFlat`.

### 3.4 Uniformity of Constants

- In $A$ and $B$, one functional $F$ (resp. one price $p$) per dimension $N$ uniformly realizes the Euclidean metric across all pairs $x, y \in E(N)$ and satisfies modularity (resp. `MetricLaw Tariff.trivial` and `Respects (Modular (K := ℚ))`) across all finite test configurations mapped into $E(N)$.
- In `Modular.Relation` (`Boolean.lean`), for each rate $c > 0$ and error slope $\varepsilon > 0$, a single bit-growth constant $b > 0$ works eventually for all $n \in \mathbb{N}$ (`∀ᶠ n in atTop`).
- In `EuclideanHeight`, for each $(K, X)$, a single witness `H : Price X K` simultaneously satisfies `MetricLaw Tariff.trivial`, `Homogeneous`, and `HeightBound`.

### 3.5 Vacuous Hypotheses and Non-Degeneracy

- **Is antecedent $A$ vacuously `False`?** No:
  - `Frozen.boundary` proves $A_0$ (`HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ`) unconditionally.
  - `Frozen.lineFlat` proves $A_1$ (`HasFlat (EuclideanSpace ℝ (Fin 1)) ℚ`) unconditionally from the two-point seed `Lift.seed`.
  - Crucially, by `Dim.GeomImpl.extend`, every modular `TF P ℚ` embeds isometrically into a complete `CAT(0)` metric space. Had `Statement` used bare `Fin N → ℝ` ($\ell_\infty$ sup metric) instead of `EuclideanSpace ℝ (Fin N)` ($\ell_2$ metric), $A_0$ and $A_1$ would still hold, while $A_2$ would be provably **false** because $(\mathbb{R}^2, \ell_\infty)$ fails the `CAT(0)` midpoint inequality—making `∀ N, ...` vacuously false! Using `EuclideanSpace ℝ (Fin N)` avoids this trap because $(E(N), \ell_2)$ is `CAT(0)` for every $N \in \mathbb{N}$, and `Dim.GeomImpl.all_flats` reduces $\forall N, A_N$ to ruling out `Step k`.
- **Is `Modular` vacuous due to universal quantification over test presentations?** No: although `Modular x_3 y` quantifies universally over presentations `x_3 = Test.mk A t` and `y = Test.mk B u`, `Boolean.lean` proves `of_restricts` (every trivial restriction induces `Modular`) and `Relation.modular` (any `Relation A t B u` on full formats lifts to `Modular (Test.mk A t) (Test.mk B u)`), and `Normal.lean` proves `Modular.zero` (`Modular 0 x` for all `x`).

### 3.6 Definitions Unfolding and Orientation Consistency

- **Cost and comparison orientation**:
  - In `BSD/Flat/Modular.lean`, `TF.Modular` pairs `F.Triv` (trivial valuation on $\mathbb{Q}$) with `x.Supplies t → F t ≤ F x` (if `x` asymptotically supplies `t`, `t` costs no more than `x`), and wire cost is in natural logarithmic units $F(\mathrm{wire}_{\mathbb{Q}}(p, q, \iota)) = F.\mathrm{dist}(p, q) \ln|\iota|$ (`GeomImpl.lean`, `DirectSum.lean`).
  - In `Langlands/Tensor/Modular/Boolean.lean` and `Limit.lean`, `Test.Restricts .trivial y x` (`y` restricts to `x`) implies `Modular x y` (`of_restricts`), and `p.Respects Modular` enforces `(p.along f) x ≤ (p.along f) y` (and `Modular 0 x` gives `p 0 ≤ p x`). Both sides have identical inequality orientation and natural-logarithm scaling.

### 3.7 Consumer Feeding Check

- `TYPES.txt` confirms `@euclideanHeight_of_rational` has signature:
  ```lean
  ∀ [SpectrumAPI] [ModularAPI] [PoweringAPI] [ExtensionAPI] [ModularExtensionAPI]
    [CurvatureAPI] [PlacementAPI] [ModularMinimalAPI] [FlatsAPI],
    Comparisons.Flats (Modular (K := ℚ)) → EuclideanHeight
  ```
- Those are the exact nine API typeclass instances referenced in `CLAIM.md`, followed by $B$ as the tenth (last) argument, yielding `EuclideanHeight` (`∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X], ∃ H, H.MetricLaw Tariff.trivial ∧ H.Homogeneous ∧ H.HeightBound`).
- `Frozen.adapter : Frozen.Statement → Frozen.Consumer` is kernel-checked directly via `@euclideanHeight_of_rational ... (h hFlat)` with no type coercion, wrapper, or extra hypothesis.

---

## 4. Instance Testing

All four required instances (plus the underlying two-point Boolean seed obstruction from `BSD/Flat/Lift/Seed.lean`, direct-sum `lse` identities from `BSD/Flat/DirectSum.lean`, and quantifier/consumer truth-table separation) were modeled and verified in `verify_instances.py`, executed under `nice -n 19` and an 8 GiB RSS hard cap (`rss_watchdog.py`) in both `python3 -B` (`verify_instances_B.log`, 917 checks passed) and `python3 -B -O` (`verify_instances_BO.log`, 917 checks passed).

### 4.1 Given Satisfier (`Frozen.satisfier`, $N = 1$, `good` on $E(1)$)

- **Construction**: `Frozen.lineFlat` lifts `Lift.seed : ∃ F : TF Bool ℚ, F.Modular ∧ F.dist true false = 1` via `Dim.GeomImpl.base` and `Dim.Plane.emb.symm` to $E(1) = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;1)$, and `good := Classical.choose lineFlat`.
- **Verification**:
  - `Seed.pigeon` and `Seed.obstruction` were exhaustively checked in exact rational arithmetic at $n = 2$ ($|I| = 4$, $|J| = 1$, $(2|I|+1)^{|J|} = 9 < 16 = 2^{|I|}$, torus radius $r = (1/4)^2 = 1/16$ with $|I|r = 1/4 < 1/2$) across all $3^4 = 81$ digital left-factors $a \in \{-1, 0, 1\}^4$: every $a$ admits a nonzero $v \in \{-1, 0, 1\}^4$ with $\sum_k v_k a_k = 0$, projecting the half-scaled wire to $\pm 1/2$ while bounding the remainder error strictly below $1/2$.
  - On $E(1)$, `good` satisfies `Hyp good` (`good.Modular ∧ good.dist = dist`, with $d_{E(1)}((x_0), (y_0)) = |x_0 - y_0|$) and `NontrivialCase good` ($\mathrm{good.dist}((0), (1)) = 1 > 0$).
  - On the $B$-side ($k = 1$), the matching price $p_1$ on $E(1)$ over $\mathbb{Q}$ satisfies `MetricLaw Tariff.trivial` (`p_1.gap .trivial x y = |x_0 - y_0|`) and `Respects (Modular (K := ℚ))`.

### 4.2 Given Excluded Case (`Frozen.excluded`, $N = 1$, `bad` on $E(1)$)

- **Construction**: `bad : TF (EuclideanSpace ℝ (Fin 1)) ℚ := good.pull (fun _ => 0)`.
- **Verification**:
  - Because `TF.Modular` is closed under arbitrary pullbacks (`TF.Modular.pull`), `badModular : bad.Modular` holds.
  - However, `bad.dist x y = good.dist 0 0 = 0` for all $x, y \in E(1)$, whereas $\operatorname{dist}_{E(1)}((0), (1)) = 1 > 0$. Thus `bad.dist ≠ dist`, confirming `excluded : ¬ Hyp bad` (and `¬ NontrivialCase bad`).
  - Symmetrically on the $B$-side, pulling a valid price $p_1$ back along `fun _ => 0` (`p_1.along (fun _ => 0)`) preserves `Law Tariff.trivial` and `Respects (Modular (K := ℚ))` (`Limit.lean`), yet fails `MetricLaw Tariff.trivial` because its trivial-tariff gap vanishes identically on $E(1)$. Hence both `F.dist = dist` in $A$ and `p.MetricLaw Tariff.trivial` in $B$ actively exclude degenerate collapsed witnesses for $N \ge 1$.

### 4.3 Given Boundary Case (`Frozen.boundary`, $N = 0$, $E(0)$)

- **Construction**: At $N = 0$ (explicitly included by `CLAIM.md`), `EuclideanSpace ℝ (Fin 0)` is a nonempty `Subsingleton` containing only the zero vector $0$ with $\operatorname{dist}_{E(0)}(x, y) = 0$. `Frozen.boundary` pulls `lineFlat` back along `fun _ : E(0) => (0 : E(1))` via `HasFlat.pull`.
- **Verification**:
  - Unlike $N = 1$, on $E(0)$ the constant map $f_0 : E(0) \to E(1)$, $f_0(x) = 0$, satisfies $\operatorname{dist}_{E(1)}(f_0(x), f_0(y)) = 0 = \operatorname{dist}_{E(0)}(x, y)$ for all $x, y \in E(0)$ by `Subsingleton.elim x y`.
  - Consequently, `HasFlat (EuclideanSpace ℝ (Fin 0)) ℚ` holds (`Hyp` is satisfied even though `NontrivialCase` is false on $E(0)$).
  - On the $B$-side at $k = 0$, `p_0 = p_1.along f_0` on $E(0)$ satisfies both `p_0.MetricLaw Tariff.trivial` (`gap = 0 = dist`) and `p_0.Respects (Modular (K := ℚ))` (non-vacuously, since $E(0)$ is nonempty and admits `g : Y → E(0)` for every finite nonempty site set $Y$).

### 4.4 Own Instance ($N = 2$, $E(2)$: Planar $\ell_2$ vs Bare Pi $\ell_\infty$, $\ell_1$, and Positive Scaling)

- **Motivation**: At $N = 0$ and $N = 1$, the Euclidean metric on `EuclideanSpace ℝ (Fin N)` ($\ell_2$), Mathlib's default metric on the bare function type `Fin N → ℝ` ($\ell_\infty$), and `WithLp 1 (Fin N → ℝ)` ($\ell_1$) are all identical. Thus $N \in \{0, 1\}$ alone cannot detect a missing `EuclideanSpace` (`WithLp 2`) wrapper, nor does `bad` test an excluded modular witness that still satisfies `NontrivialCase`. Testing $N = 2$ resolves both:
  1. **Euclidean $\ell_2$ witness on $E(2)$**: On $x = (0, 0)$ and $y = (3, 4)$, $\operatorname{dist}_{E(2)}(x, y) = \sqrt{3^2 + 4^2} = 5$, and on the unit Boolean square $\{0, 1\}^2$ (`Dim.GeomImpl.of_cube` at $k = 1, r = 1$), squared distances equal Hamming distance $\sum_{i \in \mathrm{Fin}\,2} [u_i \ne v_i]$ (diagonal $\sqrt{2}$). Both $A_2$ and $B_2$ hold for the $\ell_2$ metric, and $(E(2), \ell_2)$ satisfies the `CAT(0)` midpoint identity with zero slack.
  2. **Separation from `Fin 2 → ℝ` ($\ell_\infty$) and `WithLp 1` ($\ell_1$)**: On $(0, 0)$ and $(3, 4)$, $\operatorname{dist}_{\ell_\infty} = 4 \ne 5$ and $\operatorname{dist}_{\ell_1} = 7 \ne 5$. Moreover, for $x = (1, 1), y = (1, -1), m = (1, 0), z = (0, 0)$ under $\ell_\infty$, $m$ is a metric midpoint ($d_\infty(x, m) = d_\infty(y, m) = 1 = \frac{1}{2} d_\infty(x, y)$), yet $d_\infty(z, m)^2 = 1 > 0 = \frac{1}{2} d_\infty(z, x)^2 + \frac{1}{2} d_\infty(z, y)^2 - \frac{1}{4} d_\infty(x, y)^2$, violating `CAT(0)` (and similarly $\ell_1$ violates `CAT(0)` with $4 > 0$ at $x = (2, 0), y = (0, 2), m = (1, 1), z = (0, 0)$). By `Dim.GeomImpl.extend`, neither $\ell_\infty$ nor $\ell_1$ can be realized by any modular `TF` over $\mathbb{Q}$, confirming that `EuclideanSpace ℝ (Fin N)` in `Frozen.Statement` and `Comparisons.Flats` is essential.
  3. **Non-collapsed excluded modular witness (`scale 2`)**: Scaling an $\ell_2$ flat on $E(2)$ by $r = 2 > 0$ (`TF.Modular.scale`, `Price.Respects.scale`) preserves modularity, `CAT(0)`, and `NontrivialCase` ($d((0,0), (3,4)) = 10 > 0$), yet is still properly excluded by `F.dist = dist` ($10 \ne 5$) on the $A$-side and by `p.MetricLaw Tariff.trivial` on the $B$-side.
