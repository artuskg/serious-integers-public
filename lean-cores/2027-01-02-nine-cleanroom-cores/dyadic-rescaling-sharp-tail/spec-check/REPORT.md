# Blind Specification Audit Report — `Frozen.Statement` vs `CLAIM.md`

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Packet Integrity and Audit Scope

* **Packet directory**: [path withheld]
* **SHA-256 verification** (`shasum -a 256 -c SHA256SUMS`, logged in `packet_sha256_check.log`):
  * `CLAIM.md` (`9a33cd07b88f6858ad200f6a224e001ebff4171256d60da33c4bb1fdac728e23`): `OK`
  * `Frozen.lean` (`a40f0be75079d6a6e29429e4a50bb393abc3ad90089da89a12ba7ee8b10299d0`): `OK`
  * `TYPES.txt` (`ab3e2bd3d1e172722a4fd49286cc637420250f23ba25309a0ff67a5d58db85b1`): `OK`
* **Protocol compliance**: Only the three packet files and `SHA256SUMS` were read; `Frozen.lean` and `TYPES.txt` were audited strictly as text with no `lean` or `lake` invocation.

---

## 2. Symbol-by-Symbol Comparison (`CLAIM.md` vs `Frozen.Statement`)

In `TYPES.txt`, the target declaration is:

```lean
def Frozen.Statement : Prop :=
∀ (J : ℕ) (d : Frozen.Data J), Frozen.Hyp d → Frozen.Post d
```

where `Frozen.Data (J : ℕ) : Type` is a pure record with fields `(A : ℕ) (w : ℕ) (b : ℕ) (h : Fin J → ℕ) (v : Fin J → ℝ) (y : ℝ) (z : ℤ)` and no embedded proof invariants or typeclass arguments. Quantifying `∀ (J : ℕ) (d : Frozen.Data J)` is therefore isomorphic to universal quantification over all `(A w b J : ℕ) (y : ℝ) (z : ℤ) (h : Fin J → ℕ) (v : Fin J → ℝ)`.

| `CLAIM.md` clause | `Frozen.lean` / `TYPES.txt` formalization | Match |
| :--- | :--- | :--- |
| Natural `A, w, b, J` with `w ≥ 1`, `b ≤ w`, `J ≤ 2^b` | `A w b J : ℕ` with `1 ≤ d.w ∧ d.b ≤ d.w ∧ J ≤ 2 ^ d.b` in `ℕ` | Exact |
| `P = (A+1)w`, `M = (A+2)w+b` | `Frozen.scale A w = (A + 1) * w`, `Frozen.span A w b = (A + 2) * w + b` (`ℕ → ... → ℕ`) | Exact |
| Real `y`, integer `Z`, natural heights `hⱼ`, real values `vⱼ` indexed by `Fin J` | `y : ℝ`, `z : ℤ`, `h : Fin J → ℕ`, `v : Fin J → ℝ` | Exact |
| `\|vⱼ\| ≤ 2^(2w)` for each `j` | `∀ (j : Fin J), \|d.v j\| ≤ 2 ^ (2 * d.w)` in `ℝ` (`HPow ℝ ℕ ℝ`) | Exact |
| `\|y/2^P − Σⱼ vⱼ/2^hⱼ − Z\| ≤ 2^(−2P)` | `\|1 / 2 ^ Frozen.scale d.A d.w * d.y - ∑ j, d.v j / 2 ^ d.h j - ↑d.z\| ≤ 1 / 2 ^ (2 * (d.A + 1) * d.w)` in `ℝ` | Exact |
| `tⱼ = 2^(P−hⱼ) vⱼ` when `hⱼ ≤ P+M`, else `0`; signed integer exponent | `Frozen.expo A w h = ↑(Frozen.scale A w) - ↑h : ℤ`; `Frozen.part A w b h v = if h ≤ scale A w + span A w b then 2 ^ expo A w h * v else 0` | Exact |
| Both inequalities hold on the same data, with the exact offset `Z` | `Frozen.Post d` is a conjunction `∧` on the same `d` and `d.z` (no `∃ z'` weakening) | Exact |
| `Σⱼ \|2^P (vⱼ/2^hⱼ) − tⱼ\| ≤ 2^(−Aw−1)` | `∑ j, \|2 ^ Frozen.scale d.A d.w * (d.v j / 2 ^ d.h j) - Frozen.part d.A d.w d.b (d.h j) (d.v j)\| ≤ 1 / 2 ^ (d.A * d.w + 1)` | Exact |
| `\|y − Σⱼ tⱼ − 2^(Aw) (2^w Z)\| ≤ 2^(−Aw)` | `\|d.y - ∑ j, Frozen.part d.A d.w d.b (d.h j) (d.v j) - 2 ^ (d.A * d.w) * ↑(2 ^ d.w * d.z)\| ≤ (2 ^ (d.A * d.w))⁻¹` | Exact |
| Includes `A = 0, b = 0, J = 0`, arbitrary large `hⱼ`, non-integral `y, v` | All `ℕ` fields accept `0`; `Fin 0 → ℕ` and `Fin 0 → ℝ` are inhabited (empty sums evaluate to `0 : ℝ`); `hⱼ : ℕ` unbounded; `y, vⱼ : ℝ` unrestricted | Exact |

### Mathematical Soundness Check

For any `d : Data J` satisfying `Hyp d`:
1. If `h_j ≤ P + M`, then in `ℝ`, `2^P * (v_j / 2^(h_j)) = 2^(P - h_j) * v_j = t_j`, contributing `0` to the omitted-tail sum.
2. If `h_j > P + M`, since `h_j, P, M ∈ ℕ`, we have `h_j ≥ P + M + 1` and `t_j = 0`. Using `|v_j| ≤ 2^(2w)` and `M = (A+2)w + b`:
   $$|2^P (v_j / 2^{h_j}) - 0| \le 2^{P - (P + M + 1) + 2w} = 2^{-Aw - b - 1}.$$
   Summing over `J ≤ 2^b` indices yields `∑_j |2^P (v_j / 2^(h_j)) - t_j| ≤ 2^b · 2^(-Aw - b - 1) = 2^(-Aw - 1) = 1 / 2^(Aw + 1)`, attained with equality when `J = 2^b`, `h_j = P + M + 1`, and `|v_j| = 2^(2w)` (witnessed by `edge`).
3. Scaling the `Hyp` approximation inequality by `2^P = 2^(Aw + w)` gives `|y - ∑_j 2^P (v_j / 2^(h_j)) - 2^(Aw)(2^w Z)| ≤ 2^(-P) = 2^(-Aw - w)`. Since `w ≥ 1`, `2^(-Aw - w) ≤ 2^(-Aw - 1)`, so by the triangle inequality:
   $$|y - \sum_j t_j - 2^{Aw}(2^w Z)| \le 2^{-Aw - w} + 2^{-Aw - 1} \le 2^{-Aw}.$$

---

## 3. Adversarial Audit by Attack Vector

### 3.1 Casts and Coercions
In Lean 4 `#print` output (`TYPES.txt`), coercions (`Nat.cast`, `Int.cast`) appear explicitly as `↑`:
* **Real divisions, not `ℕ` divisions**: In `TYPES.txt` lines 27 and 32–34, `1 / 2 ^ Frozen.scale d.A d.w * d.y`, `1 / 2 ^ (2 * (d.A + 1) * d.w)`, and `1 / 2 ^ (d.A * d.w + 1)` have **no `↑`** around `1 / 2 ^ ...`, proving that `1 : ℝ`, `2 : ℝ`, `^` is `HPow ℝ ℕ ℝ`, and `/` is `HDiv ℝ ℝ ℝ`. Specifically, `* d.y` (`d.y : ℝ`) and `- ↑d.z` force homogeneous `ℝ` elaboration throughout. Moreover, had `1 / 2 ^ ...` been `ℕ` division, the RHS of `Hyp` on `good` (`P = 2`) would have been `↑(0 : ℕ) = 0`, refuting `1/16 ≤ 0` and preventing the kernel from accepting `Frozen.satisfier : Frozen.NontrivialCase Frozen.good ∧ Frozen.Hyp Frozen.good` (`TYPES.txt` line 42).
* **Signed integer exponentiation (`zpow`)**: `Frozen.expo A w h` has return type `ℤ` (`↑(Frozen.scale A w) - ↑h`), so `2 ^ Frozen.expo A w h` in `Frozen.part` elaborates to `HPow ℝ ℤ ℝ` (`zpow` on the field `ℝ`), which equals `2^(P - h)` for positive, zero, and negative `P - h`.
* **Offset cast**: In `Frozen.Post`, `2 ^ (d.A * d.w) * ↑(2 ^ d.w * d.z)` computes `(2 : ℤ) ^ d.w * d.z` in `ℤ` and casts to `ℝ` via `Int.cast`. Because `Int.cast : ℤ →+* ℝ` is a ring homomorphism, `↑(2 ^ d.w * d.z) = (2 : ℝ) ^ d.w * (d.z : ℝ)`, matching `2^(Aw) (2^w Z)`.

### 3.2 Truncated Subtraction and Division
* **No `ℕ` subtraction in `expo`**: `Frozen.expo` casts `scale A w` and `h` to `ℤ` *before* subtracting (`(scale A w : ℤ) - h`). When `P < h ≤ P + M`, `expo A w h` is genuinely negative (`-M ≤ P - h < 0`) rather than clamping to `0`.
* **Guarded `ℕ` subtraction in `Square` and `Code`**: Both structures carry `valid : p ≤ w`, ensuring `L (w - p) = Fin (2 ^ (w - p))` always satisfies `p + (w - p) = w` (exact total width `w`).
* **Floor division in `Rule`**: The sole `ℕ` division in the file is `w / D` in `Rule : ∀ A D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop, Budget A w (w / D)`. Under `0 < D`, `Nat.div w D` is exact floor division `⌊w/D⌋`, matching `2^⌊w/D⌋` and `(A+2)w + ⌊w/D⌋` in `CLAIM.md`.
* **Operator precedence and associativity**: In Lean 4, `^` (prec 80) binds tighter than `*` and `/` (both prec 70, left-associative), which bind tighter than `+` and `-` (both prec 65, left-associative). Thus `1 / 2 ^ scale d.A d.w * d.y - (∑ j, d.v j / 2 ^ d.h j) - d.z` parses as `(((1 / (2 ^ scale d.A d.w)) * d.y) - (∑ j, (d.v j / (2 ^ (d.h j))))) - ↑d.z`, and `2 * (d.A + 1) * d.w = 2 * ((d.A + 1) * d.w) = 2 * P`.

### 3.3 Quantifier Order
* **`Statement`**: Universal over all `J : ℕ` and `d : Data J`. `Post d` asserts both bounds simultaneously on the same `d` and the exact integer `d.z` from `Hyp d` (not an existential `∃ z'`).
* **`Rule` / `Budget`**: `∀ A D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop, ∃ (J : ℕ) (c : Fin J → Code w), J ≤ 2 ^ (w / D) ∧ (∀ j, Small (c j) (span A w (w / D))) ∧ ∀ x : Input w, ∃ z : ℤ, ...`. One list `c` is fixed before `∀ x : Input w`, and the integer offset `z` is existentially quantified inside `∀ x : Input w` ("One list must work for all inputs ... The integer offset may depend on the input").
* **`Lower` / `Fits`**: `∃ (δ : ℝ) (A : ℕ), 0 < δ ∧ ∃ᶠ w : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * w) → ¬ Fits A w J`, where `Fits A w J` is `∃ (t : Fin J → Square w) (Z : Input w → ℤ), ∀ x, ...`. By choice on `Input w` (a finite type `Fin 4 → Fin (2^w)`), `∃ Z : Input w → ℤ, ∀ x, ...` is equivalent to `∀ x, ∃ z : ℤ, ...`.

### 3.4 Implicit Class Assumptions
`TYPES.txt` shows `Frozen.Statement : Prop`, `Frozen.Consumer : Prop`, and `Frozen.adapter : Frozen.Statement → Frozen.Consumer` have **zero** implicit or typeclass arguments. (`noncomputable section` affects Lean bytecode generation only and introduces no logical axioms or premises in `Prop`.)

### 3.5 Uniformity of Constants
* `Frozen.Statement` contains only exact dyadic bounds `1 / 2 ^ (d.A * d.w + 1)` and `(2 ^ (d.A * d.w))⁻¹` with no unspecified constants.
* In `Frozen.Lower`, `δ : ℝ` (`δ > 0`) and `A : ℕ` are existentially bound *outside* `∃ᶠ w : ℕ in Filter.atTop`, so both are uniform across the unbounded set of widths `w` and all `J ≤ 2^(δw)`.

### 3.6 Vacuous Hypotheses
* `Frozen.satisfier` proves `NontrivialCase good ∧ Hyp good` (`z = 1 ≠ 0`, `v = (-2, 4)` of mixed signs, `h_1 = 6 = P + M` at the retained cutoff).
* `Frozen.boundary` proves `Hyp edge ∧ Post edge` and exact attainment `1/4` of the omitted-tail bound.
* `Frozen.excluded` proves `¬ Hyp bad`, confirming `Hyp` is discriminating.
* `Frozen.Statement` does **not** carry `¬ Rule` as a premise; `¬ Rule` appears strictly as the premise of `Frozen.Consumer := ¬ Rule → Lower`, matching `CLAIM.md` ("The failure of the rule remains a premise of this consumer. The scalar assertion itself has no such premise.").

### 3.7 Definitions That Unfold to Something Else
Every helper definition in `TYPES.txt` was inspected:
* `Filter.Eventually P Filter.atTop` (`∀ᶠ w : ℕ in atTop`) on `ℕ` is `∃ N, ∀ w ≥ N, P w` ("at every sufficiently large w"); `Filter.Frequently P Filter.atTop` (`∃ᶠ w : ℕ in atTop`) on `ℕ` is `∀ N, ∃ w ≥ N, P w` ("at unboundedly many widths w").
* **Square contraction geometry**: In `native` and `evaluate`, corners `0, 1, 2, 3` contract as `f_0(x_0, i, k) · f_1(x_1, i, l) · f_2(x_2, j, l) · f_3(x_3, j, k)` with `i, j : L p` and `k, l : L (w - p)`. This forms the 4-cycle `0 —(i)— 1 —(l)— 2 —(j)— 3 —(k)— 0`, so `(0, 2)` and `(1, 3)` are genuinely the opposite corners, matching `target x := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0`.
* **Summation order**: `native` sums `(i, j, k, l)` while `evaluate` and `numerator` sum `(i, j, l, k)`. Commutativity of finite addition in `ℝ` identifies the two (`Frozen.order` via `Finset.sum_comm`).
* **`SignType` in `Square`**: `Square.f` takes values in Mathlib's `SignType` (`{-1, 0, 1}`), whose cast image in `ℤ` is `{z : ℤ | |z| ≤ 1}` (the exact entry bound in `Code` / `Small`, as noted in line 75 of `Frozen.lean`). Furthermore, `Square` appears in `Consumer` only negatively (inside `¬ Fits A w J` in `Lower`), so using `SignType = {-1, 0, 1}` makes `Lower` at least as strong as `{±1}`-restricted tables, while `Frozen.Statement` itself is purely scalar and independent of `SignType`.

### 3.8 Consumer Feeding (`Frozen.adapter : Frozen.Statement → Frozen.Consumer`)
`Frozen.adapter` genuinely derives `Consumer` from `Statement` without bypassing it:
1. `countBound` bounds `|numerator s x| ≤ 2^(2w)` by summing `2^p · 2^p · 2^(w-p) · 2^(w-p) = 2^(2w)` products of `SignType` values in `[-1, 1]`.
2. `encode` maps a retained `Square` (`h ≤ P + M`) to `Code` with `e = P - h` (satisfying `-M ≤ P - h ≤ P ≤ M`, hence `|e| ≤ M = span A w b`) and maps an omitted `Square` (`h > P + M`) to `e = 0, f = 0`.
3. `finiteTransfer` instantiates `d : Data J := ⟨A, w, b, fun j => (t j).h, fun j => numerator (t j) x, target x, Z x⟩` for each input `x`, discharges `Hyp d` using `order` and `countBound`, sets `z = 2^w * Z x`, and applies `(hs J d hd).2` (`Statement`'s second conclusion).
4. `frequent` and `floorBudget` take `b = w / D ≤ w`, `δ = 1 / (2 * D) > 0`, and use `w / (2D) ≤ ⌊w/D⌋` for `w ≥ 2D` to conclude `Lower` from `¬ Rule`.

---

## 4. Independent Python Verification

An independent exact-rational (`fractions.Fraction`) test script `verify_spec.py` containing **zero `assert` statements** was executed under an 8000 MB (`8,388,608,000` B) active memory cap at `nice -n 19` in both `python3 -B` (`verify_py_B.log`, `__debug__ == True`) and `python3 -B -O` (`verify_py_BO.log`, `__debug__ == False`). Both runs executed identically and passed all **176 / 176** checks (`max_rss_bytes` ≈ 20.2 MB and 29.0 MB).

| Case | Parameters `(A, w, b, J)` | Data `(h, v, y, Z)` | `Hyp` (`err ≤ 2^(-2P)`) | `Post` (`tail ≤ 2^(-Aw-1)`, `rescaled ≤ 2^(-Aw)`) | Outcome |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Satisfier (`good`)** | `(1, 1, 1, 2)`, `P=2, P+M=6` | `h=(1,6)`, `v=(-2,4)`, `y=0`, `Z=1` | `True` (`1/16 ≤ 1/16`) | `True` (`0 ≤ 1/4`, `1/4 ≤ 1/2`) | Retained cutoff `h₁=6` verified |
| **2. Excluded (`bad`)** | `(1, 1, 1, 2)`, `P=2, P+M=6` | `h=(1,5)`, `v=(-2,4)`, `y=0`, `Z=1` | `False` (`1/8 > 1/16`) | N/A (hypothesis violated) | Correctly excluded |
| **3. Boundary (`edge`)** | `(1, 1, 1, 2)`, `P=2, P+M=6` | `h=(7,7)`, `v=(4,4)`, `y=0`, `Z=0` | `True` (`1/16 ≤ 1/16`) | `True` (`1/4 == 1/4` **sharp**, `0 ≤ 1/2`) | Sharp omitted-tail bound attained |
| **4. Own instance** | `(2, 3, 2, 4)`, `P=9, P+M=23` | `h=(0,9,23,24)`, `v=(37/3, -125/2, 64, 64)`, `y=1417795/384`, `Z=-5` | `True` (`1/262144 == 1/262144`) | `True` (`1/512 ≤ 1/128`, `1/256 ≤ 1/64`) | Non-dyadic `y, v`, negative `Z`, constructive error sum `1/512 + 1/512 = 1/256` |

Supplementary checks in `verify_spec.py` also confirmed:
* **Mutation sensitivity**: Replacing signed integer `expo` with truncated natural subtraction `max(0, P - h)` breaks `good` (`Post` rescaled error jumps from `1/4` to `4 > 1/2`) and corrupts `t_2` on the own instance (`64` instead of `1/256`).
* **Degenerate and guard regimes**: `(A=0, w=1, b=0, J=0)` empty sum, large height `h=(500,)`, and necessity of the `1 ≤ w` guard (`w=0` produces rescaled error `3/2 > 1` and is rejected by `Hyp`).
* **Consumer transfer**: Exhaustive check over all `16` inputs in `Input 1` confirming `native == numerator / 2^h`, `|numerator| ≤ 2^(2w)`, `Small (encode A b s) (span A w b)`, and `2^(encode.e) * evaluate == part` for both retained (`h=6, p=1`) and omitted (`h=7, p=0`) squares.
