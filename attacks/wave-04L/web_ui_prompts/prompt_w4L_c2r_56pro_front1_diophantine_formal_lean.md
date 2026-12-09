# Stage-B Wave 4L-c2 (`GPT-5.6-Pro` Lean `4.34.1` Formalization Bundle #6: Front 1 Cubic Divisibility, Rational-Gap & Halley Identities with Layer-2 Witnesses)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Write the complete self-contained Lean `4.34.1` file (`import Mathlib`) to `/mnt/data/Wave14_Front1_Diophantine_Formal.lean` and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **4-Layer Specification Integrity Protocol (Layer-2 Mandatory Witnesses!):**
   - For **EVERY** custom theorem in Parts A, B, and C, you MUST include BOTH:
     1. **`exists_nontrivial_satisfier`** — a concrete explicit witness proving the hypotheses are jointly satisfiable by a genuinely nontrivial object, AND
     2. **`exists_counterexample_without_key_hyp`** — an explicit counterexample proving that dropping the key hypothesis breaks the conclusion!
   - **NEVER** use `sorry`, `admit`, or custom `axiom`.
   - Include `#print axioms` for EVERY main theorem and witness at the bottom of the file.

## 1. Three Self-Contained Front 1 Verified Theorems to Formalize in `/mnt/data/Wave14_Front1_Diophantine_Formal.lean`

### Part A — Irreducible Cubic Root-Multiplicity & Degree Floor (`B38` / `W2B-07` / `W4-05`)
Let `f N : Polynomial ℚ` with `hf : Irreducible f`, `hdeg : f.natDegree = 3`, `hN : N ≠ 0`, and let `α : ℝ` satisfy `Polynomial.aeval α f = 0`.
Suppose `N` vanishes to order at least `h : ℕ` at `α`, expressed algebraically over `ℝ` via `(Polynomial.X - Polynomial.C α) ^ h ∣ N.map (algebraMap ℚ ℝ)`.
Prove:
1. **`irreducible_cubic_pow_dvd`:** `f ^ h ∣ N` in `Polynomial ℚ`!
   - *Clean Lean proof via induction on `h`:*
     - `h = 0`: `1 ∣ N` (`one_dvd N`).
     - `h + 1`: From `(X - C α)^(h+1) ∣ N.map i`, we get `(X - C α) ∣ N.map i`, so `aeval α N = 0`. Since `f` is irreducible in `ℚ[X]` and `aeval α f = 0`, `f` divides `N` in `ℚ[X]` (use `Polynomial.dvd_iff_isRoot` / `minpoly.dvd` — even cleaner: `f` and `N` have `gcd f N` dividing `f` and vanishing at `α`; since `Irreducible f` and `gcd f N` is not a unit because it vanishes at `α`, `Associated f (gcd f N)`, hence `f ∣ N`!). Write `N = f * Q` (`Q ≠ 0`). Because `f` is irreducible over `ℚ` (characteristic `0`), `f` is separable (`hf.separable`!), so `f.map i` has simple root at `α` (not divisible by `(X - C α)^2`!). Therefore `(X - C α)^h ∣ Q.map i`, and by induction `f^h ∣ Q`, so `f^(h+1) ∣ f * Q = N`!
2. **`irreducible_cubic_degree_floor`:** Under the same hypotheses, **`3 * h ≤ N.natDegree`**! (Follows directly from `f ^ h ∣ N`, `N ≠ 0`, `natDegree_le_of_dvd`, and `natDegree_pow`!)
3. **`cubic_floor_exists_nontrivial_satisfier`:** Explicit concrete witness `f = X^3 - 2`, `N = (X^3 - 2)^2`, `h = 2`, `α = (2 : ℝ) ^ (1 / 3 : ℝ)` (proving `Irreducible (X^3 - 2 : ℚ[X])` via Eisenstein or rational root test: no rational root in `ℚ` and degree 3!), satisfying all hypotheses and attaining `3 * 2 = 6 = N.natDegree`!
4. **`cubic_floor_exists_counterexample_without_irreducible`:** Explicit counterexample dropping `Irreducible f`: `f = (X - 1) * (X^2 + 1)`, `N = X - 1`, `α = 1`, `h = 1`, where `f.natDegree = 3`, `N ≠ 0`, `aeval 1 f = 0`, `(X - C 1)^1 ∣ N.map i`, yet `¬ (3 * 1 ≤ N.natDegree)` (since `1 < 3`)!

### Part B — Rational-Gap Interval Obstruction (`W4-05` §A.2: No Second Convergent in `1 < r < κ - 1`)
Let `γ : ℝ`, `p₁ p₂ : ℤ`, `q₁ q₂ : ℕ` (`1 ≤ q₁`, `1 ≤ q₂`), `C κ : ℝ` (`0 < C`, `2 < κ`), assuming:
- distinct rationals: `(p₁ : ℝ) / q₁ ≠ (p₂ : ℝ) / q₂`,
- both approximate `γ`: `|γ - (p₁ : ℝ) / q₁| ≤ C * (q₁ : ℝ) ^ (-κ)` and `|γ - (p₂ : ℝ) / q₂| ≤ C * (q₂ : ℝ) ^ (-κ)`,
- `q₁ ≤ q₂`.
Prove:
1. **`rational_gap_lower_bound`:** `1 / ((q₁ : ℝ) * q₂) ≤ |((p₁ : ℝ) / q₁) - ((p₂ : ℝ) / q₂)|` (since `p₁ * q₂ - p₂ * q₁` is a nonzero integer, hence `1 ≤ |p₁ * q₂ - p₂ * q₁|`!), AND therefore:
   **`1 ≤ 2 * C * (q₁ : ℝ) ^ (1 - κ) * (q₂ : ℝ)`** (equivalently `(q₁ : ℝ) ^ (κ - 1) / (2 * C) ≤ (q₂ : ℝ)` — ruling out `q₂ = q₁ ^ r` for `1 < r < κ - 1` when `q₁` is large!).
2. **`rational_gap_exists_nontrivial_satisfier`:** Concrete witness (`γ = 1/2`, `p₁/q₁ = 0/1`, `p₂/q₂ = 1/1`, `C = 1`, `κ = 3`) satisfying all hypotheses and `1 ≤ 2 * 1 * 1^(1-3) * 1 = 2`!
3. **`rational_gap_exists_counterexample_without_distinct`:** Dropping `(p₁ : ℝ) / q₁ ≠ (p₂ : ℝ) / q₂` (`p₁ = p₂ = 0`, `q₁ = 1`, `q₂ = 2`, `γ = 0`, `C = 1/10`, `κ = 5`) satisfies all other hypotheses yet `2 * (1/10) * 1^(-4) * 2 = 2/5 < 1`!

### Part C — Pure & Plastic Cubic Covariant Halley Identities & Balanced Ratio `≥ 24 / 7 > 3` (`W4-05` §C.3)
Define in `Polynomial ℤ` (over `T = Polynomial.X`):
- `f_α := X^3 - 2`, `P_α := X^4 + 4*X`, `Q_α := 2*X^3 + 2`
- `f_β := X^3 - X - 1`, `P_β := 9*X^4 + 8*X^3 + 18*X^2 + 18*X + 1`, `Q_β := 3*X^4 + 18*X^3 + 6*X^2 + 6*X + 8`, `H_β := 3*X^2 + 9*X + 1`.
Prove (all cleanly by `ring` on `Polynomial ℤ`!):
1. **`halley_pure_identities`:**
   - `X * Q_α - P_α = X * f_α`
   - `P_α.derivative * Q_α - P_α * Q_α.derivative = 2 * f_α ^ 2`
   - `P_α ^ 3 - 2 * Q_α ^ 3 = (X ^ 3 + 2) * f_α ^ 3`
2. **`halley_plastic_identities`:**
   - `X * Q_β - P_β = H_β * f_β`
   - `P_β.derivative * Q_β - P_β * Q_β.derivative = 138 * f_β ^ 2`
   - `P_β ^ 3 - P_β * Q_β ^ 2 - Q_β ^ 3 = 23 * (27 * X ^ 3 + 18 * X ^ 2 + 27 * X + 25) * f_β ^ 3`
3. **`balanced_factor_ratio_ge_24_7`:** For all `c b : ℕ`, `24 * (7 * c + 2 * b) ≤ 7 * (24 * c + 7 * b)` AND if `0 < 7 * c + 2 * b` then `3 * (7 * c + 2 * b) < 24 * c + 7 * b` (proving every balanced Halley factor family has degree/contact ratio `≥ 24/7 > 3`!).
4. **`balanced_ratio_exists_nontrivial_satisfier`** (`c = 1, b = 0`: `24/7` exact attainment!) AND **`balanced_ratio_counterexample_without_pos`** (`c = 0, b = 0`: `3 * 0 < 0` fails!).

## 2. Deliverables (NO `.zip` files!)
1. `/mnt/data/Wave14_Front1_Diophantine_Formal.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving Parts A, B, and C + ALL Layer-2 witnesses + `#print axioms`.
2. **MANDATORY INLINE SOURCE (DO NOT SKIP!):** Print the **complete verbatim `.lean` file** inside a single fenced ```` ```lean ```` code block directly in your final reply (do NOT rely only on `/mnt/data/` download links, which expire in the sandbox!), followed by a 3-line summary confirming zero `sorry`, all Layer-2 witnesses present, and zero external connectors. (For unconditional algebraic identities with no hypotheses, a concrete witness + coefficient-perturbation check satisfies Layer 2.)
