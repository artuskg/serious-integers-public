# Stage-B Wave 4L-c3 (`GPT-5.6-Pro` Lean `4.34.1` Formalization Bundle #7: Star-Order LCM Denominators, Unipotent Contraction No-Go & Non-Normal Compositum Module Effectiveness with Layer-2 Witnesses)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Write the complete self-contained Lean `4.34.1` file (`import Mathlib`) to `/mnt/data/Wave14_Front2_Front3_Algebraic_Formal.lean` and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **4-Layer Specification Integrity Protocol (Layer-2 Mandatory Witnesses!):**
   - For **EVERY** custom theorem in Parts A, B, and C, you MUST include BOTH:
     1. **`exists_nontrivial_satisfier`** — a concrete explicit witness proving the hypotheses are jointly satisfiable by a genuinely nontrivial object, AND
     2. **`exists_counterexample_without_key_hyp`** — an explicit counterexample proving that dropping the key hypothesis breaks the conclusion!
   - **NEVER** use `sorry`, `admit`, or custom `axiom`.
   - Include `#print axioms` for EVERY main theorem and witness at the bottom of the file.

## 1. Three Self-Contained Front 2 & Front 3 Verified Theorems to Formalize in `/mnt/data/Wave14_Front2_Front3_Algebraic_Formal.lean`

### Part A — Growing-Rank Star-Order LCM Denominator Theorem (`B55` / Fable Theorem 2.3)
For `k : ℕ` and positive integers `u : Fin k → ℕ` (`∀ i, 0 < u i`), define the **star order** `starOrder u : Subring (Fin (k + 1) → ℤ)` with carrier `{x | ∀ i : Fin k, (u i : ℤ) ∣ (x i.succ - x 0)}`.
Let `e₀ : Fin (k + 1) → ℤ := fun j => if j = 0 then 1 else 0` (the 0-th central idempotent in `ℚ^{k+1}`).
Define `L : ℕ := Finset.univ.lcm u` (the least common multiple of all `u i`).
Prove:
1. **`starOrder_idempotent_denom_iff`:** For every `d : ℕ`, `(fun j => (d : ℤ) * e₀ j) ∈ starOrder u ↔ L ∣ d`!
   - *Proof hint:* `(d * e₀) ∈ starOrder u` iff `∀ i, (u i : ℤ) ∣ (0 - d)` iff `∀ i, u i ∣ d` iff `Finset.univ.lcm u ∣ d` (`Finset.lcm_dvd_iff`)!
   - Deduce **`starOrder_least_denom_eq_lcm`:** `L` is positive, `(fun j => (L : ℤ) * e₀ j) ∈ starOrder u`, and every `d > 0` with `d • e₀ ∈ starOrder u` satisfies `L ≤ d`!
2. **`starOrder_exists_nontrivial_satisfier`:** Concrete witness `k = 3`, `u = ![2, 3, 5]`, proving `L = 30`, `30 • e₀ ∈ starOrder u`, and `15 • e₀ ∉ starOrder u`!
3. **`starOrder_counterexample_without_pos`:** Dropping `∀ i, 0 < u i` (`k = 1`, `u = ![0]`) forces `0 ∣ -d`, so NO positive `d > 0` puts `d • e₀ ∈ starOrder u` (the idempotent has NO positive integer denominator at all)!

### Part B — Unipotent Contraction Obstruction for Target-3D (`B60` / `W3-02`)
1. **Fixed-Vector Contraction Floor (`fixed_vector_norm_ge_one`):**
   Let `n : ℕ`, `A G : Matrix (Fin n) (Fin n) ℝ`, `v : Fin n → ℝ`, `α : ℝ` (`0 ≤ α`), assuming:
   - `hv : A.mulVec v = v` (fixed vector),
   - `hGpos : 0 < dotProduct v (G.mulVec v)` (positive-definite on `v`),
   - `hcontract : dotProduct (A.mulVec v) (G.mulVec (A.mulVec v)) ≤ α ^ 2 * dotProduct v (G.mulVec v)`.
   Prove **`1 ≤ α`**!
2. **Strict Non-Contraction for Non-Identity `2 × 2` Unipotent Jordan Block (`unipotent_2x2_strict_no_contraction`):**
   Let `J : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]`, and let `G : Matrix (Fin 2) (Fin 2) ℝ := ![![a, b], ![b, c]]` be ANY positive-definite symmetric `2 × 2` matrix (`0 < a`, `0 < a * c - b ^ 2`).
   Prove that **`∃ w : Fin 2 → ℝ, dotProduct w (G.mulVec w) < dotProduct (J.mulVec w) (G.mulVec (J.mulVec w))`**!
   - *Clean 4-line proof:* Compute the quadratic form difference for `w = ![x, 1]`:
     `(J w)^T G (J w) - w^T G w = (x + 1)^2 a + 2 (x + 1) b + c - (x^2 a + 2 x b + c) = 2 a x + a + 2 b`!
     Since `0 < a`, pick `x := (1 - a - 2 * b) / (2 * a)` (or simply `x := |b| / a + 1`), making `2 a x + a + 2 b = 1 > 0`!! Hence NO positive-definite `2 × 2` metric `G` can make `J` a non-strict contraction (`α = 1`)!
3. **`unipotent_exists_nontrivial_satisfier`:** Concrete witness `G = 1` (`a = 1, b = 0, c = 1`), `v = ![1, 0]`, `α = 2`!
4. **`unipotent_counterexample_without_posdef`:** Dropping positive-definiteness (`G = ![![0, 0], ![0, 1]]`, positive semidefinite with `a = 0`) makes `(J w)^T G (J w) = w_1^2 = w^T G w` for ALL `w : Fin 2 → ℝ`, so `J` IS an exact contraction (`α = 1`) on the semidefinite form!

### Part C — Unconditional Non-Normal Compositum Module Effectiveness (`W4-08` `R6` Group-Algebra Core!)
Let `G : Type` be a finite group `[Group G] [Fintype G]` and `H J : Subgroup G` be **ANY** two subgroups (NO normality, NO `H ⊔ J = ⊤` assumed!).
For any subgroup `S : Subgroup G`, define the right-`S`-invariant `ℂ`-submodule of `G → ℂ`:
`def rightInv (S : Subgroup G) : Submodule ℂ (G → ℂ)` with carrier `{f : G → ℂ | ∀ x : G, ∀ s ∈ S, f (x * s) = f x}`.
Prove:
1. **`rightInv_inf_eq_sup`:** `rightInv H ⊓ rightInv J = rightInv (H ⊔ J)` (unconditionally for EVERY pair of subgroups `H, J ≤ G`!).
2. **`rightInv_sup_le_inf`:** `rightInv H ⊔ rightInv J ≤ rightInv (H ⊓ J)`.
3. **`rightInv_finrank_eq_index`:** `Module.finrank ℂ (rightInv S) = S.index` (by constructing the explicit `ℂ`-linear equivalence `rightInv S ≃ₗ[ℂ] (G ⧸ S → ℂ)`, using `QuotientGroup.mk` and `Subgroup.index_eq_card`!).
4. **`compositum_dim_identity`:**
   `Module.finrank ℂ (rightInv (H ⊓ J)) + Module.finrank ℂ (rightInv (H ⊔ J)) = Module.finrank ℂ (rightInv H) + Module.finrank ℂ (rightInv J) + Module.finrank ℂ ((rightInv (H ⊓ J)) ⧸ ((rightInv H ⊔ rightInv J).comap (rightInv (H ⊓ J)).subtype))`
   (by `Submodule.finrank_sup_add_finrank_inf_eq` + `Submodule.finrank_quotient_add_finrank`, proving `(H ⊓ J).index + (H ⊔ J).index ≥ H.index + J.index` with exact effective quotient module `W`!).
5. **`compositum_exists_nontrivial_nonnormal_witness`:** Explicit witness in `G = Equiv.Perm (Fin 3)` (`S_3`) with `H = Subgroup.zpowers (Equiv.swap 0 1)` and `J = Subgroup.zpowers (Equiv.swap 1 2)` (`H` and `J` are non-normal, `H ⊓ J = ⊥`, `H ⊔ J = ⊤`), where `H.index = 3`, `J.index = 3`, `(H ⊓ J).index = 6`, `(H ⊔ J).index = 1`, so `6 + 1 = 3 + 3 + 1` (strictly positive 1-dimensional effective quotient `W = sgn`!)!
6. **`compositum_counterexample_without_sup`:** Show on the exact same `S_3` pair `(H, J)` that if one mistakenly drops `H ⊔ J` (claiming `(H ⊓ J).index ≥ H.index + J.index` without `+ (H ⊔ J).index`), wait: `6 ≥ 3 + 3` holds there, so instead use `G = Equiv.Perm (Fin 3)`, `H = ⊤`, `J = ⊤`, where `(H ⊓ J).index = 1 < 1 + 1 = 2`, proving the `+ (H ⊔ J).index` term is strictly essential!

## 2. Deliverables (NO `.zip` files!)
1. `/mnt/data/Wave14_Front2_Front3_Algebraic_Formal.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving Parts A, B, and C + ALL Layer-2 witnesses + `#print axioms`.
2. **MANDATORY INLINE SOURCE (DO NOT SKIP!):** Print the **complete verbatim `.lean` file** inside a single fenced ```` ```lean ```` code block directly in your final reply (do NOT rely only on `/mnt/data/` download links, which expire in the sandbox!), followed by a 3-line summary confirming zero `sorry`, all Layer-2 witnesses present, and zero external connectors. (For unconditional algebraic identities with no hypotheses, a concrete witness + coefficient-perturbation check satisfies Layer 2.)
