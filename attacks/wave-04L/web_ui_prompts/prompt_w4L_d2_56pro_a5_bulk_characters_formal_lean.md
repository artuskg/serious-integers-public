# Stage-B Wave 4L-d2 (`GPT-5.6-Pro` Lean `4.34.1` Formalization Bundle #10: `B36` Bulk Contraction, `B25`/`B09` Exact `A_5` Character Orthogonality & `B27`/`B45` Unitary/Cyclotomic Bounds with Layer-2 Witnesses)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Write the complete self-contained Lean `4.34.1` file (`import Mathlib`) to `/mnt/data/Wave14_A5_Bulk_And_Characters_Formal.lean` and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **4-Layer Specification Integrity Protocol (Layer-2 Mandatory Witnesses!):**
   - For **EVERY** custom theorem in Parts A, B, and C, you MUST include BOTH:
     1. **`exists_nontrivial_satisfier`** — a concrete explicit witness proving the hypotheses are jointly satisfiable by a genuinely nontrivial object, AND
     2. **`exists_counterexample_without_key_hyp`** — an explicit counterexample proving that dropping the key hypothesis breaks the conclusion!
   - **NEVER** use `sorry`, `admit`, or custom `axiom`.
   - Include `#print axioms` for EVERY main theorem and witness at the bottom of the file.

## 1. Three Self-Contained Front 3 / `A_5` Verified Theorems to Formalize in `/mnt/data/Wave14_A5_Bulk_And_Characters_Formal.lean`

### Part A — Bulk Contraction Criterion (`B36` / Sol 05)
Let `E C B : Type*` be finite-dimensional real inner product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`, same for `C` and `B`), and let `D : E →ₗ[ℝ] C`, `F : E →ₗ[ℝ] B` be linear maps.
Prove:
1. **`bulk_contraction_iff`:** There exists a linear map `L : C →ₗ[ℝ] B` with `(∀ u : E, L (D u) = F u)` and `(∀ c : C, ‖L c‖ ≤ ‖c‖)` **if and only if** `∀ u : E, ‖F u‖ ≤ ‖D u‖`!
   - *Clean Lean proof:*
     - `(⇒)`: `‖F u‖ = ‖L (D u)‖ ≤ ‖D u‖`.
     - `(⇐)`: Define `L₀` on `LinearMap.range D` sending `D u ↦ F u` (well-defined because `D u₁ = D u₂ ⇒ ‖F (u₁ - u₂)‖ ≤ ‖D (u₁ - u₂)‖ = 0 ⇒ F u₁ = F u₂`!). Extend `L₀` to all of `C` by composing with orthogonal projection `Submodule.orthogonalProjection (LinearMap.range D)`! Since orthogonal projection has norm `≤ 1` (`Submodule.norm_orthogonalProjection_apply_le`), `‖L c‖ = ‖L₀ (P c)‖ ≤ ‖P c‖ ≤ ‖c‖`!
2. **`bulk_contraction_exists_nontrivial_satisfier`:** Explicit nontrivial `ℝ² → ℝ²` witness (`D = 2 • id`, `F = id`) where `∀ u, ‖F u‖ ≤ ‖D u‖` and `L = (1/2) • id` achieves `L ∘ D = F` with `‖L c‖ ≤ ‖c‖`!
3. **`bulk_contraction_counterexample_without_bound`:** Dropping `∀ u, ‖F u‖ ≤ ‖D u‖` (`D = id`, `F = 2 • id` on `ℝ`) makes `L ∘ D = F` force `L = 2 • id`, violating `‖L 1‖ ≤ ‖1‖`!

### Part B — Exact `A_5` Character Table, All 15 Schur Orthogonality Relations & `P, Q, R, J` Monomial Identities (`B09`/`B25`)
Work over the exact golden-ratio quadratic ring `ℤ[φ]` represented concretely as `GInt := ℤ × ℤ` (representing `a + b * φ` where `φ² = φ + 1`, with multiplication `(a, b) * (c, d) = (a*c + b*d, a*d + b*c + b*d)` — prove `CommRing GInt` or just define `gmul`, `gadd`, `gscale` directly on `ℤ × ℤ`!).
Define the 5 `A_5` conjugacy class sizes `classSize : Fin 5 → ℤ := ![1, 15, 20, 12, 12]` (classes `1, (12)(34), (123), (12345), (12354)`):
and the 5 irreducible characters `χ : Fin 5 → Fin 5 → GInt`:
- `χ 0` (`1`, dim 1): `![(1,0), (1,0), (1,0), (1,0), (1,0)]`
- `χ 1` (`χ₃`, dim 3): `![(3,0), (-1,0), (0,0), (0,1), (1,-1)]` (since `φ = (1+√5)/2` and `1 - φ = (1-√5)/2`!)
- `χ 2` (`χ₃'`, dim 3): `![(3,0), (-1,0), (0,0), (1,-1), (0,1)]`
- `χ 3` (`χ₄`, dim 4): `![(4,0), (0,0), (1,0), (-1,0), (-1,0)]`
- `χ 4` (`χ₅`, dim 5): `![(5,0), (1,0), (-1,0), (0,0), (0,0)]`

Prove:
1. **`a5_order_eq_60`:** `∑ c : Fin 5, classSize c = 60` and `∑ i : Fin 5, (χ i 0).1 ^ 2 = 60` (`1² + 3² + 3² + 4² + 5² = 60`).
2. **`a5_schur_orthogonality`:** For ALL `i j : Fin 5`, `∑ c : Fin 5, gscale (classSize c) (gmul (χ i c) (χ j c)) = if i = j then (60, 0) else (0, 0)`! (Certifies all 25 entries of the `A_5` character orthogonality matrix!)
3. **`a5_brauer_artin_identities`:** Define the permutation characters of `A_5 / A_4` (index 5: `![5, 1, 2, 0, 0]`), `A_5 / D_{10}` (index 6: `![6, 2, 0, 1, 1]`), `A_5 / S_3` (index 10: `![10, 2, 1, 0, 0]`), and `A_5 / C_5` (index 12: `![12, 0, 0, 2, 2]`):
   Prove verbatim across all 5 conjugacy classes:
   - `Ind_{A_4}(1) = χ 0 + χ 3` (`1 + χ₄`)
   - `Ind_{D_{10}}(1) = χ 0 + χ 4` (`1 + χ₅`)
   - `Ind_{S_3}(1) = χ 0 + χ 3 + χ 4` (`1 + χ₄ + χ₅`)
   - `Ind_{C_5}(1) = χ 0 + χ 1 + χ 2 + χ 4`? Wait: check at `(12)(34)`: `1 + (-1) + (-1) + 1 = 0`, at `(123)`: `1 + 0 + 0 + (-1) = 0`, at `5`-cycle: `1 + φ + (1-φ) + 0 = 2`, at `1`: `1 + 3 + 3 + 5 = 12`! **EXACT!!**
   - And the **Brauer `χ₃` sign-relation** (why `χ₃` is NOT a nonnegative combination of permutation characters, forcing the quotient `J / R` in Front 3!):
     `Ind_{A_4}(1) + Ind_{C_5}(1) = Ind_{S_3}(1) + χ 0 + χ 1 + χ 2` (and verify the Galois-conjugate pairing `χ 1 + χ 2 = Ind_{C_5}(1) - Ind_{D_{10}}(1)`!).
4. **`a5_exists_nontrivial_satisfier`** & **`a5_counterexample_without_conjugate_pair`** (showing `χ 1` alone is NOT integer-valued at the 5-cycle classes, since `(0, 1).2 = 1 ≠ 0`, whereas `χ 1 + χ 2` IS rational-valued!).

### Part C — Unitary Trace Bound & Cyclotomic Augmentation Cancellation (`B27`/`B45`)
1. **`unitary_trace_le_dim`:** For any `d : ℕ` and `λ : Fin d → ℂ` with `∀ i, ‖λ i‖ = 1`, prove `‖∑ i : Fin d, λ i‖ ≤ d` (and sharpness witness `λ i = 1` attaining `d`, plus counterexample `λ 0 = 2` when `‖λ i‖ = 1` is dropped!).
2. **`cyclotomic_augmentation_zero`:** For `n : ℕ` (`1 ≤ n`) and `ζ : ℂ` with `ζ ^ n = 1` and `ζ ≠ 1`, prove **`∑ k ∈ Finset.range n, ζ ^ k = 0`** (via `(ζ - 1) * ∑_{k<n} ζ^k = ζ^n - 1 = 0`!), with nontrivial satisfier (`n = 2, ζ = -1`) and counterexample when `ζ ≠ 1` is dropped (`n = 2, ζ = 1` gives `2 ≠ 0`!).

## 2. Deliverables (NO `.zip` files!)
1. `/mnt/data/Wave14_A5_Bulk_And_Characters_Formal.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving Parts A, B, and C + ALL Layer-2 witnesses + `#print axioms`.
2. **ALSO include the complete verbatim `.lean` source inside a single fenced ```` ```lean ```` code block directly in your reply** (as a download-proof backup), followed by a brief summary confirming zero `sorry`, all Layer-2 witnesses present, and zero external connectors.
