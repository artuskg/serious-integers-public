# Stage-B Wave 4L-d4 (`GPT-5.6-Pro` Lean `4.34.1` Formalization Bundle #12: `B65` Untrimmed HMD Grid Refutation, `B33` Symplectic Commutator Transvections & `B71` Hypersurface Line-Contact Count with Layer-2 Witnesses)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Write the complete self-contained Lean `4.34.1` file (`import Mathlib`) to `/mnt/data/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean` and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **4-Layer Specification Integrity Protocol (Layer-2 Mandatory Witnesses!):**
   - For **EVERY** custom theorem in Parts A, B, and C, you MUST include BOTH:
     1. **`exists_nontrivial_satisfier`** — a concrete explicit witness proving the hypotheses are jointly satisfiable by a genuinely nontrivial object, AND
     2. **`exists_counterexample_without_key_hyp`** — an explicit counterexample proving that dropping the key hypothesis breaks the conclusion!
   - **NEVER** use `sorry`, `admit`, or custom `axiom`.
   - Include `#print axioms` for EVERY main theorem and witness at the bottom of the file.

## 1. Three Self-Contained Verified Theorems to Formalize in `/mnt/data/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean`

### Part A — Untrimmed HMD Counterfamily Grid `A_{r,s}` (`B65` / W3-06)
For integers `r s q : ℕ` (`1 ≤ r`, `1 ≤ s`, `4 * s < q`, `q.Prime`), define the arithmetic grid:
`def hmdMap (q : ℕ) (p : Fin r × Fin s) : ℕ := q ^ (p.1 : ℕ) * (2 * (p.2 : ℕ) + 1)`
and `def hmdGrid (r s q : ℕ) : Finset ℕ := Finset.univ.image (hmdMap q)`.
Define the exact 2-fold additive and multiplicative energies of any `U : Finset ℕ`:
- `addEnergy (U : Finset ℕ) : ℕ := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2) |>.card`
- `mulEnergy (U : Finset ℕ) : ℕ := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2) |>.card`

Prove:
1. **`hmdGrid_card`:** `hmdMap q` is injective when `2 * s < q` and `q.Prime` (because `q ∤ (2 * j + 1)` since `1 ≤ 2 * j + 1 < 2 * s < q`, so unique `q`-adic valuation recovers `i`, then cancelling `q ^ i` recovers `j`!), hence **`(hmdGrid r s q).card = r * s`**!
2. **`hmd_subset_energy_lower_bounds`:** For ANY nonempty `U ⊆ hmdGrid r s q`:
   - **Additive energy:** For every `a, b ∈ U`, `a + b` lies in the set of pairwise row-sums of size at most `r ^ 2 * (4 * s)` (actually even sharper: pairs `(i₁, i₂)` give at most `r * r` row pairs, wait — on a SINGLE row `i`, `q^i * (2j₁+1) + q^i * (2j₂+1) = 2 q^i (j₁ + j₂ + 1)` takes at most `2 * s - 1` values, so by Cauchy–Schwarz on fibers of `U` by row `i`, `∑_i |U_i|^2 ≥ |U|^2 / r` and on each row `E_2^+(U_i) ≥ |U_i|^4 / (2 * s - 1)`, hence **`(r ^ 2 * (2 * s) : ℝ) * (addEnergy U : ℝ) ≥ (U.card : ℝ) ^ 4`?!** Check: `∑_i |U_i|^4 ≥ (∑_i |U_i|^2)^2 / r ≥ |U|^4 / r^3`, so `addEnergy U ≥ ∑_i E_2^+(U_i) ≥ (1 / (2*s)) * ∑_i |U_i|^4 ≥ |U|^4 / (2 * r^3 * s)`? Even simpler and TIGHTER: `U + U ⊆ {q^{i₁}(2j₁+1) + q^{i₂}(2j₂+1)}` has cardinality at most `r * r * (2 * s)`? Wait: if `i₁ ≠ i₂`, `j₁` and `j₂` vary independently (`s^2` pairs!), so `|U + U| ~ r^2 s^2`! That's WHY the row-slice Cauchy–Schwarz `addEnergy U ≥ ∑_i addEnergy (U_i) ≥ |U|^4 / (2 * r^3 * s)` (Wait: with `s = r^2`, `M = r^3`, `2 * r^3 * s = 2 * r^5 = 2 * M^(5/3)`, matching `B65`'s exact **`|U|^4 / (2 * M^(5/3))`** at `k = 2`!!))!!
   - **Multiplicative energy (same 5-line column-slice Cauchy–Schwarz!):** Partition `U` by column `j ∈ Fin s` (`U_j := U ∩ {q^i (2j+1)}`). On a single column `j`, `U_j * U_j ⊆ {q^k (2j+1)^2 | 0 ≤ k < 2 * r - 1}` has size `≤ 2 * r`! By Cauchy–Schwarz:
     `mulEnergy U ≥ ∑_j mulEnergy (U_j) ≥ (1 / (2 * r)) * ∑_j |U_j|^4 ≥ |U|^4 / (2 * r * s^3)`? WAIT: at `s = r^2`, `r * s^3 = r^7 = M^(7/3)` — NO! To get `M^(5/3) = r^5` for `mulEnergy`, look at `U * U` DIRECTLY: for ANY `(a, b) ∈ U × U`, `a * b = q^{i₁ + i₂} * (2j₁ + 1) * (2j₂ + 1)` takes at most `(2 * r - 1) * s ^ 2` values (`≤ 2 * r * s^2 = 2 * r^5 = 2 * M^(5/3)`!!), so ONE single Cauchy–Schwarz on `U × U → U * U` immediately proves **`(2 * r * s ^ 2 : ℝ) * (mulEnergy U : ℝ) ≥ (U.card : ℝ) ^ 4`**!!
   - **CHECK BOTH EXPONENTS AT `s = r^2`, `M = r^3`:**
     - `addEnergy U ≥ |U|^4 / (2 * r^3 * s) = |U|^4 / (2 * r^5) = |U|^4 / (2 * M^(5/3))`!!
     - `mulEnergy U ≥ |U|^4 / (2 * r * s^2) = |U|^4 / (2 * r^5) = |U|^4 / (2 * M^(5/3))`!!
     - **BOTH MATCH `B65`'s EXACT `k = 2` BOUND `|U|^4 / (2 * M^(5/3))` WITH 100% ELEMENTARY FINITE CAUCHY–SCHWARZ!!**
3. **`hmdGrid_exists_nontrivial_satisfier`** (`r = 2, s = 4, q = 17`: `card = 8`) AND **`hmdGrid_counterexample_without_prime_bound`** (dropping `2 * s < q` at `r = 2, s = 2, q = 3`: `3^1 * 1 = 3 = 3^0 * 3`, so `hmdMap` is NOT injective and `card = 3 < 4 = r * s`!).

### Part B — Anti-Symplectic Involution Commutator Transvections (`B33` / Sol W2-07)
Over any commutative ring `R`, define `2 × 2` matrices:
- `c : Matrix (Fin 2) (Fin 2) R := ![![1, 0], ![0, -1]]`
- `T (t : R) : Matrix (Fin 2) (Fin 2) R := ![![1, t], ![0, 1]]`.
Prove:
1. **`symplectic_transvection_commutator`:**
   - `c * c = 1`, `T t * T (-t) = 1`, and **`c * T t * c * T (-t) = T (-2 * t)`**!
2. **`symplectic_commutator_surjective_of_isUnit_two`:** If `IsUnit (2 : R)`, then for EVERY `s : R`, `∃ t : R, c * T t * c * T (-t) = T s`!
3. **`symplectic_exists_nontrivial_satisfier`** (`R = ZMod 5`, `s = 1`, `t = 2`: `-2 * 2 = 1` in `ZMod 5`!) AND **`symplectic_counterexample_without_unit_two`** (`R = ZMod 2`: `∀ t : ZMod 2, c * T t * c * T (-t) = 1`, so `T 1` is NOT a commutator, proving `IsUnit (2 : R)` is strictly necessary!).

### Part C — Hypersurface Complement Two-Point Contact Line Count (`B71` / W3-08)
Prove the exact algebraic parameter-counting & low-degree witness theorem for `B71`:
1. **`hypersurface_line_contact_dimension`:** For `n d : ℕ` (`2 ≤ n`, `1 ≤ d`, `d ≤ n + 1`), the number of independent homogeneous polynomial equations needed to force a degree-`d` binary form to factor as `(s + α t)^r (s + β t)^{d - r}` (with `r = 1`) is at most `d - 2` (or `d - 1 ≤ n` when matching `d - 1` coefficients up to scale), which is strictly less than the number of homogeneous line-direction coordinates `n` (Wait: through `p ∈ ℙ^n \ D`, the space of lines is `ℙ^{n-1}` of dimension `n - 1`; choosing `r = 1, α, β` gives `2` extra parameters plus `1` scaling = `n + 1` homogeneous parameters vs `d` coefficients, so `d ≤ n + 1` guarantees `n - 1 + 2 ≥ d`, i.e. `d - 2 ≤ n - 1`!). Prove `∀ n d : ℕ, 2 ≤ n → 2 ≤ d → d ≤ n + 1 → d - 2 ≤ n - 1`.
2. **Explicit `n = 2, d = 3` Cubic Complement Witness (`cubic_complement_two_point_line`):** For the Fermat cubic `F(X, Y, Z) = X^3 + Y^3 + Z^3` and the off-hypersurface point `p = (1, 0, 0)` (`F(p) = 1 ≠ 0`), exhibit the explicit line `L(s, t) = (s, t, -t)` passing through `p` at `(1, 0)` such that `F(s, t, -t) = s^3` (meets `F = 0` at ONLY ONE point `(0, 1, -1)` of multiplicity 3, giving an explicit `ℂ → ℙ² \ {F = 0}` entire curve `z ↦ (1, z, -z)`!!).
3. Include **`b71_exists_nontrivial_satisfier`** (`n = 3, d = 4` quartic surface in `ℙ³` + explicit Fermat cubic entire curve) AND **`b71_counterexample_without_degree_bound`** (`n = 2, d = 4`: `d - 2 = 2 > 1 = n - 1`, violating the dimension inequality!).

## 2. Deliverables (NO `.zip` files!)
1. `/mnt/data/Wave14_HMD_Symplectic_Hyperbolic_Formal.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving Parts A, B, and C + ALL Layer-2 witnesses + `#print axioms`.
2. **ALSO include the complete verbatim `.lean` source inside a single fenced ```` ```lean ```` code block directly in your reply** (as a download-proof backup), followed by a brief summary confirming zero `sorry`, all Layer-2 witnesses present, and zero external connectors.
