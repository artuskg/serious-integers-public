# Stage-B Wave 5 · Slot `W5-01` (`GPT-6-Pro` `[lean-direct]` Tier-B: `ArtinHolomorphy.Statement → DedekindConjecture.Statement` (`R6`))

## 0. Sandbox, Specification Integrity & Safety Rules (MANDATORY)
1. **Direct Archive Compilation (`[lean-direct]`):** Extract the attached `statements_only.tar`, import the **unmodified** `ArtinHolomorphy` and `DedekindConjecture` modules verbatim (`import ArtinHolomorphy`, `import DedekindConjecture`), and **actually compile your Lean `4.34.1` file against unmodified `statements_only` inside your sandbox using Lean `4.34.1` + Mathlib** before finalizing!
   - **NEVER** modify `statements_only/*.lean`, re-declare `Statement`, reference `ArtinHolomorphy.statement` / `DedekindConjecture.statement` (`sorry`), or use `sorry`, `admit`, or custom `axiom`.
   - **NEVER** invoke any GitHub connector, external repository action, or outbound write tool.
   - **NO `.zip` bundles!** Return ONLY individual downloadable files: `/mnt/data/DirectArrow_Artin_Dedekind.lean` (plus optional `/mnt/data/W5_01_Artin_Dedekind_Report.md`).
2. **Gate-A Locked Target Signatures (MUST APPEAR VERBATIM AT TOP LEVEL & PASS `#print axioms` WITH ONLY STANDARD AXIOMS):**
   ```lean
   theorem artinHolomorphy_implies_dedekindQuotient :
       ArtinHolomorphy.Statement → DedekindConjecture.Quotient

   theorem artinHolomorphy_implies_dedekindCompositum :
       ArtinHolomorphy.Statement → DedekindConjecture.Compositum

   theorem artinHolomorphy_implies_dedekind :
       ArtinHolomorphy.Statement → DedekindConjecture.Statement
   ```
   *(Note: if `ArtinHolomorphy.lean` uses `module` / `public import`, verify `import ArtinHolomorphy` works cleanly in Lean `4.34.1` without `sorryAx` contamination — never reference `ArtinHolomorphy.statement`!)*

## 1. Audited Mathematical Blueprint (Verified Across All 1,036 Subgroup Pairs in Wave 4)

### Part 1 — `DedekindConjecture.Quotient` (Arbitrary `K/k`, Including Non-Normal & Ramified Primes)
1. Given `[Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]`:
   - Embed `K` into a finite Galois closure `L/k` (`IsGalois k L`, `[NumberField L]`, `G := L ≃ₐ[k] L`, `H := AlgEquiv.fixingSubgroup ...` corresponding to `K`).
   - Consider the permutation representation `V_H := (G ⧸ H) → ℂ` (or equivalently right-`H`-invariant functions `{f : G → ℂ | ∀ x h, h ∈ H → f (x * h) = f x}` under left translation `(g • f) x = f (g⁻¹ * x)`).
   - **Maschke decomposition over `ℂ`:** Since `G` is finite and `char ℂ = 0`, `V_H` decomposes as a finite direct sum `V_triv ⊕ ⨁ i, V_i` of irreducible `ℂ[G]`-submodules, where `V_triv` is the 1-dimensional subspace of constant functions (`dim V_H^G = 1` because `G` acts transitively on `G/H`), and every `V_i` is irreducible, nontrivial, and has `∃ g, ρ_i g ≠ 1`!
   - **Local Euler-factor identity at EVERY prime `v : HeightOneSpectrum (𝓞 k)` (including ramified primes!):**
     - For a prime `Q` of `𝓞 L` above `v` and Frobenius `σ` (`IsFrobeniusAt v σ Q`), prove `det(1 - z • A|_{V_H^I}) = ∏_{w | v} (1 - z ^ f(w/v))`, where `I = Q.inertia G`, by decomposing the `D(Q/v)`-orbits on `G/H` (which biject with primes `w : HeightOneSpectrum (𝓞 K)` above `v`, each having inertia-invariant subspace of dimension `f(w/v)` permuted cyclically by `σ`!).
     - By multiplicativity of `det(1 - z • A)` over direct sums of `I`-invariant submodules:
       `det(1 - z • A|_{V_H^I}) = (1 - z) * ∏ i, P_i(z)`.
     - Substituting `z = (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)` for `1 < s.re`:
       - `(1 - (Nv)^(-s))⁻¹` has product `dedekindZeta k s` (via Mathlib's `NumberField.dedekindZeta_eq_tprod` / Euler product of `dedekindZeta`!),
       - `∏_{w | v} (1 - (Nw)^(-s))⁻¹` has product `dedekindZeta K s`,
       - each `P_i((Nv)^(-s))⁻¹` has product `f_i s` for entire `f_i` from `ArtinHolomorphy.Statement`!
     - Set `g s := ∏ i, f_i s` (`Differentiable ℂ g`); multiplying the convergent Euler products for `1 < s.re` gives `g s * dedekindZeta k s = dedekindZeta K s`!

### Part 2 — `DedekindConjecture.Compositum` (Arbitrary `K, M ⊂ ℚ̄`, WITHOUT Assuming `K ∩ M = ℚ`!)
1. Let `L` be a finite Galois closure of `K ⊔ M` over `ℚ` inside `AlgebraicClosure ℚ`, with `G = L ≃ₐ[ℚ] L`, `H = Gal(L/K)`, `J = Gal(L/M)`, `I = H ⊓ J = Gal(L/(K ⊔ M))`, `U = H ⊔ J = Gal(L/(K ⊓ M))`.
2. Inside `Fun(G, ℂ)` (left action `(g • f) x = f (g⁻¹ * x)`), define the right-invariant `G`-submodules `Ṽ_S := {f : G → ℂ | ∀ x s, s ∈ S → f (x * s) = f x}`.
3. Prove unconditionally:
   - `Ṽ_H ⊔ Ṽ_J ≤ Ṽ_I` (since `I = H ⊓ J`),
   - **`Ṽ_H ⊓ Ṽ_J = Ṽ_U`** (because `{u : G | ∀ x, f (x * u) = f x}` is a `Subgroup G` containing `H` and `J`, hence containing `U = H ⊔ J`!).
4. By Maschke / semisimplicity over `ℂ`, form the genuine complementary `ℂ[G]`-module `W` with:
   `Ṽ_I ⊕ Ṽ_U ≃_G Ṽ_H ⊕ Ṽ_J ⊕ W` (explicitly `W ≃ Ṽ_I / (Ṽ_H + Ṽ_J)`).
   - Notice `dim W^G = 1 + 1 - 1 - 1 = 0`, so EVERY irreducible constituent `W_j` of `W` is nontrivial (`∃ g, ρ_j g ≠ 1`)!
   - At every finite prime `p : HeightOneSpectrum (𝓞 ℚ)`, multiplicativity of Euler factors on direct sums gives:
     `E(Ṽ_I, p) * E(Ṽ_U, p) = E(Ṽ_H, p) * E(Ṽ_J, p) * ∏ j, E(W_j, p)`.
   - Applying `ArtinHolomorphy.Statement` to each `W_j` yields entire `g s := ∏ j, f_j s` satisfying `g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s` for all `1 < s.re`!

## 2. Verification Requirements
1. Compile `/mnt/data/DirectArrow_Artin_Dedekind.lean` against unmodified `statements_only` on Lean `4.34.1` with **exit `0`**, **0 errors**, **0 `sorryAx`**, and **0 custom axioms** via `#print axioms`.
2. If any sub-lemma hits a genuine Mathlib `v4.34.1` missing Euler-product API (e.g., if `NumberField.dedekindZeta` in `v4.34.1` lacks a specific lemma), prove that lemma directly from Mathlib's `dedekindZeta` definition in the same file — do NOT leave `sorry` or custom `axiom`!
3. Return `/mnt/data/DirectArrow_Artin_Dedekind.lean` (individual file, NO `.zip`!) plus exact compiler + `#print axioms` transcript in your reply.
