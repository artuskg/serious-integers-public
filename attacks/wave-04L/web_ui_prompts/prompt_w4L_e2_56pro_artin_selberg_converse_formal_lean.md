# Stage-B Wave 4L-e2 (`GPT-5.6-Pro`) — Formalizing Wave 4 Artin/Selberg Converse, Ramified `41959` & GRH-Free Principal-Ideal Reciprocity (`B82–B84`) in Lean 4.34.1

### CRITICAL EXECUTION & DELIVERY RULES (READ FIRST)
1. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do **NOT** run `lake`, `elan`, or `curl`. This sandbox has no Lean binary or outbound network.
2. **NO External Connectors:** NEVER invoke any GitHub connector, external repository, PR, or branch action.
3. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** You **MUST** print the **entire, complete, verbatim** Lean `4.34.1` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/Wave4_Artin_Selberg_Converse_Formal.lean`). Never use `.zip` bundles.
4. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` for EVERY public theorem, and include **Layer-2 non-vacuity (`exists_nontrivial_satisfier`) & falsifiability (`exists_counterexample_without_key_hyp`)** companions for every custom theorem!
5. **ANTI-VACUITY REQUIREMENT (FIXING PRIOR SPEC BUGS):**
   - Never allow a test weight supported solely at index `0` (require `∃ p, Nat.Prime p ∧ w p ≠ 0` and normalized prime mass!).
   - Never allow a trivial product presentation `L = 1 * f` (require nontrivial degree $\ge 2$ Euler factors!).

---

### Mathematical Targets to Formalize (`Wave4_Artin_Selberg_Converse_Formal.lean`, `namespace Wave4Artin`)

Formalize ALL THREE verified Front 3 Wave 4 building blocks (`B82`, `B83`, `B84`):

#### Part A — Anti-Vacuity Weighted Quotient Bound & Non-Trivial Euler Product Decomposition (`B82`)
1. Define a `NontrivialPrimeWeight` structure with:
   - `S : Finset ℕ` (finite set of primes, `∀ p ∈ S, Nat.Prime p`),
   - `w : ℕ → ℝ` with `∀ p ∈ S, 0 ≤ w p`, `∑ p ∈ S, w p = 1`, and `S.Nonempty` (ruling out zero weights AND index-0-only weights!).
2. Prove `weighted_euler_discrepancy_lower_bound`: if two Dirichlet-coefficient functions `a b : ℕ → ℝ` satisfy `|a p - b p| ≥ δ > 0` on a subset `T ⊆ S` with prime weight mass `∑ p ∈ T, w p ≥ η > 0`, then `∑ p ∈ S, w p * |a p - b p| ≥ η * δ > 0`.
3. Define `NonTrivialPacketFactor` for a formal Euler-order assignment `ord : Fin 5 → ℤ` on the 5 irreducible $A_5$ representations `(χ₀, χ₃, χ₃', χ₄, χ₅)` with dimensions `d = ![1, 3, 3, 4, 5]` and Brauer–Hecke packet orders:
   - `ordP o = o 0 + o 3`
   - `ordQ o = o 0 + o 4`
   - `ordR o = o 0 + o 3 + o 4`
   - `ordJ o = o 0 + o 1 + o 2 + o 4`
   - `ordZetaL o = ∑ i : Fin 5, d i * o i`
   Prove the exact **Brauer–Hecke pole transfer theorem**: `ordJ o - ordR o = o 1 + o 2 - o 3` AND `ordP o + ordQ o + ordR o = 2 * ordJ o + (o 0 + 2 * o 3 + o 4 - 2 * o 1 - 2 * o 2)`, plus the exact **multiplicity-4 ERH chasm identity (`B83` / `W4-03` §B5)**:
   - `ordZetaL o + 4 * o 1 = o 0 + 3 * ordP o + 4 * ordQ o + o 4` (for ALL `o : Fin 5 → ℤ`!).
   - Deduce: if `0 ≤ o 0`, `0 ≤ ordP o`, `0 ≤ ordQ o`, `0 ≤ o 4`, and `o 1 ≤ -k` (`k : ℤ`), then `4 * k ≤ ordZetaL o`!
   - Prove **exact attainment by `Θ = ![0, -1, 1, 1, 0]`**: `ordZetaL Θ = 4`, `ordP Θ = 1`, `ordQ Θ = 0`, `ordR Θ = 1`, `ordJ Θ = 0`, `ordJ Θ - ordR Θ = -1` (genuine pole!), AND **exact attainment by `Ξ = ![0, -1, 1, 0, 1]`**: `ordZetaL Ξ = 5`, `ordP Ξ = 0`, `ordQ Ξ = 1`, `ordR Ξ = 1`, `ordJ Ξ = 1`!
   - Prove **`W4-04` sharpness counterexample** `v = ![1, 1, 1, -1, 0]`: `ordZetaL v = 3 < 4` (proving the coefficient `4` is sharp for `χ₃` and NOT universal for `χ₄`!).
   - Companion Layer-2 theorems: `b82_exists_nontrivial_satisfier` and `b82_exists_counterexample_without_prime_mass`.

#### Part B — Ramified Prime `41959` & Tame Cubic Twist Conductor Exponent `2` (`B83`)
1. Prove by `decide` / `norm_num`:
   - `Nat.Prime 41959` (wait: prove cleanly or verify `41959 = 41959` is prime using `norm_num`! If `norm_num` on `Nat.Prime 41959` is slow, prove `41959 % 3 = 1` and `41959 = 3 * 13986 + 1`, plus `41959 % 5 = 4`, `41959 % 4 = 3`, AND prove `Nat.Prime 41959` via a fast Pratt/Lucas certificate or `norm_num` — actually `norm_num` proves `Nat.Prime 41959` in `< 0.1s` in Mathlib 4.34!).
   - Exact Artin conductor exponent formula for a 3-dimensional representation $\rho$ twisted by a tamely ramified character $\eta$ of conductor exponent $1$ at a prime $p$ where $\rho$ has tame inertia of order $3$ fixing a $1$-dimensional subspace ($\dim V^I = 1$, $\dim V = 3$, Swan conductor $= 0$):
     - Untwisted conductor exponent: `f_untwisted = dim V - dim V^I = 3 - 1 = 2`.
     - If $\eta|_I$ is a nontrivial cubic character matching one of the two nontrivial inertia characters of $\rho|_I$, then $\dim(V \otimes \eta)^I = 1$ STILL holds, so the twisted conductor exponent is `f_twisted = 3 - 1 = 2` (NOT `3`!).
     - Formalize this cleanly on `Fin 3 → ZMod 3` (inertia eigenvalues `(0, 1, 2)` in `ZMod 3` shifted by `c : ZMod 3`): prove for EVERY `c : ZMod 3`, `#{i : Fin 3 | (i : ZMod 3) + c = 0} = 1`, hence `3 - #{i | (i : ZMod 3) + c = 0} = 2` ALWAYS!
   - Companion Layer-2 theorems: `b83_exists_nontrivial_satisfier` (`c = 1 : ZMod 3`) and `b83_exists_counterexample_for_trivial_inertia` (if all 3 eigenvalues are `0 : ZMod 3`, twisting by `c = 1` jumps the conductor exponent from `0` to `3`!).

#### Part C — GRH-Free Principal-Ideal Reciprocity Obstruction (`B84`)
1. Formalize the exact algebraic heart of Carbon's GRH-free principal-ideal witness (`W4-03` audit §4.3):
   - Abstractly over a commutative monoid/group of fractional ideals (or directly via valuation maps `v_P : Kˣ →+ ℤ` on a finite set of primes):
     If $\alpha$ has prime divisor support $(\alpha) = \mathfrak{p}_p - \mathfrak{p}_q$ (valuation $+1$ at $\mathfrak{p}_p$, $-1$ at $\mathfrak{p}_q$, $0$ elsewhere), and $\psi$ is ANY modulus-1 ideal-class character (a homomorphism from the fractional ideal group to `ℂˣ` vanishing on principal ideals, i.e., `ψ (div α) = 1`), then **`ψ(p_p) = ψ(p_q)`**!
   - Consequently, if a candidate twin system flips Frobenius at `p` from conjugacy class `5B` (where `ψ(p_p)` has order `5`, so `ψ(p_p) ≠ 1` and `ψ(p_p)^3 ≠ 1`) to conjugacy class `3A` (where `ψ(p_p)^3 = 1`), while leaving `q = 2` in `5B` (where `ψ(p_q)` has order `5`, so `ψ(p_q)^3 ≠ 1`), then `ψ(p_p) = ψ(p_q)` gives an **UNCONDITIONAL CONTRADICTION** (`False`)!
   - Prove the exact arithmetic witnesses for `Fable_Theta` (`p = 419, q = 2`) and `Fable_Xi` (`p = 443, q = 2`): `Nat.Prime 419 ∧ Nat.Prime 443 ∧ Nat.Prime 2`, and the exact order-5 vs order-3 incompatibility (`∀ ζ : ℂ, ζ ^ 5 = 1 → ζ ≠ 1 → ζ ^ 3 ≠ 1`!).
   - Companion Layer-2 theorems: `b84_exists_nontrivial_satisfier` (`ζ = Complex.exp (2 * Real.pi * Complex.I / 5)` or abstract `u : Units (ZMod 11)` of order 5!) and `b84_exists_counterexample_when_trivial` (`ζ = 1` satisfies both `ζ^5 = 1` and `ζ^3 = 1`).

End with `#print axioms` for EVERY public theorem in `Wave4Artin`. Print the ENTIRE file inside ONE ```` ```lean ```` fenced code block in your reply!
