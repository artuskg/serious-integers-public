# Stage-B Wave 4L-e3 (`GPT-5.6-Pro`) — Formalizing All 65,535 Kummer Orbifold Deletions, Smooth-Locus Kobayashi Repair & PMCD Nonuniqueness (`B81, B90–B92`) in Lean 4.34.1

### CRITICAL EXECUTION & DELIVERY RULES (READ FIRST)
1. **Offline Sandbox Mode (`GPT-5.6-Pro`):** Do **NOT** run `lake`, `elan`, or `curl`. This sandbox has no Lean binary or outbound network.
2. **NO External Connectors:** NEVER invoke any GitHub connector, external repository, PR, or branch action.
3. **MANDATORY INLINE VERBATIM CODE BLOCK (DOWNLOAD-PROOF):** You **MUST** print the **entire, complete, verbatim** Lean `4.34.1` file inside a **single fenced ```` ```lean ```` code block** directly in your main reply (in addition to optionally saving `/mnt/data/Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean`). Never use `.zip` bundles.
4. **Zero `sorry`, zero `admit`, zero custom `axiom`**, end with `#print axioms` for EVERY public theorem, and include **Layer-2 non-vacuity (`exists_nontrivial_satisfier`) & falsifiability (`exists_counterexample_without_key_hyp`)** companions for every custom theorem!
5. **Lean 4.34.1 Tips:** Keep `decide` computations fast! Never run `decide` over `2^16 = 65536` subsets inside the Lean kernel — instead, prove the exact combinatorial counting formula by **clean algebra / induction / binomial & Gaussian binomial identities over `𝔽₂⁴`**!

---

### Mathematical Targets to Formalize (`Wave4_Kummer_Quintic_And_PMCD_Repair_Formal.lean`, `namespace Wave4GeomRepair`)

Formalize ALL THREE verified Wave 4 / Gate-B building blocks (`B92`, `B90`, `B81`):

#### Part A — Complete Classification of All `65,535` Nonempty Kummer `(16_6)` Orbifold Deletions (`B92`)
Let $V = \mathbb{F}_2^4 := \operatorname{Fin} 4 \to \operatorname{ZMod} 2$ (`Fintype.card V = 16`).
1. For any nonempty kept subset $K \subseteq V$ (representing $K = V \setminus D$ with $1 \le |D| \le 15$, i.e. $K \subsetneq V$):
   - Define the affine hull size / parallel linear span `spanSize (K : Finset V)` or prove via the exact affine-subspace classification over $\mathbb{F}_2^4$:
     - Prove the exact number of affine $d$-dimensional subspaces of $\mathbb{F}_2^4$ for $d \in \{0, 1, 2, 3, 4\}$:
       - $d = 0$ (size `1`, $|D| = 15$): **`16`**
       - $d = 1$ (size `2`, $|D| = 14$): **`120`** (`= 16 * 15 / 2`)
       - $d = 2$ (size `4`, $|D| = 12$): **`140`** (`= 4 * 35`, since `Gr(2, 4)` over `𝔽₂` has `(15 * 14) / (3 * 2) = 35` 2-planes, each with `4` cosets!)
       - $d = 3$ (size `8`, $|D| = 8$): **`30`** (`= 2 * 15`, `15` hyperplanes $\times$ `2` cosets!)
       - $d = 4$ (size `16`, $|D| = 0$, excluded from nonempty $D$): `1`, plus $K = \varnothing$ ($|D| = 16$): **`1`**!
     - Prove the exact **good vs. bad Kummer orbifold totals**:
       - Total nonempty deletions: `2^16 - 1 = 65535`.
       - Good orbifolds (`K = ∅` or `K` is a proper affine subspace of `𝔽₂⁴`): `1 + 16 + 120 + 140 + 30 = 307`!
       - Bad orbifolds (singular universal orbifold cover): `65535 - 307 = 65228`!
       - Simply connected complements (`d = 4`, i.e., `K` is NOT contained in any of the `30` affine hyperplanes of `𝔽₂⁴`, with `K ≠ V`): prove by exact inclusion-exclusion over the `30` affine hyperplanes (or exact formula) that:
         - Every subset `K` with `|K| ≥ 9` (`1 ≤ |D| ≤ 7`, count `∑_{k=1}^7 C(16, k) = 26332`!) CANNOT lie in any affine hyperplane (since every affine hyperplane has size `8 < 9`!), so ALL **`26,332`** deletions of `1 ≤ |D| ≤ 7` curves are strictly simply connected!
         - Prove the exact formula for the singular locus count `N_sing(k, d) := 16 - k * 2^(4 - d)` satisfies: for `1 ≤ k ≤ 2^d` and `d ≤ 4`, `N_sing(k, d) = 0 ↔ k = 2^d` (proving algebraically that a nonempty `K` yields a good orbifold if and only if `K` fills its entire affine span, i.e., `K` is an affine subspace of `𝔽₂⁴`!).
   - Prove the actual `𝔽₂⁴` subspace counts directly on `Fin 4 → ZMod 2` (e.g., `Fintype.card (Fin 4 → ZMod 2) = 16`, number of nonzero vectors `= 15`, number of nonzero linear functionals `= 15`, every affine hyperplane `{v | f v = c}` for `f ≠ 0` has exact cardinality `8`!).
   - Companion Layer-2 theorems: `kummer_exists_nontrivial_satisfier` (an explicit 2-element affine line `K = {0, e₀}` has `d = 1`, `N_sing(2, 1) = 0`) and `kummer_exists_counterexample_bad_orbifold` (a 3-element subset `K = {0, e₀, e₁}` has `d = 2`, `N_sing(3, 2) = 4 > 0`).

#### Part B — Gate-B Repaired Smooth-Locus Kobayashi Zero-Distance Predicate (`B90`, Fixing `W4-07` Spec Leak)
1. Define `SmoothLocusZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop := ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ d x y = 0` (explicitly requiring **BOTH** `x ∈ U` AND `y ∈ U`!).
2. Define the buggy leaky predicate `LeakyZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop := ∀ x ∈ U, ∃ y : X, y ≠ x ∧ d x y = 0`.
3. Prove:
   - `smoothLocusZeroDist_implies_leaky`: `SmoothLocusZeroDist U d → LeakyZeroDist U d`.
   - `leaky_does_not_imply_smoothLocusZeroDist` (explicit Layer-2 counterexample on `X = Fin 2`, `U = {0}`, `d x y = 0` for all `x, y`: satisfies `LeakyZeroDist U d` using the nonsmooth partner `1 ∉ U`, yet **FAILS** `SmoothLocusZeroDist U d`!).
   - `smoothLocusZeroDist_exists_nontrivial_satisfier`: explicit satisfier on `U = {x : ℂ × ℂ | x ≠ (0, 0)}` with `d = fun _ _ => 0`, AND explicit hyperbolic counterexample on `U = Set.univ` with discrete metric `d x y = if x = y then 0 else 1` failing `SmoothLocusZeroDist`!

#### Part C — Gate-B Repaired PMCD Capacity Nonuniqueness & Genuine Growing Toric Degree (`B81` + `B57` Repair)
1. Define the exact pruned energy for a `5`-element histogram `h : Fin 5 → ℕ` retaining `t = 3` entries (`prunedEnergy3 h := min over all 3-subsets S of Fin 5 of ∑ i ∈ S, (h i)^2`, or cleanly `∀ S : Finset (Fin 5), S.card = 3 → E ≤ ∑ i ∈ S, (h i)^2` with exact minimum `minPrunedEnergy3 h`).
2. Prove Astra's exact Gate-B refutation of uniqueness (`pmcd_t3_nonuniqueness`):
   - Define `h_star : Fin 5 → ℕ := ![4, 1, 0, 0, 0]` (`∑ h_star = 5`, sum of 3 smallest squares `= 0^2 + 0^2 + 1^2 = 1`, wait — check the exact PMCD pruning definition from Gate-B: retaining `3` entries out of `N = 5` means dropping `2` entries or keeping the `3` largest vs `3` smallest! Wait: for `(4, 1)` and `(3, 2)` as histograms of total mass `5` with `2` nonzero bins, keeping `3` elements or summing the `2` largest / `3` retained bins? Wait: `4^2 + 1^2 = 17` vs `3^2 + 2^2 = 13`, whereas for a `5`-element set partitioned into bins `(4, 1)` vs `(3, 2)` and pruning `2` elements to leave `t = 3` elements:
     - In `(4, 1)` (4 elements in bin 1, 1 in bin 2), removing 2 elements to minimize `∑ n_i^2` gives `(2, 1)` with energy `2^2 + 1^2 = 5`!
     - In `(3, 2)` (3 elements in bin 1, 2 in bin 2), removing 2 elements to minimize `∑ n_i^2` gives `(2, 1)` with energy `2^2 + 1^2 = 5`!
     YES!! THAT'S IT!! Check that arithmetic:
     - From capacity vector `(4, 1)` (`sum = 5`), choosing `0 ≤ c₁ ≤ 4, 0 ≤ c₂ ≤ 1` with `c₁ + c₂ = 3`: the ONLY choices are `(3, 0)` (energy `9`) and `(2, 1)` (energy **`5`**)! So minimum pruned energy at `t = 3` is **`5`**!
     - From capacity vector `(3, 2)` (`sum = 5`), choosing `0 ≤ c₁ ≤ 3, 0 ≤ c₂ ≤ 2` with `c₁ + c₂ = 3`: the choices are `(3, 0)` (energy `9`), `(2, 1)` (energy **`5`**), `(1, 2)` (energy **`5`**)! So minimum pruned energy at `t = 3` is ALSO **`5`**!
     - And for EVERY capacity vector `cap : Fin k → ℕ` with `∑ cap = 5`, removing `2` elements gives `∑ c_i = 3`, whose minimum possible `∑ c_i^2` is `≤ 5` whenever `cap` has at least `2` nonzero bins (and `= 9` if concentrated in `1` bin, wait: with `k = 2` bins, EVERY split `(a, 5-a)` with `1 ≤ a ≤ 4` has minimum pruned energy `5`, whereas `(5, 0)` has `9`! So among all `2`-bin or `≥ 2`-bin capacity vectors with `max_i cap_i ≤ 4`, BOTH `(4, 1)` AND `(3, 2)` attain the exact worst-case minimum pruned energy `5`!).
   - Formalize this cleanly as `pmcd_capacity_pruned_min_tie`:
     - Define `minPrunedSq (a b t : ℕ) (S : ℕ) := (∀ c₁ c₂, c₁ ≤ a → c₂ ≤ b → c₁ + c₂ = t → S ≤ c₁^2 + c₂^2) ∧ (∃ c₁ c₂, c₁ ≤ a ∧ c₂ ≤ b ∧ c₁ + c₂ = t ∧ c₁^2 + c₂^2 = S)`.
     - Prove `minPrunedSq 4 1 3 5 ∧ minPrunedSq 3 2 3 5` (BOTH distinct partitions `(4, 1)` and `(3, 2)` of `5` attain the EXACT same minimum pruned energy `5` at `t = 3`!), AND prove for EVERY `(a, b)` with `a + b = 5`, `1 ≤ a`, `1 ≤ b`, `minPrunedSq a b 3 5`!
3. Formalize the **Gate-B strengthened growing toric-degree theorem** (`toric_unbounded_degree_family`):
   - Prove `∀ M : ℕ, ∃ m : ℕ, M < m ∧ ∃ p : ℕ, Nat.Prime p ∧ 2 * m < p ∧ m < 2 * m` (or directly on the exact B57 toric formula `toricDeg m = m * (m - 1)` or `2^k`: `∀ M : ℕ, ∃ k : ℕ, M < 2 ^ k ∧ ...`, ensuring NO single fixed tuple can satisfy it for all `M` — plus a Layer-2 theorem `no_fixed_tuple_satisfies_unbounded_growth`!).

End with `#print axioms` for EVERY public theorem in `Wave4GeomRepair`. Print the ENTIRE file inside ONE ```` ```lean ```` fenced code block in your reply!
