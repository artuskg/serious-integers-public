# Stage-B Wave 3 · New Sol `Extra High` Campaign `W3-06` (+ `statements_only.tar`): Proving `ErdosSzemeredi.ThreeSets` (`tower 9`), High-Moment Decomposition (`HMD`), & the `FueterPolya` ($3+6=9$) / `EffectiveSubspace` Chain

**Attached Archive:** `statements_only.tar` (inspect `ErdosSzemeredi.lean`, `FueterPolyaConjecture.lean`, `EffectiveSubspace.lean`, `EffectiveFaltingsCosets.lean`, `EffectiveRidout.lean`, `EffectiveMordellLang.lean`).
**Operating Context & Filter Rule:** Assume all 41 archived Lean statements are mathematically sound. Strictly enforce the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified Wave 1–2 Baseline (Already Proved — Build Directly On Top!)

Independent audits of `ErdosSzemeredi.lean`, `FueterPolyaConjecture.lean`, and the 41-file dependency DAG established:
1. **Exact `ThreeSets => ManyTerms` Reduction (Verified `B26`):** Inside `statements_only/ErdosSzemeredi.lean`, `ManyTerms` reduces **airtightly** to `ThreeSets` (`tower 9 (10^9 * h^4 * (n+1)^2 + d + 1)`), with the multiplicative-torsion Fourier step and exponent/tower budget completely verified.
2. **Sharp Rank/Height Obstruction (`A_{r,s}` Product-Set Wall):** Naive $S$-unit / multiplicative-subgroup rank counting fails on structured product sets $A_{r,s}$ whose multiplicative rank is small while additive/multiplicative energy is high; overcoming it requires the single-set **High-Moment Decomposition (`HMD`)** or an effective subspace / Fueter–Pólya / Mordell–Lang argument over bounded-degree number fields!
3. **Exact `tower 9` Alignment (`3 + 6 = 9`) & `constantZero` Sandwich:**
   - In `FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean`, the identical `constantZero` function is sandwiched strictly by **$T_6(1000 k^8 + 4) \le Z(k) \le T_6(1000 k^8 + 5)$** (tower height **6**).
   - `EffectiveSubspace.lean` sits at tower height **2** (and implies `EffectiveRidout.lean` at tower height **3** universally via Carbon's proved edge `R7`!).
   - `ErdosSzemeredi.lean` uses **`tower 9`** (`tower 9 (10^9 * h^4 * (n+1)^2 + d + 1)`), and `FueterPolyaConjecture.lean` has a **`3 + 6 = 9`** tower composition!

---

## Wave 3 Open Frontier Tasks (Aim for Exact Proof Construction + Computable Obstructions)

### Part A — Attack on `ErdosSzemeredi.ThreeSets` & High-Moment Decomposition (`HMD`)
1. Inspect `statements_only/ErdosSzemeredi.lean` verbatim (every quantifier on `h`, `n`, `d`, finite sets `A, B, C ⊂ K`, height/degree hypotheses, and the exact threshold `tower 9 (10^9 * h^4 * (n+1)^2 + d + 1)`).
2. Formulate cleanly and **attempt to PROVE (or REFUTE with an explicit finite-set / algebraic-group counterexample!)** the single-set High-Moment Decomposition (`HMD`) / Balog–Szemerédi–Gowers + Freiman–Ruzsa + `EffectiveSubspace` (or `EffectiveMordellLang`!) chain that implies `ThreeSets`:
   - Specifically: given `A, B, C` of bounded size/sum-product growth in a degree-$d$ number field $K$, **can `EffectiveSubspace.lean` (tower 2) or `EffectiveMordellLang.lean` or `EffectiveFaltingsCosets.lean` (tower 6) directly prove `ThreeSets`** (with explicit tower-height accounting!), OR does an intermediate additive-combinatorics lemma (Freiman–Ruzsa / Sanders / PFR / Solymosi / Rudnev–Stevens / Chang's theorem over $\mathbb{C}$ / number fields) supply the exact extra tower steps from `tower 2` or `tower 6` to **`tower 9`**?
   - **Check carefully:** Does `ErdosSzemeredi.ThreeSets` hold over **$\mathbb{C}$** (purely characteristic-0 / Elekes–Rónyai / Chang / Bourgain–Chang style without height `h`?) OR does it genuinely depend on the **height `h`** and **degree `d`** in `10^9 * h^4 * (n+1)^2 + d + 1`? Construct explicit high-height or large-degree test families (e.g., geometric progressions $\{1, \alpha, \dots, \alpha^{M-1}\}$, generalized arithmetic progressions, $S$-unit grids $A_{r,s}$) to test EVERY parameter (`h^4`, `(n+1)^2`, `d`)!

### Part B — Exact Tower-Height Forensic Accounting: Why `tower 9` and Why `10^9 * h^4 * (n+1)^2 + d + 1`?
1. Compare `ErdosSzemeredi.lean` side-by-side with `EffectiveSubspace.lean`, `EffectiveMordellLang.lean`, `EffectiveFaltingsCosets.lean`, and `FueterPolyaConjecture.lean` from `statements_only.tar`.
2. Trace the **exact** tower-height arithmetic:
   - Each call to `EffectiveSubspace` costs `tower 2`; each call to `EffectiveFaltingsCosets` / `constantZero` costs `tower 6`; what explicit sequence of reductions (e.g., `EffectiveMordellLang` / `EffectiveFaltingsCosets` + `3` exponential iterations from Balog–Szemerédi–Gowers / Freiman / dyadic pigeonholing / Chang's subspace covering = `6 + 3 = 9`? OR iterated `EffectiveSubspace`?) matches **BOTH** `tower 9` **AND** the exact polynomial argument **`10^9 * h^4 * (n+1)^2 + d + 1`**?
3. Test whether `EffectiveSubspace.lean` or `EffectiveMordellLang.lean` in the archive formally implies `ErdosSzemeredi.ThreeSets` (a potential **8th full-file arrow** in the 41-file DAG!). If a specific hypothesis is missing (e.g., effective height vs. cardinality, or non-degeneracy), identify the exact missing bridge lemma!

### Part C — Exact `FueterPolyaConjecture.lean` (`3 + 6 = 9`) Cross-Check
Inspect `statements_only/FueterPolyaConjecture.lean` and verify how its `constantZero` (`tower 6`) interacts with the remaining `tower 3` steps in its statement, checking whether `ErdosSzemeredi.lean` and `FueterPolyaConjecture.lean` share an identical underlying arithmetic bottleneck (e.g., `EffectiveSubspace` / `EffectiveFaltingsCosets` applied to polynomial / additive-multiplicative collisions!).

### Part D — Standalone Verification Script
Produce and run a clean Python/SymPy script `verify_w3_06_erdos_szemeredi_hmd.py` (with `w3_06_results.json`) that:
- Parses the exact constants and quantifiers from `ErdosSzemeredi.lean`, `EffectiveSubspace.lean`, `EffectiveMordellLang.lean`, `EffectiveFaltingsCosets.lean`, and `FueterPolyaConjecture.lean`,
- Verifies all explicit `ThreeSets` / `HMD` / $A_{r,s}$ / GAP / geometric-progression test families and quantitative energy/rank inequalities, and
- Checks the exact tower-height domination inequalities (`tower 2`/`tower 6` → `tower 9`) with `assert`s enabled!
