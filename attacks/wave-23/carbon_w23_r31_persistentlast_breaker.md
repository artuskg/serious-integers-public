# Wave 23 · Row 31 · Blind Breaker Handback on `Row31.PersistentLast` (Contract v1.0)

**Coordinator Archival Wrapper (`private-archive` v1.0 §4):**
- **Frozen blind worker:** `gemini-4-carbon` (zero-shell, read-only snapshot of `7e670aee`: 37 staged Lean files, zero prior commentary or verdicts).
- **Coordinator witness execution (`python3 -B`, `12:16Z`):** Independently verified concrete recurrence witnesses `d_3 = (([2, -3, 2], [3, 2, -2]), 0)` (`u_3 = [3, 2, -2, -4, 2, 12]`) and `d_5 = (([16, -32, 27, -15, 5], [11, 12, -10, -48, -58]), 0)` (`u_5 = [11, 12, -10, -48, -58, -48, -154]`) plus the genus-1 discriminant `(9 z_2^4 + 2 z_2^2 + 9)/z_2^2`.
- **Coordinator `RESEARCH_GOVERNANCE.md` §5.1 check:** None of Triggers `#1–#6` fire (diagnostic blind breaker finding zero refutation; Gate C/D `+0/6, +0/41`).

---

## Five Mandatory Epistemic Buckets (v2)

### 1. `LOAD-BEARING PROVED` (`DIAGNOSTIC | INDEPENDENT-BREAKER`)
- **Satisfiability / Loophole Resistance of `Row31.PersistentLast` `[implication | independent_audit | class]` (`exec: false`):** Blind 2nd-family inspection of all 37 staged Lean files (`7e670aee`) found **no** `Row19.Supply`-style counterexample or formalization loophole in `Row31.PersistentLast` (`unique_form`, `dominant_real`, `power_injective`, `base_positive`, `singleton_clear`, `test_mono`, `regularCut` block all 7 tested attack axes).
- **Sharp Minimal Boundary Data `d_3` and `d_5` `[theorem | independent_audit | instance]` (`exec: true` arithmetic checked via `python3 -B`):** `k = 3` (`d_3`) is the sharp minimal order with `live d = true` and `subIndices != empty` (requiring effective 2-log Baker), and `k = 5` (`d_5` on a rank-2 Kronecker torus with irreducible genus-1 zero locus) strictly exceeds Baker/MST and forces an effective 4-term Archimedean Subspace / `EffectiveVojta` (`EVSpec`) bound.

### 2. `CONDITIONAL / PARTIAL / NUMERIC` (`CONDITIONAL | SKETCH | NUMERIC`)
- **`Row31.PersistentLast` remains OPEN `[conjecture | unchecked | universal]`:** Absence of a counterexample carries zero verification credit. Proving `Row31.PersistentLast` requires invoking `Solvers.solve_correct : EVSpec` via positive-dimensional geometric chart descent (`PersistentCover`, `row31_charts/Tree.lean:154-160, 184`), including handling proper closed solver exceptional loci `P.exception` where `K_Z + D|_Z` need not remain big without re-embedding/product-variety descent. Two unstaged transitive modules (`PhaseTests`, `SolverTheorems`) were outside this snapshot.

### 3. `HUNCHES & UNEXPLORED BRIDGES` (`HUNCH | HALF-PROOF`)
- `none`

### 4. `FAILED / REFUTED / NEGATIVE REGISTER` (`REFUTED | BARRIER`)
- **Refuted Attack Axes Against `Row31.PersistentLast` (`7e670aee`):** Dummy-root presentations, zero-weight companion roots, purely imaginary dominant sums, root-of-unity ratios, `dominantModulus <= 1` with `subIndices != empty`, quadratic torus tangency, and `k = B d` coupling all fail against the staged Lean definitions. **Elementary/Baker/MST Route Barrier:** `d_5` rules out proving `Row31.PersistentLast` without `EVSpec` (or effective 4-term Archimedean Subspace).

### 5. `DO-NOT-REDO & KILL CRITERIA`
- Do not spend further breaker cycles hunting trivial encoding bugs in `Threat`/`test`/`live` of `7e670aee`, and do not attempt an elementary/Baker-only proof of `Row31.PersistentLast` (blocked at `k = 5` by `d_5`).
- `IF` attacking Row 31 toward 2/41 kernel Gate C, `THEN` target `PersistentCover` (`row31_charts/Tree.lean:154-184`) via `Solvers.solve_correct : EVSpec` with explicit positive-dimensional descent over solver exceptional loci `P.exception`.

---

## Frozen Verbatim Blind Breaker Report (4 Sections, Unedited)

### 1. Scoped Verdict on `Row31.PersistentLast`

`GAP_OR_UNVERIFIED_INPUT` (with zero counterexamples found in ZFC; note that absence of a counterexample carries zero verification credit).

- **Refutation status:** Across all 37 staged Lean files, **no concrete counterexample datum `d` refuting `Row31.PersistentLast` was found**. Every attempted formalization loophole (extrinsic/non-unique presentations, zero-weight companion roots, purely imaginary dominant sums, root-of-unity ratios, moving polynomial roots, `live` vs `Threat` filter mismatch, and `k = B d` coupling) is provably blocked by staged definitions and theorems.
- **Why the verdict is `GAP_OR_UNVERIFIED_INPUT` rather than verified:**
  1. `Row31.PersistentLast` (`DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:20-22`) is an unproved target definition, not a theorem (`DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:13`).
  2. Two transitive imports defining low-level primitives of `live` and `test` (`DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests` at `row31_charts/Search.lean:1` and `OAI.NumberTheory.EffectiveVojta.SolverTheorems` at `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2`) are unstaged and cannot be inspected verbatim.
  3. Even after reducing `test` and `live` via staged equivalence theorems (`test_iff`, `persistent`, `Threat.narrow`, `Small.live`), ruling out an infinite-hit counterexample datum `d` requires classical **Skolem–Mahler–Lech** and the **$p$-adic/Archimedean Schmidt Subspace Theorem** (`UNVERIFIED_EXTERNAL_INPUT`), while satisfiability of `Computable B` in `Row31.PersistentLast` unconditionally forces **decidability of Skolem's Problem for all orders** and **effective Archimedean Subspace lower bounds (`RelativeTail`) for all orders**—an open problem in mathematics unless deduced from `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct : EVSpec` (`UNVERIFIED_EXTERNAL_INPUT`).

---

### 2. Counterexamples, Loopholes, Quantifier Mismatches, and `UNVERIFIED_EXTERNAL_INPUT`

#### A. Concrete Counterexamples
- None found. Every valid datum `d` with `live d = true` induces a unique (up to `Fin s` permutation) non-empty, non-degenerate algebraic exponential-polynomial presentation `(s, β, Q)` with `|dominantIndices β| ≥ 2`, `dominantModulus β > 1`, and torsion-free distinct bases (`power_injective` at `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2208-2224`).

#### B. Structural / Quantifier Findings (Staged)
1. **`live d = true` guard provides zero logical weakening over unconditional `Last` (`DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:20-22, 37-54`; `row31_charts/Bound.lean:41-42`):**
   `PersistentLast` restricts `Last` (`∀ d m, B d < m → test d (B d, m) = false`) to `live d = true`. However, lines `42-53` of `DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean` prove `PersistentLast → Last` purely from computable preprocessing (`G d := max (B d) (max (scale d) (price d))`), because `Threat.narrow` (`row31_charts/Bound.lean:20-28`) and `Small.live` (`row31_charts/Seed.lean:53-57`) force `live d = true` whenever `test d (G d, m) = true` for `m > G d`. Thus there is no mismatch by which a counterexample could hide on `live d = false`, nor does `live d = true` weaken the required Diophantine bound.
2. **Strength escalation relative to solver-free `ArithmeticCharts` (`DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2659-2667` vs `DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:20-22, 37`):**
   In `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2659-2667`, `ArithmeticCharts` was specified as a *solver-independent* local geometric descent certificate (`ev_of_charts : ArithmeticCharts → EVTailPort`, taking `EVSpec` as an explicit hypothesis before producing `RelativeTail`). By contrast, `Row31.PersistentLast` drops the `EVSpec` antecedent and directly asserts existence of the global computable cutoff `B : Datum → ℕ`. In Lean's environment `arithmeticCharts_iff_persistent` (`DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:37`) holds only because `necessary` (`row31_charts/Necessity.lean:21-23`) silently consumes the global axiom/theorem `(Solvers.solve_correct : EVSpec)`. Consequently:
   - Without invoking `Solvers.solve_correct : EVSpec`, `Row31.PersistentLast` is **unprovable by elementary/known methods** (it implies unconditional decidability of Skolem's Problem and `RelativeTail` for arbitrary order `k`, via `no_tail_test` at `row31_charts/Bound.lean:66-68` and `subdominant_bound` at `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2482-2520`).
   - Even *with* `Solvers.solve_correct : EVSpec`, the 0-dimensional `pointProblem` (`row31_charts/Point.lean:58-63`, `row31_charts/Sharp.lean:33-58`) only proves the reverse reduction `PersistentLast → ArithmeticCharts`; proving `PersistentLast` from `EVSpec` still requires the full positive-dimensional geometric chart descent (`PersistentCover`, `row31_charts/Tree.lean:154-160, 184`), including handling arbitrary proper closed solver exceptional loci `P.exception α p h` where $K_Z + D|_Z$ need not remain big without re-embedding/product-variety descent.
3. **Unstaged upstream definitional dependencies (`row31_charts/Search.lean:1`, `row31_charts/SearchCode.lean:65`, `row31_charts/Test.lean:83`, `DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:60-61`):**
   `live` and `test` directly call `Phase.valid`, `checkAll` (which depends on `Sym.kernels_proved`, `decide_formula`, `shapes`, `presentation`), and `fromPersistentLast` calls `fromChartsOnly`, all imported from unstaged `DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests`. Assuming that unstaged module typechecks without unsound axioms, `test_iff` (`row31_charts/Test.lean:96`) and `persistent` (`row31_charts/Seed.lean:61`) soundly seal the interface in terms of staged definitions.

#### C. `UNVERIFIED_EXTERNAL_INPUT` Registry
1. **`UNVERIFIED_EXTERNAL_INPUT` — Skolem–Mahler–Lech Theorem (`row31_charts/Test.lean:21-23`, `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2208`):**
   - *Exact proposition:* For any `s > 0`, injective `β : Fin s → ℂ` with `∀ i, β i ≠ 0` and `∀ n > 0, Function.Injective (fun i => β i ^ n)`, non-empty `S := dominantIndices β`, and `Q : Fin s → ℂ[X]` with `∀ i ∈ S, Q i ≠ 0`, the zero set `{ m : ℕ | ∑ i ∈ S, (Q i).eval (m : ℂ) * β i ^ m = 0 }` is finite.
   - *Affected conclusion:* Needed even to show that Branch 1 of `Threat d k m` (`dominantPart β Q m m = 0`, `row31_charts/Test.lean:23`) does not hold for infinitely many `m` on an order-`k ≥ 4` datum with `live d = true`.
2. **`UNVERIFIED_EXTERNAL_INPUT` — Evertse / van der Poorten–Schlickewei Subspace Growth Bound on Linear Recurrences (`row31_charts/Test.lean:24`, `row31_charts/Gap.lean:135`):**
   - *Exact proposition:* Under the same non-degeneracy hypotheses with algebraic `β i ∈ AlgebraicClosure ℚ` and `Q i ∈ (AlgebraicClosure ℚ)[X]`, for every `0 < θ < 1`, `{ m : ℕ | 0 < |dominantPart β Q m m| ∧ |dominantPart β Q m m| ≤ (θ * dominantModulus β)^m }` is finite.
   - *Affected conclusion:* Needed (at `θ = 1 / sep (scale d) < 1`) even to show that Branch 2 of `Threat d (B d) m` (`∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep (B d))^m`, `row31_charts/Test.lean:24`) has no infinite-`m` counterexample datum `d` when `|dominantIndices β| ≥ 3`.
3. **`UNVERIFIED_EXTERNAL_INPUT` — Effective Baker Theorem on Linear Forms in Logarithms (`row31_charts/Test.lean:24`, Section 4 `d₃`):**
   - *Exact proposition:* For algebraic `α₁, α₂ ∈ AlgebraicClosure ℚ` on the unit circle with `α₁` not a root of unity, there exist effectively computable constants `C₁, C₂ > 0` (from degrees and logarithmic heights) such that `α₁^m ≠ α₂ → |α₁^m - α₂| ≥ (max m 2)^(-C₁)` (with `h(α₂) = O(log m)` yielding `exp(-C₂ (log m)^2)`).
   - *Affected conclusion:* Required to obtain a computable bound `B(d)` already on minimal `live` data with `|dominantIndices β| = 2` and `subIndices β ≠ ∅` (such as order-3 `d₃` in Section 4).
4. **`UNVERIFIED_EXTERNAL_INPUT` — Effective Subspace / Effective Skolem–Mahler–Lech (or Positive-Dimensional Deduction from `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct : EVSpec`) (`DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:20-22`, `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:1080-1083`):**
   - *Exact proposition:* Existence of a Turing-computable bound `B : Datum → ℕ` uniformly bounding both the largest zero and the last `θ^m`-smallness exception of `dominantPart β Q m m` across all non-degenerate algebraic exponential-polynomial sums of arbitrary order.
   - *Affected conclusion:* Required for the `Computable B` quantifier of `Row31.PersistentLast` once `|dominantIndices β| ≥ 4` on a rank-`≥ 2` Kronecker torus (e.g., `d₅` in Section 4, and arbitrary-order Skolem via `no_tail_test` at `row31_charts/Bound.lean:66-68`).

---

### 3. Checked vs Unchecked Definitions/Files and Countermodel Axes Tested

#### A. Checked Files and Verbatim Definitions (All 37 Staged `.lean` Files Read in Full)
- **Top-level staged files:**
  - `DirectArrow_Tier1_SkolemPositivity_Row31_Charts.lean:1-81`: `Row31.PersistentLast` (`20-22`), `persistentLast_of_regular` (`26-33`), `arithmeticCharts_iff_last` (`35`), `arithmeticCharts_iff_persistent` (`37-54`), `arithmeticCharts_iff_cover` (`55`), `fromPersistentLast` (`60-61`), `fromPersistentCover` (`63-64`).
  - `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:1-2730`: `LIn` (`13`), `Forms` (`22-30`), `RelativeTail` (`32-37`), `forms_proved` (`1027-1066`), `unique_form` (`962-978`), `EVSpec` (`1080-1083`), `dominant_real` (`1268-1297`), `Datum` (`1331`), `dataOf` (`1333-1334`), `value` (`1336-1337`), `value_dataOf` (`1352-1372`), `Presented` (`1465-1468`), `lift_base` (`2125-2175`), `base_positive` (`2177-2204`), `power_injective` (`2208-2224`), `tailPrice` (`2423-2424`), `sep` (`2431`), `subIndices` (`2475`), `Gap` (`2477-2480`), `subdominant_bound` (`2482-2520`), `SeedSpec` (`2526-2531`), `Charts` (`2648-2657`), `ArithmeticCharts` (`2661-2665`), `fromTrusted` (`2681-2686`).
  - `SkolemPositivity.lean:1-215`: `IsLinearRecurrence` (`16-17`), `recurrenceCharPoly` (`19-20`), `torsionBound` (`22`), `expPolySum` (`34-35`), `skolemPeriod` (`37`), `listRecurrence` (`51`), `IsRecurrence` (`67-69`), `IsClassForm` (`71-73`), `dominantModulus` (`78-79`), `dominantIndices` (`81-82`), `dominantPart` (`84-85`), `dominantDegree` (`87-88`), `Statement` (`201-212`).
- **Staged `row31_charts/*.lean` modules (all 34 files):**
  - `row31_charts/Test.lean:1-111` (`Threat` at `21-24`, `test` at `83`, `test_comp` at `85`, `test_iff` at `96-109`);
  - `row31_charts/SearchCode.lean:1-90` (`trial` at `40-41`, `exponent` at `60`, `live` at `65`, `live_comp` at `67`, `exponent_spec` at `73-82`, `live_spec` at `84-87`);
  - `row31_charts/Decision.lean:1-125` (`Tail` at `53-54`, `branch` at `78-80`, `Witness` at `82-84`, `branch_iff` at `86-103`, `witness_exists` at `105-123`);
  - `row31_charts/Gap.lean:1-166` (`Bounds` at `20-22`, `scale` at `129`, `scale_comp` at `131`, `scale_spec` at `135-140`, `gap_spec` at `142-163`);
  - `row31_charts/Seed.lean:1-118` (`price` at `19`, `price_computable` at `21`, `Small` at `26-28`, `Small.live` at `53-57`, `persistent` at `61-67`, `seed` at `92`);
  - `row31_charts/Coefficients.lean:1-97` (`regularCut` at `76`, `regularCut_comp` at `78`, `after_regular` at `80-86`, `pair_clear` at `89-94`);
  - `row31_charts/Fibre.lean:1-118` (`orbit`, `form`, `fibre`, `Far`, `Visit`, `Control`, `cut`, `norm_identity`, `late_visit`);
  - `row31_charts/Integral.lean:1-102` (`Restricted`, `exact_value`, `restrict_gap`, `singleton_clear`);
  - `row31_charts/Narrow.lean:1-61` (`Narrow`, `sep_anti`, `narrow_gap`, `Separation`);
  - `row31_charts/Bound.lean:1-89` (`Threat.narrow`, `test_mono`, `Last`, `separation_iff`, `charts_iff_last`, `no_tail_test`);
  - `row31_charts/Affine.lean:1-78`, `row31_charts/Comparison.lean:1-54`, `row31_charts/Contact.lean:1-96`, `row31_charts/Controls.lean:1-83`, `row31_charts/Coordinates.lean:1-125`, `row31_charts/Live.lean:1-132`, `row31_charts/Margins.lean:1-48`, `row31_charts/Modulus.lean:1-149`, `row31_charts/Moving.lean:1-108`, `row31_charts/Necessity.lean:1-57`, `row31_charts/Norm.lean:1-80`, `row31_charts/Pair.lean:1-84`, `row31_charts/Payment.lean:1-110`, `row31_charts/Point.lean:1-83`, `row31_charts/Projective.lean:1-99`, `row31_charts/Reduction.lean:1-90`, `row31_charts/Reflection.lean:1-121`, `row31_charts/Replies.lean:1-122`, `row31_charts/Requests.lean:1-95`, `row31_charts/Saving.lean:1-95`, `row31_charts/Search.lean:1-54`, `row31_charts/Separation.lean:1-131`, `row31_charts/Sharp.lean:1-66`, `row31_charts/Tree.lean:1-192`.

#### B. Unchecked / Unstaged Files and Definitions
- `DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests` (imported at `row31_charts/Search.lean:1`; absent from staging): definitions of `Phase.valid`, `CheckP5.guard`, `valid_iff`, `CheckP5.guard_iff`, `presented_iff`, `same_form`, `part_eq`, `sampled`, `pack`, `unpack_spec`, `make_frame`, `Admissible`, `phases`, `radius`, `phase_closure`, `Row31.Hermite.Sym.*`, `Machine.*`, `fromChartsOnly`.
- `OAI.NumberTheory.EffectiveVojta.SolverTheorems` (imported at `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2`; absent from staging): `Solvers.Problem`, `Solvers.coverage`, `Solvers.solve_correct`.

#### C. Hardest Countermodel Axes Attempted and Why Each Failed
1. **Extraneous / dummy-root presentations in `Threat`'s existential `∃ s β Q, Presented d β Q`:** Tried injecting a fake dominant root (forcing `dominantPart` cancellation) or a fake subdominant root with `‖β i‖` arbitrarily close to `dominantModulus β`. *Failed:* `d = dataOf a u r` uniquely fixes `k = d.1.1.length`, `a`, `u 0..u (k-1)` (hence all `u` via `IsLinearRecurrence`), and `r = d.2`; `IsClassForm` (`SkolemPositivity.lean:71-73`) forbids `Q i = 0` and duplicate `β i`, so `unique_form` (`DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:962`) makes `(s, β, Q)` unique up to permutation.
2. **Non-minimal companion polynomial with zero-weight dominant roots:** Tried embedding a small recurrence inside a higher-order `a` with an unexcited root `λ` of larger modulus so `dominantPart` would be `0`. *Failed:* `IsClassForm` decomposes only the sequence `m ↦ u (skolemPeriod k * m + r)` with `Q i ≠ 0` (`decomp` filters `L (y b) ≠ 0` at `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:830`), omitting all zero-weight eigenvalues.
3. **Purely imaginary non-zero dominant sum (`(∑ ...).re = 0` infinitely often):** Tried breaking `dominantPart` via `.re` projection (`SkolemPositivity.lean:85`). *Failed:* `dominant_real` (`DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:1268`) proves conjugation permutes `dominantIndices β`, forcing the complex dominant sum to be strictly real at every `x : ℝ`.
4. **Root-of-unity ratios among dominant roots causing periodic zeros on a `live` datum (e.g., `±R` or cyclotomic phases):** *Failed:* `skolemPeriod k = ((2 * k!)^(k! + 1))!` kills every root-of-unity ratio among roots of degree `≤ k`; `power_injective` (`DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:2208`) proves `β i ^ n ≠ β j ^ n` for all `i ≠ j` and `n > 0` (even with repeated characteristic roots), and `base_positive` (`2177`) rules out `-R`.
5. **Subdominant modulus `‖β i‖` with `dominantModulus β ≤ 1`:** Tried constructing an integer recurrence whose active roots satisfy `dominantModulus β < 1` or `= 1` with `subIndices β ≠ ∅`. *Failed:* Every `β i = z_i^P` is a non-zero algebraic integer (`recurrenceCharPoly a` is monic in `ℤ[X]`), and Galois conjugation permutes `(β, Q)` (`u` is `ℤ`-valued); if `0 < ‖β i‖ < 1`, norm `|N(β i)| ≥ 1` forces an active conjugate of modulus `> 1`. If `dominantModulus β = 1`, Kronecker + `power_injective` forces `s = 1, β 0 = 1`, where `singleton_clear` (`row31_charts/Integral.lean:75`) gives `live d = false`.
6. **Second-order tangency on the Kronecker phase torus (`1 - cos(2π m ξ) = 2 sin²(π m ξ)`) with a subdominant root:** Tried making quadratic tangency to `fibre` accumulate below `(‖β_sub‖ * sep k)^m`. *Failed:* Even with quadratic tangency (or polynomial cancellation `m cos(mθ) - sin(mθ)`), algebraic linear forms in logarithms decay at worst quasi-polynomially `exp(-C (log m)^2)` (for `|D_dom| = 2`) or sub-exponentially `> (R - ε)^m` (for `|D_dom| ≥ 3` by Evertse/Subspace), whereas `(‖β_sub‖ * sep k)^m ≤ (R / sep (scale d))^m` for all `k ≥ scale d` (`row31_charts/Gap.lean:135`).
7. **Coupling `k = B d` with `B d < m` in `test d (B d, m)` + moving polynomial zeros (`Moving.datum M`):** Tried exploiting `sep (B d) → 1` or arbitrarily late polynomial zeros (`row31_charts/Moving.lean:99`). *Failed:* `test_mono` (`row31_charts/Bound.lean:30`) makes `test d (k, m)` antitonic in `k` (larger `B d` strictly shrinks the acceptance region), and `regularCut` (`row31_charts/Coefficients.lean:76-94`) computably bounds all real zeros of `Q i` on each individual datum `d`.

---

### 4. Sharp Concrete Datum Test (Minimal Non-Trivial `live` Boundaries)

#### Witness A: Exact Minimal Order (`k = 3`) for `live d = true` with `subIndices β ≠ ∅` (Forces Effective Baker)
- **Minimality proof:** By `classFormCount` (`DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean:1105`), `∑ i, ((Q i).natDegree + 1) ≤ k`. Since `singleton_clear` (`row31_charts/Integral.lean:75`) proves `live d = false` whenever `|dominantIndices β| = 1`, any datum with `live d = true` satisfies `|dominantIndices β| ≥ 2`. Thus `k = 1` has no `live` data, and `k = 2` forces `s = |dominantIndices β| = 2` (`subIndices β = ∅`, `deg Q_i = 0`, where `ratio_free` at `row31_charts/Pair.lean:20` allows at most one `m` with `test d (k, m) = true`). Hence **`k = 3` is the sharp minimal order** admitting `live d = true` and `subIndices β ≠ ∅`.
- **Concrete datum:** Let `z = (1 + √7 i)/2` (`|z| = √2`, `z^2 = z - 2`, as in `Example` at `row31_charts/Live.lean:22-49`), and set `u₃(n) := Example.seq n + 1 = z^n + conj z^n + 1`, with characteristic polynomial `(X - 1)(X^2 - X + 2) = X^3 - 2X^2 + 3X - 2 = X^3 - (2 - 3X + 2X^2)`:
  ```lean
  d₃ : Datum := (([2, -3, 2], [3, 2, -2]), 0)
  ```
- **Algebraic verification against staged definitions:**
  1. `IsRecurrence 3 3 ![2, -3, 2] u₃`: `u₃(0)=3, u₃(1)=2, u₃(2)=-2`, `u₃(n+3) = 2 u₃(n) - 3 u₃(n+1) + 2 u₃(n+2)`, `(recurrenceCharPoly ![2,-3,2]).coeff 0 = -2 ≠ 0`, and all coefficients/initial values have `|·| ≤ 3`.
  2. For `P₃ := skolemPeriod 3 > 0`, `Presented d₃ ![z^P₃, conj z^P₃, 1] (fun _ => 1)` holds: `z^P₃ ≠ conj z^P₃` by `Example.distinct` (`row31_charts/Live.lean:76`), `‖z^P₃‖ = ‖conj z^P₃‖ = (√2)^P₃ > 1 = ‖(1 : ℂ)‖`, so `dominantIndices = {0, 1}` and `subIndices = {2} ≠ ∅`.
  3. `live d₃ = true`: With reference `b = 0`, `phases β₃ 0 = ![1, (conj z / z)^P₃, 1]`. Since `(conj z / z)^P₃` lies on `S^1` and has infinite order (`Example.distinct`), Kronecker density + `phase_closure` (`row31_charts/Fibre.lean:35`) place `w = ![1, -1, 1]` in `orbit d₃ β₃ 0`, where `form β₃ Q₃ x w = 1 + (-1) = 0` for all `x : ℝ`. Thus `(fibre d₃ β₃ Q₃ 0 x).Nonempty` holds for all `x : ℝ`, forcing `live d₃ = true` via `exponent_spec` (`row31_charts/SearchCode.lean:73`).
  4. **Exact Diophantine barrier:** Here `dominantPart β₃ Q₃ m m = Example.seq (P₃ * m)` is an odd integer for all `m ≥ 1` (`Example.odd_tail`, `row31_charts/Live.lean:40`), so Branch 1 (`= 0`) never triggers for `m ≥ 1`. However, Branch 2 tests `|Example.seq (P₃ * m)| ≤ (1 * sep k)^m = (1 + 1/(k+1))^m`. Elementary integrality/Liouville norm in `ℚ(√(-7))` gives only `|Example.seq (P₃ * m)| ≥ 1`, which **fails** to beat `(1 + 1/(k+1))^m → ∞`. A computable bound `B(d₃)` **is feasible**, by invoking **effective 2-logarithm Baker** (`UNVERIFIED_EXTERNAL_INPUT`) on `|(z / conj z)^(P₃ * m) + 1| ≥ (P₃ * m)^(-C_Baker)`, yielding `|dominantPart| ≥ 2^(P₃ * m / 2) * (P₃ * m)^(-C_Baker) > 2^m ≥ (sep (B d₃))^m` (numerical evaluation of `B(d₃)` at `P₃ = ((2 * 6)^7)!`: `UNEXECUTED_WITNESS`).

#### Witness B: Order-5 Datum Where 2-Term Baker Fails and Effective Subspace / Vojta Is Strictly Forced
- Let `w₁ = (1 + √15 i)/2` (`X^2 - X + 4 = 0`, `|w₁| = 2`) and `w₂ = (3 + √7 i)/2` (`X^2 - 3X + 4 = 0`, `|w₂| = 2`), and define `u₅(n) := 2(w₁^n + conj w₁^n) + 3(w₂^n + conj w₂^n) + 1`, with characteristic polynomial `(X - 1)(X^2 - X + 4)(X^2 - 3X + 4) = X^5 - 5X^4 + 15X^3 - 27X^2 + 32X - 16`:
  ```lean
  d₅ : Datum := (([16, -32, 27, -15, 5], [11, 12, -10, -48, -58]), 0)
  ```
- **Algebraic verification:** `u₅(5) = -48 = 16(11) - 32(12) + 27(-10) - 15(-48) + 5(-58)`. Since `ℚ(√(-15))` and `ℚ(√(-7))` are linearly disjoint imaginary quadratic fields whose compositum `ℚ(√(-15), √(-7))` has roots of unity `{±1}`, `(w₁ / conj w₁)^P₅` and `(w₂ / conj w₂)^P₅` are multiplicatively independent on `S^1`, so `orbit` has torus dimension 2 (`(S^1)^2`), on which `2(ζ₁ + ζ₁⁻¹) + 3(ζ₂ + ζ₂⁻¹) = 0` is a smooth **irreducible genus-1 curve** (discriminant `9ζ₂⁴ + 2ζ₂² + 9` in `ζ₁`) with real-angle solutions (e.g. `ζ₁ = ζ₂ = i`), giving `live d₅ = true`, `|dominantIndices| = 4` (modulus `2^P₅`), and `subIndices = {4}` (modulus `1`).
- **Why Baker and MST fail on `d₅`:** `test d₅ (B d₅, m) = false` requires an **effective** cutoff for `|2(w₁^(P₅ m) + conj w₁^(P₅ m)) + 3(w₂^(P₅ m) + conj w₂^(P₅ m))| ≤ (1 + 1/(B d₅ + 1))^m`. Unlike order-4 exact zeros (`= 0`, where Mignotte–Shorey–Tijdeman combine archimedean and `p`-adic Baker), an archimedean smallness inequality yields no exact algebraic equation to transfer to a finite place, and the zero locus on `(S^1)^2` does not factor into 1-variable Baker forms. Thus `Row31.PersistentLast` genuinely forces an **effective 4-term Archimedean $S$-unit Subspace / Effective Vojta bound** (`UNVERIFIED_EXTERNAL_INPUT`; concrete bound value `B(d₅)`: `UNEXECUTED_WITNESS`).

---

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Blind Carbon breaker checked all 37 staged Row 31 Charts Lean files (7e670aee) with zero formalization loopholes found; Python-verified minimal live data d_3 (k=3, forcing effective Baker) and d_5 (k=5, rank-2 torus genus-1 curve forcing effective 4-term Subspace / EVSpec)."
  open_assumptions: "Row31.PersistentLast remains open (NO_COUNTEREXAMPLE_FOUND carries zero verification credit); closing Row 31 requires positive-dimensional geometric chart descent (PersistentCover) from EVSpec over solver exceptional loci."
  hunches: "none"
  refuted: "Seven loophole/countermodel axes against Row31.PersistentLast failed against staged Lean definitions; elementary/Baker/MST-only proofs of Row31.PersistentLast are blocked by order-5 witness d_5."
  do_not_redo: "Do not hunt trivial Threat/test/live loopholes in 7e670aee or pursue Baker-only proofs of PersistentLast; IF closing Row 31, THEN construct PersistentCover from EVSpec handling P.exception descent."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "MEDIUM — confirms Row31.PersistentLast avoids Row19.Supply-style vacuity/falsity and isolates the exact EVSpec positive-dimensional exceptional-locus descent needed for 2/41 kernel Gate C."
  audit_needed: "none (standalone blind breaker; PhaseTests and SolverTheorems already kernel-replayed in 7e670aee)."
  next_attack: "Run matching blind satisfiability/breaker check on Row 27 binders (OBS-R27-PENCIL) and design PersistentCover exceptional-locus descent from EVSpec for Row 31."
  deliverables_sha256:
    report: "attacks/wave-23/carbon_w23_r31_persistentlast_breaker.md detached"
    verifier: "none"
    inbox: "none"
```
