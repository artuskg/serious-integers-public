# Wave 6 Formalization Batch `W6-L5` (`6 Pro`) — Direct Lean `4.34.1` Closure of Fable's Remaining Archive Arrows (`SkolemProblem` 3-of-7, `TorsionConjecture`, `LangSilverman`, `ShafarevichVarieties`, `ErdosSzemeredi`)

## Objective (Zero Proxy Structs — Direct Unmodified Archive Binding!)
Offload a major, self-contained **Lean `4.34.1` (`Mathlib v4.34.1`)** formalization directly against **five unmodified archive files** from the attached `statements_only.tar` (`SkolemProblem.lean`, `TorsionConjecture.lean`, `LangSilvermanConjecture.lean`, `ShafarevichVarieties.lean`, `ErdosSzemeredi.lean`). Every single exported theorem must bind strictly to the literal unmodified definitions in `statements_only/` — **ZERO uncoupled abstract proxy structs**!

In our just-completed 15-file audit (`DirectArrow_Fable_RemainingArchive.lean`, `54` public `[lean-direct]` theorems), four additional exact archive arrows were proved on paper (Section 6 of the audit) and one guard-necessity theorem was verified in a companion audit — **formalize ALL FIVE cleanly in ONE single Lean `4.34.1` file**!

## Strict Execution & Offline Sandbox Rules (Mandatory)
1. **Offline Sandbox Mode:** Your sandbox has Python/SymPy/mpmath, **NO `lean`/`lake` binary**, and **NO internet access**. Do NOT attempt external downloads, connectors, or `.zip` archives.
2. **Lean `4.34.1` + Mathlib `v4.34.1` Discipline:**
   - Use `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, `set_option maxHeartbeats 1600000` (NEVER `maxHeartbeats 0`).
   - **ZERO `sorry`**, **ZERO `admit`**, **ZERO custom `axiom`**, **ZERO `native_decide`**, **ZERO references to `*.statement` placeholders**, and **ZERO linter warnings** (no unused variables, no unused `simp` args, no deprecated names).
   - Inspect the **EXACT** source of `SkolemProblem.lean`, `TorsionConjecture.lean`, `LangSilvermanConjecture.lean`, `ShafarevichVarieties.lean`, and `ErdosSzemeredi.lean` inside `/mnt/data/statements_only.tar` before writing a single line of Lean so every namespace, definition, binder, and type matches character-for-character!
3. **Mandatory Delivery Format:** Print the **ENTIRE** Lean file `DirectArrow_RemainingArrows_Skolem_Torsion_Lang_Shaf_ES.lean` verbatim inside **ONE single ```` ```lean ```` fenced code block** in your response. Immediately after the Lean block, include a concise checklist of any Mathlib `v4.34.1` lemma names you are uncertain about so our local host compiler loop can compile and `leanchecker -v`-verify it in one fast pass.

## Exact Formalization Targets (Formalize ALL FIVE Modules Directly Against Unmodified `statements_only/`!)

### Target 1 — `SkolemProblem.lean`: Full `3-of-7` Collapse of `SkolemProblem.Statement`
Inspect `SkolemProblem.lean` (`L1–L183`) in `/mnt/data/statements_only.tar`:
- Recall `SkolemProblem.Statement` is a `7`-conjunct conjunction:
  1. `SkolemDecidable`
  2. `SkolemZeroSet`
  3. `skolemBound_explicit` (`SkolemBound skolemExplicit`)
  4. `computable_skolemExplicit` (`Computable₂ skolemExplicit`)
  5. `skolemZerosPeriodic_explicit` (`SkolemZerosPeriodic skolemPeriod skolemExplicit`)
  6. `positivityDecision` (existence of computable decider / sign threshold)
  7. explicit sign/positivity tower conjunct(s) using `signsExplicit` (`PositivityThresholdWith signsExplicit` / `PositivityFiniteWith signsExplicit` — inspect exact `Statement` definition in `SkolemProblem.lean`!).
- **Prove directly in Lean `4.34.1`:**
  1. `computable_skolemExplicit_unconditional : SkolemProblem.computable_skolemExplicit` (unconditionally proved in Lean using Mathlib's `Computable` / `Primrec` API on `tower` and `skolemExplicit` — NO archive hypothesis!);
  2. `skolemZeroSet_of_periodic_explicit`: `SkolemProblem.skolemZerosPeriodic_explicit → SkolemProblem.SkolemZeroSet` (using `Computable` / `Primrec` on `skolemPeriod` and `skolemExplicit` to construct the explicit computable `List ℤ × List ℤ → ℕ × List ℕ × List ℕ` witness!);
  3. `skolemDecidable_of_zeroSet`: `SkolemProblem.SkolemZeroSet → SkolemProblem.SkolemDecidable`;
  4. `positivityDecision_of_explicit`: derive `SkolemProblem.positivityDecision` from the explicit `signsExplicit` tower conjunct(s) via `Computable` on `signsExplicit`!
  5. **Locked Main Export (`3-of-7` Equivalence):**
     Prove `SkolemProblem.Statement ↔ (SkolemProblem.skolemBound_explicit ∧ SkolemProblem.skolemZerosPeriodic_explicit ∧ <exact explicit signsExplicit conjunct(s) from Statement>)` (confirming exact minimal core size `3` — or `2` if `skolemBound_explicit` also follows from `skolemZerosPeriodic_explicit`! Check carefully whether `skolemBound_explicit` follows from `skolemZerosPeriodic_explicit` — if YES, prove the even sharper `2-of-7` collapse!).

### Target 2 — `TorsionConjecture.lean`: Second Clause of `TorsionCM` from First (and Unconditional `CMFieldProperties`)
Inspect `TorsionConjecture.lean` (`L1–L90`) in `/mnt/data/statements_only.tar`:
1. Inspect the exact definition of `TorsionCM` (`L70–L72`) and `Torsion` (`L82–L83`).
2. Prove directly against unmodified `TorsionConjecture.lean`:
   - The second clause of `TorsionCM` follows unconditionally from the first clause of `TorsionCM` (with zero extra hypotheses!);
   - State and prove the cleanest minimal equivalence `TorsionConjecture.Statement ↔ <strictly reduced Torsion without redundant CMFieldProperties and without redundant second TorsionCM clause>`.

### Target 3 — `LangSilvermanConjecture.lean`: `OverGround` Clause (iii) from Clause (ii) + `HeightGap`
Inspect `LangSilvermanConjecture.lean` (`L350–L381`) in `/mnt/data/statements_only.tar`:
1. Inspect the exact three clauses of `OverGround` (`L370–L372`), `HeightGap` (`L357–L359`), and `LangSilverman` (`L355`).
2. Recall Fable's proof: clause (i) follows from clause (ii), AND **clause (iii) follows from clause (ii) + `HeightGap`** via Minkowski's second theorem (or successive-minima lattice volume / pigeonhole counting in `ℝ^r` giving the exact factor `(B * r) ^ r`!).
3. Prove cleanly in Lean `4.34.1` directly against unmodified `LangSilvermanConjecture.lean`:
   - Both `overGround_clause1_of_clause2` AND `overGround_clause3_of_clause2_and_heightGap` (using Mathlib's `MeasureTheory` / `Module.Free` / `ZSpan` / `Blichfeldt` / `Minkowski` — or if `LangSilvermanConjecture.lean`'s exact definition uses finite-rank free abelian groups + quadratic height form, prove the exact Minkowski/lattice-packing counting inequality cleanly on `ℤ^r` / quadratic form and apply it directly to `OverGround`!).

### Target 4 — `ShafarevichVarieties.lean`: Direct Arrow `Szpiro → Count`
Inspect `ShafarevichVarieties.lean` (`L1–L245`) in `/mnt/data/statements_only.tar`:
1. Inspect the exact definitions of `Szpiro` (`L49–L52`) and `Count` (`L54–L57`) and how `ShafarevichVarieties.Statement` combines `Szpiro`, `Count`, and `General`.
2. Prove directly against unmodified `ShafarevichVarieties.lean`:
   ```lean
   theorem shafarevich_count_of_szpiro :
       ShafarevichVarieties.<exact Szpiro> → ShafarevichVarieties.<exact Count>
   ```
   (Verify every exact height/Northcott/counting step needed on the archive's literal definitions — e.g., finiteness of bounded-height integer/number-field tuples `{x | height x ≤ B}` via `Set.Finite` / `Finset` bounding!).

### Target 5 — `ErdosSzemeredi.lean`: Exact Necessity of `0 ∉ C` Guard & Concrete Witness Pair
Inspect `ErdosSzemeredi.lean` (`L1–L65`) in `/mnt/data/statements_only.tar`:
1. Prove **unconditionally (no archive hypotheses!)** that dropping the archive guard `0 ∉ C` makes the weakened-input assertion of `SumProductWith` **FALSE** at `n = 1`, for every admissible `N ≥ 1`: take `F = ℚ`, `C = {0}`, `A = B = Finset.Icc (1 : ℚ) N` (verify `(A + B).card = 2 * N - 1` and `(A * C).card = 1`, violating both strict lower bounds whenever `N ≥ 4`!).
2. Prove **positively** (with `F = ℚ`, `P = C = {1, 2}`) that `0 ∉ C`, `(P + P).card = 3`, `(C * C).card = 3`, and the archive's `ThreeSets` doubling premises are genuinely satisfiable (non-vacuity witness!).

End the Lean file with `#print axioms` on EVERY major theorem!
