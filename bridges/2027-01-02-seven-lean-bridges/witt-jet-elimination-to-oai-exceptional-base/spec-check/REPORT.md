# Specification Audit Report — Claim C1 (`Frozen.Statement`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## 1. Executive Summary

`Frozen.Statement` in `Frozen.lean` (elaborated in `TYPES.txt`) says **exactly** what `CLAIM.md` says—no weaker and no narrower:

```lean
def Statement : Prop := (UnitElimination → DirectBound) ∧ DivisorBound
```

1. **Antecedent faithfulness & unconditional discharge (`UnitElimination`, `supply`, `boundT1`):** `Frozen.UnitElimination` matches Library 1's `@WittJet.jet_elimination` (`refs/JetElimination_Main.lean:377-405`, `TYPES.txt:15-31`) specialized to `ι = Unit` (`Fintype.card Unit = 1`, `N ↦ A`, `l ↦ i`, omitting the automatically synthesized `[Fintype Unit]` binder) with neither weakening nor strengthening. Moreover, `Frozen.supply : UnitElimination` (`Frozen.lean:26-31`) unconditionally discharges `UnitElimination` from `WittJet.jet_elimination`, so `Frozen.boundT1 : Statement → DirectBound` extracts `DirectBound` unconditionally without any vacuity loophole in the implication `UnitElimination → DirectBound`.
2. **Library 2 Witt definitions & generality over `K` (`DirectBound`, `DivisorBound`):** Both `DirectBound` and `DivisorBound` use Library 2's own `OAI.NumberTheory.ABC.Witt.{W, WP, wt, Deg, Low, shift}` (`refs/Witt_Vec.lean`, `refs/Witt_Weight.lean`, `refs/Witt_Defs.lean`) and quantify over all fields `{K : Type} [Field K] [CharP K p]` with **no** `[PerfectField K]`, `[PerfectRing K p]`, or `[Infinite K]` assumption.
3. **Consumer bridge (`Consumer`, `adapter`, `Consumer.lean`):** `Frozen.Consumer` (`Frozen.lean:60`, `TYPES.txt:159-160`) and the explicit domain of `ConsumerCheck.applyBound` (`Consumer.lean:6`) are literally the exact same constant `OAI.NumberTheory.ABC.Zero.BadBound` (`refs/Zero_Statement.lean:43-50`), proved from `Frozen.Statement` by `Frozen.adapter` (`Frozen.lean:66-74`) and feeding `OAI.NumberTheory.ABC.Vanishing.TargetLemma` (`refs/Vanishing_Target.lean:57-58`) via `OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad OAI.NumberTheory.ABC.Count.auxBound` (`refs/Count_Main.lean:105`).

---

## 2. Adversarial Attack Matrix

### 2.1 Casts (`ℕ → ℝ`, `Fin s`, `NNReal`)
- **`DirectBound` (`Frozen.lean:33-47`, `TYPES.txt:121-143`):**
  - `A = 0` branch: `Deg (wt p) 0 f` uses `(0 : ℝ)` and `Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f)` casts `p : ℕ` to `ℝ` prior to exponentiation `^ (s - 1 : ℕ)`.
  - `A > 0` branch: `Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f` elaborates to `(↑A * ↑p ^ (s - 1) : ℝ)` (`TYPES.txt:138`), matching `BadBound` (`TYPES.txt:8`). Cardinality and prime thresholds `3 * (s * A + 2) ^ (s + 1) < (8 * A) ^ (2 ^ s)`, `3 * (s * A + 2) ^ (s + 1) < p`, and `S.card ≤ 3 * (s * A + 2) ^ (s + 1)` are exact `ℕ` inequalities with no modular wraparound.
- **`DivisorBound` (`Frozen.lean:49-56`, `TYPES.txt:144-156`):**
  - `Deg (wt p) (↑(A * θ) : ℝ) f` casts the natural product `A * θ : ℕ` to `ℝ` (equal to `(A : ℝ) * (θ : ℝ)` by `Nat.cast_mul`), and `Low (wt p) (θ : ℝ) (shift z f)` casts `θ : ℕ` to `ℝ`.
- **`(z ()).slot 0`:** `W.slot : W p s K → Fin s → K` (`refs/Witt_Vec.lean:21-22`). Under `[NeZero s]`, the `OfNat (Fin s) 0` instance produces `⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩` (no wraparound `0 % s` ambiguity since `s ≥ 1`).
- **`UnitElimination` (`Frozen.lean:10-24`, `TYPES.txt:104-120`):**
  - `(θ : ℝ) * ((A : ℝ) * σ - ρ)` and `((WittJet.eliminationDegree 1 m A : ℝ) * σ - ρ) * (p : ℝ) ^ m` cast `ℕ` parameters to `ℝ` before multiplying/subtracting with `σ, ρ : ℝ`, matching `@WittJet.jet_elimination` (`TYPES.txt:29-31`) verbatim. `ℝ≥0` elaborates to `NNReal` in `Valuation S NNReal`.

### 2.2 Truncated Subtraction and Division
- **`s - 1` in `ℕ`:** Every occurrence of `s - 1` in `DirectBound` and `BadBound` is in scope of `[NeZero s]` (`s ≥ 1`), so `ℕ` subtraction `s - 1` is exact (`s - 1 ≥ 0`) and never truncates at `0`.
- **`m + 1 - 1` in `WittJet.firstCoordPow` (`TYPES.txt:273-275`):** `firstCoordPow n` unfolds to `(iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff`. Both `jet_elimination` and `UnitElimination` invoke `firstCoordPow (m + 1)`, where `(m + 1) - 1 = m` for all `m : ℕ` without truncation.
- **Real subtraction in `UnitElimination`:** `(A : ℝ) * σ - ρ` and `(eliminationDegree 1 m A : ℝ) * σ - ρ` use signed subtraction on `ℝ`, not truncated `ℕ` or `ℝ≥0` subtraction; `Valuation.ball K v c = {y : S | ↑(v y) ≤ Real.exp c}` (`TYPES.txt:299-305`) handles negative radii `c < 0` cleanly because `Real.exp c > 0`.
- **Division:** Neither `Frozen.lean` nor any unfolded definition in `TYPES.txt` contains truncated integer/natural division `/`.

### 2.3 Quantifier Order and Uniformity of Constants
- **`∃ S : Finset K` precedes `∀ z : Unit → W p s K`:** In `DirectBound` (`A > 0`), `DivisorBound`, and `BadBound`, a single finite set `S : Finset K` (allowed to depend on `f`, independent of `z`) simultaneously covers `(z ()).slot 0` for all shifts `z` satisfying `Low`.
- **Uniformity of thresholds and cardinality bounds:**
  - `DirectBound` (`A = 0`): holds for **all** primes `p` (threshold `0`), yielding the empty cover (`∀ z, ¬ Low ...`).
  - `DirectBound` (`A > 0`): prime threshold `3 * (s * A + 2) ^ (s + 1) < p` and cover bound `S.card ≤ 3 * (s * A + 2) ^ (s + 1)` depend **only** on `(s, A)`, quantified outside `{K : Type}` and `(f : WP Unit s K)`. Note `WittJet.eliminationDegree 1 (s - 1) A = (1 + 2) * ((1 * (s - 1) + 1) * A + 2) ^ (1 * (s - 1) + 2) = 3 * (s * A + 2) ^ (s + 1)`.
  - `DivisorBound`: prime threshold `(s * A + 2) ^ s < p` and cover bound `S.card ≤ (s * A + 2) ^ (s + 1)` depend **only** on `(s, A)`—uniform across all `θ > 0`, primes `p > (s * A + 2) ^ s`, fields `K` of characteristic `p`, and nonzero `f`.
  - Universal arithmetic separation (`A > 0`, `s ≥ 1`): `s * A + 2 ≤ (s + 2) * A` gives `3 * (s * A + 2)^(s + 1) ≤ 3 * (s + 2)^(s + 1) * A^(s + 1) < 8^(2^s) * A^(2^s) = (8 * A)^(2^s)` for all `s ≥ 1, A ≥ 1`, while at `A = 0`, `(8 * 0)^(2^s) = 0 < 3 * 2^(s + 1)` (explaining why `DirectBound` splits `A = 0` and `0 < A`).

### 2.4 Implicit Typeclass Assumptions and Universe Levels
- **`DirectBound` & `DivisorBound`:** Only `[NeZero s]`, `[Fact p.Prime]`, `[Field K]`, `[CharP K p]`. Zero perfection (`[PerfectField K]`, `[PerfectRing K p]`) or infinitude (`[Infinite K]`) assumptions on `K`. Mathematically, any field `K` of characteristic `p` embeds into `AlgebraicClosure K` (which is both infinite and perfect of characteristic `p`), allowing covers over `AlgebraicClosure K` to pull back to `K` without increasing cardinality.
- **`Consumer` (`BadBound`):** Assumes `[PerfectRing K p]` (`refs/Zero_Statement.lean:46`), so `DirectBound` is strictly more general on `K` and specializes immediately in `adapter` (`Frozen.lean:69`).
- **Universe levels:** `{K : Type}` and `(S : Type)` (`Type 0`) match `@WittJet.jet_elimination` (`refs/JetElimination_Main.lean:231,379`), `OAI.NumberTheory.ABC.Zero.BadBound` (`refs/Zero_Statement.lean:45`), and `Count.auxBound` (`refs/Count_Main.lean:39-40,111`).

### 2.5 Vacuous Hypotheses and Unfolded Definitions
- **Non-vacuity:**
  - `UnitElimination` in `UnitElimination → DirectBound` is **non-vacuous** and **true**: `Frozen.supply : UnitElimination` (`Frozen.lean:26-31`, `TYPES.txt:50`) proves it unconditionally from `WittJet.jet_elimination`, and `Frozen.boundT1` deduces `DirectBound` unconditionally from `Statement`.
  - Hypotheses of `DirectBound` and `DivisorBound` are simultaneously satisfiable (`Frozen.satisfier` constructs an unconditional witness at `s = 2, A = 1, p = 193, K = ZMod 193`; `Frozen.boundary` witnesses `s = 1, A = 0, p = 2, K = ZMod 2`).
- **Definition unfolding audit (`TYPES.txt:208-262`, `refs/Witt_*.lean`):**
  - `W p s R` (`refs/Witt_Vec.lean:21-48`): structure wrapping `slot : Fin s → R`, whose `CommRing` instance `setup.val` transfers `CommRing` along `mathEquiv : W p s R ≃ TruncatedWittVector p s R`. Addition in `shift z = waeval (fun i => W.map C (z i) + wx i)` is therefore **genuine `p`-typical truncated Witt vector addition** (with carry polynomials), not naive slotwise addition.
  - `WP σ s R = MvPolynomial (σ × Fin s) R` (`refs/Witt_Defs.lean:27-28`); `wt p (i, j) = (p : ℝ) ^ j.val` (`refs/Witt_Defs.lean:33`).
  - `OnSupp P f = ∀ m ∈ f.support, P m` (`refs/Witt_Weight.lean:21-22`); `Deg w d f` bounds `Finsupp.weight w m ≤ d` on `f.support`, and `Low w d g` bounds `d ≤ Finsupp.weight w m` on `g.support`. In particular, if `shift z f = 0` (exact Witt root), `(0 : WP Unit s K).support = ∅`, so `Low` holds vacuously on `support` and `(z ()).slot 0` is properly forced into `S`; meanwhile `f = 0` is explicitly excluded by `f ≠ 0`.

---

## 3. Packet-Specific Reference Verification (`Consumer.lean` & `refs/*.lean`)

- **(a) `Frozen.UnitElimination` vs `refs/JetElimination_Main.lean` (`WittJet.jet_elimination`):**
   Automated token comparison in `verify_spec.py` (`check_static_packet`) confirms that specializing `@WittJet.jet_elimination` (`TYPES.txt:15-31`, `refs/JetElimination_Main.lean:377-405`) to `ι = Unit`—replacing `Fintype.card ι` by `1` (`Fintype.card_unit`), dropping the synthesized `[Fintype Unit]` instance binder, and alpha-renaming `N ↦ A`, `l ↦ i`—yields `Frozen.UnitElimination` (`TYPES.txt:104-120`) verbatim, with zero weakening of hypotheses or conclusion.
- **(b) `Frozen.DirectBound` & `Frozen.DivisorBound` vs `refs/Witt_*.lean`:**
  Both propositions elaborate directly to `OAI.NumberTheory.ABC.Witt.{W, WP, wt, Deg, Low, shift}` from the four-module closure (`Witt_Vec.lean`, `Witt_Weight.lean`, `Witt_Defs.lean`, `Zero_Statement.lean`) and impose only `[Field K] [CharP K p]` on `K` (no `[PerfectField K]`, `[PerfectRing K p]`, or `[Infinite K]`).
- **(c) `Frozen.Consumer` & `Consumer.lean` end-to-end chain:**
  - `Frozen.Consumer` is defined as `OAI.NumberTheory.ABC.Zero.BadBound` (`Frozen.lean:60`, `TYPES.txt:159-160`), and `Frozen.adapter : Statement → Consumer` (`Frozen.lean:66-74`) plus `Frozen.badBound : Statement → OAI.NumberTheory.ABC.Zero.BadBound` (`Frozen.lean:76`) prove it from `Frozen.Statement`.
  - In `Consumer.lean:6-8`, `ConsumerCheck.applyBound` takes `(bad : OAI.NumberTheory.ABC.Zero.BadBound)`—literally the **exact same constant** from `refs/Zero_Statement.lean:43-50`—and proves `OAI.NumberTheory.ABC.Vanishing.TargetLemma` via `OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad OAI.NumberTheory.ABC.Count.auxBound bad`, matching `refs/Vanishing_Target.lean:57-58` and `refs/Count_Main.lean:105`.

---

## 4. Control Cases and Independent Test Instances (`verify_spec.py`)

All cases below were independently executed and verified in `verify_spec.py` (output in `verify_spec.log`):

1. **Given Satisfier (`s = 2, A = 1, p = 193, K = ZMod 193`, `Frozen.satisfier` / `Frozen.testCover`):**
   - Thresholds: `3 * (2 * 1 + 2)^3 = 192 < 193` (`DirectBound`), `(2 * 1 + 2)^2 = 16 < 193` (`DivisorBound` at `θ = 193`), and `192 < 8^4 = 4096` (`BadBound`).
   - With `point = (1, 1)` (`-point = (192, 192)`) and `topSlot = X_1`, `good = shift (-point) X_1` has `194` nonzero monomials (`X_1`, `-1`, and `X_0^1 … X_0^{192}`), all of `wt 193`-weight `≤ 193`.
   - At `z = point`, `shift point good = X_1` has exact weight `193` (`Low 193` holds, `Low 194` fails). Across all `(z_0, z_1) ∈ W 193 2 (ZMod 193)`, whenever `z_0 ≠ 1` the `X_0^{192}` carry term (weight `192 < 193`) has coefficient `-(z_0 - 1) ≠ 0`, and at `z_0 = 1` the constant term is `z_1 - 1`, so `z = (1, 1)` is the **unique** qualifying shift. Minimal base cover: `S = {1}` (`|S| = 1 ≤ 64 ≤ 192`).
   - *Counterfactual unfolding check:* Replacing `W` addition with naive slotwise addition makes `good_fake = X_1 - 1`, for which `(z_0, 1)` satisfies `Low 193` for **all `193`** elements `z_0 ∈ ZMod 193`, violating both `|S| ≤ 192` and `|S| ≤ 64`. Thus genuine Witt addition in `W` is essential.

2. **Given Excluded Case (`s = 2, A = 1, p = 193`, `Frozen.overweight` / `Frozen.excluded`):**
   - `overJet = X_0 * X_1` (weight `1 + 193 = 194`) shifted by `-point` gives `bad ≠ 0` with `shift point bad = X_0 * X_1` (`Low 193` holds) and `Deg (wt 193) 194 bad`, but `¬ Deg (wt 193) 193 bad` (`¬ Hyp bad`).
   - *Load-bearing counterexample:* Dropping `Deg (wt 193) 193` allows `f_over = X_0^{193^2} - X_0^{193} ≠ 0` (weight `37249`), for which `shift (z_0, 0) f_over = X_0^{193^2} - X_0^{193}` satisfies `Low 193` for **all `193`** bases `z_0 ∈ ZMod 193` (`|S| = 193 > 192 > 64`).

3. **Given Boundary Case (`s = 1, A = 0, p = 2, K = ZMod 2`, `Frozen.boundary`):**
   - `f = 1 ≠ 0` satisfies `Deg (wt 2) 0 1`. For every `z ∈ W 2 1 (ZMod 2)`, `shift z 1 = 1` has weight `0 < 1 = 2^(1 - 1)`, so no shift satisfies `Low (wt 2) 1`, admitting `S = ∅` with `|S| = 0 ≤ (8 * 0)^(2^1) = 0`.

4. **Independent Custom Instances (`verify_spec.py`, Instances 4a–4c):**
   - **Instance 4a (Multi-root Witt product in `DivisorBound`-only prime window, exhaustive):** `s = 2, A = 2, θ = 37, p = 37, K = ZMod 37`, where `(s * A + 2)^s = 36 < 37 ≤ 648 = 3 * (s * A + 2)^(s + 1)`. For `z_a = (2, 5)`, `z_b = (7, 11)`, and `f = (shift (-z_a) X_1) * (shift (-z_b) X_1)`, `f ≠ 0` has exact `wt 37`-degree `74 = 2 * 37`. Exhaustive evaluation over all `37^2 = 1,369` Witt shifts `z ∈ W 37 2 (ZMod 37)` finds exact qualifying shifts `{(2, 5), (7, 11)}`, yielding minimal base cover `S = {2, 7}` (`|S| = 2 ≤ 6^3 = 216`).
   - **Instance 4b (Multi-root Witt product in joint `DirectBound` + `DivisorBound` regime):** Same two-jet product at `s = 2, A = 2, p = 653` (first prime `> 648`), `K = ZMod 653` (`wt 653`-degree `1306 = 2 * 653`). Both `(2, 5)` and `(7, 11)` satisfy `Low 653`, while for every `z_0 ∉ {2, 7}` each factor on `X_1 = 0` has `X_0^1`-coefficient `-(z_0 - a_i)^{652} = -1 ≠ 0` (so `ord_{X_0} ≤ 1` per factor, `≤ 2 < 653` for the product), giving exact minimal base cover `S = {2, 7}` (`|S| = 2 ≤ 216 ≤ 648 < 65536`).
   - **Instance 4c (Arbitrary `θ ≠ p^(s-1)` & imperfect field `K`):** At `s = 2, A = 1, θ = 7, p = 19` (`16 < 19`), exhaustive test of all `361` shifts on `f = (X_0 - 3)^7` (`Deg 7`) yields `S = {3}` (`|S| = 1 ≤ 64`). Over the imperfect, infinite function field `K = 𝔽_{43}(t)` at `s = 1, A = 1, p = 43 > 27`, `f = X_0 - t` (`Deg 1`) has unique qualifying shift `z_0 = t ∉ K^{43}`, covered by `S = {t}` (`|S| = 1 ≤ 9 ≤ 27`).
