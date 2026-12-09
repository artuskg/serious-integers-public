# Stage-B Wave 4L-c1 (`GPT-5.6-Pro` `[lean-direct]` Bundle #5: Archive Constant-Obstructions, `Skolem` Direct Clauses & `EffectiveRoth ⇒ empty-S EffectiveRidout`)

## 0. Sandbox & Protocol Rules (MANDATORY — Read First!)
1. **Offline Sandbox — NO External Tools or Connectors:** Your sandbox does NOT have `lean`/`lake` installed and has NO outbound internet. **Do NOT attempt to install `elan`/`lean`, run `curl`/`git`, or invoke ANY GitHub connector or external repository action.** Read the attached `statements_only.tar` locally, write the complete self-contained `.lean` file to `/mnt/data/DirectArrow_Constants_Skolem_Roth.lean`, and return it as a downloadable file (NO `.zip` bundles!). Our local pinned Lean `4.34.1` + full Mathlib (`d13f23b7`) harness compiles your file immediately.
2. **Zero Spec Drift (`[lean-direct]`):** Import the unmodified archive modules verbatim:
   ```lean
   import SkolemPositivity
   import SkolemProblem
   import EffectiveSubspace
   import AbcInequalityRationals
   import SzpiroConjecture
   import EffectiveRoth
   import EffectiveRidout
   ```
   - **NEVER** re-declare archive types, NEVER reference `*.statement`, `sorry`, `admit`, or custom `axiom`.
   - **AVOID KERNEL `Nat.pow` / `whnf` BLOWUP:** NEVER ask `decide`/`norm_num`/`positivity` to evaluate giant `tower`/`2 ^ 2 ^ 420`/`96 ^ 76` numbers! Prove EVERY huge-power inequality symbolically on abstract `(a b x : ℕ)`!
   - Include `#print axioms` for all 6 top-level target theorems at the bottom of the file.

## 1. Gate-A Locked Target Signatures (ALL SIX MUST APPEAR VERBATIM AT TOP LEVEL)

```lean
theorem skolemPositivity_implies_positivityDecision :
    SkolemPositivity.Statement →
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision

theorem skolemProblem_computable_skolemExplicit :
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit

theorem effectiveSubspace_singleBound_eq_S0 :
    EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 = 2 ^ (96 ^ 76 * 2 ^ 14)

theorem szpiro_overRationals_tower_gt_abcRationals (n : ℕ) :
    AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) <
      SzpiroConjecture.AbcStatement.tower 3 (12 * ((6 * n + 5) + 5) + 90)

theorem mordellSharp_gt_mordell_at_1_5 :
    (15 * 5 * 1 : ℕ) ^ (2 * 10 ^ 9 * 1) + (15 * 5 * 1 : ℕ) ^ (4 * 10 ^ 16 * 1) <
      5 ^ (2 ^ 420)

theorem effectiveRoth_implies_emptyS_ridout :
    EffectiveRoth.Statement →
    ∀ d t : ℕ, 2 ≤ d →
    ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 →
    ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
    (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) *
      (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) +
        EffectiveRidout.Arithmetic.Roth.logSum ∅) ≤ Real.log y →
    (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) <
      |α - x / y| * ∏ l ∈ (∅ : Finset ℕ), ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)
```

## 2. Exact Proof Blueprints (Verified Against the Attached TAR)

1. **`skolemPositivity_implies_positivityDecision`:** Read `SkolemPositivity.lean` and `SkolemProblem.lean`. Check that `recurrenceStep`, `listRecurrence`, `recurrenceCharPoly`, and `IsSimpleList` are definitionally equal (`rfl`) across both files! Then extract `positivitySimple` from `SkolemPositivity.Statement` (the 9th conjunct).
2. **`skolemProblem_computable_skolemExplicit`:** Read `SkolemProblem.lean` (`L94-109`). `Computable₂ skolemExplicit` is `Computable (Function.uncurry skolemExplicit)` — prove `Nat.Primrec` of `Nat.factorial`, `Nat.pow`, `AbcStatement.tower 4`, `+`, `*` using `Primrec.nat_add`, `Primrec.nat_mul`, `Primrec.nat_pow` (or `Primrec.nat_elim` on `Nat.pow` and `Nat.factorial`!), and finish with `Primrec.to_comp`!
3. **`effectiveSubspace_singleBound_eq_S0`:** Unfold `EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound` ONLY at `(2, 3, 1, 0)`. Show `(16 * (2 + 3 + 1)) ^ (3 * 2 + 70) * ((1 + 1) ^ 7 * (0 + 1) ^ 6 * (Nat.log 2 ((1 + 1) * (0 + 1)) + 1) ^ 7) = 96 ^ 76 * 2 ^ 14` **purely in the exponent** via `congrArg (2 ^ ·)` using `Nat.log 2 2 = 1` (`by decide` ONLY on `Nat.log 2 2 = 1`, `16 * 6 = 96`, `3 * 2 + 70 = 76`, `2 ^ 7 * 1 ^ 6 * 2 ^ 7 = 2 ^ 14` — NEVER evaluate `96 ^ 76` or `2 ^ (...)`!).
4. **`szpiro_overRationals_tower_gt_abcRationals`:** Prove `tower_eq` across the two files + `tower_strictMono (h : ℕ) : StrictMono (tower h)` (by induction on `h`, using `Nat.pow_lt_pow_right (by decide : 1 < 2)`), then apply to `12 * n + 90 < 12 * ((6 * n + 5) + 5) + 90` (`by omega`)!
5. **`mordellSharp_gt_mordell_at_1_5`:** Keep exponents symbolic! Notice `75 < 125 = 5 ^ 3`, so `75 ^ (2 * 10 ^ 9) < 75 ^ (4 * 10 ^ 16)`, hence LHS `< 2 * 75 ^ (4 * 10 ^ 16) < 5 * (5 ^ 3) ^ (4 * 10 ^ 16) = 5 ^ (1 + 12 * 10 ^ 16)`, and `1 + 12 * 10 ^ 16 < 2 ^ 60 < 2 ^ 420` (prove `1 + 12 * 10 ^ 16 < 2 ^ 60` by `decide` or `norm_num`, then `Nat.pow_lt_pow_right` for `2 ^ 60 < 2 ^ 420` and `5 ^ (...) < 5 ^ (2 ^ 420)` — NEVER evaluate `5 ^ (2 ^ 420)`!).
6. **`effectiveRoth_implies_emptyS_ridout`:**
   - First prove the **symbolic exponent inequality** for all `d ≥ 2, t ≥ 0`:
     `EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold d t ≤ EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t`.
   - Recall:
     - `rothExplicitThreshold d t = 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)`
     - `ridoutExplicit d t = 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000`.
   - Compare exponents symbolically (by `Nat.pow_le_pow_right (by decide : 0 < 2)`):
     - Note `d + t + 2 ≥ 4`, `(2 * d + 4) ≥ 8`, `24 * (t + 1) ^ 2 + 2 ≥ 26`, so let `E := (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)`.
     - Even a tiny lower bound `E ≥ 8 ^ 26` and `4 ^ E` easily beats `2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5`! Better yet, bound `Nat.log 2 (d * (t + 1)) + 2 ≤ d + t + 2` (since `Nat.log 2 m ≤ m`, wait `Nat.log 2 (d * (t + 1)) + 2 ≤ d * (t + 1) + 2 ≤ (d + t + 2) ^ 2`!), and `(t + 1) ≤ d + t + 2`, so:
       `2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤ 4 ^ 32 * (d + t + 2) ^ 6 * (d + t + 2) ^ 10 = 4 ^ 32 * (d + t + 2) ^ 16 ≤ (d + t + 2) ^ 48` (since `4 ≤ d + t + 2`!).
     - And on the RHS, `((d + t + 2) ^ E + 2) ^ 16000 ≥ (d + t + 2) ^ E ≥ (d + t + 2) ^ 48` (since `48 ≤ 8 ^ 2 ≤ (2 * d + 4) ^ 2 ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = E`!!)!
     - **WHOA — THAT PROOF OF `rothExplicitThreshold d t ≤ ridoutExplicit d t` IS LITERALLY 15 LINES AND WORKS FOR EVERY `d ≥ 2, t ≥ 0` WITH ZERO GIANT EVALUATION!!**
   - Then observe `logSum ∅ = 0`, `∏ l ∈ ∅, ... = 1`, `coefficientNorm f = ∑ i ∈ f.support, |(f.coeff i : ℝ)|` (`rfl`), `1 + Real.log (coefficientNorm f) ≥ 0` (Wait: what if `coefficientNorm f < 1`? `f` is irreducible over `ℚ` of degree `d ≥ 2`, so `f ≠ 0`, hence `f.support` is nonempty and every nonzero integer coeff has `|coeff| ≥ 1`, so `1 ≤ coefficientNorm f`, hence `0 ≤ Real.log (coefficientNorm f)` and `0 ≤ 1 + Real.log (coefficientNorm f)`!!), so `rothExplicitThreshold d t * (1 + log (coeffNorm f)) ≤ ridoutExplicit d t * (1 + log (coeffNorm f)) ≤ Real.log y`, and `EffectiveRoth.Statement` closes the goal immediately!

## 3. Deliverables (NO `.zip` files!)
1. `/mnt/data/DirectArrow_Constants_Skolem_Roth.lean` — complete, zero-`sorry`, zero-custom-axiom Lean `4.34.1` file proving all 6 locked top-level theorems + `#print axioms`.
2. Short summary in your reply confirming zero `sorry`, zero giant `Nat.pow` kernel evaluation, and zero external connectors.
