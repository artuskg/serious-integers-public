# Stage-B Wave 10 Campaign W10-07 (`6 Pro`, Live Lean `4.34.1`): Major Graph Collapse `SkolemPositivity.lean` → `SkolemProblem.lean` — the Three Explicit Clauses in Computable-Threshold Form and the Exact Two-Domination Residue of the Full-File Arrow

## 0. Custody, Environment & Strict Delivery Contract
- Attached archive: `statements_only.tar` (41 unmodified Lean `4.34.1` files; expected SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
- **Verify the TAR SHA-256 first**, extract read-only, and keep all 41 extracted `.lean` files byte-for-byte unchanged throughout. Read `SkolemPositivity.lean` (215 lines) and `SkolemProblem.lean` (183 lines) completely before writing anything.
- **No external network / tool bans:** NEVER run `lake`, `elan`, or `curl`; NEVER invoke any external repo connector; NEVER deliver `.zip` bundles. Call the local `lean` executable directly.
- **Live Lean `4.34.1` compilation:** Use the local pinned Lean `4.34.1` + Mathlib `v4.34.1` (`d13f23b7`) environment in your sandbox to compile your module against unmodified `SkolemPositivity.lean` and `SkolemProblem.lean` with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom`**, and every heartbeat setting positive with **`maxHeartbeats ≤ 1600000`** (never `maxHeartbeats 0`).
- **Imports:** exactly `Mathlib`, `SkolemPositivity`, `SkolemProblem`. Earlier campaign modules are unavailable; every helper must come from these imports or from your single file.
- **Gate-A v3 concrete-type contract:** the signatures in §1.2 are locked character for character: fully qualified archive names, no local copy of an archive predicate, no added hypothesis, no weakened conclusion. The only conjectural input is a hypothesis of the stated archive type. Every exported theorem may depend ONLY on subsets of `{propext, Classical.choice, Quot.sound}` and NEVER on `SkolemPositivity.statement` or `SkolemProblem.statement`.
- **Pure-Mathematical Filter Rule:** Only compiled proofs, exact counterexamples and proved obstructions count. Never argue from human engineering timelines or library availability.
- **Single-fence inline delivery (MANDATORY):** End your reply with **EXACTLY ONE** closed ```` ```lean ```` code block containing the complete, self-contained Lean file `DirectArrow_W10_SkolemPositivity_SkolemProblem.lean`, including `#print axioms` for every locked theorem you export. No other Lean fence may appear in your reply.

---

## 1. Exact Mission & Locked `[lean-direct]` Target Signatures

### 1.1 Pre-flight verdict on the full-file arrow, clause by clause
`SkolemProblem.Statement` (`SkolemProblem.lean` line 172) is a conjunction of seven clauses; `SkolemPositivity.Statement` (`SkolemPositivity.lean` line 201) of ten. Every row was checked by a kernel-verified reference proof before this prompt was written.

| # | clause of `SkolemProblem.Statement` | line in `SkolemProblem.lean` | what `h : SkolemPositivity.Statement` gives |
|---|---|---|---|
| 1 | `SkolemDecidable` | 33 | the clause itself (B1) |
| 2 | `SkolemZeroSet` | 35 | the clause itself (B1) |
| 3 | `skolemBound_explicit` | 102 | `∃ B, Computable₂ B ∧ SkolemBound B` (A1) |
| 4 | `computable_skolemExplicit` | 108 | the clause itself, with no hypothesis at all (B1) |
| 5 | `positivityDecision` | 156 | the clause itself: it is clause 9 of the hypothesis, `positivitySimple` (`SkolemPositivity.lean` line 189), up to unfolding (A1) |
| 6 | `skolemZerosPeriodic_explicit` | 114 | `∃ B, Computable₂ B ∧ SkolemZerosPeriodic skolemPeriod B` (A1) |
| 7 | `positivity_explicit` | 168 | `∃ N, Computable₂ N ∧ PositivityThresholdWith N ∧ PositivityFiniteWith N` (A1) |

**Why the unconditional full-file arrow does not close (quantifier barrier, not a constants error).** `SignThresholdEffective` and `ClassDichotomyEffective` (`SkolemPositivity.lean` lines 131 and 142) assert only `∃ N, Computable₂ N ∧ …`, while `SkolemProblem.Statement` fixes the functions `skolemExplicit` and `signsExplicit` (`SkolemProblem.lean` lines 94 and 166). The hypothesis gives no bound on its witnesses, so clauses 3, 6 and 7 are reachable in explicit form only through two numerical dominations. Theorem A2 states that residue exactly. This is a no-route verdict for the unconditional arrow, not a refutation. In the reverse direction `SkolemProblem.Statement` yields clauses 9 and 10 of `SkolemPositivity.Statement` (B3).

### 1.2 Locked signatures
**Priority A (MANDATORY) — both theorems.**
```lean
theorem skolemPositivity_implies_computable_thresholds (h : SkolemPositivity.Statement) :
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N)

theorem skolemPositivity_explicit_of_dominations
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit
```
The campaign corpus already holds a kernel-verified proof of `SkolemProblem.Statement ↔ skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`; A2 therefore is the full-file arrow modulo `h1` and `h2`.

**Priority B (STRETCH, in this order).**
```lean
-- B1: all seven clauses, the three explicit ones in computable-threshold form
theorem skolemPositivity_implies_skolemProblem_computable (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable ∧
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N)

-- B2: A2 with the packaging re-proved inside your file
theorem skolemPositivity_implies_skolemProblem_of_dominations
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Statement

-- B3: the reverse arrow
theorem skolemProblem_implies_positivitySimple_and_ultimate (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple ∧
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple
```

**Honest fallback.** If Priority A does not close, deliver the largest compiled subset of the intermediate statements of §2.3 with zero `sorry`, and say exactly which named endpoints compiled. Never weaken a locked signature to make it compile.

---

## 2. Pre-Flight Verified Architecture / Roadmap
Every statement in this section compiled in the pre-flight reference (Lean `4.34.1`, Mathlib `v4.34.1`, kernel replay, axioms `propext`, `Classical.choice`, `Quot.sound` only). The reference for Priority A is the seed of §3 (377 lines) plus 306 further lines and needs no primitive recursion on lists. The complete reference for A and B is 1,595 lines.

### 2.1 Two copies of every definition
Both files define their own vocabulary: `SkolemPositivity.Arithmetic.Roth.Subspace.{IsLinearRecurrence, recurrenceCharPoly, torsionBound, skolemPeriod, recurrenceStep, listRecurrence, IsSimpleList}` and the same names under `SkolemProblem.Arithmetic.Roth.Subspace`. The bodies agree, so the copies are definitionally equal but syntactically different. Verified behaviour:
- `rfl`, `exact`, `refine` and `le_refl _` accept one copy for the other.
- `rw`, `simp` and `omega` do **not** identify them (`omega` treats the two periods as different atoms). Before arithmetic, name the period once: `generalize hL : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k = L at *`.
- A hypothesis whose type is an applied `fun` must be restated in beta-reduced form (`have hm : … ≤ m := hm0`) before `omega`.
- Give existential witnesses explicitly (`⟨fun k H => …, …⟩`); an anonymous `_` is unified against the wrong term.

### 2.2 What the seed already proves (do not re-derive)
- `skolemPeriod_primrec`, `skolemPeriod_computable`, `skolemPeriod_pos`, `skolemPeriod_dvd_succ`, `torsionBound_mono`.
- `recStep_iterate_apply`, `recSeq_initial`, `recSeq_isLinear`: for `0 < N` the sequence `recSeq N c u0` is a linear recurrence for the reversed coefficients `fun i => c (Fin.rev i)` with initial values `u0`. For `N = 0` it is identically `0` (`simp only [recSeq, hN, dite_false]`).
- `charPoly_coeff_zero_zero`, `charPoly_coeff_zero_succ`: the constant coefficient of `recurrenceCharPoly a` is `1` for order `0` and `-(a 0)` otherwise.
- `thr`, `thr_zero`, `thr_succ`, `thr_computable`, `index_bound_le_thr`: with `P = skolemPeriod`, `thr Nf 0 H = P 0 * (Nf 0 H + 1)` and `thr Nf (k+1) H = P (k+1) * (Nf (k+1) H + 1) + thr Nf k H + 1`.
- `zerosPeriodic_nondeg`, `zerosPeriodic_exists_index`, `zerosPeriodic_mono`: for every integer linear recurrence of order `k` and height `H` (no condition on the constant coefficient) there is `j ≤ k` such that the zeros are periodic with period `skolemPeriod k` beyond `P j * (Nf j H + 1) + (k - j)`. The induction lowers the order by one and shifts the sequence when `a 0 = 0`.
- `zerosPeriodicFrom_finite_test`, and the list lemmas `recurrenceStep_length`, `recurrenceStep_iterate_length`, `listRecurrence_initial`, `listRecurrence_at_length`, `listRecurrence_nil`, `dot_as_fin_sum`, `listRecurrence_isLinear`.

### 2.3 Priority A: intermediate statements and route
Written inside `namespace W10Skolem` with `open SkolemProblem.Arithmetic.Roth.Subspace`; the last two additionally under `open SkolemPositivity.Arithmetic.Roth.Positivity in`.
```lean
theorem zerosPeriodic_general {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ),
      IsLinearRecurrence a u → (∀ i, |a i| ≤ (H : ℤ)) → (∀ i < k, |u i| ≤ (H : ℤ)) →
      ZerosPeriodicFrom u (skolemPeriod k) (thr Nf k H)

theorem linear_unique {k : ℕ} (a : Fin k → ℤ) (u v : ℕ → ℤ)
    (hu : IsLinearRecurrence a u) (hv : IsLinearRecurrence a v)
    (h0 : ∀ i < k, u i = v i) : ∀ m, u m = v m

theorem listRecurrence_ofFn {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hu : IsLinearRecurrence a u) :
    listRecurrence (List.ofFn a) (List.ofFn fun i : Fin k => u i) = u

theorem stable_or_osc_of_dominantDegree_zero {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ)
    (hd : dominantDegree β Q = 0) : IsStableClass β Q ∨ IsOscillatingClass β Q

theorem positivity_core (hE : ClassFormExists) {N0 N1 : ℕ → ℕ → ℕ}
    (hdich : ClassDichotomyWith (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) N0 N1)
    (hdom : simpleListDominant) :
    PositivityThresholdWith (fun k H =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1)) ∧
      PositivityFiniteWith (fun k H =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1))
```
1. **Periodicity.** `zerosPeriodic_general` is `zerosPeriodic_exists_index`, `index_bound_le_thr` and `zerosPeriodic_mono`.
2. **Clauses 6 and 3 in threshold form.** From `h` take `hE : ClassFormExists` (clause 1) and `⟨Nf, hNf, hS⟩` (clause 3). `B = thr Nf` gives `SkolemZerosPeriodic skolemPeriod B`: for `0 < N` apply step 1 to `fun i => c (Fin.rev i)` and `recSeq N c u0`; for `N = 0` the sequence is zero. Computability is `thr_computable skolemPeriod_computable hNf`. Then `fun N M => thr Nf N M + skolemPeriod N` is a `SkolemBound` by `zerosPeriodicFrom_finite_test`, computable by `Primrec.nat_add.to_comp`.
3. **List bridge.** `linear_unique` is strong induction. `listRecurrence_ofFn` combines `listRecurrence_isLinear`, `listRecurrence_initial` and `linear_unique`; the transport along `List.length_ofFn` needs two small cast lemmas (for `IsLinearRecurrence` and for `recurrenceCharPoly`), each proved by `subst` on the length equation followed by `funext`.
4. **Degree zero.** If `dominantDegree β Q = 0`, every dominant `Q i` is a constant (`Finset.le_sup`, `Polynomial.eq_C_of_natDegree_eq_zero`), so `dominantPart β Q x m = dominantLead β Q m` for every `x`; split on `∃ m, dominantLead β Q m < 0` (read `SkolemPositivity.lean` lines 84–99).
5. **Positivity core.** For `IsSimpleRecurrence k H a u` build `IsSimpleList (List.ofFn a) (List.ofFn fun i : Fin k => u i)`, apply `simpleListDominant` (clause 8) and transport back with `listRecurrence_ofFn` and `List.length_ofFn`: every non-empty class form of `u` has `dominantDegree β Q = 0`. Step 4 and the dichotomy (clause 4, first component, thresholds `N0`, `N1`) give, for `L = skolemPeriod k` and each residue `r = m % L`: either `0 ≤ u (L * j + r)` for all `j ≥ N0 k H`, or a negative value at some `j ≤ N1 k H` together with negative values at arbitrarily large `j`. A class form with `s = 0` is identically zero. The threshold `L * (N0 k H + N1 k H + 1)` serves both `PositivityThresholdWith` and `PositivityFiniteWith`; the arithmetic is `Nat.div_add_mod`, `Nat.le_div_iff_mul_le` and `L * j + r < L * q` for `r < L`, `j < q`.
6. **Assembly.** A1 is `⟨bound, h.2.2.2.2.2.2.2.2.1, periodic, positivity⟩`; the positivity threshold is computable by `Primrec.nat_mul.to_comp`, `Primrec.nat_add.to_comp`, `Primrec.succ.to_comp`. A2 uses `zerosPeriodic_exists_index`, `zerosPeriodic_mono`, `zerosPeriodicFrom_finite_test` and `h1` for clauses 3 and 6, and step 5 with `h2` and transitivity for clause 7.

### 2.4 Priority B: verified route
Statements in this subsection are read with `open SkolemProblem.Arithmetic.Roth.Subspace`.
- **B1** adds clauses 1, 2 and 4 and needs primitive recursion on integer lists. The reference proves `Primrec₂ ((· + ·) : ℤ → ℤ → ℤ)`, `Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)`, `Primrec Int.natAbs` (case analysis on the encoding of `Int.ofNat` and `Int.negSucc`), `Primrec₂ (fun p : List ℤ × List ℤ => recSeqList p.1 p.2)` (iterate a list-valued state with `Primrec.nat_iterate` and match it to `recStep` through `List.ofFn`), and `Primrec₂ skolemExplicit` (unfold; `AbcStatement.tower 4` has fixed height). With `inputHeight p = ((p.1 ++ p.2).map Int.natAbs).sum`, which bounds `|p.1.get i|` and `|p.2.getD i 0|`, the zero-set descriptor of `p` at a bound `B` and period `L = skolemPeriod p.1.length` lists the zeros `≤ B` and the progressions `(j, L)` for the zeros `B < j ≤ B + L`. It is primitive recursive in `(p, B)`; compose it with the computable bound of A1 at `B p.1.length (inputHeight p)`. Clause 1 follows from clause 2: a zero exists iff the descriptor is non-empty.
- **B2** packages A2: clause 2 from explicit periodicity by the same descriptor, clause 1 from clause 2, clause 4 as in B1, and clause 5 from `positivity_explicit` by the finite test `∀ m ≤ signsExplicit a.length (inputHeight (a, init)), 0 ≤ listRecurrence a init m`. This needs `Primrec₂ (fun p : List ℤ × List ℤ => listRecurrence p.1 p.2)`, `PrimrecPred (fun z : ℤ => 0 ≤ z)`, `Primrec₂ signsExplicit`, and `IsSimpleRecurrence a.length (inputHeight (a, init)) (fun i => a.get i) (listRecurrence a init)` for a simple list.
- **B3**: clause 9 is clause 5. For clause 10 put `S = signsExplicit a.length (inputHeight (a, init))`. The shifted sequence `m ↦ listRecurrence a init (S + m)` is a simple recurrence of height `H' = inputHeight (a, init) + Σ_{i < a.length} |listRecurrence a init (S + i)|`. Test `0 ≤ listRecurrence a init (S + m)` for `m ≤ signsExplicit a.length H'`: `PositivityFiniteWith` on the shifted sequence gives eventual non-negativity, and `PositivityThresholdWith` on the original sequence gives the converse.

### 2.5 Mathlib `v4.34.1` names verified by live `#check`
`Computable.nat_rec`, `Computable.of_eq`, `Computable₂.comp`, `Primrec.to_comp`, `Primrec.nat_add`, `Primrec.nat_mul`, `Primrec.succ`, `Primrec.nat_rec₁`, `Primrec.nat_iterate`, `Primrec.list_map`, `Primrec.list_range`, `Primrec.list_length`, `Primrec.list_foldr`, `PrimrecRel.listFilter`, `Primrec₂.unpaired'`, `Nat.Primrec.pow`, `Nat.ModEq.of_dvd`, `Nat.ModEq.add_right_cancel'`, `Nat.le_div_iff_mul_le`, `Nat.div_add_mod`, `Nat.factorial_dvd_factorial`, `Nat.factorial_le`, `Fin.sum_univ_succ`, `Fin.revPerm`, `Equiv.sum_comp`, `Function.iterate_succ_apply`, `Function.iterate_succ_apply'`, `Function.iterate_add_apply`, `Function.iterate_fixed`, `Finset.le_sup`, `Polynomial.eq_C_of_natDegree_eq_zero`, `Polynomial.finsetSum_coeff`, `Filter.eventually_atTop`, `List.getD_append`, `List.getD_append_right`, `List.headD_eq_getD`, `List.length_ofFn`, `List.get_ofFn`, `List.sum_ofFn`, `List.ext_getElem`, `List.single_le_sum`, `List.all_eq_true`, `Int.abs_eq_natAbs`, `Nat.add_sub_cancel'`, `dite_eq_left`, `dite_eq_right`.
**Deprecated here (each use is a warning and breaks the zero-warning contract):** `dif_pos` (use `dite_eq_left`), `dif_neg` (use `dite_eq_right`), `Polynomial.finset_sum_coeff` (use `Polynomial.finsetSum_coeff`). An unused `simp` argument is also a warning.

---

## 3. Quality, Verification & Formatting Checklist
1. Keep the proof modular and fast (`maxHeartbeats 1600000` maximum; NEVER `maxHeartbeats 0`).
2. Compile cleanly with `0` errors and `0` warnings on your sandbox's Lean `4.34.1` + Mathlib `d13f23b7` against unmodified `SkolemPositivity.lean` and `SkolemProblem.lean`.
3. Run `#print axioms` on every locked theorem you export and verify zero `sorryAx` and zero dependency on `SkolemPositivity.statement` or `SkolemProblem.statement`.
4. Report the measured TAR SHA-256, the compiler version, the compile exit code, the warning and error counts, the axiom union, and exactly which of A1, A2, B1, B2, B3 compiled.
5. Keep the prose concise and factual, and put the complete compiled module inside **EXACTLY ONE** closed ```` ```lean ```` fence at the end of your response.

**Compiled starting file.** The seed below compiles as it stands with the three allowed imports (`0` errors, `0` warnings). Extend it; you may reorganise it, but keep every locked signature exact.
```lean
import Mathlib
import SkolemPositivity
import SkolemProblem

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace W10Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N := Nat.factorial_pos _

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) n) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

theorem skolemPeriod_primrec : Primrec skolemPeriod := by
  unfold skolemPeriod torsionBound
  repeat' first
    | exact Primrec.id
    | exact Primrec.const _
    | apply Primrec.nat_add.comp
    | apply Primrec.nat_mul.comp
    | apply primrec_nat_pow.comp
    | apply primrec_factorial.comp

theorem skolemPeriod_computable :
    Computable SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod :=
  skolemPeriod_primrec.to_comp

theorem recStep_iterate_apply (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) :
    ∀ (j : ℕ) (hj : j < N) (k : ℕ),
      (recStep N c)^[k] u0 ⟨j, hj⟩ = recSeq N c u0 (k + j) := by
  intro j
  induction j with
  | zero =>
      intro hj k
      simp only [recSeq, hN, dite_true, Nat.add_zero]
  | succ j ih =>
      intro hj k
      have h1 : (recStep N c)^[k + 1] u0 ⟨j, by omega⟩ = (recStep N c)^[k] u0 ⟨j + 1, hj⟩ := by
        rw [Function.iterate_succ_apply']
        unfold recStep
        exact dite_eq_left hj
      rw [← h1, ih (by omega) (k + 1)]
      congr 1
      omega

theorem recSeq_initial (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) (j : ℕ) (hj : j < N) :
    recSeq N c u0 j = u0 ⟨j, hj⟩ := by
  have h := recStep_iterate_apply N hN c u0 j hj 0
  simp only [Function.iterate_zero, id_eq, Nat.zero_add] at h
  exact h.symm

theorem recSeq_isLinear (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) :
    IsLinearRecurrence (fun i : Fin N => c (Fin.rev i)) (recSeq N c u0) := by
  intro m
  have hlast : N - 1 < N := by omega
  have h1 : recSeq N c u0 (m + N) = (recStep N c)^[m + 1] u0 ⟨N - 1, hlast⟩ := by
    rw [recStep_iterate_apply N hN c u0 (N - 1) hlast (m + 1)]
    congr 1
    omega
  have h2 : recStep N c ((recStep N c)^[m] u0) ⟨N - 1, hlast⟩ =
      ∑ i : Fin N, c i * (recStep N c)^[m] u0 (Fin.rev i) := by
    unfold recStep
    exact dite_eq_right (by simp only [not_lt]; omega)
  rw [h1, Function.iterate_succ_apply', h2,
    ← Equiv.sum_comp Fin.revPerm (fun i => c i * (recStep N c)^[m] u0 (Fin.rev i))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  exact congrArg (fun t => c (Fin.rev i) * t) (recStep_iterate_apply N hN c u0 i.val i.isLt m)

theorem charPoly_coeff_zero_zero (a : Fin 0 → ℤ) :
    (SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 = 1 := by
  unfold SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly
  simp

theorem charPoly_coeff_zero_succ {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 = -(a 0 : ℚ) := by
  unfold SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Fin.sum_univ_succ]
  simp

theorem torsionBound_mono {d d' : ℕ} (h : d ≤ d') (hd' : 0 < d') :
    torsionBound d ≤ torsionBound d' := by
  unfold torsionBound
  calc (2 * d) ^ (d + 1) ≤ (2 * d') ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * d') ^ (d' + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem skolemPeriod_dvd_succ (k : ℕ) : skolemPeriod k ∣ skolemPeriod (k + 1) := by
  unfold skolemPeriod
  apply Nat.factorial_dvd_factorial
  exact torsionBound_mono (Nat.factorial_le (Nat.le_succ k)) (Nat.factorial_pos _)

/-- Threshold obtained from a sign threshold `Nf` by summing over all orders `≤ k`. -/
noncomputable def thr (Nf : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ)
    (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 H + 1))
    (fun y ih => SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (y + 1) *
      (Nf (y + 1) H + 1) + ih + 1) k

theorem thr_zero (Nf : ℕ → ℕ → ℕ) (H : ℕ) :
    thr Nf 0 H = SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 H + 1) := rfl

theorem thr_succ (Nf : ℕ → ℕ → ℕ) (k H : ℕ) :
    thr Nf (k + 1) H = SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (k + 1) *
      (Nf (k + 1) H + 1) + thr Nf k H + 1 := rfl

theorem thr_computable {Nf : ℕ → ℕ → ℕ}
    (hper : Computable SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod)
    (hN : Computable₂ Nf) : Computable₂ (thr Nf) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hadd : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hsucc : Computable Nat.succ := Primrec.succ.to_comp
  have hg : Computable (fun p : ℕ × ℕ =>
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 p.2 + 1)) :=
    hmul.comp (Computable.const _) (hsucc.comp (hN.comp (Computable.const 0) Computable.snd))
  have hh : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (q.1 + 1) *
        (Nf (q.1 + 1) p.2 + 1) + q.2 + 1) := by
    have hy : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.2.1 + 1) :=
      hsucc.comp (Computable.fst.comp Computable.snd)
    have hH : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.1.2) :=
      Computable.snd.comp Computable.fst
    have ht : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (r.2.1 + 1) *
          (Nf (r.2.1 + 1) r.1.2 + 1)) :=
      hmul.comp (hper.comp hy) (hsucc.comp (hN.comp hy hH))
    exact hsucc.comp (hadd.comp ht (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec Computable.fst hg hh).of_eq (fun p => rfl)

theorem zerosPeriodic_nondeg {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hrec : SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence k H a u)
    (B : ℕ)
    (hB : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (Nf k H + 1) ≤ B) :
    ZerosPeriodicFrom u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k) B := by
  intro n n' hn hn' hmod
  have hLpos : 0 < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k :=
    skolemPeriod_pos k
  generalize hLdef : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k = L at *
  have hr : n % L < L := Nat.mod_lt _ hLpos
  have hq : Nf k H ≤ n / L := by
    have hmul : (Nf k H + 1) * L ≤ n := by
      rw [Nat.mul_comm]; exact le_of_lt (lt_of_le_of_lt hB hn)
    exact Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLpos).mpr hmul)
  have hq' : Nf k H ≤ n' / L := by
    have hmul : (Nf k H + 1) * L ≤ n' := by
      rw [Nat.mul_comm]; exact le_of_lt (lt_of_le_of_lt hB hn')
    exact Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLpos).mpr hmul)
  have e1 : u n = u (L * (n / L) + n % L) := by rw [Nat.div_add_mod]
  have e2 : u n' = u (L * (n' / L) + n % L) := by rw [hmod, Nat.div_add_mod]
  have hrL : n % L < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k := by
    rw [hLdef]; exact hr
  obtain ⟨s, β, Q, hform⟩ := hE k H a u hrec (n % L) hrL
  rw [hLdef] at hform
  rw [e1, e2]
  by_cases hs : s = 0
  · subst hs
    have hz : ∀ m, u (L * m + n % L) = 0 := by
      intro m
      have h := hform.2.2.2 m
      simp only [SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum, Finset.univ_eq_empty,
        Finset.sum_empty] at h
      exact_mod_cast h
    exact ⟨fun _ => hz _, fun _ => hz _⟩
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have hne : ∀ m, Nf k H ≤ m → u (L * m + n % L) ≠ 0 := by
      intro m hm h0
      have hsign := hS k H a u hrec (n % L) hrL s β Q (by rw [hLdef]; exact hform) hspos m hm
      rw [hLdef, h0] at hsign
      simp at hsign
    exact ⟨fun h => absurd h (hne _ hq), fun h => absurd h (hne _ hq')⟩

theorem zerosPeriodic_mono {f : ℕ → ℤ} {L B B' : ℕ} (h : ZerosPeriodicFrom f L B) (hB : B ≤ B') :
    ZerosPeriodicFrom f L B' :=
  fun n n' hn hn' hmod => h n n' (lt_of_le_of_lt hB hn) (lt_of_le_of_lt hB hn') hmod

theorem zerosPeriodic_exists_index {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ),
      IsLinearRecurrence a u → (∀ i, |a i| ≤ (H : ℤ)) → (∀ i < k, |u i| ≤ (H : ℤ)) →
      ∃ j, j ≤ k ∧ ZerosPeriodicFrom u (skolemPeriod k)
        (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j)) := by
  intro k
  induction k with
  | zero =>
      intro H a u hlin ha hu
      exact ⟨0, le_refl 0, zerosPeriodic_nondeg hE hS 0 H a u
        ⟨hlin, by rw [charPoly_coeff_zero_zero]; exact one_ne_zero, ha, hu⟩ _
        (Nat.le_add_right _ _)⟩
  | succ k ih =>
      intro H a u hlin ha hu
      by_cases h0 : a 0 = 0
      · have hlin' : IsLinearRecurrence (fun i : Fin k => a i.succ) (fun m => u (m + 1)) := by
          intro m
          have h := hlin m
          rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at h
          show u (m + k + 1) = ∑ i : Fin k, a i.succ * u (m + (i : ℕ) + 1)
          have e : m + k + 1 = m + (k + 1) := by omega
          rw [e, h]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Fin.val_succ]
          rfl
        obtain ⟨j, hj, hper⟩ := ih H (fun i : Fin k => a i.succ) (fun m => u (m + 1)) hlin'
          (fun i => ha i.succ) (fun i hi => hu (i + 1) (by omega))
        refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
        intro n n' hn hn' hmod
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub] at hn hn'
        have hn1 : 1 ≤ n := by omega
        have hn1' : 1 ≤ n' := by omega
        have hmod' : (n - 1) % skolemPeriod k = (n' - 1) % skolemPeriod k := by
          have h1 : n ≡ n' [MOD skolemPeriod (k + 1)] := hmod
          have h2 : n ≡ n' [MOD skolemPeriod k] := h1.of_dvd (skolemPeriod_dvd_succ k)
          have h3 : (n - 1) + 1 ≡ (n' - 1) + 1 [MOD skolemPeriod k] := by
            rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hn1']; exact h2
          exact Nat.ModEq.add_right_cancel' 1 h3
        have hfin := hper (n - 1) (n' - 1) (by omega) (by omega) hmod'
        simpa only [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hn1'] using hfin
      · exact ⟨k + 1, le_refl _, zerosPeriodic_nondeg hE hS (k + 1) H a u
          ⟨hlin, by rw [charPoly_coeff_zero_succ]; exact neg_ne_zero.mpr (by exact_mod_cast h0),
            ha, hu⟩ _ (Nat.le_add_right _ _)⟩

theorem index_bound_le_thr (Nf : ℕ → ℕ → ℕ) (H : ℕ) :
    ∀ k j : ℕ, j ≤ k →
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) ≤ thr Nf k H := by
  intro k
  induction k with
  | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact le_of_eq rfl
  | succ k ih =>
      intro j hj
      rw [thr_succ]
      by_cases hjk : j = k + 1
      · subst hjk
        omega
      · have h := ih j (by omega)
        omega

theorem zerosPeriodicFrom_finite_test
    {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hperiodic : ZerosPeriodicFrom f L B) :
    (∃ k, f k = 0) ↔ ∃ k ≤ B + L, f k = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hsmall : k ≤ B
    · exact ⟨k, by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hrem : (k - (B + 1)) % L < L := Nat.mod_lt _ hL
      have hjB : B < j := by dsimp [j]; omega
      have hjbound : j ≤ B + L := by dsimp [j]; omega
      have hdecomp : B + 1 + (k - (B + 1)) = k := by omega
      have hmod : j % L = k % L := by
        calc
          j % L = (B + 1 + (k - (B + 1))) % L := by
            simp only [j, Nat.add_mod, Nat.mod_mod]
          _ = k % L := congrArg (fun x : ℕ => x % L) hdecomp
      exact ⟨j, hjbound, (hperiodic k j (by omega) hjB hmod.symm).mp hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

theorem recurrenceStep_length (a w : List ℤ) (hw : 0 < w.length) :
    (recurrenceStep a w).length = w.length := by
  simp only [recurrenceStep, List.length_append, List.length_tail, List.length_singleton]
  omega

theorem recurrenceStep_iterate_length (a w : List ℤ)
    (hw : 0 < w.length) (m : ℕ) :
    ((recurrenceStep a)^[m] w).length = w.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', recurrenceStep_length _ _ (by omega), ih]

theorem listRecurrence_initial (a w : List ℤ) (i : ℕ) (hi : i < w.length) :
    listRecurrence a w i = w.getD i 0 := by
  induction i generalizing w with
  | zero => exact List.headD_eq_getD
  | succ i ih =>
      have hw : 0 < w.length := by omega
      have hlen := recurrenceStep_length a w hw
      have hitail : i < w.tail.length := by simp only [List.length_tail]; omega
      change ((recurrenceStep a)^[i + 1] w).headD 0 = _
      rw [Function.iterate_succ_apply]
      change listRecurrence a (recurrenceStep a w) i = _
      rw [ih _ (by omega)]
      rw [recurrenceStep, List.getD_append _ _ _ _ hitail]
      cases w with
      | nil => simp at hi
      | cons z zs => rfl

theorem listRecurrence_at_length (a w : List ℤ) (hw : 0 < w.length) :
    listRecurrence a w w.length = (List.zipWith (· * ·) a w).sum := by
  have hlen := recurrenceStep_length a w hw
  have he : w.length = (w.length - 1) + 1 := by omega
  change ((recurrenceStep a)^[w.length] w).headD 0 = _
  rw [he, Function.iterate_succ_apply]
  change listRecurrence a (recurrenceStep a w) (w.length - 1) = _
  rw [listRecurrence_initial _ _ _ (by omega)]
  rw [recurrenceStep, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_tail, Nat.sub_self, List.getD_cons_zero]

theorem listRecurrence_nil (m : ℕ) : listRecurrence [] [] m = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
      have hfixed : recurrenceStep [] [0] = [0] := rfl
      change ((recurrenceStep [])^[m + 1] []).headD 0 = 0
      rw [Function.iterate_succ_apply]
      change ((recurrenceStep [])^[m] [0]).headD 0 = 0
      rw [Function.iterate_fixed hfixed]
      rfl

theorem dot_as_fin_sum (a w : List ℤ) (hw : w.length = a.length) :
    (List.zipWith (· * ·) a w).sum =
      ∑ i : Fin a.length, a.get i * w.getD i 0 := by
  have he : List.zipWith (· * ·) a w =
      List.ofFn (fun i : Fin a.length => a.get i * w.getD i 0) := by
    apply List.ext_getElem
    · simp [hw]
    · intro i hi hj
      have hia : i < a.length := by simpa only [List.length_ofFn] using hj
      have hiw : i < w.length := by omega
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.get_eq_getElem,
        List.getD_eq_getElem w 0 hiw]
  rw [he, List.sum_ofFn]

theorem listRecurrence_isLinear (a init : List ℤ) (hlen : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  intro m
  by_cases hk : a.length = 0
  · have ha : a = [] := List.length_eq_zero_iff.mp hk
    have hi : init = [] := List.length_eq_zero_iff.mp (hlen.trans hk)
    subst a
    subst init
    simp only [List.length_nil, Nat.add_zero, listRecurrence_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  · have hp : 0 < init.length := by omega
    let w := (recurrenceStep a)^[m] init
    have hw : w.length = a.length := (recurrenceStep_iterate_length a init hp m).trans hlen
    have hh : listRecurrence a init (m + a.length) = listRecurrence a w a.length := by
      simp only [listRecurrence, w, Nat.add_comm m a.length, Function.iterate_add_apply]
    have hdot : listRecurrence a w a.length = (List.zipWith (· * ·) a w).sum := by
      simpa only [hw] using listRecurrence_at_length a w (by omega)
    rw [hh, hdot, dot_as_fin_sum a w hw]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hii : (i : ℕ) < w.length := by simpa only [hw] using i.isLt
    rw [← listRecurrence_initial a w i hii]
    simp only [listRecurrence, w, Nat.add_comm m (i : ℕ), Function.iterate_add_apply]

end W10Skolem

#print axioms W10Skolem.zerosPeriodic_exists_index
#print axioms W10Skolem.thr_computable
#print axioms W10Skolem.index_bound_le_thr
#print axioms W10Skolem.listRecurrence_isLinear
#print axioms W10Skolem.skolemPeriod_primrec
```
