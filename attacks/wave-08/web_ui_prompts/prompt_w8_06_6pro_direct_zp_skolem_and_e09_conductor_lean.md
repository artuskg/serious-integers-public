# Wave 8 (`W8-06`) — `[lean-direct]` Multi-Archive Reductions: `ZilberPinkHeights` 3-Clause Pure Reduction, `SkolemProblem` 3-Clause Collapse & `E09-Joint` Conductor/Tate Local Bridges

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Mission Objective

Deliver a **complete, self-contained, Gate-A v3 compliant Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) `[lean-direct]` proof module** named `DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean` against the **unmodified** archive modules:
- `import Mathlib`
- `import ZilberPinkHeights`
- `import ZilberPinkConjecture`
- `import SkolemProblem`
- `import SzpiroConjectureSharp`
- `import AbcInequalityRationals`

This module closes **three concrete, high-value open `[lean-direct]` archive formalizations** identified in Waves 5–7 (Gate-B #10, Fable's 15-file audit, and `W7-L1` / Gate-B #12):

---

## Locked Target 1 — `ZilberPinkHeights.Statement` + 3 Pure `WellDefined` Clauses → `ZilberPinkConjecture.PureShimura.ZilberPink`

In Wave 5 / Gate-B #10 (`DirectArrow_Fable_RemainingArchive.lean`), `ZilberPinkHeights.Statement` was proved to imply pure optimal finiteness, and combining it with all **four** pure `WellDefined` clauses gave `ZilberPinkConjecture.PureShimura.ZilberPink`. During Gate-B #10, an independent scratch proof discovered that the **4th clause (existence of least special hulls)** ALREADY follows directly from `ZilberPinkHeights.PureShimuraBounds.ModelHeights`!

Formalize this exact `[lean-direct]` strengthening against unmodified `ZilberPinkHeights.lean` and `ZilberPinkConjecture.lean`:
1. Inspect the exact definitions of `ZilberPinkHeights.PureShimuraBounds.ModelHeights`, `ZilberPinkHeights.PureShimuraBounds.AnyModelBounds`, `ZilberPinkConjecture.PureShimura.WellDefined`, and `ZilberPinkConjecture.PureShimura.ZilberPink` in the attached TAR.
2. Prove **directly** that `ZilberPinkHeights.PureShimuraBounds.ModelHeights` implies the **least-special-hull** clause of `ZilberPinkConjecture.PureShimura.WellDefined` (by using `ModelHeights` to produce a finite model / finite set of special subvarieties or algebraic closure cutting out the intersection of all special subvarieties containing a component — verify the exact Lean statement in `ZilberPinkConjecture.lean` and `ZilberPinkHeights.lean` first!).
3. Export the exact `[lean-direct]` theorem:
   - `ZilberPinkHeights.Statement` + the **three remaining pure `WellDefined` clauses** (explicitly written out in terms of unmodified `ZilberPinkConjecture` predicates — NO proxy structs!) $\implies$ `ZilberPinkConjecture.PureShimura.ZilberPink`!
4. Also investigate and formalize (if provable without extra axioms!) whether `ZilberPinkHeights.MixedShimuraBounds.Models.Heights` implies **mixed optimal finiteness** (or the mixed least-special-hull clause) in `ZilberPinkConjecture.MixedShimura`! Report clearly with `[proved]` or `[obstruction]` (stating the exact quantifier mismatch if blocked, and formalizing whatever exact mixed implication holds!).

---

## Locked Target 2 — `SkolemProblem.Statement` Exact 3-Explicit-Clause Internal Collapse

In Wave 5 (`DirectArrow_Fable_RemainingArchive.lean`), conjuncts 2–7 of `SkolemProblem.Statement` (6 of the 7 conjuncts) were proved sufficient to recover all 7 conjuncts (`SkolemDecidable` follows from `SkolemZeroSet`). Fable's Wave 5 deep audit further identified a **3-explicit-clause paper reduction** showing that the three explicit-bound / periodicity / positivity-explicit clauses ALREADY imply the decision/zero-set conjuncts (or determine the exact minimal independent subset of the 7 conjuncts of `SkolemProblem.Statement`!).

Inspect all 7 conjuncts of `SkolemProblem.Statement` verbatim in `statements_only/statements_only/SkolemProblem.lean`:
1. `SkolemDecidable`
2. `SkolemZeroSet`
3. `skolemBound_explicit`
4. `computable_skolemExplicit`
5. `positivityDecision`
6. `skolemZerosPeriodic_explicit`
7. `positivity_explicit`

Formalize **in Lean `4.34.1` directly against unmodified `SkolemProblem.lean`**:
1. **Unconditional `computable_skolemExplicit`:** Check whether `skolemExplicit` is primitive recursive / computable unconditionally! If `computable_skolemExplicit` holds **UNCONDITIONALLY** (`theorem skolem_computable_unconditional : SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit`), prove it unconditionally via `Primrec` / `Computable`!
2. **From `positivity_explicit` → `positivityDecision`:** Since `signsExplicit k H = (fun x => 2 ^ x)^[7] (k.factorial + H + 490)` is explicitly computable, prove directly that `positivity_explicit` implies `positivityDecision` (checking `listRecurrence a init m ≥ 0` for all `m ≤ signsExplicit ...` using `Computable`!).
3. **From `skolemBound_explicit ∧ skolemZerosPeriodic_explicit` → `SkolemZeroSet ∧ SkolemDecidable`:** Using the explicit threshold `skolemExplicit` and periodicity bound, construct the exact computable zero-set descriptor and prove `SkolemZeroSet` and `SkolemDecidable` directly!
4. **Assemble the minimal-conjunct equivalence theorem:**
   Prove directly against unmodified `SkolemProblem.Statement`:
   ```lean
   theorem skolemProblem_iff_three_explicit :
       SkolemProblem.Statement ↔
         SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
         SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
         SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit
   ```
   (Verify every exact type and hypothesis in `SkolemProblem.lean` first; if any single technical hypothesis — e.g. non-degeneracy or period computability — prevents one of the arrows, prove the sharpest TRUE equivalence directly against `SkolemProblem.Statement` and document the exact obstruction!)

---

## Locked Target 3 — `E09-Joint` Local Tate / Conductor / Minimal-Model Bridges on Unmodified `SzpiroConjectureSharp.lean`

In Wave 7 (`W7-L1` + Gate-B #12), `E09-Joint` (`AbcInequalityFields.Statement ∧ AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`) had 6 open formal obligations, led by the local `ConductorCount` bridges between `IsGloballyMinimal W`, `IsTateForm W κ`, `oggValues`, `conductorExponent`, `conductor`, `minDiscOrd`, and `condExp`.

Prove the exact foundational `[lean-direct]` bridges directly against unmodified `SzpiroConjectureSharp.lean`:
1. **`IsTateForm` → `conductorExponent` upper bounds (all 9 Kodaira types!):**
   For any prime `p` (`[Fact p.Prime]`), `E : WeierstrassCurve ℚ_[p]`, `W : WeierstrassCurve ℤ_[p]`, `κ : KodairaSymbol`:
   - `IsModelOf W E → IsTateForm W κ → conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1` (exact `Nat.sInf_le` bridge on `oggValues`!).
   - **Good reduction (`typeI 0`):** If `IsModelOf W E` and `¬ (p : ℤ_[p]) ∣ W.Δ`, prove `IsTateForm W (.typeI 0)` and **`conductorExponent E = 0`**!
   - **Multiplicative reduction (`typeI n`, `n ≥ 1`):** If `IsModelOf W E`, `(p : ℤ_[p]) ^ n ∣ W.Δ`, `¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ`, and `¬ (p : ℤ_[p]) ∣ W.c₄`, prove `IsTateForm W (.typeI n)` and **`conductorExponent E ≤ 1`** (and exact `= 1` if we also show `0 ∉ oggValues E` whenever `p ∣ W'.Δ` for all integral models — prove `conductorExponent E = 1` if clean, or `≤ 1` + lower bound!).
   - **Finite support of `conductor`:** Prove for every `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` that `{p : Nat.Primes | conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) ≠ 0}` is a **finite** subset of the prime divisors of `W.Δ.natAbs`! Hence `conductor (W.baseChange ℚ)` is a **positive natural number** (`0 < conductor (W.baseChange ℚ)`) dividing a finite product over `p ∣ W.Δ.natAbs`!
   - **Radical bridge (`rad(Δ)` vs `conductor`):** Prove that for every odd/good prime `p ∤ W.Δ`, `(p : ℕ)` does NOT divide `conductor (W.baseChange ℚ)`, AND for every multiplicative prime `p ∣ W.Δ` with `p ∤ W.c₄` (`n ≥ 1`), `conductorExponent = 1` (so the multiplicative part of `rad(Δ)` equals the multiplicative part of `conductor`, directly connecting `AbcInequalityRationals`'s `rad` to `SzpiroConjectureSharp`'s `conductor`!)!
2. **Include explicit concrete positive & negative controls** (e.g. `11a1`: $y^2 + y = x^3 - x^2 - 10x - 20$ with $\Delta = -11^5$, proving `conductorExponent = 0` at $p = 2, 3, 5, 7$ and `IsTateForm (.typeI 5)` at $p = 11$ giving `conductorExponent ≤ 1`!).

---

## Mandatory Lean `4.34.1` Discipline (Gate-A v3)

- Deliver the **entire** file `DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean` inside a **single closed** ```` ```lean ```` code block in your final response.
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO proxy structs duplicating archive types.
- **Archive purity:** NEVER reference `ZilberPinkHeights.statement`, `ZilberPinkConjecture.statement`, `SkolemProblem.statement`, `SzpiroConjectureSharp.statement`, or `AbcInequalityRationals.statement` anywhere in any proof.
- End with `#print axioms` on every public theorem.
- State honestly if no Lean compiler is present in your sandbox; carefully verify every Mathlib `v4.34.1` identifier, `PadicInt.valuation` vs `p^n ∣ x` bridge, and `Primrec`/`Computable` lemma against the attached `statements_only` files before emitting the complete inline ```` ```lean ```` file.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`.
