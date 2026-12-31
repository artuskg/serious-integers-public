# REPORT — `oai-bsd-to-gln` specification check

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

**Verdict: C1 spec_aligned.** `Frozen.Statement` is the implication written in CLAIM.md, token for token, and it unfolds to the proposition those names denote. Nothing in the packet makes it weaker or narrower than the claim.

- Read: the four packet files only. The packet's `SHA256SUMS` verifies.
- Not run: Lean or Lake. `TYPES.txt` is taken as the elaborator's output for `Frozen.lean`.
- Run: three Python scripts (standard library, exact arithmetic, no `assert`), each under `-B` and `-B -O`: 55 + 31 + 84 checks, 0 failed, same results in both modes.

## 1. The statement against the claim

| Source | Text |
|---|---|
| CLAIM.md | `HasFlat (EuclideanSpace R (Fin 2)) Q -> GaussianFoundations.Seed.Claim` |
| Frozen.lean, `def Statement : Prop :=` | `HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → GaussianFoundations.Seed.Claim` |
| TYPES.txt, `#print Frozen.Statement` | same as Frozen.lean |

- **Same text.** After `R`→`ℝ`, `Q`→`ℚ`, `->`→`→` the three strings are identical. None of the packet files contains invisible, combining or look-alike characters; the statement's only non-ASCII characters are `ℝ`, `ℚ`, `→`.
- **Closed proposition.** `Frozen.Statement : Prop` has no binders, and `Frozen.lean` has no `variable`, `instance`, `attribute`, `notation`, `macro` or `set_option` that could add hypotheses or change parsing.
- **Names resolve as claimed.** `HasFlat` comes from `open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat`; `Seed.Claim` is written out in full; `Frozen.lean` redeclares neither. `open GaussianFoundations.Seed` appears only after `Statement`, `Consumer` and `adapter`.
- **Both ends are pinned by the adapter's type-check.** `h (Dim.final_hasFlat 2)` elaborates only if the antecedent is definitionally the type of the first tree's theorem, and `swapArrayLowerBound_of_claim (…)` only if the consequent is definitionally the hypothesis of the second tree's theorem. So the antecedent is exactly what the first tree proves, and the consequent is exactly what the second tree's theorem consumes. `example : HasFlat Plane ℚ ↔ ∃ F : TF Plane ℚ, Hyp F := Iff.rfl` fixes the antecedent's unfolding as well.
- **Unfolded** (from TYPES.txt):

  ```
  Statement  ≡  (∃ F : TF Plane ℚ, F.Modular ∧ F.dist = dist)
                → ¬ ∀ δ > 0, ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
                      ∃ 𝓕 : Finset ((Fin 4 → Fin (2^k)) → ℤ),
                        (card 𝓕 : ℝ) ≤ 2^(δ·k)
                        ∧ (∀ F ∈ 𝓕, IsThin δ k F)
                        ∧ ofInt ℚ (crossing (2^k)) ∈ nearSpan ℚ (2^(−(C·k))) 𝓕
  ```

- **Strength.** `Dim.final_hasFlat 2` proves the antecedent in the same environment, so there `Statement ⟺ Seed.Claim`. CLAIM.md says so itself ("the implied `Seed.Claim` at `Dim.final_hasFlat 2`"). The implication therefore carries the full strength of `Seed.Claim`.

## 2. Attacks

| Attack | Finding |
|---|---|
| Casts | None in `Statement`. Inside the unfolding every cast is ℕ→ℝ (family size, the six bond sizes, `k`) or ℤ→ℚ/ℝ (`ofInt`); all are injective and order-preserving. `2 ^ k` in `Fin (2 ^ k)` is a natural power; `2 ^ (δ * ↑k)` and `2 ^ (-(C * ↑k))` are real powers of the literal 2. |
| Truncated subtraction, division | None. Every `-` and `/` (TYPES.txt lines 118, 167, 170, 188, 197, 222) is in ℝ or in `K`-valued vectors: `1 - θ + δ`, `-(C * ↑k)`, `v i - u i` under an absolute value, `u - v`, `… / Real.log 2`. No `Nat.sub`, `Nat.div`, floor, `toNat`. `Real.log 2 ≠ 0`, and every other `Real.log` argument is a natural bound by `0 < …`. The one default value, `WithBot.unbotD 0` in `TF.real`, cannot fake a flat: `F.dist = dist` forces a positive value at distinct points, which the default 0 cannot supply. |
| Quantifier order | `CrossingBuilt` is `∀ δ > 0, ∀ C, ∀ᶠ k, ∃ 𝓕` (order checked mechanically). `Seed.Claim` is its negation: some δ > 0 and some C for which infinitely many k admit no family. θ and the six bond sizes are chosen per tensor inside `IsThin`. Consumer: `∃ c > 0, ∀ ρ₀ > 0, ∃ ρ ∈ (0, ρ₀), ∀ x`. |
| Implicit class assumptions | `HasFlat (P K : Type) [Dist P] [Field K]` and nothing else. TYPES.txt does not print instance arguments; the `Dist` instance is pinned to the Euclidean one by the `√2` conjunct of `satisfier` (the sup metric would give 1, ℓ¹ would give 2) and by the adapter type-checking against `Dim.final_hasFlat 2`. |
| Uniformity of constants | δ and C are fixed before k; the family, θ and the bond sizes may depend on k. In the Consumer, `c` is fixed before ρ₀, ρ and x. No constant is hidden behind a later binder. |
| Vacuous hypotheses | The antecedent is inhabited (`Dim.final_hasFlat 2`), so the implication is not vacuous. `0 < δ` is satisfiable. The body under `∀ᶠ k` is neither always true nor always false (§3 c, §4). |
| Definitions that unfold to something else | Read against their names and found as named: `Claim := ¬CrossingBuilt`; `crossing N x` is 1 iff `x 0 = x 2 ∧ x 1 = x 3`; `IsSquare` is the ℤ-valued count of a contraction of four Boolean tensors over four ring bonds and two diagonal bonds; `IsThin` caps ring bonds by `2^((θ+δ)k)`, `2^((1−θ+δ)k)` alternately and diagonals by `2^(δk)`; `nearSpan K ε 𝓕` is the `K`-span of the integer vectors within ε (sup norm) of the real span of 𝓕, and taking the span makes membership easier than nearness itself, hence `CrossingBuilt` easier and `Claim` stronger; `HasFlat`, `TF.dist`, `TF.Triv`, `LogVal.trivial`, `swapArray`, `power`, `spare`, `tens` as named. |
| Consumer the Statement does not feed | `adapter := fun h => swapArrayLowerBound_of_claim (h (Dim.final_hasFlat 2))`. `h` is used, and its output is the only source of the `Seed.Claim` that the downstream theorem requires. `Consumer` is `GaussianFoundations.Cost.SwapArrayLowerBound` verbatim. By inspection (not machine-checked) the Consumer is not vacuous: `IsBuiltFromBoundedLadders ρ ρ (2 log 2 + x) (swapArray Bool)` holds whenever `x ≥ 2ρ·log 2`, via `n = 1`, the one-element family, `p = q = 2^k`, `s = 1`, `s' = 4^k`, `C' = log 16`. |

## 3. The three controls in the packet

Recomputed in `test_controls.py`; 31 checks, 0 failed.

**(a) `satisfier : NontrivialCase good ∧ Hyp good`** — matches "unit axes and diagonal sqrt 2". Euclidean distances origin–east 1, origin–north 1, east–north √2 (squared distances 1, 1, 2). Among ℓ^p metrics only p = 2 gives √2, so the third conjunct is what identifies the metric. `good` is `Classical.choose (Dim.final_hasFlat 2)` and `NontrivialCase` follows from `Hyp` alone, so this control shows inhabitation and the right metric given the first tree's theorem. It is not a separate construction of a flat.

**(b) `excluded : ¬ Hyp bad`** — matches "projection onto the first axis preserving the horizontal unit and collapsing the vertical one". `project` fixes origin and east and sends north to origin, so `bad.dist origin east = 1`, `bad.dist origin north = 0`, while `dist origin north = 1`. `bad` is modular (`Modular.pull`), so the exclusion rests on the conjunct `F.dist = dist` alone. This is a non-witness of the existential. It is not a case where the Statement's hypothesis fails, since that hypothesis is a closed true proposition.

**(c) `boundary (C : ℝ)`** — matches "one-bit crossing, singleton thin dictionary, slack 1, arbitrary real rate". Its statement is verbatim the `CrossingBuilt` body at δ = 1, k = 1 (checked by substitution in `check_packet.py`). `oneBitSquare` holds on all 16 inputs; the `IsThin 1 1` caps hold at θ = 0 (and at every θ); the family has 1 ≤ 2 elements; membership needs only ε = 2^(−C) ≥ 0. The same witness is thin exactly when δ ≥ 1.

## 4. An instance of my own

Write Body(δ, C, k) for the proposition under `∀ᶠ k` in `CrossingBuilt`. `test_own_instance.py`, 84 checks, 0 failed.

| δ | C | k | Body | How |
|---|---|---|---|---|
| 1 | any real | 1 | true | packet `boundary`, recomputed |
| 1 | any real | 2, 3 | true | same construction: `crossing (2^k)` is itself thin |
| any > 0 | ≤ 0 | any | true | empty family: ε = 2^(−Ck) ≥ 1 ≥ every entry of `crossing` |
| 1/10 | 4 | 1 | **false** | own instance, exhaustive |
| 1/2 | 6 | 1 | **false** | own instance, exhaustive |

Why Body(1/10, 4, 1) is false:

1. `card 𝓕 ≤ 2^(1/10) < 2`, so 𝓕 is empty or a singleton.
2. A thin tensor has diagonal bonds `ac, bd ≤ 2^(1/10)`, hence ≤ 1. A ring bond `ab` or `cd` of size 2 needs θ ≥ 9/10, a ring bond `bc` or `da` of size 2 needs θ ≤ 1/10, and size 3 never fits. That leaves seven non-zero ring shapes `(ab, bc, cd, da)`, the maximal ones being (2,1,2,1) and (1,2,1,2). A zero bond gives F = 0.
3. ε = 2^(−4) = 1/16 and every entry of F is at most 4. If an integer vector Z has ‖Z − tF‖∞ ≤ ε, then `|F_j Z_i − F_i Z_j| ≤ (F_i + F_j)·ε ≤ 1/2`, an integer, so it is 0 and Z ∈ ℚF. Hence `nearSpan ℚ ε {F} = ℚ·F` and `nearSpan ℚ ε ∅ = {0}`, and `crossing 2` lies in it iff F = m·`crossing 2` for an integer m ≥ 1. The script confirms the inequality exhaustively for all entries ≤ 4, and separately enumerates the near points of each distinct F.
4. Enumerating every Boolean (A, B, C, D) in the seven shapes with the literal six-fold sum of `IsSquare` (65,536 configurations in each maximal shape) finds no positive multiple of `crossing 2`.

Body(1/2, 6, 1) is false the same way, in a larger class: all 16 ring shapes in {1,2}⁴ are admissible (all four bonds 2 at θ = 1/2), entries are at most 16, ε = 1/64. Cutting the ring between {A,B} and {C,D} writes F as G·Hᵀ, where G and H are integer matrices with 4 rows and `da·bc` columns, and `crossing 2` is the 4×4 identity in this flattening. The 12 shapes with `da·bc < 4` cannot reach rank 4. In the 4 shapes with `da·bc = 4`, G·Hᵀ = m·I forces H to be a positive multiple of (G⁻¹)ᵀ, and no G has that multiple among the H's. The top shape (2,2,2,2) has 2³² configurations but only 21,501 distinct G and 21,501 distinct H. Cross-checks: the count obtained from the H side agrees; the factorisation matches the literal formula on 400 random networks; in the 11 smaller shapes every (G, H) pair is enumerated as well; and the same solver finds the planar pairing below.

Positive controls: in the same thin classes the two non-crossing pairings are thin squares, `[x0 = x1][x2 = x3]` on shape (2,1,2,1) and `[x0 = x3][x1 = x2]` on shape (1,2,1,2). At one bit the predicate separates the crossing from both planar pairings.

Scope: k = 1 only. Thin classes and the size cap grow with δ and ε shrinks with C, so Body(δ, C, 1) is false for all δ ≤ 1/2 and C ≥ 6. This says nothing about `∀ᶠ k`, hence nothing about whether `Seed.Claim` is true. It shows that the consequent is a contentful proposition whose body flips between δ = 1/2 and δ = 1 at one bit, and that the regions δ ≥ 1 and C ≤ 0 inside its quantifiers are trivial, so any witness of `Seed.Claim` has δ < 1 and C > 0.

## 5. Observations that do not change the verdict

1. **The implication equals its consequent.** A proof of `Statement` is a proof of `Seed.Claim`, and any proof of `Seed.Claim` discharges it. The statement cannot by itself require that a proof go through the flat. CLAIM.md's "without reaching `Seed.claim`, `PlanarCrossing.Main`, or any third tree" describes the adapter, whose term mentions only `swapArrayLowerBound_of_claim`, `h` and `Dim.final_hasFlat`. Whether a submitted proof avoids `Seed.claim` is a matter for the proof check.
2. **Wording of control (c).** "Attaining cap 2" is true of the two diagonal alphabets (`ac = bd = 2 = 2^(δk)`), as the Lean comment says. The dictionary itself has one element under a cap of 2.
3. **The controls fit the consequent.** origin, east, north give the side (1) and diagonal (√2) of a unit square, the same four-corner picture in which `IsThin` caps the two diagonal bonds and `crossing` pairs opposite corners.

## 6. Not decidable from the packet

1. The pins `openai-math@0364b3e0` and `constantterm-gln@9924a353`: the packet has no manifest. `Frozen.lean` imports `Mathlib`, one `OAI.…` module and one `GaussianModel.…` module.
2. The axiom footprint of `Dim.final_hasFlat` and `swapArrayLowerBound_of_claim`: no `#print axioms` output is included. "Genuine" in control (a) is as good as the first tree's theorem.
3. Whether the imported `…SupportingFunctionalsPrice.Main` transitively brings `PlanarCrossing.Main` or `Seed.claim` into the environment. `Frozen.lean` names neither.
4. The antecedent-side definitions that TYPES.txt does not print: `Ten`, `Ten.NZ`, `Ten.scalar`, `Ten.wire`, `Ten.push`, `Ten.toBox`, `Ten.val`, `Box`, `Box.I`, `Box.On`, `Box.tensor`, `Ker`, `Ker.val`, `Ker.act`, `Ker.Digital`, and multiplication and powers on `Ten`. They occur only in the antecedent, which the same environment proves, so they cannot make `Statement` weaker than `Seed.Claim`; they bear on provability only. The consequent and the Consumer are printed all the way down to Mathlib.
5. The imported module path says `SupportingFunctionalsPrice`, the lemma's namespace says `MonotoneAdditiveFunctionalsPrice`. TYPES.txt shows the constant resolves under these imports.

## 7. Files

| File | Content |
|---|---|
| `check_packet.py` | packet hashes, character scan, statement text in all three files, adapter term, imports, binder order, `boundary` against the `CrossingBuilt` body |
| `test_controls.py` | satisfier, excluded, boundary recomputed; truth table for the implication |
| `test_own_instance.py` | the two false instances, the planar positive controls, the trivial regions |
| `*.log`, `*.O.log` | output of each script under `-B` and under `-B -O` |
| `SHA256SUMS` | hashes of everything above and of this report |

Commands, run from this directory: `nice -n 19 python3 -B -I <script> [packet_dir]` and the same with `-B -O -I`. `-I` (isolated mode) keeps the working directory, the script directory and user site-packages off the import path; the scripts import standard-library modules only.
