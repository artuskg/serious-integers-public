# REPORT: does `Frozen.Statement` say what `CLAIM.md` says?

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

Packet `planar-seed-claim-to-dyadic-cycle-bound`, one claim (C1).

## Result

**C1 is aligned.** `Frozen.Statement` unfolds to the sentence in `c1/CLAIM.md` clause for clause: the same objects, quantifier order, constants and real arithmetic. Hypothesis and conclusion each match, so the implication is neither weaker nor narrower than the words.

One point is open, and it concerns building, not meaning. Line 2 of `Frozen.lean` imports `Mathlib.Basic.Sign.Basic`. I know Mathlib's sign type under `Mathlib.Data.Sign.*` and could not confirm from inside the packet that a `Mathlib.Basic` tree exists. If the path does not resolve at the pinned Mathlib, these bytes do not compile and no proof can be checked against them. `TYPES.txt` shows that the file did elaborate where the listing was made, with `SignType`, `SignType.cast` and `SignType.coe_neg`, and with the casts of −1 and 1 evaluating to −1 and 1. One build of the file settles it.

## What was done

- The packet's `SHA256SUMS` verifies for all four files, and `CLAIMS.md` quotes the same digest for `Frozen.lean`.
- Lean was not run (not permitted here). Elaboration facts are read from `TYPES.txt`; where I rely on a Lean or Mathlib rule instead, the text says so. Imported constants (`SignType`, `Submodule.span`, `Filter.atTop`, the real power) are read at their Mathlib meaning; the packet does not print them.
- `verify_spec.py` extracts the index wiring and the bounds from `Frozen.lean` and from `CLAIM.md` and compares them, checks that `TYPES.txt` prints the same statement, and evaluates the fixtures and my own instances in exact rational arithmetic on a model built from the extracted wiring. All 120 checks pass under `python3 -I -B` and under `python3 -I -B -O`.
- Not done: compiling the file, resolving the import path, checking the two source references given in comments.

## Clause by clause

| CLAIM.md | Lean | Finding |
|---|---|---|
| X: quadruples in Fin(2^n) | `Fin 4 → Fin (2 ^ k)` | same |
| D(x) = 1 when x₀ = x₂ and x₁ = x₃, else 0 | `crossing (2 ^ k)` and `oppositePairIndicator N` | same; two names, one body |
| thin: real θ in [0,1], six natural lengths, three pairs of bounds | `IsThin`: `0 ≤ θ ∧ θ ≤ 1`, lengths in ℕ, six bounds | same exponent on each length: ab, cd at θ+η; bc, da at 1−θ+η; ac, bd at η |
| F(x) = sum over i,j,k,l,r,s of the indicator of A(x₀,l,i,r), B(x₁,i,j,s), C(x₂,j,k,r), E(x₃,k,l,s) | `IsSquare`, with `p`, `q` for r, s and `D` for E | same index in the same slot at the same length, for all four functions |
| near: one u in the real span of S with abs(Z(x) − u(x)) ≤ ε for every x | `Near ε 𝓕 (ofInt ℝ Z)` | same: one u, then all x, non-strict |
| rational near span | `nearSpan ℚ ε 𝓕` | same: ℚ-span of the near integer arrays, cast coordinatewise |
| built: every η > 0, every real B, all sufficiently large n, a set S of at most 2^(ηn) arrays, each thin at η, D in the near span at 2^(−Bn) | `CrossingBuilt` | same |
| signed table: p ≤ n, h, entries in {−1,0,1} indexed by Fin 4, Fin(2^n), Fin(2^p), Fin(2^(n−p)) | `DyadicFourCycleTable` with `hp : p ≤ N` and `SignType` entries | same |
| contraction: sum over i,k in Fin(2^p) and l,j in Fin(2^(n−p)) of t(0,x₀,i,l) t(1,x₁,i,j) t(2,x₂,k,j) t(3,x₃,k,l), divided by 2^h | `contract`, with binders `hAbel`, `i₂₃`, `signType_10`, `signType_9` standing for i, k, l, j | same four factors, same shared indices, same ranges |
| bound: a real δ > 0 and a natural C; arbitrarily large n; every natural J ≤ 2^(δn); no family of J tables and integer Z with abs(D(x)/2^(Cn) − ∑ Tₐ(x) − Z(x)) ≤ 1/2^(2Cn) for every x | `DyadicCycleLowerBound`, calling `HasDyadicCycleApproximation N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))` | same |
| the hypothesis is the negation of the whole crossing assertion | `Claim := ¬ CrossingBuilt`, `Statement := Claim → DyadicCycleLowerBound` | same |

## Attacks

**Casts.** Every comparison is made in ℝ. `TYPES.txt` shows the casts: `↑ab`, `↑𝓕.card`, `↑J` for the natural quantities compared; `↑k`, `↑N` for the width inside real exponents; `ofInt` for integer arrays; `SignType.cast` for table entries. The exponents `(θ + δ) * ↑k`, `δ * ↑k`, `-(C * ↑k)` and `δ * ↑N` each contain a real variable, so those are real powers of 2 (Mathlib rule: a real exponent selects `Real.rpow`). `2 ^ t.h`, `2 ^ (C * N)` and `2 ^ (2 * C * N)` are natural powers of the real number 2. Nothing is computed in ℕ or ℤ and cast afterwards.

**Truncated subtraction and division.** The only natural subtraction is `N - p` in the index type `Fin (2 ^ (N - p))`, and the field `hp : p ≤ N` makes it exact. The scale `1 / 2 ^ (C * N)` and the tolerance `1 / 2 ^ (2 * C * N)` are arguments of type ℝ, and `TYPES.txt` prints them with no cast around the quotient or the power, so the division is real. A natural quotient would be 0 whenever C·N ≥ 1 and would print as `↑(…)`. The contraction divides a real sum by `2 ^ t.h`. `1 - θ + δ` and `-(C * k)` are real.

**Quantifier order.** Built: ∀ η > 0, ∀ B, eventually in n, ∃ S; the threshold may depend on η and B. Thin: ∃ θ, lengths and functions, then ∀ x. Near: ∃ u, then ∀ x. Bound: ∃ δ, ∃ C, frequently in n, ∀ J, ¬∃ (tables, Z), ∀ x. `∀ᶠ … in Filter.atTop` is "for all sufficiently large" and `∃ᶠ … in Filter.atTop` is "for arbitrarily large"; the words use the same two forms in the same two places.

**Implicit class assumptions.** `Frozen.Statement : Prop` is closed: no binders, no instance arguments, no universe parameters. `variable {ι : Type*}` adds no class. `ofInt` needs `IntCast K` and `nearSpan` needs `Field K`; they are used at ℝ and ℚ only.

**Uniformity of constants.** δ and C are chosen before n and J. One C sets both the scale 2^(Cn) and the tolerance 2^(2Cn). One slack η bounds the size of S and the lengths of every array in it. Each thin array has its own θ and lengths; each table has its own p and h. All as worded.

**Vacuous hypotheses.** None found, and the edge cases behave alike in words and in Lean:

- B ≤ 0 is satisfied by the empty S (u = 0, tolerance at least 1), so the hypothesis has content only at large B. With S empty and tolerance below 1 the near span is {0}.
- C = 0 can never witness the bound: scale and tolerance are both 1, and J = 0 with Z = 0 satisfies the inequalities. Width 0 cannot witness it either.
- For C, n ≥ 1 the empty family is rejected, because 2^(−Cn) is farther than 2^(−2Cn) from every integer. So the bound is not refuted by J = 0.
- `0 < δ` is present; without it J would be capped at 1.
- X is never empty, so "for every x" is never vacuous.

The implication also has an elementary route, which is some evidence that no constant is mis-scaled. A table's contraction is 2^(−h) times a signed sum of at most 16 Boolean squares with lengths (2^p, 2^(n−p), 2^p, 2^(n−p), 1, 1), each thin at θ = p/n for every slack. Given an approximation, put u = ∑ Tₐ and W = D − 2^(Cn)·Z. Then Z is within 2^(−Cn) + 2^(−2Cn) of −u, W is within 2^(−Cn) of 2^(Cn)·u, and D = W + 2^(Cn)·Z. So approximations for all large n would build the crossing, which is the contrapositive of the Statement. This outline is mine and is not a checked proof; the script confirms the identity on random tables and the width-1 case (sections S10, S11 of the log).

**Definitions that unfold to something else.**

- `IsSquare` inside `IsThin` is `Frozen.IsSquare`, printed qualified in `TYPES.txt`; it is not Mathlib's `IsSquare`.
- `Claim` is the hypothesis ¬`CrossingBuilt`, not the conclusion.
- The `θ` of `HasDyadicCycleApproximation` is the scale; it is unrelated to the `θ` of `IsThin`.
- The carry is subtracted once, outside the sum over tables. `∑ j, (t j).contract x - Z x` is printed without parentheses, and the proof term of `boundary` rewrites a sum whose body is the contraction alone and subtracts `↑(good x)` outside it. With the carry inside the sum the statement would differ (own instance 2 below).
- The binder names in `contract` suggest a hypothesis and sign values; they are plain summation indices. The proof term of `edgeValue` confirms the ranges: two sums over `Fin (2 ^ (1 - 0))`, two over `Fin (2 ^ 0)`, total −4, divided by 16.
- The file has no `open`, `notation`, `macro`, `instance`, `attribute`, `set_option`, `axiom` or `sorry`, so `∑`, `^`, the absolute value and the filter notations are Mathlib's.
- `Rounds` and `ofInt_apply` are not used by `Statement`.

**Consumer.** `Consumer` is `∀ Certificate : Type, Claim → (DyadicCycleLowerBound → Nonempty Certificate) → Nonempty Certificate`. `adapter` is `fun lower Certificate seed make => make (lower seed)`: it applies the Statement to the hypothesis and passes the whole conclusion on. In the other direction, `Certificate := PLift DyadicCycleLowerBound` turns `Consumer` back into `Statement`. The two are equivalent, so the Consumer needs nothing beyond the Statement and cannot be obtained without it.

## Tests

The fixtures live at width 1 with C = 1: scale 1/2, tolerance 1/4. `edgeTable` has p = 0, h = 4 and entry −1 for v = 0, 1 otherwise; it contracts to −1/4 at all 16 points. `good` is D and `bad` is 0.

| Fixture | Lean statement | Exact recomputation |
|---|---|---|
| satisfier | `NontrivialCase good ∧ Hyp good` | Holds. good(0,0,0,0) = 1, good(0,0,1,0) = 0, contraction −1/4 < 0; abs(D/2 + 1/4 − D) = 1/4 at all 16 points. |
| excluded | `¬ Hyp bad` | Holds. With zero carry the value is 3/4 at the four points where D = 1 and 1/4 at the other twelve. |
| boundary | `HasDyadicCycleApproximation 1 1 (1 / 2) (1 / 4)` | Holds with the one table and Z = D. The worst point equals the tolerance, so the non-strict `≤` is what admits it; at tolerance 1/4 − 1/1000 the same pair fails. Z = D is the only carry that works for this table. |

All three agree with the words: the inequality in `CLAIM.md` is non-strict, scales D by 1/2^(Cn) and subtracts an integer carry. The file's `example` restates `boundary` with the arguments written as `1 / 2 ^ (1 * 1 : ℕ)` and `1 / 2 ^ (2 * 1 * 1 : ℕ)`, the shape used in the bound. I could not compile it, but it can close by `exact boundary` only if those are the real numbers 1/2 and 1/4.

The fixtures exercise the dyadic side only. My own instances cover both sides:

1. **Zero carry and empty family, width 1.** The all-ones table (h = 4, p = 0 or 1) with Z = 0 satisfies the same inequalities, with equality at every point. The empty family satisfies them for no Z.
2. **Two tables, width 1.** Two copies of the edge table at h = 5 (−1/8 each) with the single carry Z = D satisfy the inequalities. If the carry were subtracted once per table, no carry would work.
3. **Width 2, C = 1 (scale 1/4, tolerance 1/16).** 16 rank-one tables (p = 0, h = 2) give D/4 exactly, and so do 4 tables with p = 1, h = 2 that route x₁ to x₃ along both paths of the cycle. Three of those four leave an error of 1/4. So width 2 is not a witness once δ ≥ 1, in words and in Lean alike.
4. **Planar side, width 1.** The edge table is −1/16 times one Boolean square, the constant array 4, with lengths (1, 2, 1, 2, 1, 1), thin at θ = 0 for every slack. Take S to be that one array. At tolerance 1/2 (B = 1) D is within exactly 1/2 of the constant 1/2, so D is near and lies in the rational near span. At tolerance 1/4 (B = 2) a near integer array varies by at most 1/2, so it is constant; the near span is the constants and D is outside it.
5. **Real-power bounds.** At width 2, slack 1/2, θ = 1/4 the bounds admit (ab, bc, ac) = (2, 5, 2) and reject 3, 6, 3. Lengths need not be powers of 2, and ac = 2 = 2^1 sits on the boundary of `≤`.

## Observations outside the verdict

- **Import path.** As stated under Result. It bears on whether the bytes compile, not on what they say.
- **Comment on `edgeTable`.** "The carry is essential already at N = C = 1" is true of `edgeTable`, which is what `excluded` proves. It is not true of every table at that size: the all-ones table needs no carry (own instance 1).
- **Source references.** The two references given in comments (`GLN 9924a353 …`, `ALP12 d4095ece …`) cannot be checked from the packet and play no part in comparing these bytes with `CLAIM.md`.

## Files in this folder

| File | Content |
|---|---|
| `REPORT.md` | this report |
| `verify_spec.py` | the checks; takes the packet folder as its only argument, reads nothing else, writes nothing |
| `verify_spec.B.log` | output under `python3 -I -B` |
| `verify_spec.BO.log` | output under `python3 -I -B -O`; differs only in the reported optimize flag |
| `packet_sha256_check.log` | `shasum -a 256 -c` on the packet |
| `SHA256SUMS` | digests of the five files above |
