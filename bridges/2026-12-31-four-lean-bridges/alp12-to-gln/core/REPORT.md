# The dyadic cycle bound supplies the GLN swap-array lower bound

The reverse direction of the crossing comparison is now formalized between the two imported propositions. In Lean,
`frozenCore` proves `ArithmeticProofFramework.DyadicCycleLowerBound → GaussianFoundations.Seed.Claim`.
The unchanged consumer applied through `Frozen.adapter frozenCore` gives
`GaussianFoundations.Cost.SwapArrayLowerBound`. The source of the dyadic bound enters at the adapter.
The proof of the implication itself uses neither native lower-bound proof.

## 1. Statement and application

`Frozen.lean:8–16` fixes the implication and the consumer. The source quantifies over a real δ > 0 and a natural C.
For arbitrarily large n it forbids every natural J with J ≤ 2^(δn) from giving an approximation at scale
1/2^(Cn) with error at most 1/2^(2Cn). Each of the J tables may choose its own split and height.
The target negates `CrossingBuilt`, which uses every positive real slack and every **real** rate,
eventual widths, a finite dictionary of six-leg thin squares and a **rational** span of integer vectors
close to a **real** span. The exact types and unfolded definitions are in `TYPES.txt`.

The contrapositive produces an allowed approximation eventually for each δ > 0 and each natural C.
In particular, no positive lower bound on C enters the proof. The consumer has type
`Seed.Claim → SwapArrayLowerBound` inside the GLN namespaces. Its ordinary caller
`nonempty_complexityMeasureFamily` feeds that result to `exists_sizes` in
`ext:constantterm-gln@9924a353:GaussianModel/Foundations/CostComplexityMeasures/Main.lean:26–27`.
That caller serves as a source check. This return stops at the swap-array bound.

## 2. Finite conversion

For a width n, put u = 2^(ηn) with η > 0. Let D be the indicator of x₀ = x₂ and x₁ = x₃.
Suppose a dictionary S contains at most u squares thin at slack η and the rational cast of D
belongs to `nearSpan ℚ ε S` with ε ≥ 0. Then `transfer` in `Proof.lean:352–381` supplies
the native approximation to μD for every real μ and every natural digit count H. The bounds are

    J ≤ 36 H u^7
    error ≤ 2^(4n) (ε/2) + 2^(2n) u^7 / 2^H.

The half multiplies the tolerance in ℝ, so there is no truncated subtraction at n = 0.
This is the estimate from the paper conversion. The construction has four parts.

1. **Integer carries.** At lines 282–314, the pinned `ofInt_mem_nearSpan` moves the rational
   membership to the real span of the same near integer points. Lean selects a linearly independent
   real subfamily there. It has at most 2^(4n) members. Subtracting a nearest integer multiple of
   each integer point leaves a coefficient of absolute value at most 1/2. This realizes the paper's
   rounding estimate via real linear independence. No denominator bound is needed.
2. **All six legs.** Lines 4–126 embed adjacent alphabets into pairs of block labels and offsets.
   Each shared leg uses one embedding. The outer index is in the order ab, cd, da, bc, ac, bd and
   the inner contraction uses ab, cd, da, bc. Both diagonal labels stay fixed within a term.
   Zero extension makes all unused positions vanish. The sum identity follows by injection, including
   when a leg is empty. Lines 128–206 use p = ⌊θn⌋, with ⌈2u⌉ blocks on ab and cd and ⌈u⌉ on bc and da.
   These counts are at most 3u and 2u respectively. The diagonal sizes are each at most u.
   This gives at most 36u^6 blocks. The original six lengths give the separate value bound 2^(2n)u^6.
3. **Digits.** Lines 208–279 move the floor of each real coefficient into a second integral carry.
   Truncating the fractional part after H digits costs at most 1/2^H. A one uses the table at the
   digit height. A zero uses a zero table, so the allocation counts all H positions.
4. **Aggregation.** Lines 317–381 combine the per-square families by a dependent sum, reindex it by
   a single `Fin J` and add the two integer carries. The tables and the carry array are fixed before
   quantifying over labels. Multiplication by the dictionary-size bound contributes the final factor u.

## 3. Quantifiers and constants

At `Proof.lean:383–456` the proof takes η = δ/8, GLN rate 2C + 5 and
H = ⌈(2C + 2 + 7η)n⌉ + 1. The two error terms individually satisfy

    2^(4n) · 2^(-(2C+5)n) / 2 ≤ 2^(-2Cn) / 2
    2^(2n) · 2^(7ηn) / 2^H ≤ 2^(-2Cn) / 2.

For n ≥ 1 the height is at most (2C + 4 + 7η)n. Since δ − 7η > 0, the ratio
n / (2^(δ−7η))^n tends to zero. Thus 36H ≤ 2^((δ−7η)n) eventually. The intersection of the
two eventual conditions with the frequently forbidden widths yields a contradiction at
μ = 1/2^(Cn), using both inclusive caps exactly. All constants close.

## 4. Evidence and scope

| Input | Revision or SHA-256 |
|---|---|
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| constantterm-gln | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| alpoge-anon-claude, project 12 | `d4095ece07abc1a29b3b774a14932f72dc158b13` |
| Frozen.lean | `cf3b903bd50273311dca4b004a32a593ed0adcf487e3fcd4956f3a240c5d3b2b` |
| Proof.lean | `086c2017cc1e198badd5a9e2113b9046eddc3cb704ed752a86e4a01c63e321fa` |

Gate 1 checked the original consumer in GLN `SupportingFunctionalsPrice/Main.lean:68–115`
and the native ALP12 supplier in `DyadicCycleLowerBound.lean:8–11`. The controls at
`Frozen.lean:18–66` use n = C = J = 1, p = 0 and h = 4. The contraction is −1/4.
The carry D attains error 1/4 at every label. The zero carry fails at 0000 with error 3/4
for this same table. The boundary control instantiates the actual predicate at equality.
These controls test the finite instance. They supply no universal premise.

The proof uses the GLN near-span and rounding lemmas in `PlanarCrossing/ApproximateSpans.lean:15–89`
and the ALP12 approximation monotonicity lemma in `DyadicFourCycleTable.lean:64–66`.
The source paths for these and the two application theorems are recorded on the card.
The source checks, module pins and final trace are recorded in `FINAL_CLOSURE.log`.

The single local bridge replay in `REPLAY.log` repeats the Gate 1 lock.
`leanchecker -v --fresh` replayed each module in a fresh kernel. The audit covered
private declarations as well. All seven printed axiom lists are exactly
`propext`, `Classical.choice` and `Quot.sound`. The checker refused its deliberately
invalid helper, recorded `NEGATIVE CONTROL OK` and ended in `REPLAY OK`.
The checker’s transcript validator accepted the delivered source bytes.

A separate Lean driver imported the replayed proof and checked the stored term
`Frozen.adapter frozenCore` at type `GaussianFoundations.Cost.SwapArrayLowerBound`.
It followed kernel types and values, including opaque values and recursor references.
Counts include each root. The local application accounts for one module in the last row.

| Root | Constants | Modules |
|---|---:|---:|
| Unchanged GLN consumer | 42,352 | 1,530 |
| Conditional adapter | 65,006 | 2,207 |
| Bridge proof | 23,815 | 934 |
| Closed application | 65,103 | 2,210 |

The consumer and adapter traces agree exactly with Gate 1 by owner, name and direct-reference flag.
The bridge proof depends on neither native proof. The closed application reaches
`ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound` and the original
`swapArrayLowerBound_of_claim`. Its closure is the union of the bridge and adapter closures
plus the application root. The proposition `GaussianFoundations.Seed.Claim` is present.
The proof `GaussianFoundations.Seed.claim` and module `GaussianModel.Foundations.PlanarCrossing.Main`
are absent from the environment and all four traces. `FINAL_CLOSURE.log` records the checks and hashes.

The result covers this implication and its application. The converse belongs to the earlier
direction of the comparison. Independent post-replay specification review is separate.
