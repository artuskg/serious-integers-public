# A Euclidean tensor flat implies the planar crossing obstruction

`frozenCore` proves the implication fixed in `Frozen.lean:8–9`.

```lean
HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → GaussianFoundations.Seed.Claim
```

`Frozen.adapter frozenCore` has type `GaussianFoundations.Cost.SwapArrayLowerBound`.
The adapter applies the implication to `Dim.final_hasFlat 2` and passes the resulting
claim to `swapArrayLowerBound_of_claim` (`Frozen.lean:11–15`). This closes the
application with no further hypothesis. Its scope ends at the swap-array bound.
The independent specification review is separate.

## The shared private definitions

`Proof.lean` imports only `Frozen`. Lines 4–39 encode the dyadic objects once for
both arguments. A table is a dependent pair with a split p carrying its proof of
p ≤ N, a natural height h and four signed ports. The two pairs of summation
indices have alphabet sizes 2^p and 2^(N−p). The product uses the index pairs
(i,k), (i,l), (j,l), (j,k) in that order and the contraction divides by 2^h.
Every summand may have its own p and h. The whole family and the integer carry
array are chosen before the input x.

Write D for the indicator of x₀ = x₂ and x₁ = x₃. The private lower bound chooses
a real δ > 0 and a natural C. For arbitrarily large N it forbids approximation
of D / 2^(CN) modulo integers with error at most 1 / 2^(2CN) using any natural
J ≤ 2^(δN) tables. The error and count bounds are inclusive. The proof includes
J = 0, and its second implication allows C = 0.

The two earlier proofs supplied the arguments below. Their source hashes and
replay transcripts were checked before adaptation. The private definitions
replace the earlier table type, structure updates and approximation monotonicity
lemma. The four-coordinate domain is written explicitly. The two earlier
conclusions become `dyadicOfFlat` and `claimOfDyadic`, composed at lines 993–994.
The earlier files provide provenance only.

| Source | SHA-256 of the earlier proof |
| --- | --- |
| `oai-bsd-to-alp12/core/Proof.lean` | `6ce5a0906179c1c9703193354de6d8a4506645c43ede0202be15cc4671528a1a` |
| `alp12-to-gln/core/Proof.lean` | `086c2017cc1e198badd5a9e2113b9046eddc3cb704ed752a86e4a01c63e321fa` |

## From the flat to the dyadic bound

1. **Local contraction** (`Proof.lean:43–162`). A separable restriction of two
   side matchings gives the integer numerator. Each port reads just its incident
   wire ends and its own output. The demand uses two opposite wires on 32-bit
   letters. One bijection at all four sites identifies its nth power with D at
   N = 32n and preserves locality.
2. **One source for all normalized functionals** (lines 163–303). Multiply the
   direct sum of the two binary side matchings raised to power 33 by a binary
   diagonal tensor. The source is nonzero and integral. With A and B the two
   binary matching values, the table costs at most pA + (N−p)B ≤ N max(A,B).
   At width one the source power covers N max(A,B) + n log 2. Summing J ≤ 2^n
   tables costs at most n log 2 extra. Zeroing a truncated term changes only its
   scalar. The chosen approximant therefore works for all the required functionals.
3. **Separation** (lines 306–349). Pull the given flat back to the unit square.
   Its side lengths are 1 and its diagonals have length √2. The width bound 4
   gives a source value at most 74 log 2, strictly below the demand value
   64√2 log 2.
4. **Precision and denominator** (lines 351–529). Negating the dyadic bound at
   δ = 1/64 supplies eventual approximants for every C. For positive c and j set
   C = 32c + 1 and take n at least the approximation threshold, j and
   (2C+2)·32·j. Put N = 32n, m = CN and H = 2m + 2N. Scale by 2^m and retain
   heights h ≤ H. Each numerator has absolute value at most 2^(2N), so each
   discarded term costs at most 2^(−m). The original error and all discarded
   terms cost at most (1+J)·2^(−m) ≤ 2^(−cn). The new integer witness is
   2^(m−cn)Z. The common denominator 2^H clears all retained terms and Hj ≤ n².
5. **Contradiction** (lines 531–539). `Ten.supplies_of_liftable` turns these data
   into supply. Modularity would then reverse the strict inequality in step 3.

## From the dyadic bound to the crossing claim

`Seed.Claim` negates `CrossingBuilt`. For each positive real slack and each real
rate, `CrossingBuilt` requires a finite dictionary of thin squares at every
sufficiently large width. Its rational near-span must contain the crossing. The integer points
used to generate that rational span are close to a real span.

For slack η > 0 put u = 2^(ηn). Given at most u thin squares and near-span
membership at tolerance ε ≥ 0, `transfer` (lines 887–916) approximates every
real multiple of D modulo integers. For any natural digit count H it gives

    J ≤ 36 H u^7
    error ≤ 2^(4n) (ε/2) + 2^(2n) u^7 / 2^H.

The six-leg contraction uses one embedding for each shared leg, with zero
extension outside its range. Splitting at ⌊θn⌋ needs at most 3u blocks on each
of ab and cd and 2u on each of da and bc. Each diagonal has at most u labels.
This yields at most 36u^6 blocks per square, and the six original lengths give
the value bound 2^(2n)u^6 (lines 543–741). The integer part of each coefficient
goes into the carry. H binary digits for the fractional part cost at most
2^(−H) in coefficient error, including a zero table for each zero digit
(lines 743–814). For the near-span step, real linear independence limits the
number of generators to 2^(4n). Rounding each coefficient to a nearest integer
gives the factor 1/2 before summing. Aggregation adds the two integer carries
and fixes one table family for every label (lines 817–916).

Given the forbidden widths, take η = δ/8, rate 2C + 5 and
H = ⌈(2C + 2 + 7η)n⌉ + 1. Each error term is at most half of 2^(−2Cn).
Since δ − 7η > 0, the linear factor 36H fits below 2^((δ−7η)n) eventually.
Intersect these eventual count and dictionary conditions with the frequently
forbidden widths. The multiplier 2^(−Cn) gives the contradiction
(lines 918–991).

## Controls and consumer

- **Satisfier** (`Frozen.lean:19–42`). The chosen functional is modular and
  realizes the full Euclidean distance. The same witness gives lengths 1, 1
  and √2 on the origin and the two unit axis points.
- **Excluded case** (lines 44–61). Projection onto one axis preserves modularity
  and the horizontal unit segment. It collapses the vertical unit segment to
  length zero, contradicting the metric equality.
- **Boundary** (lines 67–93). At width and slack one a singleton dictionary
  realizes the crossing. The split parameter is zero and both diagonals attain
  the cap two. The rational near-span condition holds at every real rate,
  including rate one with tolerance 1/2. This tests a finite width only.

The source caller `nonempty_complexityMeasureFamily` passes the bound to
`exists_sizes` in
`ext:constantterm-gln@9924a353:GaussianModel/Foundations/CostComplexityMeasures/Main.lean:26-27`.
That call site was checked in source. The actual adapter uses the theorem at
`ext:constantterm-gln@9924a353:GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean:68-115`
and the supplier at
`ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/DimFinal.lean:14-15`.
The flat argument uses the diagonal lifting theorem at
`ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/LiftAPI.lean:43-46`.
The crossing argument uses rational-to-real transfer and rounding at
`ext:constantterm-gln@9924a353:GaussianModel/Foundations/PlanarCrossing/ApproximateSpans.lean:15-89`.

## Certification and dependency evidence

| Input | Revision or SHA-256 |
| --- | --- |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| openai-math | `0364b3e06d1c3b91010358658966a9ae79491f15` |
| constantterm-gln | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| Frozen.lean | `dbea44d57ccdb4d5c05f40019de1b16ccce80cdfd6078eacaf0d4d7bfe353f80` |
| Proof.lean | `ebc3a7b815085f7ef3645ab414d568471f9476d022c8cf88f7f6a812075a0916` |
| check_frozen_lean_core.py | `824339dfc49a6d896a9684f572c4f7ac9b527b179aa97cfd251747d729e638ea` |

The external lock digest was confirmed before proof work. The output copy
matched its digest and was left unchanged. The 266 openai-math modules
and 13 constantterm-gln modules were checked against Git blobs and local
object receipts. Both phases used the same
two library directories and clean Mathlib library. No upstream script or build
file ran. The first implication and then the combined proof were pre-elaborated
against the Gate 1 object with `-DautoImplicit=false -DwarningAsError=true`
and a 1,000,000 heartbeat limit.

One local certification ran from 2026-12-31 06:59:21 to 2026-12-31 07:31:43 UTC.
The checker used `--lock` with the accepted digest, `--local-safe --mode bridge`,
`nice -n 19` and a 36,000 MB process-tree cap. It replayed `Frozen` and `Proof`
separately with `leanchecker -v --fresh`. The audit included private declarations.
All seven axiom lists contain exactly `propext`, `Classical.choice` and `Quot.sound`.
The deliberately unsound helper failed its audit. The checker exited 0 and its
transcript validator accepted `REPLAY.log` against the delivered sources.
The matching Gate 1 and official lock rows are in `GATE1.log` and `REPLAY.log`.

A separate Lean query imported the official replay objects, compiled the
closed application at its original type and checked its stored value. It
traversed kernel types and values, including private and opaque definitions,
constructors and recursor references. Each count includes the root. The local
application contributes one module.

| Root | Constants | Modules |
| --- | ---: | ---: |
| Flat supplier | 51,665 | 1,700 |
| Unchanged consumer | 42,352 | 1,530 |
| Conditional adapter | 64,831 | 2,101 |
| Proved implication | 37,239 | 1,348 |
| Closed application | 65,096 | 2,113 |

The supplier, consumer and adapter match Gate 1 exactly by owner, constant
name and direct-reference flag. The implication uses the two private steps
without either endpoint theorem. The closed application reaches both endpoints.
Its closure equals the union of the adapter and implication closures plus the
application itself. No control witness occurs in it.

The proposition `GaussianFoundations.Seed.Claim` occurs in the proof. The
lowercase theorem `GaussianFoundations.Seed.claim`, its module
`GaussianModel.Foundations.PlanarCrossing.Main` and all project-12 modules
are absent from the imported environment and all five closures.
`FINAL_CLOSURE.log` records the full list of direct project references, the
query and trace hashes, the object hashes and the replay directory.
The card’s `uses` references cover all 20 distinct project modules referenced
directly by the local declarations in the core and adapter closures.
Pre-proof source checks matched the final trace in `FINAL_CLOSURE.log`.
`TYPES.txt` gives the elaborated types and definitions.
