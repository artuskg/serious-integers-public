# The calendar sign and the ALP14 callback

The locked proposition has seven conjuncts. `frozenCore : Frozen.Statement` proves all seven. The closed term `Frozen.adapter frozenCore : Frozen.Consumer` supplies the sign callback to the unchanged `expEqPow_2`. The result concerns this callback and its conditional consumer. The matrix is an input to the sign theorem. Neither the existence of such a matrix for every field nor the universal hypotheses of the consumer have been discharged here. No claim about the separate endpoint problem, a whole archive theorem, independent specification alignment or graph promotion follows.

## Mathematical scope

For every finite Galois number field `M` and every `D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M)`, the single extra assumption `∑ σ, D.aevalIdentity_4 0 σ = 0` gives `StarRingEndCondition (D.aevalIdentity_4 γ)` for all real `γ`. This tests every complex function on the Galois group under left multiplication, including at zero frequency. The proof chooses places on `M` internally and obtains an actual calendar.

| Locked obligation | Proof.lean | What is checked |
| --- | --- | --- |
| `FiniteLaw` | 3–98 | The contraction to the rational prime, the equivalence of fibres and the arithmetic Frobenius lift identify the exact quotient of counts. The discriminant branch is zero and every natural power, including zero, is allowed. |
| `PrimeBridge` | 132–211 | Translation of the supported BV integral cancels the exponential twists. Reindexing the convergent prime sum gives the native normalization for signed tests. |
| `PoleProducts` | 99–130 | The two reciprocal endpoint differences and log lengths are paired in their original orders, with opposite exponential factors. |
| `Accounting` | 213–404 | Joint translation of time and right translation of colours preserve the powered left label. Both prime cross terms and the two pole terms are paired. The diagonal cancels using `Slot.prime_down`. The identity includes the compulsory anchor and the budget uses `C.C + 22`. |
| `Expansion` | 1188–2472 | Polarization at positive damping, compact limits, weighted summability and a uniform finite approximation for the full closed width square. |
| `Selection` | 406–1176 | A finite product of probability rows with an omission choice and four common phases converts the budget into an estimate for an arbitrary complex probe. |
| `Sign` and the conjunction | 1177–1186, 2474–2475 | `assemble` specializes the proved estimates using `primeConditionPrimeDiscr`, `Calendar.exists_calendar` and the given zero total. |

### Uniformity and orders

The two auxiliary bands at 1 and `1+x` share support in `[0,x+2]`. Their sum and both separate tests enter the pinned explicit formula. The calculation uses the positive Fourier exponent and `D.hCoefEqStarRingEnd`, including coincident colours. `smoothLimit` recovers the exact growing and decaying products at fixed gap. `polarizedBand` fixes both signs and the factor `1/π`.

For `w(t) = 1/(1+|t|)²`, `strips` and `varTail` dominate the weighted absolute real logarithmic derivative on integer unit intervals by a summable sequence independent of small positive damping. The pole kernel obeys the same qualitative condition. `specD` uses analyticity, nonvanishing at 2, and the local order estimate. `chooseBox` places the endpoints away from all exceptional ordinates. Subtraction of the finitely many Poisson kernels leaves a uniformly bounded remainder on each chosen interval. Rescaling the kernel gives mass π at each interior point.

The dominated limits `boxLim` and `variationLim` apply to the signed and absolute integrals. For the latter the difference between the absolute integrand and the nonnegative Poisson sum is bounded in absolute value by the regular remainder's absolute value. Thus every finite sum of nonnegative weighted orders is bounded, giving `ordersSum` and then `thetaSum` for each colour. This argument allows shared zeros, arbitrary cancellations and arbitrarily close subcritical zeros. It does not assert uniform bounds on the full complex logarithmic derivative as damping vanishes.

The compact regular integral tends to zero by Riemann–Lebesgue. Dominated convergence for the difference of two width choices gives joint convergence as the gap grows and the widths approach any point in the square. Compactness makes the threshold uniform. The absolute tail estimate controls extra frequencies in any sufficiently large finite superset. `summedApprox` first takes the damping limit for fixed widths and gap. Reflection of the combined coefficient via `finsuppIdentity_8` and of the band factors makes the symmetric sum real. `expansion` then gives the complex norm bound for a single symmetric finite set containing zero and all requested frequencies, with one threshold at least 3 for every colour and both widths in `[0,1/100]`. The locked claim is qualitative and supplies no numeric rate.

### Selection

Choose a spacing avoiding the finitely many nonzero frequencies and their differences from the selected frequency. Dyadic multiplicities ensure `1 ≤ t * amplitude t (n t) ≤ 2` at all sufficiently late times. The anchor is retained in the estimate for every sampled plan. At lines 852–855, the four signed real and imaginary choices realize the four roots of unity. In `avgScore` at lines 1067–1095, a single `k : Fin 4` is fixed for the full product of independent rows. Only after summing out those coordinates is the common phase summed over. This recovers the complex autocorrelation. The zero-total premise removes the constant term even when the selected frequency is zero. For a negative probe, telescoping bounds the unwanted harmonic geometric sums uniformly in their length. The selected term then forces unbounded growth of the weighted inner sums, contradicting the averaged budget by divergence of the harmonic series. The abstract selection proof uses the stated budget, uniform approximation and central total, without an additional reflection or sign assumption.

## Consumer and remaining hypotheses

`Frozen.lean` lines 118–140 give the real target and adapter. In the pinned source `expEqPow_2` takes `hE` at lines 89–90, constructs `D` at 104, calls `hE D h0 hnn` at 122 and passes the result at `γ` to `hpos` at 147. The adapter supplies `fun D h0 _ γ => sign M D h0 γ`. The previous caller at lines 46–49 of `ArtinConjecture.lean` used `aevalIdentity_278` and `hQ`. This proof replaces that argument. The original theorem and its source bytes are unchanged.

The seven universal parameters of `Consumer` remain explicit implications in their original order.

1. `NumberFieldDifferentiableCondition` supplies analytic continuation and growth for the modulus data.
2. `NumberFieldIsGaloisCondition` supplies reciprocity data for Galois characters.
3. `NumberFieldDifferentiableCondition_2` supplies the completed zeta functional equation.
4. `ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf` supplies zero-free regularized zeta continuations for all number fields.
5. `FiniteDimensionalCharZeroCondition_2` supplies the power sum for induced one-dimensional characters.
6. `SubgroupZpowersCondition_2` supplies the cyclic subgroup formula.
7. `SubgroupCardCondition_2` supplies the mean of an induced character.

The finite family of subgroups, one-dimensional characters, integer coefficients and `χ` are still parameters. The consumer still requires the decomposition equality, `ArtinLSeriesCondition_12 χ` and a natural `m` with the prescribed mean. It returns an entire function with the stated zero-location property in the positive half-plane and the exponential identity on `Re s > 1`. The paper's definition nodes D8, D5, D9 and D10 identify the analytic parameters, character identities and sign, Euler logarithm and positivity test, and conditional matrix construction. The graph card links these suppliers. `FINAL_CLOSURE.log` gives the file and constant list for all direct upstream references from the reachable declarations, and the transitive project owner counts.

### Controls

- `satisfier` constructs the joint matrix, zero total, nonnegative totals and calendar under those same seven universal premises, with a compiled specialization to ℚ. `arithmeticInput` independently gives a calendar, the clean prime 2 and total Frobenius weight 1 over ℚ unconditionally.
- `excluded` disallows the anchor as a moving slot and rules out zero total for the constant-one coefficient.
- `boundary` proves anchor mass `1/3` and `shape 0 0 ≠ 0`. The three control examples elaborate with the original file.

## Pins, replay and closure

The local bridge used Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. A single pinned dependency path served both trees. Direct Lean compilation in scratch used 834 OAI modules and 94 ALP14 modules checked against their pinned Git blobs. No upstream build script or Lakefile was executed.

- `ext:openai-math@0364b3e06d1c3b91010358658966a9ae79491f15:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/Bands/Calendar.lean`, lines 39–76 and 251–256.
- `ext:openai-math@0364b3e06d1c3b91010358658966a9ae79491f15:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/BandsTransform.lean`, lines 51–77 and 130–151.
- `ext:alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/14-l-function-zeros/src/P/ArtinLFunctions/ExplicitFormula/IicExpEqExp.lean`, lines 101–109.
- `ext:alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinLSeriesFactorization/ExistsDifferentiableExp.lean`, lines 87–95, 104–122 and 147.
- `ext:alpoge-anon-claude@d4095ece07abc1a29b3b774a14932f72dc158b13:projects/14-l-function-zeros/src/P/ArtinLFunctions/GaloisRepresentations/ArtinConjecture.lean`, lines 46–49, for the original caller only.

The Gate 1 statement, transcript and types match the independently locked copies. `TYPES.txt` records `#check` and `#print` for all 25 named Frozen declarations. The complete development pass is `dev/runs/0059.lean`. Earlier attempts and diagnostics remain in `dev/runs`. The last repair proved that conjugation fixes 2 in the reflection of the Mellin factor.

The official `--lock cedeba4be203a71e71acbb490da2d00739a40b579fd61dde5ccfca29ba9e2a97 --local-safe --mode bridge` run used a 36,000 MB process-tree cap and the exclusive local slot with `-j5 -M32768`. Both `Frozen` and `Proof` passed `leanchecker -v --fresh`. The checker audited private declarations and printed seven axiom rows, all confined to `propext`, `Classical.choice` and `Quot.sound`. Its hidden-`sorry` negative control was rejected as required. `REPLAY.log` ends in `REPLAY OK` and the independent transcript parser returned the original lock. The SHA-256 of `Proof.lean` is `0c12bfebc73dc78702633fcae472d5573dbf2f243d596ecb23aa3c84a83c68af`.

The build and trace data remain under [path withheld] Gate 1 used `gate1/replay-8i4pelh9` and the official lock run used `official/replay-5e1n6l11`. The separate query `FinalDeps.lean` imports the latter's objects and follows checked constant references recursively with private declarations visible.

| Checked root | Distinct constants | Owners |
| --- | ---: | ---: |
| `expEqPow_2` | 82,421 | 2,575 |
| `Frozen.adapter` | 112,956 | 3,359 |
| `frozenCore` | 139,529 | 4,047 |
| `Frozen.adapter frozenCore` | 141,978 | 4,156 |

The application reaches every constant of the original consumer. Its closure equals the union of the adapter and core closures plus the local application declaration. The core reaches neither the consumer nor its universal conditions. None of the controls is used in the application. The checked environment lacks OAI `P1.Location.Sign` and the old ALP14 `ExplicitFormula.AevalIdentity` proof. There is no path to `Location.nonneg`, `aevalIdentity_278`, an individual Artin holomorphy proof or a prime-grid sign supplier. The two imported ALP14 `ArtinHolomorphy` files define data and conditions used by the consumer. Neither supplies a proof to the core. `Matrix` imports the module defining `PowerSeriesCondition`, but the application has no dependency on that predicate or on any constant owned by `P.ResidueBoxFamilies`. `FINAL_CLOSURE.log` records the query, input and trace digests and these checks.

The OAI closure includes the signed-order definition, identification, reflection, star and summability results. In particular, the five reached constants of `P1.ArtinSigned` listed in the log give no nonnegativity theorem. The query resolves 42 direct project supplier files and 898 transitive project owners. The full kernel rows are retained in `Trace.02.tsv`. The first trace produced no usable rows while formatting its output as one Lean message and was stopped. The successful query streamed the same traversal directly to a file. This changed only trace output handling, after the official replay had completed.
