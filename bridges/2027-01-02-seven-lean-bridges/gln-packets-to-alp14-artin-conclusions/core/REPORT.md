# R9 · The marked cover supplies both ALP14 conclusions

## 1. Result and interface

`Proof.lean:428–435` proves `frozenCore : Frozen.Statement`. Applying `Frozen.adapter` gives `Frozen.Consumer`, the conjunction of `ArtinLSeries.RegularizedArtinGRH` and `ArtinLSeries.NumberFieldDifferentiableCondition_3`. The statement is universal in the model, Θ and the cover N. Its three arguments after N are `ArithmeticPackets N` and two implications out of `AllRegularizedZetaZeroFreeRightOfHalf`. The proof constructs that common antecedent.

The requested name `Frozen.proof` conflicts with the certifier. `tools/check_frozen_lean_core.py:82–100,191–199` requires the exact last declaration `theorem frozenCore : Frozen.Statement := by` and checks ownership and type. The file uses that name, imports only Frozen and makes every helper private. The Gate 1 specification and checker are unchanged.

The transfer follows §§2, 4, 7.1 and 7.2 of an internal research report. The zeta and Artin cases share an induced-character argument. Section 7.1's product comparison is performed using ALP14's equality of absolutely convergent logarithmic series and its Euler-product theorem. There is no extra premise on the ramified places, the Euler factors, a completed L-function or the prime weights.

## 2. From one marking to rational primes

**Input.** `Frozen.lean:56–105` takes the model, Θ, N and marking together from `Fields.exists_trueFrobenius`. On those very data `markedPackets` uses `Integers.fieldOfIntegers.2`. In `commonPacket`, one extension precedes every quotient. The steps `exists_quotient`, `Restricts.lift`, `likely_iff` and `exists_of_likely` give the cofinite arithmetic condition, with the same sequence as the analytic product. The only analytic projections are `holomorphic`, `riemann` and `hasProd`. The two implications supplied by the adapter are `ArtinLSeries.Classical.cardGalDeduction` and `ArtinLSeries.Classical.deductionInProof_7`.

**Actual use of the argument.** `specializePackets` (Proof lines 230–261) destructures the supplied packet once. For every surjection r from GalQ onto a finite group H with open kernel it constructs the continuous position-preserving surjection (t,σ) ↦ (t,rσ). The kernel of the position map on the target embeds into the discrete H by `Flow.snd`. The GLN lemmas `lie_iff` and `noSmallSubgroups_of_injective` give the Lie test. From that quotient's `Hyp` the proof uses both the representation and arithmetic clauses. It lifts a conjugator through r and applies `IsFrobenius.conj`, obtaining rσ = g(p) for cofinitely many primes with g(p) the second coordinate of the original Fr(p). Both k and g precede all representations. The transfer uses no further geometric fields of the packet.

**Matrices.** `matrixFixed`, `matrixDet` and `fromHyp` (146–169, 187–219) represent ρ in a finite basis and compose with the surjection from the position kernel. The common kernel of π(x) − I is the basis image of ρ.invariants by `LinearMap.toMatrix_mulVec_repr` and surjectivity. Its dimension is preserved by `LinearEquiv.finrank_map_eq`. The determinant comparison uses `LinearMap.det_toMatrix`. Phase changes only the real coordinate by `Flow.phase_apply` and `Flow.snd_real`. The injection of the cutoff primes into all primes and `Function.Injective.hasProd_iff` pad the missing terms by 1. These arguments include dimension zero.

**Restriction.** `restrictionKernel` and `restrictFrob` (126–143) work for any Galois number field M over ℚ. Embed M into Qbar by `IsAlgClosed.lift`. Restriction is surjective by `AlgEquiv.restrictNormalHom_surjective`. Its kernel fixes the finite-dimensional image by `AlgEquiv.ker_restrictNormalHom` and `IntermediateField.fixingSubgroup_isOpen`. Contracting the prime of Qbar and using `AlgEquiv.restrictNormal_commutes` gives the p-th power congruence for integral elements of M. The exponent remains p throughout.

## 3. Euler factors and continuation

**Good places.** In `rationalSeries` (276–323) the norm bijection `normPrime` uses `idealAbsNorm_8`, `injectiveGtIdeal` and `idealEqP_2`. Intersect the eventual arithmetic condition and cutoff with exclusion of the finite set from `heightOneSpectrumDvdDiscr`. At these rational ideals, `fullFactor` (72–104) uses `Arithmetic.liesOver`, `HermiteCondition.isPrimeIffIdeal` and `isArithFrobAt_iff`. Applying `ExpandCondition.powIff_21` at **j = 0** to each inertia element forces it to equal g⁰ = 1. Thus the inertia invariants are the whole space. The equivalence `LinearEquiv.ofTop` and `LinearMap.det_conj` certify the full determinant as an `IsEulerFactor`.

**Exceptional places.** At places where the full-factor argument is unavailable, `existsIsEulerFactor` supplies the genuine factor. `factorUnit` (106–123) proves that the endomorphism on inertia invariants has finite order by taking powers of its action inside the ambient space. For both families `finiteOrderUnit` and `packetUnit` (45–68, 175–184) use |p⁻ˢ| < 1 and `hasSumEqLinearMap` to identify the inverse determinant with a nonvanishing exponential. Holomorphy follows from the finite determinant expansion and inversion. With D the padded inverse packet factors and Q the actual inverse Euler factors, `changeFactors` (4–42) multiplies the numerator by

    ∏ over v where D(·,v) ≠ Q(·,v) of Q(s,v) / D(s,v).

This finite product is a unit throughout Re s > 0. It inserts each missing factor and cancels each spurious one. `hasProd_prod_of_ne_finset_one` and `HasProd.mul` preserve the unconditional product. On Re s > 1, uniqueness against `hasProdGtIdeal` identifies the corrected value with the exponential of ALP14's `artinLSeries_6`.

**Induction and §4.** `inducedSeries` (327–341) takes M from `isAlgebraicIdentity`, containing the given tower L/K. `characterEqFinrank` applied to `submoduleCharacterIdentity` supplies a representation τ of Gal(M/ℚ) whose character is `galInProof_5 M ρ` and whose invariant rank is exactly that of ρ. The identity `unfoldEqInProof_13` transports the entire logarithmic series on Re s > 1. In `zetaInput` (345–369) take L = K and the trivial complex line. This induces the transitive permutation character. The original trace and invariant rank are both one. By `expEqDedekindZeta` the numerator equals (s−1)ζ_K(s) on Re s > 1. Its holomorphy and zero restriction give the required nowhere-zero continuation on Re s > 1/2.

**Sections 7.1 and 7.2.** For *every* given ρ and system P, `rightArtin` (371–381) combines `inducedSeries` with `hasProdGtIdeal ρ P hP` on the original K. The quotient implication at that same ρ and P gives f,g with the same exponent. In `glue` (384–426, adapted from the gluing proof in that report), product uniqueness near 2 and cancellation of the nonzero denominators give f = Fg there. The analytic identity theorem on the convex open right half-plane extends the equality. Use F throughout that half-plane, including at every common zero, and f/g elsewhere. Every zero of g has real part 1/2, so the second formula works in a neighbourhood of every point outside the half-plane and agrees on the overlap. The entire result inherits F's zero restriction. The other implication applied to the same zeta input gives the entire zeta conclusion directly.

## 4. Route and replay checks

**Zero Hecke bypass in the transfer.** A separate Lean diagnostic imported the official replay's Proof.olean and checked `Frozen.adapter frozenCore : Frozen.Consumer`. It traversed distinct constant names starting at `frozenCore`, including private helpers. For each name it read the kernel entry from `env.checked.get` with exporting disabled, followed `ConstantInfo.getUsedConstantsAsSet` (types, available values and inductive metadata) and obtained the owning module via `getModuleIdxFor?`. No name or owner was missing. The two roots below were traversed separately.

| Root | Reachable names | GLN names | GLN Hecke subtree | GLN Assembly.RiemannHypothesis |
| --- | ---: | ---: | ---: | ---: |
| `frozenCore` | 79,575 | 1,146 | 0 | 0 |
| `Frozen.adapter` | 147,477 | 26,975 | 746 | 3 |

The transfer reaches `specializePackets`, `fromHyp`, `rationalSeries`, `inducedSeries`, `zetaInput`, `rightArtin` and `glue`. Its Frozen declarations are Statement, ArithmeticPackets, Hyp, RightProduct, localFactors, fixedDim and their generated auxiliaries. It does not call the adapter or any control. The uses of `packets` at lines 431 and 435 both come from `specializePackets hp` at line 430. The direct dependencies include `hasProdGtIdeal`, `unfoldEqInProof_13`, `characterEqFinrank` and `expEqDedekindZeta`.

**Upstream qualification.** The fixed adapter already depends on rational RH. A breadth-first walk from `Frozen.adapter` traced `markedPackets → Integers.fieldOfIntegers → Integers.instCurveTheory`. At GLN `Integers/Main.lean:32–33` this instance uses `c.hasZeros (Join.weilBound ℚ).zeta`. The two reachable declarations owned by `Hecke.Main` are `WeilBound.zeta` and `WeilBound.dirichlet` (lines 16–18). The three owned by `Assembly.RiemannHypothesis` are `Join.weilBound`, `instCurvesHaveGraphs` and `instFirstChargedBitModelsExist` (lines 14–18). The last is also reached through `Fields.exists_trueFrobenius`. The general `WeilBound.riemannHypothesis` theorem in `Hecke.Main:23` was absent from both walks. The zero count applies to the new implication. The composed consumer inherits the locked suppliers' dependencies.

The Gate 1 controls are in `Frozen.lean:108–147`.

* `satisfier` chooses a packet for the line quotient. Position log 2 forces Fr(2) ≠ 1.
* `excluded` refutes the identity sequence by the same position at 2, independently of the cutoff.
* `boundary` specializes the good packet to the zero-dimensional representation and checks both the fixed rank and the product at exponent zero.

**Certification.** Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, arm64 Darwin. The pre-proof lock in `GATE1.log` and the archive row agree byte for byte with `REPLAY.log:2`. The official command ran locally from the output directory with the supplied absolute dependency path and no AWS use. Here ROOT denotes the research checkout.

```sh
python3 -B "$ROOT/tools/check_frozen_lean_core.py" \
  --lock a8ec65fe659a77cfa07324cd5ab49cbd6ce6f9ae4f9a99e682482489793ef787 \
  --mode bridge --local-safe --consumers "$ROOT/external/.index/consumers.tsv" > REPLAY.log 2>&1
```

The checker SHA-256 was `824339dfc49a6d896a9684f572c4f7ac9b527b179aa97cfd251747d729e638ea`. Exit status was 0. The complete combined stream in `REPLAY.log:6–19` records fresh replays of Frozen and Proof. The six Frozen rows and `frozenCore` each report exactly `[propext, Classical.choice, Quot.sound]`. The checker also audited private helpers. Its separate hidden-sorry control was rejected (`NEGATIVE CONTROL OK`), and the run ended with `REPLAY OK`. The checker's transcript parser validated the lock and source digests. The proof SHA-256 is `6adf70a58c6f9da7755257a8ab5294cc4b494b5bdee259b2dcad3b24f45f349d`.

The GLN-only consumer census gives the expected `UNCOVERED` advisory for ALP14 (`REPLAY.log:3–4`). The adapter calls the two ALP14 deductions directly at `Frozen.lean:104–105`. `TYPES.txt` was produced with `import Frozen` and only `#print` and `#check` queries, including all named Frozen declarations. The Gate 1 and final Frozen.olean files were byte-identical (SHA-256 `4fae87ee5d1cdb1d3e367a4a8348249f55511448da5594cafdbcc9b2caf6d394`). This is a kernel replay of the locked interface. Independent blind specification review and graph sealing are separate steps.

## 5. Source locations

The source files for all 951 GLN and 413 ALP14 modules in the supplied build graph matched the Git blobs at the following pins. All 1,364 cached module objects were present. The seven Mathlib files listed below also matched their pinned blobs. These checks identify the source texts. The replay used the supplied cache and did not rebuild the upstream projects.

* GLN `9924a353b78b2920c20fdf585ae0e302d6206451`, relative to `GaussianModel/Foundations/`. See `Integers/Main.lean:40–42`, `Motives/NumberFields/Main.lean:21–26`, `Motives/GaloisCurves/Covers.lean:50–58,86–95`, `Integers/Covers.lean:9–21`, `Flow/Constructions.lean:139–158`, `Motives/Arithmetic/GaloisFrobenius.lean:65,110` and `Motives/Arithmetic/FrobeniusInertia.lean:8`.
* ALP14 `d4095ece07abc1a29b3b774a14932f72dc158b13`, relative to `projects/14-l-function-zeros/src/P/ArtinLFunctions/`. The factorization lemmas are in `ArtinLSeriesFactorization/` at `HeightOneSpectrumEqAsIdeal.lean:31–64`, `ExistsGalIsArithFrobAt.lean:35`, `PowIff.lean:16` and `ExpEqDedekindZeta2.lean:110`. Under `GaloisRepresentations/`, see `IsFrobeniusAt.lean:25–38`, `ExistsIsEulerFactor.lean:16`, `HasSumEqLinearMap.lean:32`, `HasProdGtIdeal.lean:41`, `IsAlgebraicIdentity.lean:11`, `MulIdentity.lean:46`, `ExtendedRiemannHypothesis.lean:23–33` and `RegularizedArtinGRH.lean:13–38`. Also see `BrauerInduction/Invariants.lean:178` and `ArtinHolomorphy/ArtinConjecture.lean:7–11`.
* Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. See `FieldTheory/Normal/Basic.lean:233`, `FieldTheory/Normal/Defs.lean:176`, `FieldTheory/Galois/Basic.lean:712`, `FieldTheory/KrullTopology.lean:169`, `Analysis/Complex/CauchyIntegral.lean:710`, `Analysis/Complex/Convex.lean:57` and `Analysis/Analytic/Uniqueness.lean:223`.
