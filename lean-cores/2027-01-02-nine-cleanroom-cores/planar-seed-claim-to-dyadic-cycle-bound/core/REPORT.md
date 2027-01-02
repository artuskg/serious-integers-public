# From the planar crossing obstruction to the dyadic bound

Internal research row (seed claim to root). The local source baseline is c3c92511daa3be7e2aeb89cc0b7ee64d8822569e.
The direction under test is §2.2 of an internal research report. It uses neither of the native dyadic lower-bound proofs.
The implication has one input, GaussianFoundations.Seed.Claim. There is one dyadic target, including its renamed GLN twin.

## 1. Sources and scope

* GLN 9924a353b78b2920c20fdf585ae0e302d6206451, GaussianModel/Foundations/PlanarCrossing/Defs.lean:7–39 and Main.lean:17–20.
* ALP12 d4095ece07abc1a29b3b774a14932f72dc158b13, project 12, under src/P/Framework/TensorValuations. DyadicCycleApproximation/DyadicFourCycleTable.lean:11–30 defines the target. LiouvilleFlats/NonemptyLiouvilleFlatCertificate.lean:13–14 consumes it. The native proof is DyadicCycleApproximation/DyadicCycleLowerBound.lean:10–11. The application in src/P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean:9–11 supplies this last proof to the consumer.
* The single frontier search located two internal claim records, R1 and R2. R1 gives the two directions on paper. R2 makes the reverse substitution in the GLN model. The present direction starts at the planar obstruction. It uses neither the three-tree NoCrossing reduction of one internal row nor the signed-area enumeration of two others. The missing hypothesis in an earlier internal attempt was a cap on integer port entries. Without it one edge-free product packs the four labels into the binary exponent. Here SignType restricts each port to −1, 0, 1. The separate divisor exponent h stays arbitrary.

The two full slices in pins/ preserve the pinned bytes. The only difference in the compiled ranges is removal of the simp tag on GLN line 9, a lemma proved by reflexivity. The local checker forbids attributes. All definitions, including the record and projection orders, are byte-identical within the new namespace.

## 2. Endpoint control

At N = C = J = 1 the split p = 0 and h = 4 give one negative port and three positive ports, with all entries constant at their port. Four products of −1 give L = −1/4. With Z = D the signed error is 1/4 − D/2, attaining both endpoints. With Z = 0 the all-zero label gives 3/4. The same test exercises the division in the contract and the non-strict endpoint in HasDyadicCycleApproximation.

## 3. The source boundary

The byte and module checks are reproducible from the checkout root with the supplied sources.py under the 8000 MB wrapper. SOURCES.log records both full pins, both slice hashes and the hash and body of the consumer. Every visited source file was checked against its Git blob. The census follows text imports to the Mathlib boundary, counting each local file once and counting physical lines. It excludes this return's adapter and proof.

| Imported root or union | Files | Lines |
| --- | ---: | ---: |
| GLN planar claim | 78 | 12,551 |
| ALP12 native dyadic proof | 342 | 43,639 |
| GLN NoRingIdentity twin | 342 | 43,639 |
| ALP12 certificate consumer | 131 | 16,082 |
| Intersection of native and consumer | 99 | 12,073 |
| Native outside consumer | 243 | 31,566 |
| Native with consumer | 374 | 47,648 |
| Planar with consumer | 209 | 28,633 |

The resulting source difference is 165 files and 19,015 lines. It measures neither kernel dependencies nor build time. In particular, counting all 342 native files as avoidable would charge 99 unavoidable imports twice.

The unchanged certificate constructor receives a proof of DyadicCycleLowerBound as its argument. The proof text applies DyadicCycleLowerBound.maxConditionMemUniv (DyadicCycleApproximation/MemConst.lean:53), MaxCondition_2.finsuppEqAdd (LiouvilleFlats/EuclideanSpaceSingle.lean:14) and FlatCondition_2.flatCondition (LiouvilleFlats/GetIntegral.lean:77). No native lower-bound theorem occurs in that import closure. It is the closed application that changes. The bridge compares the unbundled predicates by reflexivity and repacks each imported table, preserving p, hp, h, the table, J and the integer array, before calling the original consumer on the transferred root.

## 4. Adversarial computations

STRESS.log comes from stress.py using integers and exact fractions. All 81 local sign tuples passed. For an asymmetric signed family at N = 2 the expanded values agree on every label at p = 0, 1, 2. Joining the last port to ab instead of cd breaks 0, 172, 64 labels respectively. Joining it to bc instead of da breaks 126, 159, 0. The two zeros are expected when the affected wires are singletons.

For a stronger carry test set N = 1, C = 2, B = 1, η = 8 and use eight terms. All have constant hidden entries. Each visible label is unrestricted or a singleton at each vertex. Four positive h = 4 singletons supply D/4. A negative h = 0 singleton at 0010 supplies −4 there. A negative h = 6 unrestricted term contributes −1/16 everywhere. Two opposite h = 4097 singletons cancel across the two splits. With Z = 4 at 0010 and zero elsewhere the native error is exactly 1/16. The two near errors are 3/16 and 1/4. Dropping Z and using the scaled sum to approximate D costs 65/4, exceeding tolerance 1/2. Also D lies outside the rational line generated by D − 4Z alone, by comparing 0010 and 0000. This breaks that one-row reconstruction. It does not exclude other possible near points.

## 5. Map and proof

The locked statement is the implication Claim → DyadicCycleLowerBound. This direction alone is formalized. CLAIM.md spells out the quantifiers. No use of a native lower-bound proof, number-field statement, GLN crossing proof or conjectural intermediate result is made in the cleanroom argument.

### 5.1 Quantifiers and constants

Suppose the dyadic lower bound fails. For arbitrary real η > 0 and real B choose δ = η/2 and a natural C > max(B + 1, 0). Failure at these fixed parameters says that it is not frequent that every permitted table count fails. Filter.not_frequently gives eventual existence of a permitted J and witnesses. The choice of J, the tables and Z can depend on n. Intersect this event with n ≥ 1 and n ≥ N for a natural N > 8/η. These are the only extra tails in Proof.lean:193–211. In particular the argument does not divide by the width at zero.

Write q = 2^(Cn), λ = 1/q, ε = 2^(−Bn). At each such width the approximation has |λD − L − Z| ≤ 1/q² at every entry. The power identity uses Cn·2 = 2Cn with natural exponents (Proof.lean:213–225). Here L is the sum of the actual contractions.

### 5.2 Signed contraction to thin dictionary

At one port take the Boolean indicators for the values +1 and −1, with coefficients +1 and −1 respectively. Both indicators vanish for a zero port. Distributing the product of four such sums gives 16 masks m, each with coefficient the product of the four signs. For each table and mask, use lengths 2^p, 2^(n−p), 2^p, 2^(n−p), 1, 1 in ab, bc, cd, da, ac, bd order. With i,k,l,j denoting ab,cd,da,bc, the signed ports see (i,l), (i,j), (k,j), (k,l). The Boolean ports see (l,i), (i,j), (j,k), (k,l), each followed by a singleton. The first and third functions reverse those arguments on calling the signed table. Finset.sum_comm_cycle moves j in front of k and l without changing which ends share an index. The coefficient in the real span is the sign product divided by 2^h (Proof.lean:3–72).

Take θ = p/n separately for each table. The supplied p ≤ n proves both the subtraction cast and θ ≤ 1. The two singleton bounds use ηn ≥ 0. The finite image of all table-mask pairs has size at most 16J ≤ 2^(ηn) because ηn ≥ 8. Duplicate arrays remain usable in the linear combination even though the image counts each only once. Neither a common split nor any bound on h is needed (Proof.lean:74–137).

### 5.3 The integer carry

Since (C−B)n ≥ 1, we have 2/q ≤ ε. With |D| ≤ 1 and q ≥ 1 the two real approximations satisfy

    |Z − (−L)| ≤ 1/q + 1/q² ≤ ε
    |(D−qZ) − qL| = q |D/q − L − Z| ≤ 1/q ≤ ε.

Proof.lean:139–165 establishes the rate and inequalities. In twoPoints, nearZ at lines 178–179 uses −L. The second point Y = D − qZ uses qL at lines 180–183. Both approximants are in the very same real span. Lines 184–191 place Z and Y, now cast to the rationals, in nearSpan and recover D = Y + qZ there. This is the use of Z that prevents losing an unbounded integral carry. Section 4 tests precisely that step. No height or norm bound on the integer array is assumed.

Thus crossing is built for every η and B, contradicting Claim. This proves the implication. Its application to an actual certificate requires both the concrete planar claim and the ALP12 constructor. The cleanroom Consumer takes the certificate type and constructor explicitly. Only the bridge supplies those imports.

## 6. Verification boundary

The cleanroom core uses only selected Mathlib modules at d13f23b7 with Lean 4.34.1. Frozen.lean:78 is the statement. Lines 80–82 and 132–134 are the conditional application. Lines 84–130 test the signed approximation domain. The controls do not instantiate the universal premise. GATE1.log records the fresh pre-proof replay. The coordinator recorded the lock externally and gave pre-proof clearance before Proof.lean was started. The proof uses no upstream objects.

### 6.1 Dependency driver

A separate local check imported the cleanroom Proof and Lean and compared Frozen.adapter against the application Trace19.applied of type Frozen.Consumer defined by Frozen.adapter frozenCore. The traversal in bridge/Dependencies.lean was run with just that substitution for the consumer name and the cleanroom driver header. CLEANROOM_DEPS.tsv retains the owner rows for Frozen, Proof and LocalApplication. The final Boolean in each DEP row marks a direct reference by the root. The TOTAL rows include the roots and all transitive library references, including those omitted from the excerpt. The application reaches frozenCore and the private twoPoints, while the unapplied adapter reaches neither. These are local diagnostic results only.

### 6.2 Concrete consumer pending upstream replay

bridge/Frozen.lean:120–139 uses GaussianFoundations.Seed.claim and the original fully qualified certificate theorem. Its text, imports and source slices are checked. It has not been elaborated against the upstream objects here. The real ALP12 kernel dependency lists and the post-proof blind specification verdict remain pending. No inference about either follows from the source counts or the local diagnostic. No upstream build or cloud operation ran locally.

For Spot run 2, bridge/README.md describes the separate bridge lock, reuse of Proof.lean and the two runs of the traversal by bridge/compare.py. One environment imports the real constructor and its native supplier. The other imports Proof from the bridge replay. Each records the unchanged constructor and its closed application separately, checks the absent module, verifies the proof depends on the intended supplier and compares the bare consumer sets. The native proof serves only as a comparison control. Each closed application uses a single supplier.

### 6.3 Local receipt

The unmodified checker under the 8000 MB wrapper with the local-safe flag completed both fresh replays and its negative control. REPLAY.log is the complete lock transcript. The audited axiom list of frozenCore is exactly propext, Classical.choice and Quot.sound. The same list appears on all six printed interface rows.

    LOCK 9e69137161facfb0ebd4bb0a6d3ed80274aee0d50f2e33c4982e321ef08146c6 cleanroom
    Proof 33628456536a572b7dc42ce9ace993af741c0a57c933d4e3f9c629bfba486308
    REPLAY OK

L1 below is a standalone implication with no undischarged lemma outside its statement. O1 records the independent upstream application and comparison, including both actual suppliers and the baseline proof. The source-level bridge is ready for that run.
