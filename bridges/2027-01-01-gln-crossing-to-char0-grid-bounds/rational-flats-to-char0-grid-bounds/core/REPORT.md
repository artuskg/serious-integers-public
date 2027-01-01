# Equality wires and grid circuit hardness in characteristic zero

## Result and scope

`frozenCore : Frozen.Statement` proves the fixed-cut conclusion for every characteristic-zero coefficient field from the rational modular-flat family. The input in Frozen.lean:17–18 is exactly the consumer of the bypass, with no assumption on a flat over the coefficient field. This is a conditional theorem. The upstream supplier remains explicit in the grid consequence as well.

For a finite loopless incidence graph with a nonempty edge set, fix a finset C of vertex cuts and natural numbers b and k. Each cut must have at least b crossing edges and k + 1 < √b. There is a threshold N such that for every n ≥ N and every t, membership of the equality tensor in the affine Zariski closure of the specified rank sums implies n^k < t. Parallel edges keep independent labels. Distinct members of C remain distinct summand indices even when they give the same partition of the ports.

The closed statement uses fields in Type. Frozen.cutForField and Frozen.gridForField lift the conditional results to fields in any universe. The statement fixes the natural exponent and strict slope of `ext:openai-math@0364b3e0:lean/OAI/Hierarchy/FixedCutFamilyForcing.lean` lines 25–31. The broader real-exponent assertion, nonuniform ranks and arbitrary lists from the paper are outside the lock.

## Proof

### Rational descent and equation (2)

Frozen.lean:41–104 and Proof.lean:407–421 take the polynomial equations for rational rank sums to the chosen field. Each summand factors through a basis of its column space. A variable for each scalar value lets every rational specialization keep the rank cap, while the identity specialization over the field recovers the original array. A polynomial vanishing at all rational assignments is identically zero. The equality tensor has rational entries and the scalar map is injective, so membership descends to the rational closure. No rational preimage of an individual border point is required.

Proof.lean:4–30 uses the power-span theorem at `ext:openai-math@0364b3e0:lean/OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` lines 45–59. Choose an independent spanning subfamily of the mth coordinate powers. Each such power factors through the map taking a word to its multiset of letters. Hence the family is independent already on the symmetric power of the coordinate set. For D coordinates this gives exactly the bound binom(D + m − 1, m) in (2), with rational coefficients and summands from the rational set.

Proof.lean:32–94 bounds the count by (m + 1)^(D − 1) for D > 0. The powered box stays on the same set Z of sites. Triviality makes nonzero scalar factors free and zero terms have bottom price. The finite-sum overhead per copy is at most W(D − 1) ln(m + 1)/m, where W is the functional's width on Z. This tends to zero at fixed graph, n, t and functional. Thus a common rational price bound holds throughout the rational affine closure for the target of finite price.

### The mixed-cut estimate and equation (5)

Write e for the number of edges, J for the number of indexed cuts, q = ln n and Z for the image of the orthogonal placements. Proof.lean:98–150 pairs the two ports of each edge by an isomorphism preserving agreement at each site in both directions. The equality array becomes a product of independent wires and has price 2e q.

Proof.lean:153–249 constructs a separable kernel from the row and column factors of a rank-r matrix. Its input is the wire of alphabet Fin r. The two factors are local at their respective sites, including coincident sites. For r = 0 the wire price is bottom. For r > 0 the cap r ≤ t gives the bound dist(z,−z) ln t. Teleportation then moves the very same array to the output sites.

Proof.lean:253–337 sums the tangent bound for each distance directly. For a unit vector x and a source site y the inequality (‖y − x‖ − 1)² ≥ 0 gives

    ‖y − x‖ ≤ 1 + ‖y‖²/2 − ⟨y,x⟩.

Place the two sides at z and −z, with ‖z‖ = c ≥ 0 pointing along the sum of the inside directions. This sum has norm at least √b by the orthogonal cut identity. The outside directions sum to its negative. The total distance is at most 2e + e c² − 2c√b. This pointwise argument yields the same quadratic upper bound as the tangent step in §4.3.

Proof.lean:341–384 applies the finite-sum bound over the indexed family and then the closure result from (2). With A = √b q, R = ln t and d = e q, it gives, for every c ≥ 0,

    2c(A − R) ≤ d c² + W ln J.

For n ≥ 2, d > 0. If A > R choose c = (A − R)/d. Otherwise the claimed inequality follows from nonnegativity of the square root. This proves (5) with the stated constant, since the target price L equals 2d.

    ln t ≥ √b ln n − √(e ln n · W ln J).

Proof.lean:386–403,423–445 chooses n ≥ 2 with ln n > e W ln J, independently of t. The loss is strictly below ln n and the slope hypothesis gives ln(n^k) < ln t. Lean's real logarithm at zero is zero. The proof handles an empty family through the finite-sum law and handles t = 0 explicitly before comparing positive arguments. It never assumes J or t is positive. The only functional properties used are triviality and realization of the metric.

### Grid adapter

Frozen.lean:106–182 retains the balanced-family argument with b = (k + 3)², grid side 3b and exponent k + 1. For d vertices and n ≥ 4(d + 1), the cap (3n^k + 1)(d + 1) is at most n^(k + 1). The new cut bound over the algebraic closure contradicts the border circuit hypothesis. Frozen.gridHard supplies fixed hardness at K and at its bottom subfield. Frozen.gridForField passes the latter to the unchanged `ext:openai-math@0364b3e0:lean/OAI/Hierarchy/GridCircuitTransfer.lean` lines 41–51. The result includes VNP membership, nonmembership in VP and the absence of a polynomial border circuit bound for the growing square-grid family.

Neither a homogeneous flat over the coefficient field nor an identification of BSD.Flat.TF with SpectralPlacementPrices enters this proof. SOURCE.md gives the pinned definitions and the comparison with the upstream call. The binary-tree and connected-family consequences are outside the locked theorem.

## Controls and checks

* Frozen.boundary proves an equivalence for every field, aligned parallel-edge cut and alphabet. A full identity minor forces t ≥ n^e even in the affine closure. The column count gives the converse. For nine edges and n = 2, 512 succeeds and 511 fails.
* Frozen.squareTest gives the square of i over ℂ, excludes every rational square root of −1 and expresses each rational target power as a signed multiple of the power at parameter 1.
* Frozen.positiveExcluded excludes every positive characteristic. The ℤ/2ℤ control retains the same cut data and distinct equality coefficients as the rational satisfier.

The independent lock is `84fec2998a77dbfb774e34b8685bc5c0d13fa3e382331ae3ceb4f98abf3bd2b9 bridge`. The proof digest is `05a9223a95faa5101d4c40270144ed28d64329b6f3960ab194fc2ea796e16da7`. The build uses Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and openai-math at `0364b3e06d1c3b91010358658966a9ae79491f15`. The locked file remains read-only. The development compile used automatic implicit parameters disabled, warnings as errors and one million heartbeats per declaration.

### Replay and scope of the evidence

The official bridge replay in REPLAY.log compiled both modules and replayed Proof, Frozen and all imports in one fresh kernel. The checker audited every declaration of both local modules and printed exactly `propext`, `Classical.choice` and `Quot.sound` for all seven roots. It rejected the separate private-helper control containing a placeholder. The transcript ends in `REPLAY OK` and passes the checker's transcript reader against the two source files. The separate AI-performed specification audit is archived alongside this proof in `../spec-check/`.

The first local attempt compiled both modules, then the 8,000 MB cap stopped the fresh replay at a sampled 7,700,185,088 bytes. Re-running the same fresh replay with a 36,000 MB memory cap completed cleanly. It completed in 1,211.021 s with a sampled peak of 8,993,980,416 bytes. Both runs produced byte-identical Lean objects for Frozen and Proof.

The post-import Lean environment for `Proof` contains 11,000 modules: the 10,999 modules imported by `Frozen` plus `Frozen` itself. All 255 OAI imports match the pinned inventory. The closure contains none of Hierarchy.PrimeFlats, Hierarchy.PaperBounds, Hierarchy.FixedCutFamilyForcing or Hierarchy.FixedGridCircuit.

A separate strict elaboration check applied `Frozen.adapter frozenCore` and `Frozen.gridForField frozenCore` at arbitrary field universes. It also inspected the stored calls from the adapter through Frozen.gridForField to the unchanged grid witness and from Frozen.gridHard to Frozen.cutForField. GRID_CHECK.txt records the axiom queries for both applications, the controls and the witness. The applications use the same three axioms as the replayed declarations. These checks used the compiled inputs from the first attempt, compared byte for byte with those from the successful replay.
