# Rational modular flats in every finite Euclidean dimension

## What the kernel checked

The last declaration of `Proof.lean` is `theorem frozenCore : Frozen.Statement`. Its expanded type is

~~~lean
GaussianFoundations.Seed.Claim →
  ∀ N : ℕ, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat
    (EuclideanSpace ℝ (Fin N)) ℚ
~~~

For each dimension a single modular tensor functional over ℚ induces the Euclidean distance on **all** pairs of real points. This is the definition of `HasFlat` in `BSD/Flat/LiftDefs.lean:76–77`. The input `Seed.Claim` negates `CrossingBuilt` in `PlanarCrossing/Defs.lean:34–39`.

`Frozen.lean:26–33` fixes both endpoints. The adapter applies `frozenCore` to `GaussianFoundations.Seed.claim` from `PlanarCrossing/Main.lean:17`. The closed term `Frozen.adapter frozenCore` therefore has type `Frozen.Consumer`. The implication itself takes the crossing claim as an argument. Its dependency closure omits the supplier theorem and the module that defines it.

This proves the all-dimensional implication directly without induction on dimension. The proof changes the variational argument. It minimizes a finite count of nonzero inner products and uses ordinary Euclidean prices at a width chosen by the witness. The paper uses a Rademacher mean, a width of 2N and perturbed prices. The locked theorem leaves the paper's supremum and uniqueness claims, its separate two-point entry, the oblique estimates and the later menu applications outside this formalization.

## Proof for a fixed N

### A starting line

Use the two binary side matchings 01·23 and 03·12 as a menu and 02·13 as the demand. A word of length n splits into p and q positions with p+q=n. The four local signed factors give at most 16 Boolean squares per word term. They share a single thin dictionary. For any slack δ>0 and real C, pick a natural b>C and take m=(2^b)^n. At the scalar 1/m the approximation supplies an integer array Z and a real combination U with

    |D/m − U − Z| ≤ 1/m².

For the crossing array D the integer generators Z and D−mZ are within 2/m of −U and mU respectively. They recover D over ℚ. The rate estimates absorb the dictionary factor 16 and give the required precision eventually. Thus menu supply would imply `CrossingBuilt`. Contraposing `Lift.menu_complete` produces a modular four-point table where the opposite sum of distances strictly exceeds both side sums (`Proof.lean:3–373`).

In particular some pair has positive distance. Its two endpoints realize a scaled one-cube. The private lemma `metric_of_cube` works in any positive dimension. It realizes the table in a complete CAT(0) space, uses `Dim.Plane.inside_cube` on growing boxes and passes to the pointwise limit by closedness of the allowed distances (`Proof.lean:375–476,4890–4905`).

### The discrete minimum

Write `Allowed` for a distance realized by a rational modular functional, using `Dim.allowed_iff`. For the fixed target N, a witness consists of a positive k, an allowed Euclidean k-space and N unit vectors in that space. Count ordered pairs (i,j) of distinct indices with nonzero inner product. Repeating the starting unit vector gives a witness for every N. `Nat.find` minimizes **only the pair count** (`Proof.lean:4907–4920,5016–5025`).

If every off-diagonal inner product vanishes, the map x ↦ ∑ᵢ xᵢvᵢ preserves squared norms by expanding the finite sum. Pulling back the allowed distance proves the target. This includes N=0 and N=1 (`frameNorm`, `framePull`, lines 4921–4956).

Otherwise choose an offending pair (i,j). Replace vᵢ by (1,0) and every other vₐ by (0,vₐ). This deletes (i,j), preserves unit lengths and creates no new offending pair. To see the geometric consequence, consider two isometric sheets f,g of Euclidean k-space in any allowed complete CAT(0) space with d(f(x),g(x))≤1. Projection, simultaneous translation and the quadrilateral inequality give a shift z with

    d(f(x),g(z+y))² = d(f(0),g(z))² + ‖x−y‖².

If r=d(f(0),g(z)) is positive, the corners with coordinates ±r/2 in the two sheets form a scaled (k+1)-cube. Filling this cube realizes the improved tuple, contradicting the minimum. Hence f(0)=g(z). This is precisely the local predicate `rigid k` (`Proof.lean:2704–2803,4957–5015`).

The proof uses **k+1 locally** to test this improvement. In particular an allowed extra orthogonal coordinate would defeat minimality in the clashing case. There is no search for a first missing dimension or a largest allowed dimension, no predecessor premise and no induction or recursive call on N or k to prove flats. The other inductions concern certificates, sums, walks, finite constructions and iteration counts.

### Two independent inputs to the price comparison

Suppose the target distance is missing. The offending index gives N>0. The private lemma `gapAtWidth` takes `missing N` and `rigid k` separately. No relation between N and k occurs in its type.

* From `missing N`, a positive diagonal cost on a saturated binary board would give a scaled N-cube. The proof injects the N coordinates away from a reserved entry and computes distances by symmetric difference (`exp_cost_cube`, lines 1491–1512). Averaging and amplification yield permutations of fixed degree at arbitrarily large sizes. The port and compression constructions give `clock_conclude` at **any** positive rail count k, with rational pace 0 < a < 1/100000 (`Proof.lean:1012–2703`).
* From `rigid k`, compactness gives a uniform directional estimate. The two column menus, radix construction, layer devices and catalytic argument give an eventual elimination bound with a positive saving for the same pace (`Proof.lean:2831–4650`).
* The diagonal comparison counts the assignments on the original side, controls the denominator and precision and retains a positive fraction of the saving (`Proof.lean:4651–4889`). This gives `RailSaving k` as defined in `BSD/Flat/Dim/Approx.lean:267–271`.

The minimizing witness already supplies the allowed k-dimensional metric. Pull it back to the 2k signed coordinate tips. At these tips the B-bit antipodal demand costs 2kB in bit units. A strict saving would permit a cheaper direct sum of rounded wire alternatives to supply that demand. The packed rational approximation is fixed before quantifying over the test functionals in the domination step. Extension to the whole k-dimensional space, soundness of the cost rules and `Ten.supplies_of_liftable` then contradict modularity (`Proof.lean:477–1011`). The final pullback along `Plane.emb.symm` and `allowed_iff` returns the native type (`Proof.lean:5016–5039`).

## Controls and actual uses

| Check | Evidence |
| --- | --- |
| `Frozen.satisfier` | The genuine crossing is nonconstant and satisfies the exact hypothesis by `Seed.claim`. The hypothesis and implication both have definitional equality checks (lines 54–62). |
| `Frozen.excluded` | The adjacent pairing passes the same nonconstancy test but differs at 0101. An explicit square and singleton dictionary work at every positive slack and every real rate, proving the negated hypothesis (lines 61–101). |
| `Frozen.diagonalBoundary` | At slack 1 the genuine crossing has an explicit diagonal representation at every scale and rate. The example checks one bit at tolerance 1/2 (lines 103–128). |
| `Frozen.boundary` | An independent pullback of a modular Boolean functional realizes the singleton space at N=0 (lines 133–139). |
| `Frozen.atBase` | Specializing the closed family at 4 supplies `HasFlat H.Base ℚ`. The alias in `BSD/H/Placement.lean:324` reduces to the actual Euclidean space (lines 141–150 of the lock). |
| `Lift.flat_global`, `Lift.flat_height` | The first binder of each theorem in `BSD/Flat/Lift/Mesh.lean:234,267` equals the universal consumer. Both accept the closed application with all remaining space, number field and places parameters explicit (lines 152–164 of the lock). |

The three consumer checks use the actual closed term in a separate Lean query. The four challenge theorems are absent from the application closure and from all three uses. These tests certify the inputs of the native theorems. They do not change any upstream file or certify the rest of the BSD development.

## Replay and dependency evidence

The independent Gate 1 row remained unchanged.

~~~text
LOCK 8e8fb74fdfcf3cdeca5271666e7b66b604f675d5e52e16433fc5ead4ad85a5e9 bridge
~~~

Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` were used with the locked import set. The replay workspace contained the two submitted sources. Here `root` denotes the repository and `phase` the private build directory. The search path contained the selected external objects followed by the pinned Mathlib cache.

~~~sh
# Replayed in an isolated Lean 4.34.1 + Mathlib d13f23b7 workspace with --mode bridge:
# lake build Frozen Proof && lake env leanchecker --fresh Frozen && lake env leanchecker --fresh Proof
# Recorded checker invocation flags:
  --lock 8e8fb74fdfcf3cdeca5271666e7b66b604f675d5e52e16433fc5ead4ad85a5e9 \
  --local-safe --mode bridge
~~~

`REPLAY.log` records a single `leanchecker -v --fresh Proof` replay in an empty kernel, including the frozen module and all imports. The checker audited the local declarations, including private helpers, with `autoImplicit=false` and warnings as errors. The private-`sorry` control compiled and the audit rejected it. The transcript ends in `REPLAY OK` and its `NEGATIVE CONTROL OK` row and both source hashes passed the checker's strict transcript reader. The replay process took 1051.1 s with a recorded peak of 9.23 GB under the 36 GB limit.

The separate query imported only `Proof` from the accepted replay objects, checked the stored applications, and traversed each root with `ConstantInfo.getUsedConstantsAsSet`. It checked the reachable axioms independently against `collectAxioms`. Each of the seven roots has exactly `[propext, Classical.choice, Quot.sound]`. This query took 65.4 s with a recorded peak of 6.47 GB under the same limit.

`FINAL_CLOSURE.log:77–93` records 51,822 declarations reachable from the implication and 56,784 from the closed family. The latter set equals the union of the core and adapter closures plus the application declaration. The route to the supplier is `FinalCheck.application → Frozen.adapter → GaussianFoundations.Seed.claim`. Each of the three native uses contains that entire family closure.

The environment has 11,111 imported modules, exactly the Gate 1 inventory plus `Proof`. Its 78 crossing modules and 287 modules from the BSD tree match all 365 selected sources and 1,513 external build artifacts. The cross-project intersection is empty across 5,062 and 27,268 names, including generated and private names. No ALP12, project-12 or other unlisted checkout is present. There is no import of `BSD.Flat.Dim.Close`, `DimFinal`, `Dim.GeomImpl` or `Dim.BridgeFinal`. The environment lacks `Dim.final_hasFlat`, `Dim.dim_induction` and `Dim.dim_saving`. The locked `Dim.Approx` declares the structure `Step` alongside the cost definitions. None of the seven traversals reaches it or any of its auxiliaries.

The module inventory starts at line 128 and the list of 1,162 distinct direct external declarations from 121 source files starts at line 496. In this report, `ext:OAI@0364b3e0` paths start under `lean/OAI/NumberTheory/BirchSwinnertonDyer`, and `ext:GLN@9924a353` paths start under `GaussianModel/Foundations`. The full paths also appear in the log.

## Source attribution and scope

The two trusted source pins are `constantterm-gln@9924a353b78b2920c20fdf585ae0e302d6206451` and `openai-math@0364b3e06d1c3b91010358658966a9ae79491f15`. Both checkouts carry the Apache License 2.0. No upstream script or build file was executed.

The crossing calculation reuses the opening non-tree step from the planar crossing formulation through `nonTree`. Its subsequent plane argument is outside this proof. For the longer argument I adapted source text into private lemmas, changing the hypotheses and rechecking every local proof. In the following list paths are relative to `lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim`.

* The geometry and terminal argument adapt noninductive portions of `GeomImpl.lean` (geometry and certificate soundness), `BridgeAPI.lean` (metric facts) and `BridgeFinal.lean:37–291` (tip prices, packing and the strict price contradiction).
* The permutation and compression arguments adapt `Expander/{Average,Gap,Seed,Amplify}.lean` and `Compress/{Shuffle/Impl/Impl,Compose,Impl}.lean` with the missing target separated from the rail count.
* The two-sheet, column and layer calculations adapt `Arrow/Arrow.lean`, `Motif/Columns.lean`, `MotifImpl.lean`, `Layer/Impl.lean` and `Cataly/Assemble/Finish.lean` with rigidity as the geometric input.
* The diagonal arithmetic adapts the internal calculation in `Close.lean` before its final theorem. The local proof supplies the two separate hypotheses above. None of these text sources is an imported module. The original dimension-induction conclusions are absent.

This report records the direct pinned suppliers by source file. The corresponding ranges in `FINAL_CLOSURE.log` give their exact kernel names and callers. The log separately inventories all 365 external imports, including transitive dependencies. The separate AI-performed specification audit is archived alongside this proof in `../spec-check/`.
