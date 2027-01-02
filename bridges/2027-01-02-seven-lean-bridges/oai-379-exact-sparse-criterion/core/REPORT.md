# S1 · Locked bridge proof

**Proved and checked in a fresh kernel.** The last declaration in Proof.lean:2072–2074 is `frozenCore : Frozen.Statement`. It has no additional premise or universe parameter. Lean stores the theorem at the top level in module `Proof`. The official checker exited 0 and its complete transcript ends with `REPLAY OK`.

The lock is `8f5df78574b683a8ff78fc9d642e74aaac3758604d454f5383e28ca2482711c5 bridge`. Frozen.lean and CLAIM.md match the Gate 1 files byte for byte. The mode, imports, consumer and lock row match Gate 1. There is no statements tree or optional consumer table. Proof.lean has SHA-256 `2fa765a2b10324445c3ab4e9ecb9b660d041655ebdbdbb1b0e2e53c0edc3bdaa`.

## Scope of the proof

The new claim includes the equivalence `Frozen.Original ↔ Frozen.SparseObligation`. **Both sides remain open as separate assertions.** In particular the proof does not construct the general sparse circuit or establish unguarded descent. The adapter at Frozen.lean:517 needs the older sparse problem (an internal open-problem record) to recover `Original` and apply Frozen.lean:456–500. It is absent from the premises of the result here.

I adapted the conditional source, an earlier internal `Proof.lean` (SHA-256 `eac29cc16ab51ed1b3810c5095002224311166d8f9758bd6ceb6fd29e32c26fa`). Its endpoint `bridgeReduction` took a sparse hypothesis. The previous statement at lock `c00382ca292da6e5f155b223b14aca498209803c2c9ea623ebf031ca44dd8a68` is now `Original` with identical conjuncts. I kept the required helpers, used the four locked circuit definitions directly, targeted `fromPolynomial` at `Original`, and assembled the conjunction with both directions of the equivalence. The selected-block compiler route and conditional endpoint are absent. There were no failed Lean goals in the resulting source check.

| Locked clause | Proof.lean | Argument |
| --- | --- | --- |
| Normalization, Frozen.lean:30–56 | 4–565,774–776 | Identify stocks with nonzero restriction classes using zero padding. Control the binary scale before division. The diagonal law, grouped binomial powers and the GLN build inequality yield additivity in both directions. One point works for every tensor. The reverse logarithmic price allows scale zero. |
| Wire defect, planes and all D ≤ 2, Frozen.lean:145–162 | 568–678,2055–2062 | The strict crossing rules out scale zero. Compare all six normalized wire distances and obtain a joint convex placement from the defect. Transfer the prime-field planes and restrict, including D = 0. The closed statement uses Type. Frozen.specification lifts it to each universe. |
| Restricted descent, Frozen.lean:121–143 | 793–1096,1098–1643,1645–1774 | For h ≥ 4 and h ≥ the field cardinality, use d = h². With e public bits and z cells plus hidden bits, the lookup case uses a table budget max(2^h, 2^e) ≤ M√h. In the other cases z ≤ M/√h + e, using fit when M/10 ≤ M/√h + e. The direct circuit uses zero calls. |
| Sparse criterion, Frozen.lean:64–119,151 | 682–786,1776–2053,2065–2070 | Necessity takes zero catalyst directions and the zero replacement, closes sockets and amplifies by ⌊h²/d⌋ + 1. Sufficiency fixes one d before M and handles direct, lookup and strictly sparse cases at that same d. Polynomial descent gives oracle descent. A missing successor would combine the excluded cube, a priced axis, feasible tags and the native grid to contradict tick selection. Induction recovers the full earlier prime-field conclusion under the sparse hypothesis. |

The crucial cost identity is in Proof.lean:901–942. Turning a circuit into a host charges its cells and hidden bits, twice the socket count (one equality cell and one socket per bit), and d e public bits. The resulting guarded bound is 524416 d M/√h + 3 d e ≤ 524416 d (M/√h + e). The choice of t precedes Y. Agreement includes widths and every labelled coefficient. The guarded construction uses no spectral family. Equalities in the weak guards stay in the covered cases.

## Consumer and controls

The audit elaborated both `Frozen.adapter frozenCore` and `Frozen.specification.{u}.mp frozenCore`. Frozen.lean:503–520 retains the same spectral point for the nonzero value bound and passes the actual defect to the convex-plane theorem. The relevant sources are `ext:openai-math@a2bbc6fd:lean/OAI/LinearAlgebra/SpectralBooks/RawLogPrice.lean:31` and `ext:openai-math@a2bbc6fd:lean/OAI/LinearAlgebra/SpectralBooks/FinitePlaneCriterion.lean:33–42`. The prime square and non-crossing inputs are `ext:constantterm-gln@9924a353:GaussianModel/Ramanujan/HardFields/FarMatrices/CrossingSquare.lean:140–141` and `ext:constantterm-gln@9924a353:GaussianModel/Ramanujan/HardFields/WireCrossingDiagonalArgument/Main.lean:79–81`.

Frozen.lean:432–454 applies the incidence and installation theorems to the returned H and its agreement proof. The pointwise gap and installation cost identity retain k > 0, D ≥ 0 and both gap hypotheses. See `ext:openai-math@a2bbc6fd:lean/OAI/Hierarchy/CollapseOracle.lean:133–158`. The conditional pointwise collapse application also takes the family and feasible cheap tags, as in `ext:openai-math@a2bbc6fd:lean/OAI/Hierarchy/CollapseDescent.lean:185–196`. The cofinal, hierarchy and Gaussian applications remain conditional.

* **Satisfier** (Frozen.lean:236–282). Prime 3, h = 5 and exact budget 60 give a nontrivial instance and a zero-call host for 25 copies.
* **Exclusion** (284–304). Composite 4 fails the prime condition. Budget 59 fails fit, and a constant-one table disagrees with the trial network.
* **Boundary** (326–367). At h = 256, M = 2^256, e = 260 and z = 2^252 + 261 the trial fits and 2^e = M√h. The other two guards fail strictly. The controls test finite instances without selecting an asymptotic threshold.

## Verification

Lean 4.34.1 release `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, GLN `9924a353b78b2920c20fdf585ae0e302d6206451`, openai-math `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. At launch the workspace checker and manifest matched revision `563c24e82e7679dd07ff8a5185e2e989b1fd0523`. The prebuilt libraries were reused with the recorded source plan and pin checks. No full binary library rehash, upstream build or script, Lake invocation, cloud run or second replay.

The one official command ran from `$W/official` with the pinned toolchain bin first in PATH. W denotes [path withheld] ROOT the workspace and OUT the return directory.

```sh
export [path withheld]
export LEAN_NUM_THREADS=5 TMPDIR="$W/tmp"
nice -n 19 python3 -B -u "$ROOT/tools/memcap.py" --limit-mb 42000 --nice 0 --receipt "$W/official/memcap.jsonl" -- python3 -B -u "$ROOT/tools/check_frozen_lean_core.py" --local-safe --mode bridge --lock 8f5df78574b683a8ff78fc9d642e74aaac3758604d454f5383e28ca2482711c5 > "$OUT/REPLAY.log" 2>&1
```

* The exclusive bridge slot used `-j5 -M32768`, strict warnings, disabled autoImplicit and the default 1,000,000 Proof heartbeats. The official run took 14570.424 seconds and peaked at 38,989,889,536 bytes under the 42,000 MB wrapper. The earlier source-only compile and later import inspection held the same slot separately. The interrupted connection required no second run.
* The strict format-2 transcript reader accepted REPLAY.log against both delivered sources. `leanchecker -v --fresh Proof` checked the imports and both modules together. The audit covered 65 Frozen declarations and 209 Proof declarations. All seven named roots report only `[propext, Classical.choice, Quot.sound]`. The checker audited every local declaration including private helpers. Its deliberately admitted private helper compiled and the dependency audit rejected the resulting control.
* AUDIT.log contains the compiled closure check, ownership and control evidence. The card covers all 97 direct GLN and OAI source modules across both files, plus Mathlib. The official Proof.olean loaded 23,716 distinct modules including itself. It added only Proof to the Gate 1 inventory. There were zero hits for either excluded prefix and either excluded exact module. The retained full inventory has SHA-256 `fb021540bce232d527d29020ec57c4b9b638358151c4a8fc45d4842dd93c695b`. Build products remain in `$W/official/replay-2ajojj7k` and the inspection records in `$W/inspect`.
* The commissioning brief records the independent lock and `spec_aligned` review by the separate specification check in `../spec-check/`. No seal, registry update or archive promotion is claimed. The four earlier result nodes identify provenance under `after`. The card records the pinned suppliers under `uses`.
