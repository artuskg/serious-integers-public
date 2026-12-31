# Part A — a Euclidean tensor flat supplies the dyadic cycle bound

`frozenCore` proves the following implication in the original OAI and ALP12 types.

```lean
HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ → ArithmeticProofFramework.DyadicCycleLowerBound
```

The left side asserts the existence of a modular functional realizing the Euclidean distance.
`Dim.final_hasFlat 2` is a proof of that assertion. The adapter applies the implication to
that proof and passes the result to the unchanged project-12 certificate theorem.
Thus `Frozen.adapter frozenCore` inhabits
`Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate` (Frozen.lean:11–18,
Proof.lean:492–498). No GLN implication, converse or subsequent construction of a Gaussian
model is claimed. Independent specification review remains separate.

## Source and consumer

| Input | Commit or SHA-256 |
| --- | --- |
| Lean 4.34.1, arm64-apple-darwin24.6.0 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| openai-math | `0364b3e06d1c3b91010358658966a9ae79491f15` |
| alpoge-anon-claude, project 12 | `d4095ece07abc1a29b3b774a14932f72dc158b13` |
| Frozen.lean, bridge | `723a83795d5021198cf35856bab4cd8bb940fd06cb3edb0ce786f786c14a1815` |
| Proof.lean | `6ce5a0906179c1c9703193354de6d8a4506645c43ede0202be15cc4671528a1a` |
| tools/check_frozen_lean_core.py | `824339dfc49a6d896a9684f572c4f7ac9b527b179aa97cfd251747d729e638ea` |

The OAI supplier is `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/DimFinal.lean:14-15`.
The definitions of modularity, flatness, error and liftability are in
`ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/LiftDefs.lean:59-77,160-181`.
The lifting theorem is `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/LiftAPI.lean:43-46`.

`ext:alpoge-anon-claude@d4095ece:projects/12-four-term-equation/src/P/Framework/TensorValuations/DyadicCycleApproximation/DyadicFourCycleTable.lean:11-30`
defines the signed four-cycle contraction, arbitrary integer carry, approximation with
inclusive error, and the frequently-at-top lower bound used here. The target theorem
`ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate` at
`ext:alpoge-anon-claude@d4095ece:projects/12-four-term-equation/src/P/Framework/TensorValuations/LiouvilleFlats/NonemptyLiouvilleFlatCertificate.lean:13-14`
uses `h.maxConditionMemUniv.finsuppEqAdd` and `FlatCondition_2.flatCondition`.
The original call site at
`ext:alpoge-anon-claude@d4095ece:projects/12-four-term-equation/src/P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean:9-11`
uses the native dyadic theorem as the argument. The adapter supplies that same argument
from the flat. The call site itself is outside the imports.

## Proof and corrections to the paper

1. **Tables and wires** (Proof.lean:4–123). Each signed numerator is the action of a
   separable kernel. Each of its four factors reads only the incident wire ends and
   its own output coordinate. Contracting the pair equalities gives exactly the four
   index sums. On the demand side, two opposite wires have alphabet `Fin 32 → Bool`.
   Applying the same bijection with `Fin (2^(32*n))` at each vertex identifies their
   n-fold power with the imported opposite-pair indicator and preserves locality.
2. **One source for every normalized functional** (Proof.lean:124–264). The nonzero
   integral source multiplies a binary direct sum of the two side matchings, each
   raised to power 33, by one binary diagonal. Write A and B for the two matching
   values on binary wires. For each normalized functional the scaled table costs at most
   `p A + (32n − p) B ≤ 32n max(A,B)`. This uses `Ten.smul_le` and `TF.Triv.monotone`
   even when truncation sets the scalar to zero. For a normalized functional the width
   is one. The source power has value at least `32n max(A,B) + n log 2`, and `TF.sum_le`
   adds at most `log J ≤ n log 2` since `J ≤ 2^(n/2) ≤ 2^n`. The proof covers `J = 0`.
   Dominance uses only normalization. The same approximant therefore works for all
   modular, normalized functionals required by `Lift.Liftable`.
3. **Strict separation** (Proof.lean:267–310). The pullback of the given flat to a
   unit square evaluates the sides at 1 and the diagonals at √2. The width estimate
   `width_le_sum` gives a sufficient bound of 4. The source costs at most
   `(66 + 2·4) log 2 = 74 log 2`, strictly below the demand's `64√2 log 2`.
   This avoids needing the paper's sharper tree estimate.
4. **Quantifiers, carry and denominator** (Proof.lean:312–490). Negating the lower
   bound at δ = 1/64 gives an eventual approximation for every C. Given positive c and
   j, choose `C = 32c + 1`, get threshold M, then take
   `n = max(max(M,j), (2C+2)·32·j)`, `N = 32n`, `m = CN` and `H = 2m + 2N`.
   The integer numerator has absolute value at most `2^(2N)`. After scaling by `2^m`
   keep all terms with `h ≤ H`. Each discarded term contributes at most `2^(−m)`.
   The residual and the entire tail cost at most `(1+J)/2^m ≤ 2^(−cn)` since
   `n + 1 + cn ≤ m`. The integer witness in `Lift.error_rat` is `2^(m−cn) Z`.
   The common positive denominator `2^H` clears the retained terms and `Hj ≤ n²`.
5. **Contradiction** (Proof.lean:492–498). `Ten.supplies_of_liftable` turns these
   witnesses into supply. Monotonicity of the pulled-back modular functional would
   force the source value to be at least the demand value, contradicting the square estimate.

The exponent identities on line 231 of
the earlier paper sketch need two corrections with
the parameters on line 229. First, `(C−1)N = 1024cn`. Second, the displayed carry
factorization would have exponent `(32c+33)n`, whereas `CN = (1024c+32)n`.
The bound and integer witness above use the exact exponents (Proof.lean:370–419,
478–488). The corrections leave the theorem statement unchanged.

## Compiled controls

- **Satisfier** (Frozen.lean:23–55). At `N = C = J = 1`, `p = 0` and `h = 4` the
  contraction is −1/4. Taking `Z` equal to the opposite-pair indicator attains error
  exactly 1/4 on every input, including both indicator values.
- **Exclusion** (Frozen.lean:57–62). With that same table and `Z = 0`, the error at
  0000 is 3/4. This excludes that carry for the fixed table.
- **Boundary** (Frozen.lean:64–69). The original approximation predicate holds at
  scale 1/2 and tolerance 1/4, including the equality endpoint.
- **Flat controls** (Frozen.lean:72–179). `goodFlat` is modular and realizes the
  Euclidean metric on the whole plane, with positive distance on a pair. The second
  tensor functional takes the maximum negative 2-adic order of the entries, with
  bottom at zero. The scalar 2 supplies 1 but has strictly smaller value. This
  directly refutes supply monotonicity for `badFlat`.

## Replay and dependency checks

All 266 OAI modules were built locally from the pinned sources. The 131 project-12
modules were reused after checking source and object digests. No upstream build file or
script was run. `TYPES.txt` gives the elaborated statements and the adapter.
An initial 8,000 MB Gate 1 run hit the memory cap; the 36,000 MB Gate 1 run
passed (`GATE1.log`), and the specification hash was locked externally before
proof development. Direct compilation of Proof.lean passed
with implicit variables disabled, warnings as errors and a 1,000,000 heartbeat limit.

The locked replay ran in the foreground under a 36,000 MB memory cap with
`--lock`, `--local-safe` and `--mode bridge` in a fresh directory with only the
two sources. The replay directory is
[path withheld]

The one completed locked replay ran from 04:53:03 to 05:23:49 UTC on 31 December
2026 and exited 0. `REPLAY.log` records both fresh kernel replays, the audit of the
locked types and module declarations, and rejection of the deliberately unsound
private helper in the negative control. All seven printed axiom lists contain exactly
`propext`, `Classical.choice` and `Quot.sound`. The checker printed
`NEGATIVE CONTROL OK`, both matching source digests and `REPLAY OK`. Its
`transcript` function accepted the saved log against the two delivered sources.

### Final application

The separate query `FinalDeps.lean` imports the official replay objects, defines
`TraceFinal.applied : Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate :=
Frozen.adapter frozenCore` and recursively follows `getUsedConstantsAsSet` from the
checked kernel declarations with private references visible. Counts include the root
and distinct module owners. `LocalApplication` labels the local theorem.

| Root | Constants | Owners |
| --- | ---: | ---: |
| Original certificate theorem | 51,428 | 1,792 |
| `Frozen.adapter` | 70,140 | 2,266 |
| `frozenCore` | 36,930 | 1,339 |
| `TraceFinal.applied` | 70,220 | 2,268 |

`FINAL_CLOSURE.log` records the following checks and the SHA-256 digests of the
query, raw rows and references. Their working files remain in
[path withheld] The reference rows
come from the native and planar applications compared for `gln-to-alp12`.

- By owner, constant name and direct-reference flag, the bare consumer matches both
  reference traces and Gate 1 exactly. The adapter also matches Gate 1. The two
  reference applications contain their respective native and planar suppliers.
- The core reaches `Ten.supplies_of_liftable` and `TF.Modular.mono`. It is independent
  of `Dim.final_hasFlat`, the certificate theorem and all witness controls.
  The adapter directly references `Dim.final_hasFlat` and the certificate theorem.
- By owner and constant, the application is exactly the union of the adapter, the
  core and the local theorem. It reaches all 51,428 consumer constants and zero of
  the 242 project-12 module owners that the native application adds to the bare
  consumer. `P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound`
  is absent even from the imported environment. No native dyadic proof or planar
  seed occurs in the application closure.
