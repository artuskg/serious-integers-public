# Crossing transfer · one replayed scalar theorem and two Gate 1 specifications

| Target | Scope | Receipt |
|---|---|---|
| R1 | Cleanroom scalar theorem, both inequalities and the fixed offset | `local_r1/REPLAY.log` ends in `REPLAY OK` |
| G with `CG`, `MG` | OAI + GLN implication and full certificate/model adapter | `bridge_oai_gln/GATE1.log` ends in `GATE 1 COMPILED` |
| A with `CA`, `MA` | OAI + ALP12 implication and full certificate/model adapter | `bridge_oai_alp12/GATE1.log` ends in `GATE 1 COMPILED` |

Only R1 is submitted as a proved result. The two bridge locks require independent custody before proof work. Blind specification alignment, sealing and promotion are outside this return.

## R1 · finite dyadic rescaling

The supplied internal source `local/Frozen.lean` was copied byte for byte to `local_r1/Frozen.lean`. Its eleven selective Mathlib imports, controls, statement and conditional consumer are unchanged. The lock in the source's `local/GATE1.log` and the new replay agree.

```text
LOCK a40f0be75079d6a6e29429e4a50bb393abc3ad90089da89a12ba7ee8b10299d0 cleanroom
```

For natural A, w, b, J with w ≥ 1, b ≤ w and J ≤ 2^b, let P = (A+1)w, M = (A+2)w+b and S = 2^P. On real y and vⱼ, natural heights hⱼ and integer Z assume |vⱼ| ≤ 2^(2w) and

    |r| = |y/S − Σⱼ vⱼ/2^hⱼ − Z| ≤ 2^(−2P).

Keep tⱼ = 2^(P−hⱼ)vⱼ through hⱼ = P+M inclusive, and set tⱼ = 0 above it. The exponent is signed. The theorem gives

    Σⱼ |S(vⱼ/2^hⱼ) − tⱼ| ≤ 2^(−Aw−1)
    |y − Σⱼ tⱼ − 2^(Aw)(2^w Z)| ≤ 2^(−Aw).

### Proof and sharpness

* `local_r1/Proof.lean:4–26` compares powers by adding natural exponents. A retained slot contributes zero loss by the integer power subtraction law, even for hⱼ > P. A discarded slot has hⱼ ≥ P + 2w + b + Aw + 1 and loses at most 2^(−b−Aw−1).
* Lines 28–44 sum the absolute losses and use J ≤ 2^b. No division by J occurs. The scalar proof does not need b ≤ w, which remains in the frozen hypotheses and controls the height budget in the bridge.
* Lines 45–67 bound |Sr| by 2^(−P) ≤ 2^(−Aw−1) using w ≥ 1. The cast of the integer 2^w Z gives exactly S Z after multiplication by 2^(Aw). The final residual equals Sr plus the sum of the signed slot losses. The triangle inequality combines the two half-bounds.

All controls at `local_r1/Frozen.lean:51–70` have A = w = b = 1, J = 2 and y = 0. The signed input (−2,4) at heights (1,6) with Z = 1 satisfies the tolerance 1/16 exactly. Moving the second height to 5 gives 1/8 and is excluded. At heights (7,7) with both values 4 and Z = 0, the omitted absolute sum is exactly 1/4. This witnesses sharpness of the first bound. It makes no assertion of sharpness for simultaneous tensor inputs.

`local_r1/Frozen.lean:204–254` implements the finite transfer, the frequent-width argument and the floor estimate. Its adapter has conclusion `¬Frozen.Rule → Frozen.Lower`. The rule failure remains explicit there. The scalar theorem itself has no remaining supplier, so its card has no `uses` edge. The paper source is linked by `after`.

### Replay

After both bridge gates, the cleanroom proof compiled on the first draft. The run used

```text
python3 -B tools/check_frozen_lean_core.py --lock a40f0be75079d6a6e29429e4a50bb393abc3ad90089da89a12ba7ee8b10299d0 --mode cleanroom --local-safe
```

The checker replayed `Frozen` and `Proof` separately with `leanchecker -v --fresh`, checked the stored target and adapter and audited every declaration including both private lemmas. All seven printed roots, including `frozenCore`, reported exactly `[propext, Classical.choice, Quot.sound]`. The deliberately admitted private helper was rejected by the audit, yielding `NEGATIVE CONTROL OK`. The proof SHA-256 is `fbb5947b3d0207ede8a246dcb42993fd8b3863221b34f29552ee592bb52d85d8`. The full log and the source and type files are in `local_r1/`.

## Gate 1 for the two arrows

Both six-import files passed the full model-level check. Each directory contains the exact frozen file, a standalone claim, the Lean definition and type dump, and the complete successful Gate 1 transcript. The following rows are for independent coordinator locking.

**OAI + GLN** covers the interfaces of G, `CG` and `MG` in `bridge_oai_gln/`.

```text
LOCK 4bcd18bbe86e60d047d5e858bd00251a30e566bdf53d48c3d7e993569030ac7e bridge
```

`Frozen.lean:274–294` checks the conversion from `RingIdentity`, the rate shift to A+1, and the reduction from `Scalar` to `NoCrossing → AbcFoundations.NoRingIdentity`. Lines 296–314 exercise the actual class premise, produce the certificate from the arrow, and apply the model constructor to a witness. The consumer is `Nonempty AbcFoundations.LiouvilleClass ∧ AbcFoundations.ModelExists`.

**OAI + ALP12** covers the interfaces of A, `CA` and `MA` in `bridge_oai_alp12/`.

```text
LOCK 7f7147c21f3803d01a8f5e9b56c0f7946b11cad36aac004ebee521085bf8a04a bridge
```

`Frozen.lean:274–294` checks the conversion from `HasDyadicCycleApproximation`, the same rate shift, and the reduction from `Scalar` to `NoCrossing → ArithmeticProofFramework.DyadicCycleLowerBound`. Lines 296–316 supply the class witness and check the certificate and model applications. The consumer is `Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate ∧ ArithmeticProofFramework.HasBinaryGaussianModel`.

In each cut `enterOAI` chooses C = A+3 uniformly in w. The local exact-width contraction sends its four tables to the OAI ports in order. The native conversion keeps one list of squares and an integer function before quantifying over labels. The choice δ = 1/(2D) at w ≥ 2D accounts for natural division in the count. Both `ofScalar` declarations have type `Scalar → Statement`. The numerical definitions, controls and finite transfer through `floorBudget` match the locked core after renaming `Statement` to `Scalar`.

The check for each file replayed `Frozen` with `--fresh`, audited its declarations and ended in `GATE 1 COMPILED`. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. These are separate Gate 1 results. Neither bridge imports the cleanroom proof. Neither has a `Proof.lean` or a Phase 2 replay. The two arrows, their combination and any assertion of shared witnesses across imports remain outside this receipt.

### Pre-lock repair

The first GLN cut, SHA-256 `2e5c8204c7e698b7173664239c8c1b03d084b490b0f46b207c75e5560c3524c9`, failed in `enterOAI`. The compiler reported

```text
Frozen.lean:270:4: error: 'change' tactic failed, pattern
  (if a = c ∧ b = d then ↑1 else 0) = ?m.123
is not definitionally equal to target
  ↑(target x) = if a = c ∧ b = d then 1 else 0
```

The integer indicator cast to ℝ and the conditional with real branches needed an equality proof. Adding `Int.cast_ite` to `simp` left an unused argument and an open goal. A direct `split` after simplification left a conditional in each branch. Both final files instead split on the shared proposition before simplifying, using `by_cases h : a = c ∧ b = d <;> simp [target, x, h]` at line 270. This changed only the proof of the indicator equality. Both `fromGLN` and `fromALP` elaborated as written. No failed run supplied a lock.

## Build inputs and limits

The starting project revision was `7151ecee70d10d91f128330d39268e561fd63c58`. During the run HEAD advanced to `4054cfbddcb481501c07fb70b45d16f6490c83eb`. The source return, checker, graph tool, pipeline, operational protocols and trusted import manifest showed no diff between those revisions or against the working files. The internal source template `bridge/Frozen.lean` had SHA-256 `b95444c9a56c37071ed9ef716188a48fe67830ce75fca14ea235b8fc6721c74a`. Its nine imports were never compiled together. The two source sets contain distinct declarations named `W.F`. Each bridge used only the OAI path and its own native path in addition to the pinned Mathlib packages.

Lean 4.34.1 `5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` were used throughout. Each checkout HEAD agreed with the authoritative manifest and each project specified those Lean and Mathlib versions. The staged source sets matched the following digests from the source's `CHECKS.log`. Each digest covers the sorted lines `module-name SHA256-of-source` with LF endings.

| Tree | Revision | Modules | Source set SHA-256 |
|---|---|---:|---|
| OAI | `25d68c071b4859f800ddbe07a3d51f37830104d2` | 292 | `248582dc414962d276724351f561665dd4e3dd04dc6b89f9d5692b31cd439483` |
| GLN | `9924a353b78b2920c20fdf585ae0e302d6206451` | 639 | `38890178d413dd4233354a4824e26dbdbe17fa1e196862ac4ace6f4c6558bd83` |
| ALP12 | `d4095ece07abc1a29b3b774a14932f72dc158b13` | 639 | `87b5e8e04c5f4d9992437e09d79c102909fa045005d6a11449a21a3b26a5e2e8` |

The dependency builds ran locally on verified copies with at most five low-priority Lean processes at `-j1 -M7168` each. All 1,570 distinct modules built. The same 292 OAI objects served both 931-module checks. No certificate-only cut, upstream script, upstream build file execution, Lake build or cloud worker was needed. Both gates used `python3 -B tools/check_frozen_lean_core.py --gate1 --mode bridge --local-safe` with `-j5 -M32768` and a 42,000 MB process-tree ceiling. The cleanroom run used only the Mathlib package path and `--local-safe` with `-j4 -M6144` under the 8,000 MB script cap. The local checker SHA-256 was `824339dfc49a6d896a9684f572c4f7ac9b527b179aa97cfd251747d729e638ea`.

### Provenance and consumer checks

The bridge claim sheets give the complete source paths. The OAI premise and witness come from `ext:openai-math@25d68c07:lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean` lines 40–81 and `ext:openai-math@25d68c07:lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean` lines 142–149.

The ordinary callers at `ext:constantterm-gln@9924a353:AbcConjecture/NumberFields/LiouvilleRule/Model.lean` lines 9–11 and `ext:alpoge-anon-claude@d4095ece:projects/12-four-term-equation/src/P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean` lines 9–11 consume the same certificates through the same model constructors. Both callers and the native lower-bound modules `AbcConjecture.Foundations.DiagonalArgument` and `P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound` were absent from the respective import closures. The native lower-bound propositions themselves are present. These checks establish the interfaces and the import exclusions, without a claim of independent discovery or of a result about the full downstream conjectures.
