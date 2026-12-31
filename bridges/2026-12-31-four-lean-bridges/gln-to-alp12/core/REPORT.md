# Goal B (M0★) — planar input to the Liouville flat certificate

`Frozen.adapter frozenCore` yields `Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate`
using the planar obstruction in place of the native dyadic lower-bound proof. The certificate
theorem and its full kernel dependency set stay unchanged. This resolves the application and
cross-library comparison. The result stops at certificate existence. Independent specification
review is separate.

## 1. Pins and application

| Input | Commit or SHA-256 |
| --- | --- |
| constantterm-gln | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| alpoge-anon-claude, project 12 | `d4095ece07abc1a29b3b774a14932f72dc158b13` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Lean 4.34.1, x86_64-unknown-linux-gnu | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Frozen.lean, bridge lock | `178922b498810c4723cac0568865a27c4351d385052ca06442d39309fdd43a60` |
| Proof.lean | `33628456536a572b7dc42ce9ace993af741c0a57c933d4e3f9c629bfba486308` |

`frozenCore` proves the one-way implication from the planar obstruction to the dyadic lower
bound (Proof.lean:193–225). It expands each signed table into 16 Boolean masks and recovers
the crossing array D in the rational span from Z and D − qZ, with q = 2^(Cn).
`Frozen.sourceIdentical` identifies the source by reduction. `Frozen.realRoot` uses
`GaussianFoundations.Seed.claim` and repacks any imported approximation into the local type
without changing its witnesses. `Frozen.adapter` passes that lower bound to the unchanged
`ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate`
(Frozen.lean:68–70, 121–139).

## 2. Replay record

The supplied build summary records 452 of 452 modules compiled, zero failed or blocked, and
exit code 0 for Gate 1, locked replay and comparison. `GATE1.log` ends in `GATE 1 COMPILED`.
The unmodified `--lock` replay in `--mode bridge` repeats the same lock, replays Frozen and
Proof with `--fresh`, and ends with `NEGATIVE CONTROL OK`, the two matching digests and
`REPLAY OK`. All seven printed axiom lists and all four comparison lists contain exactly
`propext`, `Classical.choice` and `Quot.sound`. The advisory text census marked the certificate
import `UNCOVERED` because its tree had no table. Both kernel traces reach that theorem.
This package uses the recorded run without rerunning Lean or Lake.

The three compiled controls use one table at n = C = J = 1, p = 0, h = 4, with contraction
−1/4 (Frozen.lean:73–118). `satisfier` takes Z = D and attains absolute error 1/4 at every
entry. `excluded` sets Z = 0 for that table and gets 3/4 at 0000. `boundary` instantiates
the approximation predicate at scale 1/2 and inclusive tolerance 1/4.

## 3. Kernel dependencies

The two drivers traverse each root and its transitive references in separate environments.
The bare consumer is the imported certificate theorem. Each application root is
`Trace19.applied`. Counts include the root and count distinct module owners, with
`LocalApplication` for the local root.

| Root | Constants | Modules |
| --- | ---: | ---: |
| Native consumer | 51,428 | 1,792 |
| Planar consumer | 51,428 | 1,792 |
| Native application | 62,270 | 2,133 |
| Planar application | 56,604 | 1,912 |

A read of both saved TSVs confirms equality of the consumer rows by owner, constant and
direct-reference flag. The consumer alone reaches neither supplier. Both applications
include its closure. The native control reaches
`ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound` and excludes
`GaussianFoundations.Seed.claim` and `frozenCore`. The planar application reaches
`Frozen.adapter`, `frozenCore` and `GaussianFoundations.Seed.claim`. It reaches **zero native
lower-bound modules**. In particular,
`P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound` is absent
from the planar environment. The net reduction is **221 modules and 5,666 constants**.
These are kernel dependency counts. They give no build-time estimate.

`compare.log` ends with `PASS identical consumer closure and disjoint supplier checks`.
The original trace SHA-256 digests are recorded here for identification.

- `native.tsv` — `5ab5cf92229779b92161ec9889c63d02461d045b48c8c71604d4ece8081c1c4d`
- `planar.tsv` — `4e84a5130691f68c0b9c0a0a037ef717422c2e2cc6623e8a2e5171ece4eeb105`
