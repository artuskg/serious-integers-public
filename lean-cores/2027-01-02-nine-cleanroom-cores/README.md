# Nine Cleanroom Lean 4.34.1 Cores (2 January 2027)

> **AI disclosure:** AI models authored all Lean proofs, prose reports, and specification checks in this package. The Lean 4.34.1 kernel (`leanchecker --fresh`) checked the proof terms mechanically, and separate AI models performed the specification checks against the locked statements. **We claim no human peer review for any result here.**

## Contents

Each directory holds one separately kernel-checked Lean 4.34.1 proof in cleanroom mode (`core/`, no upstream import) and the separate AI-performed specification check of its locked statement (`spec-check/`). The statement proved is the type of `Frozen.Statement` in each `core/Frozen.lean`.

| Directory | Title (from the project's claim record) | `Frozen.lean` SHA-256 | `Proof.lean` SHA-256 | `REPLAY.log` |
|---|---|---|---|---|
| [`position-multiplicity-weighted-transport/`](position-multiplicity-weighted-transport/core/Frozen.lean) | Lean position multiplicity and finite weighted transport | `4f4bc47b59b02c15ff0aaa9871ad0b23f4ee83262bd0f85e84f62dff59ada9fa` | `57d83be93556981ce1809367c5bf01e49c64903e1025e895a8597084d9a63c34` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`symbolic-reconstruction-port-copies/`](symbolic-reconstruction-port-copies/core/Frozen.lean) | Lean symbolic reconstruction including all physical port copies | `a1a425d1e8b9835087bec9705827fd2bd1a6d2d62683a1ea04d9cbe0994ed8f0` | `8cf66e4cd2fd4c13ef93027d81105df0edc1fc89fbf714d0e1f2f6ed29885c3e` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`row-reconstruction-from-unit-counts/`](row-reconstruction-from-unit-counts/core/Frozen.lean) | Lean proof of row reconstruction from the two unit counts per address | `682895cf1bf089297fa5289fd86ed5b1a7249daffc64b4df8bd5fc319cdee770` | `6970493c41cf028d0675f867b1457295ba88849f8ea6707c7d06d4e2f79cf74d` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`planar-seed-claim-to-dyadic-cycle-bound/`](planar-seed-claim-to-dyadic-cycle-bound/core/Frozen.lean) | The planar Seed.Claim implies the dyadic cycle lower bound | `9e69137161facfb0ebd4bb0a6d3ed80274aee0d50f2e33c4982e321ef08146c6` | `33628456536a572b7dc42ce9ace993af741c0a57c933d4e3f9c629bfba486308` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`logarithmic-energy-from-disk-densities/`](logarithmic-energy-from-disk-densities/core/Frozen.lean) | Logarithmic energy bound from integrable local disk densities in Lean | `1a4d4f6c97228fb567b7ee048b728906d1f4cd34f2996273ba502df9b23c496e` | `f46c48622e2f44f792f7f40797f080880a092c4392df64dff493591381a98960` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`dyadic-rescaling-sharp-tail/`](dyadic-rescaling-sharp-tail/core/Frozen.lean) | Dyadic rescaling with sharp absolute tail and prescribed integer offset | `a40f0be75079d6a6e29429e4a50bb393abc3ad90089da89a12ba7ee8b10299d0` | `fbb5947b3d0207ede8a246dcb42993fd8b3863221b34f29552ee592bb52d85d8` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`wronskian-divisors-five-expansions/`](wronskian-divisors-five-expansions/core/Frozen.lean) | Exact normalized Wronskian divisors and strict rows from five local expansions | `8833c6bac15abd25f879659136d057487bd642044e7ebaed7281d6670c4ab0b9` | `c7bc40e7b90f6ebeab28ad7f487cbad205499c6eab8b54849f3970d6a34bc765` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`finite-swap-rank-crossing-budgets/`](finite-swap-rank-crossing-budgets/core/Frozen.lean) | Finite swap rank and the crossing budgets under the attribution-free lock | `bc9805b94096f43577a29d1832ad0f1852bab438eb6859da247c8864ce5c3866` | `f071a46b2e483b9d2d070297ed7c5a2523bc38ee157ceed1a1c800115d54f2c3` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`two-cut-crossing-threshold-packing/`](two-cut-crossing-threshold-packing/core/Frozen.lean) | Sharp symmetric threshold, asymmetric packing and metric separation for two-cut crossings | `55de37314de22a0adbccafc4afc70987c2065e958ece7f34ba581c2e1e495671` | `448148093f396f81b5fe8f7b9b1142081efbe50830afed5288c7e45fb436f780` | `REPLAY OK`, `NEGATIVE CONTROL OK` |

Some `core/REPORT.md` files are the report of a whole research return and discuss results beyond the locked core; only the locked `Frozen.Statement` was kernel-checked. The cores `position-multiplicity-weighted-transport` and `symbolic-reconstruction-port-copies` come from one return and share its report and its specification check.

Each `<dir>/core/` holds the unmodified kernel-checked `Frozen.lean` and `Proof.lean` (byte-identical to the locked and replayed files) with `REPLAY.log` (`leanchecker --fresh`) and the other logs and the report of the same run. Each `<dir>/spec-check/` holds the separate AI-performed specification check of the locked statement, with its scripts and logs under their original names. Operational run records were not included.

Files of the reference layout that the run did not produce: `position-multiplicity-weighted-transport/core/` has no `TYPES.txt`; `symbolic-reconstruction-port-copies/core/` has no `TYPES.txt`; `row-reconstruction-from-unit-counts/core/` has no `TYPES.txt`; `planar-seed-claim-to-dyadic-cycle-bound/core/` has no `TYPES.txt`; `logarithmic-energy-from-disk-densities/core/` has no `TYPES.txt`; `dyadic-rescaling-sharp-tail/core/` has no `GATE1.log`; `wronskian-divisors-five-expansions/core/` has no `CLAIM.md`; `finite-swap-rank-crossing-budgets/core/` has no `CLAIM.md`; `two-cut-crossing-threshold-packing/core/` has no `CLAIM.md`.

## Reproducing a fresh kernel replay

In a Lean `4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`) + Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` Lake workspace with no other dependency:

```sh
shasum -a 256 -c SHA256SUMS
lake build Frozen Proof
lake env leanchecker --fresh Frozen
lake env leanchecker --fresh Proof
```

## Licensing

- Original files in this package: this repository's [LICENSE](../../LICENSE) (`MITNC-1.0`).
- These cores are cleanroom proofs: `Frozen.lean` and `Proof.lean` import Lean and Mathlib only.
