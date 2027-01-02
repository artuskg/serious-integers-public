# Seven Lean 4.34.1 Cross-Library Bridges (2 January 2027)

> **AI disclosure:** AI models authored all Lean proofs, prose reports, and specification checks in this package. The Lean 4.34.1 kernel (`leanchecker --fresh`) checked the proof terms mechanically, and separate AI models performed the specification checks against the locked statements. **We claim no human peer review for any result here.**

## Contents

Each directory holds one separately kernel-checked Lean 4.34.1 proof in bridge mode (`core/`) and the separate AI-performed specification check of its locked statement (`spec-check/`). The statement proved is the type of `Frozen.Statement` in each `core/Frozen.lean`; each `core/REPORT.md` and `spec-check/REPORT.md` gives its scope.

| Directory | Title (from the project's claim record) | `Frozen.lean` SHA-256 | `Proof.lean` SHA-256 | `REPLAY.log` |
|---|---|---|---|---|
| [`gln-packets-to-alp14-artin-conclusions/`](gln-packets-to-alp14-artin-conclusions/core/Frozen.lean) | Marked GLN packets give the two ALP14 conclusions through induced Artin products | `a8ec65fe659a77cfa07324cd5ab49cbd6ce6f9ae4f9a99e682482489793ef787` | `6adf70a58c6f9da7755257a8ab5294cc4b494b5bdee259b2dcad3b24f45f349d` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`oai-calendar-sign-to-alp14-explicit-formula/`](oai-calendar-sign-to-alp14-explicit-formula/core/Frozen.lean) | The locked calendar sign supplies the actual ALP14 explicit formula callback | `cedeba4be203a71e71acbb490da2d00739a40b579fd61dde5ccfca29ba9e2a97` | `0c12bfebc73dc78702633fcae472d5573dbf2f243d596ecb23aa3c84a83c68af` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`gln-crossing-to-rational-plane/`](gln-crossing-to-rational-plane/core/Frozen.lean) | The planar crossing claim supplies a rational modular Euclidean plane | `f181f37e36f95d19c9974580c79e4a6f2caa198c812dec41014226e726bdd687` | `12573ee938b128717fc8e83ce884bd65775267b829b75617edee60eb2ea089b2` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`oai-calendar-budget-to-q38-and-artin/`](oai-calendar-budget-to-q38-and-artin/core/Frozen.lean) | The calendar budget supplies Q38 and both native Artin conclusions | `0f3455eb79f7ca36583f79e102deb03fe46694baf51fd98d5bc5dfeb7d055c06` | `b777a5cd9d9575908f3e07e4f39bb0956ea5c33853997e3c648ecb53c092acaf` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`witt-jet-elimination-to-oai-exceptional-base/`](witt-jet-elimination-to-oai-exceptional-base/core/Frozen.lean) | The OAI exceptional-base bound from Witt jet elimination and a sharper divisor count | `16334b9404d7265c87465b92e98e7f8ce37b6e6236d6fbc93822fc2c4cd70e06` | `bd98d5bbd77ce2acf3fb1cdd4b19c83f3a3341299914a968b991c20c9f7337fe` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`oai-387-389-flat-roots-equivalence/`](oai-387-389-flat-roots-equivalence/core/Frozen.lean) | The two universal rational modular flat roots of OpenAI 387 and 389 imply each other | `54ead881ee978433dea07c79b5874175da663366310c273b59483d61f4db7218` | `bd630970bf3bb9e6be07a65b1992f83a9531477707ece8ec4805803d1fccdad4` | `REPLAY OK`, `NEGATIVE CONTROL OK` |
| [`oai-379-exact-sparse-criterion/`](oai-379-exact-sparse-criterion/core/Frozen.lean) | Stock normalization, spectral planes, guarded descent and the exact sparse criterion | `8f5df78574b683a8ff78fc9d642e74aaac3758604d454f5383e28ca2482711c5` | `2fa765a2b10324445c3ab4e9ecb9b660d041655ebdbdbb1b0e2e53c0edc3bdaa` | `REPLAY OK`, `NEGATIVE CONTROL OK` |

The proofs were compiled and kernel-replayed separately in standalone environments; no combined file or combined replay is asserted.

Each `<dir>/core/` holds the unmodified kernel-checked `Frozen.lean` and `Proof.lean` (byte-identical to the locked and replayed files) with `REPLAY.log` (`leanchecker --fresh`) and the other logs and the report of the same run. Each `<dir>/spec-check/` holds the separate AI-performed specification check of the locked statement, with its scripts and logs under their original names. Operational run records were not included.

Files of the reference layout that the run did not produce: `oai-calendar-sign-to-alp14-explicit-formula/core/` has no `CLAIM.md`; `gln-crossing-to-rational-plane/core/` has no `CLAIM.md`; `oai-calendar-budget-to-q38-and-artin/core/` has no `CLAIM.md`; `witt-jet-elimination-to-oai-exceptional-base/core/` has no `CLAIM.md`; `oai-379-exact-sparse-criterion/core/` has no `GATE1.log`, `TYPES.txt`.

## Reproducing a fresh kernel replay

In a Lean `4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`) + Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` Lake workspace configured with the upstream revisions named in the imports of `<dir>/core/Frozen.lean`:

```sh
shasum -a 256 -c SHA256SUMS
lake build Frozen Proof
lake env leanchecker --fresh Frozen
lake env leanchecker --fresh Proof
```

## Licensing

- Original files in this package: this repository's [LICENSE](../../LICENSE) (`MITNC-1.0`).
- Every `core/Frozen.lean` here imports declarations from pinned upstream repositories licensed under the Apache License, Version 2.0 (copy in `THIRD_PARTY_APACHE_2.0.txt`). Any adaptation of upstream source text in a `Proof.lean` is described in that directory's `core/REPORT.md`.
