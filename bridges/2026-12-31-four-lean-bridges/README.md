# Four Cross-Library Lean 4.34.1 Bridges: `constantterm/gln`, `alpoge-anon-claude`, and `openai/math`

> **AI disclosure:** AI models authored all Lean proofs, prose reports, and specification checks in this package. The Lean 4.34.1 kernel (`leanchecker --fresh`) checked the proof terms mechanically, and separate AI models performed the specification checks against the locked statements. **We claim no human peer review for any result here.**

## Overview and Prior-Art Credits

Prior public work established the crossing/dyadic equivalence idea, arithmetic preorder comparisons, and proof-substitution methodology across these frameworks:

- **Jonathan Washburn** (*One Obstruction Under Two Proofs*, 17 December 2026, Pith DOI `10.67347/pith.preprint.2026.000119`, p. 6) reported Lean 4.34.1 proofs of `NoCrossing <-> DyadicCycleLowerBound` between OpenAI's Transcendence obstruction and Alpoge's dyadic cycle bound, together with bidirectional proof exchanges whose dependency traces omit the replaced native obstruction proof.
- **Tokuhiro Eto** (*The Integers We Thought We Knew*, `arXiv:2612.39031v1` / Hexagon `2612.04265v4`, §§4–5, F.4) compared the arithmetic preorders on integral tensors and geometric-functional inputs.
- **chrisjlui27** (`absolute-shtuka-extract`, PR 4 and PR 24) connected the dyadic bound, non-tree, and flat-existence statements inside Alpoge's framework and demonstrated certificate-chain proof substitution.
- **constantterm/gln** (`GaussianModel/Foundations/PlanarCrossing/Trees/CrossingHypothesis.lean` and `ApproximateSpans.lean`) supplies `Trees.uncross` and rational near-span rounding lemmas inside GLN itself.

Building on that context, this package contains four standalone Lean 4.34.1 bridge refinements (with AI-performed specification checks) connecting the pinned native interfaces:

1. **`gln-to-alp12/`**: `GaussianFoundations.Seed.Claim -> DyadicCycleLowerBound`, feeding ALP12's unchanged `Nonempty LiouvilleFlatCertificate` (omitting ALP12's native dyadic lower-bound proof). From a dyadic approximation, builds a 16-mask Boolean dictionary and recovers the crossing from two integral generators in its rational near-span.
2. **`alp12-to-gln/`**: `DyadicCycleLowerBound -> GaussianFoundations.Seed.Claim`, feeding GLN's unchanged `Cost.SwapArrayLowerBound` (omitting `GaussianFoundations.Seed.claim` and `PlanarCrossing.Main`). Gives an explicit finite conversion (`J <= 36 * H * u^7`, error `<= 2^(4n) * eps / 2 + 2^(2n) * u^7 / 2^H`, uniform in real multiplier `mu`) directly in native ALP12 port-table types.
3. **`oai-bsd-to-alp12/`**: OpenAI BSD's `HasFlat (EuclideanSpace R (Fin 2)) Q -> DyadicCycleLowerBound`, feeding ALP12's unchanged `Nonempty LiouvilleFlatCertificate` (omitting all 242 extra native ALP12 dyadic proof owners). Closed application uses `Dim.final_hasFlat 2`.
4. **`oai-bsd-to-gln/`**: OpenAI BSD's `HasFlat (EuclideanSpace R (Fin 2)) Q -> GaussianFoundations.Seed.Claim`, feeding GLN's unchanged `Cost.SwapArrayLowerBound` through a private dyadic intermediate with **zero ALP12 imports** (omitting `Seed.claim`, `PlanarCrossing.Main`, and project 12). Closed application uses `Dim.final_hasFlat 2`.

Each bridge is verified in its own standalone Lean 4.34.1 environment (not a single jointly compiled library, and not an independent proof of `Dim.final_hasFlat 2` or the downstream number-theory theorems).

## Pinned Toolchain and Upstream Revisions

- **Lean:** `4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`)
- **Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **constantterm/gln** (Apache-2.0): `9924a353b78b2920c20fdf585ae0e302d6206451`
- **AndrewVSutherland/alpoge-anon-claude** (Apache-2.0): `d4095ece07abc1a29b3b774a14932f72dc158b13` (project `12-four-term-equation`)
- **openai/math** (Apache-2.0): `0364b3e06d1c3b91010358658966a9ae79491f15` (`lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/`)

## Locked Digests and Replay Verification

Each directory `<bridge>/core/` holds the unmodified `Frozen.lean` specification and `Proof.lean` implementation alongside `REPLAY.log` (`leanchecker --fresh` under `[propext, Classical.choice, Quot.sound]` only plus negative-control rejection), `GATE1.log`, `REPORT.md`, and dependency closure logs (`compare.log` or `FINAL_CLOSURE.log`). Each `<bridge>/spec-check/` holds an AI-performed specification audit (`REPORT.md`) and exact-arithmetic Python test scripts/logs checking that `Frozen.Statement` matches the stated claim and feeds `Frozen.Consumer`.

| Bridge | `Frozen.lean` SHA-256 | `Proof.lean` SHA-256 |
|---|---|---|
| `gln-to-alp12` | `178922b498810c4723cac0568865a27c4351d385052ca06442d39309fdd43a60` | `33628456536a572b7dc42ce9ace993af741c0a57c933d4e3f9c629bfba486308` |
| `alp12-to-gln` | `cf3b903bd50273311dca4b004a32a593ed0adcf487e3fcd4956f3a240c5d3b2b` | `086c2017cc1e198badd5a9e2113b9046eddc3cb704ed752a86e4a01c63e321fa` |
| `oai-bsd-to-alp12` | `723a83795d5021198cf35856bab4cd8bb940fd06cb3edb0ce786f786c14a1815` | `6ce5a0906179c1c9703193354de6d8a4506645c43ede0202be15cc4671528a1a` |
| `oai-bsd-to-gln` | `dbea44d57ccdb4d5c05f40019de1b16ccce80cdfd6078eacaf0d4d7bfe353f80` | `ebc3a7b815085f7ef3645ab414d568471f9476d022c8cf88f7f6a812075a0916` |

### Reproducing a Fresh Kernel Replay

In a Lean `4.34.1` + Mathlib `d13f23b7` Lake workspace configured with the pinned upstream repositories above (`gln` at `9924a353`, `alpoge-anon-claude` project 12 at `d4095ece`, and/or `openai/math` at `0364b3e0`, matching the imports at the top of `<bridge>/core/Frozen.lean`):

```sh
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS

# 2. Build Frozen and Proof for a chosen bridge (e.g., oai-bsd-to-gln)
lake build Frozen Proof

# 3. Replay both compiled environments from an empty kernel
lake env leanchecker --fresh Frozen
lake env leanchecker --fresh Proof

# 4. Audit axioms on Frozen.Statement, Frozen.Consumer, Frozen.adapter, and frozenCore
#    (expected: [propext, Classical.choice, Quot.sound] only)
```

## Licensing and Third-Party Notices

- **Original files in this package:** Licensed under this repository's [LICENSE](../../LICENSE) (`MITNC-1.0`, `LicenseRef-MITNC-1.0`).
- **Third-party Apache-2.0 excerpts (`THIRD_PARTY_APACHE_2.0.txt`):**
  - `gln-to-alp12/core/Frozen.lean` reproduces upstream definitions from `constantterm/gln` at `9924a353b78b2920c20fdf585ae0e302d6206451` (`GaussianModel/Foundations/PlanarCrossing/Defs.lean`, lines 7–39; modified only by omitting the `@[simp]` attribute on `ofInt_apply` and placing them in `namespace Frozen`) and from `AndrewVSutherland/alpoge-anon-claude` at `d4095ece07abc1a29b3b774a14932f72dc158b13` (`projects/12-four-term-equation/src/P/Framework/TensorValuations/DyadicCycleApproximation/DyadicFourCycleTable.lean`, lines 11–30, placed in `namespace Frozen`). Both upstream repositories are licensed under the Apache License, Version 2.0; a copy of the Apache-2.0 license text is included in `THIRD_PARTY_APACHE_2.0.txt`.
  - `alp12-to-gln/core/Frozen.lean`, `oai-bsd-to-alp12/core/Frozen.lean`, and `oai-bsd-to-gln/core/Frozen.lean` import upstream declarations directly from the pinned repositories (`constantterm/gln`, `AndrewVSutherland/alpoge-anon-claude`, `openai/math`, all Apache-2.0) without copying upstream definitions.
