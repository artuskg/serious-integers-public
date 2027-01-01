# Two Cross-Library Lean 4.34.1 Bridges: `constantterm/gln` Planar Crossing to Characteristic-Zero Grid Circuit Lower Bounds

> **AI disclosure:** AI models authored all Lean proofs, prose reports, and specification checks in this package. The Lean 4.34.1 kernel (`leanchecker --fresh`) checked the proof terms mechanically, and separate AI models performed the specification checks against the locked statements. **We claim no human peer review for any result here.**

## Overview and Prior-Art Credits

Prior public work established the crossing/dyadic equivalence idea, arithmetic preorder comparisons, and proof-substitution methodology across these frameworks:

- **Jonathan Washburn** (*One Obstruction Under Two Proofs*, 17 December 2026, Pith DOI `10.67347/pith.preprint.2026.000119`, p. 6) reported Lean 4.34.1 proofs of `NoCrossing <-> DyadicCycleLowerBound` between OpenAI's Transcendence obstruction and Alpoge's dyadic cycle bound, together with bidirectional proof exchanges whose dependency traces omit the replaced native obstruction proof.
- **Tokuhiro Eto** (*The Integers We Thought We Knew*, `arXiv:2612.39031v1` / Hexagon `2612.04265v4`, §§4–5, F.4) compared the arithmetic preorders on integral tensors and geometric-functional inputs.
- **chrisjlui27** (`absolute-shtuka-extract`, PR 4 and PR 24) connected the dyadic bound, non-tree, and flat-existence statements inside Alpoge's framework and demonstrated certificate-chain proof substitution.
- **constantterm/gln** (`GaussianModel/Foundations/PlanarCrossing/Main.lean`, `Seed.claim`, commit `9924a353`) proves the planar crossing obstruction in GLN.
- **openai/math** (commit `0364b3e0`) proves all-dimensional rational modular flats (`BSD.Flat.Dim.DimFinal`), the fixed-cut forcing theorem (`OAI/Hierarchy/FixedCutFamilyForcing.lean`), and the grid circuit transfer (`OAI/Hierarchy/GridCircuitTransfer.lean`).
- **openai/math, release of 31 December 2026** (commit `a2bbc6fd`, `lean/docs/379.md`) already states Valiant's hierarchy separations over every field, including degree-component border circuits for the square-grid family. This package is pinned to the earlier commit `0364b3e0`. Its two bridges give another route to statements that are already known.
- **Anthropic** (*VP ≠ VNP over every field*, Hexagon `2611.00954v1`) claims superpolynomial circuit lower bounds for the permanent and Hamiltonian cycle and the separation of VP and VNP over every field.
- **Baiying Liu** (Hexagon `2612.13317v1`, 31 December 2026, Theorems I.2, J.5, K.1) derives finite planar placements and grid and rectangle estimates in the setting of constantterm/gln.

Building on that context, this package contains **two separately kernel-checked Lean 4.34.1 proofs** (with separate AI-performed specification checks) connecting `constantterm/gln`'s planar crossing theorem to `openai/math`'s fixed-cut and grid circuit lower bounds in characteristic zero:

1. **`gln-crossing-to-rational-flats/`**: Proves
   ```lean
   GaussianFoundations.Seed.Claim → ∀ N : ℕ, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin N)) ℚ
   ```
   and applies it via `Frozen.adapter` to `GaussianFoundations.Seed.claim`, giving a second proof of rational modular flats in every finite Euclidean dimension without induction on dimension. In `Proof.lean`, 2,263 of its 4,607 non-blank proof lines (5,039 lines total) are adapted from 23 of OpenAI's `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim` modules into private lemmas with modified hypotheses and without the original dimension-induction conclusions.
2. **`rational-flats-to-char0-grid-bounds/`**: Starts from `∀ N : ℕ, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ` and proves OpenAI's fixed-cut rank lower bound over every characteristic-zero field by transferring the polynomial vanishing test for a fixed family of cuts to the rationals so one rational input suffices. Applying OpenAI's unchanged `OAI/Hierarchy/GridCircuitTransfer.lean` then recovers `FixedGridCircuitHardness K` for every characteristic-zero field `K` and the growing square-grid VNP witness outside VP with no polynomial-size degree-component border circuit, as stated in openai/math's own definitions, while omitting `OAI.Hierarchy.PrimeFlats`, `OAI.Hierarchy.PaperBounds`, `OAI.Hierarchy.FixedCutFamilyForcing`, and `OAI.Hierarchy.FixedGridCircuit` from its import closure.

**Scope and composition note:** The two proofs were compiled and kernel-replayed separately in standalone Lean 4.34.1 environments on the same pins below. Their interfaces compose mathematically (`Consumer` of `gln-crossing-to-rational-flats` is definitionally identical to `RationalFlats`, the premise of `rational-flats-to-char0-grid-bounds`), while their local `Frozen`/`frozenCore` module names overlap; no single combined file or combined replay is asserted, and no claim of reduced proof size over upstream is made. Positive-characteristic extensions are outside this package.

## Pinned Toolchain and Upstream Revisions

- **Lean:** `4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`)
- **Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **constantterm/gln** (Apache-2.0): `9924a353b78b2920c20fdf585ae0e302d6206451`
- **openai/math** (Apache-2.0): `0364b3e06d1c3b91010358658966a9ae79491f15`

## Locked Digests and Replay Verification

Each directory `<bridge>/core/` holds the unmodified, kernel-checked `Frozen.lean` specification and `Proof.lean` implementation alongside `REPLAY.log` (`leanchecker --fresh` under `[propext, Classical.choice, Quot.sound]` only plus negative-control rejection of a private placeholder), `GATE1.log`, `TYPES.txt`, `REPORT.md`, and dependency/application audit logs (`FINAL_CLOSURE.log`, `GRID_CHECK.txt`, `CLAIM.md`, `SOURCE.md`). Each `<bridge>/spec-check/` holds a separate AI-performed specification audit (`REPORT.md`) and exact-arithmetic Python test scripts/logs checking that `Frozen.Statement` matches the stated claim, passes the satisfier/excluded/boundary controls, and feeds `Frozen.Consumer`.

| Bridge | `Frozen.lean` SHA-256 | `Proof.lean` SHA-256 | Axioms (`leanchecker --fresh`) | Negative Control |
|---|---|---|---|---|
| `gln-crossing-to-rational-flats` | `8e8fb74fdfcf3cdeca5271666e7b66b604f675d5e52e16433fc5ead4ad85a5e9` | `3c3c117d96ea5f961070b9983645fdeff01d87a96a3eed3c2403cbc8e5de2b75` | `[propext, Classical.choice, Quot.sound]` | `NEGATIVE CONTROL OK` |
| `rational-flats-to-char0-grid-bounds` | `84fec2998a77dbfb774e34b8685bc5c0d13fa3e382331ae3ceb4f98abf3bd2b9` | `05a9223a95faa5101d4c40270144ed28d64329b6f3960ab194fc2ea796e16da7` | `[propext, Classical.choice, Quot.sound]` | `NEGATIVE CONTROL OK` |

### Reproducing a Fresh Kernel Replay

In a Lean `4.34.1` + Mathlib `d13f23b7` Lake workspace configured with the pinned upstream repositories above (`constantterm/gln` at `9924a353` and `openai/math` at `0364b3e0`, matching the imports at the top of `<bridge>/core/Frozen.lean`):

```sh
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS

# 2. Build Frozen and Proof for a chosen bridge (e.g., rational-flats-to-char0-grid-bounds)
lake build Frozen Proof

# 3. Replay both compiled environments from an empty kernel
lake env leanchecker --fresh Frozen
lake env leanchecker --fresh Proof

# 4. Audit axioms on Frozen.Statement, Frozen.Consumer, Frozen.adapter, controls, and frozenCore
#    (expected: [propext, Classical.choice, Quot.sound] only)
```

## Licensing and Third-Party Notices

- **Original files in this package:** Licensed under this repository's [LICENSE](../../LICENSE) (`MITNC-1.0`, `LicenseRef-MITNC-1.0`).
- **Third-party Apache-2.0 notices (`THIRD_PARTY_APACHE_2.0.txt`):**
  - `gln-crossing-to-rational-flats/core/Frozen.lean` and `rational-flats-to-char0-grid-bounds/core/Frozen.lean` import upstream declarations directly from `constantterm/gln` (`9924a353b78b2920c20fdf585ae0e302d6206451`) and `openai/math` (`0364b3e06d1c3b91010358658966a9ae79491f15`), both licensed under the Apache License, Version 2.0, without copying upstream definitions into `Frozen.lean`.
  - `gln-crossing-to-rational-flats/core/Proof.lean` adapts 2,263 of its 4,607 non-blank proof lines from 23 modules under `lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/` in `openai/math` (`0364b3e06d1c3b91010358658966a9ae79491f15`, Apache-2.0) into private lemmas with modified hypotheses and without dimension induction — specifically noninductive portions of `GeomImpl.lean`, `BridgeAPI.lean`, `BridgeFinal.lean` (lines 37–291), `Expander/{Average,Gap,Seed,Amplify}.lean`, `Compress/{Shuffle/Impl/Impl,Compose,Impl}.lean`, `Arrow/Arrow.lean`, `Motif/Columns.lean`, `MotifImpl.lean`, `Layer/Impl.lean`, `Cataly/Assemble/Finish.lean`, and `Close.lean` (detailed in `gln-crossing-to-rational-flats/core/REPORT.md`).
  - `rational-flats-to-char0-grid-bounds/core/Proof.lean` adapts the column-expansion, scalar-label base-change, and balanced-grid reduction methods from `openai/math` (`0364b3e06d1c3b91010358658966a9ae79491f15`, Apache-2.0: `OAI/Hierarchy/ForceCutRank.lean`, `OAI/Computability/BorderVNP/ModelBaseChange.lean`, `OAI/Hierarchy/FixedGridCircuit.lean`), as documented in `rational-flats-to-char0-grid-bounds/core/SOURCE.md`.
  - A copy of the Apache License, Version 2.0 is included in `THIRD_PARTY_APACHE_2.0.txt`.
