# Wave 20 · Lean 4.34.1 verification of SkolemPositivity and PolynomialValues

**Partial result.** Both adapters compiled and passed replay. Each theorem concluding the complete archive statement still takes two proof arguments. The kernel returned `false` for both whole types. **Gate C stays at 1/41 whole files compiled** (Row 20), with 1/6 anchors compiled and 3/41 paper closures. Gate D stays at 0/6 and 0/41. Neither paper deduction is refuted. No conditional preprint input is used.

| Archive target | Unconditional progress in this build | Remaining arguments to `fromTrusted` |
|---|---|---|
| [31 · SkolemPositivity](../../statements_only/statements_only/SkolemPositivity.lean#L201-L213) | Literal clauses 1, 2 and 8. Arbitrarily late negative terms in every oscillating class. | `EVTailPort`, `BoundedPhases` |
| [27 · PolynomialValues](../../statements_only/statements_only/PolynomialValues.lean#L19-L56) | Degree at least two, rational coefficients, integer values on the whole lattice, quadratic slope rationality, the progression obstruction and special counting estimates. | `TVOne → OutsideCount`, `TVOne → SectionDescent` |

## 1. LOAD-BEARING PROVED

### 1.1 Row 31 [theorem | kernel_verified | universal]

[Forms and uniqueness](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L686-L1067). For every order, coefficient bound, integral recurrence with nonzero characteristic constant and permitted residue, there is a class form. Every presentation by distinct nonzero complex bases and nonzero complex polynomials has total multiplicity at most the order, counting each polynomial by one plus its degree. A separable characteristic polynomial forces every summand polynomial to be constant. Empty presentations are allowed. The proof takes the shift on the complex solution space, reads the progression through a power of that shift and decomposes into generalized eigenspaces. Forward differences control both degree and existence of the polynomial factors. Separating the generalized eigenspaces of the sequence shift proves uniqueness up to reindexing even for an arbitrary second presentation. This handles merged bases without counting them twice. The [list and computability proofs](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L315-L681) transfer the separable case to every simple list. The three closed [archive clauses](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L1104-L1106) have no added hypotheses.

[Negative returns](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L1116-L1299). For every nonempty class form, if its dominant leading sum is negative at some phase index, then for every lower index bound there is a later or equal index with a strictly negative integer term on this progression. The same conclusion holds for the diagonal dominant part. Compactness of the finite unit torus supplies simultaneous returns to the negative phase. The normalized polynomial terms tend to the required coefficients and every subdominant term tends to zero. This works without a multiplicative independence hypothesis. Conjugating the representation and applying uniqueness proves reality of the dominant sum for an independent real argument and natural phase index. Cofinality alone gives no computable search bound.

**[implication | kernel_verified | universal]** The [assembler](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L1300-L1324) uses [trusted_external_import] `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct` at the frozen *effective solution interface* *(pinned Tier-1 external import)*. Given the two arguments in §2 it derives the exact ten-way conjunction. The single partial recursive program is chosen before the input codes. The proof of the oscillating case supplies the cofinal part of the bad alternative.

### 1.2 Row 27 [theorem | kernel_verified | universal]

[All real arcs](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L245-L595). For any real endpoints with strict separation, the sector contains two nonparallel integer rays, and interior directions can be translated by any fixed integer vector while retaining the eventual tail. Affine maps into the naturals which hit zero cannot be injective there. The zero value forces the constant term to vanish and scaling the two rays exchanges their positive values. Every real polynomial taking natural values throughout the sector lattice has rational coefficients and is integer-valued on the entire lattice. To see the first claim, restrict to infinitely many lines of rational slope, interpolate on each line and then across slopes. A rational-linear retraction fixing one preserves all integral observations. To see the second, translate a ray to any prescribed lattice point and propagate integrality backwards by finite differences. This gives no global lower bound.

[Value counts](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L597-L805). On every domain in the integer plane and for every real-valued map, the bound for all finite sets of distinct rational values of absolute value at most real N ≥ 2 is equivalent to the bound restricted to levels having no witness in a box of radius a times the integral cube root of N, for some fixed natural a. The small box contributes at most `2(2a+1)² N / √log N`. The full bound holds if every value belongs to the image on integers of one fixed real polynomial of degree at least two. The proof bounds the parameter by a constant times √N outside and inside a fixed compact interval. The map x² witnesses this estimate and x alone violates it by hitting every natural number. The [translation proof](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L29-L73) passes from nonnegative lattice values to an arbitrary rational lower bound while preserving the real cutoff and counting levels once.

[Quadratic packing](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L805-L1317). For every positive real α and every real bivariate polynomial of total degree two giving the archive bijection on the closed slope wedge, α is rational. The six coefficient evaluations adapt [the earlier expansion](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L865-L968) to the now established full-lattice integrality. Write twice the polynomial as

    a x² + 2 b x y + c y² + d x + e y + g

with integer coefficients. If ac differs from b², move two symmetric points in a common integral direction away from the rational centre. They have equal values and eventually lie in the wedge. Thus ac = b². Nonnegativity on the axis gives a ≥ 0. If a vanishes, b vanishes too and triangles with increasing width violate injectivity. For a > 0, put t = b/a, H = x + t y and L = 1/α + t. In any subwedge with L positive, counting horizontal rows of the region H ≤ L n gives

    |2 #T(n) − L n(n+1)| ≤ 2(n+1).

The remaining linear terms are bounded by C(H+1). If L were nonpositive in the original wedge, a narrower wedge with L = 1/(2a) would violate the upper count from injectivity. On the original wedge injectivity and surjectivity now squeeze the leading coefficient to L = a L². Hence a/α + b = 1 and α = a/(1−b), with nonzero denominator. This proof uses neither an external quadratic packing theorem nor a hypothesis about higher degrees.

[Progression obstruction](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L1318-L1449). A rational polynomial inducing an arc bijection admits no polynomial choice of the two coordinates on the tail of any positive-step progression of values. At a point above the initial level take two different rational interior slopes. Clearing denominators puts a subprogression of each translated ray in the required value congruence class. Injectivity gives infinitely many distinct levels above any fixed cutoff. The two resulting polynomial line identities force both coordinate polynomials to be constant, contradicting the unbounded levels.

**[implication | kernel_verified | universal]** [The final reduction](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L1450-L1558) specializes [trusted_external_import] `OAI.NumberTheory.Vojta.truncated_height_inequality` from the *truncated interface* *(pinned Tier-1 external import)* at degree one. The exceptional set is chosen before both heights. The two Row 27 hypotheses in §2 supply the counting and geometric descent steps. The full-lattice count already excludes every globally bounded-below sector bijection. The remaining high-degree case uses the progression obstruction. The slope-to-arc conversion preserves the origin and both boundary rays.

### 1.3 Source custody [theorem | independent_audit | instance]

The archive digest is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (346,624 bytes). Every one of 41 regular members, totaling 314,896 bytes, matched the checkout and its blob at initial HEAD `7b75f51d37e1c7ebe15d09214b350894b2ca0278`. The shared checkout moved during this work. The checker also requires the current statements tree to equal `8c3d5478ea29beb686fda26c93088e09b2f1e045`. The two extracted target files compiled unchanged. Both original theorems emit placeholder warnings, and the polynomial file also has a duplicate-namespace warning. The adapter proofs never reach those theorem constants. The comparator headers and their JSON maps were matched against the frozen manifest. The adapters directly import the two solution modules designated in those maps.

| Input | SHA-256 |
|---|---|
| `Frozen manifest` | `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` |
| `ComparatorChallenges/EffectiveVojta.json` | `0f5f92b3d1c499f3b9526f224f9a1c94edc8b1147d54b1c8bb13646e9763e4f4` |
| `ComparatorChallenges/EffectiveVojta.lean` | `f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e` |
| `ComparatorChallenges/TruncatedVojta.json` | `73e557e0d4a07235ff04b48c1639108a8b93066cc15ebccb4f115a2d338e943a` |
| `ComparatorChallenges/TruncatedVojta.lean` | `40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b` |
| `OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean` | `cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1` |
| `OAI/NumberTheory/Vojta/Main.lean` | `0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa` |
| `lake-manifest.json` | `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168` |
| `lakefile.lean` | `ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f` |
| `lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `Lean executable` | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` |
| `Lake executable` | `6f53827dab18010d6c690d14c8401cacabc1db958edb3552a877ed4cf1dd995d` |
| `leanchecker executable` | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| `AuditV5.lean` | `df9c32b69f97255518636d747bbceed4e78a0b1a15ee74f83e50f2cab11f5ff2` |
| `verify.sh` | `0b3dcce208fadf89ecc0b60d44fa1df32731f661ceca41ab4e03ec222ec5792f` |
| `Vojta build log` | `78ee46ddd51e67cc9ed2f2e1f2f9ecf4381f2ffc5a48d2ec9fb876858dbd29e4` |
| `Dependency source inventory` | `4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f` |
| `OAI source inventory` | `d434b8f6b8710bdfc4fe6932651e5dd285cf02b79df83edad488021c2ef74afc` |
| `SkolemPositivity.lean` | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| `DirectArrow_Tier1_SkolemPositivity_Row31.lean` | `f8d14f45590a7df609a5cf977a224e237fbb79cee2c292f8e3a43e6eb7b24efd` |
| `DirectArrow_Tier1_SkolemPositivity_Row31.olean` | `83ebc33c4a2a6598ad5d8916744f2b5ed4eee48deee31727e017311026c0d724` |
| `PolynomialValues.lean` | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` |
| `DirectArrow_Tier1_PolynomialValues_Row27.lean` | `5ecdc1c2fb8f864b1da906ebafd31ea462056efcd0ffbfa7782cb14ae7428ea1` |
| `DirectArrow_Tier1_PolynomialValues_Row27.olean` | `bfaa2de52bc501fda17901f66b18f79be02a9bbd4567cc76bd34327634ca97ce` |

[trusted_external_import] `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, Lean tree `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`. All 59 resolved Git package revisions matched the manifest, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Eleven dependency worktrees had changes consistent with upstream compatibility patches by reverse-application checks. None supplied a compiled module in this inventory. No compiled module came from any of the other sixteen packages with patch files either. No extra archive proof was imported. The two selected roots built successfully in 10,489 jobs. The source inventory for 10,492 available dependency objects includes cached artifacts and 1,566 OAI modules. These counts measure different things.

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
lake build OAI.NumberTheory.Vojta.Main OAI.NumberTheory.EffectiveVojta.SolverTheorems
Build completed successfully (10489 jobs).
```

### 1.4 Exact transcripts [theorem | kernel_verified | instance]

For each module the compiler produced the printed axiom lists below. A separate `leanchecker -v` process replayed the named module against its imports. The recheck loaded those imports again, checked local origin and replayed every declaration of the adapter. The fresh process traversed types and proof dependencies from the listed adapter roots, checked for disallowed constants and replayed the union in an empty kernel environment. These are three separate checks. The fresh count excludes unrelated ambient declarations and the archive placeholder proof. The private Mathlib suffix is an internal Chevalley lemma, distinct from either archive theorem.

The driver compares theorem **types** by `Kernel.isDefEq`. For individual Row 31 predicates it compares the proved type to the named proposition itself. The `conclusion` line compares only the closed body left after removing two outer binders. It carries no whole-file credit.

#### Row 31 · DirectArrow_Tier1_SkolemPositivity_Row31

From `2026-12-13T02:51:37Z` to `2026-12-13T02:51:45Z`, exit 0. Log SHA-256 `4ce5889d464d12c4ecef2208bde37b3bd6ba17e039a27aefeddb8b76a3bb542f`.

```text
$ lean -DwarningAsError=true -o DirectArrow_Tier1_SkolemPositivity_Row31.olean DirectArrow_Tier1_SkolemPositivity_Row31.lean
'Row31.forms_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.classFormExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.classFormCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.simpleList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.dominant_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.negative_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.oscillating_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From `2026-12-13T02:51:45Z` to `2026-12-13T02:52:03Z`, exit 0. Log SHA-256 `28e71fd6e25162aa6884f70ed4403b10793b3f5d408400fdf39ccdb7d4dc9d11`.

```text
$ leanchecker -v DirectArrow_Tier1_SkolemPositivity_Row31
replaying DirectArrow_Tier1_SkolemPositivity_Row31
```

From `2026-12-13T02:51:45Z` to `2026-12-13T02:52:17Z`, exit 0. Log SHA-256 `f679a2b2687d3d27e049e5c42ce27ad31a11eab146bab8cebc451d3d5cc77583`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31 recheck Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
module=DirectArrow_Tier1_SkolemPositivity_Row31 imports=12595 mode=recheck
defeq Row31.fromTrusted SkolemPositivity.statement false
conclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true
defeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true
defeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true
defeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 143303 flagged 0
reachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false
target kernel replay passed DirectArrow_Tier1_SkolemPositivity_Row31 163
```

From `2026-12-13T02:51:45Z` to `2026-12-13T02:58:39Z`, exit 0. Log SHA-256 `370223d82c767869fe47b04b8363b7b204755641f2ae665b281f6ae0d7d95afd`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31 fresh Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
module=DirectArrow_Tier1_SkolemPositivity_Row31 imports=12595 mode=fresh
defeq Row31.fromTrusted SkolemPositivity.statement false
conclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true
defeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true
defeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true
defeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 143303 flagged 0
reachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false
fresh kernel replay passed
```

#### Row 27 · DirectArrow_Tier1_PolynomialValues_Row27

From `2026-12-13T03:07:38Z` to `2026-12-13T03:07:50Z`, exit 0. Log SHA-256 `9bbb22c7ca7f5ff780ca101b4a6877556b0401d6a0513158215654304c06b285`.

```text
$ lean -DwarningAsError=true -o DirectArrow_Tier1_PolynomialValues_Row27.olean DirectArrow_Tier1_PolynomialValues_Row27.lean
'Row27.rays_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.affine_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.excludeLow_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.reindexSlope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.fewOfNonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.Vojta.truncated_height_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.rational_on_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.integer_on_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.single_parameter_few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.far_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.far_of_small_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.missing_natural' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.determinant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.triangle_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.packing_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.quadraticSlope_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.no_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.transfer_landau' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.high_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From `2026-12-13T03:07:50Z` to `2026-12-13T03:08:08Z`, exit 0. Log SHA-256 `e598afe84464fdee21550cd4f6b1c862f6cb5f201682afb6acaaab06e72a36e4`.

```text
$ leanchecker -v DirectArrow_Tier1_PolynomialValues_Row27
replaying DirectArrow_Tier1_PolynomialValues_Row27
```

From `2026-12-13T03:07:50Z` to `2026-12-13T03:08:21Z`, exit 0. Log SHA-256 `d0ffbf483919c6158be025f3f35d0fd5c0c909f778a6f0b8889f46d9bec31c07`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27 recheck Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality
module=DirectArrow_Tier1_PolynomialValues_Row27 imports=12012 mode=recheck
defeq Row27.fromTrusted PolynomialValues.statement false
conclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 140441 flagged 0
reachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false
target kernel replay passed DirectArrow_Tier1_PolynomialValues_Row27 134
```

From `2026-12-13T03:07:50Z` to `2026-12-13T03:14:36Z`, exit 0. Log SHA-256 `7349d984660563d81b32c8051f04c4222d03252129cfe1336a5aca2e0ae31767`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27 fresh Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality
module=DirectArrow_Tier1_PolynomialValues_Row27 imports=12012 mode=fresh
defeq Row27.fromTrusted PolynomialValues.statement false
conclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 140441 flagged 0
reachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false
fresh kernel replay passed
```

### 1.5 Recovery and reproduction [theorem | independent_audit | finite_test]

A dedicated one-time `r6i.8xlarge` Spot instance in `us-west-2c` started at `2026-12-13T02:25:30+00:00`. Both final adapter objects, the sources, build and trial logs, raw transcripts and driver digests were recovered and compared locally before termination. The instance identity is bound by SHA-256 `dce289f0ce7aa7a3c7b00170af053cc56b6aa6dd016929b0abab389061a2abe2`. The termination request at `2026-12-13T03:15:08Z` returned `shutting-down`. After the EC2 waiter, the CLI confirmed `terminated` at `2026-12-13T03:16:00Z` with reason `Client.UserInitiatedShutdown` and block-device mappings `[]`. The separate query for the encrypted 180 GiB delete-on-termination volume returned `[]`. No build instance or volume was retained.

The private captures are separate from the five landing files. Their SHA-256 digests are `a2e8c2197197a3e6bea0b7f7a1a87ec7f04a7a14c02a4b5409d23724854d6b4f` for the dependency sources, `3a9bdd975c34768cc40e05a37757160be0790460b201a249338950842dceb209` for the build and replay archive and `ff86e4d1da61ebe33a8c0c62de28104b227d14cfa313de6f09abdf61d419a230` for the lifecycle receipt. Failed intermediate trials in the build archive have no proof status. A preliminary help invocation selected the default leanchecker target and was stopped. Only the named runs above are credited.

The [standalone verifier](../checks/astra63_w20_lean4341_kernel_compile_row31_row27_check.py) pins observation SHA-256 `ef9697ce64ec59aab43d432bd6d1328583abca7147cdebd18b6ca6c854a37b00`. Run `python3 -B attacks/checks/astra63_w20_lean4341_kernel_compile_row31_row27_check.py` from the checkout. Its default checks the archive, source pins, both document seals, exact command vectors, statuses and output bytes. Use `--bundles` for the local raw captures. Use `--driver`, `--runner` and `--receipts` separately to recover the Lean driver, execution script and full observations. For an independent repeat, compile the two original modules in a fresh archive directory with the pinned Lake environment. Make both the archive and current directory visible on that Lean search path. In a fresh directory for each adapter, place its source, the driver as `AuditV5.lean` and the script as `verify.sh`. Its parent environment script should set the toolchain and search path. Run `bash verify.sh MODULE` with the literal module name from the corresponding transcript. The offline checks establish consistency with the recorded bytes. They provide neither an independent signature nor a second kernel implementation.

The verifier rejected all 81 planted changes with zero survivors. The tests change sources, banned proof primitives, import and archive references, command arguments, individual statuses, axiom lists, comparisons, counts, replay markers, package and cloud state, archive copies and document seals. The altered transcript cases recompute the individual log hash before the semantic check. All mutations are in memory.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**[implication | unchecked | universal]** Four proof arguments remain. The [prior arithmetic inventory](astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md#L2138-L2147) and the [paper sector descent](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L204-L213) explain why these are substantial.

1. [EVTailPort](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L1079-L1092) must turn a correct partial recursive program on encoded problems into a total computable cutoff uniform in order and height. The required strict relative error concerns the whole dominant sum. Uniform encodings, Newton fan refinement, recursive exceptional-locus elimination and termination remain open.
2. [BoundedPhases](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean#L1300-L1309) must compute both bounds above an arbitrary computable starting cutoff. This includes stable and oscillating cases, counts through five, exactly seven, and the noncritical count-six boundary. A negative lead gives cofinal returns, but the first bounded witness and the other phase cases still require proof.
3. [OutsideCount](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L1473-L1476) needs a degree-one Vojta specialization to a bound on distinct levels outside the small-witness range for nonnegative rational lattice polynomials outside the single-parameter case. Constructing the relevant pairs and heights, controlling pencil exceptions and proving the sieve and uniform counting estimates remain open. The small-box equivalence preserves this difficulty.
4. [SectionDescent](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean#L1478-L1485) needs a derivation of an eventual polynomial section for a hypothetical degree-above-two bijection in the remaining rational, integer-valued, globally unbounded-below case. The paper route requires classification, integral Hilbert irreducibility, cover arguments and descent. The section obstruction explains what would yield the contradiction. It does not construct a section.

The promotion test is a closed proof for each original `Statement` with no extra arguments, true whole-type comparison, permitted axioms and successful new replay on those bytes.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[theorem | independent_audit | instance]** Both current whole-type comparisons are negative. This rules out promoting these two adapters. It gives no counterexample to either mathematical statement, and makes no claim of logical independence. The earlier drafts explicitly identified missing proofs. No new mathematical refutation is asserted.

## 5. DO-NOT-REDO & KILL CRITERIA

* Reuse the compiled class-form proof, the two-ray descent and the quadratic count. A syntax-only check cannot establish these results.
* If a proposed sign proof supplies only cofinal negativity or an existential cutoff depending on the presentation, stop promotion at clause 3.
* If a counting proof assumes a global lower bound on every sector bijection, stop at the unbounded-below case. If it assumes a small witness for every level, retain only that special case.
* If the archive proof is reachable, an argument remains or the complete type comparison fails, withhold whole-file credit. Recompute the affected kernel receipts whenever the proof changes.

For each Markdown seal, replace just the report and inbox digests in that document with 64 zeros before hashing. The verifier and both Lean sources use raw SHA-256. The checker separately pins both document bodies with all three document digest fields zeroed.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] Class forms exist with the order bound for all permitted recurrences. Simple lists have dominant degree zero in every nonempty class. Every oscillating nonempty class has cofinal negative terms. All quadratic slope packings have rational slope. [implication | kernel_verified | universal] Each pair of named residual hypotheses yields its full archive statement."
  open_assumptions: "Row 31 requires EVTailPort and BoundedPhases. Row 27 requires TVOne to imply OutsideCount and SectionDescent. Both whole-type comparisons are false."
  hunches: "none"
  refuted: "none"
  do_not_redo: "Reuse the class forms and the quadratic wedge proof. Reject promotion if any added hypothesis remains in the complete theorem type."
  gate_c_delta: "0/6 anchors and 0/41 compiled files added. Gate C remains 1/6 and 1/41 compiled, 3/41 paper. Gate D remains 0/6 and 0/41."
  research_leverage: "HIGH — removes the general recurrence representation problem and the independent quadratic slope theorem from the missing formalizations."
  audit_needed: "Review the literal clause boundaries, algebraic reductions and Vojta applications before any future promotion."
  next_attack: "Construct the effective solver input for one nondegenerate dominant sum and prove the computable recursive cutoff needed by EVTailPort."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lean4341_kernel_compile_row31_row27.md 08a2a6194a8115a9328216de62749227ac499d43da8384ef8754c55666e0b366"
    verifier: "attacks/checks/astra63_w20_lean4341_kernel_compile_row31_row27_check.py 8626e12f784a1c6a3f3d1861bff6cdd6db51169cf365f0716db64ef78ece2cfb"
    inbox: "wiki/inbox/20261213-093000_astra63-w20_lean4341-kernel-row31-row27_3127.md 6bfaa314c30a6186f17d2e094928a597e9395ccae0d42b4b21df4fac2d0f8a9e"
    skolem: "attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31.lean f8d14f45590a7df609a5cf977a224e237fbb79cee2c292f8e3a43e6eb7b24efd"
    polynomial: "attacks/lean_direct/DirectArrow_Tier1_PolynomialValues_Row27.lean 5ecdc1c2fb8f864b1da906ebafd31ea462056efcd0ffbfa7782cb14ae7428ea1"
```
