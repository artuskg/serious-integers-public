# Rows 31 and 27 on Lean 4.34.1

Wave 21 · 2026-12-13T14:22:20+07:00 · Base `88a3c0c165c4202ab787d116861bb67bd97e1a86`

**Neither complete archive theorem is closed.** Lean verifies two stronger reductions, each with two explicit hypotheses. The pinned Gate C count stays at 1/6 anchors and 1/41 compiled files, with 3/41 paper closures. Gate D stays at 0/6 and 0/41. No promotion or ledger edit is requested.

## 1. LOAD-BEARING PROVED

### 1.1 What the kernel checked

**[theorem | kernel_verified | instance]** Each row passed compilation with warnings as errors, named-module replay, replay of every local declaration over its imports, and fresh replay of the dependency closure of all named proof roots. Each full type comparison was false. Removing two outer proof arguments left a closed body definitionally equal to the archive theorem type. Neither archive proof occurred in either transitive dependency closure.

| Row | Module declarations | Fresh declarations | Axiom queries | Flags | Full type | After two hypotheses |
|---|---:|---:|---:|---:|---|---|
| 31 · SkolemPositivity | 293 | 144210 | 40 | 0 | false | true |
| 27 · PolynomialValues | 189 | 140554 | 40 | 0 | false | true |

The only axioms in either union were `[propext, Classical.choice, Quot.sound]`. Row 31 clauses 1, 2 and 8 each compared true directly. Those three clauses were already established in [Wave 20](../wave-20/astra63_w20_lean4341_kernel_compile_row31_row27.md). The new results below extend those proofs.

### 1.2 Row 31

**[implication | kernel_verified | universal]** In [the adapter](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean), `bounded_of_tests` proves `SignThresholdEffective → PhaseTests → BoundedPhases`. For every computable starting cutoff it constructs lower and upper computable bounds uniform in order and height. The finite search covers both integer lists and the residue via a primitive recursive bound on the code, with defaults for extraneous codes. A nonempty presentation implies positive order. For a negative label just one presentation is enough. After the sign threshold the negative integer terms agree with every presentation, so the executable search uses only the exact integer recurrence. The maximum of all returned thresholds, the starting cutoff and the sign threshold is fixed before the first search. A total `Nat.rfind` search from that same index supplies the weak lower endpoint witness for each negative label. This implements [the finite box argument](progress_validation_and_next_attacks.md#L37-L54) without a separate oracle for signs of complex expressions.

**[theorem | kernel_verified | universal]** For any nonempty class form, `fixed_of_no_osc` forces a term with base equal to the positive dominant modulus and a top coefficient of strictly positive real part if the leading part never becomes negative. For normalized bases of modulus one, the partial sums of every nonconstant frequency are bounded by the geometric sum formula. If the constant contribution were nonpositive, nonnegative values would be summable and tend to zero. Simultaneous returns force every value to vanish. Conjugation and uniqueness make the leading sum real. Vandermonde injectivity now contradicts a nonzero top coefficient. The spectral mapping theorem lifts every class base to a characteristic root raised to the precise archive period. Two such roots generate a field of degree at most k². If their ratio has finite order j, the cyclotomic minimal polynomial gives φ(j) ≤ k². Each prime power dividing 2j is at most 2φ(2j) ≤ 4k² and so divides the archive factorial. Consequently every real base equals the positive norm when dominant (`base_positive`), and taking further positive powers preserves injectivity (`power_injective`). Applied to a root and its conjugate, the extra factor two expresses its real power as a squared norm. No splitting-field algorithm is assumed here.

**[theorem | kernel_verified | universal]** For every admissible recurrence and nonempty class form, `residual_six` proves that an unstable nonoscillating class of count at most seven has dominant degree one and count six. A lone positive top would dominate the lower terms uniformly. A second top has a conjugate partner, consuming six units or more, and every additional nonreal pair costs two.

**[theorem | kernel_verified | class]** For the oriented formula `CircleFormula`, the grid construction gives arbitrarily late one-sided returns with angle `t > 0` and `m*t ≤ 13` for irrational rotation. With `A > 0` and `B ≥ 0`, this proves cofinal negative values for `E < 0` or `E = 0` and `B ≥ 7*A`, including equality. The opposite small positive case at count six is genuinely critical under the exact all-real-argument definition. The stable inequality uses `0 ≤ A*L+C` and `B² ≤ 2*E*(A*L+C)` with `E ≥ 0`. These are the analytic steps in [S3](../wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L89-L115).

**[implication | kernel_verified | universal]** `ev_of_charts` proves `ArithmeticCharts → EVTailPort`. The request has field code, one patch carrying the equations and height/contact packet, degree bound one and coded tolerance. Under the one-patch equality, `encoded_iff` is the actual solver encoding equivalence. The solver's chosen index must be zero. Its exceptional set is the full proper closed cut including the omitted patch complement. Correctness rules out exterior excess with the stated field bound and all lifts. No choice of a computable code from existential coverage is used.

At each valid node the response may emit a threshold and finitely many lower-rank children. Beyond the local threshold every hit must pass to a child or violate the solver inequality. `walk_partrec` implements a depth-first worklist by `PFun.fix`. `walk_total` proves termination and exclusion of every later hit by well-founded induction on rank, which itself need not be computable. For coefficient mass at most `C` and a gap factor `1+1/(T+1)`, the explicit cutoff `C*((k+1)*(T+1))^(k+1)+1` suffices for the entire lower-modulus error by Bernoulli's inequality. Combining this cutoff with the traversal and finite maximum proves a total uniform strict relative error estimate under the local hypotheses. The actual imported root is [trusted_external_import] *Solvers.solve_correct* *(pinned Tier-1 external import)*.

### 1.3 Row 27

**[implication | kernel_verified | universal]** In [the adapter](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean), `descent_two_covers` proves the progression assertion for every sector bijection with `s < t` and two polynomial lifts as follows. For the same natural offset `r` and positive step `m`, suppose that each sufficiently large natural `n` has the prescribed rational polynomial coordinates in the lattice sector at levels `r+m*n^a` and `r+m*n^b`, respectively. The exponents exceed one and are coprime. Injectivity at levels `r+m*n^(a*b)` gives polynomial identities on the full line. Comparing exponents by expand and contract makes each first coordinate polynomial factor through the power map, and likewise the second. Integrality on late powers forces integrality at zero and on a full subprogression by denominator clearing. For a closed arc of width at most π, two oriented half-planes characterize membership. A wider arc is split into shorter arcs, with widths at least 2π giving the full plane. Eventual sign constancy for real polynomials transfers sector membership to the entire resulting tail, including both boundary rays. Reparameterizing by the output gives the archive-facing progression.

**[implication | kernel_verified | universal]** `square_sieve` starts with a set of primes and a bound `C*X/√log X` for distinct positive integers through every real `X ≥ 2` avoiding them. It proves the same order for integers of even valuation at each of these primes. Strip squares to write `n=b²u`, count the injective image at each fixed `b` through `2N/b²`, compare square roots of logarithms at cost `3√b`, then sum `b^(-3/2)`. A finite family of affine images of such integers, with input of size at most a constant times the larger of one and the absolute output, therefore satisfies `LandauFew`.

The independent residue estimate permits a varying prime through `C*N^(1-η)` for fixed `0 < η < 1`. It separates a set of at most `C*N^(1-η/4)` exceptional levels and allows at most `C*N^(3η/4)` levels in each remaining residue after clearing one denominator. `residue_few` sums the fibers and absorbs the logarithm. Eventual estimates extend down to every real `N ≥ 2`. All counts use arbitrary finite sets of distinct rational values.

Finally, `capture_of_tv` obtains one proper closed set for all the specified degree-one families with a positive linear excess in log height. The set is chosen before the two Weil representatives and the family. The threshold can depend on them. The imported root is [trusted_external_import] *truncated_height_inequality* *(pinned Tier-1 external import)*.

### 1.4 Source and execution evidence

**[theorem | independent_audit | instance]** All 41 regular TAR members, totaling 314,896 bytes, equal the corresponding checkout and base-commit blobs. The checker binds the statements tree `8c3d5478ea29beb686fda26c93088e09b2f1e045` and frozen tree `671bf8a2f973591ab3db64ffd491d5d5b9cdb1a2` both at base and at the current checkout. The shared checkout advanced during the run. The original archive files compile unchanged with their original placeholder warnings. PolynomialValues also emits a duplicate-namespace warning. The adapter-only warning policy is strict.

All 105 upstream entries in the frozen manifest match. The remaining entry is the local README. Its manifest hash binds the 4,592-byte document at `6ab544777752bee40496ef5aed2cc361cb7465e2`. The already amended README at the requested base is 5,094 bytes. The checker verifies the historical manifest entry and the current README independently against their Git objects. No frozen file was edited.

Both builds selected `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, Lean tree `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`. All 59 resolved Git revisions matched the package manifest, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Source inventories paired 10,492 available dependency objects, including 1,566 OAI modules. The inventory includes cached objects. The 10,489 jobs count build actions. The eleven modified dependency trees passed upstream patch reverse checks and contributed no compiled module to this inventory. The remaining sixteen patch diagnostics concern unused packages.

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
lake build OAI.NumberTheory.Vojta.Main OAI.NumberTheory.EffectiveVojta.SolverTheorems
Build completed successfully (10489 jobs).
```

| Artifact | SHA-256 |
|---|---|
| `Archive TAR` | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `Frozen manifest` | `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` |
| `README at manifest revision` | `34ddd00b9143c58bb822fdc03c67938e81b710e463a5ea13ea8426338ad6ebd9` |
| `README at base` | `c85aa0245d202995e8b758741dd3dc3e1da91ef0e9fd64752090fc95b0051508` |
| `Wave 20 row 31` | `f8d14f45590a7df609a5cf977a224e237fbb79cee2c292f8e3a43e6eb7b24efd` |
| `Wave 20 row 27` | `5ecdc1c2fb8f864b1da906ebafd31ea462056efcd0ffbfa7782cb14ae7428ea1` |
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
| `verify.sh` | `c2cdf5f189c025b47b70163a0c6863649b4ddcf0a2d8ea2a1b18b84eac9351cb` |
| `Initial Vojta build log` | `2a12f53cd890916044b60933c811366e3d7dc3ed7b450e29b415f5b58c212008` |
| `Replacement Vojta build log` | `1c4bfa97a0baebbada6d2e3e13606241b9804c3bd106c8e6bef3f3b03d7028ba` |
| `Unmodified statement compile log` | `97904405c5deeb10f29883437ccf7ec7caa040b90b081475c572efb2468a5d4e` |
| `Dependency source inventory` | `4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f` |
| `OAI source inventory` | `d434b8f6b8710bdfc4fe6932651e5dd285cf02b79df83edad488021c2ef74afc` |
| `SkolemPositivity.lean` | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| `DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean` | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` |
| `DirectArrow_Tier1_SkolemPositivity_Row31_v2.olean` | `a3a85546fef621d9f839de8e9d178eb3fff4f172a7983c3b2822c9a0ee38aecf` |
| `PolynomialValues.lean` | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` |
| `DirectArrow_Tier1_PolynomialValues_Row27_v2.lean` | `38d50fa6b1e74600b8a28358b5cb3d8a95a28d329eb8c53e5662a9eab0051178` |
| `DirectArrow_Tier1_PolynomialValues_Row27_v2.olean` | `622f3659c436145e7cbe8d2ca0876805be11ebbaca2b0d1f66dd4626c42adc52` |
| `compiled-deps.tar.gz` | `d9248e9e86fb6a7e7ab34b9ab793a547463eaf3035e05c05c7c69dcedeefdaf1` |
| `r2-intermediate.tgz` | `26ea5002c14fc746f52af2e42dd68b6462b36c87a6d2e677e9ef1713786e6fcd` |
| `row27.tgz` | `452f3c3a52878ee57e65f80f4c6a3f9b9315048a699b9d1abbdb86911cdc6dce` |
| `row31-r2.tgz` | `5d55c0abe165a90d5ff91b13e670a4520824c428d780506e6627a2e395095789` |
| `row31.tgz` | `889dace415b684801609353e689719bda289cc87a27db88368deb9b3e4af9e4c` |
| `lifecycle.json` | `f098f8d3a9dfdc8800ed612ffdccf85f62ddb66cd49f4c1135331942d06d9fb5` |
| `EffectiveVojta/SolverTheorems.olean` | `696de8f68b7b3987a8640f8ec56de723090de50d1e49915f681b3d05874b4026` |
| `Vojta/Main.olean` | `b93b9a10be21c835ecec2d916f542f9ea52a159692819ede0b39a238ec4234a0` |

### 1.5 Verbatim adapter transcripts

The driver compares the full type using `Kernel.isDefEq` before checking the closed body. The named-module checker, local replay against prior imports and empty-environment replay are separate processes. The fresh count is the union of dependencies of the listed proof roots. The private Chevalley suffix in the transcript is a Mathlib lemma. The driver rejects the archive proof, other unapproved statement suffixes, unsafe or partial dependencies, extra axioms and the listed compiler reduction primitives.

#### Row 31 · DirectArrow_Tier1_SkolemPositivity_Row31_v2

From `2026-12-13T06:50:20Z` to `2026-12-13T06:50:34Z`, exit 0. Log SHA-256 `39186e75ad40dba25d3b098c130fac07bb4a80688c6515dbaee8baaf24266f2e`.

```text
$ lean -DwarningAsError=true -o DirectArrow_Tier1_SkolemPositivity_Row31_v2.olean DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean
'Row31.forms_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.classFormExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.classFormCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.simpleList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.dominant_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.negative_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.oscillating_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.value_dataOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.aggregate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.presented_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.one_sided_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.circle_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.circle_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.no_negative_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.critical_not_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.find_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.bounded_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.walk_partrec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.walk_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.price_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.subdominant_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.tail_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.encoded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.cut_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.no_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.expand_partrec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.ev_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.lead_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.vanishing_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.fixed_of_no_osc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.unique_top_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.small_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.twice_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.ratio_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.lift_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.base_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.power_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row31.residual_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From `2026-12-13T06:50:34Z` to `2026-12-13T06:50:53Z`, exit 0. Log SHA-256 `512b9398e697a4a329c5e238efa6d620c18992148ce1df3a86af9141d2c95c18`.

```text
$ leanchecker -v DirectArrow_Tier1_SkolemPositivity_Row31_v2
replaying DirectArrow_Tier1_SkolemPositivity_Row31_v2
```

From `2026-12-13T06:50:34Z` to `2026-12-13T06:51:13Z`, exit 0. Log SHA-256 `94fab6ddbb0f81ad9567ef121d81470ec118b5facc38d10ea4761e2521cc8ee2`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31_v2 recheck Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative,Row31.value_dataOf,Row31.aggregate_spec,Row31.presented_pos,Row31.one_sided_returns,Row31.circle_negative,Row31.circle_stable,Row31.no_negative_lead,Row31.critical_not_tame,Row31.find_negative,Row31.bounded_of_tests,Row31.walk_partrec,Row31.walk_total,Row31.price_lt,Row31.subdominant_bound,Row31.tail_of_descent,Row31.encoded_iff,Row31.cut_singleton,Row31.no_excess,Row31.expand_partrec,Row31.ev_of_charts,Row31.lead_real,Row31.vanishing_mean,Row31.fixed_of_no_osc,Row31.unique_top_stable,Row31.small_residual,Row31.twice_order,Row31.ratio_period,Row31.lift_base,Row31.base_positive,Row31.power_injective,Row31.residual_six SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
module=DirectArrow_Tier1_SkolemPositivity_Row31_v2 imports=12595 mode=recheck
defeq Row31.fromTrusted SkolemPositivity.statement false
conclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true
defeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true
defeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true
defeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 144210 flagged 0
reachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false
target kernel replay passed DirectArrow_Tier1_SkolemPositivity_Row31_v2 293
```

From `2026-12-13T06:50:34Z` to `2026-12-13T06:59:20Z`, exit 0. Log SHA-256 `ffc9d37a11d45c17d7ae8e95a3b70340c0d53c51c3137ef158694a1ef48c7a8f`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31_v2 fresh Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative,Row31.value_dataOf,Row31.aggregate_spec,Row31.presented_pos,Row31.one_sided_returns,Row31.circle_negative,Row31.circle_stable,Row31.no_negative_lead,Row31.critical_not_tame,Row31.find_negative,Row31.bounded_of_tests,Row31.walk_partrec,Row31.walk_total,Row31.price_lt,Row31.subdominant_bound,Row31.tail_of_descent,Row31.encoded_iff,Row31.cut_singleton,Row31.no_excess,Row31.expand_partrec,Row31.ev_of_charts,Row31.lead_real,Row31.vanishing_mean,Row31.fixed_of_no_osc,Row31.unique_top_stable,Row31.small_residual,Row31.twice_order,Row31.ratio_period,Row31.lift_base,Row31.base_positive,Row31.power_injective,Row31.residual_six SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
module=DirectArrow_Tier1_SkolemPositivity_Row31_v2 imports=12595 mode=fresh
defeq Row31.fromTrusted SkolemPositivity.statement false
conclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true
defeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true
defeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true
defeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 144210 flagged 0
reachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false
fresh kernel replay passed
```

#### Row 27 · DirectArrow_Tier1_PolynomialValues_Row27_v2

From `2026-12-13T06:44:39Z` to `2026-12-13T06:44:57Z`, exit 0. Log SHA-256 `f7948d7e6b1fc3922347dc2defbe695e6c23d01979292b91200d19f8c9861edc`.

```text
$ lean -DwarningAsError=true -o DirectArrow_Tier1_PolynomialValues_Row27_v2.olean DirectArrow_Tier1_PolynomialValues_Row27_v2.lean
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
'Row27.short_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.sector_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.agree_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.unpower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.integral_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.section_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.lift_to_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.descent_two_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.strip_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.compare_logs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.sieve_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.square_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.parity_few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.power_landau' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.residue_few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.capture_of_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.outside_of_pencils' depends on axioms: [propext, Classical.choice, Quot.sound]
'Row27.sections_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From `2026-12-13T06:44:57Z` to `2026-12-13T06:45:16Z`, exit 0. Log SHA-256 `1be17b4f6e0b7838ecc9f33ec74adebb87eda538847fb0e4e4e120294643ec74`.

```text
$ leanchecker -v DirectArrow_Tier1_PolynomialValues_Row27_v2
replaying DirectArrow_Tier1_PolynomialValues_Row27_v2
```

From `2026-12-13T06:44:57Z` to `2026-12-13T06:45:35Z`, exit 0. Log SHA-256 `55dbd74ee75b34f91e248bc8f7bc42a6c17c3081e564bad4ac6b37619216c32e`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27_v2 recheck Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp,Row27.short_arc,Row27.sector_tail,Row27.agree_covers,Row27.unpower,Row27.integral_sample,Row27.section_identity,Row27.lift_to_progression,Row27.descent_two_covers,Row27.strip_pairs,Row27.compare_logs,Row27.sieve_layer,Row27.square_sieve,Row27.parity_few,Row27.power_landau,Row27.residue_few,Row27.capture_of_tv,Row27.outside_of_pencils,Row27.sections_of_covers PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality
module=DirectArrow_Tier1_PolynomialValues_Row27_v2 imports=12012 mode=recheck
defeq Row27.fromTrusted PolynomialValues.statement false
conclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 140554 flagged 0
reachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false
target kernel replay passed DirectArrow_Tier1_PolynomialValues_Row27_v2 189
```

From `2026-12-13T06:44:57Z` to `2026-12-13T06:53:52Z`, exit 0. Log SHA-256 `3df2006199bdbc98086f631c22a76df99b22bfc4f25876d86a809a32f4fdd8d2`.

```text
$ lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27_v2 fresh Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp,Row27.short_arc,Row27.sector_tail,Row27.agree_covers,Row27.unpower,Row27.integral_sample,Row27.section_identity,Row27.lift_to_progression,Row27.descent_two_covers,Row27.strip_pairs,Row27.compare_logs,Row27.sieve_layer,Row27.square_sieve,Row27.parity_few,Row27.power_landau,Row27.residue_few,Row27.capture_of_tv,Row27.outside_of_pencils,Row27.sections_of_covers PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality
module=DirectArrow_Tier1_PolynomialValues_Row27_v2 imports=12012 mode=fresh
defeq Row27.fromTrusted PolynomialValues.statement false
conclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true
axiom propext
axiom Quot.sound
axiom Classical.choice
suffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement
closure 140554 flagged 0
reachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false
fresh kernel replay passed
```

### 1.6 Reproduction

See the adapter transcripts above and the [Lean guide](../../LEAN.md). The infrastructure receipts and their checker are internal.


















## 2. CONDITIONAL / PARTIAL / NUMERIC

These are the exact surviving arguments of [Row 31](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2681-L2687) and [Row 27](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2178-L2184). Each is sufficient for its part of the reduction. No claim of logical minimality or impossibility of another route is made.

* **[PhaseTests](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2238-L2253)** requires one total computable map from a pair of integer lists and a residue to a Boolean and a natural number. True certifies one presentation with a missing positive top, a negative lead, or the negative circle branch. False must handle every presentation by stability above the output, a verified stable or critical circle case, or failure of both phase tests outside degree-one count-six. The last alternative now excludes tame classes by a proved theorem. Effective exact decomposition, relation lattices, real quantifier elimination, the remaining normalization to the circle formula and certified output selection are still missing. The proof of the period bound supplies structural facts only.
* **[ArithmeticCharts](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2661-L2666)** requires a computable seed, partial-recursive request and response programs, and two local correctness specifications. [SeedSpec](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2526-L2532) chooses the gap and covers all exponentially small visits beyond a coefficient threshold. [Charts](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2648-L2659) realizes actual smooth projective data with the field, patch, two height systems and contact model. It must turn each proper cut into lower-rank children covering hits or proving quantified exterior excess above a local cutoff. Construction and certification of these models, the height comparison and the dimension descent in [S1–S2](../wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L24-L87) remain open. The frozen solver works on **already encoded** data. An existential coverage statement does not itself give a partial-recursive input generator.
* **[PencilArithmetic](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2156-L2159)** must turn degree-one capture into the affine parity or residue estimates for every nonnegative rational lattice polynomial outside the single-parameter branch. This includes the base sieve, or geometric height and exceptional-curve estimates and uniform counting in a good residue. The proof does not assert that the parity alternative is available for every polynomial.
* **[CoverArithmetic](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2161-L2167)** must produce the two polynomial lifts for the residual high-degree, integer-valued, globally unbounded-below sector bijection. This includes branch classification, nondensity and extraction of lifts where applicable. Neither Hilbert irreducibility nor the log-geometric specialization in [the paper argument](../wave-20/astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L181-L214) is supplied by the capture lemma alone.

The next gate for each row is a proof of both residuals or a valid replacement, followed by a closed proof of the unmodified statement. A new whole-type comparison must return true and the exact sources must pass the three replay checks with only permitted axioms.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[theorem | kernel_verified | instance]** Neither current `fromTrusted` type is definitionally equal to its archive theorem type. The failure concerns the extra arguments only. No mathematical counterexample, negative computability theorem or new erratum is claimed.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a phase search begins before the common maximum of the cutoffs, it cannot use the current first-witness proof. Reuse the exact integer search after that maximum.
* If an argument uses the affine equation alone for the exceptional set, require a separate treatment of the patch complement. If children lack a proved decreasing rank, the traversal theorem cannot establish termination.
* If a residue estimate ignores discarded exceptional levels, require their count before summation. If the two power lifts use unrelated levels or share a nontrivial common exponent, the current descent theorem cannot be applied.
* If any outer argument remains, withhold whole-file credit regardless of the fresh replay count.

The checker seals each document with the report and inbox digest fields zeroed, while retaining the verifier hash. It also checks the document bodies with all three mutual digest fields zeroed. The Lean and verifier digests are ordinary byte hashes. The handback includes the raw document hashes.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] Nonempty class forms with nonnegative lead have a positive real top term. The printed period forces positive real dominant bases and preserves injectivity under all powers of positive exponent. The unstable nonoscillating case through count seven has degree one and count six. [implication | kernel_verified | universal] Local certificates imply a computable phase window and relative tail. Two coprime polynomial power lifts imply a progression in any closed sector. The parity and residue hypotheses each imply LandauFew."
  open_assumptions: "ArithmeticCharts and PhaseTests for Row 31. PencilArithmetic and CoverArithmetic for Row 27. Whole-file type comparisons are false."
  hunches: "none"
  refuted: "none"
  do_not_redo: "Reuse the finite maximum, return estimates, traversal, sector geometry and descent. If either root retains any outer hypothesis, give it zero whole-file credit."
  gate_c_delta: "0/6 anchors and 0/41 compiled files added. Pinned baseline 1/6 and 1/41 compiled, 3/41 paper. Gate D 0/6 and 0/41."
  research_leverage: "HIGH — cuts the computable search and rank traversal away from local arithmetic, and removes the two-cover descent step from sector classification."
  audit_needed: "Check realizability of the four arithmetic inputs, especially effective chart construction and exceptional values in the residue bound."
  next_attack: "Construct a computable normal form for the maximal-modulus terms and certify the relation-lattice and real algebraic tests used by PhaseTests."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_lean4341_close_row31_row27.md ae24ebcbb48954c5843f65fd03d206f4da82b0afd6ba969808eb93b9fb7adf31"
    verifier: "internal receipt checker d4033a4973640bc4fe3738ec50165a43163362b85f1e9e9d7402d01216c87a36"
    inbox: "wiki/inbox/20261213-140000_astra63-w21_lean4341-row31-row27_a31b.md 4e842d2e07a0c00b18af60436c3fc537f6a4bd6c4dfa764591e476e85263cdc2"
    skolem: "attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5"
    polynomial: "attacks/lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean 38d50fa6b1e74600b8a28358b5cb3d8a95a28d329eb8c53e5662a9eab0051178"
```

## EE Feedback

One instant query took 0.46 seconds and surfaced earlier recurrence evidence and the Newton refinement correction.
It gave no executable algebraic classifier or geometric chart program.
