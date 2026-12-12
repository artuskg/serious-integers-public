# Wave 20 external P2/P3 closure and Lean import sweep (Fable 5.2 max): cghart's orbit lemma ported, Olivier's Skolem certificates, the three Brox forks, Grogan, the Ruach-Tov fixtures, Brasca, abcBeale, Turchet and Goel

**Date:** 2026-12-13 (dispatched 2026-12-12). **Role:** independent closure audit of the remaining P2 and P3 targets of the external-mining checklist, with one Lean import, for Stage B, Wave 20. Dispatched at our commit `8d30cf2`; frozen at head `ee7233d` (69 commits later; §13 says what moved).

**Verifier:** [`attacks/checks/fable52_bedrock_w20_ext_p2p3_closure_check.py`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py), SHA-256 `d11eb1df3e0126c0e480db34e2f4a475b6e15ba06a12efc8016f70c85e080702`, 3,081 lines. Final run on a remote Linux CPU host: **86 checks pass, 0 fail, 35 planted negative controls rejected, 0 accepted**. The default run uses the Python standard library only and has 74 checks; the other 12 need PARI/GP, a C++ compiler or a checkout of the audited Skolem repository (§12).

**Lean module:** [`attacks/lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean), SHA-256 `f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699`, 1,953 lines. Compiled on the remote host under Lean 4.34.1 with the pinned Mathlib: exit 0, 0 warnings, 0 errors, kernel replay passed, 131 theorems and 138 stored declarations audited, standard axioms only, no archive placeholder among the dependencies (§2.4).

**Rules followed:** *research governance* *(private archive)* and the [lane completion schema](../../tools/LANE_COMPLETION_SCHEMA.md). Gate C and research leverage are reported separately. Sibling seats cover Brox `main`, Dexter, Lui, Elura172 and the four-way combined construction; none of that is repeated here.

| Repository | Pinned commit | Git tree | Files |
|---|---|---|---:|
| [`cghart/alpoge-statements-audit`][cg] (Chris Hart), `main` | `806f5356a815ddc7129f8642623032f2be81c4a2` | `6c5bce003f03bd4efe93a639ab0ee09444f60766` | 115 |
| [`antoine-olivier/alpoge-statements-audit`][ol] (Antoine Olivier), `main` | `b97ae5f5fcf3f70b278a3c9c53ccc676523cff36` | `90e73f84909cca6639b7a7c1e95873bc62285699` | 61 |
| [`rnml/absolute-shtukas-reverse-engineering`][rn], `research/F0-8-cm-li-benchmark` | `672e58b59fcbd4d5e5e5021d7fa522160dcf97ff` | `cf03a8fa1fcd84f761947d58dfc6376aa6f031da` | 167 |
| [`mccaffrey-jonathan/Absolute-shtukas-reverse-engineering`][mw], `research/F0-5c-milnor-wood-template` | `c06a6fd3198c96478decf0125c7729a87947c9e2` | `66b4398c1aff098c6f7fa297e30ece7306e8d1e6` | 349 |
| the same fork, [`research/A2-sum-product-reduction`][a2] | `7f15a48ac6372f351d2fc8112b939946e5f1e98f` | `33e8645d645a4d8b59b7c744dca7a2d01dcc47b0` | 353 |
| [`smaiti1/Absolute-shtukas-reverse-engineering`][sm], `main` | `7993b45df84958334d1f552ddeb80c40e0359a21` | `cf7a3933118eeed080637cc1069e5fe5fe0c9746` | 294 |
| [`jconorgrogan/absolute-shtuka-backtest`][gr], `main` | `19f067d25fa398df3290e448a37f4e74a9b82dd4` | `9aeb8d5dd5e6ac8dea3c2d020713344b6f44b0de` | 27 |
| [`Ruach-Tov/shtuka-fixtures`][rt], `main` | `79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf` | `303be228d41b17225605f72309fd4f70ae741099` | 8 |
| [`riccardobrasca/statements_12_07`][br] (Riccardo Brasca), `main` | `cf33598912f22fb27710f3dc09dba2623aa1c0af` | `67a431d06a2985056312837cf883a96aa9631b77` | 52 |
| [`google-deepmind/formal-conjectures`][fc], `main` (comparison side) | `599cfdfc8758de33186b134b3da34563305b7e9c` | `621e74a06d7aad88b9fc93629fa02d2dbdcc3a58` | 2,325 |
| [`PrototypeVersions/abcBeale`][ab], `main` | `4c0c7f5ea3bed00f772a2c51a0e079d8517b421c` | `695c6d93794f1c2a8733ee297becec4c675d0505` | 18 |
| [`amosturchet/0812-consequences`][tu] (Amos Turchet), `main` | `438e4de128f8fa18566e57d7f0d2fa4766ef356b` | `982c4d1b566a3ae9208a3125f72879b96c6b4776` | 34 |
| PR #7 head, on the fork [`markprizmic1-source/0812-consequences`][t7] | `86592b99229ad4e570c4d58fba2b2617c5e6caf7` | `9450023dffecb529bd145229dc6eb84ecd2b0419` | 47 |
| Goel, [rank and class-group regulators][go], `main` | `3e38655e39c5abc248e8b02976069d1641709cfe` | `c3918b870d337377fbcc886c53d792f8956136f6` | 3 |
| the same repository, [`palomar/v2.01`][gv] | `446d5cfed80f0d8fe6a9cc3efb5205b250dfbca2` | `8195778b3ab90e3749644c3b1847d391ab910e8f` | 34 |
| Goel, [strong Malle][gm], `main` | `12d72ff66514e054108281804c43840a288c7d3a` | `6cfeef2fcf6e02c4581b477b4f7e95f05fd5e641` | 7 |
| the same repository, [`palomar/v2.01`][gw] | `455fe04301eb7d0a15647e7cf8d46e0e609a2f59` | `0d5b7427d417e04133797fa5283722aaec088307` | 53 |
| [`JoseBrox/Absolute-shtukas-reverse-engineering`][bx], `main` (one chapter cited for comparison; a sibling seat's target) | `a26553bc902baaeecc984869e18ca43cecc0be38` | `c6a8925da5b1642e0a599bc5cd8ae85872472a24` | 457 |

## Outcome

**Verdict key.** VERIFIED: recomputed or re-derived by this audit, or compiled here with the kernel's axiom list inspected. QUALIFIED: correct in the part checked, with a stated limit. REFUTED: false as written. UNVERIFIED: read, not checked. Rows marked "(internal)" are claims of our own earlier review of the same source, re-checked here because the brief asks for an independent replay.

| Target | Rows | Claims | VERIFIED | QUALIFIED | REFUTED | UNVERIFIED |
|---|---|---:|---:|---:|---:|---:|
| cghart (§2) | `C` | 10 | 7 | 2 | 0 | 1 |
| Olivier (§3) | `O` | 8 | 6 | 2 | 0 | 0 |
| The three Brox forks (§4) | `F` | 16 | 12 | 2 | 0 | 2 |
| Grogan (§5) | `G` | 7 | 4 | 2 | 0 | 1 |
| Ruach-Tov (§6) | `U` | 8 | 4 | 3 | 1 | 0 |
| Brasca (§7) | `B` | 6 | 6 | 0 | 0 | 0 |
| abcBeale (§7) | `P` | 11 | 8 | 3 | 0 | 0 |
| Turchet, Goel and the Selmer bound (§8) | `K` | 11 | 10 | 0 | 0 | 1 |
| **Total** | | **77** | **57** | **14** | **1** | **5** |

**Gate C: 0/6.** No source proves, refutes or reduces a universal anchor, and none claims to. The 41 archive files are untouched. `K_qual = 21` and `K_exact = 28` are unchanged ([ledger](../../STRENGTH_LEDGER.md#L94)).

**cghart (Lean import).** The pure orbit lemma is correct and is now a module of ours on the pinned toolchain. The port proves more than the source states: the first clause of `PureShimura.WellDefined` follows from the first conjunct `ModelHeights` of the heights file alone, at level 3, using three fields of the projective model. With the Wave 8 least-hull theorem this leaves exactly two premises between `ZilberPinkHeights.Statement` and the pure conjunct of the conjecture file: special sets are irreducible, and the maximal chain has the stated dimension. The mixed closed-hull clause is unconditional and compiled. Neither Zilber–Pink conjunct is proved. The abelian ERH file is sound at the tested place ($p=2$, $\mathbf Q(i)\subset\mathbf Q(\zeta_4)$: factor $1-z$) and cannot reach a nonabelian field: any factorization of the kind its structure asks for forces the field to be abelian. An explicit $A_5$ quintic certifies this.

**Olivier.** His certificates are sound for the corpus he states. The order-4 family that defeats every single-prime certificate, its repair modulus and the Chinese-remainder rule are from our own earlier review; all three replay. New here: the zero set modulo every admissible prime power is exactly one residue class, which decides every odd modulus in closed form (checked against brute force on 1,235 pairs); the least certifying moduli (the repair modulus $(b+1)(b^2+1)$ is not minimal for $b=6,10,12$); a modulus at the bad prime that certifies the one-sided problem the archive states; and two further sequences that, with the internal boundary example, bound what any composite modulus can do. The order-4 obstruction is non-archimedean and the order-6 deceptive prefix of our Wave 20 lab is archimedean; neither method sees the other's obstruction.

**The three Brox forks.** `smaiti1` has nothing beyond the parent repository. `mccaffrey-jonathan` has two commits of its own, which are the parent's PRs #15 and #16; both were audited by us in Wave 6. `rnml` has three commits: a CM benchmark for Li coefficients and a reduction of a unit-shift question to Erdős and Wirsing. The full orbit at discriminant $-167$ has $\lambda_2=2.914573474246>0$, while the signed pair of two classes at equal height gives the kernel value $-6.368\times10^{-5}<0$: positivity is a property of the whole orbit and not of the pair kernel. Three additions are ours: the scan to $D\le6000$, the exact cancellation of the $y^2$ terms on the orbit, and a calibration of the fork's open lemma, which is at least as hard as excluding Landau–Siegel zeros. The moving-target count that the fork tests on 36,028 pairs is proved here by holomorphic dynamics, with an equality family; it is also a case of an inequality already on the parent's `main`. No fork contributes an arithmetic mechanism.

**Grogan.** The short-column sandwich is one determinant inequality plus the product formula. Its published constant $2\log N!$ is never attained for $N\ge3$; the sharp constant is the maximal determinant of a sign matrix. The author says the repository is not a proof, and nothing in it is refuted. No independent mathematical input survives.

**Ruach-Tov.** All seven fixture files compile unchanged. The suite accepts 35 adversarial inputs and one theorem about its own predicate, compiled here in one file. The predicate that the second fixture calls the product formula had been found vacuous by an earlier internal audit; a short Lean proof compiled here shows that it is equivalent to the non-vanishing of two products, so that description is refuted. On the bad-prime criterion: the internal saturated-image lemma is correct, a single kernel vector can give a false negative when the map is not injective, and the specialized bound fails at every prime dividing a shift, which includes all small and wild primes.

**Brasca and abcBeale.** Brasca's 41 statement files are byte-identical to the archive, and his five comparison files build and are sound. All five point from the archive to Formal Conjectures; for abc, sum-product and Serre a reverse implication would need explicit constants that the targets lack, and for ERH it would need the analytic continuation. The Beal note's exclusion logic is airtight given the cited classifications, of which the one for two cubes was opened and says what the note says. An independent engine reproduces its search at cutoff 24,000 and our extension to 100,000, with 128-bit headroom to cutoff 991,974. The two-cube descent, left unverified by the earlier internal note, is verified by hand.

**Turchet, Goel and the Selmer bound.** The single-degree Selmer bound is correct, including the coefficient $1/4$ at $\ell=2$, the vanishing of $H^1(R,E[\ell])$ and the discriminant support, and it is sharp as a statement about groups. On the test curve the bound gives 32, the smaller search gives 4, and the true value is 2. Goel's Theorem A is a correct conditional theorem on the archive's class-group clause; it is more general, and where both apply it uses that clause at degree 66 against our 4. PR #7 adds 13 consequences; six were re-derived, and none joins two archive files.

**What transfers to our programme.**

1. One Lean module, with a two-premise pure consumer and an unconditional mixed clause (§2).
2. A sharper statement of what a modular Skolem certificate can and cannot do (§3.3, §3.4).
3. A hardness calibration that removes one target from the CM line: uniform positivity of $\lambda_2$ on CM orbits should not be attempted as a lemma (§4.2).
4. A proved five-point count with its equality cases (§4.5).
5. Two guards on the November first-order criterion (§6.2), proposed as errata rows in §11.

## 1. Custody, method and limits

**Pins.** Every repository was fetched on the remote host as a bare mirror and exported read-only at the commit in the table. All branches, pull requests, issues and forks were listed through the public API with read-only requests. cghart has one branch, three open and two closed issues, and no pull request or fork. Olivier has one branch and the tag `v1.0.0`. Grogan has three commits and one issue without mathematical content. Ruach-Tov has four commits. Brasca and abcBeale have no issue or pull request. Turchet has PRs 1 to 5 closed, PR 6 open (a divider) and PR 7 open with one commit, 13 additions and no review. Goel's account lists 21 repositories named `paper_*`; the two cited by the checklist were read, on `main` and on `palomar/v2.01`.

**Fork ancestry.** Each fork branch was compared with the parent by commit. `smaiti1` is an ancestor of the parent's `main`. `mccaffrey-jonathan` has ten branches, of which eight are the parent's own commits; the two others end in `7f15a48` and `c06a6fd`, the heads of the parent's closed PRs #15 and #16. `rnml` has three commits of its own (`fee24f4`, `dfd452a`, `672e58b`) on a `main` that is an ancestor of the parent's.

**Method.** Each claim was re-derived on paper, or recomputed by an independent implementation, or compiled. The verifier contains no code from an audited repository except in two labelled places: an optional replay that imports Olivier's own certificate checker, and transcriptions of the fixtures' definitions, which are tested against the fixtures' own Lean evaluations. All computation ran on the remote host at reduced priority. Nothing was built locally.

**What was already known internally.** The earlier internal review of these sources (*checklist* *(private archive)*, in its current form) had reached several results that this audit re-checked and does not claim: an independent check of all 11,001 Skolem records (*note* *(private archive)*), the order-4 family, its repair, the Chinese-remainder rule and the boundary example (*note* *(private archive)*); the CM identities, the conditionally negative pair kernel and the $-167$ pair (*note* *(private archive)*); the saturated-image lemma and its first-order test (*note* *(private archive)*); the elimination of Grogan's sandwich to an existence condition (*note* *(private archive)*); the Beal extension to 100,000 (*note* *(private archive)*); the single-degree Selmer bound (*note* *(private archive)*); the plan for the cghart port (*note* *(private archive)*); a static read of cghart's and Grogan's files in Wave 15r, which recorded what a port would gain and asked for one ([audit](../wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md#L186-L265)); and a catalogue of the seven fixture files with three defects, among them the vacuous predicate of the second file ([audit](carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L172-L184)). §13 lists, target by target, what is new here. A refresh of that review was committed after most of this audit was done. It touches these targets in six places, which are cited where they occur (§2.3, §2.5, §4.2, §5.6, §6.1, §8.6) and listed in §13. A second internal pass followed while this report was being written: a register of 150 claim decisions over the same external sources (*register* *(private archive)*, commit `388f9bc`), committed after this lane's module and verifier were frozen. Its entries that meet this report are cited by identifier where they occur and listed in §13, and its three check scripts were replayed (§12). Where both give a number, the numbers agree. Two of its open items are what this lane delivers: a compiled orbit proof with a consumer of exactly three inputs (*FM-02* *(private archive)*; §2.5), and an independent check of the counting step of the Selmer bound (*DS-10* *(private archive)*; §8.2).

**Limits.** The builds of cghart, Grogan and abcBeale (Lean 4.36) and of Goel (Lean 4.35.0) were not replayed; their statements were read, and the ported part of cghart was recompiled on our toolchain. Brasca's build (Lean 4.33.1) was replayed. Part E3 of cghart's file was read and not ported. The fork's Lean file for PR #15 was not recompiled here; Wave 6 did that. Literature is cited from the sources' own bibliographies and, where stated, from memory; two primary sources were opened (§7.4). The post-dispatch commits `a515b6f`, `c29a2d6` and `9f3fd2a` of other lanes the refreshed internal review `11f5a02` and the register `388f9bc` bear on several comparisons and are cited, not audited. Replaying the register's scripts reproduces its numbers; it is not an independent derivation.

## 2. Target 1: cghart, the Zilber–Pink orbit lemma and the abelian ERH file

### 2.1 What the source proves

The file [`Reductions/HigherDim/ZilberPinkWellDefined.lean`][cg-orbit] has 2,112 lines and two halves.

Pure half. Every point of a Hermitian domain has a frame ([L265–L282][cg-frame]). Every `Closed` set is invariant under the arithmetic group ([L599–L617][cg-closed-arith]). For a subgroup $\Gamma'$ of finite index in $\Gamma$, the product over $\Gamma/\Gamma'$ of inverse translates of a linear combination of weight-$k$ forms for $\Gamma'$ is a form of weight $k[\Gamma:\Gamma']$ for $\Gamma$ ([L620–L749][cg-prod]). The orbit theorem ([L751–L902][cg-orbit]) says that, under `ZilberPinkHeights.Statement`, every $\Gamma$-orbit of a point is a `Subvariety`; its second half is the separation and invariance argument ([L858–L902][cg-sep]). With the least special hull ([L451–L466][cg-least]) this gives the two-premise reduction ([L904–L920][cg-two]).

Mixed half, from [L924][cg-mixedsec]. Every point of a mixed Hermitian domain has a frame ([L1472–L1570][cg-mixedframe]). Every closed set equals its hull under `OrbitEquivalent` ([L1667–L1775][cg-hull]). Part E3 ([L1777–L2075][cg-e3]) carries the mixed half of the heights statement across the two archive files. The endpoint ([L2077–L2108][cg-end]) derives the mixed conjunct from `MixedShimuraBounds.EffectiveBound` and four of the five well-definedness clauses.

### 2.2 The argument

Let $\Gamma$ be arithmetic and $\Gamma'=\Gamma\cap\Gamma(3)$, of finite index. The model promised by the heights file at level 3 consists of forms $\theta_1,\dots,\theta_r$ of one weight $k$ for $\Gamma'$ with two properties: they have no common zero on the domain, and the projective point $[\theta(J)]$ determines the $\Gamma'$-orbit of $J$.

Fix $J$ with frame $B_0$ and put $v_0=\theta(B_0)\ne0$. For a linear functional $\alpha$ with $\alpha(v_0)=0$ set

$$F_\alpha(B)=\prod_{c\in\Gamma/\Gamma'}\ \sum_i\alpha_i\,\theta_i(\gamma_c^{-1}B).$$

This is a form of weight $k[\Gamma:\Gamma']$ for $\Gamma$, and it vanishes on $\Gamma J$, because one factor is $\alpha(v_0)$ up to the automorphy factor. If $J'\notin\Gamma J$, the finitely many projective points $[\theta(\gamma_c^{-1}J')]$ all differ from $[v_0]$ by the separation property. A functional that kills $v_0$ and none of finitely many other projective points exists over $\mathbf C$, so $F_\alpha(J')\ne0$ for that $\alpha$. The orbit is therefore the common zero set of the $F_\alpha$: it is `Closed`.

Irreducibility is formal. Every closed set is $\Gamma$-invariant. If two closed sets cover the orbit, one contains $J$, hence the whole orbit.

### 2.3 The port

[`DirectArrow_W20_ZP_OrbitPort_cghart.lean`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean) imports Mathlib, the two unmodified archive files and the Wave 8 module. It modifies no existing file. Its header ([L6–L89](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L6-L89)) records the provenance and reproduces the MIT licence of the source. Parts A, B and D port lines 53–750 of the source; Part E restates lines 751–902; Part F ports lines 922–1775, with five proofs changed for this toolchain; Part G is new. Part E3 of the source is not ported (§2.5).

| Statement in the module | Lines | Content |
|---|---|---|
| `exists_isFrame_of_mem_hermitianDomain` | [L346–L363](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L346-L363) | frames exist; unconditional |
| `closed_arithmeticAction_mem` | [L656–L674](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L656-L674) | closed sets are $\Gamma$-invariant; unconditional |
| `isForm_cosetProd` | [L677–L806](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L677-L806) | the coset product is a $\Gamma$-form of weight $k[\Gamma:\Gamma']$ |
| `orbit_subvariety_of_closed` | [L814–L826](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L814-L826) | a closed orbit is irreducible; unconditional |
| `orbit_subvariety_of_separating_model` | [L832–L970](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L832-L970) | abstract core: equal-weight forms for $\Gamma'$ that never vanish together and separate $\Gamma'$-orbits make every $\Gamma$-orbit a `Subvariety` |
| `pure_orbit_subvariety_of_modelHeights` | [L974–L992](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L974-L992) | first clause of `PureShimura.WellDefined` from `ModelHeights` alone |
| `pure_wellDefined_of_two_clauses` | [L995–L1003](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L995-L1003) | `WellDefined` from `ModelHeights` and two premises |
| `pure_zilberPink_of_two_clauses` | [L1008–L1019](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1008-L1019) | the pure conjunct from `ZilberPinkHeights.Statement` and two premises |
| `mixedShimura_exists_isFrame_of_mem_hermitianDomain` | [L1576–L1578](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1576-L1578) | mixed frames exist; unconditional |
| `mixedShimura_hull_eq_self_of_closed` | [L1773–L1879](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1773-L1879) | closed sets equal their hull; unconditional |
| `mixed_closed_hull_clause` | [L1885–L1892](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1885-L1892) | the same, in the literal shape of the conjecture file |
| `mixed_zilberPink_of_six_clauses` | [L1899–L1949](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1899-L1949) | the mixed conjunct from its six other clauses |

Two things differ from the source.

**A weaker hypothesis.** The source assumes the whole of `ZilberPinkHeights.Statement` and uses its first conjunct. The port states this: `pure_orbit_subvariety_of_modelHeights` takes `ModelHeights` only, and of the level-3 `ProjectiveModel` it uses the fields `form` (one weight), `ne` and `sep`. The abstract core takes no heights hypothesis at all. Level 3 is the level the heights file supplies: it asks for $3\mid M$. A later lab round records why level 2 fails neatness ([Round 2](../persistent/carbon_phase1_foundational_duality_lab/ROUND2_REPORT.md#L177-L179)), and the refreshed internal note adds that level 4 would be neat as well (*refresh* *(private archive)*). Both are cited, not audited here.

**The exact remainder.** The two premises of `pure_zilberPink_of_two_clauses` are stated literally and have the same shape as the source's ([L904–L920][cg-two]): every `Special` set is a `Subvariety`, and `complexDimension` is the greatest element of the chain lengths of the domain. The fourth clause of `WellDefined` comes from the Wave 8 theorem `pure_modelHeights_least_special_hull`.

### 2.4 Lean verification log

The module was compiled in an isolated copy of the house layout on the remote host, with the house toolkit's `verify-all` (toolkit SHA-256 `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`). No local build directory was touched. The archive tarball had SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

| Field | Wave 20 module | Wave 8 module (its import) |
|---|---|---|
| Source SHA-256 | `f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699` | `31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a` |
| Toolchain | Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` | the same |
| Compile | exit 0 in 12.982 s, 0 warnings, 0 errors | exit 0 in 8.197 s, 0 warnings, 0 errors |
| Kernel replay | passed in 3.71 s | passed in 3.853 s |
| Theorems audited for axioms | 131, no nonstandard axiom | 368, no nonstandard axiom |
| Stored declarations audited | 138, no placeholder dependency | 387, no placeholder dependency |
| Positive controls | 5 of 5 | 5 of 5 |
| Archive imports | `ZilberPinkHeights`, `ZilberPinkConjecture` | those two and three more |
| Formal tag | `[lean-direct]` | `[lean-direct]` |
| Object file SHA-256 | `d3ee43d2488e015cc76477e925915bac4d4190e64570c2a939ae772209a0c30d` | `d7bba3ef5d43cea7146e25239376174d3849f655a27bd23b52408e140c959bf6` |

Result line of the run: 2 modules, 2 passed, 0 failed. The installed file has the SHA-256 in the first column. The remote toolchain was staged in memory and no longer exists after a host replacement, so a rerun needs a fresh staging (§13).

### 2.5 Comparison with Wave 8, Frontier 13 and the archive file

**The archive file.** [`ZilberPinkConjecture.lean`](../../statements_only/statements_only/ZilberPinkConjecture.lean#L97-L101) defines `WellDefined` with four clauses: point orbits are subvarieties, special sets are subvarieties, the chain dimension is attained, and every subvariety has a least special hull. The pure conjunct is at [L103–L106](../../statements_only/statements_only/ZilberPinkConjecture.lean#L103-L106), the mixed one at [L241–L243](../../statements_only/statements_only/ZilberPinkConjecture.lean#L241-L243) and the full statement at [L310–L311](../../statements_only/statements_only/ZilberPinkConjecture.lean#L310-L311). `Closed` and `Subvariety` are at [L62–L68](../../statements_only/statements_only/ZilberPinkConjecture.lean#L62-L68).

**Wave 8.** [`pure_zilberPink_of_three_clauses`](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L341-L361) takes the heights statement and three premises: point orbits, special sets and the chain dimension. This port discharges the first. The consumer now has two premises.

**Frontier 13.** The paragraph at [L92](../wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L92) is our paper proof of the same lemma by the same mechanism: the congruence intersection, the fibre of the projective coordinate, a functional avoiding finitely many points, and the product over cosets. On the mathematics the two sides are tied. cghart had it in Lean first, on a later toolchain; this lane puts it on ours and exposes the weaker hypothesis. A Wave 15r audit had read the source statically: it recorded that the orbit clause follows from heights, that three pure clauses become two and five mixed foundations four, and it asked for a port to our toolchain before any promotion ([audit](../wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md#L214-L226)). The internal plan for the port is at *FORMAL.md* *(private archive)*; it already notes that only the first conjunct is used. The refreshed note repeats that observation and still lists the port as a formalization target (*refresh* *(private archive)*). The compiled module is what this lane adds.

**The mixed side.** Frontier 13 shows at [L94](../wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L94) that on the line $[w,e]=2e$ there are uncountably many closed orbits, against countably many integral cutouts on a fixed model. That is consistent with what compiles here: the closed-hull clause is unconditional, and the point-hull clause stays a premise of `mixed_zilberPink_of_six_clauses`. The source's Part E3 bridge and its congruence corollary ([L2053–L2075][cg-cong]) need both an integral cutout and the containment of a level-$N$ kernel in $\Gamma$ (its hypothesis `hCongΓ`). Our receiver [`mixed_heights_certified_optimal_finiteness`](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L450-L480) has the same two limits. Part E3 adds the existence of the size parameter and nothing else that we lack, so it was read and not ported.

**A later paper deduction (internal, cited, not audited).** After the pin, the refreshed internal note derives three of the six premises of `mixed_zilberPink_of_six_clauses` from the mixed model of the heights file: point hulls and special sets are subvarieties, and every subvariety has a least special container. It does so at the subgroup that the model returns and at arithmetic groups containing it; the chain length is claimed at the returned subgroup only (*refresh* *(private archive)*). The note presents this as a paper argument for review, with no Lean build, and enters no whole-file arrow. It agrees with Frontier 13's count, since it says itself that general complex inputs can lack integral equations. If the review confirms it, the consumer here is where it would be formalized: the premises `hpoints`, `hspecial` and `hleast` would be discharged under the mixed heights statement, and `hdimension` would remain for groups larger than the returned one.

**The later register (internal, cited, not audited).** The register of `388f9bc` records the orbit implication as a paper audit and says that the translation to our toolchain still needs compilation (*FM-01* *(private archive)*). It asks for a compiled orbit proof and a consumer with exactly three inputs, `ModelHeights`, irreducible special sets and the attained chain length, and it warns against widening the hypothesis to the whole heights file (*FM-02* *(private archive)*). `pure_wellDefined_of_two_clauses` has exactly those three inputs. `pure_zilberPink_of_two_clauses` keeps the signature of the Wave 8 theorem, which takes the whole heights statement; its proof uses the first conjunct only, as the Wave 8 proof does at [L355–L357](../lean_direct/DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean#L355-L357). A form with the hypothesis `ModelHeights` is a restatement of a few lines. It was not added, because the remote staging no longer exists (§13). The register lists the closed-hull theorem as a paper result (*FM-21* *(private archive)*); here it is compiled. Its bridge on mixed point hulls (*FM-03* *(private archive)*) is the deduction of the previous paragraph, put as a test.

**A concurrent static read (internal, cited, not audited).** The sibling seat on the combined construction read the source's orbit theorem statically and derived the minimal interface of a consumer: the proof uses the first conjunct and the fields `form`, `ne` and `sep`, and the consumer has the premises `hspecial` and `hdimension` of the Wave 8 theorem. It then read this module, at the digest of §2.4, and found that interface; it did not compile it ([§2.6 there](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L122-L146)). The two readings were made independently and agree.

**The mixed endpoint.** The source's endpoint assumes `EffectiveBound` and four clauses. On our side the same reduction is a composition: `mixed_zilberPink_of_six_clauses` from this module, with its `hopt` premise supplied by [`zilberPink_mixed_optFinite_of_effectiveBound`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L812-L819) and its `hatyp` premise by [`zilberPink_abstract_atypFinite_of_optFinite`](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L1476-L1482). All three are compiled. The composition was not compiled as one declaration, which is why row C8 is QUALIFIED.

### 2.6 The abelian ERH file and why it stops at abelian fields

**The local statement.** [`eulerFactor_char_eq_primitive`][cg-erh-euler] says, for a character $\chi$ of the Galois group of a cyclotomic field and a prime $p$: the factor "$1-\chi(\sigma_p)z$ if $\chi$ is trivial on inertia, and $1$ otherwise" equals $1-\chi^\ast(p)z$, with $\chi^\ast$ the primitive character. It is used at [L812][cg-erh-use] inside the factorization for subfields of cyclotomic fields ([L758][cg-erh-cyc]).

**The requested test.** For $\mathbf Q(i)\subset\mathbf Q(\zeta_4)$ at $p=2$: inertia is the whole group. The nontrivial character has conductor 4, so $\chi^\ast(2)=0$ and both sides are $1$. The trivial character gives $1-z$ on both sides. The product is $1-z$, the Euler factor of $\zeta_{\mathbf Q(i)}$ at the one prime above 2, with $(e,f,g)=(2,1,1)$. The verifier recomputes the decomposition type and the primitive product for every quadratic subfield in 4,050 triples $(D,n,p)$ with no mismatch, and at $p=3$ in $\mathbf Q(\zeta_{12})$ it gets $1-z^2$ ([`run_S1`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L352-L410)). The imprimitive characters modulo 12 would give $1$ there; that is a planted control, and it is rejected.

**The global statement.** The structure [`DirichletFactorization`][cg-sb-fact] asks for finitely many nontrivial Dirichlet characters $\chi_i$ with $\zeta_F=\zeta\prod_iL(\cdot,\chi_i)$ on $\Re s>1$. From it and the premise `DirichletGRH` ([L482][cg-sb-grh]) the file derives `ERHFor` for quadratic fields ([L1181][cg-erh-quad]). No proof of the premise is imported.

**Why no such factorization exists for an $A_5$ field.** Let $N$ be the least common multiple of the moduli. For an unramified prime $p\equiv1\pmod N$ every $\chi_i(p)$ is 1, so the right side has Euler factor $(1-X)^{-(1+k)}$ in $X=p^{-s}$. Euler factors of a Dirichlet series with an Euler product are unique. The left side is $\prod_{\mathfrak p\mid p}(1-X^{f_{\mathfrak p}})^{-1}$, so every $f_{\mathfrak p}$ is 1 and $p$ splits completely in $F$. Hence almost all primes that split completely in $\mathbf Q(\zeta_N)$ split completely in $F$, and by Bauer's theorem $F\subseteq\mathbf Q(\zeta_N)$. So **a `DirichletFactorization` forces $F$ to be abelian**, for any moduli and any characters.

Conversely, let $K$ be Galois with group $A_5$. Since $A_5$ is perfect, $K\cap\mathbf Q(\zeta_N)=\mathbf Q$ for every $N$, and Chebotarev gives primes $p\equiv1\pmod N$ whose Frobenius in $K$ is not trivial. These do not split completely in $K$, nor in a quintic subfield, on which $A_5$ acts faithfully.

**Certificate.** $x^5+20x+16$ has discriminant $1024000000=32000^2$ and factorization types $(5)$, $(1,1,3)$ and $(1,2,2)$ modulo small primes. A transitive subgroup of $A_5$ containing a 3-cycle is $A_5$. PARI's `polgalois` agrees. For every modulus $N\le400$ the verifier finds a prime $p\equiv1\pmod N$ at which the quintic does not split completely (largest least witness 10,831; with `--full`, $N\le2000$ and 87,869). The Wave 15r audit read the file's signatures and compared it with our module on nonabelian splitting fields: neither result implies the other ([audit](../wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md#L188-L212)). The limitation was noted again in the internal plan (*FORMAL.md* *(private archive)*). The forcing argument and the certificate are new here.

### 2.7 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| C1 | Every point of a pure Hermitian domain has a frame | [L265–L282][cg-frame] | VERIFIED | ported and compiled |
| C2 | The coset product of translated forms is a $\Gamma$-form of weight $k[\Gamma:\Gamma']$ | [L620–L749][cg-prod] | VERIFIED | ported and compiled |
| C3 | Under the heights statement every $\Gamma$-orbit is a `Subvariety` | [L751–L902][cg-orbit] | VERIFIED | compiled from `ModelHeights` alone |
| C4 | Heights and two geometric premises give the pure conjunct | [L904–L920][cg-two] | VERIFIED | compiled against the archive target |
| C5 | Every point of a mixed Hermitian domain has a frame | [L1472–L1570][cg-mixedframe] | VERIFIED | ported and compiled |
| C6 | Every closed set equals its `OrbitEquivalent` hull | [L1667–L1775][cg-hull] | VERIFIED | ported and compiled |
| C7 | Part E3: mixed bridges from the heights file | [L1777–L2075][cg-e3] | UNVERIFIED | read; same limits as our Wave 8 receiver; not ported |
| C8 | `EffectiveBound` and four clauses give the mixed conjunct | [L2077–L2108][cg-end] | QUALIFIED | six-clause consumer compiled; composition with two existing lemmas not compiled as one declaration |
| C9 | The inertia-aware Euler factor equals the primitive-character factor | [L679–L683][cg-erh-euler] | VERIFIED | recomputed in 4,050 cases; the source's Lean not compiled here |
| C10 | A Dirichlet factorization and Dirichlet GRH give `ERHFor` | [L1181][cg-erh-quad] | QUALIFIED | conditional on its premise; the structure exists only for abelian fields |

## 3. Target 2: Olivier, Skolem certificates and composite moduli

### 3.1 The repository's claim and the replay

Olivier certifies the zero sets of integer linear recurrences. His [method][ol-method] takes one prime $p$ not dividing the last coefficient, the period of the sequence modulo $p$, and on each residue class the Strassmann bound of a $p$-adic power series. A class is closed by a local obstruction or when the bound equals the number of integer zeros found; otherwise it is split, to a bounded depth. The [claim][ol-claim] is that all 11,001 sequences of a stated corpus are certified, with coefficients in $[-10,10]$ for orders 3 and 4 and in $[-5,5]$ for order 5, and [for all $n\in\mathbf Z$][ol-allz]. His [limits][ol-limits] say that a non-integer $p$-adic root blocks a prime and that then only a local obstruction at another prime can conclude.

The replay used his own checker ([`verify_record`][ol-rec]) on the remote host ([`olivier_replay`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2789-L2880)). The corpus has 11,001 records, of which 8,299 have no integer zero and 120 have negative zeros only. On a sample of 121 records his checker accepts his certificates, and it accepts 121 of 121 certificates produced by an independent generator written for this audit. Certificates forged to declare a blocked class empty are rejected, with his message that the Strassmann degree is 1 against 0 announced. The rule that makes a certificate sound is the [tiling and leaf check][ol-tile]. It was read line by line. It covers negative indices because the prime does not divide the last coefficient, so the recurrence runs backwards with $p$-integral terms and the classes tile $\mathbf Z$. The root cap on a leaf is Strassmann's theorem; our earlier review proves it for this checker by finite differences (*FORMAL.md* *(private archive)*), and that proof was not repeated. The same review accepted all 11,001 records with a standard-library checker of its own (*FORMAL.md* *(private archive)*); the replay here is the complementary test, through the author's code.

### 3.2 The order-4 family (internal), re-derived

For even $b$ put

$$u_n=(b^n+1)(b^{2n}-b),\qquad\text{characteristic polynomial }(X-1)(X-b)(X-b^2)(X-b^3).$$

For $b=2$ the recurrence has coefficients $[15,-70,120,-64]$ and initial terms $[-2,6,70,558]$. The sequence has no integer zero, since $b^{2n}=b$ would need $2n=1$. The family, the proof that it defeats one prime, the repair, the rule of §3.3 and the third case of §3.4 are from our earlier review (*FORMAL.md* *(private archive)*). For $b=2,4,6$ the coefficients exceed his corpus range, so his claim is not contradicted.

**Exact zero class.** The earlier review exhibits one zero modulo every admissible prime power. The refinement here is that there are no others. Let $p$ be odd with $p\nmid b$, let $e\ge1$ and let $H$ be the order of $b$ modulo $p^e$. Write $u_n=b\,(b^n+1)(b^{2n-1}-1)$. The two factors cannot both be divisible by $p$: if $b^n\equiv-1$ then $b^{2n-1}\equiv b^{-1}$, which is 1 only if $b\equiv1$, and then $b^n\equiv1$. The first factor vanishes modulo $p^e$ exactly when $H$ is even and $n\equiv H/2$; the second exactly when $H$ is odd and $n\equiv(H+1)/2$. So

> the zeros of $u_n$ modulo $p^e$ form exactly one residue class modulo $H$.

In both cases the class is "$n=1/2$" read $p$-adically. That is why the obstruction survives every precision: $u$ has the $p$-adic zero $n=1/2$ for every admissible prime, the Strassmann bound of that disc is at least 1, and no integer zero is there to match it. The verifier confirms the class on 17,584 triples of a base, a prime below 200 and a precision from 1 to 8, the range of the earlier internal check, and with his checker no admissible prime below 60 certifies $b=2,4,6$ up to his depth cap of 12 ([`run_S2`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L549-L669)).

### 3.3 Where a composite modulus succeeds

**Rule (internal, here in closed form).** Let $M$ be coprime to $2b$. Then $u_n\not\equiv0\pmod M$ for all $n$ if and only if two of the prime powers of $M$ have zero classes that are incompatible modulo the greatest common divisor of their periods. This is the Chinese remainder theorem for a system of congruences applied to §3.2. It was checked against brute force on all 1,235 pairs of a base in $\{2,4,6,10,12\}$ and an odd modulus up to 600 coprime to it ([`oliv_predict_zero_free`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L503-L510)).

**The repair modulus (internal).** Modulo $b+1$, $u_n\equiv2((-1)^n+1)$, which is 4 for even $n$. Modulo $b^2+1$, $u_n\equiv-2b$ for $n\equiv1$ and $-2$ for $n\equiv3\pmod4$. Neither residue vanishes, so $(b+1)(b^2+1)$ excludes every integer $n$, with period 4. For $b=2$ the modulus is 15 and the residues are $13,6,10,3$.

**Least moduli (new here).** The repair modulus is not minimal in general. The least certifying moduli for $b=2,4,6,10,12$ are $15,85,91,119,35$, against $15,85,259,1111,1885$.

**Bad primes (new here).** For a prime $p\mid b$ and $n\ge1$, $v_p(u_n)=v_p(b)$; at $n=0$, $u_0=2(1-b)$. So the modulus $p^{v_p(b)+1}$ excludes every $n\ge0$. For $b=2$ this is $u_n\equiv2\pmod4$. Such a modulus is not admissible in Olivier's method, which needs the recurrence to run backwards. It does certify the one-sided problem, and that is the problem the archive states: [`SkolemBound`](../../statements_only/statements_only/SkolemProblem.lean#L26-L28) quantifies over natural indices.

**A later internal screen (cited; its script replayed).** The register of `388f9bc` runs the one-sided problem over the whole corpus with the fixed moduli 8, 9, 5 and 7, whether or not they are coprime to the last coefficient. It certifies the absence of a zero at $n\ge0$ for 5,807 of the 8,419 records without one, against 3,068 when only invertible moduli are used (*FM-18* *(private archive)*). It proves that a recurrence of order $k$ is periodic modulo $p^a$ from index $ak$ on (*FM-19* *(private archive)*), and it shows that the earlier terms must be checked exactly: without them, 487 records with a zero in the initial segment are certified falsely (*FM-22* *(private archive)*). Its script was run on the remote host against the pinned corpus and prints these counts (§12). None of the 120 records with negative zeros only is certified by invertible moduli, and 60 of them are certified once the other moduli are allowed. That is case 1 of §3.4 at the scale of the corpus. The paragraph on bad primes above was written before that commit; it is the same idea on one family.

### 3.4 Where it breaks

1. **A zero on the other side.** $v_n=(b^n+1)(b^{n+1}-1)$ vanishes at $n=-1$ and nowhere on $n\ge0$. Every modulus coprime to $b$ has a zero residue, at $n\equiv-1$ modulo the order of $b$. Only a bad-prime modulus certifies $n\ge0$: the modulus $b$, or 4 when $b=2$.
2. **No modulus at all.** $F_{n+2}$ is positive for $n\ge0$. Modulo every $M$ the Fibonacci sequence is purely periodic and contains $F_0=0$, so every modulus has a zero residue at some $n\ge0$. There is no bad prime to use.
3. **Not simple (internal).** $(2n+1)(3n+1)$ has no integer zero and the characteristic polynomial $(X-1)^3$. Modulo every $M$ it has a zero: solve $2n\equiv-1$ modulo the odd part and $3n\equiv-1$ modulo the power of 2.
4. **In general.** For simple recurrences without a zero on $\mathbf Z$, the existence of a certifying modulus is Skolem's conjecture (the exponential local–global principle), which is open; this is cited from memory.

So the repair is complete on the family it was built for, and it is not a general method. His sentence that another prime concludes is right only when two primes are used jointly on the blocked class, and wrong for case 1.

### 3.5 Comparison with the order-6 deceptive witness

The brief's path for the witness does not exist; the witness is in [§6.2 of the lab's final report](../persistent/carbon_phase1_foundational_duality_lab/FINAL_REPORT.md#L196-L201), commit `0b30c36`. It is

$$u_m=(100m+20)\bigl(5^m-\Re(3+4i)^m\bigr)-50\,\Im(3+4i)^m,\qquad(X-5)^2(X^2-6X+25)^2,$$

with $u_0=0$, $u_m>0$ for $1\le m\le392$ and $u_{393}<0$. The verifier reproduces this in exact integers and finds $58/393$ among the convergents of $\theta/2\pi$, $\theta=\arg(3+4i)$ ([`carbon_first_negative`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L532-L534)). Divided by $5^m$ the sequence is $(100m+20)(1-\cos m\theta)-50\sin m\theta$, which is negative only when $m\theta$ is just above a multiple of $2\pi$, by less than about $1/m$. The first negative index is therefore a continued-fraction event.

| | Order-4 family (§3.2) | Order-6 witness |
|---|---|---|
| Question | is there a zero | is there a negative term |
| What deceives | every single admissible prime, at every precision | every finite prefix shorter than 393 |
| Nature | non-archimedean: a $p$-adic zero at $n=1/2$ | archimedean: Diophantine approximation of $\theta/2\pi$ |
| What repairs it | two primes jointly (modulus 15 for $b=2$) | nothing modular; a lower bound for a linear form in logarithms |
| Seen by the other method | no: the sequence has constant sign for $n\ge1$ | no: residues do not see signs, and $u_0=0$ |

Two later internal audits qualify the comparison and are cited, not re-audited. Lane 3 Round 4 verifies the index 393 and adds that the decision assertion involved is `PositivityTame`, that the archive has no order-six declaration, and that neither 7 nor $2\pi$ is established as an exact threshold ([§3.5 there](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L221-L229)). Lane 4 Round 5 has a family with the same characteristic polynomial whose first negative index lies between the 49,154th and 49,155th powers of its height ([§1.8 there](astra63_w20_lane4_r5_hostile_audit_w20_big8.md#L181-L228)). That is a far stronger deceptive prefix than 393.

### 3.6 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| O1 | All 11,001 corpus sequences are certified | [report][ol-claim] | QUALIFIED | here: corpus size, 121 certificates through his checker and 121 regenerated; the earlier internal check accepted all 11,001 |
| O2 | A certificate is sound for all $n\in\mathbf Z$ | [report][ol-allz], [checker][ol-tile] | VERIFIED | tiling and prime conditions read; forged certificates rejected; root cap as in the internal proof |
| O3 | When a prime is blocked, a local obstruction at another prime concludes | [limits][ol-limits] | QUALIFIED | true for two primes jointly on the family of §3.2; false for §3.4, case 1 |
| O4 | (internal) The order-4 family defeats every single admissible prime | *FORMAL.md* *(private archive)* | VERIFIED | exact zero class proved; replayed below 60 at depth 12 |
| O5 | (internal) The modulus $(b+1)(b^2+1)$ excludes every $n$ | *FORMAL.md* *(private archive)* | VERIFIED | even $b\le100$; not the least modulus |
| O6 | (internal) Certification is decided by incompatible classes | *FORMAL.md* *(private archive)* | VERIFIED | equals brute force on 1,235 pairs |
| O7 | (internal) $(2n+1)(3n+1)$ has no zero and no certifying modulus | *FORMAL.md* *(private archive)* | VERIFIED | proof in §3.4; moduli up to 3,000 |
| O8 | (lab) The order-6 witness first turns negative at 393 | [final report](../persistent/carbon_phase1_foundational_duality_lab/FINAL_REPORT.md#L196-L201) | VERIFIED | exact integers; $u_0=0$ |

## 4. Target 3: the three Brox forks

### 4.1 What each fork contains

| Fork | Own commits | Content | Status against the parent |
|---|---|---|---|
| [`smaiti1`][sm] | none | head `7993b45` is an ancestor of the parent's `main` | nothing to audit |
| [`mccaffrey-jonathan`][mw] | `7f15a48`, `c06a6fd` | a sum-product reduction with a Lean file; a Milnor–Wood note with a test script | the parent's PRs #15 and #16, closed and selectively integrated |
| [`rnml`][rn] | `fee24f4`, `dfd452a`, `672e58b` | chapter 50 (CM benchmark) with a script; chapter 51 (unit-shift rigidity); index entries | not in the parent |

Both `mccaffrey-jonathan` commits were audited by us in Wave 6, including a compile and kernel replay of the Lean file ([audit](../wave-06/josebrox_repo_recheck_astra.md#L107-L113); *summary* *(private archive)*). The earlier internal note on `rnml` is *FORKS.md* *(private archive)*. The later register repeats two readings of the table: the sum-product reduction, as a paper audit (*RV-18* *(private archive)*), and the fork without commits of its own (*RV-20* *(private archive)*).

### 4.2 `rnml`, chapter 50: Li coefficients on CM orbits

**The statements.** For a point $\tau$ of the upper half plane let $E^\ast(\tau,s)$ be the completed Eisenstein series, and for a finite set $P$ of points let $F_P(s)=s(s-1)\sum_{\tau\in P}E^\ast(\tau,s)$ and $\lambda_n(P)$ the Li coefficients of $F_P$ ([notation][rn-notation]). [CM1][rn-cm1] is the Kronecker limit formula: $\lambda_1(\{\tau\})$ is a constant plus twice the height $H(\tau)$. [CM2][rn-cm2] says that for the set $P_D$ of reduced forms of a fundamental discriminant $-D$ the function is the completed Dedekind zeta function, so $\lambda_n(P_D)=\lambda_n(\zeta)+\lambda_n(\chi_{-D})$. [CM3][rn-cm3] gives the growth of $\lambda_1$ and $\lambda_2$ at the cusp, and a direct proof that a function with all zeros on the line has $\lambda_2\ge0$. [CM4][rn-cm4] is a numerical record. The author's [status line][rn-status] is accurate: identities classical, CM3 proved there, CM4 experimental, no positivity proved.

**Pointwise coefficients and the orbit identity (internal).** Normalize one class by $F_\tau(1+u)=1+a_\tau u+\tfrac12b_\tau u^2+O(u^3)$ and put $l_1=a$, $l_2=2a+b-a^2$. These are the coefficients of the single class. Since $F_P$ is a mean of the $F_\tau$,

$$\lambda_1(P)=\mathbb E\,l_1,\qquad\lambda_2(P)=\mathbb E\,l_2+\operatorname{Var}(l_1).\tag{1}$$

The pair kernel $K(x,y)=\tfrac12(l_2(x)+l_2(y))+\tfrac12(a_x-a_y)^2$ represents $\lambda_2$ on probability measures and satisfies $\iint K\,d\nu\,d\nu=-(\int a\,d\nu)^2\le0$ on measures of mass zero. It is conditionally negative. All of this is in the internal note.

**The requested test at $-167$.** There are 11 classes. Computed by the Mellin integral of the theta series, by the Kronecker limit formula, and through $\zeta\cdot L(\chi_{-167})$, with agreement to $3.1\times10^{-15}$ between the first two and a PARI cross-check ([`orbit_data`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L814-L833), [`run_gp`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2686-L2721)):

| Quantity at $D=167$ | Value |
|---|---:|
| $l_2$ of the principal class | 3.505768071150 |
| $\mathbb E\,l_2$ over the 11 classes | 1.733042247226 |
| $\operatorname{Var}(l_1)$ | 1.181531227020 |
| $\lambda_2(P_{167})$, by (1) and by $\zeta\cdot L$ | **2.914573474246** |
| $\lambda_1(P_{167})$ | 0.767683866861 |
| $\lambda_3(P_{167})$ | 6.0244619358 |
| signed pair $(6,1,7)-(6,5,8)$: $a_x-a_y$ | 0.007980239337 |
| signed pair: kernel value $-(a_x-a_y)^2$ | $-6.368422\times10^{-5}$ |

The two classes of the pair have the same height $y=\sqrt{167}/12$ and different real parts. The full orbit is positive and the signed pair is negative. So the sign of $\lambda_2$ on an orbit is not a consequence of any positivity of the pair kernel on mass-zero measures; such a kernel property is false.

**The mean of the pointwise coefficient is not the reason either.** At $D=283$ (three classes) $\mathbb E\,l_2=-0.987584263$ and $\operatorname{Var}(l_1)=6.982258910$, so $\lambda_2=5.994674647>0$ comes entirely from the variance. A scan confirms that this is the rule ([`cm_scan`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L862-L892)):

| Range | Discriminants | Classes | $\lambda_2(P_D)>0$ | $\mathbb E\,l_2<0$ | Least $\lambda_2$ | Least $\mathbb E\,l_2$ |
|---|---:|---:|---|---:|---|---|
| $D\le1000$ | 305 | 2,941 | all | 179, first at 283 | 0.3184623727 at $D=3$ | $-25.988798$ at $D=907$ |
| $D\le6000$ (`--full`) | 1,825 | 43,395 | all | 1,699 | the same | $-146.945603$ at $D=5923$ |

The fork's own record replays: $\lambda_2(\{iy\})$ at $y=7,8,12,40$, the sign change at $y=7.5774$, and the principal class alone having the wrong sign exactly for the 235 fundamental $D$ in $[231,1000]$, which is its remark ["for $D>230$"][rn-d230]. At $D=239,311,479$ the principal values are $-0.6310,-6.2426,-23.0449$ and the orbit values $3.097279,3.188525,3.574894$, as in the fork and in the internal table.

**An exact cancellation (new here).** The fork's third reading says that [the cusp is the obstruction][rn-cusp] and that the mass of $P_D$ at height $y$ must be controlled with weight $y^2$. Identity (1) can be rewritten

$$\lambda_2(P)=\mathbb E(2a+b)-(\mathbb E\,a)^2.\tag{2}$$

From the constant term of the Fourier expansion, $a=\tfrac\pi3y-\log y+O(1)$ and $b=\tfrac{2\pi}3y\log y+O(y)$. The term $-(\pi y/3)^2$ of the pointwise $l_2$ is $-a^2$ and nothing else. In (2) it has been replaced by $-(\mathbb E\,a)^2=-\lambda_1(\zeta_K)^2$. So on an orbit the quantity to control at the cusp has weight $y\log y$, measured against the square of the mean height, and no weight $y^2$ survives. The fork's remark is too pessimistic by one order.

**A calibration of the open lemma (new here; paper argument, classical inputs from memory).** The fork's [exact open lemma][rn-open] asks for a reason, uniform in $D$, for $\lambda_2(P_D)\ge0$ that does not use the Euler product. The internal note asks for the variance to dominate the negative mean, which by (1) is the same inequality.

> **Proposition.** There are effective absolute constants $c>0$ and $D_0$ such that for $D\ge D_0$: if $L(s,\chi_{-D})$ has a real zero $\beta>1-c/\log D$, then $\lambda_2(P_D)<0$.

*Proof.* $\lambda_2$ is the sum of $2/\rho-1/\rho^2$ over the zeros of $\xi_K=\xi_\zeta\xi_\chi$, taken symmetrically. With $\delta=1-\beta$, the zeros $\beta$ and $\delta$ contribute $(2/\beta-1/\beta^2)+(2/\delta-1/\delta^2)\le1+2/\delta-1/\delta^2$. Every other zero has $\Re(2/\rho-1/\rho^2)\le3/|\rho|^2$, since $\Re(1/\rho)\le1/|\rho|^2$ in the strip. By the classical zero-free region, no other zero of $L(s,\chi_{-D})$ lies within $c_1/\log D$ of 1, hence none within $c_1/\log D$ of 0 by the functional equation. The number of zeros within $r$ of 0 is $O(1+r\log D)$ for $r\le1$, and the zeros of height in $[T,T+1]$ number $O(\log D(T+2))$. Summing over dyadic shells gives $\sum1/|\rho|^2\le C(\log D)^2$ for the other zeros of $L$; the zeros of $\zeta$ contribute a constant. So $\lambda_2(P_D)\le C'(\log D)^2+1+2/\delta-1/\delta^2$, which is negative once $\delta<c/\log D$ with $c$ small. ∎

Consequently a proof of $\lambda_2(P_D)\ge0$ for all $D$ would exclude Landau–Siegel zeros of all odd real characters with an effective constant. That is a classical open problem. The open lemma is therefore not a lemma to aim at, and neither is the internal variance target. The direction that remains meaningful is the converse one: any proposed positivity mechanism must fail on these orbits unless it carries arithmetic input of that strength. No earlier internal record of this calibration was found.

**A later all-order bound (internal, cited, not audited).** After the pin, the refreshed internal note bounds the support of an extremal measure: on a polytope of probability measures cut out by $r$ affine constraints, a minimum of $\lambda_n$ is attained on at most $r+\lfloor(n-1)/2\rfloor$ atoms (*refresh* *(private archive)*). That is a reduction for varying weights. It gives no sign on an actual orbit, where the weights are fixed, and the calibration above applies to it unchanged. The register of `388f9bc` carries this bound (*RV-25* *(private archive)*). It audits identity (1) with 588 two-point controls (*RV-21* *(private archive)*; script replayed, §12), keeps the values at $D=239,311,479$ as numerics without error bounds (*RV-23* *(private archive)*), and enters the $-167$ pair in the errata ledger as a refuted trial criterion that leaves the orbit average open (*RV-22* *(private archive)*; [row](ACTIVE_ERRATA.md#L66)). The calibration above concerns that open average. Its bridge *RV-24* *(private archive)* asks whether an orbit statistic can separate one signed constituent; H-1 of §11 is a different use of the same orbits. The sibling seat on the combined construction recomputed the orbit value and the pair value at $-167$ by two further routes, with the same digits ([§2.5 there](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L118-L120)).

### 4.3 `rnml`, chapter 51: unit-shift rigidity

[LR1][rn-lr1] says that a completely additive $L$ with $D(n)=nL(n)$ and $D(n+1)-D(n)=o(n\log n)$ is $k\log$. The [proof][rn-lr1-proof] telescopes: $nL(n)=\sum_{k<n}\delta(k)$, so $L(n)=o(n\log n)$ and $L(n+1)-L(n)=(\delta(n)-L(n+1))/n=o(\log n)$, and then cites [Erdős and Wirsing][rn-lr1-inputs]. The reduction is correct. [LR2][rn-lr2] is elementary and correct: for $D_p(n)=n\,v_p(n)/p$ the defect at $n=p^k-1$ is $p^{k-1}k=n\log n/(p\log p)$ at $n=p^k$, so the threshold cannot be raised; and a nonzero rational-valued example is impossible because $\log3/\log2$ is irrational. The author flags the strength of Wirsing's theorem as unconfirmed; the internal note confirmed the attribution in the literature (*FORKS.md* *(private archive)*). The chapter's [open question][rn-51-open] about sparse families is untouched. This is an obstruction result and it agrees with ours.

### 4.4 `mccaffrey-jonathan`: the sum-product reduction

[ES1][a2-es1] proves that the three-set conjunct of `ErdosSzemeredi.lean` implies the many-fold conjunct with the file's constant. This is our existing B34 ([`erdosSzemeredi_threeSets_implies_manyTerms`](../lean_direct/DirectArrow_AbcRel_Erdos_Faltings.lean#L327-L343)), which is kernel-checked; the fork's [Lean file][a2-lean] is an independent proof of the same implication, and Wave 6 compiled and replayed it on our toolchain. The verifier re-checks the constants: with $x=10^9h^4(n+1)^2+d$ the threshold at exponent $1/(h^2(n+1))$ is $T(x)$ and $2^hT(x)\le T(x+1)$, which needs towers of height at least 2 ([`run_S3`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1075-L1177)). [ES2][a2-es2] is the dichotomy form and an intersection bound; both are immediate from the three-set statement and were re-derived. [ES3][a2-es3] gives lower bounds that any true threshold must satisfy, from a 2026 preprint of Bloom, Sawin, Schildkraut and Zhelezov; that preprint was not opened. The author lists as [unknown][a2-unknown] any derivation of the three-set statement. No mechanism is offered or claimed.

### 4.5 `mccaffrey-jonathan`: the Milnor–Wood template, and a proof of its five-point count

**The note.** Its [status][mw-status] and [summary][mw-summary] are careful. K1 to K5 are cited function-field inequalities. [K6][mw-k6] bounds the vertical Euler number by $q-1$ when an involution fixes the marked point and commutes with the monodromy; Wave 6 audited it. [K7][mw-k7] is the bound $\vert\sigma\cdot\sigma\vert\le2q-2+s$ for sections of a Lefschetz fibration with $s$ singular fibres whose vanishing cycles bound no disc. Its proof lifts the monodromy relation to the mapping class group with boundary, lets that group act on an arc at infinity so that the boundary twist is a unit translation, and applies the Milnor–Wood inequality for surfaces with boundary. The steps are coherent given the cited results. The weaker bound $2q-1+s$ follows from the cited quasimorphism of defect 1 alone, which I re-derived: $q$ commutators and $s$ multitwists of translation number zero, with $q+s-1$ defects. The parent's chapter 77 proves the pointed version as [MW1][bx-mw1] by a different last step. The note states that it [proves nothing arithmetic][mw-not], and that is right.

**The tested count.** The fork's [script][mw-script] considers the family of five-pointed lines $(\mathbf P^1;0,1,\infty,t,f(t))$ and tests the inequality [(∗)][mw-star] on 36,028 pairs of polynomials, with the comment that the marked-point version of K7 [is not proved in the note][mw-notproved]. The replay on the remote host reproduces 36,028 pairs and 0 counterexamples.

> **Theorem (proved here).** Let $f\in\mathbf C(t)$ have degree $d$, with $f\ne\mathrm{id}$ and $f$ not constant equal to $0$, $1$ or $\infty$. Put $T=\{0,1,\infty\}$, $S(f)=T\cup f^{-1}(T)\cup\operatorname{Fix}(f)$ and $m=\#(\operatorname{Fix}(f)\cap T)$. Then
> $$\#S(f)\ \ge\ 2d+3-m.$$
> For $d\ge1$ the defect is exact: $\#S(f)=2d+3-m+(R+n_1-J)$, where $R$ is the ramification of $f$ outside $f^{-1}(T)$, $n_1$ is the number of $c\in T$ with $f(c)\notin T$, and $J=\sum_p(\mu_p-1)$ over the fixed points with their multiplicities $\mu_p$.

*Proof.* If $d=0$ then $f\equiv c\notin T$, $S=T\cup\{c\}$ has 4 elements and the bound is 3.

Let $d\ge1$. By Riemann–Hurwitz, $\#f^{-1}(T)=3d-(2d-2-R)=d+2+R$. The fixed points number $d+1$ with multiplicity, so $\#\operatorname{Fix}(f)=d+1-J$. A fixed point lies in $f^{-1}(T)$ exactly when it lies in $T$. Hence $S$ is the disjoint union of $f^{-1}(T)$, the $n_1$ points of $T$ outside it, and the $d+1-J-m$ fixed points outside $T$. This is the exact formula. It remains to show $R+n_1\ge J$.

Let $d\ge2$. A fixed point $p$ of multiplicity $\nu+1\ge2$ has multiplier 1 and $\nu$ attracting directions. By the Leau–Fatou flower theorem these give $\nu$ immediate parabolic basins, which are pairwise disjoint and mapped into themselves; basins at different fixed points are disjoint as well. That makes $J$ pairwise disjoint invariant basins. Each contains a critical point $c$ of $f$ (Fatou; Milnor, *Dynamics in One Complex Variable*, Theorem 10.15 in the third edition, numbered from memory). The orbit of $c$ stays in its basin $U$, converges to $p\notin U$, and is therefore infinite and injective. If $f(c)\notin T$, then $c\notin f^{-1}(T)$ and $c$ contributes at least 1 to $R$. Otherwise the orbit meets the finite set $T$; let $\tau$ be its last point in $T$. Then $\tau\in U\cap T$ and $f(\tau)\notin T$, so $\tau$ is counted in $n_1$. The points $c$ and $\tau$ lie in $U$, and the basins are disjoint, so the $J$ contributions are distinct.

Let $d=1$. Then $R=0$ and $J\le1$, with $J=1$ exactly when $f$ is parabolic. A parabolic Möbius map has infinite order. If $n_1=0$ it would permute $T$, so $f^6$ would fix three points and be the identity. Hence $n_1\ge1=J$. ∎

**Sharpness.** For $f=t^k$: $m=3$, $J=R=n_1=0$ and $\#S=2k$. For $f=t/(1-t^d)$, $d\ge2$: the only fixed point is 0, of multiplicity $d+1$, so $m=1$ and $J=d$; the $d$ critical points with $t^d=-1/(d-1)$ lie outside $f^{-1}(T)$, so $R=d$; $n_1=0$; and $\#S=2d+2$ is the bound. Here every petal holds exactly one critical point. The inequality fails in characteristic $p$: for $f=t^p$, $\#S=p+1<2p$. The verifier checks the exact formula and the lemma on 2,512 maps of degree at most 3 and 6,692 of degree at most 2, with equality 57 times in each set and $J>0$ in 464 and 514 cases ([`moving_target`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L998-L1036)); two planted strengthenings are rejected, the bound $2d+4-m$ and the lemma without $n_1$.

**Relation to the parent's `main`.** The parent's chapter 77 has, as [MW2][bx-mw2], the inequality $(\omega_{X/B}+\sum\sigma_i)\cdot D\le\max(0,2q'-2+\vert S'\vert)$ for a horizontal curve $D$ in a stable pointed family. Applied to the four-pointed family $(\mathbf P^1;0,1,\infty,t)$ and the graph of $f$, the left side is $-2d+3d+(d+1)=2d+1$ on $\mathbf P^1\times\mathbf P^1$, minus 1 for each of the $m$ blown-up points on the graph, and $S'=S(f)$. So MW2 implies (∗), and the theorem above is not new relative to the parent. What is new is an independent proof, by one-variable dynamics instead of the action on the circle at infinity, together with the exact defect and the equality family. Wave 6 recorded MW1 to MW3 and replayed the script without connecting the two. MW1 and MW2 rest on cited results of Ito–Kawamuro and Baykur–Korkmaz–Monden that were not opened; the parent's chapter belongs to a sibling seat and is cited here for this comparison only. [MW3][bx-mw3] rules out a naive arithmetic transfer.

**Mechanism verdict.** Neither commit adds a mechanism to our Wave 15 to 20 results. The sum-product reduction is B34. The Milnor–Wood template is a function-field benchmark with an honest disclaimer. What it offers us is a test: a candidate mechanism should produce the constants $1$, $1/2$ and $g/2$ in the three cases the note lists ([next steps][mw-next]). The later register proposes one more test, the template against a dyadic genus-two collision of ours (*RV-19* *(private archive)*); it was not run here.

### 4.6 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| F1 | CM1: $\lambda_1$ of a point is the height up to a constant | [ch. 50][rn-cm1] | VERIFIED | two routes agree to $3.1\times10^{-15}$ |
| F2 | CM2: the orbit sum is the Dedekind zeta function | [ch. 50][rn-cm2] | VERIFIED | $\zeta\cdot L$ route gives the same $\lambda_1,\lambda_2$ |
| F3 | CM3: cusp growth; $\lambda_2\ge0$ when all zeros are on the line | [ch. 50][rn-cm3] | VERIFIED | leading terms and the $n=2$ identity re-derived |
| F4 | CM4 and "for $D>230$ the principal point alone has the wrong sign" | [ch. 50][rn-cm4] | VERIFIED | exactly the 235 fundamental $D$ in $[231,1000]$ |
| F5 | The cusp mass must be controlled with weight $y^2$ | [ch. 50][rn-cusp] | QUALIFIED | on the orbit the $y^2$ terms cancel; weight $y\log y$ remains |
| F6 | (internal) The pair kernel is conditionally negative; the $-167$ pair | *FORKS.md* *(private archive)* | VERIFIED | value $-6.368422\times10^{-5}$; orbit $2.914573474246$ |
| F7 | LR1: unit-shift defect $o(n\log n)$ forces $k\log$ | [ch. 51][rn-lr1] | VERIFIED | the reduction; Erdős and Wirsing as cited |
| F8 | LR2: sharpness and no rational example | [ch. 51][rn-lr2] | VERIFIED | re-derived |
| F9 | ES1: three sets imply many terms, with the file's constant | [note][a2-es1] | VERIFIED | equals B34; constants re-checked |
| F10 | ES2: dichotomy and intersection forms | [note][a2-es2] | VERIFIED | immediate from the three-set statement |
| F11 | ES3: lower bounds for any true threshold | [note][a2-es3] | UNVERIFIED | rests on a preprint not opened |
| F12 | K6: an involution halves the bound | [note][mw-k6] | UNVERIFIED | not re-derived here; audited in Wave 6 |
| F13 | K7: $\vert\sigma\cdot\sigma\vert\le2q-2+s$ | [note][mw-k7] | QUALIFIED | coherent given the cited results; $2q-1+s$ re-derived |
| F14 | (∗): $\#S(f)\ge2d+3-m$ | [script][mw-star] | VERIFIED | proved here; also a case of MW2 on the parent's `main` |
| F15 | The template proves nothing arithmetic | [summary][mw-summary] | VERIFIED | agrees with MW3 |
| F16 | `smaiti1` has nothing beyond the parent | [fork][sm] | VERIFIED | head is an ancestor of the parent's `main` |

## 5. Target 4: Grogan's backtest

### 5.1 What the repository proves

The [scope line][gr-scope] says the repository is "**not** Alpoge's unpublished file and **not** a proof", and the [core table][gr-core] lists what is machine-proved. The statements were read; the author's Lean 4.36 build was not replayed. Three groups of declarations matter here.

- **One integer.** [`product_formula_slope`][gr-pf]: a divisor $d$ of a nonzero integer $N$ satisfies $d\le\vert N\vert$. [`det_slope_inequality`][gr-det]: a divisor $d$ of a nonzero $n\times n$ integer determinant with entries of size at most $x$ satisfies $d\le n!\,x^n$. Its [logarithmic form][gr-detlog] is the same statement.
- **Two comparisons.** [`shtuka_jet_slope_comparison`][gr-jet-slope] bounds $\sum_{p\in P}\log p$ by $\log m!$ plus $m$ times the logarithm of the sum of the entry bounds of a nonzero jet determinant. [`shtuka_twist_slope_comparison`][gr-twist] says $0\le2\sum_p\log(\mathrm{legIndex}\,p)+b$ whenever the volume ratios of an allowed twist selector have [height][gr-height] at most $b$. The first is the determinant inequality again; the second is the product formula for the rational multiplier in the height.
- **The sandwich.** [`short_columns_sandwich`][gr-sandwich], which the brief asks to reduce.

### 5.2 The sandwich is three inequalities and one identity

The theorem takes a rank-$N$ structure with an allowed twist selector, a nonsingular integer matrix $B$, an integer $d>0$, a set $s$ of columns and reals $A,R,E,w_1,\dots,w_N$, and assumes:

- `hlocal`: every leg index divides $d\,\vert\det B\vert$;
- `hvol`: the volume ratios have height at most $E-NA$;
- `hentry`: $\vert B_{ij}\vert\le e^{w_j}$;
- `hshort`: $2w_j\le A-R$ for $j\in s$.

It concludes $\#s\cdot R+(N-\#s)\,A\le E+2\log d+2\log N!+\sum_{j\notin s}2w_j$. The proof uses three facts and nothing else:

- (S) $NA\le E+2\log(d\,\vert\det B\vert)$, from the twist comparison and [`leg_cost_le_of_local_dvd`][gr-leg];
- (D) $\log\vert\det B\vert\le\log N!+\sum_jw_j$, the Leibniz bound for the matrix with columns rescaled by $e^{-w_j}$;
- (H) the shortness hypothesis.

Write $t_S=E+2\log(d\vert\det B\vert)-NA$, $t_D=\log N!+\sum_jw_j-\log\vert\det B\vert$ and $t_H=\sum_{j\in s}(A-R-2w_j)$. Then

$$\text{right side}-\text{left side}=t_S+2\,t_D+t_H,$$

an identity in the nine quantities, checked on 4,000 random rational instances ([`sandwich_slack`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1206-L1215)); the inequality itself was replayed on 1,500 integer matrices ([`run_S4`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1290-L1384)). A planted variant with coefficient 1 on $t_D$ is rejected.

Two consequences. First, the sandwich is the slope comparison (S) with one determinant bound (D) inserted. Second, the "cancellation of $\#s\cdot A$" in its description is not an event: $R$ enters only through (H), which defines it relative to $A$. With the best choice $R=A-2\max_{j\in s}w_j$ the conclusion reads $NA\le E+2\log d+2\log N!+\sum_{j\notin s}2w_j+2\,\#s\max_{j\in s}w_j$, which is (S) and (D) with every short $w_j$ replaced by the largest one.

### 5.3 The exact determinant bound

The constant $N!$ in (D) comes from the Leibniz expansion. The exact statement is: for a real matrix with $\vert B_{ij}\vert\le c_j$,

$$\vert\det B\vert\le D_N\prod_jc_j,$$

where $D_N$ is the largest determinant of an $N\times N$ matrix with entries $\pm1$. The determinant is affine in each entry, so its maximum over the box is attained at a vertex, and scaling the columns reduces to entries $\pm1$. The bound is attained whenever the $c_j$ are integers.

| $N$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $D_N$ | 1 | 2 | 4 | 16 | 48 | 160 |
| $N!$ | 1 | 2 | 6 | 24 | 120 | 720 |
| excess $2\log(N!/D_N)$ | 0 | 0 | 0.8109 | 0.8109 | 1.8326 | 3.0082 |

$D_N$ was computed by exhaustion ([`max_det_pm1`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1217-L1226); $N=6$ under `--full`). Hadamard's inequality gives $D_N\le N^{N/2}$, with equality at the Sylvester orders 2, 4, 8, 16, and $N^N\le(N!)^2$ with equality only for $N=1,2$ (checked to $N=200$). So the sandwich holds with $2\log D_N$ in place of $2\log N!$, and the published constant is attained for no $N\ge3$. The replay met ten equality cases, which by the table can occur only for $N\le2$. The earlier internal note had already replaced $2\log N!$ by $N\log N$ through Hadamard (*note* *(private archive)*); $D_N$ is the exact value. This is a constant. It changes nothing structural.

### 5.4 Every proposal, reduced

| Proposal | Where | Exact determinant bound it reduces to | Input it would need |
|---|---|---|---|
| Interpolation determinant | [`det_slope_inequality`][gr-det] | $d\le\vert\det A\vert\le D_n\,x^n$ | none: the product formula for one integer |
| Jet comparison | [`shtuka_jet_slope_comparison`][gr-jet-slope] | $\prod_{p\in P}p\le\vert\det J\vert\le D_m\prod_i\rho_i\prod_k\sigma_k$, with $\rho_i$ the row factor (denominator over radius gap) and $\sigma_k$ the size of section $k$ | a nonzero jet determinant; by the *internal note* *(private archive)* every positive jet vanishes on the algebra of lattice expansions, so auxiliary sections are needed |
| Twist comparison | [`shtuka_twist_slope_comparison`][gr-twist] | no determinant: $0\le2\log(\text{index})+b$ | none: the product formula for the multiplier |
| Sandwich | [`short_columns_sandwich`][gr-sandwich] | $NA\le E+2\log d+2\log D_N+2\sum_jw_j$ | $E$, $\log d$ and $\sum_jw_j$ small against $NA$, all three at once |
| Rank one | [`onePrimeLeg_tight`][gr-tight] | $N=1$: cost $2\log p$ against volume $-2\log p$, sum 0 | none: the comparison is tight |
| Confluent jets (killed 1) | [README][gr-killed] | the determinant is exactly $(-ab/c^2)^{m^2}$ at nodes $0,1,a/c$ and $(-abc)^{m^2}$ at nodes $0,c,a$ | none: finite gain equals archimedean size |
| The two ingredients | [BLOCKERS][gr-block-need] | the sandwich row | the bound itself |

The confluent determinants were recomputed for four triples and $m\le4$ by exact elimination ([`confluent_vandermonde`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1253-L1261)), as in the internal note. The rank-one figures replay: $2\log23^5=31.35494$, and Reyssat's triple $2+3^{10}\cdot109=23^5$ has radical 15042 and quality 1.629912 ([blockers][gr-block-rank1]). Killed constructions 2 to 4 and the probes were read and not replayed. For construction 2 the stated reason is already a proof: a curve $y^2=x(x-a)(x+b)$ has full rational 2-torsion, so $4\mid\#E(\mathbf F_p)$ at good $p$, while a supersingular prime $p\ge5$ has $\#E(\mathbf F_p)=p+1\equiv2\pmod4$ when $p\equiv1\pmod4$.

### 5.5 `ConjecturalBridges`

The [structure][gr-bridges] has two fields, each an implication from `Nonempty (AbsoluteShtuka 1)` to a package of archive statements, and the file [constructs an inhabitant][gr-rank1] of rank one. So the structure is logically the conjunction of its five targets: the extended Riemann hypothesis, Artin holomorphy, the Dedekind conjecture, and abc over $\mathbf Q$ and in the relative form. The equivalence was recorded in Wave 15r, together with the rank-one figures and the remark that the author's missing bridge is the product-formula barrier in rank $N$ ([audit](../wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md#L240-L258)), and again in the internal note. The README describes the bridges as hypotheses, which is accurate; the structure records no route from the proved declarations to the targets.

### 5.6 What survives

No independent mathematical input survives. In detail:

1. (S) carries no arithmetic unless the structure is tied to the triple. The hypotheses `hlocal` and `hvol` imply (S); that is the theorem's own step. For the converse, the internal elimination builds a freely chosen structure that meets both whenever $NA\le E+2\log z$ with $z=d\vert\det B\vert$. One step of that construction was recomputed here: the least budget of a multiplier is $-2\log z$, attained by $z^{-2}$, while $1/z$ costs $-\log z$ ([`run_S4`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1290-L1384)). Its other structure fields were not re-checked, and the later register keeps the equivalence pending such a check (*RV-09* *(private archive)*). The reductions of §5.2 to §5.4 use the forward direction only.
2. `hlocal` reads the determinant and not the lattice: $\operatorname{diag}(p^2,1)$ and $\operatorname{diag}(p,p)$ have the same determinant and different cokernels, and a column of $\operatorname{diag}(1,p)$ lies outside the image of $\operatorname{diag}(p,1)$ (the second example is the internal note's).
3. (D) is a determinant bound, with sharp constant $D_N$.
4. (H) is a definition.

The [missing bridge][gr-block-rank1] that the author names is therefore the whole problem: a rank-$N$ object attached to the triple with $E$, $\log d$ and $\sum_jw_j$ all controlled. Three things are worth keeping as tests, and none is a mechanism: the rank-one zero that any proposal must beat, the vanishing surplus of confluent jets, and the constant $D_N$. The [analytic use][gr-block-analytic] is a stated plan with no declaration behind it. The refreshed internal note records the same verdict in one sentence (*refresh* *(private archive)*). The later register agrees on the equivalence of §5.5 (*RV-07* *(private archive)*) and on the vanishing of positive jets (*RV-08* *(private archive)*). It proposes one test that this section does not run: whether short columns can come from our integral Hecke rows with the correct response ideal (*RV-10* *(private archive)*).

### 5.7 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| G1 | A divisor of a nonzero determinant is at most $n!\,x^n$ | [file][gr-det] | VERIFIED | re-derived; sharp constant $D_n$ |
| G2 | The short-column sandwich, as an inequality | [file][gr-sandwich] | VERIFIED | three-term identity; tight only for $N\le2$ |
| G3 | Rank one is exactly tight; $c=23^5$ gives $\pm31.35494$ | [file][gr-tight] | VERIFIED | statement read, figures recomputed |
| G4 | Confluent jet determinants have zero surplus | [README][gr-killed] | VERIFIED | closed forms, 4 triples, $m\le4$ (also internal) |
| G5 | Killed constructions 2 to 4 and the probes | [README][gr-killed] | UNVERIFIED | scripts not replayed |
| G6 | `ConjecturalBridges` packages the open bridges | [file][gr-bridges] | QUALIFIED | it is the conjunction of its five targets (internal) |
| G7 | With the two ingredients the target bound follows | [BLOCKERS][gr-block-need] | QUALIFIED | true; the ingredients are the bound restated |

## 6. Target 5: the Ruach-Tov fixtures and the bad-prime criterion

The November audit of the AST extractor is not repeated. This section covers the local index lemma that our review derived from that source, and the fixture suite at the pinned commit.

### 6.1 The saturated-image lemma (internal), re-verified

**Statement** (*note* *(private archive)*). Let $R$ be a discrete valuation ring with uniformizer $\pi$, fraction field $K$ and residue field $k$. Let $Z$ be finite free over $R$, $T$ an endomorphism of $Z$, $W=\operatorname{im}(T_K)$ and $S=Z\cap W$. Suppose $P\in R[X]$ annihilates $W$ and $c=P(0)\ne0$. Put $r=\dim W$, $d=r-\operatorname{rank}_k(T\bmod\pi)$ and $h=v(c)$. Then $cS\subseteq T(Z)\subseteq S$ and

$$d\ \le\ \operatorname{length}_R\bigl(S/T(Z)\bigr)\ \le\ dh.$$

For $d=1$ there is a first-order test: lift a vector $x$ of $\ker(T\bmod\pi)$ and take the class of $Tx/\pi$ in $S/(T(Z)+\pi S)$; a nonzero class proves that the length is one.

The proof in the note is correct. The statement was recomputed with an independent implementation, taking Smith exponents from determinantal divisors and the annihilator from the characteristic polynomial ([`saturated_image_case`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1523-L1549), [`run_S5`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1718-L1880)):

| Battery | Cases | Result |
|---|---:|---|
| all $2\times2$ matrices with entries in $[-4,4]$, at 3, 5, 7 | 19,560 valid | all pass; upper bound strict in 48, lower bound strict in 368; equal to the internal *count* *(private archive)* |
| the same at $p=2$ (new) | 6,520 valid | all pass; strict in 520 and 2,096 |
| $3\times3$ at 2, 3, 5, 7 (new) | 1,400 | 700 with prescribed Smith exponents, recovered exactly; 700 random |
| ramified rings $\mathbf Z[i]$ and $\mathbf Z[\sqrt2]$ at 2, $\mathbf Z[\zeta_3]$ at 3 (new) | 7,500 | all pass with $h=v_\pi(c)$; 4,585 have $d=1$ |
| $d=1$: length one exactly when the first-order map is nonzero | 6,880 | 4,736 of length one |

The first two ramified rings are wildly ramified ($e=p=2$) and the third is tame.

**Scope of the hypothesis (remark).** An annihilator with nonzero constant term exists exactly when $\operatorname{rank}T^2=\operatorname{rank}T$. If $P(T)$ kills $W$ and $P(0)\ne0$, then $Tw=0$ with $w\in W$ gives $P(0)w=0$, so $W\cap\ker T=0$. Conversely $K^n=\ker T\oplus W$, $T$ is invertible on $W$, and the characteristic polynomial divided by $X^{n-r}$ annihilates $W$; its constant term is, up to sign, the sum of the principal $r\times r$ minors. The 41 matrices per prime that the internal check set aside are exactly the failures of this condition in the box: the zero matrix and the 40 nilpotent matrices of rank one. For those the lemma is silent, though the length is still finite: it is $v(b)$ for the matrix with the single nonzero entry $b$ above the diagonal.

**Two refinements (new here, elementary).** Let $e_1\le\dots\le e_r$ be the Smith exponents of $T(Z)$ in $S$ and $\rho$ the number of them equal to 1.

1. The first-order map $\psi:\ker(T\bmod\pi)\to S/(T(Z)+\pi S)$, $x\mapsto[Tx/\pi]$, has rank $\rho$; that is the note's remark that it "hits precisely the directions with exponent one". Hence $2d-\rho\le\operatorname{length}\le\rho+(d-\rho)h$.
2. Let $N_j$ be the reduction modulo $\pi$ of $\{x\in Z:Tx\equiv0\bmod\pi^j\}$. In Smith coordinates $\dim N_j=(n-r)+\#\{i:e_i\ge j\}$, so

   $$\operatorname{length}=\sum_{j=1}^{h}\bigl(\dim N_j-(n-r)\bigr).$$

   The terms $j=1$ and $j=2$ are $d$ and $d-\rho$. The length is thus computable from kernels of $T$ modulo powers of $\pi$, without a Smith form. Checked by exhaustive lifting in all 26,080 valid $2\times2$ cases and in 1,012 of the $3\times3$ cases ([`lift_dim`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1510-L1521)).

A later internal note has a sharper lower bound for one special shape: for $r$ sections evaluated at $r$ multiples of a point that reduces to zero modulo $\pi^e$, the determinant has valuation at least $e\binom r2$ (*refresh* *(private archive)*; cited, not audited). For an arbitrary injective $T$ whose reduction has rank one, the lower bound $d$ above gives $r-1$ and no more.

### 6.2 Two guards on the first-order criterion

**Guard 1: test a basis and not a vector.** When $T$ is not injective, $\ker(T\bmod\pi)$ has dimension $(n-r)+d$ and contains the reduction of $\ker T$, on which $\psi$ vanishes. A single vector can then give the zero class although the length is one. For $T=\operatorname{diag}(5,0)$ at 5 the vector $e_1$ gives a nonzero class and $e_2$ gives zero. Among the 128 non-injective cases of length one in the $2\times2$ battery, 80 have a vector with zero class in the computed kernel basis. The note's sentence is one-directional and correct; the guard is against reading a zero class as "length at least two". The decision is $\rho=\operatorname{rank}\psi$, or equivalently $\dim N_2$.

**Guard 2: small and wild primes.** The November specialization takes $P=\prod_{n\in J}(X-ne\ell)$ and reads off $h=v_R(\ell)\,\vert J\vert$ (*note* *(private archive)*). That uses $v_R(n)=v_R(e)=0$, which the source's hypothesis $10H+2\le\ell$ provides. Without it the constant term gives

$$h=\vert J\vert\bigl(v_R(\ell)+v_R(e)\bigr)+\sum_{n\in J}v_R(n).$$

The family $T=\begin{pmatrix}n_1\ell&1\\0&n_2\ell\end{pmatrix}$ over $\mathbf Z_\ell$ has $(T-n_1\ell)(T-n_2\ell)=0$, $d=1$, Smith exponents $0$ and $2+v_\ell(n_1n_2)$, and first-order class zero. So the length equals $dh$ for every member, which shows the lemma sharp at every prime, and it exceeds the specialized bound $d\,v(\ell)\vert J\vert=2$ exactly when $\ell$ divides a shift. The least case is $\ell=2$ with shifts 1 and 2: $T=\begin{pmatrix}2&1\\0&4\end{pmatrix}$ has Smith exponents 0 and 3. For the 66 pairs $1\le n_1<n_2\le12$ the number of pairs above the specialized bound is 51, 38, 21, 11 and 0 at $\ell=2,3,5,7,23$. Over the three ramified rings the same family has length $v_\pi(\ell)\vert J\vert+v_\pi(n_1n_2)$ with $v_\pi(\ell)=2$ (five shift pairs per ring). The internal sharp example at $\ell\ge23$ is the member $(n_1,n_2)=(1,2)$ and replays at 23.

So the lemma holds at every prime tested, including 2 and the wildly ramified rings. What fails at small and wild primes is the specialized count. At a bad prime whose residue characteristic divides a shift or the index $e$, a coefficient of one for the December determinant cannot be read from $v(\ell)\vert J\vert$; use $h$ as displayed, or $\operatorname{rank}\psi$. Both guards are proposed as an errata row in §11. Four planted claims are rejected by the verifier: the specialized bound at $\ell=2$, detection by every basis vector, and two false sharpenings at 23 ([`controls_S5`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1882-L1897)).

### 6.3 The fixtures under adversarial inputs

An earlier internal audit catalogued the seven files at this pin and found three defects: the predicate of the second file is vacuous, the smoothness test of the fourth runs out of fuel at $2^{41}$, and the sixth states its theorem without the separability guard that characteristic $p$ needs ([audit](carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L172-L184)). Its catalogue is not repeated. This section compiles the files, turns the defects into inputs that the suite accepts, and adds the ones the catalogue does not have.

The [README][rt-principle] presents the suite as "the cheapest filter", a [ladder][rt-ladder] of theorems "the machinery MUST imply", and its [design rules][rt-rules] say the numerical rungs need "no trust". All seven files compile unchanged under Lean 4.34.1 on the remote host (exit 0, no output), and every instance they state is correct. A file of 35 adversarial inputs and one theorem compiles beside them (exit 0; two notices about an exponentiation threshold; SHA-256 `581c81f799b63e6b3318d2b80bc814e0da0f3382caa7f1776654d089031d698d`). It is embedded in the verifier and written out by `--write-adversarial` ([`ADVERSARIAL_LEAN`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2914-L3006)). The verifier's transcriptions of the fixture functions reproduce the nine value lists that Lean prints.

| File | Inputs the fixture accepts | What is missing |
|---|---|---|
| T1 | `delta 4 2 = -4`, `delta 0 5 = 0`, `delta (-3) 7 = -2`; `341 ∣ fermatNum 341 2`; `561 ∣ fermatNum 561 a` for $a=2,7$; modulus 1 passes every test | a primality hypothesis: [`delta`][rt-t1-delta] divides by any integer, and pseudoprimes pass the divisibility test |
| T2 | the ledger predicate holds for the base 6, for $2/2$, for base 0 with exponent 0, and for $4$ with reported $v_2=0$ | any use of the valuations (below) |
| T3 | `v2 (2^65) = 64`; `v2` of $2q^2$ is even for $q=2^{32}$ | [`v2`][rt-t3-v2] stops after 64 steps, so the parity argument it illustrates returns the wrong parity |
| T4 | `isSmooth23 (2^41) = false`, `isSmooth23 (3^41) = false` | [`isSmooth23`][rt-t4-smooth] strips at most 40 factors (found by the earlier audit at $2^{41}$) |
| T5 | `curveOrder 2 = 3` at the bad prime, `curveOrder 0 = 1`, `curveOrder 1 = 2`, `curveOrder 9 ≠ 16`; equal counts at 5 and 7 | primality and good reduction in [`curveOrder`][rt-t5-curve]; by the transcription, the first moduli whose count leaves the Hasse-shaped interval are 20, 24, 26, 28, 30, 32, 35, 36 |
| T6 | `degree [] = 0`; the constant triple $1+1=2$ passes `max deg ≤ 0 - 1`; the Wronskian of $t^2,t^3$ is nonzero | a degree for the zero polynomial, untruncated subtraction in the [bound][rt-t6-bound], and coprimality; the earlier audit adds the separability guard |
| T7 | `phi 341 2 = 2`, `phi 561 7 = 7`, `phi 1 a = a`, `phi (-3) 7 = 7` | primality in [`delta`][rt-t7-delta]: the identity test passes at Carmichael numbers |

**The second fixture.** [`ledgerBalances`][rt-t2-def] is documented as "The product formula, multiplicative form over the support" and is defined as the conjunction of `expand x.num * 1 = expand x.num`, `expand x.num ≠ 0` and `expand x.den ≠ 0`. The compiled theorem

```lean
theorem ledger_vacuous (x : T2.FQ) :
    T2.ledgerBalances x ↔ (T2.expand x.num ≠ 0 ∧ T2.expand x.den ≠ 0)
```

shows that the predicate is the non-vanishing of two products. It mentions neither [`valP`][rt-t2-valp] nor the sign nor primality of the bases, so it holds for every input a formalism could produce, with any surplus. As a statement of the product formula it is refuted; the instances the file states are true. The vacuity itself is not new: the earlier audit found that the predicate has no call site, checks no primality and passes composite inputs, and the internal table noted that it never calls `valP` (*note* *(private archive)*). New here are the compiled equivalence, which says exactly what the predicate is, and the inputs compiled against the suite. The later register enters one such input in the errata ledger, the numerator `[(4,1)]` whose reported valuation at 2 is 0 (*RV-15* *(private archive)*; [row](ACTIVE_ERRATA.md#L65)). It is the fourth input of the T2 row above. The register also keeps the characteristic-$p$ guard of the sixth file as a stop rule (*RV-17* *(private archive)*) and re-checks the list of the fourth file below 2000 (*RV-16* *(private archive)*).

**Consequence.** The ladder's instances are right, and the ladder is not a guard: a candidate could pass every rung with a composite modulus, a wrong valuation or a constant triple. Five repairs would make it one: prime hypotheses in T1, T5 and T7; T2 restated as an equality between $\prod_pp^{v_p(x)}$ and the represented rational, with prime and coprime support; unbounded recursion or an input bound in T3 and T4; good reduction in T5; a degree with a value for zero, and coprimality, in T6.

### 6.4 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| U1 | The seven files compile and their instances are correct | [repository][rt] | VERIFIED | Lean 4.34.1, exit 0, no output |
| U2 | (internal) Saturated-image lemma, $d\le\operatorname{length}\le dh$ | *note* *(private archive)* | VERIFIED | 19,560 cases reproduced; $p=2$, $3\times3$ and ramified rings added |
| U3 | (internal) For $d=1$ a nonzero first-order class proves length one | *note* *(private archive)* | VERIFIED | 6,880 cases; one-directional per vector (guard 1) |
| U4 | (internal) Specialized bound $d\,v_R(\ell)\vert J\vert$ | *note* *(private archive)* | QUALIFIED | needs $v(n)=v(e)=0$; fails at every prime dividing a shift |
| U5 | (internal) Sharp example for $\ell\ge23$ | *note* *(private archive)* | VERIFIED | length $2=dh$ at 23; the family extends it to all primes |
| U6 | The ladder is a filter that needs no trust | [README][rt-principle] | QUALIFIED | true for the stated instances; 35 adversarial inputs pass |
| U7 | `ledgerBalances` is the product formula | [T2][rt-t2-def] | REFUTED | equivalent to two non-vanishing conditions (compiled); the vacuity was first found in `974e3c9` |
| U8 | `v2` and `isSmooth23` compute the valuation and smoothness | [T3][rt-t3-v2] | QUALIFIED | correct below the fuel bounds 64 and 40, wrong above; the bound 40 was found in `974e3c9` |

## 7. Target 6: Brasca's comparison and the Beal note

### 7.1 Brasca: custody of the statements and build replay

The repository holds the 41 statement files in `Statements/`, five files in `Comparison/` and a README. It builds against Lean 4.33.1 and the Mathlib revision pinned by Formal Conjectures at `599cfdf`; our toolchain is Lean 4.34.1.

**Custody.** The README says the files in `Statements/` are [unmodified][br-unmod]. That is correct: all 41 files are byte-identical to the 41 files of the archive (41 equal, 0 different, 41 on each side).

**Build replay.** The pinned tree was built on the remote host with the repository's own toolchain: the Mathlib cache of 8,690 files was fetched, and `lake build` ended with `Build completed successfully (9041 jobs)` and exit code 0. Every comparison file ends with a `#guard_msgs` block on `#print axioms` ([example][br-abc-guard]), so the build fails unless each bridge depends on the three standard axioms only. The five bridges are therefore kernel-checked on the source's toolchain. They were not recompiled on ours.

### 7.2 Binder-level diff against Formal Conjectures and the archive

Each bridge takes the archive's `Statement` as a hypothesis and proves the Formal Conjectures theorem, stated as `type_of%` of that theorem. The [README table][br-table] is accurate.

| Statement | Formal Conjectures asks | The archive states | What the bridge supplies | Reverse |
|---|---|---|---|---|
| abc | [`abc`][fc-abc], [`lt_constant_mul`][fc-abc-ltc], [`quality`][fc-abc-quality]: positive $a,b,c$, the set $\{a,b,c\}$ pairwise coprime, a strict inequality; finiteness, some constant, or quality | [`NaturalInequalityAt`](../../statements_only/statements_only/AbcInequalityRationals.lean#L17-L18): `a.Coprime b`, a non-strict inequality; for every $n$ the [constant](../../statements_only/statements_only/AbcInequalityRationals.lean#L40) `tower 3 (12n+90)` at exponent $1+1/(n+1)$ | radicals equal by [`rfl`][br-abc-rad]; [set-pairwise to pairwise][br-abc-coprime]; the constant plus one for [strictness][br-abc-ltc]; [finiteness][br-abc-abc] from $c<\lceil K(K^{2/\varepsilon})^{1+\varepsilon/2}\rceil$; [quality][br-abc-quality] | no: the target has no constant |
| Erdős 52 | [`erdos_52`][fc-e52]: finite sets of integers, every $\varepsilon\in(0,1)$, some $C>0$, exponent $2-\varepsilon$ | [`ManyTerms`](../../statements_only/statements_only/ErdosSzemeredi.lean#L48-L54): sets in a number field of degree at most $d$, $h$-fold sums and products, constant `tower 9 (10^9 h^4 (n+1)^2 + d + 1)`, exponent $h-1/(n+1)$ | the [bridge][br-e52] takes $h=2$, $d=1$, casts $\mathbf Z\to\mathbf Q$, identifies 2-fold sums and products with $A+A$ and $A\cdot A$, treats the empty set apart and sets $C$ to the reciprocal of the constant | no: the target has no constant |
| ERH | [`IsDedekindZeta`][fc-rh-ded], [`ExtendedRiemannHypothesis`][fc-rh-erh]: every $Z$ holomorphic off $1$ that equals the Dirichlet series on $\operatorname{Re}s>1$ has its zeros with $0<\operatorname{Re}s<1$ on the line; `K : Type*` | [`Statement`](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12): `F : Type`; an entire $Z$ equal to $(s-1)\zeta_F(s)$ on $\operatorname{Re}s>1$ whose zeros with $\operatorname{Re}s>0$ lie on the line | the [identity theorem][br-erh-entire] on the punctured plane; [transport][br-erh-main] of `K` to its image in `AlgebraicClosure ℚ` | true, and not formalized (below) |
| MathOverflow 21003 | [`mathoverflow_21003`][fc-mo]: some $f\in\mathbf Q[x,y]$ is a bijection $\mathbf Q^2\to\mathbf Q$ | [`NoRatPairing`](../../statements_only/statements_only/FueterPolyaConjecture.lean#L37-L38): no such $f$ | [reindexing][br-mo] of `Fin 2 → ℚ`; the archive implies the negation | not applicable |
| Serre uniformity | [`serre_uniformity`][fc-serre]: some $C$; $j(E)$ outside the [13 values][fc-serre-cm]; every additive automorphism of $E[p]$ is [Galois][fc-serre-full] | [`SerreUniformityRatAbove`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L87-L96) at $2^{2^{161}}$ in the [statement](../../statements_only/statements_only/SerreUniformityQuestion.lean#L105-L109); CM excluded by [integer multipliers of the period lattice](../../statements_only/statements_only/SerreUniformityQuestion.lean#L25-L27) | [additive automorphisms are matrices][br-serre-full]; the [bound][br-serre-above]; the [main theorem][br-serre-main] under a classification hypothesis | no: the target has no bound; the [bound 37][fc-serre-37] does not follow |

**Four remarks on the binders.**

1. *abc.* `Set.Pairwise` constrains distinct elements only, so the hypothesis of Formal Conjectures is weaker than three coprimality conditions when two of the numbers coincide. With $a+b=c$ and $a>0$ the only coincidence is $a=b$, which forces $\gcd(a,c)=a=1$. The two hypotheses then agree; the verifier confirms it for all $1\le a,b\le80$ and rejects the claim without the sum hypothesis on $(2,2,3)$ ([`set_pairwise_coprime`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2104-L2106), [`controls_S6`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2361-L2383)). The quality variant divides by $\log\operatorname{rad}(abc)$, which vanishes only when $abc=1$; the bridge treats a zero logarithm apart.
2. *ERH.* Formal Conjectures quantifies over continuations because the library's Dedekind zeta function is the Dirichlet series only. The archive asserts that an entire continuation exists. The reverse implication is true mathematically and needs two classical facts: Hecke's continuation of $(s-1)\zeta_F(s)$, which the library does not have, and non-vanishing on $\operatorname{Re}s\ge1$ (the archive's clause covers all zeros with $\operatorname{Re}s>0$, the target only the open strip). The comparison does not claim it.
3. *Serre.* The bridge's hypothesis says that a curve over $\mathbf Q$ with $j$ outside the list has only integer multipliers. That is the Baker–Heegner–Stark classification, as the [README][br-serre-note] says. The verifier checks the list and not the classification: the 13 values are $j\bigl((D+\sqrt D)/2\bigr)$ for $D=-3,-4,-7,-8,-11,-12,-16,-19,-27,-28,-43,-67,-163$, computed from the $q$-expansion, and a transposed digit ($287496\to287469$) is rejected ([`FC_CM_J`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2050-L2051), [`CM_DISCRIMINANTS`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2052-L2052)).
4. *Direction.* All five implications go from an archive file to a statement outside the archive. None joins two archive files, so the 41-file graph is unchanged. For abc, sum-product and Serre a reverse implication would need the archive's explicit constants, which the targets do not have.

The later register audits three of the five bridges on paper and reads them the same way: abc to finiteness (*FM-14* *(private archive)*), ERH for every number field in any universe (*FM-20* *(private archive)*), and Serre uniformity with the classification premise still required (*FM-15* *(private archive)*).

### 7.3 The Beal note: what it reduces to

The note is B. A. Myers, "abc and Beal's conjecture: what the implication gives, and where it stops" (draft of 10 December 2026), with a Lean development (Lean 4.36, not compiled here) and a search program. A primitive Beal solution is $A^x+B^y=C^z$ with $x,y,z\ge3$ and no prime dividing all of $A,B,C$; put $H=C^z$, $R=\operatorname{rad}(ABC)$ and $s=1/x+1/y+1/z$.

**Binders.** The repository's Lean inequality [`ABCAlpoge`][ab-lean-alpoge] is a transcription "from published descriptions of the file", because the archive [could not be downloaded][ab-transcribed] in its build environment. It is faithful. The [radical][ab-lean-rad] is the archive's [`naturalRadical`](../../statements_only/statements_only/AbcInequalityRationals.lean#L15), the hypotheses of [`ABCAt`][ab-lean-at] are the archive's four ($0<a$, $0<b$, $a+b=c$, `Nat.Coprime a b`), and the constant $2^{2^{2^{12n+90}}}$ is `tower 3 (12n+90)`. The one difference is that the exponent is cleared, $c^{n+1}\le K^{n+1}\operatorname{rad}(abc)^{n+2}$, which is equivalent to the archive's real-exponent form because $t\mapsto t^{n+1}$ is increasing on the non-negative reals; the repository proves that step for a general constant in [`ABC_of_ABCReal`][ab-lean-real]. Its textbook form `ABCReal` differs from the Formal Conjectures [variant][fc-abc-ltc] in the same two ways as the archive (coprimality of the pair, a non-strict inequality) and is equivalent to it by remark 1 of §7.2. Its [`IsBealCounterexample`][ab-lean-beal] is the note's primitive solution. These are readings; none was compiled here.

**The reductions.** All were re-derived by hand.

| Statement | Content | Check |
|---|---|---|
| [`lem:coprime`][ab-coprime], [`lem:rad`][ab-rad] | $A,B,C$ pairwise coprime; $R\le ABC<H^s$ | immediate |
| [`lem:sig`][ab-sig] | $s\le11/12$ unless $(x,y,z)=(3,3,3)$, with equality at $(3,3,4)$ | $1/3+1/3+1/4$ |
| [`lem:units`][ab-units] | all bases are at least 2 | Mihăilescu's theorem, as cited |
| [`thm:bound`][ab-bound] | $c\le K\operatorname{rad}(abc)^{13/12}$ for all coprime triples gives $H\le K^{144}$ | $\tfrac{13}{12}\cdot\tfrac{11}{12}=\tfrac{143}{144}$ |
| [`cor:alpoge`][ab-alpoge] | under the archive inequality at $n=11$, $C^z\le\bigl(2^{2^{2^{222}}}\bigr)^{144}$ | $12\cdot11+90=222$; equals the Lean [statement][ab-lean-bound] |
| [`thm:uniform`][ab-uniform], [`prop:reyssat`][ab-reyssat] | $c<\operatorname{rad}^\lambda$ forces $s>1/\lambda$; no $\lambda\le13/8$ is true | $23^{40}>15042^{13}$ |
| [signature list][ab-siglist] | the signatures with $s>8/13$ | all eight families re-derived |

The bound of `cor:alpoge` has about $10^{2.03\times10^{66}}$ decimal digits, as the note says. It is the only use of the archive in the note, and it is a consequence of one archive file, not an edge of the graph. The later register has the same bound (*FM-16* *(private archive)*).

### 7.4 The exclusion step, and the two primary sources opened

After replacing every exponent by an odd prime divisor or by 4, the exponents form a reduced triple $i\le j\le k$. [`prop:solved`][ab-solved] lists the reduced triples that published classifications exclude in every arrangement of the terms: $(i,i,i)$, $(3,3,k)$ for $3\le k\le10^9$, $(3,4,4)$, $(3,4,5)$, $(3,4,7)$, $(3,5,5)$ and $(4,4,5)$. It concludes that every remaining triple has $s\le71/105$, with equality at $(3,5,7)$. Three parts of this were audited separately.

**The finite check is exact.** The reduced triples with $s>71/105$ are exactly 33: the 27 triples $(3,3,k)$ with $k=4$ or $k$ an odd prime up to 103, and $(3,4,4)$, $(3,4,5)$, $(3,4,7)$, $(3,5,5)$, $(4,4,4)$, $(4,4,5)$. All are on the list ([`beal_excluded`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2113-L2114), [`run_S6`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2227-L2336)). The planted claim that no exclusion is needed is rejected on $(3,4,5)$, which has $s=47/60$.

**Every arrangement is covered.** The note's [sketch][ab-sketch] gives the reasons, and each was checked. A term with odd exponent moves across the equation with a change of sign, so a signed classification covers all three positions of the sum when at most one exponent is even; that settles $(3,3,k)$, $(3,4,5)$ and $(3,5,5)$. For $(3,4,7)$ a fourth power is a square, and none of the values $\vert x\vert\in\{1,3,71,2213459,15312283,21063928\}$ of the cited classification of $x^2+y^3=z^7$ is a square at least 4. For $(4,4,5)$ both $X^2+Y^4=Z^5$ and $X^2-Y^4=Z^5$ are needed; the two known identities $7^2-3^4=(-2)^5$ and $122^2-11^4=3^5$ check exactly and neither $X$ is a square. For $(3,4,4)$ both $x^4+y^4=z^3$ and $x^4-y^4=z^3$ are needed; a search finds no coprime solution with $1\le y<x\le700$, which is a consistency check and not a proof. The later register keeps the extension to 100,000 pending exactly this check: each classification in every placement of the sum, and both signs for $(4,4,5)$ (*FM-17* *(private archive)*). The placements are verified in this paragraph. The classifications themselves are taken as cited, except the one opened below.

**Two primary sources were opened.** The audit first suspected that the range $10^9$ was misattributed, since the range in the paper of Chen and Siksek is $10^7$. Opening the sources removes the suspicion.

- Bennett, Bruni and Freitas, "Sums of two cubes as twisted perfect powers, revisited" (the note's [reference][ab-bbf]; arXiv:1702.07827, page 1). Theorem 1.1, attributed there to Bruin, Chen–Siksek, Dahmen, Freitas and Kraus, states that $A^3+B^3=C^n$ has no solution in coprime nonzero integers for $3\le n\le10^9$, among other ranges. The note's citation is accurate.
- Freitas, "On the Fermat-type equation $x^3+y^3=z^p$" (arXiv:1601.06361, pages 1 and 2) quotes Kraus's theorem: for a prime $p\ge17$ a nontrivial primitive solution has $v_3(z)\ge1$, and there is none for $17\le p<10^4$. It also quotes Chen and Siksek for $3\le p\le10^7$. This confirms, at second hand, the input $3\mid w$ of §7.6.

**How much of the literature the search uses.** The search of §7.5 needs $(3,3,k)$ only for $k\le103$. With cutoff $K<2^h$ the note's estimate leaves only triples with $k\le\lfloor(84h-1)/13\rfloor$, which is 96 at 24,000 and 109 at 100,000. At 100,000 the two regions $(3,3,107)$ and $(3,3,109)$ are empty without any classification: their height bound has 107 bits, below $2^k$. So $k\le103$ suffices at both cutoffs, far inside both published ranges. FLT and the five other classifications were not opened; they are standard and are taken as cited.

### 7.5 The search, replayed: airtight, no hidden hypothesis, no overflow

**The estimate.** [`lem:weighted`][ab-weighted] bounds $R^{D}\le H^{S}k^{ik}j^{ij}/(j+k)^{i(j+k)}$ with $D=ijk$ and $S=ij+jk+ki$. The proof orders the two summands so that their exponents are at most $j$ and $k$, and maximizes $t^{1/j}(1-t)^{1/k}$ at $t=k/(j+k)$. It is correct, and the verifier confirms on 324 and 378 arrangements that this is the worst case over the positions of the sum. If $H\le KR^{5/4}$ then

$$(j+k)^{5i(j+k)}H^{d}\le K^{4D}k^{5ik}j^{5ij},\qquad d=4D-5S\ge\tfrac{13}{21}D,$$

and $H\ge2^k$ leaves finitely many triples. For each, the largest admissible $L\ge H$ is computed in exact integers, and all bases $m,n\ge2$ with $m^j,n^k\le L$ are enumerated, testing whether $m^j+n^k$ or $\vert m^j-n^k\vert$ is an $i$-th power in $[2^i,L]$. Solving for the term with the smallest exponent covers all three positions of the sum, also when two exponents are equal.

**Replay.** An independent engine, embedded in the verifier and compiled on the remote host ([`BEAL_ENGINE_SOURCE`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1945-L2046), [`beal_regions`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2137-L2170)), gives:

| Cutoff $K$ | Regions | Ordered base pairs | Exact root tests | Exact equalities | Primitive | Largest bound | Time |
|---:|---:|---:|---:|---:|---:|---|---:|
| 24,000 ([`thm:numerical`][ab-numerical]) | 151 | 5,956,975,368 | 11,612,294 | 82 | 0 | 92 bits at $(3,5,7)$ | 19 s |
| 100,000 (internal *extension* *(private archive)*) | 180 | 132,338,085,255 | 263,382,505 | 130 | 0 | 105 bits at $(3,5,7)$ | 618 s |

The region and pair counts equal the note's at 24,000 and the internal record's at both cutoffs. The largest regions at 100,000 are $(3,5,7)$ with 62,638,158,198 pairs, $(3,4,11)$ with 40,717,673,846, $(4,5,5)$ with 22,159,597,321 and $(4,4,7)$ with 5,251,090,912. The lists of equalities have SHA-256 `97b3f7a9f5da60f54b71f337b5c28f83d3601bd410698fbec197496c28bb44da` and `4597714687b16a52b684b83822e866659967420e165e8792a418c3de572aade4`; the larger list is embedded in the verifier and every line is re-checked in exact integers ([`BEAL_HITS_TEXT`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1903-L1943), [`hit_valid`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2204-L2209)). The largest equality is $1594323^5-19683^7=20920706406^3$, with common factor 3. Three further checks:

- a pure-Python enumeration without any sieve reproduces the equalities of 154 of the 180 regions (253,392 base pairs, 31 equalities);
- the positive-control region $(2,3,5)$ has 405 pairs and 4 equalities, of which exactly one is primitive, $7^3-3^5=10^2$;
- the upstream program, unchanged, stops at its input [assertion][ab-assert] for 100,000. With that one line changed (the upper limit 30,000 raised to 200,000; file SHA-256 `04c950cf73e2ce0d52c26c565b746ac8efef1bddaad2f442038eee0c1b2db014` before, `aa196a7fe54b4e4f0b8dbff14d3a669fe2f3060f93a14011a573c1f201ee8bbc` after) it ends with exit code 0 after 2,012 s and prints 180 regions, 132,338,085,255 pairs, 130 equalities and 0 primitive, and finds its positive control. Its own run at 24,000 was not repeated; the independent engine covers that cutoff.

**Airtight?** Yes, relative to the cited classifications. The chain is: reduction of exponents (keeps $a,b,c$ and primitivity); the exclusion list (§7.4); the weighted estimate; an exact bound $L$; a complete enumeration. No step was found to lose a case, and the residue filter can only discard non-residues.

**Hidden hypothesis?** None beyond the stated ones. Three are easy to overlook and are all satisfied: bases at least 2, which rests on Mihăilescu's theorem; the classifications in every arrangement (§7.4); and $s\le71/105$ for the triples beyond the exponent cap, which holds because $(3,3,k)$ with $k\ge107$ has $s<71/105$ and every other pair $(i,j)$ is below already.

**Overflow?** None. The upstream program asserts that every bound is below $2^{126}$, so a sum of two terms fits in 128 bits, and its integer root corrects the floating-point estimate in both directions with an overflow-safe comparison. The largest bound is 105 bits at cutoff 100,000. The $(3,5,7)$ bound stays within 126 bits up to cutoff 991,974 and has 127 bits at $10^6$, which the verifier rejects as a planted claim. The same method therefore reaches about ten times the present cutoff, at a cost that grows faster than the cutoff: the 4.2-fold step from 24,000 to 100,000 multiplied the pairs by 22.

**What the result is.** Every primitive Beal solution satisfies $C^z>100{,}000\operatorname{rad}(ABC)^{5/4}$, given the classifications. It is a necessary condition on a counterexample and no step towards a proof: the region above the cutoff is unbounded.

### 7.6 The sufficient condition and the two-cube descent

**[`rem:sufficient`][ab-sufficient].** With `prop:solved`, the theorem says: if every coprime triple with $c>\operatorname{rad}(abc)^{105/71}$ satisfies $c\le24000\operatorname{rad}(abc)^{5/4}$, then Beal's conjecture holds; the cutoff can now be read as 100,000. The logic is immediate. For the triple $5^{22}\cdot79\cdot45949+3^2\cdot13^{18}\cdot61^3=2^{23}\cdot17^4\cdot251^2\cdot1733^3$ the verifier finds the ratio $c/\operatorname{rad}^{5/4}=12726.390$ and quality $1.48053>105/71$, as stated. The count "21 of 241" refers to a table that was not opened.

**[`prop:cubes`][ab-cubes].** For coprime $u,v$ with $\vert u\vert,\vert v\vert\ge2$ and $u^3+v^3=w^n$, the identity $L^2+3D^2=4Q$ with $L=u+v$, $D=u-v$, $Q=u^2-uv+v^2$ gives a coprime triple $U+V=W$ with $W\ge7^n$ and $\operatorname{rad}(UVW)<W^{1/2+9/(4n)}$. Every step was re-derived: $\gcd(L,Q)=\gcd(L,3)$; the coprime factorization $gL=\sigma^n$, $Q=g\tau^n$; every prime factor of $\tau$ is $1\bmod6$, so $\tau\ge7$; and the final constant, $(2\sqrt3)^4=144<343=7^3$. The quality exceeds $4n/(2n+9)$.

**[`prop:eisenstein`][ab-eisenstein].** For a prime $n\ge17$, and given $3\mid w$, the descent in $\mathbf Z[\omega]$ is correct. With $\lambda=1-\omega$ one gets $u+\omega v=\lambda X^n$ and $\omega(u+\omega^2v)=\lambda Y^n$ with $N(X)=N(Y)=\tau$; the identity $\alpha+\omega\bar\alpha+\omega^2L=0$ gives $X^n+Y^n=-\omega^2L/\lambda$; and since $X+Y\equiv X^n+Y^n\bmod\lambda$ while the cofactor is $nX^{n-1}\not\equiv0$, the whole valuation $2nr-3$ sits on $X+Y$. Hence $3^{2nr-3}\le N(X+Y)\le4\tau$ and $w^n>3^{2n^2-4n}$. The algebra was checked line by line. The input $3\mid w$ is Kraus's theorem, confirmed here only through the quotation in §7.4.

**[`cor:cubes`][ab-corcubes].** A primitive Beal solution with two cubes after reduction has third exponent $n>10^9$, hence $C^z>3^{2n^2-4n}>3^{10^{18}}$, an auxiliary triple of quality above $2-18/(2n+9)>1.999999991$, and $\sup c/\operatorname{rad}^{5/4}>3^{7\times10^{17}}$. The arithmetic is right: $2n(n-2)>10^{18}$ and $(2n-5)(3n/8-45/16)>7\times10^{17}$ at $n=10^9$. This step uses the whole range $10^9$ of the cited theorem, where the search of §7.5 uses only $k\le103$. The earlier internal note had left the descent unverified; it is verified here, by hand and not in Lean.

### 7.7 Claim tables

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| B1 | The files in `Statements/` are unmodified | [README][br-unmod] | VERIFIED | 41 of 41 byte-identical to the archive |
| B2 | The archive's abc gives the three abc statements of Formal Conjectures | [file][br-abc-abc] | VERIFIED | built on the source's toolchain; binders read |
| B3 | The archive's sum-product statement gives Erdős 52 | [file][br-e52] | VERIFIED | built; $h=2$, $d=1$ |
| B4 | The archive's ERH gives the ERH of Formal Conjectures | [file][br-erh-main] | VERIFIED | built; identity theorem and transport |
| B5 | The archive gives the negation of MathOverflow 21003 | [file][br-mo] | VERIFIED | built |
| B6 | Serre uniformity follows under a CM classification hypothesis | [file][br-serre-main] | VERIFIED | built; the 13 values recomputed |

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| P1 | Coprimality, radical, signature and unit lemmas | [note][ab-sig] | VERIFIED | re-derived; Mihăilescu as cited |
| P2 | $H\le K^{144}$, and the explicit tower bound | [note][ab-bound], [note][ab-alpoge] | VERIFIED | re-derived; the Lean was not compiled here |
| P3 | Uniform exponents and Reyssat's triple | [note][ab-uniform], [note][ab-reyssat] | VERIFIED | $23^{40}>15042^{13}$; signature list re-derived |
| P4 | The excluded triples, in every arrangement, leave $s\le71/105$ | [note][ab-solved] | QUALIFIED | finite check exact and arrangements checked; one of seven classifications opened |
| P5 | The weighted radical estimate | [note][ab-weighted] | VERIFIED | re-derived; worst case on 702 arrangements |
| P6 | No primitive solution with $H\le24000R^{5/4}$ | [note][ab-numerical] | VERIFIED | independent engine: 151 regions, 82 equalities, 0 primitive |
| P7 | (internal) The same at cutoff 100,000 | *note* *(private archive)* | VERIFIED | 180 regions, 130 equalities, 0 primitive; upstream program agrees |
| P8 | The search does not overflow | [program][ab-assert] | VERIFIED | bounds of at most 105 bits; 126 bits reached at cutoff 991,974 |
| P9 | The sufficient condition and the record ratio | [note][ab-sufficient] | QUALIFIED | logic and the ratio 12726.390 verified; the count 21 of 241 not checked |
| P10 | Two cubes give a triple of quality above $4n/(2n+9)$ | [note][ab-cubes] | VERIFIED | re-derived by hand |
| P11 | The Eisenstein descent and its corollary | [note][ab-eisenstein], [note][ab-corcubes] | QUALIFIED | algebra verified; rests on Kraus's theorem and on the range $10^9$ |

## 8. Target 7: Turchet's PR #7, Goel, and the single-degree Selmer bound

### 8.1 The bound under audit (internal)

**Statement** (*note* *(private archive)*). Let $F$ be a number field of degree $d$, $E/F$ an elliptic curve, $\ell$ a prime, $M=E[\ell]$ and $m=\ell^2$. Suppose the image $R$ of Galois on $M$ contains $\mathrm{SL}_2(\mathbf F_\ell)$; that is the archive's [`ContainsSpecialLinear`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L29-L31), which its [`LargeImageAbove`](../../statements_only/statements_only/SerreUniformityQuestion.lean#L101-L103) would supply for large $\ell$. Put $X=\operatorname{rad}(\vert D_F\vert\,\ell\,N_E)$ with $N_E$ the conductor norm, and let $U$ be the number of subfields of $\overline{\mathbf Q}$ of degree exactly $dm$ whose discriminant is supported on $X$. Then

$$\ell^{\operatorname{rank}E(F)}\,\bigl\vert\operatorname{Sha}(E/F)[\ell]\bigr\vert=\bigl\vert\operatorname{Sel}_\ell(E/F)\bigr\vert\le1+(\ell-1)\Bigl\lfloor\frac{U}{m}\Bigr\rfloor.$$

The archive's [support clause](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L106) at degree $dm$ bounds $U$ by $C_5(dm,q)X^{1/(q+1)}$ with the [constant](../../statements_only/statements_only/ClassGroupsAndFields.lean#L129) as printed. The earlier internal bound had coefficient 16 at $\ell=2$ (*note* *(private archive)*). Statement and proof are internal. The audit below is independent: the proof was re-derived, the group theory recomputed, and the worked example replayed in PARI/GP.

### 8.2 The proof, step by step

Let $\rho:G_F\to R$ be the action, $K=\ker\rho$, and $c$ a cocycle whose class is a nonzero Selmer class.

1. **$H^1(R,M)=0$ and $M^R=0$.** For odd $\ell$ the element $-I$ is central in $R$; comparing $c(g\cdot(-I))$ with $c((-I)\cdot g)$ gives $2c(g)=(1-g)c(-I)$, so $c$ is a coboundary. For $\ell=2$, $R=S_3$ has a normal subgroup $N$ of order 3 with $M^N=0$ and $H^1(N,M)=0$, and inflation–restriction gives the claim; the note's averaging argument is this sequence written out. $M^R=0$ because $\mathrm{SL}_2(\mathbf F_\ell)$ is transitive on nonzero vectors.
2. **$c(K)=M$.** On $K$ the cocycle is an $R$-equivariant homomorphism. If it vanished, $c$ would be inflated from $R$ and its class would be zero by step 1. Its image is a nonzero $R$-stable subgroup of an irreducible module.
3. **A field of degree exactly $dm$.** The stabilizer $H_c=\{g:c(g)=0\}$ of $0$ under $g\cdot x=c(g)+\rho(g)x$ has index $m$, because the orbit of $0$ contains $c(K)=M$.
4. **Discriminant support.** At a prime $v\nmid\ell$ of good reduction a Selmer class is unramified, and inertia acts trivially on $M$, so coboundaries on inertia are zero and $c$ itself vanishes on every inertia group above $v$. These groups are closed under conjugation, so they lie in the core of $H_c$: the normal closure of the fixed field of $H_c$ is unramified at $v$. Hence the field is unramified over $F$ outside $\ell N_E$ and its discriminant is supported on $X$. This is the argument of the earlier *note* *(private archive)*, and it uses nothing about the image.
5. **Counting.** A class has exactly $m$ cocycle representatives, since a coboundary vanishes only for a vector of $M^R=0$; their stabilizers are the stabilizers of the $m$ points of $M$. If two cocycles $c,c'$ with nonzero classes have the same stabilizer, then $f(c(g))=c'(g)$ is a well-defined bijection of $M$; it is additive because $c$ and $c'$ are surjective homomorphisms on $K$, and $R$-equivariant because $c(gkg^{-1})=\rho(g)c(k)$. A linear map commuting with both elementary unipotent matrices is a scalar, so $c'=\lambda c$. Conversely $\lambda c$ has the zero set of $c$. So the $(\ell-1)m$ cocycles of a line of the Selmer group give exactly $m$ fields, and distinct lines give disjoint sets of fields. The number of lines is at most $\lfloor U/m\rfloor$.

The equality on the left is the Kummer sequence with $E(F)[\ell]=M^R=0$. Every step is correct. The image hypothesis enters in steps 1, 2 and 5 and cannot be dropped: for a unipotent image the first cohomology is nonzero and the counting lemma fails (controls below).

The later register lists the bound as pending three checks: inertia at good primes, the vanishing of the cohomology of the image including characteristic two, and the scalar ambiguity for equal stabilizers (*DS-10* *(private archive)*). They are steps 4, 1 and 5. Its finite models give 12 and 36 stabilizers on three and four lines (*DS-11* *(private archive)*; script replayed, §12), as in §8.3. Its example without the image hypothesis (*DS-12* *(private archive)*) is an errata [row](ACTIVE_ERRATA.md#L68).

**The coefficient at $\ell=2$.** The bound reads $1+\lfloor U/4\rfloor\le1+\tfrac14C_5(4d,q)X^{1/(q+1)}$. The earlier bound summed over the degrees $dj$, $j\le4$, with coefficients $1+3+6+6=16$. So the coefficient on the common upper bound drops from 16 to $1/4$, plus one, as the note says.

### 8.3 Group-theoretic checks

All are in the verifier ([`h1_dim`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2468-L2471), [`affine_model`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2486-L2521), [`run_S7`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2537-L2613), [`controls_S7`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2615-L2625)).

| Check | Result |
|---|---|
| $H^1(R,\mathbf F_\ell^2)=0$ and no fixed vector, for every $\mathrm{SL}_2(\mathbf F_\ell)\le R\le\mathrm{GL}_2(\mathbf F_\ell)$, $\ell=2,3,5,7$ | 10 groups, of orders 6; 48, 24; 480, 240, 120; 2016, 1008, 672, 336 |
| counting lemma in the models $(\mathbf F_\ell^2)^k\rtimes R$: index $\ell^2$, and equal stabilizers exactly for proportional cocycles | 4, 12, 28 subgroups for $\ell=2$, $k=1,2,3$; 9, 9, 36 for $\ell=3$ (two groups with $k=1$, one with $k=2$) |
| the bound is attained in the models | $\ell^k=1+(\ell-1)U/\ell^2$ with $U=\ell^2(\ell^k-1)/(\ell-1)$ |
| control: $H^1$ vanishes for the unipotent subgroup of $\mathrm{SL}_2(\mathbf F_3)$ | rejected: dimension 1 |
| control: the counting lemma holds for a unipotent image, $\ell=3$ | rejected: index and proportionality both fail |
| control: the coefficient was already $1/4$ before | rejected: it was 16 |

So the inequality is sharp as a statement about groups. Any improvement must come from arithmetic: fewer fields, as in the smaller search below, or local conditions.

### 8.4 The worked example: 32, then 4, then 2

The note's test is $E:y^2=x^3-x+1$ over $\mathbf Q$ at $\ell=2$. PARI/GP on the remote host confirms conductor 92 and trivial torsion, and its 2-descent gives rank exactly 1 with no 2-torsion in the Tate–Shafarevich group, so $\vert\operatorname{Sel}_2\vert=2$ ([`GP_SCRIPT`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2629-L2684), [`run_gp`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2686-L2721)). A one-off call outside the verifier agrees: `ell2cover` returns a basis of one 2-covering, $y^2=x^4-8x+4$ (§12).

- **The class.** The cubic has discriminant $-23$, so $R=S_3$. The halves of $P=(0,1)$ have $x$-coordinates the roots of $u^4+2u^2-8u+1$, with $y=(u^3+u-2)/2$; duplication returns $P$ exactly. The quartic is irreducible modulo 5, has polynomial discriminant $-2^{12}\cdot23=-94208$, field discriminant $-2^6\cdot23=-1472$ and Galois group $S_4$. Its field is one of the four conjugate fields of the class of $P$, and its discriminant is supported on $46=\operatorname{rad}(2\cdot92)$, as step 4 predicts. The planted discriminant $-2^{10}\cdot23$ is rejected.
- **The bound.** A complete enumeration by Galois group and discriminant $2^a23^b$, $a\le11$, $b\le3$, finds 60 quartic fields unramified outside $\{2,23\}$, which are $U=127$ subfields of $\overline{\mathbf Q}$. The bound is $1+\lfloor127/4\rfloor=32$.
- **The smaller search.** Restricting to $S_4$ quartics whose cubic resolvent is the field of $x^3-x+1$ leaves 3 fields, so the bound is $1+3=4$. The number 3 is $2^2-1$, where 2 is the dimension of the kernel of the norm on the 2-Selmer group $K(S,2)$ of the cubic field (class number 1, five generators). The smaller search is thus the classical 2-descent bound, stated for fields.
- **The truth** is 2. The remaining factor of 2 is local conditions, which neither count sees.

The example confirms the statement and shows its slack: the support count is 16 times the truth here, the resolvent count twice.

The later register proposes this comparison as a bridge: the norm-kernel square classes of the cubic field outside 2 and 23 against the quartic of $(0,1)$, after local Kummer tests and the real condition (*DS-13* *(private archive)*). The first half is the count above. The kernel has dimension 2; the cubic resolvent of the quartic of $P$, $y^3-2y^2-4y-56$, generates the field of $x^3-x+1$ (one-off check, §12), so that quartic is one of the three fields. The local tests were not run.

### 8.5 Goel's Theorem A, and the degree comparison

**Statement.** [Theorem A][go-thma] of Goel's rank paper bounds $\vert\operatorname{Sel}_\ell(A/K)\vert$ and $\vert\operatorname{Sha}(A/K)[\ell]\vert$ by $C_{\mathrm{Sel}}(d,g,\ell,\varepsilon)\,(\vert\Delta_K\vert\operatorname{rad}N_A)^\varepsilon$ for every abelian variety of dimension $g$ over a field of degree $d$ and every integer $\ell\ge2$, with $M_{\max}=\ell^{4g^2+1}$ and an [explicit constant][go-consts]. Its one deep input is the archive's class-group torsion [clause](../../statements_only/statements_only/ClassGroupsAndFields.lean#L118-L120) in the five-exponential [regime](../../statements_only/statements_only/ClassGroupsAndFields.lean#L131-L133), applied to the field $L=K(A[\ell],\zeta_\ell)$ of degree at most $dM_{\max}$.

**Audit.** The [proof][go-proof] was read in full and each step re-derived. It is correct as a conditional theorem.

1. Selmer classes are unramified outside $S$, the bad places and those above $\ell$: multiplication by $\ell$ is finite étale on the abelian scheme.
2. Inflation–restriction to $L$, with $\vert H^1(\operatorname{Gal}(L/K),A[\ell])\vert\le\ell^{2gM}$; over $L$ the module is $\mu_\ell^{2g}$.
3. The $S$-unit Kummer sequence: units contribute $\ell^{dM+\vert S_L\vert}$, and the $\ell$-torsion of a quotient of the class group is no larger than that of the class group.
4. The [discriminant lemma][go-wild], $\vert\Delta_L\vert\le(\ell M)^{dM}\vert\Delta_K\vert^M\operatorname{rad}(N_A)^{dM}$. It was re-derived here from the bound $v_{\mathfrak P}(\mathfrak D)\le e-1+v_{\mathfrak P}(e)$ for the different. The tame parts give $(\ell\operatorname{rad}N_A)^{dM}$. The wild parts give $\prod_pp^{dM\,v_p(e_p)}\le M^{dM}$, because every ramification index divides $M$; this covers wild ramification at small primes other than $\ell$. The paper's own proof of the lemma was not read.
5. The [absorption][go-primorial] of $\ell^{C\omega(N_A)}$ into $\ell^{CT}\operatorname{rad}(N_A)^{\eta}$, and the exponent bookkeeping with $q_0=\lceil4gdM_{\max}/\varepsilon\rceil$, are right.

**Lean.** On the branch `palomar/v2.01` the [claim map][gv-claims] says the same: the Lean covers supporting algebra (rank divisibility in the Kummer sequence, torsion of quotients, the absorption lemma), names its deep inputs "UNREFEREED", and states that the Selmer and Kummer data and the ramification estimates "require further formalization". The restated inputs were diffed against the archive by reading (Lean 4.35.0, not compiled here). The rank repository's [`ExtendedRH`][gv-inputs-erh] is the archive's [statement](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12), and its [`TorsionEstimate`][gv-inputs-torsion] is the archive's class-group clause with the constant `fiveExponentialsConstant ((d+1)*l) g`. The strong Malle repository restates three archive files as hypotheses; its [field-count hypothesis][gw-prior-a1] agrees with the archive clause by clause in both tower regimes (the index function it calls was not opened), and its [ERH hypothesis][gw-prior-a3] is the archive's statement in set notation. Two field-count hypotheses of the rank repository add the harmless condition $0<d$; otherwise the restated inputs are the archive's clauses. None is proved.

**Comparison.** Both routes are conditional on one archive clause. They differ in generality and in the degree at which the clause is used, which enters the constant through the exponent $7(a+4)^4$ inside five exponentials.

| | Single-degree route (§8.1) | Torsion-field route (Goel) |
|---|---|---|
| Scope | elliptic curves, prime $\ell$, image containing $\mathrm{SL}_2(\mathbf F_\ell)$ | abelian varieties, any integer $\ell\ge2$, no image hypothesis |
| Archive clause | field count with prescribed support | class-group $\ell$-torsion |
| Degree argument of the constant | $d\ell^2$ | $(dM_{\max}+1)\ell$ |
| $\ell=2$, $d=g=1$ | 4, exponent $7\cdot8^4=28{,}672$ | 66, exponent $7\cdot70^4=168{,}070{,}000$ |
| $\ell=3$, $d=g=1$ | 9, exponent $7\cdot13^4=199{,}927$ | 732, exponent $7\cdot736^4=2{,}054{,}041{,}894{,}912$ |
| Second argument for exponent $\varepsilon$ | $q+1\ge1/\varepsilon$ | $q_0=\lceil4gdM_{\max}/\varepsilon\rceil$ |

Where both apply, the single-degree route gives the smaller constant by a wide margin. Goel's is far more general. Neither is an edge of the 41-file graph: no archive file states a Selmer bound.

### 8.6 Turchet's PR #7

The [catalogue][tu] has 26 entries at the pin. [PR #7][t7] is open, with one commit, no review and 13 new entries; the refreshed internal inventory has the same counts (*refresh* *(private archive)*), and the later register counts 21 edges before the PR and 34 with it (*DS-18* *(private archive)*). Each new entry has exactly one parent: seven depend on rational abc, four on qualitative Bombieri–Lang, one on the uniformity entry for curves, and one on a new entry of the same PR.

**Six deductions were re-derived**, with the archive's constants $K_j$ = `tower 3 (12j+90)` where an explicit form exists.

| Entry | Deduction | Explicit form under the archive inequality |
|---|---|---|
| [consecutive powerful][t7-powerful] | $t^2-1,\ 1,\ t^2$ with radical below $t^{3/2}$; and $t-1,\ 1,\ t$ with radical below $t^{5/6}$ | exponent gaps $\frac{j-2}{2(j+1)}$ and $\frac{j-4}{6(j+1)}$, so $t\le K_3^{8}$ and $t\le K_5^{36}$; the index 3 is optimal (the internal *note* *(private archive)* has both) |
| [powerful part][t7-ppc] | $\operatorname{rad}(M)\le M/Q_2(M)^{1/2}$ and Langevin's lower bound for $\operatorname{rad}f(n)$ | none: Langevin's theorem is used as cited |
| [Erdős 137][t7-137] | a powerful product is its own powerful part, at least $n^3$ | none: inherits the previous entry |
| [Erdős 977][t7-977] | $\operatorname{rad}\bigl(n!(n!+1)\bigr)\le4^{n+P}$ with $P$ the largest prime factor of $n!+1$ | $P\ge\dfrac{\log n!-\log K_j}{(1+\varepsilon)\log4}-n$ with $\varepsilon=\frac1{j+1}$, so $P/n\to\infty$ |
| [Pillai][t7-pillai] | common factor at most $c$; $1/p+1/q\le5/6$ | bounded $x^p$, hence finitely many solutions |
| [weak Hall][t7-hall] | $y^2+k=x^3$ after dividing by the common factor | $\vert x^3-y^2\vert\gg x^{1/2-3/(m+2)}$ (also internal) |

**One addition (new here).** For the Brocard–Ramanujan equation the archive inequality at index 1 gives an explicit bound without the cited theorem. From $n!+1=m^2$ and $\operatorname{rad}(n!\,m^2)<4^nm$ one gets $m^2\le K_1(4^nm)^{3/2}$, so $n!<K_1^4\,4096^n$ and $n<2^{2^{102}}$. The verifier checks the primorial bound for $n\le3000$ and the exponent arithmetic. Like every bound of this kind it is a consequence of one archive file.

**Seven entries rest on cited theorems that were not opened**: Büchi, Erdős 373, Erdős 782, Erdős–Ulam, [factorial values of polynomials][t7-factorial], the [polynomial injection][t7-inject] and rational distance sets in general position. The PR's Zenodo and registry artifacts were not opened either.

**The graph.** No new entry joins two archive files, so `K_qual = 21` and `K_exact = 28` do not change. The one near case is the polynomial injection. The entry derives the existence of an injective polynomial $\mathbf Q^2\to\mathbf Q$ from Bombieri–Lang. The archive's [clause](../../statements_only/statements_only/FueterPolyaConjecture.lean#L40) names the map $x^n+3y^n$ for every odd $n$ above an explicit threshold, which gives the entry's conclusion at once and is not reached by it. The catalogue edges whose two ends both shadow archive files (fixed-field abc to rational abc, Bombieri–Lang to the uniform point counts) were on `main` before the PR, are qualitative, and were examined in the earlier internal review (*note* *(private archive)*). The PR adds none. The later register records two facts about the first of these edges that agree with this: the implication holds with an unspecified constant (*DS-01* *(private archive)*), and substituting degree one does not recover the printed rational constant (*DS-02* *(private archive)*; errata [row](ACTIVE_ERRATA.md#L67)). Its bound for three consecutive powerful numbers (*DS-03* *(private archive)*) is the first explicit form in the table above.

### 8.7 Claim table

| # | Claim | Where | Verdict | Note |
|---|---|---|---|---|
| K1 | (internal) $\vert\operatorname{Sel}_\ell\vert\le1+(\ell-1)\lfloor U/\ell^2\rfloor$, with the counting lemma | *note* *(private archive)* | VERIFIED | proof re-derived; six models; sharp for groups |
| K2 | (internal) $H^1(R,E[\ell])=0$ for $\ell=2$ and odd $\ell$ | *note* *(private archive)* | VERIFIED | both arguments re-derived; 10 groups computed |
| K3 | (internal) The field's discriminant is supported on $\operatorname{rad}(\vert D_F\vert\ell N_E)$ | *note* *(private archive)* | VERIFIED | re-derived; confirmed on the example ($-2^6\cdot23$) |
| K4 | (internal) At $\ell=2$ the coefficient is $1/4$, plus one | *note* *(private archive)* | VERIFIED | against $1+3+6+6=16$ before |
| K5 | (internal) The worked example | *note* *(private archive)* | VERIFIED | PARI/GP: 60 fields, $U=127$, bound 32, truth 2 |
| K6 | (internal) The smaller search over resolvents | *note* *(private archive)* | VERIFIED | 3 fields, bound 4; equals the 2-descent bound |
| K7 | Six deductions of PR #7 from abc | [PR head][t7-results] | VERIFIED | re-derived; two use Langevin's theorem as cited |
| K8 | Seven entries of PR #7 resting on cited theorems | [PR head][t7-results] | UNVERIFIED | sources not opened |
| K9 | No entry joins two archive files; `K_qual`, `K_exact` unchanged | [PR head][t7-results] | VERIFIED | 13 front matters and conclusions read |
| K10 | Goel's Theorem A, given the archive's class-group clause | [paper][go-thma] | VERIFIED | every step re-derived; the Lean covers supporting lemmas only |
| K11 | The single-degree route uses a smaller degree than the torsion-field route | [paper][go-mmax] | VERIFIED | 4 against 66 at $\ell=2$; 9 against 732 at $\ell=3$ |

## 9. Scoreboard: ahead, tied or behind

The fourth column gives the position of the source relative to Serious Integers on the question in its row. AHEAD means the source has verified content that we lacked at dispatch. BEHIND means our verified content on the same question goes further. No row concerns a universal anchor; on those every source and we stand at zero.

| Source and pin | Its strongest verified content | Ours on the same question | Source against Serious Integers | What transfers |
|---|---|---|---|---|
| [cghart][cg] `806f535`, orbit lemma | a compiled proof that orbits are subvarieties, and the two-premise reduction, on Lean 4.36 | the same proof on paper (Frontier 13) and a three-premise consumer (Wave 8) | **AHEAD in Lean at dispatch; TIED after this lane** | the port, under `ModelHeights` alone (§2.3) |
| [cghart][cg], mixed half | closed sets equal their hull; Part E3; the endpoint as one declaration | the closed-hull clause compiled here; a receiver with the same limits; the endpoint as three compiled lemmas | **TIED**; Part E3 and the single endpoint declaration add nothing that we lack | the closed-hull clause (§2.5) |
| [cghart][cg], abelian ERH file | ERH for abelian fields from Dirichlet GRH, compiled and conditional | no counterpart; a proof here that the structure exists for abelian fields only | **AHEAD**, on a statement that cannot reach the anchor | one kill criterion (§2.6) |
| [Olivier][ol] `b97ae5f` | 11,001 certified sequences and a sound checker | an independent check of every record; the family beyond single primes; its exact zero class; the composite rule and its limits | **BEHIND** | his certificate format as a test bed (§3) |
| [`rnml`][rn] `672e58b` | CM1 to CM4, LR1 and LR2 | the identities; the pair kernel and the $-167$ pair; the scan, the cancellation and the calibration | **TIED** on the identities; **BEHIND** on the analysis | the benchmark, as a kill test (§4.2) |
| [`mccaffrey-jonathan`][mw] `7f15a48`, `c06a6fd` | ES1 in Lean; the Milnor–Wood note; the count (∗) tested on 36,028 pairs | B34, kernel-checked; (∗) proved with its exact defect | **TIED** on ES1; **BEHIND** on (∗) | the constants $1$, $1/2$ and $g/2$ as a test (§4.5) |
| [`smaiti1`][sm] `7993b45` | nothing of its own | nothing to set against it | **NOTHING TO COMPARE** | nothing |
| [Grogan][gr] `19f067d` | compiled elementary inequalities, with an honest scope | the elimination to an existence condition; the sharp constant | **BEHIND** | three tests and no mechanism (§5.6) |
| [Ruach-Tov][rt] `79ca337` | seven files of correct instances | the index lemma with two guards; 35 inputs that pass the suite | **BEHIND** | the list of repairs; nothing as a guard (§6.3) |
| [Brasca][br] `cf33598` | five compiled implications from the archive to Formal Conjectures | no such comparison | **AHEAD**, downstream of the archive only | the binder table; no graph edge (§7.2) |
| [abcBeale][ab] `4c0c7f5` | the search at 24,000; the two-cube descent; a Lean reduction | the search at 100,000 by two programs; the descent verified by hand | **BEHIND** on the cutoff; **AHEAD** on the descent and its Lean | the descent, as a remark (§7.6) |
| [Turchet][tu], PR #7 `86592b9` | 13 pending consequences | explicit constants for three of them; an explicit Brocard bound | **TIED**: no edge between archive files | nothing for the graph (§8.6) |
| Goel, [ranks][gv] `446d5cf` and [Malle][gw] `455fe04` | Theorem A, general and conditional; supporting Lean | the single-degree bound, under a large-image hypothesis | **AHEAD** in generality; **BEHIND** in degree where both apply | the comparison 4 against 66 (§8.5) |

**Reading.** Five items were ahead of us at dispatch: cghart's orbit lemma in Lean, cghart's abelian ERH reduction, Brasca's comparisons, the two-cube descent of abcBeale with its Lean reduction, and the generality of Goel's Theorem A. The first is closed by the port. None of the other four bears on an anchor or on the 41-file graph. Four items are tied, seven are behind, and one fork has nothing of its own.

**Real improvements supplied from outside.** Two. The orbit lemma is imported. The two-cube descent is a correct argument that we did not have; it is verified here and it changes nothing in the graph. Everything else in these sources is either already ours, downstream of single archive files, or without arithmetic content.

## 10. Gate C verdict: 0/6

**Gate C: 0/6, delta none.**

1. No audited source claims a universal anchor, and none proves, refutes or reduces one.
2. The Lean module proves structural clauses and conditional consumers. Neither conjunct of `ZilberPinkConjecture.Statement` is proved, and the heights statement stays a hypothesis wherever it is used.
3. The 41 archive files are untouched. The module imports two of them unmodified, and Brasca's 41 copies are byte-identical to ours.
4. No new implication joins two archive files. Brasca's five arrows leave the archive. Every entry of PR #7 and the Beal bound are consequences of one file each. So `K_qual = 21` and `K_exact = 28` stand ([ledger](../../STRENGTH_LEDGER.md#L94)).
5. No archive constant is tightened. The single-degree bound lowers the degree at which the class-group clause is used, from 66 to 4 at $\ell=2$, under a large-image hypothesis. That is a constant of a downstream consequence.

**Research leverage: MEDIUM.** The audit changes what several inputs may be used for: two guards on the November criterion, one refuted fixture description, one target calibrated as a dead end. It adds one Lean import that takes the pure consumer from three premises to two. No problem class changes, which is why the rating is not higher.

## 11. Dual list in five buckets

List B is Bucket 1. List A is Buckets 2 and 4. Tags read `[logical type | verification status | scope]`, as in the schema. The status `kernel_verified` marks a compiled Lean statement. `independent_audit` marks a claim of a source, or of our earlier review, that this audit re-derived or recomputed. `unchecked` marks a proof that is new here and has had no second reader. Section numbers point to the statement, its proof and its numbers; pins are in the header table.

### List B · Bucket 1: LOAD-BEARING PROVED

Compiled under Lean 4.34.1 with the pinned Mathlib (log in §2.4):

- **B-1.** `[implication | kernel_verified | universal]` `ModelHeights` implies that every orbit of an arithmetic group on a pure Hermitian domain is a `Subvariety`, the first clause of `PureShimura.WellDefined`: [`pure_orbit_subvariety_of_modelHeights`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L974-L992). Its core, [`orbit_subvariety_of_separating_model`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L832-L970), has no heights hypothesis. Source: cghart `806f535`.
- **B-2.** `[implication | kernel_verified | universal]` `ZilberPinkHeights.Statement` and two premises, that special sets are subvarieties and that the chain dimension is attained, imply the pure conjunct of the conjecture file: [`pure_zilberPink_of_two_clauses`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1008-L1019). Wave 8 needed three premises. The proof uses the first conjunct of the heights statement only, and [`pure_wellDefined_of_two_clauses`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L995-L1003) gives `WellDefined` from `ModelHeights` and the same two premises.
- **B-3.** `[theorem | kernel_verified | universal]` On a mixed Hermitian domain every closed set equals its hull, with no hypothesis: [`mixedShimura_hull_eq_self_of_closed`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1773-L1879). `[implication | kernel_verified | universal]` The mixed conjunct follows from its six other clauses: [`mixed_zilberPink_of_six_clauses`](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L1899-L1949).
- **B-4.** `[equivalence | kernel_verified | universal]` The predicate `ledgerBalances` of the second Ruach-Tov fixture (`79ca337`) holds exactly when two products are nonzero. The theorem compiles beside the seven fixture files, in one file with 35 adversarial inputs that the suite accepts (§6.3). It was compiled once; the toolkit's separate replay was not run on it. The vacuity was first found by the internal audit `974e3c9`; the equivalence is its exact form.

Claims of the sources and of our earlier review, re-derived or recomputed here:

- **B-5.** `[theorem | independent_audit | class]` (internal, `48342cf`) The saturated-image lemma $d\le\operatorname{length}_R(S/T(Z))\le dh$, and for $d=1$ the first-order test in its one direction. Recomputed in 19,560 cases at 3, 5, 7; 6,520 at 2; 1,400 of size 3; 7,500 over three ramified rings, two of them wild (§6.1).
- **B-6.** `[theorem | independent_audit | class]` (internal) For $E/F$ whose image on $E[\ell]$ contains $\mathrm{SL}_2(\mathbf F_\ell)$: $\vert\operatorname{Sel}_\ell(E/F)\vert\le1+(\ell-1)\lfloor U/\ell^2\rfloor$, with the coefficient $1/4$ plus one at $\ell=2$, the vanishing of $H^1(R,E[\ell])$ for $\ell=2$ and for odd $\ell$, and the discriminant supported on $\operatorname{rad}(\vert D_F\vert\ell N_E)$. Sharp in the group models. On $y^2=x^3-x+1$ at $\ell=2$: 60 fields, $U=127$, bound 32, resolvent count 4, truth 2 (§8.1 to §8.4).
- **B-7.** `[implication | independent_audit | class]` Goel's Theorem A follows from the archive's class-group clause; every step was re-derived and the discriminant lemma re-proved. Where both routes apply it uses the clause at degree 66 for $\ell=2$ and 732 for $\ell=3$, against 4 and 9 (§8.5).
- **B-8.** `[theorem | independent_audit | finite_test]` The Beal search finds no primitive equality in 151 regions at cutoff 24,000 (5,956,975,368 base pairs, 82 equalities) and in 180 regions at 100,000 (132,338,085,255 base pairs, 130 equalities). An independent engine and, at 100,000, the upstream program agree. Bounds stay within 105 bits, and within 126 bits up to cutoff 991,974 (§7.5). Source: abcBeale `4c0c7f5`.
- **B-9.** `[implication | independent_audit | universal]` The archive inequality at index 11 gives $C^z\le\bigl(2^{2^{2^{222}}}\bigr)^{144}$ for every primitive Beal solution (§7.3). `[implication | independent_audit | class]` A primitive $u^3+v^3=w^n$ with $\vert u\vert,\vert v\vert\ge2$ gives a coprime triple of quality above $4n/(2n+9)$ (§7.6). Both re-derived by hand; the repository's Lean was read, not compiled.
- **B-10.** `[implication | kernel_verified | universal]` Brasca's five comparison files (`cf33598`) build on his toolchain, Lean 4.33.1, with 9,041 jobs and exit 0, over statement files byte-identical to the archive in 41 of 41 cases. Each implication goes from an archive statement to a Formal Conjectures statement; one of them reaches the negation of a question, and the one for Serre uniformity carries a CM classification hypothesis (§7.1, §7.2).
- **B-11.** `[theorem | independent_audit | class]` Olivier's checker (`b97ae5f`) is sound for all integer indices; forged certificates are rejected (§3.1). `[counterexample | independent_audit | class]` (internal) The family $u_n=(b^n+1)(b^{2n}-b)$, $b$ even, defeats every single admissible prime, and the modulus $(b+1)(b^2+1)$ certifies it (§3.2, §3.3).
- **B-12.** `[counterexample | independent_audit | instance]` (lab, `0b30c36`) The order-6 sequence has $u_0=0$, is positive for $1\le m\le392$ and negative at 393 (§3.5).
- **B-13.** `[theorem | independent_audit | class]` The identities CM1 to CM3 and LR1, LR2 of `rnml` (`672e58b`) and its numerical record (§4.2, §4.3). `[counterexample | independent_audit | instance]` (internal) At $D=167$ the orbit has $\lambda_2=2.914573474246$ and the signed pair has kernel value $-6.368422\times10^{-5}$.
- **B-14.** `[implication | independent_audit | class]` Six deductions of PR #7 (`86592b9`) from rational abc, with explicit forms under the archive inequality where one exists (§8.6).
- **B-15.** `[theorem | independent_audit | universal]` Grogan's determinant inequality and his sandwich, as inequalities (`19f067d`; §5.1, §5.2).

New here; the proofs are in the sections named and have had no second reader:

- **B-16.** `[theorem | unchecked | universal]` A factorization of $\zeta_F$ into $\zeta$ and finitely many Dirichlet $L$-functions forces $F\subseteq\mathbf Q(\zeta_N)$. `[counterexample | unchecked | instance]` The quintic $x^5+20x+16$ has group $A_5$, and for every $N\le2000$ a prime $p\equiv1\pmod N$ at which it does not split completely (§2.6).
- **B-17.** `[theorem | unchecked | class]` For odd $p\nmid b$ the zeros of $u_n$ modulo $p^e$ form exactly one residue class modulo the order of $b$. Consequences: a closed-form decision for every odd modulus, equal to brute force on 1,235 pairs; the least certifying moduli 15, 85, 91, 119, 35 for $b=2,4,6,10,12$; and the modulus $p^{v_p(b)+1}$ at a bad prime, which certifies $n\ge0$ (§3.2, §3.3). A later internal screen applies moduli of that kind to the whole corpus (§3.3).
- **B-18.** `[theorem | unchecked | instance]` Two limits of composite moduli: $(b^n+1)(b^{n+1}-1)$ has a zero residue modulo every modulus coprime to $b$, and $F_{n+2}$ has one modulo every modulus (§3.4).
- **B-19.** `[theorem | unchecked | class]` On a CM orbit $\lambda_2(P)=\mathbb E(2a+b)-(\mathbb E\,a)^2$: the terms of weight $y^2$ cancel and weight $y\log y$ remains (§4.2).
- **B-20.** `[theorem | unchecked | universal]` $\#S(f)\ge2d+3-m$ for rational $f$ over $\mathbf C$, with the exact defect $R+n_1-J$ and the equality family $t/(1-t^d)$ (§4.5). The proof uses two textbook theorems of one-variable dynamics. Checked on 2,512 and 6,692 maps; also a case of MW2 on the parent's `main`.
- **B-21.** `[theorem | unchecked | universal]` The slack of Grogan's sandwich is $t_S+2t_D+t_H$. The sandwich holds with $2\log D_N$ in place of $2\log N!$, where $D_N=1,2,4,16,48,160$ is the largest determinant of a sign matrix, and $N!$ is attained for no $N\ge3$ (§5.2, §5.3).
- **B-22.** `[theorem | unchecked | class]` Two refinements of the index lemma: the first-order map has rank $\rho$, and $\operatorname{length}=\sum_j(\dim N_j-(n-r))$ (§6.1). `[counterexample | unchecked | class]` The matrices with rows $(n_1\ell,1)$ and $(0,n_2\ell)$ have length $dh$ with $h=2+v_\ell(n_1n_2)$, above the specialized bound exactly when $\ell\mid n_1n_2$ (§6.2).
- **B-23.** `[implication | unchecked | instance]` Under the archive inequality at index 1, $n!+1=m^2$ forces $n<2^{2^{102}}$ (§8.6).

Mutation outcomes: 35 planted false claims, at least three per target section, all rejected (§12).

### List A · Bucket 2: CONDITIONAL / PARTIAL / NUMERIC

Each entry names what is missing and the smallest step that would promote it.

- **A-1. The pure consumer.** Two premises stand between the heights statement and the pure conjunct: every `Special` set is a `Subvariety`, and `complexDimension` is the greatest chain length. Neither was attempted. Gate: a proof of either one. A form of the consumer with the hypothesis `ModelHeights` in place of the heights statement is a restatement of a few lines and waits for a fresh staging (§2.5).
- **A-2. The mixed consumer.** Six premises remain, four structural and two of finiteness. The source's endpoint (C8) is reproduced as a composition of three compiled lemmas that was not compiled as one declaration. Gate: one theorem composing them, on a fresh toolchain staging. The later internal paper deduction of three of the premises is unaudited (§2.5).
- **A-3. cghart's Part E3 (C7) and abelian ERH file (C10).** Part E3 was read and not ported. The ERH reduction is conditional on its premise `DirichletGRH`. Neither was compiled here. Gate: a build on the source's toolchain, Lean 4.36.
- **A-4. The calibration of §4.2.** `[implication | unchecked | class]` A real zero $\beta>1-c/\log D$ of $L(s,\chi_{-D})$ forces $\lambda_2(P_D)<0$. Three classical inputs were used from memory with unnamed constants: at most one zero in the region, the local zero count $O(1+r\log D)$, and the vertical density. No numerical test exists, since no such zero is known. Gate: a reader checks the dyadic sum against a reference. Until then the dead-end verdict on uniform positivity is a calibrated judgment and not a theorem.
- **A-5. The CM scan.** $\lambda_2(P_D)>0$ for all 1,825 fundamental $D\le6000$. This is finite evidence. By A-4 a uniform proof should not be sought without arithmetic input of that strength.
- **A-6. Olivier's corpus (O1).** His checker was run on 121 of the 11,001 records; the full count rests on the earlier internal check and on the later register's replay (*FM-10* *(private archive)*). Gate: run every record through his checker.
- **A-7. Skolem's conjecture (O3).** Whether a certifying modulus exists for every simple recurrence without an integer zero is open; this is cited from memory.
- **A-8. The Milnor–Wood inputs (F11 to F13).** K7 is coherent given cited results that were not opened; only the weaker bound $2q-1+s$ was re-derived. K6 was not re-derived here. ES3 rests on a preprint that was not opened. MW1 and MW2 on the parent's `main` rest on two papers that were not opened.
- **A-9. Grogan (G5).** Killed constructions 2 to 4 and the probes were read and not replayed; his build was not replayed.
- **A-10. Beal (P4, P9, P11).** "No primitive solution below the cutoff" holds given seven published classifications, of which the one for two cubes was opened; the search uses that one for $k\le103$ only. The Eisenstein descent and its corollary rest on Kraus's theorem, seen in quotation, and on the full range $10^9$. The count "21 of 241" was not checked. The upstream program was run at 100,000 only, with its input cap lifted, and the repository's Lean was not compiled.
- **A-11. PR #7 (K8).** Seven entries rest on cited theorems that were not opened. All 13 entries are pending review upstream.
- **A-12. Goel.** The paper's own proof of its discriminant lemma was not read; the lemma was re-proved. The Lean of both repositories was read and not compiled, and `permIndex` was not opened.
- **A-13. Custody of the Lean log.** The module was verified before the remote host was replaced. The toolchain staging no longer exists; the file's digest is unchanged. Gate: one `verify-all` on a fresh staging.

### Bucket 3: HUNCHES & UNEXPLORED BRIDGES

- **HUNCH H-1, the CM orbits as a detector.** If uniform positivity of $\lambda_2$ on CM orbits excludes exceptional zeros, the orbits can test mechanisms: run a proposed positivity argument on $P_D$, and if it succeeds without arithmetic input, the step that fails for a hypothetical exceptional character locates the missing input. By identity (2) of §4.2 the inequality reads $\mathbb E(2a+b)\ge\lambda_1(\zeta_K)^2$, a second-order average over the orbit against the square of a quantity that contains $L'/L(1,\chi_{-D})$. That is the shape in which exceptional zeros are classically visible. Not pursued. The later register has a neighbouring bridge on the same orbits (*RV-24* *(private archive)*).
- **HUNCH H-2, fractional zeros.** In the order-4 family the obstruction at every prime is one and the same $p$-adic zero, at the rational index $n=1/2$. The non-simple example $(2n+1)(3n+1)$ of §3.4, which no modulus certifies, also vanishes at rational indices that are not integers. The guess is that this is the only mechanism: a simple recurrence without integer zeros defeats every single prime exactly when its interpolation vanishes at one rational non-integer index for all primes, and a composite modulus then succeeds exactly when two primes disagree about the residue class of that index. Tested on this family only.
- **HUNCH H-3, a resolvent-restricted count.** In the worked example the slack of the single-degree bound, a factor 16, is the price of forgetting the resolvent: counting only quartic fields whose cubic resolvent is the 2-torsion field gives the classical descent bound. A version of the bound with $U$ replaced by the number of fields of degree $dm$ whose Galois closure contains $F(E[\ell])$ keeps the degree and counts far fewer fields. Whether the archive's support clause bounds that restricted count any better was not examined. The later register proposes the matching test on the same curve (*DS-13* *(private archive)*); §8.4 has its first half.
- **HALF-PROOF H-4, two proofs of one count.** The five-point count has a dynamical proof here, in which each parabolic basin pays with a critical point or a marked point, and a topological proof on the parent's side, through the action on the circle at infinity. In the equality family $t/(1-t^d)$ every petal holds exactly one critical point. A dictionary between the two proofs would say what the defect $R+n_1-J$ is on the Milnor–Wood side. No such dictionary was built.

### List A · Bucket 4: FAILED / REFUTED / NEGATIVE REGISTER

- **R-1. REFUTED (Ruach-Tov `79ca337`, U7).** "`ledgerBalances` is the product formula." The predicate is equivalent to the non-vanishing of two products; it reads no valuation, sign or primality. Scope: the predicate as defined in the second fixture. The instances that the file states are true. First recorded by the internal audit `974e3c9`; compiled here. A later errata [row](ACTIVE_ERRATA.md#L65) records one malformed input.
- **R-2. BARRIER (U6, U8).** The fixture ladder as a filter "needing no trust". 35 adversarial inputs pass: composite moduli, a wrong valuation, a constant triple; `v2` is wrong above 64 halvings and `isSmooth23` above 40 factors, the latter already in `974e3c9`. Scope: the suite as an acceptance test for a candidate formalism, not its stated instances.
- **R-3. REFUTED IN SCOPE (internal, `48342cf`, U4).** The specialized bound $\operatorname{length}\le d\,v_R(\ell)\vert J\vert$. The matrix with rows $(2,1)$ and $(0,4)$ at $\ell=2$ has Smith exponents 0 and 3. Scope: primes where some shift $n\in J$ or the index $e$ has positive valuation, which includes every small and wild prime. Under the source's hypothesis $10H+2\le\ell$ the bound stands.
- **R-4. REFUTED READING (internal, U3).** "A zero first-order class on one kernel vector shows length at least two." For $\operatorname{diag}(5,0)$ at 5 the vector $e_2$ gives the zero class and the length is one. Scope: a single vector when $T$ is not injective. The rank of the first-order map decides.
- **R-5. BARRIER (O3, O4).** No single admissible prime certifies the order-4 family at any precision. "Another prime concludes" is false when the sequence has a zero at a negative index (§3.4, case 1). No modulus at all certifies $F_{n+2}\ne0$ on $n\ge0$. Scope: modular certificates. Archimedean methods are not affected. The errata ledger now has rows for the first statement and for two neighbouring ones, the non-simple example and the omitted initial segment ([rows](ACTIVE_ERRATA.md#L61-L63)).
- **R-6. REFUTED (F6; already in the internal record).** Conditional positivity of the $\lambda_2$ pair kernel: the value is $-6.368422\times10^{-5}$ at $-167$. It is now an errata [row](ACTIVE_ERRATA.md#L66). Likewise "a non-negative mean of $l_2$ explains orbit positivity": $\mathbb E\,l_2<0$ from $D=283$ on, for 1,699 of the 1,825 discriminants up to 6000.
- **R-7. BARRIER (C10).** A Dirichlet factorization of $\zeta_F$ for a nonabelian $F$ is impossible for any moduli and characters. Scope: the structure `DirichletFactorization` of cghart's file. Factorizations into Artin $L$-functions are not affected.
- **R-8. BARRIER (G2, G7).** Grogan's sandwich as a source of input. It is the slope comparison, one determinant bound and a definition, and its two "ingredients" are the bound restated. Its constant $2\log N!$ is attained for no $N\ge3$.
- **R-9. REFUTED strengthenings (§4.5).** $\#S\ge2d+4-m$ fails on $t^3$. The lemma $R\ge J$ without the term $n_1$ fails on 6 of 264 maps. The count itself fails in characteristic $p$, on $f=t^p$.
- **R-10. WITHDRAWN (this audit).** The suspicion that the range $10^9$ for two cubes was misattributed. The cited theorem states that range (§7.4). It should not be raised again.

Proposed changes to the errata ledger. They are not applied: this lane may not edit tracked files. The first and the third are new rows. The second amends the active row `RV-15`, which a later commit added for one malformed input of the same fixture.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `48342cf` (`november/UPDATE.md`, L24–L28) | Bad-prime index read from the specialization $h=v_R(\ell)\vert J\vert$; first-order test read on one kernel vector | **GUARD (refuted at primes dividing a shift or the index)** | Use $h=\vert J\vert(v_R(\ell)+v_R(e))+\sum_{n\in J}v_R(n)$. Decide length one by the rank of the first-order map on a kernel basis, or by $\dim N_2$. Least failure: rows $(2,1)$, $(0,4)$ at 2, Smith exponents 0 and 3. The lemma $d\le\operatorname{length}\le dh$ stands at every prime, including 2 and wildly ramified rings. | this report (`§6.2`) |
| `79ca337` (Ruach-Tov fixtures, external); amends row `RV-15` | T2 `ledgerBalances` as "the product formula"; the ladder as a guard that needs no trust | **REFUTED / BARRIER** | `ledgerBalances x ↔ expand x.num ≠ 0 ∧ expand x.den ≠ 0`, compiled. 35 adversarial inputs pass. Do not use the suite as an acceptance test before the five repairs of §6.3. | `974e3c9` (`§3.1`); this report (`§6.3`) |
| `48342cf` (`lead/FORKS.md`, L11–L34) | Uniform $\lambda_2(P_D)\ge0$, or "the variance dominates the negative mean", as a lemma to aim for | **BARRIER (Bucket 2 until audited)** | At least as hard as excluding Landau–Siegel zeros with an effective constant. Use the CM orbits as a kill test for positivity mechanisms and not as a target. Row `RV-22` refutes the pair criterion and leaves the orbit average open; this row concerns that average. | this report (`§4.2`) |

### Bucket 5: DO-NOT-REDO & KILL CRITERIA

Settled, with one reason each:

- Porting cghart's Parts A to F: done and compiled. Part E3 adds only the size parameter.
- Auditing `smaiti1`, and PRs #15 and #16 of the parent: the first is an ancestor of the parent, the others were audited in Wave 6.
- Rerunning the Beal search below 100,000: two independent programs agree.
- Re-deriving the single-degree Selmer bound or its group theory: both are settled and sharp for groups.
- Reducing Grogan's sandwich again: it is one determinant bound and the product formula.
- Looking for a single-prime certificate for the order-4 family, or for any modulus for $F_{n+2}$: neither exists.
- Aiming at uniform positivity of $\lambda_2$ on CM orbits as a lemma: see A-4.
- Repeating the November AST audit, or re-checking the fixtures' stated instances: both are correct as far as they go.

Kill criteria for the next round:

- IF a bad-prime index is read from $v_R(\ell)\vert J\vert$ at a prime dividing a shift or the index, THEN reject it and recompute $h$ from the constant term.
- IF a first-order test returns zero on one vector and $T$ is not injective, THEN draw no conclusion and compute the rank of the map.
- IF a positivity argument for $\lambda_2(P_D)$ uses no input that excludes exceptional zeros, THEN it has an error; find the step that fails for a hypothetical exceptional character.
- IF a factorization of $\zeta_F$ into Dirichlet $L$-functions is assumed for a nonabelian $F$, THEN stop.
- IF a modular certificate is offered for a problem on $n\ge0$ and the sequence has a zero at a negative index, THEN accept only a modulus divisible by a prime that divides the last coefficient, and check the initial segment exactly.
- IF the Beal cutoff is raised beyond 991,974, THEN widen the integers first: the 128-bit engine overflows.
- IF a consumer cites `ZilberPinkHeights.Statement` for the pure clauses, THEN weaken its hypothesis to `ModelHeights`: the orbit clause, the least hull and the finiteness clauses of the pure consumer use the first conjunct only.
- IF the fixture suite is proposed as an acceptance test, THEN require the five repairs of §6.3 first.
- IF a short-column proposal does not bound $E$, $\log d$ and $\sum_jw_j$ together, THEN it restates the slope comparison and the determinant bound.
- IF the single-degree Selmer bound is used when the image does not contain $\mathrm{SL}_2(\mathbf F_\ell)$, THEN stop: for a unipotent image both the vanishing of $H^1$ and the counting lemma fail.

## 12. Verifier and run receipts

**The verifier** is one Python file. By default it uses the standard library only. Its options add PARI/GP cross-checks (`--gp`), a compiled exhaustive Beal search from embedded C++ source (`--beal-engine K`), a replay through Olivier's own checker (`--olivier-repo`), larger ranges (`--full`) and the planted controls (`--selftest`). A full self-test fails if fewer than 16 controls are rejected or if any control is accepted ([`main`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L3020-L3078)).

All runs were on the remote Linux host (x86-64, Python 3.12.3, g++ 13.3.0, PARI/GP 2.15.4), at reduced priority and with two threads.

| Run | Options | Checks passed | Checks failed | Controls rejected | Controls accepted |
|---|---|---:|---:|---:|---:|
| default | none | 74 | 0 | not run | not run |
| final self-test | `--selftest --gp PATH --beal-engine 24000 --olivier-repo DIR` | 86 | 0 | 35 | 0 |
| larger ranges | `--full --selftest` | 74 | 0 | 35 | 0 |
| Beal at the internal cutoff | `--section S6 --beal-engine 100000` | 14 | 0 | not run | not run |
| final self-test, repeated after the host replacement | as above | 86 | 0 | 35 | 0 |

| Section | Target | Checks | Controls | Entry points |
|---|---|---:|---:|---|
| S1 | cghart: Euler factors and the $A_5$ obstruction | 7 | 3 | [`run_S1`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L352-L410), [`controls_S1`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L412-L422) |
| S2 | Olivier: the order-4 family, composite moduli, the order-6 witness | 10 | 5 | [`run_S2`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L549-L669), [`controls_S2`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L671-L686) |
| S3 | the forks: CM orbits, the five-point count, ES1 constants | 14 | 6 | [`run_S3`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1075-L1177), [`controls_S3`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1179-L1202) |
| S4 | Grogan: the sandwich and its determinant bound | 9 | 4 | [`run_S4`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1290-L1384), [`controls_S4`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1386-L1403) |
| S5 | Ruach-Tov: the index lemma, the guards, the fixtures | 14 | 7 | [`run_S5`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1718-L1880), [`controls_S5`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L1882-L1897) |
| S6 | Brasca's binders; the Beal regions, exclusions and equalities | 13, and 1 with the engine | 6 | [`run_S6`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2227-L2336), [`controls_S6`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2361-L2383) |
| S7 | the Selmer bound; the arithmetic of PR #7 | 7 | 4 | [`run_S7`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2537-L2613), [`controls_S7`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2615-L2625) |
| GP | PARI/GP cross-checks (optional) | 6 | none | [`run_gp`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2686-L2721) |
| OL | replay through Olivier's checker (optional) | 5 | none | [`run_olivier`](../checks/fable52_bedrock_w20_ext_p2p3_closure_check.py#L2882-L2909) |
| | **all sections** | **86** | **35** | |

Every control states a false claim close to a true one, and the verifier must reject it. Examples: the imprimitive characters modulo 12 give the Euler factor at 3; modulus 5 alone repairs the family at $b=2$; the pair kernel is conditionally positive at $-167$; $N!\le N^{N/2}$; the specialized index bound holds at $\ell=2$; the fixture's `v2` is correct at $2^{65}$; no exclusion is needed for $s\le71/105$; the $(3,5,7)$ bound fits in 126 bits at cutoff $10^6$; $H^1$ vanishes for a unipotent image.

**Runs outside the verifier**, all on the same host:

| Run | Result |
|---|---|
| Lean toolkit, `verify-all` on the Wave 20 module and its Wave 8 import | 2 modules, 2 passed (§2.4) |
| the seven Ruach-Tov fixture files, unchanged, under Lean 4.34.1 | exit 0, no output |
| the adversarial fixture file | exit 0, two notices about an exponentiation threshold |
| Brasca's repository on Lean 4.33.1 | cache of 8,690 files; "Build completed successfully (9041 jobs)"; exit 0 |
| Brasca's `Statements/` against the archive, file by file | 41 identical, 0 different |
| the embedded Beal engine | 19 s at cutoff 24,000; 618 s at 100,000 |
| the upstream Beal program at 100,000, input cap raised | exit 0 after 2,012 s; 180 regions, 132,338,085,255 pairs, 130 equalities, 0 primitive |
| the fork's Milnor–Wood script | 36,028 pairs, 0 counterexamples |
| PARI/GP `ell2cover` on $y^2=x^3-x+1$ | a basis of one 2-covering, $y^2=x^4-8x+4$ |
| PARI/GP on the cubic resolvent $y^3-2y^2-4y-56$ of $u^4+2u^2-8u+1$ | irreducible, field discriminant $-23$, isomorphic to the field of $x^3-x+1$ |
| the three check scripts of the later internal register (`388f9bc`), unchanged; the first against the pinned Skolem corpus | exit 0 for all three; 3,068 records certified by invertible moduli and 5,807 by all four, 487 false certificates when the initial segment is dropped, 12 records that need all four moduli; 588 pair cases with 504 rejections; 12 and 36 stabilizers |
| Goel's three restated prior files against the archive files of the same names | none identical; restatements as hypotheses (§8.5) |

**Compute discipline.** Every clone, build, compile and search ran on the remote host. Nothing heavy ran locally and no local Lean build directory was touched. No secret or key material was copied to the host.

## 13. Attribution and disclosures

**What is new here, by target.** Everything else in this report re-checks a source or our earlier review.

1. cghart: the compiled port, which Wave 15r had asked for; the weaker hypothesis stated in Lean (the observation itself is in the internal plan); the six-premise mixed consumer; the proof that a Dirichlet factorization forces an abelian field, with its $A_5$ certificate.
2. Olivier: the exact zero class; the closed-form decision and its check against brute force; the least moduli; the bad-prime modulus for the one-sided problem (a later register screens the corpus with such moduli); the two limiting sequences; the comparison with the order-6 witness.
3. The forks: the scan to 6000; the cancellation of the $y^2$ terms; the calibration against exceptional zeros; the proof of the five-point count with its exact defect and equality family; the remark that MW2 implies it.
4. Grogan: the slack identity; the sharp constant $D_N$; the reduction table of §5.4.
5. Ruach-Tov: the batteries at 2, in size 3 and over ramified rings; the scope remark; the two refinements; the two guards; the Lean compile of the seven files; the 35 adversarial inputs; the compiled equivalence for the second fixture, whose vacuity an earlier internal audit had found.
6. Brasca and abcBeale: the byte comparison and the build replay; the binder table with its remarks on reverse implications; an independent engine at both cutoffs; the overflow headroom; the reading of the transcribed inequality; two primary sources opened; the two-cube descent verified.
7. Turchet, Goel and the Selmer bound: an independent derivation of the bound and its group models; the identification of the smaller search with the classical descent bound; the audit of Theorem A and the degree comparison; the explicit Brocard bound.

**Sources.** cghart's file carries the MIT licence, which the module's header reproduces together with the provenance of every part ([L6–L89](../lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean#L6-L89)). Olivier's checker is imported only by the optional replay. The fixtures' definitions are transcribed in the verifier and tested against the fixtures' own Lean evaluations. The Beal engine is independent code. Two primary sources were opened (§7.4); two wrong arXiv identifiers were tried first and discarded. Bauer's theorem, Chebotarev's theorem, Strassmann's theorem, Hadamard's inequality, the flower theorem, Fatou's theorem on critical points and Landau's theorem on exceptional zeros are used as standard results, from memory; the theorem number in Milnor's book is from memory as well.

**Not done.** These limits are also in Bucket 2.

- The builds of cghart, Grogan and abcBeale (Lean 4.36) and of Goel (Lean 4.35.0) were not replayed. The fork's Lean file for PR #15 was not recompiled here.
- Part E3 of cghart's file was not ported. The mixed endpoint was not compiled as one declaration.
- Olivier's checker was run on 121 of 11,001 records.
- The preprint behind ES3, the two papers behind MW1 and MW2, the cited results behind K6 and K7, Grogan's probes and killed constructions 2 to 4, the seven cited theorems of PR #7 with its external artifacts, the Beal classifications other than the one for two cubes, and the paper's own proof of Goel's discriminant lemma were not opened or not replayed.
- The upstream Beal program was run at 100,000 only, with one line changed, and not at its own cutoff.
- The verifier's check named for Erdős 52 is exponent bookkeeping only. Row B3 rests on the compiled bridge and on the reading of its binders.
- The option `--olivier-repo` imports and runs code from the audited repository. It should be used on a scratch machine only, as it was here.

**The remote host was replaced during the audit.** Its storage volume and paths were kept. The verifier was run again afterwards, with the same counts. The Lean toolchain had been staged in memory and was lost, so the module was not verified again after the move; its digest is the one in the log of §2.4.

**One refused command.** A history-changing git command, meant to export a pinned tree in the remote scratch, was refused by a guard that asks for explicit approval of such operations. It was not retried and not worked around. A read-only archive export of the same commit took its place. The toolchain provisioning script contains operations of the same kind and was therefore not run again after the host replacement.

**Internal material that moved.** The audit was dispatched at `8d30cf2` and frozen at `ee7233d`, 69 commits later. All internal anchors in this report were re-derived at the frozen head. The following cited material was added or changed after the pin and is cited, not audited:

- the checklist, rewritten in `1b32c16` and edited again in `388f9bc`. The brief's item numbers 5 and 7 are those of the checklist at the pin;
- the refreshed internal review, `11f5a02`. It touches these targets in six sections: §2.3 (level 4 is neat as well), §2.5 (the port still listed as a target; a paper deduction of three mixed premises), §4.2 (a support bound for extremal measures at every order), §5.6 (the same verdict on the backtest and the fixtures), §6.1 (a quadratic local length for progressions) and §8.6 (the same inventory of PR #7). None changes a verdict here;
- the register of 150 claim decisions, `388f9bc`, committed after this lane's module and verifier were frozen. These entries meet this report: FM-01, FM-02, FM-03 and FM-21 (§2.5); FM-18, FM-19 and FM-22 (§3.3); RV-18 and RV-20 (§4.1); RV-21 to RV-25 (§4.2); RV-19 (§4.5); RV-07 to RV-10 (§5.6); RV-15 to RV-17 (§6.3); FM-14, FM-15 and FM-20 (§7.2); FM-16 (§7.3); FM-17 (§7.4); DS-10 to DS-12 (§8.2); DS-13 (§8.4); DS-01 to DS-03 and DS-18 (§8.6); FM-10 (§11). Its three check scripts were replayed (§12) and nothing else in it was audited. It changes no verdict here. It changed two things in the text: §5.6 now marks the converse construction as not re-checked, and the second errata proposal of §11 became an amendment. The same commit added eight errata rows on these sources ([rows](ACTIVE_ERRATA.md#L61-L68));
- the sibling seat's report on the combined construction, `ec77fdb`. Beyond its own targets it read cghart's orbit theorem and this lane's module statically (§2.5) and recomputed the $-167$ values (§4.2). Nothing of its own targets is repeated here;
- Lane 3 Round 4 (`a515b6f`) and Lane 4 Round 5 (`c29a2d6`), cited in §3.5; the lab's Round 2 (`9f3fd2a`), cited in §2.3;
- the schema, the governance rules and the landing tool, which changed after the pin and were read at the frozen head; and the errata ledger, which changed and was not edited by this lane.

**Corrections to the brief.** The path it gives for the order-6 witness does not exist; the witness is in the lab's final report (§3.5).

**Withdrawn during the audit.** The suspicion about the range $10^9$ (R-10). It never reached a deliverable as a finding.

## 14. Completion record

The record follows version 2 of the schema. Its fields summarize the five buckets of §11.

```yaml
completion_record:
  proved: "Lean 4.34.1, kernel-checked, standard axioms only: ModelHeights implies that every arithmetic-group orbit on a pure Hermitian domain is a Subvariety [implication|kernel_verified|universal]; ZilberPinkHeights.Statement and two premises imply the pure conjunct [implication|kernel_verified|universal]; mixed closed sets equal their hull, and the mixed conjunct follows from its six other clauses [theorem|kernel_verified|universal]. Audited: single-degree Selmer bound |Sel_l(E/F)| <= 1 + (l-1) floor(U/l^2) when the image contains SL_2(F_l), with coefficient 1/4 plus one at l = 2, H^1(R,E[l]) = 0 and the discriminant support [theorem|independent_audit|class]; Goel's Theorem A from the archive class-group clause [implication|independent_audit|class]; saturated-image lemma d <= length <= d h at every tested prime including 2 and wild rings [theorem|independent_audit|class]; Beal search without primitive equality at cutoffs 24000 and 100000 [theorem|independent_audit|finite_test]; Brasca's five implications from the archive to Formal Conjectures build over byte-identical statements [implication|kernel_verified|universal]. New and unaudited: a Dirichlet factorization of zeta_F forces F abelian [theorem|unchecked|universal]; exact zero class of the order-4 Skolem family modulo p^e [theorem|unchecked|class]; #S(f) >= 2d+3-m with exact defect [theorem|unchecked|universal]; sandwich constant D_N [theorem|unchecked|universal]; rank and length refinements of the index lemma [theorem|unchecked|class]. 77 claims: 57 verified, 14 qualified, 1 refuted, 5 unverified. Verifier: 86 checks pass, 35 of 35 controls rejected."
  open_assumptions: "Pure consumer: two premises open (special sets are subvarieties; the chain dimension is attained). Mixed consumer: six premises open; the endpoint composition is not compiled as one declaration. The calibration (a real zero beyond 1 - c/log D forces lambda_2(P_D) < 0) uses three classical inputs from memory and awaits a reader. The Beal exclusion rests on seven published classifications, one of them opened. Olivier's checker was run on 121 of 11001 records. The builds of cghart, Grogan and abcBeale (Lean 4.36) and of Goel (Lean 4.35.0) were not replayed. The Lean module was verified before the remote host was replaced; its digest is unchanged and it was not verified again."
  hunches: "CM orbits as a detector for positivity mechanisms, where the failing step locates the missing arithmetic input; a rational non-integer p-adic zero as the only obstruction to single-prime Skolem certificates; a resolvent-restricted field count for the Selmer bound; a dictionary between the dynamical and the Milnor-Wood proof of the five-point count."
  refuted: "Ruach-Tov T2 ledgerBalances as the product formula: it is equivalent to two non-vanishing conditions (compiled; the vacuity was first found in 974e3c9). The fixture ladder as a guard: 35 adversarial inputs pass. In scope: the specialized bad-prime bound d v(l) |J| fails at every prime dividing a shift or the index (rows (2,1),(0,4) at 2 have Smith exponents 0 and 3); a zero first-order class on one kernel vector decides nothing when T is not injective. Barriers: single-prime certificates for the order-4 family; any modulus for F_(n+2); Dirichlet factorizations for nonabelian fields; Grogan's sandwich as a source of input. Two errata rows and one amendment to the active row RV-15 are proposed in section 11 and not applied."
  do_not_redo: "Do not port cghart Parts A-F again; do not re-audit smaiti1 or the parent's PRs 15 and 16; do not rerun the Beal search below 100000; do not re-derive the Selmer bound; do not aim at uniform lambda_2 positivity on CM orbits. IF a bad-prime index is read from v(l) |J| at a prime dividing a shift THEN recompute h from the constant term. IF a first-order test is zero on one vector and T is not injective THEN compute the rank of the map. IF the Beal cutoff passes 991974 THEN widen the integers first. IF a consumer needs the orbit clause only THEN assume ModelHeights only."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — a verified audit with two guards on the November criterion, one refuted fixture description and one calibrated dead end, and one Lean import that takes the pure Zilber-Pink consumer from three premises to two; no problem class changes."
  audit_needed: "Section 2.6 (a factorization forces an abelian field); section 3.2 (exact zero class); section 4.2 (calibration and its classical inputs); section 4.5 (five-point count and its dynamics inputs); sections 6.1 and 6.2 (refinements and guards); one verify-all of the Lean module on a fresh staging, with the pure consumer restated under ModelHeights; the two proposed errata rows and the amendment to RV-15."
  next_attack: "Attack the first remaining pure premise, that every Special set is a Subvariety under ModelHeights, with the coset-product separation of the port; audit the refreshed mixed paper deduction first, as its template."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_ext_p2p3_closure_cghart_olivier_forks_grogan_brasca_turchet.md e87cbfabd882bcf3716b97a28e92fbc1654f27ef6667230d81f9f62030149391"
    verifier: "attacks/checks/fable52_bedrock_w20_ext_p2p3_closure_check.py d11eb1df3e0126c0e480db34e2f4a475b6e15ba06a12efc8016f70c85e080702"
    inbox: "wiki/inbox/*_fable52-w20_ext-p2p3-closure_*.md 98eab3d16a1ac3160ec5145bc68ac9dced85b89d4f8729f1e35b8dacbf51298c"
    lean_module: "attacks/lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699"
```

**Digests.** The values for the verifier and for the Lean module are plain SHA-256 digests of the files. The values for the report and for the inbox entry are computed over the file's UTF-8 bytes after the 64 hexadecimal digits on its own `report` and `inbox` lines have been replaced by 64 zeros, so that the two files can cite each other. The inbox path is a pattern because the name of the entry carries its time stamp.

## Appendix A. Permalink index

[cg]: https://github.com/cghart/alpoge-statements-audit/tree/806f5356a815ddc7129f8642623032f2be81c4a2
[ol]: https://github.com/antoine-olivier/alpoge-statements-audit/tree/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36
[rn]: https://github.com/rnml/absolute-shtukas-reverse-engineering/tree/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff
[mw]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/tree/c06a6fd3198c96478decf0125c7729a87947c9e2
[a2]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/tree/7f15a48ac6372f351d2fc8112b939946e5f1e98f
[sm]: https://github.com/smaiti1/Absolute-shtukas-reverse-engineering/tree/7993b45df84958334d1f552ddeb80c40e0359a21
[gr]: https://github.com/jconorgrogan/absolute-shtuka-backtest/tree/19f067d25fa398df3290e448a37f4e74a9b82dd4
[rt]: https://github.com/Ruach-Tov/shtuka-fixtures/tree/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf
[br]: https://github.com/riccardobrasca/statements_12_07/tree/cf33598912f22fb27710f3dc09dba2623aa1c0af
[fc]: https://github.com/google-deepmind/formal-conjectures/tree/599cfdfc8758de33186b134b3da34563305b7e9c
[ab]: https://github.com/PrototypeVersions/abcBeale/tree/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c
[tu]: https://github.com/amosturchet/0812-consequences/tree/438e4de128f8fa18566e57d7f0d2fa4766ef356b
[t7]: https://github.com/markprizmic1-source/0812-consequences/tree/86592b99229ad4e570c4d58fba2b2617c5e6caf7
[go]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/tree/3e38655e39c5abc248e8b02976069d1641709cfe
[gv]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/tree/446d5cfed80f0d8fe6a9cc3efb5205b250dfbca2
[gm]: https://github.com/david44hello/paper_strong-malle-concentrated-abelian-critical-products/tree/12d72ff66514e054108281804c43840a288c7d3a
[gw]: https://github.com/david44hello/paper_strong-malle-concentrated-abelian-critical-products/tree/455fe04301eb7d0a15647e7cf8d46e0e609a2f59
[bx]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/tree/a26553bc902baaeecc984869e18ca43cecc0be38
[cg-frame]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L265-L282
[cg-prod]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L620-L749
[cg-orbit]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L751-L902
[cg-sep]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L858-L902
[cg-two]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L904-L920
[cg-hull]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L1667-L1775
[cg-end]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L2077-L2108
[cg-mixedsec]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L924
[cg-erh-euler]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/AbelianERH.lean#L679-L683
[cg-erh-use]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/AbelianERH.lean#L812
[cg-erh-cyc]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/AbelianERH.lean#L758
[cg-erh-quad]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/AbelianERH.lean#L1181
[cg-sb-grh]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/StageBBridges.lean#L482
[cg-sb-fact]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Research/StageBBridges.lean#L528-L540
[cg-least]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L451-L466
[cg-closed-arith]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L599-L617
[cg-mixedframe]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L1472-L1570
[cg-e3]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L1777-L2075
[cg-cong]: https://github.com/cghart/alpoge-statements-audit/blob/806f5356a815ddc7129f8642623032f2be81c4a2/Reductions/HigherDim/ZilberPinkWellDefined.lean#L2053-L2075
[ol-claim]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/report_skolem.md?plain=1#L10-L14
[ol-allz]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/report_skolem.md?plain=1#L59
[ol-method]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/report_skolem.md?plain=1#L61-L71
[ol-limits]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/report_skolem.md?plain=1#L137-L140
[ol-rec]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/verify_certificates.py#L329-L443
[ol-tile]: https://github.com/antoine-olivier/alpoge-statements-audit/blob/b97ae5f5fcf3f70b278a3c9c53ccc676523cff36/skolem/verify_certificates.py#L400-L437
[rn-status]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L3
[rn-notation]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L9-L32
[rn-cm1]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L34-L44
[rn-cm2]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L46-L60
[rn-cm3]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L62-L86
[rn-cm4]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L94-L102
[rn-d230]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L107
[rn-open]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L110
[rn-lr1]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/51-unit-shift-rigidity.md?plain=1#L11-L16
[rn-lr1-inputs]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/51-unit-shift-rigidity.md?plain=1#L18-L21
[rn-lr1-proof]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/51-unit-shift-rigidity.md?plain=1#L23-L27
[rn-lr2]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/51-unit-shift-rigidity.md?plain=1#L29-L34
[mw-status]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L3
[mw-summary]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L7-L14
[mw-k6]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L68-L77
[mw-k7]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L79-L115
[mw-not]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L146-L150
[mw-next]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/checkpoints/F0-5c-C-milnor-wood-template.md?plain=1#L152-L157
[mw-script]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/computations/check_moving_target_count.py#L1-L31
[mw-star]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/computations/check_moving_target_count.py#L19
[mw-notproved]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/c06a6fd3198c96478decf0125c7729a87947c9e2/computations/check_moving_target_count.py#L23
[a2-es1]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/7f15a48ac6372f351d2fc8112b939946e5f1e98f/consequences/sum-product.md?plain=1#L31-L72
[a2-es2]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/7f15a48ac6372f351d2fc8112b939946e5f1e98f/consequences/sum-product.md?plain=1#L82-L102
[a2-es3]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/7f15a48ac6372f351d2fc8112b939946e5f1e98f/consequences/sum-product.md?plain=1#L104-L143
[a2-unknown]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/7f15a48ac6372f351d2fc8112b939946e5f1e98f/consequences/sum-product.md?plain=1#L145-L150
[a2-lean]: https://github.com/mccaffrey-jonathan/Absolute-shtukas-reverse-engineering/blob/7f15a48ac6372f351d2fc8112b939946e5f1e98f/computations/lean/SumProductReduction.lean
[bx-mw1]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/research/grh-comparison/77-milnor-wood-log-height-benchmark.md?plain=1#L5-L29
[bx-mw2]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/research/grh-comparison/77-milnor-wood-log-height-benchmark.md?plain=1#L31-L42
[bx-mw3]: https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/a26553bc902baaeecc984869e18ca43cecc0be38/research/grh-comparison/77-milnor-wood-log-height-benchmark.md?plain=1#L44-L48
[rn-cusp]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/50-cm-kronecker-li-benchmark.md?plain=1#L108
[rn-51-open]: https://github.com/rnml/absolute-shtukas-reverse-engineering/blob/672e58b59fcbd4d5e5e5021d7fa522160dcf97ff/manuscript/51-unit-shift-rigidity.md?plain=1#L36
[gr-pf]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L182
[gr-det]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L188-L195
[gr-detlog]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L200-L204
[gr-jet-slope]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L910-L916
[gr-height]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L956-L959
[gr-twist]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L992-L995
[gr-leg]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L1036-L1038
[gr-sandwich]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L1062-L1103
[gr-tight]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L1418-L1421
[gr-bridges]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L1435-L1452
[gr-block-need]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/BLOCKERS.md?plain=1#L9-L14
[gr-block-rank1]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/BLOCKERS.md?plain=1#L16-L22
[gr-block-analytic]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/BLOCKERS.md?plain=1#L24-L27
[rt-t1-delta]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T1_DefinitionLayer.lean#L26
[rt-t2-valp]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T2_ProductFormula.lean#L30
[rt-t3-v2]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T3_LiouvilleCore.lean#L36
[rt-t4-smooth]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T4_SUnitBaby.lean#L35
[rt-t5-curve]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T5_StepanovInstance.lean#L15-L23
[rt-t6-bound]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T6_MasonStothers.lean#L104
[rt-t7-delta]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T7_PrismLayer.lean#L36-L37
[rt-principle]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/README.md?plain=1#L13-L16
[rt-rules]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/README.md?plain=1#L34-L39
[gr-scope]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/README.md?plain=1#L5
[gr-core]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/README.md?plain=1#L42-L53
[gr-killed]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/README.md?plain=1#L55-L60
[br-abc-rad]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L8
[br-abc-coprime]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L14-L23
[br-abc-ltc]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L25-L40
[br-abc-abc]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L49-L79
[br-abc-quality]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L81-L95
[br-abc-guard]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ABC.lean#L99-L113
[br-e52]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/Erdos52.lean#L32-L50
[br-erh-entire]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ExtendedRiemannHypothesis.lean#L28-L51
[br-erh-main]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/ExtendedRiemannHypothesis.lean#L53-L60
[br-mo]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/Mathoverflow21003.lean#L6-L9
[br-serre-full]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/SerreUniformity.lean#L10-L18
[br-serre-above]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/SerreUniformity.lean#L46-L50
[br-serre-main]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/Comparison/SerreUniformity.lean#L52-L57
[fc-abc]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Wikipedia/ABC.lean#L63-L65
[fc-abc-ltc]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Wikipedia/ABC.lean#L72-L73
[fc-abc-quality]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Wikipedia/ABC.lean#L81-L83
[fc-e52]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/52.lean#L37-L38
[fc-rh-ded]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Millennium/RiemannHypothesis.lean#L111-L112
[fc-rh-erh]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Millennium/RiemannHypothesis.lean#L117-L118
[fc-serre-cm]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Paper/SerreUniformity.lean#L48-L50
[fc-serre-full]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Paper/SerreUniformity.lean#L57-L60
[fc-serre]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Paper/SerreUniformity.lean#L68-L70
[fc-serre-37]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Paper/SerreUniformity.lean#L80-L84
[fc-mo]: https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Mathoverflow/21003.lean#L42-L43
[ab-sig]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L79-L81
[ab-units]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L83-L89
[ab-solved]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L174-L176
[ab-sketch]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L178-L180
[ab-weighted]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L184-L197
[ab-numerical]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L199-L209
[ab-sufficient]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L211-L216
[ab-bbf]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L386
[ab-assert]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/computations/beal_search.py#L19
[t7-results]: https://github.com/markprizmic1-source/0812-consequences/tree/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results
[t7-powerful]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/consecutive-powerful.md
[t7-inject]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/polynomial-injection.md
[t7-factorial]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/factorial-polynomial-values.md
[t7-hall]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/weak-hall.md
[go-thma]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L235-L251
[go-mmax]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L238
[go-consts]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L595-L611
[gv-claims]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/446d5cfed80f0d8fe6a9cc3efb5205b250dfbca2/lean/CLAIM_MAP.tsv
[gr-rank1]: https://github.com/jconorgrogan/absolute-shtuka-backtest/blob/19f067d25fa398df3290e448a37f4e74a9b82dd4/Zetacheck/AbsoluteShtuka.lean#L1233-L1236
[rt-t2-def]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/src/T2_ProductFormula.lean#L34-L42
[rt-ladder]: https://github.com/Ruach-Tov/shtuka-fixtures/blob/79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf/README.md?plain=1#L20-L27
[ab-coprime]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L63-L65
[ab-rad]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L71-L73
[ab-bound]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L93-L99
[ab-alpoge]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L157-L162
[ab-uniform]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L119-L121
[ab-reyssat]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L133-L135
[ab-siglist]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L141-L148
[ab-cubes]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L221-L242
[ab-eisenstein]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L244-L265
[ab-corcubes]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/paper/abc_beal_note.tex#L271-L286
[br-unmod]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/README.md?plain=1#L8-L10
[br-table]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/README.md?plain=1#L31-L39
[br-serre-note]: https://github.com/riccardobrasca/statements_12_07/blob/cf33598912f22fb27710f3dc09dba2623aa1c0af/README.md?plain=1#L55-L68
[t7-977]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/erdos-977.md
[t7-pillai]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/pillai.md
[t7-ppc]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/powerful-part-consecutive.md
[t7-137]: https://github.com/markprizmic1-source/0812-consequences/blob/86592b99229ad4e570c4d58fba2b2617c5e6caf7/results/erdos-137.md
[ab-lean-rad]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Defs.lean#L20
[ab-lean-at]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Defs.lean#L24-L26
[ab-lean-beal]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Defs.lean#L45-L47
[ab-lean-alpoge]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Defs.lean#L58
[ab-lean-real]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Finiteness.lean#L90-L111
[ab-lean-bound]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/AbcBeale/Finiteness.lean#L177-L185
[ab-transcribed]: https://github.com/PrototypeVersions/abcBeale/blob/4c0c7f5ea3bed00f772a2c51a0e079d8517b421c/README.md?plain=1#L75
[gv-inputs-erh]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/446d5cfed80f0d8fe6a9cc3efb5205b250dfbca2/lean/Rigidity/Companion/Inputs.lean#L24-L26
[gv-inputs-torsion]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/446d5cfed80f0d8fe6a9cc3efb5205b250dfbca2/lean/Rigidity/Companion/Inputs.lean#L66-L68
[gw-prior-a1]: https://github.com/david44hello/paper_strong-malle-concentrated-abelian-critical-products/blob/455fe04301eb7d0a15647e7cf8d46e0e609a2f59/lean/StrongMalle/Companion/Prior/ClassGroupsAndFields.lean#L82-L84
[gw-prior-a3]: https://github.com/david44hello/paper_strong-malle-concentrated-abelian-critical-products/blob/455fe04301eb7d0a15647e7cf8d46e0e609a2f59/lean/StrongMalle/Companion/Prior/ExtendedRiemannHypothesis.lean#L26-L30
[go-wild]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L446-L455
[go-primorial]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L457-L466
[go-proof]: https://github.com/david44hello/paper_abelian-variety-rank-and-class-group-regulators/blob/3e38655e39c5abc248e8b02976069d1641709cfe/paperC_v1.01.tex#L557-L613
