# TwinGoldFqt and the two Palomar branches · 2026-12-13 20:55 UTC

**Verdict.** ADMITTED for S0-C custody and a single Stage 2 screen of the new finite arithmetic. **T1-FIBER stays DEFERRED.** The restricted sums now have their actual weights. The draft still needs the comparison with the complete product. Both Palomar heads have exactly the already-pinned Lean sources. The two custody checks add no distinct work. No S0-W or S0-X admission. Gate C and Gate D each change by 0/6 anchors and 0/41 files.

**Scope.** Informed, one lineage. Object reads only. No upstream code executed, local Lean builds, imports, claims ingestion, tracked changes or publication. Watchlist snapshot SHA-256 `a84a625c657b93075bdf7fc54131a63598c8d14f1d883e399919b35e5aaeb244`. The cut is by pinned object, including commits authored before the previous watchlist timestamp. No time filter on Git history.

## 1. LOAD-BEARING PROVED

### Stage 0 · Exact custody [theorem | unchecked | finite_test] · EXACT-COMPUTED · exec: true

Each named local bare repository was fetched at shallow depth, deepening where required to find the old head. Compared the full branch and PR-head advertisements to the pinned objects, checked each fetched ID, collected both sides of `git log --left-right --name-only A...B`, `git diff --name-only --no-renames A B` and `git diff -M100% --name-status A B`. For the two independent-root branches also compared `A:lean` with `B^{tree}` recursively, including modes and object IDs. Counts below are base-only/head-only commits. Paths in the main comparison use exact renames. The issuer's four groups contain five repositories.

| ID | Repository | Stage 1 |
|---|---|---|
| T1 | [primitiveprime/TwinGoldFqt](https://github.com/primitiveprime/TwinGoldFqt/pull/1) | ADMITTED S0-C arithmetic and CI. DEFERRED geometric bridge. |
| Z1 | [ryzfsu/abc-log-bound-subexponential](https://github.com/ryzfsu/abc-log-bound-subexponential/tree/7629a771c6f35598f1c56d32a5f13fb521e2ede0) | DROPPED duplicate package. |
| Z2 | [ryzfsu/abc-log-bound-two-ninths](https://github.com/ryzfsu/abc-log-bound-two-ninths/tree/e10c67b33dda8d5c97d6f275d9644a3be7438ee2) | DROPPED duplicate package. |
| A | [amosturchet/0812-consequences](https://github.com/amosturchet/0812-consequences) | DROPPED branch aliases after custody check. |
| H | [CharlesHoskinson/Absolute-shtukas-reverse-engineering](https://github.com/CharlesHoskinson/Absolute-shtukas-reverse-engineering) | DROPPED ancestor and PR aliases after custody check. |

| ID | Ref | Exact object | Watermark | Comparison |
|---|---|---|---|---|
| T1 | `refs/heads/main` | `67d6ad6bf08ec995e388916cc9f79ba55e717019` | keep | Unchanged |
| T1 | `refs/pull/1/head` | `41f13fc83d4a5907e28d40a3025c6b640a6dc3a5` | move | Draft #1 · 23 commits, 16 paths |
| Z1 | `refs/heads/main` | `c352801e3e2f6ed37aed745cdb88d1aef50564d0` | keep | Unchanged |
| Z1 | `refs/heads/palomar` | `7629a771c6f35598f1c56d32a5f13fb521e2ede0` | add | 6/2 · 509 paths · normalized 0 |
| Z2 | `refs/heads/main` | `d8986fe178d427ed4efe01ff7887ffb5fd2793a6` | keep | Unchanged |
| Z2 | `refs/heads/palomar` | `e10c67b33dda8d5c97d6f275d9644a3be7438ee2` | add | 9/5 · 403 paths · normalized 0 |
| A | `refs/heads/catalogue/ai-assistance-credit` | `fdf4a47255d3457df8d43fdb0cb8ee1cf2d38333` | add | = #5 · merged · 0/0 |
| A | `refs/heads/catalogue/contribution-link` | `899d22de18ecc7d93767c31c0a042aeb34c97881` | add | = #4 · merged · 0/0 |
| A | `refs/heads/catalogue/credit-divider` | `100e646718955611bb6b28c31409b8f3eec876d0` | add | = #6 · open · 0/0 |
| A | `refs/heads/catalogue/nitaj-abc-consequences` | `0b52ea8f2b9f9962e317c28b9d831589f413f257` | add | = #3 · merged · 0/0 |
| A | `refs/heads/expand/roth-mordell-uniformity` | `1e491c3d5b9badd1cb9f2d89639e3e013efadf7b` | add | = #2 · merged · 0/0 |
| A | `refs/heads/main` | `438e4de128f8fa18566e57d7f0d2fa4766ef356b` | keep | Unchanged |
| A | `refs/heads/setup/generate-catalogue` | `86a72f65fa0564815a9c02ebe33db5f3001f4815` | add | = #1 · merged · 0/0 |
| A | `refs/pull/1/head` | `86a72f65fa0564815a9c02ebe33db5f3001f4815` | keep | Unchanged |
| A | `refs/pull/2/head` | `1e491c3d5b9badd1cb9f2d89639e3e013efadf7b` | keep | Unchanged |
| A | `refs/pull/3/head` | `0b52ea8f2b9f9962e317c28b9d831589f413f257` | keep | Unchanged |
| A | `refs/pull/4/head` | `899d22de18ecc7d93767c31c0a042aeb34c97881` | keep | Unchanged |
| A | `refs/pull/5/head` | `fdf4a47255d3457df8d43fdb0cb8ee1cf2d38333` | keep | Unchanged |
| A | `refs/pull/6/head` | `100e646718955611bb6b28c31409b8f3eec876d0` | keep | Unchanged |
| A | `refs/pull/7/head` | `86592b99229ad4e570c4d58fba2b2617c5e6caf7` | keep | Unchanged |
| H | `refs/heads/main` | `a26553bc902baaeecc984869e18ca43cecc0be38` | add | 14/0 vs Brox main · ancestor |
| H | `refs/heads/research/comparison-notes` | `c4580d6659912f647c77c4be673b0ba1ad89502a` | add | = Brox #23 · open · 0/0 |
| H | `refs/heads/research/level-one-minimum` | `a47b418da29840fdd2f058ee33a03018c8d219c2` | add | = Brox #22 · open · 0/0 |

**T1.** [Old PR head](https://github.com/patrickdugan/TwinGoldFqt/tree/04b7bf7f1aedc28b256bc3940bcbfdcf972440fe) `04b7bf7f1aedc28b256bc3940bcbfdcf972440fe` is the merge base. The new [fork head](https://github.com/patrickdugan/TwinGoldFqt/tree/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5) is an open, unmerged third-party draft. 0/23 commits, 35 to 46 paths, 11 added and 5 modified, +2958/−3. Eleven Lean paths account for +2571/−0. The unchanged PDF has SHA-256 `8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c`. CI runs on the contributing fork. No re-pin of main.

**Z1 and Z2.** Separate roots in both complete histories. Raw Z1 comparison has 994 paths without rename detection, 485 R100 + 2 M + 22 D with exact renames, +92/−1923. Raw Z2 has 779 paths, 376 R100 + 2 M + 25 D, +464/−1886. The two M paths in each are `README.md` and `SHA256SUMS`. Root paper, source and release packaging are absent on the standalone branches. Normalize the directory first.

| Pair | Main Lean subtree = Palomar root tree | Entries / Lean | Commits checked, oldest first, main then Palomar |
|---|---|---|---|
| Z1 | `f4c38734650efebe46d85b73765437c0700dba2a` | 487 / 474 | `7cec356 1dea7dc 27db754 3995a7b 22c3e38 c352801` · `1bbfea5 7629a77` |
| Z2 | `54962aaa0ed20029b94601aeec3bea24d40587f1` | 378 / 365 | `62163b9 be9bee7 2c23848 17f76a6 b088aa1 d1c4da0 58d2e14 446c26b d8986fe` · `65faafb 3929b52 bbd9274 7c23774 e10c67b` |

Across **all** intermediate commits, variations inside these packages touch only README, formalization metadata and checksums. [Z1 metadata](https://github.com/ryzfsu/abc-log-bound-subexponential/blob/7629a771c6f35598f1c56d32a5f13fb521e2ede0/formalization.yaml#L31-L45) names Z2 `e10c67b3`. Their 358-entry `AbcTwoNinths` subtrees both hash to `e8d1d16667c6aef95b42cbb6489eea2bdcea2c40`. The status and release notes concern bounds on $\log c$ with unspecified constants, and distinguish the comparison challenge from the proof. Both toolchains are 4.35.0-rc4. No new Lean result or Palomar verification inferred.

**A and H.** A has six exact branch-to-PR identities. [#7](https://github.com/amosturchet/0812-consequences/pull/7) remains an open third-party head with no corresponding branch here. Main has #5's tree but a different commit. The README describes conditional consequences. H's main is the merge base with Brox `a8c4c53b60641be7427f438bde2c82a71be6ca76`. In the direction Brox → H there are 86 paths, +93/−5704, zero fork-only commits. The research tips equal [#23](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/23) and [#22](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/pull/22) exactly, both open and unmerged. The synthetic companion key `refs/pull/23/head_upstream` still points to `2deb367864ff6528f152463d4a5607ea0c339c65`, an ancestor of #23 by 28 commits, 221 paths, +9536/−3. The entire range is already included by the pinned Brox #23 object. Synchronize this metadata key separately from the three actual refs.

**Limit and coverage checks.** All H tips share `BOTTLENECKS.md` at `f93dfb345cddf6c47f0952bfda1772c71a3ff769` and `manuscript/STATUS.md` at `b77eb0b31b8638925a69a1fcbc4f1d2fe2bb0bf9`. The register retains BN-01 positivity. [Level one](https://github.com/CharlesHoskinson/Absolute-shtukas-reverse-engineering/blob/a47b418da29840fdd2f058ee33a03018c8d219c2/research/independent/67c-level-one-minimum.md) needs a small integral section. [Pell depth](https://github.com/CharlesHoskinson/Absolute-shtukas-reverse-engineering/blob/c4580d6659912f647c77c4be673b0ba1ad89502a/research/comparison-notes/Depth.md#L21) retains the order constraint. No other named funnel registers appeared at these tips. Used the corresponding READMEs, manifests and T1 audit ledgers. Searched history and active errata for the hashes and filenames. The *old inventory* *(private archive)* covers the catalogue and H main. [Errata 193, 295, 308](../wave-20/ACTIVE_ERRATA.md#L193) preserve the restricted-transfer limits, divided-mark caveat and previous CI repair. No hit there for the three new non-alias tip prefixes.

### T1 · Stage 1 dependency check and Stage 2 audit

**Upstream evidence · [theorem | kernel_verified | class] · exec: true** only for the cited declarations in upstream Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [tail report](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/lean-audit/TAIL_REPORT.md#L95-L103) ends at the pre-repair status. The [successful fork job](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49160882909/job/151229239193) checked out `41f13fc83d4a5907e28d40a3025c6b640a6dc3a5`, passed the independent arithmetic step and printed `PASS: 262 axiom reports` at 20:43:33 UTC. The two key declarations `longPart_actual_fibers` and `family_mobius_resultant` printed only `propext, Classical.choice, Quot.sound`. This is evidence of the conditional declarations only.

| Commit group, all 23 accounted for | Definitions, dependencies and limits |
|---|---|
| `da257ccb d367c5c6 228ea322 047d5a15 5aeb3812 2d601fcd` | `ArithmeticTail` gives the Möbius-log sum for every monic polynomial. `DivisorAssembly` uses it in the exact correlation split for admissible shifts. `MeanTail` proves total weight $q^n$ for $n>0$ and the progression mean by remainder partition. |
| `d0fe82dd d096e1ab` | `PelletResultant` handles root products and Vandermonde under explicit root, permutation and descent data. `ResultantNormalization` proves a conditional resultant scalar and unconditional affine residue normalization under its local hypotheses. Neither file supplies all instances. |
| `df96bedc 60ff99d6 6e97e317 120221a8 a2de768f 082e9d9a ae7f03e5` | `PrimePairs` bounds the weighted conversion error by $8n^4q^{\lfloor n/2\rfloor}$ and gives the Goldbach involution. `ShortTail` derives saving $\delta/6$ from the progression estimate for $0<\delta\le1/4$. `EulerTail` derives $1/16$ from the coefficient input. Includes elaboration repairs. |
| `5f051344 f83a308e 3e31b471 191ce8b7 f6e876c6 41f13fc8` | `LongReindex` uses `MeanTail` and `DerivativeFibers`. The latter adds weighted and normalized partitions. Affine uniqueness, complementary factors and the exact two-case expansion give the expression below. `191ce8b7` passed, `f6e876c6` failed [run 49154755063](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49154755063). The final diff only distributes scalars under a conditional, aligns two product rewrites and updates the report. |
| `a19df512 7a991459` | Limit ledger and finite replay. The five non-Lean paths across the range are `.github/workflows/lean-audit.yml` and `lean-audit/{TAIL_PLAN.md,TAIL_REPORT.md,VERIFICATION.md,resultant_check.js}`. The root `TwinGoldFqt.lean` imports nine new modules. |

For every finite field $K$ with `CharP K p`, polynomial $h$ with $\deg_{\rm nat} h<n$, [LongReindex 485–525](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/LongReindex.lean#L485-L525) gives
$$
\mathrm{longPart}=\sum_{j>\lfloor101n/200\rfloor}^{n}\sum_{l=0}^n jl
\sum_{B,Q}q^t\sum_{\rho\ \mathrm{attainable}} q^{-t}
\sum_{\substack{W\ \mathrm{monic}\\\deg W=d,\ W'=\rho}} w(W).
$$
Here $q=|K|$, $k=\min(l,n-l)$, $d=j-k>n/200$, and $t=\lceil d/p\rceil$ in the intended odd characteristic. The monics $B,Q$ have degrees $n-j,k$ and are coprime to one another and to $h$. Choose $Qv-Bu=h$ with $u$ a residue modulo $Q$, including $u=0$ when $Q=1$. With $C=u+QW$, $Z=v+BW$, the weight is $1_{(C,h)=1}\mu(C)$ times $\mu(Q)$ for $2l\le n$ and $\mu(Z)$ otherwise. The midpoint is counted once and the original multiplier is $jl$, even when $k=n-l$. The two minus signs from the Möbius expansions cancel. The caps are $2n^2$ degree pairs for $n>0$, $q^{n-d}$ eligible pairs per degree pair, $|jl|\le n^2$, $|w|\le1$. The last bound concerns the polynomial summand.

**New Stage 2 test · [theorem | unchecked | class] · exec: false.** See the *quarantined mechanism card* *(private archive)*. For the actual odd-characteristic weights after separating identically zero cases, let $b$ be the sum of degrees of distinct active primes, $M$ the degree-weighted number of punctures and $t$ the derivative kernel dimension. Every nonzero complete mean has reduced denominator $q^b$. Exact averaging therefore holds for nonzero complete mean iff $b\le t$. With one missing coordinate, $b=t+1$, orthogonality plus the classical [Weil bound](https://web.math.princeton.edu/~nmk/clauscar53.pdf#page=1) controls the discrepancy by $(1-1/q)(\prod c_P)q^{-(t-1)/2}$, where $c_P$ counts the distinct excluded points at $P$. This suffices to realize numerical real arrays for that class. The card supplies the proof, sharp boundary tests and scope limits. This argument is local to this intake, separate from all upstream CI claims.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### T1-FIBER · DEFERRED · [implication | unchecked | class]

| Wake requirement | Evidence at the pinned head | Remaining obligation |
|---|---|---|
| Identify the actual weights by Pellet and resultants | The actual Möbius weights now occur in the normalized sums. [PelletResultant 116–150](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/PelletResultant.lean#L116-L150) handles the distinct-root cast. [ResultantNormalization 27–97](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/ResultantNormalization.lean#L27-L97) takes `ClassicalResultantLaws` and `PelletIdentity`. | Construct the descended resultant, norm factorization, Frobenius cycle count, discriminant and repeated-root cases. Keep the nonmonic leading coefficient. |
| Realize the puncture divisor | [ResidueCharacters 426–457](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/ResidueCharacters.lean#L426-L457) bounds a count, allowing duplicate punctures. [CompleteProduct 123–133](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/CompleteProduct.lean#L123-L133) averages over the entire quotient. | Identify the actual open schemes, distinct punctures, twists and trace conductor. The card only identifies the arithmetic factors and reduced points. |
| Prove `traceMatch` and both weight bounds | [LongDivisor 246–278](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/LongDivisor.lean#L246-L278) still requires $a_i=b_i$ for $0\le i\le M$, $i<t-1$, and $|a_i|,|b_i|\le\binom Mi q^{-i/2}$ for every $0\le i\le M$. | Tie both sums to the actual restricted and complete traces, with the correct degree labels and uniform count. The finite partition uses arbitrary weights. Full geometric comparison and even this card's numerical route for general $b\ge t+2$ remain open. |
| Assemble all blocks | [LongDivisor 360–365 and 406–417](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/LongDivisor.lean#L360-L417) requires valid indexed packets with a common constant before $n,h$. | Produce `LongBlockValid` and `LongFiberValid` for the displayed sums, then discharge `LongExpansionInput`. |

**Wake only on the full conjunction in the watchlist.** The [integrated theorem](https://github.com/patrickdugan/TwinGoldFqt/blob/41f13fc83d4a5907e28d40a3025c6b640a6dc3a5/TwinGoldFqt/EulerTail.lean#L137-L172) additionally assumes the short-range geometric inputs and `EulerCoefficientInput` (derivative identity, weighted summability and uniform norm). The Goldbach involution does not establish the slope $-1$ correlation. None of these side conditions changes the T1 trigger.

### Archive screen

The *existing Zhang card* *(private archive)* retains its KILL on the direct replacement. `simplexCharacterMinor_dvd` and `LucasDigits.lean` retain blobs `33124de8007a3021440adefe5e89f26207450b0c` and `7b18e3829fabd58bda233da9a34664402d41ee13`. [CP-W1-043](../persistent/astra63_wall1_common_theory/CP-W1-043.md) separates ordinary and divided returns. [CLM-W1-008](../wave-20/FIVE_BIN_FRONTIER.md#L131-L143) still needs a separately vanishing off-ideal output of charged cost at most 1024 on strict-entry inputs. Neither package changes [Row 02's multiplier](../../statements_only/statements_only/AbcInequalityRationals.lean#L38-L41) or [Row 18's strict hypothesis](../../statements_only/statements_only/EffectiveSubspace.lean#L64-L68). No new Zhang card. T1 gives no comparison of signed orders separating [CLM-B4-017](../wave-20/FIVE_BIN_FRONTIER.md#L949-L960) for [Artin](../../statements_only/statements_only/ArtinHolomorphy.lean#L44-L51) or [Dedekind](../../statements_only/statements_only/DedekindConjecture.lean#L10-L21).

## 3. HUNCHES & UNEXPLORED BRIDGES

None. No wildcard or additional compute requested.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED · [counterexample | unchecked | class] · exec: false.** The shortcut $R=L$ for all actual restricted and complete averages fails, even above the field threshold. The card takes $j=l=n=pt$, $p\mid t$, $t>0$, $Q=B=h=1$, $r=X^n+X^{t+2}-X$. Its two identical squarefree numerators have degree $t+1$. Thus $|L|=q^{-(t+1)}$ but $q^tR$ is integral. This refutes neither low-degree trace matching nor any upstream theorem. The finite test at $q=9,n=4$ is a separate calibration.

Proposed errata row for the coordinator, left unapplied under the tracked-file restriction.

| Source | Attempt | Verdict | Witness | Evidence |
|---|---|---|---|---|
| `astra_w22_intake_2055z_tgfqt_ryzfsu` | Replace the actual restricted Möbius average by the full CRT mean | REFUTED for exact equality only, one lineage, Gate C/D +0 | Nonzero full mean has reduced denominator $q^b$ while the restricted mean lies in $q^{-t}\mathbb Z$. The upper branch gives $b=t+1$ at unbounded $t$. | `MC-tgfqt-restricted-fibre.md` sections 1 and 4 |

## 5. DO-NOT-REDO & KILL CRITERIA

If a branch equals a pinned PR or the complete packaged subtree, preserve the alias and stop. If $L\ne0$ and $b>t$, reject literal CRT substitution. If the only new evidence is a total partition, a bound on $|w|$ or green CI with the same trace premises, leave T1-FIBER dormant. Re-pin the draft after a merge.

### Watermark handoff

Proposed RFC 6902 operations against *the observed watchlist* *(private archive)*. One real ref moves, eleven branch keys are added and one stale synthetic pointer is synchronized. The original wake condition is tested unchanged. Leave global sweep time and inventory to the coordinator. No operation below was applied to disk.

```json
[
  {"op":"test","path":"/tier_2_watch/9/repo","value":"primitiveprime/TwinGoldFqt"},
  {"op":"test","path":"/tier_2_watch/9/pinned_refs/refs~1pull~11~1head","value":"04b7bf7f1aedc28b256bc3940bcbfdcf972440fe"},
  {"op":"replace","path":"/tier_2_watch/9/pinned_refs/refs~1pull~11~1head","value":"41f13fc83d4a5907e28d40a3025c6b640a6dc3a5"},
  {"op":"replace","path":"/tier_2_watch/9/focus","value":"PDF SHA-256 8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c. Preserve Proposition 1, Lemmas 1-3, Lang descent, Vandermonde obstruction and q=101 correction. PR #1 draft 41f13fc83d, upstream Lean 4.19.0 run 49160882909 passed. Actual longPart and derivative partition, local signs and conditional Euler assembly. Pellet/resultant descent, geometric punctures, restricted trace comparison, Euler inputs and Goldbach transport open."},
  {"op":"test","path":"/tier_2_watch/10/repo","value":"ryzfsu/abc-log-bound-subexponential"},
  {"op":"add","path":"/tier_2_watch/10/pinned_refs/refs~1heads~1palomar","value":"7629a771c6f35598f1c56d32a5f13fb521e2ede0"},
  {"op":"test","path":"/tier_2_watch/11/repo","value":"ryzfsu/abc-log-bound-two-ninths"},
  {"op":"add","path":"/tier_2_watch/11/pinned_refs/refs~1heads~1palomar","value":"e10c67b33dda8d5c97d6f275d9644a3be7438ee2"},
  {"op":"test","path":"/tier_2_watch/6/repo","value":"amosturchet/0812-consequences"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1catalogue~1ai-assistance-credit","value":"fdf4a47255d3457df8d43fdb0cb8ee1cf2d38333"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1catalogue~1contribution-link","value":"899d22de18ecc7d93767c31c0a042aeb34c97881"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1catalogue~1credit-divider","value":"100e646718955611bb6b28c31409b8f3eec876d0"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1catalogue~1nitaj-abc-consequences","value":"0b52ea8f2b9f9962e317c28b9d831589f413f257"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1expand~1roth-mordell-uniformity","value":"1e491c3d5b9badd1cb9f2d89639e3e013efadf7b"},
  {"op":"add","path":"/tier_2_watch/6/pinned_refs/refs~1heads~1setup~1generate-catalogue","value":"86a72f65fa0564815a9c02ebe33db5f3001f4815"},
  {"op":"test","path":"/tier_1_high_priority/1/companion_forks/0/repo","value":"CharlesHoskinson/Absolute-shtukas-reverse-engineering"},
  {"op":"add","path":"/tier_1_high_priority/1/companion_forks/0/pinned_refs/refs~1heads~1main","value":"a26553bc902baaeecc984869e18ca43cecc0be38"},
  {"op":"add","path":"/tier_1_high_priority/1/companion_forks/0/pinned_refs/refs~1heads~1research~1comparison-notes","value":"c4580d6659912f647c77c4be673b0ba1ad89502a"},
  {"op":"add","path":"/tier_1_high_priority/1/companion_forks/0/pinned_refs/refs~1heads~1research~1level-one-minimum","value":"a47b418da29840fdd2f058ee33a03018c8d219c2"},
  {"op":"test","path":"/tier_1_high_priority/1/pinned_refs/refs~1pull~123~1head","value":"c4580d6659912f647c77c4be673b0ba1ad89502a"},
  {"op":"test","path":"/tier_1_high_priority/1/companion_forks/0/pinned_refs/refs~1pull~123~1head_upstream","value":"2deb367864ff6528f152463d4a5607ea0c339c65"},
  {"op":"replace","path":"/tier_1_high_priority/1/companion_forks/0/pinned_refs/refs~1pull~123~1head_upstream","value":"c4580d6659912f647c77c4be673b0ba1ad89502a"},
  {"op":"test","path":"/intake_funnel_v4/deferred_bridges/17/id","value":"T1-FIBER"},
  {"op":"replace","path":"/intake_funnel_v4/deferred_bridges/17/ref","value":"primitiveprime/TwinGoldFqt PR #1 at 41f13fc83d4a5907e28d40a3025c6b640a6dc3a5 (LongReindex, ResultantNormalization, DerivativeFibers, LongDivisor)"},
  {"op":"replace","path":"/intake_funnel_v4/deferred_bridges/17/summary","value":"Actual branch-specific Mobius longPart and normalized derivative partition passed upstream 4.19.0 CI. Pellet and resultant laws remain inputs. Complete residue means and puncture counts do not construct restricted traces. MC-tgfqt-restricted-fibre is a one-lineage paper test for b <= t+1 only."},
  {"op":"test","path":"/intake_funnel_v4/deferred_bridges/17/wake_condition","value":"Identify actual Mobius weights by Pellet and resultants, realize the puncture divisor, and prove traceMatch for j < t-1 and both weight bounds on the restricted derivative fibre."}
]
```

**EE Feedback**
The instant query found the previous T1 repair and the distinction between ordinary and divided readouts in CP-W1-043.
It missed the staging card and exact wake text. Reading those files directly prevented a duplicate intake.

The embedded report digest covers the UTF-8 bytes before the final YAML fence. The card digest covers its full file.

```yaml
completion_record:
  proved: "[theorem | unchecked | finite_test] The two normalized trees and eight PR alias comparisons are exact. [theorem | kernel_verified | class] Upstream only, longPart_actual_fibers gives the exact affine partition for h.natDegree < n. The separate paper test covers b <= t+1."
  open_assumptions: "Actual Pellet and norm instantiation, geometric divisor and trace comparison, uniform packet construction, Euler and short geometric inputs. No all-fibre or archive result."
  hunches: "none"
  refuted: "Universal exact substitution of the complete average for the actual restricted mean. No upstream result refuted."
  do_not_redo: "No re-audit of alias trees. No CRT substitution when b>t and L is nonzero. Require both trace bounds and low-degree agreement."
  gate_c_delta: "0/6, 0/41. Gate D also 0/6, 0/41."
  research_leverage: "LOW — arithmetic custody and a local boundary result. No active wall is crossed."
  audit_needed: "Cross-family pin and scope check, and independent mathematical review of the card before promotion."
  next_attack: "At the next substantive comparison change, test actual normalized sums on the first two independent CRT constraints."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22_intake_2055z_tgfqt_ryzfsu.md (body) 9f6c9da2b16aa8f8c7102ce66d4b5d170353ff2a9e7279525a033cf00730a20e"
    verifier: "tools/land_result.py (preflight only) d1388008134ce8f0018e1265221b3f680f9036703557d99b409583b6aa53f8e9"
    inbox: "none"
    card: "attacks/persistent/private-transfer-archive/MC-tgfqt-restricted-fibre.md 743f4f4220f1ed79050a795729b43d340087358eed8908c4c9b65dd21f19e668"
```
