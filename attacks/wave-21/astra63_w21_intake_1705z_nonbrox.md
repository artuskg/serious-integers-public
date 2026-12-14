# Wave 21 · Non-Brox intake · 13 December 2026, 17:05 UTC

**Decision.** Recommend Goel’s small-point cover for a focused Wall 3 review. Preserve the TwinGoldFqt local Lean results and the JustRH source pointers separately. Only TwinGoldFqt #1 gained commits in the 15:57–17:05 interval. JustRH #49 and the replay changes predate that cutoff. **No archive promotion.** A post-cut repair is reported separately below.

## 1. LOAD-BEARING PROVED

### Stage 0 · What changed

**EXACT-COMPUTED** `[theorem | independent_audit | instance]` · `exec: true` for ref, tree and file comparisons only. UTC throughout. **A** denotes the *12 Dec refresh* *(private archive)* (16:07 opening, staggered observations), including `consequences_example`. JustRH and replay require the sibling *November supplement* *(private archive)* and both `replay-{a,b}.tsv` files. **B** denotes the *13 Dec 15:57 watchlist* *(private archive)*, SHA-256 `0813722ed742b41b34e302374ebc41019faf7cbf5913eac6eeae27911e38a7f2`. B pins a subset of the inventoried refs.

Full bare fetches, **object reads only**, at 17:03:35–52. Fetched all branch tips, pull heads and tags into fresh scratch. Reconciled ref names and object IDs, excluding synthetic merge refs. Used `git log --all --since-as-filter=2026-12-13T15:57:00Z` plus unrestricted range histories, `git diff --name-only OLD NEW` and full patches against each changed baseline and main. Read project README/status/blocker files first. GitHub metadata supplied PR state and discussion, never the file census. Re-listing at 17:10 matched except for the dated repair below. The interval refers to observed refs, commit times and PR events, not an assertion about transient deleted branches.

| Repository | A → 17:05 | Relative to B and mathematical scope |
|---|---|---|
| [jimjamzola/RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction) | Main `4996191f` unchanged. [#48](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/pull/48) opened 01:40:40, `ce45f646 → 8d779125`. [#49](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/pull/49) opened **06:02:59**, `595c0e82`. Both third-party, open, unmerged, non-draft, separate branches off main. | #48 pinned and previously audited. #49 **new to inventory**, already present by B. No post-B commit. #49 does not include #48. |
| [primitiveprime/TwinGoldFqt #1](https://github.com/primitiveprime/TwinGoldFqt/pull/1) | Absent from A. Main `67d6ad6b`. Third-party open draft from `patrickdugan`, opened 08:44:06. | **Post-B** `abe09ff6 → be2d42ea` (15:59:55–16:57:20). Local arithmetic now builds at the parent. Requested tip fails. |
| [rohanarun/alpoge-rh-replay](https://github.com/rohanarun/alpoge-rh-replay) | All 32 branches including main `3c375647` identical. Of A’s 1,016 PR heads, only [#35289](https://github.com/rohanarun/alpoge-rh-replay/pull/35289) moved, `806dfae3 → 3023afb4` at 02:53. New [#35290](https://github.com/rohanarun/alpoge-rh-replay/pull/35290) `d677b32b → f0e4544f`, [#35291](https://github.com/rohanarun/alpoge-rh-replay/pull/35291) `074c3986 → d673bc04`, [#35292](https://github.com/rohanarun/alpoge-rh-replay/pull/35292) `5bca377b`. | All open third-party, only #35292 flagged draft. Latest respective new tips 10:49, 10:30, 13:20. **Before B**, omitted there. No new public theorem or denominator comparison. |
| rain-1/shtuka-quest | Main `acaf18f6`, merged #1 `5fbbe61a` and #2 `d4184e2e`, open #3 `f9de83ed` and branch aliases all equal A. | Pin gaps only. Each earlier tip is an ancestor of #3. Only its final summary and lattice commit separates #3 from main. B pins #3 alone. |
| chrisjlui27/absolute-shtuka-lean | Main `d4c56c8c`, `liouville` = open #1 `77405f93`. | Same as A. Only the branch alias is missing from B. |
| antoine-olivier/alpoge-statements-audit · jconorgrogan/absolute-shtuka-backtest | Mains `b97ae5f5` · `19f067d2`. | Same as A. Add missing pins only. |
| riccardobrasca/statements_12_07 · PrototypeVersions/abcBeale | Mains `cf335989` · `4c0c7f5e`. | Same as A. Add missing pins only. |
| amosturchet/0812-consequences | Main `438e4de1`, all other branches and PR heads match A. #1–5 merged, #6 and third-party #7 open. | B pins only #7 `86592b99`. Catalogue proposals remain separate from main. |

**JustRH.** The [#49 tree](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/595c0e820ea5303d109ba4723d1c2830ea7d63d8/literature) changes only `literature/{Literature_Ledger.tsv,S1-pointer-corrections.md}`. Comparing tab-separated rows by ordered ID leaves both status columns and required statements identical. All 19 affected PCVB-C-11 entries stay `SOURCE_NOT_LOCATED`. Only `audited_by`, `source`, `theorem_location` and `derivation_or_problem` change. The note at line 72 says “All comparisons below remain open.” Examples include the off-diagonal coefficient hypothesis (211), lowest type and roots (235), and the reductive extension (264). [Research status](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/595c0e820ea5303d109ba4723d1c2830ea7d63d8/JustRH/RESEARCH_STATUS.md) remains conditional. #48 alone changes `manuscript/sec11_lifts.tex` (inverse-transpose correction, odd N2 conditional). See [prior D3](astra63_w21_intake11am_stage1_dexter_justrh.md) and [errata](../wave-20/ACTIVE_ERRATA.md) entries `astra_w21_intake11am_d1_d3`, `NV-02`.

All four issues remain **open**. Last updates, including comment review, were [#16](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/16) Dec 5 17:56:17 (shared-frame denominator and map identification), [#34](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/34) Dec 4 04:17:11 (centered slope allowance still needs arithmetic windows), [#38](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/38) Dec 5 03:38:00 (source-to-manuscript hypotheses), [#43](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/43) Dec 9 04:44:34 (theta normalization, Hypothesis 8.3).

**Replay.** #35289 extracts private Hodge–Tate naturality/equivariance helpers in `PeriodMap.lean`. #35290 factors twisting through `pull_trans` and a private pair morphism in `GaloisWeight.lean`. #35291 rewrites norm, logarithm, projection and spectrum proofs in `MatricesNearIdentity.lean`. These are Lean proof optimizations. #35292 touches only `.github/workflows/grh-guard.yml`, `auto-research.md`, `grh/scripts/grh-guard.py` and its test. No diff touches `grh/{Challenge.lean,src/Statements.lean,comparator.json}`. Searching `history/` and the live errata by delta hashes and filenames recovered the old replay pin and generic filenames, no prior treatment of the new changes.

### TwinGoldFqt · source and build evidence

**EXACT-COMPUTED** `[theorem | independent_audit | instance]` · `exec: true` for reading upstream CI and comparing sources. [Main → requested tip](https://github.com/primitiveprime/TwinGoldFqt/compare/67d6ad6bf08ec995e388916cc9f79ba55e717019...be2d42ea9749412a031b4939513da741dca2cc65) adds 34 commits and 33 paths. All additions are Lean modules, project files, workflow or audit material. Root README and PDF are unchanged (PDF SHA-256 `8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c`). The [increment from B](https://github.com/primitiveprime/TwinGoldFqt/compare/abe09ff63f5cc4b7811d135420fd74feb320dc51...be2d42ea9749412a031b4939513da741dca2cc65) has these dependencies, with `TwinGoldFqt.lean`, `.github/workflows/lean-audit.yml` and `lean-audit/{README.md,VERIFICATION.md,TAIL_PLAN.md,local_means_check.py}` completing its file list.

| Commit sequence | What is established by the source and fork CI |
|---|---|
| [`abe09ff6`](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49129389159) | Already passed at 15:45:34. The watchlist’s “unbuilt” description refers to an older head. |
| `2bcc9f32 → 5ab6dbaf → aa1048f9` | [LocalMeans.lean](https://github.com/primitiveprime/TwinGoldFqt/blob/29739a67e93861f419594a35a09e26f649c82b6b/TwinGoldFqt/LocalMeans.lean#L75-L83) adds quadratic sums, zero-Wronskian vanishing and puncture accounting. [Repaired build](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49131456989) passed. |
| `ed8fbd28 → ad81b3ec → 29739a67` | [ResidueCharacters.lean](https://github.com/primitiveprime/TwinGoldFqt/blob/29739a67e93861f419594a35a09e26f649c82b6b/TwinGoldFqt/ResidueCharacters.lean#L360-L457) constructs residue fields and local weights. [`ad81b3ec`](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49135288513) and [`29739a67`](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49137025468/job/151153044566) passed, including the latter’s declaration recheck. |
| `be2d42ea` at cut | [Job 151153987106](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49137316597/job/151153987106) failed at 16:58. [CompleteProduct.lean](https://github.com/primitiveprime/TwinGoldFqt/blob/be2d42ea9749412a031b4939513da741dca2cc65/TwinGoldFqt/CompleteProduct.lean#L14-L29) lacks a dependent-product `Fintype` at line 16, then rewrite and `sum_comp` failures at 19 and 28. Recovery `sorryAx` reaches `completeQuotientMean_eq_product`. The separate recheck was skipped. |
| **After cut** `04b7bf7f`, 17:08:29 | [Single-file diff](https://github.com/primitiveprime/TwinGoldFqt/compare/be2d42ea9749412a031b4939513da741dca2cc65...04b7bf7f1aedc28b256bc3940bcbfdcf972440fe) adds `[DecidableEq ι]` and specifies the summand. [Job 151157734616](https://github.com/patrickdugan/TwinGoldFqt/actions/runs/49138505365/job/151157734616) **passed** at 17:11:54. The final quotient theorem prints only `propext`, `Classical.choice`, `Quot.sound`. Still an open conditional draft. |

**Scope of the positive result** · `exec: true` · `[theorem | kernel_verified | class]` in upstream Lean **4.19.0**, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, on the successful revisions only. No local rebuild or trusted import. At `29739a67`, for a finite field of odd order $q$, distinct $a,b$ give $\sum_x\chi((x-a)(x-b))=-1$. For $Qv-Bu=h$ with $Qh\ne0$, a monic irreducible $P$ of odd multiplicity in $D_1$ away from $Qh$ gives $|\mathrm{familyLocalMean}_P|\le q^{-\deg P}$. Multiplying over a finite set containing all such $P$ gives $q^{-\deg A}$ as an upper bound, $A$ their squarefree product. For nonzero $D_1,D_2,h$, $\deg D_1+\deg D_2\le2n$, $\deg h<n$, the weighted puncture **budget** over any finite set of monic irreducibles is $<3n$. At `04b7bf7f` the normalized mean of a product of arbitrary real local weights over the **whole** quotient by the distinct primes equals the product of their means, including the empty product. For $\mathbb F_3$ and $(a,b)=(0,1)$ the three quadratic terms are $0,0,-1$. On the excluded diagonal they are $0,1,1$. No geometric identification is implicit.

### Non-Git observations since 10:00

- [MathOverflow Q518553](https://mathoverflow.net/questions/518553) is by Qsdd, revision 3. [Scholze’s accepted answer 519575](https://mathoverflow.net/a/519575) is revision 2, Dec 12 18:55:39. The question, answers, revision histories and both comment streams show no later event than comment `1356755` at Dec 12 19:22:01. The Weil-type base and arithmetic Kodaira–Spencer class remain a proposal. Page HTML SHA-256 `293c1f5f5d1f5d952cfa20f3ae220ed1d014fdea6683528206dc564c28e9cec9`.
- [Waterloo companion](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf) is draft 0.24, Dec 9, last modified 20:31:13, PDF SHA-256 `e7342a5b858f91490fa4a9871797439ac5ec0eebcdf26a5464ece1f55dbfb186`. The index still labels it conjectural. [Turchet](https://amosturchet.github.io/0812-consequences/) still lists 26 conditional entries, last modified Dec 8 13:39:32, HTML SHA-256 `3f70cabfc32e3abb4dc3b8e85c4623975a6bccd373d1680c0f6a64f2479f04c0`. No new revision of [Goel’s Selmer source 2612.01114v1](https://hexagonmath.org/2612.01114v1) since Dec 10.
- Goel’s public listings and the [number theory feed](https://hexagonmath.org/rss/math.NT) yielded the following new releases. Times are Hexagon publication times, not dates of first discovery. PDF bytes matched the version records. No withdrawal, separate supplement or attached formalization shown. Coverage is limited to the named sources and Goel’s number-theory listings.

| Hexagon | UTC | Dependency or scope test | PDF SHA-256 |
|---|---|---|---|
| [2612.01609v1](https://hexagonmath.org/2612.01609v1) | 10:30:40 | Modular Schanuel assumes period and exponential inputs. Transcendence degree gives no small normal. | `685ce875ed6ac62500cde993fb5cdaeec9711f9123212e9805527a005b035998` |
| [2612.01616v1](https://hexagonmath.org/2612.01616v1) | 10:31:05 | Szpiro through dimension 8gd → small-point cover. See G25. | `2814215db91cb82bdce27bb3b7d9ce1adfd622ab558126a37bd24976dd7ca9c8` |
| [2612.01622v1](https://hexagonmath.org/2612.01622v1) | 10:31:28 | Fixed abelian or Legendre moving sheets under period inputs. No integral cost on the mark. | `e9f08bf1b244833eb984f40f5d1adc725b1e68d6026cf8bf4557f3cf8069c02c` |
| [2612.01638v1](https://hexagonmath.org/2612.01638v1) | 10:45:31 | Mixed Tate density and period comparison give disjointness, no signed order inequality. | `9b12fcf2a21f731e7919a22d35629a5f0f68d8a72e4c02852957af7123902df5` |
| [2612.01642v1](https://hexagonmath.org/2612.01642v1) | 10:45:53 | Uses 01622 in the fixed algebraic case. No uniform height price. | `03a9aa51624c998e21962e8efe1180a154440bbeb293c4f29e48374fd0db47c3` |
| [2612.01656v1](https://hexagonmath.org/2612.01656v1) | 11:16:21 | Companion transfer for varying elliptic periods does not bound the height of a rational point. | `e418a85009ec13a1848a12657e6af090b6a005f300b0776f9ac96eba648e3bc2` |
| [2612.01666v1](https://hexagonmath.org/2612.01666v1) | 12:15:55 | Fixed tensor and frame, denominator still charged. See GH. | `13c96e8b13fc49856bcc36a46a243657a340d1935941a15b103778c530189e6d` |
| [2612.01670v1](https://hexagonmath.org/2612.01670v1) | 12:16:51 | Truncated Vojta → rational-map bounds. Lattès §5.3 covers elliptic curves. Degree dependence open in §9. | `86a75f7ae8a82267e424c36abb23f616c55ad144bbea550771f6c45f5857bcb4` |
| [2612.01683v1](https://hexagonmath.org/2612.01683v1) | 14:45:35 | Truncated Vojta → support-dependent geometric counts. See G28. | `651c89025e1269e7165f7fa5c604a24fe39af38e027f77ef1c7f861161a6f39f` |
| [2612.01686v1](https://hexagonmath.org/2612.01686v1) | 14:45:51 | Uses 01666 and period inputs for transcendence degree. No arithmetic slope bound. | `6c245192a53867ce16cd04982878ee603468d5b0dc551ec0836063fd41ac1153` |
| [2612.01690v1](https://hexagonmath.org/2612.01690v1) | 14:45:55 | Bounded-degree Vojta → dynamics on projective space. No compact QM orbit comparison. | `e9b154a86a1e77d1a3cae2d9ef3c3e8444a88977aab0a7bc484ddcd135dc99f9` |

### Independent paper checks

**PROVED-FULL** · `exec: false`. The box estimate is an independent check of Lemma 5.3 and Proposition 5.4 `[implication | independent_audit | class]`. The price and packing deductions below are first-pass proofs `[implication | unchecked | class]`. None certifies the geometric inputs.

1. **The box argument survives varying subgroups.** In Goel 2612.01616v1 §5, suppose $N$ cells each pull back into at most $C^{g r_j}$ cosets of a subgroup of $\mathbb Z^8$ of corank $r_j\ge1$, with $C\ge1$. Each coset meets $\{0,\ldots,R\}^8$ in at most $(R+1)^{8-r_j}$ points by choosing coordinate functionals independent on the subgroup’s rational span and projecting the translated coset onto those coordinates. Thus for $R=\lceil 2NC^g\rceil$ the covered fraction is at most $\sum_j(C^g/(R+1))^{r_j}<1/2$. Different directions are allowed. At $N=C=1$, a coordinate slice covers $1/3$ when $R=2$, exactly $1/2$ at $R=1$. Corank zero allows the entire box.
2. **Price of the printed recursion.** For each $g\ge1,d\ge2$ put $r=gd$, $G=8r$, $N=(2G(G+2))^G$. In the [v1.02 source](https://hexagonmath.org/src/2612.01616v1) lines 489, 641, 728, 749, 939 and 1178, $\alpha\le\lambda_0/4\le1/8$, $c_{\rm sm}=\alpha/(2G^2)$ and $c_*\le\sqrt3G/2$. Thus $\varepsilon_0=c_{\rm sm}c_*<1$. Lines 1392–96 give $R_0\ge2N$, $\kappa(r,1)=\varepsilon_0/(8R_0^2)$. Lines 1489–1506 divide the minimum through $gd$ by $dB_{\max}(gd)^2C_{\rm WR}(g,d)\ge1$. The $g'=g$ term of the nontorsion minimum uses $B(0,d)=1$. Consequently
   $$\kappa_{\rm nt}(g,d)^{-1}\ge\kappa(g,d)^{-1}\ge\kappa(gd,1)^{-1}>32(2G(G+2))^{2G}.$$
   For fixed $g$ this exceeds every fixed power of $d$ eventually, even with ideal Szpiro inputs. This is a limitation of **these chosen constants**, consistent with Open Question 6.1. It says nothing against a stronger bound for the actual heights.
3. **A sufficient test for the archive’s HeightGap.** Let the rational-point group have at most $M$ torsion elements, and let `c.canon` induce a positive definite squared norm on the free lattice with minimum $\delta\in(0,1]$ on nonzero vectors. For every subgroup of rank at most $r$ and $T\in\mathbb N$, disjoint open balls of radius $\sqrt\delta/2$ in its real span give count $\le M(1+2\sqrt{T/\delta})^r$. If the printed integer $B\ge\max(M,9/\delta)$, then for $T\ge1$, $1+2\sqrt{T/\delta}\le\sqrt{BT}\le\lfloor\sqrt{BT}\rfloor+1$. For $T=0$ only torsion contributes. This proves both inequalities under those assumptions. For $\mathbb Z$ with norm squared $n^2$, $T=1$ attains the packing bound three, and rank zero tests the torsion factor.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### Stage 1 · Decisions

Apply [the frontier](../wave-20/FIVE_BIN_FRONTIER.md) at `cca0d662`, especially CLM-W3-001/003, CLM-B2-018/019/020/025 and the [TwinGoldFqt audit](astra63_w21_intake_twingoldfqt_stage2_audit.md). Admission authorizes one focused screen only. Referees below are recommendations, with no review or promotion implied. Deferred items receive no recurring compute.

| Candidate and gate | Disposition | Focus or mathematical wake_condition | Referee |
|---|---|---|---|
| G25 · [S0-W](#g25-s0-w-matched-clauses) · `∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P` · `Setting $\kappa_{\mathrm{nt}}(g, d) := \min_{1 \le g' \le g} \kappa(g', d) / B(g - g', d)^2 > 0$ establishes \eqref{eq:ls-nt}.` | **ADMITTED** | Check the small-point coset cover → orbit minimum on geometrically simple compact quaternionic surfaces. Test the surviving height argument with no bad-place contribution. | Carbon |
| J49 · S0-C | **ADMITTED** for custody | Preserve PCVB-C-11 pointers. Match the diagonal-to-off-diagonal hypothesis in row 211 before using the reference. No status promotion. | Carbon, primary text |
| T1 · S0-C | **ADMITTED** for custody | Bind the local product to `29739a67`, and only the repaired quotient to `04b7bf7f`. Distinguish the earlier failed tip from its successors. | Fable, proof scope and pins |
| G25-PRICE · same mechanism, full transfer | **DEFERRED** | Produce a degree-polynomial orbit lower bound for the given ground-field mark and archive metric, with $B=(2d)^{\operatorname{ack}(32,g)}$ absorbing the losses. | — |
| T1-FIBER · S0-C | **DEFERRED** | Derive the actual restricted derivative-fibre trace match below $t-1$ and both weight bounds from the Möbius family, using the actual puncture divisor and the complete mean. | — |
| G28 · S0-X · 01683, Thm 1.2 | **DEFERRED** | Eliminate $\lvert S\rvert+\omega(\mathrm{Disc} K)$ for the polarized surfaces receiving the specified isogenies from $E^2$ and prove $R(d)\le 2^{2^{160}-174}d^2/\log(2d)$. | — |
| GH · S0-X · 01666, Thm 1.1 | **DEFERRED** | Exhibit a rational Hodge projector encoding the actual marked orbit, bound its Betti denominator and frame cost, and deduce the Row 25 height gap for a simple QM fibre. | — |
| S0-C duplicates and source-only updates | **DROPPED** from new work | Unchanged refs, J48, replay optimizations and guard, MO, Waterloo, old Selmer and Turchet claims. Retain pins. | — |
| Remaining Goel consequence edges | **DROPPED** at scope screen | The period and dynamics conclusions in the digest table supply no new priced archive premise. | — |

### G25 S0-W matched clauses

`[implication | unchecked | class]`. Exact unmodified [Row 25](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L359), SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`, and exact [Theorem 1.2(1)](https://hexagonmath.org/pdf/2612.01616v1#page=4) source sentence (TeX lines 338–342, source SHA-256 `f9f32da4cd3f7ed0cbe10971640ec2a71d347c69651ee6d5f859b593b74abc3e`).

```lean
def ForAllData (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, Embedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def LangSilverman : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)

def HeightGap : Prop := ForAllData fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)
```

```tex
\item For every rational point $P \in A(K)$ whose cyclic subgroup $\Z\cdot P$ is Zariski dense in $A$,
\begin{equation}
\label{eq:ls-main}
\hhat_L(P) \;\ge\; \kappa(g, d)\cdot \max\bigl\{\hFal(A),\, 1\bigr\}.
\end{equation}
```

**G25 scope.** Equation (1.4) gives the same lower bound with $\kappa_{\rm nt}$ and the connected cyclic closure in place of $A$ for a nontorsion point. Theorems 1.1–1.2 assume linear stable Faltings height versus the sum of $\log p$ at bad primes over $\mathbb Q$ through dimension $8gd$. Corollary 1.3 invokes [2612.01591v1](https://hexagonmath.org/pdf/2612.01591v1) Cor. 1.2(1), published 06:30:39 before this window, PDF SHA-256 `f04c2b7d61b6c870df25910219f3f4b913d6b150cfb9f67e1c7d971ea48f6e47`, which imports unformalized truncated Vojta. The proposed chain is tame inertia-fixed jets (3.3), perturbed sections (3.6), three-case slope floor (4.2), small-point cover (5.2), box (5.3–4), then Weil restriction (5.5). When both finite contributions vanish, verify that the archimedean floor still pays for the actual mark and that the base change and component order are charged.

On a geometrically simple surface, every nonzero ground-field order endomorphism is an isogeny. Its translate of a nontorsion point is nontorsion, hence cyclically dense. Thus (1.3), **if valid**, gives $m(P)\ge\kappa(2,d)\max\{h_{\rm Fal}(A),1\}$ for the minimum over all such translates in the same symmetric ample metric. The archive’s endomorphism generation is broader. On $E^2$, $(P,0)$ for $P$ nontorsion generates via the two matrix units but its cyclic closure is only one factor. Neither formula supplies `Below`’s bad-prime sum and model bounds, the `OverGround` regulator, or the full embedding comparison. Theorem 1.1 bounds ground-field torsion and does not cover Row 35’s CM-fixed torsion.

**T1** · `[implication | unchecked | class]`. [LongDivisor.lean 260–278, 406–419](https://github.com/primitiveprime/TwinGoldFqt/blob/04b7bf7f1aedc28b256bc3940bcbfdcf972440fe/TwinGoldFqt/LongDivisor.lean#L260-L278) still requires `LongExpansionInput`, including actual block reindexing, conductor, matching and weight data. [Arithmetic.lean 164–172](https://github.com/primitiveprime/TwinGoldFqt/blob/04b7bf7f1aedc28b256bc3940bcbfdcf972440fe/TwinGoldFqt/Arithmetic.lean#L164-L172) takes split, short, long and Euler estimates as arguments. First test the resultant/Pellet signs and the restriction map. Over $\mathbb F_3$ at $T,T-1$, the full mean of $\chi(x)\chi(y)$ is zero, while constant polynomials give $x=y$ and mean $2/3$. This illustrates the module’s stated boundary, without asserting these weights form an admissible paper packet. No signed Artin order or new A₅ separation follows. CLM-B4-017’s matched packets remain indistinguishable by the cyclic data.

**Wildcard limits** · `[implication | unchecked | class]`. G28 uses bounded-degree truncated Vojta, good reduction outside $S$ and extensions unramified outside $S$. Even for principally polarized surfaces its varying-base estimate retains $C'\exp(\varepsilon(|S|+\omega(\mathrm{Disc} K)))$. Fixing the degree leaves the support unrestricted. Geometric counts also give neither Row 17’s plane-model heights nor Row 29’s general effective classifiers. GH controls de Rham coordinates by $C(1+h(b)+\log N+\log(1+B_{\rm Hod}))$ for fixed family, frame and tensor construction. Its §6 leaves $C$ nonexplicit. Replacing a mark by a multiple keeps the same unmarked projector. These scope tests stop both wildcards here.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**BARRIER** · `[theorem | independent_audit | instance]` · `exec: true` for the build record. The failed build is specific to `be2d42ea`. Its successor repairs the elaboration step. The degree loss belongs to Goel’s displayed recursion only. No new mathematical refutation or change to an existing erratum. Gate C delta **0/6**, no new whole file. Tier-2 work stays on the conditional-preprint shelf. Gate D remains **0/6, 0/41**.

## 5. DO-NOT-REDO & KILL CRITERIA

- If only a page pointer, alias, optimizer or build wrapper changes, update custody and stop. On merge or force-push compare the actual new tree again.
- If a proposed transfer uses full CRT independence for a restricted fibre without the trace comparison, stop. Retain the existing pole, Kummer, chart and QM wake conditions.
- If a proof still uses the displayed $N(8gd)$ loss, stop the printed-price claim. Keep fixed-degree geometry separate. Apply the hard freeze to incremental FourTerm degrees, fixed-order Skolem, small solvable Artin/Dedekind and class-group genus moments.

### Proposed watchlist delta

Valid JSON keyed for **merge by repo** at 17:05. Merge each `pinned_refs` map, append only new bridge IDs, and retain every other field and historical ref. Unchanged long-tail replay heads remain in the two baseline TSVs. No watchlist write.

```json
{
  "tier_1_high_priority": [
    {
      "repo": "rain-1/shtuka-quest",
      "pinned_refs": {
        "refs/heads/main": "acaf18f6df59bc74c2bfcf1fab8a71f0060e3751",
        "refs/heads/replication/isogeny-separated-615": "5fbbe61a281dc7639a397f11edb7c4e94d540982",
        "refs/heads/research/first-proof-and-lattices": "f9de83eda75d039e3a07824acac1d4f9f13b74a7",
        "refs/heads/research/three-prime-frobenius": "d4184e2e8da052c8e99abf8147edf963f933ecab",
        "refs/pull/1/head": "5fbbe61a281dc7639a397f11edb7c4e94d540982",
        "refs/pull/2/head": "d4184e2e8da052c8e99abf8147edf963f933ecab",
        "refs/pull/3/head": "f9de83eda75d039e3a07824acac1d4f9f13b74a7"
      }
    },
    {
      "repo": "chrisjlui27/absolute-shtuka-lean",
      "pinned_refs": {
        "refs/heads/liouville": "77405f9362db944831e1b4358890c8e9b91c1a91",
        "refs/heads/main": "d4c56c8c7ca16f3889adf93574dc9371fd18a322",
        "refs/pull/1/head": "77405f9362db944831e1b4358890c8e9b91c1a91"
      }
    }
  ],
  "tier_2_watch": [
    {
      "repo": "jimjamzola/RH-Alpoge-Reconstruction",
      "pinned_refs": {
        "refs/heads/main": "4996191fc9c2e2e988efa2bd8fb6de4dca58b3eb",
        "refs/pull/48/head": "8d779125b14e12140e3b41c40854d9c06f654f06",
        "refs/pull/49/head": "595c0e820ea5303d109ba4723d1c2830ea7d63d8"
      },
      "focus": "JustRH period map, denominator, centered slope and normalization. Third-party PR 48 frame correction remains unmerged, odd N2 conditional. PR 49 PCVB-C-11 adds pointers only. Monitor issues 16, 34, 38, 43 and re-pin on integration."
    },
    {
      "repo": "primitiveprime/TwinGoldFqt",
      "pinned_refs": {
        "refs/heads/main": "67d6ad6bf08ec995e388916cc9f79ba55e717019",
        "refs/pull/1/head": "be2d42ea9749412a031b4939513da741dca2cc65"
      },
      "focus": "PDF SHA-256 8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c. Preserve Proposition 1, Lemmas 1-3, Lang descent, Vandermonde obstruction and q=101 correction. PR 1 draft. Local product passed at 29739a67, full-quotient build failed at be2d42ea. Restricted trace open."
    },
    {
      "repo": "antoine-olivier/alpoge-statements-audit",
      "pinned_refs": {
        "refs/heads/main": "b97ae5f5fcf3f70b278a3c9c53ccc676523cff36"
      }
    },
    {
      "repo": "jconorgrogan/absolute-shtuka-backtest",
      "pinned_refs": {
        "refs/heads/main": "19f067d25fa398df3290e448a37f4e74a9b82dd4"
      }
    },
    {
      "repo": "riccardobrasca/statements_12_07",
      "pinned_refs": {
        "refs/heads/main": "cf33598912f22fb27710f3dc09dba2623aa1c0af"
      }
    },
    {
      "repo": "PrototypeVersions/abcBeale",
      "pinned_refs": {
        "refs/heads/main": "4c0c7f5ea3bed00f772a2c51a0e079d8517b421c"
      }
    },
    {
      "repo": "amosturchet/0812-consequences",
      "pinned_refs": {
        "refs/heads/catalogue/ai-assistance-credit": "fdf4a47255d3457df8d43fdb0cb8ee1cf2d38333",
        "refs/heads/catalogue/contribution-link": "899d22de18ecc7d93767c31c0a042aeb34c97881",
        "refs/heads/catalogue/credit-divider": "100e646718955611bb6b28c31409b8f3eec876d0",
        "refs/heads/catalogue/nitaj-abc-consequences": "0b52ea8f2b9f9962e317c28b9d831589f413f257",
        "refs/heads/expand/roth-mordell-uniformity": "1e491c3d5b9badd1cb9f2d89639e3e013efadf7b",
        "refs/heads/main": "438e4de128f8fa18566e57d7f0d2fa4766ef356b",
        "refs/heads/setup/generate-catalogue": "86a72f65fa0564815a9c02ebe33db5f3001f4815",
        "refs/pull/1/head": "86a72f65fa0564815a9c02ebe33db5f3001f4815",
        "refs/pull/2/head": "1e491c3d5b9badd1cb9f2d89639e3e013efadf7b",
        "refs/pull/3/head": "0b52ea8f2b9f9962e317c28b9d831589f413f257",
        "refs/pull/4/head": "899d22de18ecc7d93767c31c0a042aeb34c97881",
        "refs/pull/5/head": "fdf4a47255d3457df8d43fdb0cb8ee1cf2d38333",
        "refs/pull/6/head": "100e646718955611bb6b28c31409b8f3eec876d0",
        "refs/pull/7/head": "86592b99229ad4e570c4d58fba2b2617c5e6caf7"
      }
    },
    {
      "repo": "rohanarun/alpoge-rh-replay",
      "pinned_refs": {
        "refs/heads/main": "3c375647699e92bb3e6acb1ab90f45830f895843",
        "refs/pull/35289/head": "3023afb406e6081a97e4cff2dfddd11a80ce8d11",
        "refs/pull/35290/head": "f0e4544fe6d84493e7e7c1f7c9415367baaf083f",
        "refs/pull/35291/head": "d673bc04d2fb054d5196d32a73625c4efb66852d",
        "refs/pull/35292/head": "5bca377b7f6ef0b4b35d7f24f4c2bdd1a68f6010"
      }
    }
  ],
  "intake_funnel_v4": {
    "deferred_bridges": [
      {
        "id": "G25-PRICE",
        "ref": "Hexagon 2612.01616v1, Props. 5.2 and 5.4, Thm. 1.2, Q6.1-2",
        "summary": "Conditional small-point coset cover. Dimension 8gd gives superpolynomial inverse constants in the displayed descent.",
        "wake_condition": "For geometrically simple compact QM surfaces produce a uniform orbit minimum on the ground-field mark in the archive metric with losses absorbed by (2d)^ack(32,2), including bad support and model heights."
      },
      {
        "id": "T1-FIBER",
        "ref": "primitiveprime/TwinGoldFqt PR 1 at 29739a67e93861f419594a35a09e26f649c82b6b, LongDivisor.lean and ResidueCharacters.lean",
        "summary": "Concrete local products and puncture budgets. LongFiberValid still requires the restricted trace comparison.",
        "wake_condition": "Identify actual Mobius weights by Pellet and resultants, realize the puncture divisor, and prove traceMatch for j < t-1 and both weight bounds on the restricted derivative fibre."
      },
      {
        "id": "G28",
        "ref": "Hexagon 2612.01683v1, Thm. 1.2(2)",
        "summary": "Conditional geometric PPAV count depends on bad support and discriminant support.",
        "wake_condition": "Remove support dependence on the polarized targets of the E^2 isogenies of degree prime to 30 and prove R(d) <= 2^(2^160-174) d^2/log(2d)."
      },
      {
        "id": "GH",
        "ref": "Hexagon 2612.01666v1, Thm. 1.1, Cor. 1.2, Q6.1",
        "summary": "Degree-free de Rham coordinates retain the frame, base height and Betti denominator.",
        "wake_condition": "Construct a rational Hodge projector encoding the marked simple QM orbit, price its Betti denominator and frame, and deduce the printed Row 25 gap."
      }
    ]
  }
}
```

For the observed 17:08 repair confirmed at 17:11:54, apply this additional merge to the TwinGoldFqt entry only. This preserves the 17:05 observation separately.

```json
{
  "repo": "primitiveprime/TwinGoldFqt",
  "pinned_refs": {
    "refs/pull/1/head": "04b7bf7f1aedc28b256bc3940bcbfdcf972440fe"
  },
  "focus": "PDF SHA-256 8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c. Preserve Proposition 1, Lemmas 1-3, Lang descent, Vandermonde obstruction and q=101 correction. PR 1 draft. Local product passed at 29739a67, complete quotient passed at 04b7bf7f after be2d42ea failed. Restricted trace open."
}
```

The embedded report digest hashes the UTF-8 body through the newline before the final YAML fence. The preflight handback supplies the whole-file SHA-256.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For g >= 1 and d >= 2 the displayed inverse gap exceeds 32(2G(G+2))^(2G), G=8gd. The box and lattice-packing bounds hold under section 1 hypotheses."
  open_assumptions: "Small-point cover and Szpiro premise, degree-polynomial archive metric and model comparisons, restricted-fibre trace and divisor expansion."
  hunches: "none"
  refuted: "none"
  do_not_redo: "Stop at unpriced field amplification or full-quotient independence without restriction. Do not re-audit duplicate heads."
  gate_c_delta: "0/6, no archive file movement"
  research_leverage: "MEDIUM — a concrete conditional QM route with a quantified degree loss and newly isolated Lean arithmetic."
  audit_needed: "Carbon on G25 and J49 primary-text scope. Fable on T1 revisions and theorem arguments. No downstream promotion."
  next_attack: "Test Goel Proposition 5.2 on the Zarhin construction for a simple compact QM fibre with zero finite-place gain."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_intake_1705z_nonbrox.md (body) bc05c8b7c38c7e278f20a5ae24d84d4e375e45d8e81d6df73772d82ce4af2df3"
    verifier: "tools/land_result.py d1388008134ce8f0018e1265221b3f680f9036703557d99b409583b6aa53f8e9"
    inbox: "none"
```
