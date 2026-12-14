# 11 am external intake · Dexter and JustRH · Stage 1 conceptual and false-negative review · Fable

Review seat under *intake_funnel_v4* *(private archive)* (`92b2253`, unchanged at the pin). **No wall closure. Gate C stays at 1/6 kernel anchors and 3/41 Tier-1 paper, with zero credit for external preprints. Gate D stays at 0/6.** No Lean build, no tracked edit, nothing from either snapshot executed.

**Pins.** Repository `d871562a8679ee9e4a8a76c2b01aadfa886f9991` at the final pass. Sheet `intake_11am_stage1_dexter_justrh_v4_0517z.md`, SHA-256 `3ebb95a3f4f339f847412c90a9082d741bc74fd20c815f7d2b75b93710f2ebb2`. **D** is [cole-dexter/absolute-shtuka](https://github.com/cole-dexter/absolute-shtuka/tree/098bf2fe368b8a18e45175a13b8e16b3735e8bf1), `8592013ab8c4` to `098bf2fe368b`, paths under `research/`. **J** is [JustRH PR 48](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/pull/48), base `4996191fc9c2`, head `8d779125b14e`, file `manuscript/sec11_lifts.tex` at the head. The yardstick is C1 and W1 to W3 of [dream v2](../wave-20/fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L237-L264), the [frontier](../wave-20/FIVE_BIN_FRONTIER.md#L72-L73) and [Wall 3](progress_validation_wall3.md#L55-L102).

## 0. Verdict

**Answer to the first question.** D1 is a clean local repackaging, and D2 is a worked instance of the manuscript's local stage plus two restricted comparison lemmas. Neither supplies a scale, an orientation or a marking, and both stop at the wall where the manuscripts stop: the global obstruction is assumed, not produced. One thing is new for us: the restricted lemmas show where the cost of the manuscript's scale sits, namely in the carry slot (Section 1.3).

| Item | Sheet | This review | Reason in one line |
|---|---|---|---|
| D1 `jets/JET-PUSHOUT.md` | S0-X #1 ADMITTED | **DEFERRED** | Its own kill test is answered at source (L207–L209); functorial, so it cannot hold a marking |
| D2a cubic probes: `CUBIC-JETS`, `CUBIC-TORSOR`, `CUBIC-WRONSKIAN`, `SQUARE-PROBES` | S0-W Wall 1 / S0-X #2 ADMITTED | **DEFERRED** | One orbit, three-term case; conclusion conditional on the external obstruction and already implied by abc |
| D2b `WITT-DEGREE`, `MASK-BUDGET` | inside D2 | **ADMITTED**, S0-X #2 only | Unconditional, of comparison type; they locate the cost in the second Witt slot |
| D2c `EULER-LENGTH`, `ORDINARY-LOG` | inside D2 | **DEFERRED** | Lattice strand of commits 1 and 2, not the Wronskian; global parts conditional |
| D3 JustRH PR 48 | S0-C ADMITTED | **ADMITTED, closed on this diff** | The fix is correct; the PR is open and unmerged; the staged tree is at `main` |
| D4 `MATRIX-PROFILE` | DEFERRED, pending this review | **DEFERRED** as `DEXTER-MATRIX-PROFILE` | Standalone unconditional calibration lemma, the one item of the IR72 class |
| D4 `SQUARE-PROBES` | DEFERRED, pending | **moves to D2a** | Hub: it defines the hypotheses (3), (4) that D2b cites |
| D4 `CONTACT-ATLAS` | DEFERRED, pending | **DEFERRED** | Fixture and control for the open Test 1.4; its global part is abc |
| D4 `FOUR-HALVES` | DEFERRED, pending | **DROPPED** | An identity equivalent to qualitative rational abc; dominated by B337 |
| D4 `ABSOLUTE-CANDIDATE` (+8), `JET-TRANSFER` (+2), `FIXED-ORBIT` (+2) | DEFERRED, pending | **DROPPED** as mechanisms | The first is the author's limit register; the others are pointer sentences |
| D5 viewer; replay PR 35289 | DROPPED | **DROPPED** | Prior internal record exists (Section 1.5) |

Astra's focused audit of D1 to D3 ([report](astra63_w21_intake11am_stage1_dexter_justrh.md), errata L187) reaches the same three decisions with 24,647 checks. I froze my calls at `05:36:23Z` before opening it (Section 7). The D4 calls, the reading against C1 and items 4 to 8 of the funnel check are this seat's.

## 1. LOAD-BEARING PROVED

### 1.1 Stage 0 reconciles `[computation | independent_audit | instance]`

D: three commits (`896d789`, `12f7ac9`, `098bf2f`), 53 paths, +4,263/−32. J: two commits, one path, +19/−10, merge base equal to the pinned `main`. Both agree with the sheet. Counted by script, the D buckets are 15 notes, 5 Lean files, 10 `check_*.py`, 1 viewer verifier, 13 `docs/`, 2 `tests/` and 7 README or index files. The sheet has 16 viewer and test paths and 6 index paths; the total is the same. Astra's §1.11 has the same correction.

### 1.2 D1 against the three data `[implication | unchecked | class]`

**What it is.** For good reduction at $p\ge5$ the reduced jet group of order $m$ is $(E_0\times W[m])/\operatorname{graph}(-\chi_m)$ with $\chi_m\colon\ker V_E^m\to W[m]$ (D `jets/JET-PUSHOUT.md`, (1), (2), (8)). At $m=1$ this is a classical identification: $\operatorname{Ext}^1(-,\mathbf G_a)$ of an abelian variety is the Lie algebra of its dual, Verschiebung acts on it through the differential of a Frobenius, which is zero, so every extension of $E_0$ by $\mathbf G_a$ splits after pullback along $V$ and is classified by $\operatorname{Hom}(\ker V,\mathbf G_a)$. The addition over our Buium block [B350](../../wiki/pages/10-verified-building-blocks.md#b350-buium-wronskians-at-the-bad-primes) is the statement on finite group schemes at supersingular primes, where all geometric point values of $\chi_m$ vanish. I re-derived (9) at $p=5$ by hand from $\ell(z)=\sum_k\binom{3k}{k}576^kz^{6k+1}/(6k+1)$. Astra audited all $m$.

**Why it holds none of the three data.**

- *Marking.* The gluing does not involve a point, and it is functorial in the lift, so the class of a point is carried equivariantly under endomorphisms: no representative of a unit orbit is singled out. [(W3.5)](progress_validation_wall3.md#L83-L102) asks for mass at one representative of a unit orbit. Astra's §1.2 reaches the same end from the other side: the unmarked gluing has every depth. D's "mark" is a rational point, C1's marking is a choice inside a unit orbit; the two words should not be merged in the index.
- *Scale.* An isomorphism of group schemes over one residue field prints no threshold. The author says so: the functions (7) are "local in $p$" and the note supplies no "uniform bound on the summed height contributions over different primes" (L207–L209).
- *Wall 1.* On a torus Verschiebung is an isomorphism, $\ker V^m=0$ and the jet group is split by the Teichmüller lift. The D1 invariant is identically zero on the group in which the unit points of Row 18 live. What a Wall 1 argument has to control there is the carry of addition, which D1 does not touch.
- *The sheet's kill test* ("no integral comparison, norm inequality, or transfer beyond elliptic/cubic curves") is answered by L207–L209 and by the limit register (`foundations/ABSOLUTE-CANDIDATE.md` L3: "leaving the global assembly and height comparison open"). Hence DEFERRED.

### 1.3 D2 in three strands, and where the scale is paid `[implication | unchecked | class]`

**(a) Cubic probes.** `heights/SQUARE-PROBES.md` L125–L130 gives $D_n=o(n^2)$ on the orbit of $(-15/4,183/8)$ on $Y^2=X^3+576$, assuming the finite obstruction of the abc manuscript. I read that theorem at source (`abc_main.tex` L769–L814, staged build `107a6026…`): for every large $k$ it asserts the existence of $N$, $H_{\min}$ and $\Lambda$. The same conclusion follows from the abc inequality by the author's own account (`orbits/FIXED-ORBIT.md` L3), so no clause of the archive moves. The twelve notes contain no occurrence of "circuit", "four-term", "unit equation" or "S-unit" (grep). The sheet's relevance to Row 18 nonsplit circuits has no support in the text; the value of (a) is a worked two-slot instance for the Wall 1A dissection.

**(b) Restricted exclusions.** `heights/WITT-DEGREE.md` (2), (3) and `heights/MASK-BUDGET.md` (3) are unconditional. I re-derived both constant chains: $0.23+27/(k\zeta)\le\tfrac12$ at $k\ge100/\zeta$, then $\sum_j\gamma_j\le\frac{6+\zeta}{\zeta}\frac{\Lambda}{\Lambda-1}N$; and $\zeta\sum_it_i\le14\sum_is_i$. Both are lattice covolume and product-formula arguments. In the terms of C1 they are comparison statements; they produce no scale.

**(c) What they say about scale.** `Scale.lean` at `openai/math@0a7d702` (fetched, SHA-256 `038e53a9…c201`) has $S\ge10^{10}$, list length $N=\lceil e^{1000nS^{200}}\rceil$ and separation $1+64S\lceil e^{100nS^{200}}\rceil$, as D quotes (L142–L148). So $\log N\ge10^{2003}$ already at $n=1$. WITT-DEGREE (3) excludes lists longer than $\frac{7\Lambda A_0}{\zeta(\Lambda-1)}\big(1+\frac{8}{\rho-\sigma}\big)^f$ when the certificates have second-slot degree at most $\sigma T$, for any $\Lambda>1$ and with $k\ge100/\zeta$ only. With D's parameters at $M=300$ ($k=100M^2$, $f\le4k+5$, $A_0=3(8k/\rho)^f$, $\sigma=\rho/2$, $\Lambda=2$) this is $\log L\approx1.9\cdot10^9$, polynomial in $M$. **For low second-slot degree the excluded list is short and needs no separation beyond a fixed ratio; the separation $e^{100nS^{200}}$ and the growth of $k$ with the scale are paid above second-slot degree $\rho T$.** The real certificates lie there (L119, and SQUARE-PROBES L134).

**Reading.** [Dream v2 §3.4](../wave-20/fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L282-L294) predicted that an arithmetic Wronskian argument "cannot be linear algebra over a kernel; it has to be an estimate for carries". WITT-DEGREE is linear algebra over a kernel, and it ends exactly where the carry slot begins (its example $(Y-1)^{a+1}$, L69). This is the first external confirmation of that sentence, and it says where the cost of the manuscript's scale sits.

### 1.4 D3: the fix in PR 48 is correct `[theorem | independent_audit | instance]`

- **Lemma (L605–L620).** With $\mathcal T(G)=G((DY)_{[n]})\det((DY)_{[n]})^k$ (L553–L561) and $M(D)=g^{\mathsf T}D(g')^{-\mathsf T}$ one has $\mathcal T(G)(M(D),(g')^{\mathsf T}Y)=\det(g)^k\,\mathcal T(g\cdot G)(D,Y)$. For the entrywise pairing the transpose of $M$ is $E\mapsto gE(g')^{-1}$, and $\langle P\circ M,f\circ M^{-\mathsf T}\rangle=\langle P,f\rangle$ (test on $f=e^{\langle E,D\rangle}$). So the series has to move by $f(g^{-1}Dg')$, as the new text says. The old $f(g^{\mathsf T}D(g')^{-\mathsf T})$ is right only for orthogonal frames: $n=n'=1$, $G=X^2$, $f=D^2/2$, $g=2$ gives 16 against 1.
- **Definition (L59–L71).** Read literally, $F\mapsto F(\gamma^{-1}X)$ is a left action, and the proof of the edge lemma (L82–L86) already uses the literal reading. The old gloss (row action, that is $F(g^{-\mathsf T}X)$) would make $\rho_{j,c}$ of L98 an anti-homomorphism. The new text removes the gloss; basis independence follows from $P_{gU}(X)=\det(U_s)^hP_g(U_sX)$.
- **Frame change (L622–L626).** By the coordinates of L148–L158 an even position gives the series $f(A^{-\mathsf T}DB^{\mathsf T})$; the lemma with $g=A^{\mathsf T}$, $g'=B^{\mathsf T}$ gives the factor $(\det A/\det B)^{w_{j+1}}$. At an odd position the substitution $D\mapsto ADB^{-1}$ agrees with the coordinates, but the transfer itself is still Hypothesis (N2) (L632–L638).
- **Normalisation sentence (L104, second commit).** With $k(\lambda)=\lambda(N)$, the hypotheses of the covariance proposition (`sec7_chain.tex` L235–L245) and the two powers of $\chi$ in L368–L372, the residual exponents are $c_*-c_j$ and $c_j-c_*$ with $c_*=N_{j+1}/2+a_j$, respectively $N_j/2+a_{j+1}$. Confirmed. The two expressions agree exactly when $t$ is odd, which is the even-rank hypothesis of that proposition. The sentence turns an implicit normalisation into the condition $c_j=c_*$ on the step character; whether (N1) provides such a character is outside the diff.
- **Custody.** PR 48 is open and unmerged, opened by a third-party account on 13 December at 01:40Z; upstream `main` is still `4996191` (API read at about 05:45Z). The staged working tree is at `main`, so a direct read returns the text before the fix; everything above is an object read at `pr-48`. Our *WIDTH* *(private archive)* and *FRAME* *(private archive)* notes use §3, §13 and §14 of the other manuscript directory, not §11. A grep for `sec11_lifts`, `r1:def:H`, `frame-even` and "Definition 11.3" over `attacks`, `wiki/pages`, `history` and `tools` finds only the two Stage 1 reports and errata L187. The phrase "inverse transpose" in the Phase 2 lab (Round 4 L119, Round 10 L1272) concerns dual bases and another contraction. **No import of the old substitution.**

### 1.5 D4: false-negative audit `[computation | unchecked | instance]`

All four primary D4 notes are new files. No unconditional wall-facing theorem of the IR69 kind is among them. One standalone lemma of the IR72 kind was deferred without a mathematical wake condition, and one file was binned away from the cluster that depends on it.

| File | Content | Call |
|---|---|---|
| `heights/MATRIX-PROFILE.md` | (1) $0\le G_\infty(t)+\sum_pG_p(t)\le t\,(\log(F/\sqrt m)-h_\wedge/m)$ for every primitive integral matrix, with exact slope at $t\to0$ (L24–L36). (2) Rank and determinant are the two ends of one profile (L38–L42). (4) For one mark every fixed $t$ passes automatically, $0\le F_n(t)\le2n^{-t}$, and only at $t=1/h_n$ is the test equivalent to the excess $E_n=o(n^2)$ (L90–L109). (5) Without the subtraction the measurement is $\asymp n^2$ (L113–L127). Elementary and unconditional. By D's reduction (L20) this is the matrix case of the tensor comparison A.1; I did not check that reduction against the Adelic text. I verified (1), (2), (4). | **DEFERRED** `DEXTER-MATRIX-PROFILE`, wake condition in Section 5 |
| `heights/SQUARE-PROBES.md` | Defines the two bounds (3) and the Taylor matrices (4) that WITT-DEGREE L16 assumes and from which MASK-BUDGET L9 takes its notation; carries the conditional theorem and the finite version | **Not a D4 item.** It travels with D2a and D2b |
| `jets/CONTACT-ATLAS.md` | $\operatorname{length}_p\mathcal D_n=m_p-\mathbf 1_{p\nmid m_p}$ (2); 46 verified primes at $n=21$ (L93); no fixed number of digits determines the Euler image (L67), which our [B352](../../wiki/pages/10-verified-building-blocks.md#b352-fixed-finite-sets-of-primes-and-conductor-recovery) covers in substance; the global rate is conditional on abc | **DEFERRED**, wake condition in Section 5 |
| `heights/FOUR-HALVES.md` | Exact identity (3) $\exp(\Delta_\theta)\asymp(H/R_\theta)^2$; a bound on $\Delta_\theta$ is equivalent to qualitative rational abc (L83). Same kind as [B337](../../wiki/pages/10-verified-building-blocks.md#b337-the-three-point-area-bound-and-rational-abc) | **DROPPED**, dominated |
| `foundations/ABSOLUTE-CANDIDATE.md` L3–L10 | The author's limit register: "We still lack an intrinsic proof of that obstruction"; "The candidate still needs its own global comparison" | **DROPPED** as a mechanism; cite it as the limit register |
| `jets/JET-TRANSFER.md` L11, `orbits/FIXED-ORBIT.md` L3 | Pointer sentences | **DROPPED** |

**Why MATRIX-PROFILE is the one to keep** `[implication | unchecked | class]`. The first half of (4) holds for every matrix and at every place. Let $G_p^{\mathrm{red}}$ be $G_p$ with each positive Smith exponent replaced by one, $\rho_p$ the rank modulo $p$ and $x_j=\sigma_j/\sigma_1\le1$. Since $\rho_p\le\sum_jp^{-ta_{p,j}}\le\rho_p+(m-\rho_p)p^{-t}$ and $(1+t/2)q=t$,
$$
0\le G_p(t)-G_p^{\mathrm{red}}(t)\le\log\Big(1+\frac{m-\rho_p}{\rho_p}\,p^{-t}\Big),\qquad
0\le G_\infty(t)=\tfrac t2\log\tfrac1m\sum_jx_j^2-\big(1+\tfrac t2\big)\log\tfrac1m\sum_jx_j^{q}\le\big(1+\tfrac t2\big)\log m .
$$
So at a fixed placement the whole left side of (1) is at most $(1+\tfrac t2)\log m+\sum_{p\mid\Delta}\log(m/\rho_p)$: a count of primes that sees neither depth nor height. This is the matrix shadow of C1 (S): a fixed auxiliary parameter records which primes divide, and depth appears only when the parameter follows the height. The [Wall 3 interface](progress_validation_wall3.md#L83-L102) is a statement about depths.

**Prior coverage the sheet does not cite.** The *22:06Z open-source search* *(private archive)* had screened commit `896d789` (EULER-LENGTH, MATRIX-PROFILE, the Lean estimate), replayed four contacts modulo $p^{20}$ and noted that the parameter-dependent estimate "still needs a bound on the excess". *FRAME.md L49* *(private archive)* records D5's replay PR 35289 as a proof edit of a flat-base-change step with no new period comparison. Both support the sheet's calls; neither was found by Stage 0.

### 1.6 Scratch replay `[computation | unchecked | instance]`

`intake11am_scratch_check.py` (standard library, SHA-256 `791dbbb69b39e221a02d353c41d3ccefac16eb44518e298f95fc14c542a2ebbe`, kept outside the repository): 31,229 checks and 5 of 5 mutants rejected. It covers the 16 against 1 instance and the transpose of $M$ on 200 random rational frames, the residual exponents with the parity condition, MATRIX-PROFILE (1), (2) on 400 random primitive $2\times b$ matrices and the two bounds of (4) with the 181 term at $n=21$, the two bounds of the lemma in Section 1.5, the sandwich $\lfloor m/2\rfloor\le m-\mathbf 1_{q\nmid m}\le\tfrac52\lfloor m/2\rfloor$, the constants of FOUR-HALVES, the WITT-DEGREE chain and its binomial limit, the two list lengths of Section 1.3 (c) and the four coefficients modulo 5 behind (9).

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **Scale beyond `Scale.lean`.** D fits the manuscript's conventions with $s=10^6$, $k=\lceil e^{S^{225}}\rceil$ and a channel count $n\ge F^2$, $F=4k+5$ (SQUARE-PROBES L142). Under that reading $\log N$ is exponential in a power of $S$ and the restricted list is shorter by one exponential. I checked `Scale.lean` only, not `Seed`, `Probes` or `Certificate`.
- **D2a.** Everything global is conditional on the external obstruction. The step from two slots to Witt length $10^6$ (truncate, raise to $p^{s-2}$, L140) reads no further slot; I read it and did not replay it.
- **D2c.** The local length identities were audited by Astra. The global statements rest on Theorem 11.2 of the Vojta manuscript, a Tier-2 text.
- **Lean.** The five new files contain no `sorry`, `axiom` or `native_decide` token. They are hypothesis-carrying skeletons (group identities, exponent arithmetic, finite summations); none was compiled, here or by Astra.
- **Astra's new deductions** (its §§1.2, 1.4 to 1.6) are tagged unchecked there. I read §1.2 and did not audit it.

## 3. HUNCHES & UNEXPLORED BRIDGES

1. **MATRIX-PROFILE is a thermal height.** For Smith exponents $(0,a)$ at $p$, with $\ell=a\log p$ and $\lambda=1/t$, $G_p(t)=t\big(\tfrac{\ell}{2}-\lambda\log\cosh\tfrac{\ell}{2\lambda}\big)$: the finite gap is $t$ times the Weil height minus the thermal height of [dream v2 §3.5](../wave-20/fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L296-L298) (algebra, in the scratch check). With the lemma of Section 1.5, the scale datum of C1 seen from A.1 is a temperature tied to the height. Hunch: the same insensitivity holds in every tensor degree of A.1, the matrix being degree two. Test: the example $\operatorname{diag}(1,p^a)$ of the Adelic manuscript in degree three.
2. **Test 1.4.** D `heights/CUBIC-TORSOR.md` L111–L145 shows that on rational marks a split and an inert prime read the same first-jet digit $\ell_\eta(Q)/p$; the difference lives in the fibre direction. For [Reformulated Test 1.4](../../wiki/pages/09-open-problems-queue.md#L186) this suggests no inert gain at order one on point values. Use it as the order-one control before paying for higher jets on $y^2=x^3-2x$.
3. **A second witness for BROX-IR72.** The quadratic family of `deformation/ORDINARY-LOG.md` forces coefficient one on the different term. It is a candidate tightness witness for the bounded-degree discriminant coefficient of Row 39. Not derived by me.
4. **Beyond $\sigma<\rho$.** (3) is the case $\sigma<\rho$ of a statement whose full form is the finite obstruction ($\sigma$ up to $C_*=8$). The proof uses $\sigma<\rho$ once: a monomial of second-slot degree $\beta$ spends $p\lvert\beta\rvert$ of the weight budget $\rho Tp$ (L56). The open step is any bound at $\sigma\ge\rho$, where that extraction leaves no ordinary vanishing.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- **My own test in dream v2 §3.6 fails as stated** `[counterexample | unchecked | instance]`. I predicted that the list version of the obstruction "should need no digit layer". Hypothesis (i) of the theorem is $\lVert z_i\rVert_\infty\le\exp(2H_i/k)$ (`abc_main.tex` L777–L783), D's instance needs digits in base $\lceil e^{h/k}\rceil$ to meet it (SQUARE-PROBES L55), and (3) is exponential in the number $f\le4k+5$ of digit coordinates. The digit layer belongs to the list version. What the low-degree regime removes is the separation and the growth of $k$.
- **Sheet, D2: "directly relevant to Wall 1 `T_4 -> T_3` and Row 18 nonsplit circuits".** No support in the text (Section 1.3 (a)). Astra's Row 02 paragraph concurs.
- **Concur with Astra (errata L187).** D1 as a source of Wall 3 mass is refuted in scope; I reach it by equivariance (Section 1.2). MASK-BUDGET fails for arbitrary set maps (its 29 against 28 instance); I checked the mechanism only: the proof at L57–L62 uses linearity, and a set map may vanish on the difference lines while being linear on the target line.
- **Erratum to my dream v2 provenance table:** the line counts of `atg_main.tex` and `abc_main.tex` are swapped (they are 8156 and 7129). The digests are right.
- **Coordinator erratum candidate, tracked ledger untouched.** `fable_w21_intake11am_d4_c1` | Dream v2 §3.6 test that the list version needs no digit layer; D2 as relevant to Row 18 nonsplit circuits; A.1 at a fixed placement as a test of depth | **REFUTED or QUALIFIED in the stated scopes** | The list theorem carries the digit parameter (L777–L783); the delta has no circuit statement; the matrix gap at fixed $t$ is at most a count of primes | Sections 1.3, 1.5 and 4.

## 5. DO-NOT-REDO & KILL CRITERIA

- **D1 · DEFERRED · wake_condition:** a sum over primes built from $\chi_m$ with a product-formula identity or inequality, upstream or ours; or a Wall 3 step that needs the first Smith depth at primes of $p$-rank zero in a form the formal logarithm does not give. If only kernel ranks or point values are offered, stop. Compatible with Astra's condition.
- **D2a · DEFERRED · wake_condition:** an independent proof of the obstruction restricted to the Taylor rows (4), the "smaller target" of SQUARE-PROBES L132; or the Wall 1A dissection asks for a worked two-slot instance.
- **D2b · ADMITTED, one S0-X slot, no S0-W slot.** Two seats have read the proofs. The one remaining test is hunch 4. Stop at the first instance of the L69 kind, a high power of the translated second slot that hides a unit.
- **`DEXTER-MATRIX-PROFILE` · DEFERRED · wake_condition:** the first Wall 1B or Wall 3 step that applies the tensor comparison A.1, or the joint frame of WIDTH, to one global mark at a fixed auxiliary parameter. Then import (1), (2), (4): a fixed parameter reads ranks and passes automatically, and depth is visible only at $t\asymp1/h$, under the $n^2$ bulk of (5).
- **CONTACT-ATLAS · DEFERRED · wake_condition:** a run of Test 1.4 or an attack on the fixed-orbit estimate. Fixture: the 46 primes at $n=21$.
- **D2c · DEFERRED · wake_condition:** the event of `BROX-IR72`.
- **D3:** closed on this diff. Re-pin when PR 48 is merged, closed or force-pushed. Reject any step that uses the old series action or treats (N2) as proved.
- **Do not** repeat the proof audits of D1 to D3, read the staged J tree without a ref, or admit a note whose last paragraph answers its own kill test.

## 6. Funnel v4 on this sample (ten lines)

1. **Recall: fixed.** Both deltas reconcile to the path. In the Brox pilot four counts did not.
2. **Limit register first: fixed in part.** The sheet quotes the dependence on the external obstruction from `RESEARCH.md`. The second limit register, ABSOLUTE-CANDIDATE, was binned as a D4 mechanism.
3. **S0-C: worked.** D3 cost one diff and no compute, and the correction is real. Custody still needs the ref (line 9).
4. **Grouping: not fixed.** Items were cut by file-name topic. By commit and by "defines, cites" edges, SQUARE-PROBES belongs to D2 and EULER-LENGTH, ORDINARY-LOG to the lattice strand. Tweak: group by commit and citation graph.
5. **S0-X admission: not fixed.** D1's kill test was answerable from its last paragraph. Tweak: run each S0-X kill test against the item's own scope paragraph before admitting it.
6. **S0-W relevance: not fixed.** "Row 18 nonsplit circuits" has no sentence behind it. Tweak: an S0-W line names the archive clause and the source sentence that touches it.
7. **DEFERRED: not fixed.** "Pending this review" is a queue marker. Tweak: the wake condition is a mathematical event, as in Section 5.
8. **Prior coverage: missed twice.** Tweak: grep `history/` and the errata for the delta's commit hashes and file names before Stage 1.
9. **Custody.** Stage the tree at the audited ref or write "object reads only"; record the state of a PR (open, unmerged, third party) and re-pin on merge.
10. **Stage 2, sources without Git.** Pin by identifier, version and PDF digest; the delta is the version diff; the limit register is the abstract, the hypothesis list and the "what remains" section; apply lines 5 to 8 unchanged. Not measured here: the 14 zero-delta repositories (no snapshot staged) and a population recall rate.

## 7. Provenance and disclosures

- **Read in full:** the sheet; D `JET-PUSHOUT`, `CUBIC-JETS`, `CUBIC-TORSOR`, `CUBIC-WRONSKIAN`, `SQUARE-PROBES`, `WITT-DEGREE`, `MASK-BUDGET`, `EULER-LENGTH`, `ORDINARY-LOG`, `MATRIX-PROFILE`, `FOUR-HALVES`, `CONTACT-ATLAS`, the five Lean files and the small diffs; J: the full diff and L5–L202, L353–L372, L545–L640 of §11 at the head, L147–L182 and L233–L262 of `sec7_chain.tex`. **Not read:** the ten `check_*.py`, the viewer, `formal/README.md`, the rest of J.
- **Outside reads.** Two read-only API calls for the state of PR 48 and of upstream `main`; one raw fetch of `Scale.lean` at `openai/math@0a7d702`. No write of any kind.
- **Independence.** Calls frozen in a scratch note at `05:36:23Z` (SHA-256 `6ba72a30…6cfa`). After that an internal-import grep displayed lines of Astra's report and of errata L187; I then read Astra's §§0, 1.2, 1.11, 2 to 5. No call changed. Taken from Astra and marked as such: the 29 against 28 instance and the QM transfer. The reword of Section 1.3 (c) from "one exponential" to the present text came from my own recheck.
- **Guarded reading and moving HEAD.** Repository text was read through the standing line filter; withheld and not shown: four lines of `formal/OrbitBalance.lean`. Start `92b2253`; `0edba16`, `db80a2a`, `2050d04`, `88a3c0c` and `d871562` landed during the seat, and none touches the funnel file.
- **Time.** `05:17Z` to `06:10Z`, one context compaction. **Seal.** The `report` digest is the SHA-256 of this file with that slot set to 64 zeros; the `inbox` digest is the plain SHA-256 of the entry.

### EE Feedback

- **Helped:** 0.34 s at `--speed instant`, no degraded flag; it returned errata `ext_audit_a` (the Dexter multiplier is trivial) and Test 1.4 of page 09, the two priors that set the bar for D1.
- **Missing:** C1 and W1 to W3 of dream v2, B350 to B352 and the 22:06Z search record that had already screened commit `896d789`; index delta commit hashes and upstream file names so that prior coverage surfaces.

```yaml
completion_record:
  proved: "[theorem | independent_audit | instance] PR 48 even-frame lemma, definition and frame change are correct; old action gives 16 against 1; residual exponents c_* - c_j and c_j - c_* confirmed, with t odd. [computation | independent_audit | instance] Both deltas reconcile (53 paths, +4263/-32; 1 path, +19/-10); buckets are 15/5/10/1/13/2/7. [implication | unchecked | class] D1 is functorial, hence holds no marking, and is trivial on tori; WITT-DEGREE and MASK-BUDGET constant chains re-derived; at a fixed placement the matrix gap of A.1 is at most (1+t/2) log m + sum over p | Delta of log(m/rho_p), which sees neither depth nor height. 31229 scratch checks, 5/5 mutants."
  open_assumptions: "The external finite obstruction; D's fit of k, s and n to the Lean conventions beyond Scale.lean; Hypothesis (N2) and the existence of a step character with c_j = c_*; Theorem 11.2 of the Vojta manuscript; Astra's unchecked new deductions. No Lean file compiled."
  hunches: "MATRIX-PROFILE as the thermal height of dream v2 3.5, with the same insensitivity expected in every tensor degree of A.1; CUBIC-TORSOR as order-one control for Test 1.4; ORDINARY-LOG's quadratic family as a second witness for BROX-IR72; a bound at second-slot degree sigma >= rho."
  refuted: "[counterexample | unchecked | instance] My dream v2 3.6 test: the list version of the obstruction already has the digit layer (abc_main.tex L777-L783). Sheet: relevance of D2 to Row 18 nonsplit circuits (zero occurrences); sub-bucket counts 16/6. D1 as a source of Wall 3 mass (concur with errata L187). Line counts of two manuscripts swapped in my dream v2 table."
  do_not_redo: "Do not re-audit the proofs of D1 to D3. Do not give D2a an S0-W slot. Do not read the staged J tree without a ref. Do not admit an S0-X item whose scope paragraph answers its kill test. Do not use A.1 at a fixed placement to bound a depth."
  gate_c_delta: "0/6 and 0/41 from this seat. Gate C stays at 1/6 kernel anchors and 3/41 Tier-1 paper, zero external credit. Gate D stays at 0/6."
  research_leverage: "MEDIUM - one deferred lemma recovered with a wake condition and generalised in two lines, one admission downgraded at source, the cost of the manuscript's scale located above second-slot degree rho T, five funnel tweaks before Stage 2."
  audit_needed: "A second reader for the lemma of Section 1.5 and for Section 1.3 (c). Coordinator ruling on the D1 downgrade, on the bridge id DEXTER-MATRIX-PROFILE and on funnel lines 4 to 8. Seed, Probes and Certificate of the Lean release against D's fit."
  next_attack: "Test the fixed-placement insensitivity in tensor degree three on diag(1, p^a); then the first bound at second-slot degree sigma >= rho. No dispatch on D1 or D2a until a wake condition fires."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_bedrock_w21_intake11am_stage1_dexter_justrh.md dde2f5ef43ffcef5bbabc676bb0094a31d30e692bb797a150df1681014386228"
    verifier: "none; no standalone verifier was requested, the scratch check and its digest are in Section 1.6"
    inbox: "wiki/inbox/20261213-122500_fable52-w21_intake11am-dexter-justrh_d1f4.md ba7967c3bf72e2a9ca4f6475f2e120ad52e824466220f728b7b6a90b99d20274"
```
