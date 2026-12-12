# Opus 5.5 cross-family Dual-List audit, Wave 20: Twin A's wild decoder, Lane 3's R-W pair and degree-4 transport, Lane 1's Voronoï counterfamily, R-J law and 41959 edge, and Sol's lifting deductions

This is the second-family (Opus 5.5) Dual-List audit of five pinned Wave 20 inputs:
- Twin A's clean room at `b29ce42dd2027cff1ba1e4ce26c8e29f76f511b0`;
- Lane 3's two-fibre, degree-4 and R-W report at `16deeb9cff653532405345be933134f74f142eef`;
- Lane 1's joint-zeros report at `030196b1062b6039ebf1e94b10970c57665b9ac7`;
- Lane 1's Voronoï, R-J and 41959 report at `66658946a676b4913318c99ed6671af79f4bb3d5`;
- Sol's two deductions in the Lane 2 sparring-3 report. I audited the working copy, which is byte-identical to its blob in `28c7f5ec27309a21ca134af69906432f769dde36`.

Method:
- Every recomputable claim was recomputed with code written for this audit.
- Twin A's and the lanes' checkers were only replayed, never imported.
- The R-W lattices come from an independent valuation engine, and the Lane 1 analytic values from independent PARI/GP 2.17.4 runs.
- No `lean`, `lake` or `leanchecker` command was run, and nothing under `.lake` was read.
- The H4 firewall held. The only modular forms built have level 1 or 2. No file under `attacks/h4_blind/` or the Twin B frontier was read, and neither were the files of the H4 commits `e529b90` and `0325d05` or of the Twin B commit `b1f980e`.
- The sealed holdout H1 was neither evaluated nor written. A count-only denylist scan, loaded at run time, finds no H1 spelling in the three deliverables.

| Block | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| 1 | Twin A `b29ce42` (B0, B1, B2, B5, `boundary.py`) and Lane 3 `16deeb9` (R-W, degree-4 transport, Cluster 7) | 23 | 21 | 2 | 0 |
| 2 | Lane 1 `030196b` (§1.1, §6, §6.1) and `6665894` (B1, B2, conductors, both replays) | 21 | 20 | 1 | 0 |
| 3 | Sol's covering law and delocalization bound (`28c7f5e` copy, §1 and §3) | 8 | 8 | 0 | 0 |
| **Total** | | **52** | **49** | **3** | **0** |

**Verdict.** There are no refutations and no errata; every recomputed number matches. Highlights:
- **R-W.** The same-field pair over $\mathbb Q_3(\rho)$, $\rho^6=3$, is real. An independent lattice engine derives the breaks $(1,10)$ and $(4,7)$ from explicit generator valuations. Both curves give $(4,5,5,5)$ over the base and over the unramified quadratic, $(9,10,10,11)$ over both ramified quadratics, and $(19,19,20,22)$ versus $(18,20,21,21)$ over the tame quartic. The Jacobian Swan exponents are $26$ versus $38$ and the Artin exponents $34$ versus $46$, computed two ways. The quartic decoder is unique exactly on the congruence class $J>C\Rightarrow J\equiv C\pmod 3$, so dropping the congruence restores the collision $(1,5)$ versus $(2,\,4)$ (§1.1).
- **Degree-4 transport.** The classification arithmetic, the fixed receiver $(u^2-1)w^2=3(2u^2+1)(u^2+2)$, $J(D)\sim E_1^2$, the discriminant budget $(5H+\log24)/2+\tfrac{11}{4}\log2+\tfrac12\log3$ and the absorption $2^{2b+10}4^M\le5^M$ all re-derive. The implication from fixed-quartic `AllDegrees.Mordell` to the printed moving-quintic bound holds as stated (§1.2).
- **Cluster 7 and Twin A leads.** The exponents $9/8$ and $9/10$ re-derive, so Carbon's upgrade fails against $5/4$ and $3/4$. The Eisenstein-cube Frey identity (resultant $2^{232}3^{216}$), the Bolza lattice and the scalar boundary obstruction are exact (§1.3).
- **Voronoï.** In $\mathrm{SL}_2(\mathbb F_5)$ both order-4 characters of the order-20 Borel induce the faithful irreducible $6$. The virtual family $\chi_{-3}+\chi_{13}+\chi_{-39}-1$ reproduces every printed bound as an exact floor: 15 moduli at $\rho_1$ and 15 lower bounds at the $\chi_8$ endpoint zero (§1.4).
- **R-J.** The normalized radius law, the separation equivalence, the dimension-zero exceptional shifts and the Stirling-neutral models re-derive. There is one implicit step, a nit (§1.5).
- **41959 and Lane 1's certificates.** The conductors of $3_a,3_b,4,5$ are $p^2,p^2,p^2,p^4$, and all seven printed rows match. Independent PARI values reproduce all 20 printed centres to $<10^{-12}$, and the 15 triplet exclusions and the $3/1000$ edge theorem hold (§1.6).
- **Sol.** The covering law holds with $\operatorname{covrad}_\infty$ taken in $\operatorname{span}_{\mathbb R}\Lambda_0=\ker C\cap\ker a$. The toy $a=2x+5y$ gives $t=1<\kappa_1=2$. The delocalization bound is correct, with an optional sharpening for odd $M$ (§1.7).

The three QUALIFIED verdicts are the two general length theorems, which were read and spot-checked but not re-derived (Twin A B1 for arbitrary separated tails, Lane 3 (2) for the whole one-orbit class), and the completeness of Lane 1's zero counts, which rests on Lane 1's own replayed argument-principle certificate. The nits are in §8.

## 0. Custody, rules and HEAD drift

[Custody stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L99-L158) checks every input against its pin's blob and the working tree. It also checks that no commit after the pin touches the input.

| Key | Commit | Files (SHA-256 of the audited bytes) |
|---|---|---|
| Twin A | `b29ce42` | `FINAL_REPORT.md` `1bc7bc06f7dfccabf9e66b2fff9d8e567fe3dbd55092e867f45e2a47be780d52`, `MINING_INDEX.md` `abe585eccd7bd379acbe46897a7aa7563091b17f3ea91d221ca55d6384b88b63`, 16 scripts whose source digests equal the [B0 table](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L7-L30) |
| Lane 3 | `16deeb9` | report `1ad8b81a900638b38fea3d0e0d5cc928ae799d31a82220c59f4bb517c64427b9`, checker `1be4e1e04b0ec982901b0c575e050915b252059a4ec898947c37e5d0d6646db0` |
| Lane 1 | `030196b` | report `44882a4f86524500c30dc618fd392de0f33fe46deca85cccc9db2241a399850c`, checker `fdbba98361de696a225f646b801871cb7043b1ec0f27a5df3b38f685b82afe99` |
| Lane 1 | `6665894` | report `b156b7755a86e7feb77f3e147aebe8a827aaa321e8741f1d74b9a66d35244ec6`, checker `38d7e6345c49587c68871db80385a55c67c8cdd2e1fc1cac545d39b1f7061a18` |
| Sol | `28c7f5e` | spar3 report `f0e52b247cc01a990946b0653fa5d7309db096d7234eefec2b723469be1f070e` |

**HEAD drift.** HEAD is now `3a111eb88b46f6a6e90b49547f1fa74080972e02`. The commits after the newest pin, Lane 3's `16deeb9`, are:
- `e529b90` and `0325d05` (H4 custodian files) and `b1f980e` (Twin B seal), none opened;
- `c2dd5df` (Gate-B Audit #33, unrelated);
- `28c7f5e` (commits the Sol report blob I audited, unchanged);
- `28f9bbd` and `84e3290` (Lane 3 sparring rounds 2 and 3);
- `284fe84` (Lane 2 radical census);
- `62723c5` (Lane 1 sparring 3);
- `8d2fa7e` (wiki curation pass v22, which also updates `STATUS.md`, `STRENGTH_LEDGER.md` and the calibration atlas);
- `37eb105` (Lane 2 sparring 2, a new BMY and Vojta report);
- `1280ea4` (timestamp bundle for wiki v22 and an exporter change);
- `3a111eb` (Lane 2 sparring 4).

None touches an audited input. Three later documents bear on the audited claims, and all three agree with them:
- **Lane 3 round 2** puts the quartic collision $(1,5)$ versus $(2,\,4)$ outside the congruence class, [as this audit also finds](astra63_w20_spar2_moduli_transport_and_rw_pluriforms.md#L264). It shows that [no tensor degree over the base separates 26 from 38](astra63_w20_spar2_moduli_transport_and_rw_pluriforms.md#L243).
- **Lane 1 sparring 3** (`62723c5`) was read only to look for conflicts. [It narrows the virtual family further](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L3): the doublets pass meromorphic reciprocity but fail a single modular period and a single fourth-power endpoint test. That is consistent with `6665894`'s own scope statement.
- **Lane 2 sparring 4** (`3a111eb`) was read only for the covering law. [It restates the law](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L247-L249) with $\rho_\infty=\operatorname{covrad}_\infty(\Lambda_0)$ taken in $K=(V+\mathbb Ra)^\perp$ ([definition](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L222)), the same span as in §1.7. Its new bound $M^{3/2}\min\{1,M^{1/2}/N^{3/4}\}$ is [a full-prefix theorem, not a delocalization claim](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L10) for Sol's residual.

**Wiki state.** The curation pass `8d2fa7e` records the audited results in B466, B467, B471–B475, B477 and B478 of the building-blocks page. Where they overlap the audited claims they agree with this audit. B467's edge statement rests on complete zero counts, which this audit QUALIFIES (2-21): Lane 1's argument-principle certificate replays but was not independently recomputed. Parts of B467, B472, B477 and B478 lie outside the brief and were not audited.

**Statement archive.** `attacks/wave-15r/statements_only.tar` (untracked) has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 Lean members equal the tracked copies. In `EffectiveMordellSharp.lean` the anchors cited by Lane 3 hold:
- [`HasLargeHeight`](../../statements_only/statements_only/EffectiveMordellSharp.lean#L53-L66) at L64;
- [`fieldTerm` with exponent $2^{55}$, and `Mordell` with coefficient $\delta^{2^{420}}$](../../statements_only/statements_only/EffectiveMordellSharp.lean#L100-L105) at L100–L105;
- [`AllDegrees`](../../statements_only/statements_only/EffectiveMordellSharp.lean#L115-L124) at L118.

**Rules.** Nothing was committed and no tracked file was edited. Scratch work stayed outside the repository. The three deliverables are new untracked files.

## 1. Key adjudications

### 1.1 R-W: the same-field pair, its conductors and the quartic decoder (VERIFIED; general theorems QUALIFIED)

The [engine](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L181-L842) builds each cubic tower over $\mathbb Q_3(\rho)$, $\rho^6=3$, from the explicit equations of [Lane 3 B1.5](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L102-L117). It does this with a valuation-adapted basis. From these it reads the centre and inner breaks $(C,J)$ off generator valuations, without using Lane 3's approximants. It then computes the stable intersection lattices and their Smith forms:
- the torsion of $\operatorname{coker}(\operatorname{Sym}^2L_1\to L_2)$ is computed directly from Gauss valuations of the branch polynomial on the component discs;
- the result is compared with formula (2) of [B1.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L19-L37);
- the [lattice stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L984-L1062) ran 68 towers and all 68 agree with (2).

| Tower | $(C,J)$ | $m=1$ | unramified quadratic | both ramified quadratics | tame quartic |
|---|---|---|---|---|---|
| A: $V=1+\rho^4+\rho^5$, $v_0=1+\rho^2$ | $(1,10)$ | $(4,5,5,5)$ | $(4,5,5,5)$ | $(9,10,10,11)$ | $(19,19,20,22)$ |
| B: $V=1+\rho^2$, $v_0=1+\rho$ | $(4,7)$ | $(4,5,5,5)$ | $(4,5,5,5)$ | $(9,10,10,11)$ | $(18,20,21,21)$ |

The other 58 towers are:
- the four $\mathbb Q_3$ unit families with $C=1$, $J\in\{0,1\}$ at $m=1,2^\pm$, matching B1.5's $(1,2,2,2)$ and $(1,1,2,2)$;
- Twin A's sharpness tail over $\pi^3=3$, with lengths $2,2$ becoming $5$ versus $4$;
- ten further $(C,J)$ families at $m=1,2^\pm,4$, namely $(1,4),(2,8),(4,7),(1,13),(2,11),(1,10),(1,0),(2,0),(4,0),(5,0)$.

At $m=4$ the ten families give ten distinct spectra.

**Conductors.** On the augmentation module of the eleven finite branch points, the fixed-space codimensions are 8 for the regular $C_3^2$ and 6 for the last $C_3$ (GF(2) ranks). Two routes then give the Swan conductor $6C+2J$:
- the upper-numbering integral $8C+6(J-C)/3$;
- the different $2(J+1)+6(C+1)$ minus the tame part 8.

The results are as follows ([Swan stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1065-L1135), [B1.7](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L133-L137)):
- Swan **26 versus 38**;
- upper breaks $(1,4)$ versus $(4,5)$;
- Artin $=$ Swan $+8$ gives **34 versus 46**;
- inner Swan 20 and 14, inner Artin 22 and 16.

Every cubic level has different $2(C+1)$, through the uniformizer $\beta^x\rho^y$ with $-Cx+3y=1$, for all $C<200$ with $3\nmid C$.

**Decoders** (exhaustive, [arithmetic stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L845-L981)):
- **Fixed-centre quadratic decoder and degree-32 coarse inverse.** Both are exact on all 13,230 pairs of the full class for $e\le30$ (no congruence used).
- **Quartic decoder** of [B1.6](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L119-L131). It returns exactly the input pair on all 7,875 pairs of the congruence class for $e\le30$. Indices 1 and 2 collide (2,886 and 541 collision classes).
- **The congruence.** $J=3D-2C$ follows from the two different computations through $M$ and $L$, and the proof re-derives. It is necessary: without it $(1,5)$ and $(2,\,4)$ collide at index 4 for every $e\ge2$. The excluded smaller candidate $l=12k+7$ decodes to $(3k+1,9k+5)$, which violates it.
- **Twin A's quadratic decoder** $k=\lceil l/2e\rceil$, $h=2ek-l$, $J=\lfloor(3h-1)/2\rfloor$ ([B1](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L32-L47)). It is exact on all 272 cases with $e\le12$, $k\le4$ and $0\le J\le e$, $3\nmid J$, which is [Twin A's stated range](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L43) (see N3).

Twin A's 16 scripts, including `wild.py` and `multitail.py`, replay with source and stdout digests equal to the B0 table ([replay stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L161-L178)).

**QUALIFIED.** The general proofs of Twin A B1 (arbitrary separated multi-tails, integral Hermite interpolation) and of Lane 3's (2) (B1.2–B1.4, the integral frame over the nonsplit base) were read, not re-derived. Every instance computed agrees, and the decoders, the pair and the conductors do not depend on the general statements.

### 1.2 Degree-4 transport and the conditional Mordell implication (VERIFIED)

The [degree-4 stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1138-L1238) re-derives [B2.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L143-L163):
- the discriminant $144\prod_{i=0}^3(a-i)^2$;
- the Riemann–Hurwitz triples $(3,2,2),(4,2,2),(4,3,2)$ for $n\le4$;
- the defect bounds $6<8$ and $8<10$;
- that defect 10 on at most six values forces five doubles or four doubles and two singles;
- 60 ordered Klein-four markings with multiplicities $(3,1,1)$, ten classes, each of genus 2;
- the omit-one $j$-invariants $1728,21952/9,21952/9,1728,35152/9$.

The step ruling out a constant quotient is a Picard–Lefschetz argument. I re-derived it in outline: the squared transvections act absolutely irreducibly on $H_1$.

The fixed receiver $G=(u^2-1)w^2-3(2u^2+1)(u^2+2)$ has total degree 4 and maximal coefficient 15. Its two coefficients are coprime, with six simple odd places. The maps $x=3u^2/(u^2-1)$, $(y_1,y_2)=v(u,1)/(u^2-1)^2$ land on $E_1$ and pull $dX/2Y$ back to $-3\,du/v$ and $-3u\,du/v$, so $J(D)\sim E_1^2$.

[B2.2](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L165-L188) and [B2.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L190-L210) also hold:
- (8) follows from $h(a-i)\le h(a)+\log(1+i)$. This is checked on 400 random rationals, together with $S(a)\le5h(a)+\log24$ for the support summed over primes $5\le p<2000$.
- (9) follows from the local different bound $1-1/e'+e_p v_2(e')\le e_p(3/4+2)$ at 2 and $1/2$ at 3, giving $D_*=\tfrac{11}{4}\log2+\tfrac12\log3\approx2.45546$.
- The increment is therefore at most $(5H+\log24)/2+D_*$, independent of $h(P)$. The real-cost family $x=q$ prime, $a=q-\prod(q-i)$, works as printed.
- For (11) and the absorption, $h(a)\le2H_0+\log7$ comes from the $x^4$ coefficient $-(a+6)$. The bracket constant is $<12$. Then $5(3^b+18)+10\le6\cdot3^b\le2^{2b+10}$, and $(5/4)^4>2$ with $M=2^{420}>4(2b+10)$ gives $2^{2b+10}4^M\le5^M$.
- The premise is the field-uniform `AllDegrees.Mordell` on (10) over all supporting fields, exactly as B2.3 says.

### 1.3 Cluster 7 and the Twin A leads (VERIFIED)

The [Cluster 7 stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1241-L1289) confirms the algebra of [B3.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L247-L276):
- $w^2=xQ(x)$ and the ordered inverse;
- $\operatorname{disc}Q=+16p(s^3-27p)$, so Carbon's sign is reversed;
- $j=s^3(s^3-24p)^3/(p^3(s^3-27p))$;
- common-root examples $r=0,1,2$ with fibre-product genus $4-r$.

The exponents of [B3.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L302-L347) also hold:
- At $k=2$ the transfers give $9/8$ (balanced), $13/12$, $11/12$, $10/11$, $9/10$ (simultaneous anchor) and $3/5$, and $k=2$ is optimal for (21)–(22).
- With perfect inputs the ceilings are $5/4$ and $5/6$, and for all $3\le h\le50$, $2\le k\le32$ the $h$-fold exponents stay $<5/4$ and $>3/4$.
- Carbon's proposed upgrade is rejected because $9/8<5/4$ (Elekes) and $9/10>3/4$.
- The unconditional (23) holds: lines $p=v(s-u)$ carry $n$ points each. Complex Szemerédi–Trotter gives $M_h\gg n^{3/2}M_{h-1}^{1/2}$, and the recursion gives $3-2^{2-h}$ ($5/2$ at $h=3$).

The Twin A leads are checked in the [Twin A stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1292-L1389):
- **Frey** ([B5](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L77-L89)). $27b^2+c^2=4q^3$, and the 2-isogeny quotient has $\Delta^*=-256UVW^4$ and $c_4^*=16(U^2-14UV+V^2)$. The product of the three resultants of the $c_4$-part against $U,V,W^4$ is $2^{232}3^{216}$ up to sign. The margin is $36-11s/2=1/4$ at $s=13/2$, positive iff $s<72/11$.
- **Bolza** ([B2](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L49-L55)):
  - Each leg $V^2=(U+2)(U+3)(U\pm2\sqrt2)$ is the image of $U=t+2/t$ and pulls $dU/2V$ back to $(t\mp\sqrt2)\eta$.
  - Each leg has $j=8000$ and $\Delta=16(3-2a)^2(2-2a)^2$ with $v_2(\Delta)=6$.
  - The swap and shear generate $\mathrm{GL}_2(\mathbb F_2)$ with no invariant line, and $1+\text{swap}$ has rank one mod 2.
  - The elliptic columns $(\mp1,1)$ on $(2\eta,\sqrt2\,t\eta)$ have determinant $-2$, so elementary valuations $(0,1)$.
  - The claimed lattice costs $3/2$ against $(\eta,x\eta)$, while the genus-two discriminant is $-2^{16}$. Smooth stable reduction would need $16/10$, so the stable reduction is not smooth. Since both elliptic legs have potentially good reduction, it is of compact type. This is consistent and independently forced: an order-3 automorphism cannot act on a smooth 2-rank-0 genus-2 curve in characteristic 2.
- **Boundary.** `boundary.py`'s two pairs have equal boundary moduli, $g_-(z)g_-(1/z)=g_+(z)g_+(1/z)$. Yet at $(n,N)=(4,2),(8,3),(16,4)$ the safe energy is $<2$ and the shared energy is $\ge\sum_jN^{2j}/4$, with the determinant identity and the minimal-norm solution checked exactly.

### 1.4 The order-20 inductions and the virtual counterfamily (VERIFIED)

[Lane 1 B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L26) is confirmed by the [binary icosahedral stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1392-L1479), working by enumeration in $\mathrm{SL}_2(\mathbb F_5)$:
- The Borel $H$ has order 20, is nonabelian, and has $H'=C_5$ (the unipotents) and $H/H'=C_4$.
- Both order-4 characters induce the same class function: degree 6, norm 1, value $-6$ at $-I$, with no $a$, $b$ or $c$ constituent. That is the faithful irreducible $6$, not $2a\oplus4_s$.
- $a\cdot3_b=a+c$ with $c=\mathrm{Sym}^3a$.
- The $C_{10}$ lines induce $a+c+d$ or $b+c+d$, never $a+c$.

The [virtual stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1482-L1637) checks [the counterfamily](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L28-L57):
- **Additive series.** For $q=5$, $A_l=c_qL+(q-1)^{-1}\sum\tau(\bar\eta)\eta(l)L(s,\eta)$ holds coefficientwise for $n\le400$. Also $q^sc_q(s)=(q\lambda_q-q^s-q^{1-s})/(q-1)$ exactly and is $s\mapsto1-s$ invariant, so a common principal part survives the additive FE.
- **Local data.** For $V=\chi_{-3}+\chi_{13}+\chi_{-39}-1$, $(13/3)=(-3/13)=1$; the good factors are $(1-\sigma_pX)^2$ for $p<400$; the factor is 1 at 3 and 13.
- **Twisted FEs.** For $q=5,7$ and every nontrivial $\eta$, the product of the three primitive root numbers over that of $\eta$ equals $\eta(39^2)\tau(\eta)^2/((-1)^eq)$, with both shifts $1+e\bmod2$.
- **Values at $\rho_1$** (mpmath, 30 digits). All 15 printed moduli are the exact floors in thousandths, including the critical $39$ for $\chi_{-39}\eta_1$ and $52$ for $\eta_3$. $L(V)$ has a simple pole at $\rho_1$ over a nonzero numerator, the three primitive mod-5 twists are regular and nonzero, and $\vert c_5(\rho_1)\vert\approx0.75486>1/100$.
- **Endpoint control** $V'=\chi_8V$. $L(s,\chi_8)$ vanishes at $\tfrac12+i\,4.8999739970070365010383\ldots$, inside the printed $10^{-18}$ window. All 15 printed lower bounds are the exact floors there, $D_5=(1-X)^2$, and $\vert c_5\vert\approx1.13414$.

Brauer meromorphy, every primitive twisted FE, Ramanujan bounds and an entire degree-six companion therefore do not force pole propagation at a prime. Carbon's FE-only rule is refuted in this narrow class, which is all that `6665894` claims.

### 1.5 R-J (VERIFIED, one nit)

The [R-J stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1640-L1680) checks [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L101) on exact data:
- **Determinant lemma.** $\beta_n^2=b^*(MM^*)^{-1}b=\det(MM^*+bb^*)/\det(MM^*)-1$ holds on 12 random exact jets, together with the minimal-norm solution.
- **Closed forms.** Take $f=1-z/\rho$. The shared-zero data $(f,g,h)=(f,2f,1)$ give exactly $\beta_n^2=\sum_{i<n}(R_n/\rho)^{2i}/5$, for $\rho=2$ at $n=2,4,8,12,16$ and for $\rho=3$ at $n=3,5,7,9$. Without a shared zero, $(1-z/2,1+z/2,1)$ gives $\beta_n^2=1/2$ at the same $n$ as $\rho=2$. For $f=F$, $g=1+F$, $h=1$ the constant lift $A_n=-1$, $B_n=1$ gives $\beta_n^2\le2$.
- **Numerics.** The normalized limit is $1/\rho$ for $\rho=3$ up to $n=4^{14}$, with decreasing error.

The [radius law and the sharp threshold](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L101), the [separation equivalence](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L103-L113) and the [generic-shift theorem](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L115-L123) re-derive on paper:
- **Necessity.** $\vert E\vert<1/2$ on $\vert z\vert\le n^{\epsilon/2}$ forces $\vert g\vert\ge1/(4\beta_n)$ at $f$-zeros. A $g'$ bound $e^{O(r^2)}$ then gives separation $e^{-r^p}$ for $p>2+2/\epsilon$.
- **Sufficiency.** Jensen, Blaschke and Harnack give $\log\vert F\vert\ge-O(r^{1+\eta}(1+\log(2r/d)))$. The lift $a=\bar f/S$ with $\omega=b\bar\partial a-a\bar\partial b$ and a Cauchy transform gives bounded analytic $a-gu$, $b+fu$. Then $n=\lceil r^{p+3}\rceil$ saves $1/(p+3)$.
- **Dimension zero.** $O(r^4)$ pairs per dyadic radius, each excluding an interval of length at most $2e^{-r}$, have summable $s$-costs for every $s>0$.

The [Stirling models](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L115-L123) hold too. With $F$ the pole-removed completion, $(F,1+F)$ is R-J trivially. The sinc perturbation of $\cos\pi z$ has no common zero, yet $\log\beta_n\ge\tfrac12n\log n-n\log\log n-O(n)$: at $w_j\in[2\log n,2\log n+1]$, $\vert gB_n\vert\le e^{-n^2}(CR_n)^n\sqrt n=o(1)$.

Nit N2 is in §8.

### 1.6 41959, the 15 exclusions and the edge theorem (VERIFIED; count completeness QUALIFIED)

The [41959 stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1683-L1780) confirms the field data:
- $h=x^5-x^4-18x^3-15x^2+13x+3$ is irreducible, with five real roots and $\operatorname{disc}h=41959^2$.
- Frobenius types $(5)$ and $(1,1,3)$ occur, so the group is $A_5$.
- $h\bmod41959$ is a cube times two simple linears, so inertia is $C_3$.
- The codimensions $\dim-(\dim+2\chi(3\text{-cycle}))/3$ give exponents $2,2,2,4$ for $3_a,3_b,4,5$.

The [conductor table](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L155-L167) is parsed from the pinned report. All seven rows equal the derived exponents, and each printed integer is the stated power of $p$: $p^2$ for $3_a,3_b$ and for $4$, $p^4$ for $5=T$ and for $P$, $p^6$ for $J$, $p^8$ for $H_a,H_b$, and $p^2$ for $B$.

The [order theorem of §1.1](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L36-L66) re-derives from the induction table, and it is what turns two nonzero values into pole exclusions. At a base zero with $x=-k<0$, the table gives $b+w=m+z+w\ge m+k$. Since $w\ge0$, $T\ne0$ means $w=0$, so $b\ge m+k\ge2$ and $B$ has a multiple zero. Hence $T\ne0$ and $B'\ne0$ together exclude both triplet poles.

Independent PARI/GP 2.17.4 runs (60 digits; 38 for the 41959 completion) recompute:
- $T=\zeta_{\rm sextic}'/\zeta'$ at $\rho_1,\dots,\rho_5$ for 5567, 536 and 136;
- $B'=\zeta_K'$ at the same points for all four fields;
- every [§6 centre](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L281-L297), that is the 15 values of $T$ and the five of $B'_{41959}$, with worst deviation $4.63\times10^{-13}<10^{-12}$;
- $\min\vert T\vert=0.154198>0.154$ and $\min\vert B'\vert=0.364735>0.3$;
- the quintic and sextic discriminants;
- on-line zero counts $117,91,76,138$ to height 35. The 41959 zeros run from $0.58567$ to $34.86293$, inside the printed brackets.

The [edge theorem](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L299-L325) re-derives:
- **Discriminants.** The degree-60 discriminants $5567^{30}$, $2^{90}67^{30}$, $2^{90}17^{40}$, $41959^{40}$ follow from inertia: $V_4$ with $G_1=V_4$, $G_2=1$ at 2, matching both the quintic and the sextic $2^6$. Their logarithms are $258.74,188.52,175.71,425.78$.
- **Digamma bound.** $\Re\psi\le\log20+18^2/(2\cdot17^2)<4$, with a sampled maximum below it.
- **Constant.** $\max(300+2+90,\,440+2+30)=472$.
- **Final inequalities.** $(1000a,1000\delta,r)=(3,3,5)$ and $(2,1,3)$ satisfy $ra^2\ge(a+\delta)^2$ and $r/(a+\delta)>1/a+472$.
- **Last step.** $\operatorname{ord}\zeta_E=3p+5w$ with $p,w\ge0$ forces $w=0$ below 5 and $p=0$ below 3.

**QUALIFIED.** The theorem needs $m=b=0$ off the line, so it needs the counts to be complete. PARI's `lfunzeros` confirms only the on-line counts. Completeness rests on Lane 1's argument-principle certificate, which the replay re-ran but this audit did not recompute.

### 1.7 Sol's two deductions (VERIFIED, one nit)

**Covering law** ([spar3 §3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L169-L176), [Sol stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1783-L2055)):
- **Lower side.** It is real duality ([§1](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L11-L17)). Any $u\in\Lambda$ with $au=jr$ rescales to a feasible point, so $\Vert u\Vert_\infty\ge jh$, and integrality gives $\lceil h\rceil\le t$.
- **Upper side.** For a real maximizer $x$ and $u_0\in\Lambda$ with $au_0=r$, the vector $y=ju_0-jhx$ satisfies $Cy=0$ and $ay=jr-jhD_f=0$. Because $C$ and $a$ are rational, $\ker C\cap\ker a=\operatorname{span}_{\mathbb R}\Lambda_0$. So subtracting a nearest point of $\Lambda_0$ costs at most $\rho=\operatorname{covrad}_\infty(\Lambda_0)$ **in that span**, and $\kappa_j\le jh+\rho$. Rank zero gives $\rho=0$ and $\kappa_j=jh$.
- **Bounds on $\rho$.** The [gcd, determinant and rounding bounds](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L178-L183) re-derive.
- **Toy.** For $a=2x+5y$: $r=1$, $D_f=7$, $h=1/7$, $\Lambda_0=\mathbb Z(5,-2)$, $\rho=5/2$, $\kappa_1=2$ at $(-2,1)$, and $t=1$ at $j=2$ with $u=(1,0)$. So $t<\kappa_1$ strictly. Of 60 random rank-one instances, 37 are strict.
- **[Level-2 example](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L185-L193).**
  - The level-one weight-16 form is $q+216q^2-3348q^3+13888q^4$, and the level-2 newform target is $(1,-128,6252,16384)$.
  - $F$ is as printed, with $r=9600$ and $h=2916/25$ by exact LP.
  - $\kappa_1=2636$, $\kappa_2=712=t$, $\rho=2992$, and $\kappa_1-h=2519.36$.

**Delocalization** ([residual](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L19-L24), [§5 band](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L208-L214)):
- $u=H^{1/2}R$ is orthogonal to $H^{1/2}V^t$, so $Cu=0$, and $au=\Vert R\Vert_2^2$ by idempotence.
- Duality gives $D_f\ge\Vert R\Vert_2^2/\Vert H^{1/2}R\Vert_\infty$.
- On the support $n\ge\lceil M/2\rceil\ge M/2$ we have $w_n/n\le2/M$, which gives the factor $\sqrt{M/2}$. For even $M$ the endpoint $n=M/2$ lies in the support, so $\sqrt{M/2}$ is the right factor there.
- Energy $\ge MN^{-o(1)}$ with peak $\le N^{o(1)}$ gives $M^{3/2}N^{-o(1)}$. The generic $\Vert R\Vert_\infty\le\Vert R\Vert_2$ gives only $\sqrt{M/2}\,\Vert R\Vert_2$, which is linear in $M$.
- The first three steps are checked exactly on 40 random weighted instances.

Nit N1 is in §8.

## 2. Block 1 ledger: Twin A `b29ce42` and Lane 3 `16deeb9` (23 claims)

Evidence codes: E exact recomputation in the verifier, R replay of the authors' code, N independent numerics, P paper re-derivation, read means read but not re-derived.

| # | Claim | Source | Verdict | Evidence |
|---|---|---|---|---|
| 1-01 | All 16 Twin A scripts exit 0 with source and stdout SHA-256 equal to B0 | [B0](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L7-L30) | VERIFIED | R |
| 1-02 | Twin A quadratic decoder inverts lengths $2ek-\lceil2J/3\rceil$ on $0\le J\le e$, $3\nmid J$ | [B1](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L32-L47) | VERIFIED | E (272 cases) |
| 1-03 | Sharpness over $\pi^3=3$: lengths $2,2$ become $5$ versus $4$ | [B1](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L32-L47) | VERIFIED | E (engine) |
| 1-04 | Length theorem for arbitrary separated multi-tails | [B1](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L32-L47) | QUALIFIED | read; R; single-orbit E |
| 1-05 | Spectrum theorem (2) on the whole one-orbit class | [B1.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L19-L37) | QUALIFIED | read; E on 68/68 towers |
| 1-06 | Fixed-centre quadratic decoder and degree-32 coarse inverse | [B1.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L19-L37) | VERIFIED | E (13,230 pairs each) |
| 1-07 | Same-field pair: breaks $(1,10)$ and $(4,7)$ over $\mathbb Q_3(\rho)$ | [B1.5](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L102-L117) | VERIFIED | E (generator valuations) |
| 1-08 | Equal spectra $(4,5,5,5)$ (base, unramified) and $(9,10,10,11)$ (both ramified quadratics) | [B1.5](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L102-L117) | VERIFIED | E (engine) |
| 1-09 | Tame quartic separates: $(19,19,20,22)$ versus $(18,20,21,21)$ | [B1.5](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L102-L117) | VERIFIED | E (engine) |
| 1-10 | $J>C\Rightarrow J\equiv C\pmod3$ via $J=3D-2C$; $D=4,5$ for A, B | [B1.6](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L119-L131) | VERIFIED | P, E |
| 1-11 | Quartic decoder unique on the class; four is the minimal single unmarked tame probe | [B1.6](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L119-L131) | VERIFIED | E (7,875 pairs), P |
| 1-12 | Codimensions 8 and 6; Swan 26/38; upper breaks $(1,4)$/$(4,5)$; Artin 34/46; inner 20/14 and 22/16 | [B1.7](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L133-L137) | VERIFIED | E (two routes), P |
| 1-13 | Minimal generic étale degree four (triples, defects, Klein-four markings) | [B2.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L143-L163) | VERIFIED | E, P |
| 1-14 | Receiver (10), maps to $E_1$, $J(D)\sim E_1^2$, omit-one $j$-invariants | [B2.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L143-L163) | VERIFIED | E |
| 1-15 | (8), (9): increment $\le(5H+\log24)/2+\tfrac{11}4\log2+\tfrac12\log3$, independent of $h(P)$; real cost | [B2.2](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L165-L188) | VERIFIED | E, P |
| 1-16 | Fixed-quartic `AllDegrees.Mordell` implies the printed moving-quintic bound, $2^{2b+10}4^M\le5^M$ | [B2.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L190-L210) | VERIFIED | E, P |
| 1-17 | $\operatorname{disc}Q=+16p(s^3-27p)$, $j$-formula, genus $4-r$ | [B3.1](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L247-L276) | VERIFIED | E |
| 1-18 | Transfer exponents $9/8,13/12,11/12,10/11,9/10,3/5$; ceilings $5/4$, $5/6$; $h$-fold bounds | [B3.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L302-L347) | VERIFIED | E |
| 1-19 | Carbon's upgrade rejected: $9/8<5/4$ and $9/10>3/4$ | [B3.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L302-L347) | VERIFIED | E |
| 1-20 | (23): $M_h\gg n^{3-2^{2-h}}$, joint $5/2$ unconditional | [B3.3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L302-L347) | VERIFIED | E, P |
| 1-21 | Frey: Eisenstein cube, $\Delta^*$, $c_4^*$, resultant $2^{232}3^{216}$, margin $1/4$ | [B5](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L77-L89) | VERIFIED | E, R |
| 1-22 | Bolza lattice $\mathcal O\cdot2\eta\oplus\mathcal O\cdot\sqrt2(x-1)\eta$ | [B2](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L49-L55) | VERIFIED | E, P, R |
| 1-23 | Scalar boundary obstruction: equal moduli, unequal energies | [B6](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L105) | VERIFIED | E, R |

## 3. Block 2 ledger: Lane 1 `030196b` and `6665894` (21 claims)

| # | Claim | Source | Verdict | Evidence |
|---|---|---|---|---|
| 2-01 | Order-20 Borel: nonabelian, $H'=C_5$, $H/H'=C_4$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L26) | VERIFIED | E |
| 2-02 | Both order-4 characters induce the faithful irreducible $6$, not $2a\oplus4_s$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L26) | VERIFIED | E |
| 2-03 | $a\cdot3_b=a+c$, $c=\mathrm{Sym}^3a$; $C_{10}$ lines give $a+c+d$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L26) | VERIFIED | E |
| 2-04 | Additive series and $s\mapsto1-s$ invariance of $q^sc_q$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L26) | VERIFIED | E |
| 2-05 | $V$ locally genuine, factors $(1-\sigma_pX)^2$, 1 at 3 and 13, $\vert a_m\vert\le d_2(m)$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L28-L57) | VERIFIED | E, P |
| 2-06 | Twisted FEs: conductor $39^2q^2$, shifts $1+e$, sign $\eta(39^2)\tau(\eta)^2/((-1)^eq)$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L28-L57) | VERIFIED | E ($q=5,7$), P |
| 2-07 | 15 floors at $\rho_1$; simple pole of $L(V)$; three nonzero twists; $\vert c_5\vert>1/100$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L28-L57) | VERIFIED | N |
| 2-08 | $\chi_8$ endpoint: zero at $4.8999739970070365\ldots$, 15 floors, $D_5=(1-X)^2$ | [B1](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L59) | VERIFIED | N |
| 2-09 | FE-only pole propagation at a prime is refuted (narrow class) | [List A](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L336-L341) | VERIFIED | from 2-04…2-08 |
| 2-10 | $\beta_n^2$ determinant lemma | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L101) | VERIFIED | E |
| 2-11 | $\lim\beta_n^{1/n}/R_n=1/\rho$ | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L101) | VERIFIED | P, E, N |
| 2-12 | Sharp threshold $\log\beta_n=\tfrac12n\log n-n\log\rho+o(n)$ | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L101) | VERIFIED | P, N |
| 2-13 | R-J iff cross-zero separation $\ge e^{-r^p}$ on arbitrarily large disks | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L103-L113) | VERIFIED | P (nit N2) |
| 2-14 | Exceptional shifts have Hausdorff dimension 0 | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L115-L123) | VERIFIED | P |
| 2-15 | Stirling neutrality: $(F,1+F)$ lift $(-1,1)$; sinc countermodel | [B2](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L115-L123) | VERIFIED | E, P |
| 2-16 | `030196b` checker `--selftest` passes | [§6](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L281-L297) | VERIFIED | R (173 s, 24 mutations) |
| 2-17 | `6665894` checker `--selftest` passes | [B6](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L322-L334) | VERIFIED | R (564 s, 16 mutations) |
| 2-18 | 41959: $A_5$, inertia $C_3$, exponents $2,2,2,4$; seven composite rows | [conductors](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L155-L167) | VERIFIED | E |
| 2-19 | 15 triplet exclusions from $T\ne0$ and $B'\ne0$ at five base zeros | [§1.1](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L36-L66), [§6](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L281-L297) | VERIFIED | N (PARI), P |
| 2-20 | Edge theorem at $3/1000$ and $1/1000$ | [§6.1](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L299-L325) | VERIFIED | E, P |
| 2-21 | Counts $117,91,76,138$ are complete (no off-line zero to height 35) | [List B](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L337-L343) | QUALIFIED | R; on-line N |

## 4. Block 3 ledger: Sol's deductions (8 claims)

| # | Claim | Source | Verdict | Evidence |
|---|---|---|---|---|
| 3-01 | $D_f=\max\{au:Cu=0,\Vert u\Vert_\infty\le1\}$ | [§1](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L11-L17) | VERIFIED | E (LP primal = dual), P |
| 3-02 | $jh\le\kappa_j$, hence $\lceil h\rceil\le t\le\kappa_1$ | [(11)](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L169-L176) | VERIFIED | E, P |
| 3-03 | $\kappa_j\le jh+\rho$ with $\rho$ taken in $\operatorname{span}_{\mathbb R}\Lambda_0=\ker C\cap\ker a$ | [(11)](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L169-L176) | VERIFIED | P, E |
| 3-04 | Gcd, determinant and rounding bounds on $\rho$ | [§3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L178-L183) | VERIFIED | P, E (rank one) |
| 3-05 | Toy $a=2x+5y$: $t=1<\kappa_1=2$ | brief | VERIFIED | E |
| 3-06 | $(N,k,M)=(2,16,4)$: $h=2916/25$, $\kappa_1=2636$, $t=712$, $\rho=2992$ | [§3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L185-L193) | VERIFIED | E |
| 3-07 | $u=H^{1/2}R$ kills $V$, $au=\Vert R\Vert^2$, $D_f\ge\sqrt{M/2}\,\Vert R\Vert_2^2/\Vert R\Vert_\infty$ | [residual](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L19-L24) | VERIFIED | E, P (nit N1) |
| 3-08 | Energy and peak give $M^{3/2}N^{-o(1)}$; $\Vert R\Vert_\infty\le\Vert R\Vert_2$ gives linear in $M$ | [residual](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L19-L24) | VERIFIED | P |

## 5. Gate C strength ledger (six anchors)

[Rules](../../STRENGTH_LEDGER.md#L5-L8) and [anchors](../../STRENGTH_LEDGER.md#L16-L23). **Zero of six anchors are closed.** The ledger itself marks all six OPEN as of `8d2fa7e`, and this agrees with the lanes' own verdicts ([Lane 3](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L397-L405), [Lane 1 `030196b`](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L345-L358), [Lane 1 `6665894`](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L336-L341), [Twin A](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L122-L133), [Sol](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L433)).

| Anchor | What the audited work gives (arrow) | Verdict |
|---|---|---|
| `ANCHOR-ABC` | Twin A: a restricted $13/12$ slope for $z=U/W$ ⇒ an explicit $h(x)$ bound, plus the Frey margin $1/4$ (conditional transfer; arithmetic VERIFIED). Lane 3 B2.4: field abc or Vojta ⇒ explicit family bounds (not audited). | open |
| `ANCHOR-AXD` | Sol: `ZFC ⇒` the covering law and the residual certificate, both finite-dimensional. Sol's own Gate C gives no clearance for the semistable degree or Frey-abc target. | open |
| `ANCHOR-ERH` | Lane 1: `ZFC ⇒` five bounded-height Dedekind-zeta cases and the R-J equivalences. The equivalence alone scores zero as a reformulation. | open |
| `ANCHOR-ARTIN` | Lane 1: `ZFC ⇒` the 15 local pair exclusions and the edge theorem, plus a narrow-class impossibility for FE-only propagation (the virtual family). R-J with the two ordinary imbalances ⇒ `ARTIN-A5-PAIR` (conditional). | open |
| `ANCHOR-DED` | Lane 1: R-J ⇒ no $Z,P$ collision ⇒ `DED-A5-RHO4` (conditional). | open |
| `ANCHOR-GEOM` | Lane 3: `ZFC ⇒` the R-W pair, conductors, quartic decoder, degree-4 classification and (8)–(9). Fixed-quartic `AllDegrees.Mordell` ⇒ the moving quintic slice. Twin A: the decoder and the Bolza lattice. | open |

## 6. List A: uncertainties, scope limits and follow-ups

1. **General length theorems (QUALIFIED 1-04, 1-05).** Twin A B1 for arbitrary separated tails and Lane 3's (2) on the whole one-orbit class were read, not re-derived. They agree with 68/68 engine towers. An engine run on random one-orbit towers with $e\ge12$ would strengthen this; [lattice stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L984-L1062).
2. **Completeness of the zero counts (QUALIFIED 2-21).** The edge theorem needs it. Only Lane 1's argument-principle certificate establishes it; PARI confirms the on-line counts. An independent $N(T)$ computation would close it; [edge stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1683-L1780).
3. **Not audited here (outside the brief):**
   - the constants $C_0$, $C_1$ and the radical bound $(11/2)h(x)$ in Twin A B5 (only the degree count was checked);
   - the abc and Vojta budgets of Lane 3 B2.4;
   - `6665894` B3, B4 (48 jet intervals, replay only) and B5 (41959 cutoffs and no-go);
   - spar3's analytic estimates (1)–(2) and its census.

   [Replay receipts](#9-verifier-replays-and-pari-cross-check)
4. **Post-pin follow-ups.** These are Lane 3 rounds 2 and 3 (`28f9bbd`, `84e3290`), [Lane 1 sparring 3](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L3) (`62723c5`) and [Lane 2 sparring 4](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L247-L249) (`3a111eb`). They agree with this audit; none was audited. [Round 2 compatibility](astra63_w20_spar2_moduli_transport_and_rw_pluriforms.md#L264)
5. **Open global obstructions (unchanged):**
   - R-J at zero shift for the arithmetic pair;
   - Artin pair holomorphy;
   - R-W for nested or interacting orbits and residue characteristic 2;
   - the field-uniform premise of the fixed-quartic implication;
   - delocalization of the designated band residual.

   [Lane 3 List A](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L397-L405)

## 7. List B: load-bearing claims certified by the second family

1. **R-W pair.** Same field, breaks $(1,10)$ and $(4,7)$. The spectra agree at indices 1 and 2 and differ at 4, with Swan 26/38 and Artin 34/46. [Lattice stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L984-L1062)
2. **Quartic decoder.** It is unique on the congruence class, the congruence is necessary, and degree 4 is minimal; Twin A's quadratic decoder is exact on its range. [Arithmetic stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L845-L981)
3. **Degree-4 transport.** Minimal degree 4; the receiver (10) with $J(D)\sim E_1^2$; the increment bound independent of $h(P)$; the fixed-quartic ⇒ quintic absorption. [Degree-4 stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1138-L1238)
4. **Cluster 7.** The algebra and the exponents $9/8$, $9/10$ re-derive, so Carbon's upgrade is rejected; (23) holds unconditionally. [Cluster 7 stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1241-L1289)
5. **Twin A identities.** The Frey identity and resultant, the Bolza lattice and the boundary obstruction are exact. [Twin A stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1292-L1389)
6. **Order-20 inductions.** Both order-4 characters induce the irreducible faithful six. [Binary icosahedral stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1392-L1479)
7. **Virtual family.** All 30 printed bounds (15 at $\rho_1$, 15 at the endpoint) are exact floors, and the narrow FE-only rule is refuted. [Virtual stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1482-L1637)
8. **R-J.** The radius law, threshold, separation equivalence, generic shifts and Stirling neutrality re-derive. [R-J stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1640-L1680)
9. **41959 and the triplets.** The conductors and seven rows are exact, and independent PARI reproduces the 15 exclusions; the edge theorem holds given complete counts. [Edge stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1683-L1780)
10. **Sol.** The covering law, with covrad in the correct subspace, and the delocalization certificate with its two corollaries. [Sol stage](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1783-L2055)

## 8. Errata and nits

No audited claim is false, so there are no errata. The nits below are non-blocking.
- **N1 (Sol, [residual](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L19-L24)).** For odd $M$ the support starts at $\lceil M/2\rceil=(M+1)/2$, so the factor $\sqrt{M/2}$ can be sharpened to $\sqrt{\lceil M/2\rceil}$. The stated bound remains correct, and §5's $L^2=(M/2)^{k-1}E^2/p^2$ is consistent with it.
- **N2 (Lane 1, [necessity](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L103-L113)).** The constant $1/(4\beta_n)$ silently uses $\vert z\vert/R_n\le\sqrt3/2$, so that $\sum_k\vert z/R_n\vert^{2k}\le4$. This holds for large $n$ because $r=n^{\epsilon/2}=o(R_n)$.
- **N3 (Twin A, [B1](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L43)).** Twin A states its decoder for $0\le J\le e$, and this audit checks exactly that range. Lane 3's class allows $J\le3e$, and there the range matters. At $J=3e-1$ the quadratic loss $\lceil2J/3\rceil$ reaches $2e$, so for $k\ge2$ the inputs $k,J=3e-1$ and $k-1,J=0$ give the same length $2e(k-1)$. This is a scope reminder, not an error.

## 9. Verifier, replays and PARI cross-check

Verifier [`opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py`](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py), SHA-256 `ef4aade19a3e315ae9a691eb3ae03ebdaafb5ed75f15739d9acbc35b74319643`, 2,186 lines.
- It passes all 13 stages with 56,146 checks in 36.7 s.
- The same `--selftest` run then rejects 30/30 [mutation controls](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L2058-L2146). The whole run takes 39.9 s wall time with peak RSS about 99 MB.

| Stage | Checks | Seconds | Content |
|---|---:|---:|---|
| `custody` | 103 | 0.8 | pins are ancestors of HEAD; 25 inputs equal their pinned blobs, untouched since; statement TAR and the three cited definitions |
| `twinA-replay` | 48 | 3.6 | 16 Twin A scripts: source digests, exit codes and stdout digests against B0 |
| `rw-arith` | 50,370 | 0.1 | formula (2) for A and B; quadratic, degree-32 and quartic decoders for e ≤ 30; collisions; the congruence; Twin A decoder and sharpness |
| `rw-lattice` | 170 | 28.2 | 68 engine towers against (2) and the parsed B1.5 table; breaks from generator valuations; ten distinct index-4 spectra |
| `swan` | 145 | 0.0 | codimensions 8 and 6; Swan and Artin two ways; upper and inner breaks; cubic-level differents for C < 200 |
| `deg4` | 2,290 | 0.2 | discriminant, Riemann–Hurwitz triples, defects, Klein-four markings, j-invariants, receiver and pullbacks, (8), (9), (11), absorption, real-cost family |
| `cluster7` | 1,563 | 0.1 | fibre algebra, disc Q, j, common-root examples, transfer exponents, Carbon rejection, (22), (23) and the h-fold bounds |
| `twinA-extras` | 33 | 0.3 | Eisenstein cube, isogeny quotient, resultant and margin; Bolza legs, residual group and lattice cost; boundary pairs and energies |
| `sl25` | 17 | 0.2 | SL(2,5) by enumeration: Borel, derived group, both order-4 inductions, a·3b = a + c, the C10 lines |
| `virtual` | 135 | 2.1 | local factors for p < 400; 15 floors at ρ1; pole and twist orders; twisted signs and shifts for q = 5, 7; additive series; c5; χ8 endpoint zero and 15 bounds |
| `rj` | 42 | 0.1 | determinant lemma on 12 random jets; closed forms; constant lift; threshold and limit for n = 4^4 … 4^14 |
| `41959-edge` | 35 | 0.5 | field data, Frobenius types, inertia, A5 table, seven conductor rows, edge constants and inequalities, digamma sampling, PARI fixtures against §6 |
| `sol` | 1,195 | 0.5 | LP duality, the toy, 60 rank-one covering instances, the level-2 weight-16 example, 40 delocalization instances |

| Replay | Result |
|---|---|
| Lane 3 checker `--selftest` | PASS in 3.9 s, 10 mutations rejected |
| `030196b` checker `--selftest` | PASS in 173 s (288 MB), 24 mutations rejected |
| `6665894` checker `--selftest` | PASS in 564 s (1,122 MB), 16 mutations rejected |
| Twin A, 16 scripts | all exit 0; source and stdout digests equal B0 |

The PARI/GP 2.17.4 cross-check used Dedekind zetas only. The main run used 60 digits. It overflowed PARI's stack on the 41959 field from $\rho_4$ on and in that field's zero count, so a separate 38-digit run completed those values. The sextic is built as the degree-six resolvent from the twelve pentagon orderings, then `polredabs`. Condensed:

```gp
gam = lfunzeros(lfuncreate(1), 35); rhos = vector(5, j, 1/2 + I*gam[j]);
zp  = vector(5, j, lfun(1, rhos[j], 1));
\\ for each quintic f: print nfdisc(f); B'(rho_j) = lfun(lfuncreate(f), rhos[j], 1)
\\ for 5567, 536, 136: S = sextic resolvent of f; T(rho_j) = lfun(lfuncreate(S), rhos[j], 1) / zp[j]
\\ counts: #lfunzeros(lfuncreate(f), 35)
```

The fixtures enter the verifier as [`PARI_T`, `PARI_BPRIME_ABS`, `PARI_ZEROS` and `PARI_DISC`](../checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py#L1686-L1695).

## 10. Reproduction and deliverables

```sh
uv run --offline --with sympy python3 -B attacks/checks/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol_check.py --selftest
```

`--json PATH` writes the receipt. `--no-replay` skips the 16 Twin A script replays.

Deliverables, all new and untracked:
- this report;
- the verifier;
- one wiki inbox entry from agent `opus55-w20-audit`.
