# Hindsight archaeology 1/3: the Dedekind ladder, Kummer phases and the weight gap behind the three walls

Conceptual and structural hindsight, Fable 5.2 (Bedrock), 13 December 2026. Research report with a [standalone exact verifier](../checks/fable52_bedrock_w20_hindsight_archaeology_check.py). Read-only on every rollout and live file. No archive statement, tracked file or running seat was touched.

**Gate statement.** Nothing here changes a gate. Gate C stays at 1/6 kernel-compiled anchors (Row 20) and 3/41 paper-closed rows (20, 27, 31). Gate D stays at 0/6 and 0/41. The [frontier's validation addendum](FIVE_BIN_FRONTIER.md#L18) records that the compiled adapters of Rows 27 and 31 still carry four proof arguments, so only Row 20 is kernel-compiled as a whole file. Nothing here uses Rows 27 or 31. Every theorem below is paper mathematics without a Lean proof, so it carries no Gate C credit. The finite claims are machine-checked by the verifier, which is evidence for those finite claims only.

**What this seat found.** Three abandoned steps in the traces can be finished, and they turn out to be one structure seen from three walls.

| Priority | Abandoned step and where it stopped | What is done here | What remains |
|---|---|---|---|
| 1 · Wall 2 | Dream Seat test DED-T1 was defined and never run (03:L1671, handback 03:L4829–4862). Its "virtual module" criterion was withdrawn at step 82 (03:L1943). | §1.1. The test is run on all five groups. Both predictions hold. The withdrawn criterion becomes a ladder of four cones, with one new law in four fields. The $C_{30}$ countermodel is the uniform matroid $U_{2,3}$, and it is a module function for $S_3$. Mixed differences of higher order are laws on permutable families and can fail on others. | The module itself. Every rung of the ladder is blind to $\theta=\chi_3-\chi_{3'}$. |
| 2 · Wall 3 | Dream Seat step 39 stopped at "the ℓ-division field of the point ramifies at v exactly when ℓ does not divide k_v … turn that into a usable descent argument" (03:L655, after 03:L645–651). The final report has no such statement. | §1.2. Phase denominators are Kummer ramification indices (Lemma K). Theorem PD is the pointwise form of a bound Programm A already has: its hypothesis (A5) weights every pole by $1/n_v^2$, and (PD) puts the phase denominator $e_v(P)$ of the point in place of the pole order $n_v$. It gives $\widehat h(P)\ge\eta^3h(j)/72$. | The Kummer-deep branch, which contains B5. The live Programm A report now proves that no argument of this class gives even an absolute bound there (its §§1.78–1.79). |
| 3 · Walls 1–3 | Lab §1.41 (01b:L4045–4077), Programm A §1.73 (02b:L4650–4658) and Dream Seat step 39 use the same local object without naming it. | §3.1. One extension, the Tate extension at a multiplicative place, is priced by all three. | A statement with an effective denominator. Hunch only. |

Three things I first took for new are already in the record, and are used below as replays only: the two-prime theorem for cyclic groups ([frontier L49](FIVE_BIN_FRONTIER.md#L49)), the $S_5$ equivalence ([Astra closure](astra63_w20_6subagent_closure_pusher_s1_s6.md#L215-L223)), and the matroid reading of Row 18 ([Carbon CT-1](carbon_w20_atg_core_dissection_and_common_theory.md#L124), [Carbon archaeology, Isomorphism I](carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md#L112-L116)). A fourth overlap landed while I was writing. The [final report of the Dreaming v2 seat](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md) proves the circuit-frame form of Row 18 ([its Lemmas L1 to L4](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L50-L133)) and names an honest module as the datum missing on Wall 2 ([its candidate C1](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L237-L264)). Bridge A and proposal P1 cite it and claim nothing on Wall 1 beyond it. A fifth overlap I found only in my last sweep, in a part of the bundle I had not read: Programm A §1.2 (02b:L68, L88–99) already has the energy bound with all poles weighted by $1/n_v^2$ and with the same archimedean term. §1.2 below is corrected for it, and §4.2 records the error.

### Source boundaries

The shorthand 01 to 08 means the files of the scrubbed bundle `hindsight_archaeology_w20_0305z`, with 01b and 02b separate. A citation `03:L645` is a line of that snapshot. The bundle caps long steps, and I did not read everything.

| File and SHA-256 prefix | What I read | What I did not read |
|---|---|---|
| 01 `ba3b1f89020dd02f`, 02 `5da2472a8dc93650` | Step headings and all assistant messages. Steps 1790 (01) and 737, 1153, 1262, 1424, 1647, 1782 (02). | The thinking of the other steps. The bundle gives summaries there. |
| 01b `d739cb6c4821a05a` | L1084–1160, L3917–3946, L4045–4160, L4172, L4186. | The bodies of §§1.1–1.36. |
| 02b `721c154eff864804` | L4629–4672 and the lines cited in §4. In the last sweep also L44–127 (§1.2) and the lines found by searching for (A5). | The other bodies of §§1.1–1.72. |
| 03 `ffc73e286253ac1e` | Steps 30, 39, 56, 82–94, 117 and the handback (step 214). | Text the bundle trimmed. Step 39 alone has 95,171 characters removed after L657. |
| 04 `f55d9bd89bd18b4d`, 06 `ba04f0cc637eccf3` | All 33 and all 45 steps, as far as the bundle gives them. | — |
| 05 `0a0ff982f8b0f03d` | All assistant and user messages, both handbacks, a search for abandoned turns. | Most thinking steps. |
| 07 `f9fc134e9b51fe48` | The Seat 12 segment, L315–483. | The Seat 9 segment (FourTerm and PolynomialValues), which is under the freeze. 42 KB are cut at L362. |
| 08 `fe6d413256144d35` | L49–79, L95–108, L183–211, L281–307, L388–399, L523–533 and all headings. | The bodies of Paid 3 §§1.2–1.4. |

Reading pin `ef5ff91`. The checkout moved several times during the work, last to `2050d04`, and the line anchors below refer to that commit. After each move I searched the reports it added for the objects of this report: the wave 21 progress validation with its three wall reports, the Dreaming v2 seat report, the Cycle 3 review, the [triage of the ten wave 21 returns](../wave-21/astra63_w21_d13_d23_10x6pro_hostile_triage.md) and the wave 21 intake audit. The overlaps are the two with the Dreaming v2 report named above and one line of the triage, on the hierarchy of mixed differences for abelian profiles, which §1.3 cites. The two running seats keep writing to untracked files, and the bundle is an earlier snapshot of them: 02b ends at §1.73, and the *live Programm A report* *(private archive)* had reached §1.95 at my last sweep. I read its new headings and the statements of its §§1.78–1.81 and 1.92–1.95, read-only, and did not audit them. In the live Lab report I searched for the Dedekind objects of §1.1 and found none. I re-read [errata rows 175–177 and 179–187](ACTIVE_ERRATA.md#L175-L187) and the two sibling archaeology reports ([Astra](astra63_w20_hindsight_archaeology_persistent_dreamers.md), [Carbon](carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md)) by headings and the sections cited below. Row 178 and a few other lines were withheld by the line filter for blind material, and I did not read them. One instant context query was run (see the end).

## 1. LOAD-BEARING PROVED

Tags are [kind | check status | scope]. "Unchecked" means no independent review and no Lean proof. "Machine-checked" refers to the finite statement named, in exact arithmetic, by the verifier section given.

### 1.1 Row 10 is a polymatroid, Row 04 is a linear representation of it

**Setting.** Let $L/k$ be Galois with group $G$ and fix $s_0\ne1$. For $H\le G$ put $F(H)=\operatorname{ord}_{s_0}\zeta_{L^H}$. For a Galois-orbit sum $\psi$ of irreducible characters put $n_\psi=\operatorname{ord}_{s_0}L(s,\psi)$, an integer by Brauer, and $d_\psi(H)=\dim V_\chi^H$ for any constituent $\chi$ of $\psi$. Then $F(H)=\sum_\psi n_\psi d_\psi(H)$. A *formal order vector* is any integer vector $(n_\psi)$. All orders written $n_d$, $n_{2_a}$, $n_{2+2'}$ below are orders of orbit sums. A module $V$ with $\dim V^H=F(H)$ for all $H$ exists exactly when all $n_\psi\ge0$. On the subfields of $L$ the two clauses of [`DedekindConjecture.lean`](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22) read

$$\text{Quotient: }F(H')\ge F(H)\ \ (H'\le H),\qquad \text{Compositum: }F(H_1\cap H_2)+F(\langle H_1,H_2\rangle)\ge F(H_1)+F(H_2).$$

The Dream Seat's [DS-M](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L92-L115) already reads these as the monotone and modular laws of $H\mapsto\dim V^H$, and shows on $C_{30}$ that the laws do not force a module. What follows is the structure behind that remark.

**Lemma 1 (join homomorphism) [theorem | unchecked | universal].** Let $V$ be a finite-dimensional complex $G$-module and $I_HV=\sum_{h\in H}(h-1)V$. Then $V=V^H\oplus I_HV$, and

$$I_{\langle H,K\rangle}V=I_HV+I_KV,\qquad I_{H\cap K}V\subseteq I_HV\cap I_KV.$$

*Proof.* Let $e_H$ be the averaging idempotent. Each $(h-1)V$ lies in $\ker e_H$, and $v\in\ker e_H$ gives $v=v-e_Hv=|H|^{-1}\sum_h(1-h)v\in I_HV$. So $I_HV=\ker e_H$ is a complement of $V^H$. For the join use $hk-1=(h-1)k+(k-1)$ and $kV=V$, by induction on word length. The inclusion is clear. $\square$

So for subgroups $H_1,\dots,H_m$ and $J_S=\langle H_i:i\in S\rangle$ the function

$$\rho_V(S)=\dim\sum_{i\in S}I_{H_i}V=\dim V-\dim V^{J_S}$$

is the rank function of an arrangement of subspaces. In matroid language it is a *linearly representable polymatroid*, and the two clauses are exactly the polymatroid axioms (monotone, submodular) for $\rho$. This gives four cones of order functions on a fixed $G$. The first three are nested, and the fourth contains (L).

| Cone | Definition | Meaning |
|---|---|---|
| (P) polymatroid | both clauses on all pairs of subgroups | Row 10 at $s_0$ on the subfields of $L$ |
| (I) Ingleton | (P) and inequality (1) below on all quadruples | Row 10 and the four-field law |
| (L) linear | all orbit-sum orders $n_\psi\ge0$ | Row 04 for Galois-orbit sums at $s_0$, that is, a module exists |
| (C) coverage | relative mixed differences of every order on pairwise permutable families are $\ge0$, see (c) | necessary for (L) in every group, equal to (L) when $G$ is abelian |

**Proposition 2 [theorem | unchecked | universal, finite parts machine-checked].** (L) $\subseteq$ (I) $\subseteq$ (P) and (L) $\subseteq$ (C) for every finite group. The further statements (a) to (f) hold.

**(a) The Ingleton–Dedekind law.** For every $G$-module $V$ and subgroups $H_1,\dots,H_4$, with $f(J)=\dim V^J$,

$$f(H_1)+f(H_2)+f(J_{123})+f(J_{124})+f(J_{34})\ \ge\ f(J_{12})+f(J_{13})+f(J_{14})+f(J_{23})+f(J_{24}).\tag{1}$$

*Proof.* Put $A,B,C,D=I_{H_1}V,\dots,I_{H_4}V$ and $W=A\cap B$. Since $(A+C)\cap(B+C)\supseteq W+C$,

$$\dim W-\dim(W\cap C)\le\dim(A+C)+\dim(B+C)-\dim(A+B+C)-\dim C,$$

and the same with $D$. Also $\dim(W\cap C)+\dim(W\cap D)\le\dim W+\dim(C\cap D)$. Adding the three lines and writing every intersection of two spaces as a sum of dimensions gives Ingleton's inequality $\rho(1)+\rho(2)+\rho(123)+\rho(124)+\rho(34)\le\rho(12)+\rho(13)+\rho(14)+\rho(23)+\rho(24)$. Substitute $\rho(S)=\dim V-f(J_S)$ from Lemma 1. $\square$

In zeta terms, with $K_i=L^{H_i}$ any four intermediate fields (the fixed field of a join is the intersection of the fixed fields),

$$Z(s)=\frac{\zeta_{K_1}\,\zeta_{K_2}\,\zeta_{K_1\cap K_2\cap K_3}\,\zeta_{K_1\cap K_2\cap K_4}\,\zeta_{K_3\cap K_4}}{\zeta_{K_1\cap K_2}\,\zeta_{K_1\cap K_3}\,\zeta_{K_1\cap K_4}\,\zeta_{K_2\cap K_3}\,\zeta_{K_2\cap K_4}}=L(s,\mathcal I),$$

where $\mathcal I$ is a genuine character without trivial constituent (five poles against five). So Row 04 for orbit sums implies that $Z$ is entire. It uses only intersections of fields, no compositum. The verifier confirms that $\mathcal I$ is genuine on all 39,918,126 subgroup quadruples of $\mathrm{SL}_2(\mathbb F_3)$, $A_5$, $S_5$ and $\mathrm{SL}_2(\mathbb F_5)$ (section E, the $S_5$ and $\mathrm{SL}_2(\mathbb F_5)$ sweeps in full mode).

**(b) (1) is not a formal consequence of Row 10 [counterexample | machine-checked | instance].** On $C_{210}$ take the formal orders $n_{10}=n_{14}=n_{15}=n_{21}=n_{35}=n_{210}=1$, $n_{70}=n_{105}=-1$ and all others $0$. Every Quotient and Compositum inequality holds, all $F(H)\ge0$, and (1) at the subgroups of orders $2,3,5,7$ has value $-1$ (D3–D5). On $C_{30}$, by contrast, every instance of (1) is a nonnegative combination of the two clauses (D2, all 74 distinct forms). This is formal independence only. For abelian groups Row 04 is known, so $Z$ is entire there unconditionally.

**(c) Mixed differences of order three and above are laws on permutable families, and not in general [theorem | unchecked | universal, with a machine-checked counterexample and census].** Let $H_1,\dots,H_m$ pairwise permute, $H_iH_j=H_jH_i$, and let $N$ be a subgroup of all of them. Then for every module, with $J_\emptyset=N$, the relative mixed difference $\sum_{S\subseteq[m]}(-1)^{\#S}F(J_S)$ equals $\dim\big(V^N\cap\bigcap_iI_{H_i}V\big)$ and is $\ge0$. *Proof.* $e_He_K$ and $e_Ke_H$ are the uniform averages over $HK$ and over $KH$. In $\mathbb Q[G]$ they agree exactly when $HK=KH$, and then both equal $e_{\langle H,K\rangle}$. So the $e_{H_i}$ commute, $\prod_{i\in S}e_{H_i}=e_{J_S}$ for nonempty $S$, and $e_N\prod_i(1-e_{H_i})$ is a projection whose trace is the mixed difference. $\square$ This covers every family in an abelian group, where it counts the characters of $V^N$ that are nontrivial on each $H_i$, and every family of normal subgroups in any group. Order one is the Quotient clause, and order two with $N=H_1\cap H_2$ is the Compositum clause for a permutable pair. The choice $N=\bigcap_iH_i$ is the sharpest, since a smaller $N$ adds $F(N)-F(\bigcap_iH_i)\ge0$.

Without permutability the law fails. Let $S_3$ act on its reflection plane $V$ and let $H_1,H_2,H_3$ be the reflection subgroups. Then $F(1)-\sum F(H_i)+\sum F(\langle H_i,H_j\rangle)-F(G)=2-3+0-0=-1$ (C1, C2). On $\mathrm{SL}_2(\mathbb F_3)$, $A_5$, $S_5$ and $\mathrm{SL}_2(\mathbb F_5)$ the third mixed difference over $N=1$ is a genuine character on all 99, 849, 13,480 and 2,070 pairwise permutable triples, and has a negative multiplicity for 1, 22, 264 and 48 of the distinct characters that the other triples give. In the sharp form these triples give 4, 5, 61 and 11 distinct nonzero characters, and all of them lie in the cone $\mathcal D(G)$ of (e) (section E). So on these four groups the law adds nothing to Row 10, while on $C_{30}$ it does, by (d). The record asks for the third mixed difference "on three independent quotient directions" as a necessary diagnostic for a proposed module ([Astra Cycle 2](astra63_w20_4h_cycle2_reassessment_and_ee_metareview.md#L255), [frontier L74](FIVE_BIN_FRONTIER.md#L74)). If the directions are quotients of $G$, that is normal subgroups, the diagnostic is valid by the law above. For three arbitrary subfields it is not. For three subspaces the polymatroid axioms are already complete, and (1) is the first law beyond them that holds for all families (Hammer, Romashchenko, Shen and Vereshchagin, quoted from memory).

**(d) The $C_{30}$ countermodel is $U_{2,3}$, and it is a module function for $S_3$ [equivalence | machine-checked | instance].** The Dream Seat's order function ($n_6=n_{10}=n_{15}=1$, $n_{30}=-1$) has $\rho(A)=\min(|A|,2)$ on subsets $A$ of $\{2,3,5\}$ (D1). This is the rank function of the uniform matroid $U_{2,3}$: three points on a line, the matroid of the forms $X,Y,X+Y$. It is linearly representable, by the three reflection lines in (c). By (c) it is not a module function for any group in which the three subgroups pairwise permute, and so for no abelian group. There, commuting actions have a common eigenbasis, which gives $\rho(A)=\sum_{D\cap A\ne\emptyset}N_D$ with $N_D\ge0$ the number of basis characters that are nontrivial exactly on the $H_i$ with $i\in D$. Here Möbius inversion gives $N_{\{i,j\}}=1$ and $N_{\{1,2,3\}}=n_{30}=-1$. So failing to be a module function is a statement about the group, not about the lattice function, and the obstruction on $C_{30}$ is distributivity of commuting fixed spaces.

**(e) DED-T1, the law cone against the module cone [computation | machine-checked | instance].** Let $\mathcal D(G)$ be the cone generated by all Quotient and Compositum characters. Membership is decided by an exact rational simplex, and every non-member comes with a formal order vector that obeys every law and has a negative entry.

| $G$ | Subgroups (classes) | Law instances (distinct) | Orbit sums in $\mathcal D(G)$ | Not in $\mathcal D(G)$, with certificate |
|---|---|---|---|---|
| $C_{30}$ | 8 | — | all $\psi_d$, $d<30$ | $\psi_{30}$; orders $(0,0,0,0,1,1,1,2)$ of the Dream Seat (B2, B3) |
| $\mathrm{SL}_2(\mathbb F_3)$ | 15 | 147 (20) | $\omega+\omega^2$, $3$, $2_b+2_c$ | $2_a$; $(n_3,n_{2_a},n_{2_b+2_c})=(2,-1,2)$ |
| $A_5$ | 59 (9) | 1,957 (39) | $3+3'$, $4$, $5$ | none |
| $S_5$ | 156 (19) | 13,179 (226) | $\mathrm{sgn}$, $4$, $4'$, $5$, $5'$, $6$ | none |
| $\mathrm{SL}_2(\mathbb F_5)$ | 76 (12) | 3,239 (82) | $3+3'$, $4$, $5$, $6'$ | $2+2'$ and $4'$; $(n_{2+2'},n_{4'},n_{6'})=(-1,0,1)$ and $(0,-1,2)$ |

Both predictions of the [Dream Seat](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L261) hold: $\mathcal D(A_5)$ is the full orbit-sum cone and $\psi_{30}\notin\mathcal D(C_{30})$. Explicit decompositions, each checkable by degrees:

- $A_5$: $3+3'=\pi_{C_5}-\pi_{D_5}$, $4=\pi_{A_4}-\pi_{A_5}$, $5=\tfrac12(\pi_{V_4}-\pi_{A_4})$. The Quotient clause alone suffices.
- $S_5$ (E7, E8): $\mathrm{sgn}=\pi_{A_5}-\pi_{S_5}$, $4=\pi_{S_4}-\pi_{S_5}$, $5'=\pi_{F_{20}}-\pi_{S_5}$, $6=\tfrac12(\pi_{C_5}-\pi_{D_5})$, and from the Compositum clause $4'=\pi_{A_4}+\pi_{S_5}-\pi_{S_4}-\pi_{A_5}$, $5=\pi_{D_5}+\pi_{S_5}-\pi_{F_{20}}-\pi_{A_5}$. The Quotient-only cone misses exactly $4'$ and $5$. The equivalence of Row 10 and Row 04 in an $S_5$ tower is [on record](astra63_w20_6subagent_closure_pusher_s1_s6.md#L215-L223), where $\mathrm{sgn}$ and $6$ are taken from Hecke. The run adds that no Hecke input is needed and that the Compositum clause cannot be dropped: $L(s,4')=\zeta_{K(\sqrt D)}\zeta_{\mathbb Q}/(\zeta_K\zeta_{\mathbb Q(\sqrt D)})$ for a quintic field $K$ with discriminant field $\mathbb Q(\sqrt D)$.
- $\mathrm{SL}_2(\mathbb F_3)$: $\omega+\omega^2=\pi_{Q_8}-\pi_G$, $3=\tfrac12(\pi_{C_2}-\pi_{C_4})$, $2_b+2_c=\pi_{C_3}-\pi_{C_6}$. The doublet $2_a$ never occurs alone. For two Sylow 3-subgroups, $\pi_1+\pi_G-\pi_{C_3}-\pi_{C_3'}=2\cdot2_a+(\omega+\omega^2)+3$, the pair of [KC-DED-1](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L203). Artin is known for this group (Langlands–Tunnell), so the certificate shows only that Row 10 is formally weaker than Row 04 here.
- $\mathrm{SL}_2(\mathbb F_5)$ (E3–E5): $6'=\tfrac12(\pi_{C_5}-\pi_{C_{10}})$. In the coordinates $(n_{2+2'},n_{4'},n_{6'})$ the faithful parts of all law characters are generated by $(0,0,2)$, $(0,2,2)$, $(2,0,2)$, $(2,4,2)$. So if the orders of the $A_5$ characters are $\ge0$, the clauses hold as soon as

$$n_{6'}\ge0,\quad n_{4'}+n_{6'}\ge0,\quad n_{2+2'}+n_{6'}\ge0,\quad n_{2+2'}+2n_{4'}+n_{6'}\ge0,$$

and these four are also necessary when the $A_5$ orders vanish at $s_0$. This answers the converse left open in DED-T1: of the three sufficient signs on record ($z=n_4\ge0$, $n_{4'}\ge0$, $n_2+n_{2'}\ge0$; [384 audit, item 5](fable52_bedrock_w20_hostile_audit_openai_math_384_and_transcendence.md#L209)), the clauses force the first, through the quintic field, and neither of the other two. The same item records that $n_{6'}\ge0$ is a monomial row, so the first of the four inequalities is known. The last is the spin part $2a+2b+4c+2d$ of the join–meet character $D_{73}$ of the record ([errata row 176](ACTIVE_ERRATA.md#L176)). What the census adds is that these four are all.

**(f) Every rung is blind to $\theta$ [theorem | machine-checked finite part | class].** Each law above is an inequality in the numbers $F(H)=\langle\Theta,\pi_H\rangle$, where $\Theta=\sum_\chi\operatorname{ord}_{s_0}L(s,\chi)\,\chi$ is the Heilbronn character with the individual orders. On $A_5$ the 59 permutation characters span rank $4$ of $5$, and their common kernel is $\mathbb Z\theta$ with $\theta=\chi_3-\chi_{3'}$ (A3–A5). No rung can separate $n_3$ from $n_{3'}$. This is the known restriction to orbit sums, now stated for the whole ladder.

**What the ladder is and is not.** It classifies the formal obstructions: abelian modules are coverage functions, modules are linear polymatroids, Row 10 is the polymatroid cone. It proves no case of Row 04. Its laws beyond the two clauses, (1) and the mixed differences of (c), have no instance among the four nonabelian groups tested that is not already a consequence of Row 10: of 4,647 distinct nonzero Ingleton characters and 81 sharp third differences on permutable triples none lies outside $\mathcal D(G)$. Mixed differences of order four and above were not swept. The half of DED-T1 that adds the monomial cone was not run.

### 1.2 Phases are Kummer classes: the step the Dream Seat left at 03:L655

**Setting.** Let $E$ be an elliptic curve over a number field $K$ and $v$ a finite place of multiplicative reduction. Over the unramified extension that splits the reduction, $E$ is a Tate curve $E_q$ with $n_v=v(q)$, and a point $P$ corresponds to $u$ modulo $q^{\mathbb Z}$. Put $k_v=v(u)\bmod n_v$. The *phase* is $t_v=k_v/n_v\in\mathbb Q/\mathbb Z$ and the *phase denominator* is $e_v=n_v/\gcd(n_v,k_v)$, the order of $P$ in the component group.

**Lemma K (local Kummer classes) [theorem | unchecked | universal].** Let $m$ be prime to the residue characteristic.

1. $E(K_v^{\rm nr})/m\cong\mathbb Z/\gcd(m,n_v)$ by $P\mapsto k_v$. So $P\in mE(K_v^{\rm nr})$ exactly when $\gcd(m,n_v)\mid k_v$.
2. $K_v^{\rm nr}(E[m])$ has ramification index $m/\gcd(m,n_v)$, and $K_v^{\rm nr}(E[m],m^{-1}P)$ has $m/\gcd(m,n_v,k_v)$. The Kummer extension of $P$ at level $m$ therefore has ramification index $\gcd(m,n_v)/\gcd(m,n_v,k_v)$. For $m=n_v$ this is $e_v$. For a prime $\ell\mid n_v$ it is $\ell$ or $1$ according as $\ell\nmid k_v$ or $\ell\mid k_v$.

*Proof.* The units of $K_v^{\rm nr}$ are $m$-divisible by Hensel's lemma, so the valuation identifies $(K_v^{\rm nr})^\times/q^{\mathbb Z}$ modulo $m$-th powers with $\mathbb Z/(n_v\mathbb Z+m\mathbb Z)$. For the second part, $E[m]$ is generated by $\zeta_m$ and $q^{1/m}$, and $m^{-1}P$ adds $u^{1/m}$. The tame extension generated by $m$-th roots of elements of valuations $n_v$ and $k_v$ has value group $\tfrac1m(n_v\mathbb Z+k_v\mathbb Z)+\mathbb Z$. $\square$ The lattice arithmetic is machine-checked for $n,m\le40$ and $\le24$ (F1, F6).

The last sentence of part 2 is the sentence at which the Dream Seat stopped (03:L651–655). The lemma says more: *the phase denominator is the inertial order of the Kummer class of the point*, to the extent that $n_v$ is prime to the residue characteristic.

**Isogeny rules [theorem | unchecked | universal].** The toric quotient $E_q\to E_{q^b}$, $u\mapsto u^b$, sends $(n,t)$ to $(bn,t)$. The quotient $E_q\to E_{q'}$ with $q'^b=q$ sends $(n,t)$ to $(n/b,bt)$, in agreement with $\sum_{j<b}B_2(t+j/b)=B_2(bt)/b$ (F2). So a toric quotient never changes a phase, and the curve $E_i^+$ of Programm A §1.73 (02b:L4650) is the member of its class with the largest pole order.

**Lemma F (mean and Fejér) [theorem | machine-checked on a grid | universal].** Let $t=k/n$ have exact denominator $e$. Then

$$\frac1e\sum_{m=1}^eB_2(\{mt\})=\frac1{6e^2},\qquad \sum_{i,j=1}^NB_2(\{(i-j)t\})\ \ge\ \frac{N^2}{6e^2}\quad(N\ge1),$$

with equality when $e\mid N$. *Proof.* $B_2(\{x\})=(2\pi^2)^{-1}\sum_{m\ne0}e^{2\pi imx}/m^2$, so the double sum is $(2\pi^2)^{-1}\sum_{m\ne0}|\sum_ie^{2\pi imit}|^2/m^2$. Keep the terms with $e\mid m$. The mean is the distribution relation. $\square$ (F3, F4.) So the multiplicative part $\tfrac12B_2(t_v)\log|j|_v$ of the local height, averaged over the multiples of $P$, is $\log|j|_v/(12e_v^2)=\gcd(n_v,k_v)^2\log Nv/(12n_v)$.

**Theorem PD (phase-denominator energy bound) [theorem | unchecked | universal; the archimedean input is quoted].** Let $E/K$ be semistable (pass to a finite extension otherwise; all quantities are normalized) and $P\in E(K)$ nontorsion. Write $h(j_E)=\sum_vH_v$ with $H_v$ the share of the place $v$, so $H_v=n_v\log Nv/[K:\mathbb Q]$ at a multiplicative place, and put

$$\delta(P)=\sum_{v\ \rm multiplicative}\frac{H_v}{e_v(P)^2}.$$

Then for every integer $N\ge2$, with $\widehat h$ the canonical height of the divisor $(O)$,

$$\widehat h(P)\ \ge\ \frac1{2(N^2-1)}\left[\delta(P)-\frac{h(j_E)+6\log N+192/5}{N}\right].\tag{PD}$$

**Corollary.** If $0<\eta\le1$, $\delta(P)\ge\eta\,h(j_E)$ and $h(j_E)\ge77+12\log(3/\eta)$, then $\widehat h(P)\ge\eta^3h(j_E)/72$.

*Proof.* Sum the local decomposition of $\widehat h((i-j)P)$ over $1\le i\ne j\le N$. The left side is $\widehat h(P)N^2(N^2-1)/6$ (F7). Good places contribute $\ge0$. At a multiplicative place Tate's formula gives $\lambda_v(Q)\ge\tfrac12B_2(t_v(Q))\log|j|_v$, so by Lemma F the sum over $i\ne j$ is at least $\tfrac1{12}\log|j|_v\,(N^2/e_v^2-N)$, the $N$ diagonal terms $B_2(0)=\tfrac16$ being removed. At an archimedean place I quote the energy bound used in DS-RD and DS-RM, $\sum_{i\ne j}\lambda_v(z_i-z_j)\ge-\tfrac12N\log N-\tfrac1{12}N\log^+|j|_v-\tfrac{16}5N$ (Elkies, in the explicit form of Hindry–Silverman and Baker–Petsche). Since every finite place with $|j|_v>1$ is multiplicative, the total is $\tfrac{N^2}{12}\delta-\tfrac N{12}h(j)-\tfrac N2\log N-\tfrac{16}5N$, which is (PD). For the corollary take $N=\lceil2/\eta\rceil$, so $2/\eta\le N<3/\eta$. Then $h/N\le\eta h/2$ and $(6\log N+192/5)/N\le\eta(3\log(3/\eta)+96/5)\le\eta h/4$, so the bracket is $\ge\eta h/4$, and $2(N^2-1)<18/\eta^2$. $\square$ The algebra and the corollary on 45 values of $\eta$ are machine-checked (F8).

**Relation to the record.** The method and the archimedean term are those of Programm A §1.2 (02b:L88–99), which follows Coach 3's A4 and Baker–Petsche. That section proves $\widehat h(Q)\ge(1+H)V^{-21}$ under its hypothesis (A5), whose third branch is $\sum_vd_v/n_v^2\ge(1+H)/U$ with $d_v$ the pole weights and $n_v$ the pole orders. It uses the frequency $e(w/v)\,n_v$, which is trivial on the phases of every point (02b:L97). (PD) uses the frequency $e_v(P)$, which is trivial on the phases of the multiples of the given point. Since $e_v(P)\mid n_v$, $\delta(P)\ge\sum_vd_v/n_v^2$, so on semistable curves (PD) contains that branch with explicit constants and is stronger for points of small phase denominator. At the other end, [DS-RM](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L65-L75) and inequality (10) of the [sibling Astra seat](astra63_w20_hindsight_archaeology_persistent_dreamers.md#L211-L223) count only the places of phase zero, with weight one. (PD) interpolates between the two with the weight $1/e_v(P)^2$. That interpolation, the explicit constant and the reading of $e_v$ by Lemma K are what this section adds. With the sibling's archimedean constant $1/50$ the term $192/5$ would become $6/25$. I did not re-derive that constant. DS-RM says that inertia in the *point field* kills the phase of a conjugate difference. Lemma K says that inertia in the *division field* measures the phase of the point. These are the two ramification-theoretic faces of one local class. The content of Lemma K is classical Tate-curve theory. I found no statement of it in the record.

**B5 is the Kummer-deep case [computation | machine-checked | instance].** In the family B5 of Carbon Paid 1 (08:L49–79) the phases at the pole primes are $\pm i/p$ with pole order $2p$. So $e_v=p$ there, $\sum_{i=1}^{p-1}B_2(i/p)=(1-p)/(6p)<0$, and $\delta(P)$ is the pole mass divided by $p^2$ (F5). (PD) then gives a bound of order $H/p^6$ and multiplication by $p$ gives order $H/p^2$. No energy argument on multiples of $P$ is uniform in $p$ here. The curve-level form of this is on record: the diffuse examples of Programm A fail (A5) because $\sum d_w/n^2=H/n^2$ (02b:L835). The *live Programm A report* *(private archive)* goes further. Its §1.78 constructs quartic points for which the whole local heights at all bad, infinite and prescribed good places sum to $o(a^2)$ on every multiple $[a]P$, uniformly in $a$, and its §1.79 extends this to every nonnegative combination of multiples. I read these statements and did not audit them. In the language of Lemma K: B5 is the regime in which the Kummer classes of $P$ are ramified of order $p$ at all of the pole mass. The uniform bounds on record for B5 use a second mechanism (the trace argument of Programm A (166), open on the locus (167)). Also $B_2(\tfrac12)=\tfrac16-\tfrac14=-\tfrac1{12}$ is the single-point slope in Carbon's parity discussion, and doubling repairs the phase $\tfrac12$ but not $\tfrac13$, since $B_2(\tfrac13)+B_2(\tfrac23)=-\tfrac19$.

### 1.3 Replays used by the bridges

These are statements of the record, re-checked here because §3 uses them. None is new.

- **$A_5$ [machine-checked].** 59 subgroups in 9 classes. $\mathrm{Reg}+1-2\pi_{C_5}=\chi_3+\chi_{3'}+4\chi_4+3\chi_5$ is the Compositum character of each of the 15 pairs of Sylow 5-subgroups. The three Lab witnesses have $R_{37}=-2,-1,-1$ and $(\mathrm G)=R_{37}b^3=-16,-125,-125$, are genuine on every cyclic subgroup, and violate the Quotient clause for the quintic field since $\pi_{A_4}-1=\chi_4$. The bare $\theta$ fails the cyclic test (A1–A10).
- **Cyclic groups [machine-checked].** For $\omega(n)\le2$ every orbit-sum order is one Quotient or Compositum form. For $\omega(n)\ge3$ the model $f(d)=\max(\#\{p,q,r\mid d\}-1,0)$ obeys every pair law and has third mixed difference $-1$ (B1, B2, all $n\le3000$ in full mode). This is the two-prime theorem of [Fable Cycle 2 §1.4](FIVE_BIN_FRONTIER.md#L49). Its extension to every order is now on record as well: on $k$ primes the profile $\binom s{k-1}-\binom sk$ passes all mixed differences below order $k$ and fails at order $k$ ([triage of D19](../wave-21/astra63_w21_d13_d23_10x6pro_hostile_triage.md#L143); I checked the Pascal identity by hand, not in the verifier).
- **Row 18 configurations [machine-checked].** $X,Y,Z,X+Y+Z$ is the uniform matroid $U_{3,4}$: connected, and every proper flat $F$ has $|F|/4<\operatorname{rk}F/3$. $X,Y,X+Y,Z$ is $U_{2,3}\oplus U_{1,1}$: $Z$ is a coloop and the flat $\{X,Y,X+Y\}$ has $3/4>2/3$ (G1, G2). At $x=(a,b,ab)$ the frame product over the primes of $ab$ is exactly $H(x)^{-3}$ (G3). The conic witness $z=(a^2,ab,b(a+b))$ of [errata row 176](ACTIVE_ERRATA.md#L176) lies on the connected circuit and has no normal of house below $\max(a,b)$ (G4). By [row 179](ACTIVE_ERRATA.md#L179) the literal row also needs the strict height threshold, which these small witnesses do not test.
- **Lab §1.41 [machine-checked].** The Gram matrix of the projected Hecke slots $z_i=e_i-(p+1)^{-1}\sum_je_j$ has rank $p$ for $h=1$ and $p+1$ for $h\ge2$, and $p+1>2\sqrt p$ (W1, W2).

### 1.4 What was actually checked

The verifier uses the Python standard library only, with exact integer and rational arithmetic and a small class for $\mathbb Q(\sqrt5)$. Cone membership is an exact phase-one simplex with Bland's rule. Subgroup lattices are computed from multiplication tables.

| Section | Content | Checks (default / full) | Planted changes rejected |
|---|---|---|---|
| A | $A_5$ table, 59 subgroups, marks kernel, degree-37 character, Lab witnesses | 10 / 10 | 4 |
| B | cyclic groups, $n\le700$ / $n\le3000$ | 3 / 3 | 2 |
| C | $S_3$ reflection lines | 2 / 2 | 1 |
| D | Boolean lattices $B_3$, $B_4$, Ingleton forms | 5 / 5 | 1 |
| E | DED-T1, third mixed differences and Ingleton sweeps on $\mathrm{SL}_2(\mathbb F_3)$, $A_5$, $S_5$, $\mathrm{SL}_2(\mathbb F_5)$ | 22 / 33 | 4 / 6 |
| F | Kummer lattice, Bernoulli sums, Fejér, B5 pattern, (PD) | 8 / 8 | 4 |
| G | Row 18 matroids and witnesses | 4 / 4 | 2 |
| W | Gram matrix and eigenvalue gap | 2 / 2 | 1 |
| Total | | 56 / 67 | 19 / 21 |

On the AWS worker (Python 3.12.3, fresh directory, byte-identical file): default mode 56/56 checks and 19/19 rejections in 11.6 s, full mode 67/67 and 21/21 in 131.8 s, both exit 0. The logs stay in the run directory on the worker (SHA-256 `83589e165688b1e11a57af051ba268433f18984b8ef2d89f3bca1d4a8ccead22` default, `2cd4a0a4b6ff9e0ccfc3ef23db98e11cd0e3c7d23d703a73f8a05c51bdfe8910` full). Locally: 6.1 s and 65.0 s with the same counts. Three earlier versions of the verifier were run there as well, each in its own directory, and those directories are left in place. The checks cover the finite statements named above. They do not check Lemma 1, Lemma K, the proof of (1), the proof of the law in (c), Theorem PD beyond its algebra, or any analytic input.

## 2. CONDITIONAL / PARTIAL (SKETCH)

### 2.1 The Kummer-deep branch: minimal lemma and kill test

**What (PD) leaves open [implication | unchecked | class].** Let $E/K$ be semistable of degree $\le d$ with pole mass $h_{\rm mult}=\sum_{v\ \rm mult}H_v\ge\tfrac12h(j_E)$ and $h(j_E)$ large. If $\widehat h(P)<\eta^3h(j_E)/72$ then $\delta(P)<\eta\,h(j_E)$. So for every $E_0\ge1$ the pole mass at places with $e_v(P)\le E_0$ is below $\eta E_0^2h(j_E)$: the Kummer classes of $P$ have inertial order above $E_0$ at all but that fraction of the poles. Call such a point *Kummer-deep*.

**Minimal lemma (KD), open.** There are $c(d)>0$ and $E_0(d)$ such that a nontorsion point of degree $\le d$ that is Kummer-deep to depth $E_0(d)$ at a proportion $1-c(d)$ of its pole mass satisfies $\widehat h(P)\ge c(d)\,h(j_E)$.

(PD) and (KD) together give $\widehat h(P)\ge c'(d)h(j_E)$ for all nontorsion points on semistable, pole-dominated curves with $h(j_E)\ge h_0(d)$. This is the elliptic case of the main inequality of [`LangSilvermanConjecture.lean`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L319-L381) on that class, with an unspecified constant. (KD) is implied by that row, so it is a necessary sub-case, not a new conjecture. What (PD) adds is that it is the only sub-case left on this class.

**Kill test.** B5 at fixed degree with $p\to\infty$ has $e_v=p$ on the whole pole mass. A proof of (KD) must cover it, including the locus (167) of Programm A §1.54 where no uniform bound is on record. Conversely a family of Kummer-deep points of bounded degree with $\widehat h(P)=o(h(j_E))$ would refute (KD) and the row with it. Not addressed at all: curves whose height is mostly archimedean ($h_{\rm mult}<\tfrac12h(j_E)$), where $\delta(P)$ is small for trivial reasons.

**State of the live seat [read, not audited].** The bundle stops at Programm A §1.73. The *live report* *(private archive)* has since added three things that bear on (KD). Its §§1.78–1.79 show that (KD) cannot come from any estimate of the class of (PD): on quartic points the local heights at bad, infinite and prescribed good places give no absolute bound, and "the sum of pole weights divided by the squares of their integral orders is $o(H)$" there. Its §1.81 gives an unconditional regulator inequality from the second and third entrywise powers of the matrix of local heights, and its §1.93 the unconditional bound $\widehat h(P)\ge(2D)^{-65536}(1+h(j))^{-17/23}$, which its §1.95 sharpens by a power of the torsion order. That is weaker than (KD) and needs no pole hypothesis. Its §1.92 extends the DS-RM step to decomposition groups and states that on the locus (167) the phases have odd order $p$ at every prescribed pole, so that step does not remove the exception. A worker on (KD) should start from those sections, not from (PD).

**For conjugate differences [implication | unchecked | universal].** If $R=\sigma P-P$ is nontorsion then $\widehat h(P)\ge\tfrac14\widehat h(R)$ and (PD) applies to $R$. At a multiplicative place where $\sigma$ lies in inertia, $e_v(R)=1$ by DS-RM. Places where it does not still count with weight $1/e_v(R)^2$. This recovers the energy step of DS-RM and extends it.

### 2.2 What the census does and does not settle for $2.A_5$

**[computation | machine-checked | instance], with a conditional reading.** By §1.1(e), Row 10 on the subfields of a $2.A_5$ extension forces $n_{3+3'},n_4,n_5,n_{6'}\ge0$. Three of these are known, since $3+3'$, $5$ and $6'$ are monomial. The fourth, $n_4\ge0$, is the open quotient for the quintic field. For the other two orbit sums it forces only inequalities in which they occur together with $6'$ and with characters of $A_5$. When the $A_5$ orders vanish at $s_0$ these are the three mixed inequalities of §1.1(e). It does not force $n_{4'}\ge0$ or $n_{2+2'}\ge0$. So on $2.A_5$ fields Row 10 is formally weaker than orbit-sum Row 04 by exactly two signs. Whether the monomial inequalities close the gap is the half of DED-T1 not run here. The record's examples agree with the census. The packet $(a,b,c,d)=(0,0,-1,1)$ of [errata row 176](ACTIVE_ERRATA.md#L176), with $D_{73}=-2$, violates the last inequality and no other, and the packet $(-1,1,0,1)$, with spin part $+2$, satisfies all four.

## 3. HUNCHES & UNEXPLORED BRIDGES

Nothing in this section is proved beyond the facts it quotes from §1. The bridges answer mission item 2, the proposals item 4.

### 3.1 Three bridges between the walls

**Bridge A. One matroid, $U_{2,3}$ (Wall 2 Dream Seat × Wall 1 Rows 18 and 02).** Proved facts: the $C_{30}$ non-module, the circuit $X,Y,X+Y$ inside the split configuration, and the three reflection lines of $S_3$ have the same rank function (§1.1(d), C1, D1, G2). The nonsplit configuration is the single circuit $U_{3,4}$, and the Lab's projected Hecke slots form the single circuit $U_{p,p+1}$, whose $h$-th tensor powers are independent for $h\ge2$ (W1). `HUNCH` In each wall the hard configuration is one circuit: one linear relation among otherwise independent directions ($a+b=c$, $\sum z_i=0$, the product formula). A formal countermodel is a rank function of that circuit with no object behind it. Precedent: [Carbon's Isomorphism I](carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md#L112-L116) states the triality as order-3 Möbius non-decomposability. On Wall 1 the circuit frames $U_{r,r+1}$ are now treated by the Dreaming v2 seat: Row 18 on them is an effective statement on sums of $T$-units, every such frame contains a polynomial abc inequality, and the law fails over $\mathbb F_p(t)$ ([its Lemmas L1, L2 and L4](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L50-L133)). Bridge A adds nothing on that side. Its content is the Wall 2 and Lab legs. Two corrections to Carbon's picture come from §1.1: the $C_{30}$ model is representable (by $S_3$), and the 3-cube Möbius functional is a law on permutable triples and can fail on others. Limit: by the conic witness (G4) the matroid type decides nothing about Row 18 by itself, and by Lemma L2 of that seat no circuit frame avoids abc.

**Bridge B. One local class (Wall 3 Programm A × Dream Seat DS-RM/DS-RD × Carbon Paid 1 × Dreaming v0 × Discovery R1).** Proved facts: Lemma K, the isogeny rules and the B5 reading. Programm A's maximal toric quotient changes pole orders and never phases. DS-RM and Lemma K are the point-field and division-field faces of the Kummer class of $u$ relative to $q$. `HUNCH` The wild part of the same class is the Fermat quotient. Dreaming v0 stopped at "the missing $k_p - 1$ has to come from a non-algebraic quantity like the Fermat quotient" (04:L256–258, again 04:L349), and Discovery R1 asked for "a global object whose local components are the ψ_v(P) and that obeys a product formula" (05:L5609). A candidate for both is the Kummer class at all levels: tame part the phase, wild part the Fermat quotient. `HUNCH`, negative: point classes are isotropic for the local Tate pairing, so the reciprocity law gives no product formula among the classes of points alone. An auxiliary global class is needed. This may be why Discovery R1 found no invariant ramification total. Not checked against its Theorem S.

**Bridge C. The weight gap of the Tate extension (Wall 2 Lab × Wall 3 Programm A × Dream Seat step 39).** At a multiplicative place the Tate module is an extension of the étale line (Frobenius eigenvalue $1$) by the toric line (eigenvalue $Nv$). Its class is the Kummer class of $q$. Three passages price this one object.

- Programm A (02b:L4652–4658): a cyclic isogeny kernel meets the toric line trivially, and changing the curve costs $\#\mu_N(k_v^{\rm split})$. This is nontrivial exactly when the two eigenvalues coincide modulo a divisor of $N$.
- Dream Seat step 39 (03:L645): level lowering needs $\ell\mid n_p$ at every pole, which says the class of $q$ is unramified modulo $\ell$. It was dropped because "the deep poles need not share a common prime" (03:L647).
- Lab §1.41 (01b:L4054–4075): an additive period on the congruence group cannot carry the eigenvalue $2\sqrt p$ that the weight-one normalization forces at split primes, against $p+1$ on the cusp side. The Lab's own correction that $p\equiv1\bmod m$ alone is not enough (01b:L4160) fits this reading: boundary eigenvalues are $\chi_1(p)+\chi_2(p)p$ and equal $p+1$ only on the full progression.

`HUNCH` On a modular curve this mechanism is the Manin–Drinfeld theorem: $T_p-(p+1)$ kills the boundary and is invertible on the cuspidal part, with determinant $\prod(p+1-a_p)=\#J(\mathbb F_p)$. A common statement would be: *an obstruction class between pieces of different weight is torsion, of order dividing the norm of the eigenvalue difference.* The name Manin–Drinfeld does not occur in the record. The reading of 01b §1.41 is mine. The Lab argues by $\mathbb Q$-linear independence of $\sqrt p$, not by an eigenvalue bound.

### 3.2 Three engine proposals and their kill tests

**P1. Module first (the representability ladder).** Every Wall 2 target says that an order polymatroid is linearly representable over the given Galois group. Attack by constructing the representing space. Use the rungs only as guards. In the vocabulary of the Dreaming v2 seat this is its datum *orientation*, "equivalently an honest module" ([its verdict, item 3](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L13), [candidate C1](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L237-L264)). P1 adds the grading: the ladder says how far a formal order vector is from a module, with a certificate at each rung. Candidate spaces in the record: $H^1$ in function fields and the Iwasawa module $p$-adically ([Dream Seat H-3](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L186)), and the orbit span $W_\alpha$ of the Lab (01b:L3919–3944), whose finiteness is "an unsolved arithmetic estimate". The two share only their form: finiteness of an orbit span. No implication between them is claimed.

**P2. Kummer phases.** The canonical height is a quadratic form whose local coefficients are $B_2$ of the Kummer phases. A lower bound is the dichotomy (PD) or Kummer-deep. The engine is the pair (PD), (KD). After §§1.78–1.79 of the live Programm A report the energy half of this engine is exhausted: it cannot produce (KD). What P2 still offers is a name for the residual case, a ramification condition on the Kummer classes of the point.

**P3. Weight gap.** Obstructions are extension classes between pieces of different Frobenius weight, and their price is the set of eigenvalue coincidences (Bridge C).

| Kill test of the brief | P1 | P2 | P3 |
|---|---|---|---|
| Wall 2: must fail on $\theta=\chi_3-\chi_{3'}$ | Rungs (P), (I) and every law in the $F(H)$ are blind to $\theta$ (A3–A5), so the ladder alone is rejected as an Artin route. A constructed space with its $G$-action sees $\theta$ through elements of order 5 (A9). | No Wall 2 statement. | Acts on functions and classes, not on zeta orders. A formal order vector gives it no input. |
| Wall 2: $C_{30}$ and the certificates of §1.1(e) | Accepted by (P) and (I), rejected at the coverage rung ($N_{123}=-1$). Any argument from subfield zeta orders alone must be run on all four certificates. | — | — |
| Row 19: must fail over $\mathbb F_q[t]$ | No Row 19 statement. | No Row 19 statement. | Fails as required. In equal characteristic Frobenius is a ring endomorphism, so there is no gap between additive and multiplicative weight, and its fixed ring $\mathbb F_q$ is the witness $A+A=A\cdot A=A$. Over $\mathbb Z$ the defect is the Witt polynomial $c_p(x,y)=(x^p+y^p-(x+y)^p)/p\ne0$. Up to sign this is the carry of [Lemma L4 of the Dreaming v2 seat](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L125-L133), which proves the corresponding failure of the circuit law over $\mathbb F_p(t)$. |
| Wall 3: avoid $R=36h^4$, $\beta=1/4$, smooth DGH | Not used. | Not used. Only the local decomposition, Lemma F and the quoted archimedean bound. Self-test on B5: $\delta=H/p^2$, no uniform claim (F5). | Not used. Only Tate-module weights. |
| Wall 1: avoid split $X,Y,X+Y,Z$ | The coloop test (G2) separates split from nonsplit. By the conic witness (G4) it is not sufficient. | — | No Row 18 statement. |

**Falsifiable predictions.** *P1-T.* Some finite group has four subgroups whose Ingleton character lies outside $\mathcal D(G)$ plus the monomial cone and has a non-monomial constituent. Evidence so far is against it (0 of 4,647). If a census of the groups of order $\le500$ with a non-monomial irreducible finds none, drop rung (I). *P2-T.* On the first valid member of `B5_real^sq` ($p=5$ by [errata row 177](ACTIVE_ERRATA.md#L177)) the point has $e_v=5$ at every pole prime. A pole prime with $e_v=1$ would refute the reading of B5 in §1.2. *P3-T.* In Lab §1.41 the number of split primes needed is bounded by the $\mathbb Q$-dimension of the period span, as in the sibling's test $2^r>2g(X(M))$ ([Astra §1.4](astra63_w20_hindsight_archaeology_persistent_dreamers.md#L129-L155)). A level where that many primes do not suffice refutes the reading.

### 3.3 Smaller hunches

- **HU-1.** `HUNCH` The Witt polynomial $c_p$ at $(1,1)$ is minus twice the Fermat quotient of $2$, the quantity behind the Wieferich depth of Discovery R1's Theorem E. A Row 19 statement in mixed characteristic would have to be about the zero set of $c_p$ on $A\times A$. Nothing is proved, and the record already kills binary Witt transport ([frontier L90](FIVE_BIN_FRONTIER.md#L90)) and a Mason inequality through Fermat quotients ([Dreaming v2 seat, negative item 4](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L315)). The hunch concerns the Fermat quotient as the wild part of a Kummer class, not as a substitute for a Wronskian.
- **HU-2.** `HUNCH` For a non-monomial constituent the right ladder above (I) is the list of linear rank inequalities in five and more subspaces. I did not test any.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 Blind spots and false premises in the traces

Each row is a place where a trace caught, or left, a wrong or unpriced premise. "Own" means the trace corrected itself.

| Trace | Location | Premise or step | Status |
|---|---|---|---|
| Lab R10 | 01 step 1790 (01:L9663–9665), 01b:L4160 | A draft congruence used $p\equiv1\bmod m$. Identity (130) "is false as a literal integer identity". The condition needed is $p\equiv1\bmod mN$. | Own, by finite checks. Repeated in errata row 177. |
| Lab R10 | 01b:L4016 | "Semisimplicity of the graded pieces alone does not do this": unipotent extensions survive the unitary step. | Own. Removed in §1.41 with infinitely many split primes. |
| Lab R10 | 01b:L3944 | The rank test (125) is an equivalence. "Boundedness in J is an unsolved arithmetic estimate here." | Open. |
| Lab R10 | 01b:L4137 | "(137) still permits an infinite set of primes passing all the nonprincipal tests." | Open. |
| Lab R10 | 01b:L4172 | "Hodge semistability of an unmarked object does not specify those data." The integral comparison is tagged conjecture. | Open. |
| Lab R10 | 01b:L4186 | The mesh barrier rows are Euler products that "are not Artin examples". The barrier binds the method, not Row 04. | Own. |
| Lab R10 | 01b:L1101 | Normalization guard: the prime sum carries the factor 2, and a degree-37 integer order cannot cancel the half-integer $9/2$. | Own. |
| Programm A R4 | 02 step 737 (02:L4147–4149) | The $p=3$ witness of `B5_real^sq` uses $q_2=240197$, outside its required interval. | Own. Errata row 177: no $p=3$ witness in the window. |
| Programm A R4 | 02 steps 1153, 1647 (02:L6365, L8991) | `QM_PUSH` gives a free constant, and the cited Vojta statement leaves the exceptional set unpriced. It does not certify the printed Ackermann coefficient. | Own. Still unpriced. |
| Programm A R4 | 02 step 1262 (02:L6888) | Clearing cross-ratio denominators raises the degree from $D$ to $3D$. | Own, by the AWS checks. |
| Programm A R4 | 02 step 1424 (02:L7755) | PARI returned an inconsistent Tate parameter for one of 231 models (order 5 at 2 against $\operatorname{ord}j=-1$). | Own. Series inversion is used for every model. Tool trap. |
| Programm A R4 | 02 step 1782 (02:L9743) | JSON turned integer keys into strings, changed the sort order and invalidated saved hashes. | Own. Tool trap. |
| Programm A R4 | 02b:L4668 | "It would be invalid to replace $h_i^+/n_i^+$ by $h_i^+$ for a generating point here." | Own. |
| Dream Seat v1 | 03:L1943 (step 82), [report L206](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L206) | The draft criterion "a formal model fails the file exactly when it is a virtual module". | Own, withdrawn. Replaced here by the ladder of §1.1. |
| Dream Seat v1 | 03:L409, 03:L647 | Level lowering needs all pole orders to share a prime. | Own, dropped. See Bridge C. |
| Dream Seat v1 | 03:L655, 03:L4829–4862 | The Kummer step and DED-T1 were announced and not carried out. | Done here, §§1.1–1.2. |
| Dreaming v0 | 04:L103–275 (steps 21–25), 04:L256–258 | A bounded-depth global relation at a cusp or CM point is only a Taylor truncation. The missing $k_p-1$ needs the Fermat quotient, prime by prime. The run stopped at step 33 on a rate limit. | Own. The CM-point computation is finished by the sibling seats ([Carbon, Gem 4](carbon_w20_ultraa_hindsight_archaeology_persistent_dreamers.md#L64), [Astra L82](astra63_w20_hindsight_archaeology_persistent_dreamers.md#L82)). |
| Dreaming v2 | 06:L55 (step 9) | The brief's description of ATG §§9 and 15 "doesn't match what's actually there". | Own. |
| Dreaming v2 | 06:L73–77 (step 11), 06:L265–267 (step 26) | The engine's functionals are monotone semiring homomorphisms, known only on diagonal tensors, and a bound on sizes cannot see the sign of a multiplicity. | Own. It became [Lemma S](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L137-L143) of the seat's final report. Same blindness as §1.1(f). |
| Dreaming v2 | 06:L275–277 (step 26) | "A zero of L(s,λ) that isn't shared by L(s,λ²) would force a pole of one of the χ_3 terms." Also the restriction of $\chi_{3'}$ to $C_5$ is written with two constituents. | False. Orders 1 and 0 are a mismatch without a pole. Caught by both sibling seats ([errata row 177](ACTIVE_ERRATA.md#L177), [Astra L355](astra63_w20_hindsight_archaeology_persistent_dreamers.md#L355)) and accepted by the seat ([its negative item 10](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L321)). I had recorded only the correct half of the step, that $\theta$ fails the cyclic test (A9). |
| Dreaming v2 | 06:L373–377 (step 38) | At $x=(a,b,ab)$ on $X,Y,Z,X+Y+Z$ the product is "exactly H(x)^{-3}", so the hypothesis of Row 18 fails there. The step then reads the point as a threat to small normals. | Boundary: own. Carbon's audit separated the split and nonsplit exponents (errata row 177). The seat's final report gives the general formula and qualifies the remark "no abc barrier" ([its negative item 12](fable52_bedrock_w20_dream_v2_atg_core_and_common_theory.md#L326)). |
| Dreaming v2 | 06:L395–429 (step 39) | A hope that "the cold limit of these local sums" carries the sign. The matrix-level quantity is "already in the record and so isn't new". | Own for novelty. Carbon's audit adds that the matrix comparison holds over $\mathbb F_q[t]$ ([frontier L89](FIVE_BIN_FRONTIER.md#L89)), so no limit of it separates $\mathbb Z$. |
| Discovery | 05:L5378 (step 205), 05:L5609 | A non-Gorenstein gap, and the missing global object with a product formula. | Open. See Bridge B. |
| Carbon Paid 1 | 08:L98–105 | The two-multiple hunch $(x(P),x(2P))$ for `B5_real^sq`. | Refuted by both sibling seats (errata row 177, Astra §1.7). |
| Lab R10, Programm A R4 | 01b §1.37 (124), 01b §1.40 (132), 02b §1.71 (223), as cited in errata row 177 | Three further traps found by Carbon's audit: the weight-0 wave applied to odd $2.A_5$ doublets, cusp loops of $\Gamma_0(M)$ that puncture only part of the cusps, and (223) without the full-fibre condition. | Recorded in [errata row 177](ACTIVE_ERRATA.md#L177). Not re-derived here. Row 178, which the line filter withheld from me, may hold more. |

### 4.2 What failed or shrank in this seat

1. **Theorem PD is less new than my first draft said.** I had written that the weight $1/e_v^2$ at every multiplicative place was new. The weight $1/n_v^2$ at every pole, with the same archimedean term, is the third branch of (A5) in Programm A §1.2 (02b:L68, L97), a section of the bundle I had not read. I found it in my last sweep through the live report. What survives is the pointwise form with $e_v(P)$, the constant, and Lemma K.
2. **The energy class cannot close the Kummer-deep branch.** This is proved in the live Programm A report (§§1.78–1.79, read and not audited), after the bundle snapshot. My kill test on B5 pointed the same way and is weaker.
3. **Two Wall 2 results I had taken for new are in the record.** The two-prime theorem for cyclic groups is Fable Cycle 2 §1.4. The $S_5$ equivalence is in the Astra closure report. Sections B and E7–E8 are replays with two small refinements.
4. **The third mixed difference is a law on permutable triples, not on all triples, and my first draft said less.** It fails on the reflection module of $S_3$ and holds whenever the three subgroups pairwise permute (§1.1(c)). I had written that it is valid for abelian groups only and had called the record's hunch refuted. For normal subgroups, one reading of that hunch, it is a valid test. On the four nonabelian groups it adds nothing to Row 10.
5. **The Ingleton rung has no arithmetic instance so far.** On $C_{210}$ it is independent of Row 10, where Row 04 is known anyway. On the four nonabelian groups none of 4,647 distinct characters lies outside the pair-law cone.
6. **(PD) is weaker than killing phases when all denominators agree.** On B5 it gives order $H/p^6$ against $H/p^2$. Its gain is for mixed small denominators with a large least common multiple.
7. **A proximity bound at the node gave nothing on B5.** The term it produces cancels against the archimedean scale term. Not written out.
8. **Stability of the nonsplit circuit is not a route.** The matroid filtration is Carbon's CT-1, and the conic witness shows that a connected, stable circuit still has abc-strength instances.
9. **No implication between the Lab's orbit span and the Dedekind module.** When $W_\alpha$ is finite it has dimension one (01b, §1.37 item 4), so the polymatroid laws are vacuous on it.
10. **A first version of P2-T was wrong.** It predicted a negative right side of (PD) for all $N\le50$ on the $p=5$ witness. That fails as soon as $h(j)>62$. The prediction now concerns $e_v$ only.

## 5. DO-NOT-REDO & KILL CRITERIA

1. IF an argument derives Row 04, even for orbit sums, from the zeta orders of subfields, THEN run it on $C_{30}$ with $(0,0,0,0,1,1,1,2)$, on $\mathrm{SL}_2(\mathbb F_3)$ with $(n_3,n_{2_a},n_{2_b+2_c})=(2,-1,2)$, on $\mathrm{SL}_2(\mathbb F_5)$ with $(n_{2+2'},n_{4'},n_{6'})=(-1,0,1)$ and $(0,-1,2)$, and on the marks kernel $\mathbb Z\theta$ of $A_5$.
2. IF a positivity test continues the two clauses by a third or higher mixed difference, THEN restrict it to pairwise permutable subgroups, for instance normal ones. The reflection module of $S_3$ violates it otherwise.
3. Do not re-run the law-cone half of DED-T1 on $C_{30}$, $\mathrm{SL}_2(\mathbb F_3)$, $A_5$, $S_5$, $\mathrm{SL}_2(\mathbb F_5)$. The half with the monomial cone is open.
4. Do not search these four nonabelian groups again for Ingleton characters or third mixed differences on permutable triples outside the pair-law cone. Both sweeps are exhaustive.
5. IF a height bound uses only the multiples of one point and local data, THEN test it on B5, where $e_v=p$ on the whole pole mass. Uniformity in $p$ needs a second mechanism.
6. IF a route assumes $\delta(P)\ge\eta\,h(j)$, THEN it must say where that comes from. It is false on B5.
7. Do not present Lemma F, the archimedean energy bound or the weight $1/n_v^2$ at the poles as new. They are in Programm A §1.2. The new content of §1.2 here is the phase denominator $e_v(P)$ in place of $n_v$ and its reading by Lemma K.
8. IF a Row 19 mechanism uses no quantity that vanishes identically in equal characteristic, THEN reject it on $\mathbb F_q\subset\mathbb F_q[t]$.
9. IF a Row 18 argument uses only the matroid of the forms, THEN test it on the conic witness of errata row 176 and on the strict threshold of row 179.
10. IF a seat mines a snapshot of a running persistent seat, THEN read the newest headings of the live file before the first novelty claim. The snapshot 02b ends at §1.73, and the live report had §1.93 with a stronger form of my Wall 3 negative.
11. IF a Wall 3 route uses only local heights at bad, infinite and prescribed good places on multiples of one point, THEN it is inside the class excluded by the live Programm A §§1.78–1.79.
12. The freeze was respected: no work on FourTerm degree 36 and above, Skolem order bumps, solvable orders below 648 or $D_5$ moments.

### Proposed errata row (not applied; the coordinator decides)

| Source | Claim affected | Verdict | Detail |
|---|---|---|---|
| `fable52_hindsight_arch_1of3` (67 checks, 21/21 planted changes, AWS) | (1) Third mixed difference or Möbius cube as the next law after the two clauses of Row 10. (2) The $C_{30}$ order function read as a function that no module realises. (3) DED-T1, listed as a test a lane can dispatch at once. | (1) QUALIFIED. (2) QUALIFIED. (3) RUN for the law cone. | (1) A law of modules for pairwise permutable triples, in particular for normal subgroups. It can fail otherwise: $S_3$, reflection plane, $2-3+0-0=-1$. The law beyond the clauses that holds for all families is the four-field inequality (1) of §1.1. (2) True for $C_{30}$-modules, as the Dream Seat states. As a lattice function it is $U_{2,3}$, realised by the reflection plane of $S_3$ and by no group in which the three subgroups pairwise permute. (3) Predictions confirmed. New: $2_a$ on $\mathrm{SL}_2(\mathbb F_3)$, and $2+2'$, $4'$ on $2.A_5$ are not forced; $S_5$ needs no Hecke input. Also Theorem PD, the pointwise form of the third branch of Programm A's (A5): $\widehat h(P)\ge\eta^3h(j)/72$ when $\sum H_v/e_v(P)^2\ge\eta h(j)$; B5 has $e_v=p$. |

**EE Feedback**
The one instant query ("Dedekind compositum law as polymatroid, Ingleton inequality, Artin module representability, C_30 counterexample, Tate phase Kummer class, Manin-Drinfeld extension splitting") took 0.67 s, with an empty degraded footer. It surfaced live errata rows 165, 175 and 176, two of them newer than my reading pin, and the refuted register of the frontier file.
It found nothing under the object names (polymatroid, Ingleton, Kummer phase, Manin–Drinfeld), and it did not surface the two statements I later found by plain search: the two-prime theorem in the frontier file and the $S_5$ equivalence in the Astra closure report. Index theorem statements under their mathematical names, not only under seat labels.

For a reproducible self-digest, replace the 64 hex digits on the report line below by 64 zeros. The verifier and inbox digests are raw SHA-256.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] Lemma 1: I_H V is a join homomorphism, so invariant dimensions of any family of subgroups form a linearly representable polymatroid, and the two clauses of Row 10 are its axioms. [theorem | unchecked | universal] The four-field Ingleton-Dedekind inequality (1) holds for every module, so orbit-sum Row 04 makes the ten-zeta quotient entire. [theorem | unchecked | universal] Mixed differences of every order are laws on pairwise permutable families of subgroups, in particular on normal subgroups. [counterexample | machine-checked | instance] (1) is formally independent of Row 10 on C_210; the third mixed difference fails on the reflection module of S_3; the C_30 countermodel is U_{2,3}, realised by S_3. [computation | machine-checked | instance] DED-T1 law cone on C_30, SL_2(3), A_5, S_5, SL_2(5), with certificates. [theorem | unchecked | universal] Lemma K: the phase denominator is the inertial order of the Kummer class. Theorem PD, the pointwise form of the third branch of Programm A (A5): hhat(P) >= [delta - (h(j) + 6 log N + 192/5)/N]/(2(N^2-1)) with delta = sum H_v/e_v(P)^2, hence eta^3 h(j)/72; the method and the archimedean input are those of Programm A 1.2 and are quoted."
  open_assumptions: "No module is constructed and every rung is blind to theta = chi_3 - chi_3'. The monomial half of DED-T1 is not run. Lemma KD (Kummer-deep points have height at least c(d) h(j)) is open and is exactly B5, including the locus (167). Theorem PD says nothing when the height of j is mostly archimedean. Lemma 1, Lemma K, inequality (1), the permutable-family law and Theorem PD have no independent review and no Lean proof."
  hunches: "Bridge A: the hard configuration on each wall is one circuit (U_{2,3}, U_{3,4}, U_{p,p+1}). Bridge B: tame Kummer phase and Fermat quotient are two parts of one class; point classes alone carry no product formula. Bridge C: the Tate extension at a multiplicative place is priced by Lab 1.41, Programm A 1.73 and level lowering; on modular curves this is Manin-Drinfeld. Predictions P1-T, P2-T, P3-T."
  refuted: "The third mixed difference (Moebius cube) is not a law of modules for subgroups that do not permute (S_3). My first verdict, refuted outside abelian groups, was too strong: it is a law on pairwise permutable families. Neither it nor the Ingleton rung adds anything on SL_2(3), A_5, S_5, SL_2(5): 0 of 4,647 Ingleton characters and 0 of 81 sharp third differences lie outside the pair-law cone. Fejer positivity is weaker than killing phases on B5, and by the live Programm A 1.78-1.79 (read, not audited) no energy argument of this class gives an absolute bound on the Kummer-deep branch. Matroid stability of the nonsplit circuit is not a route by itself. Three results first taken for new are in the record (two-prime theorem, S_5 equivalence, the weight 1/n_v^2 at all poles in Programm A (A5))."
  do_not_redo: "Do not re-run the law-cone half of DED-T1, the Ingleton sweep or the sweep of permutable triples on these groups. Test every argument from subfield zeta orders on the four certificates and on Z theta. Test every multiples-only height bound on B5 (e_v = p). Restrict mixed differences of order three and above to pairwise permutable subgroups. Do not present Lemma F, the archimedean energy bound or the pole weight 1/n_v^2 as new. Read the live file of a running seat before claiming novelty from its snapshot."
  gate_c_delta: "0/6. Gate C stays at 1/6 kernel-compiled anchors (Row 20) and 3/41 paper-closed rows (20, 27, 31). Gate D stays at 0/6 and 0/41. Tier-2 paper lemmas and finite computations only."
  research_leverage: "MEDIUM on Wall 2: a classification of the formal obstructions with reusable certificates, a new four-field law and two corrections to the record. LOW on Wall 3: a pointwise form of a bound Programm A already has, and a Kummer reading of its residual case; the live seat is ahead. No row is closed."
  audit_needed: "Independent review of Lemma 1, of the proof of (1) and of the permutable-family law of 1.1(c); of Lemma K at places where n_v is divisible by the residue characteristic; of the normalisations in Theorem PD against Programm A 1.2 and of the quoted archimedean bound with constant 16/5; of my reading of the live Programm A 1.78-1.95, which I did not audit; and of the reading of 01b section 1.41 in Bridge C."
  next_attack: "Run the monomial half of DED-T1 on SL_2(3), S_5 and SL_2(5) with exact cyclotomic arithmetic, then P1-T on small groups with a non-monomial irreducible. On Wall 3, start from the live Programm A 1.78-1.95, not from Theorem PD; the one test left here is e_v on the p = 5 member of B5_real^sq."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_hindsight_archaeology_persistent_dreamers.md 88eb8797762a0233960cbae6a9a63bfa7259804d1f398c5842582847c5841335"
    verifier: "attacks/checks/fable52_bedrock_w20_hindsight_archaeology_check.py 4721a42f121f59311651066164565cec8be0bf0c386cc6eeed84401149498f3b"
    inbox: "wiki/inbox/20261213-101000_fable52-w20_hindsight-archaeology-dreamers_f4a1.md 501b1b42eb93cd8395addae56614c6cb7ad6cfab64947e555b6862cefe53bd59"
```
