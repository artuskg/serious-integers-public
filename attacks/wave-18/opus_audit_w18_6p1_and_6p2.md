# Opus 5.5 cross-family audit of W18-6P1 and W18-6P2

Pinned at `6f2c713`. This audit independently checks every load-bearing claim of two web-UI responses with a fresh verifier. It then adjudicates each convergence and discrepancy against the blind Astra commits `29a4dc8` (the Z2 cone), `b29a276` (ClassGroupsAndFields and BMY) and `f34eafd` (EffectiveSubspace ⇒ SkolemProblem ∧ SkolemPositivity), together with `0d71842` (node thickness).

| Response | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| *W18-6P1* *(private archive)* | Z2 tensor stabilization for the even icosahedral field; ClassGroupsAndFields | 64 | 60 | 4 | 0 |
| *W18-6P2* *(private archive)* | Global positivity; BMY and Sharp Mordell normalization; Frames; EffectiveSubspace ⇒ Skolem | 53 | 50 | 3 | 0 |

- **W18-6P1: 60 VERIFIED, 4 QUALIFIED, 0 REFUTED.** The four QUALIFIED claims are P1-39 (the Gun–Hazra–Sahu attribution), P1-48 (M ⇒ U by compositum amplification, sketched), P1-50 (the explicit constant $A_d$ of (25)) and P1-52 (the cited Ellenberg–Venkatesh bound).
- **W18-6P2: 50 VERIFIED, 3 QUALIFIED, 0 REFUTED.** The three QUALIFIED claims are P2-36 (a sign decision from cited Ouaknine–Worrell ingredients), P2-38 (arithmetic Hodge index, cited) and P2-39 (arithmetic Siu inequality, cited).
- **Verifier.** [`opus_audit_w18_6p1_and_6p2_check.py`](../checks/opus_audit_w18_6p1_and_6p2_check.py) has SHA-256 `2e0a12b9afaf098545128113fdafe8180ca967f7d0fdbcafafcfb976d427dba4`, 119,546 bytes and 2,132 lines. All 12 stages pass in 4.62 s. `--selftest` rejects 56/56 mutation controls in 14.9 s; they corrupt claims of both responses and of Astra, one archive byte, the ledger, Gate C and the privacy scan. The verifier runs no Lean, Lake or leanchecker command and evaluates no elliptic curve.
- **No claim is REFUTED.** Two results are true but not sharp. W18-6P1's (23) says Statement ⇔ $U_F\wedge M_F$, while `b29a276` proves Statement ⇔ $U_F$. W18-6P1's witnesses $w_3,w_4$ are weaker than Astra's, which are also pointwise nonnegative.

## 0. Custody, rules and HEAD drift

[computed] Every input matches its pinned SHA-256 (stage `custody`). The two responses also match byte for byte their mirrors in the conversation-id directories.

| Input | Path | Bytes | SHA-256 | Pinned as |
|---|---|---:|---|---|
| W18-6P1 response | `attacks/wave-18/private-response-archive/prompt_w18_6p1_response.md` | 45,980 | `5c8845adcfc4c4d0d380ad83c9b06dbcc0467abdefb0632dab34757d53e83147` | untracked file on disk |
| W18-6P2 response | `attacks/wave-18/private-response-archive/prompt_w18_6p2_response.md` | 43,399 | `5d62731bf42876a4c9893f5dd6c39cff9b3230241623e74687fd2a0139852b52` | untracked file on disk |
| Statements-only archive | `attacks/wave-15r/statements_only.tar` | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | untracked file on disk |
| W18-6P1 prompt | `attacks/wave-18/web_ui_prompts/prompt_w18_6p1_z2_tensor_positivity_and_classfields.md` | 10,506 | `4b59a2c526536c3289c398f5e62af1611ad0f059ca90a25142cbe67af207f492` | blob at the pin, from `c320d89` |
| W18-6P2 prompt | `attacks/wave-18/web_ui_prompts/prompt_w18_6p2_global_positivity_bmy_subspace_and_three_walls.md` | 12,056 | `763f7415a9e11b934b6e426c455188d7348bf052a9cb6102cbbca092bf3077de` | blob at the pin, from `9059708` |
| Astra Z2 cone report | `attacks/wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md` | 49,940 | `e4cc66022974e0257c69f839b47bac23bc563740fb1896189039abe644776637` | blob at the pin, from `29a4dc8` |
| Astra ClassGroups/BMY report | `attacks/wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md` | 69,172 | `bf9483af89a658bb500f54e811fe5c0dc9a8da3c0c90a8fe249285c70f1257b5` | blob at the pin, from `b29a276` |
| Astra deep reduction web | `attacks/wave-17/astra_w17_41file_deep_reduction_web.md` | 74,356 | `81de2368731471f57db761bd19ce3be1b5bc60d68dae157108220ae6b07d69ae` | blob at the pin, from `f34eafd` |
| Astra root DAG and node report | `attacks/wave-17/astra_w17_41file_root_dag_bmy_and_tower_forensics.md` | 97,130 | `36d8c1af8dd1140ff578e1373a03c89ba19a621df911621c722ff19712adba8e` | blob at the pin, from `0d71842` |
| Gate C ledger | `STRENGTH_LEDGER.md` | 14,319 | `a16da98fb81ba736f37cb24163740814f44b17dbb2ed2bab289c2df370bc0d24` | blob at the pin |
| Gate-B #74 Lean file | `attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean` | 48,901 | `42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40` | blob at the pin |

- **Rules kept.** No `lean`, `lake` or `leanchecker` command was run and `.lake` was not touched. The sealed holdout `H1` was neither evaluated nor referenced. Nothing was committed, pushed, deleted or edited in a tracked file. All Python ran as `uv run --offline --with sympy python3 -B`.
- **Timeline.** The W18-6P1 response file was last modified 6 min before `29a4dc8` and 85 min before `b29a276`. The W18-6P2 file was last modified 14 min before `f34eafd`. All four Astra commits are ancestors of the pin.
- **HEAD drift.** HEAD is `2d1dd84`, 7 commits past the pin: `2d1dd84` (Astra W18 Lane 2 Frontier #8); `d949acb` (Astra W18 Lane 1 Frontier #7); `4a9f1af` (an Astra audit of an external repository); `1adc55f` (Astra deep reduction web, part two); `6e6f82c` (Astra W17 Lane 2 Frontier #6); `225ece7` (the Opus W17-6P2/6P3 audit); `bb76e67` (the W18-6P3 prompt). None of them changes an audited input, and none mentions W18-6P1 or W18-6P2. They are context only and are not adjudicated here. Astra's report in `2d1dd84` independently derives the same eventual injectivity of $x^N+3y^N$ from `HeightLe 29` as P1-58, and the same PolynomialValues ⇒ NotOntoNat as P1-59. [2d1dd84 L73–L77](astra_w18_granville_stark_fueter_polyval_and_moduli.md#L73-L77)

## 1. Key adjudications

### 1.1 Tensor stabilization at 4, 4, 2, 1 (W18-6P1 against `29a4dc8`)

[computed] The closed forms (2)–(4) equal the direct character computation for $1\le d\le300$ in exact $\mathbb Z[\varphi]$ arithmetic. The coefficients of decomposition (9) are nonnegative, and $\rho^{\otimes d}$ lies in the monomial cone $M$, exactly for $d\ge4,4,2,1$ for $\rho_3,\rho_3',\rho_4,\rho_5$. From those degrees on, $2\theta_d$ is a nonnegative integral sum of $5=\mathrm{Ind}_{A_4}\omega$, $3+3'=\mathrm{Ind}_{D_{10}}\mathrm{sgn}$, $3+4+5$ and $3'+4+5$ (the two $\mathrm{Ind}_{C_5}\lambda$). So $L(s,\rho^{\otimes d})/\zeta(s)^{a_d}$ is entire unconditionally. *P1-13* *(private archive)* · *P1-14* *(private archive)* · *P1-16* *(private archive)* · [stage `a5`](../checks/opus_audit_w18_6p1_and_6p2_check.py#L812-L1106)

- Astra `29a4dc8` has the same closed forms, $3^{\otimes4}=3E+3C+2B+A+2G\in M$ and the stability of $M$ under tensoring, so both reach the same thresholds independently. [29a4dc8 §2.1](../wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md#L114-L155)
- The two cones differ only in definition. W18-6P1 includes the induction from $A_5$ itself, giving 159 inductions and 17 distinct vectors. Astra uses proper subgroups only (158 and 16), so its ray $B=e_0+e_5$ replaces $e_0$. The verifier recomputes all 59 subgroups and 159 inductions, and both facet systems: 9 facets with $e_0$, 11 for the proper cone. Every generator of each cone is extreme. *P1-09* *(private archive)* · *P1-10* *(private archive)*
- $M+\mathrm{cone}(\chi_3^2,\chi_{3'}^2)$ contains every pure power of degree at least two (checked to 300), and both new rays are needed. This is Astra's $T=M+\mathrm{cone}(U,V)$, recorded in the wiki as B392. *P1-18* *(private archive)*
- W18-6P1's $w_3=(0,-1,1,1,1)$ and $w_4=(1,1,1,-1,1)$ pass all nine tests of both $T^*$ systems. So do Astra's $(0,-1,1,0,1)$, $(3,-1,1,0,1)$ and $(2,1,1,-1,1)$. As class functions Astra's last two are also pointwise nonnegative, while $w_3$ is negative at 5A and $w_4$ at 3A. W18-6P1 never claims pointwise positivity, so its witnesses are correct but weaker. *P1-19* *(private archive)* · [Astra's witnesses](../wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md#L172)
- W18-6P1 says the 59/159/17 normalization was not reconstructed (*its List A item 4* *(private archive)*). The verifier and Astra both reconstruct it. [29a4dc8 §2.2](../wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md#L157-L178)

### 1.2 ClassGroupsAndFields: $U_F\wedge M_F$ against $U_F$ (W18-6P1 against `b29a276` and Gate-B #74)

[derived] [computed] W18-6P1's (23), Statement ⇔ $U_F\wedge M_F$, is true but not minimal, because $U_F\Rightarrow M_F$ at the printed constants. Under the Malle condition each ramified prime has $v_p(D)\ge d-\#\{I\text{-orbits}\}\ge\mathrm{index}(\sigma)\ge a$ for a nontrivial $\sigma$ in inertia, so $\mathrm{rad}(D)\le X^{1/a}$; the archive requires $0<a$. Summing $U_F$ over $m\le Y=X^{1/a}$ gives at most $C\,Y^{1+\theta}=C\,X^{(1+\theta)/a}\le C\,X^{1/a+\theta}$. Hence Statement ⇔ $U_F$, as `b29a276` states. W18-6P1's own warning that the $4^a$ factor is not absorbed (*its List A item 19* *(private archive)*) is right for its route D ⇒ M through $a$-full counts; the radical route avoids that loss. *P1-46* *(private archive)* · *P1-47* *(private archive)* · [b29a276 §4](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L174-L192) · [MalleUpper](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L120) · [stage `classfields`](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1213-L1331)

- $U_F\Rightarrow T_F$ ((21)–(22)) is the chain of `b29a276` step 3. The identity $\vert A[l]\vert=\vert\mathrm{Hom}(A,C_l)\vert=\sum_{e\mid l}\varphi(e)c_e$ holds on 60 random finite abelian groups, and the seed increase gives $l\,C(dl,g)\le C((d+1)l,g)$. *P1-44* *(private archive)* · *P1-45* *(private archive)* · [b29a276 step 3](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L184-L189)
- The five-to-six domination (19) is Gate-B #74. W18-6P1's exponent 11 in place of 27 is correct: exact for $g\le200$, and in general by $(g(g+1)+4)^4\le(g+2)^8$ and $8\le(g+2)^3$. *P1-42* *(private archive)* · [#74 domination](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L135-L174) · [#74 three leaves](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L196-L211) · [constants](../../statements_only/statements_only/ClassGroupsAndFields.lean#L129-L138)

### 1.3 EffectiveSubspace ⇒ SkolemProblem ∧ SkolemPositivity (W18-6P2 against `f34eafd`)

[computed] [derived] W18-6P2's main theorem is VERIFIED: EffectiveSubspace implies computable zero sets of all integer recurrences, that is `SkolemDecidable` and `SkolemZeroSet`. *P2-25* *(private archive)* · [stage `subspace_skolem`](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1550-L1690)

- **Frames.** Normalize the unit equation so that $\sum x_i=1$ and use the coordinate forms and their sum. Then $\mathrm{LHS}=H_K(x)^{-(r+1)}$ exactly; an exact rational replay uses the archive's projective sup norms. Because the archive uses ≤, the hypothesis holds with $n=0$. The frames have determinant $\pm1$ and list height 0. *P2-27* *(private archive)* · [leftHandSide](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L36) · [f34eafd §1.1](../wave-17/astra_w17_41file_deep_reduction_web.md#L13-L21)
- **Cutoff.** `singleBound r R (finrank ℚ K) n` takes $R$ as the number of forms (`L : Fin R → Fin r → K`), not $\vert T\vert$. The height hypothesis is linear in $\sum_{v\in T}\log Nv$, so a moving support of weight $O(\log k)$ is admissible. *P2-16* *(private archive)* · *P2-28* *(private archive)* · [singleBound and the theorem](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68)
- **Finiteness.** Bounded-height annihilators form a finite list (Mahler's $2^dM$), and induction on the number of roots closes. *P2-30* *(private archive)* · *P2-31* *(private archive)*
- **Period.** `skolemPeriod` kills every root-of-unity ratio: $\varphi(q)^2\ge q/2$ (checked to $10^5$, with equality only at $q=2$) gives $q\le2d^2\le$ `torsionBound d`. This is the argument of `f34eafd` §1.2. *P2-32* *(private archive)* · [f34eafd §1.2](../wave-17/astra_w17_41file_deep_reduction_web.md#L23-L38) · [skolemPeriod](../../statements_only/statements_only/SkolemProblem.lean#L57-L72)

[derived] [computed] Adjudication of `f34eafd`. [f34eafd R11 and R12](../wave-17/astra_w17_41file_deep_reduction_web.md#L155-L156)

- **R12 (EffectiveSubspace ⇒ SkolemPositivity) is VERIFIED as a logical arrow.**
  - At the fixed period $L$ = `skolemPeriod k`, class-form ratios are non-torsion, so $\pm\rho$ cannot both be dominant.
  - A class that is neither stable nor oscillating needs $+\rho$ at the dominant degree $D\ge1$ and a conjugate pair at degree $D$; for $D=0$ stability and non-oscillation coincide. Its count is therefore $3(D+1)+2\sum(\deg+1)\in\{6,8,9,\dots\}$, never 7.
  - If $-\rho$ were allowed, $\{+\rho^{(1)},-\rho^{(0)},\text{pair}^{(1)}\}$ would have count 7 and be neither stable nor oscillating. The fixed period is what excludes it.
  - The count-six normal form $(Ax+C)(1-\Re w)+B\,\Im w+E$ is correct, and so is the one-sided return lemma: strict neighbours on a perturbed $1/q$ grid give limsup cost at most $2\pi A<7A$. [f34eafd §1.4](../wave-17/astra_w17_41file_deep_reduction_web.md#L58-L64) · [f34eafd §1.5](../wave-17/astra_w17_41file_deep_reduction_web.md#L66-L80) · [tameness](../../statements_only/statements_only/SkolemPositivity.lean#L93-L118)
- **R11 (EffectiveSubspace ⇒ SkolemProblem, 7/7 at the printed `skolemExplicit` and `signsExplicit`) is QUALIFIED.**
  - The top-level margins re-derive. With $J=(2F)^{F+1}$, $P=J!\ge(J/2)^{32}\ge(4F^3)^{32}>8F(15F)^{12}\ge8FC$.
  - From the literal `singleBound`, $\log_2\log_2S(k,k+1,F,0)\le(3k+70)\log_2(32(k+1))+14\log_2(F+1)+7<s^3$, and $b^{16}<2^{2^b}$.
  - The intermediate height and determinant budgets of §1.3 were read, not re-derived. [f34eafd §1.3](../wave-17/astra_w17_41file_deep_reduction_web.md#L40-L56) · [skolemExplicit](../../statements_only/statements_only/SkolemProblem.lean#L94-L100)
- W18-6P2 leaves `skolemExplicit` and `signsExplicit` unchecked, a correct scoping that `f34eafd` supersedes. *P2-33* *(private archive)* · *P2-36* *(private archive)*

### 1.4 Other convergences and prior art

[derived] Most remaining arrows rediscover archived results. Each is VERIFIED in its own row.

- **P2-04, node cokernel.** $R/(\pi^m)$ of length $m$; it agrees with `0d71842` and `b29a276` and is recorded in the wiki as B395. *P2-04* *(private archive)* · [0d71842 node length](../wave-17/astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L23-L78)
- **P2-13, Sharp Mordell ⇒ all-ε rational abc.** It uses the primitive difference vector $(-b,a,c)$ and $\mathrm{diffHeight}=\log c$, and rediscovers Gate-B #90. *P2-12* *(private archive)* · *P2-13* *(private archive)* · [DiscMordell](../../statements_only/statements_only/SharpMordellConjecture.lean#L653-L654)
- **P2-22, Vojta ⇒ qualitative abc.** It takes slope $1+1/(n+1)$ at $\epsilon=1/(n+2)$. The local heights sum to $3h(t)$ and the truncated count is $\log\mathrm{rad}(abc)$, both checked on 200 random triples. `b29a276` records the same specialization with exceptional points and a free constant. *P2-22* *(private archive)* · [b29a276 §4, Vojta row](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L202)
- **P2-24, EffectiveSubspace ⇒ Roth/Ridout.** It gives only a computable cutoff. Its conjugate-row selection is the construction of R7, which the wiki records as a Lean-direct proof of the full printed Ridout inequality from EffectiveSubspace. For Roth the printed comparison fails: `b29a276` §4 shows that EffectiveSubspace's printed constants miss EffectiveRoth's already at $d=3$, $n=0$. *P2-24* *(private archive)* · [b29a276 §4, printed Roth row](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L198)
- **P1-25 and P2-48–P2-50, Artin ⇒ Dedekind.** They rediscover R6. The join–meet character is genuine with $m_1=0$ for all 3,481 ordered subgroup pairs of $A_5$ (matching the census in the wiki) and all 900 of $S_4$. *P1-25* *(private archive)* · *P2-50* *(private archive)* · [stage `spectral`](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1738-L1832)
- **P1-58, FourTerm ⇒ eventual injectivity of $x^N+3y^N$.** It is correct with $H_0=\mathrm{ack}(13,30)+(\mathrm{ack}(13,28)+1)\log3$. It is weaker than R10 (#78), which reaches FueterPolyaExplicit's printed $T_6(421)$ from EffectiveSubspace. *P1-58* *(private archive)* · [HeightLe 29](../../statements_only/statements_only/FourTermEquation.lean#L22-L27)
- **P1-59, P1-61 and P1-62.** P1-59 is #74 `polynomialValues_implies_notOntoNat`, P1-61 is R1, and P1-62 is the only two-file SCC of R1–R9. *P1-59* *(private archive)* · [#74 NotOntoNat](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L46-L47)

## 2. Scope notes on the responses

[read] These points are not errors, but a follow-up should know them.

- **Generator pairings, not facets.** W18-6P1's (8) and (11) are the generator pairings that describe $M^*$ and $T^*$. They are not the facet lists of $M$ and $T$, which have 9 and 10 facets. *P1-11* *(private archive)*
- **Supplied discriminant.** P1-34 takes $D_{F_{12}}=41959^8$ from the prompt. The exponent 8 is re-derived here from order-3 tame inertia on the 12 cosets of $C_5$. *P1-34* *(private archive)* · *P1-36* *(private archive)*
- **Tracking parameter.** P1-39 cites a link that carries a tracking parameter. *P1-39* *(private archive)*
- **Self-declared gaps.** W18-6P2 marks its printed Roth/Ridout thresholds and its `skolemExplicit` comparison as unchecked. W18-6P1 marks the 59/159/17 normalization and the full Euler-product countermodel as open. *P2-24* *(private archive)* · *P1-40* *(private archive)*

## 3. W18-6P1 claim ledger (64 claims)

[computed] Verdicts: **60 VERIFIED, 4 QUALIFIED, 0 REFUTED**.

| ID | Lines | Claim | Verdict | Check | Evidence and adjudication |
|---|---|---|---|---|---|
| P1-01 | *L78–L88* *(private archive)* | A_5 character table on 1, 2A, 3A, 5A, 5B (sizes 1, 15, 20, 12, 12) is orthonormal and complete | **VERIFIED** | `a5` | Rebuilt from the 60 even permutations; chi_4 = fix - 1; sum of squared degrees 60. Same table as Astra 29a4dc8. |
| P1-02 | *L90–L105* *(private archive)* | All ten nontrivial tensor products of A_5 irreducibles | **VERIFIED** | `a5` | Weighted inner products. |
| P1-03 | *L109–L117* *(private archive)* | Spectral formula (1) for tensor-power multiplicities | **VERIFIED** | `a5` | Exact in Z[phi] for d <= 300. |
| P1-04 | *L119–L153* *(private archive)* | Closed forms (2)-(4) for m(3,d), m(4,d), m(5,d); 3' by exchange | **VERIFIED** | `a5` | Equal to the direct computation for 1 <= d <= 300; the same table as Astra 29a4dc8 section 2.1. |
| P1-05 | *L155–L160* *(private archive)* | m(3,2), m(3,3), m(3,4) = (1,1,0,0,1), (1,3,1,1,2), (3,6,3,4,7) | **VERIFIED** | `a5` | Matches Astra's 3^4 = 3E + 3C + 2B + A + 2G. |
| P1-06 | *L162–L171* *(private archive)* | Symmetric-power generating function (5) | **VERIFIED** | `a5` | Newton-identity determinants; Sym^d multiplicities are nonnegative integers for d <= 12; Sym^2 checked. |
| P1-07 | *L175–L204* *(private archive)* | Euler-coefficient positivity cone (6), including ramified inertia averages | **VERIFIED** | `a5` | Rows are the class columns of the table; the same five inequalities as Astra's pointwise cone. |
| P1-08 | *L206–L211* *(private archive)* | Cone (6) is simplicial with class indicators 1_C as extremal functions | **VERIFIED** | `a5` | Column orthogonality. |
| P1-09 | *L215–L235* *(private archive)* | Induction table from A_4, D_10, S_3, C_5, C_3, C_2 and V_4 | **VERIFIED** | `a5` | All 59 subgroups and 159 inductions enumerated; every row reproduced (convention chi_3(5A) = phi, lambda(g) = zeta_5 for g in 5A). |
| P1-10 | *L237–L246* *(private archive)* | The monomial cone is generated exactly by e_0, e_5, u, v, w, r, r' | **VERIFIED** | `a5` | Cone of all 159 induced characters equals the cone of these 7, each extreme. Astra's proper-only cone uses B = e_0 + e_5 instead of e_0 (wiki B392). |
| P1-11 | *L248–L263* *(private archive)* | Exact dual (8) | **VERIFIED** | `a5` | The seven pairings with the generators (bipolar theorem). |
| P1-12 | *L265–L271* *(private archive)* | Farkas: an order inequality follows iff its vector lies in cone(a_j) | **VERIFIED** | `a5` | Finite-dimensional Farkas; the same statement as Astra section 2.2. |
| P1-13 | *L275–L285* *(private archive)* | Decomposition (9) into 1, 5, 3+3', 3+4+5, 3'+4+5 | **VERIFIED** | `a5` | Exact symbolic identity. |
| P1-14 | *L287–L306* *(private archive)* | rho_3: b-c = F_d, v = a+u, u_d = (3^d-3L_d)/15, delta recursion, delta_1..4 = -1,-1,-1,1; threshold 4 | **VERIFIED** | `a5` | All identities for d <= 300; the (9) coefficients are nonnegative exactly for d >= 4. |
| P1-15 | *L308–L320* *(private archive)* | rho_4 and rho_5 coefficient formulas; thresholds 2 and 1 | **VERIFIED** | `a5` | d <= 300. |
| P1-16 | *L322–L330* *(private archive)* | 2 theta_d is a nonnegative sum of inductions of nontrivial linear characters, so L(s, theta_d) is entire | **VERIFIED** | `a5` | 5, 3+3', 3+4+5, 3'+4+5 are Ind of nontrivial characters of A_4, D_10, C_5, C_5; a meromorphic function with entire square is entire. |
| P1-17 | *L332–L336* *(private archive)* | Sharpness: z_3 = (0,-1,1,1,0), z_4 = (1,1,1,-1,0) lie in M* and pair to -1 | **VERIFIED** | `a5` | z_3 pairs to -1 with chi_3^d for d = 1, 2, 3; z_4 with chi_4. |
| P1-18 | *L340–L352* *(private archive)* | chi_3^3 = chi_3^2 + v + r; cone(M, all pure powers d >= 2) = M + cone(chi_3^2, chi_3'^2) | **VERIFIED** | `a5` | Every pure power d <= 300 lies in the augmented cone; both new rays are needed. Astra's T = M + cone(U, V) (wiki B392). |
| P1-19 | *L355–L369* *(private archive)* | Augmented dual (8)+(11); w_3 = (0,-1,1,1,1), w_4 = (1,1,1,-1,1) satisfy all nine | **VERIFIED** | `a5` | They also pass Astra's nine T* tests, and Astra's three witnesses pass these nine. Unlike Astra's (3,-1,1,0,1) and (2,1,1,-1,1), w_3 and w_4 are not pointwise nonnegative (negative at 5A and 3A). |
| P1-20 | *L371* *(private archive)* | Zero exclusion fails: n = e_i pairs nonnegatively with every honest character | **VERIFIED** | `a5` | Immediate. |
| P1-21 | *L373–L381* *(private archive)* | Finite-list dual witness; every nontrivial irreducible square contains 5 | **VERIFIED** | `a5` | The same as Astra section 2.2, last bullet. |
| P1-22 | *L383–L391* *(private archive)* | (N 1 + 3)^2 for all N with n_0 = 0 gives (2N+1) n_3 + n_5 >= 0 | **VERIFIED** | `a5` | Astra's (k1+i)^2 argument. |
| P1-23 | *L393–L401* *(private archive)* | m_i(rho,d)/(dim rho)^d tends to dim chi_i / 60 | **VERIFIED** | `a5` | At d = 200 the ratios agree to 1e-12. |
| P1-24 | *L409–L417* *(private archive)* | Literal audit of ArtinHolomorphy 27-51, DedekindConjecture 10-20, ERH 8-12 | **VERIFIED** | `archive` | Line tokens. |
| P1-25 | *L421–L449* *(private archive)* | Artin implies both Dedekind clauses via U_{H cap J}/(U_H + U_J) | **VERIFIED** | `spectral` | The virtual character is genuine with no trivial part for all 3,481 subgroup pairs of A_5 and all 900 of S_4. Prior art: R6 (Lean); agrees with the 3,481-pair census in the wiki (m_1 = 0). |
| P1-26 | *L453–L471* *(private archive)* | Nontrivial irreducible Artin L-functions are holomorphic and nonzero on Re s = 1 | **VERIFIED** | `analytic` | 3 + 4 cos t + cos 2t = 2(1 + cos t)^2; Hecke plus Brauer, classical. |
| P1-27 | *L475–L489* *(private archive)* | ERH implies Artin holomorphy and nonvanishing off Re s = 1/2 in the open strip (13) | **VERIFIED** | `analytic` | Abelian factorization plus Brauer; critical-line poles remain. |
| P1-28 | *L493–L512* *(private archive)* | Heilbronn: sum n_chi^2 <= m^2 | **VERIFIED** | `a5` | Checked on every integer vector in [-3,4]^5 obeying A_5 cyclic-subgroup positivity. |
| P1-29 | *L514–L548* *(private archive)* | n_3 = -k forces m >= 4k, n_4 = -k forces m >= ceil(5k/2), both sharp; m <= 2 excludes poles | **VERIFIED** | `a5` | Exact LP certificates on all of M* (reg + 4e_3 = e_0 + e_5 + 3v + 4r, 2 reg + 5e_4 = 2u + w + 5r + 5r'); box minimisation for k <= 3; witnesses for k <= 60. |
| P1-30 | *L552–L566* *(private archive)* | zeta_F5 = zeta L_4, zeta_F6 = zeta L_5, zeta_F12 = zeta L_3 L_3' L_5; no rho_4 in degree 12 | **VERIFIED** | `a5` | — |
| P1-31 | *L568–L578* *(private archive)* | eta > 0 and zeta < 0 on (0,1), so L_4 is holomorphic near every real point of (0,1) | **VERIFIED** | `analytic` | The same real-axis result as Astra 29a4dc8. |
| P1-32 | *L580–L582* *(private archive)* | w_4 has n_0 = 1; z_3 has total order 0 in zeta_F12 | **VERIFIED** | `a5` | — |
| P1-33 | *L586–L625* *(private archive)* | Centered Weil explicit formula (17) | **VERIFIED** | `analytic` | Replayed over Q with Gaussian tests against 40 and 25 zeta zeros: both sides agree to 1e-14 with nonzero prime terms; the log\|D\| term by Plancherel. |
| P1-34 | *L627–L638* *(private archive)* | Discriminant term 8 log 41959 \|\|g\|\|^2; (18) for all g is equivalent to RH for zeta_F12 | **VERIFIED** | `analytic` | D_F12 = 41959^8 as supplied (order-3 inertia gives exponent 8); Weil's criterion is classical. |
| P1-35 | *L640–L650* *(private archive)* | An off-line real pair contributes the indefinite form [[0,m],[m,0]] | **VERIFIED** | `analytic` | Eigenvalues m and -m. |
| P1-36 | *L652* *(private archive)* | Order-3 and order-5 tame inertia both give exponent 8 in disc F_12 but rho_4 exponents 2 and 4 | **VERIFIED** | `a5` | Orbit counts on the 12 cosets of C_5. |
| P1-37 | *L656–L674* *(private archive)* | Finite Gram tests cannot exclude an off-line zero (spectral countermodel) | **VERIFIED** | `analytic` | Three Gaussians: quartet form indefinite, MA + B positive semidefinite, P(1 - s) = P(s). |
| P1-38 | *L678–L696* *(private archive)* | D_m^m = L e^{m C_m}; D_m continues iff every divisor order is divisible by m | **VERIFIED** | `analytic` | Series identity checked numerically; the k = 1 term cancels. |
| P1-39 | *L698* *(private archive)* | Attribution of the D_m route to Gun-Hazra-Sahu, Theorem 5 and Corollary 6 | **QUALIFIED** | `analytic` | The consequence for unbounded m is immediate; the citation and theorem numbers were not checked offline. |
| P1-40 | *L702–L706* *(private archive)* | Ordinary order zero is incompatible with a positive-degree gamma factor | **VERIFIED** | `analytic` | Trivial zeros at the gamma poles force order >= 1 (Jensen). |
| P1-41 | *L714–L728* *(private archive)* | ClassGroupsAndFields: own tower, eps_g = 1/(g+1), g bounds degree and torsion order in the six-tower block | **VERIFIED** | `archive` | — |
| P1-42 | *L733–L750* *(private archive)* | Five-to-six domination F(n,g) <= C(g) for n <= g(g+1); exponent 11 suffices | **VERIFIED** | `classfields` | Exact for g <= 200. Prior art: Gate-B #74 fiveExp_le_towerConst; b29a276 step 4. |
| P1-43 | *L754–L766* *(private archive)* | U_C => D_C => N_C and M_C => N_C at the same constant | **VERIFIED** | `classfields` | Prior art: #74. |
| P1-44 | *L770–L778* *(private archive)* | \|A[l]\| = \|Hom(A, C_l)\| = sum over e \| l of phi(e) c_e | **VERIFIED** | `classfields` | Direct counts on random finite abelian groups. |
| P1-45 | *L780–L800* *(private archive)* | U_F => T_F: \|Cl[l]\| <= l F(dl,g) D^theta <= F((d+1)l,g) D^theta | **VERIFIED** | `classfields` | The same chain as b29a276 section 4 step 3. |
| P1-46 | *L802–L809* *(private archive)* | ClassGroupsAndFields.Statement <=> U_F and M_F | **VERIFIED** | `classfields` | True but not minimal: U_F => M_F at the printed constant (radical sum, b29a276 step 2), so Statement <=> U_F. |
| P1-47 | *L821–L839* *(private archive)* | D => M with constants via a-full discriminants and #{a-full <= X} <= 4^a X^(1/a) | **VERIFIED** | `classfields` | Counts for a <= 6, X <= 10^5; prod zeta(j/a) <= C(2a-1, a) <= 4^a. |
| P1-48 | *L841–L862* *(private archive)* | M in all degrees => U by compositum amplification | **QUALIFIED** | `classfields` | Index lifting index_E >= n/d verified on S_4, S_5 pair and triple actions; the tame/different discriminant bound and the fibre count are sketched only. |
| P1-49 | *L868–L872* *(private archive)* | v_p(D_K) <= d(1 + floor(log_2 d)), so \|D\| <= m^(B_d) | **VERIFIED** | `classfields` | Serre's different bound; checked for d <= 500. |
| P1-50 | *L874–L885* *(private archive)* | N_d(X) <= A_d X^(d(d+1)/4) with the explicit A_d of (25) | **QUALIFIED** | `classfields` | A_d has exactly the form that coefficient counting gives when every conjugate of a primitive integral element is at most 2^(d+1) d^3 sqrt X (checked for d <= 8); that Minkowski/grid bound is sketched, not proved. |
| P1-51 | *L887–L899* *(private archive)* | \|Cl(K)[l]\| <= 2^d sqrt(D) (1 + log(2^d sqrt D))^(d-1) (26) | **VERIFIED** | `classfields` | Minkowski constant <= 1; tau_d sum bound for d <= 5, Y <= 3000. |
| P1-52 | *L901–L910* *(private archive)* | Ellenberg-Venkatesh GRH bound (27) | **QUALIFIED** | `classfields` | External theorem, not checked offline. |
| P1-53 | *L912–L921* *(private archive)* | Information-loss examples C_{l^r} versus C_l^r and a_{j^2} = j | **VERIFIED** | `classfields` | — |
| P1-54 | *L931–L952* *(private archive)* | Tame C_2 conductors of rho^{(x)d} are (3^d-(-1)^d)/2, 4^d/2, (5^d-1)/2; none eventually ds | **VERIFIED** | `a5` | — |
| P1-55 | *L956–L967* *(private archive)* | (x^2-13)(x^2-17)(x^2-221) is everywhere locally soluble with no rational point | **VERIFIED** | `local_global` | Quadratic residues for all odd p < 10^4. |
| P1-56 | *L971–L973* *(private archive)* | No polynomial L^2 -> L is injective over a characteristic-zero local field | **VERIFIED** | `local_global` | Implicit-function argument (Poonen). |
| P1-57 | *L977–L1001* *(private archive)* | Adelic degree additivity (30) and the cited height interfaces | **VERIFIED** | `archive` | Product formula; line tokens. |
| P1-58 | *L1005–L1030* *(private archive)* | FourTermEquation => x^N + 3y^N injective on Q^2 for odd N >= 7 with N log 2 > H_0 | **VERIFIED** | `fourterm` | H_0 from the literal HeightLe 29; brute force on {-1,0,1}^4. Gives no T_6(421) threshold; R10 (#78) already reaches FueterPolyaExplicit. |
| P1-59 | *L1034* *(private archive)* | PolynomialValues.FewValues => FueterPolyaConjecture.NotOntoNat | **VERIFIED** | `archive` | Prior art: #74 polynomialValues_implies_notOntoNat. |
| P1-60 | *L1035–L1038* *(private archive)* | Computable SkolemBound => SkolemDecidable; thresholds give the zero-set and simple-class decisions | **VERIFIED** | `archive` | Finite search; IsSimpleRecurrence and IsSimpleList encodings. |
| P1-61 | *L1039* *(private archive)* | Relative ABC specializes to the field-ABC component over Q | **VERIFIED** | `archive` | Prior art: R1 (Lean-direct). |
| P1-62 | *L1040* *(private archive)* | EffectiveMordell and MordellPlaneCurves plane-height components agree | **VERIFIED** | `archive` | Prior art: the only two-file SCC of R1-R9. |
| P1-63 | *L1042* *(private archive)* | ErdosSzemeredi 43-54 and 60-61 are separate sum-product inequalities | **VERIFIED** | `archive` | — |
| P1-64 | *L1052–L1067* *(private archive)* | Gate C ledger; Axiom D is not defined in the archive | **VERIFIED** | `archive` | No archive declaration named Axiom D. |

## 4. W18-6P2 claim ledger (53 claims)

[computed] Verdicts: **50 VERIFIED, 3 QUALIFIED, 0 REFUTED**.

| ID | Lines | Claim | Verdict | Check | Evidence and adjudication |
|---|---|---|---|---|---|
| P2-01 | *L69–L89* *(private archive)* | Predicate comparison table for BMY, Sharp, Height and Lang; the four lattices differ | **VERIFIED** | `archive` | Every cited line carries the named declaration. |
| P2-02 | *L93–L117* *(private archive)* | Common normalization: mass scales by \|a\|^(2/m), squared norm by \|a\|^2, multiplier ideal by a^-1 | **VERIFIED** | `bmy_frames` | Product formula on random rationals. |
| P2-03 | *L121–L129* *(private archive)* | Mass finite iff r < m, logarithmic divergence at r = m | **VERIFIED** | `bmy_frames` | — |
| P2-04 | *L133–L159* *(private archive)* | delta = u d_u - v d_v; image (u,v) theta; cokernel R/(pi^m) of length m; node weight m log Np | **VERIFIED** | `bmy_frames` | Converges with b29a276 (length m) and 0d71842 section 3 (wiki B395). |
| P2-05 | *L161–L167* *(private archive)* | du/u is logarithmic with coefficient one for every m (Gauss valuation) | **VERIFIED** | `bmy_frames` | — |
| P2-06 | *L171–L181* *(private archive)* | Fixed determinant norm 1 but evaluation norm e^T | **VERIFIED** | `bmy_frames` | — |
| P2-07 | *L183–L188* *(private archive)* | BMY wedgeNorm/detDegree versus Sharp CanonicalLe evaluation | **VERIFIED** | `archive` | — |
| P2-08 | *L190–L196* *(private archive)* | (L + pi* N_c)^2 = L^2 + 2cd; rescaling keeps curvature and nefness | **VERIFIED** | `bmy_frames` | — |
| P2-09 | *L200–L204* *(private archive)* | Sharp Mordell contains DiscMordell with G(s) = ack(19, s+5) | **VERIFIED** | `archive` | — |
| P2-10 | *L206–L213* *(private archive)* | The marked line (t; 0, 1, oo) is good off abc; conductor <= log rad(abc) | **VERIFIED** | `bmy_frames` | — |
| P2-11 | *L216–L222* *(private archive)* | u = 1/(z-t) and f(U) = U(U+1/t)(U-1/(1-t)) satisfy IsPolynomial | **VERIFIED** | `bmy_frames` | — |
| P2-12 | *L224–L234* *(private archive)* | diffHeight(alpha) = log c via the primitive vector (-b, a, c) | **VERIFIED** | `bmy_frames` | — |
| P2-13 | *L236–L251* *(private archive)* | c <= exp(ack(19, max(3,n)+5)) rad(abc)^(1+1/(n+1)) | **VERIFIED** | `bmy_frames` | Prior art: Gate-B #90 (Sharp Mordell => all-eps rational abc). |
| P2-14 | *L253–L257* *(private archive)* | This does not give tower_3(12n+90) of AbcInequalityRationals:40 | **VERIFIED** | `archive` | — |
| P2-15 | *L261–L267* *(private archive)* | Height and LangSilverman have clauses beyond a shared degree formula | **VERIFIED** | `archive` | — |
| P2-16 | *L275–L291* *(private archive)* | ES conclusion h(y) <= 4^r (r+1)^2 (1 + listHeight) is independent of T; the cutoff sees T only via sum log Nv | **VERIFIED** | `archive` | singleBound r R d n has R = number of forms (Fin R -> Fin r -> K), not \|T\|. |
| P2-17 | *L293–L295* *(private archive)* | Vojta.Statement is the conjunction of its explicit and qualitative forms | **VERIFIED** | `archive` | Literal reading; prior art (Fable, lean-direct) shows the conjunction is equivalent to vojtaExplicit alone. |
| P2-18 | *L299–L314* *(private archive)* | Frames proximity identity | **VERIFIED** | `bmy_frames` | — |
| P2-19 | *L316–L335* *(private archive)* | eta_A = +-det(A) Omega_x / prod l_i(x) | **VERIFIED** | `bmy_frames` | Symbolic for r = 2, 3. |
| P2-20 | *L339–L343* *(private archive)* | Replacing X by X/N divides LHS by N | **VERIFIED** | `bmy_frames` | — |
| P2-21 | *L345–L365* *(private archive)* | Concurrent-line blowup K_Y + D' = pi*(K + D) - E and h_E([1:2:N]) = log N + O(1) | **VERIFIED** | `bmy_frames` | — |
| P2-22 | *L369–L386* *(private archive)* | Vojta gives qualitative abc with slope 1 + 1/(n+1) | **VERIFIED** | `bmy_frames` | truncatedCount uses min(l, logNorm) (Vojta 186); b29a276 records the same specialization with a free constant. |
| P2-23 | *L388–L420* *(private archive)* | Vojta gives qualitative Roth and Ridout, with the exterior estimate rho/(\|alpha\|+rho) q^-2 | **VERIFIED** | `bmy_frames` | — |
| P2-24 | *L424–L440* *(private archive)* | ES gives computable Roth/Ridout cutoffs via conjugate row selection | **VERIFIED** | `bmy_frames` | Q(sqrt 2) replay of LHS_oo = (\|alpha - p/q\| q^2/M^2)^[K:Q]. Rediscovers the conjugate selection of R7 (EffectiveSubspace => printed Ridout, lean-direct); b29a276 section 4 shows the printed EffectiveRoth comparison fails. |
| P2-25 | *L444–L446* *(private archive)* | ES implies computable zero sets for all integer recurrences (SkolemDecidable, SkolemZeroSet) | **VERIFIED** | `subspace_skolem` | Converges with the first two conjuncts of f34eafd R11. |
| P2-26 | *L450–L464* *(private archive)* | Base cases N = 1, 2; height zero means root of unity; log(k+1) <= sqrt k | **VERIFIED** | `subspace_skolem` | — |
| P2-27 | *L466–L480* *(private archive)* | Unit-equation frames give LHS = H_K(x)^-(r+1) exactly, so n = 0 is admissible | **VERIFIED** | `subspace_skolem` | Exact rational replay; frames have det +-1 and list height 0. A variant of f34eafd section 1.1. |
| P2-28 | *L482–L491* *(private archive)* | Moving support has weight <= 2[K:Q] h(z), so sum over T_k of log Nv = O(log k) | **VERIFIED** | `subspace_skolem` | Admissible because the literal cutoff is linear in sum log Nv. |
| P2-29 | *L493–L503* *(private archive)* | h(x(k)) >= ak - A_1 log(k+1) - B_1 | **VERIFIED** | `subspace_skolem` | — |
| P2-30 | *L505–L516* *(private archive)* | Bounded-height annihilators form a finite effective list | **VERIFIED** | `subspace_skolem` | Mahler bound 2^d M checked. |
| P2-31 | *L518–L524* *(private archive)* | Induction on the number of roots and the final recurrence reduction | **VERIFIED** | `subspace_skolem` | — |
| P2-32 | *L528–L546* *(private archive)* | The printed skolemPeriod kills every root-of-unity ratio | **VERIFIED** | `subspace_skolem` | phi(q)^2 >= q/2 for q <= 10^5; the same argument as f34eafd section 1.2. |
| P2-33 | *L548* *(private archive)* | skolemExplicit comparison left unproved | **VERIFIED** | `subspace_skolem` | Correctly scoped; f34eafd later claims it (QUALIFIED in this audit). |
| P2-34 | *L552–L566* *(private archive)* | One-place sum frame: LHS = (\|D(k)\|/max\|c_i lambda_i^k\|)^mult H^-r | **VERIFIED** | `subspace_skolem` | Exact rational replay; the same frame as f34eafd section 1.3. |
| P2-35 | *L569–L579* *(private archive)* | \|D(k)\| > C R^k e^(-eta k) after a computable index | **VERIFIED** | `subspace_skolem` | — |
| P2-36 | *L581–L585* *(private archive)* | Sign decision on the orbit closure by Ouaknine-Worrell ingredients; not signsExplicit | **QUALIFIED** | `subspace_skolem` | Relation lattice, orbit closure and quantifier elimination are cited, not proved; f34eafd section 1.3 supplies them with bounds. |
| P2-37 | *L589–L597* *(private archive)* | ErdosSzemeredi needs degree-only constants; {P, ..., P^m} blocks deleting the prime weight | **VERIFIED** | `archive` | — |
| P2-38 | *L605–L611* *(private archive)* | Arithmetic Hodge index theorem | **QUALIFIED** | `spectral` | External citation, not checked offline. |
| P2-39 | *L613–L621* *(private archive)* | Arithmetic Siu inequality | **QUALIFIED** | `spectral` | External citation, not checked offline. |
| P2-40 | *L627–L647* *(private archive)* | P_n is an orthogonal projector of trace and norm 1 with gluing index 1 + n^2 | **VERIFIED** | `spectral` | — |
| P2-41 | *L651–L663* *(private archive)* | Closed-annulus skeleton length m log Np | **VERIFIED** | `spectral` | — |
| P2-42 | *L665–L673* *(private archive)* | Order-k diagonal pole costs k log\|D_ij\| | **VERIFIED** | `spectral` | — |
| P2-43 | *L675–L679* *(private archive)* | Cone witnesses survive positive combinations and limits | **VERIFIED** | `spectral` | — |
| P2-44 | *L683–L687* *(private archive)* | Tr R(f * f^*) = \|\|R(f)\|\|_HS^2 >= 0 on a compact quotient | **VERIFIED** | `spectral` | Finite-group analogue checked. |
| P2-45 | *L689–L701* *(private archive)* | Isotypic projectors P_chi and Tr(P_chi T*T) = \|\|T P_chi\|\|_HS^2 | **VERIFIED** | `spectral` | On the 12-point A_5 module: idempotent, symmetric, traces 1, 3, 3, 0, 5. |
| P2-46 | *L703–L711* *(private archive)* | Q(i)/Q at 3: det(1 - zA) = 1 + z with negative first log coefficient | **VERIFIED** | `spectral` | — |
| P2-47 | *L713* *(private archive)* | No F in Z[T] reduces to T^p for every prime p | **VERIFIED** | `spectral` | — |
| P2-48 | *L731–L742* *(private archive)* | L(s, C[G/H]) = zeta_F(s) including ramified primes; Artin entirety without trivial constituents | **VERIFIED** | `spectral` | det(1 - T C_f) = 1 - T^f. |
| P2-49 | *L744–L751* *(private archive)* | Extension quotient via ker(C[G/H] -> C) | **VERIFIED** | `spectral` | — |
| P2-50 | *L753–L777* *(private archive)* | Graph homology: dim H_1^G = 0 and L(s,U) zeta_K zeta_M = zeta_KM zeta_{K cap M} | **VERIFIED** | `spectral` | All subgroup pairs of A_5 and S_4. Prior art: R6; agrees with the 3,481-pair census in the wiki. |
| P2-51 | *L798–L808* *(private archive)* | A conjunction is one axiom, so an unrestricted no-single-axiom theorem is false | **VERIFIED** | `archive` | Logic. |
| P2-52 | *L812–L841* *(private archive)* | A Hodge-Weil identity plus Hodge index would give RH over Q; none constructed | **VERIFIED** | `analytic` | Conditional logic; the Weil criterion is classical. |
| P2-53 | *L847–L869* *(private archive)* | Gate C ledger; Axiom D absent from the TAR | **VERIFIED** | `archive` | — |

## 5. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger ([Gate C anchors](../../STRENGTH_LEDGER.md#L16-L21)). No anchor is proved. The main W18-6P2 theorem, EffectiveSubspace ⇒ Skolem zero sets, is archive-internal and touches no anchor.

| Universal anchor | Benchmark | Arrows established by W18-6P1 | Arrows established by W18-6P2 | Audit status |
|---|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | None to abc. FourTerm => eventual injectivity of x^N + 3y^N on Q^2 (odd N, N log 2 > H_0) is a four-term input, not an abc arrow | Sharp Mordell => all-eps rational abc with intercept exp(ack(19, max(3,n)+5)), rediscovering Gate-B #90; Vojta => qualitative abc with slope 1 + 1/(n+1) and a free constant | Both conditional arrows VERIFIED. Neither reaches the archive constant tower 3 (12n+90); no credit beyond #90 |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | None. Axiom D is not defined in the archive, as the response says | Narrow class impossibility: orthogonal projectors P_n of trace 1 and norm 1 have gluing index 1 + n^2, so positivity, trace and norm alone bound no gluing index | No arrow to the benchmark. The obstruction is VERIFIED and inherits only its stated hypotheses |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | Weil formula (17) (normalization replayed over Q); (18) for all g <=> RH for zeta_F12 (renaming, no credit); narrow impossibility: no finite Gram test excludes an off-line zero; ERH => Artin holomorphy and nonvanishing off the critical line | Proposal only: a Hodge-Weil identity plus arithmetic Hodge index would give RH over Q; no such identity is constructed | VERIFIED as stated. The benchmark is untouched and earns zero gap credit |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | ZFC => L(s, rho^(x)d)/zeta(s)^a entire for d >= 4, 4, 2, 1 (rho_3, rho_3', rho_4, rho_5); the 7+2 cone witnesses show these constraints cannot isolate chi_3 or chi_4; ord_{s_0} zeta_E <= 2 excludes every A_5 pole | Narrow obstructions: at 3 in Q(i)/Q, det(1 - zA) = 1 + z has a negative first log coefficient; no F in Z[T] reduces to T^p at every p; isotypic projectors give Tr(P_chi T*T) >= 0 but no pole bound | Unconditional partial sub-theorem VERIFIED; it agrees with 29a4dc8 (wiki B392) and adds exact thresholds. Entirety of L(s, chi_3) remains open |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | Artin => both Dedekind clauses via a genuine join-meet character (R6 prior art); L_4 holomorphic on real (0,1) (29a4dc8 prior art); w_4 needs n_0 = 1 | Artin => Dedekind via graph homology, dim H_1^G = 0 (R6 prior art); extension quotient via ker(C[G/H] -> C) | Arrows VERIFIED; no new credit. The rho_4 benchmark remains open |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | Adelic degree additivity (30); tame tensor conductors (28) grow exponentially, so the cone stabilization has no isomorphism with a geometric law alpha(E^d) = ds | Normalization of mass and multiplier ideals; node cokernel of length m against the log threshold 0; determinant versus evaluation norm; Frames log form with det A; -E correction for non-SNC unions | Interface identities VERIFIED (the cokernel agrees with 0d71842, b29a276 and wiki B395). No height inequality is proved and no InLogLattice/ZilberPink comparison is reached |

## 6. List A — every technical uncertainty and edge case for follow-up spot-checks

[inferred] Each item names what was not checked, or checked only partially.

1. **P1-48, M ⇒ U by compositum amplification.** Index lifting $\mathrm{index}_E\ge n/d$ is checked only on the $S_4$ and $S_5$ pair and triple actions. The discriminant bound for the compositum and the fibre count are sketched. *P1-48* *(private archive)*
2. **P1-50, the constant $A_d$ of (25).** $A_d$ is exactly what coefficient counting gives once every conjugate of a primitive integral element is at most $2^{d+1}d^3\sqrt X$ (checked for $d\le8$). That conjugate bound, via Minkowski's second theorem and a grid choice of primitive element, is sketched, not proved. *P1-50* *(private archive)*
3. **External theorems not checked offline.** Gun–Hazra–Sahu Theorem 5 and Corollary 6 (P1-39), Ellenberg–Venkatesh (P1-52), arithmetic Hodge index (P2-38) and arithmetic Siu (P2-39). *P1-52* *(private archive)* · *P2-38* *(private archive)* · *P2-39* *(private archive)*
4. **P2-36, the Ouaknine–Worrell ingredients.** The orbit-closure sign decision needs the relation lattice, orbit closures and real quantifier elimination, which are cited. `f34eafd` §1.3 gives an explicit route with its own budgets. *P2-36* *(private archive)*
5. **R11's intermediate budgets.** The matrix-entry, height and determinant budgets of `f34eafd` §1.3 and the return-bound construction of §1.5 were read, not re-derived line by line. [f34eafd §1.3](../wave-17/astra_w17_41file_deep_reduction_web.md#L40-L56)
6. **Count 7 depends on the fixed period.** Count-7 classes are tame by definition. That is harmless only because `ClassesSatisfy` uses class forms at `skolemPeriod k`, where $\pm\rho$ cannot coexist. A restatement without the fixed period would reopen the count-7 shape above. [tameness](../../statements_only/statements_only/SkolemPositivity.lean#L93-L118)
7. **Weil formula (17).** It is replayed only over $\mathbb Q$, with Gaussian test functions (not compactly supported) against 25–40 zeros; both sides equal 0.0188116068965 (σ = 0.1, 40 zeros). The $F_{12}$ version uses the standard $\Gamma_{\mathbb C}$ factors and the supplied discriminant; its gamma term was not replayed separately. *P1-33* *(private archive)*
8. **P1-37, the finite Gram countermodel.** It is an atom model with the functional-equation symmetry, not an $L$-function. It shows only that a fixed finite family of tests cannot exclude an off-line zero. *P1-37* *(private archive)*
9. **The Euler-positivity cone (6).** It is checked on class columns. Its necessity at ramified primes over a general base rests on the inertia-average formulation, which was read but not tested on examples. *P1-07* *(private archive)*
10. **Blindness of the Astra commits.** Both response files were on disk before the Astra commits: the W18-6P1 file 6 min before `29a4dc8` and 85 min before `b29a276`, the W18-6P2 file 14 min before `f34eafd`. That Astra did not read them rests on the brief.
11. **HEAD drift.** 7 commits are later than the pin. The closest to this audit are `1adc55f` (Vojta ⇒ EffectiveSubspace in ranks 2–3, Vojta ⇒ FourTerm for $N\ge9$), `d949acb` (rank four, BMY joint cusps) and `2d1dd84` (the same FourTerm and PolynomialValues arrows as P1-58 and P1-59). None of them is adjudicated here. [2d1dd84 L73–L77](astra_w18_granville_stark_fueter_polyval_and_moduli.md#L73-L77)
12. **P2-24, printed thresholds.** W18-6P2's cutoff is computable. Its comparison with EffectiveRoth's printed constants was not made here; `b29a276` §4 shows that comparison fails for the printed EffectiveSubspace, while R7 covers printed Ridout. *P2-24* *(private archive)* · [b29a276 §4, printed Roth row](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L198)
13. **Pairings versus facets.** (8) and (11) describe $M^*$ and $T^*$, not facets of $M$ and $T$ (§2). *P1-19* *(private archive)*
14. **No full Euler-product countermodel.** W18-6P1 §2.16 says none is established. Whether an exceptional divisor exists is exactly the Artin and RH question. *P1-40* *(private archive)*
15. **Labelling of 5A and 5B.** The $C_5$ inductions use $\chi_3(5A)=\varphi$ with $\lambda(g)=\zeta_5$ for $g\in5A$. The other convention swaps $3+4+5$ and $3'+4+5$. *P1-09* *(private archive)*
16. **P1-58's cutoff.** $N\log2>H_0$ lies far above $T_6(421)$, and R10 (#78) already reaches FueterPolyaExplicit, so P1-58 adds no archive arrow. *P1-58* *(private archive)*
17. **P1-40, order zero.** It needs a positive-degree gamma factor. For the Wall 3A auxiliary majorant the definition must stay separate, as W18-6P1 notes. *P1-40* *(private archive)*
18. **Pole bounds (15).** They use only the unconditional monomial dual $M^*$, where the LP certificates make them exact. No non-monomial constraint was tested. *P1-29* *(private archive)*

## 7. List B — high-impact load-bearing audited claims

[computed] Each item was checked exactly or reproduced in the verifier.

1. **Tensor stabilization at 4, 4, 2, 1.** It is exact for $d\le300$, with LP-exact cone membership. It agrees with `29a4dc8` and adds exact thresholds to B392. *P1-14* *(private archive)* · *P1-15* *(private archive)*
2. **The monomial cone.** There are 59 subgroups, 159 inductions and 17 distinct vectors (58/158/16 for proper subgroups), and seven extreme generators. Adding $\chi_3^2$ and $\chi_{3'}^2$ covers every pure power of degree at least two, and both are needed. W18-6P1's witnesses and Astra's lie in both nine-test duals; only Astra's are also pointwise nonnegative. *P1-10* *(private archive)* · *P1-19* *(private archive)*
3. **$U_F\Rightarrow T_F$.** It uses $\vert A[l]\vert=\sum_{e\mid l}\varphi(e)c_e$ and padding to $(d+1)l$, the chain of `b29a276` step 3. *P1-45* *(private archive)*
4. **Statement ⇔ $U_F\wedge M_F$.** It is VERIFIED; the sharper Statement ⇔ $U_F$ of `b29a276` follows from $\mathrm{rad}(D)\le X^{1/a}$. *P1-46* *(private archive)*
5. **Five-to-six domination.** Exponent 11 suffices; this is prior art #74. *P1-42* *(private archive)*
6. **Heilbronn and pole bounds.** $\sum n_\chi^2\le m^2$ holds on all 14,820 cyclic-cone vectors of the test box. $n_3=-k$ forces $m\ge4k$ and $n_4=-k$ forces $m\ge\lceil5k/2\rceil$, both sharp. The exact certificates are $\mathrm{reg}+4e_3=e_0+e_5+3v+4r$ and $2\,\mathrm{reg}+5e_4=2u+w+5r+5r'$. So $m\le2$ excludes every $A_5$ pole. *P1-28* *(private archive)* · *P1-29* *(private archive)*
7. **Weil normalization.** Both sides of (17) agree to $10^{-14}$ over $\mathbb Q$ with nonzero prime terms. *P1-33* *(private archive)*
8. **EffectiveSubspace ⇒ SkolemDecidable ∧ SkolemZeroSet.** $\mathrm{LHS}=H^{-(r+1)}$ at $n=0$, $R$ is the number of forms, the $T$-cutoff is linear and the annihilator list is finite. *P2-27* *(private archive)* · *P2-31* *(private archive)*
9. **`skolemPeriod`.** $\varphi(q)^2\ge q/2$ gives $q\le2d^2$; this is identical to `f34eafd` §1.2. *P2-32* *(private archive)*
10. **`f34eafd`.** R12 is VERIFIED (count parity, the $2\pi<7$ lemma, the $E$ normal form) and R11 is QUALIFIED (printed margins at top level). [f34eafd R11 and R12](../wave-17/astra_w17_41file_deep_reduction_web.md#L155-L156)
11. **Node cokernel.** $R/(\pi^m)$ has length $m$, and `nodeSum` records $m\log Np$; this agrees with `0d71842`, `b29a276` and B395. *P2-04* *(private archive)*
12. **Sharp Mordell ⇒ all-ε abc.** The intercept is $\exp(\mathrm{ack}(19,\max(3,n)+5))$; this rediscovers #90. *P2-13* *(private archive)*
13. **Artin ⇒ Dedekind.** The join–meet character is genuine with $m_1=0$ on every subgroup pair of $A_5$ and $S_4$; this is R6. *P1-25* *(private archive)*
14. **Counterexamples.** The tame tensor conductors (28) are exponential in $d$, and $(x^2-13)(x^2-17)(x^2-221)$ has a root in every completion but none in $\mathbb Q$. *P1-54* *(private archive)* · *P1-55* *(private archive)*
15. **Gluing index.** $P_n$ is an orthogonal projector of trace and norm 1 whose image lattice has index $1+n^2$. *P2-40* *(private archive)*

## 8. Verifier stages

[computed] Stage budgets are SIGALRM limits; the timings are from the run that generated this report.

| Stage | Budget (s) | Measured (s) | Checks | Code |
|---|---:|---:|---|---|
| `custody` | 30 | 0.29 | SHA-256 of the 11 inputs; six commits are ancestors of the pin with unchanged blobs; mirrors; drift; non-blank claim-range edges | [L446–L481](../checks/opus_audit_w18_6p1_and_6p2_check.py#L446-L481) |
| `archive` | 15 | 0.0 | 41 Lean files and one directory read in memory; 67 line anchors; no Axiom D declaration | [L558–L576](../checks/opus_audit_w18_6p1_and_6p2_check.py#L558-L576) |
| `a5` | 120 | 0.94 | character table; tensor products; closed forms for d ≤ 300; Sym^d; 59 subgroups and 159 inductions; facets; thresholds; witnesses; Heilbronn with LP certificates; (16); conductors; (28) | [L812–L1106](../checks/opus_audit_w18_6p1_and_6p2_check.py#L812-L1106) |
| `analytic` | 120 | 2.14 | 2(1+cos t)^2; eta and zeta on (0,1); Weil formula (17) over Q against zeta zeros; Plancherel; H_phi; finite Gram countermodel; D_m series | [L1134–L1203](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1134-L1203) |
| `classfields` | 120 | 0.09 | five-to-six domination; tower shift; Hom identity; padding; a-full counts; radical sum; tau_d sums; Minkowski; different bound; index lifting; (25) count | [L1213–L1331](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1213-L1331) |
| `local_global` | 30 | 0.0 | (29) residues for all odd p < 10^4 and the places 2, 13, 17 | [L1335–L1349](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1335-L1349) |
| `bmy_frames` | 120 | 0.21 | Jacobian and cokernel length; Gauss norm; pole boundary; det versus evaluation; L^2+2cd; product formula; mass scaling; eta_A; Frames identity on four places; coefficient loss; blowup; h_E; Sharp Mordell specialization; Vojta local heights; Ridout; Q(sqrt 2) frame | [L1371–L1546](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1371-L1546) |
| `subspace_skolem` | 120 | 0.35 | unit-equation and one-place frames; support weight; height growth; log(k+1) ≤ sqrt k; Mahler bound; phi(q)^2 ≥ q/2; one-sided returns; count parity; f34eafd margins | [L1550–L1690](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1550-L1690) |
| `spectral` | 180 | 0.58 | P_n; isotypic projectors on 12 cosets; Hilbert-Schmidt identities; Q(i) at 3; Frobenius lifts; cyclic Euler factors; join-meet characters on A_5 and S_4 | [L1738–L1832](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1738-L1832) |
| `fourterm` | 15 | 0.0 | H_0 composition; {-1,0,1}^4 collisions; Ackermann comparisons | [L1844–L1863](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1844-L1863) |
| `ledger` | 5 | 0.0 | 117 claims, verdict tallies, Gate C names in STRENGTH_LEDGER.md | [L1867–L1885](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1867-L1885) |
| `deliverables` | 15 | 0.01 | privacy scan of verifier, report and entry; the report quotes the SHA-256, counts and every row; the entry cites both files | [L1903–L1931](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1903-L1931) |

## 9. Reproduction

[read] From the repository root:

```
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p1_and_6p2_check.py
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p1_and_6p2_check.py --selftest
```

The verifier writes nothing unless `--json` or `--checkpoint` is given. With `--checkpoint FILE` it resumes completed stages while the inputs and the verifier are unchanged. The `deliverables` stage reads this report and the wiki entry once they exist. [driver](../checks/opus_audit_w18_6p1_and_6p2_check.py#L1962-L1988) · [selftest](../checks/opus_audit_w18_6p1_and_6p2_check.py#L2067-L2107)
