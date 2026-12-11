# Fable audit · Wave 15R P0 flagship (`W15R-6P1` Lane D · `W15R-6P2` Lane C)

**Auditor.** Fable 5.2 (max), cross-family review sub-agent, 11 December 2026. **Scope.** The two GPT-6 Pro P0 responses *W15R-6P1* *(private archive)* (Lane D, positivity and the wild $7/8$) and *W15R-6P2* *(private archive)* (Lane C, class conservation and a global Stepanov escape), audited against the unmodified 41-file archive, the [preflight](w15r_6pro_preflight_astra.md#L5-L19), the [Standing Calibration Atlas](../../calibration/ATLAS.md#L9-L27) and the committed corpus. **Custody.** Both responses, both prompts, the TAR and the preflight match their pinned sizes and SHA-256 (§1). The responses and the TAR are not under version control, so their custody rests on those digests alone. The two certificate archives that the responses name are not in the repository, so their contents and run counts are unaudited. **Pin.** `8fc0467`. HEAD at freeze is `4f3dced`, nineteen commits later. The prompts, the preflight and the 41 archive files are byte-identical to the tree of the pin; the Atlas and its checker were refreshed in place afterwards and are screened in their current form (§1). **Verifier.** [`fable_audit_w15r_6p1_6p2_check.py`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1-L23): 15 stages, each under `signal.alarm(15)`; the fresh run, the `--resume` replay and `--self-test` (59 controls, 50 of them mutations) all exit 0 (§8).

## Bottom line

- **Both responses are arithmetically sound.** Every statement that can be recomputed reproduces exactly, and I found no false statement among those marked PROVED or COMPUTED. Of 43 claim rows, 32 are PROVED, 2 are confirmed refutations, 6 are QUALIFY and 3 are OPEN. The qualifications concern scope, novelty and interpretation, and several of them correct how later documents quote these responses.
- **One new theorem, in 6P1.** For smooth families and for semistable families with integral fibres, the archive's simultaneous radius witnesses exist over one finite étale splitting cover, with $\sum\log\rho=-\deg\psi_x$. With Milnor–Wood this gives the function-field disc inequality with slope 1 and $G=0$, and the normalized slack is exactly 2. It fills, in those classes, the arm that W15R-01 left OPEN. The inequality itself is the corpus benchmark MW1; the witness construction is what is new. The nodal sign step rests on two cited results. I read both at their sources, and each states what the response uses (§2.2). The restriction to integral fibres is a limit of the proof and not of the statement: when the components of a fibre form a tree, a twist by fibre components gives the same witnesses (§2.3, an auditor's sketch).
- **One new remark, also in 6P1, that Wave 16 already builds on.** $I_1^{\otimes8}\ne I_8$ at slope $7/8$: no ordinary integral line has the lattices $I_m$ as its tensor powers. It is a one-line corollary of the supplied threshold $\lceil m\alpha\rceil$, and it is correct. The tree of the pin does not contain it. The Atlas refresh, the Wave 16 plan and Module #91 all took it from this response, so the Atlas literal is not prior art for it. A later probe reports that the jump disappears under the archive's quantifier over all fields (§2.6).
- **The rest of 6P1 is verified and not new.** The dyadic chart, the three endpoints and $8\omega^{\otimes4}$ are prompt controls, atlas SI-01/SI-04 and the Wave 12 three-pillar report. The forms-versus-disc refutation joins Module #82's genus-zero vacuity to Module #90's $h_{\rm diff}=\log c$. The constant ledger repeats the archive, Wave 6, W10-05 and two Lean modules.
- **The Class Conservation Theorem of 6P2 is the Wave 10 Test C identity.** $G_N-C_N=-\kappa_N-\eta_N-\sigma_N$ is the boxed identity of Module #71 with its three deficits renamed. What 6P2 adds is the names of the two hypotheses and a counterexample to the unqualified statement.
- **That counterexample changes standing wording, and opens no escape.** "Net $\le0$ for every prime-additive carrier" (atlas SI-09) is false as written and true under quotient factorization and target normalization. Audit B's "08 closes SI-09" and "there is no additive counterexample" hold only inside that class. The counterexample's mixed readout is not a sound gain: the section is nonzero although the margin is positive.
- **The Frobenius-free Weil bound holds for every $r$, and nothing replaced Frobenius.** The proof is the classical Jacobi-sum norm computation and uses no Frobenius input. It works because the Fermat cubic is diagonal: each character eigenspace has rank one, where $\lvert J\rvert^2=Q$ is a duality statement and needs no positivity. On the non-diagonal curve $y^2=x^3+x+1$ the same off-diagonal sum is $2,-24,956$ over $\mathbb F_7,\mathbb F_{49},\mathbb F_{343}$. The control is no evidence for the characteristic-zero target. That target is already a quotient of two Hecke $L$-functions of the degree-12 field (corpus, Wave 1), and there duality locates no zero, even in rank one (§3.3).
- **$J_\pm$ is a relabelling.** $J_-=-J_+$ with $A=I$ shows only that a metric does not determine a pairing added to it. The arithmetic instance of that cut is the $5A/5B$ swap, and gate 2 of the Wave 16 plan should cite it.
- **Rivals.** Rival 2 on every scoreable row of both responses, with little information beyond the prompts' own controls. The one new theorem is rival-neutral by the prompt's rule. The exponent for $D(X)$ stays 1.
- **Atlas.** 19 candidates screened: 8 `NOT_YET_REFUTED`, 2 `CONDITIONAL_ON_LOWER_BOUND`, 8 `KILLED`, 1 `INVALID`. Every kill is a planted mutation or a statement the responses themselves refute. The screen passes the unsound mixed readout unless the candidate types itself `valuation_linear` (§5).
- **Lean.** Six candidate statements compile without `sorry` under the pinned Lean 4.34.1 toolkit, among them $\lvert J(\chi,\chi)\rvert^2=\#F$ for a cubic character of any finite field. One candidate, the affine count on $x^3+y^3=1$, is left open. This is an auditor's scratch compile, not a Gate-B certificate (§7).

## 1. Custody and drift

| Object | Bytes | SHA-256 | Status |
|---|---:|---|---|
| *6P1 response* *(private archive)* (689 lines) | 26,981 | `e01840ed702d04fe24e38719daa6dc98e5da256e571bdcd09aaca1f643169908` | matches the brief |
| *6P2 response* *(private archive)* (773 lines) | 26,089 | `84acd59ae0b3ddf211ea46468a1910373db6da3877103191b82a19c3a1d49aeb` | matches the brief |
| [6P1 prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md) | 10,833 | `7f680f45ef846db4799a4f1f6e8e720f39bdcc4dc9411a6380f68fba2247eada` | matches the brief and the [preflight](w15r_6pro_preflight_astra.md#L7-L11) |
| [6P2 prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md) | 11,222 | `d96191f35cf196ef3b40374c3ce43f6d8d59b2b205efd34d7e5757f0a3e35c07` | matches the brief and the preflight |
| *Original TAR* *(private archive)* | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | 41 members, byte-identical to the working archive |
| [Preflight](w15r_6pro_preflight_astra.md) | 13,068 | `aeb9a88e4c665b4744485684a730e434e461e543ceced3e0929b1a6ba11f5ca7` | unchanged since the pin |
| Python starters in the prompts | 1,168 and 1,756 | `e48d60c5981b81dbcdd388c6e5cf354e37db673fcb573cf0e5815cee088e6ff8`, `ce1155105abe3849266ef91ec9120692d431fb97159472a48c36f36bd7f54503` | match the [preflight](w15r_6pro_preflight_astra.md#L25-L28) |
| Atlas at the pin | 11,203 | `b732f93b96f928c1fc2fd92b0bfbb540a8e9eb25d8deb0fc2404d9119e805f99` | superseded by `d5eb131` |
| [Atlas at HEAD](../../calibration/ATLAS.md) | 11,814 | `03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d` | used here |
| Atlas checker at the pin | 49,966 | `9179838c051f92d7264aaa76c7cf7ca1ce857faa9afefe6b73fe72aac454a4b9` | superseded by `d5eb131` |
| [Atlas checker at HEAD](../../tools/check_calibration_atlas.py) | 51,120 | `069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274` | used for every `--screen` |
| Certificate archives named by the responses | not present | `af2283616ff466ffe917ac55cd16d0b41aef64ad23561d7f5b63b0cf448fd517` (6P1), `32ca6d89aa874c8fbcbe861ce58bc60254649674deb5b879403df1c2acfcedcd` (6P2), as quoted | **unaudited** |

The custody stage recomputes every row and compares the 41 TAR members with the working archive ([`PINNED`](../checks/fable_audit_w15r_6p1_6p2_check.py#L64-L75), [`st_custody`](../checks/fable_audit_w15r_6p1_6p2_check.py#L130-L176)). The archive stage resolves the 26 archive line ranges that the prompts and the responses cite, with 81 literal needles, and finds the 17 citation strings that the two responses print ([`st_archive`](../checks/fable_audit_w15r_6p1_6p2_check.py#L247-L264)). The certificate digests are only quoted by the responses ([`CERT_QUOTED`](../checks/fable_audit_w15r_6p1_6p2_check.py#L85-L88)). Statements that rest on those archives alone, such as "1,547 primitive pairs", "12 false controls" and the replay counts at *6P2 L767* *(private archive)*, carry no weight here. The responses' file attachments and three external reference links are not reproduced in this report.

**What the pin covers.** The two responses, the TAR and the parallel-room responses cited below are local files that are not under version control, at the pin or at HEAD. Their custody is the SHA-256 in this table and, for the parallel rooms, the custody tables of [Audit A](opus_audit_w15r_01_05_p0_reset.md#L209-L209) and [Audit B](opus_audit_w15r_06_10_p0_reset.md#L154-L154). The prompts, the preflight and the 41 archive files are byte-identical to the tree of `8fc0467`, and the pin-time receipts of the Atlas and its checker reproduce from that tree ([`st_pin`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1691-L1736)).

**Drift.** Nineteen commits separate the pin from HEAD `4f3dced433763ef966e241d8f0c69e30bcf6f8d9`. Among the standing inputs they change `PLAN.md`, `STATUS.md`, the Atlas and its checker. The other changes are wiki pages and ledgers, moved inbox entries, the timestamp index, the export tool and new files. None touches a prompt, the preflight or the archive. Seven additions matter for novelty and are treated as post-pin throughout: the Wave 16 Lane A Lean module (`4f43998`, Module #91, [pending Gate-B #31](../../STATUS.md#L3-L3)), the Atlas refresh (`d5eb131`), Audit A (`2ad7dc8`), Audit B (`7e02f1e`), Carbon Attack #1 (`6b532b5`), the Opus Wave 16 probe (`b548ef6`), which measures the graded jump of §2.6, and the Opus audit of W16-6P2 and Carbon Attack #1 (`9a206ef`), which states the reduction of §3.3. The Opus audit of W16-6P1 (`4f3dced`) extends the dyadic slope $7/8$ to every curve of type III with $v_2(\Delta)=6$; it concerns a later response and does not change the novelty findings here. The [Wave 16 plan v3.1](../wave-16/w16_foundational_attack_plan.md#L16-L22) already builds on both audited responses and marks them as under this audit; §7 lists what should change there. Several post-pin documents took statements from the two responses, so a statement found in them is not prior art. §4 separates the two cases against the tree of the pin.

## 2. W15R-6P1 (Lane D): claim by claim

| ID | Claim (response lines) | Verdict | Evidence and notes |
|---|---|---|---|
| P1-01 | Arithmetic target (1), sign, quantifier order, $[E:F]\,d_FH=[E:\mathbb Q]H$ (*L1-L22* *(private archive)*, *L28-L45* *(private archive)*) | **PROVED** | The reading is correct: one field, one expansion and one scale $\mu\in E$ per place serve all orders $2g,\dots,4g$, and the witness may depend on the order ([`IsDivisorDisc`](../../statements_only/statements_only/SharpMordellConjecture.lean#L178-L181), [`DivisorHeightLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L188-L193), [`Pair.DiscLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642)). The line clause applies only to genus zero, because `IsPolynomial` requires the function field to be $F(u)$ ([L349](../../statements_only/statements_only/SharpMordellConjecture.lean#L349-L350)). |
| P1-02 | TAR digest and certificate archive (*L24-L26* *(private archive)*, *L44-L45* *(private archive)*) | **QUALIFY** | The TAR digest reproduces. The certificate archive is not in the repository (§1). |
| P1-03 | Class 1: genus zero, $\deg\Delta\le3$, nonsplit divisors and every splitting field (*L188-L212* *(private archive)*) | **PROVED** | Mason–Stothers with logarithmic Riemann–Hurwitz; 17 cases, 12 moving lines ([`ff_mason_stothers`](../checks/fable_audit_w15r_6p1_6p2_check.py#L294-L310)). Nonsplit replay on $u^3-3u-t$: $S=\{2,-2,\infty\}$, $S_3$ cover of degree 6 unramified outside $S$, $\deg\lambda=2$, normalized height $1/3\le1=c_B(P)-2$ ([`ff_nonsplit_cubic`](../checks/fable_audit_w15r_6p1_6p2_check.py#L313-L341)). Elementary; extends the split case of W15R-01. |
| P1-04 | Classes 2 and 3: actual witnesses over one finite étale cover and $\sum\log\rho_{b'}=-\deg\psi_{x,B'}$ (*L65-L74* *(private archive)*, *L91-L141* *(private archive)*) | **PROVED** | Paper proof audited line by line (§2.1); no height inequality is used. Explicit genus-2 family checked by machine ([`ff_genus2_witness`](../checks/fable_audit_w15r_6p1_6p2_check.py#L393-L447)). **New**: W15R-01 left this arm *OPEN* *(private archive)*. |
| P1-05 | Inequality (3) for smooth families: $\lvert x^2\rvert\le2q-2$, and $0$ for $q\le1$; genus one (*L151-L158* *(private archive)*, *L184* *(private archive)*) | **PROVED** | Classical Milnor–Wood. The construction is Proposition 2.2 of the note by Hamenstädt that the response cites, read at the source (§2.2). Isotriviality handles a base of genus at most one. Sharp on the diagonal of $C\times C$. Not new: [MW1](../wave-06/josebrox_repo_recheck_astra.md#L105-L105). |
| P1-06 | Inequality (3) for integral nodal fibres via (7) and (8) (*L160-L182* *(private archive)*) | **PROVED** | Paper proof, traced step by step (§2.2). Both cited inputs were read at their sources and state what is used: (8) is Proposition 3.2 of Ghys, with the fixed-point framing of the boundary, and the metric convergence follows from the expansion theorem of Obitsu–Wolpert, whose remainder is in the $C^1$ norm. The identification (7) is the response's own five-step argument; I filled in its steps and found no gap. Not machine-checked. The inequality is MW1 and is not new. |
| P1-07 | Normalization (4) and "slope 1, $G(s)=0$ within these classes" (*L84-L89* *(private archive)*, *L288* *(private archive)*) | **PROVED** | $[E:\mathbb C(t)]\,c_B(P)-[B':B]\cdot(2q-2+\#S)=2\,[E:\mathbb C(t)]$, so the slack is exactly 2 ([`ff_normalisation`](../checks/fable_audit_w15r_6p1_6p2_check.py#L278-L291)). The response states that no uniform $G$ follows for arbitrary pairs. |
| P1-08 | Curvature normalization on $\mathbb P^1\setminus\{0,1,\infty\}$ (*L214-L233* *(private archive)*) | **PROVED** | $\deg\Omega^1(\log)=1$; same coefficient as (9). |
| P1-09 | Diagonal and constant sections; the line $(\infty;0,1,t^m)$ (*L235-L264* *(private archive)*) | **PROVED** | $x^2=2-2g$, $\deg\psi=2g-2$; $h=m$, $\#S=m+2$, equality in (9) for $m=1,\dots,12$. Tests requested by the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L24-L24). |
| P1-10 | Base change (10), intrinsic bad set (11), sextic twist (*L266-L288* *(private archive)*) | **PROVED** | Identity and three covers replayed ([`ff_base_change`](../checks/fable_audit_w15r_6p1_6p2_check.py#L344-L360)). The identity is supplied by the prompt. |
| P1-11 | What prevents removing the hypotheses (*L290-L304* *(private archive)*) | **OPEN** (agreed) | The vanishing does fail on reducible fibres, and the response is right that this refutes no finer theorem. A finer theorem holds when the components of the fibre form a tree: a twist by fibre components gives the witnesses for every $k\ge2g$ (§2.3, an auditor's sketch). Fibres with a cycle through several components, and the sign step when the section meets a rational bridge, stay OPEN. |
| P1-12 | Stable descent (12) refuted; endpoint table; $2^3\omega^{\otimes4}$ (*L306-L345* *(private archive)*) | **REFUTED** (confirmed) | $\tfrac12+\tfrac3{12}=\tfrac34\ne\tfrac78$ on $y^2=x^3-x$; $\lceil4\cdot\tfrac34\rceil=3<5=\lceil4\cdot\tfrac54\rceil$ on $y^2=x^3-2x$ ([`dy_lattice`](../checks/fable_audit_w15r_6p1_6p2_check.py#L513-L533)). Not new: the table and the Swan prediction are in the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L28-L36); the $8\omega^{\otimes4}$ witness against one unit ball for both fields is in the [Wave 12 three-pillar report](../wave-12/astra_w12_three_pillar_common_object.md#L85-L85) and atlas [SI-04(b)](../../calibration/ATLAS.md#L23-L23). |
| P1-13 | Dyadic chart, $H(s,0)=-5$, $\nu(2)=8$, $\nu(\delta f/f)\ge7$ (*L347-L398* *(private archive)*) | **PROVED** | Identity, degree 11 in $z$, valuations $9,10,12$ and $8,9,7$ replayed ([`dy_chart`](../checks/fable_audit_w15r_6p1_6p2_check.py#L455-L476), [`dy_derivation`](../checks/fable_audit_w15r_6p1_6p2_check.py#L479-L510)). Not new: the chart is supplied by the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L36-L36) and certified in [Gate-B #26](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L100-L100). The matching upper bound is not re-proved, as the response says. |
| P1-14 | Triadic chart, $\nu(\delta z/z)=\tfrac14$ (*L400-L409* *(private archive)*) | **PROVED** | Supplied control. |
| P1-15 | $I_1^{\otimes8}\ne I_8$; graded lattice; $q(F,K)=q(F,E)+q(E,K)$ (*L411-L427* *(private archive)*) | **PROVED** | $8\lceil\tfrac78\rceil=8>7=\lceil8\cdot\tfrac78\rceil$ ([`dy_lattice`](../checks/fable_audit_w15r_6p1_6p2_check.py#L513-L533)). **New as a statement**, and elementary: a corollary of the threshold supplied by the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L28-L28). The Atlas literal and the Lean theorem [`wild_strict_ideal_power`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L523-L527) are later than the pin and descend from this response (§2.6). The additivity of $q$ is a telescoping difference. |
| P1-16 | `FormsLe(0)` implies `DiscLe(0)` refuted at $\infty$ on $\mathbb P^1$ (*L429-L449* *(private archive)*) | **REFUTED** (confirmed) | Correct, by genus-zero vacuity only (§2.5). Top exponents $-2,-4,-6,-8$ for $m=1,\dots,4$ ([`fo_vacuity`](../checks/fable_audit_w15r_6p1_6p2_check.py#L569-L586)); height $\log 9$ ([`fo_marked_line`](../checks/fable_audit_w15r_6p1_6p2_check.py#L589-L606)). Both halves were in the corpus at the pin. |
| P1-17 | (13): bad set, conductor and $h_{\rm diff}=\log c$ for primitive $a+b=c$ (*L451-L465* *(private archive)*) | **PROVED** | 1,965 primitive pairs with $c\le80$. Not new: [Module #90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L9-L9). |
| P1-18 | (14) and the arithmetic sign lemma (*L467-L484* *(private archive)*) | **OPEN** (agreed) | The conditional statement is correct. No premise equivalent to abc is used. |
| P1-19 | $J_\pm$: nonidentifiability; metric-only signed readout refuted (*L486-L510* *(private archive)*) | **QUALIFY** | The algebra is right ([`fo_signed_readout`](../checks/fable_audit_w15r_6p1_6p2_check.py#L609-L622)). It is a relabelling with no arithmetic content (§2.4). |
| P1-20 | Constant table; ranks 16, 19 are not depths 22–24; $U^2$ (*L512-L548* *(private archive)*) | **PROVED** | Replayed ([`co_jump`](../checks/fable_audit_w15r_6p1_6p2_check.py#L633-L655), [`co_factorial`](../checks/fable_audit_w15r_6p1_6p2_check.py#L658-L667)). Not new: `ack m (s+5) ≤ nestedBound r s` is kernel-checked for every $m\le21$ and every depth ([Lean](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L123-L129)). |
| P1-21 | $36m+42$ from `sizeRoot`; $\delta=1/(36m+41)$; multiplier $\le41/6$ (*L550-L593* *(private archive)*) | **PROVED** | 33 cases ([`co_szpiro`](../checks/fable_audit_w15r_6p1_6p2_check.py#L670-L687)). Not new: the archive defines [`szpiroIndex`](../../statements_only/statements_only/SzpiroConjecture.lean#L79-L87); the algebra is in [Wave 6](../wave-06/alpoge_post_reread_carbon.md#L203-L205) and in [Lean](../lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean#L33-L49). |
| P1-22 | $T_6(1000k^8+4)<\mathrm{constantZero}(k)<T_6(1000k^8+5)$ and the stages $3+1+2$ (*L595-L671* *(private archive)*) | **PROVED** | Unfolding and bounds replayed, exact for $t=2,3$ ([`co_constant_zero`](../checks/fable_audit_w15r_6p1_6p2_check.py#L690-L725)). Not new: supplied by the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L38-L38) and proved in [W10-05](../wave-10/fable_audit_w10_05_06.md#L144-L146). |

### 2.1 The witness theorem (P1-04)

**What the archive asks.** `IsDivisorDisc` fixes, at each place, one embedding $\iota$ of the function ring and one scale $\mu\in E$. It requires $\iota$ to preserve orders and to multiply leading coefficients by $\mu^{\rm order}$. For every $k\in[2g,4g]$ it then asks for an $E$-linear combination of $\iota$-images with pole order $k$, leading coefficient 1, bounded Laurent coefficients and bounded values at every mark. `DivisorHeightLe` takes one field and one family of marks for all places and bounds $-\sum\log\lvert\mu_v\rvert$.

**Why the construction meets it.** Take $\iota$ to be the expansion in an algebraic parameter $z$ along the section over the local ring $O$ at $b'$. Only the first-order scale enters: if $z=aX+\dots$ in the prescribed expansion, then $\mu=a^{-1}\in E$ whatever the higher terms are. I checked this because a prescribed expansion such as $X=z/(1-z/t)$ has higher coefficients with poles at $t=0$; it still has $a=1$ and costs nothing. For $k\ge2g$ the group $H^1(\mathcal O((k-1)x))$ vanishes on every integral fibre, since $\deg\omega(-(k-1)x)=2g-1-k<0$. By cohomology and base change the leading-coefficient map $H^0(\mathcal C_O,\mathcal O(kx))\to\psi_x^{-k}$ is onto. A lift of $z^{-k}$ is monic of pole order $k$, has coefficients in $O$ and is regular off $x$, hence integral at every mark that extends to a section disjoint from $x$. Summing $\log\rho_{b'}=\operatorname{ord}_{b'}a$ over the divisor of the rational frame $dX$ gives $-\deg\psi_{x,B'}$.

**Hypotheses actually used.** Integral fibres (for the vanishing), $x$ in the smooth locus (for $z$), and marks that extend to disjoint sections over a finite étale cover (for one field with no new ramification). There is no circularity.

**Machine check.** On $y^2=x^5+c_4x+c_5$ over $\mathbb P^1_t$ with $c_4=t^8+t^3+2$, $c_5=(t^5+t+1)^2$ and the section at infinity, the discriminant $256c_4^5+3125c_5^4$ has 40 simple roots, so there are 40 irreducible one-nodal fibres and a smooth fibre at $t=\infty$. With $z=x^2/y$ the functions $x^2,y,x^3,xy,x^4$ are monic of pole orders $4,\dots,8$ with coefficients in $\mathbb Z[t]$ to order 21, in both charts. The frame change is $z'=tz$, so $\sum\log\rho=-1=-\deg\psi$, against the bound $2\cdot0-2+40=38$.

**Not covered and not claimed.** Genus zero with more than three marks, genus one with nodal fibres, reducible fibres and sections through nodes. The arithmetic statement (1) has archimedean places and a lattice at the original field; nothing here transfers to it, and the response says so (*L22* *(private archive)*).

### 2.2 The sign step (P1-05, P1-06)

**Smooth case.** The response takes the flat circle bundle of the vertical tangent line along the section and applies Milnor–Wood. This is Proposition 2.2 of the note it cites (Hamenstädt, *Signatures of surface bundles and Milnor Wood inequalities*, §2): $\lvert[f(B)]^2\rvert\le\lvert\chi(B)\rvert$ for a section $f$ of a surface bundle whose fibre and base have genus at least 2. I read the statement and its proof at the source. Over a base of genus at most one the family is isotrivial and the section becomes constant on a finite étale cover, so $x^2=0$.

**Nodal case.** Two statements are needed. The fixed-point framing of the boundary holonomy must agree with the algebraic extension of $\psi_x^{-1}$ across each puncture, which is (7). A Milnor–Wood inequality must hold relative to that framing, which is (8).

- **Inequality (8)** is Proposition 3.2 of Ghys, *Classe d'Euler et minimal exceptionnel* (Topology 26, 1987, p. 97), read at the source. Let $S$ be a compact oriented surface with boundary, with a representation of $\pi_1(S)$ in the orientation-preserving homeomorphisms of the circle such that every boundary class has a fixed point. Then the Euler number relative to the section given by the fixed points is at most $\lvert\chi(S)\rvert$ in absolute value. This is the hypothesis and the framing that the response uses.
- **Identification (7)** is the response's own argument, in five steps. I filled them in and found no gap. The local monodromy is a multitwist supported in the plumbing collars, and the section stays outside the collars. The monodromy therefore fixes a based loop $\alpha$ through $x$ that avoids the collars, and with it the attracting endpoint of $\alpha$ on the Nielsen circle. That endpoint is a horizontal section over the punctured disc. The fibre minus its nodes is hyperbolic, with Euler characteristic $2-2g<0$, and $\alpha$ can be chosen non-peripheral there, so its limiting holonomy is hyperbolic. Convergence of the fibre metrics in $C^1$ on a compact set containing $\alpha$ makes the direction at $x$ towards the endpoint converge. The horizontal section then extends over the puncture continuously and without zeros. It has winding number zero against the algebraic frame, and the relative Euler number equals $c_1(\psi_x^{-1})[B]=-\deg\psi_x$.
- **The analytic input** is the theorem in the introduction of Obitsu–Wolpert, *Grafting hyperbolic metrics and Eisenstein series*, the paper the response cites, read at the source. The hyperbolic metric of the plumbed surface is the grafted metric times $1+O((\log\lvert t\rvert)^{-2})$. The remainder is measured in the intrinsic $C^1$ norm, with a bound that depends only on the cutoff function and on the injectivity radius away from the cusps. Away from the collars the grafted metric is the metric of the limit surface, so this gives the convergence used above.

**Status.** Both literature inputs are confirmed, and the nodal inequality is proved on paper for the stated class. It is not a new inequality: it is the corpus benchmark MW1, stated there for stable pointed families. Three tests agree with it. It is sharp on the diagonal ($\deg\psi=2g-2=2q-2$). Its genus-zero analogue is sharp on the moving line ($h=m=2\cdot0-2+(m+2)$). The explicit family of §2.1 satisfies it with room.

### 2.3 Beyond integral fibres (P1-11)

The response makes three statements. On a fibre $C_1\cup C_2$ of compact type with $x\in C_1$ and $g(C_2)>0$, the group $H^1(\mathcal O(kx))$ contains $H^1(\mathcal O_{C_2})$, so the vanishing used in the proof fails. This "does not refute a finer jet-surjectivity theorem". General stable degenerations are OPEN. All three are accurate, and I agree with OPEN. The sketch below narrows it. It is mine, derived by hand and not checked by machine.

**Two components.** Write $F=C_1\cup C_2$ for the fibre of a regular model and $p$ for its node. The sheaf $M=\mathcal O((k-1)x-aC_2)$ has degree $k-1-a$ on $C_1$ and $a$ on $C_2$. The sequence $0\to M|_{C_2}(-p)\to M|_F\to M|_{C_1}\to0$ gives $H^1(M|_F)=0$ as soon as $a-1\ge2g(C_2)-1$ and $k-1-a\ge2g(C_1)-1$. With $a=2g(C_2)$ both hold for every $k\ge2g$. Cohomology and base change then makes $H^0(\mathcal O(kx-aC_2))\to\psi_x^{-k}$ onto. Since $a\ge0$ and $C_2$ does not meet $x$, a lift of the generator is a section of $\mathcal O(kx)$ with leading coefficient 1. It is regular off $x$ and integral at every mark disjoint from $x$. The witnesses therefore exist with the same scale, although the vanishing that the response used fails.

**Trees.** Root the dual tree at the component through $x$. For a non-root component $C_i$ let $D_i$ be the sum of $C_i$ and its descendants. Then $\mathcal O(-D_i)$ has degree $+1$ on $C_i$, degree $-1$ on the parent of $C_i$ and degree 0 elsewhere. Take the effective twist $\sum_ia_iD_i$ with $a_i=\sum_{C_j\le D_i}2g(C_j)$. It puts degree $2g(C_i)$ on every non-root component and leaves $k-1-2\sum_ig(C_i)$ on the root, the sum being over the non-root components. Adding the components one at a time gives $H^1=0$ for every $k\ge2g$, and the twist does not meet $x$. So identity (2) extends, on the regular model and for the same orders, to every fibre whose components form a tree.

**What stays open.**

- **Cycles through several components.** The twists then reach only a sublattice of the multidegrees. I checked two small cases by hand: two components meeting twice, and a triangle with the section on a rational bridge. A suitable twist exists in both for every $k\ge2g$. I have no general proof.
- **The sign step on these models.** The argument of §2.2 uses only the component through $x$, and it applies when that component minus its nodes is hyperbolic. It does not apply as written when $x$ lies on a rational bridge. MW1 states the inequality for all stable pointed families; I did not audit its source.
- **The cases the response also leaves out.** Genus zero with more than three marks, and genus one with nodal fibres.

A machine check of the tree case on an explicit genus-2 degeneration is a Wave 16 follow-up (§7).

### 2.4 $J_\pm$ (P1-19)

The stated algebra is correct. Since $J_-=-J_+$, equal determinants, equal $J^{\mathsf T}J$ and equal signature $(1,1)$ hold for every form of balanced signature in even rank, and the traces are opposite. With $A=I$ there is no Frobenius in the example. $J_+$ and $J_-$ are isometric over $\mathbb Z$, by $g=\begin{pmatrix}1&0\\-2&-1\end{pmatrix}$; they differ only relative to the fixed metric, that is under $O_2(\mathbb Z)$. The example therefore shows that a metric does not determine a pairing that was added to it. This is the cut the [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L7-L7) described, in its most formal instance, and it carries no arithmetic information. The arithmetic instance is in 6P2: every permutation character takes the same value on $5A$ and $5B$ while $\varepsilon$ changes sign (*L527-L537* *(private archive)*). [Gate 2](../wave-16/w16_foundational_attack_plan.md#L35-L35) of the Wave 16 plan and [`PLAN.md`](../../PLAN.md#L75-L75) cite $J_\pm$ as the counterexample; they should cite the $5A/5B$ swap. Carbon Attack #1 already pairs the two ([C-04](../wave-16/carbon_w16_bulk_coupling_5point_gate.md#L33-L33)).

### 2.5 Forms against discs (P1-16)

At infinity on $\mathbb P^1$ every element of the span has exponents at most $-2m$, so `IsPluriform` holds only for 0 and `FormsLe m A h` holds vacuously for every $h$. That is [Module #82](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L65-L65). The line $(\infty;0,1,1/9)$ has difference height $\log9$, which is Module #90. The refutation is correct and is a statement about genus zero. In positive genus pluriforms are holomorphic $m$-differentials and the comparison is untouched. After the pin the joint statement was kernel-checked as [`holomorphic_forms_do_not_imply_disc`](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L890-L897), with the same vacuity as its mechanism. [Item 4](../wave-16/w16_foundational_attack_plan.md#L20-L21) of the plan should say "in genus zero, by vacuity".

### 2.6 The graded jump (P1-15)

The response observes that $I_m=2^{\lceil7m/8\rceil}\mathbb Z_2\,\omega^{\otimes m}$ gives $I_1^{\otimes8}=2^8\ne2^7=I_8$, so no ordinary integral line has all the $I_m$ as its tensor powers, and it proposes a graded lattice or a real-weight metric with its unit balls. The arithmetic is immediate from the certified threshold and is correct for every non-integral slope.

Its status against the pin needs care, because the statement now appears in standing documents. The tree of `8fc0467` contains the threshold $\lceil7m/8\rceil$ (Gate-B #26), the fact that products of integral forms are integral ([Wave 11](../wave-11/fable_w11_full_hindsight_rereview.md#L189-L189)), and the Wave 12 result that the base-field and good-field lattices "cannot be tensor powers of a single pullback-reflecting unit ball" ([three-pillar report](../wave-12/astra_w12_three_pillar_common_object.md#L221-L221)). That result compares two fields. The single-field statement $I_1^{\otimes8}\ne I_8$ is not in the pin tree. I searched the tree, and the local response files of Waves 12 to 15R, for the formula in four spellings and for "tensor power", "graded", "multiplicative" and "rounding" near the lattice; the searches return the neighbouring statements above and not this one. The response is its first appearance. The Atlas refresh added "graded jump" to [SI-01](../../calibration/ATLAS.md#L13-L13) after the pin, the plan lists it as a structural advance ([B.2](../wave-16/w16_foundational_attack_plan.md#L26-L26)), and Module #91 proves it in Lean. All three follow the response, and the pin stage of the verifier confirms that the Atlas literal is absent from the pin tree ([`st_pin`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1691-L1736)).

The Opus Wave 16 probe (`b548ef6`, after the pin) measures the jump in the archive's own normalisation. Over $\mathbb Q$ the `FormsLe` thresholds satisfy $FH_8-8\,FH_1=\log2$ on this curve ([row B2](../wave-16/opus_w16_adelic_witness_defect_and_ectrl.md#L12-L12)). The probe reports that the jump disappears when the threshold is the supremum over all fields $E$, which is its reading of `HeightWith`: the stable slope $1/2$ then governs and the threshold is linear in $m$ ([row B3](../wave-16/opus_w16_adelic_witness_defect_and_ectrl.md#L13-L13)). I did not audit that probe.

So the remark is new, correct and elementary. It excludes one class of models (an ordinary line bundle with its tensor powers) and nothing more: it does not derive the slope and has no global content, as the response says (*L427* *(private archive)*). If the probe's reading holds, the jump is also invisible to the archive's height.

## 3. W15R-6P2 (Lane C): claim by claim

| ID | Claim (response lines) | Verdict | Evidence and notes |
|---|---|---|---|
| P2-01 | Class Conservation identity (1), limit (2), equality cases (*L16-L118* *(private archive)*) | **PROVED** | 60 random lattice maps, 44 with a kernel defect, 2 of rank zero ([`cl_index_conservation`](../checks/fable_audit_w15r_6p1_6p2_check.py#L809-L831)). **Not new**: it is the Test C identity of Wave 10 (§3.1). |
| P2-02 | Unnormalized form (3); the two hypotheses "quotient factorization" and "target determinant normalization" (*L120-L145* *(private archive)*) | **PROVED** | Same stage. Naming the hypotheses is the useful addition. |
| P2-03 | $[\wedge^kL:\wedge^kL_c]=[L:L_c]^{\binom{n-1}{k-1}}$ (*L147-L151* *(private archive)*) | **PROVED** | Sylvester–Franke, replayed in [`cl_corollaries`](../checks/fable_audit_w15r_6p1_6p2_check.py#L857-L895). |
| P2-04 | Counterexample (4): $S_N=\mathbb ZT^N$, $S_N^c=6^NS_N$, evaluation at $2,3$, limit $\log2$ (*L153-L229* *(private archive)*) | **QUALIFY** | Arithmetic confirmed for $N=1,\dots,30$ ([`cl_counterexample`](../checks/fable_audit_w15r_6p1_6p2_check.py#L834-L849)). It refutes only the unqualified statement; the readout is not a sound gain (§3.2). |
| P2-05 | $[L:L_c]=[K:K\cap L_c]\,[f(L):f(L_c)]$; $12=6\cdot2$ (*L233-L243* *(private archive)*) | **PROVED** | Supplied by the [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L15-L15). |
| P2-06 | $[\mathrm{Int}(\mathbb Z)_{<m}:\mathbb Z[T]_{<m}]=\prod_{j<m}j!$; $288$ at $m=5$; Legendre lengths (*L245-L268* *(private archive)*) | **PROVED** | Supplied by the [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L16-L16). |
| P2-07 | Tube ideal (5), lengths (6), $18=6+12$, factor $e$ under ramified pullback (*L270-L319* *(private archive)*) | **PROVED** | Colength supplied by the [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L17-L17); atlas [SI-06](../../calibration/ATLAS.md#L24-L24). Added control: $T^3-9T$ vanishes to order $3^4$ on all lifts over $\mathbb Z_3$ and is not in $(3,T)^4$, so the unramified extensions in (5) are necessary. |
| P2-08 | Count (7): $\#C(\mathbb F_Q)=Q+1+J+\overline J$ (*L321-L352* *(private archive)*) | **PROVED** | Counts 9, 63, 324 over $\mathbb F_7,\mathbb F_{49},\mathbb F_{343}$ by enumeration ([`weil_case`](../checks/fable_audit_w15r_6p1_6p2_check.py#L979-L1023)). |
| P2-09 | $\lvert J\rvert^2=Q$ by the two-variable substitution; bound (8) for every $r$; no Frobenius input (*L354-L398* *(private archive)*) | **PROVED** | The proof is valid in every $\mathbb F_Q$ with $Q\equiv1\pmod 3$ and uses only the multiplicative group and the substitution. Off-diagonal sum 2 and $J=-1-3\omega,\ 5-3\omega,\ -1+18\omega$ replayed. Classical; route supplied by the [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L25-L25); interpretation in §3.3. |
| P2-10 | Control at 7: $J=-1-3\omega$, nine points (*L400-L404* *(private archive)*) | **PROVED** | Supplied by the starter ([prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L76-L84)). |
| P2-11 | "The additional map" $\beta_Q$ and why it cannot be charged as independent primes (*L406-L414* *(private archive)*) | **QUALIFY** | $\beta_Q$ is convolution followed by evaluation; what it adds is character orthogonality on $\mathbb F_Q^\times\times\mathbb F_Q^\times$, not a positivity statement (§3.3). |
| P2-12 | Join–meet sequences, (9), (10); integral cokernel free (*L416-L465* *(private archive)*) | **PROVED** | The sum matrix is a bipartite incidence matrix; rank 23 with unit Smith factors in the test case ([`jm_cokernel`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1225-L1272)). Entireness is not claimed. |
| P2-13 | The $C_5$ test: $A^2=5I$, $W_s$, fixed lines, normaliser, $Q_G\cong3\oplus3'\oplus4^{\oplus4}\oplus5^{\oplus3}$ (*L467-L525* *(private archive)*) | **PROVED** | All replayed over $\mathbb Z[\sqrt5]$ ([`jm_hodge`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1150-L1172), [`jm_lines`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1175-L1222)). After the pin, Carbon Attack #1 enumerated all 3,481 subgroup pairs with its own code and lists the [same vector](../wave-16/carbon_w16_bulk_coupling_5point_gate.md#L96-L96) for this pair. |
| P2-14 | Outer swap: $\operatorname{tr}(P_HP_{H'})=\tfrac15$ in both constituents; permutation characters lose $\varepsilon$ (*L527-L537* *(private archive)*) | **PROVED** | Not new: every permutation character is blind to $5A$ against $5B$ ([W10-05](../wave-10/fable_audit_w10_05_06.md#L55-L55), at the pin). With P2-13 it answers the join–meet test that atlas [SI-05](../../calibration/ATLAS.md#L16-L16) lists as OPEN: the multiplicities of $3$ and $3'$ are equal in every join–meet cokernel. The parallel room W15R-10 ([Audit B](opus_audit_w15r_06_10_p0_reset.md#L8-L8)) and Carbon Attack #1 reached the same answer. |
| P2-15 | Interpolation (12), (13); Smith factors $(2,2,4)$; $9=4+5$; row transport (*L539-L610* *(private archive)*) | **PROVED** | Labels $(-,+,-)$ recomputed from the ordered Frobenius orbits ([`in_labels`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1370-L1381)); ranks, covolumes and Smith form for $m\le3$ ([`in_hermite`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1384-L1420)). Supplied: the labels ([prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L29-L29)) and the Hermite determinant $2^{m^2}$ (atlas [SI-06](../../calibration/ATLAS.md#L24-L24); [W13-P05](../wave-13/fable_audit_w13_p01_p06_swarm.md#L81-L81)). New: the factorization $E=RH_m$, the covolume and the signed projection. |
| P2-16 | Nonzero mixed terms $K=5\varepsilon\varepsilon'$, $\mathcal B_{5,7}(T,T^2)=-4$ (*L612-L633* *(private archive)*) | **QUALIFY** | Values confirmed ([`in_mixed`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1423-L1452)). $K$ is the rank-one tensor $\varepsilon\otimes\varepsilon$ and $\mathcal B$ is a product of two single-leg terms, so neither is a non-factorizable coupling (§3.4). |
| P2-17 | (14) $\lvert D\rvert^2=\Delta_X+B_X$; the substitution does not preserve prime pairs (*L635-L649* *(private archive)*) | **PROVED** | (14) is the expansion of a square. The failure of the transfer is correctly stated. |
| P2-18 | $\mathrm{CP}_\delta$ as the missing cross-prime lemma (*L651-L683* *(private archive)*) | **OPEN** (agreed) | It restates power-saving Chebotarev for all four nontrivial class functions and is stronger than the target (§3.5). |
| P2-19 | Failed substitute; inequality (15) (*L685-L718* *(private archive)*) | **PROVED** | (15) is the trivial bound; the saturating section $a_p=\varepsilon_p$ is correct. |
| P2-20 | Prime powers, the ramified prime, analytic distinction (*L720-L753* *(private archive)*) | **PROVED** | Factorization modulo 41959 and $v(h(-4302))=1$ replayed; already in the [corpus](../checks/carbon_audit_w11_p07_p12_check.py#L699-L703). |
| P2-21 | Final gate and certificate (*L755-L767* *(private archive)*) | **QUALIFY** | The five abandonments are justified. The certificate archive is unaudited (§1). |

### 3.1 The Class Conservation Theorem is Test C (P2-01)

The proof is the kernel–image exact sequence followed by multiplicativity of covolumes on the supported determinant line, and it is correct. The Wave 10 Test C note states, for $a=[L:L_c]$, $b=[K:K\cap L_c]$ and $D\mid d_c$, the boxed identity $\log D+\log V_0-H-C=-\log b-\log(d_c/D)-h-e$ with $h,e\ge0$ ([note](../wave-10/astra_w10_testc_rankloss.md#L36-L44)). Under $\kappa=\log b$, $\eta=\log(d_c/D)$ and $\sigma=h+e$ this is (1). It is kernel-checked in Module #71 as [`margin_identity`](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L96-L106) and [`carrier_index`, `carried_product`](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L136-L151), and was certified in [Gate-B #21](../wave-10/carbon_audit_astra_w10_testc_rankloss.md#L63-L63). The parallel room W15R-08 proved the same class theorem with $0\le g_p\le t_p$ *built into membership* *(private archive)*. The identity has no content beyond bookkeeping: the inequality $G_N\le C_N$ is the hypothesis $B_N\ge\beta_N$ together with $\kappa_N,\eta_N\ge0$. [Item 2](../wave-16/w16_foundational_attack_plan.md#L16-L16) of the plan should cite Module #71 for it.

### 3.2 The counterexample and SI-09 (P2-04)

The numbers are right: $F_N=N\log6$, the constrained generator is $(12^N,18^N)$, the mixed readout gives $G_N=2N\log6$, and $G_N-C_N=N\log2-\tfrac12\log(1+(4/9)^N)$. The readout takes the 2-adic valuation of one coordinate and the 3-adic valuation of the other. Such a gain does not bound the size of anything: $e^{G_N}=36^N$ exceeds the norm of the nonzero vector it was read from. A sound divisibility argument gives only $\lVert w\rVert\ge\max(4^N,9^N)$. Read at the level of the supported line, $\gcd(12^N,18^N)=6^N$ returns exactly the source cost. Charging both coordinates gives margin $-N\log6$. With the target lattice $6^{-N}\mathbb Zv_N$ the identity (1) gives exact conservation, as the response shows. So the example refutes the sentence "prime additivity alone forces margin $\le0$" and nothing more, and the response claims nothing more (*L229* *(private archive)*).

Two standing texts need this qualification. Atlas [SI-09](../../calibration/ATLAS.md#L26-L26) calls "Net $\le0$ for every prime-additive carrier" the OPEN Lane-C class theorem, and the checker still notes "the Lane C class theorem is OPEN" (§5). [Audit B](opus_audit_w15r_06_10_p0_reset.md#L10-L10) says W15R-08 "closes" it and that "there is [no additive counterexample](opus_audit_w15r_06_10_p0_reset.md#L64-L64)". Both are true inside the class defined by the two hypotheses of P2-02, and false for the unqualified sentence.

### 3.3 What replaced Frobenius (P2-09, P2-11)

Nothing did, and nothing had to. I audited the proof for a concealed Frobenius and found none. The count uses $\#\{y:y^3=a\}=1+\chi(a)+\overline\chi(a)$. The value $J(\chi,\overline\chi)=-1$ uses one substitution and $\chi(-1)=1$. The norm uses the bijection $(x,y)\mapsto(x/y,(1-x)/(1-y))$ of the off-diagonal onto $\{u,v\ne0,1,\ u\ne v\}$, after which the sum factors as $(\sum\chi)^2-\sum\chi^2=2$. Each $r$ is handled separately; the relation between different $r$ (Hasse–Davenport, which I confirmed numerically for $r\le3$) is never used.

The reason an elementary proof exists is structural. The group $\mu_3\times\mu_3$ splits $H^1$ of the Fermat cubic into two character eigenspaces of rank one. On a rank-one piece the eigenvalue is $-J$, its complex conjugate is the eigenvalue on the dual piece, and duality gives $J\overline J=Q$. That is the functional equation; no Hodge-index or Castelnuovo–Severi positivity is involved. Mathlib has the identity as `jacobiSum_mul_jacobiSum_inv`, and the norm statement compiles from it in fifteen lines (§7). On a curve without such a splitting the method has nothing to compute: for $y^2=x^3+x+1$ the quadratic character sums over $\mathbb F_7,\mathbb F_{49},\mathbb F_{343}$ are $-3,5,36$ and the off-diagonal sums are $2,-24,956$ ([`weil_contrast`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1026-L1044)). Audit B reached the matching conclusion for W15R-09: the carrier found there ["*is* Frobenius"](opus_audit_w15r_06_10_p0_reset.md#L73-L75).

This bears on [Strand A](../wave-16/w16_foundational_attack_plan.md#L48-L48) and on gate 4. On a piece of rank one over a finite field, duality alone fixes the absolute value of the single eigenvalue. That is why the control is elementary, and it is the only reason. The argument stops at the first piece of rank two, where duality pairs $\alpha$ with $Q/\alpha$ and bounds neither. The decisive finite-field control is therefore a non-diagonal curve, where a Frobenius-free argument must either supply positivity or fail.

The characteristic-zero target does not lack rank-one structure, and that does not help. $A_5$ has no subgroup of index 3 or 4, so $3$, $3'$ and $4$ are not induced from characters, while $5$ is induced from a cubic character of $A_4$. But $3\oplus3'$ is induced from the sign character of $D_5$, and the signed class function is $\chi_3-\chi_{3'}=\operatorname{Ind}_{C_5}\lambda-\operatorname{Ind}_{C_5}\lambda^2$ for a character $\lambda$ of order 5 ([`jm_monomial`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1275-L1326)). The corpus has recorded both since [Wave 1](../wave-01/front3_fable.md#L83-L83) and [Wave 3](../wave-03/fable_unified_breakthrough.md#L324-L324): $L(s,3)/L(s,3')$ is a quotient of two Hecke $L$-functions of the degree-12 field. After the pin, the Opus audit of W16-6P2 states the same identity as its [T-3](../wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L126), calls the wall ["open but abelian"](../wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md#L128-L128) and asks for a third check. The verifier here checks the character identity; it does not check the Euler factor at 41959. So the target is already a statement about rank-one objects. The method of the control still says nothing about it, because for a Hecke $L$-function the functional equation pairs the zeros and locates none of them. A Frobenius-free proof on a diagonal curve is no evidence for a mechanism in characteristic zero.

### 3.4 Join–meet, interpolation and the mixed terms (P2-12 to P2-17)

All explicit data reproduce: $A^2=5I$ and $A$ is $\sqrt5$ times the Hodge operator for the Gram matrix $I+\mathbf 1\mathbf 1^{\mathsf T}$; even permutations commute with $A$ and odd ones anticommute; the two fixed vectors lie in $W_s$, the second is the transport of the first by $(123)$, and the common normaliser is $\{1,(25)(34)\}$; $\operatorname{tr}(P_HP_{H'})=\tfrac15$; $\lVert\varepsilon\rVert^2=\tfrac25$. The join–meet cokernel has equal multiplicities of $3$ and $3'$, and this is forced: every permutation character $\pi$ has $\pi(5A)=\pi(5B)$, so $\langle\pi,\chi_3-\chi_{3'}\rangle=0$. In the interpolation, $\lvert\det H_m\rvert=2^{m^2}$ is the confluent Vandermonde formula and the covolume $2^{m^2+5m/2}$ follows from $R^{\mathsf T}R=\operatorname{diag}(4I,2I,4I)$.

The mixed terms are correct and do not meet gate 1. $K(g,h)=5\varepsilon(g)\varepsilon(h)$ is a product of one function of each leg, and (14) shows that $B_X$ is the cross term of $\lvert D(X)\rvert^2$. The plan already records that bounding $B_X$ ["is a quadratic reformulation"](../wave-16/w16_foundational_attack_plan.md#L27-L27) of the target. The response draws the same line: these calculations "do not establish a quantitative orthogonality identity" (*L633* *(private archive)*).

### 3.5 $\mathrm{CP}_\delta$ (P2-18)

For $f$ in the four-dimensional space $\mathscr C_0$ the off-diagonal form equals $\lvert\sum_{p\le X}\log p\,f(g_p)\rvert^2$ minus a diagonal of size $O(X\log X)$. So $\mathrm{CP}_\delta$ with $\delta\le\tfrac12$ is equivalent to $\sum_{p\le X}\chi(g_p)\log p\ll X^{1-\delta}(\log X)^A$ for each of the four nontrivial irreducible characters of $A_5$. That is a zero-free half-plane $\Re s>1-\delta$ for all four Artin $L$-functions, where the target needs only cancellation between $L(s,3)$ and $L(s,3')$. The response labels it "a sufficient stronger statement" and OPEN, which is accurate. It is a restatement of the analytic problem on a named space and not a new reduction.

## 4. Novelty delta against `8fc0467`

| Result | Status at the pin | Anchor |
|---|---|---|
| Positive-genus function-field witnesses and $\sum\log\rho=-\deg\psi_x$ (smooth and integral nodal) | **New** | the parallel room W15R-01 left it *OPEN* *(private archive)* |
| Genus-zero line bound for nonsplit $\Delta$ and every splitting field | **Extension** (elementary) | split case in W15R-01 |
| $\deg\psi_x\le2q-2+\#S$ | Known | [MW1](../wave-06/josebrox_repo_recheck_astra.md#L105-L105) |
| Dyadic chart, $7/8$, endpoint table | Supplied | [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L28-L36); [Gate-B #26](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L100-L100) |
| One unit ball cannot serve the base field and the good field; $8\omega^{\otimes4}$ | Known | [three-pillar report](../wave-12/astra_w12_three_pillar_common_object.md#L85-L85); atlas [SI-04](../../calibration/ATLAS.md#L23-L23) |
| $I_1^{\otimes8}\ne I_8$: the $I_m$ are not tensor powers of one integral line | **New as a statement** (elementary) | absent from the pin tree; adopted after the pin by atlas [SI-01](../../calibration/ATLAS.md#L13-L13), the [plan](../wave-16/w16_foundational_attack_plan.md#L26-L26) and [Module #91](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L523-L527) |
| `FormsLe` vacuity at infinity on $\mathbb P^1$; $h_{\rm diff}=\log c$ | Known | [#82](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L65-L65); [#90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L9-L9) |
| Their conjunction, `FormsLe(0)` does not imply `DiscLe(0)` | **New as a sentence**; Lean after the pin | [Module #91](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L880-L897) |
| $J_\pm$ | **New**, without arithmetic content | §2.4 |
| Ranks against depths; `nestedBound` dominates `ack` | Known | [Lean](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L123-L129) |
| $36m+42$, $\delta=1/(36m+41)$, multiplier $41/6$ | Known | [Wave 6](../wave-06/alpoge_post_reread_carbon.md#L203-L205); [Lean](../lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean#L33-L49) |
| $T_6$ sandwich for `constantZero` | Supplied and known | [prompt](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L38-L38); [W10-05](../wave-10/fable_audit_w10_05_06.md#L144-L146) |
| Class Conservation identity with three deficits | Known | [Test C](../wave-10/astra_w10_testc_rankloss.md#L36-L44); [Module #71](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L96-L106) |
| Two named hypotheses; mixed-readout counterexample | **New** | §3.2; the parallel room W15R-08 has the class condition *inside its definition* *(private archive)* |
| Indices 12 and 288, tube colength $d\binom{m+1}2$, $18=6+12$ | Supplied | [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L15-L17) |
| $\lvert J\rvert^2=Q$ and the Weil bound for every $\mathbb F_{7^r}$ | Classical; route supplied | [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L25-L25); Mathlib `jacobiSum_mul_jacobiSum_inv` |
| Permutation characters cannot see $\varepsilon$; equal multiplicities of $3$ and $3'$ | Known | [W10-05](../wave-10/fable_audit_w10_05_06.md#L55-L55); atlas [SI-05](../../calibration/ATLAS.md#L16-L16) |
| Explicit $A$, fixed lines, $Q_G$ of dimension 37 for $(C_5,C_5')$ | **New computation** | recomputed after the pin by [Carbon](../wave-16/carbon_w16_bulk_coupling_5point_gate.md#L96-L96) |
| Labels $-,+,-$ at $5,7,11$; discriminant $41959^2$ | Supplied | [prompt](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L29-L29) |
| Hermite determinant $2^{m^2}$ | Supplied and known | atlas [SI-06](../../calibration/ATLAS.md#L24-L24); [W13-P05](../wave-13/fable_audit_w13_p01_p06_swarm.md#L81-L81) |
| Actual-power evaluation $E=RH_m$, covolume $2^{m^2+5m/2}$, Smith $(2,2,4)$, $9=4+5$ | **New computation** | §3.4 |
| $K=5\varepsilon\varepsilon'$, $\mathcal B_{5,7}(T,T^2)=-4$ | **New**, factorizable | §3.4 |
| $\mathrm{CP}_\delta$ | Restatement; OPEN | §3.5 |
| Ramified prime $41959$: $D=I=C_3$, signed contribution 0 | Known | [W11 check](../checks/carbon_audit_w11_p07_p12_check.py#L699-L703) |

**Method.** "At the pin" means in the tree of commit `8fc0467`, read with git, and not in the working tree. The distinction matters here because the Atlas, the plan and Module #91 were written or refreshed after the pin with both audited responses in hand. The verifier holds 50 prior-art literals in six kinds ([`NOVELTY`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1595-L1651)). The novelty stage finds each literal in its file and checks the receipts of the two parallel-room responses ([`st_novelty`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1654-L1673)). The pin stage then checks each literal against the pin tree ([`st_pin`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1691-L1736)):

| Kind | Literals | In the pin tree |
|---|---:|---|
| committed corpus | 19 | yes |
| control supplied by an audited prompt | 11 | yes |
| Atlas text already present at the pin | 5 | yes |
| committed after the pin | 11 | no |
| Atlas text added by the refresh after the pin | 2 | no |
| parallel-room response, not under version control | 2 | no |

I compared each item marked new with the prompts' controls, the preflight, the two post-pin audits and the standing summaries, and searched the pin tree for its other names. Audit A [records](opus_audit_w15r_01_05_p0_reset.md#L11-L11) the same prior art for the parallel 5.6 Pro room.

## 5. Atlas `--screen` results

Each candidate is a 13-key JSON specification written into a `tempfile.TemporaryDirectory()` and screened with `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen <json>` ([`ATLAS_P1`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1478-L1498), [`ATLAS_P2`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1499-L1520), [`run_atlas`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1523-L1550)). Exit codes, verdicts and codes are the checker's own.

| Candidate | Encodes | Exit | Verdict | Code or note |
|---|---|---:|---|---|
| `p1-ff-disc-mw-declared` | gain $m(2q-2+\#S+2d)$ against cost $m\deg\psi$, with the Milnor–Wood bound declared | 0 | `NOT_YET_REFUTED` | conditional on the declared lower bounds for `nS`, `psi`, `q` |
| `p1-ff-disc-unconditional` | the same without the declaration | 0 | `CONDITIONAL_ON_LOWER_BOUND` | `UNPROVED_LOWER_BOUND_SMUGGLED` |
| `p1-dyadic-lattice-slopes` | slopes $7/8$, $5/4$, $1/4$ and zero gain on `8w4_Q` | 0 | `NOT_YET_REFUTED` | none |
| `p1-stable-plus-swan12-mutation` | slope $3/4$ on $y^2=x^3-x$ | 1 | `KILLED` | `WILD_SLOPE_MISMATCH`, certified $7/8$ |
| `p1-stable-descent-8w4-mutation` | positive gain on `8w4_Q` | 1 | `KILLED` | `FALSE_POSITIVE_ON_TRAP` |
| `p1-metric-only-invariant` | the invariant $\lvert ad-bc\rvert$ | 0 | `NOT_YET_REFUTED` | none |
| `p1-signed-trace-readout` | the readout $a+d$ | 1 | `KILLED` | `BASIS_DEPENDENT`, values 0, 1, 3 |
| `p1-forms-implies-disc` | gain 0 against cost $m\log9$ | 1 | `KILLED` | `CONSERVATION_COLLAPSE` |
| `p1-invalid-extra-key` | a 14th key | 2 | `INVALID` | `SpecError` |
| `p2-class-conservation` | $G=F+\beta-\kappa-\eta$ typed as a conservation claim | 0 | `NOT_YET_REFUTED` | conservation claims are not analysed |
| `p2-class-as-positivity` | the same typed as positivity | 1 | `KILLED` | `CONSERVATION_COLLAPSE`, gain minus cost is 0 |
| `p2-mixed-readout-vallinear` | $2m\log6$ against $m\log6+\tfrac12\log(4^m+9^m)$, typed `valuation_linear` | 1 | `KILLED` | `CONSERVATION_COLLAPSE` |
| `p2-mixed-readout-untyped` | the same, typed `none` | 0 | `NOT_YET_REFUTED` | none; **the unsound readout passes** |
| `p2-mixed-readout-nonlinear` | the same, typed `nonlinear` | 0 | `NOT_YET_REFUTED` | note "the Lane C class theorem is OPEN" |
| `p2-mixed-readout-fully-charged` | both coordinates charged: cost $m\log12+m\log18$ | 1 | `KILLED` | `CONSERVATION_COLLAPSE`, leading coefficient $-\log6$ |
| `p2-signed-tube-linear-gain` | gain $mh$ against the tube cost $s\binom{m+1}2$ | 1 | `KILLED` | `CONSERVATION_COLLAPSE`, leading coefficient $-s/2$ |
| `p2-cp-delta-unconditional` | gain $\delta m$ with no bound on $\delta$ | 0 | `CONDITIONAL_ON_LOWER_BOUND` | `UNPROVED_LOWER_BOUND_SMUGGLED` |
| `p2-cp-delta-declared` | the same with $\delta>0$ declared | 0 | `NOT_YET_REFUTED` | conditional on the declared lower bound for `delta` |
| `p2-jacobi-frobenius-free` | exploration with all five trap gains 0 | 0 | `NOT_YET_REFUTED` | none |

**Reading.** The surviving constructions are the function-field inequality (conditional on its sign theorem), the fieldwise lattice with its three slopes, the conservation identity and $\mathrm{CP}_\delta$ (conditional on $\delta>0$). The kills land on what the responses themselves refute. A survivor is not validated, as the Atlas [states](../../calibration/ATLAS.md#L5-L5).

**Three limits of the screen.** The mixed readout of §3.2 passes when typed `none` or `nonlinear`, because the checker compares gain and cost expressions and cannot tell that the gain is read from two different coordinates. The note on nonlinear carriers is stale after W15R-08 and 6P2. The Atlas has no vocabulary for the Jacobi control, so `p2-jacobi-frobenius-free` passes vacuously. §7 proposes the corresponding repairs.

## 6. Rival 1 against Rival 2

| Response | The prompt's cut | Verdict | Reason |
|---|---|---|---|
| 6P1 | A proof on the cotangent line alone, with a pair of indistinguishable metrized inputs and distinguishable signed traces, cuts the metric-only common construction; a forced signed readout cuts the need for separate analytic input; a slope bound alone leaves both alive ([L7](web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md#L7-L7)) | **RIVAL 2**, on the letter | The function-field proof uses $\psi_x$ alone. The finite structure is field-dependent ($7/8$ against $1/2$, $2^3\omega^{\otimes4}$) and graded ($I_1^{\otimes8}\ne I_8$). $J_\pm$ supplies the pair, formally. No signed readout is forced. The field-dependence is a prompt control, the graded jump is a corollary of the supplied threshold, and $J_\pm$ is a relabelling, so the row adds little information. The witness theorem is a slope bound and is rival-neutral by the prompt's rule. |
| 6P2 | Rival 1: an identifiable mixed term for two prime legs, compatible with restriction and nonzero on the signed quotient. Rival 2: the primewise class theorem survives and the square-root identity needs a pairing absent from the formalism; a transported mixed pairing giving sign and size would remove the separation ([L7](web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md#L7-L7)) | **RIVAL 2** | The class theorem survives inside its two hypotheses. The Jacobi identity needs the convolution pairing, which determinant bookkeeping does not contain. The transfer to characteristic zero fails at its first step. A mixed term exists, but it is $\varepsilon\otimes\varepsilon$, the cross term of $\lvert D\rvert^2$, so Rival 1 gets its letter and no content. The exponent stays 1. |

Neither response moves the balance beyond what the prompts' controls already implied. Rival 2 remains the working architecture; nothing here proves it, and the [plan](../wave-16/w16_foundational_attack_plan.md#L15-L15) says the same.

## 7. Wave 16 follow-ups

**P0.**

1. **Atlas wording.** Reword [SI-09](../../calibration/ATLAS.md#L26-L26) to "margin $\le0$ for every carrier whose gain factors through a quotient of the target lattice, with the target determinant normalized (Module #71, W15R-08, 6P2); false without those two hypotheses (6P2 mixed readout)". Replace the checker note on nonlinear carriers. Add the mixed readout $(12^N,18^N)$ as a trap whose gain must be 0. Record in [SI-05](../../calibration/ATLAS.md#L16-L16) that the join–meet cokernel test is done and blind to $\varepsilon$. Record in [SI-07](../../calibration/ATLAS.md#L25-L25) that both Frobenius-free calibrations (W15R-09 and 6P2) are on diagonal curves.
2. **Plan v3.1.** [Item 2](../wave-16/w16_foundational_attack_plan.md#L16-L16): cite Module #71 and state the two hypotheses. [Item 4](../wave-16/w16_foundational_attack_plan.md#L20-L21) and [gate 2](../wave-16/w16_foundational_attack_plan.md#L35-L35): anchor oriented data on the $5A/5B$ swap, and say "genus zero, by vacuity" for the forms refutation. [Item 5](../wave-16/w16_foundational_attack_plan.md#L22-L22): $36m+42$ is already kernel-checked and needs no further audit. [B.2](../wave-16/w16_foundational_attack_plan.md#L26-L26) is confirmed; its source is 6P1, not the Atlas. [Strand A](../wave-16/w16_foundational_attack_plan.md#L48-L48): the answer to "what replaced base Frobenius" is §3.3.
3. **The decisive finite-field control.** Ask for a Frobenius-free bound on a non-diagonal curve, for example $y^2=x^3+x+1$ over every $\mathbb F_{7^r}$, under the same exclusions. Either an argument appears that supplies positivity without Frobenius, or the method fails; both outcomes inform gate 4. The elementary identity is already known to fail there (§3.3).
4. **Function-field extension.** Check the component-twist statement of §2.3 by machine on an explicit genus-2 degeneration of compact type: compute the optimal radii at orders $4,\dots,8$ on the regular model and compare $\sum\log\rho$ with $-\deg\psi_x$. Then settle fibres with a cycle through several components, the section on a rational bridge, and genus zero with more than three marks. This decides whether slope 1 with $G=0$ survives reducible fibres.
5. **Gate-B #31.** When Module #91 is audited, record that `holomorphic_forms_do_not_imply_disc` is the genus-zero vacuity statement, so that it is not later quoted as a positive-genus result.

**P1: Lean 4.34.1 candidates.** The source below was compiled unchanged with the pinned toolkit (`tools/lean_4341_toolkit.py compile`, Mathlib only): exit 0, one warning, kernel replay exit 0, about 27 s. The stored-declaration audit reports the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for every theorem except `fermat_cubic_affine_count`, which depends on `sorryAx` by design. This is a scratch compile by the auditor. The file is not added to `attacks/lean_direct`, and nothing here is Gate-B certified.

| Candidate | Statement | State |
|---|---|---|
| `jacobiSum_cubic_normSq` | $\lvert J(\chi,\chi)\rvert^2=\#F$ for $\chi$ of order 3 on a finite field $F$ | compiles; from `jacobiSum_mul_jacobiSum_inv` and `MulChar.star_eq_inv` |
| `fermat_cubic_affine_count` | $\#\{x^3+y^3=1\}=\#F-2+J+\overline J$ | **open**; needs the cube-count lemma $\#\{y:y^3=a\}=1+\chi(a)+\chi^{-1}(a)$, absent from Mathlib |
| `fermat_cubic_weil_of_count` | the count formula implies $\lvert n-(\#F-2)\rvert\le2\sqrt{\#F}$ | compiles |
| `mixed_readout` | $v_2(12^N)=v_3(18^N)=2N$, $\ (12^N)^2+(18^N)^2<(2^{2N}3^{2N})^2$, $\ \gcd(12^N,18^N)=6^N$ | compiles |
| `class_conservation` | $\#T\cdot\#\ker\rho\cdot[K:K\cap S_c]=[S:S_c]\cdot[A:f(S)]$ for a readout $\rho$ of $A/f(S_c)$ | compiles; extends `carrier_index` of Module #71 |
| `dyadic_chart` | $2N^2-UD^2=2H-s^4z^8$ over every commutative ring, with $H$ explicit and $H(s,0)=-5$ | compiles by `ring` |
| `signed_readout` | $J_\pm$: determinants, traces, and $g^{\mathsf T}J_+g=J_-$ | compiles |

Two further candidates are stated but not compiled: the valuation bound $\nu(\delta f/f)\ge7$ on the actual chart of $y^2=x^3-x$ (the analytic half of P1-13, which Module #91 does not contain), and the positive-genus witness lemma of §2.1, which needs cohomology and base change for curves over a discrete valuation ring and is far from Mathlib.

<details>
<summary>Exact Lean source of the candidates (135 lines, 7,058 bytes, SHA-256 <code>4808c06dd2ddbc11f4a6a8eec5047bc6993a40af2a71af24159b8c5e76fa8789</code>)</summary>

```lean
import Mathlib

/-! Wave 16 formalization candidates from the W15R-6P1/6P2 audit (Lean 4.34.1, Mathlib only). -/

set_option autoImplicit false

namespace W16Candidates

open scoped ComplexConjugate

/-! ### C1. The Fermat cubic without Frobenius -/

/-- `|J(χ,χ)|² = #F` for a multiplicative character of order three. -/
theorem jacobiSum_cubic_normSq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) :
    Complex.normSq (jacobiSum χ χ) = Fintype.card F := by
  have h1 : χ ≠ 1 := fun h => by simp [h] at hχ
  have h2 : χ * χ ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one (show χ ^ 2 = 1 by rw [pow_two, h])
    rw [hχ] at this
    omega
  have hc : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
  have hJ := jacobiSum_mul_jacobiSum_inv hc h1 h1 h2
  have hs : jacobiSum χ⁻¹ χ⁻¹ = conj (jacobiSum χ χ) := by
    rw [← MulChar.star_eq_inv, ← jacobiSum_ringHomComp]
    rfl
  rw [hs, Complex.mul_conj] at hJ
  exact_mod_cast hJ

/-- Candidate (open): the affine count on `x³ + y³ = 1`. With the three points at infinity this is
`#C(F) = #F + 1 + J + conj J`. -/
theorem fermat_cubic_affine_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) :
    ((Finset.univ.filter fun p : F × F => p.1 ^ 3 + p.2 ^ 3 = 1).card : ℂ) =
      Fintype.card F - 2 + jacobiSum χ χ + conj (jacobiSum χ χ) := by
  sorry

/-- The Weil bound for the Fermat cubic over every finite field carrying a cubic character,
reduced to the count formula. No Frobenius endomorphism occurs. -/
theorem fermat_cubic_weil_of_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) (n : ℕ)
    (hn : (n : ℂ) = Fintype.card F - 2 + jacobiSum χ χ + conj (jacobiSum χ χ)) :
    |(n : ℝ) - (Fintype.card F - 2)| ≤ 2 * Real.sqrt (Fintype.card F) := by
  have hre : (n : ℝ) - (Fintype.card F - 2) = 2 * (jacobiSum χ χ).re := by
    have h := congrArg Complex.re hn
    simp at h
    linarith
  have hsq := jacobiSum_cubic_normSq χ hχ
  have habs : |(jacobiSum χ χ).re| ≤ Real.sqrt (Fintype.card F) := by
    apply Real.abs_le_sqrt
    rw [← hsq, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (jacobiSum χ χ).im]
  rw [hre, abs_mul, abs_two]
  linarith

/-! ### C2. The mixed coordinate readout -/

/-- The gain `2N log 6` of the mixed readout exceeds the logarithm of the norm of the constrained
generator `(12^N, 18^N)`, although that vector is nonzero. -/
theorem mixed_readout (N : ℕ) (hN : 0 < N) :
    padicValNat 2 (12 ^ N) = 2 * N ∧ padicValNat 3 (18 ^ N) = 2 * N ∧
      (12 ^ N) ^ 2 + (18 ^ N) ^ 2 < (2 ^ (2 * N) * 3 ^ (2 * N)) ^ 2 ∧
      Nat.gcd (12 ^ N) (18 ^ N) = 6 ^ N := by
  have e12 : (12 : ℕ) ^ N = 2 ^ (2 * N) * 3 ^ N := by rw [pow_mul, ← mul_pow]; norm_num
  have e18 : (18 : ℕ) ^ N = 3 ^ (2 * N) * 2 ^ N := by rw [pow_mul, ← mul_pow]; norm_num
  have v23 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have v32 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e12, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.pow, v23, mul_zero, add_zero]
  · rw [e18, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.pow, v32, mul_zero, add_zero]
  · have h1 : ((12 : ℕ) ^ N) ^ 2 = 144 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : ((18 : ℕ) ^ N) ^ 2 = 324 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : ((2 : ℕ) ^ (2 * N) * 3 ^ (2 * N)) ^ 2 = 4 ^ N * 324 ^ N := by
      rw [← mul_pow, ← pow_mul, show 2 * N * 2 = N * 4 by ring, pow_mul', ← mul_pow]; norm_num
    have a : (144 : ℕ) ^ N ≤ 324 ^ N := Nat.pow_le_pow_left (by norm_num) N
    have c : 4 ^ 1 ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have d : 0 < 324 ^ N := by positivity
    rw [h1, h2, h3]
    nlinarith
  · rw [Nat.pow_gcd_pow]; norm_num

/-! ### C3. Class conservation in index form -/

/-- `G + η + κ = F + β` multiplicatively: a readout `ρ` of the target quotient `A / f(S_c)` has
`#T · #ker ρ · [K : K ∩ S_c] = [S : S_c] · [A : f(S)]`. -/
theorem class_conservation {S E T : Type*} [AddCommGroup S] [AddCommGroup E] [AddCommGroup T]
    (f : S →+ E) (Sc : AddSubgroup S) (A : AddSubgroup E)
    (ρ : A ⧸ ((Sc.map f).addSubgroupOf A) →+ T) (hρ : Function.Surjective ρ) (hA : f.range ≤ A) :
    Nat.card T * Nat.card ρ.ker * (Sc ⊓ f.ker).relIndex f.ker = Sc.index * f.range.relIndex A := by
  have hI : Sc.map f ≤ f.range := Sc.map_le_range f
  have hcard : Nat.card T * Nat.card ρ.ker = (Sc.map f).relIndex A := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ρ.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv] at h1
    exact h1.symm
  have hci : (Sc ⊓ f.ker).relIndex f.ker * (Sc.map f).relIndex f.range = Sc.index := by
    rw [AddSubgroup.inf_relIndex_right, ← AddSubgroup.index_comap, AddSubgroup.comap_map_eq]
    calc
      _ = Sc.relIndex (Sc ⊔ f.ker) * (Sc ⊔ f.ker).index := by rw [AddSubgroup.relIndex_sup_left]
      _ = _ := AddSubgroup.relIndex_mul_index le_sup_left
  rw [hcard, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hI hA, ← hci]
  ring

/-! ### C4. The dyadic chart -/

/-- `2N² − UD² = 2H − s⁴z⁸` with `H(s, 0) = −5`, over every commutative ring. -/
theorem dyadic_chart {R : Type*} [CommRing R] (s z : R) :
    2 * (1 + z + (3 + 2 * z) * (s * z ^ 2)) ^ 2
        - (3 + 2 * z) * ((3 + 2 * z) * ((s * z ^ 2) ^ 2 + 2 * (s * z ^ 2)) + 2 * (1 + z)) ^ 2 =
      2 * (- 5 - 14 * z - 13 * z ^ 2 - 4 * z ^ 3 - 30 * s * z ^ 2 - 74 * s * z ^ 3 - 60 * s * z ^ 4
        - 16 * s * z ^ 5 - 63 * s ^ 2 * z ^ 4 - 138 * s ^ 2 * z ^ 5 - 100 * s ^ 2 * z ^ 6
        - 24 * s ^ 2 * z ^ 7 - 54 * s ^ 3 * z ^ 6 - 108 * s ^ 3 * z ^ 7 - 72 * s ^ 3 * z ^ 8
        - 16 * s ^ 3 * z ^ 9 - 13 * s ^ 4 * z ^ 8 - 27 * s ^ 4 * z ^ 9 - 18 * s ^ 4 * z ^ 10
        - 4 * s ^ 4 * z ^ 11) - s ^ 4 * z ^ 8 := by
  ring

/-! ### C5. The signed readout is a relabelling -/

/-- `J₊` and `J₋ = −J₊` share determinant and `JᵀJ`, differ in trace, and are isometric over `ℤ`. -/
theorem signed_readout :
    (!![2, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
    (-!![2, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
    (!![2, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 ∧
    (-!![2, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 ∧
    (!![1, 0; -2, -1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![2, 1; 1, 0] * !![1, 0; -2, -1] =
      -!![2, 1; 1, 0] := by
  refine ⟨by simp [Matrix.det_fin_two], by simp [Matrix.det_fin_two], by simp [Matrix.trace_fin_two],
    by simp [Matrix.trace_fin_two], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end W16Candidates
```

</details>

## 8. Verifier

Run from the repository root:

```
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w15r_6p1_6p2_check.py
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w15r_6p1_6p2_check.py --resume
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w15r_6p1_6p2_check.py --self-test
```

| Receipt | Value |
|---|---|
| Verifier | 2,001 lines, 111,910 bytes, SHA-256 `d168f7d02a8254d3ab9ffe7fde15922b124369f974cd2de4908b2b4445362b9d` |
| Inputs digest | `db1c4b87b649fe3c39f93308224404ffb7e9e51971e442f2764d6f2029bfd5dd` |
| Facts digest | `91397e1c896b76f5a11dfbe8ef2eb40d52b1fd57f5c7d8fb020906b929f20319` |
| Fresh run | exit 0, 1.7 s wall, 15 stages |
| `--resume` replay | exit 0, 0.2 s, summary byte-identical to the fresh run |
| `--self-test` | exit 0, 3.1 s, 59 controls, 50 mutations, 0 failures |

| Stage | Checks | Mutations |
|---|---|---:|
| `custody` | sizes and digests of 8 pinned files, 41 TAR members, both starters | 3 |
| `archive` | 26 cited archive ranges with 81 needles; 17 citation strings of the responses | 2 |
| `p1_ff` | normalization, Mason–Stothers, nonsplit cubic, base change, genus-2 witnesses | 6 |
| `p1_dyadic` | chart identity, derivation valuations, lattice rounding | 4 |
| `p1_forms` | pluriform vacuity, marked line, $J_\pm$ | 3 |
| `p1_constants` | jump, factorial cost, Szpiro index, `constantZero` | 5 |
| `p2_class` | index conservation, counterexample, three corollaries | 5 |
| `p2_weil` | Jacobi sums and point counts for $r\le3$, non-diagonal contrast | 4 |
| `p2_joinmeet` | Hodge operator, fixed lines, cokernel, induced-character controls | 5 |
| `p2_interp` | Frobenius labels, Hermite matrices, mixed terms, ramified prime | 5 |
| `atlas_p1`, `atlas_p2` | 19 `--screen` runs | 2 |
| `novelty` | 50 prior-art literals; receipts of two parallel-room responses | 2 |
| `pin` | tree of `8fc0467`: 44 identical inputs, pin-time Atlas receipts, the side of every literal | 2 |
| `privacy` | 9 patterns over the deliverables; the Lean fence of this report | 2 |

Every stage is checkpointed atomically after it passes ([`run_pipeline`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1839-L1882)). The self-test also replays a checkpoint, reruns a missing stage, rejects three damaged checkpoints and trips a one-second alarm ([`self_test`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1906-L1968), [`MUTATIONS`](../checks/fable_audit_w15r_6p1_6p2_check.py#L1886-L1903)). The script only reads the repository and deletes nothing with a shell command. The pin stage calls git and needs the history that contains `8fc0467`; no other stage does.

## 9. Limits

- **Paper proofs.** The witness theorem (§2.1), the sign step (§2.2) and the all-$r$ Jacobi argument were audited by reading. The machine checks cover one explicit family, the normalizations, and $r\le3$. The norm identity is also compiled in Lean for every finite field; the count formula is not.
- **Cited literature.** For §2.2 I read three statements at their sources: Proposition 2.2 of Hamenstädt with its proof, Proposition 3.2 of Ghys with its proof, and the expansion theorem in the introduction of Obitsu–Wolpert. I did not read the proof of that expansion, and I did not check the source of MW1.
- **My own sketch.** The component-twist argument of §2.3 is derived by hand, not machine-checked, and is offered as a follow-up. The two cycle cases named there are hand computations.
- **Unaudited probe.** The Opus Wave 16 probe quoted in §2.6 is cited as published.
- **Supplied upper bound.** The six-function upper bound behind the exact slope $7/8$ is Gate-B #26 material and was not re-proved.
- **Finite ranges.** Interpolation statements were checked for $m\le3$, the counterexample for $N\le30$, the `constantZero` unfolding exactly for $t=2,3$ and by bit bounds to $t=64$.
- **Certificates.** Neither certificate archive is in the repository.
- **Custody of local files.** The two responses, the TAR and the two parallel-room responses are not under version control. Their identity rests on the SHA-256 values in §1 and in the custody tables of Audits A and B.
- **Post-pin sources.** Module #91 is quoted as published and is not Gate-B certified.
