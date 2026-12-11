# Independent Cross-Family Audit: Wave 13 `5.6 Pro` Swarm Batch B (`W13-P09`, `W13-P11`–`W13-P16`)

**Auditors:** Fable 5.2 (max), independent cross-family auditor (`fable-w13-swarm-b`), designed the checks and wrote the verifier. A transient Bedrock HTTP 503 ended that session after the verifier was saved at SHA-256 `d9af1ca3d621e53f3457280aa6a4fb7e991ce9062b92b5b656a40d32d8c057ae` (`168,731` B). The coordinator moved the thread to Opus 5.5 (max). Opus 5.5 added one cross-check (stage p09, block 13, against a *post-pin* W14 audit) with small wording changes, ran and verified the final verifier, and wrote this report and the wiki entry. Both are Claude models, so the audit stays cross-family with respect to the `5.6 Pro` responses.
**Audit pin:** `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. At the last check the branch was at `e524ad0066d74fc77fea60aae874f89407864aa3`, twenty-two commits after the pin. Those commits add 79 files, modify 23 (the plan, the status page, the exporter, the timestamp index, and the wiki index, merge log and pages) and move 17 inbox entries to the wiki archive. Under `statements_only/`, `attacks/wave-12/`, `attacks/wave-13/`, `attacks/wave-14/`, `attacks/lean_direct/` and `attacks/checks/` they only add files, and they change neither `wiki/tools/` nor the Lean toolkit. The seven prompts, the manifest, the 41 archive files, the three kernel modules and the classification report match their pinned digests. The seven responses are untracked files, bound below by size and SHA-256. The W14 manifest, tracked at the pin, registers four of the seven digests ([P09, P11, P12, P14](../wave-14/w14_56pro_swarm_manifest_astra.md#L53-L56)); P13, P15 and P16 are identified by their briefs. Sources committed after the pin are marked *post-pin*.
**Verifier:** [fable_audit_w13_p09_p16_check.py](../checks/fable_audit_w13_p09_p16_check.py), SHA-256 `925e3b1e79858d1111c95c918d431c6bba4f235ef0df74b0af47cccd48801583` (`169,996` B, `3,228` lines, `291` `require` call sites, `57` `rejects` call sites that reject 82 deliberately wrong variants per run, no `assert`). All ten stages exit `0` in **`4.10 s`** ([section 7](#7-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity, fidelity to the unmodified archive predicates and independent recomputation. The responses' own scripts and attachments were not collected, and nothing below relies on them.
**Baselines at the pin:** the classification of integral curves of degree at most 6 on $X_7$ ([caveat](../wave-12/astra_w12_x7_complete_d6_lean_certificate.md#L3-L3), [degree table](../wave-12/astra_w12_x7_complete_d6_lean_certificate.md#L9-L13)); Module 75, which proves R8 equivalent to Realization and Comparison ([theorem](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1062-L1070)); Modules 86 and 89 on `NoIntPairing` ([low degree](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L36-L37), [collision theorem](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L267-L267), [open class](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L370-L370), [shear reductions](../lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L376-L376)); the manifest's [preflight](w13_56pro_swarm_manifest_astra.md#L79-L79); and the twelve working rules of the [P16 prompt](web_ui_prompts/prompt_w13_p16_56pro_torsion_serre_shafarevich_joint_arrows.md#L15-L31). *Post-pin* sources cross-checked here: the Opus audit of W14 Batch B ([W14-P11 Jacobian](../wave-14/opus_audit_w14_p09_p16_swarm.md#L66-L72), [bad ideals](../wave-14/opus_audit_w14_p09_p16_swarm.md#L74-L77), [good rows](../wave-14/opus_audit_w14_p09_p16_swarm.md#L79-L117), [a `QUALIFIED` item](../wave-14/opus_audit_w14_p09_p16_swarm.md#L141-L141), [affine-line lemma](../wave-14/opus_audit_w14_p09_p16_swarm.md#L183-L185)) and the unaudited W14-P10 snapshot (*quartics on $X_5$* *(private archive)*).

Evidence classes: **exact** means integer, rational or finite-field arithmetic in the verifier, including Gröbner bases and resultants over $\mathbb Q$. **numerical** means floating point without an enclosure. **derived** means a paper argument checked by hand, with its identities in the verifier where stated. **read** means compared with the archive, a kernel module, a cited paper or another repository file. **Lean** means a Lean 4.34.1 replay run during this audit; its receipts are constants in the verifier, which does not run Lean, and it is not a Gate-B certification. Section 8 lists what was not machine-checked.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W13-P09* *(private archive)*** arithmetic of the 1,029 sextics | `24,200` B `4e1e8534e0021326872a5bef7936dff41199c7578d48903c61eb87c3198709c8` | **`VERIFIED`**; the automorphism proof **`QUALIFIED`** and completed here; modularity **`OPEN`**, agreed | Over $K=\mathbb Q(\zeta_7)^+$: $\operatorname{Aut}(C_s)=S_4$, and the 1,029 curves form three isomorphism classes (N1). $\mathrm{Jac}(C_s)\sim E_0\times E_1^3$ with no CM and $E_0,E_1$ not geometrically isogenous; bad reduction at exactly five primes, none potentially good; $C_s(K)=\varnothing$; $J(C_s)(K)_{\rm tors}\cong\mathbb Z/3$ (N2). |
| ***W13-P11* *(private archive)*** space octics of normalization genus 0, 1, 2 | `18,176` B `74d689622e50ffab4711be52a8f32c31417dd063baf1f929be252ee56e0d149f` | Census and sieve **`VERIFIED`**; its `OPEN` mixed-residual cells **closed here**, conditional on the pinned classification; genus 0, 1, 2 **`OPEN`**, agreed | Every integral octic on $X_7$ that lies on a quadric is smooth of type $(4,4)$ and genus 9, and there are exactly 14,406 (N3). An octic of normalization genus at most 2 therefore lies on no quadric and has $p_a\le7$. |
| ***W13-P12* *(private archive)*** Newton ideals at 5, 7, 11, 13 and the Fermat quintic | `29,390` B `55765e0caf73763212da1622af1000cb3fe13b07b84acaa2f461f3dd6381a180` | Ideals and plane residuals **`VERIFIED`**, not new; $X_5$ census **`VERIFIED`**; one column not reproduced; its `OPEN` $(4,-6)$ cell **closed here** | Unit ideals at 5, 11 and 13, and at 7 the three seeds, as the manifest preflight recorded. On $X_5$: no integral cubic, 2,250 classes of integral quartics with $p_a=1$, and no smooth rational quartic (N4, conditional on Degtyarev's theorem). |
| ***W13-P13* *(private archive)*** R8: Realization and Comparison | `26,516` B `378d122699121193f60f0fdb64968537f08458e28ac52553c6fe201a7df07e65` | Paper proof **`VERIFIED`**; Lean text as printed **`REFUTED`** (two compile errors); a two-token repair compiles; kernel closure of R8 **`OPEN`**, agreed | In Lean 4.34.1 the repaired text proves R8 from three hypotheses: a smooth model, a place on every curve, and Riemann–Roch from degree $2g-1$ (N6). R8 is already a working rule, so the minimum stays 31. |
| ***W13-P14* *(private archive)*** signed integer polynomial bijections | `29,097` B `3993c1419d134d27d0a125b6b25f97b76641c38e911b6307d3a51e61dcd3462f` | Cubic collision theorem **`VERIFIED`**; controls **`VERIFIED`**; `NoIntPairing` in degree $\ge4$ **`OPEN`**, agreed | Every polynomial in $\mathbb Q[X,Y]$ of degree at most 3 takes some value twice on $\mathbb Z^2$ (N5). This reaches cubics that Modules 86 and 89 leave open. It is not formalised and adds no whole-file arrow. |
| ***W13-P15* *(private archive)*** relative abc, Szpiro, stable height | `32,440` B `dbd23dd410179bc508a13dfa1062f6cf0a9f3f70566295dbcf52e6d51af80545` | Relative abc **`OPEN`**, agreed; route refutations, tower chains and Szpiro arrows **`VERIFIED`** on paper; equation (9) **`REFUTED`** as an equality, without consequence; height-file reductions **`QUALIFIED`** | The new paper arrow Vojta + rational abc $\Rightarrow$ Szpiro ends at a file that is already derived, so the minimum stays 31. |
| ***W13-P16* *(private archive)*** torsion, Serre uniformity, effective Shafarevich | `28,354` B `1b74db56075b6ae2fa14c2239f3ddd1cb999895da653ecba907bb03158fae29f` | All six arrows among T, G, E **`OPEN`**, agreed; restricted result (1) **`VERIFIED`**, (2) to (4) read; generator list **`VERIFIED`** | The Cartan subgroups at 5, 7, 11, 13 and the genus-two test curve of discriminant $2^{12}\cdot277$ are reproduced. The response's 31 generators and 10 derived files equal the computed ones. |

Two printed items are refuted and neither carries a conclusion: P13's Lean text as printed, and the equality in P15's equation (9) (section 3). `QUALIFIED` marks a correct conclusion with an incomplete or unreplayed justification.

**31 → 30 or 29: no.** No response proves a new whole-file arrow between archive statements. The only new arrow, P15's Vojta + rational abc $\Rightarrow$ Szpiro, is a paper arrow into a derived file. The verifier recomputes the minimum generating set by exhaustive search over the working Horn rules of the P16 prompt:

| Rules | Unary classes | Minimum |
|---|---:|---:|
| The twelve working rules | 40 | **31** |
| plus P15's paper arrow Vojta + rational abc $\Rightarrow$ Szpiro | 40 | 31 |
| without R8 (`MordellPlaneCurves` $\Rightarrow$ `EffectiveMordell`) | 41 | 31 |
| without R10 (`EffectiveSubspace` $\Rightarrow$ `FueterPolyaExplicit`) | 40 | 32 |
| plus Fields + Vojta $\Rightarrow$ Relative (P15: `OPEN`) | 40 | 31 |
| plus PolynomialValues + BombieriLang + EffectiveSubspace $\Rightarrow$ FueterPolya (P14: needs `NoIntPairing`) | 40 | 30 |
| plus the four companions $\Rightarrow$ EffectiveShafarevich (P16: `OPEN`) | 40 | 30 |
| plus both of the last two | 40 | 29 |
| plus any one of the six arrows among T, G, E (P16: all `OPEN`) | 40 | 30 |

[Graph data](../checks/fable_audit_w13_p09_p16_check.py#L2937-L2955) · [Exact minimum](../checks/fable_audit_w13_p09_p16_check.py#L2971-L3001) · [Scenarios](../checks/fable_audit_w13_p09_p16_check.py#L3018-L3081) · *P16, closure* *(private archive)* · [Dependency-graph page](../../wiki/pages/01-dependency-graph.md)

Prompt digests: [P09](web_ui_prompts/prompt_w13_p09_56pro_sextic_arithmetic_rulings_and_jacobians.md) `a10fae49706ccea7b2017d9569ef75856407bc67f2c4f3d2966daa04d0413faf`, [P11](web_ui_prompts/prompt_w13_p11_56pro_space_octics_low_normalization_genus.md) `05fd2c770b3b0dc8985f751351d633c670f485f6999fa71864141bee6d9e8861`, [P12](web_ui_prompts/prompt_w13_p12_56pro_newton_identities_fermat_degrees_5_7_11_13.md) `8e5102836f1e61ee1f623d092bf33b394593f7a18fb96744a2b0e0bb98fcc45d`, [P13](web_ui_prompts/prompt_w13_p13_56pro_r8_function_fields_realization_and_comparison.md) `cb862b633d5e94905136b928fc7eb7fe99f656b39cefbcd21205c8aa4a09db81`, [P14](web_ui_prompts/prompt_w13_p14_56pro_signed_integer_polynomial_bijections.md) `21986f5f46952ce7c74b37ecd8b6eb6a9b4ef8d6e7165dccc253f80ad30d11e4`, [P15](web_ui_prompts/prompt_w13_p15_56pro_relative_abc_szpiro_and_stable_height.md) `32ed29c4d2e5efd89655676d2ca2f02e283bb198aa895c07fb4ffb8517920bec`, [P16](web_ui_prompts/prompt_w13_p16_56pro_torsion_serre_shafarevich_joint_arrows.md) `a530f2f19a969291485e7d7710e285f32e340ba6225e33d22d96b25a24a03d8a`. The [manifest](w13_56pro_swarm_manifest_astra.md#L97-L104) lists them; its own SHA-256 is `c9e9a9e7dc9130406eaa9691afb148df8fcab5219517ba7338c301b312da54f6`. Every response quotes the archive digest `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. [Custody table](../checks/fable_audit_w13_p09_p16_check.py#L86-L108) · [Literal anchors](../checks/fable_audit_w13_p09_p16_check.py#L110-L122) · [Archive digests](../checks/fable_audit_w13_p09_p16_check.py#L124-L143) · [Custody stage](../checks/fable_audit_w13_p09_p16_check.py#L631-L717)

---

## 2. Harvest: what is new and verified

**N1 · $\operatorname{Aut}(C_s)=S_4$, and the 1,029 sextics are three curves (P09; one gap closed here; derived, with exact replay).** Here $C_s$ is $e_2=se_1^2$, $e_3=(2s-1)e_1^3$ with $f(s)=7s^3-7s^2+1=0$, and $m=B_s^2/A_s^3=9(7-12s)^2/(3-8s)^3$. P09's argument: the automorphisms preserving both rulings of the canonical quadric act on a ruling through $\mathrm{PGL}_2$. They contain the tetrahedral $A_4$ and act faithfully, because the trigonal map is not cyclic: its degree-12 branch form $P_k$, with $k^2=m$, has $\operatorname{disc}_tP_k=2^{52}3^{16}k^6(3k^2-1)^{16}\ne0$ at the seeds. A finite subgroup of $\mathrm{PGL}_2$ containing $A_4$ is $A_4$, $S_4$ or $A_5$. The octahedral case needs $m=-1/3$. For the icosahedral case P09 tests only the Bring curve, $m=-9/5$. But $A_4$ lies in exactly two icosahedral subgroups, which the octahedral element $t\mapsto it$ exchanges. The fourth transvectant $(F,F)_4$ of a pencil member vanishes exactly when $(5m+9)(81m+5)=0$, so the second subgroup gives $m=-5/81$, which P09 does not test. All these special values are rational. $m(s)$ is a root of the irreducible cubic $7645373m^3-36518013m^2-58826817m-862407$, so none of them occurs and $\operatorname{Aut}(C_s)=S_4$. P09's equivariance argument then applies: every automorphism of $S_4$ is inner, and the centraliser of the canonical representation scales its two summands. So $m$ is a complete invariant, and its three values are distinct. The 1,029 embedded curves are exactly three isomorphism classes over $\bar{\mathbb Q}$, each consisting of the 343 diagonal translates of one seed. This also settles the item that the *post-pin* audit of W14-P11 left `QUALIFIED`, "$R$ separates the three abstract curves", whose $R$ is this $m$. [Branch form](../checks/fable_audit_w13_p09_p16_check.py#L950-L989) · [Transvectant](../checks/fable_audit_w13_p09_p16_check.py#L990-L1012) · [Moduli cubic](../checks/fable_audit_w13_p09_p16_check.py#L937-L949) · *P09, automorphisms* *(private archive)* · *P09, three classes* *(private archive)* · [Post-pin item](../wave-14/opus_audit_w14_p09_p16_swarm.md#L141-L141)

**N2 · Jacobian and arithmetic of the seeds (P09; exact and derived).** Over $K=\mathbb Q(\zeta_7)^+=\mathbb Q(t)$, $t=1/s$, $t^3-7t+7=0$:

- $\mathrm{Jac}(C_s)\sim E_0\times E_1^3$ with $E_0=C_s/A_4$ and $E_1=C_s/\langle(12)\rangle$. $S_4$ acts on $H^0(K_C)$ with character $(4,-2,0,1,0)$; the quotient by $S_4$ has signature $(0;2,2,2,4)$.
- $j(E_0)=-(8s-3)^3\kappa^3/(2^{12}(12s-7)^2h^3)$ and $j(E_1)=-(8s-3)^6/((12s-7)^2h)$, with $h=32s^3+207s^2-270s+81$ and $\kappa=512s^3-31680s^2+36504s-10611$. Both have valuation $-1$ at the prime $(t)$ above 7, so neither curve has CM. Since $v_2(j(E_0))=-12$ and $v_2(j(E_1))=0$, $E_0$ and $E_1$ are not isogenous over any extension.
- Bad reduction occurs exactly at $(2)$, $(t)$, $(13,t-11)$, $(181,t-6)$ and $(883,t-372)$. At each, $v(j(E_0))<0$, so none becomes good after extension. The special fibres over 13, 181 and 883 have 6, 4 and 4 nodes; the primes over 3 and 5 are good. At $(197,t-134)$ the quadric drops rank and the curve stays smooth, as P09 says.
- $C_s(K)=\varnothing$: at the two real places with $s>3/8$ the quadric is definite. Its rulings are defined over $K(\sqrt{8s-3})\ne K$, so there is no trigonal map over $K$.
- $J(C_s)(K)_{\rm tors}\cong\mathbb Z/3$. For the upper bound, $\#J$ is $36^4$ at $(29,s-2)$ and $51\cdot35^3$ at $(41,s-25)$, with gcd 3. For the lower bound, $C_s/V_4\to C_s/A_4$ is an unramified cyclic triple cover of genus-one curves over $K$. So its deck generator is translation by a $K$-point of order 3, and pullback to $J(C_s)$ is injective on 3-torsion because $\pi_*\pi^*=[4]$.
- Nine Euler rows above 29, 41 and 43 are recomputed from point counts on $E_0$, $E_1$ and $C_s$. The three primes above 29 give 54 points each, with different $(a_0,a_1)$.

*Prior work.* W14-P11 restates the splitting, the bad ideals and these rows. Its *post-pin* audit calls itself the first independent confirmation of the splitting, which the W14 prompt took from the unaudited P09 snapshot. The verifier finds all nine of P09's rows, written in $t=1/s$, verbatim in that audit's table. That audit treats neither the automorphism group, the torsion, the $K$-points, CM nor isogeny; these are first audited here. [Quotients](../checks/fable_audit_w13_p09_p16_check.py#L1013-L1027) · [Jacobian](../checks/fable_audit_w13_p09_p16_check.py#L1028-L1077) · [Euler table](../checks/fable_audit_w13_p09_p16_check.py#L891-L895) · [Euler rows](../checks/fable_audit_w13_p09_p16_check.py#L1078-L1085) · [Torsion](../checks/fable_audit_w13_p09_p16_check.py#L1086-L1096) · [Bad primes](../checks/fable_audit_w13_p09_p16_check.py#L1097-L1144) · [Cross-check](../checks/fable_audit_w13_p09_p16_check.py#L1153-L1168) · *P09, Jacobian* *(private archive)* · *P09, bad primes* *(private archive)* · *P09, torsion* *(private archive)* · [Post-pin Jacobian](../wave-14/opus_audit_w14_p09_p16_swarm.md#L66-L72)

**N3 · Octics on quadrics in $X_7$: exactly 14,406, all smooth of genus 9 (closes P11's `OPEN` cells; derived, with exact replay; conditional on the pinned classification).** Let $D\subset X_7$ be an integral curve of degree 8 on a quadric $Q$. Then:

- $Q$ is smooth, $D$ has type $(4,4)$, and $D$ is smooth of genus 9;
- either $D$ is the residual $O_s$ of one of the 1,029 sextics in $Q_s\cap X_7$, or $Q$ is one of the 13,377 quadrics containing exactly six Fermat lines, split $3+3$ between the rulings, and $D$ is their residual;
- consequently no integral octic on $X_7$ has $p_a=8$; those with $p_a\ge8$ are these 14,406; and an octic of normalization genus at most 2 lies on no quadric and has $p_a\le7$.

*Proof.* P11 proves that reducible quadrics carry no integral octic, that no Fermat line occurs twice in the residual $R=Q\cap X_7-D$ of degree 6, and that a cone carries no six Fermat lines. It leaves `OPEN` the mixed residuals, those with an elliptic quartic or a quintic of genus one or two. The pinned classification excludes them: $X_7$ contains no integral curve of degree 2, 3 or 5, its integral quartics are plane quartics, and no plane curve of degree at least 3 lies on an irreducible quadric. A repeated nonline component would have degree at most 3, so it cannot occur either. Hence the components of $R$ are distinct Fermat lines or one census sextic $C_s$, whose quadric $Q_s$ is smooth because $f(3/8)=197/512\ne0$. On a smooth quadric, types $(1,7)$, $(2,6)$ and $(3,5)$ need $6+0$, $5+1$ or $4+2$ Fermat lines in the two rulings. No quadric carries such a pattern except the 21 fourteen-line quadrics, where every residual is a union of lines. On a cone, $R$ would be six lines through the vertex, or contain $C_s$, and both are excluded. The verifier recomputes P11's census from the exact incidence of the 147 lines. Regulus membership is found modulo 29 and 43 and confirmed over $\mathbb Z[\zeta_7]$ for every regulus of more than three lines. The census has 287,532 skew triples and 264,768 quadrics, among them 13,377 six-line quadrics, split $3+3$, in nine orbits of sizes $3\times1029$, $3\times1372$, $3\times2058$ under the group of order 8,232, and 21 fourteen-line quadrics. The verifier also checks $p_7-7c_sr_s-f(s)e_1^7=-7q_sP_s$, smoothness of $O_s$ modulo primes above 41, 197 and 337, and smoothness of the nine orbit residuals modulo 43, 71 and 113. P11 cites Salberger's ramification inequality for repeated nonline components; this proof does not need it. The classification's own caveat applies: its sextic upper bound uses a replayed finite search. [Numerical classes](../checks/fable_audit_w13_p09_p16_check.py#L1494-L1508) · [$O_s$](../checks/fable_audit_w13_p09_p16_check.py#L1509-L1537) · [Reguli](../checks/fable_audit_w13_p09_p16_check.py#L1538-L1579) · [Orbits](../checks/fable_audit_w13_p09_p16_check.py#L1580-L1638) · [Smoothness](../checks/fable_audit_w13_p09_p16_check.py#L1639-L1651) · [Closure](../checks/fable_audit_w13_p09_p16_check.py#L1652-L1666) · *P11, quadrics* *(private archive)* · *P11, `OPEN` cells* *(private archive)* · [Classification](../wave-12/astra_w12_x7_complete_d6_lean_certificate.md#L9-L13)

**N4 · No smooth rational quartic on the Fermat quintic (closes P12's `OPEN` cell; exact, conditional on Degtyarev's theorem).** On $X_5$ the 75 lines span a lattice of rank 37 and discriminant $5^{12}$. By Degtyarev's theorem this is all of $\operatorname{Pic}X_5$, since $\gcd(5,6)=1$. An integral quartic with $p_a=0$ has $D^2=-6$ and $D\cdot L\ge0$ for every line $L$. An exact grid enumeration finds 1,500 such line-nef classes, and each is $C_1+C_2$ for two of the 125 conics with $C_1\cdot C_2=1$. Since $D^2<0$, an integral $D$ would be the only effective divisor in its class, but the class also contains $C_1+C_2$. So $X_5$ contains no integral quartic of arithmetic genus 0, that is, no smooth rational quartic. P12 stops at "Search not closed". The same enumeration reproduces P12's other counts: 125 conics, no line-nef class of degree 3 and hence no integral cubic, the 75 plane-quartic classes $H-L$, and the split of the 4,750 classes with $D^2=-4$ into 2,500 sums of two conics and 2,250 classes with an integral member. Rational quartics with one node or cusp would lie in those 2,250 classes and are not excluded. A *post-pin*, unaudited snapshot, W14-P10 (untracked, SHA-256 `e61993978177f447b966300a447b5bd588753912a867529aeddf44fdb8992efa`), reports the same 1,500 classes and decomposition. [Lattice](../checks/fable_audit_w13_p09_p16_check.py#L1761-L1778) · [Enumeration](../checks/fable_audit_w13_p09_p16_check.py#L1850-L1919) · [Census](../checks/fable_audit_w13_p09_p16_check.py#L1962-L2012) · [Decomposition](../checks/fable_audit_w13_p09_p16_check.py#L2013-L2027) · [Other decompositions](../checks/fable_audit_w13_p09_p16_check.py#L2028-L2053) · *P12, certificate* *(private archive)* · *P12, quartics* *(private archive)* · *W14-P10* *(private archive)*

**N5 · Every rational cubic takes some value twice on $\mathbb Z^2$ (P14; derived, with exact replay; not formalised).** Let $P\in\mathbb Q[X,Y]$ have degree at most 3. Then $P(p)=P(q)$ for some $p\ne q$ in $\mathbb Z^2$. Degree at most 2 is Module 86. For degree 3 with cubic part $H$, P14 argues in three branches. If $\det\nabla^2H\not\equiv0$, it takes $p=Np_0$ and $v=J\nabla P(p)$. If $H(v)=0$, the odd part of $t\mapsto P(p+tv)$ vanishes. Otherwise it takes $u$ with $a=D_vH(u)$, $c=H(v)$, $-ac>0$ not a square, and $\beta\ne0$. Then $P(p+su+tv)-P(p+su-tv)=2t(as^2+\beta s+ct^2)$, and the Pell-type equation $as^2+\beta s+ct^2=0$ has integer solutions with $t\ne0$. If $\det\nabla^2H\equiv0$, $H$ is the cube of a linear form, and a normal form gives the collision. The verifier checks the odd-part identity for the generic cubic, the Hessian criterion, explicit collisions on 7 named and 120 random cubics (60 cubes, 47 Pell, 13 with $H(v)=0$), and 600 normal-form instances. *Reach.* Module 89 leaves open the class with both partial degrees at least 2 and total degree at least 3. $X^3+Y^3+X+2Y^2$ stays in it under all 124 shears tried. On the only rational direction where its cubic part vanishes, its restriction to the integer line $(a+k,\,b-k)$ is $(3(a+b)+2)k^2+O(k)$, which is never affine. So the *post-pin* affine-line lemma of W14-P15 does not reach it either. The theorem leaves `NoIntPairing` `OPEN` in degree at least 4 and adds no arrow. [Odd part](../checks/fable_audit_w13_p09_p16_check.py#L2451-L2471) · [Collisions](../checks/fable_audit_w13_p09_p16_check.py#L2321-L2420) · [Named cubics](../checks/fable_audit_w13_p09_p16_check.py#L2423-L2432) · [Explicit runs](../checks/fable_audit_w13_p09_p16_check.py#L2478-L2519) · [Kernel reach](../checks/fable_audit_w13_p09_p16_check.py#L2545-L2582) · *P14, cubics* *(private archive)* · [Affine-line lemma](../wave-14/opus_audit_w14_p09_p16_swarm.md#L183-L185)

**N6 · R8 from three geometric hypotheses, in Lean (P13's text with a two-token repair; Lean).** P13 prints five Lean declarations and states that it ran no Lean. Replayed verbatim in Lean 4.34.1 against the unmodified `MordellPlaneCurves` and `EffectiveMordell` and Module 75, the file fails with two errors. They sit at the two `simpa using` lines of `plane_of_mordell`, where the `≤` of the two files' `absoluteLogHeight` elaborates to `Real.linearOrder.toLE` against `Real.instLE`. The repair changes `simpa using` to `exact` on those two lines and adds one composed theorem, `W13P13.r8_of_three_interfaces`. The repaired file compiles, replays and passes the axiom audit with `propext`, `Classical.choice` and `Quot.sound` only. Its type is `MordellPlaneCurves.Statement → EffectiveMordell.Statement` under three hypotheses: every function field of transcendence degree one over $\bar{\mathbb Q}$ is that of a `SmoothCurve`; every such curve has a place; and the Riemann–Roch dimension formula holds for divisors of degree at least $2g-1$. These are standard theorems, but they are not formalised, and whether they hold for the archive's definitions was not checked in Lean. R8 therefore stays a paper rule, now with these three obligations in place of Module 75's two. The verifier rebuilds both replay files byte for byte from the response with `--emit-lean` and holds the Lean receipts as constants. [Obligations](../checks/fable_audit_w13_p09_p16_check.py#L2059-L2090) · [Composed theorem](../checks/fable_audit_w13_p09_p16_check.py#L2092-L2114) · [Receipts](../checks/fable_audit_w13_p09_p16_check.py#L2123-L2139) · [Rebuild](../checks/fable_audit_w13_p09_p16_check.py#L2142-L2158) · *P13, Lean* *(private archive)* · [Module 75](../lean_direct/DirectArrow_W11_R8_Unconditional_Complete.lean#L1062-L1070)

---

## 3. Refuted and qualified

| Item | Verdict | Effect |
|---|---|---|
| P09, the icosahedral case: "the twelve branch points must be the unique icosahedral orbit" (*L194* *(private archive)*) | **`QUALIFIED`**: $A_4$ lies in two icosahedral groups, and the second gives $m=-5/81$, which P09 does not test | None. Irreducibility of the moduli cubic excludes every rational $m$ (N1) |
| P09, "the relevant norms" 13 and $181\cdot883$ (*L661-L669* *(private archive)*) | Nit: these are resultants with $f$, whose leading coefficient is 7. The norms are $13/7$ and $159823/343$ | None. The *post-pin* audit notes the same nit in W14-P11 |
| P12, the column "All exact lattice vectors" (*L625-L632* *(private archive)*) | Not reproduced: the audit enumerates line-nef classes only. The value 800 equals 125 conics plus 675 pairs of meeting lines | None. No verdict uses the column |
| P13, the Lean text as printed (*L974-L975* *(private archive)*) | **`REFUTED`**: two compile errors | Repaired by two tokens (N6) |
| P15, equation (9), "the truncated count is exactly" $\operatorname{rad}_F(x)$ (*L571-L579* *(private archive)*) | **`REFUTED`** as an equality. For $x=a/b$ the count is $\log\operatorname{rad}(ab(a-b))+\min(0,\log(\max(\lvert a\rvert,\lvert b\rvert)^3/\lvert ab(a-b)\rvert))$; it is smaller exactly for $-(1+\sqrt5)/2<x<-(\sqrt5-1)/2$, e.g. $0<\log2$ at $x=-1$; 375 of 1,957 fractions tested | None. Only the inequality count $\le$ rad is used |
| P15, `DegreeIsStable`, `SlopeSharp` and `AllVarietiesOccurInFamilies` (*L1220-L1545* *(private archive)*) | **`QUALIFIED`**: paper arguments, read and not replayed | The reduction of `HeightConjecture` to its first conjunct rests on them |
| P16, restricted implications (2), (3) and (4) (*L368-L450* *(private archive)*, *L613-L769* *(private archive)*) | Read, not replayed | None. No arrow uses them |

[Equation (9)](../checks/fable_audit_w13_p09_p16_check.py#L2662-L2668) · [Its test](../checks/fable_audit_w13_p09_p16_check.py#L2706-L2726) · [P13 replay stage](../checks/fable_audit_w13_p09_p16_check.py#L2173-L2232)

---

## 4. Per-probe audit

### 4.1 W13-P09

| Claim | Verdict | Evidence |
|---|---|---|
| Centred canonical form, $A_s=(3-8s)/4$, $B_s=3(7-12s)/8$ | **`VERIFIED`**, exact | *P09 L12-L46* *(private archive)* · [Form](../checks/fable_audit_w13_p09_p16_check.py#L909-L923) |
| Quadric: $\det=(8s-3)/16$, eigenvalues $3/2-4s$ and $-1/2$ three times; definite at two real places; rulings over $K(\sqrt{8s-3})$; no trigonal map over $K$; the ruling conics have class $(-1,-1)$ | **`VERIFIED`**, exact and derived | *P09 L48-L133* *(private archive)* · [Quadric](../checks/fable_audit_w13_p09_p16_check.py#L924-L936) |
| $\operatorname{Aut}(C_s)=S_4$ | **`VERIFIED`**; proof **`QUALIFIED`** | N1 |
| Three abstract classes, 343 embeddings each; field of moduli $K$ | **`VERIFIED`**, derived; the table of translates read | *P09 L222-L290* *(private archive)* |
| $S_4$ quotients, genera and signature $(0;2,2,2,4)$ | **`VERIFIED`**, exact | *P09 L294-L339* *(private archive)* · [Quotients](../checks/fable_audit_w13_p09_p16_check.py#L1013-L1027) |
| $\Delta_s(u)$, the transposition quotient, $\mathrm{Jac}(C_s)\sim E_0\times E_1^3$ | **`VERIFIED`**, exact | *P09 L367-L493* *(private archive)* · [Jacobian](../checks/fable_audit_w13_p09_p16_check.py#L1028-L1077) |
| $j$-invariants; no CM; not geometrically isogenous | **`VERIFIED`**, exact | *P09 L495-L550* *(private archive)* |
| Nine Euler rows; equal counts with different traces above 29 | **`VERIFIED`**, exact; all nine in the *post-pin* audit's table | *P09 L554-L614* *(private archive)* · [Euler rows](../checks/fable_audit_w13_p09_p16_check.py#L1078-L1085) · [Cross-check](../checks/fable_audit_w13_p09_p16_check.py#L1153-L1168) |
| A Hilbert newform for the factors | **`OPEN`**, agreed | *P09 L616-L634* *(private archive)* |
| Five bad ideals, none potentially good; nodes 6, 4, 4; 3 and 5 good; the control at 197 | **`VERIFIED`**, exact; one nit (section 3) | *P09 L638-L741* *(private archive)* · [Bad primes](../checks/fable_audit_w13_p09_p16_check.py#L1097-L1144) |
| $C_s(K)=\varnothing$ and $J(C_s)(K)_{\rm tors}\cong\mathbb Z/3$ | **`VERIFIED`**, exact and derived | *P09 L745-L866* *(private archive)* · [Torsion](../checks/fable_audit_w13_p09_p16_check.py#L1086-L1096) |
| `FourTermEquation.lean` L22–L35 hold no Euler-factor information | **`VERIFIED`**, read | *P09 L870-L887* *(private archive)* · [Archive](../../statements_only/statements_only/FourTermEquation.lean#L22-L35) · [Check](../checks/fable_audit_w13_p09_p16_check.py#L1145-L1152) |

All nineteen rows of P09's own ledger agree with these verdicts. *Ledger* *(private archive)*

### 4.2 W13-P11

| Claim | Verdict | Evidence |
|---|---|---|
| No planar integral octic; the norm table $-(7D-8H)^2=1722-98p_a\equiv7\pmod{49}$; norm congruences alone exclude no genus | **`VERIFIED`**, exact | *P11 L17-L117* *(private archive)* · [Numerical classes](../checks/fable_audit_w13_p09_p16_check.py#L1494-L1508) |
| Line lattice of rank 91, Smith form $1^{48}\oplus7^{38}\oplus49^5$ | **`VERIFIED`**, exact | [Lattice](../checks/fable_audit_w13_p09_p16_check.py#L1480-L1493) |
| $p_a=8,9$ lie on quadrics and $p_a=6,7$ on cubics; reducible quadrics carry nothing; a cone gives only $p_a=9$ | **`VERIFIED`**, derived | *P11 L119-L184* *(private archive)* |
| Sextic residuals $O_s$ are smooth of genus 9 | **`VERIFIED`**, exact | *P11 L186-L252* *(private archive)* · [$O_s$](../checks/fable_audit_w13_p09_p16_check.py#L1509-L1537) |
| Pure-line residuals: the census of 13,377 and 21 quadrics, nine orbits, smooth residuals | **`VERIFIED`**, exact | *P11 L254-L296* *(private archive)* · [Reguli](../checks/fable_audit_w13_p09_p16_check.py#L1538-L1579) · [Orbits](../checks/fable_audit_w13_p09_p16_check.py#L1580-L1638) · [Smoothness](../checks/fable_audit_w13_p09_p16_check.py#L1639-L1651) |
| No repeated residual components | **`VERIFIED`** for lines, derived; for other components N3 uses the classification instead of Salberger | *P11 L298-L318* *(private archive)* |
| Mixed residuals with $p_a=8,9$: `OPEN` | **Closed here**: none exists (N3) | *P11 L320-L355* *(private archive)* · [Closure](../checks/fable_audit_w13_p09_p16_check.py#L1652-L1666) |
| Octics off quadrics with $p_a\le7$; rational, elliptic and genus-two octics | **`OPEN`**, agreed | *P11 L548-L568* *(private archive)* |
| Projection, Wronskian and characteristic-29 sections | Read, not replayed; no verdict depends on them | *P11 L357-L546* *(private archive)* |

### 4.3 W13-P12

| Claim | Verdict | Evidence |
|---|---|---|
| $P_5$, $P_7$, $P_{11}$, $P_{13}$ in the Newton ansatz $e_2=ae_1^2$, $e_3=be_1^3$ | **`VERIFIED`**, exact | *P12 L24-L114* *(private archive)* · [Ideals](../checks/fable_audit_w13_p09_p16_check.py#L1672-L1716) |
| Unit ideals at 5, 11, 13, with $\operatorname{Res}=5633=43\cdot131$ at 11; $I_7=\langle b-2a+1,\ 7a^3-7a^2+1\rangle$ | **`VERIFIED`**, exact; the manifest preflight already states it | *P12 L116-L162* *(private archive)* · [Preflight](w13_56pro_swarm_manifest_astra.md#L79-L79) · [Novelty check](../checks/fable_audit_w13_p09_p16_check.py#L1744-L1754) |
| The coefficient of $q^m$ in $P_{4m+1}$ is $(-1)^m(4m+1)$, so $n\equiv1\pmod4$ never works | **`VERIFIED`**: Waring's formula on hand, exact for $n\le25$ | *P12 L164-L185* *(private archive)* |
| No intermediate case between full containment and a finite intersection | Read, not replayed | *P12 L205-L233* *(private archive)* |
| The plane $e_1=0$: $P_p=\pm p\,e_3R_p$; the residual of degree $p-3$, genus $(p-4)(p-5)/2$, square $-2(p-3)$, orbits $p^3$ | **`VERIFIED`**, exact; not new (Shioda, Lemma 11) | *P12 L235-L476* *(private archive)* · [Plane residuals](../checks/fable_audit_w13_p09_p16_check.py#L1717-L1743) |
| $X_5$: lattice, 125 conics, no cubic, 75 plane quartics, 4,750 classes with $p_a=1$ and 2,250 with an integral member | **`VERIFIED`**, exact, given Degtyarev | *P12 L576-L772* *(private archive)* · N4 |
| $(4,-6)$, "Search not closed" | **Closed here** (N4) | N4 |
| Plane quintics are hyperplane sections; nonplanar quintics exist | **`VERIFIED`**, derived and read | *P12 L776-L809* *(private archive)* |

### 4.4 W13-P13

| Claim | Verdict | Evidence |
|---|---|---|
| Realization: every eligible function field has a smooth model | **`VERIFIED`**, derived; standard normalization | *P13 L118-L256* *(private archive)* |
| Places, forms and the eventual Riemann–Roch formula match the archive's definitions | **`VERIFIED`**, derived | *P13 L260-L647* *(private archive)* |
| Comparison, with the genus-0 and genus-1 controls | **`VERIFIED`**, derived | *P13 L651-L735* *(private archive)* |
| R8 with the printed constants | **`VERIFIED`** on paper | *P13 L739-L791* *(private archive)* |
| The Lean declarations | **`REFUTED`** as printed; repaired (N6) | *P13 L795-L1017* *(private archive)* · [Replay stage](../checks/fable_audit_w13_p09_p16_check.py#L2173-L2232) |
| The starter checks: $x^5-x+1$ squarefree, gaps $\{1,3\}$ | **`VERIFIED`**, exact | *P13 L1021-L1037* *(private archive)* |
| Kernel closure of R8 | **`OPEN`**, agreed | *P13 L1041-L1067* *(private archive)* |

### 4.5 W13-P14

| Claim | Verdict | Evidence |
|---|---|---|
| Newton-basis criteria, gcd invariance, local surjectivity | **`VERIFIED`**: standard; the Newton tables and gcd 1 of both controls exact | *P14 L54-L246* *(private archive)* · [Controls](../checks/fable_audit_w13_p09_p16_check.py#L2520-L2544) |
| Degree at most 2, coordinate-linear cases, shears that make both partial degrees equal the total degree | **`VERIFIED`**, derived; the first two are in Modules 86 and 89 | *P14 L252-L354* *(private archive)* |
| Every rational cubic has an integer collision | **`VERIFIED`** (N5) | *P14 L358-L624* *(private archive)* |
| $X+(X+Y)^3$ is onto $\mathbb Z$; the Cantor-type quartic is injective and nonnegative, with 81 distinct values, least 0 and largest 2664 on $[-4,4]^2$ | **`VERIFIED`**: derived, exact on $[-30,30]^2$ | *P14 L626-L749* *(private archive)* · [Controls](../checks/fable_audit_w13_p09_p16_check.py#L2520-L2544) |
| Counting, branch and `FewIfBelow` criteria | Read; the leaves they feed stay conditional | *P14 L751-L1069* *(private archive)* |
| A signed bijection of degree at least 4; the three-premise arrow; $31\to30$ | **`OPEN`**, agreed | *P14 L1174-L1260* *(private archive)* · [Leaves](../../statements_only/statements_only/FueterPolyaConjecture.lean#L267-L280) |

### 4.6 W13-P15

| Claim | Verdict | Evidence |
|---|---|---|
| Relative abc from Fields, Vojta or both | **`OPEN`**, agreed | *P15 L1-L30* *(private archive)* |
| The coefficient-patching route fails; the endpoints $k=\mathbb Q$ and $k=F$; the relative different of $\mathbb Q(\sqrt5,\sqrt q)$ | **`VERIFIED`**: derived, with the exponent comparisons and discriminants exact | *P15 L34-L497* *(private archive)* · [Relative abc](../checks/fable_audit_w13_p09_p16_check.py#L2677-L2705) |
| Vojta on $\mathbb P^1$ minus three points with $\varepsilon=1/(s+2)$ | **`VERIFIED`**: derived, the slope identity exact; equation (9) refuted (section 3) | *P15 L501-L847* *(private archive)* · [Vojta](../checks/fable_audit_w13_p09_p16_check.py#L2706-L2726) |
| Tower chains (23) and (24): $K_V<\operatorname{tower}_7(d+s)\le\operatorname{tower}_{100(d+1)}(d+s)$ | **`VERIFIED`**: derived, the inequalities exact on grids of $(d,s)$; the response's $\operatorname{tower}_{11}$ is also valid | *(23) L930-L942* *(private archive)* · *(24) L973-L1011* *(private archive)* · [Towers](../checks/fable_audit_w13_p09_p16_check.py#L2727-L2766) |
| Szpiro from $\mathsf{Field}_{36}$ and rational abc for $q\ge5$, and from Vojta and the same tail | **`VERIFIED`** on paper: exponent algebra exact, the Tate–Ogg step (21) and the divisibility (26) read | *P15 L851-L1216* *(private archive)* |
| `HeightConjecture` reduces to its first conjunct | **`QUALIFIED`** (section 3) | *P15 L1220-L1545* *(private archive)* |
| The Legendre proxy, $0.418$ to $0.535$ | **`VERIFIED`**, numerical | *P15 L1619-L1661* *(private archive)* · [Legendre](../checks/fable_audit_w13_p09_p16_check.py#L2767-L2793) |

Every literal line of the archive that P15 quotes was matched at its stated position. [Literal lines](../checks/fable_audit_w13_p09_p16_check.py#L2588-L2635)

### 4.7 W13-P16

| Claim | Verdict | Evidence |
|---|---|---|
| The six arrows among T, G, E, alone or with the four companions | **`OPEN`**, agreed | *P16 L1-L40* *(private archive)* |
| (1): above the `LargeImageAbove` threshold, no non-CM elliptic curve has a rational point of order $p$ | **`VERIFIED`**, derived; that $\mathrm{SL}_2(\mathbb F_p)$ fixes no nonzero vector is exact | *P16 L214-L253* *(private archive)* · [Cartan](../checks/fable_audit_w13_p09_p16_check.py#L2860-L2894) |
| (2) over totally real fields, (3) from `HeightGap`, (4) a plane relation after a bounded extension | Read, not replayed | *(2) L368-L450* *(private archive)* · *(3) L712-L769* *(private archive)* · *(4) L613-L708* *(private archive)* |
| Non-split Cartan subgroups at 5, 7, 11, 13: orders $p^2-1$, norm-one subgroups $p+1$; commutators give every unipotent | **`VERIFIED`**, exact | *P16 L288-L366* *(private archive)* · [Cartan](../checks/fable_audit_w13_p09_p16_check.py#L2860-L2894) |
| Genera of $X_1(p)$ and $X(p)$ | **`VERIFIED`**, exact | [Modular curves](../checks/fable_audit_w13_p09_p16_check.py#L2895-L2905) |
| The test curve $y^2+(x^3+x^2+x+1)y=-x^2-x$: $\operatorname{disc}=2^{12}\cdot277$, total degree 4, height sum 0, `conductorSize` $1+\log277$ | **`VERIFIED`**, exact | *P16 L865-L989* *(private archive)* · [Test curve](../checks/fable_audit_w13_p09_p16_check.py#L2906-L2930) |
| 31 generators, 10 derived files, conditional 30 | **`VERIFIED`**, exact | *P16 L993-L1083* *(private archive)* · [Graph stage](../checks/fable_audit_w13_p09_p16_check.py#L3018-L3081) |

Every literal line of the archive that P16 quotes was matched at its stated position. [Literal lines](../checks/fable_audit_w13_p09_p16_check.py#L2799-L2830)

---

## 5. Novelty

Each item was compared with the prompt and its controls, the manifest preflight, the *post-pin* audits and the wiki pages at the last check.

- **New and verified here:** N1's completion of the automorphism proof and its consequence for the W14 `QUALIFIED` item; the first audit of P09's torsion, $K$-points, CM and isogeny claims; N3; N4; N5 as an audited theorem; N6's Lean replay.
- **Already known:** P12's ideals are the manifest [preflight](w13_56pro_swarm_manifest_astra.md#L79-L79), and its plane residuals are Shioda's Lemma 11. The Jacobian splitting, the bad ideals and the nine Euler rows of P09 appear in the *post-pin* audit of W14-P11, which took them from the unaudited P09 snapshot. The 54 points above 29 are the census count over $\mathbb F_{29}$. R8 and the minimum 31 are in the [dependency-graph page](../../wiki/pages/01-dependency-graph.md).
- **Wiki:** no page names W13-P09 or W13-P11 to W13-P16, and none states the 14,406 octics, $\operatorname{Aut}(C_s)=S_4$, the torsion of $J(C_s)$, the quintic result or the cubic collision theorem.

## 6. Literature

| Reference | Used for | Checked |
|---|---|---|
| A. Degtyarev, "Lines generate the Picard groups of certain Fermat surfaces", J. Number Theory 147 (2015), arXiv:1305.3073 | Lines generate $\operatorname{Pic}$ of the Fermat surface of degree $m$, $\gcd(m,6)=1$: N4, and the lattice of $X_7$ | Abstract and first pages |
| M. Schütt, T. Shioda, R. van Luijk, "Lines on Fermat surfaces", arXiv:0812.2377 | The same for $m\le100$ prime to 6 | Abstract |
| T. Shioda, J. Math. Sci. Univ. Tokyo (2015), Lemma 11 | P12's plane residuals | The lemma |
| C. Böhning, H.-C. Graf von Bothmer, P. Sosna, Adv. Math. 243 (2013), arXiv:1206.1830, Prop. 4.12 | 50 elliptic quintics on $X_5$ invariant under the free $\mathbb Z/5$ action | The proposition |
| P. Salberger, Proc. London Math. Soc., Theorem 9.4 | P11's repeated nonline residuals | Not checked (HTTP 403); N3 does not use it |

---

## 7. Verifier execution and receipts

```sh
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w13_p09_p16_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w13_p09_p16_check.py --selftest
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w13_p09_p16_check.py --stage x5 --checkpoint ckpt.json
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w13_p09_p16_check.py --stage all --checkpoint ckpt.json --resume
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w13_p09_p16_check.py --emit-lean DIR
```

| Item | Value |
|---|---|
| Interpreter and libraries | Python 3.14.6, SymPy 1.14.0, mpmath 1.3.0, ground types `python` |
| Result line | `PASS`, `stage=all`, `runtime=4.10s`, `maxRSS=174.2MB`, wall `4.43 s`, exit `0`, load average 5.1 |
| Second run | `runtime=4.07s`, wall `4.31 s`, exit `0`, same result digest |
| Result digest | `4dbde24a0503083266d951233f77c321002f62ebd4835ef61d5ece2246663928` |
| Stage times | custody `0.009`, p09 `0.400`, p11 `0.844`, p12 `0.345`, x5 `2.029`, p13 `0.001`, p14 `0.375`, p15 `0.022`, p16 `0.067`, graph `0.004` s; every stage runs under a 15-second alarm |
| `--selftest` | `CHECKPOINT_RESUME_ROUNDTRIP_OK`, wall `4.34 s`, exit `0`: a stage is computed, reused, and a foreign checkpoint is refused |
| Checkpoint and resume | `--stage x5 --checkpoint` in `2.00 s`; then `--stage all --resume` reports `[STAGE x5] RESUMED`, `runtime=2.04s`, the same result digest |
| Mutations | 82 deliberately wrong variants rejected per run: custody 11, p09 14, p11 8, p12 3, x5 4, p13 3, p14 11, p15 14, p16 10, graph 4 |
| `--emit-lean` | `W13P13ReplayVerbatim.lean` (4,134 B, `b0d9673f20fa51b7e5728241365d18938a3e24c20357570b403403beab4c85c2`) and `W13P13ReplayRepaired.lean` (5,106 B, `7947ea06c8e7d41925210a5d0d6554df1c16a5dd9f03ea23db12b4a836709f83`), byte-identical to the replayed files |
| Lean 4.34.1 receipts | Module 75: `PASS`, compile 12.871 s, replay 5.432 s, axiom audit 9.823 s, 88 theorems. Verbatim P13: `FAIL`, two errors at 125:4 and 126:4. Repaired: `PASS`, compile 4.093 s, replay 4.142 s, axiom audit 8.142 s, 8 theorems, standard axioms only, olean `65fb0192302d85afc980fb289e7300b35dbdd4dea5a300ab5c20f6f7df4f92b4`. Toolkit `tools/lean_4341_toolkit.py` `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Custody stage | seven response and seven prompt digests, the manifest, the snapshot register, 16 named archive files and the 41-file tree digest, three kernel modules and the classification report all match; 29 literal anchors in the responses; the hygiene test covers this report and the wiki entry |

The selftest works in a temporary directory. [Driver](../checks/fable_audit_w13_p09_p16_check.py#L3129-L3190) · [Selftest](../checks/fable_audit_w13_p09_p16_check.py#L3193-L3228)

---

## 8. Limits

- N3 rests on the pinned classification of curves of degree at most 6, whose sextic upper bound uses a replayed finite search. N4 rests on Degtyarev's theorem, read and not reproved.
- Smoothness of residual octics is shown by smooth reduction at one prime above 41, 197 and 337, and above 43, 71 and 113, which implies smoothness in characteristic 0.
- P09's modularity question, P11's octics off quadrics with $p_a\le7$, P12's geometric genus of the 2,250 classes, `NoIntPairing` in degree at least 4, relative abc, the stable-height conjunct, the six arrows among T, G, E and the kernel closure of R8 stay `OPEN`.
- N1 and N5 are paper proofs with exact replays of their identities; neither is formalised. N6's hypotheses are not formalised, and their consistency with the archive's definitions was not tested in Lean.
- The verifier holds the Lean receipts as constants and does not run Lean. Restricted implications (2) to (4) of P16, the height-file reductions of P15 and the sections marked "read" above were not replayed. The responses' attachments were not used.
