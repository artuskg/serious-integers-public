# Opus audit · Wave 15R P0 Batch A (`W15R-01`–`W15R-05`, Lanes D and A)

**Auditor.** Opus 5.5, cross-family review sub-agent, 11 December 2026. **Scope.** The five `5.6 Pro` responses of Lane D (01–04) and Lane A (05), scored against the Rival A / Rival B decision table of the [manifest](w15r_p0_reset_manifest_astra.md#L38-L44). **Custody.** All 5 responses, 5 prompts and the TAR match their pinned sizes and SHA-256 (§7). The audit started at `d76f0fb`; HEAD at freeze is `820c2c5`, seven commits later, and none of them changes an audited input. **Verifier.** [`opus_audit_w15r_01_05_check.py`](../checks/opus_audit_w15r_01_05_check.py#L1-L29): 9 stages, **PASS 9/9 in 0.88 s**; `--selftest` **19/19** in 0.99 s. Privacy scan of all deliverables: **0 hits**.

## Bottom line

- **Scoreboard.** 02 **RIVAL A** · 03 **RIVAL B** (literal, no information gain) · 04 **RIVAL B** (literal, no information gain) · 05 **RIVAL B** (weak form; strong form and score OPEN) · 01 **DISCRIMINATES NEITHER**. New information comes from rows 02 and 05. Rows 03 and 04 score on archive literals that were known when the manifest was written.
- **02 is sound.** $E_2:y^2=x^3-x+256$ has dyadic slope **7/8**, not 3/4. Both bounds were re-derived and the lower certificate recomputed exactly; $2^3\omega^{\otimes4}$ is rejected. $E_3:y^2=x^3+27x+18$ has slope **5/6** $=(7+\mathrm{Sw}_3)/12$, an instance of Fable's W13 law N1 (type IV, $d=7$), so not new.
- **05: one pseudonorm, or a collision?** A collision. At $O=\mathbb Q[t]_{(t)}$, with the morphism, the boundary $D=V(t)$ and the tensor $dt/t$ all retained, the logarithmic receiver accepts and the ordinary receiver rejects. So no single ball built from those inputs recovers both. Derived in this audit: at every valuation ring, the ordinary span of top forms equals the unit-witness logarithmic cone (§3.1). PLAN.md already queues it for Lean as P0-3 Part 3A. The response's two "independent" primitives are therefore one construction with two witness domains. Its "score 2" is not proved under either consistent way of counting witness domains.
- **Decisive next holdout (computed, first isolated in this audit).** $E_4:y^2=x^3-x+4$ has the same Tate and Swan data (III, 6, 5, 3) as $E_0$ and $E_2$ but $v_2(j-1728)=8$, and the 7/8 chart breaks on it (§3.2). PLAN.md queues it as P0-1 and the W16-6P1 prompt is written; escalate to Fable 5.2 max as P0.
- **Not new.** 01's $\psi$ theorem is MW1 and its abc bridge is Module #90. `DivisorAckermannBounds → DivisorForms` is already Lean-proved. The $T_6$ sandwich is W10-05, $8\omega^{\otimes4}$ is atlas SI-04(b), and $c_{16}<4$ is a manifest control.

## 1. Scoreboard under the manifest's exact cuts

| Row | Manifest cut | Verdict | Reason |
|---|---|---|---|
| 01 | A growing normalized gap cuts A; a derived disc bound cuts the need for another sign theorem; an arithmetic transfer must pass rational abc | **DISCRIMINATES NEITHER** | No normalized gap: the archimedean placewise defect becomes a unit at every finite place after normalization, as the response concedes. No disc bound: the positive-genus arm stays OPEN at bounded adelic splittings. The abc transfer is Module #90's and needs the OPEN adelic sign theorem. The response's "Rival B survives" means only that no cut fired. |
| 02 | $2^3\omega^4$ distinguishes 7/8 from 3/4; the triadic proof tests the invariant | **RIVAL A** | $\alpha(E_2)=7/8$, so $2^3\omega^{\otimes4}$ is not integral while $2^4\omega^{\otimes4}$ is. Only the global-CM realization of B is cut: $E_2$ is 2-adically near $j=1728$. |
| 03 | Sign reversal cuts the one-counter model; split versus nonsplit cubics test the refinement; a forceable stage or a pair of compatible recurrences decides necessity | **RIVAL B** (literal, no information gain) | $(+3,-1)$ holds in the archive and was B's preregistered prediction. The J-clauses are Lean-proved consequences of the fixed-level clauses, so the $-1$ compares padded consequences. The refinement is OPEN. Necessity is undecided: the claimed pair of recurrences is unverifiable, and no archive constant is forceable (§3.3). |
| 04 | A missing action or intermediate inequality cuts A's causal attribution; a typed transfer and an independent binding example can separate mechanisms | **RIVAL B** (literal, no information gain) | No source defines the carrier of (7.1), so the cut fires. No typed transfer exists: `constantZero` is unary, the relative coefficients bivariate. $40+120$ is a one-line identity, the sandwich is W10-05, and `RelativeAt` is monotone padding. |
| 05 | A collision preserving all allowed inputs cuts the primitive; four natural equivalences cut the extra-primitive requirement | **RIVAL B** (weak form) | The `dt/t` collision retains morphism, boundary and tensor, so by the prompt's own rule it cuts A's input category. Whether a second primitive is needed, and the score, depend on how witness domains are counted (§2, §3.1). |

## 2. Row audits

### W15R-01 · Function-field DiscMordell and slope one → DISCRIMINATES NEITHER

| Claim (response label) | Audit | Evidence |
|---|---|---|
| Line identity $H_{\rm root}=C_{\log}-\deg R_{\rm away}/d$, equality exactly for Belyi maps (*L100-L221* *(private archive)*, PROVED) | **VERIFIED**: elementary log Riemann–Hurwitz | All three rows of *L223-L235* *(private archive)* recomputed as (3, 5, 3, 3, 0), (3, 7, 3, 5, 2) and (6, 9, 6, 7, 1), plus $t^n$ for $n\le8$ ([verifier](../checks/opus_audit_w15r_01_05_check.py#L202-L242)) |
| No coefficient below one, via $f_n=t^n$ (*L237-L271* *(private archive)*, REFUTED) | **VERIFIED** | $H=C_{\log}=n$ at fixed complexity 3 |
| Raw slope one fails when $C_{\log}<0$ (*L273-L299* *(private archive)*, *L595-L615* *(private archive)*, REFUTED) | **VERIFIED** (elementary) | A constant map, or a constant stable pair over $\mathbf P^1$, has $S=\varnothing$ and $C_{\log}=-2$. The printed bound then holds only through its intercept. |
| $0\le\deg\mathbb L_\sigma\le 2b-2+s_B$ for the stable marked section (*L355-L438* *(private archive)*, PROVED) | **VERIFIED, not new**: this is MW1 | [MW1 in the record](../wave-06/josebrox_repo_recheck_astra.md#L105-L105) |
| Collision multiplicities add $\sum_b c_b$; diagonal and four-point equality (*L440-L517* *(private archive)*, PROVED) | **VERIFIED** (standard) | Each blowup on $\sigma$ lowers $\sigma^2$ by one. The diagonal of $C\times C$ has $\sigma^2=2-2h$. $\psi$ on $\overline{\mathcal M}_{0,4}$ has degree one. |
| Base-change different (*L519-L593* *(private archive)*, PROVED) | **VERIFIED** | Checked on $t\mapsto t^2$ and $t\mapsto t^2+2$ |
| Placewise unit balls not determined by Euler/$\psi$ data (*L686-L791* *(private archive)*, REFUTED) | **VERIFIED** in its archimedean, unnormalized scope. The response itself shows that the gap vanishes after normalization (*L793-L815* *(private archive)*). | The Weierstrass expansions $X\sim u^{-2}$, $Y\sim-2u^{-3}$ are replayed. Not a manifest cut. |
| Positive-genus disc arm (*L817-L829* *(private archive)*, OPEN) | **AGREE: OPEN** | First missing step: uniformly bounded, base-change-compatible adelic splittings of the principal-part maps |
| abc bridge: diffHeight $=\log c$, conductor $=\log\operatorname{rad}(abc)$, conditional implication (*L855-L938* *(private archive)*, PROVED); adelic sign theorem (*L940-L964* *(private archive)*, OPEN) | **VERIFIED, not new**: this is Module #90. **AGREE** that the sign theorem is OPEN. | 7 primitive triples checked. Module #90 also shows that the literal archive constant `tower 3 (12n+90)` lies below $\exp(\mathrm{ack}(16,s+5))$, which leaves finite integer tests ([#90](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L30-L32)). |

The response gives a positivity theorem only for the stable $\psi$-line (MW1). It gives none for the native disc arm, and no normalized gap. The algebraic collision mechanism raises the disc scale and the stable $\psi_x$-degree by the same $m$ (*L809-L815* *(private archive)*).

Its final gate (*L968-L998* *(private archive)*) declares that Rival B survives and cuts a stronger realization of A, a uniform pointwise unit-ball comparison. The manifest's cut needs a growing normalized gap, which the response says it did not produce (*L1021-L1029* *(private archive)*). Neither manifest cut fires.

### W15R-02 · Intrinsic wild logarithmic different → RIVAL A

| Claim | Audit | Evidence |
|---|---|---|
| $E_2$: type III, $(v\Delta,f,\mathrm{Sw})=(6,5,3)$, $j=-1728/442367$, non-CM (*L276-L335* *(private archive)*) | **VERIFIED** | Tate steps on the shifted model ($b_2=12$, $b_8=3068$). $j\notin\mathbb Z$. |
| $E_3$: type IV, $(7,5,3)$, $j=7776/5$ (*L337-L385* *(private archive)*) | **VERIFIED** | $b_6=72$, $b_8=-729$ |
| Upper cover $\alpha(E_B)\le7/8$ for $B\in\{0,2^8\}$ (*L426-L545* *(private archive)*) | **VERIFIED** | Hand re-derivation. (5.1) and (5.3) are exact identities, and (5.2) is exact modulo $tC-B$ ([identities](../checks/opus_audit_w15r_01_05_check.py#L380-L391)). The rates $3/4+s$ and $1-s$ are replayed on a 1/32 grid and meet only at $s=1/8$ ([rates](../checks/opus_audit_w15r_01_05_check.py#L419-L426)). |
| Lower certificate for $E_0$ and $E_2$ (*L549-L749* *(private archive)*) | **VERIFIED**. One implicit step is supplied below. | Printed $A_0,B_0,A_{256},B_{256}$ equal the exact recomputation. Hulls (0,2)→(8,0)→(19,0) and (0,16)→(4,2)→(12,0)→(24,0). $[u^4]=1028$ and $[u^{12}]=-7(72q^2+1)$. Residual $T^2+1$. ([verifier](../checks/opus_audit_w15r_01_05_check.py#L393-L412)) |
| $2^3\omega^{\otimes4}$ not integral; $k_4=4$ is the first split from 3/4 (*L1136-L1173* *(private archive)*) | **VERIFIED** | $24<28$, and $m=4$ is the least $m$ with $\lceil7m/8\rceil\ne\lceil3m/4\rceil$ |
| $\alpha(E_3)=5/6$ (*L939-L1089* *(private archive)*) | **VERIFIED, not new** | Hull (0,2)→(3,0), three rates of 5/6 and six distinct basis values ([verifier](../checks/opus_audit_w15r_01_05_check.py#L427-L434)). Equals [Fable N1](../wave-13/fable_audit_w13_p01_p06_swarm.md#L44-L56), row IV, $d=7$, $\mathrm{Sw}_3=3$. |
| Controls 5/4 and 1/4 (*L755-L935* *(private archive)*) | **VERIFIED** | Hulls, rates and bases ([verifier](../checks/opus_audit_w15r_01_05_check.py#L435-L442)). They match atlas `WILD` and [#77/#82](w15r_p0_reset_manifest_astra.md#L53-L53). |
| Logarithmic codifferent (2.1)–(2.2) and base-change law (3.1)–(3.3) (*L59-L270* *(private archive)*) | **VERIFIED but definitional** | (2.2) restates `IsIntegralForm` as membership in an ideal, and (3.1) defines $\mathfrak d_{\log}$ as the discrepancy. Neither predicts a slope independently. |
| No two curves share Swan/Tate data but differ in slope (*L1132-L1132* *(private archive)*) | **AGREE**; the decisive test is $E_4$ (§3.2) | |

**The implicit step.** Over $\mathbb F_2$ the residual $T^2+1=(T+1)^2$ is a square. On its own it does not give a single eight-dimensional branch. Two facts close the gap:
- $P_0$ and $P_{256}$ are irreducible over $\mathbb Q(q)$. This is checked by bivariate factorization and independently by irreducible specializations at $q=3,5,7$. Hence $F=\mathbb Q(q,u)$, and every slope $-1/4$ root extends the Gauss valuation with $w(u)=1/4$.
- Then $q=v^2/u^5$ is a unit, which forces $w(v)=5/8$. So $e\ge8$, and the length-8 segment is one totally ramified branch.

The chain $w(t)=1/2$, $w(t^2-2)=2$, $w(N)=17/8$, $w(Du)=9/8$, $w(Dv)=3/2$ then gives $w(Du/u)=w(Dv/v)=w(Dq/q)=7/8$. The perturbation term has value $13/2$ ([verifier](../checks/opus_audit_w15r_01_05_check.py#L340-L359)).

**Verdict scope.** The manifest cut fires: 7/8 rather than 3/4. What is cut is "the extra 1/8 needs global CM". $E_2$ sits at $v_2(j-1728)=20$, and its perturbation is invisible at every critical weight, so a near-CM refinement of B survives. The response's own checker (SHA-256 `17757afa…`) is not in the repository.

### W15R-03 · Mordell levels and jump depths → RIVAL B (literal, no information gain)

| Claim | Audit | Evidence |
|---|---|---|
| $(\Delta_{\rm fixed},\Delta_J)=(19-16,\,23-24)=(+3,-1)$ (*L9-L37* *(private archive)*) | **VERIFIED** from the TAR (`SharpMordellConjecture.lean:592-594, 676-678`), on the same receiver `DivisorFormsAt` with only the bound changed | [archive stage](../checks/opus_audit_w15r_01_05_check.py#L136-L190) |
| Literal roles: `jump^[16]` is a J-count in `UniformMordellCount.lean:19`; levels 11 and 18 are fixed (*L39-L65* *(private archive)*) | **VERIFIED** on the cited rows | archive stage |
| `DicksonElim`: Noetherianity does not end a strictly descending ideal chain (*L85-L91* *(private archive)*, REFUTED) | **VERIFIED** (elementary) | $(x)\supsetneq(x^2)\supsetneq\cdots$ in $k[x]$ |
| `StagedMordell`: depths 22, 23, 23 and 24 from 22 core eliminations, one mark stage and one rational stage (*L105-L131* *(private archive)*) | **VERIFIED** against the literals. The stage story is a model, not a forced derivation. | `SharpMordellConjecture.lean:74-75, 203, 593-594` |
| $J_r(G_c)(b)=(1+c)b+rc^2$; $J_{99}(H_0)(0)=3564\ne7=H_1(0)$ (*L135-L176* *(private archive)*) | **VERIFIED** | $1\le c\le7$, $r\in\{0,1,2,5,99\}$, $b\le5$; the archive `jump` is $G^{[G^{[99]}(b)]}(b)$ |
| $T^3-2$ needs a degree-6 split but no extra J (*L178-L216* *(private archive)*) | **VERIFIED**; the split refinement stays **OPEN** | Eisenstein, discriminant $-108$, group $S_3$. The factor $m[E:F]$ sits outside the bound. |
| $c_{16}=\log(16/\sqrt\pi)=2.2002237793150811505972148101561\ldots<4$ (*L218-L261* *(private archive)*) | **VERIFIED, not new** | The 30-place slack $1.799776220684918849402785189844$ is correctly rounded. Manifest [analytic-loss control](w15r_p0_reset_manifest_astra.md#L54-L54). |
| Two recurrence trees reproduce all 19 envelope shapes (*L131-L133* *(private archive)*, *L313-L321* *(private archive)*) | **UNVERIFIABLE** | The five-file ledger (SHA-256 `e44578f9…`) is not in the repository |

**Why the $-1$ carries no information.** The verified Lean module `DirectArrow_Fable_RemainingArchive` proves `sharpMordell_divisorForms_of_divisorAckermannBounds : DivisorAckermannBounds → DivisorForms` ([theorem](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L374-L387)). Its proof rests on `sharpMordell_ack_le_nestedBound` (first argument $\le21$) and monotonicity of `DivisorFormsAt` in $B$. Both J-clauses are therefore padded consequences of the fixed-level clauses. The "sign reversal" compares two consequences of stronger statements, so it cannot measure a counter. The cut of the one-counter model is literal.

**Link to Module #90.** Level 16 is the level that #90 feeds into rational abc. Its constant $\exp(\mathrm{ack}(16,s+5))$ already exceeds `tower 3 (12n+90)`. An independent cross-check (§3.3) shows that even $\mathrm{ack}(4,n+5)$ does. The abc side therefore leaves at least 12 Ackermann levels of slack and cannot force 16 or 19. No forceable stage exists in the archive constants, consistent with B's padded envelopes.

### W15R-04 · Relative abc and the six-layer envelope → RIVAL B (literal, no information gain)

| Claim | Audit | Evidence |
|---|---|---|
| `RelativeAt (r n C E)`: $C=T_2(H)$ is passed before $E=T_1(H)$, and $H=Q^2$ (*L50-L59* *(private archive)*) | **VERIFIED** (`AbcInequalityRelative.lean:25-36`) | archive stage |
| Fixed degree $T_2(Q^2)$, all-degree $T_3(Q^{d+1})$ (*L124-L150* *(private archive)*) | **VERIFIED** (`AbcInequalityFields.lean:57-68`) | Fixed ⇒ all-degree is already exported in Lean ([W4L](../wave-04L/gateb_lean_audit_w4Le_astra.md#L120-L120)) |
| Nine copied definitions identical (*L57-L58* *(private archive)*) | **VERIFIED** for the 34 lines `EffectiveFaltingsCosets.lean:322-355` = `FueterPolyaConjecture.lean:48-81`. The quoted concatenation SHA-256 `a6535df0…` is **NOT REPRODUCED** under any tested joining convention; its convention is unstated, so it is unverifiable, not refuted. | archive stage |
| Monotone padding of `RelativeAt`. Over $\mathbb Q$ only $C$ survives; over $\mathbb Q(i)$, $E$ is visible (*L61-L120* *(private archive)*) | **VERIFIED** | |
| Factorizations; bit lengths 736 and 1973 (*L152-L173* *(private archive)*) | **VERIFIED** | `factorint`, exact integers |
| Model S and Model L, $r!\,(r+1)(r+2)(r+3)=(r+3)!$, equivalent when all compatibility data are kept (*L177-L235* *(private archive)*, PROVED) | **VERIFIED** (elementary) | Count checked for $r\le7$ |
| $40+120$ product with no factor swap (*L277-L329* *(private archive)*) | **VERIFIED** (a one-line identity) | $r,n\le5$ |
| Construction inequality (7.1) and saturation inequality (7.2) (*L333-L375* *(private archive)*, OPEN) | **AGREE: OPEN**. No source defines the carrier $\mathcal U_{r,n}$. | This is the manifest's "missing intermediate inequality" |
| $2^x<D(x)<2^{3008x^9}$ (*L379-L505* *(private archive)*) | **VERIFIED**: the proof is checked and every intermediate bound is exact at $x=1,2,3$ | Bit lengths 2050, 75519, 1078947 ([verifier](../checks/opus_audit_w15r_01_05_check.py#L520-L564)) |
| `constantZero` unfolding and $T_6(v+4)<Z(k)<T_6(v+5)$ (*L509-L746* *(private archive)*) | **VERIFIED, not new** | The unfolding matches L322-355. Arithmetic sub-steps checked: $300003<2^{19}$, $4096\cdot20^9<2^{57}$, $58+36q<q^2$ for $q>38$. [W10-05](../wave-10/fable_audit_w10_05_06.md#L144-L144). |
| $3+1+2$ layers and the perturbation analysis (*L750-L789* *(private archive)*, PROVED) | **VERIFIED** | $M^4=T_2(B_0+2)$, and $L<M((M+1)M+1)<M^4$ for $M\ge2$ |
| `constantZero` forces no relative-abc coefficient (*L793-L828* *(private archive)*) | **AGREE** | Type mismatch: $\mathbb N\to\mathbb N$ against $(r,n)\mapsto(C,E)$ |
| The response's verifier and log (SHA-256 `cd4811d7…`, `1238e86d…`) | **UNVERIFIABLE** | Not in the repository |

The manifest cut fires: no source defines the carrier of the construction inequality (7.1). **Link to Module #90:** the abc and constant chains have tower depths 2, 3 and 6, strictly below every Ackermann level the Mordell side uses (§3.3). A typed transfer therefore cannot read a tower depth off the Mordell constants.

### W15R-05 · One pseudonorm and four predicates → RIVAL B (weak form)

| Claim | Audit | Evidence |
|---|---|---|
| Four exact equivalences (*L132-L323* *(private archive)*) | **VERIFIED** against the archive text | `SharpMordellConjecture.lean:91-93, 407-414`, `BombieriLangHeights.lean:156-159`, `HeightConjecture.lean:153-162` |
| `IsLogarithmic` is not additive: $\alpha^{\otimes2}+\beta^{\otimes2}\ne c\,(d\log u)^{\otimes2}$ (*L329-L387* *(private archive)*) | **VERIFIED** | No $(c,a,b)$ solves the system. The mutation $(\alpha+\beta)^{\otimes2}$ is solvable. |
| `dt/t` collision at $O=\mathbb Q[t]_{(t)}$, with $D=V(t)$ retained (*L391-L485* *(private archive)*) | **VERIFIED** as stated | Log accepts; the ordinary span and the unit-witness cone both reject |
| `dt` not globally logarithmic; rank-2 separation; Jacobians; $\rho_2(1/2)=4/3$ (*L487-L585* *(private archive)*, *L713-L766* *(private archive)*) | **VERIFIED** | |
| Inclusion square for $8\omega^{\otimes4}$ (*L625-L709* *(private archive)*) | **VERIFIED, not new** | Atlas [SI-04(b)](../../calibration/ATLAS.md#L23-L23) |
| Primitives L and O are independent operations (*L80-L128* *(private archive)*, PROVED) | **REFUTED on top forms**, the only place the archive applies `RegularOn` | §3.1: O is L with witness domain $(O^\times)^g$ |
| "At least two integral operations are necessary"; score $4-2=2$ (*L770-L814* *(private archive)*, PROVED) | **NOT PROVED** under either accounting (below) | |

**Answer to the batch question.** One pseudonorm built from the declared inputs does not recover all four predicates: there is a collision. At $O=\mathbb Q[t]_{(t)}$, with the morphism $\mathbb Z\to\mathbb Q\to\mathbb Q(t)$, the boundary $D=V(t)$ and the tensor $dt/t$ all retained, `IsLogarithmic` accepts and the ordinary receiver rejects. By the prompt's rule, "a pair of indistinguishable legal inputs with opposite required answers cuts that input category" ([prompt](web_ui_prompts/prompt_w15r_05_56pro_one_adelic_pseudonorm_four_predicates.md#L10-L10)). This confirms B's weak forecast: forgetting the receiver class loses a receiver.

**Where the response overclaims.** The prompt lets B prove its strong forecast with an obstruction that retains the boundary ([prompt](web_ui_prompts/prompt_w15r_05_56pro_one_adelic_pseudonorm_four_predicates.md#L12-L12)), and `dt/t` is such an obstruction. But by §3.1 the ordinary span of top forms is primitive L itself with witness domain $(O^\times)^g$. The two "independent operations" are one construction with two witness domains. The score then depends on how witness domains are counted:
- **As typed source data.** This is how the response treats $\mathrm{cl}(A)$, $K$ and the boundary-admissible tuples (*L790-L796* *(private archive)*). One operation then recovers all four predicates, the score is $4-1=3$ (Rival A's preregistered number), and the manifest's "four natural equivalences" cut fires against B's strong form.
- **As modes**, under the prompt's anti-dispatch rule ([prompt](web_ui_prompts/prompt_w15r_05_56pro_one_adelic_pseudonorm_four_predicates.md#L18-L18)). The collision does force at least two modes, so B's strong forecast holds. But the response's own construction then counts three witness domains of L plus O, four primitives, so it scores 0, and 2 becomes only an upper bound.

Either way "exactly two independent primitives, score 2" is not proved. The strong form and the score await a ruling on how witness domains count.

The remaining mathematical question is sharp. Read the boundary datum as "units required off $D$". Then `smoothMultipliers` is the $D=\varnothing$ specialization, while `IsLogarithmic` needs the degenerate boundary $D=V(0)$ (everything marked).

## 3. New results and cross-checks

### 3.1 Unit-witness lemma [derived, first stated in this audit]

**Statement.** Let $K/L$ be finitely generated in characteristic 0 with transcendence degree $g$, so $\bigwedge^g_K\Omega_{K/L}$ is a $K$-line. Let $O\subseteq K$ be any valuation subring, of any rank. Then for $\xi$ on that line, `RegularOn L O ξ` holds exactly when $\xi=c\,d\log u_1\wedge\dots\wedge d\log u_g$ for some $c\in O$ and units $u_i\in O^\times$.

**Proof.**
1. Reverse direction: $c\,d\log u_1\wedge\dots\wedge d\log u_g=c\,(u_1\cdots u_g)^{-1}\,du_1\wedge\dots\wedge du_g$, which is a single admissible summand because each $u_i$ is a unit.
2. Forward direction: for $f\in O$, take $u=f$ if $f$ is a unit and $u=1+f$ otherwise. Then $u\in O^\times$ and $du=df$. So every summand $a\,df_1\wedge\dots\wedge df_g$ equals $(a\,u_1\cdots u_g)\,d\log u_1\wedge\dots\wedge d\log u_g$.
3. Write the summands as $\gamma_j\theta$ for a basis $\theta$ of the line. Some $\gamma_j\ne0$ has least value, because the value group is totally ordered. That summand absorbs the others, since each ratio $\gamma_i/\gamma_j$ lies in $O$.
4. If every $\gamma_j$ is 0, take $c=0$. ∎

**Scope.** The archive applies `RegularOn` through `smoothMultipliers` only to top forms (`TopFormModel`, `HeightConjecture.lean:22, 280`). Its smooth places satisfy $x\in O$ or $x^{-1}\in O$, so they are valuation subrings (`HeightConjecture.lean:157-158`).

**Consequence.** The response's primitive O (*L111-L126* *(private archive)*) equals its primitive L (*L80-L109* *(private archive)*) with $q=g$, $m=1$, twist 1 and admissible set $(O^\times)^g$.

**Relation to the record.** W10 identified `RegularOn` with BMY `formsOn` in dimension one ([W10](../wave-10/astra_w10_bmy_globalmodel_and_arrows.md#L28-L28)). That is a different equivalence. PLAN.md (P0-3 Part 3A) queues this lemma for Lean as "one valuation-cone primitive" for all four predicates. That wording holds when witness domains count as typed data, and not when they count as modes (§2).

**Instances.** The verifier replays the lemma at $O=\mathbb Q[t]_{(t)}$ on 7 functions, plus the finite-sum collapse and $dt=(1+t)\,d\log(1+t)$ ([verifier](../checks/opus_audit_w15r_01_05_check.py#L568-L619)).

### 3.2 The decisive dyadic holdout [computed, first isolated in this audit]

**Data.** $E_4:y^2=x^3-x+4$. After $x=X+1$: $a_2=3$, $a_4=2$, $a_6=4$, $b_2=12$, $b_8=44$. This is type III with $\Delta=-2^6\cdot107$, $f=5$, $\mathrm{Sw}=3$: the same data as $E_0$ and $E_2$. Also $j=-1728/107$, so $v_2(j-1728)=8$, against 20 for $E_2$ ([verifier](../checks/opus_audit_w15r_01_05_check.py#L362-L375)).

**Chart break.** At the forcing weights $w(u)=1/4$, $w(t)=1/2$, the term $B/t$ has value $3/2<2$. Hence $w(t^2-2)=3/2$ rather than 2. The $B$-term of $Du$ has value $1/2$, below the value $9/8$ that $Du$ has on the $E_2$ branch, so the perturbation is no longer invisible. The 7/8 certificate does not transfer, and $\alpha(E_4)$ is **OPEN** ([verifier](../checks/opus_audit_w15r_01_05_check.py#L443-L451)).

**Two outcomes:**
- **$\alpha(E_4)\ne7/8$.** The dyadic slope is not a function of (type, $v(\Delta)$, $f$, Sw), which answers the question W15R-02 §9 leaves open.
- **$\alpha(E_4)=7/8$.** The near-CM refinement of Rival B is cut.

**Follow-up already dispatched.** The W16-6P1 prompt extends this holdout to $E_{2^k}:y^2=x^3-x+2^k$ ([prompt](../wave-16/web_ui_prompts/prompt_w16_6p1_6pro_dyadic_e4_and_wild_slope_law.md#L23-L25)). Its formula $v_2(j-1728)=2k+4$ checks out. Here $j-1728=-46656B^2/(27B^2-4)$, and for $k\ge2$ the denominator has 2-adic valuation exactly 2, so the formula holds. It gives 8 at $k=2$ and 20 at $k=8$, matching $E_4$ and $E_2$.

### 3.3 Level-4 cross-check of Module #90 [derived]

$\mathrm{ack}(4,m)=2\uparrow\uparrow(m+3)-3$; the verifier checks $m=0,1$ from the level-3 closed form. The archive defines `tower 0 x = x` and `tower (h+1) x = 2 ^ tower h x` (`AbcInequalityRationals.lean:28-30`).

Put $X=2\uparrow\uparrow(n+5)$. Then $X\ge12n+91$: the base case is $2^{65536}$, and the step is $2^Y\ge Y+12$ for $Y\ge5$. Hence $2\uparrow\uparrow(n+8)\ge 2^{2^{2^{12n+91}}}\ge 4\,\mathrm{tower}_3(12n+90)$, so $\mathrm{ack}(4,n+5)>$ `tower 3 (12n+90)` for every $n\ge0$.

For $s\ge n$ this gives $\exp(\mathrm{ack}(16,s+5))>\mathrm{ack}(4,n+5)>$ `tower 3 (12n+90)`. That agrees with #90, whose Lean comparison holds for $s\ge\max(3,n)$, and leaves at least 12 Ackermann levels of slack ([verifier](../checks/opus_audit_w15r_01_05_check.py#L509-L513)).

## 4. Atlas screens

Each spec was written inside `tempfile.TemporaryDirectory()`. All screens ran concurrently through the literal command `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen <spec>` ([specs](../checks/opus_audit_w15r_01_05_check.py#L631-L644)). A pass means NOT_YET_REFUTED, never VALIDATED.

| Spec | Encoding | Verdict | Codes | Exit |
|---|---|---|---|---|
| `w15r01-line-defect-conditional` | positivity, gain `m*(n+R)`, cost `m*n`, declared `R >= 0` | **NOT_YET_REFUTED** | none (note: conditional on R) | 0 |
| `w15r01-line-defect-unconditional` | same, unconditional | **CONDITIONAL_ON_LOWER_BOUND** | `UNPROVED_LOWER_BOUND_SMUGGLED` | 0 |
| `w15r01-adelic-psi-sign-linear` | arithmetic $\psi$-sign through a valuation-linear adelic carrier | **KILLED** | `CONSERVATION_COLLAPSE` | 1 |
| `w15r01-adelic-psi-sign-nonlinear` | same, nonlinear carrier | **CONDITIONAL_ON_LOWER_BOUND** | `UNPROVED_LOWER_BOUND_SMUGGLED` (Lane C class theorem OPEN) | 0 |
| `w15r05-unit-ball-readouts` | slopes 5/4 and 7/8; trap `8w4_Q` gain 0 | **NOT_YET_REFUTED** | none | 0 |
| `w15r02-dyadic-triadic-controls` | slopes 7/8, 5/4, 1/4 | **NOT_YET_REFUTED** | none | 0 |
| mutation: `x3-x_p2 = 3/4` | self-test | **KILLED** | `WILD_SLOPE_MISMATCH` | 1 |
| mutation: `8w4_Q` gain `log(2)` | self-test | **KILLED** | `FALSE_POSITIVE_ON_TRAP` | 1 |

**Reading.**
- **Line defect.** It passes only conditionally because the registry lacks the proved bound $\deg R_{\rm away}\ge0$. That is a registry gap, not a defect of the candidate.
- **Arithmetic $\psi$-sign.** Through a product-formula carrier it collapses. Through a nonlinear carrier it needs the unproved bound $(1+e)N>h_\psi$, which is the abc-strength sign itself. This matches 01's OPEN verdict.
- **W15R-05.** Its readouts agree with SI-04 and the slope controls. The atlas has no code for counting primitives, so it cannot settle the 05 score.

## 5. Escalation triage

| Item | Route | Priority | Reason |
|---|---|---|---|
| $\alpha(y^2=x^3-x+4)$ at 2, with §3.2's preregistration (7/8 versus the Swan surrogate 3/4; any other value is also decisive) | Fable 5.2 max, after the 14:00Z quota refill | **P0** | The only pending test that separates "function of Tate/Swan data" from a near-CM mechanism. The chart-break data are supplied. |
| Unit-witness lemma (§3.1) and `IsLogarithmic` non-additivity | Astra 6.2 max, Lean 4.34.1 | P1 | Formalizes the 05 accounting fact for Stage-B item A ("one definition in Lean"). Both are elementary and finite. |
| Ruling: does a per-receiver witness domain count as a primitive? | Manifest owner | ruling | Decides 05's score (3 if witness domains are typed data; at most 2 if they are modes). This is a convention, not mathematics. |
| $E_2$ lower certificate in Lean | not now | P2 | Heavy valuation theory; the numbers are already exact |
| 01 positive-genus disc arm (bounded adelic splittings) | open queue | P2 | No candidate construction exists yet |

**Settled here.** The 01 line, $\psi$ and abc items; $E_2$, $E_3$ and the controls; the 03 literals, J control, $c_{16}$ and $T^3-2$; the 04 numerics, factorial models and sandwich; the 05 equivalences, non-additivity, `dt/t` and $\rho$. `DivisorAckermannBounds → DivisorForms` needs no escalation: it is already Lean-proved.

## 6. Unverifiable response artifacts

None of these is in the repository. The five response folders hold only byte-identical `response.md` mirrors.

- W15R-02 checker, SHA-256 `17757afa0ec29bb7…`.
- W15R-03 five-file ledger archive, SHA-256 `e44578f9e056c212…`, which carries the "19 envelope shapes" and byte-identical replay claims.
- W15R-04 verifier and log, SHA-256 `cd4811d720d6704a…` and `1238e86d…`.
- W15R-04's concatenated-chain digest `a6535df0…`, not reproduced (§2).

## 7. Custody and receipts

| Input | Bytes | SHA-256 |
|---|---:|---|
| `prompt_w15r_01_response.md` | 23463 | `f3041cbea576b4041d5ce8550386667400980587f2807000f44667d31bbccd31` |
| `prompt_w15r_02_response.md` | 21867 | `112098cada5d50422003d047969758e54ab11a291dec39633ab70878b8c5400c` |
| `prompt_w15r_03_response.md` | 11585 | `3963e60b5871d6633f718a8395404315b16ecb6083da42453550d4dd1c1f11d3` |
| `prompt_w15r_04_response.md` | 21860 | `b8c560fe892d4347a742ae3fb2ce6ac9a2c387ddbd7cbb5716ec7204f73acc71` |
| `prompt_w15r_05_response.md` | 19341 | `cb41b0ca5fc967f5db61f0949dd68ec7df04c90d42198c99f34c1f37ad356722` |
| Prompts 01–05 | 8052, 7740, 7821, 7371, 7434 | as in the manifest table |
| `statements_only.tar` (41 regular members) | 346624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `w15r_p0_reset_manifest_astra.md` | 15943 | `8c75aa00cb608f98d3f3c68189dec201bb6e687f2945545b43185004c570a43f` |
| `calibration/ATLAS.md` | 11203 | `b732f93b96f928c1fc2fd92b0bfbb540a8e9eb25d8deb0fc2404d9119e805f99` |
| `tools/check_calibration_atlas.py` | 49966 | `9179838c051f92d7264aaa76c7cf7ca1ce857faa9afefe6b73fe72aac454a4b9` |
| `opus_audit_w15r_01_05_check.py` (this audit) | 45956 | `0b0d99f88a3b1281aae5055370b272397ae7ae1eb8ba444e440da5205e380a7f` |

**Runs.**
- `uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w15r_01_05_check.py`: **PASS 9/9 stages in 0.88 s** (wall 1.15 s). Each stage runs under its own 15 s alarm.
- `--selftest`: **19/19** mutation and resume controls in 0.99 s (wall 1.19 s). The checkpoint is written and resumed with identical facts, and a corrupt checkpoint falls back to a fresh run.
- `--checkpoint FILE --resume` reuses PASS stages only while the SHA-256 of every pinned input and of the script is unchanged. A resumed run reused the 8 PASS stages and re-ran `privacy` in 0.01 s.

**Privacy.** The verifier's `privacy` stage scans the verifier, this report and the wiki entry for home, volume and temporary paths, sandbox links, e-mail addresses, host and account names, and conversation identifiers: **0 hits**.
