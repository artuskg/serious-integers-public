# Cross-family audit of `W10-05` and `W10-06` (Fable)

**Auditor:** Fable 5.2, slug `fable-w10-audit-05-06`. **Pin:** `d054502d75440d3488d069aebd660df414a51e7b`. **Rule:** each claim is judged on the validity of its proof, on fidelity to the unmodified 41-file archive, and on an independent recomputation. The responses' own reports and certificate bundles are not in custody, so nothing below relies on them.

## 1. Outcome

Both responses hold up. Every numerical table, identity and enclosure they print was recomputed independently, and none failed. No claim of either response is refuted, and the candidates that the responses themselves label `REFUTED` are correctly refuted.

Three verdicts are `QUALIFIED`: they rest on standard theory that was not verified here (§8). Two further claims, the stability clause and the unit wedge indices, are `VERIFIED` only with the help of a kernel-verified lemma already in the corpus, because the response argues that step in one sentence. The items the responses declare open stay `OPEN`, and they include what the prompts asked first: the theorem behind the ladder constants, the origin of $(d+3)!$ and $80$, and the Arakelov inequality behind `rho`.

Most of the verified content reproduces the prompts' pre-flight sections or results already in the corpus at the pin. Six results are new and verified.

1. **`κ` is negative and enclosed to order one (W10-05).** For `277.a.277.1` over $\mathbb Q$ at volume scale 2 the response gives $-5.46315236<\kappa<-3.32455458$. An independent exact certificate confirms this and tightens it to $-5.3134<\kappa<-3.6079$, with $14.4110<w_1<14.6385$ and $539.99<w_2<2925.92$. The corpus had only the envelope $\kappa<220.69$ and $w_2\ge4/1029$; the prompt added an uncertified range $-4.8692\le\kappa\le8.2217$.
2. **A determinant lower bound for the degree-two wedge norm (W10-05).** For every measurable $v:\mathbb C\to\mathbb C^3$ with $|v|\le1$, $w_2\ge|\det\int v(z)\,(1,z,z^2)\,d\mu|$. It is Hadamard's inequality, and it improves the old bound by five orders of magnitude.
3. **The four `BoundsWith` inequalities hold with $A=0$ for this curve (W10-05).** The least admissible constant is $A_*=\kappa-\tfrac83\log277$, and $-20.3108<A_*<-18.6052$. Earlier tests used $A=1000$.
4. **The oriented census at $10^6$ (W10-06).** The classes $(1,2,3,5A,5B)$ occur $(1264,19790,25967,15874,15602)$ times among the 78,497 unramified primes, and $B_5(10^6)=3662.8375605787\ldots>0$. The prompt stopped at $10^5$.
5. **One integer excludes every counterfeit $Q_m$ (W10-06).** The eigenvalue 11 has multiplicity $2+8m$ in the virtual self-tensor and $-8m$ in the mixed tensor, against $2$ and $0$ for the genuine pair.
6. **Conditional structure on the critical line (W10-06).** Under ERH for the splitting field $L$ alone, the multiplicity difference $\operatorname{ord}_\rho L_{3'}-\operatorname{ord}_\rho L_3$ is positive infinitely often and negative infinitely often. Under Artin entireness as well, the residues of $D$ in $|\Im s|\le T$ obey an explicit absolute bound.

Two smaller additions are also verified: the proof that no smaller order or precision decodes $a_p(\texttt{11a1})$ in the stated decoder, and a rigorous proof that the radius of convergence of $\sum c_nT^{n-1}$ is the nearest branch modulus.

## 2. Verdicts for `W10-05`

Task numbers are those of the [prompt](web_ui_prompts/prompt_w10_05_6pro_constants_different_bmy_forensics.md#L100-L113). Sections in brackets are those of the *response* *(private archive)*.

| Task | Claim | Verdict | New at the pin |
|---|---|---|---|
| A.1 | Factorised identity for `comparisonConstant` on 64 triples, the five $k$-degrees, $E(1,1,1)$, $A_b(1,1,1)$, 2050 bits, value 100 on zero faces [A1] | `VERIFIED` | No. The prompt and the forensics catalog have the degrees and values. |
| A.1 | The theorem producing the numerals, forced against slack, the roles of $b,n,k$ [A1] | `OPEN` | The response declares it open and derives nothing. |
| A.2 | $\log_2D(x)=32x^8\log_2x+16x^8+O(x^6\log x)$, the five-row table, the substitutions made by `constantM` [A2] | `VERIFIED` | The second term and the remainder are new, and minor. |
| A.2 | `cRel` does not depend on the ladder, and `singleBound` is a separate bound [A2] | `VERIFIED` | Corrects the prompt. |
| A.2 | The geometric reason for $b=k^2$, $20k^4$ and $2k$ [A2] | `OPEN` | Declared open. |
| A.3 | $T_6(1000k^8+4)<\texttt{constantZero}(k)<T_6(1000k^8+5)$ for $k\ge1$, with $6=3+1+2$ by stage [A3] | `VERIFIED` | No. The sandwich is kernel-verified and the catalog records the nesting. |
| A.4 | $Q$-identities, $T_2(Q^2)<T_3(Q^{d+1})$, relative ⇒ fixed degree ⇒ all degrees [A4] | `VERIFIED` | No. The implication is kernel-verified as R1. |
| A.4 | The origin of $(d+3)!$, the shift 3 and the exponent 80 [A4] | `OPEN` | Declared open. |
| A.5a | $\mathbb Z[m\sqrt2]$: index $m$, discriminant $8m^2$, saturated frame with trace determinant 8, $m\le50$ [B1] | `VERIFIED` | No (prompt, B143). |
| A.5b | $W_t=d^{-N}$, no unimodular repair, rescaled frame $d^{-(n-1)}$ with row index $d^{(n-1)(n-2)/2}$, $W_{\log t}=e^{-N}x^N$, $d_{e,p}=e-1+e\,v_p(e)$, 144 cases [B2, B3] | `VERIFIED` | The split into a linear pole and a lattice index is new. The formulas are in B143. |
| A.5b | A jet frame for $t=x^e$ with exponent linear in $n$ and no other loss | `REFUTED`, as the response says | — |
| B.1 | $\rho=\min_{0<u\le1}\{2(g-1)(1-u)+3su^2\}$, breakpoint, $\rho''_+$, $\rho(g,g-1)$, the $(3,1)$ gap $\tfrac1{12}$, metric exponents, $\kappa(a)$ scaling, $(2g+1)/(g-1)$ and $4g+2$ [C1–C4] | `VERIFIED` | No (prompt, B183, B184, B233, R6). |
| B.1 | Derivation of `rho` from integer ramification indices alone [C2] | `REFUTED`, as the response says | No (prompt, B233). |
| B.1 | The inequality supplying a continuous $u$, and the slope inputs behind the coefficients [C1, C4] | `OPEN` | Declared open. |
| B.2 | The stable model minimises $\sum1/m_q$; $\nu_{277}=1$, $\tau_{277}=\tfrac53$, zero elsewhere; $\delta=\log277$ [D4] | `QUALIFIED` | The minimisation argument is new. The values are in B185. |
| B.3 | The explicit model, the five `IsModel` fields and `IsStable` with $n=1$ [D1–D3] | `VERIFIED` | No. The witness is kernel-verified. The response's generator step is a sketch. |
| B.4 | `wedgeIndex` $=1$ for both frames [D5] | `VERIFIED` | Yes. It uses the kernel-verified generator comparison. |
| B.4 | Enclosures of $w_1$, $w_2$, $\kappa$ and the bound $w_2\ge\det L$ [E] | `VERIFIED`, and tightened | Yes. |
| B.4 | $A_*=\kappa-\tfrac83\log277$; $A=0$ and $A=-\tfrac{91609673}{5000000}$ are admissible [E] | `QUALIFIED` | Yes. |
| B.4 | The minimising frame and the exact value of $w_2$ [E] | `OPEN` | Declared open. |

## 3. Verdicts for `W10-06`

Task numbers are those of the [prompt](web_ui_prompts/prompt_w10_06_6pro_wall3_a5_nonabelian_sign_and_11a1_ap.md#L57-L70). Sections in brackets are those of the *response* *(private archive)*.

| Task | Claim | Verdict | New at the pin |
|---|---|---|---|
| A.1 | Every permutation character is blind to $5A$ against $5B$; gamma factor, conductor, root number and the unordered tensor pair are exchange-invariant; $V_p=\pm41959$ supplies the label; 2 is $5B$ [A1] | `VERIFIED` | No (prompt, R4, B214, B228). |
| A.2 | $R=L_3/L_{3'}=H_1/H_2$ continues without Artin; $R(s)=R(1-s)$; simple poles with residue $(\operatorname{ord}L_{3'}-\operatorname{ord}L_3)/\sqrt5$; ERH for $L$ alone puts them on the line [A2] | `VERIFIED` | The identities are in the prompt. The answer for $L$ alone is a short deduction. |
| A.3 | $\Psi_\delta=\sum_k\bigl(\tfrac k5\bigr)B_5(x^{1/k})$ and its inversion; prime squares give $-B_5(\sqrt x)$; the explicit formula and the list of $\sqrt x$ terms [A3] | `VERIFIED` | The inversion and the list of terms are new. The absent bias is in the prompt. |
| A.3 | $B_5(x)=O(\sqrt x\log^2(41959^8x^{12}))$ under ERH for $L$ [A3] | `VERIFIED`, conditional | Standard. |
| A.3 | The residue divisor has infinitely many discrepancies of each sign [A3] | `VERIFIED`, conditional | Yes. |
| A.3 | $\sum_{\lvert\gamma\rvert\le T}\lvert\operatorname{Res}D\rvert\le\frac{F(T)}{\sqrt5}\bigl[2\log41959+3\log\frac{\sigma}{2\pi}+6b(\sigma)\bigr]$, and $\le N_L(T)/(3\sqrt5)$ [A3] | `VERIFIED`, conditional | Yes. |
| A.3 | Common zeros, simplicity and the central orders [A3] | `OPEN` | Declared open. |
| A.3 | Census rows at $5000$, $10^4$, $10^5$, $10^6$; the 40-digit enclosure of $B_5(10^6)$; bit lengths 291496 and 286212 [A4] | `VERIFIED` | The row at $10^6$ is new. The prompt has the rows to $10^5$. |
| A.4 | Tensor determinants, multiplicities $2+8m$ and $-8m$ for every $m\ge1$ [A5] | `VERIFIED` | Yes. B180 had the $4m$ poles. |
| A.4 | Unit-root (Artin–Schreier–Witt) data alone cannot exclude $Q_m$ [A5] | `VERIFIED` | Yes. |
| A.4 | A quadratic constant-field extension is blind; quadratic covers with prescribed local weights exist [A5] | `VERIFIED` | Blindness is in the prompt. The cover carries no separation theorem. |
| A.4 | In the number field both orientations pass the tensor test [A5] | `VERIFIED` | — |
| A.5 | No theorem from exchange-invariant data forces a sign of $B_5$; $B_5(10^6)>0$ needs no hypothesis [A1, A4] | `VERIFIED` | — |
| B.1 | The 21-row table and the least $(n,k)$ in the stated decoder: $(p,1)$ for $p\ge13$ and $(p^2,2)$ at $3,5,7$ [B1] | `VERIFIED` | The minimality proof and the full table are new. The pattern is in the prompt. |
| B.2 | Identifications, unit-root ratios $2,21,26$, Cartier from the cubic, eta-product degree and bounds [B2] | `VERIFIED` | Bookkeeping. |
| B.2 | $\limsup\lvert c_n\rvert^{1/n}=R^{-1}$ with $\log(1/R)=0.98955\ldots$ [B2] | `VERIFIED` | The value is in the prompt and R3. The proof is new. |
| B.2 | Prefix height $N\log(1/R)-\tfrac12\log N+O(1)$ [B2] | `QUALIFIED` | — |
| B.3 | $S(X)=\sum p+68$, the order-five point, $a_p\equiv p+1\pmod5$, the exponent bounds, the table at $X=100$, $I_{\rm all}=\prod p^{v_p(N!)}$ [B3] | `VERIFIED` | Bookkeeping. |
| B.3 | A cost lower bound valid for every representation of the local datum [B3] | `REFUTED`, as the response says | — |
| B.3 | The raw sum $\sum a_p\log p$ is what must be bounded below; that bound is equivalent to the elliptic Riemann hypothesis [B3, B4] | `VERIFIED` | No. The forward direction is in the corpus. |
| B.4 | Supersingular degeneration at 19 and 29 [B5] | `VERIFIED` | $c_{841}$ is new. $c_{361}$ is in R3. |

## 4. Custody

| Object | Bytes | SHA-256 |
|---|---:|---|
| Source TAR, 41 Lean members | — | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| [W10-05 prompt](web_ui_prompts/prompt_w10_05_6pro_constants_different_bmy_forensics.md) | 16,270 | `725c51f095a082cc4cbc07083615f4075c01e6d7404f39b8252e9c43388ba9e2` |
| [W10-06 prompt](web_ui_prompts/prompt_w10_06_6pro_wall3_a5_nonabelian_sign_and_11a1_ap.md) | 15,715 | `a0ada61f6a34f84b40d630933e5fec40ebd0901629d54bce789a06e45bdf4ab4` |
| *W10-05 response* *(private archive)* | 28,889 | `2bfd1554db8ef1bc4b77aa4f31994b84bd8729f7af3eb2175f29d68d94644b4b` |
| *W10-06 response* *(private archive)* | 31,741 | `181b49675879aff7476fab49abb7284c8dd743d827a7eedf694a374b256d7501` |
| [Core-definition finding](fable_meet_the_integers_core_definition.md) | 46,941 | `b05a6522cf6a9ddb26c773eba0369f34f6e9fd04d524aab1538fed35aa09ef3f` |
| [Kernel-verified model of 277](../wave-11/astra_w11_bmy_globalmodel_277a.md) | 13,693 | `b0e766868e6ba72adec2f2cf256c5263c08ba0e112b4e0446b1629b894b211f2` |
| [Lean source of that model](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean) | 137,584 | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` |
| [Verifier](../checks/fable_audit_w10_05_06_check.py), 2,110 lines | 108,030 | `26ebd6b6fb2c23ca83735e3d156520a986183e83468413c5c560294f588de9f1` |

The two prompts are byte-identical at the pin and in the working tree. Earlier in this audit both working-tree prompt files briefly carried uncommitted edits; they had reverted before these receipts were taken, and every judgment uses the pinned bytes. The two responses are untracked files. The two committed findings and the Lean source are identical at the pin and in the working tree. The Gate-B audit cited in §6.5 was committed after the pin; it is used only to confirm that the same Lean bytes compile without placeholders. The digest of this report is recorded in the wiki inbox entry of `fable-w10-audit-05-06`.

The archive files read are unchanged against the TAR. Their digests are pinned in the [verifier](../checks/fable_audit_w10_05_06_check.py#L53-L63), which refuses to run on any other bytes.

| Archive file | SHA-256 |
|---|---|
| [FueterPolyaConjecture.lean](../../statements_only/statements_only/FueterPolyaConjecture.lean) | `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92` |
| [EffectiveFaltingsCosets.lean](../../statements_only/statements_only/EffectiveFaltingsCosets.lean) | `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb` |
| [EffectiveSubspace.lean](../../statements_only/statements_only/EffectiveSubspace.lean) | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [AbcInequalityRelative.lean](../../statements_only/statements_only/AbcInequalityRelative.lean) | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` |
| [AbcInequalityFields.lean](../../statements_only/statements_only/AbcInequalityFields.lean) | `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9` |
| [BogomolovMiyaokaYau.lean](../../statements_only/statements_only/BogomolovMiyaokaYau.lean) | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| [ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean) | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| [ExtendedRiemannHypothesis.lean](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean) | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |

**Not in custody.** Both responses refer to their own reports, tables and certificate archives through attachment links into the generating session's workspace. None of these was captured. This covers the W10-05 report with its interval certificate over 1,046,528 rectangles, and the W10-06 certificate archive with digest `ce66ca39c10de032284de0721ea08ee1b0345005837eed94ffb3c7a3e6d0ef39`. The replay counts of W10-06 (642, 263, 24, 2,017, 64 and 14 of 14) cannot be reproduced from the captured text. For comparison, this audit checks 2,036 congruences of Atkin and Swinnerton-Dyer where the response reports 263 without stating the range.

## 5. Verifier

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w10_05_06_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w10_05_06_check.py --stage all
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w10_05_06_check.py --selftest
```

| Run | Result |
|---|---|
| Default | Exit 0 in 6.06 s. Stage `w10_05` 1.68 s, stage `w10_06` 4.38 s, peak memory 90 MB. |
| `SYMPY_GROUND_TYPES=python` | Exit 0 in 6.00 s. |
| `--selftest` | `CHECKPOINT_RESUME_ROUNDTRIP_OK`, 6.70 s wall time. |
| `--stage w10_05 --tar <file>` | Exit 0. TAR digest matches, 41 Lean members, 8 of 8 files read are byte-identical. |
| Repeats at hand-off, at load average 12 | All exit 0. Default: 9.11 s, 9.17 s and 9.09 s. `SYMPY_GROUND_TYPES=python`: 9.37 s. `--selftest`: 9.26 s wall time. `--tar`: same result. |

The first four rows were measured on a quiet machine. The environment is CPython 3.14.6 with SymPy 1.14.0 and mpmath 1.3.0. Every timed run resolves to pure-Python ground types, because no other backend is available offline. The options are `--stage <w10_05|w10_06|all>`, `--checkpoint <path>`, `--resume`, `--stage-timeout` (default 15 seconds through `signal.alarm`), `--selftest` and `--tar`. The self-test runs one stage, resumes into the full run and resumes again, inside `tempfile.TemporaryDirectory()`. A checkpoint is reused only for the same script digest and ground types. [Driver](../checks/fable_audit_w10_05_06_check.py#L1987-L2101)

Every check passes through `require`. Each value printed by a response is compared with the recomputed value and then looked up verbatim in the response text: 51 strings for W10-05 and 75 for W10-06. If a response file is absent the mathematical checks still run. [Receipts and literal ties](../checks/fable_audit_w10_05_06_check.py#L122-L149)

Thirteen mutation controls were run once outside the repository and all thirteen were rejected. They altered two response and archive digests, one ladder line, the `+100`, the coefficient 3 of `rho`, the sextic, the orientation sign, one $a_p$, one $c_n$, one class list and two printed literals. The control script is not a deliverable.

## 6. `W10-05` in detail

### 6.1 The ladder (Task A.1 to A.3)

**Archive text.** The ten ladder definitions occur verbatim in [FueterPolyaConjecture.lean](../../statements_only/statements_only/FueterPolyaConjecture.lean#L48-L81) and [EffectiveFaltingsCosets.lean](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L322-L355). [`cRel`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L365-L367) is the closed formula $128(k+2)^2(d+2)^5$. It enters `blockSize`, and `constantZero` enters separately at [`vojtaConst`](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L373-L384). The prompt's sentence that the same ladder feeds `cRel` is wrong, and the response's correction is right. [`singleBound`](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L51) does not mention the ladder. [Text checks](../checks/fable_audit_w10_05_06_check.py#L317-L339)

**A1.** With $E$, $A_b$ as in the archive,
$$C-100=100\cdot7^{2b}\,b^{2b+1}n^{2b+1}\,3^{16bn^2(25+b)}\,E^{16bn^2(b+2)+6b+3}A_b^{4b+1}$$
holds on all 64 triples $1\le b,n,k\le4$. The $k$-degrees are $2,2,16n^2(b+2),16n^2(b+2)+10$ and $32bn^2(b+2)+20b+8$; the check uses $P(10^{41})/P(10^{40})$ for five pairs $(b,n)$. $E(1,1,1)=4000200$, $A_b(1,1,1)=48002428$ and $C(1,1,1)$ has 2050 bits. The value is 100 at all 61 points of $\{0,\dots,4\}^3$ with a zero coordinate. The response's count of seventy-five takes the three faces separately. *Response A1* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L342-L367)

The response's table marks every numeral as undetermined and gives no elimination, derivative or zero-estimate theorem. That is an honest non-answer to the first question of the prompt. The verdict on Task A.1's main request is `OPEN`.

**A2.** The enclosures of $\log_2D(x)$ for $x=1,\dots,5$ were recomputed from the factorised form with 240-bit intervals. Each recomputed interval has width below $10^{-30}$ and lies inside the response's row. For $x\le3$ the exact integer $D(x)$ has the predicted bit length. The asymptotic follows from $\log_2E=x^2(1+2\log_2x)+8\log_2x+\log_2(10^6)+o(1)$ and the exponent $16x^6+32x^4+6x^2+3$ of $E$. The remainder $\log_2D-32x^8\log_2x-16x^8$ divided by $x^6\log_2x$ is $328.6,288.4,267.8,254.8,245.8$ at $x=8,\dots,128$, decreasing towards its limit 192. *Response A2* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L370-L417)

**A3.** I re-derived the chain. For $x\ge1$: $\log_2E\le22+8\log_2x+x^2+2x^2\log_2x<33x^3$; $A_b\le16x^3E$ gives $42x^3$; then $1208x^7$, $1397x^7$ and $8+3x+141x^3+2794x^9\le2946x^9$ follow by substitution, and $H^{2x^2}>2^x$ gives the lower bound. With $v=1000k^8$, $a=v+4$, $S=T_3(a)$, $U=T_2(a)$ and $S_+=T_3(a+1)=2^{U^2}$, the definitions unfold to $\texttt{constantZero}(k)=[10v(C+1)]^2$. The estimates $4096\cdot20^9<2^{51}$, $U^2-36U-53>0$ for $U\ge64$, $300000<2^{19}$, $C+1\le3MS$ and $M^4=T_2(B+2)<T_6(a+1)$ are all correct, and the sandwich follows. The verifier checks the elementary bounds for $x\le24$, the numerical constants, and the unfolding on two toy instances of the ladder. *Response A3* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L420-L462)

This is a correct written proof of a known result. The prompt already states the sandwich as kernel-verified and asks only about the reading $6=3+1+2$. The [forensics catalog](../../wiki/pages/01-lean-forensics-catalog.md) records that nesting as derived, together with the degree formula and the $T_6$ envelope. The response's stage table makes the reading explicit.

### 6.2 The abc exponents (Task A.4)

Both implications hold for the literal statements. In [`RelativeAt`](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36) take $k=\mathbb Q$: $\log\lvert\operatorname{discr}\mathbb Q\rvert=0$ and $(1+\log1)^E=1$, so the bound becomes [`SharpInequalityFixedDegree`](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L68) with the same constant $2^{2^{Q^2}}$. The all-degrees clause has the same quantifiers and a larger constant, since $Q^2\le2^{Q^{d+1}}$. The identities were checked in 35 cases and $735.594000115384<\log_2(24^{160}\cdot4)<735.594000115385$ holds. *Response A4* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L465-L482)

The implication is the kernel-verified arrow R1 of the [Lean inventory](../../wiki/pages/08-lean-inventory.md). The response gives no derivation of $(d+3)!$ or of 80, and says so.

### 6.3 Single different (Task A.5)

Write $d=dt/dx=e\,x^{e-1}$ for $t=x^e$ and $N=\binom n2$. All formulas are exact and were recomputed. *Response B1–B3* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L485-L553)

- For $m\le50$ the trace Gram matrix of $\mathbb Z[m\sqrt2]$ is $\operatorname{diag}(2,4m^2)$, the index is $m$, and the frame change of determinant $1/m$ returns determinant 8. The dual basis is $(\tfrac12,\tfrac{\sqrt2}4)$ and the different is generated by $2\sqrt2$, of norm 8.
- $\det[\binom{j/e}{i}]_{i,j<n}=e^{-N}$ and $\det[(j/e)^i/i!]=e^{-N}$ for $e,n\le6$, with the stated powers of $t$ and $x$. So $W_t=d^{-N}$ and $W_{\log t}=e^{-N}x^N$.
- $\operatorname{disc}(X^e-t)=(-1)^{(e-1)(e+2)/2}e^et^{e-1}$ for $e\le6$, also as a trace determinant, and the valuation $d_{e,p}=e-1+e\,v_p(e)$ of $d$ at $t=p$ reproduces the six-row table. The 144 cases satisfy $N\,d_{e,p}=(n-1)\,d_{e,p}+\binom{n-1}2d_{e,p}$. The example is $165=55+110$, and $N\,v_L(e)=120$.

The response's negative conclusion is correct. A unimodular change of either frame multiplies the Wronskian by a unit, so the exponent $\binom n2$ is an invariant of the ordinary jet problem. The rescaled rows have exponent $n-1$, and the missing $\binom{n-1}2$ is exactly the index of the rescaled row lattice. Logarithmic jets remove the tame pole and keep the wild factor $e^{-N}$. The task asked for a construction with linear exponent; for $t=x^e$ there is none within these frames, and the first-order form $d\log t=e\,d\log x$ is not a Wronskian. Part (a) is the only positive construction, and it is [B143](../../wiki/pages/10-verified-building-blocks.md#b143-the-wild-cost-of-a-ramified-wronskian).

### 6.4 The `rho` profile (Task B.1)

The archive definition is [`rho`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245-L245). On 679 exact grid points with $2\le g\le8$, $\rho(g,s)=J(u^*)$ with $u^*=\min(1,\frac{g-1}{3s})$ and $J(u)\ge\rho$ on a grid of $u$. The square completion, $J_e-\rho=3s(\frac1e-\frac{g-1}{3s})^2$, $\rho(g,g-1)=\frac53(g-1)$, the one-sided slopes 3, $\rho''_+=-\frac{18}{g-1}$ and the limit $2g-2$ are exact. At $(g,s)=(3,1)$ the best integer is $e=2$ with $J_2=\frac{11}4$ against $\rho=\frac83$. The scaling law is $2n_2-n_1=5g-6$, so $\kappa(2)=\kappa(1)-2\log2$ in genus two. The file contains no literal `1000`, and the volume scale in `BoundsWith` is 2. *Response C1–C4* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L556-L600)

All of this is in the prompt's pre-flight and in the corpus: the envelope and the integer criterion are [B233](../../wiki/pages/10-verified-building-blocks.md#b233-the-bmy-envelope-under-base-change), the regularity is [B183](../../wiki/pages/10-verified-building-blocks.md#b183-concavity-node-thickness-and-the-two-infima), the scaling is [B184](../../wiki/pages/10-verified-building-blocks.md#b184-boundswith-redundancy-and-the-sign-of-volume-scaling) and the coefficients are in [R6](fable_meet_the_integers_core_definition.md#L219-L231). The response adds one correct remark: optimisation does not force the coefficient 3, since any $c>0$ gives the breakpoint $cs=g-1$. It identifies no Arakelov inequality.

### 6.5 The curve `277.a.277.1` (Task B.2 and B.3)

Exact checks. *Response D1–D5* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L603-L675)

- $D=h^2-4(x^2+x)$ has discriminant $2^{12}\cdot277$, and $G(u,v)=u^6F(u^{-1},u^{-3}v)$.
- Modulo 2, $F_x^2+(x+1)y^2F_y=1$. Along $u=0$, $G=v(v+1)$ and $G_v=\pm1$.
- Modulo 277 the only singular point is $(22,101)$, by exhaustion of $\mathbb F_{277}^2$. The Hessian is $\begin{psmallmatrix}13536&1497\\1497&2\end{psmallmatrix}$ with determinant 124, and $-124\equiv153$ is a non-residue. One Newton step gives the critical point $(54868,30571)$ modulo $277^2$ with critical value $228\cdot277$. In the other chart the point is $(63,103)$.
- $\theta=-u\eta$. A monomial $x^jy^w\theta^m$ is regular at infinity exactly when $j\le m-3w$, which gives ranks $2,3,5,7,9$ for $m\le5$, as `RankEq` requires.
- For every composition $m_1+\dots+m_r=M$ with $M\le12$, $\sum1/m_j\ge r^2/M\ge1/M$.

**B.3 is `VERIFIED`, by the kernel proof.** The model is the one of the [kernel-verified witness](../wave-11/astra_w11_bmy_globalmodel_277a.md#L5-L33): the same two charts, the same transition, $\vartheta_\infty=-x\vartheta$ and tensor degree one. The conclusion is therefore certain. The response's own argument for the universal clause of [`IsStable`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L158-L160) is one sentence about a residue description, which does not prove the clause. The kernel proof needs a comparison of Jacobian presentations at every common point for this step. Its result is the lemma `unitComparison277` ([statement](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2194-L2200), [theorem](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2708-L2708)): every archive generator differs from the displayed form of either chart by a unit on the intersection. After the pin, the [Gate-B audit of the corpus](../wave-11/gateb_lean_audit_w11_m73_m76_fable.md#L84-L96) recompiled the same bytes: 403 stored declarations, none with a placeholder or a nonstandard axiom. It gates `integral_generator` and `isStable277` [by name](../wave-11/gateb_lean_audit_w11_m73_m76_fable.md#L312-L330).

**B.2 is `QUALIFIED`.** The classical argument is correct. A nodal model dominates the stable model over the same valuation ring; a stable node of thickness $M$ becomes a chain with $\sum m_j=M$; the inequality above and the monotonicity of $\rho$ in $s$ give the minimum at the stable model. Hence $\nu_{277}=1$, $\tau_{277}=\rho(2,1)=\tfrac53$, and zero at every other prime. The archive defines [`nu` and `tau`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L211-L251) through `IsModel`, `IsNode` and `IsThick`. The step from those predicates to classical nodal models with a well-defined thickness is cited from the response's uncaptured report. [B185](../../wiki/pages/10-verified-building-blocks.md#b185-the-genus-two-curve-of-discriminant-277) records the same values "in the classical model".

### 6.6 Wedge indices, `κ` and `A` (Task B.4)

**Fidelity.** In [`BoundsWith`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) both determinant degrees are taken at scale 2, and $\kappa$ is their difference. With [`integral` and `wedgeNorm`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L167), the frame $x^j\theta^m$ and $t=x$, each of the two points above $T$ contributes $\lvert\sum c_jT^j\rvert^{2/m}/\lvert D(T)\rvert$. So `integral` is $\int\lvert\sum c_jz^j\rvert^{2/m}d\mu$ with $d\mu=4\,dA/\lvert D\rvert$, $w_1=\sqrt{\det G}$ for the Gram matrix of $(1,z)$, and $w_2=\inf_{\det\gamma=1}\prod_kN(\gamma_k)$ with $N(c)=\int\lvert c_0+c_1z+c_2z^2\rvert d\mu$. With unit indices, $\kappa=\log(w_1/w_2)$. The response's reading is exact.

**Wedge indices.** [`wedgeIndex`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L171-L187) is 1 exactly when the frame is a basis of `GlobalSections`, which is an intersection over every archive generator. The response computes the lattice of sections regular on both charts: $\deg a\le m$ and $\deg b\le m-3$ for $(a+by)\theta^m$. That is correct, and it gives the inclusion of `GlobalSections` in the frame lattice, because both displayed forms are archive generators by the kernel-verified [`integral_generator`](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2060-L2062). The reverse inclusion needs every other generator. It follows from `unitComparison277`: if $\theta=u_0\vartheta'$ and $\eta=u_1\vartheta'$ with units on the two intersections, then $x^j\theta^m$ has the regular coefficients $x^ju_0^m$ and $(-1)^mu^{m-j}u_1^m$ for $j\le m$, and they glue. The response does not give this step.

**The lower bound.** For $\lvert v\rvert\le1$ and a measure $\mu'\le\mu$ put $L=\int v\,(1,z,z^2)\,d\mu'$. Then $\lVert Lc\rVert\le N(c)$, and Hadamard's inequality on the columns of $L\gamma^{T}$ gives $\prod_kN(\gamma_k)\ge\lvert\det L\rvert$. The response states this for one $v$ and for $\mu$; the proof covers every such $v$ and $\mu'$, and the audit uses that freedom. *Response E* *(private archive)*

**Independent certificate.** [Enclosure](../checks/fable_audit_w10_05_06_check.py#L699-L931) · [Comparison with the response](../checks/fable_audit_w10_05_06_check.py#L1040-L1102)

All accumulations are exact integers; floating point supplies only starting values that are then verified exactly. The plane is covered by $\lvert z\rvert\le3$ and, in the coordinate $\zeta=1/z$, by $\lvert\zeta\rvert\le\tfrac13$, where $d\mu=4\lvert\zeta\rvert^2dA/\lvert\zeta^6D(1/\zeta)\rvert$. Each disc is cut into dyadic squares, 28,411 in total, down to side $2^{-13}$. On a square the polynomial is re-expanded over $\mathbb Z[i]$ and split as a quadratic part plus a tail. A tangent line and a chord of $t\mapsto t^{-1/2}$ give polynomial lower and upper bounds for $1/\lvert D\rvert$, whose moments over the square are exact rationals with denominator 315. The six roots are enclosed in discs of radius $2^{-40}$ by $\min_j\lvert x-\rho_j\rvert\le6\lvert D(x)\rvert/\lvert D'(x)\rvert$. The 57 squares inside a disc of radius $R=2^{-11}$ about a root are skipped, and each such disc has mass at most $8\pi R/\prod m_{ij}$, where the $m_{ij}$ bound the distances to the other roots from below and $\pi<\tfrac{355}{113}$. The lower Gram matrix, the true one and the upper one plus the skipped mass are ordered in the Loewner sense, so their determinants bound $\det G$. The matrix $L$ uses a field $v$ that is constant on each square and the lower density, which the previous paragraph allows. $N(z)$ is bounded through $\lvert w+U\rvert\le(\lvert w+U\rvert^2+t^2)/(2t)$.

| Quantity | Response | This audit, certified | Double precision |
|---|---|---|---|
| $w_1$ | $(13.81177247,\,15.26912116)$ | $(14.4110,\,14.6385)$ | $14.4643846$ |
| $w_2$ | $(424.27725808,\,3257.36434522)$ | $(539.99,\,2925.92)$ | between $546.217$ and $2842.2425$ |
| $\kappa$ | $(-5.46315236,\,-3.32455458)$ | $(-5.3134,\,-3.6079)$ | between $-5.2807$ and $-3.6313$ |
| $A_*$ | $(-20.46053238,\,-18.32193460)$ | $(-20.3108,\,-18.6052)$ | — |

All four end points of the response follow from the exact bounds by rational comparison. The double-precision column comes from a separate spectral quadrature in polar coordinates about each root, run at two discretisations. It reproduces the prompt's pre-flight values $G_{00}=14.16284526$, $G_{01}=-3.93443389$, $G_{11}=15.86532846$ and $N(z)=12.6491559$, and lies inside the certified column. The pre-flight's numerical best frame would raise the lower end of $\kappa$ to about $-4.87$; that frame was not re-derived here. [Quadrature](../checks/fable_audit_w10_05_06_check.py#L956-L1037)

**The constant.** With $g=2$, $\varepsilon=1$, $\Delta=0$, $\nu_{277}=1$, $\tau_{277}=\tfrac53$, $\delta=\ell=\log277$, the four inequalities read $A\ge\kappa-4\ell$, $A\ge-10\ell$, $A\ge\kappa-\tfrac83\ell$ and $A\ge-\tfrac{25}3\ell$. The third dominates because $\kappa>-\tfrac{17}3\ell$. Hence $A_*=\kappa-\tfrac83\ell$. Both $A=0$ and $A=-\tfrac{91609673}{5000000}=-18.32193460$ are admissible, the second with margin $0.28$ against the certified bound. The right sides at $A=1000$ are $1022.4961$, $1061.8642$, $1014.9974$ and $1052.4908$, as in the prompt. *Response* *(private archive)*

**Why $A_*$ is `QUALIFIED`.** The formula uses the archive values of `nu`, `tau` and `nodeSum`, so it inherits the dictionary of §6.5. It is also a statement for $F=E=\mathbb Q$, this model and these two frames. `BoundsWith` quantifies over every base change and every frame; frame independence of $\kappa$ is classical and is also the archive conjunct `DegreeIdentities`. The response states both restrictions.

## 7. `W10-06` in detail

### 7.1 Blindness and the label (Task A.1)

Checked on the 60 even permutations. *Response A1* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L1349-L1499)

- The classes have sizes $1,15,20,12,12$ and the five characters are orthonormal.
- For one subgroup from each of the nine conjugacy classes of subgroups, the permutation character takes equal values on $5A$ and $5B$.
- $\chi_3-\chi_{3'}=\sqrt5\,\delta$ with $\delta=1_{5A}-1_{5B}$; $\chi_3^2=1+\chi_3+\chi_5$, $\chi_{3'}^2=1+\chi_{3'}+\chi_5$, $\chi_3\chi_{3'}=\chi_4+\chi_5$; $\delta(g^k)=\bigl(\tfrac k5\bigr)\delta(g)$; exactly 12 elements square into each class.
- Tame inertia $C_3$ at 41959 gives conductor exponents $2,2,2,4$. Hence $d_L=41959^{40}$, and $d_K=41959^8$ for the field $K=L^{C_5}$ of degree 12.
- Modulo 4 the Hensel lift of Frobenius is $x\mapsto x^2+2x+2$, of order five, with Vandermonde $1\equiv-41959$. So 2 is $5B$. [Check](../checks/fable_audit_w10_05_06_check.py#L1294-L1318)

These reproduce the prompt's pre-flight, [R4](fable_meet_the_integers_core_definition.md#L140-L155) and [B214](../../wiki/pages/10-verified-building-blocks.md#b214-the-oriented-five-cycle-classes-and-the-brauer-identity).

### 7.2 What the two archive statements give (Task A.2)

[`ArtinConjecture`](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L57) asserts an entire function agreeing with the Euler product for $\Re s>1$. It contains no gamma factor, conductor or functional equation. [`ExtendedRiemannHypothesis.Statement`](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) asserts an entire $Z$ equal to $(s-1)\zeta_F$ for $\Re s>1$ whose zeros with $\Re s>0$ lie on the line. The response uses the functional equations as standard theorems and says so.

The induction identities were computed: $\operatorname{Ind}_{C_5}\psi=\chi_3+\chi_4+\chi_5$ and $\operatorname{Ind}_{C_5}\psi^2=\chi_{3'}+\chi_4+\chi_5$ up to the labelling of $\psi$, with $H_1=H_4$, $H_2=H_3$ for $H_j=L_K(\psi^j,s)$. So $R=H_1/H_2$ and $\zeta_L=\zeta_KH_1^2H_2^2$. A zero of $H_1H_2$ off $s=1$ is a zero of $\zeta_L$, and $H_1(1)H_2(1)\ne0$ by the simple poles. Hence ERH for $L$ alone places every pole of $D=-\tfrac1{\sqrt5}R'/R$ with $\Re s>0$ on the line. $R(s)=R(1-s)$ needs equal root numbers, which holds for orthogonal characters. The proof is valid. The general statement that ERH puts the zeros and poles of an Artin function on the line is in the [wave-06 reread](../wave-06/alpoge_post_reread_fable.md#L206-L206). *Response A2* *(private archive)*

### 7.3 The explicit formula, the residues and the census (Task A.3)

**Formula.** The inversion $B_5=\sum_k\mu(k)\bigl(\tfrac k5\bigr)\Psi_\delta(x^{1/k})$ was checked on the census data at $x=10^6$. Perron inversion gives $\Psi^*_\delta(x)=D(0)+\frac1{\sqrt5}\sum_\rho\Delta m_\rho\,x^\rho/\rho$ with $\Delta m_\rho=\operatorname{ord}_\rho L_{3'}-\operatorname{ord}_\rho L_3$: $D$ is regular at $0$ and $1$, the trivial zeros have order exactly 3 for both factors and cancel, and so do the equal local factors at 41959. Under the critical-line conclusion the $\sqrt x$ terms are the central term and the oscillating sum, as displayed. Both central orders are even, because the root number is $+1$. *Response A3* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L1577-L1594)

**Indefinite residue divisor.** Under ERH for $L$ write the completed $H_j$ as centred Hadamard products. Their quotient is $R$, which tends to 1 exponentially on the positive real axis. If one sign of the multiplicity difference occurred finitely often and the other infinitely often, finitely many factors of the infinite side would outgrow the finite side while the rest stay at least 1, so $R$ would tend to $0$ or $\infty$. If both occurred finitely often, $R$ would be a rational function tending to 1 exponentially, hence $R=1$, against the Euler factor at 2, where the two characters differ. The argument is valid and needs no Artin hypothesis. It gives no sign change of $B_5$, as the response says. *Response* *(private archive)*

**Residue bound.** Under Artin entireness and ERH, each zero with $\lvert\gamma\rvert\le T$ contributes at least $a/(a^2+T^2)$ to $\Re\,\Lambda_j'/\Lambda_j(\sigma)$ at $\sigma=T+2$, $a=T+\tfrac32$. With $\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}(\sigma)\le\tfrac12\log\frac\sigma{2\pi}$ and $\lvert L_j'/L_j(\sigma)\rvert\le3b(\sigma)$, each factor has at most $F(T)[\log41959+\tfrac32\log\frac\sigma{2\pi}+3b(\sigma)]$ zeros in the window, and the displayed bound is the sum over the two factors divided by $\sqrt5$. The second bound $N_L(T)/(3\sqrt5)$ follows from $\zeta_L=\zeta L_3^3L_{3'}^3L_4^4L_5^5$. The verifier checks $-\zeta'/\zeta\le b$ and $\psi(u)\le\log u$ at sample points and evaluates the first bound: $209.8$, $2652.3$ and $32650.7$ at $T=10,100,1000$. *Response* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L1597-L1610)

**Census.** Every prime below $10^6$ other than 41959 was classified from scratch. $x^p$ is computed in $\mathbb F_p[x]/(f)$; the order of Frobenius gives the classes $1,2,3$; for order five the Vandermonde of the Frobenius orbit is $\pm41959$. Below 2000 the classes agree with a direct count of roots. The lists through 400 agree with the prompt. [Classifier](../checks/fable_audit_w10_05_06_check.py#L1223-L1291) · [Census](../checks/fable_audit_w10_05_06_check.py#L1502-L1594)

| $X$ | Unramified primes | $(1,2,3,5A,5B)$ | $B_5(X)$ |
|---:|---:|---|---:|
| $5000$ | 669 | $(11,164,216,133,145)$ | $-86.811094894920749$ |
| $10^4$ | 1229 | $(21,316,385,257,250)$ | $82.633805317075005$ |
| $20000$ | 2262 | $(35,584,724,462,457)$ | $67.2642$ |
| $10^5$ | 9591 | $(161,2488,3147,1903,1892)$ | $167.795430733017696$ |
| $10^6$ | 78497 | $(1264,19790,25967,15874,15602)$ | $3662.837560578725326$ |

The four rows of the response agree to all printed digits, as do the quotients by $\sqrt X$. The products $P_A$ and $P_B$ have 291496 and 286212 bits, and a 300-bit interval evaluation puts $B_5(10^6)$ inside the response's 40-digit enclosure. The row at 20,000 is not in the response. It reproduces the committed [R4](fable_meet_the_integers_core_definition.md#L153-L153), as do the lifts of Frobenius modulo 9 and 25 and the signs $-,+,-$ at $5,7,11$ computed modulo $p^2$.

### 7.4 Beyond the polynomial wall (Task A.4 and A.5)

In the function-field control over $\mathbb F_{11}$ the two factors are $1\pm\sqrt5\,T+11T^2$. $\det(1-TF\mid V\otimes V)=(1-11T)^2(1+17T+121T^2)$ and $\det(1-TF\mid V\otimes V')=(1+11T)^2(1-17T+121T^2)$, by companion matrices over $\mathbb Q(\sqrt5)$; the second equals $\tfrac{20}{11}$ at $T=\tfrac1{11}$. $Q_mQ_m'=\Phi_{10}(11^mT^{2m})$ for $m\le3$. For $m\le200$ the sets $P_m$ and $N_m$ have $4m$ elements each, are disjoint, inverse-closed and stable under $u\mapsto-u$, and the multiplicities are $2+8m$ and $-8m$. The genuine normalised eigenvalues are not roots of unity, since $(u+u^{-1})^2=\tfrac5{11}$, so there are no cross terms and the statement holds for every $m$. *Response A5* *(private archive)* · [Check](../checks/fable_audit_w10_05_06_check.py#L1613-L1667)

The invariant is correct and uniform. It is the non-effectivity of the counterfeit expressed as one integer, because $\sum_un(u)n(u^{-1})$ counts squared multiplicities on an inverse-closed spectrum. [B180](../../wiki/pages/10-verified-building-blocks.md#b180-counterfeits-at-every-fixed-11-adic-precision) recorded the same defect as $4m$ uncancelled poles in each factor. The added roots have slope $\tfrac12$ while the unit roots 7 and 4 are untouched, so unit-root data at any Witt length cannot see them; the response's `REFUTED` label for that candidate is right. The construction of a quadratic cover $u^2=h_0+Mv^N$ with prescribed local weights is correct; the verifier builds one example over $\mathbb F_{11}$ with weights $+,-,+$ at $v=1,2,3$. The response draws no separation theorem from it. In the number field the self-tensors have a simple pole at $s=1$ and the mixed tensor has none, for either orientation, so this test carries no orientation there. The closing comparison of archimedean with cohomological data is descriptive and has no verdict.

For Task A.5 the response proves the negative alternative: the exchange preserves every listed premise and reverses $B_5$, so no theorem from those data fixes the sign. The positive statements are the unconditional finite sign at $10^6$ and the conditional size bound.

### 7.5 The local object for `11a1` (Task B.1 and B.2)

Setup: $c_n$ for $n\le1000$ from the cubic $F(T,w)=0$ by an integer recurrence, with $F(T,w(T))=0$ rechecked coefficientwise; $a_n$ for $n\le20000$ from the eta product. The point counts for $p<100$, the Hecke relation and $\lvert a_n\rvert\le d(n)\sqrt n\le2n$ hold. The values $c_1,\dots,c_{15}$, $c_{25}$, $c_{49}$ and $a_p$ for $p\le97$ agree with the prompt. All 2,036 congruences $c_{np}-a_pc_n+p\,c_{n/p}\equiv0\pmod{p^{1+v_p(n)}}$ with $np\le1000$ at good $p$ hold. [Series](../checks/fable_audit_w10_05_06_check.py#L1676-L1723) · [Checks](../checks/fable_audit_w10_05_06_check.py#L1726-L1960)

**B1.** The decoder was implemented as stated. For each of the 21 ordinary primes below 100 the least $(n,p^k)$ leaving one candidate in the Hasse interval is $(p,p)$ for $p\ge13$ and $(p^2,p^2)$ for $p=3,5,7$. Below order $p$ nothing is decided. At $3,5,7$ two candidates survive at order $p^2-1$ with any precision, and at order $p^2$ with precision $p$. All 21 rows agree with the response, as do $(c_p,c_{p^2})$ modulo $p^2$, namely $(8,7)$, $(6,1)$, $(5,32)$, and the failed residues $3,5,14$. The committed [R3](fable_meet_the_integers_core_definition.md#L129-L129) statements are reproduced as well: $c_p\equiv a_p\pmod p$ through 359, and decoding at the 66 primes from 17 to 359. The minimality is a statement about this decoder, as the response says. *Response B1* *(private archive)*

**B2.** The ratios $c_{p^2}/c_p$ are $2,21,26$ modulo $9,25,49$ and satisfy $\alpha+p/\alpha\equiv a_p$. The coefficient of $x^{p-1}$ in $(4x^3-4x^2-40x-79)^{(p-1)/2}$ is $a_p$ modulo $p$ for odd good $p<100$. The finite eta product has degree $1+N(N+1)+11h(h+1)$ and absolute coefficient sum at most $4^{N+h}$ at $p=5,7,13$. *Response B2* *(private archive)*

**Growth.** $\operatorname{disc}_wF=-(10380T^6+860T^5+3519T^4-316T^3+138T^2+20T+79)$. Its six roots were enclosed rigorously and have moduli $0.3717410700$, $0.3869700725$ and $0.6064527160$ in conjugate pairs, inside the three stated intervals. On $\lvert T\rvert=\tfrac{19}{50}$ every root of the cubic has modulus at most $\tfrac{31}{25}$, and $1/\lvert F_w\rvert=20\lvert w_j-w_k\rvert/\sqrt{\lvert B(T)\rvert}<40000$. But $\lvert c_{1000}\rvert(\tfrac{19}{50})^{999}=29{,}971{,}185.0\ldots$, which contradicts Cauchy's bound if $1/F_w(T,w(T))$ were holomorphic on the closed disc. The radius is therefore the nearest modulus and $\log(1/R)=0.9895577\ldots$. The argument is rigorous. The prompt and [R3](fable_meet_the_integers_core_definition.md#L131-L131) already had the rate and the sextic; the proof that the selected branch is singular there is new. *Response* *(private archive)*

The prefix-height formula is `QUALIFIED`. It follows from the standard transfer theorem at a pair of square-root branch points, which the response invokes without proof. Numerically the $O(1)$ term stays between $-2.98$ and $-1.72$ for $N$ from 50 to 1000.

### 7.6 Aggregate costs and the global boundary (Task B.3 and B.4)

**Costs.** $P=(5,5)$ has $2P=(16,-61)$ and $4P=(5,-6)=-P$. So $a_p\equiv p+1\pmod5$ at good $p\ne5$, checked to 20,000, and all 23 supersingular primes $p\ge5$ below 20,000 are $4\bmod5$. At $X=100$ every entry of the response's table is reproduced: 21 primes, order sum 1067, shared order 97, 6821 modular bits, 132 and 6233 and 43144 magnitude bits, the index $19970684393192495842194004740953175$ and 348 bits for the full index. $I_{\rm all}$ was confirmed by exhaustion for $N=9$, $p=3$: index $81=3^{v_3(9!)}$. $S(X)\log X/X^2$ is $0.491$, $0.515$, $0.524$ at $X=10^2,10^3,10^4$. *Response B3* *(private archive)*

The aggregate orders $\Theta(X^2)$ for separate modular prefixes, $O(X\log X)$ for a Fourier prefix and $O(X)$ for Frobenius polynomials follow from the prime number theorem and $\lvert a_n\rvert\le2n$. The two integral-prefix orders have rigorous upper bounds from the radius of convergence; their lower bounds use the transfer theorem of §7.5. Since these encodings differ by powers of $X$, no cost lower bound holds for every representation, and the response's `REFUTED` label is right.

**Sign.** $\theta_E$ at $50,100,200,10^3,10^4$ and the square sum $-1029.6881$ at 1000 agree with the prompt. The Abel identity for $\sum a_p\log p$ holds numerically at $10^4$. *Response* *(private archive)*

**Equivalence.** The proof is valid. $f(it)>0$ and $f(i/(11t))=11t^2f(it)$, checked numerically, give an entire Mellin transform that is positive on the real axis, so $L(E,\sigma)>0$ for $\sigma>0$; numerically $L(E,1)=0.2538418608559107$. The prime-power correction is holomorphic for $\Re s>1$. Landau's lemma applied to $A(x)+C_\varepsilon x^{1+\varepsilon}\ge0$ then excludes zeros with $\Re s>1+\varepsilon$. The converse is the standard conditional bound. *Response B4* *(private archive)*

The response presents this as a further result. The implication from the one-sided bound to the Riemann hypothesis for `11a1` is already in the [wave-06 reread](../wave-06/alpoge_post_reread_fable.md#L192-L198) and on [wiki page 07](../../wiki/pages/07-artin-and-converse.md). The converse is standard. The positivity $L(E,\sigma)>0$ from the eta product is a small addition.

**Supersingular primes.** $a_{19}=a_{29}=0$, $c_{19}\equiv0$, $c_{29}\equiv0$, $c_{361}\equiv-19\pmod{361}$ and $c_{841}\equiv-29\pmod{841}$. *Response B5* *(private archive)*

## 8. Hidden hypotheses, corrections and limits

**Hypotheses behind the `QUALIFIED` verdicts.**

1. *Classical dictionary (W10-05 B.2).* The values of `nu` and `tau` assume that archive models over the local ring are classical nodal models and that `IsThick` defines a unique thickness. The archive states both as unproved conjuncts, `FibreIdentities` and `NodeIdentities`.
2. *Scope of $A$ (W10-05 B.4).* $A_*$ inherits the first hypothesis. It is for $F=E=\mathbb Q$ and one model, and says nothing about `BoundsWith` for other base changes.
3. *Transfer theorem (W10-06 B.2).* The $-\tfrac12\log N$ term and the lower bounds for the integral-prefix costs are not proved in the response.

**A step borrowed from the corpus.** The `IsStable` clause and the unit wedge indices both need every archive generator to differ from $\theta$ or $\eta$ by a unit. The response asserts it. The kernel-verified `unitComparison277` proves it, and §6.6 gives the short passage from tensor degree one to degree two.

**Corrections to the responses.**

- W10-05 counts 75 zero-face checks; there are 61 distinct points.
- W10-05 presents the tower sandwich as a result of the run. The proof is correct, but the corpus already had the sandwich with a kernel proof.
- W10-06 states $S(X)\sim X^2/(2\log X)$ on the assumption that the ordinary primes have density one. For a curve without complex multiplication the supersingular primes have density zero by a theorem of Serre, so the asymptotic is unconditional. This is a recalled theorem, not checked here.
- W10-06 presents the equivalence with the elliptic Riemann hypothesis as new. Its main direction is in the corpus.

**Corrections to the prompts.** The W10-05 prompt says the ladder feeds `cRel`; it does not. It calls $6=3+1+2$ a candidate; the forensics catalog had it as derived.

**Limits.** No Lean was written or compiled; the kernel-verified lemmas are used as reported in the committed finding and in the Gate-B audit of the same bytes, after reading their statements. Recalled theorems were not re-proved: stable reduction, Hecke's continuation, root numbers of orthogonal characters, conditional prime-sum bounds, the transfer theorem and Serre's density theorem. The census, the series and the enclosure are exact computations; the quadrature column, $\theta_E$, $L(E,1)$ and the eta inversion are floating-point or multiprecision checks. The uncaptured certificates of both responses were not seen.
