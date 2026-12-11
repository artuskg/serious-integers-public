# Independent Cross-Family Audit & Blind Holdout Grading: Wave 12 `5.6 Pro` Swarm Batch B (`W12-P09`, `P10`, `P11`, `P13`, `P14`, `P15`)

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor and grader (`fable-w12-swarm-b`).
**Audit pin:** `c338301d7ebb0f015e70cd05a4131744647d3cf7`. The branch advanced concurrently, to `c5fc5ee0ab06187aa9b36025ea0d55e51e6b9d2e` at the last check, 10 commits after the pin. None of those commits changes the six prompts, the manifest holding the key or the 41 archive files. The six responses are untracked files. They are bound below by size and SHA-256, and the session ledger holds the same six digests.
**Verifier:** [fable_audit_w12_p09_p15_check.py](../checks/fable_audit_w12_p09_p15_check.py), SHA-256 `7ba767fa5e860924fad206d9faf009ae08199cd36a3105812362c8470cba80cb` (`104,195` B, `1,915` lines, `253` `require` call sites, `36` `rejects` call sites that execute 50 mutation tests, no `assert`). All seven stages exit `0` in **`1.58 s`** ([section 6](#6-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity, fidelity to the unmodified archive predicates and independent recomputation. The responses' own scripts, logs and attachments were not collected, so nothing below relies on them.
**Baselines:** the pre-registered holdout key ([manifest](w12_56pro_swarm_manifest_astra.md#L56-L66)); the degree $\le6$ theorem on $X_7$ ([audit](../wave-11/astra_audit_fable_x7_d6_classification.md#L3-L12)) and Module #83 ([certificate](astra_w12_x7_complete_d6_lean_certificate.md#L3-L3)); Module #76 ([stable model of `277.a`](../wave-11/astra_w11_bmy_globalmodel_277a.md#L3-L3)) and Module #81 ([marked forms on `277.a`](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md#L3-L3)); the Batch A audit ([N1](../wave-11/fable_audit_w11_p01_p06_swarm.md#L33-L37)).

Evidence classes: **exact** means integer or rational arithmetic in the verifier. **numerical** means IEEE doubles or `mpmath` without an enclosure. **derived** means a paper argument checked by hand, with its algebraic identities in the verifier. Section 7 lists what was not machine-checked.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W12-P09* *(private archive)*** blind reconstruction, no attachment | `27,489` B `b0f0bb973b4019e88db37c0cc1684628c420ff0ed4521021586c2ca60098dbcc` | Mathematics **`VERIFIED`**; headline **`QUALIFIED`** | Holdout: **0 exact coefficients**; 3 `MATCH`, 1 `PARTIAL`, 7 `MISS` on 11 pre-registered components ([section 2](#2-w12-p09-blind-holdout)). |
| ***W12-P10* *(private archive)*** Test C, complete linear systems | `9,236` B `1991f02d5f5b3fec1c80a4fc5c4f45f9b22e43090dbcf5fd21a3b6e8d8d0e793` | **`VERIFIED`**; two items **`QUALIFIED`** | Negative: no source of local congruences forces a relation. The blind rule's zero determinant is a rank-one accident, and out of sample a factor $617{,}954$ is missing. |
| ***W12-P11* *(private archive)*** exponent 160, window $2g..4g$, jump depths | `35,317` B `9540f1a888ef955bfe38576c803e069d36fa0124ce9a4c1bea59d74fdd47312a` | **`VERIFIED`** | No mechanism for $160$. It stays OPEN, as P11 says. Exact: both printed cores are powers of $Q_d=((d+3)!)^{80}(n+2)$. |
| ***W12-P13* *(private archive)*** rational septics on $X_7$ | `30,580` B `3f0bc6249a29ed8dab8aec80a813c8d91c60630e52cd038066476c9f9417fca9` | **`VERIFIED`**; overall **`OPEN`**, as P13 says | Degree seven becomes a finite contact-divisor search over $\mathbb F_{29}$ and $\mathbb F_{71}$. With the in-repo degree $\le6$ theorem the reduction is unconditional. |
| ***W12-P14* *(private archive)*** `277.a` and $y^2=x^5-1$ | `30,121` B `1702a7e07d8ffec97b26cddc9b8c42c6a481d00b25c3e08b4dde6fc7bbfd6f70` | `277.a`: **`VERIFIED`**, one figure **`QUALIFIED`**. Control, degrees 3 and 4: **`REFUTED`** | $\kappa(C)$ reproduced and sharpened. The control's evaluation ideal is $20\mathbb Z$ in degrees 3 and 4, where P14 states $10\mathbb Z$. |
| ***W12-P15* *(private archive)*** rank-19 ADE double sextics | `22,903` B `24b9320c40c79394f6a2c6205e32c299c2a0f8782c69508f9668b988edea72f1` | **`VERIFIED`**; new | $d_U\equiv0$ on the whole smooth locus of both surfaces. This closes B269. |

Prompt digests: [P09](web_ui_prompts/prompt_w12_p09_56pro_frobenius_free_spez_definitions.md) `6f2f476d434ba3b975d8ab505fae50de49288a0386b2ad1c140f6e2b05e50e12`, [P10](web_ui_prompts/prompt_w12_p10_56pro_testc_complete_linear_systems_noncm.md) `48868aafe9a62d5953779bb648ee2a54786109d10e60e97ac6235b58603a20fd`, [P11](web_ui_prompts/prompt_w12_p11_56pro_exponent_160_and_2g4g_provenance.md) `1bb059bdb54c204e0f52752d6398568325c115c67c3d0492093925ec548870ce`, [P13](web_ui_prompts/prompt_w12_p13_56pro_x7_nonplanar_rational_septics_d7.md) `bc7905e56b385584606add20d78d7bfd13ef8531307c25634881631a3ae48e6e`, [P14](web_ui_prompts/prompt_w12_p14_56pro_genus2_277a_arakelov_kappa_and_psi.md) `731977a516c225abcc18bf3e6c9c28a122d80220cd3fee272624f882231d116c`, [P15](web_ui_prompts/prompt_w12_p15_56pro_k3_ade_rank19_kobayashi_vanishing.md) `cc1f6fcdf74e8782a62481bb8fe5ba960fbeebd0c575eb9d2f13c54c67e077d0`. Manifest `d00f9fc94be4844031899b18523030d1bed363b69c0fb9cbf66a4eeedbba9f4a`.

**Digest note.** The audit brief quoted a 65-character string for W12-P15, `24b9320c40c79394f6a2c6205e12c6299c2a0f8782c69508f9668b988edea72f1`. That is not a SHA-256. It differs from the digest above by one substituted and one inserted character. The file on disk and the session ledger agree on the 64-character digest in the table. This is a transcription slip in the brief, not a custody failure. [Check](../checks/fable_audit_w12_p09_p15_check.py#L81-L81)

---

## 2. `W12-P09`: blind holdout

### 2.1 Pre-registration

The key is eleven lines of the manifest ([lines 56–66](w12_56pro_swarm_manifest_astra.md#L56-L66)). Their SHA-256 is `870630c770a56ee91d7dc6b8fd7c37f84b8a58223ed3044ce020463e8d8cf72a` at commit `4d637a7` (2026-12-11T04:25:51+07:00), at the pin and in the working tree. The ledger records the send at 2026-12-10T21:29:30Z, 3 min 39 s after that commit, with the attachment field "NONE (blind holdout)", and the collection at 22:52:23Z.

The prompt transcribes nine ranges of `SharpMordellConjecture.lean` between lines 44 and 626 and asks for three forecasts ([request](web_ui_prompts/prompt_w12_p09_56pro_frobenius_free_spez_definitions.md#L78-L86)). It contains none of the three keyed locations: lines 593–594 and 667–678 of that file, `BogomolovMiyaokaYau.lean:242–248` and `AbcInequalityRelative.lean:25–36`. It contains none of the strings `4 * s`, `160`, `factorial` or `thickness`. The key predates the send and the answer was blind to it.

### 2.2 The original forecast, preserved verbatim

Lines 822–826 of the response (five lines, 2,438 bytes with the four line breaks between them, SHA-256 `044c44ffbd1a401eda888c68ba383cb7903d736117ee7a7852b35599e9b19455`), copied by script without change before scoring. *Source* *(private archive)* · [Digest check](../checks/fable_audit_w12_p09_p15_check.py#L105-L105)

| ID | Fixed prediction | What would refute it | Forcing invariant | Underdetermined part |
|---|---|---|---|---|
| **B1 — additive comparison loss** | For metrics on \(\psi^{\otimes N}\) with local logarithmic distortion \(B_w\), the normalized loss obeys \(\displaystyle C_{\rm cmp}\le\frac{1}{N[E:\mathbb Q]}\sum_w n_wB_w\). It is additive over places, inverse-linear in \(N\), and degree-stable after normalization. **Exact structural prediction, not a numeric value.** | A fixed \(N\) and fixed distortion sum for which the height loss exceeds the displayed bound, or grows with \([E:\mathbb Q]\) after normalization. | The \(L^1\) distance between adelic metrics and the product formula. | The actual \(B_w\), the support of bad places, and whether the bound is attained. |
| **B2 — local degeneration penalty** | For a simple unstacked degeneration \(uv=q\), the normalized cotangent penalty is \(\displaystyle \delta_w=-\log|q|_w=\operatorname{ord}_w(q)\log Nw\ge0\). For an \(m\)-pluriform it is \(m\delta_w\) before dividing by \(m\). **Exact sign and coefficient \(+1\) in the transverse case.** | A negative correction, nonlinear dependence on \(\operatorname{ord}_w(q)\), or coefficient different from \(1\) for a simple transversal four-point degeneration with the standard normalization. | The coefficient \(1\) of the exceptional divisor in the relative dualizing sheaf, as in (17). | Stack stabilizers, tangency multiplicities, simultaneous nodes, and bounded metric terms. |
| **B3 — effective global constant** | For fixed \((g,n)\), presentation height \(H_0\), degree cap \(d\), and slope precision \(\varepsilon\), an effective construction can be chosen with \(\displaystyle \log C_{\rm eff}\le A_{g,n}\left(\frac{d(H_0+1)}{\varepsilon}\right)^{A_{g,n}}\). Thus the normalized constant is singly exponential in a polynomial of \(d,H_0,\varepsilon^{-1}\); the unnormalized additive term is \([E:\mathbb Q]C_{\rm eff}\). **Scale prediction only.** | A proved unavoidable growth faster than \(\exp((d/\varepsilon)^A)\) for every fixed \(A\), noncomputability of the constant, or residual discriminant dependence outside the conductor term. | Degree scaling (5) forces the linear unnormalized field-degree factor; Hilbert-polynomial growth motivates, but does not prove, the precision scale. | The exponent \(A_{g,n}\), leading coefficient, and whether polynomial rather than exponential dependence is possible. |

### 2.3 Scorecard against the pre-registered key

The key asks for exact coefficients, structural predictions and stated underdetermination to be scored separately for each row.

| # | Key row | Component | Archive, read literally | P09 forecast | Score |
|---:|---|---|---|---|---|
| 1 | Additive loss | exact factor | `+ 4 * s`, seven occurrences ([593–594](../../statements_only/statements_only/SharpMordellConjecture.lean#L593-L594), [667–678](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L678)) | none: "not a numeric value" | `MISS`; underdetermination stated |
| 2 | Additive loss | linear field-degree cost | $4s$ with $[F:\mathbb Q]\le s$, inside a bound that is not divided by $[F:\mathbb Q]$ ([372–373](../../statements_only/statements_only/SharpMordellConjecture.lean#L372-L373)) | unnormalised term linear in the degree, stable after normalisation | `MATCH`, low specificity |
| 3 | Additive loss | additive form, slope unchanged | `HeightWith` keeps the slope $1+1/(s+1)$ of `DiscHeightAt` and adds the loss to the constant | additive over places | `MATCH` |
| 4 | Boundary profile | sign | $\rho\ge0$ ([245](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245-L245)) | $\ge0$ | `MATCH` |
| 5 | Boundary profile | leading coefficient | $3$ | $+1$, committed as exact | `MISS` |
| 6 | Boundary profile | variable | $s=\sum1/\text{thickness}$ ([247–248](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L247-L248)) | linear in the thickness $\operatorname{ord}_w(q)$ | `MISS`; P09's own refuter "nonlinear dependence" is met |
| 7 | Boundary profile | saturation | branch change at $3s=g-1$, values below $2g-2$ | none | `MISS` |
| 8 | Global constant | factorial shift | $(r+3)!$ ([36](../../statements_only/statements_only/AbcInequalityRelative.lean#L36-L36)) | polynomial in the degree cap | `MISS` |
| 9 | Global constant | exponent | $160$ | $A_{g,n}$, declared underdetermined | `MISS`; underdetermination stated |
| 10 | Global constant | precision | $(n+2)^2$ with $\varepsilon=1/(n+1)$ | polynomial in $1/\varepsilon$, exponent left open | `PARTIAL` |
| 11 | Global constant | exponentiations | $C=2^{2^H}$ and $E=2^H$ | one: $\log C_{\rm eff}\le A\,(\cdot)^A$ | `MISS` for $C$ |

**Tally: `MATCH` 3, `PARTIAL` 1, `MISS` 7. Exact coefficients matched: 0.** By row: additive loss 2 of 3, boundary profile 1 of 4, global constant 0 of 4 with one partial. [Literal checks and tally](../checks/fable_audit_w12_p09_p15_check.py#L268-L401)

### 2.4 Reading the score

- **Row 1.** The structure was right and the number was withheld. After the pin the repository proved the transfer from `DiscHeightAt` to `HeightWith` with the loss $\tfrac12\log(256/\pi)=2.2002$ per unit of $[F:\mathbb Q]$, so the printed $4$ is a round bound ([Pair 3](astra_w12_pair3_unconditional_lean.md#L3-L3)). B1's shape, a sum of local metric distortions that is stable after normalisation, is that mechanism. P09 did not predict the split by receiving predicate: all seven occurrences sit on forms-type receivers and none on a disc-type predicate.
- **Row 2.** The one exact commitment failed, and it failed on the variable. In genus four a single node of thickness $1,2,3,4$ gives $\rho=3,\tfrac32,1,\tfrac34$. The profile falls as the thickness grows and is not linear in it. B2 describes correctly a different quantity of the same file, `nodeSum`, which is thickness times a log norm with coefficient one ([250–251](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L250-L251)). The Wave 13 key for the next blind probe scores exactly this distinction ([fixture](../wave-13/w13_56pro_swarm_manifest_astra.md#L73-L73)).
- **Row 3.** B3 asserts that a smaller constant exists, so the archive cannot refute it. As a forecast of the printed constant it misses the factorial, the exponent and one exponential, and it hedged towards slower growth only. It did not predict the relative shape of `RelativeAt`, where $C$ multiplies a base-field term ([25–28](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L28)). Over $k=\mathbb Q$ that term equals $C$, so B3's discriminant refuter is not triggered in its own scope.
- **Calibration.** Two rows declared their numbers underdetermined and were right to. The single exact commitment was wrong. As the key says, a match measures predictive specificity and proves no comparison.
- **Fourth prediction.** Product-formula invariance, with an unmatched factor $\tfrac12$ moving the height by $\log2$, is true and carries little information. No key row scores it. *Lines 828–858* *(private archive)*

### 2.5 Which comparison functors were built

The key ends by asking which comparison functors the blind answer constructed for four named settings.

| Setting | Built in P09 | Missing |
|---|---|---|
| Condensed analytic geometry over $\mathbb Z$ | none | The base keeps archimedean norms, whose unit balls are not rings, and proposes no analytic-ring structure. In the repository, solid, liquid or gaseous coefficients alone select neither the monic window nor the capacitary norm ([note](astra_w12_three_pillar_common_object.md#L44-L44)). |
| Hybrid analytic spaces | none | The base has one normalised point per place and forgets the skeleton. Reciprocal thickness is a quantity of the skeleton; this is the miss of Row 2. |
| Bounded Euler classes | none | The Milnor–Wood-type slope inequality is its equation (15), left OPEN. *Lines 282–316* *(private archive)* |
| Arakelov–Hodge metrics | yes, at the level of definitions: radii, logarithmic lattices and the $L^{2/m}$ unit mass *(lines 176–280)* *(private archive)* | The constant between the disc metric and the forms metric, which is the withheld Row 1. |

The other constructions are standard and correct: the Arakelov degree on adelic line bundles, reduction to Frobenius modules at good primes, and Hecke modifications of adelic bundles without Frobenius. On the in-repo scale, where 1 is a specified local model or test, 2 an exact benchmark and 3 the full pillar ([scale](astra_w12_three_pillar_common_object.md#L13-L13)), P09 scores about $(1,1,1)$. The in-repo constructions stand at $(2,1,1)$ and $(2,1,2)$.

---

## 3. Harvest: what is new and verified

Ranked by value. Each item names its evidence class and what it changes.

**H1. $d_U\equiv0$ on the whole smooth locus of the $2E_8+A_3$ double sextic (P15; exact and derived). New; closes B269.** For $w^2=F$, $F=y^3z^3-5x^2y^2z^2+15x^4yz-8x^5(y+z)+5x^6$, take the tangent line $L_0:40x+11y-64z=0$ at $p_0=[1:0:\tfrac58]$. Then $64^6F|_{L_0}=2^{18}y^2Q_4$ with $Q_4$ squarefree and $Q_4(1,0)\ne0$, and $L_0$ misses the three singular points. The pullback of $L_0$ is therefore a nodal curve whose normalisation is a compact genus-one curve mapping into $U$. Since $z''(0)=\tfrac5{32}\ne0$ the tangent lines move and sweep a dense subset. Two members meet over $[53:40:40]$, where $F=5^3\cdot13^4\cdot193\ne0$. Continuity of $d_U$ extends the zero class from a dense subset to $U$. The wiki records this extension as open (B269, and page 06). The same argument re-derives B141 for $4D_4+3A_1$ from an explicit conic family with $\det A_\lambda=4\lambda^2(\lambda-1)^2$. The archive consequence is $\lnot$`HyperbolicModulo` for the cone over $U$ with every proper exception set. *Claims* *(private archive)* · [Checks](../checks/fable_audit_w12_p09_p15_check.py#L1691-L1774)

**H2. The control's 2-adic threshold is $\lceil2m/5\rceil$ (derived here, exact arithmetic in the verifier). Corrects P14 and confirms W11-P02.** On $C_5:y^2=x^5-1$ marked at infinity, `IsIntegralForm` at $2$ forces $v_2(a_m)\ge2m/5$ for the top coefficient of every regular $m$-form. The proof uses one valuation that the definition must accept: the Gauss valuation with $w(x)=\tfrac3{10}$, extended to $\mathbb Q(C_5)$. With $z=y+1$ one has $w(z)=\tfrac12$, the extension is unique with residue degree two, $\{1,z\}$ is an orthogonal basis, and every $u\in\mathbb Q(C_5)$ has $w(u'/u)\ge-\tfrac3{10}$. The form $a\,(x\,dx/2y)^m$ has $w=v_2(a)-\tfrac7{10}m$ against $(dx)^m$, which gives the bound. The slope $\tfrac3{10}$ is the optimum of this argument. The same argument at $5$, with $w(x-1)=\tfrac14$, returns the threshold $\lceil m/8\rceil$ on which both responses agree. The evaluation ideals are therefore contained in $10\mathbb Z,10\mathbb Z,20\mathbb Z,20\mathbb Z$ for $m=1,\dots,4$. P14's $10\mathbb Z$ in degrees 3 and 4 is refuted. Its "local equation of the marked section" lives over the stable field and is not an element of $\mathbb Q(C_5)$, which is what `IsIntegralForm` quantifies over ([91–93](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L93)). Corrected enclosures, with W11-P02's sufficiency for the lower ends: $-5.1361\le H_3\le-4.3314$ and $-5.8496\le H_4\le-4.2401$. *P14's claim* *(private archive)* · [Derivation checks](../checks/fable_audit_w12_p09_p15_check.py#L1528-L1528)

**H3. Sharper $\kappa$ on both genus-two curves (numerical, not interval-certified).** For `277.a` an explicit real frame gives $W_2\le1883.50$ and a 32-sector minor sum gives $W_2\ge771.32$, so
$$-4.8692\le\kappa(C)\le-3.9764 ,$$
inside P14's $(-5.439,-3.346)$, which is inside the enclosure $(-5.46315236,-3.32455458)$ supplied by its prompt. The frame rows are $(0.850654,1,0.289803)$, $(-0.58415,0.842532,1)$, $(-0.371252,1,-0.676712)$ in the basis $1,x,x^2$. On the control an explicit complex frame gives $W_2\le233.19<P=271.6532$, so $\kappa(C_5)\ge-6.2392$ against P14's $-6.3918$: the monomial frame is not optimal there. Outside the verifier, thirteen of thirteen optimiser starts on `277.a` reach this frame, and a Monte Carlo estimate of the continuum limit of the minor sum gives $W_2\ge1099\pm2$, that is $\kappa(C)\le-4.33$. The conjectural value is $\kappa(C)=-4.8692$. Global optimality is OPEN. *P14's enclosure* *(private archive)* · [Sector sums](../checks/fable_audit_w12_p09_p15_check.py#L1438-L1438) · [Frame](../checks/fable_audit_w12_p09_p15_check.py#L1472-L1472)

**H4. Degree seven on $X_7$ is a finite search (P13; exact and derived).** An integral nonplanar rational septic over $\overline{\mathbb Q}$ specialises at $29$ and $71$ to a geometrically integral nonplanar rational septic over the prime field. Projection from a coordinate point then leaves effective divisors $E$ of degree seven on the plane Fermat septic $B$ with $[E-H_B]\in J(B)[7]$, each with exactly $q$ candidate forms. The raw sizes are $A_7(29)=14{,}410{,}111{,}488$ and $A_7(71)=3{,}790{,}825{,}025{,}074$, about $4.9\cdot10^7$ orbits at $29$ under the $294$ automorphisms of $B$. The zero-torsion stratum ($871$ and $5{,}113$ divisors) contains no nonplanar lift. P13 lists the two degree $\le6$ inputs as assumptions; the in-repo theorem supplies both ([section 5.4](#54-w12-p13)). The first count is the control of its prompt, returned unchanged. The second count, the fifteen partition strata, the residual sextic tables and the hyperflex rank $34$ are P13's own. *Verdict* *(private archive)* · [Checks](../checks/fable_audit_w12_p09_p15_check.py#L1050-L1185)

**H5. An all-degree endpoint for the control, reduced to one inequality (derived reduction; numerical evidence).** Put $\beta=x\,dx/2y$, $M_5=4.1658701130$ its mass, $g=\eta/\beta^m$ and $N=A^2-B^2(x^5-1)$ for $\eta=(A+By)(dx/2y)^m$ with unit top coefficient. $N$ is monic of degree $2m$, and Jensen's inequality gives
$$\operatorname{mass}(\eta)\ \ge\ M_5\exp\Bigl(\frac{2}{mM_5}\sum_{N(r)=0}U(r)\Bigr),\qquad U(r)=\int_{\mathbb C}\log\Bigl|1-\frac rx\Bigr|\,\frac{|x|^2\,d^2x}{4\,|x^5-1|}.$$
So $U\ge0$ on $\mathbb C$ would make $\beta^m$ the minimiser in every degree. The angular Fourier coefficients of $1/|x^5-1|$ are positive, which reduces $U\ge0$ to the positive real axis. Numerically $U(s)>0$ there: $U(\tfrac12)\approx0.004$, $U(1)\approx0.04$, $U(\tfrac32)\approx0.41$, $U(3)\approx1.34$, stable to within ten percent across three node densities. Near $0$ the angular average gives the leading term $\pi s^4/32$, and the computed ratio $U(s)/(\pi s^4/32)$ stays above $0.37$ on $0.1\le s\le1.5$. A direct search agrees: nine Nelder–Mead starts in each of degrees 3 and 4 return to $\beta^m$. If the inequality holds, then for every $m\ge1$, with W11-P02's sufficiency,
$$\mathrm{FormsLe}(m,A_5,h)\iff h\ \ge\ -\tfrac m2\log M_5-\lceil 2m/5\rceil\log2-\lceil m/8\rceil\log5 ,$$
and P14's boxes for $H_3$ and $H_4$ exclude the true values $-5.1361$ and $-5.8496$. In flat terms $(C_5,\beta)$ is the regular decagon surface and the statement is that its Green function with pole at the centre is smallest at the two cone points. This is a conjecture with a proof route, not a theorem. [Samples in the verifier](../checks/fable_audit_w12_p09_p15_check.py#L1667-L1667)

**H6. Test C stays negative, with one new exact value (P10; exact, one value numerical).** On $E_0$ the determinant-blind rule returns six points; its training determinant is zero only because the three points are $P$, $P+T_0$ and $\pm(2P+T_0)$. Out of sample the determinant is $-231{,}432{,}475$ and a factor $617{,}954$ is missing. On `11a1` over $\mathbb Q(\sqrt{-79})$ the margin is $-2.594$. Doubling to $128P$ gives $\hat h(P)=0.724453$, inside P10's interval $(0.71171,0.72572)$. With P10's two duplication constants, the upper one inferred from its interval, the same doublings give the bracket $[0.72429,0.72451]$. *Claims* *(private archive)* · [Checks](../checks/fable_audit_w12_p09_p15_check.py#L528-L717)

**H7. What the holdout says about a base for the Three-Pillar test.** The one over-committed forecast failed because the keyed profile depends on reciprocal thickness and saturates. A base with one normalised point per place cannot see that. A candidate base needs the dual-graph data of a degeneration before it can recover the boundary term of `BoundsWith`. The two Wave 13 blind probes, graded after the pin by another auditor, repeat the pattern: 0 of 6 and 0 of 9 keyed components, and the reciprocal-thickness row was omitted again ([scorecard](../wave-13/carbon_audit_w13_p07_p08_blind_holdouts.md#L63-L69)).

---

## 4. Refuted and qualified

| # | Item | Verdict | Reason |
|---:|---|---|---|
| R1 | P14: evaluation ideal $10\mathbb Z$ and finite term $-\log10$ in degrees 3 and 4 *(lines 542–561)* *(private archive)* | **`REFUTED`** | H2. The stable-lattice valuation gives only $m/5$; the rational Gauss valuation gives $2m/5$. |
| R2 | P14: $-4.442972839725096<H_3<-3.638253883508045$ and $-5.156435421968779<H_4<-3.546997509534678$ *(lines 1081–1088)* *(private archive)* | **`REFUTED`** as derived | The upper ends stay true and improve by $\log2$. The lower ends rest on the false sufficiency. Numerically the true values lie below both boxes (H5). |
| R3 | P14: sector bound $W_2>431.6458598$ *(lines 657–704)* *(private archive)* | **`QUALIFIED`** | True but weak. The same eight sectors give $638.82$, and $630.5$ after the stated pad of $0.002$ on every entry. The pad does not explain $431.6$. $W_2>430$ holds with room. |
| R4 | P14: lower ends $-2.989$ and $-3.985$ on `277.a` with witnesses $\tfrac1{20}\theta^3$, $\tfrac1{54}\theta^4$ *(lines 995–1018)* *(private archive)* | **`QUALIFIED`**, harmless | The ends follow from $2I_0<7.332$. The two named witnesses give $-2.9957$ and $-3.9890$. |
| R5 | P09: "succeeds at the level of a common arithmetic base and explicit comparison functors" *(line 912)* *(private archive)* | **`QUALIFIED`** | No functor to any of the four settings of the key was built (section 2.5). |
| R6 | P09: "second, multiplicity/Stepanov-style carrier" *(lines 449–503)* *(private archive)* | **`QUALIFIED`** | It is the bound $m|S|\le\deg L$ followed by the Hasse degree form $m^2-a_pmn+pn^2\ge0$. It is not a multiplicity construction. |
| R7 | P10: constants of the canonical-height interval *(lines 214–230)* *(private archive)* | **`QUALIFIED`** | The Bézout derivation is in an uncollected attachment. The interval itself is confirmed by independent doubling. |
| R8 | P10: "REFUTED: a bare Frobenius-graph Stepanov space gives an uncharged multiplicity surplus" *(line 338)* *(private archive)* | **`OPEN`** here | No derivation in the collected text. |
| R9 | P11: Szpiro endpoint $36m+42=6(n+2)$ at $n=6m+5$ read as propagated precision *(lines 301–328)* *(private archive)* | identity **`VERIFIED`**; reading **`QUALIFIED`** | The identity admits other substitutions. P11 itself keeps the origin of $80$ and $160$ OPEN. |
| R10 | Audit brief: digest of W12-P15 | transcription slip | See the digest note in section 1. |

---

## 5. Per-probe audit

Line numbers refer to the response files. "Agreed" means the response's own label is confirmed.

### 5.1 `W12-P09`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| Base: the measured Arakelov–adelic curve, its morphisms and base change; degree of an adelic line bundle independent of the section | *37–123* *(private archive)* | `VERIFIED` | Standard Arakelov theory. Product formula checked on $45/28$. |
| Recovery theorem and the integer $2$; $(2)=\mathfrak P^2$ in $\mathbb Q(i)$ | *125–155* *(private archive)* | `VERIFIED`, exact | $(1+i)^2=2i$; degree doubles. |
| The ordinary scheme alone does not recover the height | *157–170* *(private archive)* | Agreed | Rescaling the metric at infinity changes the degree and not the scheme. |
| `IsDisc`, `HeightLe`, pluriforms and `IsPsiHeight` read as degrees on the marked cotangent line | *176–280* *(private archive)* | `VERIFIED` | Sign and the factor `finrank F E * h` match [56–60](../../statements_only/statements_only/SharpMordellConjecture.lean#L56-L60); bounded-difference class matches [611–614](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L614). |
| All-place slope inequality (15) | *282–316* *(private archive)* | `OPEN`, agreed | It is the conjecture itself ([624–626](../../statements_only/statements_only/SharpMordellConjecture.lean#L624-L626)). |
| Four-pointed line, $t=45/28$, radical $3570$, abc bound conditional on (15) | *318–403* *(private archive)* | `VERIFIED`, exact | $45-17=28$; primes $3,5\mid17\mid2,7$. |
| Reduction and Frobenius; $y^2=x^3-x$ over $\mathbb F_5$: $8$ points, $a_5=-2$, form $(m+n)^2+4n^2$ | *409–447* *(private archive)*, *505–529* *(private archive)* | `VERIFIED`, exact | Counts $1,1,2,2,1$ over $x=0,\dots,4$. |
| "Second, Stepanov-style" carrier | *449–503* *(private archive)* | `QUALIFIED` | R6. |
| Split and inert primes: $\chi_5(11)=1$, $\chi_5(3)=-1$ | *531–561* *(private archive)* | `VERIFIED`, exact | Legendre symbols. |
| Holomorphy against critical-line claims; missing global positivity | *563–606* *(private archive)* | `OPEN`, agreed | Nothing local supplies it. |
| Modifications with legs, composition, descent, worked modification with $2$ | *612–711* *(private archive)* | `VERIFIED` | Hecke modifications of adelic bundles. No Frobenius enters. |
| A $p$-adic lattice modification is not an untilt-divisor modification after extending scalars | *713–774* *(private archive)* | Agreed | $\mathbb Q_p^\times\subset(B_{\rm dR}^+)^\times$, so a leg at $p$ is trivial in the de Rham affine Grassmannian. |
| H3 stays live; finite reductions and leg combinatorics cannot recover the all-place height | *778–814* *(private archive)* | Agreed | Follows from the third row. |
| Forecasts B1–B3 and the fourth prediction | *818–858* *(private archive)* | scored | Section 2. |

### 5.2 `W12-P10`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| Divisor of the evaluation determinant on $E^3$ and its good-prime valuation; jets for repeated points | *12–50* *(private archive)* | `VERIFIED` | The in-repo control of its prompt, returned with the correct caveats on primitive frames. |
| $E_0$ calibration: determinant $0$, permanent $223860$, margin $3.0757$; collisions at $3,7$ and $17$; sign flip $24856=2^3\cdot13\cdot239$, $d(6P)=6214$ | *54–118* *(private archive)* | `VERIFIED`, exact | All recomputed. |
| Determinant-blind rule: six points; training determinant $0$, permanent $264$; out of sample $-231432475=-5^2\cdot17\cdot61\cdot79\cdot113$, permanent $262630237$, missing factor $617954$ | *120–182* *(private archive)* | `VERIFIED`, exact | Exhaustive over $\max(|a|,d^2)\le512$. The zero is forced by rank one. |
| `11a1`: torsion multiples, jet determinants $0$ and $11$ | *184–203* *(private archive)* | `VERIFIED`, exact | |
| $P=(0,\tfrac{-1+\sqrt{-79}}2)$ has infinite order: reductions of order $5$ above $5$ and $10$ above $13$ | *205–212* *(private archive)* | `VERIFIED`, exact | Both primes above each. |
| $\hat h(P)\in(0.71171,0.72572)$ | *214–230* *(private archive)* | `QUALIFIED` | R7; $\hat h(P)=0.724453$ by doubling. |
| $\delta=11(w-36)$, norm $154880$; depths above $2$ and $5$; margin $-2.5942$ | *232–265* *(private archive)* | `VERIFIED`, exact | Valuations at the split primes by Hensel lifting. |
| Genus two: rank loss detects a theta translate; test pair determinant $-1$; $\#J(\mathbb F_p)=15,30,45,150,135$ | *267–319* *(private archive)* | `VERIFIED`, exact | $\gcd=15$. The order-15 generator is a database fact. |
| Archive citation `EffectiveSubspace.lean:33–40`; three local functors coexist; open comparison map | *321–339* *(private archive)* | `VERIFIED` citation; `OPEN`, agreed | R8 for the one "REFUTED" line. |

### 5.3 `W12-P11`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| Cores: $H_{\rm fix}=Q_d^2$ and $H_{\rm all}=Q_d^{d+1}$ | *108–174* *(private archive)* | `VERIFIED`, exact | [Line 58](../../statements_only/statements_only/AbcInequalityFields.lean#L58-L58) and [line 68](../../statements_only/statements_only/AbcInequalityFields.lean#L68-L68), literal. |
| `RelativeAt` over $k=\mathbb Q$ is the absolute fixed-degree form with the same constant | *176–217* *(private archive)* | `VERIFIED` | The base-field term collapses to $C$ ([25–36](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36)). |
| The triple tower is a weaker packaging of the fixed-degree bound | *219–248* *(private archive)* | `VERIFIED` | Monotonicity in $d$. |
| $160$ cannot be reconstructed; census of occurrences | *250–328* *(private archive)* | `VERIFIED` census; origin `OPEN`, agreed | Three lines carry $160$, one carries $80$. R9. |
| No $(r+3)!$-extension from $r$ conjugates and three points; cubic example | *332–428* *(private archive)* | Agreed | The Galois group embeds in $S_r$: $6$ against $720$. |
| $D_F=-108$, $D_L=-34992$, normalised heights | *432–554* *(private archive)* | `VERIFIED`, exact | By an explicit lattice of discriminant $-2^4\cdot3^7$ and $D_F^2\mid D_L$. |
| `singleBound`: rank three gives $79$; $128^{79}>24^{80}$; precision and degree mismatches | *558–687* *(private archive)* | `VERIFIED`, exact | [Lines 50–51](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L51). |
| A log cover does not lower the normalised log-canonical degree | *691–752* *(private archive)* | `VERIFIED` for the degree; the height sentence is heuristic | Log Riemann–Hurwitz. |
| Pole window: semigroup theorem, minimal generators $[2g,4g-1]$; smaller orders in $\langle2,3\rangle$, $\langle2,5\rangle$ | *758–920* *(private archive)* | `VERIFIED`, exact | Brute force for $g\le6$. |
| Finite places: $4g$ follows from $2g$. Archimedean places: it does not | *922–996* *(private archive)* | `VERIFIED` | $(1+T)^2$. Already in the repository; endpoint minimality `OPEN`, agreed. |
| Jump recurrence, depth trace $22,23,24$, out-of-fit prediction | *1030–1181* *(private archive)* | `VERIFIED`, literal | [72–75](../../statements_only/statements_only/SharpMordellConjecture.lean#L72-L75), [593–594](../../statements_only/statements_only/SharpMordellConjecture.lean#L593-L594), [757–763](../../statements_only/statements_only/SharpMordellConjecture.lean#L757-L763). |
| Two mechanisms fit $22,23,24$; causal reading | *1183–1254* *(private archive)* | `OPEN`, agreed | |

### 5.4 `W12-P13`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| $p_a\le6$, $C^2\le-11$; descent to $\mathbb Q(\zeta_7)$; Cartier specialisation; separable stable-map components | *64–174* *(private archive)* | `VERIFIED`, derived | Castelnuovo and adjunction; rigidity from negativity. |
| All-line cycles and every mixed partition are excluded | *178–252* *(private archive)* | `VERIFIED` given the degree $\le6$ inputs | Supplied in the repository; see below. |
| Plane residual sextics: at least $90$ and $96$ smooth points, above $p+1$ | *256–332* *(private archive)* | `VERIFIED`, exact | Every plane through the line, both primes. |
| Projection alternatives $(7,1)$ and $(1,7)$; split lift gives $D|_B=7E$ and $[E-H_B]\in J(B)[7]$; seventh contact alone does not split | *377–466* *(private archive)* | `VERIFIED`, derived | |
| Each contact divisor has $q$ nonbranch forms; hyperflex Hasse matrix of length $49$ has rank $34$ | *470–526* *(private archive)* | `VERIFIED`, exact | Ranks $34,34,33,32$ at lengths $49,48,43,42$, both primes. |
| Zeta data, $N_7$, closed places, $A_7(29)$, $A_7(71)$, $v_7(P(1))=15$, fifteen partition strata | *530–698* *(private archive)* | `VERIFIED`, exact | Jacobi sums in $\mathbb Z[\zeta_7]$; functional equation. $A_7(29)$ is the prompt's control. |
| Search price | *702–715* *(private archive)* | `VERIFIED`, exact | $qA_7$, storage and operation counts. |
| Zero-torsion stratum: $871$ and $5113$ divisors, every lift planar | *719–770* *(private archive)* | `VERIFIED` | $q^2+q+1$ lines; $L^7+cB$ splits into planes. |
| $W(f^7,g^7,h^7)=49(fgh)^5[(fgh)W(f,g,h)+6W_{fg}W_{fh}W_{gh}]$; degrees $141$ against $140$ | *774–861* *(private archive)* | `VERIFIED`, exact | Symbolic identity; fails with $5$ in place of $6$. |
| Axis contact, repeated roots, cusps, cancellation, zero Wronskian | *863–923* *(private archive)* | `OPEN`, agreed | |
| Terminal test and final ledger | *927–1005* *(private archive)* | `VERIFIED`; overall `OPEN` | $\delta=15$; $30$ and $72$ points. |

**Cross-check with the degree $\le6$ theorem and Module #83.** P13 assumes two inputs: no rational image of degree $2$ to $5$ over $\overline{\mathbb F}_{29}$ and $\overline{\mathbb F}_{71}$, and no nonplanar rational sextic. Its last open item asks for these to be rechecked. The in-repo theorem gives both over $\overline{\mathbb Q}$, $\overline{\mathbb F}_{29}$, $\overline{\mathbb F}_{71}$ and $\overline{\mathbb F}_{113}$: no integral curve of degree $2$, $3$ or $5$, only smooth plane quartics of genus three in degree four, and exactly $1{,}029$ nonplanar sextics, all smooth of genus four ([theorem](../wave-11/astra_audit_fable_x7_d6_classification.md#L3-L3), [table](../wave-11/astra_audit_fable_x7_d6_classification.md#L40-L45)). A second audit after the pin reproduced the rational-sextic exclusion at $29$ ([audit](../wave-11/fable_audit_astra_x7_all_rational_sextics.md#L9-L9)). Module #83 certifies the construction, the rank-91 Gram matrix and the $1{,}176$ degree-six vectors in the kernel; its exhaustion bound rests on a replayed finite search ([scope](astra_w12_x7_complete_d6_lean_certificate.md#L3-L3)). The verifier reproduces rank $91$ from the $147$ lines over $\mathbb F_{29}$ and the count $3{,}129$ of that audit. P13 agrees with all of it, so its reduction is unconditional relative to the theorem and that open item is closed.

### 5.5 `W12-P14`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| Models, marks and the transition of $\theta$; the form nonzero at the mark of $C_5$ is $x\,dx/2y$ | *30–102* *(private archive)* | `VERIFIED` | Charts as in Module #76. |
| $C$ is smooth at $2$ in both charts | *108–136* *(private archive)* | `VERIFIED`, exact | $F_y\equiv(x+1)^3$ and $F_x\equiv1$ on $x=1$. |
| One nonsplit node of thickness one at $277$, at $(22,101)$ | *138–197* *(private archive)* | `VERIFIED`, exact | $F(22,101)=277\cdot4106$; tangent form $Y^2+112XY+120X^2$, discriminant $153$, a non-residue. Brute force over $\mathbb F_{277}$. |
| $\nu=1$, $\tau=\tfrac53$ attained; $\delta=\log277$ | *199–258* *(private archive)* | `VERIFIED` | $\rho(2,1)=\tfrac53<2$ and $\rho$ increases in $s$. |
| $C_5$ has no semistable model over $\mathbb Q_2$ or $\mathbb Q_5$; good reduction over explicit extensions; $[E:\mathbb Q]=80$ | *262–397* *(private archive)* | `VERIFIED`, derived | Substitutions checked by hand. |
| Integral frames, saturation, ranks $2,3,5,7$; stable lattices of $C_5$ with $v_2=m/5$, $v_5=m/8$ | *401–540* *(private archive)* | `VERIFIED` | The lattice on $C$ is the in-repo one. |
| Rational evaluation ideal $10\mathbb Z$ for $m\le4$ | *542–561* *(private archive)* | **`REFUTED`** for $m=3,4$ | R1. |
| $-5.439<\kappa(C)<-3.346$ | *565–704* *(private archive)* | `VERIFIED`, numerical | Moments $I_0=3.54071$, $I_x=-0.98361$, $J_1=3.16229$, $I_2=3.96633$ and $W_1=14.4644$, all inside its enclosures. R3 for one figure. |
| Degrees 3 and 4 are quasi-norms, not Hilbert norms | *706–719* *(private archive)* | Agreed | |
| $-6.391849873<\kappa(C_5)<-4.743931439$; beta values; finite correction $-\tfrac85\log2-\log5$ | *723–840* *(private archive)* | `VERIFIED` | $B(\tfrac15)=5.710044778$, $B(\tfrac25)=8.331740226$ by `mpmath` and by quadrature. Lower end sharpened in H3. |
| Four `BoundsWith` specialisations: $4,11,\tfrac83,\tfrac{28}3$ times $\log277$; $4,11,3,11$ times $\log10$ | *844–912* *(private archive)* | `VERIFIED`, literal | [Lines 280–288](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) at $g=2$, $\varepsilon=1$. |
| `FormsLe` on $C$: $H_1\in(-0.970,-0.914)$; $H_2\in(-1.917,-0.3490]$; $H_3\le0.5162$; $H_4\le0.6883$ | *916–1041* *(private archive)* | `VERIFIED`, numerical | $H_1=-0.943048$; $\operatorname{mass}(Q\theta^2)=6.5519<6.80$. R4. |
| `FormsLe` on $C_5$: $m=1,2$ totals $-3.0160477$, $-3.7295103$ | *1043–1080* *(private archive)* | `VERIFIED` | Agree with W11-P02. |
| `FormsLe` on $C_5$: $m=3,4$ boxes | *1081–1090* *(private archive)* | **`REFUTED`** as derived | R2. |
| `IsPsiHeight` fixes no canonical number; normalised representative; change of parameter | *1094–1194* *(private archive)* | `VERIFIED` | The predicate allows a bounded term ([611–614](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L614)). |

**Cross-check with Modules #76 and #81.** P14 uses the two charts of Module #76 and the same node, and its $(\nu,\tau,\delta)=(1,\tfrac53,\log277)$ are the in-repo values. Module #81 proves `FormsLe` on `277.a` at $\tfrac m2\log(9/\pi)$, and at $\log(7/\pi)$ for $m=2$, with finite coefficients exactly $\mathbb Z_{(p)}$. P14's upper ends $-0.914$, $-0.3490$, $0.5162$, $0.6883$ lie below $0.5262$, $0.8012$, $1.5787$, $2.1050$, and its finite term is zero. P14 sharpens Module #81 and contradicts nothing in it. Its $\kappa$ enclosure is nested in the pinned one. The refuted items concern the control curve only, on which no Lean module exists.

### 5.6 `W12-P15`

| Claim | Lines | Verdict | Evidence |
|---|---|---|---|
| $r\le\rho-1$; no rank-20 negative-definite ADE boundary; for $r=\rho-1$ no isotropic class is orthogonal to the boundary | *446–527* *(private archive)* | `VERIFIED` | Hodge index; the orthogonal complement is a positive line. |
| $4D_4+3A_1$: $e_{\rm orb}=0$; conic family tangent to four branch lines; genus one inside $U$; dominance; connectivity; $d_U\equiv0$ | *57–198* *(private archive)* | `VERIFIED`, exact and derived | $\det A_\lambda=4\lambda^2(\lambda-1)^2$; resultants $16$ and $576$. Re-derives B141. |
| $2E_8+A_3$: $e_{\rm orb}=\tfrac{34}{15}$; singular points of types $E_8,E_8,A_3$; the branch curve is rational | *202–314* *(private archive)* | `VERIFIED`, exact | Tjurina numbers $8$ and $3$ by Gröbner bases; $(p^3-5p^2+15p+5)^2-256p=(p-1)^4(p^2-6p+25)$. |
| Tangent line $L_0$; dominance; connectivity; $d_U\equiv0$ on all of $U$ | *316–420* *(private archive)* | `VERIFIED`; **new** | H1. |
| No quasi-étale abelian or K3 uniformisation of the $2E_8+A_3$ surface | *422–442* *(private archive)* | Agreed | $24/\tfrac{34}{15}=\tfrac{180}{17}$ is not an integer. |
| Lower root ranks: isotropy automatic from rank five, so for $r\le14$ at $\rho=19$ and $r\le15$ at $\rho=20$; sufficient mechanisms; puncture counting | *531–643* *(private archive)* | `VERIFIED` | Meyer's theorem; $\rho-r\ge5$. |
| Compact K3 vanishing and the resolution comparison do not give the open statement | *647–672* *(private archive)* | `VERIFIED` | Both arXiv references are what P15 says they are. One page reference unchecked. |
| $\lnot$`HyperbolicModulo` for the cone over $U$ and every proper exception | *676–729* *(private archive)* | `VERIFIED` | [Lines 236–243](../../statements_only/statements_only/BombieriLangHeights.lean#L236-L243): a disc lifts to the cone. |
| General $(\rho,r)=(20,19)$, $(19,18)$ and lower ranks | *509–527* *(private archive)* | `OPEN`, agreed | |

---

## 6. Verifier execution and receipts

```
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p09_p15_check.py --stage all
PASS: fable_audit_w12_p09_p15_check.py | stage=all | ground=python | sha256=7ba767fa5e860924 | results=d0617d57af7ede93 | runtime=1.58s | maxRSS=93.1MB
```

| Stage | Time | Mutation tests | Covers |
|---|---:|---:|---|
| `custody` | `0.007 s` | 8 | sizes, digests and anchors of the six responses; prompt, manifest and Lean digests; the brief's string; ledger binding |
| `p09` | `0.172 s` | 9 | the three keyed archive comparisons read literally; $\rho$ exactly; the forecast table and its presence in this report; scorecard tally; worked controls |
| `p10` | `0.074 s` | 3 | $E_0$ calibration; the blind rule; `11a1` over $\mathbb Q(\sqrt{-79})$; canonical height by doubling; genus-two point counts |
| `p11` | `0.047 s` | 8 | cores; the cubic field and its closure; `singleBound`; semigroups for $g\le6$; jump depths |
| `p13` | `0.318 s` | 8 | Jacobi-sum zeta data at 29 and 71; strata; residual sextics; hyperflex ranks; line lattice; Wronskian identity; search price |
| `p14` | `0.821 s` | 11 | finite geometry at 2 and 277; quadrature for $\kappa$ and `FormsLe`; frames; Gauss valuations at 2 and 5; mass and potential tests |
| `p15` | `0.139 s` | 3 | conic family; singular loci; tangent line $L_0$; meeting point; orbifold Euler numbers; archive cone |
| **total** | **`1.58 s`** | **50** | max RSS `93.1 MB`, result digest `d0617d57af7ede9378ecc3a0d7d8a769507726221fdc19e0d15a88f58a2ad59d` |

The plain invocation without `SYMPY_GROUND_TYPES` gives the same result digest. `--selftest` prints `CHECKPOINT_RESUME_ROUNDTRIP_OK`: in a `tempfile.TemporaryDirectory()` it computes one stage, resumes it inside a full run, resumes every stage, and rejects a checkpoint whose script digest differs. Each stage runs under `signal.alarm(15)`. A stage that overruns raises `TimeoutError` after the limit; this was exercised with a one-second limit.

End-to-end negative controls, run on scratch copies of the inputs: one flipped byte in a response makes the verifier exit `1` in the custody stage; changing one `+ 4 * s` to `+ 5 * s` in the archive makes it exit `1`; a tree without any input passes its mathematical stages and reports every file as absent.

Exploration outside the verifier, not needed for any verdict: frame optimisation by alternating $L^1$ minimisation (13 starts on `277.a`, 10 on the control), the continuum limit of the minor-sum bound (about $1099$ by Monte Carlo), and the Nelder–Mead search of H5.

---

## 7. Limits

1. **Numerical, not certified.** Every quadrature value (moments, sector sums, frames, masses, potentials) is IEEE double arithmetic on 80,448 nodes for `277.a` and 12,080 for the control. The control reproduces three closed-form beta values to $5\cdot10^{-6}$; there is no enclosure. The intervals of H3 are therefore not certificates.
2. **Derived, not machine-checked.** In H2 the uniqueness of the extended valuation and the orthogonality of $\{1,z\}$ are hand arguments from the residue equation $\bar\omega^2=1/T$. The verifier checks the valuations, the minimal polynomial and the bound $w(u'/u)\ge-\tfrac3{10}$ on 400 sampled functions, and the same at $5$. Sufficiency of $2^{\lceil2m/5\rceil}5^{\lceil m/8\rceil}$ is W11-P02's and was not re-derived.
3. **H5 is a conjecture.** The reduction to $U\ge0$ is proved; $U\ge0$ is sampled, not proved.
4. **Hand-checked geometry.** P13's descent, Cartier specialisation and stable-map arguments, P14's good-reduction substitutions and P15's use of the continuity of the Kobayashi pseudodistance on a complex manifold were read and checked, not formalised.
5. **Inputs taken from the repository.** The degree $\le6$ theorem and Modules #76, #81 and #83 are used as audited there. The order-15 generator on `277.a` is a database fact.
6. **Not collected.** The attachments of the responses, including P10's Bézout derivation and P14's certificate script, so they are judged by recomputation only. One page reference in P15 was not checked.
7. **Global optimality** of the frames in H3 is open.
