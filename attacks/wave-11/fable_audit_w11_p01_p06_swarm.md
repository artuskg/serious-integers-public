# Independent Cross-Family Audit & Harvest: Wave 11 `5.6 Pro` Swarm Batch A (`W11-P01`–`W11-P06`, Core Engine Cluster)

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor and synthesizer (`fable-w11-swarm-a`).
**Research pin:** `8442c06caf3ba3bb89068fe2acc1e5505966acc0`. The branch advanced concurrently during the audit, from `36c315d` at the start to `0c69b109f809f967a4a8b6b5b69516714365db0b` at the last check, 16 commits after the pin. None of those commits changes the six prompts, the 41 archive files or the three baseline reports. The six responses are untracked files; they are bound below by size and SHA-256.
**Archive custody:** source TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, re-hashed by the verifier with `--archive`.
**Verifier:** [fable_audit_w11_p01_p06_check.py](../checks/fable_audit_w11_p01_p06_check.py), SHA-256 `afccdb6cff35bc10a4af44f1085b7add26ffa1eb55dede94788c29bee28974ed` (`90,190` B, `1,604` lines, `267` `require` call sites, no `assert`). All seven stages exit `0` in **`0.75 s`**, with the same result digest under the plain and the `SYMPY_GROUND_TYPES=python` invocation ([section 6](#6-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity, fidelity to the unmodified archive predicates and independent recomputation. The responses' own scripts, logs and packets were not collected, so nothing below relies on them.
**Baselines:** Core Hybrid `3ce5ef6` ([T1 and the ceiling 495](fable_w11_core_hybrid_shtukas_and_t1.md#L231-L268)), Module #81 `8442c06` ([277.a at $(0,0)$](astra_w11_genus2_277a_formsle_and_mass.md#L27-L35)), Three-Pillar synthesis `0542c18` ([filter](astra_w11_inspect_fable_post2am_and_synthesis.md#L190-L202)).

Evidence classes: **exact** means integer, rational or Gaussian-rational arithmetic in the verifier. **numerical** means IEEE doubles or `mpmath` without an enclosure. **derived** means a paper argument read and checked by hand, with its algebraic identities in the verifier. Section 7 lists what was not machine-checked.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Harvest |
|---|---|---|---|
| ***W11-P01* *(private archive)*** genus-one `IsDisc 1` landscape | `22,631` B `8240b16682df13999f484e16c1cf4e52541fa09fdcb8e10e44cd8d82c04663b6` | **`VERIFIED`**, and **`SUPERSEDED`** on $E_0$ and `11a1` | It does **not** beat the pin: $13473/5000<6751/2500$ and $529>495$. New on $y^2=x^3-1$: a universal $c_6$ ceiling, sharpened here from $21671$ to $16487$, and the exact order-six-equivariant supremum $\mu^6=7/2$. |
| ***W11-P02* *(private archive)*** genus-two discs and `FormsLe` | `24,831` B `7cf4130e6263ae095098adae53675c44aca751c4ad0bb742b7f844fa7149a50a` | **`VERIFIED`**, new pointed instance | `277.a` marked at the Weierstrass point $(-1,0)$ and the control $y^2=x^5-1$: `HeightLe` values, exact control `FormsLe` thresholds, a two-sided mass interval that fixes the integer of Module #81 at $n=3$. It complements Module #81 and replaces none of its numbers. |
| ***W11-P03* *(private archive)*** towers and the exponent 160 | `27,612` B `431da4e4cf6738be4ec9c150ebde21595271ba0e0e8b632048f0941620ca223e` | **`VERIFIED`** arithmetic, **`SUPERSEDED`** forensics | No mechanism for $160$. It stays OPEN, as P03 itself says. One exact certificate: at an archimedean place the pole order $4g$ is an independent condition. |
| ***W11-P04* *(private archive)*** `grh-compact` carrying sweep | `37,292` B `c5cfa8bd503b1793946421aa5882e2ead948fe2bb84b15e8618274981d87ece9` | **`SUPERSEDED`** (arithmetic `VERIFIED`) | Hindsight filter: zero new obstructions. Every number reproduces, and every conclusion is B164–B168, B225 or B238. |
| ***W11-P05* *(private archive)*** five Spec ℤ candidates | `32,123` B `f836e64a60adcbe21e786dc362c59165bf304e4cecb7a8a391cc8fd1bf6f0f01` | **`QUALIFIED`**; the Test C inference is **`REFUTED`** | Arithmetic correct. Test C discriminates nothing. Three-Pillar scores are unchanged from the baseline; no row passes. |
| ***W11-P06* *(private archive)*** dimension two | `28,260` B `63842d95a9437d00f3dee1f10dd1c58cd16f43ffc9b8e7d5a9081a89a51f4b31` | **`QUALIFIED`** | Formulas correct, but the bidisc, mass and lattice notions are P06's own definitions. The one archive-literal conclusion is negative: `IsGeneralType` fails on both surfaces. |

Prompt digests: [P01](web_ui_prompts/prompt_w11_p01_56pro_genus1_isdisc_landscape_t1.md) `50dba101d5a9eca59efadf2e78a2dbc3d03fd7114909db307c871a8cf4a9d28c`, [P02](web_ui_prompts/prompt_w11_p02_56pro_genus2_isdisc_formsle_277a.md) `aa258e8c7aabd2483228aa12c860181810916da507cd66c8a90d2894954cc696`, [P03](web_ui_prompts/prompt_w11_p03_56pro_archive_constants_r3_160_forensics.md) `9aa82d5e1556e3a6ca7b8721c22b21f0c36e94ad0b935d25ed9f9fe890d26b6f`, [P04](web_ui_prompts/prompt_w11_p04_56pro_grh_compact_carrying_sweep.md) `1d9c39616cee30faafb562cd54877082ab734de6e7f63832de283597cd56e59c`, [P05](web_ui_prompts/prompt_w11_p05_56pro_scholze_spez_5candidates_matrix.md) `d13d27ca68f25ebc89eced0fb261453f2c3f9f2bced174be8003cdb13fb5de23`, [P06](web_ui_prompts/prompt_w11_p06_56pro_dim2_isdisc_kummer_and_e0xE0.md) `425d076fba69c03ab2c06f8bdf78a444db05512d2cff0cf938a6c1fce94fa152`.

---

## 2. Harvest: what is new and verified

Ranked by value to the Core Engine. Each item is absent, in the form stated, from the pin and from Wiki v15. N6 and N7 sharpen facts that the pin already contains.

**N1. Genus two, $y^2=x^5-1$ marked at infinity (P02; exact and derived, one constant numerical).** With $M_5=\pi\,\Gamma(2/5)\Gamma(1/10)/(10\,\Gamma(3/5)\Gamma(9/10))=4.1658701130$, over $\mathbb Q$

$$\mathrm{FormsLe}(1,A_5,h)\iff h\ge-\tfrac12\log M_5-\log10=-3.0160476752,\qquad \mathrm{FormsLe}(2,A_5,h)\iff h\ge-\log M_5-\log10=-3.7295102575 .$$

The finite raw supremum is $-\lceil 2m/5\rceil\log2-\lceil m/8\rceil\log5$ in every degree (denominators $10,10,20,20$ for $m\le4$). `HeightLe 2 A_5 0` holds over $\mathbb Q$, and `HeightLe 2 A_5 (-(1/5) log 2 - (1/8) log 5)` $=-0.3398091752$ over $\mathbb Q(\gamma,\delta)$, $\gamma^{10}=-4$, $\delta^8=5$. No exact genus-two `FormsLe` threshold is recorded at the pin; Module #81 gives sufficient bounds. *Claims* *(private archive)* · [Checks](../checks/fable_audit_w11_p01_p06_check.py#L820-L908)

**N2. Genus two, `277.a.277.1` marked at the Weierstrass point $(-1,0)$ (P02, sharpened here; exact).** In the chart $r^2=x+1$ the five witnesses clear to $1,B,1,B,1$ with $B(iu)=\sqrt{1-g(u)}$, $g=2u^4+2u^6+u^8+u^{10}/4$. Every nonconstant coefficient of $B(iu)$ is negative, so $\sum_{n\ge1}|b_n|\rho^n=1-\sqrt{1-g(\rho)}\le1$ whenever $g(\rho)\le1$. P02 proves `HeightLe 2 A (log(100/73))` $=0.3147107$ over $\mathbb Q$ with a prefix and a tail. The identity makes both unnecessary: **every rational $\rho$ with $g(\rho)<1$ gives `HeightLe 2 A (log(1/ρ))` over $\mathbb Q$**, for example $\log(200/147)=0.3078848$ and $\log(100000/73563)=0.3070280$. The limit of the family is $-\log\rho_0$, $0.735630431<\rho_0<0.735630432$, which P02 attains over the splitting field of $r^{10}+4r^8+8r^6+8r^4-4$: $0.3070274168\le-\log\rho_0\le0.3070274182$. Scale one works at every finite place, by integral recurrences, and the finite `FormsLe` supremum is zero in every degree (derived). *Claims* *(private archive)* · [Checks](../checks/fable_audit_w11_p01_p06_check.py#L780-L818)

**N3. The mass of $\theta$ on `277.a` (P02 interval; audit value numerical).** P02's $\beta_{277}=U\omega$ equals $-\theta$, $\theta=dx/(2y+x^3+x^2+x+1)$, and P02 proves $1572859/250000\le\lVert\theta\rVert^2\le2099977/250000$. Module #81 proves only that some integer $n>0$ makes $(\theta/n)^m$ of unit mass. The interval gives **$n=3$, and no smaller integer works**, since $\lVert\theta\rVert^2/9\le0.9333<1<1.5729\le\lVert\theta\rVert^2/4$. This audit computes $\lVert\theta\rVert^2=7.0814226324$ and the Gram matrix $(7.0814226324,\,-1.9672169472,\,7.9326642303)$ of $(\theta,x\theta)$ from the periods. The two models of the curve agree to $10^{-9}$, and the same code reproduces $M_5$ and $\lVert\omega\rVert^2$ of the control to $10^{-10}$. *Interval* *(private archive)* · [Module #81](astra_w11_genus2_277a_formsle_and_mass.md#L29) · [Period code](../checks/fable_audit_w11_p01_p06_check.py#L649-L689) · [Checks](../checks/fable_audit_w11_p01_p06_check.py#L856-L879)

**N4. Sharp degree-one `FormsLe` on `277.a` at both marked points (this audit; numerical).** Given finite supremum zero (P02 at $(-1,0)$; B251 at $(0,0)$), the degree-one threshold over $\mathbb Q$ is $\tfrac12\log K$ for the Bergman value $K=v^{\mathsf T}G^{-1}v$:

| Marked point | Proven sufficient bound | Threshold $\tfrac12\log K$ (numerical) |
|---|---|---|
| $(-1,0)$, parameter $y$, $v=(1,-1)$ | P02: $\log(5/(4\sqrt\pi))=-0.3492213916$ | $K=0.2118293956$, $-0.7759870331$ |
| $(0,0)$, parameter $x$, $v=(1,0)$ | Module #81: $\tfrac12\log(9/\pi)=+0.5262473457$ | $K=0.1516628250$, $-0.9430477394$ |

Both proven bounds are valid and neither is sharp; Module #81's is $1.469$ above the threshold. These values are not enclosures. [Checks](../checks/fable_audit_w11_p01_p06_check.py#L881-L908)

**N5. A universal $c_6$ ceiling and the equianharmonic curve (P01, sharpened here; exact).** For every Weierstrass model and every literal `IsDisc 1` datum at an infinite place, write the witnesses of orders two and three as $X=s^{-2}+ps^{-1}+q+rs+u_2s^2+vs^3+ws^4+\cdots$ and $Y=s^{-3}+as^{-2}+bs^{-1}+c+ds+es^2+fs^3+\cdots$, all twelve coefficients of modulus at most one. P01 proves $\lvert\mu\rvert^6\lvert c_6\rvert\le21671$, the $\ell^1$ norm of $c_6'$ in these coefficients (27 monomials). On a genuine curve the weight-five coefficient $R_5=pd-rb-2u_2a-3v+2e$ of the Weierstrass relation vanishes, and $c_6'+864\,p\,R_5$ has norm **$16487$** (26 monomials). Hence $\lvert\mu\rvert^6\lvert c_6\rvert\le16487$. On $y^2=x^3-1$ ($c_4=0$, $c_6=864$, where the ceiling $495$ is vacuous) this gives $\mu^6\le16487/864$. Among charts commuting with the automorphism of order six the supremum is **exactly $\mu^6=7/2$**, attained by $z=\mu s$: the bound is $864\mu^6=2592w-1728f\le2592/2+1728$, and the induction $b_n\le\tfrac12\,26^{-n}$ bounds every coefficient with no analytic tail. So

$$1.2321909292=(7/2)^{1/6}\ \le\ \mu^*(y^2=x^3-1)\ \le\ (16487/864)^{1/6}=1.6346996987\qquad(\text{P01: }1.7109114586).$$

Whether the unrestricted supremum exceeds $7/2$ is OPEN. It is the analogue of T1 for $j=0$. *Claims* *(private archive)* · [Elimination](../checks/fable_audit_w11_p01_p06_check.py#L418-L463) · [Checks](../checks/fable_audit_w11_p01_p06_check.py#L545-L605)

**N6. A consequence of the pinned ceiling on `11a1` (this audit; exact).** $c_4=496>495$, so every literal disc has $\mu\le(495/496)^{1/4}=0.9994955862<1$ at the infinite place. All finite radii are one, so $h_{\rm disc}(\text{11a1})\ge\tfrac14\log(496/495)=0.0005045410>0$. With the single-reader disc at $729/1000$ the bracket is $[0.000504,\ 0.316082]$; the published lower end was $-0.0161031263$. [Ceiling](fable_w11_core_hybrid_shtukas_and_t1.md#L241) · [Finite radii and the disc at 729/1000](fable_audit_w11_03_04.md#L203-L229) · [Check](../checks/fable_audit_w11_p01_p06_check.py#L625-L642)

**N7. An exact certificate for the window endpoint (P03; exact).** On $y^2=x^3-x/1000$ with the chart $t=z(1+3z^3/10)$, $x$ and $y$ are monic of orders 2 and 3 with every other coefficient of modulus at most $1$ and $3115561/3430000$, while **every** monic function of order 4 has $[z^{-1}]=-6/5$. Orders 2 and 3 are admissible and order 4 is not. The pin already states that the order $4g$ is an independent condition at an infinite place, with numerical evidence on $E_0$; this is an exact instance. *Claim* *(private archive)* · [Pinned remark](fable_w11_core_hybrid_shtukas_and_t1.md#L192) · [Check](../checks/fable_audit_w11_p01_p06_check.py#L1043-L1083)

---

## 3. Superseded, void and refuted

| # | Item | Verdict | Reason |
|---|---|---|---|
| S1 | P01: $E_0$ disc at $\mu^4=13473/5000$ and the bracket $(13473/5000)^{1/4}\le\mu^*\le(529/96)^{1/4}$ (*L989-L1008* *(private archive)*) | `VERIFIED`, `SUPERSEDED` | The disc is a valid literal datum, re-certified here by a different tail. The pin has $6751/2500$ (larger by $29/5000$) and $165/32$. P01's height bracket $[-0.9465204455,-0.7676728280]$ strictly contains the pinned $[-0.9299127782,-0.7682103630]$. P01's degree-10 optimum $2.694985$ is the pinned degree-10 value $2.6950$; the pin reaches $2.7180$ at degree 32. |
| S2 | P01: `11a1` bracket $3/16\le\mu^*\le(529/496)^{1/4}$ (*L612-L715* *(private archive)*) | `SUPERSEDED` | It is the control its own prompt supplied ([preflight](w11_batch1_preflight_astra.md#L149)), returned unchanged. The upper end falls to $(495/496)^{1/4}$ (N6) and the lower end rises to $729/1000$ in the later W11-03/04 audit. |
| S3 | P03: provenance of $160$ (*L3-L33* *(private archive)*) | no mechanism; OPEN | $H=Q^2$ with $Q=((d+3)!)^{80}(n+2)$ is in the [catalog](../../wiki/pages/01-lean-forensics-catalog.md), in the paragraph on the fixed-degree and relative wrappers. $79+81$ gives the same budget, so the square identifies nothing. The shared Fueter/Faltings ladder is there too, in the paragraphs on `comparisonConstant` and `blockSize`. |
| S4 | P04: sharpness of the common-carrier cap, $D_{\rm common}=D_{\rm individual}^r$, ratio up to $47^{36}$ (*L28-L53* *(private archive)*) | `SUPERSEDED` | It is the sharp cap of [B168](../../wiki/pages/10-verified-building-blocks.md#b168-optimal-twist-dependent-loss-in-one-determinant), swept over 33 fields. The Frobenius-coupled carriers are additive functionals, and P04 states that they do not improve the November bound (*L1095-L1116* *(private archive)*). |
| S5 | P04: lower supported rank does not remove kernel cost; linear cost against R1 | `SUPERSEDED` | [B238](../../wiki/pages/10-verified-building-blocks.md#b238-carrier-index-after-rank-loss) and [B225](../../wiki/pages/10-verified-building-blocks.md#b225-the-linear-cost-of-a-lift). Only remark: restricting to dyadic $m$ halves the forced coefficient to $\kappa^2/(8K^2)$. |
| S6 | P05: "the decisive common obstruction is Test C" on "the mandated common datum" (*L28-L59* *(private archive)*) | **`REFUTED`** as an inference | See 4.5. The datum was not mandated, the determinant was never forced to vanish, and the column is zero for all five rows. |
| S7 | P06: scale region $\lvert\mu_i\rvert^4\le1/8$ at infinite places (*L198-L216* *(private archive)*) | `QUALIFIED` | It classifies only the displayed linear witnesses, as P06 says. A product of two pinned T1 charts satisfies the same proposed definition with $\lvert\mu_i\rvert^4=6751/2500$, more than $21$ times larger on each factor. |
| S8 | P06: CM graph, rank two, squared covolume $4523$ (*L605-L711* *(private archive)*) | `SUPERSEDED` | [B239](../../wiki/pages/10-verified-building-blocks.md#b239-the-degree-three-test-on-the-cm-graph). |

Refutations made by the responses and confirmed here: the archimedean implication from orders $[2g,4g-1]$ to order $4g$ (P03, N7); bounded extension of P06's form to the closed unit bidisc at its seed, and its shear $s_2\mapsto s_2+s_1$ as a boundary-preserving map (P06); a general implication from reduced supported rank to reduced carrying cost (P04, already B238).

---

## 4. Per-probe audit

### 4.1 `W11-P01` — `VERIFIED`; `SUPERSEDED` on $E_0$ and `11a1`; new on $j=0$

- **The $E_0$ chart (*L159-L232* *(private archive)*).** $u$ has degree 10 over $10^{-8}\mathbb Z[i]$. P01 certifies it by dyadic intervals through degree 340 and a Cauchy majorant (*L234-L459* *(private archive)*). This audit does not replay that. It computes every coefficient of the three witnesses through order 120 as an exact Gaussian rational: the largest squared modulus is $0.9998100930$, at order 36 of the witness of order four, whose modulus is P01's $0.999905042007994$; the order-two and order-three maxima sit at orders 4 and 8; the fingerprint $[s^4]P_2$ and the first three $t$-jets agree exactly. The tail uses the duplication formula on $\lvert s\rvert=26/25$: $\sum\lvert u_j\rvert R^j=0.9279<1$, $\lvert u\rvert\ge0.5471$, $\lvert\xi\rvert\le2.2065$, $\lvert T\rvert\ge0.5438$ with winding number zero, and the Cauchy bound for every order above 120 is $0.2125<1$. The prefix is exact; the tail is numerical with explicit outward margins over 4,000 arcs. [Prefix](../checks/fable_audit_w11_p01_p06_check.py#L275-L341) · [Tail](../checks/fable_audit_w11_p01_p06_check.py#L344-L415)
- **$c_4$ controls (*L498-L567* *(private archive)*).** $529$, $256$ and $240$ reproduce exactly. They are [B229](../../wiki/pages/10-verified-building-blocks.md#b229-the-genus-one-disc-ceilings).
- **$c_6$ and order six (*L717-L866* *(private archive)*).** N5. A scratch enumeration outside the verifier found no multiple $(\lambda p+\lambda'a)R_5$ with norm below $16487$.
- **Heights (*L868-L986* *(private archive)*).** Every printed value reproduces. P01 leaves the finite bad-place terms of `11a1` and $y^2=x^3-1$ symbolic. The archimedean term of $y^2=x^3-1$ lies in $[-0.4914591170,-0.2087938281]$ after N5 (P01: $-0.5370262452$).

### 4.2 `W11-P02` — `VERIFIED`; a new pointed instance

- **Scope.** The prompt prescribes $P=(-1,0)$, a Weierstrass point with gaps 1 and 3. Module #81 and [B251–B252](../../wiki/pages/10-verified-building-blocks.md#b251-the-integral-pluriform-lattice-at-the-marked-genus-two-point) mark $(0,0)$, with gaps 1 and 2. The two algebras differ. P02's $\log(100/73)$ is not an improvement of Module #81's $\log8$; both stand.
- **Linear charts (*L354-L412* *(private archive)*).** Target at $\mu=1/4$: contraction box $9421/2401<4$, five pole-cleared witnesses below $62$ on $\lvert t\rvert=2/7$, 42 orders exact, largest scaled coefficient exactly $1$. Control at $\mu=3/4$. Exact.
- **Nonlinear charts and `HeightLe` (*L414-L486* *(private archive)*).** N2 and N1. The curve identity $t=rB-r^2+r^4-r^6/2$ holds through order 60, exactly.
- **Finite places (*L230-L352* *(private archive)*, *L636-L782* *(private archive)*).** The good models $Y^2+Y=Z^5$ over $\mathbb Q(\gamma)$ and $Y^2=X^5+\dots+X$ over $\mathbb Q(\delta)$, the nonsplit node $(22,101)$ at 277 (tangent-cone discriminant 153, a nonsquare) and the exponent arithmetic of the sharp 2-adic constraint are exact. The valuation-ring arguments that turn them into suprema are derived.
- **Mass (*L533-L634* *(private archive)*).** N3. P02's interval rests on 2,359,296 rectangular cells that were not re-executed. The independent period value lies well inside it.
- **`FormsLe` (*L784-L840* *(private archive)*).** $\int_0^\infty r^3/P(r)\,dr>4/25$ is exact here by lower Riemann sums ($0.1630490579$; the integral is $0.1633520966$). P02's $\log(5/(4\sqrt\pi))$ follows and is not sharp (N4). For $m\ge2$ on the target, $-m\log(\sqrt\pi\rho_0)=-0.2653375248\,m$ is a derived upper bound and the optimum is OPEN, as P02 says.

### 4.3 `W11-P03` — arithmetic `VERIFIED`; forensics `SUPERSEDED`; $160$ stays OPEN

- **Literals.** Eleven released expressions are where P03 reads them, in `AbcInequalityRelative`, `AbcInequalityFields`, `EffectiveSubspace`, `FueterPolyaConjecture` and `EffectiveFaltingsCosets`.
- **Budgets (*L37-L160* *(private archive)*, *L402-L455* *(private archive)*).** At $(d,n)=(1,0)$ the bit lengths are $368,736,732,737$ for $Q,H_{160},H_{159},H_{\rm cube}$; only $H_{160}$ is a square, and $(24^{79}\cdot2)(24^{81}\cdot2)=H_{160}$. `comparisonConstant` has $2050,5611,7194,2174,75519$ bits at $(1,1,1),(2,1,1),(1,2,1),(1,1,2),(4,2,2)$, and $617$ digits at $(1,1,1)$. The `singleBound` precision ratio $2187/2$ differs from the abc ratio $9/4$. All exact. The formulas behind them are in the [catalog](../../wiki/pages/01-lean-forensics-catalog.md); the bit lengths are routine evaluations.
- **Verdict on $160$.** P03 proposes a priced construction that outputs $160$ and then shows that it does not establish provenance (*L277-L400* *(private archive)*). No lower bound, no saturating determinant and no proof body exist in the release. There is nothing to harvest.
- **Pole window (*L673-L954* *(private archive)*).** The semigroup statement is [B233](../../wiki/pages/10-verified-building-blocks.md#b233-the-bmy-envelope-under-base-change). The archimedean counterexample is N7.

### 4.4 `W11-P04` — `SUPERSEDED`

The residue table reproduces cell by cell: 33 fields, 121 residue components at $\ell=43,47$, 37 Frobenius-independent pairs (0 quadratic, 11 cubic, 26 quartic), 1,089 coordinate checks, largest ratio $47^{36}$ at $(d,r,m,\ell)=(4,4,3,47)$. The extremal row $\mathbb Q(\sqrt[3]{5})$, $\ell=47$, $h=X^2-8X+17$ has rows $(1,0,-17)$ and $(1,8,47)$, indices $47,47,2209$ and Smith invariants $(1,47,47)$. The rounding identity and the overheads $5/4$ and $3/(2\sqrt2)$ hold. None of this is a new obstruction (S4, S5). P04's own classification leaves the only question that matters, a simultaneous B1/B4 rank law, OPEN (*L1095-L1116* *(private archive)*). [Checks](../checks/fable_audit_w11_p01_p06_check.py#L1141-L1204)

### 4.5 `W11-P05` — `QUALIFIED`; the Test C inference is `REFUTED`

- **Arithmetic (*L607-L740* *(private archive)*).** On `11a1` with $L=\mathbb Z\{1,x,y,xy\}$ and the points $(5,5),(5,-6),(16,60),(16,-61)$: $\det=-11^5$, Smith form $\operatorname{diag}(1,11,11,1331)$, rank one modulo 11 and four modulo $2,3,5,7,13,17$. Exact.
- **Why the inference fails.** (i) The prompt names the curve "for instance" ([L64](web_ui_prompts/prompt_w11_p05_56pro_scholze_spez_5candidates_matrix.md#L64)); the lattice and the points are P05's choice. (ii) The four points are the nonzero rational 5-torsion and all reduce to the node $(5,5)$ modulo 11, which is the source of the powers of 11. (iii) In the rank test of [B239](../../wiki/pages/10-verified-building-blocks.md#b239-the-degree-three-test-on-the-cm-graph) a relation is forced only when the local modulus exceeds the archimedean bound of the same rows. Here $\log(11^5/\text{Hadamard})=-8.4577<0$. No rank loss was forced or expected. (iv) The column is $0$ for all five rows (*L1149-L1161* *(private archive)*), so it separates no two candidates. A nonzero determinant on an unforced datum refutes nothing that was claimed.
- **Other controls.** $a_5=1$, $a_7=-2$; $\operatorname{disc}=41959^2$ with oriented Vandermonde $1$ at both primes and signs $(-,+)$; the induction identity of B214; $L_+L_-=1+17T^2+121T^4$ and $Q_+-Q_-=-11^m\sqrt5\,T^{2m}$ for the counterfeit of [B180](../../wiki/pages/10-verified-building-blocks.md#b180-counterfeits-at-every-fixed-11-adic-precision). All exact, all known. The pricing $20>16$ is arithmetic under P05's own pricing hypotheses.
- **Scores.** Section 5. [Checks](../checks/fable_audit_w11_p01_p06_check.py#L1255-L1369)

### 4.6 `W11-P06` — `QUALIFIED`

- **Formulas.** $h_n=(-1)^{n-1}2^nC_{n-1}$, $H^2=H+2u$, $\omega/dt=(1+8t^4)^{-1/2}$; the tail $131071/3774873600$; $[s_1^4s_2^4]G=1/4$; the mixed chart below $(305/294)^4<2$; five of nine product witnesses invariant under $[-1]$; $\mathcal A=4.8614905138$ between $1024/625$ and $625/24$; masses $0.0230801660$ and $0.0115400830$ for $c=32^{-m}$. Exact, with $\mathcal A$ numerical.
- **Status.** The coefficient bidisc, the surface mass and the finite lattices are proposed definitions (*L88-L128* *(private archive)*, *L712-L740* *(private archive)*). No archive predicate of dimension two is exercised by them.
- **The archive-literal part (*L388-L427* *(private archive)*).** $h^0(mK)=1$ on $E_0\times E_0$ and on its Kummer surface, so `IndependentRatios 2 m` fails for universally regular pluriforms and [`IsGeneralType`](../../statements_only/statements_only/BombieriLangHeights.lean#L42-L60) is false on both. Derived, and standard: both surfaces have Kodaira dimension zero. The prescribed surfaces cannot test `BombieriLangHeights`.
- **Dimension-two `IsDisc`.** Nothing beyond products of one-dimensional discs (S7, S8). [Checks](../checks/fable_audit_w11_p01_p06_check.py#L1375-L1464)

---

## 5. Three-Pillar score of the five P05 rows

Scale and pass condition as in the [filter](astra_w11_inspect_fable_post2am_and_synthesis.md#L190-L202): $0$ no map, $1$ a defined local model or test, $2$ an exact substantive benchmark, $3$ the full pillar from the same object; a pass needs three $3$s.

| P05 row | Diophantine (`abc`, `IsDisc`, `IsPsiHeight`) | Analytic (second Stepanov GRH at $\sqrt x$) | Geometric (absolute shtukas) | Against the baseline |
|---|---:|---:|---:|---|
| Habiro / $q$-de Rham | 0 | 1 | 1 | unchanged |
| Condensed / liquid | 1 | 0 | 0 | unchanged |
| Big Witt / $\Lambda$ | 1 | 1 | 1 | unchanged |
| Fargues–Fontaine multi-leg | 0 | 1 | 1 | unchanged |
| Adelic `IsDisc` germs with Frobenius legs | 2 | 0 | 1 | unchanged |

**No row passes, no row reaches a $3$, and none improves on the Wave 12 common object $(2,1,2)$** ([score](../wave-12/astra_w12_three_pillar_common_object.md#L20)). P05 moves no score. Its Diophantine evidence is one genus-zero `IsDisc 0` object whose pole window is $k=0$ (*L404-L420* *(private archive)*); the $2$ of the adelic row is inherited from the pinned T1 and disc-to-forms benchmarks. On the analytic pillar every row lacks a global order map by P05's own Test D column, and its counterfeit argument closes the finite-congruence substitutes. On the geometric pillar it supplies local legs and no global modification. P05's own $5\times5$ table uses a different scale and is not comparable.

---

## 6. Verifier execution and receipts

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_p01_p06_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_p01_p06_check.py --stage all
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_p01_p06_check.py --selftest
```

| Stage | Time (s) | Stage result SHA-256 |
|---|---:|---|
| `custody` | `0.002` | `beb87ec8cda9626a66694ba91f36073459ccb7389f27967811ff24d9cf0b8b84` |
| `p01` | `0.520` | `a18a93be3686e4a455956562cc250b059009d507bf8630eec6a4bf0cb0b83505` |
| `p02` | `0.138` | `9ee3d25534e1bc3d6efe2e93e0c363f3e10971738c1dbb8ac9775f4d5e032855` |
| `p03` | `0.012` | `acb31dfbe328a73f29ee33e7a883d414299125aa15a6ce1cebd96f768692e491` |
| `p04` | `0.015` | `def83057d38eea75a906a419f0048666fb07cda09ff068a614d6451a7846221b` |
| `p05` | `0.011` | `2d69cb318901d66b4ce9177ca89cbfc8f94ccc250c0146e97991752f8b43607b` |
| `p06` | `0.046` | `07c4ca7a9418ce9e1d443f1b7c192e0a3fd5152de7f0ef0c77a3136088d43f3f` |
| **all (`7/7` PASS)** | **`0.75`** | **`ae6fb03c7bc930f748a236611397a7a213a8f87c129e498551a7cf0b287b8f83`** |

- Both invocations exit `0` with the same `results_sha256`. Repeated runs took `0.68` to `0.88 s`; about `1.2 s` of wall time including `uv` start-up. Both report `ground=python`, because the offline environment has no other ground type. Floats in the results are rounded to ten significant digits before hashing.
- `--selftest` prints `CHECKPOINT_RESUME_ROUNDTRIP_OK` and exits `0`: it runs one stage with a checkpoint in a `tempfile.TemporaryDirectory()`, resumes the remaining six, resumes all seven, compares the results, and rejects a checkpoint written by another script version. Each stage runs under `signal.alarm(15)`.
- `--stage custody --archive SOURCE_TAR` reports `"archive": "match"`. The custody stage also checks the size and SHA-256 of the six responses, the SHA-256 of the six prompts, and 35 literal anchors that tie each audited number to the response it is attributed to.
- Negative controls, run outside the verifier: at $\mu^4=27/10$ the P01 chart has a coefficient of squared modulus $1.0163$; the tail bound fails if the exact prefix stops at order 40; a change of one unit in one chart coefficient changes the fingerprint.

---

## 7. Limits

1. **Numerical, not enclosed:** the Gram matrices and Bergman values of N3 and N4; the tail of the $E_0$ chart (doubles with outward margins, no interval arithmetic); $M_5$, $\mathcal A$ and the integral $0.1633520966$ (`mpmath`). The exact statements that depend on them are marked.
2. **Derived, not machine-checked:** P02's valuation-ring arguments (maximality of the finite scales, the sharp constraint $\lceil2m/5\rceil$ at 2, finite supremum zero on the target) and its subharmonic bound; the Bergman extremal identity behind N4; the general-type statement in 4.6. Their algebraic identities and exponent arithmetic are in the verifier.
3. **Not re-executed:** P01's interval recurrence through degree 340 and its 80-variable searches; P02's cell certificate for the mass interval; the scripts each response says it ran.
4. **Single reader:** N2 to N7 in the form stated here are this audit's readings and sharpenings. The `11a1` disc at $729/1000$ used in N6 comes from the W11-03/04 audit, which landed after the pin and has had no second reader.
5. **No Lean.** Nothing here is kernel-checked. N1 to N3 are natural Gate B targets next to Module #81.
6. **Custody.** No tracked file, nothing under `statements_only/` and nothing under the private response archive was modified. Nothing was committed or pushed.
