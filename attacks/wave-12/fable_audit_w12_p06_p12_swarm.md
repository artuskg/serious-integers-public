# Independent Cross-Family Audit: Wave 12 `5.6 Pro` Swarm Batch D (`W12-P06`, `W12-P12`)

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor (`fable-w12-swarm-d`).
**Audit pin:** `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`. The branch advanced concurrently, to `32181eb730a8447ed46a2eaac8a2146433635448` at the last check, 18 commits after the pin. None of those commits changes the two prompts or the three Wave 11 baselines, and none audits either probe. The two responses are untracked files, bound below by size and SHA-256; their per-conversation copies are byte-identical and hold no attachment.
**Verifier:** [fable_audit_w12_p06_p12_check.py](../checks/fable_audit_w12_p06_p12_check.py), SHA-256 `9b189e617666677a64eca1b1615558bc1f521c7c9f9a34ab06e30ea0d0f63f0e` (`128,246` B, `2,386` lines, `202` `require` call sites, `13` mutation controls, no `assert`). All ten stages exit `0` in **`11.83 s`** ([section 5](#5-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity and independent recomputation. Neither response's certificate bundle was collected (five attachment links in P06, four in P12), so nothing below relies on them.
**Baselines:** Wave 11 T1 on $E_0:y^2=x^3-2x$ ([disc at $6751/2500$](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L231-L231), [ceiling $495$](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L241-L241), [order-four point](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L255-L255)); the degree $\le6$ theorem on $X_7$ with $\operatorname{Num}=S$ ([saturation](../wave-11/fable_w11_x7_nodal_sextics.md#L135-L139), [audit](../wave-11/astra_audit_fable_x7_d6_classification.md#L7-L10)) and Module #83 ([certificate](astra_w12_x7_complete_d6_lean_certificate.md#L3-L3)); finding H4 of the Batch B audit ([degree seven as a finite search](fable_audit_w12_p09_p15_swarm.md#L103-L103)).

Evidence classes: **exact** means integer or rational arithmetic in the verifier (ball arithmetic on integers scaled by $10^{90}$ counts as exact). **derived** means a paper argument checked by hand whose algebraic identities are in the verifier. **not replayed** means a figure that depends on an uncollected attachment.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W12-P06* *(private archive)*** genus-one `IsDisc` ceiling below $495$ | `9,887` B `9066257fffa90666c35becc0300850429600f5bcc6373b0a942b8b76284918f8` | **`VERIFIED`**; its OPEN item on sharpness is **resolved: $481$ is not sharp** | Every complex genus-one disc has $\lvert\mu\rvert^4\lvert c_4\rvert\le481$ and $\lvert\mu\rvert^6\lvert c_6\rvert\le14385$, as P06 says. The audit lowers the universal ceiling to **$438.1382$** and proves $R(E_0)<3.84731$ with its own integer identity. |
| ***W12-P12* *(private archive)*** degree seven on $X_7$, all genera | `17,844` B `79fa38a2bd5a3ba037efc6ce478fbc38693d7ce464c75259d4c658f559cb0fcb` | **`VERIFIED`**; one sentence **`QUALIFIED`** | No integral nonplanar septic on $X_7$ over $\overline{\mathbb Q}$ or at $29,71,113$. The audit proves more with fewer inputs: $G\mathbb Z^{147}$ has exactly **$43{,}205$** nonnegative vectors with plane sums $7$, and only the plane class has $p_a\ge0$. |

Prompt digests: [P06](web_ui_prompts/prompt_w12_p06_56pro_genus1_isdisc_ceiling_below_495.md) `83c4698ac1dab76e97b03df62c239a9ec0045c580a0b0e6095d93873d90c9dec`, [P12](web_ui_prompts/prompt_w12_p12_56pro_x7_elliptic_and_genus2_sextics_f29.md) `418a20485a6a4b24a9af5b9c9ef50e7cdf25135645012d981c17c2d5c9c5991d`. The P12 file keeps a historical degree-six name; its assignment is degree seven in all genera. The verifier binds 58 literal anchors in P06, 54 in P12 and 12 in the baselines. [Custody stage](../checks/fable_audit_w12_p06_p12_check.py#L272-L312)

---

## 2. Harvest: what is new and verified

**H1. Every integral septic on $X_7$ is a plane section (P12; exact, with one derived step).** Let $S=G\mathbb Z^{147}$ be the lattice of intersection vectors of the 147 lines. Without any bound on $T_i$, any stabilizer analysis or Castelnuovo's bound, the set

$$\{m\in G\mathbb Z^{147}:\ m\ge0,\ \text{all 42 special plane sums equal }7\}$$

has exactly $43{,}205$ elements: $21{,}952$ with $p_a=-48$, $18{,}816$ with $p_a=-27$, $2{,}436$ with $p_a=-6$, and the plane class $H=(1,\dots,1)$ with $p_a=15$. Each of the $43{,}204$ others contains a block equal to seven times a permutation matrix. [Complete join](../checks/fable_audit_w12_p06_p12_check.py#L2145-L2172)

Consequence. Let $C$ be an integral curve of degree $7$ on $X_7$ over $\overline{\mathbb Q}$ or over $\overline{\mathbb F}_p$, $p\in\{29,71,113\}$. Then $C\cdot L\ge0$ for every line, the special planes give sums $7$, and $[C]\in\operatorname{Num}=S$ by the Wave 11 saturation theorem. So the vector of $C$ is one of the $43{,}205$. An integral curve has $p_a\ge0$, and adjunction $2p_a-2=C^2+21$ depends only on the class, so $[C]=H$. Then $C$ is a plane section: $\operatorname{Pic}(X_7)$ is torsion-free with $H^1(\mathcal O)=0$, so $C\in\lvert\mathcal O(1)\rvert$, and $H^0(\mathbb P^3,\mathcal O(1))\to H^0(X_7,\mathcal O(1))$ is bijective. Alternatively a nonplanar septic has $p_a\le6<15$ (derived; in characteristic $p>7$ a septic is not strange).

Why the enumeration is complete (all exact):
1. *Blocks.* Each pairing block is a $7\times7$ matrix over $\mathbb N$ with margins $7$ in the projected code. There are $260{,}184$ of them (47 canonical first rows, $3{,}494$ canonical matrices, $5{,}040$ with $T=147$). The set is closed under transposition, contains the explicit family $p(a-b)+q(a+b)$ of $77{,}519$ matrices, and its part with $T\le36$ has the response's digest. [Census](../checks/fable_audit_w12_p06_p12_check.py#L1813-L1870)
2. *Keys.* The join compares complementary line sums on the 21 quadrics, fifteen residues modulo $7$ and six modulo $49$. All are additive, and each of the 147 rows of $G$ satisfies every one of them, so no lattice vector is lost. [Generators](../checks/fable_audit_w12_p06_p12_check.py#L1941-L1957)
3. *Membership.* The survivors are tested with an exact two-sided criterion (H2).

This answers the question that W12-P13 left as a finite contact search (H4 of the Batch B audit) and the degree-seven existence questions scheduled for later waves: only plane sections remain to be studied.

**H2. A two-sided membership test for $G\mathbb Z^{147}$ (P12; exact).** A tracked elimination over $\mathbb Z/343$ gives $TG=E$ with $T$ invertible, levels $48/38/5/56$ and a verified echelon structure. Then $m\in G\mathbb Z^{147}$ exactly when $m\perp\ker G$ and $T_r m\equiv0$ modulo $49$ on the 61 rows of levels 2 and 3 and modulo $7$ on the 38 rows of level 1. For vectors that already satisfy the plane and quadric sums and the code modulo $7$, only the five rows of level 2 remain. The six explicit functionals $y$ with $Gy\equiv0\pmod{49}$ are necessary conditions only: they span 4 of these 5 dimensions (rank 60 of 61 with the kernel). [Test](../checks/fable_audit_w12_p06_p12_check.py#L1402-L1410) · [Controls](../checks/fable_audit_w12_p06_p12_check.py#L1514-L1655)

**H3. The universal ceiling is below $438.1382$ (P06; exact).** With $\alpha=\mu^4c_4/240$ and the 33 bounded coefficients through weight 12, identities of the form "power of $240\alpha$ equals a polynomial in bounded variables" give $\lvert240\alpha\rvert^k\le\lVert Q\rVert_1$:

| Weight | Identity | $\lVert Q\rVert_1$ | Ceiling for $\lvert\mu\rvert^4\lvert c_4\rvert$ | Optimal for this method |
|---:|---|---:|---:|---|
| 4 | $240\alpha=Q_4$, 16 monomials (P06) | $481$ | $481$ | yes, exact dual certificate |
| 8 | $(240\alpha)^2=Q_8$, 163 monomials | $620515/3$ | $454.7949$ | yes, exact dual certificate |
| 12 | $(240\alpha)^3=Q_{12}$, $2{,}169$ monomials, integer multipliers | $5382859455/64$ | **$438.1382$** | not claimed |

The ladder is $529\to495\to481\to454.7949\to438.1382$. So P06's bound is exactly the optimum of its own method at weight 4, and it is not sharp. The same holds at weight 6: $14385$ is the least $\ell^1$ norm, attained on a segment of identities whose endpoint is P06's $Q_6$. [Identities](../checks/fable_audit_w12_p06_p12_check.py#L700-L738) · [Ceilings](../checks/fable_audit_w12_p06_p12_check.py#L814-L865) · [Dual certificates](../checks/fable_audit_w12_p06_p12_check.py#L522-L560)

**H4. $R(E_0)<3.84731$ by an integer identity (P06; exact).** On $E_0$ ($\beta=0$) an identity with integer multipliers gives $(240\alpha)^3\le609433122959/12096$, hence $\alpha^3\le3.6446058$, $\lvert\mu\rvert^4\lvert c_4\rvert\le369.3415$ and $R(E_0)<3.84731<77/20$. The value lies between P06's floating optimum $3.6445293$ and its certified $3.644788$. P06's endpoint $77/20$ is therefore proved without its certificate archive. The proved interval for $E_0$ is $[6751/2500,\ 3.84731)$, against the earlier upper bound $165/32$.

**H5. The infinite disc at $6751/2500$ is certified independently (P06; exact).** Ball arithmetic on integers scaled by $10^{90}$ reproduces all $1{,}053$ coefficient inequalities through exponent 349: the largest squared modulus is $0.9983435624$ at exponent 19 of the pole-four witness, matching P06's $0.998343562448508$. An exact Sturm chain of length 31 shows $\lvert P\rvert>17/25$ on $\lvert s\rvert=51/50$ (the minimum lies between $0.6808$ and $0.6809$). The envelope $A_n\le\tfrac{45}{4}(n+1)/23^n$ holds for $n\le15$ by computation and for $n\ge16$ by induction. The boundary bounds are $29.07$, $138.87$ and $993.76$ against P06's $30$, $141$ and $1020$, and $(51/50)^{350}=1023.43>1020$. [Lower disc](../checks/fable_audit_w12_p06_p12_check.py#L1055-L1117)

**H6. Sharper endpoints in the four-curve table (P06; exact).**

| Curve | P06 interval for $\lvert\mu\rvert^4$ | Audit |
|---|---|---|
| $E_0$ | $[6751/2500,\ 77/20)$ | upper $3.84731$ |
| $j=0$ | $[1/81,\ (4795/288)^{2/3}]$ | lower $2500/1369\approx1.826$; upper $\approx6.5202$ unchanged |
| $j=-32768$ | $[1/625,\ 259259/73728]$ | lower $100/81\approx1.2346$; upper $3.2031$ |
| `11a1` | $[1/1296,\ 481/496]$ | lower $625/2704\approx0.2311$; upper $0.8834$ |

The lower values come from the same undeformed discs as P06's ($u=1$, no corrections) through one lemma: if $3\theta_0^2\ge\lvert\alpha_0\rvert$ and $3\theta_0^3\ge\lvert\beta_0\rvert$ then $\lvert\tilde c_k\rvert\le3(\theta_0\lvert\mu\rvert^2)^k$ and the disc is valid for $\theta_0\lvert\mu\rvert^2\le1/2$. They are lower bounds, not optima. The upper values use H3. [Table](../checks/fable_audit_w12_p06_p12_check.py#L1126-L1195)

**H7. An exact point of the order-four relaxation at $21/5$ (P06; exact).** The audit builds its own rational point with $\lvert240\alpha\rvert=2016/5$ and all nine coefficients in the closed unit disc (largest squared modulus $0.99992$). This confirms P06's refutation of the order-four route to $81/20$. [Point](../checks/fable_audit_w12_p06_p12_check.py#L772-L798)

**Novelty.** No other file under `attacks/` or `wiki/` states the count $43{,}205$, the ceilings $454.7949$ and $438.1382$, or the radii $2500/1369$, $100/81$ and $625/2704$. The prompts supplied $6751/2500$, $165/32$, $81/20$, $495$, $8/3$ and the order-four value for P06, and $1716$, $1029$, $147$, the roots at $29$, the $T$ bounds and the adjunction formula for P12; those are returned controls. The eighteen commits after the pin audit neither probe. One of them, the Wave 14 Swarm B audit, qualifies the $D=7$ reduction of W14-P12 because the repository still recorded degree seven on $X_7$ as an open finite search ([its line 245](../wave-14/opus_audit_w14_p09_p16_swarm.md#L245-L245)); H1 supplies that exclusion. Later unaudited responses still quote $495$, as does the calibration atlas committed after the pin ([its row SI-02](../../calibration/ATLAS.md#L14-L14)). One of those responses, *W13-P04* *(private archive)*, claims a disc at $54191/20000$ on $E_0$; if it is confirmed, the lower end in H4 rises.

---

## 3. Refuted and qualified

**Q1. P12, "generate the full rank-56 relation kernel" (*line 127* *(private archive)*): true over $\mathbb Q$ only.** The 62 plane and quadric relations have rank 56 modulo $2$, $3$, $5$ and $1{,}000{,}003$ but 52 modulo $7$, so their index in the integer kernel is divisible by $7^4$. This is the Wave 11 audit's finding. It does not affect P12's proof, which tests integrality separately.

**Q2. P06, sharpness of $481$ (*line 18* *(private archive)*): resolved in the negative** by H3. The exact universal optimum remains open, between $96\cdot6751/2500=259.24$ and $438.1382$.

**Q3. P06, three lower endpoints (*lines 284–286* *(private archive)*): valid but weak**, by factors of about $150$, $770$ and $300$ (H6).

**Q4. Not replayed.** In P06: $\lVert c_0\rVert_1=3.644529319708833$, the Neumann correction and the three matrix norms (*lines 165–178* *(private archive)*), the seven local-search values of *lines 319–325* *(private archive)* (two of them, $4.4294$ and $3.3399$, equal entries of the [Wave 11 table](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L261-L261)) and the custody digests. In P12: the basis-dependent HNF profile $1^{47},7^{40},49^4$ (*lines 148–152* *(private archive)*), which is consistent with index $7^{48}$, and the 94-second replay. None is needed for a verdict.

**Q5. Returned controls.** P06's disc at $6751/2500$ is the radius of Wave 11 Theorem 4.1 with a new witness of degree 15 (Wave 11 used degree 20). P12's engine follows the Wave 11 design (same canonical form: 28 first rows and $1{,}984$ canonical matrices at $T\le36$), so its counts for degrees 1 to 6 replay known numbers. The complete join of H1 uses a different design.

**Q6. Hand-checked, not needed for H1.** P12's fixed-branch and Lefschetz argument against invariant curves (*lines 271–305* *(private archive)*) was read and found sound. Its numerical counterpart is exact: the strata $T_0=105-7p_a$ contain $84,0,0,0,84,210,1848$ matrices and none has all diagonal and antidiagonal sums in $\{0,7,14\}$.

---

## 4. Per-probe audit

### 4.1 `W12-P06`

| # | Claim (response lines) | Verdict | Check |
|---:|---|---|---|
| 1 | Series for $t=-x/y$ and its inverse; $Y^2=X^3-5\alpha X-7\beta$; $E_0$ expansion (*32–62* *(private archive)*) | `VERIFIED`, exact | recursion against the differential equation to order 24; $e_1,\dots,e_4=2/5,\,4/75,\,16/4875,\,16/82875$ |
| 2 | Relations of orders 3, 5 and 6 (*84–101* *(private archive)*) | `VERIFIED`, exact | equal to the model's relations (16 through weight 12) |
| 3 | $240\alpha=Q_4$, $\lVert Q_4\rVert_1=481$ (*112–131* *(private archive)*) | `VERIFIED`, exact; optimal at weight 4 | 16 monomials; raw norm $529$; dual certificate with largest entry $0.695$ |
| 4 | $Q_6$: 54 integer monomials, norm $14385$ (*136–147* *(private archive)*) | `VERIFIED`, exact; optimal at weight 6 | reconstructed; multipliers $-288$, $108$, $-104$ up to the factors 4 and 2 of the normalisation; raw norm $17783$ |
| 5 | 33 variables, $3{,}675$ and $1{,}940$ monomials (*154–160* *(private archive)*) | `VERIFIED`, exact | weighted partition counts |
| 6 | $\lvert\alpha\rvert^3<73/20$, $R(E_0)<77/20$ (*180–197* *(private archive)*) | `VERIFIED` by H4; float data not replayed | integer identity, $2{,}277$ monomials |
| 7 | Infinite disc at $6751/2500$ (*204–274* *(private archive)*) | `VERIFIED`, exact | H5; every bullet |
| 8 | Four-curve table, models, discriminant bound $159106433/864$ (*281–310* *(private archive)*) | `VERIFIED`, exact; Q3 | invariants, products and unit-disc lemma |
| 9 | Order four feasible at $21/5$ (*319* *(private archive)*) | `VERIFIED`, exact | H7 |
| 10 | Exact optima and attainment OPEN (*18–20* *(private archive)*) | sharpness resolved (Q2); the rest stays OPEN | — |

### 4.2 `W12-P12`

| # | Claim (response lines) | Verdict | Check |
|---:|---|---|---|
| 1 | Adjunction $C^2=2p_a-23$, genus rows, uniqueness in negative classes (*37–66* *(private archive)*) | `VERIFIED` | arithmetic exact; uniqueness derived |
| 2 | Incidence rules, $L^2=-5$ (*83–102* *(private archive)*) | `VERIFIED`, exact | $10{,}731$ pairs by $4\times4$ determinants in $\mathbb Z[\zeta_7]$ and at $29,71,113$; $1{,}911$ meet |
| 3 | $G^4=343G^2+2058G$, spectrum, rank 91, Smith form $1^{48}7^{38}49^5$ (*104–125* *(private archive)*) | `VERIFIED`, exact | traces $-735,\,7497,\,-64827$; ranks $91,91,48$ modulo $2,3,7$ |
| 4 | Relations generate the kernel (*127* *(private archive)*) | `QUALIFIED` | Q1 |
| 5 | HNF membership test (*148–152* *(private archive)*) | not replayed | replaced by H2 |
| 6 | Square formula and $Q=14(T_0+T_1+T_2+7p_a-105)$ (*186–219* *(private archive)*) | `VERIFIED`, exact | matrix identity $49G=28J-7G^2+\sum_f g_fg_f^{\mathsf T}$ |
| 7 | Translate identity and the two stabilizer cases (*229–267* *(private archive)*) | `VERIFIED`, exact | matrix identity $G\sum_hP_h=2J-GE_iG$ for the three subgroups |
| 8 | No invariant integral septic (*271–314* *(private archive)*) | `VERIFIED`; Q6 | strata exact, geometric argument derived |
| 9 | Single-pairing counts and digest (*322–346* *(private archive)*) | `VERIFIED`, exact | $28$, $1{,}984$, $168{,}358$, $392$, digest `1260ef48…d629`; the column guard is necessary (mutation control) |
| 10 | Join table, seven rows and eight columns (*354–362* *(private archive)*) | `VERIFIED`, exact | every cell; $24{,}696+175{,}616=200{,}312$ residue-level vectors, none integral |
| 11 | Orbits and $T$ patterns (*364–389* *(private archive)*) | `VERIFIED`, exact | $6\times4116$; $2\times392+18\times1176+2\times2744+18\times8232$; group of order $8{,}232$ |
| 12 | Degree-six control (*435–442* *(private archive)*) | `VERIFIED`, exact | $9{,}863$; $159{,}544$; $1{,}176=147+1{,}029$, all integral |
| 13 | Quadric and cone tables, Riemann–Hurwitz list, roots at $29$ and $71$ (*288–296* *(private archive)*, *493–528* *(private archive)*) | `VERIFIED`, exact | arithmetic; roots $2,7,21$ and $7,28,37$ (and $37,92,98$ at $113$) |
| 14 | Characteristics $29$, $71$, $113$ (*536–561* *(private archive)*) | `VERIFIED` given the Wave 11 lattice at these primes | same Gram matrix, exact |
| 15 | Headline (*5–25* *(private archive)*) | `VERIFIED`; strengthened by H1 | — |

The 54 smooth points and 441 contact survivors of *line 452* *(private archive)* are prompt controls from Wave 11 and were not recomputed here.

---

## 5. Verifier execution and receipts

```
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p06_p12_check.py
PASS: fable_audit_w12_p06_p12_check.py | stage=all | ground=python | sha256=9b189e617666677a | results=522789e1ad34ac8a | runtime=11.83s | maxRSS=378.6MB
```

| Stage | Time | Covers |
|---|---:|---|
| `custody` | `0.004 s` | sizes, digests and 112 anchors of the two responses; prompt and baseline digests; uncollected attachment links (5 and 4) |
| `p06_series` | `0.003 s` | Weierstrass recursion, curve equation, series for $t$, $E_0$ expansion |
| `p06_identities` | `0.827 s` | model through weight 12, printed relations, $Q_4$, reconstructed $Q_6$, two dual certificates |
| `p06_ceiling` | `1.348 s` | weight 8 optimum, weight 12 identity, $E_0$ identity, monomial counts, order-four point |
| `p06_lower` | `0.343 s` | $1{,}053$ inequalities in ball arithmetic, Sturm chain, envelope, boundary bounds, tail |
| `p06_table` | `0.022 s` | four curves, unit-disc lemma, discriminant bound |
| `p12_lattice` | `0.696 s` | incidence in four characteristics, spectrum, Smith form with echelon check, membership test, code, joint checks, functionals, two matrix identities |
| `p12_census` | `4.849 s` | $260{,}184$ blocks, response digest, family control, degrees 1 to 6, invariant strata |
| `p12_join` | `3.733 s` | degree-six control, response table, orbits, generators, complete join |
| `p12_arith` | `0.001 s` | genus, stabilizer, Riemann–Hurwitz, quadric and cone tables |
| **total** | **`11.83 s`** | max RSS `378.6 MB`, result digest `522789e1ad34ac8a2b4f464b235f4313020af5f1c1cdba916d55ec9a14d7d49f` |

`--selftest` (`33.95 s`) prints `CHECKPOINT_RESUME_ROUNDTRIP_OK` and `MUTATION_CONTROLS_OK 13/13`. In a `tempfile.TemporaryDirectory()` it computes one stage, resumes it inside a full run, resumes every stage, and rejects a checkpoint whose script digest differs. Each stage and each mutation runs under `signal.alarm(15)`. The thirteen mutations: a changed response digest; $-7$ for $-8$ in $Q_4$; one changed multiplier at weight 6; the targets $438$ and $96/25$; a shifted $\lambda$; the bound $69/100$ for $\lvert P\rvert$; the radius $101/100$; a wrong sign in an incidence rule; the degree-six column guard; a transposed pair key; dropping the congruences modulo $49$; the torus alone as orbit group. [Harness](../checks/fable_audit_w12_p06_p12_check.py#L2220-L2374)

Exploration outside the verifier, not needed for any verdict: the linear programmes that produced the multipliers (floating point, then rounded and projected exactly), the search for the order-four point, and timing variants of the join.

---

## 6. Limits

1. **Inputs taken from the repository.** $\operatorname{Num}(X_7)=S$ over $\overline{\mathbb Q}$ and at $29,71,113$ is the Wave 11 theorem with its audit and Module #83. H1 and P12's headline depend on it. The verifier re-derives the lattice, not the saturation.
2. **Derived, not machine-checked.** The last step of H1 (class $H$ implies plane section), the uniqueness of integral curves in negative classes, P12's fixed-branch argument, and the analytic frame of H5 (Cauchy's estimate on $\lvert s\rvert=51/50$ and convergence of the Weierstrass series for $\tau<1$).
3. **Not optimal.** The ceiling $438.1382$ is an identity, not an optimum, at weight 12; higher weights were not tried. The lower endpoints of H6 are not optimal either.
4. **Not collected.** Both certificate bundles (Q4).
5. **Scope.** H1 classifies integral curves. It says nothing about the height clause of `FourTermEquation`, and it leaves the singular plane sections of $X_7$ unstudied.
