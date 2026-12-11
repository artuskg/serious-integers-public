# Independent Cross-Family Audit: Wave 12 `5.6 Pro` Swarm Batch A (`W12-P01`, `P02`, `P03`, `P05`, `P07`, `P08`)

**Auditor:** Fable 5.2 (max), independent cross-family pure-mathematics auditor (`fable-w12-swarm-a`).
**Audit pin:** `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`. At the last check the branch was at `4b6d827e406d5ee5f06ac36a35922e57ccb1d9e1`, two commits after the pin. Those commits add 17 files under `attacks/wave-14/` and the three files of Module #89, and they change no existing file. The six prompts, the 41 archive files and the two Lean reports used as baselines are identical at the pin and in the working tree. The six responses are untracked files. They are bound below by size and SHA-256, and the session ledger holds the same six digests.
**Verifier:** [fable_audit_w12_p01_p08_check.py](../checks/fable_audit_w12_p01_p08_check.py), SHA-256 `4b4f6c422eef47184510de697ed46e87bb661e85e7eef9c0b456393bf6bf2728` (`96,294` B, `1,712` lines, `225` `require` call sites, 14 source mutations in `--selftest`, no `assert`). All seven stages exit `0` in **`3.11 s`** ([section 6](#6-verifier-execution-and-receipts)).
**Rule:** every claim is judged on mathematical validity, fidelity to the unmodified archive predicates and independent recomputation. The responses' own scripts and attachments were not collected. One printed code block was run, and section 3 reports the result.
**Baselines:** Module #87 ([Pair 3](astra_w12_pair3_unconditional_lean.md#L3-L3)) and Module #88 ([the other six pairs](astra_w12_remaining_disc_to_forms_lean.md#L7-L15)), both in the tree at the pin; Module #82 with Gate B 26 ([`LogFormsAreDivisorial`](astra_gateb26_audit_fable_m82_smoothcurve.md#L7-L7)); the Wave 11 reports on the scheme half ([leaves](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L96-L104), [wild defect](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L198-L206)) and on the orbifold reading of `rho` ([derivation](../wave-11/fable_w11_full_hindsight_rereview.md#L169-L185), [scope](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L166-L174)); wiki blocks B184, B259, B260 and B261 in [the building-block page](../../wiki/pages/10-verified-building-blocks.md).

Evidence classes: **exact** means integer or rational arithmetic in the verifier. **numerical** means `mpmath` or IEEE doubles without an enclosure. **derived** means a paper argument checked by hand, with its algebraic identities in the verifier where stated. Section 7 lists what was not machine-checked.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W12-P01* *(private archive)*** scheme-side anatomy, four marked benchmarks | `53,209` B `ca943bdbf34ba2c482e270c981758a3407a4c2058cbd90e0c9e7189c943520e9` | **`VERIFIED`**; one printed check **`QUALIFIED`** | The exact data of the four benchmarks are reproduced. `PsiFibre`, `SplittingProperties` and `LogFormsAreDivisorial` are confirmed on paper, and the first two stay unformalised. The printed script stops at one line. |
| ***W12-P02* *(private archive)*** the seven `+ 4 * s` rows | `28,840` B `bc0cb2baf7c7c4685687b22f1c3a64864651e6d0c462c0d1f0f7e987fccbedde` | **`VERIFIED`** on paper; five rows **`QUALIFIED`** | Rows 670 and 671 are now unconditional in Lean with the same constant $\tfrac12\log(256/\pi)$. The other five rest on charts that Module #88 keeps as hypotheses. |
| ***W12-P03* *(private archive)*** `IsIntegralForm` against dualising lattices | `33,835` B `e9025f78248ef3b1d713df83e0d8676ddd8ffec6af9b96a4fe0a5609100ca4ae` | **`VERIFIED`**; its two `OPEN` thresholds are now closed | $y^2=x^3-x$ at 2 was settled in Wave 11, with $\lceil7m/8\rceil$. $y^2=x^3+1$ at 3 is settled here, with $\lceil m/4\rceil$, the stable value. |
| ***W12-P05* *(private archive)*** three, four and five punctures, abc | `34,077` B `d6bc913dff85b3b6c3fe0e9df8320f423cf73af43fa5cc428f4ee5e4f9273992` | **`VERIFIED`**; one `OPEN` item resolved negatively | Closed forms and finite radii are exact. The table of minima is numerical and reproduced to $10^{-6}$. The literal abc tower does not follow from `DiscMordell` by comparing constants. |
| ***W12-P07* *(private archive)*** both root inequalities over a function field | `37,334` B `d21da087158a1a7b20336d8d0596a4f17ac1269d4f0952f1248c10c47b34b478` | Bookkeeping **`VERIFIED`**; two items **`QUALIFIED`** | The $\psi$-inequality rests on a cited theorem. The bound $289/3$ on the $(2,5)$ pencil is valid, but the optimum of its route is $1153/12$. |
| ***W12-P08* *(private archive)*** log-orbifold source of `rho` | `37,554` B `4767a3570bd0be20c2091f935646c64e655d1b6a31cdb80d682cb8c297218f3e` | Derivation **`VERIFIED`**; attributions **`QUALIFIED`** | The algebra from the surface inequality to `rho` is exact. Theorem numbers were not checked against the publications. No arithmetic theorem matches `BoundsWith`, as P08 says. |

No mathematical claim of the six responses is refuted outright. The nearest case is Q5 in section 3, a valid bound that is described as the output of its route when the route's optimum is smaller. `QUALIFIED` marks a dependence that was not proved here, a bound that is valid but not optimal, or a printed check that does not run. The first question of each prompt that concerns the arithmetic archive stays `OPEN`, as the responses themselves say.

Prompt digests: [P01](web_ui_prompts/prompt_w12_p01_56pro_smoothcurve_anatomy_and_benchmarks.md) `e268193f624b7de2b88fa2772ae7e2ff672986427892dd9d51f22541d3f02f52`, [P02](web_ui_prompts/prompt_w12_p02_56pro_all7_disc_to_forms_4s_variants.md) `43b394866c9432f9f3ba08f82ebaf3507011137d5fcabbab5cbec29737765dee`, [P03](web_ui_prompts/prompt_w12_p03_56pro_isintegralform_vs_dualising_kodaira.md) `3369629b9ba49afe15e9820938fe291f5be048cc7aeeac2fb2d9ed19c57b8673`, [P05](web_ui_prompts/prompt_w12_p05_56pro_genus0_npunctured_divisorforms_abc.md) `0b89a9275d7c633ba35e8fcf091c26bec751f647cdd0511c00a9f80130b21791`, [P07](web_ui_prompts/prompt_w12_p07_56pro_function_field_milnorwood_and_bmy.md) `095709aeee27982c4193dac35468202b4f0eab388828094ed1db8c70ef359a2b`, [P08](web_ui_prompts/prompt_w12_p08_56pro_bmy_rho_log_orbifold_boundary_weight.md) `906427b4205d2a9f63080167d8dfcdf9ebf6dcb2693d1b95b3b1dc91e079d62d`. The ledger records the six sends between 2026-12-10T21:31:03Z and 21:41:41Z and the six collections between 22:44:23Z and 22:50:17Z. All six were collected before Module #87 (commit `b10e530`, 2026-12-11T00:30:35Z) and Module #88 (the pin, 01:24:18Z) were committed.

---

## 2. Harvest: what is new and verified

Each item was compared with the prompt's own controls, the wiki pages, the pending inbox entries and the Wave 11 and Wave 12 reports at the pin. Items already recorded there are listed in section 5 as controls and are not repeated here.

**N1 · $y^2=x^3+1$ at 3 has no defect: the base threshold is $\lceil m/4\rceil$.** **derived**, **exact**. For $\omega=dx/(2y)$, `IsIntegralForm` accepts $3^k\omega^{\otimes m}$ at 3 exactly when $k\ge m/4$. P03 leaves this `OPEN` (*its section 11* *(private archive)*). Put $z=x+1$, so $y^2=z(z^2-3z+3)$, and let $\delta$ be the derivation with $\delta z=2y$ and $\delta y=3(z-1)^2$. For a valuation $\nu$ above 3 with $\nu(3)=1$ write $A=\nu(z)$ and $B=\nu(z^2-3z+3)$. *Upper bound.* $\nu(\delta z/z)=\tfrac12(B-A)$. This is at most $0$ for $A\le0$, equal to $A/2$ for $0<A<\tfrac12$ and to $(1-A)/2$ for $A>\tfrac12$. For $A=\tfrac12$ one has $B\ge1$ and $\nu(\delta y/y)=\tfrac34-\tfrac B2$. So every valuation has a witness among $z$ and $y$ of rate at most $\tfrac14$, with equality only at $A=\tfrac12$, $B=1$. *Lower bound.* Take the Gauss valuation with $\nu(z)=\tfrac12$ and extend it by $\nu(y)=\tfrac34$, which is not in its value group. Then $\delta(z^i)=2iz^{i-1}y$ has rate $v_3(2i)+\tfrac14$, and $\delta(z^iy)=z^i\bigl((2i+3)z^2-(6i+6)z+(6i+3)\bigr)$ has rate exactly $\tfrac14$, because $2i+3$ and $2i+1$ are not both divisible by 3. Hence $\nu(\delta u/u)\ge\tfrac14$ for every $u$ and the supremum $\tfrac14$ is attained. Over $\mathbb Q_3(3^{1/4},\sqrt{-3})$, of ramification index 4, the curve has good reduction with $\Delta'=-16$ and $v(\Delta_{\min})/12=\tfrac14$, so base and stable thresholds agree. [Identity, rates for $i<400$ and case analysis](../checks/fable_audit_w12_p01_p08_check.py#L932-L955) · [Good model](../checks/fable_audit_w12_p01_p08_check.py#L919-L930)

Two tame controls over $\mathbb Q_5$ give the same picture: slope $\tfrac14$ for the type III fibre of $y^2=x^3-5x$ and $\tfrac12$ for the type $I_0^*$ fibre of $y^2=x^3-25x$, each equal to its stable value. Among the five additive fibres now computed, the base threshold exceeds the stable one exactly in the two wild cases, $\tfrac54$ against $\tfrac34$ on $y^2=x^3-2x$ and $\tfrac78$ against $\tfrac12$ on $y^2=x^3-x$. The conductor-shaped law $(f+2)/8$ proposed in Wave 11 fits those two curves and fails on a tame type III fibre, where it would give $\tfrac12$. **conjecture**: tame potentially good reduction never has a defect. [Tame controls](../checks/fable_audit_w12_p01_p08_check.py#L956-L971) · [Law against the tame fibre](../checks/fable_audit_w12_p01_p08_check.py#L983-L986) · [Wave 11 table and conjecture](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L246-L255)

**N2 · On generic $(2,g+1)$ pencils with $g\ge4$ the log-orbifold route cannot reach the `rho` sum.** **exact**. Let $X$ be the blow-up of $\mathbb P^1\times\mathbb P^1$ at the $4(g+1)$ base points, with $N=8g+4$ one-nodal fibres $F_i$, $D_{\mathbf u}=\sum_i(1-u_i)F_i$ and $\sigma=\sum_i(1-u_i)$. Then $K_X+D_{\mathbf u}=\pi^*\mathcal O(0,g-1)+(\sigma-1)F$, and its degree on the nef class $\pi^*\mathcal O(0,1)$ is $2(\sigma-1)$. So $K_X+D_{\mathbf u}$ is nef and effective for $\sigma\ge1$ and is not pseudo-effective for $\sigma<1$. The surface inequality applies exactly for $\sigma\ge1$. P07 works in the sufficient region $\sigma\ge2$ (*its section 8* *(private archive)*). For $g\ge4$ the independent minimiser is $u_i=1$, which has $\sigma=0$, and by convexity the constrained optimum is $u_i=1-1/N$. The best bound of the route exceeds the `rho` sum by $2g-8+3/N$. On the $(2,5)$ pencil $\omega^2=12<96<1153/12<289/3$, where $96$ is the `rho` sum, $1153/12$ the exact optimum and $289/3$ P07's value. For $g=2,3$ the independent minimisers are admissible and the `rho` sum is proved: $4\le88/3$ and $8\le200/3$. [Classes, nef threshold and both optima](../checks/fable_audit_w12_p01_p08_check.py#L1385-L1418)

**N3 · Collision bookkeeping for the marked cotangent line, with an equality family.** **derived**. On an unstabilised model $\deg P^*\omega_{X/B}(D)-\deg\psi_P^{\rm st}=\sum_k(r_k-1)$, where $k$ runs over the blow-up centres on $P$ and $r_k$ counts the marked sections still following $P$ there. Each such blow-up lowers $P^2$ by one, and $\sum_iP\cdot D_i=\sum_kr_k$ for smooth branches. The Wave 6 benchmark has the case of one section ([note](../wave-06/josebrox_repo_recheck_astra.md#L105-L105)). For the graph of an unramified cover $B\to C$ of degree $d$ on $C\times B$ with one constant section, $\deg\psi_P^{\rm st}=d(2h-1)=2q(B)-2+|S|$ once the $d$ collision values are in $S$. The $\psi$-inequality is then an equality for every $d$. An audit test that is not in P07: for the graph of a degree-$d$ map $\varphi:\mathbb P^1\to\mathbb P^1$ and the sections $0,1,\infty$ the formula gives $\deg\psi=-2d+3d=d$, and the inequality becomes $d\le\#\varphi^{-1}\{0,1,\infty\}-2$. This is the Mason–Stothers inequality, with equality on Belyi maps. *P07, collisions* *(private archive)*

**N4 · Closed forms and finite radii on the four- and five-punctured line.** **exact** for the radii, **numerical** to 30 digits for the periods. With $Q_4=t(t^2-1)$ and $Q_5=t(t^2-1)(t-2)$ the bad set is $\{2,3\}$, and the finite radii are $2^{-m}3^m$ at $z=\tfrac12$ and $2^{2m}3^m$ at $z=3$. In degree two $J_{4,2}=\Gamma(\tfrac14)^4/(4\pi)=13.7503716360\ldots$ and $J_{5,2,1/2}=\tfrac{16}9K(\tfrac13)K(\tfrac{2\sqrt2}3)=7.2706940358\ldots$, so $H_{4,2}=\log(6/J_{4,2})$ and $H_{5,2,1/2}=\log(4/J_{5,2,1/2})$. The verifier confirms both by direct planar quadrature that uses none of the closed forms. The wiki has the three-puncture constant $\mathcal A_3$ only. *P05, section 8* *(private archive)* · [Radii](../checks/fable_audit_w12_p01_p08_check.py#L1182-L1200) · [Closed forms and quadrature](../checks/fable_audit_w12_p01_p08_check.py#L1202-L1224)

**N5 · `rho` is not a stringy invariant, and it is stable under crepant base change.** **exact**. For a cyclic quotient of order $b$ the commuting-pair Euler number is $b$, while the local term in `rho` is $u^2/b$. Under $t=s^e$ with $b'=eb$ and $u'=eu$ the normalised term $\tfrac1e(u')^2/b'$ equals $u^2/b$. This removes one of the four candidate sources named in the prompt and fixes the transformation rule that an arithmetic analogue must respect. *P08, sections 3.4 and 8* *(private archive)* · [Checks](../checks/fable_audit_w12_p01_p08_check.py#L1476-L1487)

**N6 · Four certified unit-mass sections.** **numerical** evaluation of an explicit bound, **exact** for the first. The rational multiples $10^{-3}\omega$ on $y^2=x^3-2x$, $10^{-5}\omega$ on `11a1`, $10^{-37}\omega_0$ on `277.a` and $10^{-8}\eta_Z$ on the Fermat quartic have mass below $\tfrac{99}{100}$, $\tfrac9{100}$, $\tfrac9{500}$ and $\tfrac9{25}$. The first follows from $\pi<\tfrac{22}7$ and $\sqrt2<\tfrac32$ alone, with value $\tfrac{2078593}{2100000}$. These supply archimedean witnesses at the four marked benchmarks. They are far from sharp. *P01 table* *(private archive)* · [Bounds](../checks/fable_audit_w12_p01_p08_check.py#L447-L467)

---

## 3. Refuted and qualified

| # | Probe | Statement | Verdict | What holds |
|---|---|---|---|---|
| Q1 | P01 | The printed SymPy block verifies the expansions (*block* *(private archive)*) | **`QUALIFIED`** | Under SymPy 1.14.0 the block stops with `TypeError` at its line 16: `series(0, t, 0, 10).getO()` is `None`. The identity it tests is true. With that one term replaced by `O(t**10)` every other assertion passes. [Record](../checks/fable_audit_w12_p01_p08_check.py#L440-L445) |
| Q2 | P02 | Rows 593, 594, 674, 677 and 678 are `PROVED` (*table* *(private archive)*) | **`QUALIFIED`** | The analytic estimates are verified. The existence of the scheme charts is taken from standard geometry. These charts are exactly the hypotheses `HasLineChart`, `HasReductionChart` and `HasDivisorChart` that Module #88 keeps ([disposition](astra_w12_remaining_disc_to_forms_lean.md#L7-L15)). |
| Q3 | P03 | The base thresholds on $y^2=x^3-x$ at 2 and $y^2=x^3+1$ at 3 are `OPEN` (*ledger* *(private archive)*) | **closed** | The first is $\lceil7m/8\rceil$ ([Wave 11](../wave-11/fable_w11_smoothcurve_disc_to_forms_and_g0_abc.md#L198-L206)). The second is $\lceil m/4\rceil$ (N1). |
| Q4 | P05 | $e^{G(s_n)}\le\operatorname{tower}(3,12n+90)$ is `OPEN` (*statement* *(private archive)*) | **false** for the archive's $G$ | $\operatorname{tower}(3,12n+90)<\operatorname{ack}(4,n+5)\le\operatorname{ack}(19,s+5)<e^{\operatorname{ack}(19,s+5)}$. Module #88 proves $\operatorname{tower}(3,12n+90)<\operatorname{ack}(19,s+5)$ in Lean for $n\le s$, $3\le s$. `DiscMordell` gives abc with a constant above the literal tower, so the literal statement does not follow by comparing constants. Other routes stay open. [Check](../checks/fable_audit_w12_p01_p08_check.py#L1275-L1282) · [Lean](astra_w12_remaining_disc_to_forms_lean.md#L42-L42) |
| Q5 | P07 | $289/3$ is "the correct output of the nef log-BMY route" on the $(2,5)$ pencil (*text* *(private archive)*) | **`QUALIFIED`** | It is a valid bound from a sufficient region. The route's optimum is $1153/12$ (N2). |
| Q6 | P07 | The `rho` sum without admissibility is "`OPEN` by this route" (*table* *(private archive)*) | **sharpened** | It is false for $C_g\times\mathbb P^1$, where $\omega^2=0>-2(2g-2)$ ([Wave 11 synthesis](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L172-L172)). It stays open for non-isotrivial fibrations over $\mathbb P^1$. The number-field analogue has $\log\lvert D_F\rvert\ge0$ in place of $2q-2$, so only $q\ge1$ is its model. |
| Q7 | P07, P08 | From `IsDisc` to a genuine disc is `OPEN` (*P07* *(private archive)*, *P08* *(private archive)*) | **partly superseded** | For positive genus Module #87 proves from `IsPointedCurve` and the `IsDisc` clauses that every element of the algebra is holomorphic on the punctured unit disc and that distinct points of the punctured disc of radius $\tfrac1{16}$ give distinct characters. This gives the area constant $\pi/256$ ([proof steps](astra_w12_pair3_unconditional_lean.md#L19-L21)). The two-sided comparison with a capacitary or $\psi$-metric, which is `DiscIsPsi`, stays open. |
| Q8 | P07 | The stable $\psi$-inequality is `PROVED` (*theorem* *(private archive)*) | **`QUALIFIED`** | The statement passes every test made here (N3). The proof cites the relative Milnor–Wood inequality and the identification of the boundary lift on the stable model, and neither was re-proved. |
| Q9 | P08 | Langer's Theorem 0.1 with Proposition 9.3.1 is the source (*verdict* *(private archive)*) | **`QUALIFIED`** | The derivation from a surface inequality $(K_X+D)^2\le3e_{\rm orb}$ with local term $u^2/b$ is verified. The theorem and proposition numbers of the four publications were not checked. The Wave 11 synthesis cites Theorem 0.1 of the same paper. |
| Q10 | P08 | Provenance (*line* *(private archive)*) | **note** | The response cites `W10-05-report.md`, the deliverable of an earlier chat, which was not attached to this prompt. Its integer-cover item is therefore not independent. The item is in any case a prompt control and Lean-certified (B259). |

---

## 4. The seven rows against Modules #87 and #88

P02 was collected 1 h 46 min before Module #87 was committed and had sight of neither module. Its classification and constant agree with both.

| Archive line | P02 | Lean at the pin |
|---|---|---|
| [593](../../statements_only/statements_only/SharpMordellConjecture.lean#L593-L593) `DivisorFormsAt 0`, `nestedBound 24` | `PROVED` through `DiscMordell (ack 19)` or `LineHeightWith`. The route from `SharpMordellDisc (nestedBound 24)` and `Least` alone is not justified. | Pair 1, conditional on a line chart. The native route carries the intercept $[F:\mathbb Q]\,G(s)$. Lean proves $s\cdot\operatorname{ack}(19,s+5)\le\operatorname{nestedBound}(24,s)$, which absorbs it. |
| [594](../../statements_only/statements_only/SharpMordellConjecture.lean#L594-L594) `DivisorFormsAt g`, `nestedBound 23` | `PROVED`, cost $c\,[F:\mathbb Q]$ | Pair 2, conditional on `HasReductionChart`. |
| [670](../../statements_only/statements_only/SharpMordellConjecture.lean#L670-L670) `HeightWith` | `PROVED`, cost $c\,[F:\mathbb Q]$ | **Pair 3, unconditional** (#87), bound $m[E:F](h+c\,[F:\mathbb Q])$. |
| [671](../../statements_only/statements_only/SharpMordellConjecture.lean#L671-L671) `PoleHeightAt` | `PROVED`, cost $c\,[F:\mathbb Q]$ | **Pair 4, unconditional** (#88), same bound. |
| [674](../../statements_only/statements_only/SharpMordellConjecture.lean#L674-L674) `CanonicalHeightWith` | `PROVED`, cost $c\,[F:\mathbb Q]$ | Pair 5, conditional on `HasDivisorChart`. `DivisorFormsAt → CanonicalHeightWith` is unconditional. |
| [677](../../statements_only/statements_only/SharpMordellConjecture.lean#L677-L677) `DivisorFormsAt 0`, `ack 16` | `PROVED`, no loss, gain $-\tfrac12[F:\mathbb Q]\log\pi$ | Pair 6, conditional on `HasLineChart`. The diameter bound on the explicit line is unconditional. |
| [678](../../statements_only/statements_only/SharpMordellConjecture.lean#L678-L678) `DivisorFormsAt g`, `ack 19` | `PROVED`, cost $c\,[F:\mathbb Q]$ | Pair 7, conditional on `HasDivisorChart`. |

Here $c=\tfrac12\log(256/\pi)$ and $2.20022377931507<c<2.20022377931509<4$. Three points of agreement are exact. The constant and the form of the bound coincide. The area factor $\pi/256$ is the same radius-$\tfrac1{16}$ disc. The normalisation of row 593 is the same finding: `DiscLe` is normalised by $[E:\mathbb Q]$ and the target by $[E:F]$, so the intercept is multiplied by $[F:\mathbb Q]\le s$. The verifier confirms the bookkeeping on 200 exact instances and the absorption on computable Ackermann instances. Wiki block B260 still describes line 593 through `SharpMordellDisc` and `Least` only, and the pending inbox entry for Module #88 qualifies it in the same way. P02's remaining `OPEN` item, that `SharpMordellDisc` with `Least` does not yield `DiscMordell` at the same constant, matches the "unrestricted native implication remains open" of Module #88. *P02 normalisation* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L566-L592) · [Lean report](astra_w12_remaining_disc_to_forms_lean.md#L32-L36)

---

## 5. Per-probe audit

"Control" means that the item is in the prompt or already recorded in the repository.

### 5.1 `W12-P01`

| Claim | Verdict | Evidence |
|---|---|---|
| Custody, four marks, discriminants $2^9$, $-11^5$, $2^{12}\cdot277$ and $-2^{12}$, bad sets, conductors | **`VERIFIED`**, exact, control | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L375-L405) |
| Node of `277.a` at $(22,101)$: tangent cone $120X^2+112XY+Y^2$, discriminant 153 a non-residue, so nonsplit of thickness one | **`VERIFIED`**, exact, control (B185) | Same check |
| Expansions at the marks; the quartic tangent is a hyperflex with gaps $1,2,5$ | **`VERIFIED`**, exact | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L406-L439) |
| Four finite-place logarithmic witnesses and four unit-mass sections | **`VERIFIED`** (N6) | *Response* *(private archive)* |
| Old $\langle2,5\rangle$ lattice of `277.a` is not the lattice at $(0,0)$; exact radius there `OPEN` | **agreed** | [Module #81](../wave-11/astra_w11_genus2_277a_formsle_and_mass.md#L3-L3) has the finite coefficients and upper bounds at that point, not the least height. *Response* *(private archive)* |
| Both conjuncts of `SplittingProperties` | **`VERIFIED`**, derived, control | Wave 11 has the same argument. Module #88 proves the degree half for every supplied split. The existence half is not formalised. *Response* *(private archive)* · [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean#L578-L580) |
| `PsiFibre` from the constant three-punctured line, $k=1$, $c=0$, $h$ the minimum of six cross-ratio heights | **`VERIFIED`**, derived, control | Every clause of `IsPsiHeight 0 4` was checked against the definitions by hand. Not formalised. *Response* *(private archive)* · [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L628) · [Six maps](../checks/fable_audit_w12_p01_p08_check.py#L469-L483) |
| `DiscMordell G` gives abc with $c\le e^{G(s)}\operatorname{rad}^{1+1/(s+1)}$, $s\ge3$ | **`VERIFIED`**, control (Wave 11, Module #82 consumer) | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L485-L489) |
| `IsLogForm → IsDivisorialForm` | **`VERIFIED`**, derived, control | Re-derived here, including the zero form and $m=0$. It is `LogFormsAreDivisorial`, proved in Lean by Module #82. *Response* *(private archive)* |
| Bombieri's divisorial predicate is not literally the curve predicate `IsLogarithmic` | **`VERIFIED`** | Constants are units in the first and the valuation is vertical in the second. *Response* *(private archive)* |

### 5.2 `W12-P02`

| Claim | Verdict | Evidence |
|---|---|---|
| One-sheet estimate, area factor $\pi/256$, $c=\tfrac12\log(256/\pi)<4$ | **`VERIFIED`**, exact bounds, control (B260); Lean #87 | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L535-L551) |
| Marked and divisor cases: the injected disc misses the marks; compositum $L=KE$ | **`VERIFIED`**, derived; Lean #88 for row 671 | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L553-L564) |
| Genus zero: raw `IsDisc` window is $\{0\}$; $n=2$ is empty; gain $-\tfrac12[F:\mathbb Q]\log\pi$ | **`VERIFIED`** | On the three-point pair the exact extremal value is at most $(\pi/\mathcal A_3)^{3/2}=0.0464\ldots$ of P02's estimate, so the estimate holds and $\mathcal A_3$ is the sharp constant of that shape. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L594-L643) |
| $1/(\varpi-X)$ has bounded Gauss norm and unbounded constant coefficient | **`VERIFIED`**, control | *Response* *(private archive)* |
| Normalisation of row 593 and the Ackermann absorption | **`VERIFIED`**; Lean #88 | Section 4 |
| Seven-row classification | **`VERIFIED`**; **`QUALIFIED`** for five rows (Q2) | Section 4 |

### 5.3 `W12-P03`

| Claim | Verdict | Evidence |
|---|---|---|
| On a normal, proper, flat, geometrically reduced nodal model the valuative predicate is $H^0(\mathcal X,\omega^{\otimes m})$ | **`VERIFIED`**, derived | The reduction to valuations of the function field and both inclusions were read step by step. Not formalised. *Response* *(private archive)* |
| $y^2=x^3-2x$ at 2: threshold $\lceil5m/4\rceil$, strictly inside the descended lattice $\lceil3m/4\rceil$ | **`VERIFIED`**, exact, control (B257, Module #77) | Re-proved with other witnesses. The supremum $\tfrac54$ is attained at one valuation type, and it would be $\tfrac74$ without the witness $x^2+2$. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L818-L890) |
| Good models with $\lambda=\tfrac34,\tfrac12,\tfrac14$ | **`VERIFIED`**, exact | [Check](../checks/fable_audit_w12_p01_p08_check.py#L892-L930) |
| Base thresholds of $y^2=x^3-x$ at 2 and $y^2=x^3+1$ at 3 `OPEN` | **closed** (Q3, N1) | — |
| Type $I_0^*$ and type II break the extension to all minimal regular models; seven tame Kodaira rows | **`VERIFIED`**, exact arithmetic | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L973-L982) |
| Equality with the descended semistable lattice for general additive fibres `OPEN` | **agreed**; narrowed by N1 | Equality holds in the three tame cases computed and fails in the two wild ones. |

### 5.4 `W12-P05`

| Claim | Verdict | Evidence |
|---|---|---|
| Dimension table; $\mathcal A_3=\pi\Gamma(\tfrac13)^3/\Gamma(\tfrac23)^3=24.3258847921\ldots$; $H_3(\tfrac38)=0.00018024\ldots$ | **`VERIFIED`**, control (B261) | Three derivations and a planar quadrature agree. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1126-L1150) |
| All-$m$ forms give abc at slope $1+\varepsilon$; fixed $m=3$ does not | **`VERIFIED`**, control (B261) | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1151-L1173) |
| Rational abc gives the rational triple forms bound with loss $\log(2/\sqrt\pi)$ | **`VERIFIED`** | The implication is in Wave 11. The explicit loss is new and the exact $H_3$ respects it. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1174-L1181) |
| Four and five punctures: radii, closed forms, degeneration, coefficients 2 and 3 for sums of cross-ratios | **`VERIFIED`** (N4) | *Response* *(private archive)* |
| Table 8.4 of minima | **`VERIFIED`**, numerical | Independent multi-start minima agree with all five entries to $10^{-6}$ relative. For $n=4$ the two centres are related by $t\mapsto(1+t)/(1-t)$, so the minima have exact ratio 4, and the audit values satisfy this to $3\cdot10^{-8}$. The $m=2$ entry has a convexity bracket of width $3.5\cdot10^{-8}$. No enclosure for the three-dimensional and five-dimensional cases. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1225-L1273) |
| `DiscMordell G` gives abc with $K=e^{G(s)}$; literal tower `OPEN` | **`VERIFIED`**; the open item is resolved negatively (Q4) | *Response* *(private archive)* |
| Uniform $S$-unit bound is equivalent to abc; rank-two reduction of `EffectiveSubspace` with $C_1=2^{2^{14}\cdot96^{76}}$ | **`VERIFIED`**, control | The exponent is in the forensics catalog. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1284-L1300) |

### 5.5 `W12-P07`

| Claim | Verdict | Evidence |
|---|---|---|
| $\deg P^*\omega_{X/B}=-P^2$; $C\times C$: diagonal $2h-2$, constant section $0$ | **`VERIFIED`**, exact | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1430-L1432) |
| Stable $\psi$-inequality with right side $\max(0,2q-2+\lvert S\rvert)$ | **`QUALIFIED`** (Q8); control in shape | The sign correction for $2q-2+\lvert S\rvert<0$ is right. |
| Collision formula and the equality family | **`VERIFIED`**, derived (N3) | — |
| Multisections: $\deg(K_{\widetilde M}+S_0')=d\deg(K_B+S_0)+\deg R_{\rm good}$ | **`VERIFIED`**, derived | Riemann–Hurwitz and the fibre count over $S_0$. *Response* *(private archive)* |
| Weighted surface inequality (7.1) and its minimum `rho` | **`VERIFIED`**, exact, control (B259) | Square, orbifold Euler number and minimiser recomputed. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1320-L1327) |
| Admissibility: automatic for $q\ge1$; $\sum(1-u_i)\ge2$ suffices for $q=0$; independent minima inadmissible on the $(2,5)$ pencil | **`VERIFIED`**; the optimum is **`QUALIFIED`** (Q5, N2) | — |
| Pencils with $g=2,3$: $N=20,28$, $\omega^2=4,8$, bounds $88/3$, $200/3$, $\delta$-bounds $180$, $440/3$, $364$, $700/3$; marked slacks | **`VERIFIED`**, exact | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1329-L1364) |
| Ramified double cover: thickness two, $\delta'=2N$, $\sum s_i=2N-3$, bounds $176/3$, $401/3$, $880/3$, $2807/6$ | **`VERIFIED`**, exact | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1366-L1383) |
| $\delta\le\tfrac{2g+1}{g-1}\omega^2$; $\lambda_2-\lambda_1=\omega^2$; scale shift $-[F:\mathbb Q]\tfrac{5g-6}2\log a$ | **`VERIFIED`**, exact, control (B184) | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1420-L1435) |
| Arithmetic transfer of both roots, and the explicit towers | **agreed** `OPEN` | *Response* *(private archive)* |

### 5.6 `W12-P08`

| Claim | Verdict | Evidence |
|---|---|---|
| Transcription of `nu`, `rho`, `tau`, $\delta$, $\kappa$ and the four bounds, with the place of $\varepsilon$ in each | **`VERIFIED`** against the archive | *Response* *(private archive)* · [Archive](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L288) |
| At $m=1$ `wedgeNorm` is the $L^2$ Gram determinant; at $m=2$ it is an $L^1$ infimum | **`VERIFIED`**, derived, control | Hadamard, with equality after a determinant-one diagonalisation. Already used in the Wave 10 audit of $\kappa$. |
| $xy=t^b$ is $\mathbb A^2/\mu_b$; local term $u^2/b$; $J=(2g-2)(1-u)+3su^2$; minimum `rho`, $C^1$ and concave | **`VERIFIED`**, exact, control (B259) | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1445-L1458) |
| Integer covers: gap $3s(1/e-\tfrac{g-1}{3s})^2$; $\tfrac43<\tfrac{11}8$ at $(g,s)=(2,\tfrac12)$ | **`VERIFIED`**, exact, control (B259, Module #77) | *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1459-L1475) |
| Which of the four publications supplies which piece | **`QUALIFIED`** (Q9) | The stringy value $b$ against $1/b$ is exact (N5). |
| The stable model minimises $\sum1/b$: a chain with $\sum m_j=M$ has $\sum1/m_j\ge r^2/M$ | **`VERIFIED`**, exact, control | Recorded in the Wave 10 audit. [Check](../checks/fable_audit_w12_p01_p08_check.py#L1488-L1493) |
| $\tau_\ell\le\min(2g-2,3\nu_\ell)$; the third and fourth bounds imply the first and second | **`VERIFIED`**, exact, control (B184, Lean) | At the same $\varepsilon\ge0$ and $A$, on 600 instances with two negative controls. *Response* *(private archive)* · [Check](../checks/fable_audit_w12_p01_p08_check.py#L1494-L1527) |
| Thick node contributes $b\log N\mathfrak p$ to $\delta$; discriminant transfer term $\tfrac1{[E:F]}\log N\mathfrak D_{E/F}$ | **`VERIFIED`**, standard | *Response* *(private archive)* |
| The germ $xy=\pi^b$ with section $x=1$ separates the marked cotangent data from $\delta$, $\tau$ and $\kappa$ | **`VERIFIED`**, derived | The section lies in the smooth locus for every $b$. *Response* *(private archive)* |
| No unconditional arithmetic theorem yields the four bounds in the archive's metrics | **agreed** `OPEN` | The first unmatched term is the $m=2$ $L^1$ determinant norm. *Response* *(private archive)* |

---

## 6. Verifier execution and receipts

```sh
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p01_p08_check.py
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w12_p01_p08_check.py --selftest
```

| Item | Value |
|---|---|
| Interpreter and libraries | Python 3.14.6, SymPy 1.14.0, mpmath 1.3.0, ground types `python` |
| Result line | `PASS`, `stage=all`, `runtime=3.11s`, `maxRSS=81.9MB`, wall `3.40 s`, exit `0` |
| Result digest | `42e4d2da383d7270e72a2f6a13cdbbeaa49da5362630acb1b93d74edcb92654f` |
| Stage times | custody `0.001`, p01 `0.030`, p02 `0.065`, p03 `0.233`, p05 `2.566`, p07 `0.131`, p08 `0.081` s |
| Earlier run in this audit | `runtime=6.00s`, wall `6.38 s`, same result digest |
| `--selftest` | `CHECKPOINT_RESUME_ROUNDTRIP_OK`, `MUTATIONS_DETECTED 14/14`, wall `4.07 s`, exit `0` |
| Custody stage | six response digests and six prompt digests match; 44 literal anchors in the responses; 30 literal archive fragments at their stated lines |

The verifier is staged, with `--stage`, `--checkpoint` and `--resume`, and each stage runs under an alarm of 15 seconds by default. It was written before this report and was not changed. [Custody table](../checks/fable_audit_w12_p01_p08_check.py#L202-L215) · [Anchors](../checks/fable_audit_w12_p01_p08_check.py#L217-L227) · [Mutations](../checks/fable_audit_w12_p01_p08_check.py#L1535-L1550)

---

## 7. Limits

1. No publication was consulted. The theorem numbers and hypotheses that the responses attribute to the log-orbifold surface inequality, to the quotient-singularity and uniformisation papers, to the capacitary adjunction, to the arithmetic Noether formula, to the slope inequality and to the relative Milnor–Wood inequality are recorded as the responses' attributions.
2. These paper arguments were checked by hand and are not formalised: the `PsiFibre` witness and `SplittingProperties` (P01), the five chart-dependent rows (P02), the nodal comparison (P03), the collision formula, the multisection identity and the Mason–Stothers test (P07), and the general-$i$ step of N1. The verifier has the identities and the cases $i<400$.
3. The table of minima in P05 and the period values are numerical. Only the $m=2$ entry has a bracket. The mass bounds of P01 evaluate an explicit analytic bound in `mpmath`; the first also has a rational certificate.
4. The upper bounds of N1 and of the two $\mathbb Q_5$ controls use two witnesses and a piecewise-linear case analysis that is valid in any ordered value group. The lower bounds use one explicit valuation each.
5. N2 concerns boundaries supported on fibres. Other boundaries were not examined.
6. The function-field statements of P07 and P08 are models. Nothing here bears on the truth of `BoundsWith` or of the height statements over number fields.
7. The pencils are generic. Transversality, one node per singular fibre and the absence of reducible members were taken from P07's dimension count and not recomputed on an explicit pencil.
