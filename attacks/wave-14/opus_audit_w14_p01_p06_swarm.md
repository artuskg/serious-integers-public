# Independent Cross-Family Audit: Wave 14 `5.6 Pro` Swarm Batch A (`W14-P01`–`W14-P06`)

**Auditor:** Opus 5.5, independent cross-family mathematical, specification and computational auditor (`opus-w14-swarm-a`).
**Audit pin:** `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. At the last check HEAD was `9870f9a`, twelve commits later. Among the files this audit cites, those commits add one file, `attacks/wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md`, and edit `wiki/pages/10-verified-building-blocks.md`; the edits leave its B180 section unchanged. No input of the audit changed. The verifier binds by SHA-256 the seven archive files, the six prompts, the manifest and the eight pinned controls. All of them are byte-identical at the pin and in the working tree. The six responses are untracked files, bound in section 6.
**Verifier:** [opus_audit_w14_p01_p06_check.py](../checks/opus_audit_w14_p01_p06_check.py)
- SHA-256 `11a91daedbbe36e9b2105573797f68e503aabffd99656075a43340421a7a79e7`.
- `111,780` B and `2,097` lines.
- `176` `require` call sites, and no `assert`.
- The default run covers eight stages and `669` checks in **`2.83 s`**.
- `--selftest` covers checkpoint and resume, plus `27` mutation controls, in **`3.02 s`**.

**Rule:** each main claim is graded `VERIFIED`, `QUALIFIED`, `REFUTED` or `OPEN`. The grade rests on the literal declarations in `statements_only/statements_only/*.lean` and on independent recomputation. The scripts attached to the responses were not collected and were not run.

Evidence classes:
- **exact:** integer, rational or polynomial arithmetic in the verifier.
- **numerical:** `mpmath` or a deterministic quadrature, checked for convergence but without an interval enclosure.
- **derived:** a paper argument checked by hand.
- **external:** depends on a published theorem or catalogue that was not rechecked here.

---

## 1. Master verdict table

| Probe | Response (bytes, SHA-256) | Verdict | Result |
|---|---|---|---|
| ***W14-P01* *(private archive)*** genus-3 `BMY` stable model and pointed forms | `22,256` B `faf335b0ffd2cb3199b9affdf30eda203b6205a4b77e78b3efd4eb15e7c8ce1f` | **`VERIFIED`**; five items **`QUALIFIED`** | All exact model data reproduce: $y^2+y=x^7-x$ has one thickness-1 node at each of 19, 223 and 44909. The two-sided bound $-124.06<\kappa<43.44$ and both `FormsLe` constants check out. The resultant identity has a sign slip that the bound does not use. The Monte Carlo Gram medians are accurate to about $3\times10^{-3}$, not to the eight digits printed. |
| ***W14-P02* *(private archive)*** `TopFormModel` multipliers and abelian periods | `27,396` B `330ecc31ce2baf2aa44b313b79ce594933bd60e3131e0991cfbfb38213dd6d16` | **`VERIFIED`**; two items **`QUALIFIED`** | Periods, covolumes and heights match to 28–33 digits by two independent routes, and all five of the response's own `REFUTED` items stand. P02 leaves $\det G$ for $J$ `OPEN`; the pinned W11 Gram matrix gives $52.30461$ numerically. |
| ***W14-P03* *(private archive)*** familywise `DiscIsPsi` slopes at nodes | `22,761` B `ea63118e5fb6f843e497921957b4191fa6044b9f4b863157c4157fed3661cddf` | **`VERIFIED`** for the fixed families; three items **`QUALIFIED`** | Plumbing exponents $(4,2,2,4)$, the two $x$- and $u$-series, the genus-two collision and the range table all reproduce. The archive-wide conjuncts stay `OPEN`, as P03 says. |
| ***W14-P04* *(private archive)*** single denominator for `IsLogForm` and node necks | `28,167` B `356e5fd8d0bd35840c5efcb2d6d580bebb05ca50269690c40902ad7c4e4ed4bf` | **`VERIFIED`**; Part 1 is **not new** | Part 1 is Module #88, already proved in Lean and passed at Gate B #29. The log-surface counterexample, the neck masses and the residue cancellation are exact. The global BMY consequence stays `OPEN`. |
| ***W14-P05* *(private archive)*** `ArtinHolomorphy`: $S_4$ control and two $A_5$ fields | `21,561` B `10d39c318d87960a30faf91dd88f749c1ed9b9cb1e7a2e181dcd93289c0ed35d` | **`VERIFIED`**; catalogue minimality **`QUALIFIED`** | Every cycle type and every oriented $5A/5B$ label through 101 reproduces, along with both mod-25 Frobenius lifts, $d_K=1762^2$ and the $S_4$ table. The Stepanov separator and entire continuation stay `OPEN`. |
| ***W14-P06* *(private archive)*** `DedekindConjecture` compositum characters and counterfeit zeros | `27,872` B `055e8d99e6e282c1c0fb139f6eca8a8c1c0473767ceea88c8aaaef64e4e1e738` | **`VERIFIED`**; $A_5$ entireness **`QUALIFIED`** (external) | $\Theta=\chi_{60}+\chi_{120}$, $V_++2V_-$ and $3+3'+5$ reproduce, as do all displayed Euler factors, including $P_{\Theta,2}=1+T+T^2$ and $P_{\Theta,17}=(1+T)^2(1-T)$. Universal `Quotient` and `Compositum` stay `OPEN`. |

**No main claim of the six responses is refuted.** Every `REFUTED` verdict that a response gives about a candidate statement or a naive step was rechecked and stands. Every `OPEN` verdict was confirmed as open and not as false. The archive conjuncts are untouched: `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi`, `Least`, global `BoundsWith`, `ArtinConjecture`, `Quotient` and `Compositum`.

---

## 2. Harvest: what is new and verified

Each item was compared with four sources:
- the prompt;
- the manifest;
- the pinned tree outside `attacks/wave-14/`, searched with `git grep` at the pin;
- the post-pin commits, which are the Batch B audit, the P07/P08 holdouts, the Wiki v16 pass and the Wave 15 manifests.

None of these covers P01–P06. The prompts already supply the curve and the odd bad primes for P01, and the three fields together with $18496$, $3104644$ and index $6$ for P05. Those are therefore not new.

**N1 · A complete genus-3 `GlobalModel` and `BoundsWith` instance for $y^2+y=x^7-x$.** **exact** and **numerical**.
- **Discriminant.** $\operatorname{disc}(4x^7-4x+1)=779384557568=2^{12}\cdot19\cdot223\cdot44909$.
- **The three nodes.** For $p\in\{19,223,44909\}$ the root $a=7/24\bmod p$ is the unique double root. Its Hensel lifts $\alpha=218,\,10472,\,1831098983$ have $F(\alpha)/p\equiv15,62,39841\not\equiv0$, so each fibre has exactly one node of thickness 1. The tangent constants are $c=84a^5\equiv14,73,32119$. The node is nonsplit at 19 and 44909 and split at 223, where $96^2\equiv73$. *Bad-fibre table* *(private archive)*
- **Inequalities.** With $\nu_p=1$, $\tau_p=\rho(3,1)=8/3$ and $\delta=\log190279433$, the four right-hand sides are $6\delta,15\delta,\tfrac{11}3\delta,\tfrac{31}3\delta$. *Section 5* *(private archive)*
- **Audit strengthening, exact.** With $A=0$, both $\kappa$-inequalities hold for **every** $\varepsilon\ge0$, not only for $\varepsilon=1$. As $\varepsilon\to0$ the two coefficients tend to $3$ and $8/3$, and $43.437<\tfrac83\delta=50.84$. Also $\rho(3,s)$ increases on $s\ge1$, so the `sInf` in `tau` is attained at $s=1$.
- **Novelty.** None of $779384557568$, $190279433$ or the equation $y^2+y=x^7-x$ occurs in the pinned tree outside Wave 14.

**N2 · Deterministic metrics for P01 that replace the Monte Carlo medians.** **numerical**. The quadrature is a smooth partition of unity of $\mathbf C$, with polar charts at the seven branch points and Gauss–Legendre rules. Coarse and fine grids agree to $10^{-6}$.
- **Gram matrix.** The diagonal is $G_{00}=7.835604$, $G_{11}=4.666805$ and $G_{22}=7.959893$.
- **Derived quantities.** $w_1=\sqrt{\det G}=16.885391$ and $h_1^*=\tfrac12\log(2(G^{-1})_{00})=-0.673662$. The identity-frame degree-two product is $73106.9$.
- **Agreement with the response.** All three values fall inside the response's twelve-scramble ranges. Its printed medians differ by up to $2.58\times10^{-3}$, and all three diagonal entries are low, as expected for medians of a heavy-tailed estimator. *Calibration* *(private archive)*
- **Independent lower bound.** Apply the mean-value inequality on the six disjoint, branch-free discs of the certificate and take the Loewner order. This gives $w_1\ge\sqrt{\det M^*M}=0.12969$, which implies the response's lower bound $0.002680$ with a margin of $48\times$. The disc margins are positive, and the root separation is $0.700339>0.7$.

**N3 · Top-form heights of $11a1$ and a Lang–Silverman witness on $E_0$.** **numerical** and **exact**.
- **$E_{11}$ periods and height.** For $E_{11}:y^2+y=x^3-x^2-10x-20$, $e$, $\Omega_1$, $\operatorname{Im}\Omega_2$, $t$ and $A_{11}=1.85154362345595931770800671182524888$ all agree to 33 digits. They were computed twice, by substituted real integrals and by `ellipk`. The height $h=-\tfrac12\log A_{11}=-0.308009841118403064689014261459$ agrees to 28 digits with the $\Delta(\tau)$ route, and $j=496^3/(-11^5)$. The finite correction is zero, so the period alone gives the stable height.
- **Reduction at 11.** $(2y+1)^2\equiv4(x-5)^2(x-2)$ with a split node at $(5,5)$. *E11* *(private archive)*
- **The point $P=(-1,1)$.** $2P=(9/4,-21/8)$ and $4P=(12769/7056,900271/592704)$.
- **Doubling bounds.** For $x\mapsto(X^2+2Z^2)^2/4XZ(X^2-2Z^2)$, both resultants are powers of 2 times $Z^{16}$ or $X^{16}$. A brute-force check over $|X|,Z\le40$ gives $\gcd\mid4$ and $M^4\le\max\le12M^4$.
- **Canonical height.** $\hat h(P)\in[0.84306351722356727477,\ 0.96403854881443886631]$, and $(3/2)\,h_x(2^8P)/4^8=0.913056$ lies inside. *Witness* *(private archive)*
- **Novelty.** The multiples of $P$ are pinned in a Wave 7 prompt ([line 22](../wave-07/web_ui_prompts/prompt_w7_04_6pro_genus1_isdisc_wieferich_and_cm_lift.md#L22)). The height interval and the $E_{11}$ height are not pinned.

**N4 · $\det G$ for the genus-two Jacobian $J$ of `277.a`.** **numerical**.
- **The formula.** P02 proves $\operatorname{archSqNorm}(J)=M_0M_2-|M_1|^2$ and leaves the value `OPEN` (*formula* *(private archive)*).
- **The quadrature.** The audit's plane quadrature reproduces the pinned W11 N3 Gram matrix $(7.0814226324,-1.9672169472,7.9326642303)$ to $5\times10^{-8}$; two grids agree to $2\times10^{-7}$ ([pinned Gram](../wave-11/fable_audit_w11_p01_p06_swarm.md#L41)).
- **Result.** $\det G=52.30461$ and $-\tfrac12\log\det G=-1.97854$. This is a consequence of pinned data, not a certified enclosure.

**N5 · Plumbing exponents, slopes and the collision in P03.** **exact**.
- **Critical values.** The critical value of $x(x-1)(x-\lambda)$ near $\lambda=0$ is $\lambda^2/4+O(\lambda^3)$, and near $\lambda=1$ it is $-\varepsilon^2/4$. In the chart $Y^2=X(X-v^2)(X-1)$ it is $q_\infty=v^4/4\,(1+O(v^2))$. The $s$-adic orders give $e_0=4$, $e_{\pm1}=2$ and $e_\infty=4$.
- **Elliptic $x$-series.** $x=z^{-2}+(1+\lambda)-\lambda z^2+\lambda(1+\lambda)z^4-\lambda(\lambda^2+3\lambda+1)z^6$.
- **Genus two.** The discriminant of $x^5+tx+1$ is $256t^5+3125$, and $256s^{40}+3125$ is squarefree. At $r^5=\tfrac14$, $t_*=-5r^4$, the shift $\xi=\eta-\tau/(20r^3)$ removes the mixed term, and $q$ has linear coefficient $r$ in $t-t_*$. The series $u=1-tz^8-z^{10}+O(z^{16})$ yields the $x^2$ and $x^3$ corrections $-2tz^4$ and $-3tz^2$. *Collision* *(private archive)*
- **Novelty.** None of these occurs in the pinned tree.

**N6 · Oriented $A_5$ Euler data for two fields through 101.** **exact**.
- **$f_M$.** The five-cycle primes are $\{3,5,7,13,19,23,29,53,83,97\}$, and $5A_M=\{3,13,19,29,53,83\}$. These labels come from the signed Vandermonde $V_p=\prod_{k<j}(x^{p^j}-x^{p^k})\bmod(p,f_M)$ compared with $136\bmod p$.
- **$f_R$.** The five-cycle primes number 14, and $5A_R=\{5,11,23,41,53,59,97\}$.
- **2A and 3A.** The lists reproduce. The 2A list for $f_R$ includes $3^\dagger$, found through $\gamma'=\beta+a^2$, whose pattern modulo 3 is $(1,2,2)$.
- **Frobenius lifts modulo 25.** $w_M$ and $w_R$ are roots of $f$ modulo 25 that reduce to $x^5$. Each has an orbit of exact order 5. Since $V_5\equiv14\equiv-136$, $p=5$ is 5B for $f_M$; since $V_5\equiv22\equiv10572$, it is 5A for $f_R$. *Tables* *(private archive)*
- **Discriminant of $K_R$.** $\beta=(a^4-3a^3-2a^2+a-3)/6$ has minimal polynomial $y^5-11y^4-46y^3-24y^2+45y+27$. Dedekind's criterion holds at 881 for $f_R$ and at 2 for $\gamma=a^2-2a-3\beta$, while $3\nmid3104644$. Together these give $d_K=1762^2$.

**N7 · Compositum characters with ramified factors.** **exact** and **derived**.
- **General proof.** $V^H+V^J\subseteq V^{H\cap J}$ and $V^H\cap V^J=V^{\langle H,J\rangle}$, so $\Theta=\pi_{H\cap J}+\pi_{\langle H,J\rangle}-\pi_H-\pi_J$ is effective with no trivial constituent.
- **$S_3\times C_2$.** Built explicitly, the group gives $\Theta=V_++2V_-$ with monomial induction. Its five good Euler rows and the ramified $P_5=1-T^2$ reproduce.
- **$A_5$.** For $A_5$ with $H\cap J=C_3$, $\Theta=3+3'+5$. At 2, inertia $V_4$ with a 3-cycle Frobenius gives $P_{\Theta,2}=1+T+T^2$. The case $D=I=V_4$ is excluded because a totally ramified biquadratic over $\mathbf Q_2$ has $v_2(d)\ge8>6$, a minimum found by enumerating $\mathbf Q_2^\times/\mathbf Q_2^{\times2}\cong\mathbf F_2^3$. At 17, $P_{\Theta,17}=(1+T)^2(1-T)$. *A5 section* *(private archive)*

Not new: P04 Part 1 is Module #88 (section 5). The virtual multiplicities $(2+8m,-8m)$ in P05 are the pinned Wave 10 B180 control ([W10 audit](../wave-10/fable_audit_w10_05_06.md#L63)). P06's reciprocal counterfeit $R_m=(1+T^m)/(1-T^m)$ uses the same mechanism as the pinned counterfeit family B180 ([wiki](../../wiki/pages/10-verified-building-blocks.md#b180-counterfeits-at-every-fixed-11-adic-precision)). Its exact Euler-jet arithmetic is still reproduced: the trace change is $-2m$, the jets are preserved, and when $3\nmid m$ there is no cancellation against $\Phi_3\Phi_6$.

---

## 3. Qualifications and disagreements

| # | Probe | Item | Grade | Finding |
|---|---|---|---|---|
| Q1 | P01 | $\prod_jF(\tfrac35\zeta_5^j)=\mathcal R((3/5)^5)$ (*L512-L517* *(private archive)*) | `QUALIFIED` | The identity has the wrong sign. The resultant is $\operatorname{Res}_\zeta(\zeta^5-1,4s^7\zeta^2-4s\zeta+1)=-\mathcal R(s^5)$, and the product equals $-71.03701106$. $L_2$ uses $\lvert\prod F\rvert=\mathcal R=71.037>0$, so $L_2=1.539650108521462\times10^{-6}$ is unaffected. |
| Q2 | P01 | $G_{\rm num}$ printed to 8 decimals (*L570-L576* *(private archive)*) | `QUALIFIED` | These are Monte Carlo medians with error up to $2.6\times10^{-3}$, and the diagonal is biased low (N2). Every derived value still lies inside the response's own ranges. |
| Q3 | P01 | $w_1\ge0.002680028320221774$ (*L536* *(private archive)*) | `QUALIFIED` | The printed derivation is compressed. The audit's six-disc bound $0.12969$ implies it, so $\kappa>-124.0556$ stands. |
| Q4 | P01 | `IsStable`/`GlobalModel`, and $\nu_p=1$, $\tau_p=8/3$ | `QUALIFIED` | These are correct under the stable-model dictionary: Deligne–Mumford stability with ample $\omega$, and the reading of the skeleton for `nu` and the `sInf` in `tau`. They are derived, not formalized. $A=0$ is the in-scope choice. |
| Q5 | P02 | `finLogNorm` at 2 equals $\tfrac34\log2$ | `QUALIFIED` | This is the stable value, the infimum over extensions in [`finLogNorm`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75). On the base model the term is $\tfrac54\log2$. The response's refutation of the one-DVR shortcut is correct. |
| Q6 | P02 | Model clause of `Below` | `QUALIFIED` | The vacuity argument is one line. The height bound itself is exact (N3). |
| Q7 | P03 | Midpoint expansion of $g(\lambda/2+\xi)$ | `QUALIFIED` | The printed expansion omits $-\tfrac{\lambda^2}4\xi$. The critical value $\lambda^2/4$ is unaffected. |
| Q8 | P03 | The map named $\tau_T$ | `QUALIFIED` | $(x,y)\mapsto(\lambda/x,\lambda y/x^2)$ is $T-P$, and $P+T=(\lambda/x,-\lambda y/x^2)$. The étale extension argument is unaffected. |
| Q9 | P03 | $C_{\rm up}$, $C_{\rm low}$ | `QUALIFIED` | The uniform constants are sketched, not made explicit. The slopes $\tfrac12h(\lambda)$ and $\tfrac18h(t)$ are verified. |
| Q10 | P05 | Catalogue minimality of both $A_5$ fields | `QUALIFIED` (**external**) | This depends on published completeness statements that were not rechecked offline. |
| Q11 | P06 | Entireness for the specified $A_5$ field | `QUALIFIED` (**external**) | The argument is correct given odd two-dimensional modularity (Khare–Wintenberger, Kisin, with Tate lifting) and the $\operatorname{Sym}^2$/$\operatorname{Sym}^4$ functoriality of Gelbart–Jacquet and Kim–Shahidi. None of it is machine-checked. |

---

## 4. Claim tables by probe

**W14-P01** (*verdict* *(private archive)*). Archive: [`IsStable`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L158) · [`nu`/`rho`/`tau`/`nodeSum`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L251) · [`BoundsWith`/`GlobalModel`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L300) · [`IsIntegralForm`/`HasUnitMass`/`FormsLe`](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L99).

| Claim | Grade | Evidence |
|---|---|---|
| The charts glue and the fibre at 2 is smooth. At infinity $v^2+u^4v-u+u^7$, $\delta_\infty=1-4u^3v-7u^6$, $G_u(0,0)=-1$ | `VERIFIED` | exact |
| The only singular fibres are at 19, 223 and 44909, each with one thickness-1 node (N1) | `VERIFIED` | exact |
| Genus 3, stable, `GlobalModel` | `QUALIFIED` (Q4) | derived |
| Lattice ranks $3$ and $6=(2m-1)(g-1)$ with wedge index 1. The finite part uses the pinned W12 dictionary for `IsIntegralForm` ([L119](../wave-12/fable_audit_w12_p01_p08_swarm.md#L119)) | `VERIFIED` | derived and exact |
| The degree-one minimum is attained and given by the period formula | `VERIFIED` | numerical (N2) |
| $L_2$, $U_k$, $K_U$, the upper bounds for $w_1$ and $w_2$, and $-124.0556067654320<\kappa<43.43707731850789$ | `VERIFIED` (Q1, Q3) | exact formulas, $10^{-13}$ |
| $\nu=1$, $\tau=8/3$, $\delta=\log190279433$, the four right-hand sides and $A=0$ at $\varepsilon=1$ | `VERIFIED` (Q4); holds for every $\varepsilon\ge0$ (N1) | exact |
| Monte Carlo calibration | `VERIFIED` within the stated ranges (Q2) | numerical |
| The expansions $y=-x-x^2-2x^3-\dots-131x^7$ and $1/(2y+1)=1+2x+\dots+3430x^7$. Also $D(\phi)=B/x^5$ and the orders at $\infty$: $x$ $-2$, $y$ $-7$, $\phi$ $1$, $B$ $-14$, $a$ $4$, $b$ $0$ | `VERIFIED` | exact |
| Unit-mass witness: $b\,\eta=a\,d\phi$, majorant $2U_0/10^8=0.6283190023263924<1$ | `VERIFIED` | exact and derived |
| `FormsLe` in degree one with $-\tfrac12\log A_{20}=-0.3091105172963988$, where $A_{20}=1.855624012913367$ as an exact rational times $\pi$ | `VERIFIED` | exact |
| `FormsLe` in degree two with $\log(25/\pi)$, using $\tfrac45+\tfrac4{5^7}<1$ | `VERIFIED` | exact |
| The exact value of $w_2$ and an optimal constant in degree two | `OPEN` (agreed) | |

**W14-P02** (*ledger* *(private archive)*). Archive: [`TopFormModel`/`archSqNorm`](../../statements_only/statements_only/HeightConjecture.lean#L17-L35) · [`stableHeight`](../../statements_only/statements_only/HeightConjecture.lean#L279-L282) · [`Generates`/`Below`/`LangSilverman`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L322-L357).

| Claim | Grade | Evidence |
|---|---|---|
| The elliptic charts instantiate both records, and `archSqNorm` is the $L^2$ covolume | `VERIFIED` | derived; the plane quadrature reproduces $A_0$ and $A_{11}$ to $3\times10^{-10}$ and $7\times10^{-10}$ |
| $E_0$: $A_0=\Gamma(\tfrac14)^4/(8\pi\sqrt2)=4.86149051383978651661388454234536546$, $h=-1.31053292591150951825227508330$ | `VERIFIED` (pinned control, [W10](../wave-10/fable_meet_the_integers_core_definition.md#L201)) | numerical, 3 routes |
| $E_{11}$ invariants, periods and height, split $I_5$ at 11 (N3) | `VERIFIED` | exact and numerical |
| The period alone gives $h(E_0)$ | `REFUTED` (P02's own verdict stands): $-\tfrac34\log2$ is missing | numerical |
| $A=E_0^2$: norm $A_0^2$ with no $2!$, and the heights add | `VERIFIED` | exact arithmetic, derived |
| $C^2\to J$ has degree 2 with determinant $x_2-x_1$. Halving the naive $C^2$ integral is `REFUTED` (stands), and so is integral $\mathfrak S_2$ descent at 2 | `VERIFIED` | derived |
| $J$: $B_C=h^2+4f$ with $\operatorname{disc}=2^{12}\cdot277$, so $J$ is good at 2. At 277, $(x-22)^2(x+1)(x+123)(x^2-78x+12)$ and the node is $(22,101)$ | `VERIFIED` | exact |
| $\operatorname{archSqNorm}(J)=M_0M_2-\lvert M_1\rvert^2$ | `VERIFIED`; the value is $52.30461$ (N4) | derived and numerical |
| One DVR computes `finLogNorm` | `REFUTED` (stands), Q5 | derived |
| Disc height equals stable height | `REFUTED` (stands). The $E_0$ disc bracket gives $-0.4100523927752135157$ and $-0.2483499775463945909$ from $\tfrac{165}{32},\tfrac{6751}{2500}$. Subtracting $\tfrac34\log2$ recovers the pinned W11 pair $-0.929913,-0.768210$ ([W11](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L268)). For $11a1$ the controls $\tfrac16\log\tfrac{20008}{16487}$ and $\tfrac14\log\tfrac{496}{495}$ are positive | exact |
| $P=(-1,1)$ generates, and the `Below` instance | `VERIFIED` (Q6) | exact (N3) |
| $T=(0,0)$ generates | `REFUTED` (stands): $T$ is 2-torsion | exact |

**W14-P03** (*claims* *(private archive)*). Archive: [`DiscLe`…`DiscsOfWeil`](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L651) · [`discHeight`/`DiscIsPsi`](../../statements_only/statements_only/SharpMordellConjecture.lean#L727-L733) · [`Least`](../../statements_only/statements_only/SharpMordellConjecture.lean#L759).

| Claim | Grade | Evidence |
|---|---|---|
| Range table: $(1,0)$ fails $2<2$ and $3<3$; $(1,1)$ and $(2,0)$ pass. `DiscIsPsi` is read with $n=m+1$ (*L60-L66* *(private archive)*) | `VERIFIED` | exact |
| The unmarked log line is not ample | `REFUTED` (stands): it has degree 0 on fibres | derived |
| Legendre model after $\lambda=s^2$, $e=(4,2,2,4)$, the $\infty$ chart and the frames $(1,x,y,s^3,sx)$ | `VERIFIED` | exact |
| $(0,0)$ extends étale via translation | `VERIFIED` (Q8) | exact identities |
| Elliptic $w$ and disc slope $\tfrac12h(\lambda)$. $c_4=16(\lambda^2-\lambda+1)$, $\Delta=16\lambda^2(1-\lambda)^2$, and the sextics have nonzero resultant | `VERIFIED` (Q7, Q9) | exact and derived |
| The Frey twist adds no global cost | `VERIFIED` (product formula) | derived; Frey rescaling identity exact |
| Genus two: model after $t=s^8$, $w=\tfrac18h(t)$, $q\asymp t-t_*$ (N5) | `VERIFIED` | exact |
| Substituting the Petersson height | `REFUTED` (stands): the $-\tfrac12\log(-\log\lvert q\rvert)$ term | derived |
| Archive-wide `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi` and `Least` | `OPEN` (agreed) | |

**W14-P04** (*verdict* *(private archive)*). Archive: [`UnitOff`/`logJacobian`/`IsLogForm`](../../statements_only/statements_only/BombieriLangHeights.lean#L96-L105) · [`PairHeightAt`/`PoleHeightAt`](../../statements_only/statements_only/SharpMordellConjecture.lean#L381-L385).

| Claim | Grade | Evidence |
|---|---|---|
| `PairHeightAt` $\Rightarrow$ `PoleHeightAt` with $B+\tfrac12\log\tfrac{256}{\pi}r\le B+4r$ for $g>0$, where $\tfrac12\log\tfrac{256}\pi=2.200223779$ | `VERIFIED`, **not new**. This is Module #88 ([theorem](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826-L3827), [constant](../wave-12/astra_w12_remaining_disc_to_forms_lean.md#L154), [mechanism](../wave-12/astra_w12_remaining_disc_to_forms_lean.md#L19), [Gate B #29 PASS](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L15)) | lean-direct (pinned) |
| Separation $\tfrac1{15}$ on $\lvert z\rvert\le\tfrac1{16}$, with $\tfrac{14}{15}16^{2g}-1>0$ and $\tfrac\pi{256}\lvert\mu\rvert^2\lvert\eta(0)\rvert^{2/m}\le1$ (*L134-L290* *(private archive)*) | `VERIFIED` | exact; the last step is derived (sub-mean-value) |
| A counterexample to naive regularity: at $P$, $x=-y^2-y^6+\dots$ and $\omega=-(1+3y^4+\dots)dy$, $\eta$ has a double pole and finite mass $3\pi\epsilon^{2/3}$. At $O$, $\eta=(1+t^2-6t^4-7t^6+\dots)(dt)^3$. The ideal $(2y,3x^2-1)$ is the unit ideal | `VERIFIED` | exact |
| `UnitOff` for $x$ and $xy$; $\operatorname{logJac}(x^2y,xy)=1/(xy)$; $\det D(x,xy)=x$ | `VERIFIED` | exact |
| $(dx/x\wedge dy/y)^m$ has infinite mass. The volumes are $\pi^2/65536$, $\pi^2/32768$ and $2\pi^2R^6$ | `VERIFIED` | exact |
| The neck mass is $2\pi\log(1/\lvert q\rvert)$. The formula for $M_{m,p}$ holds in all three regimes, and no denominator independent of $m$ exists. The cleared mass is $2\pi(1-\lvert q\rvert^2)$. The residues cancel | `VERIFIED` | exact |
| The original neck mass is proportional to $m_q\log N(v)$, as in [`nodeSum`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L250-L251), not to [`tau`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L247) | `VERIFIED` | derived |
| Global BMY consequence | `OPEN` (agreed) | |

**W14-P05** (*matrix* *(private archive)*). Archive: [`inertiaInvariants`…`ArtinConjecture`](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L57).

| Claim | Grade | Evidence |
|---|---|---|
| Groups $A_5,A_5,S_4$. Discriminants $18496=136^2$, $111767184=10572^2$ and $-283$. Real roots $1,5,2$ | `VERIFIED` | exact |
| Integral bases: index 6 and $d_K=3104644=1762^2$. Dedekind criterion for $f_M$ at 2 and 17. For $K_R$, $\gamma\equiv y^3(y^2+y+1)$ gives $\mathcal O_K/2\cong\mathbf F_2[y]/(y^3)\times\mathbf F_4$ | `VERIFIED` | exact |
| Catalogue minimality | `QUALIFIED` (Q10) | external |
| All good-prime cycle types and $5A/5B$ labels through 101, with no split prime (N6) | `VERIFIED` | exact |
| The mod-25 lifts: exact order 5, $V_5\equiv14$ (5B) and $22$ (5A) | `VERIFIED` | exact |
| Ramified factor $1+T$ (inertia $C_3$, $\sigma\tau\sigma^{-1}=\tau^{-1}$, trace $-1$) and $P_{2,M}=1$ (every transitive subgroup of $A_4$ contains $V_4$, and $\dim3^{V_4}=0$) | `VERIFIED` | exact |
| $S_4$: the standard and sign-twisted factors are separated exactly by types $4$ and $2{+}1{+}1$, at primes $\{2,3,5,17,19,31,37,43,47,53,67,79\}$ | `VERIFIED` | exact |
| Tensor multiplicities $(3,1)$ and $(2,0)$. The virtual $(2+8m,-8m)$ is not effective | `VERIFIED` (the response's own `REFUTED` stands) | exact |
| Orientation-blind tests cannot separate the two assignments (outer automorphism), and local orientation does not imply holomorphy | `VERIFIED` | derived |
| The Stepanov separator and the entire continuation | `OPEN` (agreed) | |

**W14-P06** (*grading* *(private archive)*). Archive: [`Quotient`/`Compositum`/`Statement`](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22).

| Claim | Grade | Evidence |
|---|---|---|
| The general $\Theta$ is effective with no trivial constituent (N7) | `VERIFIED` | derived |
| Biquadratic case: $m_{a,b,c}=1+[b=c=0]-[c=0]-[b=0]$, giving $\Theta=\chi_{60}+\chi_{120}$. The six good rows match, and $P_2=P_3=P_5=1$ | `VERIFIED` | exact |
| Nested `Quotient` witness $L(s,\chi_{12})L(s,\chi_{24})$ | `VERIFIED` | exact |
| $S_3\times C_2$: $\Theta=V_++2V_-$ and the rows at 7, 11, 19, 31 and 43. $P_2=P_3=1$ and $P_5=1-T^2$. The induction is monomial | `VERIFIED` | exact |
| $A_5$: $\Theta=3+3'+5$, with class polynomials $(1-T)^{11}$, $(1-T)^5(1+T)^6$, $(1-T)^3(1+T+T^2)^4$ and $(1-T)(1-T^5)^2$. Sample primes 3, 11, 37 and 691. $P_{\Theta,2}$ and $P_{\Theta,17}$ | `VERIFIED` | exact |
| $A_5$ quotient is entire | `QUALIFIED` (Q11) | external |
| Finite-jet uniqueness | `REFUTED` (stands) by $R_m$. The trace change is $-2m$, the product and jets are preserved, and when $3\nmid m$ nothing cancels | exact |
| Global criterion for the zero order with four fixed zetas | `VERIFIED` | derived |
| Universal `Quotient`, `Compositum` and `Statement` | `OPEN` (agreed) | |

---

## 5. Controls and prior results reused

| Control | Use |
|---|---|
| $h_{\rm Fal}(E_0)=-1.3105329259$, $\mathcal A=4.861491$ ([W10 L201](../wave-10/fable_meet_the_integers_core_definition.md#L201)) | Reproduced to 28 digits |
| The disc bracket $-0.929913,-0.768210$ and the 495 ceiling ([W11 L268](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L268), [L311](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L311)) | Equal to the response's values minus $\tfrac34\log2$; $495/96=165/32$ |
| N3 Gram matrix of `277.a` ([W11 L41](../wave-11/fable_audit_w11_p01_p06_swarm.md#L41)) | Reproduced to $5\times10^{-8}$; gives $\det G$ (N4) |
| $(2+8m,-8m)$ and B180 ([W10 L63](../wave-10/fable_audit_w10_05_06.md#L63)) | P05's refutation and P06's counterfeit |
| Dictionary for `IsIntegralForm` ([W12 L119](../wave-12/fable_audit_w12_p01_p08_swarm.md#L119)) | P01's finite lattices |
| Module #88 and Gate B #29 ([theorem](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L3826-L3827), [gate](../wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L15)) | P04 Part 1 |

---

## 6. Verifier execution and receipts

**Custody.** Every response, prompt, archive file, the manifest and every control below matches byte for byte. Each prompt digest appears in the [manifest](w14_56pro_swarm_manifest_astra.md). The [verifier](../checks/opus_audit_w14_p01_p06_check.py#L299-L330) also checks 67 archive anchors and 248 response anchors, one for each transcribed claim. P01–P04 record TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`; P05 and P06 do not state a TAR digest.

| Input | Bytes | SHA-256 |
|---|---:|---|
| *P01 response* *(private archive)* | 22,256 | `faf335b0ffd2cb3199b9affdf30eda203b6205a4b77e78b3efd4eb15e7c8ce1f` |
| *P02 response* *(private archive)* | 27,396 | `330ecc31ce2baf2aa44b313b79ce594933bd60e3131e0991cfbfb38213dd6d16` |
| *P03 response* *(private archive)* | 22,761 | `ea63118e5fb6f843e497921957b4191fa6044b9f4b863157c4157fed3661cddf` |
| *P04 response* *(private archive)* | 28,167 | `356e5fd8d0bd35840c5efcb2d6d580bebb05ca50269690c40902ad7c4e4ed4bf` |
| *P05 response* *(private archive)* | 21,561 | `10d39c318d87960a30faf91dd88f749c1ed9b9cb1e7a2e181dcd93289c0ed35d` |
| *P06 response* *(private archive)* | 27,872 | `055e8d99e6e282c1c0fb139f6eca8a8c1c0473767ceea88c8aaaef64e4e1e738` |
| [P01 prompt](web_ui_prompts/prompt_w14_p01_56pro_genus_three_stable_model_and_pointed_forms.md) | 5,054 | `211a3c242470392f20c33a80a3dd27a6b4d059750081f815a0fe875c0deed23b` |
| [P02 prompt](web_ui_prompts/prompt_w14_p02_56pro_top_form_multipliers_and_abelian_periods.md) | 5,107 | `c45b4476873141d88e63580fe33d61b66e6e29d715fe8d5d9b8e095e77263f05` |
| [P03 prompt](web_ui_prompts/prompt_w14_p03_56pro_familywise_disc_psi_slopes_at_nodes.md) | 5,091 | `a13616f520b8cd99e9ebfc35a132f2d2f0a4bdc43dbab1a6099bc59e4afdb209` |
| [P04 prompt](web_ui_prompts/prompt_w14_p04_56pro_common_denominator_log_forms_and_node_necks.md) | 5,022 | `024d8c38c0c3a4e53d31b095c8f0fe1fa44974d35c4d08fdbc03dfcc2930a87f` |
| [P05 prompt](web_ui_prompts/prompt_w14_p05_56pro_artin_s4_and_two_icosahedral_fields.md) | 6,122 | `da2e73ae3ff103efd218b73d9c622795084a96705594e9726875cb2f0c8562cd` |
| [P06 prompt](web_ui_prompts/prompt_w14_p06_56pro_dedekind_compositum_virtual_characters_and_zeros.md) | 4,152 | `bd1a9f0b01ed06f1e35d312ec9b69a885847e36e23bef255abca7cf025264a2a` |
| [Manifest](w14_56pro_swarm_manifest_astra.md) | 25,275 | `1e5f1e8c96c024312fea99bc49fdf1179b4c078e596dfb9b2a8a8e0132c06e93` |
| `BogomolovMiyaokaYau.lean` | 15,849 | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| `SharpMordellConjecture.lean` | 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `HeightConjecture.lean` | 14,124 | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` |
| `LangSilvermanConjecture.lean` | 16,864 | `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1` |
| `ArtinHolomorphy.lean` | 2,507 | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| `DedekindConjecture.lean` | 848 | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
| `BombieriLangHeights.lean` | 19,290 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |

The eight pinned controls are listed with sizes and SHA-256 at [`CONTROLS`](../checks/opus_audit_w14_p01_p06_check.py#L118-L127).

**Session ledger (UTC, 2026-12-11).** The ledger records when each probe was sent and collected. The duration column is the recorded response time. Account identifiers and conversation identifiers are omitted.

| Probe | Sent | Collected | Duration |
|---|---|---|---|
| P01 | 01:46:40.727Z | 02:59:31.314Z | 33 m 2 s |
| P02 | 01:50:28.036Z | 03:00:17.945Z | 24 m 59 s |
| P03 | 01:54:37.432Z | 03:00:46.058Z | 29 m 57 s |
| P04 | 01:58:15.692Z | 03:01:13.859Z | 14 m 5 s |
| P05 | 02:00:46.521Z | 03:01:42.197Z | 20 m 27 s |
| P06 | 02:03:13.777Z | 03:02:10.926Z | 17 m 19 s |

**Runs.** Each command runs from the repository root under `SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B`, on Python 3.14.6.

| Command | Result | Wall |
|---|---|---:|
| `attacks/checks/opus_audit_w14_p01_p06_check.py` | 8 stages PASS, 669 checks. Stage times: custody 0.01 s, P01 0.89 s, P02 1.57 s, P03 0.18 s, P04 0.13 s, P05 0.03 s, P06 0.02 s, hygiene 0.00 s | 2.83 s |
| `… --selftest` | PASS; 27 of 27 mutation controls detected | 3.02 s |
| `… --stage p05 --stage p06 --checkpoint <temp>` then `--resume` with `p04` added | P05 and P06 resumed, P04 executed | 0.25 s + 0.17 s |

**How the verifier runs.**
- Each stage runs under `signal.alarm(15)`.
- The checkpoint is bound to the SHA-256 of the verifier source and of every audited input. It is written atomically. A checkpoint with a mismatched binding is ignored and every stage reruns.
- `--selftest` works only inside `tempfile.TemporaryDirectory()`. In order, it:
  1. runs every stage;
  2. resumes, executing no stage;
  3. reruns only the stage it marked failed;
  4. tampers with the binding, which forces a full rerun;
  5. flips one byte of a response copy;
  6. alters one claim line;
  7. injects 21 claim mutations across P01–P06;
  8. injects a hygiene leak.
- Each mutation must raise `CheckFailure`.

The mutations are:
- **P01:** the tangent constant $14\to15$, $L_2$, $A_{20}$, the discriminant, a Hensel lift, a split flag and a series coefficient.
- **P02:** $A_{11}$ and $h(E_0)$, each at the 20th decimal; $x(4P)$; a disc ceiling of $529/96$.
- **P03:** $e_0$ and a coefficient of the $x$-series.
- **P04:** an $\eta$ coefficient and the cleared neck mass.
- **P05:** a $5A/5B$ sign, an $S_4$ list and $V_5$.
- **P06:** a $\Theta$ multiplicity, $P_{\Theta,2}$, $P_{\Theta,17}$, the trace change and an $A_5$ class polynomial.

## 7. Limits

- **Numerical results are not enclosures.** These are the P01 Gram matrix, $w_1$ and $h_1^*$, $\det G$ for $J$, and $\hat h(P)\approx0.913056$. Grid refinement establishes convergence. The rigorous P01 interval and the P02 canonical-height interval rest on exact formulas, and those were checked.
- **Some derived steps are not formalized.** These are the stable-model dictionary (Q4), the uniform family constants (Q9) and the analytic statements of P04 Part 2.
- **External steps were not rechecked.** These are the catalogue minimality and modularity inputs (Q10, Q11).
- **The archive conjuncts stay open.** No claim closes a universal archive conjunct. The open ones are `WeilOfDiscs`, `DiscsOfWeil`, `DiscIsPsi`, `Least`, the global `BoundsWith`, `ArtinConjecture`, `Quotient` and `Compositum`.
- **Response attachments were not used.** The responses' attached scripts were not available and were not run. Their links were not copied into this report.
