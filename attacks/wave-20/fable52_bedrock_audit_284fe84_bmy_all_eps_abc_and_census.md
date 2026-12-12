# Audit of `284fe84`: BMY ⇒ all-ε bounded-degree abc, the all-height radical census, the elliptic singleton

Wave 20 · Stage B adversarial cross-family dual-list audit · 12 December 2026 · reviewer: Fable 5.2 on Bedrock, acting as review sub-agent. This is a paper-level re-derivation with an independent exact verifier. No proof assistant was run, nothing was committed, and no file outside the three deliverables was changed.

**Audited at pin `284fe84e93f010645090a647f187692e353620fc`.**

| Audited file | Lines | SHA-256 |
|---|---:|---|
| [Report](astra63_w20_radical_census_rf_and_e12_langsilverman.md) | 499 | `1f6b94cfe093a82fd82d5f797649fd9cbf0f3bf4febf5eb6b7ffbfed32f45d75` |
| [Author's checker](astra63_w20_radical_census_rf_and_e12_langsilverman_check.py) | 588 | `54bb1ff91c53f9045a1c44edd7d3b632325bfd329badfc7322577e0581afc3f3` |
| *Inbox entry* *(private archive)*, since archived | 27 | `1996d31afae125c7c23287a42c1dbc7be94bb31dcecd9aac8fbb5a98ce6cd15a` |

## Outcome

**40 claims: 36 VERIFIED, 4 QUALIFIED, 0 REFUTED.**

1. **§2.4 (decisive).** The conditional arrow *archive BMY ⇒ for every degree bound $d$ and every $\eta>0$ there is $C(d,\eta)$ with $h(z)\le(1+\eta)(\operatorname{logRad}_K(z)+D_K)+C(d,\eta)$* is **correct at paper level**. The base bill, the one-step table in every splitting and ramification case, the third-row estimate, the transformation (T), the closed form $C_n=2-2/(9\cdot2^n)$, the degree cap $24\cdot2^n d$ and the quantifier order all hold. It is graded QUALIFIED for one reason only: it uses the Wave 17 determinant–height comparison, which I re-derived and tested numerically but which remains an unformalised comparison inherited from an earlier wave (C22). The conclusion is a free-intercept statement. It does not reach any printed tower constant.
2. **§1.2 (decisive).** The cyclic-recovery lemma is **valid**. With §1.1 and the height input of §1.3 it gives $N(X)=X^{2/3+o(1)}$ with no height restriction, unconditionally at paper level.
3. **Census.** My own certificates reproduce the list exactly: 1,015 supports, 1,350 unordered and 2,699 ordered triples through $R=5{,}000$, 74 in the $\eta=1/10$ tail, the same SHA-256. A separate exhaustive search from below finds no further triple with $c<10^{60}$.
4. **Gate C: 0/6.** No universal anchor is closed, refuted or reduced. The one anchor-relevant arrow is conditional on BMY and lands on a concrete benchmark at free intercept.

The four QUALIFIED items are C22 and C29 (the comparison and the end-to-end arrow that uses it) and C34 and C36 (the Wave 19 ground formula and the equivalence that uses it). None is a mathematical objection. Each names a dependency that this audit read and partly re-derived but did not prove end to end.

## 1. Custody, drift and method

**Custody.** [computed] The three digests above match the brief. The archive *statements_only.tar* *(private archive)* has 346,624 bytes, 41 regular members and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Every mirror under `statements_only/statements_only/` is byte-equal to its member, and every archive line quoted below was matched by the verifier's `custody` stage.

**Drift.** [computed] The repository head is at `a81322e40ff4`, 42 commits past the pin; it moved several times while this audit ran. Between the pin and that head the audited report, the author's checker, the archive and its mirrors are unchanged. The audited inbox entry was moved to `wiki/archive_inbox/` by a curator pass with the same digest. The curator recorded it as [B485](../../wiki/pages/10-verified-building-blocks.md#b485-the-all-height-radical-census), [B486](../../wiki/pages/10-verified-building-blocks.md#b486-the-proposed-quadratic-input-lift-for-bmy) and [B487](../../wiki/pages/10-verified-building-blocks.md#b487-what-the-elliptic-singleton-still-costs); B486 is marked there as proposed and awaiting this audit. One link in the target has drifted: its ledger citation `#L12-L21` covered the section heading and all six anchor rows at the pin, and the same block is now [L14–L23](../../STRENGTH_LEDGER.md#L14-L23), with the rows at L18–L23. The ledger digest quoted in the target matches the pinned ledger.

**Verdicts.**

- **VERIFIED**: the claim holds as stated in its stated scope, and I re-derived or recomputed every load-bearing step. Hypotheses that the claim itself displays (the archive BMY statement, a named external theorem) are treated as hypotheses; for each external theorem I confirmed by reading that it says what is quoted.
- **QUALIFIED**: correct in substance as far as I can tell, but resting on an in-repository result from an earlier wave that this audit did not prove end to end, or needing a stated restriction.
- **REFUTED**: false as stated.

**Evidence tags.** [derived] is my own hand derivation. [computed] is a run of my verifier, or of the author's checker where said. [read] is a statement read in a source and not re-proved.

**Limits of this audit.** "Paper level" means a careful hand check by one reviewer. Nothing here is formalised. The verifier checks exact identities, finite data and failure modes; it cannot check asymptotic statements, the cited papers or the archive hypotheses. Repository files outside the audited set were read through a fixed word filter that withholds the project's reserved holdout material; none of it was read or used.

## 2. Claim table

Line links point into the audited report unless stated otherwise.

| ID | Where | Claim | Verdict | Basis |
|---|---|---|---|---|
| C01 | §1.1 [L25–L33](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L25-L33) | Two-leg Rankin bound $3X^{2/3}\exp(2tY+C/t)$ for $\log c\le Y$; hence $X^{2/3+o(1)}$ whenever $Y=o(L^2)$ | VERIFIED | [derived] Euler factor $1+2/(p(p^t-1))$ and $\sum_p 1/(p\log p)<\infty$ re-derived |
| C02 | §1.1 [L33–L39](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L33-L39) | Lower bound $3(4X)^{2/3}/\pi^2+O(X^{1/3}\log X)$; cumulative exponent $\alpha(\theta)=\min(2\theta,2/3)$ for fixed $\theta$ | VERIFIED | [derived] |
| C03 | §1.2 [L43–L80](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L43-L80) | Cyclic recovery: if $\log c\le X^{o(1)}$ uniformly on $R\le X$, then $N(X)\le X^{2/3+o(1)}$ | VERIFIED | [derived] every step, §4.2 below; [computed] `cyclic` stage |
| C04 | §1.2 [L82–L84](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L82-L84) | $N(X)\le X^{2/3}\exp(O(L\log\log L/\log L))$ | VERIFIED | [derived] from Pastén's Theorem 1.1 as [read], and independently from C07 |
| C05 | §1.3 [L88](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L88) | Source boundary: what the cited height theorem states; Stewart–Yu and the Evertse count do not give (1) | VERIFIED | [read] abstract and text of arXiv:2612.02284v1; [derived] the $49^{\omega}$ sum |
| C06 | §1.3 [L90–L123](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L90-L123) | Independent weak height input: for each fixed $\gamma>0$, $\log c<\exp(\gamma L)$ once $L$ is large | VERIFIED | [derived] every step, §4.3; [computed] `interp` stage |
| C07 | §1.3 [L125](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L125) | Uniform variant: $\log\log c\le100\,L\log\log L/\log L$ eventually | VERIFIED | [derived] §4.3; purely asymptotic |
| C08 | [L5](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L5), [L162](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L162) | $N(X)=X^{2/3+o(1)}$ with no height cut; for the tail $c\ge X^{1+\eta}$ an upper bound only | VERIFIED | [derived] C02, C03, C06 |
| C09 | §1.4 [L129–L144](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L129-L144) | Dyadic estimate (3): $N(X,H)\ll\min\{H^2,X^sH^{2-3s}+H^{1+\epsilon}\}$ | VERIFIED | [derived] lattice count, Rankin sum, conic and arc argument |
| C10 | §1.4 [L146](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L146) | Weaker independent error $H^{9/8+\epsilon}$ | VERIFIED | [derived] both counts and the $5/8,3/8$ mean |
| C11 | §1.4 [L148](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L148) | Dyadic lower exponents $2t$ and $1-t$; exact dyadic exponent through $t=1/2$ | VERIFIED | [derived] |
| C12 | §1.4 [L150–L158](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L150-L158), [L164](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L164) | Constant (4); $\liminf N(X)/X^{2/3}\ge C_*$; $N_{\le\theta}(X)\sim C_*X^{2/3}$ for $1/3<\theta<2/3$; $C_*>1$ | VERIFIED | [derived] local densities, area, limit; [computed] `density` stage, $C_*\approx42.5$ |
| C13 | §1.4 [L160](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L160) | Consequences of BBLT Theorems 1.2–1.3: dyadic exponents $(23+3t)/40$ and $3t/5$; (4) for every fixed $\theta<11/9$ | VERIFIED | [read] the two theorems; [derived] the deduction |
| C14 | §1.4 [L162–L164](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L162-L164) | Remarks: moving tail empty under qualitative abc; M2 holds for $\delta<1/3$ and fails at $1/3$ with coefficient one; power-family lower constructions | VERIFIED | [derived] |
| C15 | §1.5 [L168](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L168) | Effective start: $\log c\le R((5/2)\log R+9)$, so exponents are at most $64R$ | VERIFIED | [read] von Känel–Matschke Prop. 10.2; [computed] the arithmetic for all 1,015 supports |
| C16 | §1.5 [L170–L176](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L170-L176) | Kernel-lattice certificate with the strict box criterion bounds each $v_p$ | VERIFIED | [derived]; [computed] own implementation and controls |
| C17 | §1.5 [L178–L195](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L178-L195) | Census data: supports, 1,350 and 2,699 triples, the table, 74 in the tail, largest $c$, SHA-256 | VERIFIED | [computed] independently, §4.5 |
| C18 | §2.1 [L201–L228](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L201-L228) | Packet identities, $\gcd$ structure at 2 and 3, the 2-isogeny, discriminants, degree 36, resultant $2^{232}3^{216}$ | VERIFIED | [derived] local statements; [computed] `packet` stage |
| C19 | §2.1 [L230–L243](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L230-L243) | Inequality (5) over totally real fields; the $j$-version over all fields; failure of the $Q_2$ estimate at complex places | VERIFIED | [derived] |
| C20 | §2.2 [L247–L253](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L247-L253) | Items 1–4 (margins $1/4$, $1/24$; $13/7$; gaps $1/22$, $3/22$, $1/44$; field R-F ⇔ bounded-degree abc at slope $13/12$) and the zero-drop contact example at 5 | VERIFIED | [derived]; [computed] margins |
| C21 | §2.3 [L259–L272](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L259-L272) | The degree-12 map $\lambda=8iZ^3(Z^6-1)/(Z^3+i)^4$ and its eight marks | VERIFIED | [computed] identities and ramification count |
| C22 | §2.3 [L257](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L257) with [Wave 17 L58–L102](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L58-L102) | Inherited comparison: for the archive's determinant degrees, $\bar\kappa=(5/3)h(\lambda)+O_D(\log(2+h(\lambda)))$ at bounded degree | QUALIFIED | [derived] degree, frames, node matching, two-sided norm bound, averaging, finite comparison; [computed] `frames`, `collar`; literal predicate binding inherited, §3.6 |
| C23 | §2.3 [L274–L296](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L274-L296) | Given BMY and C22: inequality (6) and the packet coefficients $105/17$, $108/17$ | VERIFIED | [derived]; [computed] |
| C24 | §2.3 [L298–L302](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L298-L302) | Parity receiver: $H\le(1+\xi)T+(2+\xi)D_K+O(1)$, margin one | VERIFIED | [derived]; [computed] |
| C25 | §2.3 [L304](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L304) | Three protected rays give exactly $35/33$, the earlier rational-substitution floor | VERIFIED | [derived]; [read] the floor |
| C26 | §2.4 [L317–L332](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L317-L332) | Given BMY and C22: the state (I) holds at $(5/3;\,1/18,\,2/9,\,1/18)$ at every degree bound | VERIFIED | [derived] bill against the archive lines, §3.2; [computed] `charges` |
| C27 | §2.4 [L334–L362](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L334-L362) | One step: the local table, the third row, and (T): $(C;u,v,w)\mapsto(2C-2+2v+2w;\,u/2,u/2,u)$ | VERIFIED | [derived] all cases, §3.3; [computed] `local` in actual number fields |
| C28 | §2.4 [L364–L370](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L364-L370) | Invariant $C+u+v+w=2$; $C_n=2-2/q$, $(u,v,w)=(1,1,2)/(2q)$, $q=9\cdot2^n$; slopes $71/68$, $53/51<35/33$, $q/(q-1)$; cap $24\cdot2^nd$ | VERIFIED | [derived]; [computed] `recurrence` |
| C29 | §2.4 [L308–L315](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L308-L315) | Main claim (C): literal BMY ⇒ all-$\eta$ bounded-degree abc at free intercept | QUALIFIED | Arrow correct at paper level; inherits C22; not formalised |
| C30 | §2.4 [L315](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L315), [L370](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L370) | Scope: (C) is `SharpInequalityAt` at an existential constant, not the printed towers; no limit at fixed intercept | VERIFIED | [read] archive lines, §3.1 |
| C31 | §2.4 [L372–L374](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L372-L374) | No contradiction with the earlier floors; under BMY the moving tails are eventually empty | VERIFIED | [read] both obstructions; [derived] §3.8 |
| C32 | §2.5 [L378–L382](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L378-L382) | Given (C): $6\operatorname{logRad}_K(z)+B\le5H_j+6N+O_d(1)$ and generalized Szpiro at $6+\eta$, free constants | VERIFIED | [derived]; [computed] `szpiro` |
| C33 | §3.1 [L388–L407](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L388-L407) | Literal substitution of a singleton into `Below` and `LangSilverman`: three bullets, all clauses retained | VERIFIED | [read] archive lines; [derived] §5 |
| C34 | §3.1 [L392–L399](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L392-L399) | $F_{12}=12\operatorname{relFaltingsHeight}(m)$ through the orders $n_w$ | QUALIFIED | [read] Wave 19 ground calculation; not re-derived here |
| C35 | §3.1 [L418–L419](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L418-L419) | Arbitrary smooth ground models: proper or archive-semistable models detect the Néron order; no contraction; additive reduction excluded | VERIFIED | [derived] §5 |
| C36 | §3.1 [L409–L421](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L409-L421) | The elliptic singleton is equivalent to (7) at the same budget | QUALIFIED | Uses C34 and the Wave 19 multiplier comparison, both [read] |
| C37 | §3.2 [L425–L458](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L425-L458) | Criterion (8): $W_0\le R_0D_0(P)$ gives $\widehat h(P)\ge W_0/(2^{94}R_0^5)$ and the stated comparison | VERIFIED | [derived] constants and averaging; [read] Petsche Lemmas 3–5; [computed] `elliptic` |
| C38 | §3.2 [L460–L468](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L460-L468) | Consequences, and the family $E_n$ with unbounded $j$-height and split places | VERIFIED | [derived]; [computed] 100 members |
| C39 | §3.2 [L470–L472](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L470-L472) | Conditional joining remark ($W_0/D_0\le64A^2$) and the necessary shape of a counterexample | VERIFIED | [derived] |
| C40 | §4 [L476–L491](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L476-L491) | The report's own register: what is in List B, what is in List A, and its anchor table | VERIFIED | [read]; consistent with this audit, §7 |

## 3. Priority Block 1: §2.3–§2.5

Notation: $D_K=\log|\operatorname{disc}K|/[K:\mathbb Q]$, $\ell_{\mathfrak p}=\log N\mathfrak p/[K:\mathbb Q]$, $g(k)=\gcd(k,4)$.

### 3.1 What is claimed, against which archive lines

[read] The hypothesis is the third inequality of [`BoundsWith`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) at genus 2, reached through [`ComputableBounds`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L313-L314), which only asserts that some computable $A(g,d,n)$ exists. The conclusion (C) is, for each $d$ and $n$, the existence of a constant $C$ with [`SharpInequalityAt d (1/(n+1)) C`](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L47). The archive's radical in [L19–L21](../../statements_only/statements_only/AbcInequalityFields.lean#L19-L21) counts every prime where $x$ or $x-1$ is not a unit, including primes above 6, so it dominates the off-6 sums used in the proof.

[read] (C) is **not** [`SharpInequalityAllDegrees`](../../statements_only/statements_only/AbcInequalityFields.lean#L57-L58), **not** [`SharpInequalityFixedDegree`](../../statements_only/statements_only/AbcInequalityFields.lean#L68), and **not** [`AbcInequality`](../../statements_only/statements_only/AbcInequalityRationals.lean#L40) over $\mathbb Q$. Each of those prescribes a specific tower as the constant. The report says so in [L315](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L315) and [L370](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L370), and I agree.

### 3.2 Base state and the local bill (D1 mode 4)

[read] Line by line, the third bound reads $\kappa\le(2g-2+\epsilon)\Delta+\sum_{\nu\ne0}(\tau+\epsilon)N(l)+A$ with:

| Archive item | Line | Reading used |
|---|---|---|
| $\Delta$ | [L284](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L284) | $\log\lvert\operatorname{disc}F\rvert$ for the field of definition $F$, not the stable-model extension $E$ |
| $\kappa$ | [L283](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L283) | difference of the two determinant degrees at measure parameter 2, divided by $[E:F]$ |
| $N(l)$ | [L284](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L284) | $\log$ of the absolute norm of a prime $l$ of $F$ |
| range of the sum | [L287](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L287) | primes with $\nu\ne0$; $\nu=\top$ when no nodal model exists over the local ring |
| $\tau$ | [L247–L248](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L247-L248) | infimum over nodal models **over the local ring of $F$ at $l$** of $\rho(g,\sum 1/\text{thickness})$, capped by $2g-2$ |
| $\rho$ | [L245](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245) | for $g=2$: $3s$ if $3s\le1$, else $2-1/(3s)$; increasing in $s$ |
| node, thickness | [L213–L225](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L213-L225) | étale-local $XY=\pi^m$; nodes are geometric points over the algebraic closure of the residue field |

[derived] Take $\lambda\in K$ with $i,\sqrt{-3}\in K$ and $F=K(\lambda^{1/6})$. Dividing the bound by $[F:\mathbb Q]$ gives $\bar\kappa\le(2+\epsilon)D_F+\sum(\tau+\epsilon)\log N(l)/[F:\mathbb Q]+A$. At a prime $\mathfrak p$ of $K$ off 6:

- If $k=\lvert v_{\mathfrak p}(\lambda)\rvert>0$, the Kummer extension has $e=6/\gcd(6,k)$. It is Galois, so $\sum_{l\mid\mathfrak p}\log N(l)/[F:\mathbb Q]=\ell_{\mathfrak p}/e$, and the tame different adds $(1-1/e)\ell_{\mathfrak p}$ to $D_F$. Over the local ring of $F$ the stable model has one node $UV=\text{unit}\cdot s$ with $s=\lambda^{1/6}$, of thickness $j=k/\gcd(6,k)$. The charge is $W(k)=2(1-1/e)+\rho(2,1/j)/e$.
- If $k=v_{\mathfrak p}(\lambda-1)>0$, nothing ramifies and there are three nodes $UV=-(\lambda-1)^2/4$ of thickness $2k$. The charge is $S(k)=\rho(2,3/(2k))$.
- Otherwise the sextic has good reduction and $\nu=0$.

[derived] Explicit models only need to be upper witnesses, because $\tau$ is an infimum. Whether the node tangents, or the three points $x^3=1$, are rational over the residue field is irrelevant, because the archive counts geometric nodes with an étale-local condition. So split and nonsplit cases cost the same.

[computed] The twelve requested orders, with the envelopes $2-g(k)/18$ and $2-2g(k)/9$:

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 12 | 18 | 24 | 36 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $W(k)$ | 35/18 | 17/9 | 11/6 | 16/9 | 53/30 | 5/3 | 19/12 | 3/2 | 4/3 | 1 | 3/4 | 1/2 |
| envelope | 35/18 | 17/9 | 35/18 | 16/9 | 35/18 | 17/9 | 16/9 | 35/18 | 16/9 | 17/9 | 16/9 | 16/9 |
| $S(k)$ | 16/9 | 14/9 | 4/3 | 10/9 | 9/10 | 3/4 | 9/16 | 1/2 | 3/8 | 1/4 | 3/16 | 1/8 |
| envelope | 16/9 | 14/9 | 16/9 | 10/9 | 16/9 | 14/9 | 10/9 | 16/9 | 10/9 | 14/9 | 10/9 | 10/9 |

[derived] At $k=4$ the two prices are $16/9$ and $10/9$, as the hindsight note requires. Monotonicity holds for **all** $k$: $S$ is decreasing because $\rho$ is increasing; for a multiple $ck$ the index $e$ divides its old value and $j$ is a multiple of its old value, so $W(ck)\le W(k)$. Since $g(k)\in\{1,2,4\}$ divides $k$, the envelopes follow from equality at $k=1,2,4$. The verifier checks the envelopes for every $k\le20{,}000$, finds equality exactly at $k\in\{1,2,4\}$, and confirms that $u=1/18$ and $v=2/9$ are the best constants.

[derived] Primes above 2 and 3 cost $O(1)$ whatever the input: $\tau\le2$ by the cap, $\sum_{l\mid6}\log N(l)/[F:\mathbb Q]\le\log6$, and the different exponent of a step of degree dividing 6 is at most $e-1+v(e)$, which adds at most $2\log6$ to $D_F$. This does not depend on $v(\lambda)$.

[derived] The slack: $\epsilon D_F\le\epsilon(D_K+2h(\lambda)+O(1))$ and $\epsilon\sum_{\nu\ne0}\log N(l)/[F:\mathbb Q]\le\epsilon(3h(\lambda)+\log2)$, since the hit primes are bounded by the three truncated heights. The comparison error $O(\log(2+h))$ is at most $\delta h+O_\delta(1)$. With C22 on the left this gives (I) at $(5/3;\,1/18,\,2/9,\,1/18)$, and $5/3+1/18+2/9+1/18=2$.

[computed] Calibration. In the geometric model on the $\lambda$-line the third bound is an **equality** for this family: $-4+S(1)+2W(1)=5/3$. Three mutations each break it: omitting the factor $1/e$, using the discriminant of the wrong field, and replacing $\sum1/\text{thickness}$ by the number of nodes. Two further mutations change the prices at $k=4$ and grant a constant fourth-order credit at the base. The `charges` stage rejects all five. It also checks that the bill dominates $5d/3$ under the power maps $\lambda=z^d$ and $\lambda=1-z^d$ for $d\le60$, with equality exactly for $d\in\{1,2,3,4,6,9,12,18\}$.

### 3.3 One step, all cases (Sol point 2)

[derived] Let $z\in K\setminus\{0,1,1/2\}$, $r$ a root of $r^2+(4z-2)r+1=0$, $L=K(r)$, $y=B(r)=8ir(r^2-1)/(r+i)^4$. Then $z=-(r-1)^2/(4r)$, $1-z=(r+1)^2/(4r)$, the discriminant is $16z(z-1)$, $h(y)=2h(z)+O(1)$, and $y\in\{0,1,\infty\}$ only for $r\in\{0,\pm1,\infty\}\cup\{i\}\cup\{-i\}$. Off 2 these six points stay distinct and $B$ keeps degree 4 after reduction. At a prime $\mathfrak p$ of $K$ off 6:

| Hit of $z$ at $\mathfrak p$ | Primes of $L$ above | Hit of $y$ | Different | Cost per unit of $\ell_{\mathfrak p}$ |
|---|---|---|---|---|
| zero or one, $k$ odd | one, $e=2$, weight $1/2$ | $0$, order $k$ | $2\cdot\tfrac12$ | $1+(2-ug(k))/2=2-\tfrac u2g(k)$ |
| zero or one, $k$ even, split | two, weight $1/2$ each | $0$, order $k/2$ | 0 | $2-ug(k/2)\le2-\tfrac u2g(k)$ |
| zero or one, $k$ even, inert | one, $f=2$, weight 1 | $0$, order $k/2$ | 0 | same |
| zero or one, $L=K$ | one, weight 1; $k$ is even | $0$, order $k/2$ | 0 | same |
| pole, order $k$ | split (or $L=K$) | $0$, order $k$ on every branch | 0 | $2-ug(k)$ |
| $z\equiv1/2$, order $k$ | split (or $L=K$), since $16z(z-1)\equiv(2i)^2$ | one branch to $1$, the other to $\infty$, order $4k$ | 0 | third row |
| none | any | none | 0 | 0 |

[derived] Details checked: $r$ is a unit when $z$ is integral, so $v_{\mathfrak P}(r\mp1)=ek/2$; a pole of $z$ has even discriminant order and $1-1/z$ is a square unit, so it splits; a branch with indices $e,f$ has weight $ef/[L:K]$ and the weights sum to one; $g(k/2)\ge g(k)/2$. The relative different enters $2D_L$ with tame exponent $e-1$. Node weights do not change in a step: the old state is applied to $y$ over $L$ as a black box, and nodes enter only at the bottom of the recursion through §3.2.

[derived] Third row. When $L=K$ a prime over $1/2$ goes to one branch only, at full weight, so a half share cannot be assumed. The report avoids this correctly: the truncated heights of $r$ at $i$ and at $-i$ are each at most $h(r)+\log2$ by the product formula, the coefficients $2-4v$ and $2-4w$ are positive, and $h(r)=h(z)/2+O(1)$. The total extra cost is at most $(2-2v-2w)h(z)+O(1)$. Subtracting it from $2Ch(z)$ gives (T).

[computed] The `local` stage tests this in actual number fields with PARI/GP: 456 inputs $z\in\mathbb Q(i)$, the relative quadratic built explicitly, 5,472 prime records at $5\le p\le29$, with relative $e$, $f$, different exponent and the valuations of $y$ and $y-1$ read from the fields. Every record matches the table. Coverage: for zeros and for ones, ramified, split and inert primes at residue degrees 1 and 2, and the trivial case $L=K$ (for ones at residue degree 1 only); for poles and for $1/2$, split and trivial at both residue degrees. Four tempting simplifications are refuted by the data: that the lift never ramifies, that an even-order hit keeps its full order, that odd poles ramify, and that both branches over $1/2$ go to the same mark or have order $k$. A further 54 Kummer records confirm $e$, the node thickness and the different exponent $e-1$ of §3.2.

### 3.4 Recurrence, slopes, degree cap, quantifiers

[derived] (T) preserves $C+u+v+w$: the new sum is $2(C+u+v+w)-2$. Hence $u_n=1/(2q)$, $v_n=1/(2q)$, $w_n=1/q$ and $C_n=2-2/q$ with $q=9\cdot2^n$, for $n\ge1$. $C_1=17/9$ and $6C_1=34/3$ agree with (6). The worst radical slope is $(4q-1)/(4q-4)$, which is $71/68$ at $n=1$; averaging the three cyclic orders gives $(3q-1)/(3q-3)$, which is $53/51$; the different slope is $q/(q-1)$. $53/51<71/68<35/33$, so already the first step beats the old floor without averaging.

[derived] Degree cap. The state at depth $n$ and degree $D$ needs the state at depth $n-1$ and degree $2D$. Constants $i,\sqrt{-3}$ cost a factor 4 once and the sixth root a factor 6 once: $24\cdot2^nd$. Slack: $D_L\le D_K+2h(z)+O(1)$, so the old $\delta$ becomes at most $4\delta$ per step.

[derived] Quantifier order: fix $\eta$; choose $n$ with $1/(q-1)<\eta$; choose $\delta$; only then take the BMY constant at degree $24\cdot2^nd$ and slack of order $\delta/4^n$. Constants are not uniform in $n$ and no limit is taken at a fixed intercept.

| Target $\eta$ | Depth $n$ | $q$ | BMY degree cap |
|---|---:|---:|---:|
| $1/10$ | 1 | 18 | $48d$ |
| $1/100$ | 4 | 144 | $384d$ |
| $1/1000$ | 7 | 1,152 | $3{,}072d$ |
| $10^{-6}$ | 17 | 1,179,648 | $3{,}145{,}728d$ |

[computed] The `recurrence` stage iterates (T) exactly to depth 60, checks the closed forms, the positivity of $2-4v$ and $2-4w$, and all three slope formulas. It rejects two mutations: no halving of the ramified credit, and a half share on the two extra points.

### 3.5 Small primes and constants at a fixed depth (Sol point 3)

[derived] Every error source is bounded independently of the input at each fixed depth:

| Source | Bound | Depends on |
|---|---|---|
| Adjoining $i,\sqrt{-3}$ | change of $D_K$ at most $2\log2+\tfrac12\log3$; hit orders and sums off 6 unchanged | nothing |
| Relative different of $L/K$ above 2 | exponent at most $1+v(2)$, so $D_L-D_K$ gains at most $\tfrac32\log2$ per step | nothing |
| Relative different above 3 | tame, so $D_L-D_K$ gains at most $\tfrac12\log3$ per step | nothing |
| Hits above 6, dropped from the sums | at most $2\log6$ per state | nothing |
| $h(y)=2h(z)+O(1)$, truncated heights at $\pm i$ | absolute constants | nothing |
| Excluded input $z=1/2$ and its analogues | bounded height | nothing |
| Base state above 6 | at most $3(2+\epsilon)\log6$ | nothing |
| BMY additive constant | $A(2,24\cdot2^nd,n')$ | $d,n,\delta$, existential |

[derived] The additive constant at depth $n$ is the base constant at degree $2^n\cdot4d$ plus $n$ absolute terms. Nothing accumulates beyond that, and nothing depends on how highly 2 or 3 divides the input. This is uniform at every fixed $n$ and deliberately not uniform in $n$. (C) is a statement at bounded absolute degree: nothing here gives a constant that depends only on a relative degree over a varying base field, which is the distinction drawn in *the hindsight note* *(private archive)*.

### 3.6 The inherited comparison (Sol point 1, D1 modes 1–3)

The statement C22 is [Wave 17 (1)](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L79-L90). I tried the three failure modes of *the hindsight note* *(private archive)* that concern it, and each fails to break it.

**Mode 1, stable pushforwards.** [derived] For $y^2=(x^3-1)(x^3-s^6)$ put $w_0=dx/y$, $w_1=x\,dx/y$. At $s=0$ the outer component is $Z^2=x(x^3-1)$ with $Z=y/x$, and the inner one is $Y^2=1-X^3$ with $x=s^2X$, $y=s^3Y$. Then $sw_0=dX/Y$ and $w_1=dx/Z$ are the integral first forms. The integral quadratic frame is $(s^2w_0^2,\ w_0w_1,\ w_1^2)$. The middle form restricts to $(dx)^2/(xZ^2)$ and to $X(dX)^2/Y^2$. In node coordinates both have a double pole with the same coefficient $-4$, which is the gluing condition for $\omega^{\otimes2}$. Replacing it by the product $(sw_0)(w_1)$ of the two integral first forms inserts a factor $s$ and loses a basis vector on the special fibre.

[computed] The frame divisors on the $s$-line are $-[0]+5[\infty]$ and $-2[0]+16[\infty]$, so $\lambda_1=4$, $\lambda_2=14$, $\kappa=10$, which is $5/3$ per degree in $\lambda$. At infinity the chart $x=X/r^2$, $r=1/s$ returns the same family and gives the exponents $(-3,-2)$ and $(-6,-6,-4)$. At the six points $s^6=1$ the plane model is already nodal, with three nodes of thickness two, and $w_0,w_1$ and their three products are bases of the dualising sections there, so the frames carry no factor at one. Three independent confirmations: Mumford's $\lambda_2=13\lambda_1-\delta$ with $\delta_0=36$, $\delta_1=2$; the Noether formula $12\lambda_1=\kappa+\delta$; and the genus-two relation $10\lambda_1=\delta_0+2\delta_1$. The mutated middle row gives $\lambda_2=12$ and the slope $4/3$, contradicting Mumford. Numerically the mass of the middle form grows as $8\pi\log(1/\lvert s\rvert)+11.6138$, with measured slope $25.13274$ against $8\pi$. That confirms both the coefficient 4 and node thickness one in $s$. The mass of the mutated form tends to 0. At $\lambda=1$ the measured slopes are within $10^{-4}$ of $4\pi/3$. [derived] Under a ramified base change $s=s'^e$ the frame exponents at each cusp are multiplied by $e$, as base change of the pushforwards requires, so the same frames serve after any such extension.

**Mode 2, integral comparison at 2 and 3.** [derived] Both dangers are real for a naive argument: the discriminant $729\lambda^2(1-\lambda)^6$ of the displayed sextic grows without bound at a fixed prime, and a graph closure can acquire vertical components. Neither touches the argument that is needed. Let $\mathcal Y$ be the closure of the graph of the moduli map of the characteristic-zero stable family in the product of the integral parameter line and the proper stack of stable genus-two curves, or a finite cover carrying the family. On $\mathcal Y$ compare the pullback of $\mathcal O(10)$ with the pullback of $\lambda_2\otimes\lambda_1^{-1}$. The generic fibre of $\mathcal Y$ is the parameter line itself, where line bundles are classified by degree, and both have degree 10 there; so they are isomorphic on the whole generic fibre (on a cover, pull this isomorphism back). Since $\mathcal Y$ is quasi-compact, the isomorphism and its inverse extend after multiplication by **one** integer $J$. Any algebraic parameter extends to an integral point of $\mathcal Y$ after a finite extension, by properness; its image is the stable model, by uniqueness of stable reduction; and the two determinants commute with base change. So the finite part of $\bar\kappa$ differs from the $\mathcal O(10)$ height by at most $\log J$, at every prime including those above 2 and 3, for every field, however close the parameter is to a cusp. No property of the special fibres of $\mathcal Y$ is used. If a power is needed to kill automorphism characters, compare powers and divide. The integer $J$ is not computed.

**Mode 3, wedge norm.** [read] The archive norm is an infimum over determinant-one matrices of a product of $2/m$-masses: [L162–L167](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L167). [derived] A bound for one basis gives only the upper side. The lower side is available: on the coefficient unit sphere the mass is bounded below uniformly, since a limit of vanishing combinations would be a nonzero section vanishing on the smooth part of every component; masses are homogeneous of degree $2/m$; and Hadamard gives $\prod_k\lvert\gamma_k\rvert\ge1$ when $\det\gamma=1$. BMY needs a lower bound for $\bar\kappa$, hence the upper side for $m=2$ and the lower side for $m=1$. Both are present. On a collar with parameter $b$ the mass is $O(1+\lvert\log\lvert b\rvert\rvert)$, so the logarithm of the norm in a stable frame is $O(\log(2+\lvert\log\lvert b\rvert\rvert))$. Averaging over embeddings uses Jensen and then the product formula, $\operatorname{avg}_\sigma\lvert\log\operatorname{dist}_\sigma\rvert\le2h+O(1)$. This is uniform in the degree, and it is done before the error is claimed.

[read] Measure factor. `BoundsWith` uses measure parameter 2, and [`DegreeIdentities`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L201-L209) shifts each determinant degree by $[E:\mathbb Q]\,(nm/2)\log a$. With $nm=6$ and $2$ the normalised $\bar\kappa$ shifts by $-2\log2$, a constant. The same lines make [`detDegree`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L185-L187) independent of the frame, and assert that frames exist for every transcendental coordinate.

**Why QUALIFIED.** I found no gap. Two things keep C22 below VERIFIED. First, the identification of the archive predicates [`IsModel`, `IsStable`, `GlobalSections`, `IsFrame`](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L105-L178) with stable models and with $H^0(\omega^{\otimes m})$ is proved in an earlier wave. I read the definitions and the identification is the natural one (the Jacobian derivation is the adjunction generator of the relative dualising sheaf; `IsNodal` says the singular scheme is unramified; `IsStable` expresses ampleness through affine non-vanishing loci), but I did not re-prove it. Second, the uniform lower mass bound and the integer $J$ are existence arguments by compactness and quasi-compactness, standard but not written out in full anywhere in the repository. A complete written proof of the metric comparison, or a formalisation, would lift C22 and C29 to VERIFIED. A later file [restates the comparison](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md#L14-L67); I read it as context, found it consistent with the above, and did not audit it.

### 3.7 Effectivity (D1 mode 5)

[derived]

| Quantity | Exists | Executable modulus | Dominated by a printed tower |
|---|---|---|---|
| Depth $n(\eta)$, degree cap $24\cdot2^nd$, slack schedule | yes | yes, explicit | not applicable |
| BMY constant $A(2,d',n')$ | yes, by hypothesis, as a computable function | no formula in the archive | no comparison available |
| Comparison constants ($J$, collar and sphere bounds) | yes | no numeral produced | not applicable |
| $C(d,\eta)$ in (C) | yes, conditional on BMY | no | no |

[derived] The constant $C(d,\eta)$ is the BMY constant plus finitely many fixed unknown constants times explicit functions of $d$ and $n$. So a computable majorant exists, but only existentially: no numeral is produced. That supports the free-intercept statement and nothing stronger. No promotion to an executable modulus or to a tower comparison is made in the report, and none is justified.

### 3.8 Consistency checks

[derived] **No state claims more than abc.** Every state with $C+u+v+w=2$ follows from bounded-degree abc with slack, because $\sum_{\mathfrak p\to P}k_{\mathfrak p}\ell_{\mathfrak p}\le h(z)+O(1)$ and $g(k)\le k$. In the function-field model every state is Riemann–Hurwitz with the charge $2-a_Pk$, and it is an equality on the identity, on $B$ (four simple zeros and two points of index 4) and on $A$. So (T) is exactly what Riemann–Hurwitz allows and no stronger. The verifier checks these three equalities at every depth.

[read] **Earlier floors.** The [rational-substitution floor](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L33-L43) is proved for rational changes of the abc parameter, where only three marks can be protected. In §2.4 four marks on the $r$-line are paid by the three-point radical of $z$ and the relative discriminant, because $r$ is a quadratic function of $z$; a simple hit that ramifies has order $k/2$ downstairs, which no rational parameter can have. So the class of the floor is left, as [L372](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L372) says. The [Wave 18 obstruction](../wave-18/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp.md#L205-L231) rules out a uniform saving on the old joint cusp expression, which is not what (T) claims. The same file lists the unrestricted $1+\eta$ slope as open at [L256](../wave-18/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp.md#L256); §2.4 answers that item conditionally on BMY.

### 3.9 §2.5 and §2.3

[derived] §2.5. With $z=j/1728$, reserve $2k$ at a zero of $z$ and $3k$ at a zero of $1-z$; the reserves cost $5H_j+O(1)$. Off 6: at good primes the orders are divisible by 3 and by 2; at a multiplicative pole $b_{\mathfrak p}=0$; at an additive pole $b_{\mathfrak p}=6$; at a zero of $z$, $b_{\mathfrak p}+k\equiv0\pmod3$ and $b_{\mathfrak p}\le10$ give $6+b_{\mathfrak p}-2k\le12$, with equality at $(k,b_{\mathfrak p})=(1,8)$ and $(2,10)$; at a zero of $1-z$, parity gives $6+b_{\mathfrak p}-3k\le12$, with equality at $(1,9)$. The linear step $(1-5\delta)(H_j+B)\le6(1+\delta)(N+D_K)+O(1)$ follows. $H_j+B$ is the archive's [naive height](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L101-L102) exactly, and the conclusion is [the generalized Szpiro shape](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L124-L128) with an existential constant in place of the printed one at [L237–L239](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L237-L239). Every additive pole is also an equality case. At 2 and 3 a short model that cannot be scaled has $b_{\mathfrak p}<12+12v_{\mathfrak p}(6)\le36v_{\mathfrak p}(6)$, from $c_4^3-c_6^2=1728\Delta$ and the two scaling thresholds. [computed] The `szpiro` stage enumerates all 234 tame patterns of $(v(c_4),v(c_6),v(\Delta))$ on minimal models, confirms the local inequality on each, and asserts equality at $(1,8)$ and $(2,10)$. At 2 and 3 it enumerates the non-scalable patterns for ramification index up to 6 and confirms $b_{\mathfrak p}\le36v_{\mathfrak p}(6)$; the largest ratio $b_{\mathfrak p}/v_{\mathfrak p}(6)$ found is 18, at an unramified prime above 2.

[derived] §2.3. $h(\lambda)=12H$, so the left side is $20H$. The extra marks cost $3(S(4)+W(4))H=26H/3$, leaving $34/3$. Then $36\cdot(35/18)/(34/3)=105/17$ and $36\cdot2/(34/3)=108/17$, both below $13/2$. Parity receiver: five marks cost $(17/18)k+[k\text{ odd}]$ each, the sixth and the quadratic $(35/18+11/3)H$, total $(31/3)H+T$, margin exactly one. Three protected rays: $34/3-35/6-11/3=11/6$ and $(35/18)/(11/6)=35/33$. [computed] The `packet` stage confirms the identities, the degree-12 ramification count, the resultant and these coefficients.

## 4. Priority Block 2: §1

### 4.1 §1.1

[derived] For each triple some two legs have joint radical at most $X^{2/3}$, because the three pair radicals multiply to $R^2$. Their product $n\le e^{2Y}$ and one of its $2^{\omega(n)}$ coprime factorisations determine the triple. Rankin's weight $(X^{2/3}/\operatorname{rad}n)(e^{2Y}/n)^t$ gives the Euler product, and $p^t-1\ge t\log p$ gives $\exp(C/t)$. The lower bound counts $c\le(4X)^{1/3}$, where $abc\le c^3/4\le X$. Both directions give $\alpha(\theta)=\min(2\theta,2/3)$.

### 4.2 §1.2 line by line

[derived] Fix a window $U\le\log c<2U$ with $U\ge L^{3/2}$, $0<\delta<1/10$, $\sigma=\delta/100$.

1. **Observation** ([L47](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L47)). If leg $i$ has no designated prime and is not below $e^{U/2}$, its at most $1/\delta$ big primes carry less than $\sigma U/\delta=U/100$, so small primes carry at least $0.49U$. Among at most $1+1/\delta$ blocks one carries at least $0.49\delta U/(1+\delta)\ge2\sigma U$. Quantising down loses at most $\sigma U$, so the retained divisor $M$ has $\log M\ge\sigma U$ and $\log\operatorname{rad}M\le2\delta L$. The retained exponents do not exceed the true ones because a ceiling of a number at most an integer is at most that integer. The tick vector has sum at most $2k/\sigma$.
2. **Cost** ([L49–L55](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L49-L55)). The recorded primes are pairwise distinct and have log product over $L$ at most $r-r_i+d_i-d_{i+1}+2\delta$. The cyclic sum is $2r$, so the cheapest direction costs at most $2/3+2\delta$.
3. **Fixed support** ([L57](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L57)). Candidates have $y\equiv\pm1\pmod M$ with a sign fixed by the position of $c$, or $\lvert\log y\rvert\le2e^{-U/2}$. Two candidates closer than $\sigma U/2$ in the weighted $\ell^1$ norm would have a quotient $N/D\ne1$ with $N\equiv D\pmod M$ and $\max(N,D)<e^{\sigma U/2}<M$, impossible. The real case uses $\lvert\log(N/D)\rvert\ge1/\max(N,D)$. Packing in the ball of radius $4U$ costs $(1+16/\sigma)^{\omega}$.
4. **Omitted prime** ([L59–L80](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L59-L80)). With $n=\lfloor\sigma^2U/(100L)\rfloor$ and labels modulo the recorded exponent $e$, two $n$-subsets with equal labels give a positive rational $Z$ with $Z^e$ the ratio of the products and $h(Z)\le4nU/e\le\sigma U/25$, using $e\ge\sigma U/L$. $Z=1$ forces equal subsets by the valuations at the omitted primes. Modulo $M$, $Z$ is an $e$-th root of unity; there are at most $e$ of them modulo an odd prime power and at most $2e$ modulo a power of 2. Equal refined labels give $Z\equiv1\pmod M$ by uniqueness of positive rational roots, and then $Z=1$ as in step 3. Hence $(B/n)^n\le\binom Bn\le e^{\lvert S\rvert}(2e)^{\omega(M)}$ and $\log B=o(L)$.

[derived] The hypothesis $\log c\le X^{o(1)}$ is used in exactly three places: the number of windows, the single recorded exponents, and $\log n\le\log U$. Windows below $L^{3/2}$ are covered by §1.1. I found no step that uses an S-unit theorem or conditions on the unknown leg's support.

[computed] The `cyclic` stage checks the finite ingredients on 134,904 instances: root counts modulo prime powers and composite moduli, the factor 2 at powers of 2 (attained, so $e$ alone would be false there), the cyclic budget identity, the block mass inequality, the height of the root quotient, the two separation statements and the subset count.

### 4.3 §1.3

[derived] Setup: $A=h/(4L)$ and $Q=\prod p^{\lfloor v_p(c)/A\rfloor}$ give $3L\le\log Q\le4L$ and $z=-a/b\equiv1\pmod{Q^q}$ for primes $A/2<q<A$. Pigeonholing residues and boxes gives a set $J$ of measure at least $\exp(-\gamma L/4-o(L))$. The Bessel selection works because the frequencies $kq$ are distinct for distinct pairs when $k<q$. The strip injectivity proof needs $q$ prime, for $(s^m-1)^q=s^{mq}-1$, and $v_i\equiv i\pmod m$. The two row blocks are independent by subtracting $z$ times a relation from its shift. The second block is divisible by $Q^{D-\lvert\beta\rvert}$ by the binomial identity quoted. The comparison is $(\log Q-T)/2\le h_*/D+T/(m+1)+O(1+N_1/N_2)$ with $N_1/N_2$ the ratio of row counts.

[derived] My bookkeeping gives $h_*/D\le132L/m$, so the report's $200L/m$ and $m>10^4/\gamma$ are safe. The left side is $\gamma L/8$ and the right is at most $204L/m+O_m(1)$: contradiction.

[derived] Uniform variant ([L125](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L125)). With $G=L\log\log L/\log L$, $m=\lfloor(\log L)/10\rfloor$ and $20G$ in place of $\gamma L/4$: the box count is $m^{\omega}=\exp((1+o(1))G)$, so the measure is at least $\exp(-23G)$; the Fejér kernel of order $J_1=\lceil20m^2\rceil$ is at most $9/80$ off the arc, so a missed arc forces a coefficient of size $\gg\mu/J_1$ and at most $O(J_1^3/\mu)$ primes are exceptional, far fewer than $A/\log A$; the row ratio is $O((m+1)2^m)=L^{0.07+o(1)}$. The right side is $o(G)$ against $10G$. The argument is valid but purely asymptotic: by my estimate it starts to bite only when $\log\log L$ exceeds about 136.

[computed] The `interp` stage confirms full rank of the strip evaluation for 19 parameter sets with $m\le3$, and rank deficiency for three shift vectors violating $v_i\equiv i\pmod m$. It also builds the interpolation matrix on toy data and checks the predicted $Q$-adic divisibility of maximal minors, which is tight in one case (28 against 28), and fails when $z\equiv1$ holds only to first order. Composite $q=4,6,9$ also gave full rank, so primality is sufficient but these tests do not show it necessary.

**Evidence note.** As of this date the stronger height bound exists as a preprint of 1 December 2026, which I read but did not verify. The unconditional reading of C08 therefore rests on the report's own derivation C06, checked here by one reviewer.

### 4.4 §1.4

[derived] The lattice cut out by $D_1\mid a$, $D_2\mid b$, $D_3\mid a+b$ has index $D_1D_2D_3$ by coprimality, a box has $O(1+AH/D)$ primitive points, and the volume terms sum by the Euler product $\prod_p(1+3\sum_{k\ge2}p^{-k+(k-1)s})$, finite for $s<1$. For the ones: with $S\le H$ fixed, three solution vectors have determinant divisible by $S$, the scaled vectors lie on a circle, and arcs of length $\tfrac12\sqrt{S/H}$ hold at most two. The weaker route gives $\min(PM^{1/3},TM^{1/3}P^{1/3})\le(P^2MT)^{3/8}M^{-1/24}\ll H^{9/8}$. The exact dyadic exponent follows for $t\le1/2$ because the upper exponent is $\max(1-t,t)$.

[derived] Constant (4). The region $xy(x+y)\le F$ has area $F^{2/3}\mathrm B(1/3,1/3)/2$. At $p$ the no-hit probability is $(1-1/p)(1-2/p)$ and one leg of exact order $k$ has probability $3(1-1/p)^2p^{-k}$ with excess $p^{k-1}$. Dropping the excess weights gives $1-1/p^2$, so $C_*\ge(6/\pi^2)\cdot3\cdot2^{-1/3}\approx1.4475$.

[computed] The `density` stage evaluates the product over primes up to $10^6$: $C_*=42.33$ with tail factor at most $1.0131$; a longer run gives $42.5$. It also compares exact counts at $X=10^7$ and $10^8$ with the predicted class densities for excess 1 to 4, including a lower-order term of relative size $X^{-1/6}$, and rejects two wrong density formulas. Convergence to $C_*$ is very slow: $N_{\le1/2}(X)/X^{2/3}$ is 6.12, 7.94, 9.81, 11.87 at $X=10^6,\dots,10^9$, which matches the finite-$X$ model and is not evidence against (4).

[read] BBLT, arXiv:2410.12234v2, Theorems 1.2 and 1.3, as read: $N_\lambda(X)\ll X^{(23\lambda+3)/40+\epsilon}$ for $\lambda\in(0,2]$ and $X^{0.6+\epsilon}$ for $\lambda\in(0,1)$. [derived] With $\lambda$ just above $1/t$ this gives $(23+3t)/40$ for $t>1/2$, below $2/3$ exactly when $t<11/9$, and $3t/5$ for $t>1$. The window argument does not need uniformity in $\lambda$.

### 4.5 §1.5: independent census

[computed] My census shares no code with the author's. For each of the 1,015 supports it computes $p$-adic discrete logarithms by lifting (base $1+p$, or 5 at $p=2$), builds the kernel lattice of the signed exponent vectors, reduces it with an exact rational LLL, and applies the strict box criterion, iterating the caps to a fixed point. It then enumerates powers on two parts and tests sums and differences.

| Quantity | Author | This audit |
|---|---|---|
| Supports by cardinality 1–5 | 1, 366, 491, 151, 6 | 1, 366, 491, 151, 6 |
| Unordered and ordered triples | 1,350 and 2,699 | 1,350 and 2,699 |
| Row $X=5{,}000$: $N$, $c\le X$, $c>R$, tail | 2699, 2563, 296, 74 | 2699, 2563, 296, 74 |
| All twelve table rows | as printed | identical |
| Largest $c$ | $121+255879=256000$, $R=4290$ | identical |
| SHA-256 of the 1,350 lines | `1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14` | identical |
| Final caps by cardinality | 1, 12, 23, 29, 30 | 1, 8, 17, 20, 24 |

[computed] The caps differ because the two methods find different valid certificates; any valid cap is an upper bound and only the triple list matters. Tests beyond the author's script:

1. **Start cap.** Starting from the cited bound $64R$ and from $2^{200}$ gives the same list. So the census needs only that every exponent is below $2^{200}$, far weaker than the cited proposition.
2. **From below.** In every triple the two legs of smallest radical have radical product at most 292. Enumerating all 366 such radical pairs and all powers up to height $10^{60}$, 522,794,392 candidates in 439 s, finds exactly the 1,350 census triples. No triple with $R\le5{,}000$ has $256{,}000<c<10^{60}$.
3. **Sharpness.** For 2,447 exponents that occur, the certificate one step lower correctly fails.
4. **Controls.** A non-strict box criterion, a proper sublattice and a shifted discrete logarithm are each rejected.

[computed] The author's own `--selftest` exits 0 on the same host in 10.5 s and prints the figures quoted in its coverage paragraph: 21,952 cyclic cases, 11,218 packet samples, 526 residue points, 11,282 certificates, 547,716 pairs, 30 mutations rejected. Its `--triples` output carries status lines; the 1,350 data lines alone have the stated digest.

## 5. Priority Block 3: §3

[read] The three bullets of [L403–L405](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L403-L405) are the clauses of [`Below`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342): the unnormalised bad-prime sum, then for every regular top form model the `Eventually` clause on smooth multipliers and the relative height bound, then the clause on **every** smooth model that is archive-semistable or proper. The budget is $(2[K:\mathbb Q])^{\operatorname{ack}(32,\dim)}$ times the canonical height, from [L352–L355](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L355). Changing the height line alone removes neither neighbour, as the report says.

[derived] A singleton generates exactly when the point is nontorsion: the multiples of a nontorsion point are infinite, hence dense in a curve, and for a torsion point the endomorphism orbit and any division hull over $K$ are finite. [`sectionValue`](../../statements_only/statements_only/LangSilvermanConjecture.lean#L155-L157) is 0 outside a chart, so the supremum in the embedding height is the projective height, and the canonical height is $b\,\widehat h$ with $b\ge1$ the degree.

[derived] **Arbitrary ground models (C35).** The multiplier ideal of a smooth model is cut out by the orders of the form along its vertical components, since the model is normal and an invariant form has no horizontal zeros or poles. Let $f:Y\to\mathcal N$ extend the generic identification to the Néron model. Pullback gives order at least the Néron order on every component of $Y$, with equality on a component that dominates a Néron component, because two discrete valuation rings of one field with one dominating the other are equal. If no component dominated, the ideal would be strictly larger and the required inequality **stronger**, so the existence of a dominating component is the point.

- Proper $Y$: $f$ is proper with dense image, hence surjective; the special identity component is then proper, reduction is good, and a dominating component exists.
- Archive-semistable $Y$ ([L270–L272](../../statements_only/statements_only/LangSilvermanConjecture.lean#L270-L272)): $ff_n=[n]f$ by separatedness. Suppose $f$ contracts a component $V$ to a closed point. That point is torsion, killed by some $n_0$. At the generic ring of $V$ the image of $[n_0]f$ lies in the formal kernel, and each further $[p]$ raises the order of a formal parameter $T$ by at least one, since $[p]T=pT+O(T^2)$ and $p$ has positive order. So $T\circ[n_0p^k]\circ f$ has order at least $k+1$ along $V$. But it equals $(T\circ f)\circ f_n$, and $f_n$ maps $V$ dominantly onto one of finitely many components with ramification index one, because the ground uniformizer is a uniformizer on both sides. Its order is therefore one of finitely many finite numbers. Contradiction for large $k$.
- Additive reduction: the component-group exponent times $p$ kills the whole special fibre, so $f\circ f_{mp}$ would contract every component, while $f_{mp}$ is dominant onto a component and $f$ contracts none. So reduction is semistable.

[derived] The argument is for elliptic curves only, as the report states. The formal parameter must generate the ideal of the identity section near the special identity point; "vanishing on the identity section" alone would not give $[p]T=pT+O(T^2)$. The Néron model is smooth along that section, so such a parameter exists.

[derived] **Criterion (8).** With $n=2^{28}R_0^2$ and $6912n$ multiples: the loss term is at most $R_0(\log n+4)/n\le R_0/\sqrt n=2^{-14}\le1/2304$; the height constant is $2304\cdot6912^2\cdot2^{56}=2^{80}3^8<2^{93}$; and $\max(1,S_E,F)\le2dW_0$ gives the factor $2^{95}dR_0^5$. $B_2(1/12)=13/144$, $B_2(1/2)=-1/12$, and frequencies divisible by $m_v(P)$ carry full mass. The bound $12F\le h(j)+20$ holds with numerical margin (worst case $-15.85$ against $+20$ in the `elliptic` stage). For $E_n$: the double of $(2,4n)$ has abscissa $a+1/(4n^2)$, $\Delta=256a^2(a-4)^2$, and $R_0=8$ suffices at $d=1$; the verifier checks 100 members.

[derived] The joining remark: $M^2\le W_0D_0(P)$ by Cauchy–Schwarz with $m_v(P)\le\operatorname{ord}_v\Delta$, and the two cases give $64A$ and $4A^2$, both at most $64A^2$.

**Why C34 and C36 are QUALIFIED.** The identity $F_{12}=12\operatorname{relFaltingsHeight}(m)$ and the equality of smooth-place multipliers with the Néron differential ideal are quoted from [the Wave 19 ground calculation](../wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md#L11-L89) and [the Wave 19 model comparison](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L120-L132). I re-read both and found them consistent with the archive definitions at [L17–L91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L91) and [L206–L258](../../statements_only/statements_only/LangSilvermanConjecture.lean#L206-L258), but did not re-derive the infimum over extensions inside `finLogNorm`. The report itself says the comparison "uses the cited Wave 19 proof".

## 6. Dual list

### List B: verified or proved

**Unconditional, at paper level.**

- $N(X)=X^{2/3+o(1)}$ with no height restriction (C01–C03, C06, C08), and the quantitative loss $\exp(O(L\log\log L/\log L))$ (C04, C07).
- The dyadic estimate (3), the exact dyadic exponent through $t=1/2$, the constant (4) as a lower bound and as the asymptotic for cutoffs $1/3<\theta<2/3$ (C09–C12, C14).
- The elliptic model arguments for arbitrary smooth proper or archive-semistable ground models (C35), the criterion (8), its consequences and the family $E_n$ (C37–C39).
- The packet algebra, (5) and the equivalences of §2.2 (C18–C20).

**Finite computations, reproduced independently.**

- The all-height census through $R=5{,}000$ with identical digest (C15–C17), complete below $10^{60}$ without any external bound.

**Conditional arrows, hypotheses displayed.**

- BMY and the comparison C22 ⇒ (6), $105/17$, $108/17$, the parity bound, $35/33$ (C23–C25).
- BMY and C22 ⇒ base state ⇒ (T) iterated ⇒ (C) at every $1+\eta$ ⇒ generalized Szpiro at $6+\eta$, free constants (C26–C28, C30–C32).
- BBLT Theorems 1.2–1.3 ⇒ (4) as the asymptotic for every fixed cutoff below $11/9$ (C13).

### List A: gaps, refutations, open

**Refutations.** None. No claim of `284fe84` was found false.

**Qualified, with the exact dependency.**

- C22 and C29: the determinant–height comparison is inherited from Wave 17, unformalised, with its predicate binding not re-proved here.
- C34 and C36: the ground formula and multiplier comparison are inherited from Wave 19.

**Evidence gaps.**

- Nothing in the commit or in this audit is formalised.
- The stronger height bound is an unrefereed preprint eleven days old; the report's own derivation C06 has been checked by its author and by one reviewer.
- The comparison constants in C22 are not computed, so (C) has no executable modulus.

**Open, and not claimed by the commit.**

- Unconditional all-$\epsilon$ pointwise abc; any prescribed tower intercept; unconditional BMY or R-F.
- A sharp exponent for the moving tail $c\ge X^{1+\eta}$; the full asymptotic constant without a height cut; the exact dyadic law for $t>1/2$.
- The elliptic singleton in the diffuse split-multiplicative regime; `LangSilverman`, `OverGround` and `HeightGap` in general.

## 7. Gate C verdict: 0/6

[read] Against the six anchors of [the strength ledger](../../STRENGTH_LEDGER.md#L14-L23):

| Anchor | Status after this audit | What `284fe84` supplies |
|---|---|---|
| `ANCHOR-ABC` | OPEN | Unconditionally, a counting exponent only. Conditionally, BMY ⇒ (C) ⇒ the benchmark `ABC-QUAL-FREY` at free intercept, subject to C22. Not the prescribed tower. |
| `ANCHOR-AXD` | OPEN | An example of unbounded multiplicative contact with zero differential drop. No degree or congruence estimate. |
| `ANCHOR-ERH` | OPEN | No arrow. |
| `ANCHOR-ARTIN` | OPEN | No arrow. |
| `ANCHOR-DED` | OPEN | No arrow. |
| `ANCHOR-GEOM` | OPEN | In dimension one, singleton ⇔ (7) subject to C34, and (8) ⇒ (7) in its budget range. No period-domain comparison. |

**Verdict.** 0 of 6 universal anchors closed, and 0 of 6 concrete benchmarks closed unconditionally. The report's own anchor table at [L484–L491](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L484-L491) makes the same statement and does not overclaim.

**Suggested status for the wiki.** B485 is independently reproduced. B486 can move from proposed to audited at paper level, as a conditional arrow with hypotheses BMY and the Wave 17 comparison, counted toward no anchor. B487 needs no change.

## 8. Independent verifier and run receipts

[computed] [The verifier](../checks/fable52_bedrock_audit_284fe84_check.py) has 15 stages and shares no code with the author's checker. All runs were made on the project's remote Linux CPU host (8 virtual CPUs; Python 3.12.3, SymPy 1.14.0, mpmath 1.3.0, NumPy 2.5.5, PARI/GP 2.15.4), with 6 worker processes. Nothing heavy ran on the local machine.

| Stage | Checks | Controls rejected | Seconds | What it tests |
|---|---:|---:|---:|---|
| `custody` | 49 | 0 | 0.0 | digests, archive members, mirrors, quoted lines |
| `charges` | 72,797 | 5 | 0.7 | $W$, $S$, envelopes, monotonicity, bill mutations |
| `frames` | 23 | 3 | 0.3 | stable frames, divisors, Mumford and Noether, node matching |
| `collar` | 14 | 1 | 1.7 | archimedean masses and collar slopes |
| `recurrence` | 53,224 | 26 | 0.5 | (T), invariant, closed forms, slopes, equality covers |
| `local` | 39,549 | 4 | 1.3 | the quadratic lift in number fields (PARI/GP) |
| `packet` | 4,100 | 1 | 0.2 | §2.1 and §2.3 identities, resultant, coefficients |
| `szpiro` | 11,441 | 0 | 0.1 | §2.5 local inequality on all tame patterns |
| `cyclic` | 134,904 | 1 | 10.9 | §1.2 finite lemmas |
| `density` | 18 | 4 | 2.9 | constant (4) and exact class counts |
| `interp` | 64 | 4 | 7.8 | §1.3 strip ranks and minor divisibility |
| `elliptic` | 2,857 | 1 | 8.7 | §3 constants, kernel, family $E_n$ |
| `census` | 14,710 | 2,450 | 30.0 | all-height census by own certificates |
| `below` | 1,354 | 0 | 42.5 | search from below to $10^{30}$ |
| `hygiene` | 1 | 0 | 0.0 | privacy scan |
| **Total** | **335,105** | **2,500** | **107.5** | `SELFTEST PASS` |

[computed] A separate run of `--stage custody --stage below --below-digits 60` passed in 438.7 s with the figures of §4.5. The verifier that produced these receipts has SHA-256 `c2a2cd379b27f2ff92b949bd2dc5a5bbd26058243dff39d59c97637abf807f0f`.

Replay, from the repository root, with the packages above and `gp` on the path (`--allow-skip-gp` skips the number-field stage):

```sh
python3 -B attacks/checks/fable52_bedrock_audit_284fe84_check.py --selftest --procs 6
```

**Sources read.** H. Pastén, arXiv:2612.02284v1, Theorem 1.1. Bernert–Browning–Lichtman–Teräväinen, arXiv:2410.12234v2, Theorems 1.2–1.3. von Känel–Matschke, arXiv:1605.06079, Proposition 10.2. C. Petsche, arXiv:math/0508160, Lemmas 3–5. Each was read for the statement quoted; none was re-proved.
