# Opus audit of W16-6P1 (GPT-6 Pro): dyadic $E_4$, $E_{2^k}$ and the wild slope law

**Date** 2026-12-11 · **Auditor** Claude Opus 5.5 (max), cross-family audit of GPT-6 Pro under the Dual-List Escalation Standard. Only local SymPy was used, with no LLM spend. · **HEAD** at start `0e67a41`, at freeze `c3a2a91`. The commits in between (`7e02f1e`, `6b532b5`, `f7a8d9c`, `b548ef6`, `c3a2a91`) change no audited input; every input is pinned by size and SHA-256. · **Verifier** [`opus_audit_w16_6p1_dyadic_e4_check.py`](../checks/opus_audit_w16_6p1_dyadic_e4_check.py) · **Audited** [prompt](web_ui_prompts/prompt_w16_6p1_6pro_dyadic_e4_and_wild_slope_law.md#L1-L98) and *response* *(private archive)*

**Filter.** This audit applies the Pure-Mathematical Filter Rule. Only contradictions, explicit counterexamples and proved obstructions count. No archive statement is assumed. Each response claim gets one verdict: PROVED, REFUTED, QUALIFY or OPEN. Response line numbers are written `Lnn`.

## 0. Headline

1. **RIVAL B: PROVED.** $\alpha(y^2=x^3-x+B,\,2)=7/8$ for every $B\in4\mathbb Z_2$, so in particular for $E_4$ and every $E_{2^k}$ with $k\ge2$. The lower bound uses the response's exact-$e=8$ valuation and the upper bound its three-function cover. Both were replayed exactly, with $a=4n$ symbolic, so every $B\in4\mathbb Z_2$ is covered at once. No mathematical error was found in the response.
2. **New in this audit (PROVED).** A shifted chart extends the theorem to the whole Tate stratum: $\alpha(E,2)=7/8$ for every $E/\mathbb Q_2$ of type III with $v_2(\Delta)=6$, which is exactly $\{A\equiv3\bmod4,\ 4\mid B\}$. This closes the Class II curves that the sibling report leaves OPEN ($y^2=x^3+3x$, $x^3-5x$, $x^3+3x+8$, and also $x^3+7x+4$ and $x^3+11x+16$).
3. **Qualifications.**
   - The "outside-family" control $B=12$ lies inside the proved family and inside the mod-4 disc.
   - The $j$-only refutation is correct but not new.
   - The $Q_8$ filtration is quoted from an unavailable report; this audit supplies a proof.
   - The reproducibility gate cannot be verified.
4. **Formula.**
   - The response's candidate $\mathrm{Sw}/(4p)$ is REFUTED, as the response itself says. Any constant multiple of $\mathrm{Sw}$ is also refuted, and so is the largest upper break over 4.
   - A new observation (COMPUTED, not proved): the $p=3$ law, stable $+\,\mathrm{Sw}/12$, holds on every certified dyadic cell except the (III, 6) stratum, where the slope exceeds it by exactly $1/8$.

## 1. Claim-by-claim verdicts

| # | Response lines | Claim | Verdict | Verifier stage |
|---|---|---|---|---|
| R1 | *L1-L13* *(private archive)*, *L614* *(private archive)* | $\alpha(E_4,2)=7/8$, and $7/8$ for every $B\in4\mathbb Z_2$ | **PROVED** | lower, upper |
| R2 | *L24-L28* *(private archive)* | The TAR has 346,624 bytes, 41 regular files and seal `fc095790…f4a8` | **PROVED** | custody |
| R3 | *L30-L38* *(private archive)* | Anchors: SMC L88-93, SMC L99-105 and BLH L156-159 | **PROVED** (the literals match) | archive |
| R4 | *L40-L58* *(private archive)* | $c_4=48$, $\Delta=64-432B^2$, $v=6$, model $(2,2,0,2,B)$, $b_2=12$, $b_8=12B-4$, III, $f=5$, $\mathrm{Sw}=3$, $c_2=2$ | **PROVED** ($c_2=2$ is the standard type-III value) | tate |
| R5 | *L60-L64* *(private archive)* | $G_0=G_1=Q_8$, $G_2=G_3=C_2$, $G_4=1$, upper breaks $1$ and $3/2$ | **PROVED**, by the proof in §3.2 (the response cites an unavailable report) | tate |
| R6 | *L66-L128* *(private archive)* | Hensel root, chart, inverse map, (2.1)-(2.4), $\delta t$, $\delta s$, $\delta h$, (2.3) | **PROVED** (symbolic $A$ and $a$) | chart |
| R7 | *L130-L148* *(private archive)* | (2.5) and its irreducibility | **PROVED** | chart, lower |
| R8 | *L150-L226* *(private archive)* | Gauss point $\nu(h)=17/8$, $\bar T^2=H^{-1}$, $\bar Z^2=\bar T$, $e=8$, $\kappa=\mathbb F_2(\bar Z)$ | **PROVED** for all $n$ | lower |
| R9 | *L228-L266* *(private archive)* | $\nu(\delta f/f)\ge7/8$ for every $f$; equality at $h$ and $z$ | **PROVED** | lower |
| R10 | *L268-L329* *(private archive)* | The cover $\{t,h,z\}$ gives $\le7/8$ at every $\nu\mid v_2$; the threshold is closed | **PROVED** | upper |
| R11 | *L331-L353* *(private archive)* | $2^3\omega^4\notin I_4$ and $2^4\omega^4\in I_4$; the least degree separating $7/8$ from $3/4$ is $m=4$ | **PROVED** | graded |
| R12 | *L355-L369* *(private archive)* | $v_2(j-1728)=2k+4$, constant $7/8$, no threshold within $k\ge2$ | **PROVED** | tate, lower |
| R13 | *L371-L375* *(private archive)* | 2-torsion: the unit is $5\bmod8$ at $k=2$ and a square for $k\ge3$ | **PROVED** | tate |
| R14 | *L377-L382* *(private archive)* | $B=12$ as an "outside-family type-III control" | **QUALIFY** (see below) | tate, stratum |
| R15 | *L384-L421* *(private archive)* | $\alpha(y^2=x^3+x,2)=5/6$ | **PROVED** | controls |
| R16 | *L423-L427* *(private archive)* | (II, 6, 6, 4), stable $1/2$, defect $1/3$ | **PROVED** | controls, formula |
| R17 | *L429* *(private archive)* | General $j$-only invariance is REFUTED | **PROVED, not new** | formula |
| R18 | *L431-L462* *(private archive)* | $\alpha(y^2=x^3-x+2,2)=1$ | **PROVED**; the audit extends it to every $v(B)=1$ | controls |
| R19 | *L464-L470* *(private archive)* | (II, 7, 7, 5), stable $7/12$, defect $5/12$; the change at $k=1\to2$ lies outside the holdout | **PROVED** | controls, formula |
| R20 | *L472-L514* *(private archive)* | Multiplication law, generating-degree formula, $R_{7/8}$ and $R_{5/6}$ | **PROVED** | graded |
| R21 | *L516-L542* *(private archive)* | Multiplicative norm with unit balls $I_m$; root-stack line $\pi^a\mathcal O'\omega$ | **PROVED** | graded |
| R22 | *L544-L560* *(private archive)* | Closed or open endpoint; open and closed differ only at multiples of $b$; higher genus OPEN | **PROVED** / **OPEN** | graded |
| R23 | *L562-L586* *(private archive)* | $\mathrm{Sw}/(4p)$ is REFUTED; the ratios include both $1/8$ and $1/12$ | **PROVED** (the refutation holds) | formula |
| R24 | *L588* *(private archive)* | A finer formula remains OPEN | **OPEN** (see §4.2) | formula |
| R25 | *L590-L612* *(private archive)* | Reproducibility gate | **QUALIFY**: cannot be verified (§7) | custody |
| R26 | *L614* *(private archive)* | "Leaving general determination by Tate/Swan data open" | **QUALIFY**: closed on the (III, 6) stratum by §3.6 | stratum |

**R14 details.** $B=12$ is a valid non-isomorphic curve: $\Delta=-64\cdot971$, $j=-1728/971$, and its $j$-invariant differs from those of the $E_{2^k}$. It is not an outside test, for three reasons:
- $12\in4\mathbb Z_2$, so it lies inside the family that R1 proves.
- $A=-1\equiv15\pmod{16}$, so it lies inside the same mod-4 disc.
- $v_2(j-1728)=8$, the same as $E_4$.

This agrees with the [sibling report §2.3](opus_w16_adelic_witness_defect_and_ectrl.md#L109-L109). The stratum theorem of §3.6 supplies genuinely different curves.

## 2. Rival verdict and its scope

**RIVAL B is PROVED, and Rival A is refuted on its own holdout.** $\alpha(E_B,2)=7/8$ for every $B\in4\mathbb Z_2$, while $v_2(j-1728)=2v_2(B)+4$ runs through $8,10,12,\dots$, together with $j=1728$ at $B=0$. So $v_2(j-1728)$ is invisible to $\alpha$ along the family. The 2-torsion change at $k=2$ (R13) is invisible too.

**What else is cut (this audit, §3.6).**
- The family $\{A=-1\}$ covers only the class $A\equiv15\pmod{16}$ of the stratum, because $(\mathbb Z_2^\times)^4=1+16\mathbb Z_2$.
- The shifted chart proves $7/8$ for every curve of type III with $v_2(\Delta)=6$, that is, every curve with data (III, 6, 5, 3).
- On this stratum, $\alpha$ is therefore a function of the Tate/Swan data. Neither the Class I/II split (2-torsion) nor $v_2(j-1728)\in\{8,10,\dots,\infty\}$ moves it.

**Carbon's congruence warning** ([Carbon §3A-B](carbon_review_w16_attack_plan.md#L39-L50); [plan L19](w16_foundational_attack_plan.md#L19-L19)).
- The stratum is itself the mod-4 disc $\{A\equiv3,\ B\equiv0\pmod4\}$, so an out-of-disc (III, 6, 5, 3) control does not exist.
- Carbon's two proposed controls are type II: $x^3+2x^2-x$ is (II, 7, 7, 5) and $x^3-3x+4$ is (II, 6, 6, 4).
- These three points agree with the [sibling report C1-C3](opus_w16_adelic_witness_defect_and_ectrl.md#L21-L23).
- The new content is that $\alpha$ is constant on the whole disc. The warning's alternatives, an intrinsic invariant versus a congruence artefact, therefore coincide on this stratum.
- The Task 2 controls $x^3+x$ and $x^3-x+2$ are type II. They probe other strata, not the warning.

**Scope limits.**
1. $\alpha$ is not a function of $j$ alone, but this was already known from $x^3-x$ versus $x^3-2x$, both with $j=1728$.
2. Whether $\alpha$ is a function of the Tate/Swan data on other strata is OPEN. On the (II, 6) stratum, $x^3+x$ and $x^3+2u$ both give $5/6$, and Carbon's $x^3-3x+4$ is untested.
3. Everything here is local at $p=2$.
4. Only the abstract filtered inertia is shown to be equal across the stratum, not the embedded Galois kernels (R5).
5. Neither a Lean formalisation nor the archive's global statements are involved.

## 3. Audit details

### 3.1 Custody and archive

- The prompt (8,882 bytes) and the response (19,972 bytes) match their pins. Exactly one byte-identical mirror copy exists, found by glob.
- The response quotes the TAR seal and its own archive seal (`bd36e31b…2ab3`, twice).
- The TAR matches `fc095790…f4a8`, with 41 regular members.
- The five context files match their pins.
- The archive literals are:
  - `IsPluriform` at L88, and `IsIntegralForm` at L91-93, with the valuation-subring quantifier and `∃ u ∈ Subfield.closure`;
  - `FormsLe` at L99-105, with `IsIntegralForm m A (θ v) v.1` at L102 and `≤ h` at L105;
  - `IsDivisorialForm` at BLH L156-159, with `P.logJacobian u ≠ 0` and the unit proviso.
- All 41 read-only files are byte-identical to the TAR.

### 3.2 Tate data and the $Q_8$ filtration (proof supplied here)

**Tate data.** For $B=4m$: $v(64-6912m^2)=6$, $v(27B^2-4)=2$ and $v(12B-4)=2$, each checked exactly through 2-adic Mahler coefficients. The change $x=X+1$, $y=Y+X$ gives $(2,2,0,2,B)$. Tate's steps 3-4 give type III, and Ogg's formula gives $f=5$ and $\mathrm{Sw}=3$. The identity $j-1728=-46656B^2/(27B^2-4)$ gives $v=2v(B)+4$.

**Rows $B=2^k$.** For $k=2,\dots,8$ the values of $v(j-1728)$ are $8,10,\dots,20$ and $v(a)=k$. The 2-torsion is unramified at $k=2$ and split for $k\ge3$.

**Proof of R5.** The curve has potentially good reduction, since $v(j)=6\ge0$. The inertia image $\Phi$ on $E[3]$ lies in $\mathrm{SL}_2(\mathbb F_3)$, because the determinant is the mod-3 cyclotomic character, which is unramified at 2.

1. The quartic $\psi_3/3=x^4+2Ax^2+4Bx-A^2/3$ has resolvent cubic $(y-2A/3)^3+\Delta/27$ (symbolic identity, checked together with Ferrari's formula). So $K(\mu_3,\Delta^{1/3})\subseteq K(E[3])$.
2. Enumeration gives three facts about $\mathrm{SL}_2(\mathbb F_3)$. It acts on $\mathbb P^1(\mathbb F_3)$ through $A_4$ with kernel $\pm I$. The preimage of $V_4$ is the 2-Sylow subgroup $Q_8$. The commutator subgroup is $Q_8$.
3. Since $3\mid v(\Delta)=6$, $\Delta$ is a cube in $\mathbb Q_2^{\rm nr}$. The resolvent therefore splits there, and $\Phi\subseteq Q_8$.
4. Every non-trivial subgroup of $Q_8$ contains $-I$ (enumerated), so $V^H=0$ for every $H\ne1$.
5. A cyclic $\Phi$ would give $V=\chi\oplus\chi^{-1}$ and an even $\mathrm{Sw}$. Since $\mathrm{Sw}=3$ is odd, $\Phi=Q_8$.
6. Exhaustive search: take every chain of normal subgroups with elementary-abelian quotients, and every set of lower breaks up to 12. With $\mathrm{Sw}=\sum_{i\ge1}(|G_i|/8)\operatorname{codim}V^{G_i}$, the only solution with $\mathrm{Sw}=3$ is $Q_8\supset C_2\supset1$ with breaks $(1,3)$. The chain through $C_4$ needs $\mathrm{Sw}\ge7/2$.
7. Herbrand's function gives $\varphi(1)=1$ and $\varphi(3)=3/2$, and $\mathrm{Sw}=2\cdot\tfrac32$ is consistent.

The same proof covers the whole (III, 6) stratum. It cites standard facts: the Serre–Tate description of $\Phi$, the equality $\mathrm{Sw}(E[3])=\mathrm{Sw}(T_\ell E)$, and the embedding $G_i/G_{i+1}\hookrightarrow k$ for $i\ge1$.

### 3.3 Chart and lower bound (R6-R9)

**Identities.** (2.1), $\delta t=s$, $\delta s=2t^3-6at$, $\delta h=6ts$ and (2.3) hold on the curve. So do the inverse map and the covering expression for $z$.
- For general $A$, (2.2) gains the term $+4(A+1)$, which vanishes at $A=-1$.
- (2.5) factors as $(\mathcal A-4t(z+r))\cdot\text{(2.2)}$.
- Over $\mathbb Q(h)$, $F$ is irreducible for $a\in\{0,\pm4,8,12\}$. Over $\mathbb Q_2(h)$ it is the minimal polynomial of $z$, because $z$ generates the degree-4 extension and $t=-\mathcal A/(4(z+r))$.

**Values on $B\in4\mathbb Z_2$.** The extension has $ef=4$, so it is unique and $\nu=\nu_{\rm Gauss}(N)/4$. With $a=4n$ symbolic, every value below is the same for all $n\in\mathbb Z_2$:

| $f$ | $\nu(f)$ | $\nu(\delta f)$ | rate | response |
|---|---|---|---|---|
| $t$ | 1/2 | 3/2 | 1 | L234 ✓ |
| $h$ | 17/8 | 3 | 7/8 | L235 ✓ |
| $z$ | 9/4 | 25/8 | 7/8 | L236 ✓ |
| $s$ | 3/2 | 5/2 | 1 | — |

**Specific $B$.** Integer approximations of the Hensel root for $B=4,8,16,32,64,128,256$ and $12$ reproduce the rows for $t$ and $z$, and both residue equations.

**Residue equations.**
- $T^2$ has a single value-0 term, $(2^{17}/3)h^{-8}$, so $\bar T^2=H^{-1}$.
- In the $Z$ equation the linear coefficient has value $1/4$ and the $t$-free constant has value at least $1/2$. The coefficient $r/4=(h-4)/12$ has residue 1, so $\bar Z^2=\bar T$.
- $\nu(h)=17/8$ gives value group $(1/8)\mathbb Z$. Both steps are unramified of degree 2, so $e=8$ and $H=\bar Z^{-4}$.

**Every $f$.** The basis $\{1,t,z,tz\}$ has residues $\bar Z^{0,2,1,3}$, which are independent over $\mathbb F_2(\bar Z^4)$. The Gauss derivative lemma $\nu(c')\ge\nu(c)-\nu(h)$ was checked on 40 random Laurent polynomials. Together with $\nu(\delta h)-\nu(h)=7/8$ and the Leibniz rule, this gives $\nu(\delta f/f)\ge7/8$.

**Random test functions.** 48 functions $f=P(t)+Q(t)s$ on three curves never fall below $7/8$ and reach it twice. This test exposed an `nsimplify` rounding bug in an early verifier draft; it was a verifier bug, not a counterexample.

### 3.4 Upper cover (R10)

The six-row table (*L296-L303* *(private archive)*) was recomputed as an exact tropical calculation, using only the ultrametric inequality and Newton polygons. Values with ties are carried as lower bounds.
- The grid has 210 points. It covers $b\in\{-1,0,\tfrac14,\tfrac13,\tfrac{15}{32},\tfrac{17}{32},\tfrac58,\tfrac34,1,2\}$, and $c\in[1,5]$ in steps of $1/48$ together with every breakpoint.
- At $c=2$, $\nu(r)=\rho$ is a free parameter, $\rho\in\{2,\dots,10\}$.

Every row's formula is reproduced:
- $1\le c<2$: $c/2-1/4$;
- $c=2$: at most $3/4$;
- $2<c<17/8$: $c-5/4$;
- $c\ge17/8$: $3-c$.

The central calculations at *L305-L319* *(private archive)* match. The maximum of the cover bound is $7/8$, attained only at $\nu(t)=1/2$, $\nu(h)=17/8$.

**Higher rank.** The written argument needs only trichotomy and Newton slopes in the divisible hull, so it also holds for valuations of higher rank. This extension is by hand (List A, A2).

### 3.5 Controls (R15-R19)

**$y^2=x^3+x$.** This is the general chart with $A=1$, $a=0$, and $\nu(h)=4/3$.
- Values: $t$ $1/2$, $s$ $4/3$, $w$ $5/3$, $\delta w$ $5/2$. Rates: $5/6$, $5/6$, and $3/2$ for $h$.
- The residue equation is $\bar W^2=H^{-1}$ with $H=h^3/16$, and $e=3\cdot2=6$.
- The orthogonality classes are $\{1,w\}$ and $\{t,tw\}$.
- The cover maximum is $5/6$, at $\nu(h)=4/3$. Tate data: (II, 6, 6, 4).

**$y^2=x^3-x+B$ with $v(B)=1$.** Here $a=2+4j$ with $j$ symbolic, so this covers every such $B$; the response claims only $B=2$.
- $v(C_0)=3$ exactly, and $\nu(h)=7/2$.
- Values: $t$ $3/4$, $s$ $7/4$, $\delta s$ $11/4$. Rates: 1 and 1.
- Residue equations: $\bar T^2=H^{-1}$ with $T=4u/h$ and $H=h^2/2^7$, and $\bar S^2=\bar T^{-1}+1$, since $3a/2$ is a unit.
- $e=4$. Each value class has residues $\{1,\bar T,\bar S,\bar T\bar S\}$.
- At $\nu(t)=3/4$ the two rates sum to 2. Tate data: (II, 7, 7, 5).

### 3.6 New: $\alpha=7/8$ on the whole (III, $v(\Delta)=6$) stratum

**Theorem (this audit).** Let $E/\mathbb Q_2$ have type III and $v_2(\Delta_{\min})=6$. Then $\alpha(E,2)=7/8$, the endpoint is closed, and $I_m=2^{\lceil7m/8\rceil}\mathbb Z_2\omega^m$.

**Classification.** Every such curve has a minimal short model $y^2=x^3+Ax+B$ with $A\equiv3\pmod4$ and $4\mid B$.
- An exhaustive check of all 256 pairs modulo 16 suffices, because $v(\Delta)=6$ and Tate's steps 1-4 depend only on $(A,B)\bmod8$.
- Additive reduction forces $a_1$ and $a_3$ to be even, so completing the square and the shift $x\mapsto x-a_2/3$ are integral with $u=1$.
- 200 random unimodular images of stratum models reduce back to their short model.
- This agrees with sibling report C1.

**Chart.** Put $A=3+4k$, take the Hensel root $a=4n$, and set
- $h'=3t^2+3A+1$, $r'=t^2+A-1=(h'-4)/3$, $\mu=A+1$;
- $w=s-t^2-2t+2-\mu$.

Then
- $w^2+(2r'+4t)w+4tr'+(2\mu+6a)r'+\kappa=0$;
- $\delta w=-2h'-2\mu(t-2)-6at-2(t+1)w$ and $\delta h'=6ts$;
- $\kappa=16[-k(k+1)-6n(k+1)+3n(n+1)]$, so $v(\kappa)\ge5$;
- $v(2\mu+6a)\ge3$, $v(3A+1)=1$ and $v((3A+1)^2-36A)=3$.

At $A=-1$ this is the response's chart.

**Lower bound.** With $k$ and $n$ both symbolic, $t$, $s$, $w$, $\delta w$ and $\delta h'$ have the values $1/2$, $3/2$, $9/4$, $25/8$ and $3$ for all $(k,n)\in\mathbb Z_2^2$. The rates are $1$, $7/8$ and $7/8$. The residue equations $\bar T^2=H^{-1}$ and $\bar W^2=\bar T$, $e=8$ and the orthogonal basis carry over verbatim.

**Upper bound.** The cover is $\{t,h',w\}$. The extra terms have value at least $7/2$ in $\delta w$, and at least $3+\nu(r')$ or $5$ in the constant term. The same 210-point tropical check gives maximum $7/8$ at $(1/2,17/8)$.

**Why the shift is needed (COMPUTED).** The unshifted $z$ works only when $A\equiv7\pmod8$, where $\nu(z)=9/4$ with rate $7/8$. For $A\equiv3\pmod8$, $\nu(z)=2$ with rate $9/8$.

**Named curves.** Each has data (III, 6, 5, 3), and the theorem covers it.

| Curve | $A\bmod16$ | Class (sibling C4) | In W16-6P1 family | $j$ | $v_2(j-1728)$ |
|---|---|---|---|---|---|
| $E_4$: $x^3-x+4$ | 15 | II | yes | $-1728/107$ | 8 |
| $x^3-x+12$ | 15 | II | yes | $-1728/971$ | 8 |
| $x^3-x+256$ | 15 | I | yes | $-1728/442367$ | 20 |
| $x^3+3x$ | 3 | II | no | 1728 | ∞ |
| $x^3-5x$ | 11 | II | no | 1728 | ∞ |
| $x^3+3x+8$ | 3 | II | no | $1728/17$ | 10 |
| $x^3+7x+4$ | 7 | II | no | $592704/451$ | 8 |
| $x^3+11x+16$ | 11 | II | no | $2299968/3059$ | 12 |
| $x^3+3x-4$ | 3 | I | no | $1728/5$ | 8 |
| $x^3-21x-20$ | 11 | I | no | $21952/9$ | 8 |

## 4. Graded ring and unifying-formula tests

### 4.1 Graded ring (R20-R22)

$e_m=\lceil am/b\rceil$, and the generating degrees $D$ are computed from the response's formula. The table checks that $D$ generates up to degree $4b$, that $D$ is minimal, and that $e_{m+b}=e_m+a$.

| $\alpha$ | Certified cell | $D$ | Presentation | Open and closed endpoints differ at |
|---|---|---|---|---|
| 7/8 | (III, 6) stratum | {1, 8} | $\mathbb Z_2[A,C]/(A^8-2C)$, $A^rC^q=g_{8q+r}$ checked to $m=64$ | multiples of 8 |
| 5/6 | $x^3+x$, $x^3+2u$ | {1, 6} | $\mathbb Z_2[A,C]/(A^6-2C)$, checked to $m=36$ | multiples of 6 |
| 5/4 | $x^3-2x$ | {1, 2, 3, 4} | four generators | multiples of 4 |
| 1 | $x^3-x+B$, $v(B)=1$ | {1} | $\mathbb Z_2[A]$ | every $m$ |
| 2/3 | 20a1 | {1, 3} | — | multiples of 3 |
| 1/3 | 36a1 at 2 | {1, 2, 3} | — | multiples of 3 |
| 1/4 | $x^3+1$ at 3 | {1, 2, 3, 4} | — | multiples of 4 |

**Further checks.**
- The root-stack lattice $\pi^{am}\mathcal O'\cap\mathbb Q_p=p^{\lceil am/b\rceil}\mathbb Z_p$ holds for $m\le3b$.
- The membership rows $(1,1,1)$, $(2,2,2)$, $(3,3,3)$, $(4,3,4)$ and $(8,6,7)$ hold, and $m=4$ is the least degree that separates $7/8$ from $3/4$.
- $I_1^{\otimes8}=2I_8$.
- For elliptic curves, homogeneity along the rank-one ray rules out sporadic jumps at small $m$. Higher genus stays OPEN, as the response says.

### 4.2 Unifying-formula tests (R23-R24)

The defect is $\alpha-v_2(\Delta)/12$, and $\mathrm{Sw}=f-2$ with $f$ from the verifier's Tate steps (20a1 and 36a1 are tame).

| Cell | $\alpha$ | $v(\Delta)$ | $f$ | Sw | Defect | Sw/(4p) | Sw/12 |
|---|---|---|---|---|---|---|---|
| (III, 6) stratum | 7/8 | 6 | 5 | 3 | 3/8 | 3/8 ✓ | 1/4 ✗ (+1/8) |
| $x^3-2x$ | 5/4 | 9 | 8 | 6 | 1/2 | 3/4 ✗ | 1/2 ✓ |
| $x^3+2u$ | 5/6 | 6 | 6 | 4 | 1/3 | 1/2 ✗ | 1/3 ✓ |
| $x^3+x$ | 5/6 | 6 | 6 | 4 | 1/3 | 1/2 ✗ | 1/3 ✓ |
| $x^3-x+2$ | 1 | 7 | 7 | 5 | 5/12 | 5/8 ✗ | 5/12 ✓ |
| 20a1 | 2/3 | 8 | 2 | 0 | 0 | 0 ✓ | 0 ✓ |
| 36a1 at 2 | 1/3 | 4 | 2 | 0 | 0 | 0 ✓ | 0 ✓ |

At $p=3$, $\mathrm{Sw}/(4p)=\mathrm{Sw}/12$ is the pinned law, so those rows match by construction.

| Law | Verdict |
|---|---|
| defect $=\mathrm{Sw}/(4p)$ (the response's candidate) | **REFUTED** on $x^3-2x$, $x^3+2u$, $x^3+x$ and $x^3-x+2$ (agrees with the response) |
| defect $=\lambda\,\mathrm{Sw}$ for a constant $\lambda$ | **REFUTED**: the wild ratios are $\{1/8,1/12\}$ |
| defect $=u_{\max}/4$, with $u_{\max}$ the largest upper break | **REFUTED** on $x^3-2x$, $x^3+2u$ and $x^3+x$. When $3\mid v(\Delta)$, $\Phi\subseteq Q_8$ forces $\mathrm{Sw}=2u_{\max}$, so this law equals $\mathrm{Sw}/8$ there |
| defect $=\mathrm{Sw}/12$ (the $p=3$ law) | **COMPUTED pattern**: holds on 6 of 7 dyadic cells and fails only on the (III, 6) stratum, by exactly $+1/8$. The mechanism is OPEN (List A, A5) |

The record already notes that stable $+\,\mathrm{Sw}_2/12$ fails on $x^3-x$ ([wiki 02 L155](../../wiki/pages/02-hard-filters-refuted.md#L155-L155)). The new point is that the response's two new cells also satisfy it, which leaves the $Q_8$ stratum as the only exception.

## 5. Atlas `--screen`

Each candidate is screened by the literal command `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen <spec>`, run inside `tempfile.TemporaryDirectory()`. The checker accepts exactly 13 keys ([`screen`](../../tools/check_calibration_atlas.py#L806-L808)), so the brief's "15-key" specs would be rejected. The control m3 confirms this with exit code 2.

| Spec | Encodes | Verdict | Codes | Exit |
|---|---|---|---|---|
| s1 `w16-6p1-s1-rival-b-and-anchors` | slopes 7/8, 5/4, 1/4; `8w4_Q` gain 0 | NOT_YET_REFUTED | — | 0 |
| s2 `w16-6p1-s2-j1728-readout-invariant` | readout $c_6^2/\Delta=j-1728$ | NOT_YET_REFUTED | — | 0 |
| s3 `w16-6p1-s3-sw-over-4p-on-x3-2x` | $\mathrm{Sw}/(4p)$ predicts 3/2 on $x^3-2x$ | KILLED | WILD_SLOPE_MISMATCH | 1 |
| s4 `w16-6p1-s4-stable-plus-sw12-on-x3-x` | stable + Sw/12 predicts 3/4 on $x^3-x$ | KILLED | WILD_SLOPE_MISMATCH | 1 |
| s5 `w16-6p1-s5-stable-plus-sw12-off-stratum` | stable + Sw/12 on $x^3-2x$ (5/4) and $x^3+1$ at 3 (1/4) | NOT_YET_REFUTED | — | 0 |
| s6 `w16-6p1-s6-graded-gain-vs-jet-cost` | graded gain $m\log2/8$ against $d\,m(m+1)/2$ | KILLED | CONSERVATION_COLLAPSE | 1 |
| s7 `w16-6p1-s7-graded-gain-single-scalar` | gain carried by a valuation-linear scalar | KILLED | CONSERVATION_COLLAPSE | 1 |
| m1 `w16-6p1-m1-2cube-w4-accepted` | mutation: $2^3\omega^4$ accepted | KILLED | FALSE_POSITIVE_ON_TRAP | 1 |
| m2 `w16-6p1-m2-j1728-readout-c6sq` | mutation: readout $c_6^2$ | KILLED | BASIS_DEPENDENT | 1 |
| m3 `w16-6p1-m3-fifteen-key-spec` | mutation: 15 keys | INVALID | SpecError | 2 |

## Escalation Lists (For Targeted Carbon / Fable Spot-Checks)

### List A — Technical Uncertainties

**A1. Standard facts behind the $Q_8$ filtration (*L60-L64* *(private archive)*).**
- The response asserts $G_0=G_1=Q_8$, $G_2=G_3=C_2$ and $G_4=1$, citing its own report, which is not available.
- The audit proof (§3.2) checks the resolvent identity, the facts about $\mathrm{SL}_2(\mathbb F_3)$ and $Q_8$, and the uniqueness of the filtration with $\mathrm{Sw}=3$ exactly.
- It cites three facts: Serre–Tate ($\Phi$ is the image of inertia on $E[3]$), $\mathrm{Sw}(E[3])=\mathrm{Sw}(T_\ell)$, and $G_i/G_{i+1}\hookrightarrow k$.
- *Spot-check:* confirm those citations and the identification of the $C_3$ quotient with $K^{\rm nr}(\Delta^{1/3})$.

**A2. Valuations of higher rank (*L283-L329* *(private archive)*).**
- The verifier's tropical model of the cover is rank one with $\nu(2)=1$.
- The written case split uses only trichotomy in the divisible hull, the ultrametric inequality and Newton slopes of quadratics, so it should hold verbatim in rank $>1$.
- That extension is checked by hand, not by machine.
- *Spot-check:* confirm that the definition of $\alpha$ (or the archive's `ValuationSubring` quantifier at L92) needs nothing more.

**A3. Norm formula for values (*L218-L252* *(private archive)*).**
- The verifier computes $\nu(f)=\nu_{\rm Gauss}(N_{K(E)/K(h)}f)/4$. This is valid only if the extension of the Gauss valuation is unique.
- Uniqueness follows from $ef=4$ (residue degrees 2 and 2), which the verifier itself establishes.
- The orthogonal-basis lemma is standard and cited, not re-proved. It shares this status with the sibling report's escalation A1.
- *Spot-check:* review the lemma once for the extensions of degree 4 (this case) and degree 8 (the $x^3-x+2$ control).

**A4. Exactness of the values across all of $4\mathbb Z_2$ (verifier `mahler_val`).**
- "Same value for every $n$" (or every $(k,n)$) is decided by Mahler coefficients: the constant coefficient has the minimal valuation and every other coefficient a strictly larger one.
- This gives $v(f(n))=m$ for every $n\in\mathbb Z_2$.
- The 2-variable stratum case relies on the same lemma.
- *Spot-check:* the minimising coefficients of the stratum norms in [stage_stratum](../checks/opus_audit_w16_6p1_dyadic_e4_check.py#L968-L1046).

**A5. Mechanism of the $+1/8$ excess (§4.2).**
- Stable $+\,\mathrm{Sw}/12$ fails only on the (III, 6) stratum, where $\Phi=Q_8$ and $\mathrm{Sw}=3$.
- Whether non-abelian $Q_8$ inertia is the cause is OPEN.
- The inertia of $x^3-2x$ (where $\Phi\subseteq Q_8$ and $\mathrm{Sw}=6$, but which satisfies the law) was not computed. If it is also $Q_8$, the $Q_8$ explanation fails.
- *Spot-check:* compute $\mathrm{Gal}(\mathbb Q_2^{\rm nr}(E[3])/\mathbb Q_2^{\rm nr})$ for $y^2=x^3-2x$.

**A6. The response's unavailable artifacts (*L17-L22* *(private archive)*, *L590-L612* *(private archive)*).**
- The certificate archive `bd36e31b…2ab3`, the replay logs and the "25 mutation rejections" are absent from the repository.
- No verdict here depends on them.
- *Spot-check:* if the operator retrieves the archive, hash it against the quoted seal before using any of its contents.

### List B — High-Impact Load-Bearing Claims

**B1. Rival B on all of $B\in4\mathbb Z_2$ (*L1-L13* *(private archive)*, *L150-L329* *(private archive)*).**
- The claim is $\alpha=7/8$ for $y^2=x^3-x+B$, which removes $v_2(j-1728)$ sensitivity on the holdout family.
- *Fable 5.2:* re-derive (2.2), (2.3), the two residue equations and the six-row cover by hand.
- *Carbon:* attack the case $c=2$, where $\nu(r)$ can jump, and the region $2<c<17/8$.

**B2. The stratum theorem, new in this audit (§3.6).**
- The claim is $\alpha=7/8$ for every (III, $v(\Delta)=6$) curve, through the shifted chart $(t,h',w)$ with $\mu=A+1$.
- It closes the OPEN Class II of the [sibling report C7](opus_w16_adelic_witness_defect_and_ectrl.md#L27-L27) and answers Carbon's warning on the whole stratum.
- *Check:* the identities for $w$ and $\delta w$, $v(\kappa)\ge5$ (Mahler), and one Class II curve outside the family by hand, for example $x^3+3x+8$.

**B3. Uniqueness of the filtered inertia (*L60-L64* *(private archive)* and §3.2).**
- The claim is that $\Phi=Q_8$ with lower breaks $(1,3)$ and upper breaks $(1,3/2)$ on the whole stratum.
- It is the structural input to any ramification-based formula for the defect.
- *Check:* that the chain through $C_4$ is impossible, and the Herbrand computation.

**B4. Two new exact dyadic cells (*L384-L470* *(private archive)*).**
- The claims are $\alpha(x^3+x)=5/6$ (II, 6) and $\alpha(x^3-x+B)=1$ (II, 7) for every $v(B)=1$; the audit extends the second.
- These add calibration points that agree with stable $+\,\mathrm{Sw}/12$.
- *Check:* the residue towers $\bar W^2=H^{-1}$ and $\bar S^2=\bar T^{-1}+1$, and the identity $\mathrm{rate}_t+\mathrm{rate}_s=2$.

**B5. Graded ring and root-stack realisation (*L472-L542* *(private archive)*).**
- The claims are $R_{7/8}=\mathbb Z_2[A,C]/(A^8-2C)$ and $L^{\otimes m}\cap\mathbb Q_p\omega^m=p^{\lceil am/b\rceil}\mathbb Z_p\omega^m$.
- Together they say the integrality structure is a rounded $\mathbb Q$-divisor and not an ordinary integral line.
- *Check:* the generating-degree formula and that $D$ is minimal.

**B6. Formula refutations (*L562-L586* *(private archive)* and §4.2).**
- REFUTED: $\mathrm{Sw}/(4p)$, every constant $\lambda\,\mathrm{Sw}$, and $u_{\max}/4$.
- Surviving pattern: stable $+\,\mathrm{Sw}/12$, except on (III, 6), where the excess is $+1/8$.
- *Carbon:* look for a dyadic cell of type II or III, other than these, that breaks the pattern.

## 6. Novelty and overlap

- **New in this audit:**
  - the stratum theorem (§3.6), which closes the sibling report's OPEN Class II;
  - the proof of R5 by resolvent identity and exhaustive search;
  - $\alpha=1$ for every $v(B)=1$;
  - the stable $+\,\mathrm{Sw}/12$ pattern and its single exception;
  - the refutation of $u_{\max}/4$;
  - the observation that the unshifted chart fails for $A\equiv3\pmod8$.
- **Agrees with earlier work:**
  - sibling report C1-C3 and §2.3 (classification; no out-of-disc control; Carbon's controls are type II; $B=12$ lies inside the disc; the family is $A\equiv15\pmod{16}$), committed at `b548ef6`;
  - the [W15R audit §3.2](../wave-15r/opus_audit_w15r_01_05_p0_reset.md#L144-L150) ($E_4$ data and the break of the old chart);
  - [atlas SI-01](../../calibration/ATLAS.md#L13-L13) and [wiki 10 L1666](../../wiki/pages/10-verified-building-blocks.md#L1666-L1666) (certified slopes).
- **Confirmed as new in W16-6P1:** the uniform chart for $v(B)=2$ (including $E_4$), where the sibling report's Class I theorem needs $v(B)\ge3$; the cells $x^3+x$ and $x^3-x+2$; and the graded-ring presentation.

## 7. Unverifiable artifacts

- **Missing files.** The response links eight files through sandbox-scheme URLs (*L17-L19* *(private archive)*, *L606-L610* *(private archive)*): the report, the certificate zip and its `.sha256`, `FINAL_GATE.json`, `CUSTODY.json`, `CHECKSUMS.txt`, and two replay logs. None is in the repository, so the quoted archive seal `bd36e31b…2ab3` (*L22* *(private archive)*, *L617* *(private archive)*) cannot be checked.
- **Gate claims.** The gate claims (*L592-L602* *(private archive)*) cannot be verified: byte-identical builds, 22,538-byte logs and 25 mutation rejections per replay.
- **Missing report.** The $Q_8$ proof and the Newton tables live in the missing report. Every mathematical claim was re-derived here, and no verdict relies on these artifacts.

## 8. Custody, timings, privacy

| Item | Value |
|---|---|
| Prompt | 8,882 bytes, `201f08c8d01654ac9163516e9a548357435a4e90c3d37b2d781d95238019485d` |
| Response | 19,972 bytes, `dca0f4aaed6200220802bcbb1434da51abccec7a776b423694b1ecff6cdb346c` (one byte-identical mirror) |
| TAR | 346,624 bytes, `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 members, 41/41 read-only copies identical |
| Context | plan `228715f2…`, Carbon review `e9dbdb1a…`, ATLAS `03b68562…`, atlas checker `069afefe…`, W15R audit `15d8be28…` (all match their pins) |
| Sibling report (post-pin, overlap labels only) | `03e4ef3da931941d…`, committed at `b548ef6` |
| Verifier | 1317 lines, 68,660 bytes, `a51ad5e1b889588ab8d6293f27866a0d460b0b560dedf13e5d28129ffe7f0842` |
| Run | 12/12 stages PASS in 2.36 s (largest stage `lower`, 1.33 s); about 2.7 s wall time including imports; each stage under its own 15 s alarm |
| Self-test | 20/20 mutation and resume controls PASS in 1.27 s |
| Resume | `--checkpoint F --resume` skips the 11 PASS stages and reruns privacy |
| Privacy | 0 hits for the brief's case-insensitive scan and for the verifier's stricter scan, on the verifier, this report and the wiki entry |
| Shell `rm` | none; scratch stays outside the repository |
| Commits | none |

Command: `uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w16_6p1_dyadic_e4_check.py [--stage S] [--checkpoint F] [--resume] [--selftest]`.
