# Wave 20 · Round 5 · Fixed receiver, logarithmic descent and the two virtual poles

12 December 2026 · Independent mathematical audit of W20-BIG2-TURN2 · [standalone verifier](../checks/astra63_w20_r5_big2_turn2_audit_check.py) · **Gate C 0/6; research leverage HIGH.**

**Decision.** Accept Theorem 2.1 for the entire unmarked holomorphic family, not just the displayed frame. It converts the fixed-curve problem to the stated arithmetic height inequality; it does not prove that inequality. The all-valuation descent also survives. The finite saturation argument needs only extensions of a **Gauss** valuation. For general compatible valuations the conclusion with `S dt` is false.

**Independent gains.** Replace the comparison constants $(8,184)$ by $(20/3,3/2)$; allow rational marks at an explicit height price; extend the residue-$p$ descent to nonnormal degree $p$. For the **rank-four** virtual square the certified height goes from 321 to **15**, not to be confused with the much lower pole of the rank-two quotient. The connected packet's quadratic rank is exactly **8191**, not 6142: even its added orbit alone fills every quadratic jet through the cutoff.

## 1. Claim ledger and custody

Tally: **31 tests: 24 VERIFIED, 4 QUALIFIED, 3 REFUTED**. A5 is a hostile strengthening, not an error in the book. C8 distinguishes the shorthand in the response from a correct lower certificate. C10 tests an external repair, not a claim by the book. The qualifications identify what may be imported; this is not a verdict on every one of the 203 research records.

| ID | Claim tested | Verdict | Finding |
|---|---|---|---|
| A1 | Ch. 106 §2, full section space | VERIFIED | Both infinities needed, including $m=1,2$. |
| A2 | §3, literal mass | VERIFIED | Both sheets, planar area, no factor of two from complex places inside the integral. |
| A3 | §3, coefficient and evaluation constants | VERIFIED | $143,369,1476,23,46$ correct. |
| A4 | §4, saturation at every extension of Gauss | VERIFIED | Conjugate membership works even if the valuation is fixed. |
| A5 | Replace Gauss by every compatible valuation and keep $S\,dt$ | REFUTED | Composite valuation at $t=0$; see §2.3. |
| A6 | Chs. 68, 106, lower family | VERIFIED | Ordered-group proof and independent real-period majorants. |
| A7 | Thm. 2.1, both bounds and all parameters | VERIFIED | Product formula, nonzero and support binders included. |
| A8 | Free constants, unmarked fixed receiver, all later base changes | VERIFIED | Ground degree only. Not the all-curve Ackermann assertion. |
| A9 | Ch. 107 §4, power descent | VERIFIED | Exact scaling, even with marks. |
| B1 | Ch. 50, cyclic prime descent including dependent defect | VERIFIED | Uses the published differential presentation, not a finite test. |
| B2 | Tame step and tower price | QUALIFIED | Product is sufficient, not generally minimal; do not infer tameness just from nonnormal global degree. |
| B3 | Global $C_{\rm all}(n)\mid216n^2$ | VERIFIED | Primitive generic image, arbitrary valuation. |
| B4 | Ch. 53 §7, sharp global eleven exponent | VERIFIED | Pull up for the lower obstruction, not down through wild constants. |
| B5 | Affine $c_{\rm aff}(n)\mid108n$ and exact odd prices | VERIFIED | Raw coefficient closure, not the split model or the localized open. |
| B6 | Ch. 104, $27\tau_0$ sharp | VERIFIED | Two log charts plus the independent Gauss obstruction. |
| B7 | Chs. 57–58, first three-adic collision | VERIFIED | Tame quartic, integral tangent quotient; 9 already works on the critical node chart. |
| B8 | Chs. 51, 70, 107, curve specialization | VERIFIED | Ordinary regularity required; no factorial. |
| B9 | Chs. 65–66, degree 192 | VERIFIED | Full marker witness, $pF_0$ an $S$-unit, dyadic support; telescope by Galois steps. |
| B10 | Ch. 67, no nonconstant Fermat quartic map | VERIFIED | Geometric characteristic zero; correspondence survives. |
| C1 | Ch. 72, actual $\theta$ pole below 19.5 | VERIFIED | Weighted residue, not ordinary, not an isolated pair. |
| C2 | Ch. 73, continuous energy gap above $1/125$ | VERIFIED | Two embeddings on one finite window, not exact Fricke. |
| C3 | Ch. 81, actual $\Theta$ pole and order inequality | VERIFIED | Endpoint cancellation essential. New cutoff in §6. |
| C4 | Meaning of $R_\Theta$ | QUALIFIED | One actual occurrence, not one above each prescribed height. |
| C5 | All scalars at 30 and 42 | VERIFIED | Exact windows 24 and 32; recurring boundary misses. |
| C6 | All three targets at 66 | VERIFIED | Window 48; a nonperiodic miss at 476. |
| C7 | Chs. 92–93, original and connected exclusions | VERIFIED | Additive failure versus canonical multiplication failure. |
| C8 | Response §6, literal equality of full quadratic rank to 6142 | REFUTED | Ch. 93 proves a minor only. True full rank 8191. |
| C9 | Identification with the Coach B1/B2 tests | QUALIFIED | Products of differentials are not products of functions; no higher-rank integral converse. |
| C10 | B2.3 repaired just by imposing the prime trace bound | REFUTED | A single bad quadratic factor at 2 passes the trace bound and integral closure. Full Weil roots are a different hypothesis. |
| D1 | Sealed package, statements and receipt bindings | VERIFIED | Exact checks before and after replay. |
| D2 | Scope of clean replay | QUALIFIED | All 16 controllers plus separate regeneration of the central analytic inputs, not a single full-mode replay of every experiment. |

**Input pins (SHA-256).** Response `a595822e0c973420f6c3cccdfcb29e85898a77c9e948c5740d30119b8c1fe2db`; package `de1ed2d9f632d0ebd5c61ca81ca4f512534cfa410d43ccaf1a2908b0ccfde82b` (17,971,901 bytes); proofbook `4d00551763adf40a996a08b1b2ac2239de21a6847d0e859f58470ed5f58bc171`; dossier `5879c19c65ae379ef0314e044bfe79195514db25972e490cd3b3bb17149c0e27`; research report `0d4478e5ed52c3914946adcc7298b85f5ccf15f610ecb315b2069721f19ec549`; final record `2c90b6c452ed47d6af4d9e43c8c5d09a9be36ae0c2cc5255197f63b2f3548fad`; manifest `ff3c0611f57f2a9b42bb88248ee51a3500385b11a260427b5a157e1605259be2`.

The *statement archive* *(private archive)* and embedded copy hash to `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The linked source below matches the member bytes. This is a mathematical type and quantifier audit, **not** a kernel check.

## 2. Re-derivation of Theorem 2.1 and Chs. 106–107

### 2.1 What the archive measures

Write $d_F=[F:\mathbb Q]$, $C_*:w^2=f=t^6+4t^4+6t^2+4$, $\eta=dt/w$, $\theta_C=t\eta$. In [the actual definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L449), `pluriformsOn` is the field-span of local coefficients times products of differentials of local functions. On a smooth curve this is exactly the regular lattice in the one-dimensional generic tensor power: a uniformizer at a closed point generates the differential line there (residue separable), and all the generators are regular. Intersection off the empty set is the global holomorphic space. `IsParameter` says the maximal ideal in that local DVR is precisely $u\mathcal O$, so $du$ is a nonzero cotangent frame. `VanishesAt` applied to $s-a$ forces actual regularity and residue $a$; $a\ne0$ is separate. At a finite place the logarithmic assertion is over **all** compatible valuation subrings, permitting one witness per subring. The zero choice of logarithm cannot witness a nonzero section.

For a fixed embedding, the subtype in `mass` counts the points over a coordinate value with the unique regular coefficient value at each such point. The map to the base fixes the embedding. There is no multiplicity for proofs, nor a quotient by complex conjugation. Outside finitely many critical values and images of poles this is a finite union of local inverse sheets. Change of variables gives $|s_u|^{2/m}dA_u=|s_t|^{2/m}dA_t$ since $s_u=s_t(dt/du)^m$; omitted values have planar measure zero. The complex volume is ordinary real two-dimensional Lebesgue measure, not $dA/\pi$. The real exponent is $2/m$, not integer division. The resulting density is measurable, including the exceptional finite set. Infinite-place multiplicities 1 and 2 enter the **outer logarithmic sum**; each required embedding separately gets mass at most one.

### 2.2 All forms and all complex points

$\operatorname{disc}(f)=-2^{16}$. At a simple branch point $\eta=2\,dw/f'$ is a unit; elsewhere on the affine curve this is immediate in $t$. At $q=1/t$, $W=q^3w\to\pm1$, $\eta=-q\,dq/W$. Thus the two infinities form its divisor. Dividing a holomorphic $m$-form by $\eta^m$ gives a regular affine function $A+wB$ uniquely. The two opposite leading signs prohibit simultaneous cancellation of a pole of degree $>m$. Conversely $\deg A\le m,\ \deg B\le m-3$ suffice. Dimensions are $2,3,2m-1$ for $m=1,2,\ge3$. At infinity the $\theta_C^m$ coefficient is $a_m\pm b_{m-3}$, with missing terms zero.

The preceding change of variables gives exactly
$$M_m=\int_{\mathbb C}\frac{|A+wB|^{2/m}+|A-wB|^{2/m}}{|f|}\,dA.$$
For $|t|\le1/2$, $|f-4|\le(1+16+96)/64=113/64$, hence $143/64\le|f|\le369/64=:B_0$. The disk is simply connected with no zero, so both analytic square roots exist there and $|w|>1$. For $|a|\le1/4$ use the radius-$1/4$ disk centered at $a$. Each sheet separately obeys $|A(a)\pm w(a)B(a)|^{2/m}\le16B_0 M_m/\pi$ by submean for a positive power of a holomorphic modulus. Raise first to $m/2$, **then** take half-sum and half-difference and divide by $w$. No triangle inequality for a quasi-norm is being invoked.

Cauchy on $|a|=1/4$ bounds the largest coefficient $H$ by $4^m(16B_0M_m/\pi)^{m/2}$, hence $M_m\ge\pi H^{2/m}/1476$. Unit mass implies $H<23^m$ since $1476/\pi<492<23^2$. For $R=\max(1,|t|)$, $|w|\le\sqrt{15}R^3$; the count is $2,3$, then $5m-7\le2^m$ (equality at 3, then the increment 5 is at most $2^m$). This proves $(46R)^m$ and the same constant in the infinity frame.

### 2.3 Gauss tests versus every compatible ring

At a finite $v$, the Gauss ring $R_v\subset F(t)$ has $\mathcal L_{R_v}=R_v\,dt$: normalize numerator and denominator separately by constants to primitive polynomials, and use $dt=t\,d\log t$ for the reverse inclusion. Every prolongation $S$ to $F(t,w)$ has $w$ a unit by monicity and Gauss value zero. Section 4 gives $2\mathcal L_S\subset S\,dt$. These particular $S$ are discrete rank one (finite index over the Gauss value group). The extension can be fiercely ramified; assuming separable residue here would be unsafe.

Apply `IsLogarithmic` at $S$ and at its image under $w\mapsto-w$; transport the latter back. In the $dt$ frame, $2^m(A\pm wB)\in S$. Hence $2^{m+1}A,2^{m+1}B\in S\cap F(t)=R_v$, coefficient by coefficient. No independence of the two valuation rings is required. At $P$ use $|w(P)|_v\le R_v(P)^3$ with $R_v(P)=\max(1,|t(P)|_v)$, so the bound is $|2|_v^{-(m+1)}R_v(P)^m$, including the leading-coefficient rule at infinity with $R_v(P)=1$.

**A5 counterexample.** Compose order at $(t,w)=(0,2)$ with any finite valuation on the residue field $F$. This compatible rank-two ring has $2/t$ of first value $-1$, so $2\,d\log t\notin S\,dt$. The arbitrary-rank theorem has right side $S\mathcal L_{S\cap F(t)}$, not $S\,dt$. The universal hypothesis permits choosing Gauss tests for an upper bound; the lower family must work at every ring.

### 2.4 Lower family: all-rank check, no numerical period guess

Use $\eta=(t/w)d\log t=(2w/f')d\log w$. At odd places the simple-root discriminant handles unit $t$ and nonunit $w$ by the second expression. For $v(t)>0$ the constant is a unit, and for $v(t)<0$ the leading term gives $v(w)=3v(t)$; the first expression works for both sections. At 2 write $v(2)=1$ as an ordered-group comparison only. For $r=v(t)\ge0$, $h=v(w)$, compare $6r,2+4r,1+2r,2$. Off $r=1/4,1/2$ the minimum is unique and $r-h\ge-1/2$. At $1/2$ the factorization $(t^2+2)(t^4+2t^2+2)$ gives $h\ge1$; if $h>1$, $v(f')=5/2$. At $1/4$ use the first formula for $h\le1$. Otherwise for $g(X)=X^3+4X^2+6X+4$,
$$9g=(3X+4)g'+4X+12$$
forces $v(g'(t^2))=3/2$, hence $v(f')=11/4$. In both exceptional cases the better coefficient has value at least $-3/4$. Multiplying by $2$ works for $\eta,\theta_C$ at every such ring; when $r<0$ use $t^2/w$ for the latter. No discretization is involved.

Here is an alternative real-period check of Ch. 68. Let $K(m)=\int_0^{\pi/2}(1-m\sin^2 x)^{-1/2}dx$ (parameter). The degree-four map $x=(1+t^2)^2,\ y=(1+t^2)tw$ to $y^2=x^3-x$ pulls $dx/(2y)$ to $2\eta$. The square period lattice has real period $\int_1^\infty dx/\sqrt{x^3-x}=\sqrt2 K(1/2)$ by the real branch substitution. Thus $M_1(\eta)=2K(1/2)^2<7$.

The map $X=t^2,Y=w$ of degree two pulls $dX/(2Y)$ to $\theta_C$. Shift $s=X+2$; the cubic is $s(s^2-2s+2)$. The positive and negative real half-lines lifted to cycles give real and imaginary periods of absolute sizes $2\cdot2^{-1/4}K((2\pm\sqrt2)/4)$ by $|s|=\sqrt2\tan^2 x$. These cycles intersect twice with equal sign (the two preimages of the cuts meet at 0 and infinity; use local square-root coordinates), hence span an index-two sublattice. Equivalently the real locus is connected, so the rectangular sublattice of primitive real and imaginary periods has index two. After the degree-two factor,
$$M_1(\theta_C)=2\sqrt2 K((2+\sqrt2)/4)K((2-\sqrt2)/4)<100/9<12.$$
The [rational check](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L86-L153) uses 96 terms of $(\pi/2)\sum_j\binom{2j}j^2(m/16)^j$ and the geometric tail, not complex period branch choices.

### 2.5 Supremum, powers, support, and ground field

Fix any allowed $u$ and $e=(\eta/du)(P)\in F^\times$, using $\theta_C$ instead at infinity. Every evaluation acquires $e^m$. Sum on the union of the assumed finite support, supports of $e,2$ and denominator places of $t(P)$, treating $0,\infty$ separately. The product formula cancels $e^m$ and $\sum_{v\nmid\infty}\log|2|_v=-d_F\log2$. Thus every family gives at most $md_F(h(t(P))+\log46)+(m+1)d_F\log2$. Parameter change also preserves mass and finite support in both directions.

Conversely choose $\eta$ for $|t(P)|_v\le1$, otherwise $\theta_C$, and always $\theta_C$ at infinity on the curve. Scale by $1/4$ at the infinite places and $2$ at finite places, then take $m$th powers. No chosen value vanishes, only finitely many finite norms differ from one, and the two complex embeddings of a complex place make the same choice. The exact sum is $md_F(h(t(P))-\log8)$. This proves nonemptiness and the two bounds, since $m+1\le2m$. Replacing $1/4$ by $3/10$ already improves 8 to $20/3$.

Ch. 107 power descent works even with marks: replace every coefficient and value by its $r$th power. Regularity of a function and of its positive power are equivalent in every smooth local ring, so the fibre sum is unchanged pointwise under $2/m\mapsto2/(rm)$. Each finite witness becomes $c^r(d\log u)^{rm}$, the exceptional support is identical, and all logs scale by $r$. Thus `CanonicalLe` at $(rm,rH)$ implies it at $(m,H)$; powers of a **single** section do not establish the premise.

[Good reduction](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L344) requires the singleton even when $\Delta=\varnothing$. Off 2 the two hyperelliptic charts, finite over the projective line, give a smooth proper model. Properness extends the point to a section, separatedness makes it closed, and its composite with projection is the identity, hence étale. The generic preimage is precisely the singleton. There is no point-dependent support. The normalized sum over dyadic primes is at most $\log2$ by $\sum e_v f_v=d_F$.

Let $d_F\le d$, $A=1+\varepsilon$. Assume $R_{\rm fixed}: h(t(P))\le A\log|D_F|/d_F+C(d,\varepsilon)$ for these **ground** points. For any [base change and point in lines 443–449](../../statements_only/statements_only/SharpMordellConjecture.lean#L443-L449), the rational ground point has fibre $\operatorname{Spec}E$, so the stated equality of centres singles out its base change. Transport the coordinates through the pullback isomorphism. Apply the uniform norm bound over $E$, but height invariance and the arithmetic hypothesis over $F$. Then
$$E_m(P_E)\le m[E:F]\big(A\log|D_F|+d\max(C(d,\varepsilon)+\log184,0)\big).$$
This suffices for every allowed $S$ by [the nonnegative support term](../../statements_only/statements_only/SharpMordellConjecture.lean#L369-L373). Conversely take $E=F$ and all dyadic primes, obtaining $h(t(P))\le A\log|D_F|/d_F+A\log2+\max(B,0)+\log8$. The conversion is exact in scope, not in optimal constants. The canonical Ackermann assertion is [lines 673–674, not 667](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L674). Neither it nor uniformity over other curves follows. The elliptic coordinate satisfies $|h(x)/4-h(t)|\le(\log2)/2$ by the two translation inequalities and squaring.

## 3. New bounds for the receiver [derived]

### 3.1 A finite loss of just one eighth

At a dyadic Gauss ring adjoin constants $b^2=6$, $c^2=-2b$, $\ell^2=-2c$, prolonging the constant valuation and taking Gauss again. Set
$$a=t^3+bt+ct^2,\qquad z=(w-a)/\ell,\qquad f-a^2=-2ct^5+4t^4-2bct^3+4.$$
The three values are $1/2,3/4,7/8$. The relation $z^2+(2a/\ell)z=(f-a^2)/\ell^2$ reduces to $\bar z^2=\bar t^5$, irreducible over the enlarged residue rational function field. Hence $1,z$ are valuation-orthogonal and $z$ is a unit. Differentiating gives
$$2\ell w\,z'=(f-a^2)'-2\ell a'z,\qquad v(z')\ge7/4-15/8=-1/8.$$
For any $x=u+vz$ over the constant-extended rational function field, normalized rational functions satisfy $\operatorname{val}(u')\ge\operatorname{val}(u)$, likewise for $v$. Orthogonality gives $\operatorname{val}(x'/x)\ge-1/8$. This is a pull-up test of the original logarithmic witness at the restricted valuation, **not** an assertion of wild descent from enlarged constants.

Thus $A+wB=(A+aB)+\ell zB$ has value $\ge-m/8$. Separating coordinates costs at most $7/8$ once: all coefficients of $A,B$ have value $\ge-m/8-7/8$. Apply this to the $r$th power of the same finite section; it is still admissible. Evaluating at the original point by §2.3, dividing the log by $r$ and letting $r\to\infty$ removes the one-time cost (it need not disappear coefficientwise). Away from 2 the original loss was zero. The global finite loss is now at most $md_F(\log2)/8$.

### 3.2 An archimedean evaluation bound without extracting coefficients

Set $U(t)=\max_\pm |A(t)\pm wB(t)|$. The logarithm is subharmonic off the branch set and extends there by local upper boundedness and continuity of the maximum (allow $-\infty$). On the outer domain including infinity, use the maximum principle upstairs for $(A+wB)/t^m$. Thus it suffices to bound $U(a)$ for $|a|\le1$. Jensen on circles about $a$ and arithmetic-geometric mean applied to the larger sheet give
$$M_m\ge 2\pi U(a)^{2/m}\int_0^\infty\frac{r\,dr}{\prod_{f(\xi)=0}\max(r,|a-\xi|)}.$$
The denominator is the geometric mean of $|f|$ exactly. Isolated zeros and branch values cause only integrable logarithms; one may omit exceptional radii. There is no global choice of square root.

Group the roots by $t^2=-2,-1+i,-1-i$. With $b_0=121/50$, $d_0=219/100$, the three pair products are at most $\max(3,b_0r,r^2)$ and twice $\max(b_0,d_0r,r^2)$ respectively, by the untruncated pair product and individual root radii. For $r\le1$ the latter two **together** cost at most $53/10$: if neither is truncated use $|a^4+2a^2+2|\le5$, otherwise one costs $\le d_0$ and the other $\le b_0$. Split the radial integral at $1,b_0/d_0,3/b_0,d_0,b_0$. The respective upper denominators are
$$3(53/10),\quad3b_0^2,\quad3d_0^2r^2,\quad b_0d_0^2r^3,\quad b_0r^5,\quad r^6.$$
Using $\log(h/l)\ge2(h-l)/(h+l)$ for $h\ge l>0$, the integral is at least $J=481352242282997913785/5560659371178745177113$, so $2\pi J>.54$. Since $2^{1/4}<6/5$, $2^{1/8}/\sqrt{2\pi J}<3/2$. Combining with §2.5 gives for every number field $F$, every $P\in C_*(F)$ and every integer $m\ge1$
$$\boxed{h(t(P))-\log(20/3)\ \le\ E_m(P)/(md_F)\ \le\ h(t(P))+\log(3/2).}$$
In particular the forward conversion may use $B=d\max(C+\log(3/2),0)$. No optimality claimed.

### 3.3 A priced extension to all rational marked sets on this curve

Let $T$ consist of $n$ distinct rational marks off $P$ (the card-equals-degree case). Let $\delta=1$ if another point over $t(P)$ is marked, otherwise zero. For each mark $Q$ put $b_Q=1$ except that this one opposite point, if present, has $b_Q=3$. Then every **literal** family in degree $m$ satisfies
$$\boxed{\frac{E_m(P,T)}{md_F}\le (1+n+2\delta)h(t(P))+\sum_{Q\in T} b_Q h(t(Q))+\log\big((5/2)3^n7^\delta\big).}$$
Here the supremum uses the same parameter convention. This is a uniform norming theorem with explicit marked heights, **not** a discriminant estimate. The following proof includes sections with poles; using only holomorphic test sections would miss the issue.

At each finite place compose order at a mark with its residual place. A logarithmic differential has at most a simple pole there, and an integral coefficient has nonnegative first value. Thus the section has pole order $\le m$. At each complex embedding a pole of order $j$ has density comparable to $|z|^{-2j/m}dA_z$, so $j<m$. For $t(Q)\ne t(P)$ take $D_Q=t-t(Q)$ if $Q$ is finite and $D_Q=1$ if $Q$ is at infinity. For a finite opposite point take $D_Q=w-w(Q)$; at opposite infinities use $D_Q=w-\operatorname{sign}(W(Q))t^3$, where $W(Q)=\pm1$. In every case $D_Q\eta^{b_Q}$ vanishes at $Q$ and not at $P$. In particular it is not legitimate to clear an opposite point by $t-t(P)$ and then divide by zero.

Write $D=\prod D_Q$, $k=1+\sum b_Q$. For each section $\sigma$ put $H=(\sigma/\eta^m)D^m$; $H\eta^{km}$ is holomorphic. In the Gauss test of §3.1 the extra factor costs at most $\prod R_v(Q)^{mb_Q}$, using $R_v(\infty)=1$. The same argument with powers gives this price after evaluation with no coordinate-change loss. This does **not** assume that the auxiliary sections are themselves logarithmic everywhere. At $|t|\le2$ one has $|w|\le\sqrt{156}<13$, hence $|D|\le3^n7^\delta\prod R_v(Q)^{b_Q}$. Apply §3.2 to $H$ with exponent $2/m$ on circles of radii at most 1: the original density dominates the new one divided by this last bound squared. The radial factor is at least $\pi/(3\cdot53/10)$; outside the unit disk use $H/t^{km}$. The combined constant is $2^{1/8}\sqrt{(159/10)/\pi}<5/2$.

Finally divide by the nonzero values of the auxiliary sections in the fixed frames at $P$. Their logarithms cancel globally, as does the original parameter factor. This proves the formula and transports to all base extensions. Its linear coefficient and marked heights are real costs; one cannot just omit them.

## 4. Primitive logarithmic descent and the cyclotomic prices

### 4.1 The degree-prime statement and an extension

Work in characteristic zero and write $\mathcal L_R=\sum_{x\in K^\times}R\,d\log x\subset\Omega_{K/\mathbb Q}$. Ordinary transitivity before generic passage uses **$\mathbb Z$**, not a fictitious $\mathbb Q$-algebra structure on a mixed-characteristic ring. Extensions of valuation rings here are local and faithfully flat (torsion-free over a valuation ring). Generic differentials embed after algebraic extension in characteristic zero. Henselization preserves the value group and is ind-étale: normalize by a constant of the same value, then differentiate the unit. Hence logarithmic base change there is exact and membership descends. A cyclic prime extension locally splits or retains prime degree.

For henselian cyclic degree $p$ and residue characteristic $p$, the three possibilities for $efd=p$ are as follows.

* $e=p$: choose $\pi$ of nontrivial value coset. For $H=X^p+\sum_{i<p}a_i X^i$ minimal, $v(a_0)=p v(\pi)$. Terms of $\pi H'(\pi)$ occupy distinct cosets; its value is their minimum. Then $p\,d\log\pi=-\sum_i[p a_i\pi^i/(\pi H'(\pi))]d\log a_i$ (skip zero coefficients). For $i>0$ compare to $i a_i\pi^i$, for $i=0$ to $p\pi^p$. Every ratio is integral. Each expansion $x=\sum c_i\pi^i$ has integral $c_i\pi^i/x$, giving the result for $d\log x$.
* $f=p$: a unit $\beta$ lifting a residue generator gives a valuation basis, by reducing any putative cancellation at the least coefficient value. Thus $S=R[\beta]$. Divide the derivative by a coefficient of least value: its nonzero reduction of degree $<p$ cannot vanish at $\bar\beta$. The leading derivative coefficient is $p$, hence $p\Omega_{S/R}=0$. For separable residue no scalar is needed. Equal value groups reduce logarithms to ordinary derivatives of units plus base logarithms.
* Immediate defect: after tame adjunction of $\mu_p$, apply Cutkosky–Kuhlmann–Rzepka, *On the computation of Kähler differentials and characterizations of Galois extensions with independent defect*, Theorem 1.2 and (4), arXiv:2305.10022, DOI 10.1002/mana.202300532. The hypothesis is a Galois **defect extension of prime degree**, with roots of unity in mixed characteristic; it does not assume independent defect. In $\Omega_{S/R}\simeq I/I^p$, $I$ contains $(\sigma b-b)/b=\zeta_p-1$ for a Kummer generator. Therefore $pI\subset I^p$. Equal-group normalization finishes both defect types. This is an external theorem, not proved by the package scripts.

For a tame extension first lift the separable residue extension étale-locally. Over this inertial base, representatives of value cosets form a valuation basis by defectlessness. For each representative $x$ of coset order $j$, scale $x^j$ by a base element of the same value, then by a base unit of the same residue. The quotient is a principal unit and has a $j$th root by Hensel since $j$ is invertible. Divide $x$ by that root. Its new $j$th power is in the base, so its logarithm costs nothing. This proves exactness, including the adjunction and descent of $\mu_p$. The argument that all $i<j$ are units at a tame step would be false.

**Strengthening.** For *any* degree-$p$ extension in residue characteristic $p$, pass to a local factor after henselization and take its normal closure, group $G\le S_p$. A Sylow $p$-subgroup has order at most $p$. Its fixed field has degree prime to $p$, hence tame over the henselian base by the fundamental equality and the $p$-power defect. Above that field use the cyclic theorem once. Pull the original logarithms up and descend membership by faithful flatness. Thus $p\mathcal L_S\subset S\mathcal L_R$ without global normality. Sharpness, even cyclic, follows at Gauss from $t=\beta^p$ over $\mathbb Q(\zeta_p)$: $dt=p\beta^{p-1}d\beta$, and independently in degree $r$ the price is $p^r$.

**Qualification B2.** Tower factors multiply as upper bounds, not equalities (unramified steps may cost nothing). In *different* residue characteristic a nonnormal prime degree alone need not give a tame local factor. For $t=-x^2(x+1)/2$, a degree-three rational map, take the dyadic Gauss place of $t$ and a root with $v(x)=1/2$ by the Newton polygon. Then $d\log t=(3x+2)d\log x/(x+1)$, the multiplier has value $1/2$, and $d\log x\notin S\,dt$. This does not affect the cyclic steps of the book.

### 4.2 Three different integral domains of validity

Write $F_0=s^3-27p$, $Q(X)=X(s-X)^2-4p$, $\omega=dp^3-ps\,dp\,ds^2+2p^2 ds^3$, $\tau_0=\omega/(p^2F_0)$, $\tau=\tau_0/V$. Here $p$ is a coordinate, $n\ge3$ the conductor, and $V$ the norm of $v(z)$ with $zv(z)^2\equiv Q(z)\pmod{\Phi_n}$. With roots $\xi_j$, $Y_j^2=\Phi_n(\xi_j)$, the resultant gives $\prod Y_j^2=V^2$ (even cyclotomic degree, norm of $z$ one). Choose signs with product $V$. The product of $4dp-2\xi_j(s-\xi_j)ds=Q'(\xi_j)d\xi_j$ is $64\omega$, and $\prod Q'=-16pF_0$, $\prod\xi_j=4p$. Hence $\tau=-\prod d\xi_j/(\xi_jY_j)$ in the symmetric algebra, **not** an exterior volume form.

**Base and unit-$V$ locus.** Put $u=s^3/(27p)$, $L=d\log p$, $D=d\log u$. Substitution $3ds/s=L+D$ gives
$$27\tau_0=-L^3+\frac{u}{u-1}D^2(3L+2D).$$
If the fraction is nonintegral use $D=((u-1)/u)d\log(u-1)$ twice. At the 3-Gauss chart $s=3x$ the $dp^3$ coefficient is exactly $1/(27p^2(x^3-p))$ in the free primitive frame $dx,dp$. Thus 9 fails. The marked lift is étale there: $p$ is transcendental residually, every marker radicand a unit, square roots lift across the nilpotent residue ideal and multiplication by $2v$ is invertible. No loss of the lower obstruction.

**All valuations.** Write $k_\ell=v_\ell(n)$ and $\kappa=\max(k_2-1,0)$. The verified sufficient scalar is
$$C_{\rm all}=2^{3+\lceil3\kappa/2\rceil}3^{3+\lceil3k_3/2\rceil}\prod_{\ell\mid n,\ \ell\ge5}\ell^{\lceil3k_\ell/2\rceil}\mid216n^2.$$
At odd $\ell$ normalize comparisons by $v(\ell)=1$ in the divisible hull. For $Y^2=\Phi_n(X)$ use $Y^{-1}d\log X$ when $v(\Phi_n(X))\le k=k_\ell$; poles and nonunits cost nothing by monicity or the unit constant. If the value exceeds $k>0$, the nearest root is uniquely closer than depth $h=1/(\ell-1)$: the derivative at a root has value $k-h$ by the prime-power quotient and unramified prime-to-$\ell$ clusters, so at depth at most $h$ the total distance sum is at most $k$. Beyond that depth the nearest reciprocal dominates the logarithmic derivative. Thus $v(\Phi'_n(X))=k-h$ and $(2Y/(X\Phi'_n(X)))d\log Y$ costs at most $k/2$. For $k=0$ use squarefreeness. At 2 use $(Y/(X\Phi'_n(X)))d\log\Phi_n(X)$ instead, with derivative value $\kappa$ at marked units by the dyadic power substitution. The better coefficient costs $\le\kappa/2$. All logarithms then live in the root field; square roots at 2 are only scalar extensions.

The splitting group inside $S_3$ has steps of degree at most 2 then 3. Only one step can be wild at a given prime, costing at most its cube; odd-place radical extensions are tame. Descend after clearing the product, not three separately rounded coefficients. Residue characteristic zero is tame, with squarefree markers. This argument uses finite comparisons only.

**Sharp boundary.** At $n=5\cdot11^k$ put $q=11^{k-1},e=10q$, $v(11)=e$. In split constants take markers $a_1,a_2,a_3=\zeta(z^4,z^2,z)$ componentwise, $z$ a fifth root reducing to 3, $\zeta$ primitive of order $11^k$. Set $s=\sum a_i/2+\pi^q U$, $p=\prod a_i/4+\pi^q T$ with Gauss variables. The conic error is a unit times $-2z^3-3z-3$, of norm 121 and value at least $e$ at this residue. Roots reduce to $4,9,3$, all simple, and have exact terminal distance $q$ by genericity of $U,T$. Hence $v(V)=3ke/2$. All original marker radicals lift after scaling by constant half-powers and adjoining square roots of units, so interpolation supplies the actual generic coefficients. In the $dU,dT$ frame $v(\omega)=3q$ by the leading $dT^3$ and $p,F_0$ are units. Thus $v(\tau)=3q-3ke/2$ forces $\lceil3k/2\rceil$. A lower obstruction pulls up even through wild constants. Use algebraic cyclotomic constants localized at the chosen place, or differentiate relatively to local constants; do not identify unrestricted absolute differentials of a completed constant field with zero. This chart cannot be affine: a square modulo a residue marker power of order $>3$ cannot have a simple root.

### 4.3 Affine closure, exact odd lower bounds and the first collision

Assume $s,p$ and the polynomial **coefficients** of $v$ integral, without inverting $pF_0$. The sufficient scalar is
$$c_{\rm aff}=2^{\kappa+2}3^{\max(k_3,3)}\prod_{\ell\mid n,\ \ell\ge5}\ell^{k_\ell}\mid108n,$$
and divides $54n$ for even $n$. Its odd part is exact. At an odd conductor prime the equation reduces modulo $(z-\alpha)^{\varphi(\ell^k)}$ at each residual marker. A root there is multiple, impossible if $pF_0$ is a unit by the discriminant. If the exponent exceeds three, its multiplicity must be even, so at most two of the three roots are affected. For $\ell\ge5$ use tame descent. For $\ell=3,k\ge2$ a double root forces $s$ a unit and $p=0$ residually, so the simple root lifts and splitting is at most quadratic; use §4.2 on two bad factors. The unit-$V$ chart and the $k_3=0$ global estimate cost at most 27. At 2 the residual cubic is $X(X-s)^2$; if $V$ is nonunit then $s$ is a unit. The simple root needs no extension, so only two logarithms pay the quadratic price. General dyadic sharpness is **not** proved.

For $\ell\ge5$, set $q=\ell^{k-1}$, $e=(\ell-1)q$, $s=a_0+\pi^q U$, $p=\pi^{ke}T$ at a marker $a_0$. Here $ke>2q$. The near-$s-a_i$ square roots differ from $s-a_i$ by value $\ge ke-q$, paying the full interpolation denominator $v(\Phi'_n(a_i))$. Thus this chart really is affine. Now $v(V)=ke$ and the mixed numerator term uniquely has least value $2ke+2q$, giving $v(\tau)=2q-ke$ and required exponent $k$.

At 3 this last rounded argument loses one. For $k\ge2$ use $r^3=a+3Z$, $a$ primitive of order $3^{k-1}$, $s=br$ for a primitive prime-to-three marker $b$, $p=3^kT$. At the generic vertical prime $u=r-1$ is a uniformizer since $a-1=u^3+3u^2+3u-3Z$ is $u^3$ times a unit. With $v(3)=1$, $v(u)=1/e$, $e=2\cdot3^{k-1}$. The frame is $dr/u,dT$ since $dZ=r^2dr$. The power substitution at $s^3$ gives $v(\Phi_n(s))=k-1/2$. All marker distances are at most $1/3$ in valuation, by factoring $r^3-a$; the closest three share that depth. The $j$th square-root correction after interpolation has value at least $(j-1)k-(2j-1)/3+1/2$, positive and growing. The coefficients descend by inversion modulo $\Phi_n$; scaling the residual equations by the Jacobian adjugate after approximation beyond twice the determinant value gives a henselian solution. The primitive lattice therefore stays unchanged. With $v(V)=k-1/2$, the mixed term gives $v(\tau)=-k+1/2+2/e<1-k$. Together with the separate obstruction 27 this proves the exact exponent.

**First three-adic collision.** For $n=3n'$, $3\nmid n'$, split the unramified factors $z^2+bz+b^2$. A triple root selects just one; the rest lift étale. Rescale that one to $b=1$. The double-root branch is already tame. With $v(z)=A+Bz$ use $x=A/(s+2)$, $y=(A-2B)/(s+2)$, $d=1-xy$, $C=(1-y^2)(1+3x^2)$; $y$ is nonunit and $C,d$ units. Then
$$s=2xy/d,\quad p=C/(4d^2),\quad V=(3x^2+y^2)/d^2,\quad G=32x^3y^3-27Cd,\quad \tau=8H/(C^2G).$$
The [independent polynomial check](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L155-L222) forms $H$ from the tensor rather than reading its coefficients. It has no remaining $V$ denominator. Put $r=v(x),t=v(y)$, $v(3)=1$. For $r+t\ne1$ the unique lowest term in $G$ gives value at most 3, so 27 suffices. For $r+t=1$ the log coefficients of $H$ have value at least $2m_0$, $m_0=\min(1+2r,2t)$; checking the affine pieces at $0,1/4,1$ suffices.

Put $g=G/27$, $h=xy/3+1$. Off $r=1/4$, if $v(g)>2m_0$ the expansion
$$g=-49h^3+174h^2-198h+72+(y^2-3x^2)(4-3h)$$
forces $v(h)=m_0/3$. In $xg_x=3g+3(1-y^2)(1+x^2-2xy/3)$ and $yg_y=3g+(1+3x^2)(3-2xy-y^2)$, the lesser value is $m_0$, from the first for $r<1/4$ and the second otherwise. Solve for its log differential using $d\log g$. A term containing $j\ge1$ such factors costs at worst $2m_0-v(g)+j(v(g)-m_0)\ge0$. The pure tangent term is covered by
$$H(-G_y,G_x)=27G(3x^2+y^2)^2d^2 R,$$
where the recomputed 13-monomial polynomial $R$ has $v(R)\ge3$ (test each coefficient plus the smaller exponent). For example solving for $d\log x$ gives the tangent vector $xy(-G_y,G_x)/(27 xg_x)$; the other choice changes the sign and uses $yg_y$. Thus the residual value is $3(r+t)-3+v(R)-m_0\ge0$.

At $r=1/4,t=3/4$ only $v(g)>3$ needs work, forcing $v(h)\ge1/2$. Adjoin a tame root $7a^4+6a^2+3=0$ and use $x=aX,h=a^2H_1$. Then $G_1=g/a^6$ reduces to $-H_1^3+X^2+X^{-2}$. The four critical residues $X^4=1$ lift to nodes $x=a,\ 2y=-7a^3-3a$, choosing the corresponding root each time. At $X=1,W=H_1+(7a^2+5)/2=0$ the first quadratic coefficient is $-2(7a^2+13)$, a unit; the Schur complement is $(91a^2+57)/2$, of $a$-order 2. Solving the first derivative étale-locally, subtracting its critical value and taking a unit square root gives $G_1=u^2+W^2 f_1(W)$ with $f_1(0)$ of order 2 and $f_1'$ a unit. This works in a henselian valuation extension, not by substituting arbitrary elements in a formal power series. The transformed $H=a^{12}\Gamma$ has coefficients vanishing at the node, as verified before scaling. Hence $27\tau=(8/C^2)a^6\Gamma/G_1$.

In $W=uj$ the residual denominator is a unit after removing $u^2$. In $u=Wj$, $\Gamma/G_1=W^2\Psi/(j^2+f_1(W))$ in $dj,d\log W$. Choose the lesser gradient value $m'=\min(v(2j),v(Wf'_1))$. If $m'\le2v(a)$, substitution costs $3m'$ but the prefactor returns $2m'$; the pure tangent numerator is divisible by the denominator **integrally**, since the quotient by the monic quadratic is free over the coefficient ring and remains torsion-free for $a,W$ after étale base change. Horizontal tangency follows from the polynomial identity above. Otherwise the denominator has value exactly $2v(a)$. Regular points use a unit partial derivative. Thus $a^2$ suffices locally, leaving $a^4$, i.e. a factor 3, to spare. The separate unit-$V$ lower bound still forces 27. The argument covers arbitrary ranks by divisibility of two-generated ideals in a valuation ring, not a density claim about discrete valuations.

### 4.4 Restriction, lift and the impossible shortcut

For a smooth surface and an integral curve of ordinary generic regularity for the tensor, compose the curve-order valuation with any compatible valuation of its function field. In the curve DVR, choose a normal parameter $\pi$ and a lift of a separating residue parameter. Project $d\log\pi$ to zero and reduce unit logarithms. Each ordinary $d\pi=\pi d\log\pi$ then vanishes, so this gives the ordinary pullback. Without regularity, replacing $\pi$ by $t\pi$ changes the projection of $(d\log\pi)^r$ from zero to $(-d\log\bar t)^r$. In rank one choose a nonzero logarithm of smallest coefficient valuation among the finite factors used; all ratios are integral, so the sum is a single integral multiple of its power. The zero tensor is trivial. No $r!$, no claim about a higher-rank exterior lattice or metric. A Bertini section with prescribed nonannihilated tangent after residue-field extension gives qualitative nonvanishing only.

For $n=2^a,a\ge3$, $p,F_0$ nonzero $S$-units with $2$ supported, $s$ is integral off $S$ and the roots of $Q$ are units separated there. The splitting field has degree $\le6$; the three radicals cost at most four by the norm relation (if a radicand vanishes at most two nonzero ones remain). The combined field is Galois by permutation stability. To check parity adjoin marker roots temporarily: the extension is unramified off $S$, at most one root difference per marker is a nonunit, and their product is $zv(z)^2$. If one difference vanishes identically the others are units. Every nonzero radicand thus has even valuation already downstairs, proving unramifiedness. Norm parity alone would not suffice.

For $N=2^{a-3}$, $U=X^N$, $Y^2=U^4+1$, set $x=Y+U^2$, $q^2=x$, $t^2=q-1$, $w=\sqrt2 Uq/t$. Since $x(Y-U^2)=1$ and $x^2-1=2U^2x$, $x,x\pm1,q,q\pm1$ are nonzero units off $S$. Then $w^2=q^3+q^2+q+1=f(t)$ even when $Y=0$. The tower costs $24\cdot2^3=192$ at most. In a Galois step of degree $D$, different exponent $\delta$ and index $e$, $\delta/e+1/e\le1+\operatorname{ord}_{\mathfrak p}(e)\le1+\operatorname{ord}_{\mathfrak p}(D)$. Telescope the normalized discriminant plus support, adding at most $\log192$; the final composite need not be Galois. Comparing $[x^2-1:2x]$ with $\max(1,|x|^2)$ costs nothing away from 2 at finite places, at most a factor $|2|_v^{-1}$ there and 2 at infinity. Thus $|h(x)-Nh(X)|\le\log2$. Differentiating gives $dX/(XY)=(2\sqrt2/(NU))dt/w$ on the correspondence, not a free degree gain.

The tempting $W^2=Y$ step fails for $U^4=288,Y=17$: all four simple residues $2,8,9,15$ give unit $p=U(1-U)^2/4$ and $1-27p$. Only the matching marker collides, to exact order two since $288+1=17^2$; the other differences and interpolation denominators are units. The full witness can be adjoined unramified at 17, whereas $\sqrt{17}$ ramifies. Nor is there a direct nonconstant $F_4\to C_*$ over algebraically closed characteristic zero: genera 3 and 2 force degree two without ramification by Hurwitz (degree one impossible). Its involution acts on the canonical plane quartic by a nontrivial projective involution. The repeated eigenspace gives a fixed line meeting the quartic, impossible for an étale double cover.

## 5. The actual rank-two virtual quotient and the finite window

### 5.1 Ch. 72 contour audit

Let $P=41959$ in §§5–6. Use [the arithmetic inductions](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L182-L196): $V=L(6_s)$ and $F=L(4_s)L(6_s)$ are entire Hecke inductions of conductors $P^4,P^6$, not individually assumed entire constituents of $F$. For $\theta=6_s-4_s$, $\Lambda_\theta=P^s\Gamma_{\mathbb R}(s+1)^2 V^2/F$ is odd under reflection. Its real coefficients have divisor majorant; nontrivial Hecke factors do not vanish on the one-line. The trace $T(y)=4y^{3/2}\sum n a_n K_0(2\pi ny)$ has $G(u)=\sqrt P T(e^u/P)$ with bilateral Mellin transform $\Lambda_\theta(s)$ against $e^{(s-1/2)u}$. The four and the power of $P$ follow from the $K_0$ Mellin integral. For $A=1/115$, Fourier inversion on the absolutely convergent right line and odd reflection give the two-side period $2\int K_A(u)G(u)du$, $K_A=\mathcal F^{-1}e^{-At^4}$, **signed**, for weight $e^{-A(s-1/2)^4}$.

The inner trapezoid with step $.1$ through 20 uses the unit-strip bound $e^{|u|+8A}(2\sqrt6+\Gamma(1/4)/(2(A/4)^{1/4}))$ by completing the square in $t^2$; the first omitted term is at 20.1 with ratio at most $e^{-4A(20.1)^3/10}$. For the outer unit strip shift by $2i\operatorname{sign}(\Re u)$: completing the square and bounding the extra $|t|$ gives the exponent $272A+3A^{-1/3}/4-2|\Re u|$ with remaining quartic $-At^4/4$. Together with $|T(e^{u+iv}/P)|\le Pe^{-u}/(\pi^2\cos(v)^{5/2})$ this is integrable on both boundaries. On the real tail optimize at $(u/(32A))^{1/3}$, giving decay $\exp(-3u^{4/3}/(4(32A)^{1/3}))$. For $u\ge6.1$ linearize this convex exponent less $u/2$ from below and the concave cube-root prefactor from above; the divisor sum contributes a further linear factor. The two discrete tails therefore use geometric moments through degree two. The wide interval, roughly $[11.8791,130.441]$, is not a high-precision value; its **positive lower bound** is enough.

For the Euler centre $1.1+19.25i$, binomial divisibility gives $\vartheta(x)\le2x\log2$ (use the two equal middle coefficients for odd indices). Partial summation of the log tail, retaining the negative lower-end term, yields $|F|>.09835817>1/16$ after bounding the bad factor separately. On $-1/2\le\Re s\le7/2$, a degree-$d$ induction of conductor $Q$ here is bounded by $Q|s+2|^d$: use the boundary gamma ratio $|1/4+it/2|/\pi$ and $\zeta(3/2)<3$, then Phragmén–Lindelöf. Radii $R=8/5,r_0=.6501,r=3r_0/2$ contain the required half-segment strictly since $.6^2+.25^2=.65^2$. Jensen gives at most 200 inner zeros. Remove their radius-$R$ Blaschke factors. Harnack costs 5, and the monic Chebyshev lower bound on length $1/2$ gives a common rational height in $(19,19.5)$ with distance product $>8^{-j}$ for $j>0$ zeros (empty product 1). Thus $|F|\ge16^{-5}(P^6 25^{10})^{-4}(b/8)^{200}$ with $b=R/(R^2+rr_0)$.

Reflection controls the left half. Rotating the gamma integral after one recurrence by $\pi/2-2/t$ gives $|\Gamma_{\mathbb R}(s+1)^2|\le144t^3 e^{-\pi t/2}$ for $t\ge4$ on the required strip. Quartic decay on edges and tails costs at most $e^{-281521/250}$. The [rational coupling](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L521-L546) gives total error $<10^{-8}$. Hence the real weighted sum exceeds $59/5$. The radius-$6/5$ disks centered at $21/20+ij$, $-19\le j\le19$, cover the open box, each with at most 496 zeros. Some **weighted** residue exceeds $59/96720$ in modulus. At multiple poles the derivatives of the weight matter. The separate $A=1/300$ energy argument uses finite limsup to infer simple critical poles before applying Bessel; if the limsup is infinite its lower bound is automatic. It does not establish unconditional simplicity.

This is independent corroboration, not the current location record. [Round 4](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L17) gives height $<.67$, nonreal $<.89$, and a real pole forces a quartet more than $.08$ off line below 2. [Lane 2 Round 6](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L216-L266) gives $<.56$ and $<.40$ with its six extra bins. These separate results are not rerun here. None identifies the predicted first pair or permits attaching this residue to it.

### 5.2 Ch. 73 continuum audit

For $F_\chi(u)=G_\chi(u)+G_\chi(-u)$ the ellipse over $[-U,U]$ of parameter $\rho$ and semiaxes $a,b$ gives bound $M=2P^{3/2}e^a/(\pi^2\cos(b)^{5/2})$, $b<\pi/2$. First-kind aliasing has norm at most one on each high Chebyshev mode; hence the interpolation error is at most $4M\rho^{-N}/(\rho-1)$, not an empirical grid tolerance. For $(U,\rho,N)=(2,3/2,192)$ pair the 193 genuine nodes and use $(2N+1)$ times the nodal maximum plus remainder. The two sup bounds are $1.35\cdot10^{-25}$ and $1.03\cdot10^{-25}$. For $(1/2,3,64)$ the constant coefficient minus the absolute nonconstant sum and remainder gives $F_\theta>L=48.423962352468393284219607128921$.

On the smaller interval, for each genuine **unsymmetrized** $G$, use half the analytic remainder and bound odd modes by $\min(1,k\arcsin(1/4))$; the verifier uses an alternating sine bound to price the arcsine. The suprema are below $15.81455$ and $4.05366$. With $I=[e^{-1/2}/P,e^{1/2}/P]$, reflection gives $\int_I|T_\theta|^2dy/y\ge L^2/(4P)$ whereas each genuine upper is its squared envelope divided by $P$. The smaller certified difference exceeds $1/125$; these rounded inputs do **not** give $1/124$. The arithmetic is [rechecked from rational endpoints](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L593-L624). This does not yield exact vanishing or the expanding-window trace estimate.

## 6. Rank four: actual noncancellation below 321, improved to **below 15**

### 6.1 What Ch. 81 proves

Use the totally real projective field of $X^5-X^4-18X^3-15X^2+13X+3$ of discriminant $P^2$. The square of the virtual trace is $\Theta=2\cdot1+3_a+3_b-4_e$, **not** the coefficient-square Dirichlet series. For projective orders $1,5$ the denominator is $(1-X)^4$, for 2 it is $(1-X^2)^2$, for 3 it is $(1-X)(1-X^3)$. These follow by taking the cyclic eigenvalues, or the traces $(4,0,1,4,4)$ on classes and all their powers. At $P$ the tame inertia is $C_3$; $P\equiv1\bmod3$ forces decomposition to centralize it, hence to equal it. The invariant dimension is two and the denominator $(1-X)^2$. The resulting coefficients are nonnegative and bounded by $d_4$.

Write $U=L(3_a)L(3_b)$, the nontrivial sign induction from the order-ten dihedral subgroup (restriction inner products give the two triplets), and $K$ the quintic subfield. Then
$$L_\Theta=\zeta^2 U/L(4_e)=\zeta^3 U/\zeta_K,\qquad \Lambda_\Theta=P^s\Gamma_{\mathbb R}(s)^4 L_\Theta.$$
$U$ is entire, conductor $P^4$, and its completed sign is $+1$ by the quotient of the cyclic-five and dihedral fixed-field zetas. The quintic quotient also has sign $+1$. The only noninterior poles of the completion are double at 0 and 1 by the zeta orders at 1, Hecke nonvanishing and reflection. Thus $w=s^2(s-1)^2(s-1/2)$ kills precisely the endpoint problem and makes $w\Lambda_\Theta$ odd. No assumption on individual triplet holomorphy is used.

At $c=21/20$ the right integral $I=(2\pi i)^{-1}\int_{(c)}w\Lambda_\Theta\,ds$ is in $[42.00012369132014,42.00012369139415]$. Here is the binding of the [independent check](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L521-L590) to the regenerated 512-bit period:

* Write $z=\pi^4 x^2$. At $u=-j$, expand $\Gamma(u)^4z^{-u}$ using the recurrence to $\Gamma(1+u+j)$. With $A=4(H_j-\gamma)-\log z$, $B=2(\zeta(2)+H_j^{(2)})$, $C=4(H_j^{(3)}-\zeta(3))/3$, its residue is $z^j(A^3/6+AB+C)/(j!)^4$. The factor two comes from $s=2u$. Reflection on negative half-integer contours gives factorial decay, justifying the shift. The operator $w(-2\partial_{\log z})$ replaces the cubic by $w(-2j)$ times itself plus $w'(-2j)(A^2+2B)+2w''(-2j)A+4w'''(-2j)/3$. Through $10^6$ indices, $z<60000$ and $|\log z|<20$; the omitted $j\ge160$ cost at most $400j^8 60000^j/(j!)^4$ each, ratio $<1/1000$. After the coefficient sum 66,559,266 this error is $<10^{-100}$.
* Beyond $10^6$, convolve $4K_0(2\pi x)$ with itself multiplicatively. The resulting positive integral has exponent $-u$ with $u\ge4\pi\sqrt x>35$, $x=n/P$. Applying $w(-x\partial_x)$ gives $(u^5-15u^4+63u^3-78u^2+18u)/32$, between zero and $u^5/32$ for $u\ge15$. Thus **the omitted tail cannot decrease the period**. For the other endpoint pull out $u^5e^{-u/7}$ at its lower limit and use the two Bessel bounds and integration over the convolution variable. This gives $2\sqrt2(6/7)^{-3/2}(4\pi)^5 x^{7/4}e^{-4\pi\sqrt x}/32$; partial summation against $X(1+\log X)^3$ yields the regenerated upper tail below $7.4\cdot10^{-11}$. Only the lower endpoint is needed below.

Set $Z_1=(s-1)\zeta$, $Z_5=(s-1)\zeta_K$. The exact weighted quotient has numerator $P^s\Gamma_{\mathbb R}(s)^4s^2(s-1/2)Z_1^3U$ over $Z_5$. The boundary argument of §5 now uses $|-1/4+it/2|/\pi$ for the gamma ratio. The strip majorants are $|s+2|^2$, $P^2|s+2|^6$, $P^4|s+2|^6$ for $Z_1,Z_5,U$. At $c+i(n+1/2)$ the denominator exceeds $(20\cdot21^5)^{-1}$. With radii $31/20,21/20,3/4$ the segment lies inside the smallest disk, Harnack costs 6, and the Blaschke factor per zero is at least $(12/25)$ times distance. The degree-$j$ monic product on a unit interval attains at least $2\cdot4^{-j}$ for $j>0$. Hence some $n<T<n+1$ gives throughout the right horizontal half
$$|Z_5|\ge20^{-6}21^{-30}M_n^{-5}(3/25)^{K_n},\quad M_n=P^2(n+6)^6,\quad K_n=\lceil\log_{31/21}(20\cdot21^5 M_n)\rceil.$$
Conjugation and odd reflection suffice for the other sides. The two horizontal errors including $1/(2\pi)$ total at most $A_ne^{-\pi n}$, and the vertical tails at most $B_ne^{-\pi n}$, where
$$ A_n=20736 P^{16}20^6 21^{30}(n+1)^6(n+6)^{45}(25/3)^{K_n},\qquad B_n=41472P^2 21^4(n+2)^{11}.$$
Indeed square the rotated gamma bound with the even shift and use $\zeta(c)<21$; the vertical majorant decreases at logarithmic rate greater than one for $n\ge4$. At 320, $K_n=191$ and the combined error is below $10^{-5}$, proving real residue sum $>83$ and at least one weighted residue of modulus $>83/187113$ by the 643-disk cover. The zeros counted need not all be poles.

### 6.2 New contour: damp only where the old estimate is expensive

Let $\alpha=8/3,\ \epsilon=18000e^{-14\alpha}$ and use the even entire multiplier
$$D(s)=\exp\{-\epsilon\cos(\alpha(s-1/2))\}.$$
For $1-c\le\sigma\le c$ we have $|\alpha(\sigma-1/2)|\le22/15$, so the real part of the cosine exceeds $\cosh(\alpha t)/10$ by the alternating Taylor bound. In particular $|D|\le1$ and $|D|\le e^{-900}$ for $|t|\ge14$. Take $n=14$, $K_n=148$. The horizontal error is $<1/25$ since $25A_{14}<(8/3)^{900}$. We compare the **truncated** damped right edge to the old **infinite** right integral. On the segment $|1-D|\le\epsilon e^{\alpha|t|}$ by integrating the exponential on a straight path; on the omitted tails the same majorant exceeds 1. This avoids assuming the period is preserved by damping.

Two savings make the comparison rigorous.

1. By coefficient positivity, $|L_\Theta(c+it)|\le L_\Theta(c)$. Relative to $\zeta(c)^4$, order 2 gives $(1-x)^2/(1+x)^2$ and order 3 gives $(1-x)^2/(1+x+x^2)$, $x=p^{-c}$. Remaining factors cost at most one. The [independent polynomial gcd census](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L458-L510) through 10,000 finds 507, 316, 385, 21 primes with respectively 0, 1, 2, 5 fixed roots. One and two roots identify orders 2 and 3. Round $x$ down in units $10^{-15}$ using a twentieth-power integer inequality, round each updated product up. The result is at most $.040999673270121<1/24$. Hence use $21^4/24$ instead of $21^4$.
2. For $z=x+it/2,\ 1/2\le x\le21/40$, $\Re\psi(z)\le\log|z|+2$. In the defining digamma limit compare the sum of $1/(j+z)$ with its integral; the absolute error is bounded by $\int_0^\infty|u+z|^{-2}du\le2$. Integrate in $x$, then use $|\Gamma(1/2+it/2)|^2=\pi/\cosh(\pi t/2)$. Thus
$$|\Gamma_{\mathbb R}(c+it)|^4\le4\pi^{2-2c}e^{1/5}(1+|t|)^{1/10}e^{-\pi|t|}\le5(1.2+.013|t|)e^{-\pi|t|}.$$
The last step uses the concave tangent at 10 and $10^{1/10}<1.27$.

Put $b=3.14-\alpha>0$. Since $P^c<2P$ and $|w(c+it)|\le(c+|t|)^5$, the combined loss on both verticals is at most
$$\frac{2}{3}\epsilon\,(2P)\frac{21^4}{24}\,5\sum_{j=0}^5 {5\choose j}c^{5-j}\frac{j!}{b^{j+1}}\left(1.2+.013\frac{j+1}{b}\right)<59.2.$$
Here $2/3$ majorizes $2/\pi$ and the verifier rounds $\epsilon$ up by a 135-term exponential minorant. Therefore the real sum of residues of $Dw\Lambda_\Theta$ exceeds $2I-59.2-1/25>24$. The radius-$6/5$ cover with 31 integer centres at $c+ij$, $|j|\le15$, has at most 226 denominator zeros per disk. **Some weighted residue has modulus $>24/7006$ and some actual pole satisfies**
$$0<\Re\rho<1,\quad |\Im\rho|<15,\qquad
\operatorname{ord}_\rho L(4_e)>\operatorname{ord}_\rho L(3_a)+\operatorname{ord}_\rho L(3_b)+2\operatorname{ord}_\rho\zeta.$$
This is existential $R_\Theta$. It uses no triplet holomorphy, no postulated zero list and no statement that this is the first pole. In particular the four-dimensional test is not a second location certificate for $\theta$.

The positive series of squared $\theta$ coefficients equals $L_\Theta(s)\zeta(2s)^{-1}(1-P^{-s})/(1+P^{-s})$ by the local factors. The only possible loss of pole order in the open strip is one at the centre; even reflection forces any central pole of the completion to have even order, so one survives. Reflecting first yields such a pole with real part at least $1/2$. Consequently after removing the two main terms at 1 the summatory error cannot be $o(\sqrt X)$: partial summation would give a holomorphic remainder to the right of the line and $o(1/\delta)$ at each fixed ordinate as $\sigma=1/2+\delta\downarrow1/2$. This does not imply oscillation of both signs.

## 7. Exact modular lifting and the two formal packets

### 7.1 Independent frames and a complete rule, not samples

For the specified integer coefficient window let $a$ be the target, $C$ every other newform and every lower-level degeneracy, $h(q)=\min\{\|u\|_\infty:Cu=0,\ au=q,\ u\in\mathbb Z^M\}$. Set $h=\infty$ outside the response ideal. The [checker](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L223-L397) rebuilds coefficients by multiplicativity and prime-power recursion (no $-p$ term at a bad prime), then compares all newforms through 48 with an independent PARI eigenbasis at 11, 14, 15, 21, 30, 33, 42, 66. The ground old rows come from 15 at 30, from 14 and 21 at 42, from 11 and 33 at 66, with **all** allowable degeneracy divisors. Together with the newforms the dimensions are 3, 5 and 9, exhausting the genus formula. No sampling of the deleted complement.

The table gives response generator $r$, real dual distance $D$, height period $L$, scalar period $J$ in units of $r$, recurring exceptions to the real ceiling, and count of directly checked upper witnesses:

| Level, window, traces at 2,3,5,7 | $r$ | $D$ | $L$ | $J$ | Corrections | Witnesses |
|---|---:|---:|---:|---:|---:|---:|
| 30, 24, $(-1,1,-1,-4)$ | 2 | 39 | 4 | 78 | 1 | 79 |
| 42, 32, $(1,-1,-2,-1)$ | 4 | $172/3$ | 6 | 86 | 1 | 87 |
| 66, 48, $(-1,1,0,2)$ | 4 | $851/8$ | 32 | 851 | 4 | 45 |
| 66, 48, $(1,-1,2,-4)$ | 4 | $9668/81$ | 324 | 9668 | 78 | 304 |
| 66, 48, $(1,1,-4,-2)$ | 20 | $17985/164$ | 1312 | 7194 | 45 | 639 |

The determinant ratio of the column Hermite lattices of $[C;a]$ and $C$ is $r$: project the first onto the second and take the kernel on the last axis. Write $y=a-vC$ using the rational covectors in the checker, $s_j=\operatorname{sign}y_j$, $D=\sum |y_j|$, $B=C_{\{y_j=0\}}$, $b=-Cs$. Any solution at height $h$ satisfies $au\le hD$. The checked period witness gives $au=rJ=LD$ at height $L$, proving exact dual optimality, not just a candidate face. Equality requires $hb\in B\mathbb Z^{\#\mathrm{free}}$.

Consequently for every integer $m$,
$$h_{30}(2m)=\lceil2|m|/39\rceil+[|m|\equiv39\bmod78],\qquad h_{42}(4m)=\lceil3|m|/43\rceil+[|m|\equiv43\bmod86].$$
Indeed the class of $b$ has order 4 and 6 respectively, so equality fails at heights $2\bmod4$ and $3\bmod6$. All 166 representatives including endpoints satisfy the stated upper cubes. Add a period vector and use negation.

At 66 the following is a compact exact rule for **all** residue lists, including the longer two. In the quotient of the column lattice of $C$ by that of $B$, take nonnegative directed steps $s_jC_j$ of price $|y_j|$ for $y_j\ne0$. Denote minimum total price by $\delta$. All classes are reached; HNF and shortest paths on respectively 1536, 324, 5248 classes give the counts above. Put
$$p_h=(hD-\delta(-hb))/r,\qquad H(m)=\min\{h\ge0:p_h\ge |m|\}.$$
These integer profiles are strictly increasing, $p_0=0,\ p_{h+L}=p_h+J$. At height $h$, write the active coordinates as $s_j(h-d_j)$ with $0\le d_j\le2h$. The signed steps of multiplicities $d_j$ must sum to $-hb$ modulo the free lattice and the cost equals $hD-au$. Ignoring the upper caps and the free cube gives precisely the one-sided obstruction $h\ge H(m)$, **not** sufficiency.

The exact answer is $h(rm)=H(m)+[\,\text{middle 66 row and }|m|=119\,]$. Throughout a period $H(m)-\lceil r|m|/D\rceil$ is 0 or 1. On the first row the recurring misses are exactly $186,452,718,771\bmod851$. For the middle row $p_4=119$, but $81(4D-476)=116$. Only 13 active deficits can contribute. The [reverse-cost bounded enumeration](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L296-L316) gives 36 partitions, ten integral free completions, **zero** with free norm at most four, smallest norm five. The height-five upper is checked separately.

For sufficiency check the full height-one interval; adding it to the preceding interval at each step leaves only the top strip, covered by explicit checked vectors. Subtract one from the proposed top only at the exceptional height 4. This induction runs through $L$, and through $L+4$ on the middle row, including $119+J$ at $4+L$. Adding the endpoint vector now proves every subsequent interval, with the one omitted scalar filled in height five. This is why 119 is **not** a recurring correction. In all, 1,154 integer witnesses were tested in the independently built frames, including the two smaller levels. This does not control a different window.

### 7.2 The connected example fails much earlier than the saved minor suggests

In the original chain, the [previous pivot check](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L166-L178) gives nongaps 4 and 9 but gap 13. Riemann–Roch identifies these nonpivots with possible pole orders; multiplying the two functions contradicts 13. In the connected packet the replayed prefix ranks are 1306 through 1306 and 2048 through 2049. The smallest positive nongap is at least 1307, so every sum of two positive nongaps is beyond the last possible gap. The additive test is genuinely repaired.

For full differential expansions $f_i(q)dq/q$ on a smooth genus-$g$ curve, products through any cutoff have rank at most $h^0(2K)=3g-3$ for $g\ge2$. The replay verified the book's 6142 independent products using binary coefficients packed into base $2^{16}$ digits (at most 8193 contributions per digit). But the discovery stopped at the first excess over 6141. **That is a minor, not the full rank.**

Here is a different [standalone certificate](../checks/astra63_w20_r5_big2_turn2_audit_check.py#L399-L456), requiring neither the split part nor its divided basis. Use only the real cyclotomic orbit $d=1024$, $\zeta$ of order 4096. The coordinate sequences in $1,\zeta^j+\zeta^{-j}$ for $1\le j<d$ span the conjugate rows after scalar extension by invertibility of the embedding matrix. They are integral. Reduce in $\mathbb F_2[Z]/(Z^{2048}+1)$ and take the first 1024 digits. The real basis maps to the constant and disjoint symmetric pairs; this is injective on coordinates even though the ambient algebra is nonreduced. No division by 2 or independence of reduced embeddings is needed.

The first 42 primes above 1024 have even constant traces. For other primes XOR the two cyclic shifts by each chosen exponent in the prime word; at repeated odd primes XOR the lower prime-power correction. The words are regenerated from seed 20261212 and compared to the sealed ones. Nine 1024-bit selectors from seed 42 give binary sums of rows. Multiplication by each row is carry-free shifted XOR in $q$, truncated at 8192. Elimination by highest bit gives successive cumulative ranks
$$1024,\quad2047,\quad3069,\quad4090,\quad5110,\quad6129,\quad7147,\quad8164,\quad8191.$$
Every pivot from 2 through 8192 occurs. The selected binary products lift to integer products with a nonzero minor over characteristic zero. No product has degree below two. Hence **the full rational quadratic rank is exactly 8191**. Projection gives rank $M-1$ at *every* cutoff $2\le M\le8192$: the earliest dimension contradiction at genus 2048 is already **6143**. Even embedding this one orbit as a subsystem of holomorphic differentials would require $g\ge2732$. Altering only the other 1024 rows cannot repair genus 2048.

[Coach B1/B2](../coach_reviews/review_02_fable_20261212.md#L120-L142) concern a ring of **functions** whose principal parts annihilate the differential rows by residues. A ring lift gives additive pole orders and the high negative terms of products; one cannot freely multiply truncated principal parts and ignore regular tails. The test above instead multiplies **rows** as sections of $2K$; no principal-part ambiguity. It excludes a smooth pointed realization, not by itself every singular non-Gorenstein Krichever lift. In genus one, integrating a normalized row to a parameter and substituting in elliptic functions already gives a complex lift, whereas an integral Weierstrass lift requires integral parameter data. No rank-one local classification or higher-genus integral converse is needed for the exclusion. Neither test proves a small covering radius.

The obstruction extends to integral Gorenstein curves of arithmetic genus $g\ge2$ at a smooth marked point: the dualizing sheaf is invertible and $h^0(\omega^2)=3g-3$ by duality and negative degree of its inverse. This extension does not assume that all ring lifts are Gorenstein.

### 7.3 A one-prime counterexample to trace-only repair of B2.3

The [existing guard](ACTIVE_ERRATA.md#L35) rules out arbitrary quadratic factors via an Eisenstein row. Even adding $|a_p|\le2\sqrt p$ at **every prime** is not enough unless one also constrains the quadratic term or the roots. This is a separate exact formal counterexample, not a numerical mutation of the packet.

Let $a_n=\sum_{2^j\mid n}(-2)^j$. The row is multiplicative with denominators $1-X$ at odd primes and $(1-X)(1+2X)=1+X-2X^2$ at 2. The prime traces are 1 and $-1$ respectively. In $\mathbb Z[[q]]$ set
$$z=1-\prod_{j\ge0}(1-q^{2^j})^{(-1)^j}=q+O(q^2).$$
This product stabilizes coefficientwise, including the negative exponents, and $-\log(1-z)=\sum a_nq^n/n$ by expansion. Transport the nodal generators $x=z^{-2}-z^{-1}$ and $y=z^{-3}-2z^{-2}+z^{-1}$; they are integral, have unit leading coefficients, and $y^2+xy=x^3$. As polynomials in $Z=z^{-1}$ both vanish at 0 and 1. Thus every polynomial $H$ in them satisfies $H(0)=H(1)$, so the residue of $H(z^{-1})\,dz/(1-z)$ is zero. Conversely the monomials realize every pole order from two onwards with leading coefficient one. Their principal parts therefore exhaust the codimension-one relation space in each truncation, and only constants are regular. This is exactly the integral lift of B2.2.

No Weierstrass fibre has the displayed degree-two denominator at 2: a smooth fibre requires quadratic term $+2X^2$, and a singular fibre has degree at most one. The reciprocal root $-2$ also has modulus greater than $\sqrt2$. Accordingly this refutes only the **degree-plus-trace** criterion, not a statement imposing the good determinant and Weil roots. It changes none of the genuine modular results.

## 8. Replay results and verifier boundaries

The checkpoint retained a fresh extraction by 13:43 UTC and the portable receipt by 13:53:44. The archive has 630 members, 629 regular files, 628 manifest rows. Pre- and post-replay checks are identical; the fast verifier bound 41 statement members, 378 inherited members, 25 receipts, chapters 49–107 (59) and records 172–374 (203). No regeneration was restarted after interruption.

* The documented portable controller in a new destination passed **16/16** invocations in 563.85 seconds, including 19 integral verifiers, 18 fast analytic jobs, nine geometric scripts with ten identical outputs and 16 root jobs. Receipt SHA-256: `87d1cb2830cbd1511d0aa814488a48cd8484c9ae54d3a394db12e469079c3d71`. This is not a count of independent theorems. Runtime: Python 3.12.3 rather than 3.12.16, SymPy 1.14.0, NumPy 2.3.5, python-flint 0.9.0, cypari2 2.2.4 and PARI 2.17.2.
* In a second clean calculation both 4,000,000-coefficient arrays matched byte-for-byte: spin `ad04fe8918f7513f0ba3f12ebe70c5ab240a3b83cad4df94ee30a15acbdce18d`, projective square `dda0edd040fa62257e18a39dd93466af4333a122731b4828207ffbe0f4a29eb3`. The projective factorization replay checked all 283,146 primes. The inherited spin comparison covers 33,860 primes and 400,000 coefficients, not an independent proof of every spin sign.
* The separate regeneration exited zero at 14:20:47. All 11 corresponding JSON comparisons agreed on archived mathematical fields, including the Gaussian and quartic periods, Euler centres 19 and 25, million-term square period, 193 genuine nodes, 65 virtual nodes and energy transport. The comparator ignores timing and digest metadata and accepts equivalent rational centre strings. This is **not** a byte comparison of every JSON or a regeneration of all ancillary twists and earlier exploratory centres.
* The independent verifier reads no package code. With `--selftest --pari --package DIR` it passed 42 positive predicates, rejected **60/60** mutated inputs and accepted **zero** negatives. Without package or PARI, `--selftest` passed 41 and rejected **59/59**. These overlap and are not 119 independent controls. The bare mode takes the printed interval endpoints and prime traces as inputs and omits manifest and upper-vector verification. Its orbit test is still a fresh reconstruction. Detailed checks include wrong branch exponents and disk constants, dyadic completion, altered node and Schur coefficients, missing ideal factors, a fictitious feasible height-four completion, 6142 as full rank, defective endpoint cancellation, a reversed contour margin and $1/124$ instead of $1/125$. Exact logs hash respectively to `dc5359b7607348f39cf3459d9fdf6fed5ecaa89c4ed7d3b30a6c4ba7ad13fb83` and `b89b03644db24f15c904324674d09bfab749b040a5b709b88daa87201ea200cc`. The proofs, and not finite slope loops or token checks, support the all-rank and archive statements.

## 9. Disposition for the Architect Relay

### List B — LOAD-BEARING PROVED

* **PROVED-FULL · receiver.** For every number field, rational point and integer $m\ge1$, §§2–3 prove the two-sided supremum comparison with constants $20/3,3/2$, hence the submitted $8,184$. For $H_C=h(x)/4$ the corresponding constants are multiplied by $\sqrt2$. The upper bound covers all families. The lower bound is for the **supremum**, not for each family: shrinking an archimedean section makes individual sums arbitrarily negative. Section 3.3 covers all rational marked sets on this receiver at its stated extra price.
* **PROVED-FULL · valuations.** Section 4 proves degree-$p$ descent in residue characteristic $p$ for every rank, including the nonnormal extension, using the stated published defect theorem. The global and affine scalars, the separate lower obstructions, first collision, ordinary restriction, and degree-192 forward correspondence have the hypotheses given there. The finite checks verify identities, not quantifiers.
* **EXACT-COMPUTED + proof · analytics.** Sections 5–6 verify a rank-two virtual pole below 19.5 and the genuine/virtual energy gap $>1/125$ on the specified interval. For the **rank-four** square an interior pole occurs below 15 with a residue of the specified weighted completion of modulus $>24/7006$. Both are actual arithmetic virtual characters.
* **EXACT-COMPUTED + proof · integral.** Section 7 gives the five all-scalar laws on three exact windows, including the isolated height-five exception, and full orbit-only quadratic rank 8191. Section 8 records 16/16 portable passes, both regenerated arrays, 11 mathematical comparisons and zero false accepts on 60 package-mode mutations (59 in bare mode).
* **Relay decision.** Import the audited receiver theorem, with the original constants sufficient, into the geometric branch. Import the exact finite carrying profiles and separate the free-coordinate cube test in the modular branch. Keep the rank-four pole in the virtual-control branch and the sharper prior rank-two location in its own branch. Independently cross-check the new estimates in §§3, 4.1, 6.2 and 7.2–7.3 before using them as external premises.

### List A — CONDITIONAL / PARTIAL / NUMERIC

* **CONDITIONAL.** $R_{\rm fixed}$ gives exactly the fixed unmarked restriction with $A=1+\varepsilon$ and $B=d\max(C+\log184,0)$, and conversely with the losses in §2.5. The missing lemma is the uniform point-height versus **ground** discriminant inequality itself, not another section-existence lemma. For marks one must separately control the extra marked heights and leading coefficient in §3.3 against the permitted support. Explicit Ackermann constants and moving curves remain open.
* **PARTIAL.** A symmetric tensor is not an exterior top form. In [the different archive binder](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L84), $\omega=c$ times an integral exterior sum means the clearing scalar $A$ gives $c=A^{-1}$, not $A$; at dyadic Gauss take $\omega=\tfrac12 d\log t$. The cofinality test on line 83 also excludes composite valuations with a negative normal power unpayable by base constants. Promotion requires an actual exterior realization, the printed cofinality and the corresponding norm budget. Bare frame spanning does not suffice: $(1,0),(1,2^{-j})$ span, yet $(0,1)$ costs coefficients $\pm2^j$.
* **PARTIAL.** The full unbounded-height $R_\Theta$ needs noncancellation above each cutoff, not just one actual instance. First-orbit identification requires denominator and numerator orders in an isolating box and exclusion below it. Genuine trace cancellation requires an expanding-window estimate; the 193 nodes are not that estimate. The degree-ten central derivative is not decided here.
* **PARTIAL.** No theorem at these fixed windows implies a uniform sparse integral selection bound. It would require both a uniform carrying-deficit estimate and a bounded positive completion for the genuine deleted kernels. No sharp general dyadic scalar or equality with a smaller raw coherent lattice is inferred.

### HUNCHES & UNEXPLORED BRIDGES

none

### FAILED / REFUTED / NEGATIVE REGISTER

These are the proposed register rows for the coordinator at landing; the tracked register was not edited.

| Source | Failed claim | Verdict | Verified replacement |
|---|---|---|---|
| A5 · scope stress test | $2\mathcal L_S\subset S\,dt$ for arbitrary compatible $S$ | REFUTED | §2.3: the first value of $2/t$ is negative at composite order over zero. Use $S\mathcal L_R$ generally, $S\,dt$ over Gauss. |
| B2 · tower shortcut | Prime global degree away from the residue prime suffices without a local tame hypothesis | BARRIER | §4.1: a nonnormal cubic has a wild dyadic local factor. Use the cyclic or locally tame hypothesis. |
| C8 · response §6 | 6142 is the full rank | REFUTED | §7.2: the saved minor is sound; orbit-only full rank 8191, earliest genus-2048 dimension failure at 6143. |
| C10 · Coach B2.3 guard | Degree at most two plus the trace Hasse bound suffices | REFUTED | §7.3: integral nodal lift, denominator $(1-X)(1+2X)$ at 2. Require the correct determinant and root restrictions; not a counterexample to those. |

Other boundaries: the Fermat square-root step can introduce 17 and a direct map cannot exist (§4.4). The affine scalar fails globally already at conductor 55 (§4.2). The relaxed carrying optimum misses the height-four cube at 476 (§7.1). These are not refutations of the corrected theorems.

### DO-NOT-REDO & KILL CRITERIA

* IF a receiver proof only constructs cheap sections THEN reject the claimed universal upper; use §§2–3 and test its arithmetic price directly.
* IF a valuation argument replaces the primitive base module by a coordinate line away from Gauss THEN test the rank-two composite first. IF it transports the affine scalar to the boundary THEN test $n=55$ at 11.
* IF a genus-2048 repair leaves the added orbit unchanged through 6143 THEN stop: no modifications of the split rows can fix the dimension. IF an integral-lift criterion tests traces only THEN apply §7.3.
* IF a pole calculation leaves endpoint residues or omits the vertical cost of a new weight THEN reject it. IF it merely counts denominator zeros THEN require a strict numerator-order deficit.
* IF no mathematical input changed THEN reuse the sealed checks and saved receipt, not a fresh full run.

**Gate C 0/6.** No universal ABC, AXD, ERH, ARTIN, DED or GEOM assertion has been closed. **Research leverage HIGH** for the full-family comparison, the rank-four cutoff and the orbit-only exclusion.

Digest convention: the verifier digest is literal. For each Markdown digest below, replace only the two 64-hex values on the report and inbox lines of its own record by zeros before hashing LF UTF-8 bytes. The handback reports literal hashes of all three files.

```yaml
completion_record:
  proved: "Every unmarked fixed-receiver supremum for a number field point and m >= 1 has constants 20/3 and 3/2. Explicit rational-mark upper. Degree-p primitive descent in residue characteristic p at all ranks. Actual rank-four virtual pole below 15. Five fixed-window scalar laws and orbit-only quadratic rank 8191."
  open_assumptions: "Ground discriminant inequality and marked height budget, unbounded-height noncancellation, genuine trace cancellation and uniform modular positive completion remain open."
  hunches: "none"
  refuted: "Arbitrary compatible S dt saturation, 6142 as the full connected rank, and a degree-plus-prime-trace-only repair of B2.3."
  do_not_redo: "IF the added orbit is unchanged through 6143 THEN stop genus-2048 repair. IF a weight omits endpoint or vertical losses THEN discard its pole claim."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — full-family norm control, a rank-four residue certificate below 15 and a sharp orbit-only obstruction."
  audit_needed: "Independently check the dyadic one-eighth loss, marked clearing, Sylow reduction, taper budget, binary orbit projection and trace-only nodal counterexample."
  next_attack: "Use the height-15 weighted sum to isolate a zero of the quintic denominator and certify the numerator order deficit on that same box."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r5_big2_turn2_cstar_norm_and_descent_audit.md 2eae65e3576fb04d93390335df7d8a9ff189c2b74eb96ce088f2efddfd8fd63a"
    verifier: "attacks/checks/astra63_w20_r5_big2_turn2_audit_check.py 3af9dc0e0a0be1d24e78619bc1fb4670a069ed12ee70cfd80170e59f02e9e249"
    inbox: "wiki/inbox/20261212-204200_astra63-lane3_r5-big2-turn2-audit_b2e5.md 339eab2075b9ffc1ca63893e2f0200fdf471b0f0171ddc4cb12eefcf918708d7"
```
