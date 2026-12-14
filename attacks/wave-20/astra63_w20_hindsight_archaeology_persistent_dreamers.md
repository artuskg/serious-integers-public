# Three walls seen through local multiplicities

Quantitative hindsight, 13 December 2026. Research report and [standalone exact checks](../checks/astra63_w20_hindsight_archaeology_check.py). No change to an archive statement or to the strength ledger.

**The main result is a test on the full quaternionic orbit.** A prime where a different short endomorphism kills the reduction at each depth can now contribute to a *single* determinant. The test allows a different endomorphism at each place and works already for a single point. The finite and geometric lemmas are proved below. The arithmetic height conclusion is an implication with an explicit determinant input. I do not know the requisite amount of reduction at the hard points.

| Priority | Quantitative synthesis | What remains |
|---|---|---|
| 1 · Wall 3 | §1.1, (Q). The price of a reduction image of size $D$ is proportional to $D^{-1/2}$ at every usable depth. The grid cost is $(8/\pi)n\mathcal R^{1/4}$. | A lower bound on the resulting sum, especially for a ground-field point. |
| 2 · Wall 1 | §§1.2–1.3. The CM slope has an exact odd denominator and a factorial obstruction. A circuit with some missing primes still forces a normal at the original budget, conditional on Row 18. | Keep the two periods separate. Extract a small linear relation even when their values satisfy a cheap quadratic. |
| 3 · Wall 2 | §§1.4–1.5. A finite split-prime test kills the last additive extension. Two disjoint prime intervals sampled at spacing $\pi/W$ recover the negative signed mass under location. | Prove a correlation estimate or a bounded orbit dimension for the actual Euler input. |
| 4 · Wall 3 | §1.6. Disk averaging replaces $16/5$ by $1/50$ in the archimedean energy argument. The resulting floor is $\eta^3H/5$ for $H\ge6+6\log(1/\eta)$. | Positive good or ramified mass in a block with a nontorsion difference. |
| 5 · Wall 3 | §§1.7–1.8. A split prime at 29 defeats automatic cancellation for the two-multiple B5 determinant. The worst original-ray deficit ratio in the semistable Bridge A model is exactly $9/2$. | Extra global constraints for B5 and actual geometric coefficients on the refined rays for BMY. |

### Source boundaries

The shorthand 01 through 08 refers to the supplied 03:05 UTC index, with 01b and 02b separate. All ten SHA-256 prefixes matched. The search was by mathematical passages across every file, including the early versions. Where the bundle already omitted text, the omission remains. No inference below assumes a missing passage. No private transcripts accompany this report.

| Files and SHA-256 prefixes | Deciding passages, lines in the named snapshots |
|---|---|
| 01 `ba3b1f89020dd02f`, 01b `d739cb6c4821a05a` | 01:9191–9209, 9365–9577, 9748–9751, 9966–10008. 01b:1087–1159, 2367–2459, 2603–2665, 2917–2967, 3919–4165. The [live R10 report](../persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md) initially matched 01b:984–4226 byte for byte (584bdc1bd249da8d), then had §§1.44–52 (8e7f87ac008b8b57). |
| 02 `5da2472a8dc93650`, 02b `721c154eff864804` | 02:8943–45, 9113–9181, 9591–9597, 9930–9952, 10083–10163. *Programm-A* *(private archive)* §§1.1, 1.6, 1.36–38, 1.42, 1.53–54, 1.65–66 and 1.73. 02b line numbers include four header lines. The live prefix through §1.73 agreed up to whitespace, the later read through §1.76 had prefix bb1959d6ba5f97ad. |
| 03 `ffc73e286253ac1e`, 04 `f55d9bd89bd18b4d` | 03:700–722, 3556–58, 3846–65, 4119–35, 4173–77, 4581–4621, 4855–59. 04:145–169, 295–321, 404–422, 427–465. Compare the [written DS statements](fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L29-L85). |
| 05 `0a0ff982f8b0f03d`, 06 `ba04f0cc637eccf3` | 05:5649–55, 6092–6134, 7059–7148, 7285–7309, 7425–31, 8501–16, 11010. 06:239–241, 263–279, 367–379, 405–445. Compare Discovery R2 [Q and R](fable52_w20_discovery_r2_ks_krichever_frey64.md#L178-L202) and [the Legendre test](fable52_w20_discovery_r2_ks_krichever_frey64.md#L234-L254). |
| 07 `f9fc134e9b51fe48`, 08 `fe6d413256144d35` | 07:65–109, 263–281, 355–401, 431–461 distinguish integral rank and local character labels from global deductions. 08:49–79, 102–108, 212–242, 292–299, 463–481, 491–507 supply the actual proposals and repairs. |

Reading pin ef5ff91f82ff006e94d313cd1bf67ce6ef0bc467. The checkout moved during the work. The controlling [frontier](FIVE_BIN_FRONTIER.md) and [errata](ACTIVE_ERRATA.md#L147-L174) read for this pass had prefixes c71743213f4df098 and a75f2daa94bad4f7. Use the $1/2$ theta threshold, the two pairing conventions below and the corrected all-field scope. Gate C is Tier-1 Lean-checked trusted imports only, 1/6 kernel-compiled anchors (Row 20 ERH). The separate paper count is 3/41 (20, 27, 31). No Tier-2 lemma on the CONDITIONAL-PREPRINT shelf earns credit. Gate D stays 0/6 and 0/41. These are the stipulated baselines. No kernel replay was made here.

## 1. LOAD-BEARING PROVED

PROVED-FULL denotes a paper argument, with status unchecked until independent review. An implication below includes its stated inputs only. EXACT-COMPUTED covers the named finite controls in §1.9. None of these is a Lean certificate.

### 1.1 Full-surface test for the minimum on $X^6$

**Multilevel determinant lemma [theorem | unchecked | universal].** Let $N$ integral evaluations be given on a smooth relative $a$-fold over a complete DVR, on an invertible sheaf with integral sections. Write $\mathcal P_k$ for their partition by equality modulo $\pi^k$. In arbitrary integral local frames every square evaluation determinant satisfies
\[
 v(\det)\ \ge\ \sum_{k\ge1}\sum_{C\in\mathcal P_k} S_a(|C|),\qquad
 S_a(b)=\text{sum of the first }b\text{ total degrees in }a\text{ variables}.
 \tag{1}
\]
Count monomials with multiplicity, starting with 1 of degree zero. Infinite right side means vanishing. Over an extension of ramification $e$, each original level counts at least $e$ times when the points descend and the smooth model is pulled back.

Take any finite truncation of the tree. In each first residue class use one frame and formal coordinates about one of its points. Evaluation there factors through Taylor coefficients and columns $(\pi^{|\alpha|}z_i^\alpha)_i$ with $z_i$ integral. Expand the determinant along the classes and then by Cauchy–Binet. For a class of size $b$ each surviving minor selects $b$ **distinct** monomials, hence pays at least $S_a(b)$. After extracting the powers, the determinant there is of integral polynomials in the rescaled coordinates. Expand those at each child using integral binomial coefficients and repeat. Truncation modulo any fixed power makes all initial series manipulations finite. Frame changes are units. At depth $k$ original congruence persists through extension depths $e(k-1)+1,\ldots,ek$. This proves (1), including for integral sections defined only after extension on that model.

For $a=2$, $S_2(j(j+1)/2)=j(j+1)(j-1)/3$ and linear interpolation holds between successive triangular numbers. Therefore
\[
 S_2(b)\ge (2\sqrt2/3)b^{3/2}-b .
\]
At the vertices use $j+1/2\ge\sqrt{j(j+1)}$ and between them use convexity. Both the first-layer formula and the leading coefficient are sharp. Take the triangular grid $\pi(i,j)$ with $i+j<h$ and the corresponding monomials over residue characteristic at least $h$. Triangular falling factorials give determinant of valuation exactly $S_2(h(h+1)/2)$. In dimension one (1) is Vandermonde for consecutive powers. This is the integral information lost by just counting the rank of one matrix modulo the prime (06:405–419, 07:263).

**A smaller interpolation set [theorem | unchecked | class].** Let $A/K$ be a geometrically simple principally polarized abelian surface, with symmetric ample line $\Theta$ and the discriminant-six order $\mathcal O$ acting over $K$ with compatible Rosati as in 02b:2536–2564. Explicitly $i^2=-1,j^2=3,k=ij=-ji$, basis $1,i,(1+i+j+k)/2,(-1+i+j-k)/2$, and $i^*=-2i-j,\ j^*=3i+2j,\ k^*=k$. Let $P\in A(K)$ be nontorsion. Put $h=\widehat h_\Theta$, $m=\min_{0\ne\alpha\in\mathcal O}h(\alpha P)$ and $\mathcal R=\det b(e_iP,e_jP)$ with $b(x,y)=(h(x+y)-h(x)-h(y))/2$ in an integral basis. Thus the full bilinear regulator in 08:476–481 is $16\mathcal R$, and [the archive](../../statements_only/statements_only/LangSilvermanConjecture.lean#L317-L335) uses $\mathcal R$. Use $9m^4\le16\mathcal R\le36m^4$ from 02b:2815–2846. No pointwise scalar formula is needed.

For every $n\ge1$ there are $N=n^2$ independent evaluations of $n\Theta$ on $\mathcal O P$ of height at most
\[
                    (8/\pi)n\,\mathcal R^{1/4}.                        \tag{2}
\]
Indeed the orbit lattice in its real span has dimension four (division action) and covolume $\sqrt{\mathcal R}$. Average the number of lattice points in a translated ball of squared radius $u>(2/\pi)n\mathcal R^{1/4}$ over a fundamental domain. Its mean $\pi^2u^2/(2\sqrt{\mathcal R})$ exceeds $2n^2$. Call the points in a successful translate $\Gamma$. Use **differences** so the centre costs nothing. If a divisor $D\in|n\Theta|$ contained $\Gamma-\Gamma$, all $D+\gamma$ would contain $\Gamma$. Their common locus must contain a curve $C$. Otherwise, for every component of one divisor choose another translate missing that component, and bound its contribution to the common finite set by intersection with this other translate. Summing gives at most $D^2=2n^2$. If $C$ exists, $C-\Gamma\subset D$. For two suitably chosen $x,y\in C$, $x-D$ and $y-D$ have no common component. Indeed the bad differences are a finite union of translates of stabilizers of proper irreducible curves, finite by simplicity. These two divisors again contain $\Gamma$, a contradiction. Riemann–Roch gives $h^0(n\Theta)=n^2$. The height of a difference is at most $4u$. Let $u$ decrease to the endpoint using local finiteness of lattice vectors. Only numerical equivalence of translates was used.

**Arithmetic transfer [implication | unchecked | class].** For semistable $A$ assume the global evaluation bound from 02b:351–402, namely normalized finite determinant length divided by $N$ is at most $nt+C$ on independent evaluations of height $\le t$, with $4\mid n$, $C=576(F+\log n)$ and $F=5+h_{\rm st}(A)^++\log2$. Assume its integral evaluation lattices at the selected good primes as in 02b:3452–3459. For each such $v$ put
\[
 D_{v,k}=\#\operatorname{im}\big(\mathcal O\to A(\mathcal O_{K_v}/\mathfrak p_v^k),\
                 \alpha\mapsto\alpha P\big),\qquad w_v=\log Nv/[K:\mathbb Q].
\]
Here $A$ in the reduction denotes the good model. Then for any finite selection of place-depth pairs
\[
 \boxed{\quad (8/\pi)n^2\mathcal R^{1/4}+C\ \ge\
 \sum_{v,k} w_v\left[(2\sqrt2/3)n/\sqrt{D_{v,k}}-1\right]_+ .\quad}        \tag{Q}
\]
Indeed, at most $D_{v,k}$ classes occur. Apply (1), convexity of the power $3/2$, (2) and the global bound. Finite lengths outside the selection are nonnegative. Extension weights cancel the ramification factors. If $\alpha_{v,k}P\equiv0$ there with $\alpha_{v,k}\ne0$, the annihilator contains the left ideal $\mathcal O\alpha_{v,k}$ of index $|\operatorname{Nrd}\alpha_{v,k}|^2$ by the determinant of multiplication in a split matrix algebra. Thus $|\operatorname{Nrd}\alpha_{v,k}|$ can replace $\sqrt D$. Both the element and the direction may vary. A scalar killing an order-$t$ reduction gives price $t^{-2}$, while a norm-$t$ annihilator gives $t^{-1}$.

A sharper discrete version replaces the bracket by $S_2(N/D)/(N/D)$, using the linear interpolation above and $S_2(0)=0$. Pad with empty classes and apply Jensen directly to (1). The value is attained in the partition problem by class sizes $\lfloor N/D\rfloor,\lceil N/D\rceil$. It is positive for **every** $D<N$, and equals $1-D/N$ for $N/2\le D\le N$. Even the last few collisions can be included. This is a sharp bound given only the class count at that level, without asserting simultaneous attainability in an arithmetic orbit.

For a concrete criterion choose $Z>0$, put $J=F+Z+\log(2+1/Z)$ and $n=4\lceil2^{12}J/Z\rceil$. If the selected pairs have $D_{v,k}\le n^2/16$ and $\sum w_v/\sqrt{D_{v,k}}\ge Z$, then
\[
           \mathcal R^{1/4}\ge 2^{-18} Z^2/J,\qquad
                     m\ge2^{-19}Z^2/J .                                  \tag{3}
\]
Indeed $2^{14}J/Z\le n\le2^{15}J/Z$, $\log n\le4J$ and $C\le2880J$. The right side of (Q) is at least $.69nZ$, so $\mathcal R^{1/4}\ge Z/(6n)$. If all $D=1$, use $.90nZ$ and $Z/(4n)$ instead. In particular apply that case to a nontorsion difference $P_i-P_j$ of good depth sum at least $Z$ over a common field with the action and polarization fixed by the conjugations. Its Gram form is bounded above by four times the Gram form of $P$ by the triangle inequality on every rational direction. Thus $\mathcal R(P)^{1/4}\ge2^{-19}Z^2/J$. Compare (165) in 02b with its own height parameter. The new test (3) also makes sense when $k(P)=k$. No assertion of a large sum in (Q) follows from compactness.

### 1.2 The missing CM-period price

**Exact odd denominator [theorem | unchecked | class].** The following concerns the horizontal solution at the smooth CM point in 04:427–465, distinct from the cusp quotient in [D6.5](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L159-L166). Put $t=b-1$ on $y^2=x(x-2)(x-b)$ and $s=\sigma+1$ for the slope of the line $(x+\sigma)dx/y$ with $\sigma(1)=-1$. If $B_N$ is the least common denominator through degree $N$, then
\[
 v_p(B_N)=
 \begin{cases}0 & p\equiv1\bmod4,\\
 \lfloor(N+1)/(p+1)\rfloor & p\equiv3\bmod4
 \end{cases}
 \quad(p\ \text{odd}),\qquad
 \log B_N=\tfrac12N\log N+O(N).                                            \tag{4}
\]
In particular the inert radius is exactly $p^{-1/(p+1)}$. It is the quotient which fails the exponential-denominator requirement for a G-function.

Write $\omega=dx/y$. Reducing $d(y/(x-b))$ gives $\partial_b\omega=(x-b)\omega/(2b(b-2))$ in cohomology, and $\partial_b(x\omega)=\omega/2+b\,\partial_b\omega$. Horizontality gives
\[
 2(t^2-1)s'=s^2+2ts+1,\quad s(0)=0,\qquad
 s=2(1-t^2)f'/f-t,\quad f=\sum_{j\ge0}
 \frac{\prod_{i<j}(4i+1)^2}{4^j(2j)!}t^{2j}.
\]
Substitution gives the Legendre differential equation $(1-t^2)f''-2tf'-f/4=0$. In the coefficient of $t^{2j}$ the contribution at $q=p^k$ to the valuation is twice the count of $q\mid4i+1$ for $0\le i<j$, minus $\lfloor2j/q\rfloor$. This quantity is at least $-1$. For $q\equiv1\bmod4$ the first index $(q-1)/4$ makes it nonnegative in every remainder class. For inert $p$ the first possible deficit is $2j=p+1$ and is exactly one there (first index $(3p-1)/4$). Thereafter the total deficit is strictly less than $2j/(p+1)$. For $2j<p^2$ this is immediate, and for $p^k\le 2j<p^{k+1}$, $k\ge2$, use $k<p^k/(p+1)$.

Thus the nonconstant coefficient attaining the lower linear valuation boundary is unique at $D=p+1$. In $2tf'/f$ the coefficient of $t^{mD}$ has unique lowest term $2D(-1)^{m-1}f_D^m$ of valuation $-m$ by the geometric-series expansion. Multiplying by $1-t^2$ and subtracting $t^2$ does not affect it. All other terms obey the same lower line. This proves the exact floors and radius. The dyadic loss through degree $N$ is at most $2(N+1)$ by the factorial bound and the same product expansion. Sum (4) by the prime number theorem in the two fixed progressions modulo four and partial summation. The unfactored periods $f,tf'$ pay only $O(N)$ in log denominator by the prime-power count. The distinction is material before invoking any approximate André argument. No arithmetic Kodaira–Spencer or modular-degree bound is inferred.

### 1.3 How many primes can the connected circuit miss?

**Partial support [implication | unchecked | class].** Use the four forms $X,Y,Z,X+Y+Z$ over $\mathbb Q$ in [Row 18](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L68). The full-support conic is already in [Track 1 §1.3](astra63_w20_track1_atg_core_dissection_and_3wall_engine.md). The following optimizes the prime loss in that construction. It is important to use $c=a+b$ with $a,b$ positive coprime. The test $(a,b,ab)$ in the discussion around 06:367–379 is on the exponent boundary using just primes of $ab$. Its fourth value $a+b+ab$ introduces a different radical.

Let $S$ be any finite set of rational primes. Write $d_0$ for the part of $|d|$ outside $S$, and $P=a_0b_0c_0$. Permute and sign the three numbers as $u+v=w$ with $v_0$ largest and $|w|$ the larger remaining magnitude. Thus $|w|\ge c/2$. Use
\[
 z=(u^2,uv,vw),\quad X+Y+Z=w^2,\quad M=\|z\|_\infty,\quad c^2/12\le M\le c^2 .
\]
The lower bound follows from $w^2\le3M$. The vector is primitive and each frame unimodular. Select coordinates at infinity and omit a unit from the four values at each $p\in S$. The exact product in the archive, including the finite normalizations, is
\[
 \frac{u_0^3 v_0^2 w_0^3}{M^3w^2}
 =\frac{P^3}{v_0 M^3 w^2}\le\frac{P^{8/3}}{M^3w^2}.
\]
This follows by multiplying the four values at each finite place. The exponent $8/3$ is sharp for the numerator given only the product and ordering. Even $S=\varnothing$ and $(a,b)=(l,l+1)$ give comparable factors. Consequently
\[
 P\le4^{-3/8}c^{3n/(4(n+1))}\quad\Longrightarrow\quad
 \mathrm{LHS}\le M^{-3-1/(n+1)}.                                      \tag{5}
\]
For $P=1$ choose $w=c$ directly and take $n=0$.

Every primitive normal $(r,s,t)$ satisfies $v\mid r,\ u\mid t$. If $rt\ne0$ its house is at least $\max(|u|,|v|)\ge c/2$. If $t=0$ the price is the same from $ru+sv=0$. If $r=0$ the price is $\max(|u|,|w|)$. Thus when $c>2e^{1024}$ no permitted normal exists, since the list height is zero. Under Row 18 and (5),
\[
 \log c\le\big(\log12+\mathrm{singleBound}(3,4,1,n)(1+\sum_{p\in S}\log p)\big)/2.
\]
One can discard primes in increasing order of their exponent when minimizing cost per log radical removed in the fractional relaxation, since removing $p$ costs $v_p(abc)\log p$. This gives an explicit family for testing a proposed linear extraction theorem with controlled missing support. The fixed quadratic $XZ-XY-Y^2$ still vanishes. The conclusion does not deliver the $1+1/(n+1)$ exponent of [Row 02](../../statements_only/statements_only/AbcInequalityRationals.lean#L14-L42). In the separate public wrapper of Track 1 §1.2 the exact integral condition is $S_{\rm len}^{50}\le4n+29$, since $3^{2^{2^{3S_{\rm len}^{50}}}}>T_3(12n+90)$ already at equality $3S_{\rm len}^{50}=12n+90$. This is a constraint on that deduction only.

### 1.4 Two finite tests for a proposed period space

**Finite Krichever rigidity [theorem | unchecked | class].** Let $C$ be a smooth projective complex curve of genus $g\ge3$. Let $U\subseteq H^0(C,K_C)$ have products spanning $H^0(C,2K_C)$. Let $C'$ be an integral projective complex curve of arithmetic genus $g$. At smooth marked points with local parameters suppose that for a basis of $U$ there are regular dualizing differentials on $C'$ matching the first
\[
                             J=8g-7                                       \tag{6}
\]
coefficients, beginning with the constant term **in the frame $dq$**. Then $C'$ is smooth and the two pointed curves are isomorphic. The product hypothesis is stronger than in Discovery R2 Theorem R. The new feature is a finite length in place of exact common series.

Indeed, on the normalization $Y$ of $C'$, the matched forms live in $L=K_Y(\mathfrak C)$ by the Rosenlicht residue description, where $\mathfrak C$ is the conductor divisor. Multiplying a regular dualizing differential by any conductor section annihilates the principal parts because arbitrary regular local multipliers on the normalization are then allowed in the residue test. The conductor bound $\deg\mathfrak C\le2(g-g_Y)$ gives $\deg L\le2g-2$ (Discovery R2 Theorem Q). Choose combinations of products giving a basis of $2K_C$ and take identical combinations on $Y$. These sections of $L^2$ are independent by the matching jets and $J>4g-4$ on $C$. In particular their map is nonconstant and defined at the marked point. For a quadric in the ideal of the bicanonical image its substitution on $Y$ is a section of $L^4$, zero to order $\ge J>8g-8$, hence identically zero. The classical high-degree theorem for curves (property $N_1$ for degree $\ge2g+2$) gives a very ample $2K_C$ with ideal generated by quadrics since $4g-4\ge2g+2$. After removing common base points this gives a nonconstant map $Y\to C$ preserving the marked point. Riemann–Hurwitz forces degree one and $g_Y=g$. Thus $C'$ is smooth. No conclusion about the entire formal parameter can follow just from these jets. This argument also applies when the other lift could have been non-Gorenstein.

For a check with a proper $U$, on the smooth Fermat plane quintic use $X^2-Z^2,Y^2-Z^2,XY,XZ,YZ$. The 15 products have rank 15 in the plane quartics. This is an exact test of the span hypothesis. It does not certify a candidate Euler series as a differential. The same argument would use $d(2g-2)+1$ coefficients if the $U$-image were already embedded and cut out in degree at most $d$, by substituting those equations directly.

There is also a finite test under the original birationality hypothesis alone, if only an abstract isomorphism is needed. Take $J=(2g-2)^2+1$. The $U$-image has degree $d\le2g-2$ and is set-theoretically cut out in degrees at most $d$. Indeed for a point outside it choose a codimension-two linear space through the point missing the curve, and project to a plane from a general hyperplane of that space avoiding the point. The plane image has degree at most $d$ and misses the projected point. Pull its equation back. In the plane use the curve equation directly. The image cannot be a line under birationality at genus $g\ge3$. The same degree and jet argument now puts the candidate image on this curve. Its map factors through the normalization $C$, and Riemann–Hurwitz again concludes. This last proof leaves the choice of branch over a singular image point open.

**Last extension in R10 [implication | unchecked | class].** Take the situation of 01b:4018–4077, equations (131)–(136), with $K=\Gamma(M)$ torsion free as there. In the last additive quotient $h=1$ it suffices to use $r\ge1$ distinct eligible splitting primes with
\[
                           2^r>2g(X(M)).                                   \tag{7}
\]
Here each prime is $1\bmod M$, has the stated conjugation and splitting identities, and acts on the same finite coefficient space. This replaces a linear count using infinitely many primes by a logarithmic count in the compact Betti number.

To see this, the projected slots $z_i=e_i-\mathbf1/(p+1)$ have $h$-fold tensor Gram with diagonal $p^h$ and off-diagonal $(-1)^h$ after scaling by $(p+1)^h$. For $h\ge2$ it is positive definite. For $h=1$ its kernel consists of constants. Using the pullback injectivity in (131) on the sum-zero slots and the commuting involutions of (136) gives a common eigenfunctional with nonzero additive period $f:K\to\mathbb C$, satisfying
\[
 \sum_i f(B_i\gamma B_i^{-1})=\epsilon_p\,2\sqrt p\, f(\gamma),
 \qquad \gamma\in\Gamma(Mp),\qquad \epsilon_p\in\{1,-1\}.
\]
For every cusp loop $\delta=gT^M g^{-1}$ take $\gamma=\delta^p$. The adjugate calculation (132) gives $p^2+p$ times $f(\delta)$ on the left (one exceptional line) and $\pm2p\sqrt p$ times it on the right. These scalars differ. Thus $f$ factors through compact homology of rank $2g(X(M))$. Now **every** $\gamma\in K$ has a positive power in $\Gamma(Mp)$. Divide the identity on that power by its exponent. It follows that $V=\operatorname{span}_{\mathbb Q}f(K)$ is stable under multiplication by every $\sqrt p$ in the list. A single nonzero value times the $2^r$ products of distinct square roots gives independent vectors by the sign automorphisms of the multiquadratic field. This contradicts (7). Finite-dimensionality and the earlier reduction to (133) remain inputs. The finite jet test (6) does not imply those inputs.

### 1.5 Two disjoint windows can recover the signed mass

**A coarser sampling identity [equivalence | unchecked | class].** Use a fixed Galois extension over $\mathbb Q$, a real-valued virtual character $F$ without trivial constituent, and the **top-field ERH** expansion of R10 (01b:1087–1155). Write $m_\gamma$ for the signed order of $F$ at $1/2+i\gamma$, $\psi=\mathrm{Reg}-1$, $b_\gamma$ for the order of $\psi$. Cyclic restriction makes the Heilbronn function bounded in modulus by its degree $m_{\rm top}$. Orthogonality gives $\sum_\chi m_\chi^2\le m_{\rm top}^2$. Thus $b_\gamma=m_{\rm top}-m_1\ge0$ and it is positive wherever $m_\gamma\ne0$.

Let $w$ be even, nonnegative, smooth, supported in $[-1,1]$ with mass one, $H(x)=\int w(u)e^{ixu}du$, $I=\int w^2$. Put $W\to\infty$, $W=o(T)$, $\ell_j=T+3jW$, $j=0,1$, and $\nu_A=|G|^{-1}\sum_g A(g^2)$. Use exactly
\[
 P_{A,j}(y)=-\sum_{p\ {\rm good}}\frac{\log p}{\sqrt p} A({\rm Fr}_p)p^{-iy}
 W^{-1}w((\log p-\ell_j)/W)-\tfrac12\nu_Ae^{-i\ell_j y}H(Wy).
\]
For any continuous compactly supported $\phi\ge0$ and $y_k=k\pi/W$,
\[
 \boxed{\lim_{T\to\infty}\frac1{8I}\sum_{k\in\mathbb Z}\phi(y_k)
 \left[|P_{\psi-F,0}(y_k)|^2-|P_{\psi+F,1}(y_k)|^2\right]_+
 =\sum_\gamma\phi(\gamma)b_\gamma(-m_\gamma)_+.}                           \tag{8}
\]
The mark counts coincident orders together. For cutoffs equal to one on $[-A,A]$, a liminf strictly below one for each positive integer $A$ is equivalent to absence of negative orders on the line. This is a criterion, with no claim that the required arithmetic inequality holds.

Indeed the line expansion has response $m_A(\gamma)e^{i\ell_j(\gamma-y)}H(W(\gamma-y))$ near each isolated ordinate, up to $O_D(W^{-D})$ for every $D$ uniformly on that fixed neighborhood. This is the precise analytic input. It follows in R10 by the one-sided explicit formula, dropping powers $\ge3$ exponentially, evaluating squares by fixed-field Chebotarev and using the summable weighted order tail. On a fixed enlarged compact there are only finitely many distinct ordinates. Off their disjoint neighborhoods the responses are rapidly small. Squaring removes the individual phases. The maps involved are uniformly Lipschitz on the resulting bounded range, so summing errors over $O(W)$ sites costs $o(1)$. At a mark the main term inside the positive part is $-4b_\gamma m_\gamma|H(W(\gamma-y))|^2$. Parseval on $[-1,1]$ gives
\[
                      \sum_k|H(x-k\pi)|^2=2I .
\]
The rapid tails are uniform in the shift modulo $\pi$. Thus one can freeze $\phi$ at the mark by uniform continuity, proving (8), including a mark on a cutoff edge. Spacing $\pi$ in the scaled variable is maximal for this shift-independent identity if $w>0$ in the interior. At spacing $\Delta>\pi$ the first nonconstant Fourier coefficient of the periodized square is $(2\pi/\Delta)\int w(u)w(u+2\pi/\Delta)du>0$. The two prime intervals are disjoint but each modulus square retains its self-pairs. R10's four-window product removes that cost.

**What the sign tests.** For $A_5$, label a faithful character of $C_5$ by $\lambda$ so that $\theta=\chi_3-\chi_{3'}=\operatorname{Ind}(\lambda-\lambda^2)$ by restriction of the five irreducibles. Its restriction is $\lambda+\lambda^4-\lambda^2-\lambda^3$. Thus the bare difference fails cyclic positivity. In fact its quotient has a pole by the [Track 1 argument](astra63_w20_track1_atg_core_dissection_and_3wall_engine.md) at the paragraph on a 5-cycle. The common conductor and gamma factors cancel. An entire quotient would have finite order by Brauer and the finite-order quotient theorem, be bounded on both outer half-planes by the functional equation and hence everywhere by the strip Phragmén–Lindelöf theorem. Constancy contradicts the different 5-cycle Euler factors and Chebotarev. Both orientations work. A difference of two nonnegative orders can have either sign. Accordingly (8) must be applied to the actual irreducible or a required genuine comparison. Applying it to $\theta$ is a positive control for detecting a pole under location, and cannot be an Artin proof.

For the 41959 example write $D_{73}=R+B-4d$ in the notation of [R16 (5)](astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md#L95-L117). If $R,B,d\ge0$ at each mark, apply the same calculation with $|4P_{d,0}|^2-|P_{R+B,1}|^2$ and denominator $2I$, writing the packet labels also for their virtual characters. It measures $(4d+R+B)(-D_{73})_+$ exactly. The packet $R=0,B=2,d=1$ gives 12 instead of zero for $d=0$. These are feasible cone data, without any assertion of analytic realization. The square correction must be formed for each input separately. The degree-73 indicator itself is $-1$. This version asks for a comparison with a monomial input and a central zeta ratio plus the ordinary row. Its unsolved part is an estimate on actual primes.

### 1.6 A uniform disk bound for DS-C, DS-RD and DS-RM

**Archimedean energy [theorem | unchecked | universal].** At a complex elliptic curve in the canonical local normalization, for any $A\ge2$ distinct points,
\[
 \sum_{i\ne j}\lambda(z_i-z_j)
 \ \ge\ -A\left(\tfrac12\log A+\tfrac1{12}\log^+|j|+\tfrac1{50}\right).    \tag{9}
\]
Pairs are ordered. This replaces the $16/5$ in 03:4581–4621 and (164) in 02b. It can be obtained without a quoted numerical discrepancy constant.

Scale the lattice to $1,\tau$ in a modular fundamental domain and put $y=\Im\tau$. The mean-zero Green function has $\Delta\lambda=2\pi/y-2\pi\delta_0$ on the torus, with Euclidean Laplacian. Its constant after adding $\log|z|$ at zero is $-\log(2\pi|\eta_D(\tau)|^2)$ by the product formula for the elliptic Green function ($\eta_D$ is Dedekind eta). Spread each point by a uniform planar disk of radius $R$ and push down. The whole energy including self-terms is nonnegative by Fourier expansion, since each nonconstant coefficient of the kernel is positive and the constant is zero. Equivalently use the Dirichlet integral of the potential of the centered bounded density.

For two independent disk offsets $U,V$, the difference is radial with $\mathbb E|U-V|^2=R^2$. The function $\lambda(z)-\pi|z|^2/(2y)$ is superharmonic on the plane, so each off-diagonal average is at most the old value plus $\pi R^2/(2y)$. Adding $\log|z|$ cancels the singularity at the origin for the self-term and leaves a superharmonic function, even if the disk overlaps other lattice translates. On the unit disk the average of $\log|x-V|$ at $|x|=r\le1$ is $(r^2-1)/2$ by circular averaging of $\log\max(r,s)$. Hence $\mathbb E\log|U-V|=\log R-1/4$. Each diagonal contribution is at most
\[
 -\log(2\pi|\eta_D|^2 R)+1/4+\pi R^2/(2y).
\]
Take $R^2=y/(\pi A)$. The old off-diagonal sum is at least
\[
          A\left[-\tfrac12\log A+\log(2\sqrt{\pi y}|\eta_D|^2)-3/4\right].
\]

For $\sqrt3/2\le y\le1$ use $q=e^{2\pi i\tau}$, $|q|<1/230$. The last two terms in the bracket are at least
\[
          \tfrac12\log(4\pi y)-3/4-\pi y/6-460/229^2>-1/50.
\]
Indeed the log product loss is bounded by $2|q|/(1-|q|)^2$, and the concave expression need only be tested at $.866,1$. For $y\ge1$, $|q|<1/500$ and $|E_4-1|\le240/(500-16)<1/2$ using $\sigma_3(l)\le l^4\le16^{l-1}$. Since $j=E_4^3/\eta_D^{24}$, adding $\log^+|j|/12$ gives a lower bound $\frac12\log(4\pi)-3/4-\frac14\log2>0$. The checker encloses the needed exponentials by rational Taylor remainders.

The $\log A$ coefficient is optimal. For the full $n$-torsion of a fixed torus the sum is $-A\log n$ with $A=n^2$. Indeed $\sum_{T\in E[n]}\lambda(z+T)=\lambda(nz)$ by equality of the distributional Laplacians and means. Compare constants at zero. No optimality claim is made for the additive $1/50$.

**Finite mass and the height floor [theorem | unchecked | class].** Use absolute heights, weighting each finite integral valuation by $\log Nv/[K:\mathbb Q]$, and the origin polarization. Let $E/k$ be an elliptic curve over a number field, $P_i,P_j$ two conjugates of $P$ over $k$ with $R=P_i-P_j$ nontorsion. Sum in one normal field of definition and pass to semistable reduction when computing local heights. Write $H=h(j_E)=H_{\rm fin}+H_\infty$. Let $g$ be the depth sum for $R$ at good places of $k$, and $m$ the log pole mass of any subcollection of multiplicative places upstairs where $R$ has phase zero. These include every prolongation where the two labels lie in the same inertia orbit at a multiplicative prime of $k$, since Tate parameters have equal valuations and nonsplit multiplicative reduction splits unramifiedly. Potentially multiplicative additive places require the twist character before using the inertia argument.

For every $A\ge2$,
\[
 \widehat h(P)\ge\frac{3}{2A(A+1)}
 \left[g+\frac{A+1}{12A}m-\frac{H_{\rm fin}}{12A}
 -\frac{H_\infty/12+(\log A)/2+1/50}{A-1}\right].                          \tag{10}
\]
In fact for sorted phases $0\le t_0\le\cdots\le t_{A-1}<1$, put $d_i=t_i-i/A$. Direct expansion of $B_2(x)=x^2-x+1/6$ gives
\[
 \sum_{i,j}B_2(\{t_i-t_j\})=1/6+2A\sum_i(d_i-\bar d)^2.
\]
Use $\sum_{i,j}|t_i-t_j|=2\sum_i(2i-A+1)t_i$. Thus the uncounted multiplicative loss from the off-diagonal sum is only $(A-1)\log|j|_v/12$, sharp for the Bernoulli part at equally spaced phases. The counted gain is $A(A-1)\log|j|_v/12$. Apply this to $R,\ldots,AR$. Good depths persist, potential good places cost nothing after extension, and (9) handles infinity. The global left side of the energy inequality is $A^2(A^2-1)\widehat h(R)/6$ and $\widehat h(R)\le4\widehat h(P)$. This proves (10).

In particular
\[
 0<\eta\le1,\qquad g+m/12\ge\eta H,\qquad H\ge6+6\log(1/\eta)
 \quad\Longrightarrow\quad
                     \boxed{\widehat h(P)\ge\eta^3 H/5.}                    \tag{11}
\]
For $\eta\ge1/3$ take $A=2$ and use $(\eta-1/12-.37/6)/4\ge\eta^3/5$, by concavity of the difference and its endpoint values. For smaller $\eta$ choose $A=1+\lceil1/(3\eta)\rceil$. Then $A\le1/\eta$, $A+1\le4/(3\eta)$, and $H/[12(A-1)]\le\eta H/4$. The other loss is at most $3\eta(\log(1/\eta)/2+1/50)\le\eta H/4$. This even gives $9\eta^3H/16$ in this range.

**Which pairs pay.** Use the repair in 02b:3390–3432. Here are the details needed to apply (11). Write $F=k(P)$ with $r$ labels and let $F^\flat$ be the fixed field of the stabilizer of $P$ modulo torsion in a normal closure, with $f$ blocks of size $b$, $r=fb$. For $f>1$ one may take
\[
 g+m/12\ge\frac{\max(\delta_g(F^\flat/k),\delta_g(F/k)-(b-1)\log2)
                       +H^\flat_{\rm ram}/(6f)}{r-b}.                     \tag{12}
\]
The $\delta_g$ are differences of normalized log root discriminants restricted to good places. $H^\flat_{\rm ram}$ counts base multiplicative pole mass ramified somewhere in the block field.

At each completion use a monogenic integral generator $\alpha$ over the base local integers. Properness gives agreement of the two integral maps modulo $\sigma\alpha-\alpha$ for every other local embedding. The derivative product sums these orders to the different exponent. Within one block use the same generator over the intermediate integers and subtract those **orders** first. Transitivity leaves the block different. Alternatively a nonzero torsion difference has good depth sum at most $\log2$, by the formal group bound $\log p/(p-1)$ at the single possible residue characteristic. This gives the maximum in (12) per label after absolute normalization. At a ramified block prime some inertia element moves a whole block and gives $b$ distinct unordered cross-block pairs at each prolongation. Sum and divide by $r(r-b)/2$ to get (12). No transitivity on ordered pairs is needed. Use a formal parameter only on the formal kernel and zero intersection elsewhere. When $f=1$ (12) supplies nothing. Finite mass can still be used directly for a known nontorsion point with an appropriate height comparison.

### 1.7 B5 at a split good prime

**A local obstruction [counterexample | unchecked | instance].** For the two-multiple idea of 08:104–106,298 take $1-1728a=-1727\beta^2$, $s=\beta\sqrt{-1727}$ in the local algebra. Complete the square and put $u=x+1/12$, $Y=y+x/2$. The equation becomes
\[
             Y^2=u^3-u/48+s/864 .
\]
At $29\mid\beta$, both $-1727=10^2\bmod29$ and $-1$ are squares. For example take $\beta=29$ locally with the two signs in the split algebra. The reduced equation is the good curve $Y^2=u^3+3u$. Choose on the two branches $(u,Y)=(1,2),(7,4)$. Both lift independently by Hensel since $2Y$ is a unit. The doubled abscissas from $(u^2-3)^2/(4(u^3+3u))$ are $22,24$. Consequently
\[
 \det\begin{pmatrix}1&22\\7&24\end{pmatrix}=15\bmod29,\qquad
 \det\begin{pmatrix}x_+&x(2P)_+\\x_-&x(2P)_-\end{pmatrix}=25\bmod29 .
\]
Even at a zero of $\beta$ neither determinant has a forced factor of $\beta$. This refutes automatic removal of the square factor by the local resultant and these two rows. Being relatively prime on one branch gives no proportionality across two branches. It does not construct a global point with prescribed components or exclude a global auxiliary relation. In fact at fixed smooth specialization the three functions $1,u,u(2P)$ are linearly independent, since the third has a pole at nonzero 2-torsion while the first two do not. Over an infinite residue field the same obstruction survives any independent constant recombination of these functions into two rows.

**A density tradeoff [implication | unchecked | class].** Use instead the imaginary quadratic family of 08:49–79 with **all** component hypotheses there, $m=[K:K_1]<q_1$, $H=\log A$, $A<Q<2A$. The trace proof already corrected in 02b:2452–2479 gives $(H/3-\mathcal Q_2)/(4m)-4$ for $\widehat h_{\rm good}+\widehat h_\infty$. A pole of order $2k$ on one of two split branches for $m=1$ can cost $2k$ in the trace coefficient while contributing only $k/2$ to normalized height in base place units. At infinity one must likewise account for both branches. These observations explain why I use $4m$. They do not disprove an improved global bound by a different proof.

Write $M^2$ for the largest square dividing $N_Q=(1728A-1)^2+1728Q$. The normalized floor sum $\mathcal Q_2\le(\log M)/2$ by taking the norm in the quadratic field and noting that adjoining $i$ is unramified outside 2, with no floor contribution at 2 or 3. For $0<\delta\le1/3$ this gives
\[
 \widehat h_{\rm good}+\widehat h_\infty
       \ge (1/3-\delta/2)H/(4m)-4                                      \tag{13}
\]
outside $O(A^{1-\delta}+A^{2/3})$ exceptional integers $Q$, hence the same exception bound among the permitted primes. Indeed count integer multiples of $M^2$ in the interval of length $1728A$ for $A^\delta\le M\le A^{2/3}$ by summing $1+1728A/M^2$. Above this range the complementary factor $l=N_Q/M^2$ is $O(A^{2/3})$. For each $l$ the allowed $M$ sit in an interval of length $<1$ because $1728A-1<\sqrt{N_Q}<1728A$. At $\delta=1/3$ the price is $H/(24m)-4$ with $O(A^{2/3})$ exceptions. This counting does not transfer to the square-specialized real family just considered.

### 1.8 Sharp loss at a Bridge A crossing

**Contact inequality [theorem | unchecked | class].** In the semistable chart of 08:212–242,491–507 and [Q3](astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md#L411-L431), put $a=g-1\ge1$ and
\[
 F(s)=2a-\rho_g(s)=\max_{0\le x\le1}(2ax-3sx^2)
 =\begin{cases}2a-3s&3s\le a,\\ a^2/(3s)&3s\ge a.\end{cases}
\]
Expand an integral contact into $t\ge2$ nonzero columns, allowing repetitions. Write $m_{ji}\ge0$ for the integral thicknesses on at most $3a$ active rows, $M_j=\sum_i m_{ji}$, $s_i=\sum_{j:m_{ji}>0}1/m_{ji}$ and $s=\sum_j1/M_j$. For an allowed ramification index $e\ge1$ dividing all $M_j$,
\[
       \boxed{\frac{eF(es)}{\sum_iF(s_i)}\le\frac{18e(t-1)}{t^2}.}           \tag{14}
\]
Using the full allowed ray prices in the denominator only strengthens this inequality. For $e=1$ the largest possible ratio over all such charts in this numerical model is a supremum of $9/2$, attained in the limit at $t=2$.

For each row the largest entry is at least $M_j/t$, and each other reciprocal costs at most one. Thus $\sum_i s_i\le3a(t-1)+ts=:U$. The decreasing convex $F$ gives $\sum_i F(s_i)\ge tF(U/t)=a^2t^2/(3U)$ since $U/t\ge a/3$. The product $U eF(es)$ is decreasing in $s$. On the first branch the derivative divided by $e$ is $2at-9ae(t-1)-6ets<0$, and on the second branch $U/s$ decreases. Evaluate at zero to obtain (14).

For sharpness take $t\mid3a$, all $3a$ rows, and in each row a large entry $L$ in one column with all other entries one. Balance the distinguished columns and send $L$ to infinity with $e\mid L+t-1$. Each column has gcd one and $s_i\to3a(t-1)/t$ while $s\to0$. The quotient tends to the right side. These are contact matrices, without a claim of geometric realization by a fixed family. For an index cap $E$ there is no deficit when $t\ge18E-1$ by $t^2\ge18E(t-1)$. For smaller $t$ the point is the actual worst ratio. The new ray coefficient still has to be supplied by geometry in [Row 05](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L240-L290).

### 1.9 Quantitative checks on the two continuing arguments

**A more economical count for actual good reductions [theorem | unchecked | universal].** During this pass *Programm-A* *(private archive)* added §§1.77–79 (read at SHA-256 prefix 25084637db32a96f). In (247)–(248) the number of contributing rational primes for a multiplier $a\ge1$ is at most
\[
                  5\sqrt a\,\tau(a)^2 ,                                   \tag{15}
\]
even allowing arbitrary residue degrees and choosing a different curve or twist at each prime. Here $\tau$ is the divisor function. This improves the $O(a^{9/5})$ bound used in (251). The assumption is exactly that the selected reduction has order equal to the **exponent of the chosen finite elliptic group**. Count distinct residue cardinalities, not places with multiplicity.

Indeed write the group as $C_h\times C_n$, $h\mid n$. The support condition is $n\mid a$. For each $n\mid a,h\mid n$, the Weil pairing gives $h\mid q-1$ since the full $h$-torsion is rational and the geometric $p$-torsion has rank at most one. Hasse inverted gives
\[
             (\sqrt{hn}-1)^2\le q\le(\sqrt{hn}+1)^2 .
\]
Thus at most $1+4\sqrt{n/h}$ integers $q$ in the appropriate progression are possible. There are at most $\tau(a)^2$ pairs and each prime power has only one base prime. For fixed residue degree $f\ge2$, $p^{f/2}$ is in an interval of length two, giving the further bound $3\tau(a)^2$. In normalized units the weighted sum in (247) is at most $10\sqrt a\,\tau(a)^2\log(a+1)+\log a$, since $q\le(a+1)^2$, the weights over a rational prime sum to one, and $\sum_p v_p(a)\log p=\log a$. Thus the small-multiple error at $a\le N^{7/10}$ from these places is $O_\epsilon(N^{7/20+\epsilon})$, against $N^{13/10}$ on the other side of (251). This checks one cost in the proposed obstruction only. In particular no uniform bound on a prescribed point's reduction order follows.

**Toric directions and sublevels [implication | unchecked | class].** For 02b:4087–4134,4629–4670 retain the semistable field, all Hom and the ordering with later types and complement good. If the span of the translates of the toric vector $e$ is $\mathbb Z_\ell e+\ell^t\mathbb Z_\ell f$, the orbit of its annihilating covector has the dual elementary divisors, by the two-dimensional determinant pairing. Independent left and right translates of $e_{12}$ therefore span matrix units with factors $1,\ell^t,\ell^t,\ell^{2t}$ in some order. For example the four translates using the lower unipotents with parameters $0,\ell^t$ on each side have determinant of absolute value $\ell^{4t}$. Using only paired translates need not span all four directions. After clearing earlier blocks, this recovers the price $c_i\mid\operatorname{lcm}_{j<i}(c_j)n_{iv}b_{iv}^2$ in (195). The operation at the residue prime is on lattices, without an inertia logarithm.

Quotient by the largest globally stable local toric subgroup. The new pole order is $n_{iv}b_{iv}$, and $b^+=1$ since a further such subgroup would pull back to a larger cyclic toric subgroup. A subsequent globally stable cyclic kernel of order $N$ has zero intersection with the toric direction by uniqueness of subgroups of each order. The $N$ toric roots therefore inject into the reverse kernel and exhaust it. The **ordered** cost, this saturation argument and (15) can test proposed small reduction images before applying (Q). They give no lower bound on the number of such primes. Section 1.73 still needs (5) on the chosen quotient, complement and torsion inputs. Its absolute gap alone does not give the linear estimate on a generating sublevel. The later §1.76 uses additional conductor and trace-gcd conditions (237)–(238), or a substitute price. Section 1.77 removes them for the torsion conclusion on rational elliptic types.

The rounding in 02b:30–45 can be sharpened. Given its three inputs (1), keep $B\ge\max(T_0,Y)$ integral but use **$B>8G$** for $G\ge1$ instead of $B\ge16G$. At integer $T\ge1$ let $j=\lceil2\sqrt{GT}\rceil$. If $j\ge3$, then $BT>2(j-1)^2\ge j^2-1$, so $\lfloor\sqrt{BT}\rfloor\ge j$. For $j=2$ this is immediate. The free quotient ball count $T_0(1+2\sqrt{GT})^s$ for rank $s\le r$ fits exactly. At $T=0$ use torsion only. Neither the single-point gap nor the regulator estimate $G^{1-r}M_A/Y$ requires the old factor 16. The infimum 8 for this real-to-integer comparison is sharp for real $G$ by $B=8,T=1,G\downarrow1$ from above. This is no lower bound on the best packing theorem or on the archive constant.

**R10 transfers and audit limits [implication | unchecked | class].** These checks price the stated inputs. I found no contradiction in the following numerical steps. This is not an independent audit of the global analytic or moduli arguments.

| R10 source | Exact reuse | Checkpoint qualification |
|---|---|---|
| capacity, 01b:2367–2459, (30)–(31) | A balanced orbit limit gives at least half the maximum cut entropy. For the two identity wires of dimension $m$, cut $12\mid34$ has entropy $2\log m$. Use the full $\log m$ as a rejection test for a proposed Track 1 tensor. | An approximate witness of log loss $l$ needs $\kappa l<\delta^2$ and pays $p l/(p-1)$ for Rényi index $p>1$. Neither one marginal nor a mod-prime rank gives the simultaneous integral lifts in (30). |
| powers, 01b:3102–3124,3154–3168,3201–3207 | The free-monomial determinant costs $S_h(L)$ for a smooth residue class with a unit Jacobian minor. This is the single-level source of (1). Passing to all depths on one smooth integral model avoids a second prime choice. | Moving cuts still need the deletion argument. Equation (70) counts **arguments**, so projections require multiplicity control. The two $r^8\pm4$ examples with $O_\epsilon(X^{31/32+\epsilon})$ exceptions are Row **02** by [catalog order](../../wiki/pages/01-lean-forensics-catalog.md#L49-L50), despite the Row 01 label in 01b. |
| Motohashi, 01b:2603–2665,2917–2931 | With $a_7=3-(12/5)e^{-.26096/8}$, $\ell=(a_7-1/2)/2$, equating the two $y$ bounds in (46) gives $\beta=1-3(1+a_7)/(2(10-\ell+3(1+a_7)))$ in $(.8316528,.8316530)$. The third term has slack since $10/3+25/4+5\ell/3<10-\ell$. | Use $a<a_7$ and open intervals. At $.795$ the required $y>5.59$ and $y<4.10$ conflict even at the best endpoint. This checks the cost of (45), without certifying local monodromy or any signed inequality on the line. |
| flow, 01b:3229,3268–3300,3468–3510 and live R10:3461–3493 | For the indicated even doublet, the finite list uses a prime in the **specified** progression for each generator and all nonprincipal twists there. Under location, (80) counts occupied intervals. Without location, (79) prices squared Laurent masses with a log weight. For (164), the fourth power comes from two-prime products of multiplicity at most two. | With $M$ low-pole twists, the Hölder cost $X^{-1/2}X(X/\sqrt{\log X})M^{1/4}$ is $o(X^2/\log^2 X)$ at $M=o(X^2/\log^6 X)$. An $O$ at the endpoint does not give this conclusion. The proof uses the contrary subsequence. Finite phase tests certify no population bound. |
| rank, 01b:3919–4077,4141–4165 | On the last extension one gets (7) from cusp removal, then closure under multiplication by the radicals. | A rank bound has to hold modulo the very error space $\mathcal I_\alpha$ in (124), with $\alpha>2$. Samples at splitting primes test the last step only. |

The sign information in (8) can be summed over any **fixed** cutoff. Using a growing block in (80) needs either an iterated limit for each block or uniform control of near coincidences. Three distinct restrictions are involved here, namely location, sign and population. I have kept them separate.

### 1.10 What was actually checked

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standalone Python verifier](../checks/astra63_w20_hindsight_archaeology_check.py) uses exact integer and rational arithmetic only. On the designated AWS worker, Python 3.12.3 with bytecode disabled returned exit 0 on the final bytes. **29,307 baseline assertions, 37/37 planted changes rejected.** A mutation must fail inside an invariant already reached by the baseline. The script reports that invariant and fails on survival. These counts are comparisons, with repeated inputs across identities. They exclude any receipts from other seats.

| Code lines | Finite coverage | Rejected |
|---|---|---:|
| 63–87 | Independent Riccati recursion through 160, 5,760 odd valuation checks and the dyadic bound. Changed period, splitting, shift and length. | 4/4 |
| 88–108 | Quintic product determinant and degree cost for $3\le g\le43$. Duplicated quadric, reduced factor. | 2/2 |
| 109–142 | Coprime rectangles, four signed arrangements, three prime sets, 5,268 product checks. Wrong omission, multiplicity, profile. | 3/3 |
| 143–160 | Radical monomials through four primes, and slot Gram through $h=7$. Repeated prime, missing coefficient, wrong sign. | 3/3 |
| 161–197 | Discrete Parseval model, sign, spin cone, cyclic restriction, interval arithmetic on (45)–(46). Aliasing, swapped sign, lost spin weight, wrong restriction, wrong length. | 5/5 |
| 198–243 | Rational disk endpoints, Bernoulli grids, inertia pairs, height rounding. Deleted loss, changed diagonal, variance, target and pair transitivity. | 5/5 |
| 244–268 | Split curve, two duplication formulas, both determinants, trace charge and norm interval. Forced cancellation and wrong branch weight. | 2/2 |
| 269–338 | Vandermonde trees, 48 surface grids, 33 equalities in the sharp range, jet growth and quaternionic Gram. Wrong dimension, truncation, coefficient, pairing and volume. | 5/5 |
| 339–362 | Toric matrix units, cyclic projections, carried divisors, 3,500 packing comparisons. Diagonal-only action, wrong kernel, lost divisor, reduced factor. | 4/4 |
| 363–406 | All point orders on 122 good curves or twists over small prime fields, 136 support counts. Arbitrary point and false multiple. | 2/2 |
| 407–437 | Contact rows, crossing examples, envelope, cutoff. Too small a ratio and too early a cutoff. | 2/2 |

The checks do not establish analytic continuation, an infinite denominator law, the cited geometric theorems, existence of independent arithmetic evaluations at a given cost, or an archive statement. For example, the mutation omitting $1/50$ breaks the **endpoint estimate** in this proof. It is not a configuration disproving zero additive loss in (9).

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **Wall 3, CONDITIONAL [implication | unchecked | class].** To turn (Q) into a proportional minimum on the compact $X^6$ family, verify the Moret–Bailly integral comparison in §1.1 on the specified good fibers, then prove the existence of place-depth pairs with $Z\gg F$ as in (3), or an equivalent excess over $C$ in (Q). The first unresolved arithmetic test is a single rational point, with the action already defined and no nontrivial conjugate. Global small height would force the small-image sum to be small. The converse needs a new lower bound. There is no deduction here of the cubic class-group $D^{1/4}$ estimate.
* **Wall 1, CONDITIONAL [implication | unchecked | class].** The equation in (4) is for the smooth CM germ only. To exploit the separate periods one needs a linear extraction statement with explicit finite lattice indices and archimedean height at the arithmetic target. Test it first against (5) and its fixed conic. A family Kodaira–Spencer isomorphism such as the one at $u^4$ in Discovery R2 B4.2 leaves the arithmetic defect $\log N_E-\log S(E)$ to bound. Neither (4) nor (6) gives that inequality, a Row 19 escape, or the prescribed Row 02 tower.
* **Wall 2, CONDITIONAL [implication | unchecked | class].** The first independent promotion for (8) is a signed comparison below one for a plateau on a genuine obstructing input, with the indicated square terms. Removing location requires a separate proof of the expansion or a route via (79) or (124). In particular, an unrestricted $\theta$-quotient holomorphy target has the wrong sign requirement.
* **Bridge A, SKETCH [conjecture | unchecked | class].** The proposed application of (14) still needs an arithmetic slope inequality assigning the computed deficits to every necessary exceptional ray and controlling the collar at infinity. The first test is the balanced two-column matrix from §1.8 at increasing thickness. A numerical subdivision alone supplies no arithmetic positivity.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | class].** For a small point use the actual left ideals of annihilators, including their intersections in successive depths. Test whether a common short vector is forced by too many distinct small-index ideals compatible with one height ellipsoid. Failure of this coincidence is harmless to (Q) but would defeat an attempt to construct a single global endomorphism.
* **HALF-PROOF [conjecture | unchecked | class].** On the analytic side, independent period coordinates give a finite product-space test (6) and the compact period quotient admits (7). The missing map is from the almost-automorphic error quotient of (124) to honest differentials with compatible jets. Doublet waves have weight zero. Simply identifying them with holomorphic weight-two differentials would be unjustified.
* The shared observation across the three walls is that a local multiplicity becomes useful after a global comparison fixes what is counted. Equations (1), (8) and (10) use determinant length, signed order and pair energy respectively. There is no proof that these objects come from one functor, or that they account for all 41 statements.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

The following are proposed errata for the next checkpoint. The read-only assignment excludes edits to the tracked errata table. Existing repairs in Programm-A and Track 1 are credited above.

| Claim and axes | Decisive test | Scope of rejection |
|---|---|---|
| CM slope with exponential common denominator [counterexample | unchecked | class] | (4) has $\log B_N\sim N\log N/2$. | Only the normalized smooth-point quotient. The two linear period entries survive this test. |
| Branchwise resultant forces the two-multiple determinant to absorb $\beta$ [counterexample | unchecked | instance] | At 29 the determinants are 15 and 25 in §1.7. | The local divisibility argument fails, with no global B5 counterexample. Use $4m$ for the existing trace proof. |
| Ordered pairs of distinct conjugates are transitive from transitivity on labels, as entertained at 03:4173 [counterexample | unchecked | instance] | In a cyclic cubic the ordered pairs form two orbits of size three. The full sum is invariant. | No objection to the final different inequality. Apply (12) only across blocks, with $f>1$. |
| A mismatch of the two $C_5$ Hecke orders forces a pole of a triplet, 06:275–277 [counterexample | unchecked | class] | Two ordinary orders 1 and 0 already give a mismatch. The actual quotient has poles in both orientations, and $\theta|_{C_5}$ has negative coefficients. | The inference from the difference fails. It says nothing against Artin holomorphy of either triplet. |
| Uncorrected sum of semistable ray prices always dominates [counterexample | unchecked | class] | The equal split at $t=2$ approaches $9/2$ in (14). | Sharp for integral contact matrices. This quantifies the known crossing defect and leaves refinements available. |

## 5. DO-NOT-REDO & KILL CRITERIA

1. If a period argument needs an exponential common denominator for the series $s$ of (4), stop that quotient construction and retain the linear system.
2. If the proposed Row 18 output can be just the conic $XZ-XY-Y^2$, stop before claiming a linear normal. If the public wrapper requires $3S_{\rm len}^{50}\ge12n+90$, it misses the requested tower.
3. If an analytic comparison cannot distinguish $R=0,B=2,d=0$ from $R=0,B=2,d=1$, it cannot decide $D_{73}$ on the enlarged cone. If it claims the same zero negative mass for $\theta$, reject the comparison.
4. If an orbit calculation uses $36h(P)^4$ at every point or omits the factor 16 between pairings, recompute it at the minimum. If every available reduction has $D\ge n^2$, the partition-only version of (Q) gives zero at that $n$.
5. If $f=1$, do not use (12). If the two split residues in §1.7 remain legal, abandon automatic cancellation. If (15) uses a reduction of unknown order, first establish control of its index in the exponent.
6. If an original-ray estimate is below the observed ratio in (14), require the missing geometric coefficient. The contact majorant cannot supply it.

**EE Feedback**
The one instant search for “DS-RD B5 X^6” took 0.37 s in the repository index and 0.424 s elapsed on the worker. The live override at L174 surfaced the corrected theta threshold $1/2$ and the regulator conventions.
The L147 result retained $1/4$ and $7/96$. The result missed the DS-RD constants and the factor-of-two repair in Programm-A §1.36. Index that repair alongside the older B5 claim.

The search used the repository-only export on the worker, 7,281 of 7,287 records after excluding local-path entries, with the live errata overlay. No session index was queried. For a reproducible self-digest, replace just the 64 hex digits on the report line below by 64 zeros. The verifier and inbox digests are raw SHA-256.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] Every smooth integral evaluation determinant pays the sum of monomial degrees over its congruence classes at all depths. [implication | unchecked | class] With the global calculation of §1.1 this gives (Q) for every allowed n and finite set of good depths on the specified simple quaternionic surfaces. [theorem | unchecked | class] Exact CM slope floors (4), finite jet test (6), disk inequality (9), and sharp contact ratio (14). [equivalence | unchecked | class] Under the R10 location expansion the negative-mass identity (8) holds for every nonnegative compact continuous cutoff."
  open_assumptions: "Audit the global evaluation lattices. Obtain a large weighted sum of small reduction images for the actual point. Prove signed prime comparison or finite-dimensionality for the original wave. Geometric ray coefficients and effective arithmetic linear extraction remain open."
  hunches: "Compare left annihilator ideals inside one height ellipsoid. Seek actual differential jets from the last compact period quotient."
  refuted: "The smooth CM slope fails exponential denominator growth bounds. A split good prime at 29 defeats automatic B5 determinant divisibility. The raw ordered-pair transitivity and triplet quotient inferences fail. Uncorrected ray additivity loses up to 9/2 in the stated semistable model."
  do_not_redo: "If D is at least n squared everywhere, stop this orbit partition test at n. No block division at f=1. No bare theta positivity target. Reject a linear extraction that returns only the conic."
  gate_c_delta: "0/6. Stipulated kernel count 1/6 at Row 20, separate paper count 3/41 at Rows 20, 27, 31. Gate D 0/6 and 0/41."
  research_leverage: "MEDIUM — sharp local prices and finite obstructions isolate arithmetic inputs still needed on the three walls."
  audit_needed: "Independently review (1) to (3) on the integral model, the Green function normalization in (9), the finite jets and cusp reduction, and the analytic use of (8)."
  next_attack: "Bound the depth-weighted sum in (Q) for one ground-field point on a simple X^6 fiber using its varying annihilator ideals."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_hindsight_archaeology_persistent_dreamers.md 3a71dff2ce4da659bc4dec5b828145d7488ba4116af75899c90ddb87f72d0785"
    verifier: "attacks/checks/astra63_w20_hindsight_archaeology_check.py 4549313ccd871731f9e07ff39862fbbaf9445848add190aae6ec70ebfd88e8b8"
    inbox: "wiki/inbox/20261213-101000_astra63-w20_hindsight-archaeology-dreamers_a4a1.md 27dc26229e2625a46c47c6b1d478bbbc909ed0dae786e45e6b67d3d67289bd5f"
```
