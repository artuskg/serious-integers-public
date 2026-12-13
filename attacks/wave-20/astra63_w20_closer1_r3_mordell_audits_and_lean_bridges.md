# Wave 20 · Closer 1, Round 3 · Mordell heights, independent audits and two Lean interfaces

**At the requested baseline `4abe889`, Gate C covers 1/6 anchors and 3/41 files on paper. Gate D covers 0/6 anchors and 0/41 files.** No change from this round. Rows 13, 14 and 26 retain quantitative gaps. The two source blocks in §8 are for static handoff. Their conclusions record all residual hypotheses. A frozen theorem header and a mathematical derivation on paper do not by themselves give an elaborated Lean term.

## LOAD-BEARING PROVED

### 1. Scope, inputs and import key

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The [verifier](../checks/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges_check.py) compares every regular member of the *archive* *(private archive)* to its extracted namesake and reconstructs the 41-file Git tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. Archive SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 106 files in the *manifest* *(pinned Tier-1 external import)* match, 922,189 bytes in total. We use *Rule 9* *(private archive)* for the pins. No upstream proof was audited.

| Seat | Executed model | reasoningEffort | Assignment | Evidence used here |
|---|---|---|---|---|
| A1 | `gpt-6.3-astra` | `max` | 13, 14, 26 | Moving binary forms and cubic heights |
| A2 | `gpt-6.3-astra` | `max` | 21, 32 | Independent audit of Q3 and Q4 |
| A3 | `gpt-6.3-astra` | `max` | 04, 09, 10, 19, 25 | Hostile checks on the two landed papers |
| A4 | `gpt-6.3-astra` | `max` | 31, 27 | Static statement and solver interfaces |

Use [Q](astra63_w20_6subagent_quant_threshold_smasher.md), [C3](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md) and [S](astra63_w20_6subagent_closure_pusher_s1_s6.md) at `2e36c68`, [R2](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md) at `5dea861`, and the *discrete correction* *(private archive)* at `5691b9c`. The checks bind the four paper bytes. Earlier governance lines in those papers have historical scope. The reported model and effort come from the completed execution receipts. This is a same-model independent check, with no extra cross-family attribution.

**Import dictionary [implication | independent_audit | class].** Short names below retain these assumptions wherever they occur. The labels identify statements. They grant no bound absent from the statement.

* A [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound], *A L19–28,59–64* *(pinned Tier-1 external import)*.
* EV [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct], *EV L994–1056* *(pinned Tier-1 external import)*.
* TV [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality], *TV L281ff* *(pinned Tier-1 external import)*.
* UV [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality], *UV L262–301* *(pinned Tier-1 external import)*. HABC [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc], *HABC L16–64* *(pinned Tier-1 external import)*.
* E [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ERH.extended_riemann_hypothesis] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction], *ERH L110–112* *(pinned Tier-1 external import)*, *Artin L102–109* *(pinned Tier-1 external import)*. For the analytic ratio it suffices to use the latter on the endomorphism representation.

### 2. A direct cubic Siegel bound with an explicit allowance for multiplicities

**PROVED-FULL [theorem | unchecked | class].** This additional route uses [Q5 L334–363](astra63_w20_6subagent_quant_threshold_smasher.md#L334-L363) and the classical irrationality measure there. It reaches part of the **actual cubic** residual of [R2 §7](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L201-L226). All heights below are absolute logarithmic heights. Write
$$
 A_0=2^{420},\quad B_0=2^{55},\quad L_d=1+\log d,\quad
 R_K=\log|\Delta_K|/d,\qquad S_K=d^{-1}\sum_{w\in S}\log Nw.
$$
Let $F$ be an absolutely irreducible rational affine cubic with a finite singular point $O$, squarefree leading binary form, each coefficient of height $\le H$. Require the leading form to be reducible over $\mathbb Q$ or to have root field isomorphic to $\mathbb Q(\sqrt[3]2)$. Take **any rational point** $P$ satisfying the printed integrality condition over **any** number field $K$ of degree $d$. If $P\ne O$, write
$$
 P-O=\lambda(a,b),\qquad \gcd(a,b)=1,\quad M=\max(|a|,|b|),\quad
 q=\operatorname{den}(\lambda)>0,\quad J=3^{A_0-12}.
$$
Then [14 L100–111](../../statements_only/statements_only/EffectiveMordellSharp.lean#L100-L111) holds at the printed constant provided
$$
 \sum_p (v_p(q)-J)_+\log p\ \le\ \tfrac12\log M.                         \tag{1}
$$
In particular no restriction on the **number** of primes, or their sizes, is imposed. The singular point itself is included without (1). The normalization is rational by projection. The three distinct points at infinity are smooth and give the three poles, so $2g+n=3$. One example is $Y^3-2X^3=X^2$, with parametrization $(1,t)/(t^3-2)$. Integral points on this example are included for every $K$. The distinct factors at infinity may form a single rational orbit.

**Translation and content.** Clear denominators, obtaining integral coefficients of maximum $B\le e^{10H}$ by the product of the ten individual maxima. A singular point is unique by Bézout on the joining line, hence rational. Eliminate one variable between $F$ and a nonzero partial. The resultant is nonzero by irreducibility and has coefficient mass $\le120(30B)^5$ by the Sylvester determinant. A rational root, after removing initial zero powers, has height $\le50H+22$. Apply also in the other direction. Translating by $O$ and clearing the cube of the common denominator gives
$$
 G(X,Y)+U(X,Y),\qquad \deg G=3,\qquad \deg U=2,
 \qquad \log B'\le310H+137,
$$
with both forms homogeneous, where $B'$ bounds the new integral coefficients. Indeed $B'\le80 B\exp(3\sum h(O_i))$. No common projective zero is possible by irreducibility. Consequently
$$
 \lambda=-U(a,b)/G(a,b),\qquad |G(a,b)|\le120(B')^5q.
$$
For the second inequality use the two homogeneous Bézout identities for the resultant and primitivity. If $p\mid q$ then either some $O_i$ has a denominator at $p$ or **all** places above $p$ lie in $S$, since one of $a,b$ is a unit. In the latter case
$\log p\le d^{-1}\sum_{w\mid p}(\log Nw+\mathrm{ord}_w(\mathfrak D_{K/\mathbb Q})\log Nw)$ by the different bound. Thus (1) implies
$$
 \log q\le J(S_K+R_K+100H+44)+\tfrac12\log M .                          \tag{2}
$$

**Archimedean saving.** Choose $i$ among four consecutive signed integers of absolute values 1 to 4, with $ia$ opposite in sign to $b$ if both are nonzero. Avoid $G(1,i)=0$. Set $b'=b-ia$, so $M\le|b'|\le5M$. The integral cubic $g(T)=G(T,1+iT)$ has mass $L\le 2000B'$, and $G(a,b)=(b')^3g(a/b')$. Its distinct roots have separations $\ge1/(16L^4)$ by the integer discriminant, the leading coefficient $\le L$ and the root bound $1+L$. All except a closest root contribute distance $\ge1/(32L^4)$, and a nonreal closest root has the same bound. At a real root of degree at most two use its primitive factor, of mass $\le4L$ by Mahler measure. Its evaluation has magnitude $\ge |b'|^{-2}$ and the derivative costs at most $8L(L+1)$ on the interval to the root. At an irreducible real cubic root, the Q5 homography argument gives distance $>10^{-107}L^{-4}|b'|^{-2.4321}$.

For clarity, the last step uses [Voutier, Theorem 2.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.586.pdf) for $\beta=\sqrt[3]2$ in the form $|\beta-p/q'|>10^{-102}|q'|^{-2.4321}$. A generator $\alpha$ is $(A\beta+B_1)/(C\beta+D)$ with primitive matrix height $\le12L$ from the three conjugate minors of $(1,\beta,\alpha,\alpha\beta)$, of rank three since $\alpha$ is irrational and $\beta$ cubic. Their projective height is $\le\log6+3h(\beta)+3h(\alpha)\le\log(12L)$. Use $q'=Ab'-Ca,\ p=Da-B_1b'$, so $|q'|\le24L|b'|$ and $|q'\beta-p|=|b'||C\beta+D||\alpha-a/b'|$. A zero $q'$ forces $|p|\ge1$. These estimates give the stated distance, including the nonreduced case. In particular
$$
 \log|G(a,b)|\ge0.5679\log M-12\log B'-350.
$$
Together with (2), $0.0679>1/15$ yields
$$
 \log M\le15\{17\log B'+355+J(S_K+R_K+100H+44)\}.
$$
Finally $h(P_j)\le4\log M+\log(4B')+50H+22+\log2$ by the homogeneous evaluations and translation. Using $\log8<3$ this fits $3^{A_0}(H+S_K+R_K+L_d^{B_0})$ since $J\ge3^{12}$ and $3^{12}>60(100+44)+10^4$. This also pays every larger $\delta$. No vanishing of the excess in (1) follows for general $S$.

**A separate sparse-support case [theorem | unchecked | class].** For the R2 test cubic $x(x-1)(y-x)=1$ and rational $x=a/b$ in lowest terms, all primes of $ab(a-b)$ force every place above them into $S$. For $p\mid b$ use $x$, otherwise use $y-x$. If at most two distinct primes occur, the sorted primitive positive triple from $|a|,|b|,|a-b|$ has a term 1. Either the other two consecutive terms include a prime or a second 1, or they are perfect powers with exponents greater than one, hence 8 and 9 by Mihăilescu. Thus $h(x)\le S_K+R_K+\log9$ by the same different argument, and $h(y)\le3h(x)+2\log2$ pays the printed bound. This case permits arbitrary exponents on both primes.

### 2a. A1 · Cubic normalization, a finite residual interval and more cubics in (1)

**PROVED-FULL [theorem | unchecked | class].** For a nonsingular integral binary cubic $F=aX^3+bX^2Y+cXY^2+dY^3$ put $H=(b^2-3ac)X^2+(bc-9ad)XY+(c^2-3bd)Y^2$, $G=F_XH_Y-F_YH_X$, $\Delta=\mathrm{disc}(F)$. At every primitive integer pair
$$
 4H^3=G^2+27\Delta F^2,\qquad
 \gcd(F,H)\mid\Delta,\qquad \gcd(4H^3,27\Delta F^2)\mid108|\Delta|^3.       \tag{3}
$$
The first identity is expansion. Move the pair to $(1,0)$ by a unimodular change. The Hessian covariant changes by a determinant square. Every common divisor of $a,b^2-3ac$ divides $a,b^2$ and all five discriminant terms. At a prime, if $v(F)\le v(\Delta)$ use the second argument of the last gcd, otherwise use the first. For $F=X^3-X^2Y+3pXY^2+2pY^3$ at $(0,1)$ with prime $p\ge5$, $F=2p,\ H=3p(3p+2),\ \Delta=p(8-207p-108p^2)$. The gcd contains $108p^3$ while $v_p(\Delta)=1$ and $\gcd(6,\Delta)=1$. The polynomial is irreducible by strict monotonicity and its unique root between $-1$ and zero. Thus both factors in the universal divisibility bound matter.

**Finite residual [implication | unchecked | class] under A.** For [EffectiveRoth L12–20](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) at cubic degree let $u=n+1,\ \mu=2+1/u$, $L=\|f\|_1,\ U=1+\log L$, $Y=\log y$, $a'/q=x/y$ reduced, $Q=\log q$, $b_u=2^{64}u^6(\lfloor\log_2(3u)\rfloor+2)^5$. Suppose the strict conclusion fails and $Y\ge2^{b_u}U$. The derivative bound gives $0<|F(a',q)|\le12L^3q^3y^{-\mu}$ and $3Q\ge\mu Y-4U$. At the root $\alpha$, $H(\alpha,1)=f'(\alpha)^2\ge1/(4L^2)$ by the discriminant and root separation of the other two roots from above. With $\|H\|_1\le18L^2,\ \|G\|_1\le216L^3$ this gives $q^2/(8L^2)\le H(a',q)\le72L^4q^2,\ |G(a',q)|\le1728L^6q^3$. The small error and (3) force $G\ne0$. Reorder by signs and divide by the common gcd in (3). With largest entry $c_*$,
$$
 \log c_*\ge6Q-24U\ge2\mu Y-32U,\qquad
 \log\mathrm{rad}\le8Q-\mu Y+22U.
$$
Indeed $|\Delta|\le54L^4$ and only primes of $6\Delta FHG$ occur. Set $W=384000u+1,\ \eta=64000/W$. Since $Q\le Y$, the radical minus $(1-\eta)\log c_*$ is at most $-Y/(uW)+46U<0$. Thus A forces
$$
 \mathcal E_u=2^{\,2^{\,3\cdot2^{50W}}},\qquad
 Y<\frac{\mathcal E_u}{2\mu-32/2^{b_u}},\qquad
 \log L<\frac{\mathcal E_u}{2\mu\,2^{b_u}-32}-1.                          \tag{4}
$$
The Witt exponents are 384001 and 768001 at the first two indices. This is a finite box for all irreducible cubics since $|x|\le2Ly$. It is vastly larger than the requested threshold. It has not been exhausted.

**An explicit family [theorem | unchecked | class].** Let $D=-3$ or a positive nonsquare integer with $v_3(D)=1$, $3\nmid N$ and $N\ge1024|D|(2^{20}|D|)^{2u}$. Every real root of
$$
 f_{N,D}(X)=X^3-3NX^2+3DX-ND
$$
meets the literal Roth cutoff at index $u-1$, including unreduced approximations. Write $s^2=D,\ z=-2s/(N-s)$ and $w=(1-z)^{1/3}$ on the branch near 1. Let $P_k,Q_k$ respectively use $+$ and $-$ in
$$
 \sum_{j=0}^k(-z)^j\binom{2k-j}{k}\binom{k\pm1/3}{j}.
$$
Then $wQ_k-P_k$ has exact order $2k+1$ and $P_k(z)=(1-z)^kQ_k(z/(z-1))$. Indeed take the $x^k$ coefficient in $(1+x)^{k+1/3}(1+x+t)^{k-1/3}(1+t)^{1/3}$. Expanding first in $t/(1+x)$ gives $Q_k(-t)(1+t)^{1/3}$ through order $2k$, with a nonzero omitted term at $2k+1$. Expanding in $x/(1+t)$ gives $P_k(-t)$ by Vandermonde. Replacing $1/3$ by $-1/3$ in the latter expansion and reversing the summation gives reciprocity. Adjacent determinants are nonzero monomials by the exact order and degree.

The factors $d_k=3^{k+\lfloor k/2\rfloor}$ clear denominators by binomial integrality away from 3 and $j+v_3(j!)\le k+\lfloor k/2\rfloor$. Hence $A_k,B_k=d_k(N-s)^k(P_k,Q_k)$, interpreted as an ordered pair, are conjugate algebraic integers in $\mathbb Z[s]$. For $k\ge1$, coefficient masses $\le2^{3k+1}$, $|z|\le 3\sqrt{|D|}/N$, $|N-s|\le2N$ and the binomial tail $\le2\cdot2^{3k+1}|z|^{2k+1}$ give
$$
 |B_k|\le Q_0^k,\quad |B_kw-A_k|\le E^{-k},\quad
 Q_0=1024N,\quad E=N/(1024|D|).
$$
For the error bound use $|N-s||z|^2=4|D|/|N-s|$ before rounding. Eisenstein at 3 gives irreducibility. At any real root $\beta$, $(\beta+s)/(\beta-s)=\zeta w$ with $\zeta=1$ for positive $D$ and a cube root of unity otherwise. For $|\beta-x/y|\le1$, $|x-sy|\le8N|D|y$. Choose $k=\lceil\log(16N|D|y)/\log E\rceil$. At least one of the two consecutive forms
$(x+sy)B_k-(x-sy)\zeta A_k$
is nonzero and has modulus at least one by anti-invariance for positive $D$ or the imaginary quadratic norm for $D=-3$. Its remainder costs at most $1/2$. As $|1-\zeta w|\le3$,
$$
 |\beta-x/y|\ge\frac{y^{-1-\kappa}}{6Q_0^2(16N|D|)^\kappa},\qquad
 \kappa=\frac{\log Q_0}{\log E}\le1+\frac1{2u}.
$$
The prefactor costs $\le30(1+\log\|f_{N,D}\|_1)$ in logs, strictly absorbed by the printed threshold.

**Transfer to (1).** At $u=2$ impose $p>3,\ p\nmid D,\ p\parallel N^2-D,\ N\le3p^2$. The translated polynomial is $X^3+3(D-N^2)X+2N(D-N^2)$, Eisenstein at $p$. Thus $p^2\le54L^4$ for any other cubic generator's integral polynomial of mass $L$ by the order of the primitive binary cubic, or directly by taking the discriminant of a primitive integral generator after multiplying the generator by the leading coefficient and using the standard binary cubic order. Explicitly for $aX^3+bX^2+cX+d$ with root $\alpha$, the order with basis $1,a\alpha,a\alpha^2+b\alpha$ is closed under products by the cubic equation and has discriminant $\Delta$. Hence $1+\log\|f_{N,D}\|_1\le15(1+\log L)$. The same three minors as in §2 give matrix bound $6L\|f_{N,D}\|_1$, with logarithmic cost $<1000(1+\log L)$ after transfer. Indeed for $|x/y|\le1$ the new denominator is $\le2M_0 y$ and $|C\beta+D_1|\le M_0(2+\|f_{N,D}\|_1)$ with this matrix bound $M_0$. The exponent $1+\kappa\le2.25$ is even smaller than 2.4321. Thus §2 also covers these fields on replacing $12\log B'+350$ by $10^4(1+\log B')$. The remaining factor $3^{12}J$ absorbs this replacement since $J\ge3^{12}$. Arbitrarily large prime divisors of values of $X^2-D$ exist by Schur. Avoid the unique lift modulo $p^2$ and multiples of three when choosing $p<N<3p^2$ in the required class. Unbounded ramified primes give infinitely many fields. A common discriminant square class alone does not identify two cubic fields.

### 3. A2 · The septic rational floor and an independent elliptic certificate

**PROVED-FULL [theorem | independent_audit | class].** The floor is for the nonlinear rational quotient with **two active ends** at nonpositive defect. The elliptic conclusion is **finitely many moduli**, allowing exceptional fibres. Neither supplies the arithmetic constant in [21 L14–35](../../statements_only/statements_only/FourTermEquation.lean#L14-L35). That statement allows a single zero coordinate, requires $7\le N\ne8$, no cancelling pair and a coefficient of one on the inverse-coefficient height.

**Rational case.** Use the [quotient normalization](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L146-L210), [degree 28 and residue argument](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L121-L219) and [Q L100–226](astra63_w20_6subagent_quant_threshold_smasher.md#L100-L226). For mixed $m=7q+r,\ r>0$, the ordinary Wronskian has degree $21q+3r-6$ against cost at least $20q+4r-4$. The slack $q-r-2$ leaves 22, 29, 30 to consider below 35. For distinct residues the step $7l+1\ge6j\Rightarrow l\ge j$ holds through $j=5$. Do not extend it to six. In the single-row degree-28 case the same mixed numerator spends at least eight roots against degree seven.

Here are the deciding checks for the mixed proof. On the first off-centre discs in [Q L123–165](astra63_w20_6subagent_quant_threshold_smasher.md#L123-L165), the best-scalar rational variation has degree at most four. A nonconstant such variation has nonzero derivative with finite orders between $-5$ and 3. A seventh-power ratio for that derivative must be constant. The large-twist comparison gives $n+2l=2+\deg S_0$, forcing the singleton H. At equal scale use $H(z)=(z^2+1)^3+2(z^2+1)-3$. In zero twist the determinant has degree $21d-6<20d$, giving the matching X. In nonzero twist the pole estimates for the difference of the shifted squares at orders $1,2,3$ are $2,1,-2$. The double and triple pole cases give the even-function contradiction since the difference of the two fractional linear coordinates cannot be a nonconstant seventh power of degree at most two. The all-simple case either forces excessive contact or forces all zeros of a difference of squares into one simple zero.

**Local justification added to Q L177.** At a residue point translate the centre to zero and write the normalized matched log as $L/(UV)$, with $U$ monic containing just the roots reducing to zero and $\bar V(0)\ne0$. Over the valuation ring $V$ is invertible modulo $U$ by the unit resultant. Take $H_0=(L/V)\bmod U$, of degree below $\deg U$. The sum of residues in this class is the coefficient of $T^{\deg U-1}$ in $H_0$, by partial fractions of $H_0/U$. This coefficient commutes with reduction. The sum before reduction is zero, since the matched root counts agree and the twist is regular. Thus the reduction has no simple-pole term even if other roots occur in the full denominator.

With the notation of [Q L169–183](astra63_w20_6subagent_quant_threshold_smasher.md#L169-L183), the leading coefficient of the derivative determinant for orders $-1,i-2a$ is proportional to $i-2a+1$. Hence
$$
 i=3b-2a+2+s\quad\text{or}\quad i-2a\equiv-1\pmod7,\qquad i\ne2a-1.
$$
A strict deficiency $b>a$ costs at least five. Two such deficiencies cost ten. In a single disc the two one-sided deficits of size $d\ge2$ leave no room on both sides for the necessary residual roots. For $d=1$ the common other roots charge at least $e+1$ each at multiplicity $e$, giving cost at least $n+4$ at $n=3$. Opposite matchings at $2+1$ spend $2+5>6$. At size four the required regular order $\ge5-a$ exceeds the allowed $4-a$ and pole orders cannot resonate.

Our independent zero/infinity enumeration gives eight feasible order records, projecting to exactly $(r,i,j,h)=(1,2,2,3),(1,3,3,4),(2,2,2,4)$. At degree 22 only the first survives and slack is zero. In the centred chain of [Q L187–209](astra63_w20_6subagent_quant_threshold_smasher.md#L187-L209) the two changes must face opposite ways. A lone change leaves two or three roots on the unchanged side, and two changes leave at least one and at most three per relevant intermediate form. The X budget forbids those discs, and H cannot pay both counts with at most one residual root. With no changes, the first discs exhaust the four roots of each form and H would unbalance them. On the last disc, separate scales force equal reductions or an impossible pole. For equal paired reductions both matchings must occur exactly once. At $3+1$ the determinant order $\le-4$ contradicts $-3+s$. At $2+2$ one has $j_a\le m_b,\ j_b\le m_a$ and $j_a=m_a+s_a,\ j_b=m_b+s_b$. Thus all inequalities are equalities, both constants are nonzero and the four oriented logs share the same constant $\gamma$. Their opposite sums must both be $2\gamma$, despite vanishing at their respective assigned roots. This validates the floor 35. The harmonic identity corrected in §9 plays no part here.

**Elliptic case [theorem | independent_audit | class].** At quotient degree 14 translate the anchor to $\mathcal O(2O)$ and halve torsion differences in $E[7]$. For a shift $R$ take $\mathrm{div}(m_R)=7[R]-7[O]$. The columns are
$$
 V_R(t,Q)=m_R(Q)^2(t+x(Q-R))^7.
$$
Homogenize in $t$ throughout. For $R=O$ these are even. The odd projection of the other columns, divided by $y$, is a polynomial of degree at most five in $x$. A dependence at three parameters kills the determinant in [Q L232–244](astra63_w20_6subagent_quant_threshold_smasher.md#L232-L244) for **every** triple of auxiliary parameters. The bracket factors can be cancelled since, after specialization, their product is a nonzero polynomial in the latter variables. The result is of degree six in each variable, so evaluation on two disjoint seven-element grids is an invertible change of bases and includes the projective-endpoint test.

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** A2 used the original field 211 with new sample points and Miller chain $1,2,3,6,7$. In the accompanying verifier we use an independent curve over $\mathbb F_{197}$,
$$
 y^2=x^3+2x+19,\qquad P=(10,60),\quad Q=(72,80).
$$
It has 196 points and the indicated basis gives 49 different seven-torsion points. Use Miller chain $1,2,4,6,7$, six non-torsion pairs with four further interpolation tests, and the two grids $0,\ldots,6$ and $7,\ldots,13$. The code contracts exterior pairs, checks selected entries by direct six-by-six determinants and eliminates over the prime field. The absolute sign convention is the one in the verifier.

| Second and third shifts after $P$ | Configuration counts | Ranks | Evaluation determinants modulo 197 |
|---|---|---|---|
| $Q,iP+jQ$ for $(i,j)=(0,2),(0,3),(1,1),(1,2),(2,2),(3,6)$ | 9, 6, 3, 12, 12, 4 | six times 343 | 154, 171, 42, 92, 193, 154 |
| $2P,3P$ or $2P,4P$ | 21, 14 | twice 343 | 182, 182 |
| $Q,-P$ | ordering control | 252 | 0 |

**Repeated bundles, without an assumption of empty exceptional fibres.** Write $a_R(t)$ for the odd six-vector. The fifteen brackets $(a_i(t)a_j(s)-a_j(t)a_i(s))/(t-s)$ have bidegree $(6,6)$. Multiply by all monomials $t^us^v$ with $0\le u,v\le2$ after homogenization. On grids $0,\ldots,8$ and $9,\ldots,17$ the 135 columns span all **81** forms of bidegree $(8,8)$ at both primes. Hence off finitely many moduli the odd map has no basepoint and separates distinct parameters. This handles $3+1$ and $2+2$ by taking the repeated bundle as anchor. Equal parameters in a pair would force a cancelling pair. If all bundles coincide, the degree-seven Veronese separates up to four distinct parameters, leaving a constant image or a forbidden cancellation.

In $2+1+1$, any two independent shifts extend to a full-rank triple. For dependent nonopposite shifts, the ratios $2,3,4,5$ up to inversion occur among the two cyclic representatives. For opposite shifts the columns are exchanged by the involution $Q\mapsto-Q$ up to fixed scalars. Odd injectivity forces equal parameters and the remaining even trace must be a sum of two seventh powers. Interpolate the trace as a septic in $x$, divide coefficient $i$ by $\binom7i$ and form the three-by-six Hankel matrix. A sum of two powers has rank at most two. Its twenty maximal minors, of degree 21 in the parameter, and their degree-one multiples span all **23** degree-22 forms on the grid $0,\ldots,22$ at both primes. This excludes a common zero even at infinity. For both repeated tests the second sample uses $y^2=x^3+x+189$, $P=(2,58)$ over $\mathbb F_{211}$.

All these nonzero minors lift in characteristic zero by smoothness, étaleness of the prime-to-characteristic level and unit denominators. A primitive Weil-pairing component is an irreducible modular curve by upper half-plane uniformization, the other components are cyclotomic conjugates, and a distinguished nonzero point alone is obtained by forgetting the second level vector. The tests are intrinsic under basis changes. Thus failure of the generic ranks and the omitted chart degeneracies occur at finitely many moduli. No bound on the number of points in the exceptional fibres is asserted.

### 4. A2 · Simple positivity at both inclusive cutoffs

**PROVED-FULL [theorem | independent_audit | class].** For every $0\le k\le9$ and $H\in\mathbb N$, [32 L47–57,124–130,166–179](../../statements_only/statements_only/SkolemProblem.lean#L124-L130) has both positivity implications at $T_7(k!+H+490)$, where $T_i$ iterates $x\mapsto2^x$ exactly $i$ times. Use the forward coefficients, distinct roots, nonzero constant term and bounds on both coefficients and the first $k$ terms. The following clarifications complete the audit of [Q L256–311](astra63_w20_6subagent_quant_threshold_smasher.md#L256-L311). No import is needed for this class.

1. **The field matters.** In Q (7) require $\omega\in E^\times$. Write $F=k!, B=H+1$, $W=2^{10^4(F+1)^4}(2B)^{10(F+1)}$, $L\ge W$, $\ell_n=\log_2(2n)$. For $[E:\mathbb Q]\le4F$ the joint degree of any root of the degree-$2L$ test polynomial is at most $L^3$, its height at most $L^3\ell_n$. A hit implies $n\le L^4\ell_n$ from $h_2(\omega)\ge1/W$. For a near root the principal logarithms give at most three terms, with one winding coefficient $\le n+2$. [Bilu, Thm 2.8](https://arxiv.org/pdf/2501.16290v2) applied as in Q fits $L^{60}\ell_n^2$ per root. Even the majorant $10^{40}D^{10}(1+W)(1+L^3\ell_n)\log(2D)\log(4n)$ fits for $D\le L^3$. Only the target height grows with $n$. The extra finite-place clause in Q either compares a different local conjugate or keeps the completion unchanged until the auxiliary quadratic extension, residue size $\le W^2$. The latter case of [Alvarado et al., Thm 3.1](https://arxiv.org/pdf/1903.00977v5) has $k_2\le3784320$ and fits $L^{80}\ell_n^2$ using the displayed $k_3,k_4$ at Q L268. Only the archimedean case is needed for the sign proof.
2. **Tangency.** Keep the original unraised roots on each residue modulo the printed period $P$. At positive equality $a_0=2|a_1|$ the ratio of the inverse-character coefficient and the constant cancels the common phase. The integral projective pair has house $\le2kk!B^{k(k-1)/2+1}$. With $D_0=(k+2)^6$ this gives $h(z_0)\le3D_0\log B$. For splitting degree $d$, $G_d=2^{10(d+1)^2}$, counting primitive polynomials of the first $G_d$ powers gives $h(\gamma)>1/G_d$ for nontorsion $\gamma$. Therefore $\gamma^n=z_0$ implies $n\le3D_0G_d\log B$. This is compatible with the old unique negative at $P$ because $H+1\ge5^P/5$ there. Negative equality belongs in the negative-minimum branch.
3. **Three pairs.** Grouping all torsion quotients is legitimate since $8F^2\le(2F)^{F+1}$ when $k\ge2$. The nonzero nonnegative dominant expression has strictly positive mean $c$ by Haar measure. Only a smaller-modulus tail requires a lower estimate, leaving $1+2t\le8$. At most three pairs remain. In rank one the primitive generator lies in $E$ by taking an integral product realizing the generator of the group modulo torsion. The period twists have height zero. Rank one and a free coordinate reduce to the one-variable test in Q. Otherwise there are three pairs of rank two. For a largest relation coordinate $j$ use the two tangent directions $e_i-\lambda_i e_j$ of [Q L283–294](astra63_w20_6subagent_quant_threshold_smasher.md#L283-L294). Taylor with second derivative bounded by $S$ gives $(Y_i-\lambda_iY_j)^2\le2Sf$. The four formal factors of $R$ at infinity each have constant term $c$ even if their leading terms cancel, so the resulting polynomial in one phase is nonzero. Its degree is at most eight and it uses only squared amplitudes. The one-variable bound wins over the tail after $W^{1000}$. For an exact cancellation test take $c=6$, amplitudes 2 and $\lambda_p=\lambda_q=1/2$. Then $R(X)=12(X+6)^2(X+2)$ despite loss of the fourth-degree coefficient. If $c=0$ with amplitudes $1,1,2$ it vanishes identically.
4. **Negative returns.** Put $b=k!+H+490$ and $V=T_2(b^{10})$. Use only [Wave 17 L48–56](../wave-17/astra_w17_41file_deep_reduction_web.md#L48-L56). Character packing bounds the exact kernel cost by $T_2(b^5)$, full real sign projection gives a box with negative margin at least $2^{-V-1}$, and the translated nonnegative trigonometric polynomial gives a return in each block of length $<T_4(b^{12})$. Start at the first progression index whose **actual** index $n$ is at least $V^2$. Then $V\ge W^3$ gives $\exp(W^3-n/W)<2^{-V-1}$. This directly pays the smaller-modulus tail. The first negative occurs below $V^2+P(T_4(b^{12})+2)<T_7(b)$ and there are arbitrarily late negatives. Otherwise every residue has a nonnegative tail from the inclusive cutoff. Thus eventual nonnegativity implies nonnegativity at every $n\ge T_7(b)$, and nonnegativity through $n\le T_7(b)$ implies it everywhere. Empty residues are zero. For $k=0$ the recurrence itself gives zero, and $k=1$ follows by parity.

### 5. A3 · Rational moduli, quartic fields, additive expansion and descent

**Lang–Silverman [implication | independent_audit | class].** Under A the rational-$j$ elliptic argument at [C3 L159–268](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L159-L268) survives for every point field. For actual products retain the cited [all-CM bound](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L7-L15) for an arbitrary CM block and make the exponent repair below. Each non-CM factor must have rational $j$. The ambient field and each archive embedding are unrestricted. We use the cited ground and stable height dictionary of C3 L161–167. The tests at [25 L335–377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L377) require unnormalized bad support, normalized stable height, ground height, generating sublevels and regulators, and a natural square root in the point count.

* With $x=j/1728\ne0,1$ the rational threshold at $\eta=1/48$ has Witt exponent 3,072,000 and $3\cdot2^{153600000}<2^{153600002}$. The margin $47/48-1/3-1/2=7/48$ remains. At good primes away from 6 the divisibilities at zero and one follow from $c_4^3/\Delta$ and $c_6^2/\Delta$. In the notation of C3, if $M<X/u^{100}$, the marked-prime mass $B$ satisfies $(C+1)B\ge7(X-9)/48-1-C(1+\log(d!))$. Discard at most $4u^8\log(4u^8)+D X(u^{-100}+u^{-50})$. The $D$ restrictions and composite degree $\le D^2$ still leave $G>X/u$ by $10^{10}(C+1)(D+1)^5<u^{1/10}$. At rational $j$ the tame inertia action at the fractional order, of denominator 3 or 2, rules out lifting the common special-fibre identification. For example $t^3=7,\ y^2=x^3+tx+1$ has $j/1728=28/55,\Delta=-880$ with good reduction above 7 and a nontrivial residue multiplier on $c_4$.
* On the abelian surface use [Pazuki, Thm 3.4](https://arxiv.org/abs/0907.1458v2). The negative section slope contributes **plus** $h_{\rm D}/2$ to the upper bound. The conormal filtration of the special diagonal has two trivial line factors. Graded piece $i$ costs at most $2n(i+1)$, leaving evaluation length $\ge hn^2-nh(h+1)>n^3/64$ for $h=\lfloor n/8\rfloor,\ n\ge8$. Base change multiplies lengths by ramification indices and the residue-degree sum restores normalization. For $n=u^8$ the supposed full-rank inequality divided by $X$ requires $u^7/64\le100u^{-960}+10^6(2+8\log u)$, impossible at the given $u$.
* The translates then force a common curve and a stabilizer of positive dimension by C3 L253–255. For the two projections record the **joint** degree $\deg f_1+\deg f_2=L_0\cdot B'\le2n$. Thus the difference has degree $\le4n$ by the parallelogram law. The selected primes exceed $4n$, so equality after specialization would identify the two kernels and lift the excluded target isomorphism. After fixing the difference degree, the last discrepancy inequality would give $u^{-9}/8<512u^{-904}+(16\log u+4)u^{-32}$. The easy branch and this last comparison use [Baker–Petsche, Prop. 4](https://arxiv.org/abs/math/0507228), the actual minimal equation, multiplication by 12 at nonsplit/additive places and the diagonal correction $16/5$.
* For non-CM rational models the primitive generator of the geometric Hom lattice has cyclic kernel, since full prime torsion in its kernel would divide the map. The Galois action is by signs, so the kernel is rational and Mazur–Kenku gives degree $\le163$. Transport back. Any nonzero $F$-rational multiple forces the generator to be fixed over $F$. On repeated blocks the dual-lattice transference of C3 L209 gives spanning rows of dual square norm $\le g^2$, even for varying polarizations.
* **Corrected product size.** Set $T=T_9(10^{40}),\ u=(2D)^{Tg^7},\ V=u^{1000}$, $\mathcal V=V^{g^2}$. Use $\mathcal V^{100g}=V^{100g^3}$ in [C3 L268](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L268). For CM dimension $m\le g$ the exponent $2684354560m^{10}\le1000Tg^{10}$ fits $\mathcal V^g$, and the cost $c^{2g}$ for $c\le u^g$ fits $\mathcal V$. The individual elliptic bounds $V^9,V^{21},V^{23}$, the $g^2c^2$ projection and logarithmic isogeny costs of C3 L205–215 fit with these enlargements. A generating list must have nontorsion projection in each non-CM block. The last Euclidean minimum then pays the generating sublevel, the others the gap, giving the factor $(Br)^r$ by Minkowski II. Ball packing uses $B\ge16G_0$ for gap $1/G_0$ and counts torsion separately at height zero. The corrected exponent $100000Tg^{10}$ is below $\mathrm{ack}(32,g)$ for $g\ge1$ by the level-five start $T_{65536}(1)-3$ and step factor greater than $2^{10}$. The zero-dimensional group is a point. The old intermediate budget fails as stated in §9.

**Quartics [theorem | independent_audit | class].** [C3 L364–383](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L364-L383) proves both $N_4$ and $P_{4,1}$ unconditionally, for every $g$ in the refined package and every eligible $g$ in the coarse package of [09 L53–68,104–140](../../statements_only/statements_only/ClassGroupsAndFields.lean#L53-L140). These are counts of embedded fields. Here is a strengthening to $N_4(X)<2^{244}X$ for $X\ge1$.

Use [Bhargava III](https://doi.org/10.4007/annals.2004.159.1329) and the real template and basis reduction at C3 L368–375. The nonzero binary cubic discriminants are $256,-256,256$ **homogeneously**. For primitive quartics the pencil has no singular rational member and no common rational projective point by transitivity on pair partitions and on the four points. With $T=X^{1/12}$ and ordered lengths $a,b$ and $c,d,e$, $1\le ab,cde\le16$, the twelve coefficient weights are $64T\,u c_i c_j$ for $u=a,b$. The weights at $bc^2,ace,ad^2$ must reach one or the common point or singular member occurs.

Round the lengths up to powers of two and use the same letters for rounded lengths. Put $x=\log_2(b/a), y=\log_2(d/c), z=\log_2(e/d)$ and $m=-\log_2(64Tac^2)$. Then $m\le x,y+z,2y$. Only the first two weights can be too small and the loss in bits is
$$
 F=m_++(m-y)_+\le(x+2y+2z)/2 .
$$
For $m>y$ sum the three bounds on $m$ with weights $1,2,1$ on $x,y+z,2y$ respectively. For $m\le y$ the inequality is immediate. Independently add the shorter pencil vector to the longer, the first variable vector to the second, and the first and second **original** vectors to the third, using integer multipliers from zero to the actual length ratios. There are at least $2^{x+2y+2z-4}$ representatives. A stabilizing unipotent has a power fixing the projective frame, so is trivial. The lengths grow by factors at most 2 and 3, hence the weights by at most 18. The box count per set of gaps is at most $7\cdot8$, since rounded products are $\le64,128$. The product of the original rounded weights is at most $2^{164}X$. Summing the geometric series and including four embeddings gives
$$
 4\cdot56\cdot37^{12}\cdot2^{164}\cdot16\,\frac4{1-2^{-1/2}}X<2^{243}X .
$$

An imprimitive quartic has a quadratic subfield of discriminant magnitude $q$, with at most two choices at each $q$. The relative discriminant ideal has norm $\le X/q^2$. For fixed ideal, the odd-prime parity vector is forced, at most four dyadic patterns remain and the unit quotient contributes at most four, leaving $\le16h_2(E)$ square classes over the quadratic field $E$. Each determines an embedded quadratic extension of $E$. Minkowski and the divisor bound give $h_2(E)\le\sqrt q(1+\log q)$. There are $\le Y(3+\log q)$ ideals of norm $\le Y$ by summing $1*\chi$ up to $q$ in the character variable and using bounded character sums after $q$. Dyadic summation costs at most $32\sum_{j\ge0}2^{-j/2}(j+2)(j+4)<4096$ times $X$. This proves the claimed linear bound and finiteness. No support/multiplicity statement at all $g$ follows.

**Prime cubes [theorem | independent_audit | class].** Keep the AP of primes, squarefree cube, nonzero scale, arbitrary nonempty subset and the exact sizes of [C3 L19–54](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L19-L54). The original $r\le L^{3/2}$, $\min p_i>r^r$ suffice for the strict additive branch of [19 L43–54](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L54), $L=\log_2 N$. For ManyTerms use $L=\log_2|A|$ and translation is harmless. The proof covers arbitrary legal $B,C$.

In the equal-weight prefix test cancel the common indices first. The remaining products have at most $\lfloor r/2\rfloor$ factors, so even $\min p_i>(r-1)!/(r-1-\lfloor r/2\rfloor)!$ suffices. Distinct primes ensure $\Delta$ is invertible modulo every selected prime. Equal products modulo the reserved primes therefore give exact equalities of the products of differences. For $k=\lceil\sqrt{2r}\rceil$ reserve $\ell=2k$ primes. Let $a$ be the largest differing index, $c_i$ the signed indicator differences. Rolle gives $\ell-1$ distinct roots $y_\nu>a$ of $\sum c_i/(y-i)$. With $W(z)=\prod(y_\nu-z)$ partial fractions force $\sum c_i Q(i)/W(i)=0$ for $\deg Q\le\ell-2$. Take
$$
 Q(z)=\left(\frac{a(1-T_k(1-2(a-z)/a))}{2k^2(a-z)}\right)^2,
$$
where $T_k$ here is Chebyshev. This is a polynomial with $Q(a)=1$, and $\sum_{i<a}Q(i)\le\pi^2a^2/(6k^4)<1$. Since $W(i)\ge W(a)$ the equality is impossible.

With $K=(h\ell+3)\lceil\log_2(2r)\rceil+4$, stop the suffix tree at mass $\le |A|2^{-K}$. At most $2^{K+1}$ stops per depth allow dropping classes below $|A|/(2^{K+2}r)$ while retaining at least half. Some depth then has $\ge2^{K-1}/r$ patterns, so Sauer–Shelah supplies $h\ell$ shattered tail coordinates. Reserve one zero block per summand and ones in the other blocks. Fix each full suffix and choose prefix weights separately. Modulo the reserved block only its own summand remains after subtracting the translation, proving $|hA|\ge(|A|2^{-L_0})^h$, $L_0=K+2+\lceil\log_2(r(r+1))\rceil$. This applies when $|A|\ge2^K$. For $t=n+1$, $h=2t$, Plünnecke with base $B$ gives $|A+B|\ge|A||B|2^{-L_0}|B|^{-1/h}$. At $L\ge(2^{16}h^2t)^8$, $L_0<L/(2ht)$ by C3 L44–54, so the conclusion is strict even at $|A|=N^{1/t}$. Below this size use $|B|$ alone. For ManyTerms take the requested $h$ and use the repeated sum below the elementary cutoff, where $|A|^h$ fits the printed tower. Also $L_0\le16h\sqrt r\log_2(2L)$ at that large $L$ when $2\le r\le L^2$. This gives the extra sufficient range $r\le (L/(64h^2t\log_2(2L)))^2$. At $r=1$ the size bounds are immediate. Both thirteen-prime windows give 213,222 distinct ordered-box sums from 213,444 choices with one reserved prime per summand, and full counts 15,876, 42,875, 10,000 for two reserved primes at $h=2,3,4$.

**Solvable groups below 216 [implication | independent_audit | class].** Use E plus classical cyclic base change, descent and automorphic induction, strong multiplicity one, Rankin–Selberg, Langlands–Tunnell and the order-160 transfer at [S L90–189](astra63_w20_6subagent_closure_pusher_s1_s6.md#L90-L189). Specify a **nontrivial** irreducible $\rho$ on a common finite Galois group $G$, and $H$ the index-two subgroup defining the extension. Test $g\in G\setminus H$. The restriction must remain irreducible and cuspidally automorphic. In odd dimension one can correct the determinant by the quadratic twist. At good inert primes the two Satake spectra have equal squares and determinants. After common normalization to fourth roots, the even and odd multiplicity sums and the determinant uniquely select the trace of squared norm one. Every mismatch has squared norm at least five. At odd powers $|\operatorname{tr}A^k-\operatorname{tr}B^k|\le\Delta_k=|\operatorname{tr}A^k|^2-|\operatorname{tr}B^k|^2$ by the triangle inequality, and even powers agree.

The incomplete Rankin–Selberg quotient by the endomorphism Artin factor has cancelling simple poles at one. E rules out real zeros and poles of the denominator in $(1/2,1)$. Landau applied to the positive logarithmic derivative puts its abscissa at most $1/2$, since a zero of the quotient at a larger real abscissa would give a negative residue. Meromorphicity of the logarithmic derivative gives at most a simple pole at the boundary. Convolution by the squared sinc kernel in S L120–131 bounds the masses $\sum_{j\le k\log Nv<j+1}\Delta_k\log Nv\,(Nv)^{-k/2}$ uniformly. Hence the logarithm comparing the standard functions has absolute coefficient mass $O(1/j)$ per band. Cutting at rational primes $P$ leaves squared local $L^2$ error $O(1/\log P)$ uniformly in translation by the smooth majorant estimate in S L133–148.

The functional equations give the phase identity away from the discrete divisor. Equal gamma degrees remove the archimedean increment after the conductor term, and finite omitted local phases are periodic with removable phase singularities. Cauchy–Schwarz controls the exponential error. Kronecker averaging forces each individual prime increment to have mean modulus one, thus to be constant. Continuity and zero mean give zero for the logarithmic phase of each good prime. For quadratic twists with independently prescribed unramified signs the coefficient at $m\log p$ now gives
$$
 0=\sum_{\substack{f_v\mid m\\m/f_v\ {\rm odd}}}
 f_v\epsilon_v(\operatorname{tr}A_v^{m/f_v}-\operatorname{tr}B_v^{m/f_v}).
$$
Weak approximation realizes the signs, and Walsh inversion separates the terms. Thus local spectra agree almost everywhere. Finite Artin factors restore the positive half-plane and reflection handles the remainder for nontrivial $\rho$.

After passage to a faithful primitive section every abelian normal subgroup is scalar. The symplectic quotient of a minimal noncentral normal subgroup has size $p^{2a}$ and $p\mid|Z|$. Below 216 a binary plane gives the tetrahedral or octahedral doublet. Two commuting binary planes would have equivalent actions and a prohibited invariant isotropic diagonal. A ternary plane requires an irreducible group of order $\le7$ in $\mathrm{SL}_2(3)$, necessarily $C_4$. The cubic central type is induced from an abelian subgroup of index three. Its endomorphism weights are the nine characters of the plane, permuted with only the identity fixed by each outside rotation. Two successive quadratic descents apply. A binary four-space requires $C_5$ and order 160. Here the stable six weights of the exterior square contain the trivial character and one five-orbit, giving the symplectic line. Use [Martin, Thm 1](https://arxiv.org/abs/math/0301093) or the exterior-square argument in S. Of all 70 four-element multisets of fifth roots only exponents $(1,2,3,4)$ have the required pair-sum spectrum. Higher cases violate the order bound. At ramified primes the inertia-orbit sums and the Frobenius coset give the required determinants for **every** permissible choice in [04 L27–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51). The actual nontrivial-constituent quotient of permutation spaces in [S L31–35](astra63_w20_6subagent_closure_pusher_s1_s6.md#L31-L35) supplies the cross-multiplied identities of [10 L10–22](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22). The compositum uses the group over the intersection.

### 6. Itemized verdicts at the cited pins

**[theorem | independent_audit | class].** V verifies the specified inference with its named premises. Q marks a qualification or a missing justification, with the disposition given in the last column. R refutes the specified inference only. The new unreviewed extensions are kept separate from these audit verdicts.

| ID | Verdict | Exact item | Determination |
|---|---|---|---|
| D01 | V | R2 L163–199 | The shear, branch orders and jet count preserve the Mordell and Siegel height comparisons. |
| D02 | V | R2 L201–226 | Cubic restriction conditional on all-degree Mordell retains $2^{55}$. |
| D03 | Q | Q L334–358 | The two indices concern specified cubic fields and families. See (4) for the residual. |
| F01 | V | Q L100–119 | Rational nonlinear, two active ends, correct Wronskian slack. |
| F02 | V | Q L123–165 | First-change and nonzero-twist pole cases survive. |
| F03 | Q | Q L169–177 | Factor the denominator by residue class as in §3. |
| F04 | V | Q L179–209 | Four mixed budgets, orientation and both end counts survive. |
| F05 | V | Q L213–226 | Last-disc splits fail. The floor is 35 with no attainment claim. |
| F06 | V | Q L230–254 | Odd projection, full ranks and characteristic-zero specialization give finite elliptic moduli. |
| F07 | R | Q L671 | Last derivative sign is reversed. The classification is repaired in §9. |
| F08 | Q | Q L498–506 | Missing numerical arithmetic intercept. |
| P01 | R | Paid 2 L132 | The fixed-period exact-hit cutoff fails at $m=1$. |
| P02 | R | Paid 2 L132 | Negative equality can kill the squared discriminant. |
| P03 | V | Q L302–311,711–716 | The height-dependent repair survives. |
| P04 | Q | Q L260–271 | State the joint field explicitly. |
| P05 | V | Q L273–294 | All character ranks and the positive-mean eliminant survive. |
| P06 | Q | Q L296 | Start the negative search at $V^2$ as in §4. |
| P07 | V | 32 L124–130,166–179 | Both weak cutoff inequalities through order nine. |
| L01 | V | C3 L161–187 | Three clauses, radical normalization, rational threshold. |
| L02 | V | C3 L189–205 | Discrepancy, component exponent, gap and count. |
| L03 | V | C3 L223–251 | Inertia, local lengths, slope and change of field. |
| L04 | V | C3 L253–262 | Joint projection degree and small-kernel test at primes $>4n$. |
| L05 | R | C3 L207–215,268 | Substituted budget need not dominate the CM cost. §5 gives the replacement. |
| L06 | Q | C3 L268 | Reverse-isogeny loss needs the larger budget as well. |
| L07 | V | C3 L268 | Primitive cyclic kernel descends on rational models. |
| G01 | V | C3 L272–278,364–383 | Both nearly-linear quartic packages, including embeddings and nilpotent part. |
| E01 | V | C3 L21–42 | Prefix separation and stopping tree. |
| E02 | V | C3 L44–54 | Strict asymmetric bound and all-fold bound on the stated class. |
| E03 | V | C3 L56–67 | Both dyadic windows reproduce. |
| A01 | Q | S L90–96 | Use nontrivial $\rho$ and an index-two subgroup in a common Galois group. |
| A02 | V | S L98–131 | Determinant normalization and positive logarithmic derivative. |
| A03 | V | S L133–164 | Uniform local error, prime averaging and twist separation. |
| A04 | V | S L166–189 | All solvable primitive sections of order below 216 under E and classical transfers. |
| A05 | V | S L31–35 | Correct ramified factors and both cross-multiplied identities. |

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The bundle replay gives **754,050 finite cases and 208/208 rejected mutations** on AWS. These are 11 arithmetic groups plus two source-interface checks. The 83 arithmetic mutations test order budgets, leading coefficients, defective ranks, threshold signs, field and support arithmetic, missing shears and suffixes, spectral signs and determinant constraints. There are 49 SI and frozen-signature perturbations, 73 adapter mutations and three integrity controls. Count each rejection once by its distinct test label. Token and digest mutations establish textual integrity. They cannot certify a proof or an asymptotic bound.

## CONDITIONAL / PARTIAL / NUMERIC

### 7. What remains on 13, 14 and 26

**[implication | unchecked | class].** The individual-coordinate inequalities at [13 L47–52,101–107](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52) and the maximum in [26 L57–68](../../statements_only/statements_only/MordellPlaneCurves.lean#L57-L68) use the same bound. Row 13 also requires the genus equivalence, by the smooth projective model and Riemann–Roch dictionary. There is no extra premise about nonsingularity of the plane equation. Let $\Delta_K$ here denote the **absolute discriminant**, $m$ actual plane degree and $H$ the printed height allowance. The cap in both files is
$$
 (15\delta d)^{2\cdot10^9d}(1+H+\log|\Delta_K|)+(15\delta d)^{4\cdot10^{16}d}.
$$
For the [four Row 14 clauses](../../statements_only/statements_only/EffectiveMordellSharp.lean#L73-L122) keep $2\cdot10^8d,4\cdot10^{15}d$ for the two special exponents, bases $15Nd,15(m_f+1)d$ and sums $h_P,h_U$. The general cap is $\delta^{A_0}(H+R_K+L_d^{B_0})$, with $S_K$ inside parentheses only for Siegel. Retain $m_f=aN$ or $aN-1$ and $a(N-1)\ge3$.

For the marked binary form $J_0$ of degree $r$ in [R2 (7),(9)](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L184-L199), the still sufficient upper bounds on
$(r-2-1/(4m))h(t)-N_K^{(1)}(J_0,t)$
are
$$
 \begin{cases}
 m^{A_0-16}(1+h(J_0)+R_K+L_d^{B_0}) &\text{general 14},\\
 (15md)^{2\cdot10^8d-16}(1+h(J_0)+\log|\Delta_K|)+(15md)^{4\cdot10^{15}d-16}
 &\text{special 14, sufficient also for 13 and 26}.
 \end{cases}
$$
The three-mark test embedded by the standard cubic requires $h(u)\le3^{A_0}(\mathrm{rad}_K(u)+R_K+L_d^{B_0})$ at least, for all $u\ne0,1$, by choosing its radical support. Even a sharp rational slope from A comes with the unexamined box (4). TV gives an unspecified intercept and a proper cut. EV gives a computably located cut without a supplied numerical upper bound on the heights of its points. Neither (1) nor a one-place approximation theorem bounds all prime contacts.

**A1 proposal for the coefficient slope [implication | unchecked | class].** The most promising improvement concerns exceptional multisections. The following argument is provisional. The target is, for fixed $m$, $U=1+H$, $h_*=\max(h(x),h(y))$,
$$
 h_*\le m^{300}(U+S_K+R_K)+C_{m,d},\qquad
 h_*\le m^{300}(U+S_K)+C_{m,v} d^v(1+R_K)\quad(v>0).                  \tag{5}
$$
As usual omit $S_K$ for Mordell. In genera zero and one [R2 L209–224](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L209-L224) recovers the coordinates from a three-mark unit in relative degree $\le m^5$. HABC with $n=2,\epsilon=1$ has exceptional polynomial 1. Use base $\mathbb Q$ and relative cap $m^5d$ for the first bound, base $K$ and cap $m^5$ for the second. The radical and relative different over $K$ cost $\le S_K+m^{130}U$ each and recovery $\le m^{140}(U+h(u))$. Keeping the base $K$ avoids multiplying the coefficient budget by the field degree.

For genus at least two work on a smooth resolution $X$ of any coefficient-point incidence stratum, coefficient image dimension $s$, with transcendence basis $b_1,\dots,b_s$ chosen among the coefficients. Apply the R2 monic shear with discriminant $D$ and monic squarefree part $J$. On the normalization write
$$
 \omega=\frac{V(t,w)}{J(t)D(t)}\,dt,\qquad \deg_w V<m,\quad\deg V\le2m^2.
$$
Indeed $J\omega/dt$ is integral, since $e-1$ is the loss at ramification, and its pole growth at infinity is at most $\deg J$. Interpolate the $m$ conjugate values and clear by $D$. Regularity gives linear constraints on jets through $m\deg D+1$ at finite marks and $2m^3+m+1$ at infinity. The R2 pivot calculation with $<m^5$ monomials and $<m^7$ rows suggests basis heights $\le m^{45}U$. Choose independent $\omega_1,\omega_2$ with $\omega_2(P)\ne0$. Elimination against $V_1-\phi V_2$ and primitive factor extraction give $h(t)\le m^{70}(U+h(\phi))$ for $\phi=\omega_1(P)/\omega_2(P)$ on a suitable open. The primitive relation has no identically zero specialization in $t$ at a finite $\phi$.

For $z=t,1/t$, include zero among the reciprocal marks and put $W_i=J_z\omega_i/dz$. Resolve the scalar coefficient maps for $J_z$, the monic characteristic polynomials of $W_i$, and Bézout identities $A_z J_z+B_z J_z'=1$. Let $E_0$ sum their pole divisors, and $B$ be reduced SNC above coefficient poles, bad discriminant or leading coefficient and zeros or poles of the $b_i$. Candidate bounds $h_{E_0},h_B\le m^{100}U+O_X(1)$ follow by bounding characteristic coefficients via the cleared degree-$4m^2$ elimination, monic division and Sylvester minors. At a generic semistable component, $dz/J_z=A_z dz+B_z d\log J_z$ as relative differentials. The base uniformizer differentiates to zero. The monic equation bounds the pole of $W_i$, giving a proposed twist by $2E_0$. For $\dim X=s+1$ wedge with all $d\log b_i$. At good marks each lower characteristic coefficient of $W_i$ is divisible by monic $J_z$, so the logarithmic pole is cancelled. This gives the proposed effective divisor $K_X+B+2E_0-L_\phi$ with $L_\phi=\phi^*\mathcal O(1)$.

**The decisive case $\dim X=s$.** Over the generic smooth pointed curve take the degree-three cover branched only at $P$ with handle permutations $(12),(23)$. Their commutator is a three-cycle, and Riemann–Hurwitz gives genus $g'=3g-1$. The proposed construction normalizes the projective line over a good codimension-one DVR, using separated branch sections, étaleness at the generic special point, tame Abhyankar and purity to give smooth reduction. Use a Hurwitz choice and full level three upstairs, then resolve to $p:Y\to X$ with SNC boundary $D_Y$. One needs no divisorial ramification outside $B$ and $p_*(K_Y+D_Y)=\deg(p)(K_X+B)$. On a movable curve the unipotent logarithmic Higgs map of the Hodge bundle $\mathcal H$ lands in $\mathcal H^\vee\otimes\Omega_Y^1(\log D_Y)$. Wedge with $s-1$ of the independent logarithmic differentials to map to $s$ copies of the log canonical line tensored with $\mathcal H^\vee$. Semistability of the weight-one logarithmic Higgs bundle would bound the kernel and the untwisted subbundles of the dual copies by degree zero, giving
$\deg\mathcal H\le g'\deg(K_Y+D_Y)$ on the test curve. Degree here means intersection after restriction.

After admissible reduction put $\psi=P^*\omega_C$. The desired relative dualizing identity at balanced nodes is $\omega_{\widetilde C}=\pi^*(\omega_C+\tfrac23P)$. Its self-intersection is $3\kappa+\tfrac83\deg\psi$ by adjunction. Nonnegative base self-intersection and node terms in $12\deg\mathcal H$ give $\deg\psi\le(9/2)\deg\mathcal H$. If the two twisted sections extend, $\deg p^*L_\phi\le\deg\psi+2\deg p^*E_0$. Movable-curve duality and pushforward would yield
$$
 \tfrac92(3g-1)(K_X+B)+2E_0-L_\phi\quad\text{pseudo-effective}.            \tag{6}
$$
**Review gate.** Check the bounded presentations on every stratum, the good-DVR extension with no extra branch cost, restriction of the ambient logarithmic Higgs kernel and the balanced-node/canonical-extension comparison. No numerical calculation proves (6).

If these steps hold, add $m^{-100}$ times the big coefficient-point line to (6) and use TV or UV with the same tolerance. Since $(9/2)(3g-1)\le m^4$, the coefficient of $h(t)$ fed back into the right side is $\le2m^{-26}$. The remaining explicit slopes fit (5). Recurse on proper exceptions, taking the maximum of finitely many intercepts. For fixed $m,d$ a violation forces bounded coefficient, support and discriminant costs since all printed slopes are larger. Hermite and Northcott give finitely many normalized failures. For 13, 26 and both special clauses of 14, $v=1$ eliminates sufficiently large $d$ at fixed $m$ by the printed powers. This would leave finitely many possible failures **for each fixed plane degree**. It would still leave the intercepts unknown and would not replace $d^v(1+R_K)$ by $L_d^{2^{55}}+R_K$.

**Further analytic extension [implication | unchecked | class].** A3 proposes $|G|<320$ under E. For a ternary plane the possible irreducible groups of order at most eleven are $C_4,Q_8$. The normal cyclic subgroup and cyclic quotient force primitive multiplicity one by eigenspaces. Descend along $1<C_2<C_4<Q_8$ as applicable, using fixed-point-free outside rotations. For a binary four-space the acting subgroup of order at most nine is still $C_5$. For two binary planes the joint image of order at most nine has either equivalent projections or is $C_3^2$. The latter gives order 288, centre two and two quaternion doublets, whose tensor has an invariant symmetric-form line. The proposed final step uses [Ramakrishnan, Thm A](https://arxiv.org/abs/math/0102231). The verifier exhausts all subgroups of $\mathrm{SL}_2(3)$, all 189 outside affine elements in the order-216 model, and the two-plane image counts $2,6,1$. Check centralizer and multiplicity reductions for nonsplit sections and the orthogonal transfer before treating the enlarged range as independently audited. The requested bound remains the reviewed $<216$.

### 8. A4 · Lean 4.34.1 adapter sources, conditional signatures

**PARTIAL [implication | unchecked | class].** These are the two complete source texts for the adapter layer. Both `fromTrusted` theorems instantiate the imported proof constants in their bodies. Both still have mathematical parameters. The code never calls an SI placeholder. No declaration here has type `Statement` with every proof argument discharged. Import roots are the **outer** `statements_only/` and `trusted_imports/openai_math_0a7d702b/`. Put the extracted files in a fresh directory corresponding to `attacks/lean_bridges/`. Use the existing builder's Lean 4.34.1 environment. A comparator's placeholder implementation is an explicitly trusted header for these signatures. A build against such a header would still need a separate axiom check and the authorized upstream theorem implementation for a kernel receipt.

**Static evidence.** The [SI 31 definitions](../../statements_only/statements_only/SkolemPositivity.lean#L16-L211) and [SI 27 definitions](../../statements_only/statements_only/PolynomialValues.lean#L13-L54) give the archive namespaces. The *frozen EV header* *(pinned Tier-1 external import)* defines `Input` and `Cut`. Its *problem section* *(pinned Tier-1 external import)* gives the projections, `Encoded`, `exception`, `Correct`, `Solved` and both imported signatures. The two files deliberately share one comparator. No second set of overlapping geometry definitions is imported. The verifier binds the two full source hashes and checks declared local names, the names and namespace openings of all 29 and 7 referenced archive declarations, all target leaves, both solver types, coverage, EV projections and the exact applications. For core and Mathlib it checks available textual usage, including the open `MvPolynomial` occurrence of `C` at EV L506–510. Those files only **import** Mathlib. A usage such as `.toNat` on another type is no evidence of that projection's type on integers. Core/tactic resolution, coercions, implicit arguments, projection reduction, heartbeat budgets and simplifier behavior remain unverified until elaboration.

**31.** The solver returns a single partial-recursive function. The two transfer arguments must still give uniform computable squared separation and a tame dominant-term dichotomy at every requested starting threshold. The other arguments handle class existence, multiplicities for all finite subsets plus the separable case, the degree-zero identity, the tail description of the filter, and total computable scans over lists. In particular `forms` is an open archive conjunct. The assembly transfers signs, treats the empty class, separates the prefix and tail tests even if $R<N$, and restricts the tests to all requested subclasses. The proof of positivity through order nine in §4 concerns a different file and cannot instantiate the unrestricted hypotheses here.

#### Intended file `attacks/lean_bridges/SkolemPositivityBridge.lean`

```lean
import statements_only.SkolemPositivity
import ComparatorChallenges.EffectiveVojta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 800000

namespace SkolemPositivityBridge

open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers

def Solver : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

abbrev Test := (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop

def tame : Test := fun _ β Q => IsTameClass β Q

def Multiplicities : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
      IsClassForm u (skolemPeriod k) r β Q →
        (∀ I : Finset (Fin s), ∑ i ∈ I, ((Q i).natDegree + 1) ≤ k) ∧
        ((recurrenceCharPoly a).Separable → dominantDegree β Q = 0)

def Flat : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ), dominantDegree β Q = 0 →
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantLead β Q m

def Separation : Prop :=
  ∃ T : ℕ → ℕ → ℕ, Computable₂ T ∧
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
      IsClassForm u (skolemPeriod k) r β Q → 0 < s → ∀ m, T k H ≤ m →
        ((u (skolemPeriod k * m + r) : ℝ) - dominantPart β Q m m) ^ 2 <
          dominantPart β Q m m ^ 2

theorem signOfSeparation (sep : Separation) : SignThresholdEffective := by
  obtain ⟨T, cT, h⟩ := sep
  refine ⟨T, cT, ?_⟩
  intro k H a u hu r hr s β Q hq hs m hm
  have gap := h k H a u hu r hr s β Q hq hs m hm
  have sq : 0 ≤ (u (skolemPeriod k * m + r) : ℝ) ^ 2 := by positivity
  nlinarith only [gap, sq]

def Dominance : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    ∃ N R : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ R ∧ (∀ k H, T k H ≤ N k H) ∧
      ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
      ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
        IsClassForm u (skolemPeriod k) r β Q → 0 < s → IsTameClass β Q →
          (∀ m, N k H ≤ m → 0 ≤ dominantPart β Q m m) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ R k H ∧ dominantPart β Q m m < 0) ∧
           ∀ M, ∃ m, M ≤ m ∧ dominantPart β Q m m < 0)

theorem dichotomy (sign : SignThresholdEffective) (dom : Dominance) :
    ClassDichotomyEffective tame := by
  obtain ⟨T, cT, hT⟩ := sign
  obtain ⟨N, R, cN, cR, hN, hD⟩ := dom T cT
  refine ⟨N, R, cN, cR, ?_⟩
  intro k H a u hu r hr s β Q hq hs ht
  have hn := hN k H
  have prod := hT k H a u hu r hr s β Q hq hs
  have neg (m : ℕ) (hm : N k H ≤ m) (hd : dominantPart β Q m m < 0) :
      u (skolemPeriod k * m + r) < 0 := by
    have hp := prod m (by omega)
    have hz : (u (skolemPeriod k * m + r) : ℝ) < 0 := by nlinarith only [hp, hd]
    exact_mod_cast hz
  rcases hD k H a u hu r hr s β Q hq hs ht with hp | ⟨⟨m, hm, mr, md⟩, inf⟩
  · left
    intro m hm
    have h := prod m (by omega)
    have hz : 0 ≤ (u (skolemPeriod k * m + r) : ℝ) := by nlinarith only [h, hp m hm]
    exact_mod_cast hz
  · refine Or.inr ⟨⟨m, hm, mr, neg m hm md⟩, ?_⟩
    intro M
    obtain ⟨j, hj, hd⟩ := inf (N k H + M)
    exact ⟨j, by omega, neg j (by omega) hd⟩

def Grid : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℤ),
    ((∀ n, 0 ≤ u n) ↔ ∀ r < skolemPeriod k, ∀ m, 0 ≤ u (skolemPeriod k * m + r)) ∧
    ((∀ᶠ n in Filter.atTop, 0 ≤ u n) ↔
      ∃ M, ∀ r < skolemPeriod k, ∀ m, M ≤ m → 0 ≤ u (skolemPeriod k * m + r))

def TailCriterion : Prop :=
  ∀ u : ℕ → ℤ, (∀ᶠ n in Filter.atTop, 0 ≤ u n) ↔ ∃ M, ∀ n, M ≤ n → 0 ≤ u n

theorem gridOfTail (top : TailCriterion) : Grid := by
  intro k u
  let L := skolemPeriod k
  have fac (j : ℕ) : 0 < j.factorial := by
    induction j with
    | zero => simp [Nat.factorial]
    | succ j ih =>
      change 0 < (j + 1) * j.factorial
      positivity
  have hl : 0 < L := fac (torsionBound k.factorial)
  have splitIndex (n : ℕ) : ∃ r < L, ∃ m : ℕ, L * m + r = n := by
    induction n with
    | zero => exact ⟨0, hl, 0, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr, m, he⟩ := ih
      by_cases h : r + 1 < L
      · exact ⟨r + 1, h, m, by omega⟩
      · refine ⟨0, hl, m + 1, ?_⟩
        have e : r + 1 = L := by omega
        change L * (m + 1) + 0 = n + 1
        nlinarith only [e, he]
  refine ⟨⟨fun h _ _ _ => h _, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h n
    obtain ⟨r, hr, m, he⟩ := splitIndex n
    rw [← he]
    exact h r hr m
  · intro h
    obtain ⟨M, hM⟩ := (top u).mp h
    refine ⟨M, ?_⟩
    intro r _ m hm
    apply hM
    change M ≤ L * m + r
    have h1 : 1 ≤ L := hl
    have h2 : 0 ≤ m := by omega
    have h3 : 0 ≤ r := by omega
    nlinarith only [h1, h2, h3, hm]
  · intro h
    obtain ⟨M, hM⟩ := h
    apply (top u).mpr
    refine ⟨L * M, ?_⟩
    intro n hn
    obtain ⟨r, hr, m, he⟩ := splitIndex n
    rw [← he]
    apply hM r hr m
    by_contra! hm
    have e : m + 1 ≤ M := by omega
    nlinarith only [hl, e, hr, he, hn]

def Scans : Prop :=
  ∀ N R : ℕ → ℕ → ℕ, Computable₂ N → Computable₂ R →
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ a b : List ℤ, IsRecList a b → ∃ H : ℕ,
        IsRecurrence a.length H (fun i => a.get i) (listRecurrence a b) ∧
        (f (a, b) = true ↔ ∀ r < skolemPeriod a.length, ∀ m,
          m < N a.length H ∨ m ≤ R a.length H →
            0 ≤ listRecurrence a b (skolemPeriod a.length * m + r)) ∧
        (g (a, b) = true ↔ ∀ r < skolemPeriod a.length, ∀ m,
          N a.length H ≤ m → m ≤ R a.length H →
            0 ≤ listRecurrence a b (skolemPeriod a.length * m + r))

theorem windows (forms : ClassFormExists) (grid : Grid)
    {N R : ℕ → ℕ → ℕ} (hd : ClassDichotomyWith tame N R)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsRecurrence k H a u)
    (hc : ClassesSatisfy tame k u) :
    ((∀ r < skolemPeriod k, ∀ m, m < N k H ∨ m ≤ R k H →
        0 ≤ u (skolemPeriod k * m + r)) ↔ ∀ n, 0 ≤ u n) ∧
    ((∀ r < skolemPeriod k, ∀ m, N k H ≤ m → m ≤ R k H →
        0 ≤ u (skolemPeriod k * m + r)) ↔ ∀ᶠ n in Filter.atTop, 0 ≤ u n) := by
  have tail (r : ℕ) (hr : r < skolemPeriod k) :
      (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod k * m + r)) ∨
      ((∃ m, N k H ≤ m ∧ m ≤ R k H ∧ u (skolemPeriod k * m + r) < 0) ∧
       ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod k * m + r) < 0) := by
    obtain ⟨s, β, Q, hq⟩ := forms k H a u hu r hr
    cases s with
    | zero =>
      left
      intro m _
      have hz := hq.2.2.2 m
      simp [expPolySum] at hz
      simp [hz]
    | succ s =>
      have hs : 0 < s + 1 := by omega
      exact hd k H a u hu r hr _ β Q hq hs (hc r hr _ β Q hq hs)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    apply (grid k u).1.mpr
    intro r hr m
    by_cases hm : m < N k H
    · exact h r hr m (Or.inl hm)
    rcases tail r hr with good | ⟨⟨j, _, hj, hjn⟩, _⟩
    · exact good m (by omega)
    · have := h r hr j (Or.inr hj)
      omega
  · exact fun h _ _ _ _ => h _
  · intro h
    apply (grid k u).2.mpr
    refine ⟨N k H, ?_⟩
    intro r hr m hm
    rcases tail r hr with good | ⟨⟨j, lo, hi, hn⟩, _⟩
    · exact good m hm
    · have := h r hr j lo hi
      omega
  · intro h r hr m hm _
    obtain ⟨M, hM⟩ := (grid k u).2.mp h
    rcases tail r hr with good | ⟨_, inf⟩
    · exact good m hm
    · obtain ⟨j, hj, hn⟩ := inf M
      have := hM r hr j hj
      omega

theorem close (ev : Solver) (sepFrom : Solver → Separation)
    (domFrom : Solver → Dominance) (forms : ClassFormExists)
    (mult : Multiplicities) (flat : Flat) (top : TailCriterion) (scan : Scans) :
    SkolemPositivity.Statement := by
  have sign := signOfSeparation (sepFrom ev)
  obtain ⟨N, R, cN, cR, hd⟩ := dichotomy sign (domFrom ev)
  obtain ⟨f, g, cf, cg, check⟩ := scan N R cN cR
  have works (a b : List ℤ) (hr : IsRecList a b)
      (hc : ClassesSatisfy tame a.length (listRecurrence a b)) :
      (f (a, b) = true ↔ ∀ n, 0 ≤ listRecurrence a b n) ∧
      (g (a, b) = true ↔ ∀ᶠ n in Filter.atTop, 0 ≤ listRecurrence a b n) := by
    obtain ⟨H, hu, hf, hg⟩ := check a b hr
    have hw := windows forms (gridOfTail top) hd _ H _ _ hu hc
    exact ⟨hf.trans hw.1, hg.trans hw.2⟩
  have restrict (P : Test) (weaken : ∀ s β Q, P s β Q → tame s β Q) :
      ClassDichotomyEffective P ∧ PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P := by
    have up (k : ℕ) (u : ℕ → ℤ) (h : ClassesSatisfy P k u) : ClassesSatisfy tame k u :=
      fun r hr s β Q hq hs => weaken s β Q (h r hr s β Q hq hs)
    exact ⟨⟨N, R, cN, cR, fun k H a u hu r hr s β Q hq hs h =>
      hd k H a u hu r hr s β Q hq hs (weaken s β Q h)⟩,
      ⟨f, cf, fun a b hr h => (works a b hr (up _ _ h)).1⟩,
      ⟨g, cg, fun a b hr h => (works a b hr (up _ _ h)).2⟩⟩
  have count : ClassFormCount := by
    intro k H a u hu r hr s β Q hq
    exact (mult k H a u hu r hr s β Q hq).1 Finset.univ
  have stable : PositivityStableOrOscillating := by
    apply restrict (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)
    intro s β Q h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have degree : PositivitySimpleDominant := by
    refine (restrict (fun _ β Q => dominantDegree β Q = 0) ?_).2
    intro s β Q h
    by_cases ho : IsOscillatingClass β Q
    · exact Or.inr (Or.inl ho)
    refine Or.inl ⟨0, ?_⟩
    intro x _ m
    rw [flat s β Q h x m]
    by_contra! hn
    exact ho ⟨m, hn⟩
  have five : PositivityOrderFive := by
    refine ⟨f, g, cf, cg, ?_⟩
    intro a b hr hk
    obtain ⟨H, hu, _, _⟩ := check a b hr
    apply works a b hr
    intro r h s β Q hq _
    have bound := (mult _ H _ _ hu r h s β Q hq).1 (dominantIndices β)
    refine Or.inr (Or.inr (Or.inl ?_))
    unfold dominantCount
    omega
  have simple : simpleListDominant := by
    intro a b ha
    have hr : IsRecList a b := ⟨ha.1, ha.2.2⟩
    obtain ⟨H, hu, _, _⟩ := check a b hr
    refine ⟨hr, ?_⟩
    intro r h s β Q hq _
    exact (mult _ H _ _ hu r h s β Q hq).2 ha.2.1
  obtain ⟨p, cp, hp⟩ := degree.1
  obtain ⟨q, cq, hq⟩ := degree.2
  exact ⟨forms, count, sign, stable, restrict tame (fun _ _ _ h => h), degree, five, simple,
    ⟨p, cp, fun a b h => hp a b (simple a b h).1 (simple a b h).2⟩,
    ⟨q, cq, fun a b h => hq a b (simple a b h).1 (simple a b h).2⟩⟩

-- [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]
theorem fromTrusted (sepFrom : Solver → Separation)
    (domFrom : Solver → Dominance) (forms : ClassFormExists)
    (mult : Multiplicities) (flat : Flat) (top : TailCriterion) (scan : Scans) :
    SkolemPositivity.Statement :=
  close (OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct : Solver)
    sepFrom domFrom forms mult flat top scan

end SkolemPositivityBridge
```

**27.** Coverage gives existence of a code, with no computable choice asserted. Together with the solver it yields the displayed proper closed set, positive integer and `Correct`. The remaining maps must derive a finite sample bound and an angular deficit from those bounds. The other four arguments are independent rays, affine scaling, realization of the positive wedge by an angle and rationality of a quadratic packing slope. The normalization $(r+t)/(1+t)$ is injective and preserves the same $N\ge2$. The deficit uses the preimages of $0,\ldots,n-1$ under a putative bijection. The entire real angular range is kept.

#### Intended file `attacks/lean_bridges/PolynomialValuesBridge.lean`

```lean
import statements_only.PolynomialValues
import ComparatorChallenges.EffectiveVojta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 800000

noncomputable section
namespace PolynomialValuesBridge

open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers

def Solver : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

def Coverage : Prop := ∀ P : Problem, ∃ α u, P.Encoded α u

def Bounds : Prop :=
  ∀ P : Problem, ∃ (Z : Set P.X) (C : ℤ),
    0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C

theorem bounds (cover : Coverage) (solve : Solver) : Bounds := by
  obtain ⟨f, _, h⟩ := solve
  intro P
  obtain ⟨α, u, hu⟩ := cover P
  obtain ⟨e, C, _, hc, p, _, hz⟩ := h u P α hu
  exact ⟨P.exception α p e.2, C, hc, hz⟩

def SampleBound : Prop :=
  ∀ g : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation g z) →
    ∃ K : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ (T : Finset ℚ) (d : ℚ → ℚ), Function.Injective d →
      (∀ r ∈ T, d r ∈ Set.range (integerEvaluation g) ∧ (d r : ℝ) ≤ N) →
      (T.card : ℝ) ≤ K * N / Real.sqrt (Real.log N)

theorem few (samples : SampleBound) : FewIfBelow := by
  intro f hf
  obtain ⟨b, hb⟩ := hf
  obtain ⟨t, ht, hft⟩ : ∃ t : ℚ, 0 ≤ t ∧ ∀ z, 0 ≤ integerEvaluation f z + t := by
    by_cases h : 0 ≤ b
    · refine ⟨0, by simp, ?_⟩
      intro z
      have hz : b ≤ integerEvaluation f z := hb ⟨z, rfl⟩
      linarith
    · refine ⟨-b, by linarith, ?_⟩
      intro z
      have hz : b ≤ integerEvaluation f z := hb ⟨z, rfl⟩
      linarith
  let d : ℚ → ℚ := fun r => (r + t) * (1 + t)⁻¹
  let g : BinaryPolynomial := (f + MvPolynomial.C t) * MvPolynomial.C ((1 + t)⁻¹)
  have he (z : ℤ × ℤ) : integerEvaluation g z = d (integerEvaluation f z) := by
    simp [integerEvaluation, evaluation, g, d]
  have hg (z : ℤ × ℤ) : 0 ≤ integerEvaluation g z := by
    rw [he]
    unfold d
    have h := hft z
    positivity
  have hi : Function.Injective d := by
    intro x y h
    unfold d at h
    have hpos : 0 < 1 + t := by linarith
    field_simp at h
    linarith
  obtain ⟨K, hk⟩ := samples g hg
  refine ⟨K, ?_⟩
  intro N hN T hT
  apply hk N hN T d hi
  intro r hr
  obtain ⟨⟨z, ez⟩, ha⟩ := hT r hr
  refine ⟨⟨z, by rw [he, ez]⟩, ?_⟩
  have hab : 0 ≤ |(r : ℝ)| := by positivity
  have hsq : |(r : ℝ)| ^ 2 = (r : ℝ) ^ 2 := by simp
  have hrN : (r : ℝ) ≤ N := by nlinarith only [ha, hab, hsq, hN]
  have ht' : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have hpos : 0 < 1 + (t : ℝ) := by linarith
  unfold d
  push_cast
  field_simp
  nlinarith only [hrN, hN, ht']

abbrev RealForm := MvPolynomial (Fin 2) ℝ

def value (f : RealForm) (z : ℤ × ℤ) : ℝ :=
  MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f

def cone (s t : ℝ) : Set (ℤ × ℤ) :=
  {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}

def scale (n : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := ((n : ℤ) * z.1, (n : ℤ) * z.2)

def Rays : Prop :=
  ∀ s t : ℝ, s < t → ∃ u ∈ cone s t, ∃ v ∈ cone s t,
    u ≠ (0, 0) ∧ v ≠ (0, 0) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → scale i u ≠ scale j v

def Affine : Prop :=
  ∀ f : RealForm, f.totalDegree < 2 → ∀ (n : ℕ) (z : ℤ × ℤ),
    value f (scale n z) = (n : ℝ) * value f z + (1 - (n : ℝ)) * value f (0, 0)

theorem scale_mem {s t : ℝ} {z : ℤ × ℤ} (hz : z ∈ cone s t) (n : ℕ) :
    scale n z ∈ cone s t := by
  obtain ⟨r, θ, hr, h₁, h₂, e⟩ := hz
  refine ⟨(n : ℝ) * r, θ, by positivity, h₁, h₂, ?_⟩
  injection e with hx hy
  congr 1
  · simp [scale, hx] <;> ring
  · simp [scale, hy] <;> ring

theorem lower (rays : Rays) (aff : Affine) (s t : ℝ) (f : RealForm) (hst : s < t)
    (h : Set.BijOn (value f) (cone s t) (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ f.totalDegree := by
  by_contra! hlo
  have lin := aff f hlo
  have ho : ((0, 0) : ℤ × ℤ) ∈ cone s t :=
    ⟨0, s, by simp, by simp, hst.le, by simp⟩
  obtain ⟨k, hk⟩ := h.1 ho
  obtain ⟨p, hp, ep⟩ := h.2.2 (show (0 : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from
    ⟨0, by simp⟩)
  obtain ⟨d, hd⟩ := h.1 (scale_mem hp 2)
  have hzero : value f (0, 0) = 0 := by
    rw [lin, ep] at hd
    have hk' : 0 ≤ (k : ℝ) := by positivity
    have hd' : 0 ≤ (d : ℝ) := by positivity
    norm_num at hd
    linarith only [hk, hd, hk', hd']
  have pos (z : ℤ × ℤ) (hz : z ∈ cone s t) (hne : z ≠ (0, 0)) :
      ∃ i : ℕ, 0 < i ∧ value f z = (i : ℝ) := by
    obtain ⟨i, hi⟩ := h.1 hz
    refine ⟨i, ?_, hi.symm⟩
    by_contra! he
    have hi0 : i = 0 := by omega
    apply hne
    apply h.2.1 hz ho
    rw [← hi, hi0, hzero]
    simp
  obtain ⟨u, hu, v, hv, hnu, hnv, disj⟩ := rays s t hst
  obtain ⟨i, hi, ei⟩ := pos u hu hnu
  obtain ⟨j, hj, ej⟩ := pos v hv hnv
  apply disj j i hj hi
  apply h.2.1 (scale_mem hu j) (scale_mem hv i)
  simp only [lin, ei, ej, hzero]
  ring

def Deficit : Prop :=
  ∀ (s t : ℝ) (f : RealForm), s < t → 2 < f.totalDegree →
    (∀ z ∈ cone s t, value f z ∈ Set.range (Nat.cast : ℕ → ℝ)) →
    (∀ x ∈ cone s t, ∀ y ∈ cone s t, value f x = value f y → x = y) →
    ∃ n : ℕ, 0 < n ∧ ∀ z : Fin n → ℤ × ℤ, (∀ i, z i ∈ cone s t) →
      Function.Injective z → ∃ i, (n : ℝ) ≤ value f (z i)

theorem degree (rays : Rays) (aff : Affine) (gap : Deficit) : DegreeTwo := by
  intro s t f hst hb
  have h : Set.BijOn (value f) (cone s t) (Set.range (Nat.cast : ℕ → ℝ)) := hb
  have lo := lower rays aff s t f hst h
  by_contra ne
  have hi : 2 < f.totalDegree := by omega
  obtain ⟨n, _, hn⟩ := gap s t f hst hi (fun _ hx => h.1 hx)
    (fun _ hx _ hy => h.2.1 hx hy)
  have pre (i : Fin n) : ∃ x ∈ cone s t, value f x = ((i : ℕ) : ℝ) :=
    h.2.2 ⟨(i : ℕ), rfl⟩
  choose z hz he using pre
  have inj : Function.Injective z := by
    intro i j hij
    have e := he i
    rw [hij, he j] at e
    have : (j : ℕ) = (i : ℕ) := by exact_mod_cast e
    omega
  obtain ⟨i, hi'⟩ := hn z hz inj
  rw [he i] at hi'
  have : n ≤ (i : ℕ) := by exact_mod_cast hi'
  omega

def wedge (α : ℝ) : Set (ℕ × ℕ) := {z | (z.2 : ℝ) ≤ α * z.1}

def natValue (f : RealForm) (z : ℕ × ℕ) : ℝ :=
  MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f

def embed (z : ℕ × ℕ) : ℤ × ℤ := (z.1, z.2)

def Angles : Prop :=
  ∀ α : ℝ, 0 < α → ∃ t : ℝ, 0 < t ∧ ∀ x y : ℝ,
    (x, y) ∈ sector 0 t ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ α * x

def Slope : Prop :=
  ∀ (α : ℝ) (f : RealForm), 0 < α → f.totalDegree = 2 →
    Set.BijOn (natValue f) (wedge α) (Set.range (Nat.cast : ℕ → ℝ)) →
    ∃ a b : ℚ, a ≠ 0 ∧ (a : ℝ) * α = b

theorem wedgeDegree (angles : Angles) (deg : DegreeTwo) (α : ℝ) (f : RealForm) (ha : 0 < α)
    (h : Set.BijOn (natValue f) (wedge α) (Set.range (Nat.cast : ℕ → ℝ))) :
    f.totalDegree = 2 := by
  obtain ⟨t, ht, htxy⟩ := angles α ha
  have ev (p : ℕ × ℕ) : value f (embed p) = natValue f p := by
    simp [value, natValue, embed]
  have into (p : ℕ × ℕ) (hp : p ∈ wedge α) : embed p ∈ cone 0 t := by
    apply (htxy _ _).mpr
    refine ⟨by simp [embed], by simp [embed], ?_⟩
    simpa [embed, wedge] using hp
  have onto (z : ℤ × ℤ) (hz : z ∈ cone 0 t) : ∃ p ∈ wedge α, embed p = z := by
    obtain ⟨hx, hy, hxy⟩ := (htxy (z.1 : ℝ) (z.2 : ℝ)).mp hz
    have hx' : 0 ≤ z.1 := by exact_mod_cast hx
    have hy' : 0 ≤ z.2 := by exact_mod_cast hy
    let p := (z.1.toNat, z.2.toNat)
    have e : embed p = z := by
      cases z with
      | mk a b =>
        change ((a.toNat : ℤ), (b.toNat : ℤ)) = (a, b)
        congr 1 <;> omega
    refine ⟨p, ?_, e⟩
    rw [← e] at hxy
    simpa [embed, wedge] using hxy
  apply deg 0 t f ht
  change Set.BijOn (value f) (cone 0 t) (Set.range (Nat.cast : ℕ → ℝ))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := onto z hz
    rw [ev]
    exact h.1 hp
  · intro z hz w hw eq
    obtain ⟨p, hp, rfl⟩ := onto z hz
    obtain ⟨q, hq, rfl⟩ := onto w hw
    simp only [ev] at eq
    rw [h.2.1 hp hq eq]
  · intro y hy
    obtain ⟨p, hp, ep⟩ := h.2.2 hy
    exact ⟨embed p, into p hp, (ev p).trans ep⟩

theorem close (cover : Coverage) (solve : Solver)
    (countFrom : Bounds → SampleBound) (gapFrom : Bounds → Deficit)
    (rays : Rays) (aff : Affine) (angles : Angles) (slope : Slope) :
    PolynomialValues.Statement := by
  have hs := bounds cover solve
  have deg := degree rays aff (gapFrom hs)
  refine ⟨few (countFrom hs), deg, ?_⟩
  intro α f ha h
  have hd := wedgeDegree angles deg α f ha h
  obtain ⟨a, b, hne, he⟩ := slope α f ha hd h
  refine ⟨hd, ?_⟩
  intro hirr
  refine hirr ⟨b / a, ?_⟩
  have hne' : (a : ℝ) ≠ 0 := by exact_mod_cast hne
  push_cast
  rw [← he]
  field_simp <;> ring

-- [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage]
-- [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]
theorem fromTrusted
    (countFrom : Bounds → SampleBound) (gapFrom : Bounds → Deficit)
    (rays : Rays) (aff : Affine) (angles : Angles) (slope : Slope) :
    PolynomialValues.Statement :=
  close (OAI.NumberTheory.EffectiveVojta.Solvers.coverage : Coverage)
    (OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct : Solver)
    countFrom gapFrom rays aff angles slope

end PolynomialValuesBridge
end
```

### 8a. Gate scorecard

| Files / anchors | Paper disposition at the requested baseline | New kernel or unconditional closure |
|---|---|---|
| Gate C anchors | 1/6, ERH | 0 added. At the baseline 0/6 kernel-compiled. |
| Gate C files | 3/41, Rows 20, 31, 27 | 0 added. The adapters have open parameters. |
| Gate D | 0/6 anchors and 0/41 files | 0 added |
| 13 EffectiveMordell | EXACT_REMAINING_GAP, printed smooth-point cap at the input including exceptions | none |
| 14 EffectiveMordellSharp | EXACT_REMAINING_GAP, both special caps and all-degree Mordell/Siegel, including unrestricted cubic contacts | none |
| 26 MordellPlaneCurves | EXACT_REMAINING_GAP, same coordinate cap under max | none |
| 21 FourTermEquation, 32 SkolemProblem | Unconditional classes only, no full arithmetic septic bound or unrestricted cutoff | none |
| 09 ClassGroupsAndFields, 19 ErdosSzemeredi | Unconditional quartic count and AP class only | none |
| 25 LangSilvermanConjecture | Under A, arbitrary rational-$j$ non-CM elliptic factors in actual products with the cited CM block, subject to the corrected bookkeeping | none |
| 04 ArtinHolomorphy, 10 DedekindConjecture | Under E, reviewed solvable range $<216$ | none |
| 31 SkolemPositivity, 27 PolynomialValues | Already paper-closed under trusted imports. Conditional formal interfaces only in this round. | none |

## HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** If the divisor argument in (6) stands, search for explicit sections after adding the small big-line perturbation, together with finite rational certificates of the height comparisons. Pair these with EV for each exceptional stratum. The gain would be control of the presentation, while the printed intercept would still need a separate estimate.

## FAILED / REFUTED / NEGATIVE REGISTER

### 9. Proposed errata rows for the coordinator

**[counterexample | independent_audit | instance].** These are proposed changes to the [active register](ACTIVE_ERRATA.md), which was left untouched. The earlier period counterexample is already recorded. No counterexample to an archive statement appears here.

| Proposed key | Inference | Verdict and replacement |
|---|---|---|
| `r3_q3_sign` | [Q L671](astra63_w20_6subagent_quant_threshold_smasher.md#L671) | R. Negate the last derivative expression. Use the value equations below to restore the conclusion. |
| `r3_p132` | [Paid 2 L132](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L132) | R twice. Keep the height-dependent exact-hit repair and route negative equality to the negative-minimum argument. |
| `r3_product` | [C3 L268](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L268) | R for the substituted intermediate exponent. Use $V^{100g^3}$ and the joint projection degree $\le2n$. |
| `r3_guards` | Q L177,264,296,338–358 and S L90–96 | Q. Use local denominator factorization, $\omega\in E^\times$, actual index $\ge V^2$, family-specific cubic scope and a nontrivial representation on the common group. |

**Harmonic classification.** In the notation of Q L667–671 let $b_0=dc$, $B=c\wedge b_1$, $C=b_1\wedge b_2$ for $c\ne0$. The correct derivative equations are
$$
 c\wedge b_2=-s^3B,\qquad (2d+3)B=2C/(1-s)^3=-(2d+3/s)B.
$$
Over $\mathbb F_7$ take $s=2,c=(1,0), b_1=(0,1), b_2=(3,6),d=5$. Then $B=1,C=4$, all derivative tests hold and the printed positive sign fails. If $B=0$ the value equations force parallelism. Otherwise normalize $B=1$. Then $d=-3(s+1)/(4s)$ and $C=-3(1-s)^4/(4s)$. The value equations give
$$
 c\wedge a=s-1,\quad b_1\wedge a=d+1-C/(1-s)^2,\quad
 b_2\wedge a=-ds-1+C/(1-s)^2.
$$
Plücker now requires $0=b_2\wedge a+s^3 b_1\wedge a+C(c\wedge a)=10(s-1)^3/4$, impossible over the algebraic closure in characteristic seven. In the prime field the five nonzero residuals are $6,6,1,6,1$. The $c=0$ calculation in Q still gives $s=-1$ and the old harmonic example survives as a reduced identity.

**Exact hits.** Put $z=3+4i$, $P$ the archive period at order four. The [fixed-period example](astra63_w20_6subagent_quant_threshold_smasher.md#L709-L716) is $2\cdot5^{n+P}-2\Re(z^n\bar z^P)-1$. Its unique negative occurs at $n=P$. The forward recurrence coefficients are $(-125,180,-66,12)$. The independent negative-equality example $2\Re(z^n)-2\cdot5^n$ has simple order three with $a_0=-2,a_1=1$. Then $a_0\ne2|a_1|$ while $a_0^2-4|a_1|^2=0$.

**Product obstruction.** At $g=2T$, CM dimension $m=T$, the ratio of the cited CM exponent $2684354560m^{10}$ to $100000Tg^8$ is $65536T/625>1$. Also $c\le u^g$ alone lets the torsion multiplier $c^{2g}$ use exponent $2Tg^9$, above the old allowance when $g>50000$. This tests domination by the cited estimates. It does not establish a large geometric kernel.

## DO-NOT-REDO & KILL CRITERIA

* If a cutoff discards the exceptional points or replaces a computable solver with a printed size bound, stop that inference. For (4), $W=384000u$ loses all slack.
* If a contact argument replaces a weighted excess by the number of places, check (1) first. The family in (3) rules out a universal $C|\Delta|^2$ divisibility bound.
* If a seventh-power calculation kills every harmonic partition, keep the actual mixed-numerator costs separate. If a phase argument ignores field degree, multiply a unit-circle phase by roots of unity of growing order to see why height alone cannot control its chosen embedding.
* If a product argument uses the original $V^{100g}$ after substitution, compare both exponents in §9. If descent includes the trivial character, its zeta pole prevents entirety.
* If an adapter invokes an SI `statement`, drops a residual input, or replaces the missing proof by a new axiom, reject that inference. A checksum never certifies Lean elaboration.

### 10. Reproduction

Run the following only on an authorized compute worker with the inputs mirrored under the same relative paths. The extraction destination must be new. For resumption omit the extraction option and reuse the work directory. A checkpoint binds the sealed bundle and input hashes, validates the group digest and counts, and keeps every interrupted attempt. Use `--emit` for mutation labels.

```sh
python3 -B attacks/checks/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges_check.py --work replay --extract handoff/attacks/lean_bridges
python3 -B attacks/checks/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges_check.py --work replay
```

SHA-256 slots use UTF-8 including the final LF. In each Markdown file zero both 64-hex values for report and inbox while keeping the verifier digest literal. The checker reports both literal and normalized hashes. Checks ran without a Lean invocation. The two formal sources are embedded only in this report.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] Rational two-active septic quotient floor 35, finite elliptic degree-14 moduli and simple positivity through order nine. Quartic nearly-linear counts and AP-prime class verified. [implication | independent_audit | class] Corrected rational-j product budget under A and solvable descent below 216 under E. [theorem | unchecked | class] Cubic excess estimate and sharp primitive syzygy. [theorem | independent_audit | finite_test] 754,050 finite cases, 208/208 mutations rejected."
  open_assumptions: "Rows 13, 14, 26 remain open. Review the proposed slope on multisections and extension below 320. The Lean sources still take seven and six mathematical parameters. No build or kernel verification. Trusted premises used or compared in this report are [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ERH.extended_riemann_hypothesis] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction]"
  hunches: "Find sections of the perturbed log canonical comparison on the exceptional strata and price their heights."
  refuted: "[counterexample | independent_audit | instance] Auxiliary harmonic derivative sign, immediate exact-hit exclusion, negative-discriminant inference at equality and substituted CM product budget. Archive statements unaffected."
  do_not_redo: "If using the cubic estimate, keep the excess and the field different. If applying the sign argument, retain the field and height dependence. If instantiating a source block, preserve every open premise."
  gate_c_delta: "0 added. Gate C 1/6 anchors, 3/41 files on paper at 4abe889. Gate D 0/6 anchors, 0/41 files. No kernel increment."
  research_leverage: "HIGH — Independent second-prime certificates and two repaired numerical arguments preserve major class results. The cubic calculation identifies a precise remaining multiplicity condition."
  audit_needed: "Review the new cubic family, Hodge and admissible reduction comparison, enlarged solvable range, and both Lean texts by elaboration and axiom inspection."
  next_attack: "Establish the divisor inequality (6) on an arbitrary exceptional multisection, including extension across balanced nodes with the stated pole cost."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges.md aede160867973de474a2ac7faf0e1e0a0b7b6e5c1ddfd6f1060e0a42d9a91e4a"
    verifier: "attacks/checks/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges_check.py be3eb167b059693ff44f81afac74c47b3ed009f7f035dc289bc1c7f6d4521266"
    inbox: "wiki/inbox/20261213-063000_astra63-w20_closer1-r3-mordell-audits-lean_525d.md f2ac025b61a94756dbcce6f546425491bcd4852b22c9cb98179b449bb2af9a85"
```
