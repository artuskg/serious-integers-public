# Front 1 · two-prime ghost determinant

## A scalar perturbation that gives strict improvement

[derived] The answer to the scalar question is **yes**. Let $\phi=T^2+1$, $C=\Phi_{12}=T^4-T^2+1$, and $H=\phi^3(T^2-1)$. All four points where $|H|=\sqrt{27}$ are zeros of $C$. A single admissible section vanishing at those points gives a strict improvement after multiplication by sufficiently many copies of $H$. This argument uses compactness of the circle and ordinary polynomial degree.

[derived] One such section is $B=\phi^{24}(T-1)^{12}C$. It is monic of degree $64$ and belongs to both eighth-block ideals $I_p^{24}$. The identities $\beta+\beta^{-1}=18$, $(\beta-1)^2=16\beta$, $\phi(\beta)=18\beta$, and $C(\beta)=321\beta^2$ give $v_2(\Delta(B))=96$ and $v_3(\Delta(B))=98$. Its determinant is nonzero.

[derived] For $r\ge0$, set $P_r=H^r B$, with block parameter $r+8$. Write $h=|H|/\sqrt{27}$. On a neighborhood of the four maximizers, continuity and $B=0$ there give $|B|<(\sqrt{27})^8/2$. On its compact complement $h\le\rho<1$, so $h^r |B|\le\rho^r\|B\|_\infty$. Hence $\|P_r\|_\infty<(\sqrt{27})^{r+8}$ for all sufficiently large $r$. Fixing one such $P_r$ and taking its powers gives the strict coefficient rate by Parseval and Cauchy–Schwarz. For every integer block parameter, a bounded remainder of powers of $H$ fills the gaps.

[read] The benchmark, the two prime ideals, and the twelfth-root obstruction are given in [the attack specification](../../wiki/pages/11-spec-tests-and-proof-attacks.md#1-a-two-prime-ghost-cluster-determinant). The construction respects that obstruction.

## An explicit degree-72 certificate

[derived] [computed] Put $S=(T+T^{-1})^2$, $Z=S-3$, and

$$
b(Z)=467Z^5-9Z^4-310Z^3+108Z^2+27Z-27,\qquad
R(S)=S^{10}(S-4)^2(S-3)b(S-3).
$$

[derived] [computed] Take $G=T^{36}R((T+T^{-1})^2)$ at $k=9$. Substitution clears all negative powers, giving an integer polynomial of degree $72$, content $1$, and coefficient mass **2,262,600**. The factor $T^2(S-3)=\Phi_{12}(T)$ is explicit. The two prime-ideal orders are at least $27$ by monic division in the original generators. The exact resultant is

$$
\Delta(G)=2^{110}3^{108}5^{4}7^{2}17^{2}107^{2}.
$$

[derived] Indeed $S(\beta)=324$, so $G(\beta)=\beta^{36}R(324)$ and $\Delta(G)=R(324)^2$. Already $2{,}262{,}600^2<27^9$ proves strict improvement by the exact coefficient mass alone. Sturm's theorem gives zero real roots of $27^9-4R(S)^2$ on $[0,4]$, and its value at zero is positive. This is the entire range of $S$ on the unit circle. Consequently $\|G\|_\infty<27^{9/2}/2$.

[derived] For each $k=9n+s$, $0\le s<9$, take $G_k=G^nH^s$. Gauss's lemma gives primitivity, the ideal conditions multiply, $\deg G_k=8k$, and $(v_2,v_3)(\Delta(G_k))=(110n+12s,108n+12s)$. From $\|P\|_\infty\le\|P\|_1\le\sqrt{\deg P+1}\,\|P\|_\infty$ the upper coefficient rate is at most $\log\|G\|_\infty/27<\frac12\log3-\frac{\log2}{27}$. At the two real embeddings, $|G_k(\beta)|\le\|G_k\|_1\beta^{8k}$ and $|G_k(\beta^{-1})|\le\|G_k\|_1$. These bound the same nonzero determinant used at $2,3$.

### A stronger certificate with both valuations exactly on budget

[derived] [computed] Write $X=T+T^{-1}$ and $Z=X^2-3$. Define

$$
\begin{aligned}
A(Z)&=219Z^4-101Z^3-351Z^2-27Z+108,\\
B(Z)&=93Z^4-57Z^3-156Z^2-18Z+54,\\
g(X)&=X^{22}(X-2)^3(X+2)^2 Z^2[A(Z)+XB(Z)],\\
G_{10}(T)&=T^{40}g(T+T^{-1}).
\end{aligned}
$$

[computed] This degree-80 primitive polynomial has coefficient mass $2{,}939{,}632$. Division in the original generators gives $G_{10}\in I_2^{30}\cap I_3^{30}$. Its resultant is $2^{120}3^{120}5^4 107^4=g(18)^2$. Both $27^5-10g$ and $27^5+10g$ are positive at zero and have zero roots on $[-2,2]$. Hence $\|G_{10}\|_\infty<27^5/10$. For every $k=10n+s$, $0\le s<10$, use $G_{10}^nH^s$. Its degree is $8k$, both valuations are exactly $12k$, and

$$
\limsup_{k\to\infty}\frac{\log\|G_{10}^nH^s\|_1}{3k}
\le\frac{\log\|G_{10}\|_\infty}{30}
<\frac12\log3-\frac{\log10}{30}.
$$

[derived] [computed] The norm itself has an exact algebraic specification. Let $c$ be the unique zero of $g'$ in $[129/100,131/100]$. Sturm counts give $|g|<1{,}417{,}554$ throughout $[-2,2]$ and $|g|<1{,}417{,}553$ outside that smaller interval. At $12987/10000$ one has $-g>1{,}417{,}553$. Therefore $\|G_{10}\|_\infty=-g(c)$ and $1{,}417{,}553<-g(c)<1{,}417{,}554$. For $T+T^{-1}=c$ on the circle, $H(T)\ne0$. Evaluating $G_{10}^nH^s$ at that same $T$ supplies the reverse exponential inequality for every bounded remainder $s$. Thus the **limit exists** and is exactly $\log(-g(c))/30<0.472149$. For the block the ordinary two-embedding height bound reads $\log(2^{120}3^{120}5^4 107^4)\le2\log(2{,}939{,}632)+80\log\beta$.

[derived] [computed] The search used reciprocal polynomials $T^{4k}(X^2-3)Q(X)$. A sufficient lattice takes $[X^j]Q$ divisible by $2^{(3k-j)_+}3^{(3k-1-j)_+}$ and imposes $6^{6k}/3\mid Q(18)$. Indeed $T^2(X^2-3)=\Phi_{12}$ belongs to $(3,\phi)$ and evaluates to $321\beta^2$. Integer lattice reduction used the Euclidean norm of the resulting ordinary coefficient vectors. The fixed certificates below require only polynomial division, resultants, coefficient sums and Sturm's theorem.

## A shared Frobenius correspondence in the quadratic coefficient lattice

[derived] Let $\sigma(\alpha)=1-\alpha$ be field conjugation. At both $2$ and $3$ the polynomial $T^2-T-1$ is irreducible over the residue field, so $\sigma$ induces Frobenius on $O/pO$. For $a\in O$ define the integral correspondence

$$
C(a)=3\sigma(a^3)-2\sigma(a^2),\qquad E(t,a)=M_t-M_{C(a)},
$$

where $M_z$ denotes multiplication on the single rank-two $\mathbb Z$-lattice $O$. At $2$ the surviving leg is $\sigma(a^3)\equiv (a^3)^2$, and at $3$ it is $\sigma(a^2)\equiv (a^2)^3$. Consequently $a^6-C(a)\in6O$ for every $a$. At the golden point $C(\alpha)=5-4\alpha$, $\beta-C(\alpha)=12\alpha$, and $\det E(\beta,\alpha)=-144$. Thus the same determinant has $(v_2,v_3)=(4,2)$, precisely the two valuations in the original three-factor ghost product. The stronger dyadic gain here is a calculation at $\alpha$.

[derived] The section is linear in the rank-two variable $t$. Its coefficient map uses powers of degrees $3$ and $2$ of the conjugate of $a$. The substitution $t=a^6$ costs degree $6$ in the two integral coordinates of $a$, and its determinant has total degree $12$. These charges also describe its growth at both embeddings.

### A degree-optimal cubic that gives the dyadic gain uniformly

[derived] Write $a=u+v\alpha$ and use the integer-coordinate polynomial

$$
J(u,v)=u^2+v^2-uv(u+v-1),\quad
\Gamma(a)=4\sigma(a)^2-3J(u,v),\quad
L(t,a)=M_{t-\Gamma(a)}.
$$

[derived] **For every $a\in O$, $a^6-\Gamma(a)\in12O$.** In $O/2O=\mathbb F_4$ every nonzero residue has cube $1$. Its lift has sixth power $1\bmod4$ because $(1+2w)^2\equiv1\bmod4$. An even $a$ has sixth power $0\bmod4$. Each square gives the parity indicator modulo four, so $u^2+v^2-u^2v^2$ indicates a nonzero residue. The difference $J-(u^2+v^2-u^2v^2)=u(u-1)v(v-1)$ is divisible by four. At three, $\sigma(a)^2\equiv a^6\bmod3$. The CRT coefficients $-3,4$ implement these two congruences. At $\alpha$, $J=1$, $\Gamma(\alpha)=5-4\alpha$ and $a^6-\Gamma(a)=12\alpha$. The determinant is $-144$ and the uniform ideal of divisibility is sharp because $\alpha$ is a unit. For either inert prime and nonzero $z$, $v_pN(z)=2v_{pO}(z)$, since a nonzero residue acts invertibly on $O/pO$. Thus the degree question for congruence modulo $12O$ also prices determinant valuations $(4,2)$. The value at $a=0$ is zero. Nonvanishing at the designated point comes from $12\alpha$.

[derived] **Degree three is minimal in integral coordinates.** If a quadratic coordinate polynomial $P=A+Bu+Cv+Du^2+Euv+Fv^2$ recovers the first coordinate of $a^6\bmod4$, its invariance under $u\mapsto u+2$ gives $2B+2Ev\equiv0\pmod4$ for every $v$. Thus $E$ is even. Modulo two a quadratic with even mixed coefficient represents an affine function on $\mathbb F_2^2$. The indicator of its three nonzero points has mixed finite difference $1$ and cannot be affine. This proves the obstruction already at four.

[derived] [computed] There is also an exact answer for every integral-coordinate degree below six. Let $m_d$ be the largest positive integer modulus for which some $O$-valued integral polynomial in $u,v$ of total degree $\le d$ agrees with $F(u,v)=(u+v\alpha)^6$ on all $\mathbb Z^2$. The entries below include the auxiliary prime five. The last row retains only the two requested primes.

| Degree $d$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $m_d$ | 1 | 1 | 30 | 60 | 360 | 720 |
| Largest $2,3$-part | 1 | 1 | 6 | 12 | 72 | 144 |

[derived] For every $i+j>d$, take $D_{ij}=\Delta_u^i\Delta_v^jF(0,0)$. Any permissible modulus divides both integral coordinates of every $D_{ij}$. Conversely expand $F$ in $\binom ui\binom vj$ with coefficients $D_{ij}$. Omitting terms of order $>d$ changes the value at every integer pair by a multiple of that gcd. Each retained term is an ordinary integral polynomial because $D_{ij}/(i!j!)\in O$, as follows by expanding monomials in falling factorials. Computing this finite gcd through $i+j=6$ proves the table. The domain of this interpolation theorem is the set of lattice points. Horizontal multiplicities are computed from the original polynomial in T02 below. The cubic above also certifies a nonzero terminal value at the designated point.

[derived] The maximal modulus at degree five has an explicit nonzero realization on the same point. Set

$$
P_5(u,v)=a^6-720\sum_{i=0}^6\alpha^{6-i}\binom{u+5}{i}\binom{v}{6-i}.
$$

[derived] The subtracted expression is integral as an ordinary polynomial, since $720/(i!(6-i)!)=\binom6i$. Its degree-six part is $a^6$, giving $\deg P_5\le5$. The table forces equality. The binomial sum is integral-valued for all integer coordinates. At $a=\alpha$ only $i=5$ survives, and $a^6-P_5(0,1)=720\alpha$. Its global determinant is $-720^2$. The shift by five preserves the designated nonzero value.

## Tests on one ambient lattice and one rational pencil

[derived] Use $O$ in its integral basis $(1,\alpha)$, with $A=M_\alpha=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. For each point $a=u+v\alpha$ of the integral coordinate lattice the section at $t$ is $L(t,a)=M_{t-\Gamma(a)}$. At each prime base change the same multiplication matrix. At infinity use the Euclidean metric in the two real embeddings. The horizontal variable $t$ may also be a scalar indeterminate, with $\sigma$ acting only on the coefficient field. Put $W(a)=L(a^6,a)$. Its entries are divisible by $12$ at every integral $a$, and $W(\alpha)=12A$. Use the single homogeneous pencil $\mathcal L_a(x,y)=12xI-yW(a)$. At $(0,1)$ its determinant equals $\det W(a)$.

### T01 · mixed primes

[derived] [computed] **PASS on the golden fixture.** Since $\Gamma(1)=1$, the section $L(t^6,1)=(t^6-1)I$ realizes both original fibres. The scalar entry has three double roots at two and two triple roots at three, by $T^6-1=(T^3-1)^2$ and $(T^2-1)^3$ in the respective characteristics, with the inner factors squarefree. The orders of $\alpha\bmod2,3$ are $3,8$. Evaluating $f_1,f_2,f_3$ at the single matrix $A^6$ gives determinants $-319,225,-304$. Their product is $21{,}819{,}600$. Direct evaluation of $f_1$ at $A^{11}$ gives $-39{,}204$ and uses exponent eleven. The cubic obtains the $(4,2)$ determinant valuations from two distinct congruences on the same $W(\alpha)$. The original $f_2,f_3$ contribute at three and two, respectively. The base polynomials and rank charges are explicit in the cubic construction. [T01](../../wiki/pages/11-spec-tests-and-proof-attacks.md#t01-mixed-primes-and-the-golden-ratio)

### T02 · vertical torsion and horizontal order

[derived] [computed] **PASS.** At $a=1$ the horizontal substitution in the same section gives $L((1+h)^p,1)=((1+h)^p-1)I$. Write $t=1+h$. Its class belongs to $(h^p,ph)$. In the basis $1,h,\ldots,h^{p-1}$ the finite torsion has size $p^{p-1}$. At $h=p^s$ the first binomial term has valuation $s+1$ and all subsequent terms have larger valuation for odd $p$, $s\ge1$, or for $p=2$, $s\ge2$. Consequently $v_p((1+p^s)^p-1)=s+1$. At $(p,s)=(3,1)$ this is $v_3(63)=2$. Multiplication on $O$ of that rational integer squares it in the determinant and leaves the horizontal order of the element equal to $s+1$. At six the moduli in degrees $0,\ldots,5$ for $(6h,3h^2,2h^3,h^6)$ are $(0,6,3,1,1,1)$, with zero denoting the free coordinate. The integral torsion has order $18$ and the reduced quotient modulo six has order $108$. The interpolation formula for $\Gamma$ was proved on $O$-valued points. Horizontal specializations use the actual polynomial. [B10](../../wiki/pages/10-verified-building-blocks.md#b10-characteristic-free-filtered-root-lemma)

### T03 · a proved one-point estimate and the Mahler test

[derived] [computed] **PASS at the golden target, OPEN for general effective Roth.** At the designated point the homogeneous pencil satisfies

$$
\det\mathcal L_\alpha(x,y)=144(x^2-xy-y^2)
=144(x-y\alpha)(x-y\sigma\alpha).
$$

[derived] For a single $r=x/y$, $y>0$, the normalized first branch $x-y\alpha$ has derivative one in $x$, and the second branch is its real conjugate. The primitive norm numerator $x^2-xy-y^2$ is a nonzero integer. For $|r-\alpha|\le1$ the same determinant gives $|r-\alpha|\ge[(1+\sqrt5)y^2]^{-1}$. Irreducibility of $f_1$ modulo each prime covers $y\not\equiv0$. For $y\equiv0$ at a primitive pair the numerator reduces to $x^2\not\equiv0$. Hence this numerator is a unit at both $2,3$ on every primitive pair. Thus the transport of both local gains to every such pencil is exact, and the content $144$ cancels in this one-point height inequality.

[derived] The one-point norm proof extends to the quadratic field of any irreducible real quadratic $f=a_2T^2+a_1T+a_0$ of coefficient mass $H$. Write its roots as $\theta,\theta'$. The two-prime Frobenius calculation above used the specified golden field. At $|r-\theta|\le1$ one has $|a_2|\,|r-\theta'|\le |a_2|+\sqrt{\operatorname{disc} f}\le2H$. The nonzero integer $y^2 f(r)$ gives $|r-\theta|\ge (2Hy^2)^{-1}$. The released cutoff with $e=2$ gives $\log y>(n+1)\log(2H)$, so this one $x/y$ satisfies the strict released exponent $2+1/(n+1)$. The case $|r-\theta|>1$ is immediate. In degree $e>2$ the corresponding norm has denominator $y^e$ and this argument supplies no degree-independent Roth estimate. [Released one-point formulation](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20)

[derived] [computed] In characteristic $p$ let $w=T^{-1}$, $q=p^a>2$, and $r_m=\sum_{j=0}^m w^{q^j}$. For $f(Y)=Y^q-Y+w$ one has $f'(Y)=-1$, $f(r_m)=w^{q^{m+1}}$, and with $y_m=T^{q^m}$, $y_m^q f(r_m)=1$. The field degree is $q$ because the reciprocal equation $U^q-TU^{q-1}+T=0$ is Eisenstein at $T$. The infinite series root has approximation order $q^{m+1}$ with denominator degree $q^m$. A simple derivative and a unit norm numerator already occur in this counterexample. Also a coefficient automorphism fixing $T$ cannot agree with $T\mapsto T^p$ on $\mathbb F_p(T)$. These two facts identify exactly where the quadratic comparison stops. [T03](../../wiki/pages/11-spec-tests-and-proof-attacks.md#t03-mahler-and-effective-roth)

### T04 and T06 · degree, zeros and the two real embeddings

[derived] **PASS for the ordinary-degree comparison and the stated rank-two metric.** The cubic section has degree one in $t$, degree three in $(u,v)$, and after $t=a^6$ its entries have degree at most six. The top term of the determinant is $N(a)^6$, of total degree twelve. On a rational line $t=t_0+t_1s$ with $t_i\in K=\mathbb Q(\sqrt5)$ and $t_1\ne0$, the horizontal determinant has leading coefficient $N(t_1)$ and degree exactly two. Its geometric root orders therefore sum to two. The finite-difference theorem above prices every smaller coordinate degree in the pointwise congruence problem. For an ordinary Laurent selector one still pays $\sum(p-1)$ in width, at least $\max p$ in support when $F(1)\ne0$, and the B01 denominator at its actual jet order. The fixed-order B01 estimate retains its dependence on jet order. [T04](../../wiki/pages/11-spec-tests-and-proof-attacks.md#t04-width-support-measure-and-scale) · [B01](../../wiki/pages/10-verified-building-blocks.md#b01-pooled-cyclotomic-selector)

[derived] In embedding coordinates $M_z$ is diagonal with operator norm $\max_\tau|\tau z|$, and $\|\lambda z\|_2=|\lambda|\|z\|_2$ for real scalars. For $d=a^6-\Gamma(a)$ each embedding satisfies

$$
|\tau d|\le|\tau a|^6+4|\tau\sigma a|^2+
3\{u^2+v^2+|uv|(|u|+|v|+1)\}.
$$

[derived] Multiplication of the two bounds controls the same $|\det W(a)|$ that is divisible by $144$. For the quintic construction a bound for the removed value at $\tau$ is $(|u+5|+5+|\tau\alpha|(|v|+5))^6$, by the falling-factorial formula. The ordinary integer map $\delta_p(x)=(x-x^p)/p$ has degree $p$ and $\delta_2(-1)=-1$. These archimedean costs remain visible throughout. [T06](../../wiki/pages/11-spec-tests-and-proof-attacks.md#t06-buium-and-the-infinite-places)

[derived] A fixed $2\times2$ rational linear pencil with nonzero determinant polynomial has degree at most two. A real algebraic target of degree greater than two cannot be a root of that determinant. More generally, for $D(a)\in mO$, the determinant of $mxI-yM_{D(a)}$ is $m^2N(x-yD(a)/m)$. Taking the uniform finite divisor into the rational pencil in this way accounts for it completely by content.

[inferred] The rank-two comparison settles the local diagnostics and the real quadratic one-point slice. A higher-degree T03 comparison remains open. For a degree-$e$ polynomial with real root $\theta_1$ the missing arithmetic gain would have to control $|y^ef(x/y)|/(|\operatorname{lc}(f)|\prod_{j\ne1}|x/y-\theta_j|)$ at the single released cutoff. T05 and T07–T10 remain open for this candidate.

## Reproduction

[computed] Run the [standalone SymPy certificate](../checks/front1_astra_check.py) with a Python interpreter containing SymPy, or use the command below. It checks the two scalar blocks, exact circle isolation, the mixed-prime fixtures, the Mahler truncations, all $144$ cubic residue pairs, the six optimal moduli and the nonzero quintic determinant. All comparisons use exact arithmetic.

~~~sh
uv run --offline --no-project --with sympy python -B attacks/checks/front1_astra_check.py
~~~
