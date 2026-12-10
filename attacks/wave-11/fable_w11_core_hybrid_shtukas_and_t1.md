# Wave 11 · Hybrid legs, rank loss, the candidate definition and test T1

**Test T1 is decided: on $E_0:y^2=x^3-2x$ the extremal complex disc radius strictly exceeds the equivariant ceiling. An exact certificate gives $\mu_{\mathbb C}(E_0,O)^4\ge6751/2500=2.7004>5/2$, and a new identity gives $\mu^4\le165/32$, so $-0.929913\le h_{\rm disc}(E_0,O)\le-0.768210$.** The hybrid of adelic germs with Frobenius legs of height at least two is refuted as an engine outside complex multiplication. On a curve without CM its total gain is finite, every self-product, Hecke translate and ordinary Jacobian has gain zero, and the unbounded gain of a two-leg product is the gain of its CM factor. A rank drop that is not an identity of functions is a relation in the Mordell–Weil group. It is forced as soon as the divisibility exceeds the canonical height of the sum by an explicit constant, and this threshold is sharp. Research pin `5622106ffc8353fa3b913cbc638afef71ab566a8`; the cited context files are unchanged at `c5e8720`. [Verifier](../checks/fable_w11_core_hybrid_shtukas_check.py#L1-L1144) · [Wave 10 report](../wave-10/fable_meet_the_integers_core_definition.md#L1-L337) · [Test C after rank loss](../wave-10/astra_w10_testc_rankloss.md#L1-L116)

Evidence tags. **PROVED**: a complete argument is given here, with classical inputs marked [recalled]. **COMPUTED**: checked by the verifier, unless marked *exploration*. **REFUTED** and **OPEN** are as stated. Only definitions, proofs, exact counterexamples and computations are used.

| Problem | Verdict |
|---|---|
| 1a. Unbounded gain at ordinary primes from self-products, Hecke translates, Jacobians | **REFUTED**: the gain is zero (PROVED) |
| 1a. Unbounded gain from a second leg with CM | **PROVED** and **COMPUTED**: $\tfrac12\log X+O(1)$, equal to the gain of the CM factor and independent of $a_p$ |
| 1a. Gain at `5A` or `5B` primes of the $41959^2$ quintic | **REFUTED**: the gain is zero at every unramified prime (PROVED) |
| 1b. Sparsity and nonabelian obstruction | **PROVED**: a global Frobenius on a leg is a global endomorphism; densities $0$, $1/60$, $1$ |
| 2. Inequality forcing a new rank drop | **PROVED**: $\sum_pk_p\log p>\hat h(S)+c_E$, sharp with exponent one |
| 2. Positive margin on a surviving determinant | **REFUTED**: the defect lies in $[-2.222,-0.174]$ (COMPUTED) |
| 3. One candidate definition with three predictions | Definition 3.1; its structure and the CM identity are **PROVED**; the exponent `160` is **OPEN** |
| 4. T1: $\mu_{\mathbb C}>(5/2)^{1/4}$ | **PROVED** by certificate; the ceiling $165/32$ is **PROVED** |

## Notation

$E_0:y^2=x^3-2x$ has $c_4=96$, $\Delta=512$, $g_2=8$, $g_3=0$ and CM by $\mathbb Z[i]$. $E_0(\mathbb Q)=\mathbb ZP\oplus(\mathbb Z/2)T$ with $P=(-1,1)$ and $T=(0,0)$ [recalled]. `11a1` is $y^2+y=x^3-x^2-10x-20$. $h_{\rm Fal}$ is the stable Faltings height in the normalization of Wave 10: $h_{\rm Fal}(E_0)=-\tfrac12\log\mathcal A-\tfrac34\log2=-1.310533$, where $\mathcal A=\Gamma(\tfrac14)^4/(8\sqrt2\pi)=4.861491$ is the area of the period lattice of $dx/2y$. For a one-dimensional formal group of height $h$ over an unramified base the gain is $\gamma(p,h)\log p$ with $\gamma(p,h)=\frac1{p-1}-\frac1{p^h-1}$, the excess of the radius of injectivity of its logarithm over that of the torus. Thus $\gamma(p,2)=p/(p^2-1)$ and $\gamma(p,\infty)=1/(p-1)$. [Wave 10 R2](../wave-10/fable_meet_the_integers_core_definition.md#L103-L121) · [Wave 10 R5](../wave-10/fable_meet_the_integers_core_definition.md#L157-L207)

## 1. Legs of height at least two

Wave 10 proved that a gain needs height two (R2), that the supersingular gain of `11a1` to 1200 is $0.7798$ (R3), and that the ring of integers of the quintic has a Frobenius lift only at split primes (R4.2). This section tests the multi-leg constructions of the brief against those two walls.

**Definition 1.0.** A *leg* of a smooth proper variety over $\mathbb Q$ at a prime $p$ of good reduction is a one-dimensional formal group attached to it over $\mathbb Z_p$: the formal group of an elliptic curve, a one-dimensional quotient of the formal group of an abelian variety, or the formal Brauer group of a surface. Its *gain* is $\gamma(p,h)\log p$, $h$ its height. The gain depends only on the height: modulo $p$ the series $[p](T)$ is a unit multiple of $T^{p^h}$ plus higher terms, or zero, and over an unramified base every earlier coefficient is divisible by $p$. So every nonzero point of order $p$ has valuation $1/(p^h-1)$, and there is none when $h=\infty$.

**Theorem 1.1 (ordinary rigidity, PROVED).** If an abelian scheme $A/\mathbb Z_p$ has ordinary reduction, then $\hat A\simeq\hat{\mathbb G}_m^{\,g}$ over $W(\bar{\mathbb F}_p)$, and every leg of $A$ has height one and gain zero. This covers $E^n$, every abelian variety isogenous to it, every Hecke translate of $E$, and every Jacobian at a prime where it is ordinary. The formal Brauer group of a product of two ordinary elliptic curves also has height one.

*Proof.* In the connected–étale sequence of $A[p^\infty]$ the connected part is dual to an étale group, hence of multiplicative type, hence isomorphic to $\mu_{p^\infty}^g$ over the strictly henselian ring $W(\bar{\mathbb F}_p)$. A one-dimensional quotient of $\hat{\mathbb G}_m^{\,g}$ is $\hat{\mathbb G}_m$. Isogenies preserve Newton polygons. For two ordinary curves with unit roots $\alpha,\alpha'$ the only Frobenius eigenvalue of slope below one on $H^1\otimes H^1$ is $\alpha\alpha'$, so the formal Brauer group has height one. $\square$

COMPUTED on `11a1` at every ordinary prime $3\le p<1200$: the Newton slopes of $H^1(E)$, $\operatorname{Sym}^2H^1(E)$ and $H^1(E)^{\otimes2}$ are $(0,1)$, $(0,1,2)$, $(0,1,1,2)$, equal to the Hodge slopes. The Jacobian of `277.a.277.1` has slopes $(0,0,1,1)$ at $3,5,7,11,13$. [Newton polygons](../checks/fable_w11_core_hybrid_shtukas_check.py#L507-L529) · [Genus two](../checks/fable_w11_core_hybrid_shtukas_check.py#L853-L889)

**Theorem 1.2 (borrowed gain and unit-twist invisibility, PROVED and COMPUTED).** Let $E/\mathbb Q$ be an elliptic curve without CM and $E'/\mathbb Q$ a curve with CM by an order of $K$. Let $p\ge5$ be a prime of good reduction for both, inert in $K$, at which $E$ is ordinary. Then the formal Brauer group of $E\times E'$ has height two. Its isocrystal is $U_E\otimes H^1(E')$, with $U_E$ the unit-root part of $H^1(E)$, and Frobenius on it has characteristic polynomial $T^2+\alpha^2p$, $\alpha$ the unit root. Its gain is $\gamma(p,2)\log p$ for every value of $a_p(E)$ prime to $p$. Hence

$$G_{E\times E'}(X):=\sum_{p\le X,\ p\ \mathrm{inert},\ p\nmid a_p(E)}\frac{p\log p}{p^2-1}=\tfrac12\log X+O(1),$$

and $G_{E\times E'}$ is the supersingular gain of $E'$ alone with the terms at the bad primes of $E$ and at the common supersingular primes removed. The Brauer legs at the remaining primes, where both curves are supersingular or the roles are exchanged, contribute at most $\tfrac43G_E<\infty$.

*Proof.* The part of $H^2_{\rm crys}$ of slope below one is the isocrystal of the formal Brauer group (Artin–Mazur [recalled]). On $H^1(E)\otimes H^1(E')$ the Frobenius eigenvalues are $\alpha\beta$ and $(p/\alpha)\beta$ with $\beta^2=-p$, so the slopes are $(\tfrac12,\tfrac12,\tfrac32,\tfrac32)$ and the characteristic polynomial is $T^4+p(a_p^2-2p)T^2+p^4$. The part of slope $\tfrac12$ has rank two, so the height is two. By Definition 1.0 the gain depends only on the height, which the unit $\alpha$ does not change. With the roles exchanged the height is again two. With both curves supersingular all slopes are one and the height is infinite, with gain $\log p/(p-1)\le\tfrac43\gamma(p,2)\log p$. The asymptotic is Mertens' theorem for the inert primes together with Theorem 1.4. $\square$

COMPUTED for `11a1` $\times E_0$. Among the 194 good primes $3\le p<1200$ the Brauer leg has height one at 92, height two at 100 (97 with `11a1` ordinary and $p\equiv3\bmod4$, and 3 with the roles exchanged) and infinite height at $19$ and $199$. At $p\equiv3\bmod4$, $p<200$, the Newton polygon is the same for every integer trace $a$ with $p\nmid a$ and $|a|<2\sqrt p$.

| $X$ | 1250 | 2500 | 5000 | 10000 | 20000 |
|---|---:|---:|---:|---:|---:|
| $G_{11a1\times E_0}(X)$ | 2.6422 | 2.9916 | 3.3300 | 3.6723 | 4.0150 |
| $G-\tfrac12\log X$ | $-0.9233$ | $-0.9204$ | $-0.9286$ | $-0.9329$ | $-0.9367$ |

The own gain of $E_0$ to 20000 is $4.4377$. The difference $0.4227$ is the term $0.2198$ at $11$ plus $0.2029$ at the common supersingular primes. The primes with the roles exchanged add $0.8099-0.4621-0.2029=0.1449$ up to 20000. [Census and table](../checks/fable_w11_core_hybrid_shtukas_check.py#L507-L553)

**Theorem 1.3 (a global Frobenius on a leg is an endomorphism, PROVED and COMPUTED).** Let $E/\mathbb Q$ have good reduction at $p\ge5$. The following are equivalent: (i) $\hat E$ has height two at $p$; (ii) $a_p=0$; (iii) the division polynomial $\psi_p$ is a nonzero constant modulo $p$; (iv) the endomorphism $[-p]$ reduces to the $p^2$-power Frobenius. In case (iv), $[-p]^*$ is a ring endomorphism of the $p$-adically completed coordinate ring of $E\setminus O$ that lifts $f\mapsto f^{p^2}$ and comes from a global endomorphism. If $E$ has no CM and $p$ is ordinary, no endomorphism of $E$ reduces to a power of Frobenius.

*Proof.* (i) and (ii) are equivalent by the Hasse bound. If $a_p=0$, the Frobenius $\pi$ of the reduction satisfies $\pi^2=[-p]$, which is (iv). Then $[p]$ is purely inseparable, the reduction has no point of order $p$, and $\psi_p$ has no root, which is (iii); and (iii) implies supersingular reduction. The closure of $E[p]$ meets the special fibre only in $O$, so $[-p]^*$ acts on the completed coordinate ring. If $\operatorname{End}(E)=\mathbb Z$, an endomorphism reducing to a power of Frobenius is $[\pm p^j]$ and purely inseparable, but $[p]$ has separable degree $p$ at an ordinary prime. $\square$

COMPUTED with division polynomials. On `11a1`, $\psi_p\bmod p$ is a polynomial in $x^p$ of degree $p(p-1)/2$ at $p=5,7,13,17$, and a nonzero constant with $x\circ[p]\equiv x^{p^2}$ at $p=19$. On $E_0$ the same dichotomy separates $5,13$ from $3,7$. [Division polynomials](../checks/fable_w11_core_hybrid_shtukas_check.py#L555-L573)

**Theorem 1.4 (sparsity, PROVED from the [recalled] bound of Elkies, COMPUTED).** For $E/\mathbb Q$ without CM the legs of height at least two occur exactly at the supersingular primes. Their number below $X$ is $O(X^{3/4})$ (Elkies [recalled]), so the total gain $G_E=\sum_{p\ \mathrm{supersingular}}\gamma(p,2)\log p$ is finite by partial summation. On `11a1` there are 24 supersingular primes below 20000,

$$2,19,29,199,569,809,1289,1439,2539,3319,3559,3919,5519,9419,9539,9929,11279,11549,13229,14489,17239,18149,18959,19319,$$

with $G(1200)=0.77978$ and $G(20000)=0.80990$. A count of the shape $c\sqrt X/\log X$ with $c=1.68$ fitted at 20000 extrapolates to $G(\infty)\approx0.822$; this last value is heuristic. [Supersingular primes and gain](../checks/fable_w11_core_hybrid_shtukas_check.py#L458-L496)

**Theorem 1.5 (central classes, PROVED and COMPUTED).** Let $L/\mathbb Q$ be Galois with group $G$ and let $p$ be unramified in $L$.

1. The completion $\mathcal O_L\otimes\mathbb Z_p$ has exactly one ring endomorphism $\varphi$ lifting the $p$-power map of $\mathcal O_L/p$.
2. $\varphi$ preserves $\mathcal O_L$ if and only if the Frobenius class of $p$ is a single central element of $G$. Equivalently, $\mathcal O_L$, or its localization at $p$, has a ring endomorphism $\sigma$ with $\sigma(x)\equiv x^p\bmod p$ exactly then. The density of such primes is $|Z(G)|/|G|$.
3. If $K$ is a number field without nontrivial automorphism and $p$ is unramified in $K$, then $\mathcal O_K$ has such an endomorphism if and only if $p$ splits completely.
4. Adjoining roots of unity does not help: a central class of a compositum maps to a central class of $G$.

*Proof.* (1) $\mathcal O_L\otimes\mathbb Z_p$ is a product of rings of Witt vectors of finite fields. A lift of Frobenius fixes the idempotents, which are determined modulo $p$, and each factor has a unique lift. (2) A ring endomorphism of $\mathcal O_L$ or of its localization is injective, since a nonzero prime ideal contains a prime number, and so it is an element of $G$. It lifts Frobenius exactly when it equals $\operatorname{Frob}_{\mathfrak P}$ for every $\mathfrak P\mid p$. These elements form a conjugacy class, and they coincide exactly when the class is central. Conversely a central Frobenius satisfies $\sigma(x)-x^p\in\bigcap_{\mathfrak P\mid p}\mathfrak P=p\mathcal O_L$. (3) The only endomorphism is the identity, and $x^p\equiv x$ on $\mathcal O_K/p$ means that every residue field is $\mathbb F_p$. (4) The restriction to $L$ is surjective on Galois groups. $\square$

COMPUTED. For $x^5-x^4-18x^3-15x^2+13x+3$ of discriminant $41959^2$ a lift exists at 35 of the 2262 primes below 20000, first at $101,137,1061$; the expected density is $1/60$. The field has no nontrivial automorphism, since the quintic has exactly one root modulo $17$. For the cyclic quintic $x^5+x^4-4x^3-3x^2+3x+1$ of discriminant $11^4$, Frobenius at $p\equiv\pm2^k\bmod11$ is the $k$-th iterate of the automorphism $\theta\mapsto\theta^2-2$, at all 302 primes $p\ne11$ below 2000. [Frobenius lifts](../checks/fable_w11_core_hybrid_shtukas_check.py#L575-L597)

**Corollary 1.6 (the two walls are one, PROVED).**

1. Locally a Frobenius always exists: on $\mathcal O_K\otimes\mathbb Z_p$ at an unramified prime by Theorem 1.5(1), and on the Dieudonné module of every leg.
2. It is induced by an endomorphism of the global object exactly when $a_p=0$ in Theorem 1.3 and when the class is central in Theorem 1.5. This happens at density $0$ for a curve without CM, at density $1/60$ for the quintic, and at every good prime for an abelian field or, over its CM field, for a CM curve (Deuring [recalled]).
3. What separates ordinary primes with different $a_p$, or `5A` from `5B`, has slope zero. It is the Frobenius eigenvalue of the unit-root crystal, respectively the Frobenius permutation of the five factors of $\mathcal O_K\otimes W(\bar{\mathbb F}_p)\simeq W(\bar{\mathbb F}_p)^5$ up to conjugacy in $A_5$, with its orientation. An Artin motive has no leg and gain zero at every unramified prime. No gain sees these data.

The all-primes form of (2) for finite étale algebras is the theorem that an integral $\Lambda$-structure forces an abelian field (Borger and de Smit [recalled]). The classical global carrier of $a_p$ at every good prime is the Hecke correspondence $T_p$ on $X_0(11)$, which lifts $F+V$ and not $F$ (Eichler–Shimura [recalled]); Wave 10 R3 showed that it detects the trace and gives no gain. [Wave 10 R3 and R4](../wave-10/fable_meet_the_integers_core_definition.md#L123-L155)

**Comparison of the four toolkits.**

- *Prismatic and δ-rings.* On a $p$-torsion-free ring a δ-structure is a Frobenius lift. On a $p$-adic completion it exists by Theorem 1.5(1); it descends to the global ring only in the cases of Corollary 1.6(2). The prismatic F-crystal of a leg has the Newton polygon of Theorems 1.1 and 1.2.
- *Fargues–Fontaine curve.* Up to the sign convention an ordinary leg is $\mathcal O\oplus\mathcal O(1)$ and a supersingular one is $\mathcal O(\tfrac12)$. Several legs are modifications at several points of one curve at one prime. Slopes add under tensor product, and a twist by a line bundle of degree zero is invisible, which is Theorem 1.2. Legs at different primes lie on different curves.
- *Analytic rings.* Rings of Clausen–Scholze type supply the archimedean and solid completions of $\mathbb Z$. They carry no Frobenius. Section 3 locates the archive's disc on their dual side.
- *Adelic germs.* The literal `IsDisc` radius is one at every prime of good reduction whatever the height of the leg (Wave 10 R5a). The gain appears only in the logarithmic coordinate.

**Verdict.** 1a is refuted as an engine. 1b holds in the sharp form of Corollary 1.6: a positive density of legs with a global Frobenius forces CM or an abelian group. OPEN: for the totally real quintic, a global object that carries the oriented class at all unramified primes and satisfies a product formula.

## 2. Rank loss beyond endomorphisms

**Definition 2.0 (identities and new rank drops).** Let $Z$ be a variety over $\mathbb Q$, $f_1,\dots,f_N$ rational functions on $Z$, and $y_1,\dots,y_N$ points at which they are regular. If the $f_j$ are linearly dependent on $Z$, the matrix $[f_j(y_i)]$ is singular for every choice of the points: the rank drop is an *identity* and says nothing about the $y_i$. This is the Wave 10 witness, where $Z$ is the graph of $[1+i]$ in $E_0\times E_0$ and $2-x^2+2ixx_Q=0$ on $Z$. If the $f_j$ are linearly independent on $Z$, then $\det[f_j(y_i)]$ is a nonzero function on $Z^N$, and its vanishing is a condition on the points: the rank drop is *new*. [The $[1+i]$ witness](../wave-10/astra_w10_testc_rankloss.md#L48-L66)

**Theorem 2.1 (Abel, Frobenius–Stickelberger [recalled], COMPUTED).** Let $P_1,\dots,P_N$ be distinct points of $E\setminus O$ with elliptic logarithms $z_i$, let $S=\sum_iP_i$, and let $V=[f_j(P_i)]$ for the monic monomial basis $1,x,y,x^2,xy,\dots$ of $L(N\cdot O)$. Then

$$|\det V|=\frac{|\sigma(z_1+\dots+z_N)|\prod_{i<j}|\sigma(z_i-z_j)|}{\prod_i|\sigma(z_i)|^N},$$

with constant one, and $\det V=0$ if and only if $S=O$. The $f_j$ are a basis, so every rank drop of $V$ is new, and it is a relation in the group. The identity is checked for $N=2,3,4,5$ on $E_0$ to relative error $1.6\cdot10^{-30}$. [Complex identity](../checks/fable_w11_core_hybrid_shtukas_check.py#L714-L745)

**Theorem 2.2 (exact valuations, PROVED and COMPUTED).** Write $x(Q)=a_Q/d_Q^2$ in lowest terms and $D=\prod_id_{P_i}^N\det V\in\mathbb Z$. At every prime $p$ where the Weierstrass model has good reduction, if $S\ne O$,

$$\operatorname{ord}_p(D)=\operatorname{ord}_p(d_S)+\sum_{i<j}\operatorname{ord}_p(d_{P_i-P_j}).$$

*Proof.* On the abelian scheme $E^N/\mathbb Z_p$ the function $\det V$ has divisor $\{\sum P_i=O\}+\sum_{i<j}\{P_i=P_j\}-N\sum_i\operatorname{pr}_i^*O$. On the generic fibre this is Theorem 2.1. No multiple of the special fibre occurs, because the monic basis reduces to the monic basis of the reduced curve and stays linearly independent. The three kinds of components are the pullbacks of the zero section under the sum, the differences and the projections, and the intersection number of a section $Q$ with the zero section at $p$ is $\operatorname{ord}_p(d_Q)$. $\square$

On $E_0$ the odd part of $D$ equals the odd part of $d_S\prod_{i<j}d_{P_i-P_j}$ for all 56 triples and 70 quadruples from $P,2P,3P,4P,5P,P+T,2P+T,3P+T$. [Valuations](../checks/fable_w11_core_hybrid_shtukas_check.py#L747-L766)

**Theorem 2.3 (the forcing inequality, PROVED from the [recalled] constant of Silverman).** Let $c_E$ satisfy $\tfrac12h(x(Q))\le\hat h(Q)+c_E$ on $E(\mathbb Q)$; one may take $c_E=\tfrac18h(j)+\tfrac1{12}\log|\Delta|+0.973$, which is $2.4247$ on $E_0$. Let $S=\sum_in_iP_i$ and suppose $p^{k_p}\mid d_S$, that is $S\equiv O\bmod p^{k_p}$, for the primes $p$ of a set $T$. If

$$\sum_{p\in T}k_p\log p>\hat h(S)+c_E,\qquad\text{in particular if}\qquad\sum_{p\in T}k_p\log p>\Bigl(\sum_i|n_i|\,\hat h(P_i)^{1/2}\Bigr)^2+c_E,$$

then $S=O$. The exponent one of $\hat h(S)$ is sharp: for $S\ne O$, $\sum_{p\ \mathrm{good}}\operatorname{ord}_p(d_S)\log p=\hat h(S)-\lambda_\infty(S)-\sum_{p\ \mathrm{bad}}\lambda_p(S)$, and the local heights on the right are bounded on points that stay away from $O$ at those places.

*Proof.* If $S\ne O$ then $\prod_Tp^{k_p}$ divides $d_S$ and $\log d_S\le\tfrac12h(x(S))\le\hat h(S)+c_E$. The second form holds because $\hat h^{1/2}$ is a norm. The identity is the decomposition into Néron local heights, with $\lambda_p(S)=\operatorname{ord}_p(d_S)\log p$ at good primes. $\square$

COMPUTED on $E_0$: $\hat h(P)=0.304352$, and $\log d_{nP}-n^2\hat h(P)\in[-2.2221,-0.1742]$ for $1\le n\le12$. A nonzero determinant spends its height budget up to a bounded constant and never has a positive margin. Globally this is the identity $\hat h(\sum_iP_i)+\sum_{i<j}\hat h(P_i-P_j)=N\sum_i\hat h(P_i)$ read through Theorem 2.2. It agrees with the sharp margin zero that Wave 10 Test C proved for every surviving determinant line. [Budget](../checks/fable_w11_core_hybrid_shtukas_check.py#L768-L796)

**Example 2.4 (a new rank drop in the Wave 10 data, PROVED and COMPUTED).** Among the four evaluation points of Test C, $A_2=(2,2)=P+T$, $A_3=(9/4,-21/8)=2P$ and $A_4=(338,-6214)=-(3P+T)$ are collinear. Clearing the second row by $8$,

$$\det\begin{pmatrix}1&2&2\\8&18&-21\\1&338&-6214\end{pmatrix}=0,\qquad\sum_{\pi\in S_3}\prod_i|a_{i\pi(i)}|=223860<4849845=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19.$$

At each of the seven primes the three reductions add to the origin in $E_0(\mathbb F_p)$, computed with the group law of the prime field, so they are collinear there and the prime divides the determinant. The strict margin is $\log(4849845/223860)=3.0757$ and the rank is exactly two. The functions $1,x,y$ are linearly independent on $E_0$, so by Definition 2.0 the drop is new. It is the relation $(P+T)+2P=3P+T$. Changing the sign of the last $y$ restores rank three, with the valuations of Theorem 2.2. [Collinear triple](../checks/fable_w11_core_hybrid_shtukas_check.py#L798-L813)

**Theorem 2.5 (relation lattices and the cost of carrying, PROVED and COMPUTED).** Let $\Gamma\subset E(\mathbb Q)$ be free of rank $r$, let $R$ be the Gram determinant of $\hat h$ on $\Gamma$, let $T$ be a set of good primes, $\Gamma_T$ the kernel of reduction modulo all $p\in T$, and $m_T=[\Gamma:\Gamma_T]$. Then

$$\sum_{p\in T}\log p-c_E\ \le\ \min_{0\ne S\in\Gamma_T}\hat h(S)\ \le\ \gamma_r\,(m_T^2R)^{1/r},$$

with $\gamma_r$ the Hermite constant. In rank one the right side is $m_T^2\hat h(P)$.

*Proof.* The left inequality is Theorem 2.3 with $k_p=1$. The right one is Minkowski's theorem for $\Gamma_T$, whose Gram determinant is $m_T^2R$. $\square$

In the currency of `IndexLe`, which charges $2\delta$ for an index $e^\delta$ in the squared convention, the divisibility bought is at most $c_E+\gamma_rR^{1/r}e^{2\delta/r}$, and the carried point pays that much height. On $E_0$:

| $T$ | $m_T$ | divisibility $\sum_T\log p$ | charge $2\log m_T$ | height $m_T^2\hat h(P)$ |
|---|---:|---:|---:|---:|
| $\{3\}$ | 4 | 1.0986 | 2.7726 | 4.8696 |
| $\{3,5\}$ | 20 | 2.7081 | 5.9915 | 121.74 |
| $\{3,5,7\}$ | 20 | 4.6540 | 5.9915 | 121.74 |
| $\{3,5,7,11\}$ | 60 | 7.0519 | 8.1887 | 1095.67 |

For $A_1=P$ and $A_2,A_3,A_4$ as above, the vectors $n\in[-2,2]^4\setminus0$ with $\sum n_iA_i\equiv O$ number 156 after the prime $3$ and 24 after the primes $3,5$. These 24 are the true relations $n_1+n_2+2n_3-3n_4=0$, $n_2\equiv n_4\bmod2$. The odd primes up to 79 give $\sum\log p=69.553>62.078=14^2\hat h(P)+c_E$, which proves each of them by Theorem 2.3 from local data. [Relation lattice](../checks/fable_w11_core_hybrid_shtukas_check.py#L815-L836) · [Carrying](../checks/fable_w11_core_hybrid_shtukas_check.py#L891-L903) · [Compact `IndexLe`](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L521-L549)

**Torsion and genus two (COMPUTED, with one hand computation).** On `11a1` the point $Q=(5,5)$ has order five, and $Q,2Q,3Q,4Q$ lie on $x^2-21x+80=0$, so their $4\times4$ matrix has rank three. Reduction at the 34 good primes up to 150 gives $\sum\log p=129.25>114.94=25(\tfrac12\log5+c^+)+c_E$, with $c^+=\tfrac1{12}h(j)+\tfrac1{12}\log|\Delta|+1.07$ the opposite constant of Silverman. This proves $5Q=O$ from local data. On `277.a.277.1`, $y^2+(x^3+x^2+x+1)y=-x^2-x$, the orders of $J(\mathbb F_p)$ at $3,5,7,11,13$ are $15,30,45,150,135$, so the torsion of $J(\mathbb Q)$ has order dividing 15. By hand, with $W=[(-1,0)-\infty_-]$, the divisors of $x+1$, $y$ and $x$ give $[\infty_+-\infty_-]=2W$, $[(0,0)-\infty_-]=-3W$ and $[(0,-1)-\infty_-]=5W$. Hence $3W\ne0\ne5W$, and $W$ has order exactly 15 if it is torsion; rank zero is [recalled]. The relation lattice of the four classes then has index 15 in $\mathbb Z^4$, at height zero. [Torsion](../checks/fable_w11_core_hybrid_shtukas_check.py#L838-L851) · [Genus two](../checks/fable_w11_core_hybrid_shtukas_check.py#L853-L889)

**Exponent gaps.** Let $e_{\rm full}(S)=\sum_{p\ \mathrm{odd}}\operatorname{ord}_p(d_S)\log p\,/\,\hat h(S)$, and let $e_{\rm rad}(S)$ be the same sum without multiplicity.

| Statement | Inequality | Exponent of $\hat h(S)$ |
|---|---|---|
| Zero test, Theorem 2.3 | $\sum k_p\log p>\hat h(S)+c_E$ forces $S=O$ | $1$, with multiplicity, sharp |
| `SharpMordell` at $(\gamma,n)=(1,2)$ [inferred reading] | $\hat h(S)\le(1+\varepsilon)\log\operatorname{rad}(N_Ed_S)+C$ | $1/(1+\varepsilon)$, without multiplicity |
| Determinant method on a plane curve of degree $d$ [recalled] | $N(B)\ll B^{2/d+\varepsilon}$ | $2/d$ |
| `OffCosetsWith` | a coset of an infinite subgroup, or a height bound | $0$ off cosets |
| `IndexLe` with Theorem 2.5 | divisibility at most $c_E+\gamma_rR^{1/r}e^{2\delta/r}$ | $2/r$ in the index |

COMPUTED on $nP$: $e_{\rm full}=0.9364,0.9633,0.9782,0.9926,0.9932$ at $n=3,5,7,9,11$. $e_{\rm rad}$ agrees except at $n=5$, where it is $0.7518$ because $d_{5P}=5^2\cdot61$. This is an elliptic Wieferich event: $5$ has rank of apparition $5$ and enters with multiplicity two. The truncation defect $\log d-\log\operatorname{rad}d$ on odd parts is $\log5$ at $n=5,10$, $\log3$ at $n=12$ and zero otherwise, and $\operatorname{ord}_p(d_{nP})=\operatorname{ord}_p(d_{rP})+\operatorname{ord}_p(n/r)$ holds for every odd $p$ of rank of apparition $r$ and every $n\le12$. Three conclusions follow.

1. The zero test counts multiplicity and the archive's inequality does not. Together they bound the truncation defect: $\log d_S-\log\operatorname{rad}d_S\le\tfrac{\varepsilon}{1+\varepsilon}\hat h(S)+O(1)$. In particular a $\kappa$-powerful $d_S$ with $\kappa>1+\varepsilon$ would force bounded height. A determinant sees only $\log d_S$.
2. The rank-loss locus of Theorem 2.1 is a subgroup of $E^N$, so the first alternative of `OffCosetsWith` holds on all of it and the height bound says nothing there. Collinear triples of arbitrary height exist.
3. Carrying is neutral for the margin: the carried point pays in height what it gains in divisibility.

[SharpMordell](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L626) · [OffCosetsWith](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L299-L309) · [Truncation](../checks/fable_w11_core_hybrid_shtukas_check.py#L781-L796)

**Verdict.** The inequality is $\sum k_p\log p>\hat h(S)+c_E$. The Non-Triviality Barrier holds for function identities such as the graph of $[1+i]$ and does not hold for complete linear systems. OPEN: a source of local congruences $S\equiv O$ whose total exceeds $\hat h(S)+c_E$ and which does not presuppose the relation. Group orders and torsion give congruences only at the height cost of Theorem 2.5.

## 3. The candidate definition

**Definition 3.1 (gauged germ with legs).** Fix a number field $F$ and $g\ge1$.

1. *Germ.* An $F$-subalgebra $A\subset F(\!(X)\!)$ with `IsPointedCurve g A`. An isomorphism of germs is a substitution $X\mapsto cX(1+a_1X+\dots)$ with $c\in F^\times$. A base change replaces $F$ by a finite extension.
2. *Gauge.* For each place $v$ of each finite extension $E/F$, the coefficientwise unit ball $\mathfrak B_v=\{\sum c_nX^n:\ |c_n|_v\le1\ \text{for all}\ n\}\subset E(\!(X)\!)$.
3. *Discs.* A disc at $v$ is a pair $(\iota,\mu)$ with `IsDisc g v ι μ`. For the germ of a curve, $\iota$ is a substitution $X\mapsto\mu X(1+\dots)$, and the condition is that the $E$-span of $\iota(A)$ meets $\mathfrak B_v$ in a monic element of each order $-k$, $2g\le k\le4g$. The *disc height* $h_{\rm disc}(A)$ is the infimum of $-[E:F]^{-1}\sum_vn_v\log|\mu_v|_v$ over fields $E$ and families of discs, as in `HeightLe`.
4. *Forms.* For $m\ge1$ an $m$-form is a power series in the $A$-span of $m$-fold products of derivatives, as in `IsPluriform`. It is integral at a finite $v$ if every valuation ring of $F(\!(X)\!)$ above $v$ bounds it by the $m$-th power of a logarithmic derivative (`IsIntegralForm`). It has unit mass at an infinite $v$ if $\int|\eta|^{2/m}\le1$ (`HasUnitMass`). The *forms height* $h_{{\rm form},m}(A)$ is the supremum of $\sum_vn_v\log|\eta_v(0)|_v$, as in `FormsLe`.
5. *Legs.* At a finite place of good reduction with residue characteristic $p$, the leg is the $p$-divisible group of the Jacobian of the smooth model, or equivalently its Dieudonné module with its semilinear Frobenius. Its invariants are the Newton slopes and, for $g=1$, the height $h_v$ and the gain $\gamma(p,h_v)\log p$. A *global Frobenius* at $v$ is an endomorphism of the germ over $F$ whose reduction is a power of Frobenius.
6. *Nodes.* At a place of semistable bad reduction, the thicknesses $m_q$ of the nodes of a model and $s=\sum_q1/m_q$. A base change of ramification index $e$ multiplies every thickness by $e$.

[Archive definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L105)

**Proposition 3.2 (what the definitions force).** For germs of curves:

1. *Gauge invariance* (PROVED). $h_{\rm disc}$ and $h_{{\rm form},m}$ are invariant under isomorphism. A substitution with leading coefficient $c$ multiplies every radius by $|c|_v$ and every $\eta_v(0)$ by $|c|_v^m$, and $\sum_vn_v\log|c|_v=0$. Both heights depend only on the pointed curve.
2. *Finite places* (PROVED). $\mathfrak B_v$ is a ring by the Gauss lemma. Products of witnesses are witnesses, so the window gives a witness of every order from $2g$ on. For $g=1$, $\mu^4c_4$ and $\mu^{12}\Delta$ are integral (Wave 10 R5a, kernel-checked in Module #77), so the normalized radius is one at a prime of good reduction, whatever the leg.
3. *Infinite places* (PROVED). $\mathfrak B_v$ is convex and not multiplicative: $(1+X)^n$ has a coefficient $\binom n{n/2}$, of growth rate two. Radii are bounded, $|\mu|_v^4|c_4|_v\le495$ for $g=1$ (Theorem 4.2), and no witness propagates.
4. *Three heights* (PROVED). On $E_0$, $h_{\rm disc}\in[-0.929913,-0.768210]$, while $h_{{\rm form},m}/m=-\tfrac12\log\mathcal A-\tfrac54\log2=-1.657107$ for $4\mid m$ (Astra, kernel-checked) and $h_{\rm Fal}=-1.310533$. Discs, forms and the stable lattice are three different functionals.
5. *Legs* (PROVED). A global Frobenius exists only as in Corollary 1.6, and the total gain is finite without CM (Theorem 1.4).
6. *Nodes* (PROVED in Wave 10 R6, kernel-checked in Module #77). The literal `rho` is $\min_{e\ge1}\{(2g-2)(1-1/e)+3s/e^2\}$, attained at $e=\max(1,3s/(g-1))$.

[Ball and window](../checks/fable_w11_core_hybrid_shtukas_check.py#L942-L967) · [Envelope](../checks/fable_w11_core_hybrid_shtukas_check.py#L968-L979) · [Kernel-checked heights and forms](../wave-10/astra_w10_fable_isdisc_t3_reconciliation.md#L1-L40)

**Why the fingerprints arise.**

- *Window $[2g,4g]$.* The orders $2g,\dots,4g-1$ are the minimal generators of the semigroup of pole orders present on every pointed curve of genus $g$ (Wave 10 R6), and $4g=2g+2g$ is the first product. At a finite place the product is automatic by Proposition 3.2(2). At an infinite place it is an independent condition, and the window is the shortest test of one product. It binds: the witness of order four lowers the ceiling from $529$ to $495$ (Theorem 4.2). *Exploration*: with fourteen free coefficients the largest $\mu^4$ found on $E_0$ is $2.922,2.708,2.592,2.517,2.427,2.319$ for windows ending at $3,4,5,6,8,12$. The hypothesis that the infinite radius is stable beyond $4g$ is REFUTED numerically.
- *The gauge.* Under the residue pairing $\langle f,g\rangle=\operatorname{Res}(fg\,dX)$ the ball $\mathfrak B_\infty$ of Laurent tails is the unit ball of the dual of the Wiener algebra $\ell^1$ of the disc (PROVED, elementary). A witness is a functional of norm at most one on an $\ell^1$ ring. It lies on the side of measures, which is why witnesses do not multiply.
- *`HasUnitMass`.* For an $m$-fold differential, $|\eta|^{2/m}$ is a density, so $\int|\eta|^{2/m}$ is the one size that needs no metric (PROVED, by the change of variables formula). On $E_0$ it is the area: unit mass means $|c|^{2/m}\mathcal A\le1$ (kernel-checked in Module #77).
- *`IsIntegralForm`.* The finite condition compares $\eta$ with $m$-th powers of logarithmic derivatives. On $E_0$ this lattice is finer than the stable Néron lattice by $\tfrac12\log2$ per unit of weight when $4\mid m$ (Astra's $\lceil5m/4\rceil$ against $\tfrac34m$).
- *BMY.* $\kappa$ is `detDegree` of the quadratic differentials minus that of the differentials, which is $\omega^2$ by Mumford's $\lambda_2=13\lambda_1-\delta$ and Noether's $12\lambda_1=\omega^2+\delta$ (PROVED), measured with the masses for $m=1,2$. `rho` is item 6 of Proposition 3.2, with $s=\sum1/m_q$; reading $e$ as a ramification index is [inferred]. [BMY](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L288)
- *$((r+3)!)^{160}$* (OPEN). $(r+3)!$ is the order of the symmetric group on the $r$ conjugates and $0,1,\infty$ [inferred]. The exponent $160$ is not derived here; the archive's Ridout constant has $16000=100\cdot160$. For $r=n=1$ the exponent $24^{160}\cdot9$ has 222 digits. [Relative abc](../../statements_only/statements_only/AbcInequalityRelative.lean#L36)

**Theorem 3.3 (on $E_0$ the regularized leg gain is the logarithm of the mass constant, PROVED and COMPUTED).**

$$\lim_{X\to\infty}\Bigl(\sum_{p\le X,\ p\equiv3\ (4)}\frac{p\log p}{p^2-1}-\tfrac12\log X\Bigr)=-\tfrac12\log\mathcal A+\kappa_1=h_{\rm Fal}(E_0)+\kappa_0,$$

with $\kappa_0=\tfrac12\gamma+\log\pi+\tfrac12\bigl(E_1-\tfrac12\log2+P_2\bigr)+P_3=0.79816$ and $\kappa_1=\kappa_0-\tfrac34\log2=0.27830$, where $E_1=-\gamma-\sum_p\frac{\log p}{p(p-1)}$, $P_2=\sum_{p\equiv3(4)}\frac{\log p}{p(p+1)}+\sum_{p\equiv1(4)}\frac{\log p}{p(p-1)}$ and $P_3=\sum_{p\equiv3(4)}\frac{\log p}{p(p^2-1)}$ are absolutely convergent.

*Proof.* Mertens gives $\sum_{p\le X}\frac{\log p}p=\log X+E_1+o(1)$, and $\sum_p\chi_4(p)\frac{\log p}p=-\frac{L'}{L}(1,\chi_4)-P_2$ converges. The primes $p\equiv3\bmod4$ carry half the difference of the two sums, and $\frac{p\log p}{p^2-1}=\frac{\log p}p+\frac{\log p}{p(p^2-1)}$. So the limit is $\tfrac12\bigl(E_1-\tfrac12\log2+\frac{L'}{L}(1,\chi_4)+P_2\bigr)+P_3$. Finally $\frac{L'}{L}(1,\chi_4)=\gamma+2\log2+3\log\pi-4\log\Gamma(\tfrac14)$ and $-\tfrac12\log\mathcal A=-2\log\Gamma(\tfrac14)+\tfrac74\log2+\tfrac12\log\pi$, so $\tfrac12\frac{L'}{L}(1,\chi_4)=h_{\rm Fal}(E_0)+\tfrac12\gamma+\log\pi$. $\square$

The limit is $-0.51238$. The partial values are $-0.51403,-0.51122,-0.51255,-0.51268$ at $X=2\cdot10^4,5\cdot10^4,10^5,2\cdot10^5$. The supersingular gain of a CM leg diverges like $\tfrac12\log X$, as Wave 10 noted, and its regularized value carries the same transcendental $\log\Gamma(\tfrac14)$ as the archimedean mass. This is the Chowla–Selberg formula read as a product formula for legs. It is the only case in this report where legs and forms are tied by an identity. Without CM the gain of `11a1` is finite and unrelated to $h_{\rm Fal}=-0.3080$ (Wave 10). [CM leg](../checks/fable_w11_core_hybrid_shtukas_check.py#L997-L1019)

**Contact with the literature.** Already available [recalled]: a $p$-divisible group is a shtuka with one leg over $\operatorname{Spd}\mathbb Z_p$ and a vector bundle on the Fargues–Fontaine curve with the slopes of its Newton polygon (Scholze–Weinstein, Fargues–Fontaine). Its universal cover is a Banach–Colmez space, and its logarithm is the period map. Prismatic F-crystals give the same datum integrally (Bhatt–Scholze, Anschütz–Le Bras). Arithmetic Laurent rings with $\ell^1$ or $\ell^p$ conditions are analytic rings (Clausen–Scholze). The size of a formal germ at every place, with algebraicity when the sizes multiply to more than one, belongs to Arakelov geometry (Bost, Chambert-Loir), and it is the existing notion closest to $-\sum\log\rho_v$. Three ingredients are new.

- **N1.** An extremal radius for the dual $\ell^\infty$ gauge at an infinite place, with a finite window. Analytic rings exist for every radius and select none; the archive selects one by Proposition 3.2(3).
- **N2.** A global Frobenius. By Corollary 1.6 it exists only as an endomorphism, at density $0$ or $|Z(G)|/|G|$ outside the CM and abelian cases. Legs at different primes lie on different Fargues–Fontaine curves, and nothing glues them.
- **N3.** A product formula tying discs to forms. Theorem 3.3 supplies one for the CM germ through its legs. Nothing supplies one otherwise, and Proposition 3.2(4) shows that the two heights differ.

**Three falsifiable predictions.**

- **F1 (numerical).** $6751/2500\le\mu_{\mathbb C}(E_0,O)^4\le2.7190$, equivalently $-0.769927\le h_{\rm disc}(E_0,O)\le-0.768210$ and $\mu_{\mathbb C}=1.2841$ to four decimals; and every disc with real coefficients has $\mu^4\le2.66$. The lower bound is proved. The upper bounds are predicted from the relaxations of Section 4. A literal `IsDisc 1` datum with $\mu^4>2.7190$, or a real one above $2.66$, refutes it.
- **F2 (Lean `4.34.1`, against the unmodified archive).** For the algebra `A` of Module #77: `HeightLe 1 A (-(19/25))` and `¬ HeightLe 1 A (-(93/100))`. Both follow from Theorems 4.1 and 4.2 and the finite bounds of Wave 10 R5a. They sharpen the kernel-checked endpoints $-\log2$ and $-\tfrac14\log\tfrac{529}{96}-\tfrac34\log2$. The second needs only the polynomial identity of Theorem 4.2. Predicted in addition: `¬ HeightLe 1 A (-(771/1000))`, which a disc with $\mu^4\ge2.7308$ would refute.
- **F3 (legs).** The supersingular gain of `11a1` satisfies $G(X)\le0.83$ for every $X$, with $G(20000)=0.80990$. For `11a1` $\times E_0$, $G(X)-\tfrac12\log X\in[-0.96,-0.90]$ for every $X\ge1250$, with limit $-0.51238-0.21981-\sum\gamma(p,2)\log p$, the sum over the primes $p\equiv3\bmod4$ with $a_p(\texttt{11a1})=0$; it is $0.2029$ up to 20000.

**Verdict.** The definition is explicit, and Proposition 3.2 accounts for the window, the gauge, the two archimedean functionals, `rho` and $\kappa$. It does not account for the exponent $160$. As an engine its leg part is refuted outside CM by Theorem 1.4.

## 4. Test T1

**Setup (Wave 10 R5b).** Every literal `IsDisc 1` datum on $(E_0,O)$ is $z=\mu s/u(s)$ with $u=1+u_1s+u_2s^2+\dots$, and after a rotation of $s$ one may take $M=\mu^4>0$. With $z^2\wp(z)=1+\sum_je_jz^{4j}$, $e_1=\tfrac25$, $e_2=\tfrac4{75}$, put

$$X=u^2+\sum_{j\ge1}e_jM^js^{4j}u^{2-4j},\qquad Y=u^3-\sum_{j\ge1}(2j-1)e_jM^js^{4j}u^{3-4j}.$$

The witnesses are $f_2=X$, $f_3=Y+\alpha sX$ and $f_4=X^2+\alpha_1sY+\alpha_2s^2X$ with complex $\alpha,\alpha_1,\alpha_2$. Every coefficient must have modulus at most one, except those of $s^2$, $s^3$, $s^4$ respectively, which are free constants. Discs commuting with the automorphism of order four have $M\le240/96=5/2$, and discs commuting with $[-1]$ have $M\le256/96=8/3$. Module #77 proves in the kernel the ceiling $529/96$ and an algebraic disc with $M=2$. [Wave 10 R5](../wave-10/fable_meet_the_integers_core_definition.md#L157-L207)

**Theorem 4.1 (T1, PROVED by certificate).** There is a literal `IsDisc 1` datum on $(E_0,O)$ at a complex place with $\mu^4=6751/2500$, in which $u$ is a polynomial of degree 20 with coefficients in $10^{-6}\mathbb Z[i]$ and $u_1=(19630-103239i)/10^6$. Hence

$$\mu_{\mathbb C}(E_0,O)\ \ge\ (6751/2500)^{1/4}=1.281908\ >\ (5/2)^{1/4}=1.2574334296829355.$$

Since $6751/2500>8/3$, no disc within $0.03$ of the supremum of $\mu^4$ commutes with $[-1]$ or with the automorphism of order four. There is also a datum with real coefficients, of degree 18, with $\mu^4=13087/5000=2.6174>5/2$.

*Proof.* (a) All coefficients of $f_2,f_3,f_4$ of orders $1$ to $170$ are computed in exact Gaussian rational arithmetic. The largest squared modulus is $0.999728<1$. (b) $0<e_j\le\tfrac{39}{10}(4j-1)\,22^{-j}$ for all $j\ge1$. Indeed $e_j=\frac{3}{(4j+1)(2j-3)}\sum_{a=1}^{j-1}e_ae_{j-a}$ and $\sum_{a=1}^{j-1}(4a-1)(4j-4a-1)=\tfrac13(j-1)(8j^2-4j+3)$ reduce the induction to $\frac{(4j-1)(4j+1)(2j-3)}{(j-1)(8j^2-4j+3)}\ge\frac{39}{10}$, that is $8j^3-12j^2-293j+147\ge0$, which holds for $j\ge7$; the cases $j\le6$ are exact. (c) On $|s|=26/25$ the polynomial $u$ has winding number zero. So $u$ has no zero in the closed disc, $z$ is holomorphic there, and $|z|^4\le22\cdot0.825$ by the maximum principle, inside the disc of convergence $|z|^4<\omega^4=23.63$. (d) With $\mathrm{lo}\le|u|\le\mathrm{hi}$ on each of 2000 arcs, $|X|\le\mathrm{hi}^2+\mathrm{lo}^2\tfrac{39}{10}S_1(q)$ and $|Y|\le\mathrm{hi}^3+\mathrm{lo}^3\tfrac{39}{10}S_2(q)$, where $q=Mr^4/(22\,\mathrm{lo}^4)$, $S_1=\sum_j(4j-1)q^j$ and $S_2=\sum_j(2j-1)(4j-1)q^j$. Cauchy's estimate with the mean of these bounds gives every coefficient of order above $170$ modulus at most $0.7464$. The real disc is checked through order $92$ on $|s|=53/50$, with largest squared modulus $0.999840$ and tail bound $0.6830$. $\square$

Steps (a) and (b) are exact. Steps (c) and (d) evaluate $u$ in double precision with outward margins of $10^{-9}$, as in Wave 10; the slack is $0.25$. [Certificate](../checks/fable_w11_core_hybrid_shtukas_check.py#L121-L226) · [Disc data](../checks/fable_w11_core_hybrid_shtukas_check.py#L229-L239) · [Majorant](../checks/fable_w11_core_hybrid_shtukas_check.py#L250-L259)

**Theorem 4.2 (ceiling, PROVED).** Every literal `IsDisc 1` datum on $(E_0,O)$ at an infinite place has $\mu^4\le165/32$, that is $\mu\le1.506897$. For every elliptic curve in Weierstrass form, $|\mu|_v^4|c_4|_v\le495$ at infinite places, which improves the constant $529$ of Wave 10.

*Proof.* Let $a=X_1$, $\xi_3=X_3$, $\xi_4=X_4$, $\varepsilon_1=Y_1+\alpha$, $\varepsilon_2=Y_2+\alpha X_1$, $\varepsilon_4=Y_4+\alpha X_3$, and let $\delta_1,\delta_2,\delta_3$ be the coefficients of $f_4$ of orders $1,2,3$. All nine have modulus at most one. Put $b=\varepsilon_2-a\varepsilon_1$, $w=4b+3a^2$, $\tau=2\varepsilon_1-\tfrac32a$ and $\Theta=\delta_3-\delta_1b-a\delta_2$. Then $u_2=w/12$, $\tau a=2\varepsilon_2-\tfrac12w$, and

$$2M=3\xi_4-2\varepsilon_4+3u_2^2+\xi_3\tau,\qquad2\xi_3=a^3+2ab+\Theta.$$

The first identity is that of Wave 10. The second uses the witness of order four. Writing $\xi_3\tau=\tfrac56\xi_3\tau+\tfrac1{12}\tau\cdot2\xi_3$ cancels the term $w^2/48$:

$$2M=3\xi_4-2\varepsilon_4+\tfrac1{48}\bigl(w(4\varepsilon_2+a^2)-4\varepsilon_2a^2\bigr)+\tfrac56\xi_3\tau+\tfrac1{12}\tau\,\Theta.$$

With $|w|\le11$, $|\tau|\le\tfrac72$ and $|\Theta|\le4$ this gives $2M\le5+\tfrac{59}{48}+\tfrac{35}{12}+\tfrac76=\tfrac{165}{16}$. Without the second identity one gets $2M\le5+3(\tfrac{11}{12})^2+\tfrac72=\tfrac{529}{48}$. For a general curve the same identities hold with $2M$ replaced by $\mu^4g_2/4=\mu^4c_4/48$, since $g_3$ enters only at order six. $\square$

The identities are verified symbolically. [Ceiling](../checks/fable_w11_core_hybrid_shtukas_check.py#L271-L299)

**Proposition 4.3 (limit of order four, PROVED).** The constraints of orders at most four are satisfied by $a=1-\sqrt3$, $\varepsilon_1=1$, $\varepsilon_2=-1$, $\xi_3=\xi_4=1$, $\varepsilon_4=-1$, $\delta_1=\delta_2=\delta_3=1$ with $M=(73+14\sqrt3)/24=4.0520$; here $a^2+2b=0$ and $|a|+|b|=1$. So no argument that uses only orders at most four proves a ceiling below $4.052$. [Order-four point](../checks/fable_w11_core_hybrid_shtukas_check.py#L301-L319)

**Numerical picture (exploration: barrier and Newton search in double precision from several seeds; not part of the verifier).** Let $R_K$ be the optimum found when only orders up to $K$ are imposed and $u_1,\dots,u_K$ are free. These are local optima of nonconvex problems; if they are global, they decrease to the extremal value $M^*$.

| $K$ | 4 | 8 | 12 | 16 | 24 | 32 | 48 | 64 | 96 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| complex $R_K$ | 4.4294 | 3.3399 | 2.9893 | 2.8106 | 2.7446 | 2.7272 | 2.7201 | 2.7195 | 2.7190 | 2.7189 |
| real $R_K$ | 4.0520 | 2.9846 | 2.8502 | 2.7373 | 2.6839 | 2.6620 | 2.6544 | | | |

Polynomial discs increase to $M^*$: the complex optima are $2.6950,2.7080,2.7155,2.7180$ at degrees $10,14,20,32$, and the real ones are $2.6055,2.6317,2.6457$ at degrees $10,14,20$. Thus $M^*_{\mathbb C}\approx2.7187$ with numerical bracket $[2.7180,2.7189]$, so $\mu_{\mathbb C}\approx1.2841$, $M^*_{\mathbb R}\approx2.652$ and $h_{\rm disc}(E_0,O)\approx-0.7699$. The value $e=2.71828$ lies inside the bracket and is not excluded. The extremal complex disc is not real, since the certified complex value $2.7004$ exceeds the real relaxation $R_{48}=2.6544$. A disc near the optimum has a lattice pole of $\wp\circ z$ near $|s|=1.08$, which is why the certificate uses a disc with enforced coefficient decay.

**Bracket.** At every finite place $w$ of every witness field $|\nu|_w^4|2|_w^3\le1$, with equality at all of them in one field (Wave 10 R5a, kernel-checked in Module #77). So $h_{\rm disc}(E_0,O)=-\tfrac14\log M^*_{\mathbb C}-\tfrac34\log2$ and

$$-0.929913\ \le\ h_{\rm disc}(E_0,O)\ \le\ -0.768210,\qquad h_{\rm Fal}(E_0)=-1.310533.$$

The width is $0.1617$, down from $0.2080$. The upper endpoint lies $0.0193$ below $-\tfrac14\log\tfrac52-\tfrac34\log2=-0.748933$, the value an equivariant extremal disc would give. [Heights](../checks/fable_w11_core_hybrid_shtukas_check.py#L321-L355)

**Verdict.** T1: yes, PROVED. The four-digit value $\mu_{\mathbb C}=1.2841$ is COMPUTED at exploration level only. OPEN: a certified ceiling below $4.05$, which needs orders above four, and the exact value of $M^*_{\mathbb C}$.

## Verification and receipts

```text
uv run --offline --with sympy python3 -B attacks/checks/fable_w11_core_hybrid_shtukas_check.py
PASS: fable_w11_core_hybrid_shtukas_check.py | stage=all | ground=python | sha256=2a19fc88040719b0 | runtime=2.00s | maxRSS=78.2MB
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B attacks/checks/fable_w11_core_hybrid_shtukas_check.py --stage all
PASS: fable_w11_core_hybrid_shtukas_check.py | stage=all | ground=python | sha256=2a19fc88040719b0 | runtime=2.16s | maxRSS=78.5MB
uv run --offline --with sympy python3 -B attacks/checks/fable_w11_core_hybrid_shtukas_check.py --selftest
CHECKPOINT_RESUME_ROUNDTRIP_OK
```

Both invocations exit `0` with the same results digest. The stage times of the first run are $0.98$, $0.51$, $0.27$ and $0.24$ seconds for `t1`, `legs`, `rankloss` and `hybrid`, each under a 15-second alarm; earlier runs on a loaded machine took $3.1$ to $3.3$ seconds in total. The options are `--stage`, `--checkpoint`, `--resume`, `--stage-timeout` and `--selftest`, and the self-test runs inside a `TemporaryDirectory`. Both invocations report the ground type `python`, because `python-flint` is not available offline here. No run with `flint` exists.

| Item | SHA-256 |
|---|---|
| `attacks/checks/fable_w11_core_hybrid_shtukas_check.py` (1144 lines) | `2a19fc88040719b03d335f5f259b288a77fc04d9325b9ee463dafa3d124e5b74` |
| results JSON of the verifier, without the `PASS` line | `0e2bc607b291210310993730734bc320803d7ee19a10fe563a160c58e2aa5538` |
| `attacks/wave-10/fable_meet_the_integers_core_definition.md` (`702934a`) | `b05a6522cf6a9ddb26c773eba0369f34f6e9fd04d524aab1538fed35aa09ef3f` |
| `attacks/wave-10/astra_w10_testc_rankloss.md` (`5198141`) | `a8403a9e49790842c6041d68be5414721c7353a5ddfc42a23c3904fccab4f627` |
| `attacks/wave-10/carbon_audit_astra_w10_core_and_bmy.md` (`1593aad`) | `774e708cb8ea3363faa400486b2755bfa434cf4cb4144442f2ae65eefd6d8337` |
| `SharpMordellConjecture.lean` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `BombieriLangHeights.lean` | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `BogomolovMiyaokaYau.lean` | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| `ArtinHolomorphy.lean` | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| `EffectiveFaltingsCosets.lean` | `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb` |
| `AbcInequalityRelative.lean` | `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185` |

**Limits.**

- The Lean targets of F2 are stated and not compiled. Nothing in this report is kernel-checked.
- The tail bounds of the two discs use floating-point evaluation with explicit margins and no interval arithmetic.
- The tables of relaxations and of windows come from a separate double-precision search and are not reproduced by the verifier.
- The divisor relations on `277.a.277.1` are a hand computation; the verifier checks the group orders and the Newton slopes.
- Recalled inputs: the bound of Elkies, the two constants of Silverman, the theorem of Artin and Mazur on the formal Brauer group, the theorem of Deuring, the structure of $E_0(\mathbb Q)$, rank zero for `277.a.277.1`, the theorem of Borger and de Smit, the Eichler–Shimura relation, and the formulas of Frobenius–Stickelberger and Chowla–Selberg, of which the last two are checked numerically. The reading of `SharpMordell` at $(1,2)$ is [inferred].

## Changes to earlier results

- Wave 10 test T1 is closed: yes. The certificate $\mu^4=1199/500$ is superseded by $6751/2500$ and the ceiling $529$ by $495$. The bracket for $h_{\rm disc}(E_0,O)$ shrinks from $[-0.946520,-0.738519]$ to $[-0.929913,-0.768210]$. Wiki blocks B229 and B230 are affected.
- Wave 10 called adelic germs with legs of height at least two the only surviving hybrid (B234). Outside CM it is now refuted as an engine (Theorems 1.1 to 1.5). For the CM germ its regularized gain is identified (Theorem 3.3).
- The Non-Triviality Barrier of Test C (B239) is confirmed for identities of functions and does not apply to complete linear systems: the Wave 10 points themselves carry a new rank drop (Example 2.4).
- Wave 10 R5c is used here in Astra's sharp form $\lceil5m/4\rceil$.

## Open problems

1. A certified ceiling for $\mu_{\mathbb C}(E_0,O)^4$ below $4.05$, and the exact extremal value.
2. For the totally real quintic, a global object carrying the oriented class at all unramified primes, with a product formula.
3. A source of local congruences $S\equiv O$ exceeding $\hat h(S)+c_E$ that does not presuppose the relation.
4. The exponent $160$.
5. Lean `4.34.1` proofs of the targets of F2 against the unmodified archive.

## Revision note

This file supersedes the first version committed at `bba53f9`. The verifier is unchanged and no computed number changed. The changes are these: Definition 2.0 now states what an identity is and what a new rank drop is; Theorem 1.2 assumes that $E$ has no CM and accounts for the primes with the roles exchanged; Theorem 1.3(iv) and Theorem 1.5 separate the local Frobenius, which always exists, from its global descent; Section 3 states the definition with a proposition of proved properties, uses the kernel-checked forms height and attributes the envelope to Wave 10; the constant at $11$ is $0.21981$; the receipts quote the final runs.
