# Wave 20 R3 · Principal products, modular covering and a degree-ten zero test

12 December 2026 · mathematical base `3d5fa8dbf59c6b93f473c3dfdc1b5a3ed3a7c800` · [standalone verifier](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py) · **Gate C: 0/6**.

**Decisions.** A single good rational prime, 2, plus coherent multiplication of polar parts already bounds the split rank by **322**. On genuine modular spaces, reducing the covering problem to a support of at most $B+2g$ costs only $O(\sqrt{\log N})$; there is also an iff test by ranks of integral extensions of the coefficient space. In two larger Frey examples the prefix-to-adaptive height bounds are **19 → 9** and **64 → 12**, not claims of optimality.

For 41959 there is **unconditionally a virtual pole at height below 0.93**. The argument tests the entire degree-ten companion itself, not a degree-four approximate functional equation. Separately, some pole below 98 has completed residue of modulus **greater than $78/4915$**. The two existential witnesses need not coincide. The predicted first pair at 0.1389946 is **not** certified unconditionally. Finally, even preserving the analytic divisors of all Dirichlet twists of the symmetric cube in the open right half-plane does not stop the thin-prime example. A single mixed tensor germ detects precisely its abscissa-one mechanism.

## 1. List B · what multiplication buys in the split model

### 1.1 Theorem [derived, finite elimination checked]

Let the normalized eigenrows through $M$ have full row rank, rational integral trace $x$ at 2 with $|x|\le2\sqrt2$, and satisfy the good weight-two relation $a_2a_m=a_{2m}+2[2\mid m]a_{m/2}$ when defined. Write $X_m$ for the column. A negative Laurent polynomial $\sum u_m q^{-m}$ is admissible iff $\sum u_m X_m=0$. Assume **T1-mult**: these are exactly the principal parts through $M$ of a filtered algebra of Laurent series (products required only when the sum of pole orders is at most $M$). It suffices to have simultaneous lifts with those products; no prescribed regular coefficients or integrality of the jets are used. This is stronger than additive closure of pole orders. Multiplication of *truncated negative polynomials* with the regular terms discarded first is not multiplication in this sense. See [T1 and T2](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L19-L26).

Then the rank is at most **322**, and every pivot is at most **643**. For $M\ge376$ a positive **odd** nongap $\le333$ is forced. No hypothesis at 3, no Gorenstein property and no smooth curve are needed.

**Proof.** Write $[j]=q^{-j}$, and $H[j]=[2j]+2[2\mid j][j/2]$, omitting the second term for odd $j$. This preserves admissibility in range, by the row relation. Since $x\in\{0,\pm1,\pm2\}$, the recurrence gives $a_{32}+3a_8+4a_2=x(x^2-1)(x^2-4)=0$. Thus we can lift the following three parts to $F,G,L$:

$$f=[32]+3[8]+4[2],\quad Hf=[64]+5[16]+10[4]+8[1],\quad H^2 f=[128]+7[32]+20[8]+28[2].$$

$K=(F^2-G)/6$ begins $[40]+(4/3)[34]$, with remaining pole orders at most 32. From $K^2$ subtract a lift of $H(\operatorname{pp}K)$ and divide by $8/3$. The result $J$ has order **74**: the competing order-80 terms cancel, and the doubled lower orders are at most 68. Its odd orders are at most 71. In particular all positive sums of 32, 40, 74 are nongaps in range once $M\ge80$. Below 80 use the trivial rank bound; through 375 the complement of these sums has size 266.

For $M\ge376$ take the five monic series $(F,G,K,J,L)$ with orders $w=(32,64,40,74,128)$. Call the index of $q^k$ after multiplying by $q^{w_i}$ a *deficit*. The first potentially nonzero odd deficits are bounded below respectively by $(33,63,9,3,127)$. At deficit 63 the second series has coefficient **8**. Let $k\le63$ be the first nonzero odd deficit among them, and $b\ne0$ its vector of coefficients. In a monomial with exponent vector $v$ that coefficient is $v\cdot b$ by minimality.

For a weight $d\le376$ use all differences $v-v'$ of nonnegative exponent vectors with $w\cdot v=w\cdot v'=d$ **only if** $k<d\le333+k$ and each $d-2,d-4,\ldots,d-(k-1)$ is representable. Then either $d-k$ is an odd nongap or $(v-v')\cdot b=0$. Indeed subtract the two monomials and eliminate each earlier even deficit by a monic monomial of the required weight. Those subtractions cannot change the coefficient at deficit $k$: that would require a smaller odd deficit. This argument works with arbitrary regular tails, including nonzero constants.

The [integer rank test](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1082-L1123) starts with the known zero coordinates of $b$ and adds the above differences in increasing weight until rank five. It succeeds for **every** odd $k\le63$ with maximum stopping pair $(d-k,k)=(333,27)$. Thus an odd nongap is forced. An easy coarser check: use weight 376 alone, where every needed even order occurs; the differences span $w^\perp$ and $b_L=0$. For the sharper bound count missing nonnegative sums of $32,40,74,o$ for each odd $1\le o\le333$. The worst gap count and last gap are $(322,643)$; 32 consecutive represented integers end the count. This also covers the intermediate windows by restriction.

**Scope.** In the full rational split setting of [R2 §1.2](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L21-L45), replace the old pivot cutoff 67,765 by 643. The pivot determinants and adjugates now range over a finite absolute set by the bound $|a_m|\le\tau(m)\sqrt m$. A nonprimitive separator already follows from the target adjugate column. The R2 integral prime-block correction gives uniform full-prefix covering and primitive lifting as well. Thus no arbitrary-height family survives, and even the rank-1024 construction is impossible here. This does **not** exclude every particular large integer at smaller rank, nor does it treat a split algebra over an extension of $\mathbb Q$. Already the good recurrence at 2 can fail on an even level.

## 2. List B · genuine covering: remove the long tail, then test all relevant ranks

### 2.1 A small support suffices [derived]

Let $X$ have full row rank $g$ and $m$ columns, $U$ its rational row space, $V=U^\perp$, $K=V\cap[-1,1]^m$, $L=V\cap\mathbb Z^m$. Use the intrinsic radius $\mu$ and box-section dual minimum $\lambda$ of [R5](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L12-L56). A protected set $B$ of columns has rank $g$ and generates the entire integral image. At a genuine modular level take the Sturm prefix by the integral coefficient pairing [R2](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L69-L78). We also use $B$ for its size.

**Core theorem.** For every $S$ containing $B$, and any $c>1$, there exists $B\subseteq T\subseteq S$ with $|T|\le B+\lceil cg\rceil$ such that

$$\mu(L_0(S))\le \mu(L_0(T))+\sqrt{\frac{c}{2(c-1)}\log(2|S|)}.\tag{1}$$

In particular one may take $c=2$. There is no summation over scales. A bad long support must have a comparably bad short core. The reverse implication for an arbitrary core is not asserted.

**Proof.** While more than $cg$ unprotected columns remain, remove one of minimum leverage among them. For the current matrix $A$, the diagonal of $A^t(AA^t)^{-1}A$ sums to $g$, so its leverage $\ell<1/c$. With column $x$ removed, call the remaining matrix $P$. The new direction in the larger kernel is
$$b=(-P^t(PP^t)^{-1}x,1),\qquad \|b\|_2^2=(1-\ell)^{-1}$$
by rank-one inversion. It is orthogonal to the smaller kernel, so all these directions, extended by zeros, are mutually orthogonal.

Round a kernel point starting at the last-added coordinate (the first removed). If it equals $s$, choose its floor or ceiling $j$ with mean $s$, subtract $(s-j)b$ and subtract any integral relation with last coordinate $j$; one exists by image generation. Recurse on the remaining kernel point and round in the core at the end. The total error is the core error plus $\sum(s-j)b$, where each scalar is conditionally centered in an interval of length one. At each coordinate $i$, $\sum b_i^2\le c/(c-1)$ by orthogonality. Conditional Hoeffding and a union bound prove (1), by passage to the limit at equality. Unlike an integral frame-height bound, this needs no estimate on the sizes of the individual integer relations subtracted.

**Index version.** In any full-rank growing chain let $q_j$ be the order of the added column modulo the old image. Use the two adjacent multiples of $q_j$. The same bound has $\max_j q_j^2/(1-\ell_j)$ in place of $c/(c-1)$. Starting from $g$ pivot columns $P_0$ in integral coordinates of the final image, $\prod q_j=|\det P_0|$. A large product is not an estimate on the best ordering or on the largest weighted step. This gives a second sufficient condition for subpower covering, without any splitting. With a protected Sturm prefix every *later* $q_j=1$; the cost within the core cannot be discarded.

### 2.2 An iff criterion, with automatic high ranks [derived]

For rational $W\supset U$, put $E=W\cap V$, $k=\dim E>0$, and $H(W)=\det(W\cap\mathbb Z^m)$ in Euclidean measure. Define
$$\mathcal A_k=\sup_W\left(\frac{H(U)}{H(W)\,\operatorname{vol}_k(\pi_E K)}\right)^{1/k}.$$
Then
$$\mathcal A_1=1/(2\lambda),\qquad \max_k\mathcal A_k\le\mu\ll\log^3(2m)\max_k\mathcal A_k.\tag{2}$$
The right inequality uses Reis–Rothvoss, *The Subspace Flatness Conjecture and Faster Integer Programming*, arXiv:2303.14605, the polylogarithmic Kannan–Lovász bound. The new application is the arithmetic expression and rank cutoff, not a new general flatness theorem. Indeed $L^*=\pi_V\mathbb Z^m$ by primitivity, and $L^*\cap E=\pi_V(W\cap\mathbb Z^m)$, of determinant $H(W)/H(U)$ by the primitive kernel. Thus the projected primal lattice has the reciprocal determinant. Every discrete orthogonal quotient occurs this way; nondiscrete directions in the general formulation are omitted. Projection of the covering gives the lower bound. In rank one the projected length is twice the dual support function in the unit direction, hence precisely the indicated first-minimum formula.

**Height-only sufficient condition.** The sharper preprint of Letwin–Reis–Rothvoss, *Strongly log-concave measures and lattices*, arXiv:2610.29238, Corollary 1.3, even replaces the exponent 3 in (2) by $3/2$. Its Theorem 1.2 also gives the simpler bound
$$\mu\le\sqrt{(4e/\pi)\log(2m)}\ \sup_{W\supsetneq U}\left(H(U)/H(W)\right)^{1/k}.$$
Indeed divide $L$ by the supremum: all sublattices of its now scaled dual have covolume at least one, by the primitive determinant formula above (saturation only decreases covolume). The expected maximum absolute coordinate of a standard Gaussian in $V$ is at most $\sqrt{2\log(2m)}$ by exponential moments. This sufficient test need not be necessary, as it omits the projected volumes. The iff at subpower scale does not depend on the sharper preprint.

**Packet bound.** At squarefree level $N$ let $m\le\lceil N^{5/4}\rceil$, indices $\le M=\lceil N^{3/2}\rceil$. Use one unscaled old copy $h(q^d)$ for each permitted $d$ and all real embeddings of each primitive packet. Let $\mathcal O$ be the direct sum of integer rings with those copies and $A=X\mathbb Z^m\subset\mathcal O$ in embedding coordinates. Then
$$H(U)=\frac{\sqrt{\det XX^t}}{[\mathcal O:A]\prod_{\rm copies}|\operatorname{disc} K_h|^{1/2}}\le N^{(11/8+o(1))g}.$$
Indeed $U\cap\mathbb Z^m=X^t A^*$; the rows have norm at most $\sqrt{mM}\,N^{o(1)}$ by Deligne. Neither the individual conjugate axes nor the individual old copies are asserted to split integrally. An adjugate in a pivot basis of $A$ pays its determinant; on an irrational axis even the operation of rounding one embedding separately need not produce any field element. This is exactly where the bounded rational prime-block proof breaks. An all-cusp real lower frame bound is not a bound on $q_j$, $H(W)$ or the image index after returning to a single cusp; on old packets an Atkin–Lehner label need not even be a single Hecke coefficient [R4](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L198-L217).

The body $\pi_E K$ contains the cube section in $E$. A standard Gaussian in $E$ has coordinate variances $\le1$, so with probability at least $1/2$ its maximum is $\le\sqrt{2\log(4m)}$. Bounding the Gaussian density by its maximum gives $\operatorname{vol}_k(\pi_E K)^{-1/k}\ll\sqrt{\log(4m)}$. Since $H(W)\ge1$, all $k\ge g\log\log(10N)$ are automatically subpower. **Consequently subpower covering is equivalent to uniform subpower $\mathcal A_k$ only through $k\le\min(m-g,\lceil g\log\log(10N)\rceil)$**; alternatively use (1) and prove the estimates for the short cores. This leaves a precise intermediate-rank problem, not merely a better estimate on the shortest polar vector. For example the saturated graph of a Hadamard matrix of order $r$ has $\lambda=1$ but $\mu\ge\sqrt r/2$ by the half-vector, even with $r=g$; append free coordinates to make the ambient window long. This is a linear obstruction, not a modular example.

For a rational newform write $D$ for distance to the complementary rows in $\ell_1$, $r$ for primitive response, $d=D/r$ and $t,\kappa_1$ for least separating and primitive heights. Then $1/d\le t\le\kappa_1\le1/d+\mu$. On the [adaptive supports](astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L293-L301) the rank test in (2) suffices for the covering half. It does not supply $r\le N^{2+o(1)}$ or replace the Petersson condition.

### 2.3 Larger squarefree Frey tests [computed]

Use $M=\lceil N^{3/2}\rceil$, $s=\lceil N^{5/4}\rceil$ and the [R2 selection rule](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L83-L111) with initial $[1,2B]$, the exhibited lift support, then descending $|a_m|$ breaking ties by smaller index. This is adaptive, not a blind held-out support. For the two targets, $r/N^2$ is about 0.00771 and 0.05771 respectively, **both below** the R2 value 0.08153 at 1218. These stress dimension and absolute congruence size, not a monotone increase of the normalized record.

|$N$; input $(a,b)$|$g,B,M,s$|$r$|$1/d_B$ lower|$d_S$ enclosure|$t_B$ lower|$t_S$ upper; response|
|---|---|---:|---:|---:|---:|---:|
|2534; $(7,32761)$|361, 728, 127559, 17979|49500|18.8300|[61.1943, 114.535]|19|9; **$2r$**|
|2730; $(7168,78125)$|657, 1344, 142641, 19734|430080|63.1198|[6.4983, 13.940]|64|12; **$r$**|

The upper bounds use 1,930 and 2,572 nonzeros, respectively. Thus $\kappa_1(S)\le12$ at 2730, **not** $\kappa_1(S)\le9$ at 2534 from these witnesses. The two finite drops do not show asymptotic $O(1)$, nor that height 2 fails.

**Certificates.** The [Manin engine](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L117-L308) uses the full minus quotient, not just the new packet. The levels are squarefree, divisible by 2 and by a prime $3\bmod4$, so neither elliptic correction occurs. The free-coordinate seed supports are $(9)$ and $(532,617)$, zero-based. The full rank of their Hecke orbits through Sturm identifies the coefficient row space by Hecke duality. On that space the good eigenslice is one-dimensional on both sides, the left eigenvector recovers the curve coefficients, and all small operators through $\lfloor\sqrt M\rfloor$ act as checked. Large primes are needed only if they divide a selected label. The skipped columns of the working array are **not** used as Fourier data. The [level and image checks](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L402-L493) include the conductor of the integral Frey model from $(a,b,-a-b)$, the exact Sturm HNF and the displayed lift. If $R$ is the primitive right eigenvector, $H$ the HNF image basis, the order along $R$ is the denominator of $H^{-1}R$: **1, 246**. The left pairing $L^tR$ and first coordinate $L^tX_1$ are $(-49500,1)$ and $(-215040,123)$; the target image vector $v$ at response $r$ is minus that order times $R$. Discovery folded good $m$ into $X_m+a_p X_{pm}$ with $p=7,3$ respectively, used weighted kernel reduction, then randomized nearest-plane proposals. The proof needs no claim of a correct heuristic optimizer.

For the prefix, integer rows $w$ give $|wv|/\|wX_B\|_1=292967217908/15558504506$ and $18957297414306/300338196736$. For the sparse set $Y=X_S$ put $m_a=\|a_S\|_1$. With integer proposals $c,U_0$ and $l=2^{36}$, let $e=\|lI-YU_0\|_\infty<l$, $z=\|U_0\|_\infty$ (matrix row-sum norms), $f=\|m_a l v-rYc\|_\infty$. Correct $c/l$ to a real lift of $m_av/r$ via $U_0(YU_0)^{-1}$. Its box cost is at most
$$\|c\|_\infty/l+fz/[lr(l-e)].$$
Divide $m_a/r$ by this upper cost for the lower bound on $d_S$. Here $m_a=5669453,5995013$, $e=1066225,2773894$, $f=441903316,5116895232$. Both pass $MD(S)>(s-B-g)\|a_{[1,M]}\|_1$. Floating solves only propose integer certificates; even the fast matrix products have checked absolute-sum bounds below binary64 exact-integer capacity after limb splitting, with the final residual in arbitrary precision.

## 3. List B · an unconditional low-pole test without degree-four division

### 3.1 Entire input, and the possible cancellation patterns [derived/computed]

Put $P=41959$, $s=1/2+z$, $G(z)=\Gamma_{\mathbb R}(3/2+z)$, $V=P^{2z}G(z)^6 L(s,6_s)$ and $F=P^{3z}G(z)^{10}L(s,6_s)L(s,4_s)$. Both are entire odd order-one Hecke completions by the [two inductions](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L182-L196). In this section $F$ denotes the **completed** product. The meromorphic virtual completion is $\Lambda_\theta=\sqrt P\,V^2/F$. All zeros of the companions have $|\Re z|<1/2$. For either companion $D$, with zeros $\alpha$ counted with multiplicity, paired Hadamard factorization gives
$$\Re\frac{D'}D(c+it)=\sum_{\alpha=a+i\gamma}\frac{c-a}{(c-a)^2+(t-\gamma)^2}\qquad(c>1/2).\tag{3}$$
Reflection and parity remove the linear exponential in the paired product. In particular an upper bound for this log derivative gives a positive bound on *all* zeros, without assuming they lie on the symmetry line.

**Numerator census.** In the closed rectangle $|\Re z|\le1/2$, $|\Im z|\le0.93$, $V$ has precisely nine zeros, all simple: 0 and $\pm i y_j$ with
$$y_j\in(0.27981644,\ 0.40669760,\ 0.51884976,\ 0.87935736)_j\ \pm10^{-6}.$$
These are four interval centers; the half-width applies to each. For the [winding calculation](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L845-L977) use the unconditional degree-six integral of [R2 §3.3](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L175-L199). Specifically integrate $V(w)((w-z)^{-1}-(w+z)^{-1})$ on $\Re w=1$ with $dw/(2\pi i)$. The $12\cdot10^9$ exclusive cutoff, mesh $1/32$, trim at 24, bin degree 15 and Taylor degree 119 give local polynomials about $0,.31i,.62i,.93i$. On each radius $.56$ the Dirichlet tail shift to $11.5$, mesh error from $\pm1/3$, trim, Taylor remainder and disk arithmetic cost respectively less than $7.434\cdot10^{-9},7.83\cdot10^{-11},1.4\cdot10^{-24},8\cdot10^{-18},3\cdot10^{-13}$. The estimates are uniform under imaginary recentering: the horizontal distance in each Cauchy kernel is unchanged, and the finite series is at distance at least one from its poles. We allow $2\cdot10^{-8}$ in total. At zero the even coefficients vanish by oddness.

Each positive interval has opposite endpoint signs for $V(iy)/i$. For completeness traverse $.5\to.5+.93i\to.93i$ in steps $.001$. A derivative majorant for the local polynomial times step length plus both approximation errors and evaluation radii puts the true segment and the straight polygon edge in a common disk avoiding zero (minimum slack $>.00266$). Exact negative-ray crossings give two full turns plus a quarter, with endpoints positive real and positive imaginary. By reflection and oddness the total winding is nine. In particular this is not a sample of points assumed to lie on a zero-free contour.

**Consequence of no pole below 0.93.** Inside the open horizontal window the central multiplicity of $F$ would be **one** (odd and at most two). Every other zero would have to be one of the eight noncentral zeros above, each pair with common multiplicity $m_j\in\{0,1,2\}$. We will exclude all 81 possibilities. This is weaker than assuming $V$ divides $F$ and allows *missing* zeros of $F$ at zeros of $V$.

### 3.2 Two degree-ten explicit formulas [derived/computed]

For each of the two [fixed integer rows](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L979-L1015), divide by $10^{10}$ to get $c_0,\ldots,c_{26}$. Put
$$h(z)=\left(\frac{\sinh(z/4)}{z/4}\right)^8\sum_{j=0}^{26}c_j\cosh(jz/2)=\int_{-15}^{15} W(u)e^{uz}\,du.$$
Here $W$ is the sum of the translates by $\pm j/2$ with weights $c_j/2$ of the eightfold convolution of the uniform density on $[-1/4,1/4]$. It is a degree-seven spline. If $b(p^a)$ denotes the trace of the $a$-th power on the local degree-ten invariants, then

$$\begin{aligned}
\tfrac12\sum_{F(\alpha)=0} h(\alpha)={}&(3\log P-5\log\pi+5\psi(3/4))W(0)\\
 &+10\int_0^\infty\frac{e^{-3u/2}(W(0)-W(u))}{1-e^{-2u}}\,du
 -\sum_{p^a\le e^{15}}\frac{b(p^a)\log p}{p^{a/2}}W(a\log p).
\end{aligned}\tag{4}$$

Integrate $hF'/F$ up the right line and use the odd functional equation and even test on the opposite side. The two line contributions **add**. To justify horizontal limits one may take heights in $[n,n+1]$ avoiding the ordinates by $\gg1/\log(2+n)$: (3) and the right Euler bound give $O(\log(2+n))$ zeros per unit interval. Subtract the log derivative at the right point at the same height in the paired partial fractions; the near terms cost $O(\log^2(2+n))$, the others use inverse-square tails. The test decays as $O(|t|^{-8})$. For the gamma term shift to the imaginary axis and insert the digamma difference integral with change of variable $t=2u$. Fourier inversion gives exactly (4). Thus the degree-ten conductor enters as $3\log P$, not a direct length-$P^3$ central evaluation.

**Arithmetic.** At $P$, $b(P^j)=4(-1)^j$. At projective orders $1,2,3,5$ the traces are respectively $10\epsilon^j$, $10(-1)^{j/2}$ for even $j$ and zero otherwise, $\epsilon^j(1+9[3\mid j])$, and $10\epsilon^j[5\mid j]$. Here $\epsilon$ is the sign of the lift to its odd projective order. These follow from the two spin characters, not from multiplying their prime coefficients. Of the prime powers through $e^{15}$ exactly 82,289 have nonzero trace. We use the [oriented field calculation](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L495-L560), including the separate dyadic value; orientation and local ramification are as in [Turn 1](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L182-L205).

**Directed enclosures for the full sums** (not halves):
$$158.50668372\ \pm .000104,\qquad -34.60564221\ \pm .000104.$$
The [spline and quadrature check](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1016-L1071) uses integer disks of radius unit $2^{-192}$, rational half-interval polynomials, and verifies that no prime logarithm straddles a knot. For $\gamma$ use $H_n-\log n-1/(2n)$ with error $\le n^{-2}$ at $n=16384$; $\psi(3/4)=\pi/2-3\log2-\gamma$. Simpson to 32 at step $1/512$ has integral error at most $32\cdot2\,000\,000/(180\cdot512^4)$ plus $10^{-16}$ for the exponential tail. Indeed $\sum|c_j|<55$, $\|W^{(r)}\|_\infty\le110\cdot4^r$ through $r=5$ by differentiating distinct box factors. For $(W(0)-W(u))/u$ bound derivative $j$ by $110\cdot4^{j+1}/(j+1)$ using the integral of $-W'$. The other factor $e^{-u/2}u/(2\sinh u)$ has derivatives bounded by $2j!$ on the positive ray by Cauchy on radius one: $|\sinh(x+iy)|^2=\sinh^2x+\sin^2y$. Leibniz gives the claimed fourth-derivative majorant. The integrand is zero at the origin by evenness.

### 3.3 The exterior check and contradiction [derived/computed]

For **each** test and every $|\Re z|\le.5$, $|\Im z|\ge.93$ we certify the **one-sided** inequality
$$\Re h(z)\le\frac{2}{125}\Re\frac{1.5}{2.25-z^2}.\tag{5}$$
For $|\Im z|\ge44$ use $\sum|c_j|\cosh(j/4)<170$, giving $|h|\le340(4/|\Im z|)^8$; the rational real part without $2/125$ is at least $1/(1+|\Im z|^2)$ by averaging two Poisson kernels. For the remaining region use the harmonic maximum principle, bounding both vertical sides and the two near horizontal segments by symmetry. For the real difference on a segment, $|f^{(4)}|\le2\cdot10^7$: in the transform use $15^4\cdot170\cosh(1/8)^8$, and for the rational term the pole distance is at least one. The [boundary certificate](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L990-L1015) uses mesh $h_0=1/800$ and one extra sample on either side. Bound $h_0^2|f''|$ by the maximum endpoint absolute second difference plus $(1/12+1/8)h_0^4\sup |f^{(4)}|$ by central differences and linear interpolation. Add one eighth of that bound to the upper endpoint maximum. Every result is strictly negative (minimum slack $>10^{-5}$). This controls complex off-axis zeros, not only zeros on the critical line.

Equation (3) gives $F'/F(1.5)<33$ by the gamma derivative and $-\zeta'/\zeta(2)<.58$. Summing (5) over exterior zeros therefore costs at most $.528$ in either **upper** bound. For every one of the 81 patterns, at least one of the two observed sums exceeds
$$ h(0)+2\sum_jm_jh(iy_j^{\rm center})+.528+16\cdot55\cdot15\cdot10^{-6}$$
by more than **.0769**, after disk errors; use $|h'(it)|\le55\cdot15$ by its transform. See the [exact enumeration](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1072-L1081). This contradicts no pole. We have proved
$$\boxed{\exists\rho:\quad 0<\Re\rho<1,\quad |\Im\rho|<0.93,\quad \operatorname{ord}_\rho\Lambda_\theta<0.}$$
The proof also allows a central pole or off-axis poles. It does not use E4, and does not locate a simple first pair or give its residue. In particular one may not substitute the conditional value of $U_4'$ from [R2](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L148-L174).

### 3.4 A separate unconditional residue box [derived, constants checked]

Use (3) at $c=1.5$ for $F$ and $|t|\le102$: its right side is $<53$. Indeed the Euler term costs $10(-\zeta'/\zeta)(2)$, bounded by summing to 2048 and integrating the numerator tail. For $w=1.5+it/2$, $\Re\psi(w)\le\Re\psi(w+12)\le\log 53+.075$ by the recurrence and comparison of the harmonic sum with its integral (the error is at most $1/\Re(w+12)$). At zero $\psi(1.5)=2-\gamma-2\log2<.13$. See [constant checks](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1125-L1140).

For $0\le x\le1$ and any companion zero $a+i\gamma$, $|x-a|\le1-a$. In the paired products this gives $|V(x+it)|\le|V(1+it)|$ and
$$\log\frac{|F(1+it)|}{|F(x+it)|}\le H(t)=\sum_\alpha\tfrac12\log\left(1+\frac{(1-a)^2}{(t-\gamma)^2}\right).$$
The singularities in this majorant are integrable. We claim
$$\int_{68}^{98}H(t)dt\le1.43\int_{64}^{102}\Re(F'/F)(1.5+it)dt.$$
For each ordinate group $a$ with $-a$ (count a central-line zero once). The whole-line integral of the log kernel is $\pi(1-a)$, averaging to $\pi$ per zero. For ordinates in $[68,98]$ the enlarged Poisson integral covers at least $2\arctan2>2.2$ per zero. Outside but within distance 2 the log cost is at most half its total while the enlarged Poisson cost is at least $2\arctan1=\pi/2$. Farther away compare pointwise on the original interval: writing $d=1-a$ and $D=d+1/2$, the ratio is at most $d^2(1+D^2/4)/(2D)\le1.125$. These estimates prove the claim without selecting zero-free discs.

Averaging gives a height $68<T<98$ with $\pi T/2-H(T)>34$. On the right edge $|L_\theta(1.5+it)|\le\zeta(1.5)^2<9$. Rotation by $\pi/2-1/t$ in the gamma integral gives $|\Gamma_{\mathbb R}(2.5+it)|^2\le2t^{5/2}e^{-\pi t/2}$ for $t\ge68$ (use $\Gamma(5/4)\le1$, $\sin(1/t)\ge1/(2t)$). Hence on both horizontals, including the left halves by reflection, $|\Lambda_\theta|<18P^{3/2}10^5e^{-34}<1/8$. The two right-line tails after reflection are negligible: integrate $t^3e^{-1.5t}$, using $\int_T^\infty t^3 e^{-1.5t}dt\le T^3e^{-1.5T}$ here and the line normalization. By the [Turn-1 directed Fricke value and contour orientation](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L198-L249), the sum of the residues in this finite rectangle has real part $>78$ (main term $78.7111929132\ldots$). Integrating (3) from $-102$ to $102$ counts each zero below 98 with weight $>2.2$, so fewer than 4915 zeros with multiplicities suffice. Consequently
$$\boxed{\exists\rho:\quad |\Im\rho|<98,\qquad |\operatorname{Res}_\rho\Lambda_\theta|>78/4915.}$$
This is the coefficient of $(s-\rho)^{-1}$ even for higher-order poles. It is **not** a residue bound for the particular pole proved in §3.3. The weighted log-derivative test counts orders, not Laurent coefficients.

## 4. List B · which signed data detect the changed primes?

### 4.1 A stronger countermodel [derived]

The [R2 one-class example](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L232-L247) is detected by the untwisted symmetric cube: at $-I$ its trace changes by $+8$, so the same one-sided singularity occurs. That fix fails for two classes.

**Theorem.** One can keep any finite initial segment, all even local symmetric powers and absolute coefficient data, the matrix pair law and every fixed progression density, while forcing the R2 maximal trace-growth limsup **and** preserving the divisors in $\Re s>0$ of all fixed Dirichlet twists of $\mathrm{Sym}^3$ and $\mathrm{Sym}^5$. More precisely the ratios to the unchanged Euler products extend there as holomorphic nowhere-zero functions. This is not equality of the odd Euler factors, functional equations, or boundedness in vertical strips.

**Classes.** Let $\varphi=(1+\sqrt5)/2$. At negative traces $x=-\varphi$ and $y=1-\varphi$ over the two projective order-five classes, replace $g$ by $-g$. Both changes increase the defining trace. But $x^3-2x=-1$ and $y^3-2y=1$. More generally $-g_x$ and $g_y$ have order five and are related up to conjugacy by squaring. The odd symmetric character at the two order-five classes agrees whenever the degree $m$ has $m+1\equiv0,\pm1\pmod5$, by the sine formula; the same holds on fifth powers by dimension. Thus for **every odd exponent** the changes of that symmetric character on the two selected classes are opposite, and for even exponents both changes vanish. This covers $m=3,5$ together. [Local and finite moment checks](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1142-L1165).

**Balancing lemma.** In the shell $X=2^k\le p<2X$ set $d=2k$, $J=\lceil64d^4\rceil$ and $n=\lfloor X e^{-k^{2/3}}\rfloor$. For each class use only primes $1\bmod Q$, first with $Q$ fixed. In every one of the $J$ equal cells of $u=(p-X)/X\in[0,1]$ there are at least $n$ available primes eventually. Indeed the binary group is perfect and the cyclotomic extension abelian, so the compositum has product group. For this **fixed** field, the prime-counting Chebotarev theorem with exponentially small error in $\sqrt{\log X}$ suffices by subtraction; any fixed exceptional-zero term is also negligible here. See Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem* (1977), fixed-field specialization; also Thorner–Zaman, *A unified and improved Chebotarev density theorem*, arXiv:1803.02823. Take $Q=\operatorname{lcm}(1,\ldots,h)$ with $h$ tending to infinity by a staircase, increasing only past the thresholds for the next fixed field. There is no uniformity assumption in the conductor.

From each class form $n$ disjoint groups, one point in every cell per group. Each group supports positive-measure quadrature (nonnegative weights, sum one) matching uniform moments through degree $d$. Otherwise separation gives a polynomial nonnegative on the points with negative integral. Normalize its supremum modulus on $[0,1]$ to one. Markov's derivative inequality bounds the derivative by $2d^2$, so the negative part is at most $2d^2/J\le1/(32d^2)$. The maximum must then be $+1$, giving a positive area at least $1/(8d^2)$, a contradiction. Summing the quadratures gives weights in $[0,1]$ matching $n$ times the uniform moments. At a vertex of this moment polytope at most $d+1$ weights are fractional; round those to zeros and ones retaining exactly $n$ points (the constant moment is integral). This works separately in each class. Lexicographic choices make it deterministic.

**Why it preserves analytic divisors.** On a compact subset of $\Re s>0$, with $\Re s\ge\sigma>0$, for any fixed odd $j$ approximate $(1+u)^{-js}$ by its degree-$d$ Taylor polynomial about $1/2$. Cauchy on radius one gives uniform error $O(2^{-d})$. Thus the difference of the two selected sums of $p^{-js}$ in a shell is $O(X^{-j\sigma}(d+1+n2^{-d}))$. For each fixed Dirichlet twist the factors on these primes are eventually one. This is summable in $k$; the remaining powers $j>2/\sigma$ converge absolutely even without balancing. The shell-grouped log ratio therefore converges locally uniformly and exponentiates to a nonvanishing analytic ratio. The starting series agrees on $\Re s>1$. The number of changes through $X$ is $O(X\exp(-c(\log X)^{2/3}))$; all local absolute coefficient values are unchanged because multiplication by the central sign acts by $(-1)^j$ on prime-power coefficients.

In contrast the defining log ratio has **positive** first-prime coefficients bounded below on every changed prime. Their series has abscissa one and converges at one. The higher powers are holomorphic there. Landau's positivity argument therefore forbids a meromorphic germ at one, since the ratio has finite nonzero limit. The genuine series is meromorphic and nonzero there by Artin formalism. The [R2 Mellin argument](astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L238-L247) gives $\limsup X^{-1}\log(1+A(X))=1$, also for every fixed good-prime unit-residue mean: a smaller exponent gives continuation across one by Cauchy–Schwarz, while the mean multiplier at one is nonzero by algebraic integrality. This is a counterexample about relabelings, **not** a second Galois representation.

### 4.2 One exact mixed-germ criterion [derived]

There is a sharp test *within the density-zero central-sign class*. Let $\rho$ denote the genuine defining representation, $\tilde\rho$ the changed local matrices, and $E$ the changed primes with nonzero original trace. Omit finitely many exceptional primes. Then
$$L(s,\tilde\rho\otimes\rho^\vee)\text{ is meromorphic at }1\quad\Longleftrightarrow\quad \sum_{p\in E}p^{-1+\delta}<\infty\text{ for some }\delta>0.$$
Divide the genuine tensor series by the mixed one. The log is $2\sum_{p\in E}\sum_{j\ {\rm odd}} |\operatorname{tr}\rho(g_p^j)|^2/(jp^{js})$. Trace-zero elements contribute nothing at odd powers. The first weights are bounded above and away from zero on $E$. The right side of the equivalence gives an analytic log near one. Conversely density zero makes the log $o(\log(1/(s-1)))$ on the real ray by partial summation. Meromorphicity forces order zero for the ratio, hence a local analytic log; subtract the regular higher powers and apply Landau. The genuine tensor series is already meromorphic by Brauer. This criterion kills precisely the abscissa-one construction, not every infinite sparse change. It needs an **external signed reference**, unlike the unchanged self-tensor. Actual finite Galois realizability is stronger: a disagreement in a common finite quotient has positive prime density by Chebotarev. Neither observation proves signed cusp cancellation for the genuine series.

## 5. Replay, scope and handback

[Verifier](../checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py#L1166-L1196) · SHA-256 `71f117429e9f89c9606e1bbd84598b871f143dd915d56aa28a3063ded4bafdc0`. Run `python <verifier> --task all --selftest` in a dedicated Linux working directory with Python 3.12, NumPy, SciPy, SymPy, PARI/GP, clang, ld and g++. Individual tasks: `formal`, `modular` (optionally `--level 2730`), `contour`. A fresh directory regenerates the prime data and segmented degree-six moments (allow several GB). Use only trusted intermediate files and native build caches. The executable accepts no claimed zero or floating LP solution as a certificate.

**Execution [computed].** Both selected modular arrays were regenerated by the sparse-prime path and checked against the discovery-array digests. The integrated run reused these arrays and the authenticated R2 moment and prime data, recomputed the two Sturm HNFs, eigenslices, bounds, interval integrations, winding and exclusions, and finished `PASS all`, **12 rejected mutations**. It was not a fresh resieve of twelve billion terms. Mutations cover recurrence, numerical cutoff, cubic signs, zero-count budget, exterior elimination, moment digest and corrupted lift/response/height at both levels. The general geometric, lattice, analytic and infinite selection arguments are paper proofs; the verifier checks the finite identities and inequalities indicated above.

**List B — proved/certified in scope.** Rank 322 for rational good-2 coherent products; small-core and rank-filtration covering theorems; two finite adaptive drops; unconditional virtual pole below 0.93 and separate residue box below 98; strengthened thin relabeling and the mixed-germ equivalence.

**List A — unresolved.** Subpower intermediate-rank quotient bounds on actual modular cores, uniform Petersson repulsion, the two optimal integral heights, unconditional simplicity/location/residue of the predicted first pair, degree-four holomorphy, and genuine vertical cancellation. No universal archive anchor moves. No inference about the separate central-derivative or converse lanes.

```yaml
completion_record:
  proved: "Good-2 rational T1-mult rank <=322; B+2g core reduction and quotient criterion; two Frey drops; unconditional pole below 0.93 and separate residue >78/4915 below 98; balanced thin-sign obstruction."
  open_assumptions: "Uniform intermediate-rank and Petersson bounds, first-pair identification, and genuine signed cusp cancellation remain open."
  refuted: "Arbitrary-height rational good-prime split families; sufficiency of all even local data plus twisted Sym3/Sym5 analytic divisors in Re s>0."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — excludes all 81 low-zero cancellation patterns unconditionally and isolates intermediate-rank covering obstructions."
  audit_needed: "Independently audit odd-deficit elimination, quotient normalization, spline exterior bounds, winding and moment balancing."
  next_attack: "Optimize companion tests allowing one extra zero orbit, including central and off-axis alternatives, to restrict the first pole."
  deliverables_sha256:
    report: "Self-digest in final handback"
    verifier: "attacks/checks/astra63_w20_r3_t1mult_modular_covering_and_deg10_41959_check.py 71f117429e9f89c9606e1bbd84598b871f143dd915d56aa28a3063ded4bafdc0"
    inbox: "Digest in final handback"
```
