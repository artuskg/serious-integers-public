# A pointwise bound for ordinary 2-torsion in cubic fields

**Theorem 1.** Let $F$ be any extension of $\mathbb Q$ of degree three, $O=\mathcal O_F$ its maximal order, $D=|\operatorname{disc}O|$, and $h_2=|\mathrm{Cl}(O)[2]|$. Here the group is the ordinary ideal class group, and the identity counts. Then
$$
 h_2\ \le\ 2^{2^{700000}}D^{137/500}. \tag{1}
$$
There is no restriction on signature, ramification, index divisors or the Galois group of the normal closure. In particular $h_2\ll D^{0.274}$ with an absolute implied constant.

This paper proof is offered for specialist review. The constant handles a very long initial range. No numerical census could meaningfully test the transition. The proof uses the strategy of relating short ideal generators, integral points and rank described by Bhargava, Shankar, Taniguchi, Thorne, Tsimerman and Zhao [1, §§2–5]. The saving examined here comes from restricting the points *before* applying a spherical bound. A root label already buys the first $v_2(y)$ binary digits of the abscissa. Paying for $t$ more digits, up to a constant, forces a pole contributing at least $2(t+1)$ bits to the height of a difference. We derive both the height and the finite-dimensional packing estimates below.

Write $\log=\log_2$, $\ln$ for the natural logarithm, $N$ for field or ideal norm as appropriate, and $H(\alpha)=\max_\sigma|\sigma\alpha|$ over the three embeddings. Each complex absolute value is the ordinary modulus. Valuations on algebraic closures of local fields are normalized by $v_p(p)=1$, with $|x|_p=p^{-v_p(x)}$. We use the usual ideal theorem for number rings [3, Ch. I, §§3–4]. In $O$ nonzero fractional ideals factor uniquely, norms multiply, $N((a))=|N(a)|$, and the integral prime-ideal valuation of $p$ at $\mathfrak p$ is its ramification index. We never apply these properties to a smaller order.

## 1. From classes to cubic equations

**Lemma 2 (short representatives).** One may select distinct algebraic integers $\alpha$ for the classes being counted with
$$
 (\alpha)=J^2,\qquad N(\alpha)=(NJ)^2>0,\qquad
 H(\alpha)\le H_0=4D^{1/3},\qquad \alpha\notin p^2 O\quad\text{for every prime }p.
$$
Here $J$ is integral and lies in the selected class.

**Proof.** Clear denominators in an ideal representing the class to obtain $I$ with $I^2=(\gamma)$. In $I^{-1}$ seek a nonzero $z$ satisfying
$$
 |\sigma z|\le 2D^{1/6}|\sigma\gamma|^{-1/2}.
$$
Use real coordinates and one ordinary complex plane per complex pair. Passing from conjugate coordinates to real and imaginary parts multiplies the absolute determinant by $1/2$ per pair. The covolume of $O$ is thus $2^{-r_2}\sqrt D$, and that of $I^{-1}$ is $2^{-r_2}\sqrt D/NI$ by index after clearing denominators. The box of intervals and disks has volume $2^{r_1}\pi^{r_2}8\sqrt D/NI$, since $|N\gamma|=(NI)^2$. This exceeds eight covolumes for both $(r_1,r_2)=(3,0),(1,1)$. Half the body has volume greater than a fundamental cell. Two of its points coincide modulo the lattice, and their nonzero difference works by convex symmetry.

Take $J=zI\subset O$, $\alpha=\pm\gamma z^2$. Odd degree permits the sign giving positive norm. The box gives the house bound without balancing units. If $\alpha\in p^2O$, then at every $\mathfrak p\mid p$ the exponent of $J$ is at least $e_{\mathfrak p}$. Replace $(J,\alpha)$ by $(J/p,\alpha/p^2)$. This keeps the ideal integral, preserves the class and divides its norm by $p^3$. Termination follows. Halving the valuations of $(\alpha)$ recovers $J$, proving injectivity. A rational $\alpha$ is a positive integer whose cube is a square, so it is a square and $J$ is principal. $\square$

Distinct integers of $O$ have house distance at least one by their difference norm. Disjoint open balls of radius $1/2$ in this norm give
$$
 h_2\le(1+2H_0)^3\le729D.
$$
If $U=\log D<2^{650000}$ then $\log(729D)<10+2^{650000}<2^{700000}$, proving (1). From here on $U\ge2^{650000}$, **including equality**.

**Lemma 3 (projection and shells).** At most $2^9D^{1/6}$ projections suffice. Each nonzero projection supplies one irreducible cubic equation.

**Proof.** Give the real vector space squared norm $\sum_\sigma|\sigma z|^2$, counting both conjugates. The two complex-plane coordinates now each scale by $\sqrt2$, so the metric covolume is $\sqrt D$. The vector $1$ is primitive since $O\cap\mathbb Q=\mathbb Z$. Its length is $\sqrt3$. Complete it to a lattice basis and project orthogonally off it, subtracting $\operatorname{Tr}(z)/3$. The projected rank-two lattice has area $\sqrt{D/3}$ by base times height.

For any nonzero projected vector of length $q$, its integral lift $\beta$ generates $F$ by primeness of degree. Its power-basis determinant gives
$$
 \prod_{i<j}|\beta_i-\beta_j|^2=D[O:\mathbb Z[\beta]]^2
$$
by change of basis, where $\beta_i$ are the conjugates. Each difference has magnitude at most $2q$. In fact the sum of their squares in modulus is $3q^2$ by centering, so their squared product is at most $q^6$. We use only $u\ge D^{1/6}/2$ for the shortest length $u$.

A shortest vector is primitive. Reduce a completing vector modulo it, so its parallel component $c_0$ satisfies $|c_0|\le u/2$. Its transverse length is $v=\sqrt{D/3}/u$. Minimality gives $v\ge\sqrt3\,u/2$. The second minimum is $\sqrt{v^2+c_0^2}$, since a single row step has been reduced and two or more steps cost at least $2v$. This argument allows arbitrary skew. In radius $T=\sqrt3 H_0$ count rows and then row points to get
$$
 (1+2T/v)(1+2T/u)
 \le 1+(32+16\sqrt3+192\sqrt3)D^{1/6}<2^9 D^{1/6}. \tag{9}
$$
Here the product term uses $uv=\sqrt{D/3}$.

For a nonzero image choose one integral lift $\beta$ with $|\operatorname{Tr}(\beta)/3|\le1/2$. Its fiber has $\alpha=x+\beta$ with $x\in\mathbb Z$, as the kernel on $O$ is $\mathbb Z$. Take the positive ordinate $y=NJ$. Then
$$
 P=(x,y),\qquad y^2=f(x),\qquad f(X)=N(X+\beta)=X^3+aX^2+cX+e.
$$
The polynomial is monic integral and irreducible. The projective curve $E$ is nonsingular with origin $\mathcal O$ at infinity. Distinct selected points in a fiber have distinct $x$.

Set $l=\lceil\log H(\alpha)\rceil$, $B=2^l$. Thus $B/2<H(\alpha)\le B$. The differences of conjugates are unchanged by translation, so
$$
 D\le|\operatorname{disc}f|=D[O:\mathbb Z[\beta]]^2\le (2H(\alpha))^6\le(2B)^6.
$$
Consequently
$$
 2^{600000}\le U/6-1\le l\le U/3+3,\qquad
 |x|\le B+1/2,\qquad |\beta_i|\le 2B+1/2\le3B.
$$
The abscissa bound follows by taking the trace mean. $\square$

## 2. Rank with ordinary classes

**Lemma 4 (descent).** Let $S$ be the rational primes dividing $2\operatorname{disc}f$, $w=|S|$, and $\rho=\operatorname{rank} E(\mathbb Q)$. Then
$$
 \rho\le\log h_2+3+3w. \tag{10}
$$

**Proof.** Use the chord and tangent law on a nonsingular Weierstrass cubic with origin its point at infinity [4, III §2]. The Mordell–Weil theorem [4, VIII, Theorem 4.1] gives finite generation for this elliptic curve over the number field $\mathbb Q$. A finite point of order two would have $y=0$, impossible by irreducibility. Thus the quotient by doubling has size $2^\rho$.

Send $\mathcal O$ to $1$ and $(x,y)$ to $x+\beta$ modulo $F^{\times2}$. For a nonvertical line $Y=L(X)$, evaluate the monic cubic $f-L^2$ at $-\beta$. The product of the three $x_i+\beta$ is $L(-\beta)^2$, with tangent multiplicities. Vertical lines give the same squareclass twice and the identity at infinity. The inverse point has the same class, proving the homomorphism including the identity cases.

Doubles lie in the kernel. Conversely, write $x+\beta=r^2$, choosing the sign so that $N(r)=-y$. The three conjugates $r_i$ have rational elementary symmetric functions $s_1,s_2,s_3$. With $V=X-x$,
$$
 \prod_i(V+r_i^2)-(s_3-s_1V)^2
 =V^3-2s_2V^2+s_2^2V=V(V-s_2)^2.
$$
The line passes through $-P$ and is tangent at $(x+s_2,s_3-s_1s_2)$, whose double is $P$, also when $s_2=0$ gives a flex. The origin halves itself.

Outside $S$, $v_p(x)<0$ implies $2v_p(y)=3v_p(x)$ by monicity. Every $x+\beta_i$ then has that same even valuation $v_p(x)$. For integral $x$ the roots remain distinct modulo $p$, so at most one valuation is positive and the sum is $2v_p(y)$. There is no ramification factor here since $p\nmid D$ by Lemma 3. Equivalently all reduced roots lift in an unramified extension by simple-root lifting. Thus at most three parity bits per prime of $S$ remain, including every index prime.

On the squareclasses with even valuations everywhere, $(z)=A^2\mapsto[A]$ is well defined and onto $\mathrm{Cl}(O)[2]$ by the definition of ordinary principal ideals. The kernel consists of units modulo unit squares, since an element squaring to a unit is a unit. Dirichlet's unit theorem [3, I §7] gives free rank $r_1+r_2-1$ and the torsion is $\{\pm1\}$ by a real embedding. Hence the unit quotient has order $8$ or $4$. For the upper bound alone, the logs of the archimedean moduli lie in the weighted sum-zero hyperplane and form a discrete subgroup there, since bounded logs bound the house and hence give finitely many integers. Its rank is at most the dimension by reducing modulo independent vectors in its span. The kernel is finite and thus consists of real roots of unity under a real embedding. Multiplying the bounds yields (10). $\square$

## 3. Local partitions

Work within a fixed projection and shell. Record $m_p=v_p(y)$ for every $p\in S$. At each such prime number the three roots of $f$ in $\overline{\mathbb Q}_p$ once. Record one with maximum $d_i=v_p(x+\beta_i)$, resolving ties by the numbering.

**Lemma 5 (digits supplied by a root).** At fixed $m=m_p$ and root label all abscissae agree modulo $p^m$.

**Proof.** A factor $F_{\mathfrak p}$ of $F\otimes\mathbb Q_p$ has $ef$ embeddings for ramification index $e$ and residue degree $f$ [3, II, local degree and decomposition theorems]. Indeed the completion of $O$ at $p$ splits into the local integer rings by the Chinese remainder theorem. Reduction of each free $\mathbb Z_p$-summand modulo $p$ has a filtration of length $e$ with residue dimension $f$, hence rank $ef$. Separability gives that many embeddings and the unique extension of the absolute value gives the same normalized valuation in each. If $\operatorname{ord}_{\mathfrak p}(J)=h$, these entries are all $2h/e$. Thus $\sum_i d_i=2m$ and $\min_i d_i<2$ by Lemma 2. We claim
$$
 \left\lceil\max_i d_i\right\rceil\ge m. \tag{11}
$$

* For unramified degrees $1+1+1,1+2,3$, all entries are even integers and at least one vanishes. The other two sum to $2m$.
* A ramified quadratic component and a linear one give $k,k,2h$ with nonnegative integers $k,h$, so $m=k+h$. If either is zero the maximum suffices. Otherwise $k=1$, hence $2h\ge k+h$.
* Total ramification gives three copies of $2h/3$, where $m=h=0,1,2$. Their ceilings are respectively $0,1,2$.

This exhausts degree three including wild $2,3$. The ultrametric inequality through the common root gives a lower bound for $v_p(x_1-x_2)$ by the smaller of the two maxima. This valuation is integral, so (11) applies even at fractional endpoints. $\square$

For distinct selected points write $\Delta=P_1-P_2$. Then
$$
 s=(y_1+y_2)/(x_1-x_2),\qquad x(\Delta)=s^2-a-x_1-x_2.
$$

**Lemma 6 (odd primes).** At an odd $p\in S$ at most twelve labels including the root, at fixed $m$, ensure that $\Delta$ reduces to a smooth point or infinity on this equation.

**Proof.** Write $u=y/p^m$. Split its nonzero residues into the two halves of $1,\ldots,p-1$ to separate negatives. Now $v_p(s)=m-v_p(x_1-x_2)\le0$. A negative value forces a pole. At equality with $m=0$ the two abscissae differ modulo $p$ and both ordinates are units. The reduced chord through $P_1,-P_2$ already has two distinct smooth intersections. A singular third intersection would count at least twice in the monic cubic obtained by line substitution, which is impossible.

Suppose $m>0$. If no pair has $v_p(x_1-x_2)=m$, there is only the pole case. Otherwise choose one abscissa $x_0$ in this single-prime part before further splitting. All abscissae agree with it mod $p^m$. Taylor expansion about $x_0$ for a pair attaining equality gives $p^m\mid f'(x_0)$ since both values are multiples of $p^{2m}$ and the quadratic and cubic terms vanish modulo $p^{2m}$. Put
$$
 z=(x-x_0)/p^m,\quad A=3x_0+a,\quad J_0=f'(x_0)/p^m,\quad K=f(x_0)/p^{2m}.
$$
Reduction after division by $p^{2m}$ gives $u^2=Az^2+J_0z+K$ in $\mathbb F_p$.

For unit slope, $x(\Delta)\equiv x_0$ is equivalent to $s^2=A$ in this field. Zero and nonsquare $A$ are excluded. For nonzero square $A$, fix $\lambda^2=A$ and record whether $u=\lambda z+J_0/(2\lambda)$. If $s^2=A$, use $u_1+u_2=s(z_1-z_2)\ne0$ in the difference of the conic equations to get
$$
 u_1=sz_1+J_0/(2s),\qquad u_2=-sz_2-J_0/(2s).
$$
Exactly one satisfies the recorded equality for either choice of $\lambda$, since both are units and $p$ is odd. Thus in a common part $x(\Delta)$ avoids $x_0$, the only possible repeated root, as $f(x_0)=f'(x_0)=0$ modulo $p$ and the degree is three. This includes a triple root in characteristic three. There are at most $3\cdot2\cdot2$ labels. Intersecting the partitions multiplies the upper bounds without any independence assumption. $\square$

**Lemma 7 (paid dyadic congruence).** Put $t=\lfloor l/12\rfloor$. At $2$, record the odd part $y/2^{m_2}$ modulo four and the residue of $x$ modulo $2^{m_2+2+t}$. For a fixed $m_2$, the number of labels including the root is at most $3\cdot2\cdot2^{2+t}$. Indeed Lemma 5 already fixes $x\bmod 2^{m_2}$ after the root choice. The two scaled odd ordinates have sum of valuation exactly one. Hence $v_2(s)\le-1-t$, and the other terms of the abscissa are integral, giving
$$
 \log|x(\Delta)|_2\ge 2(t+1)>l/6. \tag{12}
$$
This covers $m_2=0$ as well. At primes outside $S$ the equation has good reduction.

**Lemma 8 (real separation).** Record a root nearest to $x$ in complex modulus, with fixed tie rule. The minimum distance lies in $[B^{-2},B]$ by the nonzero integral product and the upper bounds for the other two factors. Record its interval $(d/2,d]$ for $d$ a power of two. Cut the interval of radius $d$ centered at the real part of that root into $2^{65}$ cells of width $2^{-64}d$, assigning endpoints once. There are at most $3(3l+1)2^{65}\le2^{71}(l+1)$ choices. Of the three distances one exceeds $B/2$ and both others exceed $d/2$, even when the nearest roots are a complex conjugate pair. Thus $y_i>(d/2)\sqrt{B/2}$. The positive ordinates add, and distinct abscissae in a common cell differ by at most $2^{-64}d$. Consequently $s^2\ge2^{127}B$ and
$$
 |x(\Delta)|\ge 2^{127}B-9B-2B-1\ge2^{125}B. \tag{13}
$$

## 4. A height in the original coordinates

**Lemma 9 (quadraticity).** Use $x(\mathcal O)=\infty$ and $h(X:Z)=\sum_v\log\max(|X|_v,|Z|_v)$ for a nonzero rational lift. The product formula makes this the log of the maximum of the coprime integral coordinates in modulus. In particular $h(\infty)=0$. Then
$$
 q(P)=\lim_{j\to\infty}4^{-j}h(x(2^jP))
$$
is a nonnegative quadratic form, twice the convention with a factor $1/2$ in the canonical height. It is squared norm in a real Euclidean space of dimension at most $\rho$ after quotienting out the null space.

**Proof.** The duplication formula follows from $f'^2-4f(a+2X)$ in the numerator. On homogeneous coordinates the lift is
$$
 \mathcal D(X,Z)=
 (X^4-2cX^2Z^2-8eXZ^3+(c^2-4ae)Z^4,\quad
 4Z(X^3+aX^2Z+cXZ^2+eZ^3)).
$$
At infinity the first coordinate is one on $(1,0)$, at a finite root the numerator is $f'^2$. These tests exclude a common projective zero in characteristic zero and modulo every prime outside $S$. For the sup norm the local error $\log\|\mathcal D(V)\|_v-4\log\|V\|_v$ is invariant under scaling, bounded on the compact unit shell, and zero outside $S$ at finite places. Summing the errors with weights $4^{-j-1}$ proves existence and $q(P)=h(x(P))+O_f(1)$. One must iterate on a common rational lift at every place. Only finitely many local limits can be nonzero for a fixed lift. Also $q(2P)=4q(P)$.

For abscissae $u,v$ the unordered sum and difference abscissae are the roots on the projective line of the quadratic with coefficients
$$
 \big((u-v)^2,\;-2[(u+v)(uv+c)+2auv+2e],\;(uv-c)^2-4e(u+v+a)\big).
$$
Indeed the two chord numerators over $(u-v)^2$ are $M\pm2y_1y_2$ with $M=f(u)+f(v)-(a+u+v)(u-v)^2$. Expanding $M$ gives the bracket, and $M^2-4f(u)f(v)$ is $(u-v)^2$ times the last coefficient. Homogenize in the two arguments separately to bidegree $(2,2)$. On the finite diagonal the middle term is $-4f(u)$ and the last is the duplication numerator. The roots are infinity and the duplication abscissa, allowing two infinities when $f(u)=0$. At one infinity the triple is $(1,-2v,v^2)$ in the other finite coordinate $v$, and at two infinities it is $(0,0,1)$. Thus there is no base point in characteristic zero or away from $S$.

By the same compact unit-shell argument in the two inputs the height of the triple is $2h(u)+2h(v)+O_f(1)$. As a product of linear forms its height is also the sum of the two root heights up to an absolute bounded error. For this assertion normalize the factors locally to sup norm one. Their reductions have nonzero product at finite places, and compactness bounds the real product norm above and away from zero. This also treats infinite roots. Apply the resulting equality to $2^jP,2^jQ$ and divide by $4^j$ to obtain
$$
 q(P+Q)+q(P-Q)=2q(P)+2q(Q).
$$
The symmetric polarization $b(P,Q)=(q(P+Q)-q(P-Q))/4$ satisfies $b(P+R,Q)+b(P-R,Q)=2b(P,Q)$ by this identity. Interchange $P,R$ and use oddness in the first argument to deduce additivity. Also $b(P,P)=q(P)$. Torsion is killed, and the matrix on a free basis is positive semidefinite over the reals by rational density. Quotient by its radical. Conversely $q(P)=0$ implies bounded rational abscissa heights along all doubles, so some doubles repeat and $P$ is torsion. No regulator estimate is involved. $\square$

**Lemma 10 (uniform bounds within a part).** For distinct points having all labels equal,
$$
 q(P_i)\le l+5,\qquad
 q(\Delta)\ge l-1-\frac{101+32l}{3\cdot4^{12}}+l/6. \tag{14}
$$

**Proof.** The finite local limits for the original lift $(x_i,1)$ are nonpositive by integrality of every iterate. For the difference choose $(x(\Delta),1)$ afresh. At a pole a locally normalized pair reduces to $(1:0)$ and stays there without a common factor, including at $2$. At an odd prime with smooth affine reduction, a zero ordinate modulo $p$ gives a unit numerator $f'^2$ modulo $p$ and hence infinity. A nonzero ordinate gives unit denominator and the tangent construction modulo $p$. The tangent has multiplicity at least two at the smooth point, so a distinct singular residual intersection of multiplicity at least two is impossible. Reflection preserves smoothness. These cases persist by induction. Lemmas 6–7 and good reduction cover all primes. Homogeneity therefore gives the exact finite limit $\log\max(1,|x(\Delta)|_p)$ at each prime, irrespective of minimality of the model.

At the real place let $A(X,Z)=(X/B,Z)$. Then $A\mathcal D A^{-1}=B^3\mathcal D'$ where $\mathcal D'$ has cubic coefficients $a/B,c/B^2,e/B^3$ of magnitudes at most $9,27,27$ by Lemma 3. Iteration contributes the factor $B^{4^j-1}$. The final change of norm costs at most a factor $B$ before taking the scaled logarithm, so the real limit is $l$ plus the limit for $\mathcal D'$ at $(x/B,1)$.

For $L=\|(X,Z)\|_\infty$,
$$
 2^{-101}B^{-32}L^4\le\|\mathcal D'(X,Z)\|_\infty\le2^{12}L^4.
$$
The upper bound follows from the coefficient sums $1+54+216+729+972$ and $4(1+9+27+27)$. For the lower bound the two quartics times each of the four cubic monomials give the eight rows of the degree-seven Sylvester matrix. The absolute resultant before scaling is $4^4|\operatorname{disc} f|^2$ by multiplying the numerator at infinity and the three roots, since $\prod f'(\xi)^2=(\operatorname{disc}f)^2$. After scaling it is $256|\operatorname{disc} f|^2/B^{12}$. Even the entry denominator bound $B^4$ gives a nonzero determinant of magnitude at least $B^{-32}$. Each cofactor is at most $7!2^{84}<2^{97}$. Invert on the vector of monomials, one of whose pure powers has magnitude $L^7$, to get $L^7\le8\cdot2^{97}B^{32}L^3\|\mathcal D'\|_\infty$. The zero input is trivial.

For $R=|X/Z|\ge2^{15}$,
$$
 54/R^2+216/R^3+1701/R^4<1/2,\qquad 9/R+27/R^2+27/R^3<1.
$$
The first output has magnitude at least $|X|^4/2$ and the second at most $8|X|^3|Z|$. The ratio remains at least $R/16$, with infinity fixed. Starting at (13) after scaling gives at least twelve steps with error $\ge-1$, since $125-4\cdot12\ge15$. The initial log norm is nonnegative. Thus the real lower bound is at least $l-1/3-(101+32l)/(3\cdot4^{12})$. Add (12) and relax $-1/3$ to $-1$. For the original points the initial log norm is at most one and the upward errors cost at most $12/3$. This proves (14). $\square$

**Corollary 11.** In a common part there is an injection into the unit sphere in $\mathbb R^{\rho+1}$ with off-diagonal inner products at most
$$
 s_0=5/12+1/65536. \tag{15}
$$
Indeed pad the vectors of Lemma 9 to dimension $\rho$, adjoin the nonnegative coordinate $\sqrt{l+5-q(P)}$, then divide by $\sqrt{l+5}$. Before the division squared distances can only increase. The lower bound in (14) minus $2(1-s_0)(l+5)$ is affine of slope $47/1572864$ and value $403383000475/50331648$ at $l=2^{28}$. It is positive on the full range. This rules out coincident torsion cosets inside a part, and covers rank zero.

## 5. A finite spherical inequality

**Lemma 12.** For every integer $n\ge1$, a set of unit vectors in $\mathbb R^n$ with all distinct-pair inner products at most $s_0$ has size at most
$$
 2^{\,2^{46}+0.2902n}. \tag{16}
$$

**Proof.** It suffices to bound any nonempty finite subset of size $K$. For $n<2^{44}$ distances exceed one so disjoint half-balls fit in the ball of radius $3/2$. Thus $K\le3^n<2^{2^{46}}$. For $n\ge2^{44}$ use normalized surface measure. Slicing at a coordinate $x$ gives weight proportional to $(1-x^2)^{(n-3)/2}$, from cross-section radius $\sqrt{1-x^2}$ to power $n-2$ and meridian stretch $(1-x^2)^{-1/2}$. Write $p_i$ for the orthonormal polynomials of positive leading coefficient in this probability measure.

**Projection kernels.** Take the orthogonal complement of degrees through $i-1$ inside polynomial restrictions through degree $i$ on the sphere, of dimension $h_i$. Its projection kernel is the sum of products of an orthonormal basis, hence positive semidefinite and rotation invariant. For fixed pole it is a polynomial in the scalar product of degree at most $i$. Indeed averaging transverse monomials kills odd powers and replaces total even transverse degree $2k$ by a constant times $(1-x^2)^k$. The same averaging shows $x^i$ cannot be represented by lower degrees, so $h_i>0$. The kernel at a pole is orthogonal to lower powers, has constant diagonal $h_i$ by trace, and has squared norm $h_i$ by projection. The polynomial $p_i$ has $i$ interior sign changes, since otherwise the product of its sign-change factors gives a lower-degree test with nonzero integral against it. Thus $p_i(1)>0$. The kernel equals $\sqrt{h_i}\,p_i$ and $p_i(1)=\sqrt{h_i}$. Each $p_i$ consequently defines a positive semidefinite kernel. Monomial counting gives $\sum_{i=0}^m h_i\le {n+m\choose m}$.

**Jacobi coefficients.** Symmetry and orthogonality give $xp_i=b_ip_{i+1}+b_{i-1}p_{i-1}$ with $b_{-1}=0$ and other coefficients positive. For the weight $w$ above,
$$
 w^{-1}((1-x^2)w P')'=(1-x^2)P''-(n-1)xP'
$$
is symmetric by integration by parts with vanishing boundary term. It preserves degrees, hence each monic orthogonal polynomial is an eigenvector of eigenvalue $-i(i+n-2)$ by leading terms. Comparing degrees $i-2$ gives coefficient $d_i=-i(i-1)/(2(2i+n-4))$, setting $d_0=d_1=0$. In the monic recurrence the lower coefficient is $d_i-d_{i+1}$ for $i\ge1$. By taking the inner product against the preceding monic polynomial it is the ratio of consecutive squared norms, hence $b_{i-1}^2$. Simplifying gives
$$
 b_i^2=\frac{(i+1)(i+n-2)}{(2i+n-2)(2i+n)}.
$$

**Finite window.** Put $a_0=5003/100000$, $b'=50029/10^6$, $m=\lfloor a_0 n\rfloor$, $L_0=2^{20}$. The symmetric truncation to indices $0,\ldots,m$ has a positive unit top eigenvector $v$ with eigenvalue $\lambda$. Absolute values do not decrease the Rayleigh quotient, and a zero in a nonnegative maximizer forces zero neighbors by the eigenvalue equation, contradicting unit norm. Since $(a_0-b')2^{44}>L_0+3$, we have $m-L_0-2>b'n$. On the last $L_0-1$ edges the numerator factors of $b_i^2$ exceed $b'n,(1+b')n$ and the denominator factors are at most $(1+2a_0)n$. Testing a flat unit vector on the last $L_0$ coordinates gives
$$
 \lambda\ge 2(1-1/L_0)\frac{\sqrt{b'(1+b')}}{1+2a_0}>s_0+2^{-16}.
$$
The square of this lower expression minus $(s_0+2^{-16})^2$ is $402203502183981209/119749878819186146279424$.

**Subtraction and the diagonal.** Put $J=\sum_{i=0}^m v_i p_i$, $G(x)=(x-s_0)J(x)^2$. The recurrence leaves just one extra term,
$$
 (x-s_0)J=(\lambda-s_0)J+b_m v_m p_{m+1}.
$$
The kernel $J$ is positive semidefinite. Products of such kernels are positive semidefinite by tensoring their feature maps. The integral of $J^2$ at each pole is $\sum v_i^2=1$. For the tensor feature map of $J^2$, its mean therefore has inner product one with every feature vector and squared norm one. Subtracting this mean realizes $J^2-1$ as a Gram kernel. Thus
$$
 G-(\lambda-s_0)=(\lambda-s_0)(J^2-1)+b_m v_m J p_{m+1}
$$
is positive semidefinite. Summing over ordered pairs and using the off-diagonal sign gives $(\lambda-s_0)K^2\le K(1-s_0)J(1)^2$. Cauchy–Schwarz bounds $J(1)^2$ by $\sum h_i$, so
$$
 K\le\frac{1-s_0}{\lambda-s_0}{n+m\choose m},\qquad
 \frac{1-s_0}{\lambda-s_0}<2^{16}.
$$
The $m$th term of $(1+a_0)^{n+m}$ and $m\le a_0 n$ give
$$
 {n+m\choose m}\le(1+a_0)^n((1+a_0)/a_0)^m
 \le\big((1+a_0)^{1+a_0}/a_0^{a_0}\big)^n<2^{0.29015n}.
$$
The last comparison is exactly $105003^{105003}<2^{29015}5003^{5003}100000^{100000}$. A short alternative certificate uses the log series in §7, yielding entropy between $0.290136956189$ and $0.290136956190$. The extra 16 bits fit inside $2^{46}$, proving (16) also at the join. $\square$

## 6. Counting all the parts

**Lemma 13 (costs).** Set $T'=2^{19}$ and $r=0.2902$. Within one shell of one nonzero projection the log count is at most
$$
 r\log h_2+t+(9+28+7)l/T'+2^{46}+73+\log(l+1).
$$

**Proof.** The support satisfies $\sum_{p\in S}\log p\le6l+7$ by Lemma 3. There are at most $2^{T'}$ primes with $\log p\le T'$, and at most $(6l+7)/T'$ others in $S$. Thus $w\le7l/T'$ because $T'2^{T'}+7\le l$. Also $1\le y\le B^{3/2}$.

| Choice | Upper cost in bits | Reason |
|---|---:|---|
| Small prime valuation list | $l/T'$ | $2^{T'}\log(2l+1)$ suffices since each $m_p\le3l/2$. |
| Large prime valuation list | $8l/T'$ | For $k$ positions, total at most $M=\lfloor3l/(2T')\rfloor$. A slack variable gives $\binom{k+M}{M}\le2^{k+M}$ with $k+M\le(7.5l+7)/T'$. |
| All finite labels after valuations | $28l/T'+2+t$ | $12^{w-1}\cdot24\cdot2^t\le2^{4w+2+t}$ by Lemmas 6–7. |
| Real labels | $71+\log(l+1)$ | Lemma 8. |
| Points left in a part | $2^{46}+r\log h_2+7l/T'$ | Lemma 12 in dimension $\rho+1$ and $r(4+3w)\le7l/T'$ by (10). |

For the first row $T'2^{T'}\cdot600002<2^{600000}$ suffices at $l=2^{600000}$. The ratio $\log(2l+1)/l$ decreases because $\ln(1+z)>z/(1+z)$ for $z>0$ by integration. The large-list inequality uses $l\ge14$ and includes zero positions. For the last row $r(4T'+21l)\le7l$ holds at the same cutoff and the left slope is smaller. This proves the claim without a divisor-function loss. $\square$

**Conclusion of Theorem 1.** Write $L=U/3+3\le0.335U$. There are at most $U+4$ shell indices by Lemma 3. Use $t\le U/36+1/4$, multiply the upper count by (9) and the shell count, then double the resulting expression, which is at least one, for the possible rational class. The fixed and logarithmic costs obey
$$
 2^{46}+73+9+1+1/4+\log(L+1)+\log(U+4)
 <2U/T'\le6L/T'.
$$
Indeed both logarithms are at most $1+\log U$. At $U=2^{650000}$ the resulting left side is below $2^{47}$ and the right comparison $2U/T'$ exceeds that. The ratio of the majorant to $U$ decreases thereafter. Now $1/6+1/36=7/36$ and $9+28+7+6=50$, so
$$
 (1-r)\log h_2\le c_* U,\qquad
 c_*=\frac7{36}+\frac{50\cdot0.335}{2^{19}}=\frac{3670619}{18874368}.
$$
In particular
$$
 (1-r)\frac{137}{500}-c_*=\frac{12987137}{1474560000000}>0,\qquad
 \frac{c_*}{1-r}=\frac{2294136875}{8373141504}<0.273987591624.
$$
Division is legitimate since $1-r=3549/5000>0$. Together with the initial packing bound this proves (1). $\square$

## 7. Numerical comparison and sources

The exponent in [1] is a useful normalization test. Theorem 1.1 of arXiv:1701.02458v1 and its following paragraph give the power saving and the cubic specialization. Theorem 5.1 (1)–(2) treats elliptic curves over $\mathbb Q$ in integral Weierstrass form, with exponential rank factor $\exp((\beta+\varepsilon)\operatorname{rank}E)$ and a discriminant factor $|\operatorname{Disc}E|^\varepsilon$. For $\alpha=\sqrt3/2$, write
$$
 x=\frac{1-\alpha}{2\alpha}=\frac1{\sqrt3}-\frac12,\qquad
 \beta=(1+x)\ln(1+x)-x\ln x,\qquad H=\beta/\ln2.
$$
The rank contribution $\exp(\beta\log_2 h_2)$ is $h_2^H$. Thus the field exponent in §5.1 (4) is $1/(6(1-H))$, with an additional arbitrary positive $\varepsilon$. In particular [1] gives $h_2\ll_\varepsilon D^{1/(6(1-H))+\varepsilon}$ uniformly over cubic fields for each fixed $\varepsilon>0$. The changes of epsilon when dividing through are valid by continuity at $1-H>0$.

For precision, reduce positive rational log arguments by powers of two to $1\le z\le2$. With $v=(z-1)/(z+1)$, integrate the geometric series for $2/(1-v^2)$ to get
$$
 0\le\ln z-\sum_{j=1,3,\ldots,71}2v^j/j
 \le 2v^{73}/(73(1-v^2)).
$$
Bracket $1/\sqrt3$ between consecutive multiples of $10^{-30}$ by squaring. Subtract $1/2$ and bound both log terms outward, respecting the negative log of $x$. This gives
$$
 0.401413546085<H<0.401413546086,\qquad
 0.278433742656<1/(6(1-H))<0.278433742657.
$$
The difference from $137/500$ exceeds $0.004433742656$ before epsilon. This compares powers only. The constants do not give an effective crossover with [1].

One can locate the saving by removing the $t$ extra bits in Lemma 7. In the limiting calculation the angle parameter then tends to $1/2$, in place of $1-(1+1/6)/2=5/12$. To justify this diagnostic, for any fixed $k$ replace the real cell width by $2^{-(64+4k)}d$. This costs only $4k$ further fixed bits and gives at least $k$ large-ratio steps, leaving coefficient error $32/(3\cdot4^k)$ in (14). Let $U$ grow with $k,T'$ fixed, then allow $k,T'$ to grow. The list and support slopes vanish as $T'$ grows. In Lemma 12 the flat-window lower expression approaches $2\sqrt{a(1+a)}/(1+2a)$ for degree fraction $a$ by first choosing a sufficiently long fixed window and then taking the dimension large. Smaller dimensions cost a fixed constant by packing. Equating this expression to $1/2$ gives $a=x$ above. For any $a>x$ sufficiently close, take the window and $k$ large enough for a strict positive gap. The entropy then approaches $H$ as $a$ decreases to $x$. Thus the zero-investment limiting price is precisely $1/(6(1-H))$. Simply erasing the cost while keeping (15) would be invalid. The proof of (1) uses the finite estimates only.

**References.**

1. M. Bhargava, A. Shankar, T. Taniguchi, F. Thorne, J. Tsimerman and Y. Zhao, *Bounds on 2-torsion in class groups of number fields and integral points on elliptic curves*, [J. Amer. Math. Soc. 33 (2020), 1087–1099](https://doi.org/10.1090/jams/945). Formula references above are to [arXiv:1701.02458v1](https://arxiv.org/abs/1701.02458v1), pp. 1, 7–8. Journal metadata confirmed. Correspondence of the typeset equations remains unchecked.
2. D. Bonolis, *On the 2-torsion in class groups of number fields*, [arXiv:2511.21899v3](https://arxiv.org/abs/2511.21899v3), Theorem 1.1. For $[K:\mathbb Q]=n\ge5$ this gives $h_2(K)\ll_{n,\varepsilon}D_K^{1/2-1/(2n)-\delta_K+\varepsilon}$ for every $\varepsilon>0$, with $\delta_K\ge1/(28n)-3/(28n(n-1))$. It does not cover degree three.
3. J. Neukirch, *Algebraic Number Theory*, translated by N. Schappacher, Grundlehren 322, Springer, 1999. Ideal factorization, Dirichlet units, completions and ramification.
4. J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Graduate Texts in Mathematics 106, Springer, 2009. Group law and Mordell–Weil theorem.

For executable arithmetic, boundary examples and scope of the comparison see [the accompanying review](review.md) and [environment](environment.txt).

<details>
<summary>Scope and verification record</summary>

### 1. LOAD-BEARING PROVED

Theorem 1 is a paper proof for every cubic field with ordinary classes and absolute maximal-order discriminant. The finite checks provide supplementary evidence. No formal certificate or priority claim is made.

### 2. CONDITIONAL / PARTIAL / NUMERIC

Independent human review remains open. The comparison uses the specified preprint versions. The journal text and exhaustive coverage of later results are unverified.

### 3. HUNCHES & UNEXPLORED BRIDGES

None.

### 4. FAILED / REFUTED / NEGATIVE REGISTER

The nearest-root conclusion fails for the imprimitive pattern (2,2,2). Charging twice for the dyadic digits or lowering the target to 0.27398759 makes this budget insufficient.

### 5. DO-NOT-REDO & KILL CRITERIA

Recompute the margin if the local price, angle, dimension or support estimate changes. Stop this proof if the pre-division margin is nonpositive. A narrow-class conclusion requires a separate comparison.

```yaml
completion_record:
  schema: v2
  exec: false
  proved: "Paper proof for every cubic field, ordinary 2-torsion at most 2^(2^700000) D^(137/500), D absolute maximal-order discriminant."
  open_assumptions: "Specialist review pending. Bibliographic comparison uses preprints, journal formula parity unverified."
  hunches: []
  refuted: "Imprimitive nearest-root assertion and sufficiency of the doubled or shaved budgets."
  do_not_redo: "Reject a nonpositive exponent margin. Keep ordinary classes throughout."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Cubic pointwise count from Lemmas 5 to 13, requiring primitive square ideals and excluding the imprimitive triple."
  audit_needed: "Independent review of local separation, height iteration and finite spherical estimate."
  next_attack: "Attempt to break the paid congruence on an index-divisible cubic."
  deliverables_sha256:
    arithmetic: "check.py aa3a14a188d486044e7bfa48738f090e836d3eb21dabec33178c6ee7747b0bc9"
    boundaries: "check_edges.py f17bcb73e1e87f90e3dc38faf4a523c7d33616a0eb80063002363993415d8f87"
    arithmetic_runs: "expected.txt ccc3b8ec890431f3302ecae121d4651e1c689a1568cbbe8428c87c12d058d6a5"
    boundary_run: "edges.expected.txt 4f5fdf163820cdd3cadda44c05912ea6f4013c856217a1b31cc4a82614dc063e"
```

</details>
