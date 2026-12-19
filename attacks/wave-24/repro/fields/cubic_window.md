# A wider window for totally real cubic fields

For a totally real cubic field $E$ of discriminant $D$, let $h$ be the size of the ordinary class group’s 2-torsion subgroup. Under the standard inputs below, as $D$ tends to infinity,

$$h \le D^{0.26088+o(1)}.$$

The argument counts close pairs of trace-zero points. A centered covering controls the boxes spanning three dimensions. A different estimate for planar boxes uses marked products and elliptic curve heights. The distinction matters because the two bounds respond differently to the window width.

Write d=D. This is asymptotic. No effective threshold or uniform small-D coefficient is asserted. Logs are natural unless specified. Constants are absolute. Grant the standard square-ideal-class theorem for the different, global and local class field theory including the conductor-discriminant identity, lattice minima theorems, the prime number theorem, basic elliptic curve descent, minimal models, local reduction and formal groups, the canonical height theorem, and the fixed-angle spherical code upper bound stated  We use the convention that a code parameter bounds the signed inner products from above.

## 1. Simultaneous selection

Write O for the ring of integers and d\_E for the different. Squareclasses S of even finite valuations have dimension r1+r2+log\_2 h by the ideal map and units. Take delta with (delta)d\_E an ideal square, adjusting by S to be positive at two and negative at one. Indeed if S has only constant signs, its positive subgroup has dimension 2+log\_2 h. Map it to dyadic unit squareclasses modulo the unramified lines. At v above 2 the local Hilbert space has dimension \[E\_v:Q\_2\]+2, units have codimension one and annihilator the unramified unit line by the norm criterion. Thus the quotient sum is nondegenerate of dimension 3. By reciprocity the image is totally isotropic. Its kernel has dimension log\_2 h by the ordinary everywhere unramified correspondence. An isotropic plane in dimension 3 is impossible. Use −1 if necessary to give the twist the desired signs.

For each of the h unramified quadratic characters (including identity) choose the corresponding squareclass a split at infinity. With gamma=delta a, (gamma)d\_E=J^2, Tr(gamma xy) on J^{-1} is integral unimodular by trace duality. Scale real coordinates by sqrt\|gamma\_i\|. The form is now (++-) with Euclidean covolume one. Take an integral orthogonal sign basis. To see existence, in dimension 2 or 3 a ball of radius just below sqrt 2 has volume &gt;2^n in the diagonal majorant. A primitive vector of signed norm 0 or +/-1 exists. A unit splits off. A null vector pairs to one with another whose norm may be reduced to 0 or 1. The plane splits and diagonalizes if odd. For a remaining even null plane u,v with pairing one and orthogonal positive unit w use u+w,v-w,u-v+w.

The physical negative row (a,b,c) in a sign basis satisfies c^2-a^2-b^2=1. Minimize \|c\| (bounded negative unit columns form a finite set), arrange c&gt;0,a&gt;=b&gt;=0. If a+b&gt;c reflection at (1,1,-1) lowers c to 3c-2a-2b&gt;0. Thus 2ab&lt;=1, b^2&lt;=2a, c-a&lt;=1. The null vector x of coordinates (-1,0,1) yields p=gamma x^2 in the trace-zero codifferent, (p)d\_E an integral square, each \|p\_i\|&lt;=1 by the negative coordinate bound. \|N p\|&gt;=1/D. Distinct characters give distinct rational lines, since a nontrivial rational quadratic field ramifies at a finite prime and some completion above it has odd degree, preserving ramification. Omit at most two projective zeros of the second symmetric coefficient of p.

## 2. Marked products

In the trace-zero codifferent basis write \[p,q\] for the determinant. For distinct selected lines u=pq has positive square norm by the common twist. Its class is their nonidentity product omega. The three conjugate classes have rank two in the cubic normal closure. In the noncyclic case the only additional class killed there would be the rational discriminant class, excluded as above. Transitivity and product one now give the rank. Take square roots with positive product, and the four even-sign sums theta\_i. The sign group gives distinct transitive sums with permutation group A4 or S4 (order four times the cubic permutation group), hence a primitive quartic K. Fix the marking once per omega, even for cyclic cubics, by choosing roots of its representative and scaling by the conjugates of c where u=c^2 a\_omega, N c positive.

The six sides of the three pair partitions describe the quadratic extension of E for omega. Even functions under complement give the partition representation, odd functions the nonconstant part of the four-letter representation by differences of pair sums. Thus the degree-six absolute discriminant equals \|disc K\|D by conductors, also D^2 by unramifiedness. The signs give K totally real, so disc K=d. For integral b of K, Tr\_K(theta b)=Tr\_E(sqrt(u) R\_b) where R\_b is the marked difference of pair sums. Both factors negate under complement and the product is in the codifferent since the ideal of sqrt(u) extends J'\_p J'\_q/d\_E with (p)d\_E=(J'\_p)^2 and similarly for q. Thus theta belongs to the trace-zero quartic codifferent lattice Lambda. Expanding yields

    N theta=Tr(u)^2-4 e_2(u)=(p_1 q_2-p_2 q_1)^2=[p,q]^2/d.

Here e\_2 is the second elementary symmetric function. Eliminate the third coordinates and adjoin a trace-one codifferent element for the minor. Squared half-pair sums recover u up to rational square from the line of theta. Clearing Tr\_E(u/z)=0 on Tr z=0 gives a nonzero binary quadratic (pure coefficients involve nonzero conjugates), with p,q as its two roots. Hence each line accounts for at most one unordered pair per marked product.

## 3. Real arcs and centered boxes

Fix 1/4&lt;=mu&lt;=3/10, nu=1/2-mu, w=D^{-nu}. On each arc below count pairs of parameter distance Delta&lt;=w. Subdivide arcs into O(1/w) bins of width &lt;=w. By Cauchy, if P counts ordered distinct such pairs then h &lt;&lt; D^{1/4} or h^2 &lt;&lt; D^nu P. For each omega form O(log^2 D) centered boxes using the following construction.

Order absolute conjugates k,j,i descending. The odd sign k is fixed. On the two arcs put \|p\_j\|/\|p\_k\|=sin^2 alpha in (1/2,1). The minor gives \|\[p,q\]\|&lt;=sqrt D w. Write L=sqrt\|p\_k q\_k\|, s=alpha\_p+alpha\_q, u'=alpha\_p-alpha\_q. The four entries up to assignment are L times 1+cos u',1-cos u',-1-cos s,-1+cos s. Delta=\|sin u' sin s\|. With dyadic upper endpoints P0,e for L,sin s (value in (endpoint/2,endpoint\]), the three entries after the first lie in the box of half sides P0(4w^2/e^2,e^2,2), capping the first by 2P0.

In these three coordinates the lattice covolume is 1/sqrt D by trace splitting. If a box spans rank three it contains V &lt;&lt; sqrt D w^2 lattice points. Cells of a sublattice formed by three independent points that meet the box lie in seven times the box. Each half-open cell contains exactly the index in lattice points. Rank &lt;=1 contributes O(1) pairs. For rank two use the unique plane spanned by the box points. A primitive dual normal is represented by kappa in O\_K modulo Z by trace duality. Its components n\_i are differences from the omitted conjugate. Completing a plane basis by an element pairing to one gives plane covolume \|n\| times the ambient covolume. Projection dropping coordinate i multiplies area by \|n\_i\|/\|n\|. The analogous cell argument in dimension two gives N\|n\_i\|&lt;=25\*4 X\_i sqrt D with N the section count and X\_i the product of the other half sides (zero components need no division). Thus every conjugate gap of kappa is O(sqrt D).

## 4. The square-root law

For a separable binary quartic F over Z with discriminant Delta\_F and A,B&gt;=1,Z&gt;=3, the number of weighted points z^2=F(a,b), gcd(a,b)=1, \|a\|&lt;=A, \|b\|&lt;=B, \|z\|&lt;=Z is

    O(log Z (sqrt(AB)+log(2|Delta_F|))).

Let l=ceil(log Z)+1. Use the 2l monomials of weight l with weights 1,1,2 and z-degree at most one. Choose a prime p avoiding 2 Delta\_F in (x,2x\] for x=max(4.2 sqrt(AB),2+log(2\|Delta\_F\|)/c) where the log of the prime product in that interval is &gt;=cx. A common residue class has a unit base chart. Normalize rows by units. Coordinates expand in integral p-adic power series in a parameter in p Z\_p around one point, using the base coordinate off branch and ordinate at simple branch. In a determinant on 2l rows repeated parameter degrees vanish. Thus valuation &gt;=l(2l-1). The original integer determinant has absolute value &lt;=(2l)! (AB)^{l^2-l+1} Z^{l-1}, whose l(2l-1)-th root is &lt;=4^{2/3} exp(1/2) sqrt(AB)&lt;p. Hence a nonzero U+zV vanishes on the class. U^2-FV^2 is nonzero by separability, degree 2l, and common zeros of U,V count at least twice to allow two sheets. At most 2(p+1) residue classes suffice.

For any plane section of a box with N lattice points take a pair f,g attaining the two gauge minima l1,l2 with smallest index in the plane lattice, if l2&lt;=1. They are a basis by reducing a nonzero missing coset to coefficients &lt;=1/2 in modulus and replacing g (a multiple of f alone would violate minimality). Rounding real multiples of f gives gauge(g-tf)&gt;=l2/2. Thus \|k\|&lt;=3/l1, \|l\|&lt;=2/l2 for kf+lg in the section, and \|k\|&lt;=1/(2l1), \|l\|&lt;=1/(2l2) suffice. The outer bounds have product &lt;=24N. Use F(k,l)=d N\_K(kf+lg). The determinant of multiplication from the integers into the codifferent in trace-dual bases gives integral coefficients, of size O(D). The four linear factors are distinct by primitivity of K. Dividing the arguments by their gcd divides the ordinate \[p,q\] by its square, still integral. Apply A with Z=max(3,sqrt D). The cost is O(log D (sqrt N+log D)) per section including l2&gt;1 by line injectivity.

## 5. A centered rank-three cover

Let a compact convex body symmetric about the origin in a rank-three lattice contain three independent points and V lattice points in total. Put d\*=max divisor count of a positive integer &lt;=350 sqrt V. There is a cover of these points by &lt;=40000 sqrt V rational planes through zero, sum of square roots of their section counts &lt;=1200000 (d\*)^{3/2} V^{3/4}.

With gauge F and successive minima l\_i&lt;=1 take a lattice basis b\_i of gauge &lt;=l1,l2,1.5 l3 respectively by the standard successive minima basis lemma. The inscribed octahedron gives \|det(y\_i)\|&lt;=.75 vol(body) product F(y\_i), and the lattice covolume is &gt;=vol(body) product l\_i/8. Thus coordinates satisfy \|n\_i\|&lt;=A\_i=9/l\_i by Cramer's rule. Conversely \|n\_i\|&lt;=1/(3F(b\_i)) suffice. Hence W=A1 A2 A3&lt;=30000 V and A1&gt;=A2&gt;=A3&gt;=9.

If A1&lt;=4 A2 A3 take X=2 sqrt W, T\_i=X/A\_i&gt;=1. At most 216 sqrt W primitive normals with \|a\_i\|&lt;=T\_i cover the coordinate box by their kernels. Indeed &gt;8 sqrt W integer vectors in \[0,T\_i\] give integer products with n in an interval of length &lt;=6 sqrt W, so reduce a nonzero difference. Count incidences by x\_i=a\_i n\_i, sum zero. For no zeros at most (2X)^2 (2d\*)^3=128W(d\*)^3. One zero at i costs &lt;=2X(2d\*)^2(3T\_i+3A\_i)&lt;=120W(d\*)^2 since XT\_i&lt;=W, XA\_i&lt;=4W. For all zeros split by support of a. Full support costs &lt;=8W. Each pair i,j costs &lt;=4T\_i T\_j (2A\_k+1)&lt;=192W. Each singleton costs &lt;=2W by primitivity. Total &lt;=1100W(d\*)^3 so Cauchy gives &lt;=488(d\*)^{3/2}W^{3/4}. If A1&gt;4A2A3 take primitive normals (0,a2,a3) bounded by A3,A2. Outside the first axis the plane is unique. Count &lt;=9A2A3, incidences &lt;=27W+3A1\*9A2A3. This proves the bounds. No translate is used. By 3-4 every full-rank class therefore costs D^{(3/4)(2mu-1/2)+o(1)} per product, including logarithmic factors.

## 6. Two curves from a planar class

For binary quartic coefficients a,b,c,d1,e in descending order (no binomial weights), put I=12ae-3bd1+c^2, J=72ace+9bcd1-27ad1^2-27eb^2-2c^3 and g4=(F\_kl^2-F\_kk F\_ll)/3. On z^2=F(k,l), for points P\_i with z\_i nonzero and distinct arguments in the projective line let T\_i=\[P\_i-iota P\_i\], a\_i=\[P\_i-P\_1\] in the Jacobian, iota changing the sign of z. The a\_i are distinct, T\_i nonzero, T\_i-T\_j=2(a\_i-a\_j) since degree-two fibers are equivalent. The model is

    y^2=x^3-27Ix-27J=N_E(x+beta_V), x(T_i)=3g4(k_i,l_i)/(4z_i^2).

To check the map, move the point to (0:1:w0), e=w0^2. In t=k/l, X=3c+(9d1 t+18e+18w0 z)/t^2. Then Lt^2+Mt+N=0 with L=(X-3c)^2-324ea, M=-18d1(X-3c)-324eb, N=81d1^2-36e(X-3c)-324ec. Its discriminant is 144e(X^3-27IX-27J). This birational map sends the chosen point to infinity. Expand at the other sheet for the abscissa and use determinant-square covariance of the Hessian.

Write z\_i' for conjugates of f/g, lambda'=z\_1'z\_2'+z\_3'z\_4', a2' their second symmetric function over four roots. Expansion gives beta\_V=3d N(g)(3 lambda'-a2'). The three translates are distinct by products of gaps, permuted transitively, integral of trace zero and generate E. By ordinary irreducible cubic 2-descent via x+beta\_V, rank &lt;=log\_2 h+3+3 omega(2 disc(cubic)). Outside these primes poles have even valuation, and for integral x the simple roots separate unramifiedly so the norm square forces even valuations. Use the ideal map, units and at most three places per exceptional prime. No rational 2-torsion occurs. Here omega(integer) counts distinct prime factors.

Use the short model associated to a global minimal long equation, coefficients A=-27c4,B=-54c6 and x=36x\_long+3b2. Its translates beta\_min generate E and are integral. H=max(\|A\|^{1/2},\|B\|^{1/3}) &gt;&gt; D^{1/6} by the discriminant and root bounds. For primitive normal kappa with monic polynomial L(T)=T^4-a3 T^3+a2 T^2-a1 T+a0 set lambda=kappa\_1 kappa\_2+kappa\_3 kappa\_4, beta\_k=12(3lambda-a2). Then beta\_k=(2I0/m)^2 beta\_V, where I0=\[O\_K:Z\[kappa\]\] and m is the determinant of the plane coordinates

    theta=(s+t kappa)/L'(kappa), t=Tr(kappa^2 theta), s=Tr(kappa^3 theta)-a3 t.

This follows by trace interpolation, N(L')=I0^2 d. Thus F=I0^{-2} product(s+t kappa\_i). Differences of resolvents scale by the coordinate determinant squared divided by I0^2 (subtract the fractional linear transforms and cancel all four denominators). Use trace zero.

For the three partitions take R\_j as pair-sum differences with slot 1 positive. Put x=3 sum\_{i&lt;j}(kappa\_i-kappa\_j)^2 and y=27 R\_1R\_2R\_3. Then x+beta\_{k,j}=9 R\_j^2, and y is rational integral since the product equals a3^3-4a3 a2+8a1. No R\_j vanishes since this would make lambda rational. Pair exchange negates R, so E(R) is the marked extension of omega. For fixed beta\_k distinct marked products therefore give distinct integral points, with the marking into E fixed. Write beta\_k=(u\_n/u\_d)^2 beta\_min in lowest terms, u\_d\|6 by minimalizing the integral short normal equation. This multiplier belongs to the normal, independently of the multiplier of the quartic used in packing.

## 7. Spherical packing

On a nonsingular integral short equation y^2=f(x)=x^3+Ax+B, H=max(\|A\|^{1/2},\|B\|^{1/3})&gt;=1, let T\_i != O and distinct a\_i be rational points with T\_i-T\_j=2(a\_i-a\_j). For a finite prime set S split the positive denominator of x(T\_i) into S-part Pi\_i and coprime part &lt;=W0. Put G\_p=smooth reduction for odd p, G\_2=pole step one, i\_p its index. Pole step j means infinity or v\_p(x)&lt;=-2j. Put J0=ceil(log\_4(2 log H+1.681)), L0=16\*5^{J0}. Write Acode(n,s) for the maximum number of unit vectors with pairwise inner products &lt;=s in dimension n. We obtain

    n_points <= 8^{|S|} (# distinct Pi_i) product_{p|2 Delta'} i_p

    * (# occupied dyadic shells of max(1,|x(T_i)|/H))

    * (4+(56+21 log H)sqrt(L0+4)) Acode(rank+1,s0),

    s0=max(0,(log W0-log H+1.29)/(log W0+log H+8.04)),

    Delta'=4A^3+27B^2.

7a. Use q(P)=lim 4^{-j} h\_x(2^j P), log projective height, twice canonical height. Duplication on (X,Z) has forms

    F=X^4-2AX^2Z^2-8BXZ^3+A^2Z^4, G=4Z(X^3+AXZ^2+BZ^3).

For verification the identities f1 F-g1 G=4 Delta' Z^7 and f2 F+g2 G=4 Delta' X^7 use

    f1=12X^2 Z+16AZ^3, g1=3X^3-5AXZ^2-27BZ^3,

    f2=4 Delta' X^3-4A^2 B X^2 Z+4A(3A^3+22B^2)XZ^2+12B(A^3+8B^2)Z^3,

    g2=A^2 B X^3+A(5A^3+32B^2)X^2 Z+2B(13A^3+96B^2)XZ^2-3A^2(A^3+8B^2)Z^3.

For primitive coordinates each finite log defect is between log\|4 Delta'\|\_p and zero. At poles it vanishes iteratively since F stays a unit. At smooth odd reductions a common zero would require f=f'=0 by the formulas. Smooth reduction is a subgroup. Thus for differences lying in all G\_p finite losses vanish, and q=log Z+q\_infty(x,1) by homogeneity and the product formula.

With M=max(\|X\|,H\|Z\|), M(dup) lies between M^4/(154.75 H^6) and 12M^4 by scaling to H=1 in the identities (coefficient sums &lt;=63 and 619). For \|X\|&gt;=16H\|Z\| the numerator has modulus &gt;=.99\|X\|^4 and H\|G\|&lt;=4.0166015625 H\|Z\|\|X\|^3. Hence the ratio falls by at most a factor five. Starting at \|x\|&gt;=L0 H the first J0 steps cost at most .01006/3, the tail at most 4^{-J0}(2 log H+log(154.75)/3), total &lt;1.004. Generally q&lt;=log max(\|X\|,HZ)+.829. For matched differences with \|x\|&gt;=L0 H, q&gt;=log(Z \|x\|)-1.004.

7b. Use invariant real distance \|dx/y\|. From x to infinity along the identity branch the integral lies between 2/sqrt(x+4H) and 2/sqrt(x-1.325H) for x&gt;=2.65H, by root moduli &lt;=1.3248H. The lower bound also applies down to the largest real root by direct comparison to (t+4H)^{-3/2}. The period is &lt;=(56+21 log H)/sqrt H. For three real roots the outer gap &gt;=H and the top gap &gt;=(2.65H)^{-2} by integral discriminant. Bound the initial piece by 2 asinh(5.3H^{3/2})/sqrt H using these two gaps. For one real root e and a +/- ib, g^2=(e-a)^2+b^2=9a^2+b^2&gt;=H^2 and \|b\|&gt;=1/(14.05H^2) from 4b^2g^4&gt;=1. If a&lt;=e or \|b\|&gt;=H/2 use (t-a)^2+b^2&gt;=H^2/4. Otherwise c=a-e&gt;=.866H. Split at e+c/2, bound by 4/sqrt H then 2 sqrt(2/c) asinh(56.2H^3). Add the tail above 2.65H costing &lt;1.74/sqrt H and double.

7c. Fix Pi. For a positive level j=v\_p(Pi)/2 label a\_i-a\_base modulo pole step j. Classes are killed by two as the T differences are in that subgroup. The quotient is finite and has at most eight elements killed by two since its mod-two quotient is an image of the local group modulo doubling, of size \|E\_curve(Q\_p)\[2\]\|/\|2\|\_p&lt;=8 by the formal group. At remaining bad primes label a\_i modulo G\_p. For a match, the difference of a's has denominator divisible by Pi and no finite losses. On the short model associated to a minimal equation the index product is &lt;=210 product\_{p\|Delta\_min} max(4,v\_p Delta\_min). Use the minimal component bound at p&gt;=5. At 2,3 the second pole step on the long minimal equation maps to poles under x=36x\_long+3b2, costing at most 5\*2 and 7\*3 beyond component factors.

Fix shell 2^k&lt;=max(1,\|x(T\_i)\|/H)&lt;2^{k+1}. For 2^k&lt;8(L0+4) cut each real component for a\_i into arcs of length &lt;=2/sqrt((L0+4)H). Otherwise T\_i lie within 2.002/sqrt(2^k H) of zero. Subtract the short real parameters from that of T\_base and halve on the real universal cover. Label the ambiguity of a\_i-a\_base by real 2-torsion (at most four choices). Matched a differences have \|x\|&gt;=L\_k H by the integral bounds, with L\_k=L0 or .2435\*2^k respectively. L\_k&gt;=L0 and 2^{k+1}&lt;=17 L\_k. Thus for u=log(Pi L\_k H), vectors T\_i/2 in height space have squared separation &gt;=u-1.004, squared radius &lt;=(u+log W0+log 17+.829)/4. Pad by a nonnegative last coordinate to equal radius, never decreasing distances. Cosine &lt;=1-2(u-1.004)/(u+log W0+log 17+.829). Use u&gt;=log(80H) and clip negative numerators to obtain s0.

7d. For the quartic used in packing let beta\_quartic=(v\_n/v\_d)^2 beta\_min. Then x(T\_i) on the associated short model equals 3 v\_d^2 g4(k\_i,l\_i)/(4 v\_n^2 z\_i^2). For 1&lt;=\|z\_i\|&lt;=zeta use S the primes of v\_n, W0=4 zeta^2 and sqrt(Pi\_i) dividing 2 v\_n z\_i. This gives

    s* = max(0,(2 log zeta-log H+2.68)/(2 log zeta+log H+9.43))

by substituting log 4 before rounding. For integral points themselves on an arbitrary short equation use their own height vectors. In shells B0&lt;=max(\|x\|,L0 H)&lt;2 B0 with B0&gt;=L0 H, label by occupied G\_p classes. For B0=L0 H use the small real cuts. For B0&gt;L0 H, points are within 2.017/sqrt B0 of infinity. Split each sign into two equal parameter intervals so differences have distance &lt;=1.0085/sqrt B0&lt;=2/sqrt(B0+4H). Thus separation squared &gt;=log B0-1.004 and radius squared &lt;=log(2 B0)+.829, cosine &lt;=1/2+O(1/log B0). This counts only occupied labels.

## 8. Local control at every prime

8a (Lemma 2.1). Let k=v\_p(u\_n)&gt;c=v\_p(12) for the normal in 6. Then v\_p(x) is even and &lt;=2c. All translates have valuation &gt;=2k in an algebraic closure normalized by v(p)=1. If v(x)&gt;=2c+2, the three relations 9R\_j^2=x+beta\_{k,j} give v(R\_j)&gt;=1+v\_p(4). Their signed sums give 4kappa\_i-Tr kappa. Hence every conjugate differs from Tr kappa/4 by valuation &gt;=1. The average is p-integral. Taking an integer congruent to it mod p gives (kappa-integer)/p integral at every place, contradicting primitivity modulo Z. Now v(x)&lt;2k and 2v(y)=3v(x) proves parity. No unramified assumption.

8b (Lemma 2.2). On E'' with translates u\_n^2 beta\_min, Q''=(u\_d^2 x,u\_d^3 y) is integral. At p&gt;=5 dividing u\_n it reduces smoothly on the cusp y^2=x^3 by 8a, occupying one class even at ramified primes. For p not dividing u\_n use the associated short indices. At p=2,3 and 0&lt;k&lt;=c the G\_p of E'' pulls back on the associated short model to pole step k+1 at 2 (index &lt;=4 in step one) or step one at 3 (index &lt;=7 in smooth points). For k&gt;c use the intermediate model scaled by u\_n/p^c. It reduces to a cusp, and x\_c=x(Q'')/p^{2c} has even valuation &lt;=0 by 8a. Thus points lie in the smooth subgroup there. G\_p of E'' corresponds to step three at 2 or step one at 3, indices &lt;=8 or 3 in that subgroup by smooth cusp reduction and formal steps. Hence the product of occupied labels is bounded by 144 times the associated short index product. No extra hypothesis on primes over 6D or their multiplicities.

8c. Write u\_n=m1 m2 where m1 is supported on 6D and m2 is coprime to 6D. For p^k exactly dividing m2, all differences of normal translates are divisible by p^{2k}. They are 36 times the three products of gaps from complementary pairs. Work in the unramified splitting field at p. Equal residues of all four conjugates would violate primitivity by the trace average. Any pattern other than 3+1 among the rest admits a matching with both gaps units. Thus a triple is congruent internally modulo p^{2k} by pairing its complementary member with the singleton. Trace zero and trace against kappa force the singleton coordinate of the universal plane vector to be divisible by p^{2k}, since the codifferent is integral locally. Coefficientwise m2^2 divides F. Even after dividing the vector by its content the resulting integral ordinate is divisible by m2. Use F/m2^2 for 7d. Its curve is isomorphic by ordinate scaling.

## 9. Uniform counting

Grant the fixed-angle spherical code bound log\_2 Acode(n,s)&lt;=n(C(s)+o(1)) for 0&lt;=s&lt;1,

    sigma=sqrt(1-s^2), A0=(1+sigma)/(2 sigma), B0=A0-1,

    C(s)=A0 log_2 A0-B0 log_2 B0, C(0)=0, K0=C(1/2).

A finite mesh from above gives uniformity on \[0,.6\] by continuity and monotonicity, absorbing bounded dimensions. Here h is polynomially bounded by the class number bound from small ideal representatives. For polynomially bounded nonzero M, j=omega(M) satisfies j!&lt;=\|M\| so j=O(log D/log log D). Integers &lt;=D^b supported on those primes number at most binomial(j+floor(b log\_2 D),j)=D^{o(1)}. Also product max(4,v\_p M)&lt;=4^j times the divisor count, subpower. This gives a subpower bound on the number of possible m1. An individual m1 can still be large. For 7d the coordinates are polynomially bounded since each gauge minimum is &gt;&gt;D^{-1/4} by the norm lower bound in the bounded box. The quartic has coefficients O(D), discriminant O(D^6). Invariants, minimalization and integral nonzero discriminant give polynomial bounds for the multiplier numerator, denominators and shells. Section 3 gives \|x\| and conjugates of beta\_k O(D) by gap products, u\_n^2 H &lt;&lt; D. Thus all rank errors are O(log D/log log D), L0 polylogarithmic, and label and shell costs D^{o(1)}.

    For theta>=1/6, the number of products admitting a planar class with H<=D^theta, m2<=M2 is

    <= D^{nb(theta)+o(1)} M2 h^{K0}, nb(theta)=max(theta-1/6,2theta-1/2).

Indeed beta\_min is in the rank-two trace-zero integer lattice of E with covolume comparable to sqrt D (trace image index divides 3 in Z) and shortest length &gt;&gt; D^{1/6} by the discriminant. A disk of radius R=1.3248 D^theta has O(1+R/D^{1/6}+R^2/sqrt D) points. Count models with marked beta\_min, u\_n and u\_d, not just abstract curves. For each use 6 and 8b to inject products into integral points of E'' with abscissa O(D), then 7d with H''=u\_n^2 H and the code bound. This proves the count.

## 10. The wider window

Let r=log\_D h, phi=(3/4)(2mu-1/2). Define

    s(theta,t)=max(0,(2mu-2t-theta)/(2mu-2t+theta)),

    B(theta,t)=min(r,nb(theta)+t+rK0)+r C(s(theta,t)),

    Epl=max B on 1/6<=theta<=2mu, 0<=t<=mu,

    Xi(mu,r)=2r-nu-max(r+phi,Epl).

Then h&lt;=D^{rho(mu)+o(1)}, where rho is the unique nonnegative zero of Xi in r.

For each planar class put H=D^theta, m2=D^t. Use zeta=D^{mu-t} in 7d after 8c. The cosine is at most s(theta,t)+O(1/log D) since theta&gt;=1/6-O(1/log D). A level slightly below 1/6 is assigned to the first column, changing exponents by O(1/log D). Each such box costs D^{r C(s)+o(1)} by rank and codes. For theta&gt;2mu this costs D^{o(1)}, summed over at most h products times logarithmic factors. Otherwise use a fixed rectangular mesh, 9 at the upper endpoints and the cosine at the lower endpoints, also bounding products trivially by h. Each product supports O(log^2 D) boxes. Take D to infinity then shrink the mesh by uniform continuity. Rank one and three in 3-5 together cost D^{r+phi+o(1)}. The Cauchy alternative in 3 gives r&lt;=1/4+o(1) or Xi&lt;=o(1). Since s&lt;=.5653, K0&lt;.402, C(.6)&lt;.57, increments of Xi are &gt;=.43 times the r increment. Xi(mu,1/4)&lt;=0 and Xi(mu,1)&gt;0. This proves the claim.

## 11. Maximizing on the strip

For .23&lt;=r&lt;=.278 put delta=r(1-K0), theta0=1/6+delta. Then delta&lt;1/6 and theta0&gt;mu. The maximum B is reached at (theta0,0). Where nb(theta)+t&gt;=delta the first term saturates. If theta&gt;=theta0 the cosine is bounded by the target. Otherwise t&gt;=theta0-theta and on the boundary the unclipped ratio is (2mu-theta0-t)/(2mu+theta0-3t), decreasing since its derivative numerator is 4(mu-theta0), with denominator of the ratio &gt;=1/3. Below saturation theta+t&lt;theta0 and nb=theta-1/6. The theta derivative of B for s&gt;0 is

    1-r G(s)/(2theta), G(s)=(1-s^2)C'(s)=s atanh(sigma)/(sigma ln 2).

G increases since the derivative of s atanh(sigma)/sigma is (atanh(sigma)-sigma)/sigma^3. Thus 3\*.278 G(.6)&lt;1 makes the derivative positive. The clipped region also increases.

Put psi(mu,r)=r(1-C(s(theta0,0)))-(1/2-mu). Then Xi=min(r-1/8-mu/2,psi) in this strip. Psi increases with r, and its mu derivative is 1-r G(s)/(2mu)&gt;.33. Hence the planar root rpl falls with mu, rho=max(1/8+mu/2,rpl), and the minimum is at their crossing.

For the stated bound it suffices to work at mu=.27174. The inequalities .4014&lt;K0&lt;.4015, C(.6)&lt;.567 and G(.6)&lt;1.189 suffice for the preceding monotonicity checks. The endpoint signs psi(.30,.23)&lt;−.013 and psi(.25,.278)&gt;.004 put the planar roots inside the strip. At r=.26088 one has psi(.27174,r)&gt;0 and r−1/8−.27174/2&gt;0. Thus Xi is positive there. To reproduce these coarse signs, enclose square roots by integer square roots at denominator 10^30. Reduce positive logarithm arguments by powers of two to \[1,2\]. At t=(x−1)/(x+1) sum 2 t^{2j+1}/(2j+1) for 0≤j&lt;40 and add at most 2 t^81/(81(1−t^2)) for the tail. Apply the same rule to log 2. Use rational interval operations throughout.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The centered covering, all-prime labels and the real window estimate give the stated asymptotic under the listed inputs.

### CONDITIONAL inputs

The proof uses the fixed-angle spherical code bound and standard descent, height and lattice results. It supplies no finite threshold.

### UNEXPLORED BRIDGE

A stronger planar count would test how far this method can approach the quarter power.

### NEGATIVE REGISTER

Tied successive minima alone need not be a basis. The two diagonal vectors in the unit square have index two.

### DO-NOT-REDO

Preserve the least-index choice, the centered convex body and both distinct scaling factors.

~~~yaml
completion_record:
  version: 2
  proved: "The centered covering, all-prime labels and the real window estimate give the stated asymptotic under the listed inputs."
  open_assumptions: "The proof uses the fixed-angle spherical code bound and standard descent, height and lattice results. It supplies no finite threshold."
  hunches: "A stronger planar count would test how far this method can approach the quarter power."
  refuted: "Tied successive minima alone need not be a basis. The two diagonal vectors in the unit square have index two."
  do_not_redo: "Preserve the least-index choice, the centered convex body and both distinct scaling factors."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "A stronger planar count would test how far this method can approach the quarter power."
  audit_needed: "Preserve the least-index choice, the centered convex body and both distinct scaling factors."
  next_attack: "A stronger planar count would test how far this method can approach the quarter power."
  deliverables_sha256: {}
~~~

</details>
