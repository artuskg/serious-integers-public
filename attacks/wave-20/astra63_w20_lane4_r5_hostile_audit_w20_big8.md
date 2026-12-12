# Wave 20 · Lane 4 R5 · Hostile audit of W20-BIG8

**The literal slope clause survives. In fact its endpoint has unbounded excess.** The degree-five value theorem, the binomial classification, the six discriminant ratios and the first-negative example also survive. The new recurrence certificate pushes the exponent from 355 to **49,154**. The distinction between individual clauses and entire archive statements is essential. **Gate C: 0/6. Research leverage HIGH.** No Lean compilation or universal anchor closure.

Scope is the commissioned claims in the 57-dossier packet and **all** prescribed replay modules. The verdicts below distinguish paper proofs from finite computations. They do not promote every dossier in the package. Archive line references use the *original tar* *(private archive)*, 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Each linked Lean source compared byte-for-byte with its tar member. Dossier names are packet-relative. [Independent checker](../checks/astra63_w20_lane4_r5_big8_audit_check.py) and *inbox* *(private archive)*.

## 1. List B · LOAD-BEARING PROVED

### 1.1 PROVED-FULL · The exact slope clause and a stronger endpoint

Write $d=[K:\mathbf Q]$ and $Q_K(S)=(\sum_{v\in S}\log Nv+\log|\mathrm{disc}\,K|)/d$. For **every** number field presented as in the archive, integer $g>0$, real $a\le g/2$ and real $C$, there exist the required $A,S,m$ of dimension $g$ with good reduction off $S$, regular $m$, and

$$aQ_K(S)+C<\mathrm{stableHeight}(m).$$

The strict subendpoint is BIG8, `rival_a/POSTSEAL_SLOPE_CONSTRUCTION.md` §§1–6, with the localization repair in `hostile_geometry/HOSTILE_REFEREE_REPORT.md` §§1–4. The equality case is new here. The actual [SlopeSharp](../../statements_only/statements_only/HeightConjecture.lean#L294-L297) asks only for $a<g/2$. The proof below checks the definitions in dependency order and gives a single choice of family for each version.

**Arithmetic, including bad reduction.** For $D=901=17\cdot53$ take $z+w\sqrt D=(30+\sqrt D)^{2n-1}$, $n\ge1$. Norm $-1$, trace recurrence $u_{n+2}=3602u_{n+1}-u_n$, initial pairs $(30,1),(108090,3601)$ give $30\mid z$ and $z\ge30\cdot3601^{n-1}$. The first $w$ ratio is exactly 3601. Put

$$A_0=z^2+6z+4,\quad B_0=z^2+9z+19,\quad H=2z+11,\quad X=DA_0,\quad Y=D^2wB_0.$$

Expansion gives $A_0^3-(z^2+1)B_0^2=-27H$, $4A_0-H(2z+1)=5$, $4(z^2+1)-H(2z-11)=125$. Thus for $E:\eta^2=\xi^3-3X\xi-2Y$,

$$c_4=144X,\quad c_6=1728Y,\quad \Delta=-46656D^3H,\qquad j=-64A_0^3/H.$$

Here $(H,30DA_0)=1$. At $p\mid H$, $c_4$ remains a unit after **every** extension, so the equation is minimal multiplicative. At $2,3,17,53$ the discriminant valuations are $6,6,3,3$. Elsewhere the unit discriminant gives good reduction. The same calculation applies below to $D=5$ once $(H,30)=1$, with fixed valuations $6,6,3$.

**[Lines 59–104](../../statements_only/statements_only/HeightConjecture.lean#L59-L104) and [110–124](../../statements_only/statements_only/HeightConjecture.lean#L110-L124).** Use the smooth projective elliptic curve with its point at infinity and $A=E_K^g$ with product group law. It is proper and geometrically integral, with Krull dimension $g$ and the usual constant-field map into its function field. Choose exactly the primes over $6DH$ as $S$. The norm condition on $\gamma$ in `IsInertiaAt` fixes the residue of every integral element, takes units to units and positive-valuation elements to positive-valuation elements. Inversion handles negative valuations. Applying this to powers divided by powers of the rational prime also recovers the valuation itself. The specified embedding induces $v$ on $K$, and $\gamma$ fixes $K$. Over the strict henselization at a good prime, the kernel of multiplication by each integer away from the residue characteristic is finite étale, hence split. Inertia therefore fixes all the required geometric torsion points, including on the product. The $n=0$ premise fails. No converse good-reduction criterion is used.

**[Lines 17–45](../../statements_only/statements_only/HeightConjecture.lean#L17-L45).** Inside $K(A)$ choose the finitely generated coordinate ring of the product of the indicated affine charts, inverting all $2\eta_i$. Its fraction field is $K(A)$, the independent $\xi_i$ give a transcendence basis by finiteness over the rational function field before localization at the level of fields, and the coefficient is the nonzero $\prod_i(2\eta_i)^{-1}$. The displayed exterior product is the ordered wedge of the **different pullbacks** of $\omega=d\xi/(2\eta)$. For each embedding and each tuple away from the branch hypersurfaces the homomorphism fiber has $2^g$ elements. At a branch it is empty. The exceptional set is null. Coefficient norm squared, the fiber sum, complex Lebesgue area and Tonelli give

$$m.\mathrm{archSqNorm}(s)=\mathcal A^g,\qquad \mathcal A=\tfrac12\int_{\mathbf C}\frac{d^2u}{|u^3-3Xu-2Y|}.$$

This is positive and finite by simple roots and cubic decay. The pointwise finite fiber formula also gives measurability. No choice of square root on the whole plane is required.

**Analytic constants.** Scale $u=\sqrt X v$. Write $\mathcal A=I/(2\sqrt X)$ with $I$ the integral for $v^3-3v-2s$, $s=\sqrt{1+27H/A_0^3}$. For $z\ge30$, $9/(2048z^5)\le\delta=s-1\le81/(2z^5)$ using $z^2\le A_0\le16z^2$ and $2z\le H\le3z$. For roots $r,a_0\pm ib$, $2<r<3$, $a_0=-r/2$, $(r-2)(r+1)^2=2\delta$ and $b^2=3(r-2)(r+2)/4\in[3\delta/8,5\delta/6]$. In particular $b<1/4$.

On the disk of radius $2b$ about $a_0$, scale by $b$. The two scaled distances have sum at least two, so their product reciprocal is bounded by half the sum of reciprocals. Each reciprocal integrates to at most $6\pi$, and the real-root distance is at least two. This costs $3\pi$. Out to radius one the annulus costs at most $4\pi\log(1/b)$ by the half-radius lower bounds. The unit disk at $r$ costs at most $2\pi$. On the remaining radius-six disk the integrand is at most two, costing $72\pi$. Outside, integrate $8/|v|^3$ for $8\pi/3$. The constants sum to less than $80\pi$ before the logarithm. Inserting $b^2\ge27/(16384z^5)$ gives $I\le1000(1+\log z)$.

**[Lines 130–135](../../statements_only/statements_only/HeightConjecture.lean#L130-L135).** For any extension of constants $L/K$ in `Eventually`, $L\otimes_K K(A)$ is a domain by geometric integrality and finite-dimensional over $K(A)$, hence a field. Compatibility gives its map to the asserted compositum. The finite linear independence clause rules out a kernel by grouping a tensor over a $K$-basis of its finite span. The image is a subfield containing both ranges, hence the closure clause gives surjectivity. Conversely this tensor field itself works, by scalar extension of independent families. The transported top form and all subalgebra tests are invariant under this isomorphism.

**[Lines 153–162](../../statements_only/statements_only/HeightConjecture.lean#L153-L162), the delicate step.** Set $R=\mathcal O_L$, $F=L(A_L)$. For any test $O\subset F$, the extra membership test for $R$ is automatic. The archive finite sums are exactly the image of $\bigwedge_O^g\Omega_{O/R}$ in $\bigwedge_F^g\Omega_{F/L}$ by the generators $a\,df_1\wedge\cdots\wedge df_g$. The valuation alternative implies fraction field $F$, and essential finite type over the noetherian base makes $O$ a field or DVR.

Here is an algebraic way to justify the smooth neighborhood needed by the packet. Present $O=B_{\mathfrak q}$ for a finite type $R$-algebra, taking the image in $O$ if needed. Write $B=R[T_1,\ldots,T_b]/J$. The localized square-zero extension modulo $J^2$ surjects onto $O$. Formal smoothness gives a section, so subtracting the section from the natural map gives a derivation retracting the conormal map $J/J^2\to B^b$ after localization. Choose lifts of a basis of this finite free local summand. Nakayama gives generators of $J$ locally and the split injection gives a unit Jacobian minor. After shrinking away from $\mathfrak q$ this presents a smooth neighborhood. This uses discreteness of the formal lifting test and finite presentation, without assuming every valuation ring is smooth.

The localization $V=O\otimes_R L$ is a valuation ring, possibly $F$. Properness of $A_L$ extends its function-field point over $V$. Since $V$ is the filtered colimit of $B_f\otimes_R L$, $f\notin\mathfrak q$, finite presentation descends this morphism to the **whole generic fiber** of some such smooth affine neighborhood. Apply the actual Néron mapping property there and restrict to $O$. This handles horizontal places and vertical ones, with the correct generic map. Invoking the mapping property on the essentially finite type test itself without descent would leave a gap.

Use the standard Néron model theorem, identification of minimal Weierstrass and Néron invariant differentials over DVRs, compatibility with products and elliptic semistable reduction. Write $\omega=u_v^{-1}\omega_v$ with $\omega_v$ minimal locally. At the generic point of the identity component of each special fiber the local ring is a smooth-place DVR in $F$, with base uniformizer still a uniformizer. The product minimal form generates its top differential lattice, which injects at the generic point. Hence regularity forces $v(c)\ge g v(u_v)$. Conversely these inequalities give regularity everywhere on the Néron model by translation of the invariant line, then on every $O$ by the preceding pullback. The multiplier set is exactly the nonzero fractional ideal with those local exponents, almost all zero. It need not be principal.

**[Lines 196–205](../../statements_only/statements_only/HeightConjecture.lean#L196-L205) and [279–293](../../statements_only/statements_only/HeightConjecture.lean#L279-L293).** Integral-to-minimal substitution gives $\Delta=u_v^{12}\Delta_v$, so $0\le v(u_v)\le v(\Delta)/12$. The minus sign **subtracts** $g\sum_v v(u_v)\log Nv/[L:\mathbf Q]$, at most $g(\tfrac12\log6+\tfrac14\log D)$ since $\sum_{v\mid p}e_v f_v=[L:\mathbf Q]$ and the variable primes are minimal. The other summand is $-g\log\mathcal A/2$ averaged over the original base embeddings. After a finite semistable extension, minimal equations stay minimal by unit $\Delta_v$ or unit $c_{4,v}$. Thus all further extensions, including arbitrary embeddings in the predicate, have a single normalized degree $h$. Every $H'\ge h$ qualifies. Any allegedly smaller eventual bound can be tested over a common finite overfield of its witness and the semistable field, using the tensor compositum above. Hence `bounds` is exactly $[h,\infty)$ and its real `sInf` equals $h$. In particular there is no empty-infimum loophole. Cancelling $\tfrac14\log D$ against the $X$ term yields

$$h\ge\frac g2\big(\log z-\log(1+\log z)-\log3000\big). \tag{1}$$

**[Lines 217–236](../../statements_only/statements_only/HeightConjecture.lean#L217-L236) and [294–308](../../statements_only/statements_only/HeightConjecture.lean#L294-L308).** The discriminant is added once, since sum-body precedence 67 exceeds addition 65. The $\mathbf R$ slope is used. The factor $1/(n+1)$, the function of three naturals, the universal model quantifiers, the existence assertion for *all* varieties and the comparison for arbitrary semiabelian models belong to other conjuncts. None is a premise. Since $\sum_{v\mid p} f_v\le d$,

$$0\le Q_K(S)\le\log z+\log(18D)+d_K,\qquad d_K=\log|\mathrm{disc}\,K|/d.$$

For $a<g/2$ put $a_+=\max(a,0)$, $\epsilon=g/2-a_+>0$ and $B=(g/2)\log3000+a_+(\log(18D)+d_K)+C$. The separation is at least $\epsilon T-(g/2)\log(1+T)-B$, $T=\log z$. Take $T\ge1+(g/\epsilon)^2+2\max(B,0)/\epsilon$ and use $\log(1+T)\le\sqrt T$. This proves strictness for both signs of $a,C$. Dimension zero has false premise.

### 1.2 PROVED-FULL · Endpoint excess from simultaneous divisibility

The logarithmic loss in (1) can be paid and exceeded. Use $\varphi=(1+\sqrt5)/2$, $D=5$. For each integer $\ell\ge1$ solve

$$29\cdot11^{6j}\equiv1\pmod{7^\ell},\qquad 7^\ell\le j<7^\ell+7^{\ell-1}.$$

Indeed $29\equiv1\bmod7$ and $11^6\equiv15\bmod49$, so its order modulo $7^\ell$ is $7^{\ell-1}$ by binomial lifting. Put $m_0=290\cdot11^{6j}-5$. It is $45\bmod48$ and $5\bmod20$. Thus $\varphi^{m_0}=z+w\sqrt5$ has **integer** coordinates by $\varphi^3=2+\sqrt5$, norm $-1$. Write $L_i=\mathrm{Tr}(\varphi^i)$ and $H=L_{m_0}+11$. It is odd. Modulo 3 and 5 the Lucas recurrence has periods dividing 8 and 20 with $L_{m_0}\equiv2,1$ respectively. Thus $(H,30)=1$.

* $\varphi^{10}\equiv1\bmod11$ in $\mathbf Z[\varphi]$. Since $m_0+5=290\cdot11^{6j}$, binomial lifting gives $\varphi^{m_0}\equiv\varphi^{-5}\bmod 11^{6j+1}$. Its trace is congruent to $-11$.
* $\varphi^8\equiv-1\bmod7$. The integer $m_0-5$ is $8\bmod16$ and divisible by $7^\ell$. Raising $-\varphi^8\equiv1$ to the odd exponent $(m_0-5)/8$ gives $\varphi^{m_0}\equiv-\varphi^5\bmod 7^{\ell+1}$. Again the trace is congruent to $-11$.

More precisely, put $a_1=145\cdot11^{6j}$ and $b_1=a_1-5$. Then $H=L_{a_1}L_{b_1}$ by the trace product formula since $b_1$ is even. These factors are coprime. An odd common prime would give $\varphi^{2a_1}=1$ and $\varphi^{2b_1}=-1$ in a residue field, incompatible since $a_1$ is odd. Both factors are odd. The exact orders are $v_{11}(L_{a_1})=1+6j$ and $v_7(L_{b_1})=1+v_7(b_1)$. Indeed $L_5=11$, $L_4=7$, so $\varphi^{10}-1$ and $\varphi^8+1$ have valuation one above 11 and 7 respectively. Both primes are unramified. Apply the odd-prime binomial valuation formula to powers $a_1/5$ and $b_1/4$ respectively, the latter odd. This splits the remaining radical problem into two coprime parts. Consequently $\log\mathrm{rad}(H)\le\log H-6j\log11-\ell\log7$. Here $6j\log11=\log(m_0+5)-\log290$ and $\log(1+\log z)\le\log(m_0+5)$ since $z<\varphi^{m_0}$. Combining (1), $H\le3z$ and the support bound **before** replacing the radical by $H$ gives

$$h-\frac g2Q_K(S)\ge\frac g2\left(\ell\log7-\log(3000\cdot90\cdot290)-d_K\right). \tag{2}$$

Thus no fixed additive constant at the endpoint suffices, already for these powers, even over $\mathbf Q$. Since $\log\log\log z=\ell\log7+O(1)$ along this choice, the excess is at least of that order. This leaves the printed positive-epsilon upper bounds intact. [Checks](../checks/astra63_w20_lane4_r5_big8_audit_check.py#L52-L132) cover both Pell recurrences, identities and separate local lifts. The all-depth argument is the binomial proof above.

### 1.3 PROVED-FULL · Small-degree polynomial values, with the precise decision promise

[PolynomialValues 13–22](../../statements_only/statements_only/PolynomialValues.lean#L13-L22) asks about **distinct rational outputs** in the closed absolute window, uniformly for real $N\ge2$ and every qualifying finite $T$. Bounding that entire set of outputs suffices. The following checks `additive_polynomial/09,11`. For every rational polynomial in two variables of total degree at most five one can decide boundedness below on $\mathbf Z^2$. In the bounded case one can compute its minimum, decide membership of each rational in its image and prove `LandauFew`. This does not decide arbitrary unbounded input instances.

1. Constants are immediate. A negative leading direction gives a negative rational direction and an integral ray to $-\infty$. Thus a nonconstant bounded example has even degree with nonnegative top. For a strictly positive quartic top, minimize on the boundary of the unit square in sup norm. A rational positive lower bound there absorbs lower terms beyond an effective radius. This gives $O_f(\sqrt N)$ inputs and a finite search.
2. A rational null direction of a nonnegative quartic can be made the $y$-axis by a unimodular integral change. The $y^4,xy^3$ terms vanish by even multiplicity, and $y^3$ must vanish by restriction to $x=0$. This and all quadratics reduce to $a(x)y^2+b(x)y+c(x)$. Test $a\ge0$ on the integers and $b=0$ at every integer zero of $a$. When $a=0$ identically this is univariate. Otherwise divide $b$ by $2a$ with polynomial quotient $q$. Clear coefficients of $q$ by $M$. For $x=Mt+s$, $q(x)-\{q(s)\}$ is integer valued. Set $z=y+q(x)-\{q(s)\}$. This is a bijection of the fiber, giving $A(t)z^2+B(t)z+C(t)$ with $\deg B\le\deg A$.
3. If $\deg A=2m>0$, beyond explicit thresholds $|t|\ge t_0,|z|\ge z_0$, the first two terms are at least $\eta|t|^{2m}z^2$ with $\eta>0$. Test boundedness of $C$ and of all finitely many univariate strips omitted by the thresholds. These tests are necessary by the integral change, and sufficient by the estimate. Nonconstant bounded strips have positive even degree and $O_f(\sqrt N)$ outputs. Infinite constant strips each cost one. The remaining product bound $|t|^m|z|\ll_f\sqrt N$ costs $O_f(\sqrt N(1+\log N))$ by summation. All nonconstant searches are finite. A preliminary attained value bounds the minimum search even if it is negative.
4. For positive constant $A$, $B$ is constant and boundedness is exactly boundedness of $C$. Constant $C$ costs $O_f(\sqrt N)$ distinct values. Even degree at least four costs $O_f(N^{3/4})$ pairs. In degree two, complete both squares, clear denominators and divide the positive integral form by its content. The value set lies in a fixed affine rescaling of the integers represented by a primitive positive definite binary quadratic form. Bernays's theorem gives $O_f(N/\sqrt{\log N})$, allowing the single zero and enlarging the constant on compact windows. Only the counting assertion uses Bernays. The quadratic box gives the decisions without a Bernays constant.
5. With a real irrational null line and no rational one, the square of its irreducible minimal polynomial divides the top, forcing $cQ^2$ with $c>0$, $Q=Ax^2+Bxy+Cy^2$ primitive indefinite integral of nonsquare discriminant $\Delta$. Round $tv$ on either null line. The quartic then costs $O(t^2)$, so a nonvanishing cubic there would dominate negatively in one orientation. Thus the cubic is $2cQL$ for a rational linear $L$. Complete and translate by a rational vector $w$ to obtain $c(Q(u)+\kappa)^2+R(u)+E(u)+K$ on $\mathbf Z^2-w$, with $R,E$ homogeneous of degrees two and one.
6. For $p^2-\Delta q^2=1$, $p>1,q>0$, the matrix with rows $(p-Bq,-2Cq),(2Aq,p+Bq)$ preserves $Q$ and has positive reciprocal eigenvalues along the null lines. A positive power congruent to identity modulo a denominator of $w$ preserves the coset in both directions. The coset meets every open cone far out, so choose either sign of the expanding coordinate, even when the coset is not centrally symmetric. Along a fixed orbit, $Q$ stays constant. A negative $R$ on either line forces unbounded descent. A zero on one forces $R=\lambda Q$ by rationality. Then $E$ must vanish, by the two signed tests. The output is now a positive quadratic in $Q$, with $Q$ on a fixed rational grid, hence $O_f(\sqrt N)$ values. To decide a level, solve the scalar quadratic for rational $Q$-values. At nonzero $Q$, balance an eigen-coordinate into $[1,\lambda_0)$ in absolute value by a power of the coset-preserving matrix of expanding eigenvalue $\lambda_0$. The other coordinate is then bounded by the prescribed product. Enumerate the finite box. At level $Q=0$ only the origin is possible. The same grid argument up to one attained value computes the minimum.
7. In the remaining case $R$ is positive on both lines. In split coordinates $Q$ is a multiple of the cross term, so $R-\mu Q$ can be made positive definite and a rational $\mu$ chosen by openness. Completing in $Q$ and absorbing $E$ bounds both $\|u\|$ and $|Q(u)|$ by $O_f(\sqrt N)$. Clear fixed denominators and diagonalize by $4AQ=(2Ax+By)^2-\Delta y^2$. The resulting integer pairs obey $|U^2-\Delta V^2|\ll_f\sqrt N$. For $|V|\ll N^{1/4}$ there are $O_f(\sqrt N)$ pairs. Otherwise each row costs $O_f(1+\sqrt N/|V|)$ by the difference of squares. Sum through $O_f(\sqrt N)$. All constants needed for the box are computable by real algebraic comparisons.

These cases exhaust the stated degrees. An unbounded real completion such as $x^2(y-\tfrac12)^2-x^2/4$ does not diagnose unbounded integer values. Here the integral values are nonnegative.

### 1.4 PROVED-FULL · Arbitrary binomial masks

For positive integers $r,s$, $c=A/B>0$ rational with positive integer numerator and denominator, the mask $k^2(k^2-cy)$ with $k=x^r-y^s$ satisfies `LandauFew` **iff $r\ge2$**, with no boundedness hypothesis. The negative case follows from $x=y^s+1$ giving the progression $1-cy$. The positivity restriction on $c$ matters to the packet's sign choices. At $c=0$ even $r=1$ is sparse. For an unbounded-below success take $(r,s,c)=(2,1,1)$ and $y=x^2-1$.

Here is my check of `additive_polynomial/15,16`, including the degree dependence. Remove zero once. With $T=BN$, $q=|k|$ one has $1\le q\le\sqrt T$ and $|Bk^2-Ay|\le T/q^2$. Work first over $Y\le y\le2Y$, $Y\ge1$, $q\le Y^s/2$. For $d\ge s$ take the monomials $y^a x^b$, $0\le a<s,\ a+b\le d$. Set

$$n=sd+1-(s-1)(s-2)/2,\quad S=n(n-1)/2,\quad W=\sum(a+sb/r),\quad\alpha=W/S,\quad m=\max(r,s)d.$$

For each real branch normalize by $Y$ and $Y^{s/r}$. On disks of radius $1/(4s)$ about $t\in[1,2]$, the modulus of the $s$th power is at least $3/4$. Thus $t^s+k/Y^s$ admits a holomorphic root and the normalized monomials have modulus $\le3^{sd}$. Cauchy bounds on divided differences give for interval length $L$ the integer determinant bound

$$n!\,3^{sdn}(4s)^S L^S Y^{W-S}.$$

For $L\le Y^{1-\alpha}/J$ the bound is strictly below one with $J=8sn3^{sd}$, or with the uniform $J$ below. Hence every $n$-minor vanishes. Since $n-1\le m$, any $m+1$ points on one branch give a nonzero auxiliary relation. It has $y$-degree $<s$ and shares no component with $y^s-(x^r-k)$ by Eisenstein at a simple root of $x^r-k$ (linear case immediate). Bézout gives at most $m$ intersections, a contradiction. This also validates the packet resultant bound. The local count on an interval of arbitrary length $L$ is at most $2m(1+JL/Y^{1-\alpha})$. For negative far $y$, substitute $-y$ and, for odd $s$, either there is no even-root branch or negate $x$ and $k$ when $r$ is odd.

* For $r\ge3$ a fixed degree suffices. At $d=12s$, $W\le n(s-1+sd/(2r))$ gives $\alpha<2/5$ by $3s^2-7s+8>0$. The packet can therefore stop at the first admissible $\alpha<1/2$, $n\ge3$.
* For $r=2,s\ge2$, direct summation gives $W-S/2=s(s-1)(12d+s^2-9s+14)/48$. For $d\ge\max(16,s^2)$, $1/(20d)\le\alpha-1/2\le4/d\le1/4$ (use $sd/2\le n-1\le sd$, $n\le sd+1$, and $10d\le12d+s^2-9s+14\le13d$). Then $sdn\le4S$ and $n!<2^S$, so $J=648s$ is uniform. One cannot let $d$ grow while retaining a hidden degree-dependent exponential constant.

Sum dyadic blocks to $|y|\le Z$ at cost $O_{r,s}(dZ^\alpha+q^{1/s}+1)$, using a fixed $d$ for $r\ge3$ and counting the near region trivially. Choose fixed $R\ge2$ with $3BR^2\ge4A$, $3^sB^sR^{2s-1}\ge2\cdot4^sA^s$. For $q\le RT^{1/4}$ use $Z\ll_c T/q^2$. The small-$q$ sum costs $O(\sqrt T)$ when $\alpha<1/2$, by $\sum_{q\le K}q^{-2\alpha}\le K^{1-2\alpha}/(1-2\alpha)$. For $\alpha>1/2$ use $\sum q^{-2\alpha}\le11d$ for $O(d^2T^\alpha)$. For larger $q$ use the actual interval of length $2T/(Aq^2)$ in $[Y,2Y]$, $Y=3Bq^2/(4A)$. The cost per sign is $O(d(1+Tq^{-(4-2\alpha)}))$, hence $O(d(\sqrt T+T^{1/4+\alpha/2}))$ in total by integral comparison. This proves $O(\sqrt N)$ for $r\ge3$ and $O(\sqrt N(1+\log N)^2)$ for $r=2,s\ge2$ on choosing $d=\max(16,s^2)+\lceil8\log N\rceil$.

At $r=2,s=1$ use $x^2=y+k$. The small range costs the harmonic sum by $|x|\le\sqrt Z+\sqrt q$, the large range costs $O(1+T/q^3)$ by the square-root derivative. This gives $O(\sqrt N(1+\log N))$. At $c=1$, $R=3,D=82$ in dossier 16 §5 give $4DR+4R^2+2R=1026$, with the remaining tail allowance 28 and one zero giving 1055, hence 2110 in the literal predicate. All these estimates transfer to real cutoffs and finite subsets by enlarging a constant for bounded $N$. [Finite controls](../checks/astra63_w20_lane4_r5_big8_audit_check.py#L189-L226) test the weights, endpoint and progressions.

### 1.5 PROVED-FULL · Independent sieve proof and extension to arbitrary integer polynomials

Replace $y^s$ by any **nonconstant** $G\in\mathbf Z[y]$ and allow either sign of $c\in\mathbf Q^\times$. For $r\ge2$ the exact exception is a nonzero integer $k$ with $G+k=H^r$ in $\mathbf Q[y]$ and $H(y_0)\in\mathbf Z$ for some integer $y_0$. Such a shift gives a full arithmetic progression of outputs by taking $y$ congruent to $y_0$ modulo a common denominator. Otherwise there are $O_{G,c,r}(\sqrt N\log^2(2N))$ outputs. For $r=1$ use $k=1$. The binomial case has no exceptional shift for $r\ge2$ since $y^s+k$ has simple roots.

**Proof.** Only finitely many shifts have a multiple complex root, by $G'$. A geometric $r$th power is $bH_0^r$ with $H_0$ monic rational and $b\in\mathbf Q^\times$, by factorization. If $b$ is not a rational $r$th power, a rational solution away from the zeros is impossible. If it is, the assumed absence of an integral specialization rules out solutions. In the remaining cases choose a prime $\lambda\mid r$ for which some root multiplicity is not divisible by $\lambda$. For a separable shift the bad primes divide a fixed constant times $\mathrm{disc}(G+k)$, a nonzero integer of polynomial size in $1+|k|$. Include the leading coefficient. For the finitely many inseparable shifts exclude the fixed primes corrupting distinct factors or their multiplicities by discriminants and resultants. Thus the product of excluded primes has logarithm $O_{G,r}(\log(2T))$.

For good $p\equiv1\bmod\lambda$, reduction of $G+k$ is not a geometric $\lambda$th power. The multiplicative character Weil bound applied to each nontrivial power of an order-$\lambda$ character shows at most $p/\lambda+O_G(\sqrt p)$ allowed $y$ residues, including zeros. Exclude a fixed initial segment of primes. For the interval of length $L=2T/(|A|q^2)$ put $U=\sqrt{1+L}$. If $U\ge C_{G,c,r}\log(2T)$, the prime number theorem in progressions on $[U,2U]$, less the excluded log mass, leaves $\gg_r U/\log(2U)$ primes. Each omits a fixed proportion. For $M$ admissible integers in the interval, orthogonality and Cauchy give $\sum_{a=1}^{p-1}|\sum_y e(ay/p)|^2\gg M^2$ per prime. The classical additive large sieve on those distinct fractions gives total $O((1+L+4U^2)M)$. Thus $M\ll U\log(2T)$. For smaller $U$ this follows trivially from $M\le1+L$. Summing both signs to $\sqrt T$ gives the assertion, since for fixed $k,y$ the output is fixed. This argument uses genuine omission of residues uniformly in the moving shift. It needs no boundedness or conjectural bound on integral points.

### 1.6 PROVED-FULL · The real $A_5$ family and six exact ratios

The [counting predicates](../../statements_only/statements_only/ClassGroupsAndFields.lean#L53-L68) and [second formulation](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L138) are uniform **upper** bounds. The packet proves the following different, unconditional family theorems. Sources are `root_analytic/analytic_circuits.md` B-AN3b/4, `a5_local_ramification.md`, `original_a5_algebraic_poles_and_sharpness.md` and `hostile_arithmetic/EXCEPTIONAL_A5_EXACT_CRITERIA.md`.

For every $m\in\mathbf Z$ set $t=6m$, $f=P-tQ$ with

$$P=x^5-10x^3-5x^2+10x+3,\qquad Q=-(x+1)(x^3-3x+1),\qquad R=x^4+x^3+x+4,$$
$$D(t)=27t^4-108t^3+945t^2-1725t+6625.$$

One has $PQ'-P'Q=R^2$, $\mathrm{disc}(f)=D(t)^2$, $\mathrm{Res}(R,f)=57D(t)$, $\mathrm{Res}(P,Q)=-57^2$, and discriminants of $R,D$ equal to $3^3 5^2 19$ and $3^9 5^{10}19^3$. Here $R>0$ (for $x=-u$, $u\ge0$, use $u^4-u^3\ge0$ on $[1,\infty)$ and $u^4-u^3-u+4>0$ directly on $[0,1]$, $[1,4]$ and $[4,\infty)$). The four simple real poles give five decreasing onto branches of $P/Q$ since its derivative is $-R^2/Q^2$, residues are positive and it is asymptotic to $-x$. Modulo 2 the quintic is irreducible and modulo 3 its squarefree degrees are $1,1,3$. Transitivity, a 3-cycle and square discriminant force $A_5$. The quintic $K_m$ is totally real. Two distinct root stabilizers intersect in a group of order three, so the compositum $L_m$ has degree twenty and ordered-distinct-pair action.

For any subgroup $I\le A_5$ write $n_j$ for its elements of order $j$ and $c_i$ for permutation invariant codimensions. Averaging fixed counts $(5,1,2,0),(20,0,2,0)$ at orders $1,2,3,5$ gives

$$|I|(c_{20}-4c_5)=4n_2+6n_3,\qquad |I|(6c_5-c_{20})=4n_2+10n_5.$$

Sum with the same nonnegative lower ramification weights $|I_j|/|I_0|$ and use the conductor-discriminant formula. Thus $\Delta_K^4\mid\Delta_L\mid\Delta_K^6$ even for wild primes. Tame $C_5$ attains the local lower ratio. Here and below $\Delta$ denotes absolute **field** discriminant.

|Prime and condition|Inertia|$(v_p\Delta_K,v_p\Delta_L)$|
|---|---|---|
|2, 3|trivial|$(0,0)$|
|outside $2,3,5,19$, or 5 with $t\equiv4\bmod5$|trivial if $3\mid v_pD(t)$, else $C_3$|$(0,0)$ or $(2,12)$|
|5 with $t\equiv1,2,3\bmod5$|trivial|$(0,0)$|
|5 with $5\mid t$, $t\not\equiv5\bmod125$|dihedral of order 10, then $C_5$, then trivial|$(6,26)$|
|5 with $t\equiv5\bmod125$|$C_2$|$(2,10)$|
|19 with $t\not\equiv9\bmod19$|trivial|$(0,0)$|
|19 with $t\equiv9\bmod19$, $t\not\equiv256\bmod361$|$C_3$|$(2,12)$|
|19 with $t\equiv256\bmod361$|$C_2$|$(2,10)$|

**Local derivation.** In the good-prime row a multiple root comes from exactly one simple critical point by the two resultants and separable critical values. It descends to the residue field by uniqueness. Lift it and its value $\tau$, so $v_p(t-\tau)=v_pD(t)$. The map in local coordinate $z$ is $\tau+z^3U(z)$ with unit $U(0)=-R'(\hat a)^2/(3Q(\hat a)^2)$. Over a finite unramified extension the cube root of $U$ exists and $zU(z)^{1/3}$ is an invertible coordinate. This proves the valuation-modulo-three test, with other roots simple. For $p=5,t\equiv4$ the same proof applies at 3 only, using $R=(x-2)^3(x-3)$ and $f_4=(x-3)^3(x^2-2x-1)$ modulo 5. The quadratic is separable and disjoint. Since $D(t)\equiv2t^3(t+1)\bmod5$, only the zero branch remains.

* At $5\mid t$, translate $x=2+z$. The lower coefficients from constant upwards are $9t-45,30t-50,27t+15,9t+30,t+10$. Outside $t\equiv5\bmod25$ this is Eisenstein, $v_5 D=3$ by substituting $t=5s$ and reducing $D/125$ to $2(s-1)^3$. On $t=5+25k$, $D/3125\equiv3\bmod5$. For unit $k$ all roots have valuation $2/5$ by the Newton polygon. Their powers $1,z,z^2,z^3/5,z^4/5$ have distinct valuations modulo one in $[0,1)$, giving an integral basis by absence of cancellation. Index valuation two changes 10 to 6. In either wild case the wild group is $C_5$, and inertia lies in its order-ten normalizer. With $b\ge1$ positive lower groups $C_5$, the quintic conductor is $4+4b$ or $4+2b$. Six forces dihedral inertia and $b=1$. Ordered pairs give $18+16/2=26$.
* For $t=5+125l$, substitute $z=5w$, divide by 125 and reduce to $4(w+l)$. Lift a rational root in $5\mathbf Z_5$. Synthetic division gives quartic coefficients from constant upwards of valuations $2,2,\ge2,\ge1$ with constant divided by 25 congruent to 4. Substitute $\sqrt5 W$ and divide by 25. The reduction $W^4-1$ has four distinct nonzero roots in $\mathbf F_5$. All four lifts have valuation $1/2$ and the local algebra is $\mathbf Q_5$ times two ramified quadratic factors.
* At 19, $D\equiv8(t-9)^2(t^2-5t-3)$ with the quadratic irreducible. Write $t=9+19k$, $x=7+z$. The shifted reduction is $z^4(z+6)$, with a separate simple unit root. The constant, linear and quadratic coefficients are $19^2(101+136k),19(1250+1475k),19(317+312k)$. For $k\not\equiv13$ the linear valuation is one. Substitution $z=19w$ and division by $19^2$ gives a second simple root modulo 19. Removing both rational factors leaves an Eisenstein cubic, as the linear coefficient before removing the small root has valuation one. For $k\equiv13$ the remaining quartic valuations are $2,\ge2,1,\ge1,0$. All four roots have valuation $1/2$. Tame cyclic inertia fixes the separate point, so lies in $A_4$ and its even order must be two. In both double-transposition cases the tame conductors are $(2,10)$.

It follows for **all** integer parameters that

$$\Delta_K^6/\Delta_L=5^u19^v,\quad
u=\begin{cases}2&m\equiv105\pmod{125},\\10&5\mid m\text{ otherwise},\\0&\text{else},\end{cases}
\qquad v=2\,\mathbf1_{m\equiv163\bmod361}.$$

The six cases occur at $m=1,105,0,163,8105,885$ respectively in ratio order $1,25,5^{10},361,9025,361\cdot5^{10}$. [Independent GP](../checks/astra63_w20_lane4_r5_big8_audit_check.py#L134-L186) recomputes maximal-field discriminants of both degrees, including $(41959^2,41959^{12})$ at $m=1$. For $p=7$, $m=11,200$ have branch valuations $1,3$ and field exponents $2,0$. For $p=11$, $m=2,607$ give $2,3$ and $2,0$. Neither divisibility nor nonsquarefreeness can replace the branch test.

### 1.7 PROVED-FULL · Multiplicity, a sixfold improvement and global sharpness

Let $b^3-3b+1=0$ and $F=\mathbf Q(b)$, totally real cyclic cubic by irreducibility modulo two and discriminant 81. For a fixed isomorphism class $K$ transport one root $\alpha$ per presentation into $K$. The field $E=KF$ has degree 15 by coprimality. The quintic remains minimal over $F$. Thus the relative norms of $\alpha+1,\alpha-b$ are $-P(-1),-P(b)$. Here $P(-1)=-3$, $N_F(P(b))=-1083$, $N_F(b+1)=-3$. Of the residues $3,7,9$ over 19 only 7 annihilates $P$. At 3 the translated cubic is Eisenstein while $K$ is unramified with residue degrees $1,1,3$. Hence exactly three primes of $E$ over 3 and at most five over the single supported $F$-prime above 19. Including the 15 archimedean places gives $|S|\le23$. The pair

$$u=(\alpha+1)/(b+1),\qquad 1-u=(b-\alpha)/(b+1)$$

consists of nonzero $S$-units, and recovers $t=P(\alpha)/Q(\alpha)$. Evertse's bound $3\cdot7^{[E:\mathbf Q]+2|S|}$ for the two-variable unit equation (as stated on [Beukers–Schlickewei, p. 1](https://webspace.science.uu.nl/~beuke106/s-units.pdf), SHA-256 `a79c55b8ac1979ab53966277b35a80c81dad1507297b434dbd341da385ada092`) yields $3\cdot7^{61}$. At 19 the unramified polynomial splits completely only at $t=5\bmod19$ by reducing the other 17 separable residues (types $1,2,2$ or $1,1,3$). The ramified row has at most three decomposition orbits. Excluding $m=4\bmod19$ therefore gives $|S|\le21$ and $3\cdot7^{57}$.

**New improvement.** Each presentation consumes **six** ordered solutions for the same $S$. The anharmonic transforms $u,1-u,1/u,1/(1-u),u/(u-1),(u-1)/u$ preserve the unit equation. Only the first can recover an element of $K$ upon multiplication by $b+1$ and subtraction of one. Indeed put $T=b+1$, $a=\alpha+1\ne0$. For the other five the products before subtraction are

$$T-a,\qquad T^2/a,\qquad T^2/(T-a),\qquad Ta/(a-T),\qquad T(a-T)/a.$$

None can equal a constant in $K$ since clearing denominators would give a nonzero polynomial of degree at most two in $T$, of degree three over $K$. The action is free on these representatives and distinct parameters have disjoint orbits. Thus the integer bounds improve to $\lfloor7^{61}/2\rfloor$ and $\lfloor7^{57}/2\rfloor$, respectively. This division does not automatically apply to rational-pole pairs.

For $|m|\le M$, $M\ge1$ integral, the sum of absolute coefficient contributions to $D(6m)$ is at most $109315M^4$. Hence the number of distinct isomorphism classes at $\Delta_K\le109315^2 M^8$ is at least $\lceil(2M+1)/\lfloor7^{61}/2\rfloor\rceil$. Every one of the six CRT classes contains an infinite progression, so this finite multiplicity and Hermite finiteness give **unbounded discriminants in each ratio class**. For any $e<6$, $\Delta_L/\Delta_K^e$ is unbounded even in the quotient-one class. This proves global upper sharpness. No global sharpness at four follows.

**Other checks.** In `unit_fibers_and_split_pole_a5.md` the split family has $P_*=z(z^2-5265)(z^2-585)$, $Q_*=13(z^2-169)(z^2-1521)$, polynomial $P_*+(55m+6)Q_*$. The derivative numerator for $-P_*/Q_*$ is $-13(z^4+390z^2+889785)^2$ and the discriminant square root is $285153024(371293t^4+49578750t^2+1660753125)$. The same interval argument, irreducibility at 5 and degrees $1,1,3$ at 11 prove total reality and $A_5$. Poles $\pm13$ give support $2,7,13$ in degree five, hence $|S|\le20$ and $3\cdot7^{45}$. For the original $m=0$, $\Delta_K=5^6 53^2$ equals the polynomial discriminant by the local proof. Minkowski gives $5!\cdot6625/5^5=254.4$. The portable check covers 54 rational primes, 125 modular factors and all 59 eligible prime ideals. Membership plus matching absolute norm proves each given generator generates its ideal, sufficient for class number one. The interrupted $t=600$ calculation is excluded.

For the two real three-dimensional characters of $A_5$, every subgroup has equal counts from each split 5-cycle class by partitioning elements of order five into generators of cyclic groups. All separate tensor-power invariant dimensions agree by averaging and so do ramification conductors. The traces $(1\pm\sqrt5)/2$ have opposite signs on the two classes, each of density $1/5$ by Chebotarev. These numbers sum to one, and the mixed tensor with a fixed dual distinguishes the representations by Schur's lemma.

### 1.8 EXACT-COMPUTED · A first negative past the 49,154th power of literal height

Check [SkolemPositivity 16–22](../../statements_only/statements_only/SkolemPositivity.lean#L16-L22), [67–114](../../statements_only/statements_only/SkolemPositivity.lean#L67-L114) and `hostile_arithmetic/INTEGER_PHASE_RANGES.md`. Let $x_n+i y_n=(2+i)^n$, $W_n=2y_n(an y_n+x_n)$, $a$ a positive integer, and **$u_m=W_{m+1}$**. Then

$$W_n=an(5^n-\Re(3+4i)^n)+\Im(3+4i)^n.$$

The three bases are distinct, each with nonzero linear coefficient, so the minimal polynomial of the shift is $(X-5)^2(X^2-6X+25)^2$. The recurrence in ascending lag order is $(-15625,13750,-5775,1460,-231,22)$ and the initial six are

$$(2a+4,\ 64a+24,\ 726a+44,\ 4608a-336,\ 16810a-3116,\ 23232a-10296).$$

The constant characteristic coefficient is nonzero. The least literal height is $15625$ for $a=1$ and $23232a-10296$ for $a\ge2$, by comparison of the affine entries. With $L$ the printed period and $0\le r<L$, set $\gamma=(3+4i)/5$. Its trace $6/5$ excludes a root of unity. The class bases $5^L,(3\pm4i)^L$ remain distinct and dominant, with count six. In `IsCriticalClass 7` use $l=\gamma^L,z=\gamma^{-r-1}$ and $(A,B,C)=5^{r+1}(aL,1,a(r+1))$. This is the exact plus-sine convention. The leading part never dips below zero. For each fixed large real $x$ a small negative phase makes $(Ax+C)(1-\cos t)+B\sin t<0$, realized on an open arc by density. Thus the displayed class is neither stable nor oscillating and is critical. A raw first dip does not refute the tame decision or dominant-sign predicates.

**Why the search exhausts all earlier indices, including possible zeros.** Set $\phi=\arctan(1/2)$, $\tau=\phi/\pi$. Since $e^{2i\phi}=\gamma$, $y_n\ne0$ and $\tau$ is irrational. At a first **nonpositive** term with $n\ge1$ the distance $\delta=p\pi-n\phi$ to the next multiple of $\pi$ satisfies $0<\delta<\pi/2$ and $an\tan\delta\le1$. Hence $0<p/n-\tau<1/(\pi an^2)<1/(2n^2)$. A common divisor $e>1$ gives the earlier strict inequality $a(n/e)\tan(\delta/e)<1$, impossible. Legendre now forces an upper convergent $p_j/q_j$ with odd $j$ (zero-based $a_0=0$). This excludes semiconvergents and multiples. Compute all $W_n(1)$ up to $q_7=2690$ directly. They are strictly positive before $q_7$ and negative there. Monotonicity in $a$ settles all earlier indices for all $a$.

For each later upper convergent, including $j=7$, let $F_j=[a_{j+1};a_{j+2},\dots]$, $R_j=[0;a_j,\dots,a_1]$. Then $1/(q_j\delta)=(F_j+R_j)/\pi$ and $\delta<\pi/q_j$. From $x<\tan x<x/(1-x^2)$ for these small arguments,

$$\frac{F_j+R_j}{\pi}-\frac4{q_j^2}<\theta_j=\frac1{q_j\tan\delta}<\frac{F_j+R_j}{\pi}.$$

A negative means $a<\theta_j$, equality would mean zero. If $(a_{j+1}+2)/\pi_{\rm lo}\le b+1$ for the previous record $b$, the strict upper bound rules out every new parameter. Otherwise bound $F_j,R_j$ by the endpoint fractions of their next 33 digits in the indicated directions, retaining the initial zero of the reverse expansion. Using an enclosing cylinder even when all reverse digits are known includes the endpoint. Replace $q_j^2$ in the loss by $2690^2$ through $j=32$ and $2^{31}$ thereafter by $q_i\ge2q_{i-2}$. All 14 remaining rational intervals have matching floors and strict bounds. No equality at an integer is possible in a new block.

**Independent integer certificate.** [Source](../checks/astra63_w20_lane4_r5_big8_audit_check.py#L266-L460) builds its own 5,000,000-bit bounds. Machin gives $\pi=16\arctan(1/5)-4\arctan(1/239)$. Triple tangent in the first quadrant gives $\tau=(\pi-2\arctan(2/11))/(6\pi)$. For each pair $p,q$ use $d=4,14,4$ respectively with $(p/q)^2<2^{-d}$. Binary splitting of $\lfloor5000000/d\rfloor+4$ alternating terms has remainder below one unit at that scale. Round down in integer arithmetic and enclose by subtracting one and adding two. The $\pi$ interval also verifies $3.14159265358979323846<\pi<3.14159265358979323847$ by cross multiplication. No floating point enters the decisions.

A divide-and-conquer Euclidean proposal on the lower endpoint discards 120 terminal digits. For the retained digits require $a_0=0$, all others positive and the matrix product $\prod_i\left(\begin{smallmatrix}a_i&1\\1&0\end{smallmatrix}\right)=\left(\begin{smallmatrix}x&y\\z&w\end{smallmatrix}\right)$ to have determinant $(-1)^{\#\mathrm{digits}}$. Both rational endpoints $u/v$ must satisfy $(uz-vx)(u(z+w)-v(x+y))<0$. This **one full cylinder** certifies all 1,460,647 digits independently of the proposal. Last denominator length 752,518, SHA-256 `cc37198d6e1644b782bd59327e3bf2e47bda7a1e633fd744b9de8a7dda2902ac`. All decimal hashes omit the newline.

|Inclusive $a$|Odd convergent index $j$ of first $W_n<0$ at $n=q_j$|Source|
|---|---|---|
|1, 2–5, 6–7, 8|7, 35, 61, 95|Reproduced|
|9–63, 64–112, 113–125|143, 263, 1001|Reproduced|
|126–140, 141–334, 335–37204|1671, 2685, 4805|Reproduced|
|37205–41289|399847|New|
|41290–139244|400197|New|
|139245–208571|625323|New|
|208572–614408|924061|New|

For **every** $a\ge614409$ the same exclusions give $W_n>0$ through $q_{1460611}$, the last odd index tested with room for the forward cylinder. Its denominator has 752,498 digits, SHA-256 `0ed518d4c3d8b9d3f1949e02ba47cff83457bf8cbf6151e77407699552ce9289` by the same integer matrix product. No sign beyond this prefix is inferred.

|$a$|Literal $H$|Digits of first negative **index** $m=q_j-1$|$e$ with $H^e<m<H^{e+1}$|
|---:|---:|---:|---:|
|335|7772424|2450|355|
|37205|864336264|205975|23048|
|41290|959238984|206146|22951|
|100000|2323189704|206146|22009|
|139245|3234929544|322116|33871|
|200000|4646389704|322116|33320|
|208572|4845534408|476082|49154|
|500000|11615989704|476082|47300|

The checker compares full integer powers and hashes the decimal expansion of **$m$**. For $335$ its digest is `0e8995edb0f2dbc8491c2c2d081f2a97760c043852e185597535bdf9048ca71e`. For $208572$ it is `c2167fe25de57e099c06ec06c267ddb27edc39ace16605c1731409354b269c50`. The other three new digests are bound in the verifier. Thus testing even through $H^{49154}$ misses a strict first negative. This is a finite lower bound on possible search rules.

### 1.9 PROVED-FULL · Unconditional bad instances for degree and accuracy budgets

[The three-set predicate](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L54) uses the **ambient** $N$ and two strict alternatives, requiring nonempty sets and excluding zero from $A,C$. We exhibit failures at particular sizes, without assuming a valid threshold exists.

**Degree cost.** I checked [Bloom–Sawin–Schildkraut–Zhelezov, Theorem 1.2](https://arxiv.org/abs/2605.28781v1) against the v1 source (SHA-256 `eee6d535af1996ca3f1592e51bba764df3ae6b01e6f7edfdb79a93abb196c08d`). Enlarge its absolute $C$ to at least two. Infinitely many degrees $d$ admit totally real fields with sets of integers of size $X^d\le m\le(CX)^d$ for each $X\ge1$, sumset at most $C^d m$ and product set at most $2^{-d}m^2$. Fix $n$ with $\epsilon=1/(n+1)<\min(1/2,\log2/(3\log C))$. Use $X=C^2$, delete zero, call the size $N\ge m-1$ and use this same set three times. The ratio $N^{2-\epsilon}$ to the larger resulting set is at least

$$\tfrac14\min(C^{1-2\epsilon},2C^{-3\epsilon})^d.$$

This exceeds one eventually. Any valid integer threshold must therefore exceed $N$, hence be at least $m\ge C^{2d}$ for infinitely many $d$. The rounding recovers the possible lost point. A stronger choice $X=(2^{1/\epsilon}/C)(1-d^{-2})$ gives at least $(1-o(1))(2^{n+1}/C)^d$ along the same degrees. Indeed the sum ratio grows exponentially since $2^{1/\epsilon}/C>C^2$, and the product ratio is at least $(1-1/m)^2(1-d^{-2})^{-\epsilon d}>1$ since $1/m$ decays exponentially.

**New accuracy cost over $\mathbf Q$.** For every fixed $0<c<e$ (Euler's number) and all sufficiently large integers $n$, there are failures at $N>\exp((cn)^{n+1})$ even at degree one. The [prior result at a515b6f §3.6](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L231-L241) has $p^{(cn)^{n+1}}$ over $\mathbf F_p(t)$. Its exact additive invariance is unavailable here. A factor two suffices.

Choose $c<c'<e$, $P=\lfloor(c'(n+1))^{n+1}\rfloor$, $D=\lfloor\log P\rfloor$, $s=\pi(P)$, $m=\lceil s\log(D+1)/\log P\rceil$, $N=P^m$. Let $A$ consist of products of exactly $m$ distinct primes up to $P$, $B=\{1,\dots,N\}$, $C$ all products of those $s$ primes with independent exponents $0,\ldots,D$. Unique factorization gives $|A|=\binom{s}{m}$, $A\subset B$, $|C|=(D+1)^s\le N$, $|A+B|\le2N$ and $|AC|\le(D+2)^s$. By PNT, $m/s\sim1/(n+1)$ and $m\to\infty$. Stirling gives

$$\frac1m\log\frac{|A||C|}{|AC|}\ \ge\
\log(s/m)+1-o(1)-\frac{s}{m(D+1)}
=\log(n+1)+1-o(1).$$

The analogous sum ratio $|A||B|/|A+B|$ has the same lower estimate with loss $\log2/m$. Both beat $\log N/(m(n+1))=\log(n+1)+\log c'+o(1)$. Finally $\log N\sim(P/\log P)\log\log P>(cn)^{n+1}$ eventually. Thus any valid threshold has this double-exponential lower obstruction at **every** degree cap $d\ge1$. For a concrete independent instance use $P=10000,D=9,s=1229,m=308,n=19$, giving $N=10^{1232}$. The [checker](../checks/astra63_w20_lane4_r5_big8_audit_check.py#L228-L263) verifies both failures by raising to the twentieth power. Neither construction approaches the nine-fold tower in the printed statement.

### 1.10 EXACT-COMPUTED · Fresh replay receipts and limits

The designated AWS worker ran the mathematical checks at nice 10 with `OMP_NUM_THREADS=2`. Before execution I matched the 299 regular ZIP members to the manifest itself plus the exact 298 distinct relative names, sizes, hashes and unpacked bytes (8,921,760 payload bytes), and compared the archived tar and extracted Lean bytes. SHA-256 receipts follow.

|Object|Digest|
|---|---|
|BIG8_COMPLETE.zip|`59f0b9c8ca7d9c0460a2b44fb6bb57327b527313e9f524118bbdfb10e6a75816`|
|MANIFEST.json|`1742802857e76120e22ef787ea438e6a3260078e4ede3dd6cb3dfbd0d1a81fe6`|
|BIG8_REPORT.md|`26e1fac55b6fc3da61d6e719609c2171a9d7eb696ef4b5957997d9c7f66e0b78`|
|REPRODUCE.md|`74e78dcc14438f2a5d27c1ffcc51098cd1f49e24047b6b47750dde8c0de8b0e3`|
|response.md|`37bda0e25d79be4271d80fd10b6964d10b90766fd918ab1d76aad5c6006bc612`|
|Fresh all_checks.json including elapsed times|`40b42c1b09bbce046ae1ecd145b8e103c7bc5084b4c5ab15105e2c46c460fc4c`|
|Rebuilt tangent_results.json|`a972288870bda82a688d98a8ac6f53efad06048b9651dcd33704b7187a0db054`|
|Rebuilt slope_polynomial_results.json|`b79829c2b33c345dd60dc5f028f60db4f67baa2b40a9762cefb0c87f2663b069`|
|Rebuilt independent_exact_results.json|`66ad8dda6d2fe524fce00b63702aa3a4f76ef3cf5c057ab72ed6bfb5f7887683`|

On a disposable source copy, `python3 -uB verify_big8.py --selftest --symbolic --pari --extended --output all_checks.json` passed in 796.913 seconds. All 29 shared result payloads match the frozen full selftest apart from elapsed times and temporary output paths. Two additional jobs, `independent_extended_phase` and `additive_phase_range`, bring this run to **31/31**. The three focused commands absent from that driver, `rival_a/tangent_certificate.py`, `rival_a/slope_polynomial_certificate.py` and `hostile_geometry/independent_exact_checks.py` under `certificates/`, separately regenerated byte-identical results. This is fresh certificate checking. It does not recreate the original search for the 59 generators.

The driver checked 41 files, 7,424 lines, 1,090 bindings and four seals. Its **120 rejected mutations** break down as metadata 9, diagonal 14, elliptic 13, analytic graph 20, unit fibers 17, orientation 6, Minkowski 11, algebraic poles 12, deep phase 9 and cubic valleys 9. In particular, deleting a prime ideal, corrupting a phase witness and dropping an ABC premise fail. The sealed graph reports 33 exact and 28 specified-flexible, with 9 conditional, 12 partial and 20 open rows, zero whole-file proofs. These are graph-dependent counts and cannot be substituted for the repository's separately defined 28/21.

Run `python3 -B attacks/checks/astra63_w20_lane4_r5_big8_audit_check.py --selftest` with GP, SymPy and python-flint. No packet or cached digits required. **Exit 0, 64 distinct named rejections**, stdout SHA-256 `23713f181a84adbbb316eb3637dfce23bf3dcc23fe14532a571dfdbe663da858`. These are 15 Pell/metric checks, 14 field checks, four polynomial checks, five parameter checks and 26 phase/index checks. Each negative test requires its own failure label. A changed Hall coefficient, reversed local sign, incorrect wild exponent, missing CRT classes, changed CF digit, wrong initial bound, use of $q_j$ instead of $q_j-1$ and a one-unit change of the exponent all failed. Many controls test exact reported fields against recalculation. They do not substitute for the local, analytic, sieve or Néron proofs.

## 2. List A · CONDITIONAL / PARTIAL / NUMERIC

### 2.1 EffectiveSubspace implies the entire FueterPolyaExplicit target

**CONDITIONAL.** Missing for an unconditional deduction is just the indicated rational restriction of [EffectiveSubspace 20–40, 50–68](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L68) in dimensions 2 and 3. I checked `basis/subspace_to_fueter_polya.md` as follows.

In a relation $\sum_{i=1}^q c_i a_i^k=0$, $q=r+1=3,4$, take nonzero integer coefficients $|c_i|\le2^c$ and distinct nonzero absolute bases, cleared to primitive integers. Put $h=\log\max|a_i|\ge\log2$, $x_i=c_i a_i^k$ for $i\le r$. Use the coordinate forms and their sum, with list height zero. At infinity and each prime in $T$ dividing $\prod_i c_i a_i$, omit a form with maximal absolute value. Any remaining $r$ are independent, and the irrelevant finite frames can be filled arbitrarily. Outside $T$ all form values are units. The product formula gives the literal left side $1/(\mathcal H_{\rm all}\mathcal H_x^r)$ for multiplicative projective heights of all form values and the $r$ coordinates. At finite places the maxima agree and at infinity the former dominates. Hence the required exponential bound holds at source parameter zero.

The gcd of the coordinates also divides the last term and divides the lcm of the coefficients prime by prime. The largest power can be last, losing at most $r$ by the relation. Thus $h(x)\ge kh-qc\log2-\log r$, while $\sum_{p\in T}\log p\le q(h+c\log2)$. The source strict threshold holds at $k\ge8q(c+1)A_r$, by $h\ge\log2>1/2$, where the printed $A_3=2^{2^{567}}$, $A_2=2^{96^{76}2^{14}}<2^{2^{546}}$. The output relation can be made primitive integral since the so-called affine height here is projective. Its bits cost less than 2048 or 288 by $4^r(r+1)^2=1024,144$.

For [the odd-power equation](../../statements_only/statements_only/FueterPolyaExplicit.lean#L11-L17), delete zeros and group equal absolute bases with signed weights $1,3,-1,-3$. Surviving coefficients have size at most 8. A one-term relation is impossible. Descent on two to four terms increases the bit cap from 3 to at most 2051 then 2339. The last coprime ratio has both numerator and denominator to the $k$th power bounded by the opposite coefficient, so must have absolute value one, impossible. All thresholds fit since $32\cdot2052<2^{17}$ and $17+2^{567}<2^{570}$. Therefore $k\ge2^{2^{570}}$ suffices and the inclusive six-fold tower at 421 exceeds it. Every group has net weight zero. In $a+3b=0$ with $|a|\le2$ both terms must vanish. Thus matching within each pair, including signs and any zeros, gives $x=z,y=w$. No full pairing-polynomial conclusion follows.

### 2.2 ErdosSzemeredi is equivalent to ThreeSets

**CONDITIONAL.** The sole missing premise for the whole statement is [ThreeSets](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L61). Dossier `additive_polynomial/10` supersedes the changing-set iteration in 02. For $h\ge2$, $\epsilon=1/(n+1)$ choose $n'+1=(h-1)^2(n+1)$, $M=N_0(d,n')$. First remove zero. For the nonempty remainder of size $m$, set $N=m^{h-1}$. If $N<M$, translation into $hA$ gives $m^{h-\epsilon}\le M|hA|$. Otherwise, unless $|hA|>m^{h-\epsilon}$, telescoping gives some $1\le j<h$ with $|(j+1)A|\le m^{1-\epsilon/(h-1)}|jA|$. Freeze $B=jA$ for all $C=A^{(k)}$, $1\le k<h$. All sizes are at most $N$ and $B$ alone may contain zero. The additive strict alternative is impossible at every step, so $|A^{(k+1)}|>m^{1-\epsilon/(h-1)}|A^{(k)}|$. Multiplication gives $|A^{(h)}|>m^{h-\epsilon}$. Replacing the original size costs at most $2^h$, with $\{0\}$ immediate. The gap in tower inputs $10^9(h^4-(h-1)^4)(n+1)^2+1$ exceeds $h$, and incrementing a positive tower input by one at least doubles its value. Thus $2^hM$ fits the exact nine-fold multiplier, including $n=0$. The reverse follows by projection. Degree zero has no ambient field.

### 2.3 FourTermEquation gives one rational ABC exponent

**CONDITIONAL.** Only [OffLines at $N=7$ over the rationals](../../statements_only/statements_only/FourTermEquation.lean#L22-L35) on this family remains to deduce the one-exponent result. For positive coprime $a+b=c$, the packet's primewise ceiling construction $m=r_m^7/d_m$ preserves support and $d_m\le m^6$. Multiplying $r_c$ by $c$ and $d_c$ by $c^7$ indeed aligns both maxima. There is a shorter specialization. Use

$$x=(a,b,c,0),\qquad \mathbf c^{-1}=(a^6,b^6,-c^6,a^6).$$

All four coefficients are nonzero. The terms are $a,b,-c,0$ so no two sum to zero. Both vectors are primitive integral where their heights are taken. Their log heights are $\log c,6\log c$. The prime count is exactly $\log\mathrm{rad}(abc)$, since the predicate is an existence over the four coefficient valuations. The rational discriminant contributes zero logarithm and the degree plus 29 is 30. Write $A=\mathrm{ack}(13,28)$ and $B=\mathrm{ack}(13,30)$. Subtraction gives $\log c\le A\log\mathrm{rad}(abc)+B$. Since $e<3$, this yields exactly [NaturalInequalityAt](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) at $A-1,3^B$. The full family at [line 40](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L46) still needs exponents tending to one and the specified constants. The $N=6$ failure in earlier work has no bearing on this specialization.

### 2.4 Formalization and other promotion gates

* **PARTIAL, Lean status.** The audited slope proof is paper mathematics. A Lean 4.34.1 certificate must import the unaltered definitions, prove a new theorem of type `HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp` without using `HeightConjecture.statement` or any other admitted theorem, and check the dependency closure with `#print axioms` for absence of `sorryAx` and extra axioms. First isolate the equivalence of smooth-place multipliers and the product minimal lattice under arbitrary `IsCompositum` embeddings. It requires the finite presentation descent, Néron existence, minimal-differential and semistable reduction results or dedicated proofs for this family. Then construct the actual scheme, group object, dimension, torsion action and chart, formalize the fiber sum, product measure and integral bounds, and prove the closed-ray identity before extracting the strict inequality. A polynomial certificate alone never supplies this bridge. No build was attempted.
* **PARTIAL, remaining statements.** The four other [height conjuncts](../../statements_only/statements_only/HeightConjecture.lean#L303-L308) still need their own universal proofs. For the value problem the next unhandled bounded degree is six beyond the quadratic-fiber and other known reductions. Even a full `FewIfBelow` still leaves [Sectors](../../statements_only/statements_only/PolynomialValues.lean#L47-L54). For field counting one still needs uniform upper estimates across fields, beginning with a discriminant-fiber bound across unrelated presentations. For recurrence decisions the missing step is an all-depth effective hitting or avoidance theorem in the critical case. The exact prefix gives neither. The uncertified $t=600$ class number would need a new complete class-group certificate or verified unconditional saturation.

## 3. List A · HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

The following are ready for the coordinator's [active errata](ACTIVE_ERRATA.md). The tracked register is outside this three-file submission. The forecasts are already marked failed by BIG8 itself.

|Target|Exact failure|Surviving scope|
|---|---|---|
|Sealed phase forecast at $a=100000$|No negative before $10^{20000}$. First $W_n<0$ at the 206,146-digit $q_{400197}$.|Finite forecast only.|
|Sealed phase forecast at $a=200000$|No negative before $10^{20000}$. First at the 322,116-digit $q_{625323}$.|Finite forecast only.|
|Uniform raw positivity test through $H^{49154}$ at order six|The strictly positive prefix at $a=208572$ ends later, §1.8.|No conclusion against every polynomial or a decision algorithm.|
|Constant additive error at exact slope $g/2$|Equation (2) diverges even at fixed $K,g$.|The printed slack $1/(n+1)$ is untouched.|

**Implementation failures caught.** A proposed CF prefix ran too close to an endpoint to certify all its last digits. Discarding 120 and checking both endpoints proves the retained prefix. A reverse tail without the initial zero represents the wrong ratio. The final run uses $[0;a_j,\ldots,a_1]$. An offset-sign mutation is invisible modulo 11 since both traces vanish there. The control now distinguishes them modulo 121 at $j=1$. None of the failed attempts is credited as a certificate.

## 5. DO-NOT-REDO & KILL CRITERIA

* Retire prime-support-only ramification tests, real minimization in place of integral residue shifts, and brute iteration to the first dip. Sections 1.6, 1.3 and 1.8 give the specific obstructions.
* If a multiplier proof uses a valuation ring directly as a smooth finite-presentation test, require the localization descent before accepting it. If a new upper bound has bounded error at slope $g/2$, reject it by (2).
* If a phase search lacks an enclosing cylinder for **both** endpoints, discard that tail. If it checks negatives alone, require a proof excluding earlier zero terms.
* If a sieve argument leaves a nonzero translated power with an integral specialization, the progression in §1.5 kills the proposed sparsity statement. If a fixed-$p$ example assumes exact additive invariance over $\mathbf Q$, charge the actual sumset growth.
* **Next attack.** For the explicit $D=5$ sequence, bound $\log(H/\mathrm{rad}(H))$ from above by $o(\log z)$ using the exact identities $H=L_{m_0}+11$ and $m_0+5=290\cdot11^{6j}$. Separate the forced prime powers first. Any proposed estimate $\le\log m_0+O(1)$ is already killed by the simultaneous 7-adic lift. Even an upper estimate with $o(\log z)$ must account for primes outside the two forced ones.

## 6. Itemized verdict register

**32 VERIFIED · 4 QUALIFIED · 2 REFUTED.** Verdict units are the rows below. A verified implication audits the edge only and stays in List A. A qualification records the precise scope of a draft step, numerical interpretation or summary. The two refutations grade the original sealed predictions, not the corrected executive report. The new endpoint, sieve extension, sixfold saving, four additional blocks and rational boxes are independent results outside this packet tally.

|ID|Item under review|Verdict|Reason|
|---|---|---|---|
|H1|Negative Pell family, support and invariants|VERIFIED|§1.1. Fixed valuations and variable minimality.|
|H2|Dimension, geometric points and inertia|VERIFIED|Good equation, split prime-to-residue-characteristic torsion over strict henselization.|
|H3|Coordinates, wedge and embedding fiber measure|VERIFIED|Ordered product, factor $2^{-g}$ before integrating.|
|H4|Archimedean estimate including the logarithm|VERIFIED|Five regions give the stated 1000.|
|H5|Unexpanded §5.2 Néron mapping step taken alone|QUALIFIED|Essential finite type alone does not justify direct application.|
|H6|Repaired smooth-place multiplier equality|VERIFIED|Smooth neighborhood, descent, pullback and vertical generic point.|
|H7|Ideal sign and two field-degree denominators|VERIFIED|Local rescaling subtracts from the negative half-log.|
|H8|All composita, eventual infimum and strict slope|VERIFIED|Closed ray and both signs of the slope.|
|H9|Meaning of a slope certificate|QUALIFIED|Paper proof of one conjunct. No kernel proof or other conjunct certified.|
|P1|Odd degree exclusion and positive quartics|VERIFIED|Rational rays and coercive box.|
|P2|Rational null lines and quadratic fibers|VERIFIED|Integral shift, finite strips and Bernays at the quadratic endpoint.|
|P3|Irrational null lines and affine Pell dynamics|VERIFIED|Both signs on the translated lattice are available.|
|P4|Decidable boundedness, attained minimum and range|VERIFIED|§1.3, latter two on the bounded class.|
|P5|Nonzero mask residual, $r=1$ progression|VERIFIED|Integer denominator clearing, zero counted once.|
|P6|Determinant count for $r\ge3$|VERIFIED|Nonzero shift ensures irreducibility and $\alpha<1/2$ is attainable.|
|P7|Uniform $r=2,s\ge2$ and harmonic $s=1$|VERIFIED|Degree constants and separate endpoint in §1.4.|
|A1|Totally real transitive $A_5$, degree twenty|VERIFIED|Monotone pole intervals and two good reductions.|
|A2|Conductor inequalities including wild weights|VERIFIED|Subgroup fixed counts.|
|A3|Cubic-coordinate good-prime law|VERIFIED|Exact order modulo three, including the simple 5-branch.|
|A4|Wild five and exceptional quadratic split|VERIFIED|Two index computations and the scaled quartic.|
|A5|Nineteen, including the colliding branch|VERIFIED|Local root valuations and cyclic point stabilizer constraint.|
|A6|Six-value quotient and actual occurrence|VERIFIED|Six reconstructed composita plus the CRT proof.|
|A7|Original and split-pole presentation bounds|VERIFIED|Degree 15 and 5 unit equations, support counted separately.|
|A8|Global sharpness of six|VERIFIED|Unbounded field discriminants, even quotient one.|
|A9|Sharpness scope of the other endpoint|QUALIFIED|Four is sharp locally. No infinite global conclusion in this argument.|
|A10|Original seed and oriented characters|VERIFIED|59 principal ideals, balanced separate powers and opposite trace signs.|
|S1|Order, indexing, height and class predicates|VERIFIED|Six active multiplicities and $m=n-1$.|
|S2|Prefix exhaustion and ten blocks|VERIFIED|Upper convergents, earliest nonpositive reduction and strict floors.|
|S3|$7772424^{355}<m<7772424^{356}$|VERIFIED|Exact powers, §1.8.|
|S4|Three small forecasts and $500000$ positive prefix|VERIFIED|$200,500,1000$ hit before $10^{4900}$, $500000$ stays positive through $10^{20000}$.|
|S5|$100000$ negative before $10^{20000}$|REFUTED|First at $q_{400197}$.|
|S6|$200000$ negative before $10^{20000}$|REFUTED|First at $q_{625323}$.|
|B1|EffectiveSubspace to FueterPolyaExplicit|VERIFIED|§2.1, projective height and inclusive tower.|
|B2|ThreeSets equivalent to the conjunction|VERIFIED|§2.2, frozen additive set and zero removal.|
|B3|FourTermEquation to the one-exponent predicate|VERIFIED|§2.3, exact coefficient support and $3^B$.|
|B4|Exponential obstruction in degree|VERIFIED|§1.9, for sufficiently large fixed precision and infinitely many degrees.|
|R1|ZIP, 41 files and bindings and fresh prescribed modules|VERIFIED|§1.10, full runner plus three focused commands.|
|R2|Graph minima as an interpretation of dependency counts|QUALIFIED|Valid on BIG8's declared graphs only.|

Digest convention for the matching records below and in the inbox. The verifier hash is literal. In each Markdown file replace only the 64-hex report and inbox digest slots in the record by zeros before hashing UTF-8 with LF. Literal byte hashes of all three files accompany handback.

```yaml
completion_record:
  proved: "For every number field and g>0 the literal slope witnesses have unbounded excess even at g/2. Degree at most five under boundedness and the binomial mask classification hold. Six A5 ratios recur infinitely often. At height 4845534408 an order-six first negative lies strictly between H^49154 and H^49155. Rational boxes force double-exponential precision cost."
  open_assumptions: "The other four height clauses, arbitrary degrees, global upper counting and general critical recurrence decisions stay open. The boundary deductions require the indicated subspace, ThreeSets or level-seven premises. No Lean certificate."
  hunches: "none"
  refuted: "The sealed negative-before forecasts at 100000 and 200000 fail. A bounded additive endpoint error and a raw first-dip cutoff H^49154 also fail. No archive statement is refuted."
  do_not_redo: "If a phase prefix lacks two-endpoint containment discard its tail. If an exact-slope estimate uses bounded error reject it by the simultaneous 7 and 11 lift."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — proves endpoint excess on the literal model and expands the exact critical recurrence benchmark."
  audit_needed: "Check smooth descent and the simultaneous lift in 1.1 and 1.2, the shifted-power sieve in 1.5, the unit orbit in 1.7 and the reverse continued fraction in 1.8."
  next_attack: "Bound log(H/rad(H)) by o(log z) for H=2z+11 on the D=5 Lucas sequence after separating the forced local powers."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r5_hostile_audit_w20_big8.md 17a614fb3fe0849c199e77e3922db1b84e3264ea22987056b9ab45b65a637980"
    verifier: "attacks/checks/astra63_w20_lane4_r5_big8_audit_check.py 0ee13d01ebe558a2f194f11f5e4c1ef5976f133f6d8a39cc7d26a740eb4c1668"
    inbox: "wiki/inbox/20261212-213500_astra63-w20_lane4-r5-big8-audit_b8a5.md 12d28da51628f5afbd0e26539f59440ae5e15f65f2136181fdb7ff7a33088f03"
```
