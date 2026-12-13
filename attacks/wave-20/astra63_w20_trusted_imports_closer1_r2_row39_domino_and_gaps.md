# Wave 20 · Trusted imports, Closer 1, Round 2 · The Vojta chart and degree tests

**Gate C: 0/6 unchanged.** This report treats the [16 original statements](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L101-L122) individually. The new Row 39 results give a chart at **every** place, a feasible global modulus with an explicit size, descent of the exact worst case to the point field, and two sufficient tests that pay **both** printed errors. The remaining problem concerns points of high height. A gap in the supplied estimates does not disprove an archive statement.

## LOAD-BEARING PROVED

### 1. The two tests to be paid

**PROVED-FULL [equivalence | unchecked | class].** Use [SI 39, L218–238 and L294–345](../../statements_only/statements_only/VojtaConjecture.lean#L294-L345). Write $d=[F:\mathbb Q]$, $\Delta_F=\log|\operatorname{disc}F|$, $R_F=\Delta_F/d$, $A_i(x)=\operatorname{ack}(i,x+5)$, and $T_i$ for $i$ iterations of $x\mapsto2^x$. Keep the exact parentheses of [L252–262](../../statements_only/statements_only/VojtaConjecture.lean#L252-L262).

$$
 G=G(g)=T_5(10^{16}(g+1)^5),\quad M=G!,\qquad
 T(b,j)=T_3((j+2)^{2^{2\cdot10^{15}(b+1)^5}}).
$$

At $P$ outside `Δ.exceptional (max (G g) B)` all charts contain the point. At $w$, use the active indices $i$ with $\|t_{ij}(P)\|_w\le\operatorname{bound}_w(M)$ for every coordinate. Here $\|x\|_w$ includes the infinite multiplicity. A log radius is $\rho_w(N)=|\log\|N\|_w|$. For $f_i=\kappa_i,h_i,a_i$ write $c_w(f_i)=-\log\|f_i(P)\|_w$. Define

$$
 k_w=\min_i c_w(\kappa_i),\qquad d_w=\min_i c_w(h_i),\qquad a_w=\max_i c_w(a_i),
 \qquad n_w=w.\mathrm{logNorm}.
$$

The extrema are over active indices. Section 2 proves there is always one. Put $v=\log N$, $\langle b\rangle=d^{-1}\sum_w b_w$ and $x_+=\max(x,0)$. All sums at such points have finite support by the product formula and the finite atlas. In particular $\langle\rho(N)\rangle=2v$. Put

$$
 X_N=\langle k+\rho(N)+(d_w+\rho_w(N)-n_w)_+\rangle,\quad
 Y_N=\langle a\rangle-2v,\quad Y_N^0=\max(Y_N,-v),\quad Y_N^j=Y_N\ (j>0).
$$

In each test take $j\ge1$ and $t=1/(j+1),1/j$, or $j=0$ and $t=1$. Use every $N$ feasible for that cell in `Data.IsModulus`, with the extra **global** floor only for cell zero. Set $W=(8+t)v+2\log2$, $L_B(d)=(2\log(2d))^B(1+R_F)$. The two defects, each with its **own** exclusion index $\max(G,B)$, are

$$
 \mathcal D_b=X_N-tY_N^j-R_F-B-W,\qquad B=T(g+d,j),
 \tag{1}
$$
$$
 \mathcal D_u=X_N-tY_N^j-L_B(d)(B+W),\qquad B=T(g,j).
 \tag{2}
$$

By [Round 1, §2](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L15-L34) and [its interval argument](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L148-L168), nonpositivity of these two tests is necessary and sufficient for L339–345. Empty $S$ suffices since deletion costs at most $\sum_{v\in S}\log Nv/[k:\mathbb Q]$. Use $r=[F:k]$ in the first branch by monotonicity. Endpoints use the right limit with $j$ held fixed, and the floor ensures the correct slope on $\epsilon>1$. The pointwise intervals permit independent choices at each field and point. The maximum in $Y_N^0$ is **after** summation. No Weil hypothesis can be added at L339. The qualitative clause at [L347–359](../../statements_only/statements_only/VojtaConjecture.lean#L347-L359) follows from the explicit clause as in [the direct implication](../lean_direct/DirectArrow_Fable_RemainingArchive.lean#L694). The existence of some data, properness of the printed cuts and the Weil-to-modulus step use the separate [geometric argument](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L170-L174).

### 2. Pricing charts without a quantitative compactness assumption

**PROVED-FULL [theorem | unchecked | universal].** For any legal datum, write $h=g+1\ge2$ by the positive section exponent. The following deliberately loose constants suffice.

$$
 E=2^{100h^3},\quad J=2^{10000h^6},\quad U=2^J,\quad M_*=U!,\quad \mathcal Q(R)=R^{J+1}.
 \tag{3}
$$

We have $U<G$ and $6\log \mathcal Q(M_*)<T(g,0)\le T(b,j)$ for $b\ge g$. Indeed $\log \mathcal Q(M_*)\le(J+1)UJ\log 2$ and $6(J+1)UJ<2^{2J}$, while $10000h^6+1<T_3(2\cdot10^{15}h^5)$. Below, size of a polynomial means the maximum of its total degree and the base-two logarithm of its coefficient $\ell^1$ mass. The printed `Bounded` uses the **mass**, not a coefficient maximum.

**Separation calculation.** Let $\tau$ be the printed transcendence basis over $\mathbb Q$, of length $n\le s$. It is a basis because independence is given and the smooth variety has dimension $n$ over a number field. We need the affine $\mathbb Q$-closures $W$ of three kinds of tuples $Z$ in the function field.

1. Choose one coordinate on each chart and take all their reciprocals. The case $s=0$ needs no test.
2. Take the coordinates of one chart or two charts on their common domain, together with $z=1/f$ for a nonzero regular function $f$ there. The functions used are $h_i$, $\sigma_0 a_i^m$, any ratio of two equations for the same divisor, and $\beta a_i^p/(\kappa_i h_i)^\ell$ when regular, with $0\le p\le\ell\le g$, $\ell>0$ and nonzero `AlgOfSize g` function $\beta$.

3. A subtuple of $\tau$ of length $n-1$, a ratio of two $A$-equations and one chart coordinate, when $n>0$.

In all three cases $W$ is cut out set-theoretically by integral polynomials of size $\le E$. Here are details to include components and coefficients. For each primitive entry take its printed relation over $\tau$. It has positive degree in that entry by independence. Reverse the variable for reciprocals, clearing denominators. For cases 2 and 3 include the primitive factors before adjoining $z$ by one equation, for example $z\beta a_i^p=(\kappa_i h_i)^\ell$. All degrees are $\le D=4h$, masses $\le2^D$. Over the generic $\tau$ the selected solution is isolated, since each primitive has finitely many values and the last equation has nonzero leading coefficient there. Equivalently the indicated prime is a minimal prime of these equations after inverting the primitive leaders and any nonzero denominator. This also holds before localization at that prime.

Let $a$ be the length of $Z$, $r=\operatorname{trdeg}_{\mathbb Q}\mathbb Q(Z)$. If $r=a$ the closure is full and there is nothing to cut. Otherwise choose $n-r$ entries $T$ of $\tau$ independent over $\mathbb Q(Z)$, so $\mathbb Q(\tau,Z)$ is algebraic over $\mathbb Q(Z,T)$. Use indeterminate rows $\lambda_0,\ldots,\lambda_r$ of length $a$ and write $y_i=\lambda_i Z$. On the projective closure of $W$ the projection $[X_0:Z]\mapsto[X_0:\lambda_1 Z:\cdots:\lambda_r Z]$ has no centre on the variety since the part at infinity has dimension $\le r-1$. It is finite onto its image by ampleness of the pullback of $\mathcal O(1)$. Thus $y_1,\ldots,y_r$ are independent over $\mathbb Q(T,\lambda)$. With row zero added the image is a hypersurface. For **any** fixed exterior affine point $b$ over $\overline{\mathbb Q}$ its projection lies off this hypersurface at generic $\lambda$. Indeed for $Z'\in W$ the equations $\lambda_i(Z'-b)=0$ have codimension $r+1$ in row space, against at most $r$ parameters for $Z'$. Infinity stays at infinity. This uses the image of the whole projective closure, including all geometric components.

Over $\mathbb Q(T,\lambda,y_1,\ldots,y_r)$ adjoin the $r$ slice equations $y_i-\lambda_i Z=0$ to the primitive and graph equations. In the remaining variables, including $\tau\setminus T$, this is a square system of $v\le 5h$ equations. The selected solution is isolated. Indeed adjoining the graph variables $y_i$ and then localizing at the indicated independent parameters preserves minimality, and the prime becomes algebraic, hence maximal. Geometric isolation follows by base extension. Homogenize to degree $D$, perturb equation $i$ by $u X_i^D$ and append the linear form $y_0 X_0-\lambda_0 Z$. In degree $v(D-1)+1$ there are $H=\binom{vD+1}{v}$ output monomials. The multiplication matrix has a nonzero square minor of order $H$. At $y_0=1,\lambda_0=0$ select a linear-form column for every monomial divisible by $X_0$ and a perturbation column for each other monomial, divisible by some $X_i^D$. Their highest $u$ term is a signed permutation determinant. A common projective zero makes the minor vanish by evaluation.

The original isolated affine point at $u=0$ lies on a nonvertical branch of the first $v$ deformed equations. Every component there has dimension at least one in $v+1$ variables, and a vertical component through this point would contradict isolation. Set $y_0=\lambda_0 Z$ on the branch. Divide out the largest common power of $u$ **before** specializing at zero. The first nonzero coefficient $F(T,\lambda,y)$ vanishes at the projected generic point. A primitive integral irreducible factor vanishing there gives the hypersurface equation over $\mathbb Q(T,\lambda)$ by height one and Gauss' lemma. After substituting $y=\lambda Z$, its coefficients in $T,\lambda$ vanish on $W$ by independence. At $b$ at least one is nonzero by the projection argument. This proves separation.

For the size, $H\le(20h^2+1)^{5h}$, degree of $F$ is $\le DH$, mass $\le H!2^{DH}$, and it uses $\le(4h+2)^2$ parameters. For an integral factor, log mass increases by at most the sum of partial degrees of $F$. Indeed the one-variable coefficient bound by binomial coefficients times Mahler measure iterates by averaging the logarithm over each remaining unit circle. Mahler measure is multiplicative, is at least one on nonzero integral polynomials by successive leading coefficients, and is at most the mass. Substitution costs at most $DH\log_2(2h+1)$ more in log mass. Thus
$$
 H(\log_2 H+D)+(4h+2)^2 DH+DH\log_2(2h+1)<E.
$$
For instance use $\log_2 H\le5h(5+2h)$ and $\log_2(2h+1)\le 2h$.

**Coverage.** Suppose no chart is active already at radius $M_*$. Select one violating coordinate per chart. The closure in case 1 excludes zero. In the closure of the rational graph into $(\mathbb P^1)^{q+1}$ any point over $U_i$ has $i$th reciprocal coordinate $[1:t_{ij}]$, because $t_{ij}$ is regular there. These charts cover, and the projection of the graph is closed by properness over $\mathbb Q$. Consequently a separating polynomial has nonzero integral constant $c$, $|c|\le2^E$, and vanishes on the reciprocal tuple at $P$. This specialization is legitimate by [L118–132](../../statements_only/statements_only/VojtaConjecture.lean#L118-L132) since every selected value is defined and nonzero. At a finite place every reciprocal has norm $<\|M_*\|_w\le\|c\|_w$ since $c\mid M_*$. At infinity every ordinary absolute value is $<1/M_*$, making the nonconstant part smaller than one. Both contradict the equation. This proves coverage on the smaller boxes, hence on the printed boxes as $M_*\mid M$.

**Uniform local estimate.** In case 2 the coordinate ring is $k[t_i]$ or $k[t_i,t_j]$ by `IsCoordinates` and the closed diagonal for the intersection. It is integral over the corresponding $\mathbb Q$-subalgebra since $k/\mathbb Q$ is finite. Reversing a monic relation for $f$ shows that the affine closure avoids $z=0$. Take the separating equations $P_i(x,z)$ just constructed. At $z=0$ a finite family has no common zero over $\overline{\mathbb Q}$. For clarity, a quantitative certificate follows from the degree bound in Kollár, *Sharp effective Nullstellensatz*, JAMS 1 (1988), 963–975. Cube the nonconstant restrictions to avoid degree two, discard zeros and use a nonzero constant directly if present. With $m'\le2g$ coordinates, degree $T'=(3E)^{m'+2}$ suffices for the products in an identity for one. This loose version also covers one variable by the Euclidean algorithm and zero variables by inspection.

Choose independent monomial multiples of the cubed restrictions spanning one in that degree, at most $S'=(T'+1)^{m'}$. Clear denominators using a nonsingular square submatrix. Its determinant and the numerators have absolute value at most $S'!\,2^{3ES'}$. Lifting the identity back to the $P_i(x,z)^3$ gives on $W$
$$
 c=z H_0(x,z),\qquad 0<|c|\le 2^J,\qquad \mathrm{size}(H_0)\le J.
$$
Indeed $\deg H_0\le T'+3E$ and $\log_2\|H_0\|_1\le 1+\log_2 S'+S'(\log_2 S'+3E)+3E$. Both fit $J$ by $\log_2 S'\le 2h(1+2h(2+100h^3))$. For $R=M_*$ or $R=M$, on the corresponding coordinate box, this implies
$$
 \log\|f(P)\|_w\le \rho_w(\mathcal Q(R)). \tag{4}
$$
For $\|f\|_w>1$ use $|z|<1$ and the mass bound at infinity, and $c\mid R$ at finite places. Zero values require only the multiplicative version. In these applications $h_i$ is regular because the given normal-crossings equations are regular at closed points, and regularity on this Jacobson scheme is open. Ratios on overlaps are units by the equation test, and $\sigma_0a_i^m$ is regular by `IsSection`.

### 3. A uniform feasible modulus and descent to the point field

**PROVED-FULL [theorem | unchecked | universal].** Take $q_0=\mathcal Q(M)$. This is a feasible modulus even for cell zero. This assertion concerns **existence of some triple**. A supplied triple need not obey this particular modulus.

At any point off the relevant divisor, two active charts containing it have centres differing by at most $\rho_w(q_0)$ by (4) in both directions. Hence all three interval intersections are nonempty. For $A$ use the upper endpoint $\min_i c_w(a_i)+\rho_w(q_0)$ when constrained. On the complement of `exceptional G` all places are covered, $\sigma_0$ is a unit, and (4) gives
$$
 m\,c_w(a_i)\ge\log\|\sigma_0(P)\|_w-\rho_w(q_0).
$$
The normalized average of the chosen endpoints is at least $2(1-1/m)\log q_0\ge0$. At other points choose any permitted values, zero at unconstrained places. On each fixed point the constrained intervals force zero at almost all finite places off support, since eventually a containing chart is active and the equations are units there. These choices define local functions of exactly [the required type](../../statements_only/statements_only/VojtaConjecture.lean#L169-L187). The Round 1 square cutoff now reads **$N\le(G!)^{2(J+1)}$**, without any existential modulus parameter.

**PROVED-FULL [equivalence | unchecked | universal].** In (1) and (2) one need only test $F=k(P)$, the image of the residue field in $F$ under `P.eval`. Indeed a local homomorphism to a field kills the maximal ideal and embeds the residue field. Since the point is algebraic over $k$ its image is closed and the induced point over this subfield satisfies `eval_const`. Denote this field by $E_0$ and let $w\mid v$ in $F/E_0$.

For $m_w=[F_w:(E_0)_v]$ all log centres and radii upstairs are exactly $m_w$ times their downstairs values. Thus chart membership is identical and extrema scale, even though a supplied local function need not descend. Normalized $Y_N^j$ is invariant including its floor. The only loss is the cap $n_w=f_w n_v$ at a finite place, where $m_w=e_w f_w$. For $x=d_v+\rho_v(N)$ one has
$$
 (m_w x-f_w n_v)_+-m_w(x-n_v)_+\le(e_w-1) f_w n_v.
$$
The upper bound is attained when $x\ge n_v$. The sum divided by $[F:\mathbb Q]$ is bounded by $R_F-R_{E_0}$ by the relative different and discriminant tower formula. The larger $B$ in (1) only enlarges the excluded set. In (2) $B$ stays fixed, and $(2\log(2d))^B(B+W)\ge1$ is increasing with $d$. Thus both defects upstairs are bounded by their downstairs versions. Feasibility is global in the point and field, so the same $N$ applies. The converse just restricts the quantifier.

A further redundancy is exact. On the point field, wherever $T(g+d,j)\le G$, (1) pays (2) at the **same point**. The cuts then coincide. Indeed $2^B\ge T_6(2\cdot10^{15}h^5)>G$ for $B=T(g,j)$. More precisely $2\log2>4/3$ and $(4/3)^B>G$ since $(4/3)^3>2$ and $B/3>\log_2 G$. Thus $L_B(d)(B+W)\ge R_F+T(g+d,j)+W$. When $T(g+d,j)>G$ this argument cannot enlarge the unbounded cut. For $j\ge2$ the right endpoint $1/j$ is paid by the left endpoint of cell $j-1$ by monotonicity in $B$ and identical feasibility. At $j=1$ do not make this substitution without the cell-zero floor.

### 4. Two ranges where both printed errors suffice

**PROVED-FULL [implication | unchecked | class].** Define the zero-radius expression
$$
 C(t)=\langle k+(d_w-n_w)_+-t a\rangle.
$$
This uses the printed active sets and does not presume that $N=1$ is feasible. For either branch write $Z_b=1$, $Z_u=L_B(d)$, $P_b=R_F+B+2\log2$, $P_u=L_B(d)(B+2\log2)$. Then
$$
 \mathcal D_s\le C(t)-P_s-\big((8+t)Z_s-4-2t\big)\log N,\qquad s=b,u. \tag{5}
$$
The positive part is one-Lipschitz, the floor can only help, and $\langle\rho\rangle=2\log N$. The coefficient in parentheses is at least $4-t$. This holds on **all** feasible boxes at once.

**Height range.** Let $H_\tau=h([1:\tau(P)])$ be the absolute projective logarithmic height. For a nonzero function of `AlgOfSize g` divide its witnessing polynomial by the largest power of its own variable. The nonzero extreme coefficients in $\tau$ are units at the point by the printed cut. The function and its inverse are then integral over the local ring, hence regular by smoothness and normality. The specialized polynomial is nonzero and the height of its coefficient vector is at most $gH_\tau+g\log2$ by the local triangle inequalities. Dividing by its leading coefficient and using the univariate root bound, with a factor two only at infinity, gives
$$
 h_1(f(P))\le H_*=gH_\tau+(g+1)\log2.
$$
Sum positive and negative parts by the product formula for each of the $q+1$ equations of each kind. Even a different chart at every place costs at most
$$
 C(t)\le(2+t)(q+1)H_*.
$$
Thus either test passes whenever its $P_s+((8+t)Z_s-4-2t)\log N$ reaches this last value. The criterion prices a fixed point and does not guarantee the existence of a point outside the exceptional cut at small height.

**Section range.** Suppose there are $0\le p\le\ell\le g$, $\ell>0$, and a nonzero `AlgOfSize g` function $\beta$ with $\beta a_i^p/(\kappa_i h_i)^\ell$ regular on every chart. This is a certificate by a section of $pA-\ell(K+D)$. Both defects are strictly negative for **all** the tests with $t\ge p/\ell$. In particular $p=0$ handles every cell, including all degrees. To see this select one chart per place at radius $M_*$, put $b_w=\rho_w(\mathcal Q(M_*))$ and denote its three centres by $k'_w,d'_w,a'_w$. The chosen chart is active at the printed radius. By (4) and the unit argument above,
$$
 d'_w\ge-b_w,\qquad
 \ell(k'_w+d'_w)-p a'_w\le b_w-\log\|\beta(P)\|_w,\qquad
 m a'_w\ge\log\|\sigma_0(P)\|_w-b_w.
$$
Use $(d'_w-n_w)_+\le d'_w+b_w$ and the product formula twice. This gives
$$
 C(t)\le2\log \mathcal Q(M_*)\left(1+\ell^{-1}+(t-p/\ell)/m\right)
 \le6\log \mathcal Q(M_*)<T(g,0).
$$
Equation (5) finishes. This also handles dimension zero with $\beta=1,p=0,\ell=1$, since all local rings are fields. For a positive-dimensional example on $\mathbb P^1_{\mathbb Q}$ take coordinates $x,1/x$ on two charts, $\tau=x$, $\phi=1/x$, $(\kappa_i)=(1/x,x)$, $(h_i)=(x,1/x)$, $(a_i)=(1,1/x)$ and $\sigma=(1,x)$, $m=1$. These are $K=\operatorname{div}(dx/x)$, the reduced boundary $0+\infty$ and $A=\infty$. All relations fit $g=2$, and $\beta=1$ works. Choosing the coordinate of norm at most one even gives $C(t)\le0$. On a curve with $\deg(K+D)>0$ there is no such certificate with $p=0$, by degree.

### 5. A compulsory lower price for every modulus

**PROVED-FULL [theorem | unchecked | universal].** In positive dimension a feasible $N$ satisfies
$$
 2E\,\operatorname{ord}_p N\ \ge\
 \left(\operatorname{ord}_p M-\lfloor E/\log_2 p\rfloor\right)_+
 \quad\text{for every prime }p,\qquad
 \log N\ge\frac{\log M}{3E}. \tag{6}
$$
In particular the formal zero-radius expression in (5) is never itself a feasible modulus-one test here. This saving uses the full scope of `HasModulus`, which tests **all** point fields and does not exclude the exceptional cut.

Some ratio $y=a_i/a_j$ is transcendental over $\mathbb Q$. Otherwise every $a_i/a_0$ and its inverse would be integral over each normal local ring and would be units there. Then $\sigma_l a_0^m$ would be regular everywhere, hence algebraic constants by properness, contradicting the independent ratios. Complete $y$ by an $(n-1)$-subtuple $T$ of $\tau$ to a transcendence basis. For each coordinate $x$ on charts $i,j$ the closure of $(T,y,x)$ is a hypersurface. Case 3 of §2 gives a nonzero integral relation of size $\le E$ and of positive degree in $x$. Its leading coefficient is a nonzero polynomial in $T,y$.

Fix $p$, let $b=\lfloor E/\log_2 p\rfloor$, $a=\operatorname{ord}_p M>b$, and $\delta=(a-b)/E$. In the ordinary extension of $|\cdot|_p$ choose $|T_l|=1$, $|y|=p^\delta$ so **all** the leading coefficients have norm at least $p^{-b}$. Indeed put $y=p^{-\delta}Y$ using an algebraic choice. The Gauss norm of each leading coefficient in $T,Y$ is at least $p^{-b}$ by its integer coefficients. Divide by a largest coefficient and avoid the zeros of the finitely many nonzero reductions on the torus over $\overline{\mathbb F}_p$. These choices can be made with algebraic numbers, and their product of open balls is Zariski dense. The rational map to $(T,y)$ is dominant. Restrict its domain to the common charts, off the $A$ support and all poles used, and intersect the balls with a dense open in its image. Take a geometric lift, over some number field with the chosen place. Dominance over $\mathbb Q$ suffices here since one may choose the embedding of the constants along with the point.

Every other coefficient has norm $\le p^{\delta E}$. The nonarchimedean root bound gives $|x|\le p^{b+\delta E}=p^a$ on both charts. Thus both are active at the **printed** radius. The two $A$ intervals must intersect. Dividing the log discrepancy by the common local degree times $\log p$ gives $\delta\le2\operatorname{ord}_p N$, proving the local assertion. Summing loses at most $2^E E\log2$ in the numerator since $b=0$ for $p>2^E$. This is $<(\log M)/3$ by (3) and $M\ge2^{G-1}$. This proves (6).

For example **all** primes $2^E<p\le G$ must divide $N$. Combining (5) and (6), the field-independent sufficient test $C(t)\le P_s+(\log M)/E$ pays either branch at every feasible $N$. This is still a height inequality on an unbounded set of residue points.

### 6. D2 · From smooth affine points to a single moving binary form

**PROVED-FULL [implication | unchecked | class].** The following paper calculation targets [13 L47–52,101–107](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52), [26 L57–68](../../statements_only/statements_only/MordellPlaneCurves.lean#L57-L68) and [14 L73–122](../../statements_only/statements_only/EffectiveMordellSharp.lean#L73-L122). Retain the [Round 1 genus dictionary, singular-point resultant and comparison of max to both coordinates](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L194-L209). Set
$$
 A=2^{420},\quad B_0=2^{55},\quad L_d=1+\log d,\quad
 S_K=d^{-1}\sum_{\mathfrak p\in S}\log N\mathfrak p,\qquad U_0=1+H .
$$
Here $K$ has degree $d$, $H$ bounds each **absolute** coefficient height and $m$ is the actual plane degree. For the two special clauses take the printed sum of coefficient heights as $H$. Each qualifying irreducible plane curve has $m\ge3$ by genus and the number of poles. Put $\kappa=2g-2$ for Mordell and $2g-2+n$ for Siegel, with $n$ the number of geometric branches above infinity. Use $S_K=0$ for Mordell. The following estimate includes singularities of the projective closure.

Choose $0\le c\le m$ integral so $t=x+cy,w=y$ gives a polynomial $F(t,w)$ monic of degree $m$ in $w$ after scaling. Avoid the roots of the top binary form at $(-c,1)$. Put $D=\operatorname{disc}_w F$ and let $J_0$ be its monic squarefree part. Homogenize $J_0$ with one additional factor marking infinity to obtain $J$. Then
$$
 3\le r=\deg J\le m(m-1)+1,\quad h(J)\le m^{10}U_0,\qquad h([1:t:w])\le h(t)+m^6U_0.
$$
The degree follows from the discriminant weights and $\deg F_j\le m-j$ for the coefficient of $w^j$. The lower bound follows from the branch count below. The vector height of $F$ is at most $m^5U_0$ by expansion of the shear, using at most $\binom{m+2}{2}$ original coefficients and mass growth $\le(1+m)^m$. The monic root bound scaled by $\max(1,|t|)$ gives the point estimate. The Sylvester determinant with $\le2m$ rows gives $h([1:D])\le m^9U_0$. The univariate factor bound by Mahler measure gives the stated $J$ estimate.

At each finite discriminant root $\alpha$ write a primitive Puiseux expansion $t=\alpha+z^e$, $w=\sum a_i z^i$, $e\le m$. At infinity use $1/t=z^e,w/t=\sum a_i z^i$ and $u^m F(1/u,w'/u)$. The substituted monic polynomials have bidegrees $\le(m^2,m)$ and height $\le m^{13}U_0$ by the root bound for $\alpha$ and binomial expansion. [Bilu–Borichev, *Remarks on Eisenstein*, Cor. 4.6 and Thm. 6.1](https://arxiv.org/abs/1112.2290v2) imply
$$
 h([1:a_0:\cdots:a_{m^5}])\le m^{23}U_0 .
$$
Indeed the common majorants have heights $\le H'+\log3$ and $\le(3m-1)H'+3m\log(m^3)+7m$ for $H'=m^{13}U_0$. Exclude poles of coefficients of $F,J_0$, primes over $p\le m$, nonunit leading coefficient of $D$ and nonunit discriminant of $J_0$. Their normalized weight is $\le m^{17}U_0$ by the product formula and the same determinant estimate. At every other place the initial nonzero discriminant coefficient on each translated chart is a unit. This follows by factoring $D$ into its leading coefficient and powers of distinct roots, whose differences are units. At infinity use the reversed discriminant. The local Eisenstein bound then makes all series coefficients integral.

Inertia fixes the marked roots and the series coefficientwise. For the latter, put the expansions in a common fractional parameter. The product of squared initial differences is a unit by the initial discriminant, so distinct integral expansions remain distinct on reduction. At a contact with $\alpha$ choose an $e$th root of $t-\alpha$ on the branch giving the specified $w$. The series converge there, and distinct expansions specialize to distinct values because their leading differences are units. Inertia fixes the rational value $w$, so it fixes the chosen parameter by primitivity. Its valuation is at least one in downstairs integer units. The same proof works at infinity. This is what pays **full branch order** at each good contact.

For a smooth point off $J(t)=0$ define
$$
 E_m(J,t)=(r-2-1/(4m))h(t)-N_K^{(1)}(J,t).
$$
Scale the form and point separately to locally primitive tuples, count each contact prime once, and divide by $d$. We obtain
$$
 \max_j h_1(P_j)\le m^{100}U_0+\frac{2m}{\kappa}
 \big(S_K+\max(0,E_m(J,t))\big). \tag{7}
$$
In fact Riemann–Hurwitz gives $q=m(r-2)-\kappa$ geometric points above the marks, omitting the infinity fibre only for Siegel. Write $b=2m^2$, $k=2mq+\lfloor m/2\rfloor$. Independent monomials $t^i w^j$, $j<m$, $i+j\le k$, number $m(k+1)-m(m-1)/2>bq$. Impose order $b$ on each of these $q$ branches, using the degree-$k$ homogenization at infinity. Since $q\le m^3$, the jets used have length $\le m^5$. There are $\le m^6$ rows and $\le m^7$ columns. Row heights are $\le m^{30}U_0$ by powering the bounded jets and summing convolution terms, with $k\le 3m^4$. The kernel descends to $K$ by Galois stability. Pivot minors give a nonzero $V$ over $K$ with $h(V)\le m^{40}U_0$ since reduced echelon entries are invariant. If $V(P)=0$, its resultant with $F$ is nonzero by the $w$ degree, giving $h(t)\le m^{60}U_0$. Otherwise the local order estimate bounds the primitive evaluation of $V$ by its local coefficient norm times $(N\mathfrak p)^{-b}$ at each good counted contact, with the coordinate factor of degree $k$ restored before applying the product formula. Thus
$$
 N_K^{(1)}(J,t)\le S_K+(k/b)h(t)+m^{60}U_0.
$$
Only Siegel infinity contacts require $S_K$, by integrality of the two affine coordinates. Since $k/b\le r-2-\kappa/m+1/(4m)$, subtracting leaves at least $\kappa/(2m)$. This proves (7) after undoing the shear. The omitted zeros of $J$ are small by the univariate root bound.

### 7. D2 · Cubics suffice for the remaining all-degree Siegel clause

**PROVED-FULL [implication | unchecked | class].** Assume the printed `AllDegrees.Mordell`. Then `AllDegrees.Siegel` is equivalent to its restriction to actual degree three, with $B_0=2^{55}$ unchanged. Here is the reduction and its field cost.

Write $T(C)$ for the assertion over every number field $M'$ and $u\ne0,1$ that
$$
 h(u)\le C\big(\operatorname{rad}_{M'}(u)+R_{M'}+L_{[M':\mathbb Q]}^{B_0}\big),
$$
where the radical counts the union of finite nonunit places of $u,1-u$, normalized by absolute degree. Assuming $T(C)$, for $g=0,1$ and $C\ge1$ we claim
$$
 h_1(P_j)\le C m^{300+3B_0}(H+S_K+R_K+L_d^{B_0}). \tag{8}
$$

Choose three infinity branches in genus zero, one $O$ in genus one, defined over an extension of degree $\le m^3$ or $m$ and unramified outside the exclusions of §6 by the inertia argument. In genus zero choose the coordinate $X$ with values $0,1,\infty$ at these branches. In genus one take nonconstant $X\in L(2O)$. Both have $X=V(t,w)/D(t)$ with $\deg V\le m(m-1)+2$, $\deg_w V<m$. Indeed Lagrange interpolation of the conjugate values over the $m$ roots of $F$ clears finite denominators upon multiplication by $D$. Each root grows at most linearly at infinity, each $X$ at most quadratically, and the products of differences and Lagrange numerators have total weight at most $m(m-1)$. Impose the prescribed pole bounds on $V/D$ at the zeros of $D$ and infinity and, in genus zero, the two finite values. These are linear jet constraints. Orders at finite points are at most $m\deg D$. At infinity homogenize at degree $m(m-1)+2$, requiring at most $m(m(m-1)+2)$ terms. In genus one select a basis vector outside the constant subspace. The same jet and pivot estimates give $h([1:V])\le m^{45}U_0$ after normalization.

Eliminate against $DX-V$ in either variable, removing any common content before taking a primitive irreducible factor. Sylvester determinants and the multivariable factor estimate of §2 give degrees $\le m^{12}$ and heights $\le m^{60}U_0$. For example the input degrees are at most $m^2+2$ and the determinants have order $\le2(m^2+2)$. A primitive relation in $t,X$ has no identically vanishing specialization at finite $X$ since its coefficients in $t$ are coprime. Hence $h(t)\le m^{70}(U_0+h(X(P)))$. The relation can be made monic in $X$ over the polynomial ring in $t$ since $X$ is regular over the affine line. In genus zero the inverses of $X,1-X$ are regular there too, so the specializations at zero and one in $X$ are nonzero constants. Thus $u=X(P)$ is a three-mark unit outside $S$ and the coefficient exclusions.

In genus one choose $Z=t$ or $w$ outside the quadratic quotient field generated by $X$. Its quadratic equation over $X$ has discriminant $c L(X)^2\prod_{i=1}^3(X-\beta_i)$ since infinity is the fourth branch value. Exclude primes above 2, coefficient poles, nonunit scalar $c$ and nonunit branch differences. Exact discriminant zeros give small height directly. Otherwise $T=X(P)$ is integral at good places off $S$, and the positive orders of $T-\beta_i$ are even because the discriminant evaluates to a square and the branch residues are distinct. Adjoin the $\beta_i$ and $r_i^2=T-\beta_i$. This costs degree $\le48m$ over $K$, unramified outside these exclusions and $S$. Set $u=(r_1-r_2)/(r_1-r_3)$, $z=r_1-r_3$. Both $u,1-u$ are units there since $(r_i-r_j)(r_i+r_j)=\beta_j-\beta_i$. Recover $T$ from
$$
 (1-u)z^2=(\beta_2-\beta_1)/u-(\beta_3-\beta_1),\qquad
 2r_1=z+(\beta_3-\beta_1)/z,\qquad T=r_1^2+\beta_1.
$$

In both genera the final field $M'$ has degree $\le m^5$ over $K$. The radical and $R_{M'}-R_K$ are each $\le S_K+m^{130}U_0$. Indeed the determinant polynomials have at most $(m^{12}+1)^2$ coefficients, with individual heights $\le m^{60}U_0$ after a pivot normalization. The quadratic discriminant uses products of two such polynomials and the branch values satisfy its univariate root bound. Charge poles, leading coefficients, scalar and differences by both signs of their heights, at most a further $m^5$ for descending exclusions. The different above the support adds at most $\log((m^5)!)$ for wild ramification by the local bound $e-1+e\,v_p(e)$ in unramified-base valuation units, with base ramification multiplying the last term over a ramified base. This fits the claimed exponent. Recovery and the relation for $t$ give $h_1(P_j)\le m^{140}(U_0+h(u))$. Now $1+5\log m\le m^3$ and (8) follows.

The cubic $x(x-1)(y-x)=1$ has height cost zero and function field $K(x)$ with exactly three pole branches. Substituting $x=u$, $y=u+1/(u(u-1))$ and choosing the radical support gives $T(3^A)$ from the cubic estimate. For $m\ge4$, $(m/3)^5\ge m$ and $A>5(300+3B_0)$ pay (8) within $m^A$. Genus $\ge2$ uses Mordell directly. Alternatively the fixed affine Fermat quartic $x^4+y^4=1$ gives $T(4^{A+5+B_0})$ by adjoining fourth roots of $u,1-u$, degree $\le16$, ramification only at 2 and the radical. Use $1+\log16<4$ and $h(u)=4h(x)$. This pays the low-genus estimate for $m\ge5$ since $(m/4)^8\ge m$ and $A>8(305+4B_0)$. Neither argument supplies the cubic estimate itself.

## CONDITIONAL / PARTIAL / NUMERIC

### 8. What the pins actually give

**CONDITIONAL [implication | unchecked | class].** Rule 9 applies to the following interfaces. Short labels below refer precisely to these declarations. The *frozen manifest* *(pinned Tier-1 external import)* and its adjacent JSON theorem lists supply the binding. None of the upstream proof bodies is being assessed. A challenge placeholder is not an axiom in this calculation.

- **TV** *L281–292* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality] gives coefficient one on the normalized log discriminant of the least field. The same module's [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.height_bound_on_open] and [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.strong_bombieri_lang] use projective geometrically integral hypotheses for their respective open and exceptional-locus conclusions.
- **EV** *L1013–1055* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage], [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct], [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct]. The last allows every integer in positive dimension, with a new cut. The corresponding [paper statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L284) is [trusted_external_import | openai/math@0a7d702b | Vojtas-conjecture-and-strong-Bombieri-Lang, thm:vojta].
- **UV** *L257–300* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality]. With both fields equal and $b=1$, `charge` is zero, and the price is $C(u)d^u(1+R_F)$ with the cut **before** $u$ and constant **after** $u$.
- **ABC** *L50–64* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc]. At $n=2$ the exceptional polynomial equals one. The [moving form premise](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L188-L197) is [trusted_external_import | openai/math@0a7d702b | The-abc-conjecture, thm:binary]. Its authors explicitly leave the error constant ineffective at L364–372.
- **EZ** *L996–1022* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound] and [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing] concern the specified immersions. The [Round 1 pin comparison](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L136-L144) still applies to the other 382/384 and Google interfaces. No Google declaration is needed as a proof premise here.

**A cofinal result for 39 [implication | unchecked | class].** Fix an input size bound $g_0$ and finitely many cells $0\le j\le j_0$. Regard the **same** data as size $g'\ge g_0$, by weakening the size tests. For all sufficiently large $g'$ the following hold simultaneously for every datum originally of size $\le g_0$.

1. Both tests pass at any previously fixed finite bound on $d$, uniformly in the discriminant.
2. The bounded test passes in all degrees for which $1+R_F\le\sqrt{T(g'+d,j)}$.
3. The unbounded test passes with arbitrary discriminant up to $d\le B^{B/2}$, $B=T(g',j)$.

Here “sufficiently large” is existential and depends on the initial bounds. This does not authorize changing $g$ in the actual theorem.

To prove it, identify $\tau$ with abstract indeterminates. The finite list of bounded integral polynomials gives only finitely many possible tuples of presented functions in a fixed algebraic closure of $\mathbb Q(\tau)$. The first coordinate chart generates the function field over $\mathbb Q$ and its algebraic constants form a finite extension, hence allow only finitely many subfields $k$. The affine charts are determined by their coordinate rings inside this field. Two schemes with the same list are isomorphic by gluing the corresponding chart maps. They agree on overlaps by separatedness and equality at the generic point, and the inverse glues likewise. Unit changes in the divisor representatives do not change the test. Thus there are only finitely many systems to compare up to these identifications.

On each system use a fixed chart per place from the **small** boxes of §2 at the original size, independent of $g'$. Its expression as in §4 dominates $C(t)$ for every larger printed radius. The log centres computed there give the corresponding model heights up to a fixed additive constant. Indeed spread the charts, equations and frames over the complement of finitely many primes. An integral coordinate tuple there extends to that affine model. Consequently the truncated count is the model contact there. At remaining places compare the frames on the compact coordinate box in the corresponding analytification, where ratios of trivializations are units locally. The negative part for the effective equation is bounded by (4). These errors are bounded after division by $d$, uniformly over extensions. This is the [model comparison in Round 1](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L170-L180). Every fixed proper exceptional subset returned by TV or UV is swallowed for sufficiently large $g'$ since its part in chart zero has $\tau$-image of dimension $<n$ over $\mathbb Q$. Clear denominators of one nonzero vanishing polynomial, using properness of the cut for $n=0$.

Apply TV at the fixed degree ceiling and endpoint, and UV with $u=1$ on the point field. By finiteness one obtains $C(t)\le R_F+C_0$ in the first range and $C(t)\le C_1d(1+R_F)$ in the last two, with fixed constants. For range 2, $\sqrt{T(g'+d,j)}\ge C_1 d$ uniformly once $g'$ is large, already by the exponential lower bound. For range 3 and $d\le 2^B$, the endpoint $d=1$ is harmless, and for $d\ge2$ use $2\log(2d)>2$. For $2^B<d\le B^{B/2}$ use $2\log(2d)>B$. This pays $C_1d$ inside $B(2\log(2d))^B$, proving all three claims via (5). In particular even an affirmative result for every fixed finite degree and cell range after this size change would not give the posted Row 39.

### 9. D2 · The exact missing numerical comparison

**CONDITIONAL [implication | unchecked | class].** In (7) the following two **sufficient** bounds for $E_m$ isolate a common quantitative target. They need not be necessary for each individual plane curve.
$$
 \begin{aligned}
 m^{A-16}(1+h(J)+R_K+L_d^{B_0}) &\qquad\text{for general 14},\\
 (15md)^{2\cdot10^8 d-16}(1+h(J)+\Delta_K)
      +(15md)^{4\cdot10^{15}d-16} &\qquad\text{for both special clauses and 13/26}.
 \end{aligned} \tag{9}
$$
The loss of 16 powers covers $2m$, the bound $m^{10}U_0$ and the fixed factors, while $m^{100}U_0$ fits the remaining slack. In [13 and 26](../../statements_only/statements_only/MordellPlaneCurves.lean#L57-L68) this restores exactly
$$
 (15\delta d)^{2\cdot10^9d}(1+H+\Delta_K)+(15\delta d)^{4\cdot10^{16}d}.
$$
In 14 the general cap is $\delta^A(H+R_K+L_d^{B_0})$ with $+S_K$ **inside** the parentheses only for Siegel. For the special cases retain exponents $2\cdot10^8d,4\cdot10^{15}d$, the base $15Nd$ for each eligible dehomogenization and $15(m_f+1)d$ for a polynomial of degree $m_f$. Use the printed sums `hP` and `hU`. Dehomogenizing preserves the coefficient bound, and $s^N=f(t)$ has plane degree $\le m_f+1$, with genus at least two by $a(N-1)\ge3$ and $m_f=aN$ or $aN-1$. Directly, the degree-$aN$ binary form of $f$ includes infinity exactly in the second case. Off bad content primes the contact orders are multiples of $N$ by the equation. Bad content costs at most $2hU(f)$ by taking one nonzero coefficient. Hence
$$
 N^{(1)}\le 2hU(f)+(aN h(t)+hU(f)+\log(m_f+1))/N.
$$
With tolerance $1/2$ the remaining slope $a(N-1)-5/2$ is at least $1/2$.

**What can be paid.** For each fixed actual degree $m$, TV and UV give
$$
 E_m(J,t)\le\min\{c_{m,d}(1+h(J))+R_K,\quad
 c_m(1+h(J))+C_{m,u}d^u(1+R_K)\}\quad(u>0). \tag{10}
$$
For the transfer, stratify the squarefree coefficient space over $\mathbb Q$. On each irreducible stratum resolve its projective closure times the line with the reduced incidence divisor. Over a dense smooth base open incidence is étale and the log canonical class has line degree $r-2$ plus a base term. Errors supported over a proper base locus are bounded above and below by a fixed multiple of a base hypersurface height plus a constant. Indeed choose a hypersurface containing the locus but not the generic point and dominate every vertical component by its pullback with multiplicity. A fixed base line bundle on the smooth projective base resolution is bounded by a multiple of the pulled-back projective height on a smaller open by bigness. Use the big pullback of $\mathcal O(1,1)$ at tolerance $1/(4m)$. Each good contact upstairs projects into incidence by spreading the morphism, and the finitely many bad primes cost a bounded amount. A proper exception on the generic line gives a nonzero equation for $t$ over coefficient parameters. On shrinking the base, the root height is $O(1+h(J))$ by clearing denominators. Recurse over the proper base complement. For TV use the different for contact loss as in §3. For UV take both fields $K$, so the relative bound is one. Its exceptional set precedes $u$, allowing the same coefficient slope for all $u$. There are finitely many $r$ at fixed $m$.

Consequently **13/26 and both special clauses of 14 hold for each fixed actual degree and all sufficiently large field degrees** under the imports. Indeed $u=1$ in (10) costs at most a fixed multiple of $d+\Delta_K$ plus the coefficient term with fixed slope. Both are absorbed by the printed special powers as $d$ grows. No numerical threshold has been obtained. At fixed input the EV procedure of [Round 1 §8](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L211-L217) still leaves a finite smooth-point test. The missing estimate is uniform at the original input, including points in the cut, and the first line of (9) still requires a degree-log power.

### 10. An explicit covered high-height test for the unbounded comparison

**PROVED-FULL [theorem | unchecked | class].** Here is a family where even optimizing the *permitted error envelope* over relative bases, relative degrees and tolerances does not by itself pay (2). This is a test of the inference from UV. It is not a positive defect for SI.

On $\mathbb P^1_{\mathbb Q}$ take $g=3$ with charts $x,y=1/x$, $\tau=x$, $K=\operatorname{div}(dx)$, $D=[0]+[1]+[\infty]$, $A=[\infty]$. Use $\phi=1$, $\kappa=(1,x^2)$, $h=(x(x-1),y(y-1))$, $a=(1,y)$, $m=1$, $\sigma=(1,x)$. For the second boundary equation $z$ use $x^2z-1+x=0$, degree three and mass three. All other relations have degree at most two and mass at most three. Take $t=1/2$ as the left test in cell $j=1$, $N=\mathcal Q(M)$ of §3, $B=T(3,1)<G$. There is no section of the indicated type in §4 since $\deg(K+D)=\deg A=1$.

Choose a prime $2^{G^4}<p<2^{G^4+1}$ by Bertrand, a root $\alpha$ of $X^p-2X-2$ and $x(P)=2^p+\alpha$. Eisenstein at two gives $d=p$ in the minimal field. No nonzero polynomial in $\tau$ of degree at most $G$ vanishes there. All other exceptional tests pass, and the charts are covered by §2. Every conjugate of $\alpha$ has modulus at most three, so $H_\tau\ge\log(2^p-3)$. The polynomial discriminant has absolute value at most $p^p2^{p-1}+(p-1)^{p-1}2^p\le(3p)^p$. Hence $R_F\le\log p+\log3$. The bounded branch in this cell excludes this point, since the translated minimal polynomial has degree $p$ and log-base-two mass $\le 3p^2$, much less than $T(3+p,1)$.

For each relative bound $b$ and $u>0$ enlarge any UV constant to at least $\exp(\sqrt{\log b}+1/(4u))$. This is allowed simultaneously at every fixed tolerance and for every $b$. If the relative base is $F_0$, then $b[F_0:\mathbb Q]\ge p$ since the compositum contains the degree-$p$ coordinate. The error even before the nonnegative charge is at least
$$
 \exp\big(\sqrt{\log b}+1/(4u)+u\log[F_0:\mathbb Q]\big)\ge\exp\sqrt{\log p}.
$$
In contrast $\log N=(J+1)\log(G!)<G^3$, $B+W<G^4$ and $1+R_F<2G^4$. Thus
$$
 \log(L_B(d)(B+W))<G\log(4G^4)+\log2+8\log G<G^2/2<\sqrt{\log p}.
$$
This puts the scalar obstruction on genuine, nonexceptional input data at a feasible modulus, beyond the height range of §4. A proof using a better constant, a sharper bound on actual contacts, or a different comparison is still possible.

### 11. D1 · Exact modulus search and a sharp counter-box

**PROVED-FULL [equivalence | unchecked | universal].** In the notation of (5) put $c_s=(8+t)Z_s-4-2t$, $A_*=\langle a\rangle$ and
$$
 D_N=\big\langle\min(\rho_w(N),(n_w-d_w)_+)\big\rangle.
$$
The exact identity, including the entire truncation loss, is
$$
 \mathcal D_s=C(t)-P_s-c_s\log N-D_N-\mathbf 1_{j=0}\,t(\log N-A_*)_+. \tag{11}
$$
This follows from $(x+r)_+=x_++r-\min(r,(-x)_+)$ for $r\ge0$. The formula is valid for arbitrary feasible local functions after taking the worst endpoints, as in §1.

For every field, point, place and divisor off its support, consider the spread of its centres over active containing charts, zero for fewer than two. Let $Q$ have at each rational prime the least exponent dominating all these spreads divided by $2[F_w:\mathbb Q_p]\log p$, rounded up. Let $L_\infty$ be the supremum of spreads divided by twice the infinite multiplicity at infinity. Then the feasible moduli are precisely $Qn$ for integers $n\ge m_j$, where
$$
 m_+=\max(1,\lceil e^{L_\infty}/Q\rceil),\quad m_j=m_+\ (j\ge1),\qquad
 m_0=\max\left(m_+,\left\lceil Q^{-1}\sup_{F,P\notin\mathrm{exceptional}(G)}
 \exp(-\langle\min_i c_w(a_i)\rangle/3)\right\rceil\right).
$$
Use zero for an empty supremum of nonnegative quantities. Section 3 bounds the suprema and proves $Q\mid \mathcal Q(M)$, where $\mathcal Q(M)$ denotes the power in (3), distinct from the integer $Q$ here. The factor three comes from the upper endpoint adding $2\log N$ and the lower requirement $-\log N$.

For $n\ge m\ge m_j$ the difference $\mathcal D_s(Qn)-\mathcal D_s(Qm)$ is at most
$$
 -c_s\log(n/m)+\log(m/\gcd(m,n)).
$$
Only finite radii that decrease can reduce $D_N$. Their total normalized decrease is the last logarithm, and the floor term has favourable sign. Thus the search is reduced to
$$
 m_j\le n\le\min\{m_j^{1+1/c_s},\ 2(2G)^{2/c_s}m_j\},\qquad Qn\le \mathcal Q(M)^2. \tag{12}
$$
The first exponent is at most $4/3$. For the second bound take a prime $G<p<2G$, $k=\lfloor\log_p m_j\rfloor$, $b=\lceil m_j/p^k\rceil$, $m'=p^kb\in[m_j,2m_j]$. At $p$ all active $h_i$ are integral by (4), since $p\nmid M$. The increase in $D_N$ there is at most $\log p$ regardless of $k$, by the local caps. The contribution of $b$ is at most $\log b\le\log p$. Thus $D_{Qm'}-D_Q\le2\log p$, while $D_{Qn}\ge D_Q$. Compare larger $n$ with $m'$. Each cutoff separately preserves a maximum in an initial segment, so their minimum works.

**Only the least multiplier in (2) for $j\ge1$ [theorem | unchecked | universal].** Here are details ensuring this improvement does not tacitly assume the archimedean and finite thresholds agree. On any overlap write $X$ for both coordinate tuples, $u$ for a transition unit in either orientation. Use $n=\dim V$ indeterminate rows $\lambda$ with $Z=\lambda X$. Projection to $[1:Z]$ is finite on the projective closure of the joint coordinates since the centre misses infinity. Thus $k[X]$ after adjoining parameters is integral over $\mathbb Q(\lambda)[Z]$. Each coordinate $X_l$ has a primitive equation of total degree in $(Z,T)$ equal to its $T$-degree with leading coefficient $a_l(\lambda)$. Indeed the closure of the projected image in $[1:Z:X_l]$ misses $[0:0:1]$. The transition unit has equation
$$
 c_0(\lambda)T^r+\sum_{i=1}^r c_i(\lambda,Z)T^{r-i}=0
$$
with leading coefficient independent of $Z$ by integrality and normality of the polynomial base. All equations have size $\le E$. Use the determinant proof in §2 with the $n$ slice equations and the final linear form selecting the coordinate or unit. There are $\le n+2s+3\le5h$ unknowns. In the top perturbation coefficient select the top power of the output variable for the columns assigned to $X_0$, giving the same permutation determinant. The isolated-point and factor bounds apply unchanged.

Put $\alpha=\max_{c_i\ne0}\deg_Z(c_i)/i$. At infinity choose rows with entries of absolute value $\le1$ and $|c_0|\ge1/2$ by the coefficient bound on the unit torus. With $|X_l|\le M$ the root bound gives
$$
 \log|u|\le\alpha\log M+(E+2)\log2+E\log(2g).
$$
Choose a nonzero integer coefficient from each $a_l$, with product $A'$, and a coefficient $b'$ at top $Z$-degree $i\alpha$ in a maximizing $c_i$. Then $A'\mid M$ since $|A'|\le 2^{2gE}<G$. At each $p\mid M$ use integral rows and $Z$-radius $p^{v_p(M)-v_p(A')}$. As in §5 choose simultaneous Gauss norm values avoiding cancellation on reductions. All $X_l$ have norm $\le p^{v_p(M)}$ by their full-degree equations. Since $|c_0|_p\le1$, Vieta supplies some root with
$$
 \log_p |u|\ge\alpha(v_p(M)-v_p(A'))-v_p(b')/i .
$$
The parameters may avoid all proper closed exceptions. Over a dense open, every root lifts to an overlap point off support by the finite projection and dominance onto the irreducible equation. More explicitly the constructible image contains an open of that equation, and the projection of its proper complement has smaller dimension. This gives legitimate algebraic point fields in the universal spread test. Summing gives $2\log Q\ge\alpha\log M-(2gE+1)E\log2$. Taking the maximum over orientations and allowing for the ceiling yields $\log m_+<J$. Constant transitions are included with $\alpha=0$.

Now $c_u\ge 2L_B(d)>2G$ by §3, and $G>Je^J$. Consequently $c_u\log(1+1/m_+)>\log m_+$, using $\log(1+x)\ge x/(1+x)$. The pairwise comparison discards every larger multiplier in (2) with $j\ge1$.

**Sharp obstruction [theorem | unchecked | class].** The analogous assertion for $j=0$ is false for **both** defects. For $n\ge4$, set $a=6(n+1)$, $g=a+1$, $V=\mathbb P^n_{\mathbb Q}$, $x_i=X_i/X_0$ with $x_0=1$. Use the standard charts $X_i\ne0$, all ratios $X_l/X_i$ with $l\ne i$ as coordinates and $\tau=(x_1,\ldots,x_n)$. Write $H_0=(X_0=0)$ and use
$$
 K=-(n+1)H_0,\quad A=aH_0,\quad
 D=\left(X_0\sum_{l=0}^n X_l^{a-1}=0\right),\quad
 \kappa_i=x_i^{n+1},\quad a_i=x_i^{-a},\quad h_i=\frac{\sum_l x_l^{a-1}}{x_i^a}.
$$
Take $\phi=1$, $\sigma=(1,x_1,\ldots,x_n)$ and section exponent one. The top differential has the indicated divisor, the Fermat component is smooth and transverse to $H_0$, and $A$ is ample. The relation for $h_i$ has degree at most $a+1$, mass $\le n+2$, and $q+s=2n\le g$. Ratios and remaining entries meet the smaller bounds.

The transition widths give $Q=M^{3(n+1)}$, $m_+=1$, since on simultaneous boxes each log coordinate ratio has modulus at most $\rho_w(M)$ and equality is attained for $A$ by $x_1=M$ or $M^{-1}$ and the other coordinates one. The least zero-cell modulus is exactly $M^{4n}$. Indeed the minimum **active** log coordinate is at least the average of all $n+1$ log coordinates minus $n\rho_w(M)/(n+1)$, by comparing each to that active minimum. Thus $\langle\min c_A\rangle\ge-12n\log M$.

For sharpness let $k=(n+1)s$, $Y=M^s$ for arbitrarily large $s$, and take one $k$th root of each root of
$$
 T^{n+1}-bT+Y^{n+1},\qquad Y^{2n}/4\le b\le Y^{2n}/2,\quad b\equiv1\pmod M.
$$
Normalize by the first coordinate. At each $p\mid M$ exactly one polynomial root is a nonunit, of order $k v_p(M)$ by reduction and the product. Elsewhere all are units. At infinity all polynomial roots have modulus $\le Y^2$ by the equation, hence at least $Y^{1-n}$ by the product. A positive root is at most $8Y^{1-n}$ by evaluating at $2Y^{n+1}/b$. All charts are therefore active. Before projective normalization the minimum logs at infinity are $(1-n)\log M/(n+1)+O(1/k)$ in ordinary units, and the normalized finite sum is $-\log M$. Normalization changes the total by zero. Twist the last $n$ coordinates by $\zeta^{(G+1)^{i-1}}$ with $\zeta$ a root of unity of degree $>(G+1)^n$ over the original field. Distinct base-$(G+1)$ monomial exponents prevent all forbidden relations through degree $G$, without changing norms. This proves sharpness of the global floor, including avoidance of the supports. In particular $m_0=M^{n-3}$.

Set $W'=M^{n-3}+1$, $N_0=M^{4n}$ and $N_1=QW'$. For a test point choose $x_1=W'(1+MR)/M-1$ for a large positive integer $R$, and all further coordinates large positive integer multiples of $W'$. Multiply the last by $2^{1/d}$ with $d=g+1$. This gives degree $d$ by Eisenstein, $R_F\le\log(2d)$ by the polynomial discriminant and $T(g+d,0)>G$. With $e=\max(G,T(g+d,0))$ choose each ordinary size strictly greater than $2^e$ times the preceding maximum (initially one) to power $e$, and large enough that only the last chart is active at infinity and its boundary equation has modulus below one at all embeddings. Comparing monomials at the positive embedding in reverse lexicographic priority proves avoidance of every forbidden polynomial of mass $\le2^e$ and degree $\le e$.

At $p\mid M$ the minimum boundary centre in downstairs order units is $-(a-1)v_p(M)$, attained on chart zero. The loss is unsaturated for both moduli. At $p\mid W'$ the coordinates reduce to $x_1=-1$ and $x_i=0$ for $i\ge2$, so the minimum boundary centre reaches the cap on every active chart. At infinity the loss is zero and the pointwise $A$ floor is inactive at both moduli since $A_*=a h(P)$. Hence $D_{N_1}=D_Q$ and
$$
 \mathcal D_s(N_1)-\mathcal D_s(N_0)
 =(n-3)\log M-(9Z_s-6)\log(1+M^{3-n})>0 .
$$
Indeed $Z_u<2^G$ by $B=T(g,0)$, $G=T_5(5\cdot2\cdot10^{15}(g+1)^5)$ and the above $d,R_F$, while $18\cdot2^G<M$. For every later multiplier $D_N\ge D_Q$ and the floor correction is nondecreasing. Thus the **unique maximum is the successor of the least feasible multiplier**, inside the square threshold. Both maxima are negative. A maximum-coordinate chart gives $C(1)\le-(n+1)h(P)+\log(n+1)$ by the product formula and the triangle inequality for the boundary equation. This refutes a shortcut to the optimization, not (1) or (2).

### 12. The three-marked line in unbounded point degree

**TRUSTED-IMPORT-CONDITIONAL [implication | unchecked | class].** Use *the explicit rational logarithmic bound L19–28,59–64* *(pinned Tier-1 external import)* [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound]. The three-marked presentation of §10 satisfies both printed tests for every rational point and its extensions. In fact it works whenever the coordinate $x$ has $x^d=r\in\mathbb Q$ with **full** degree $d=[\mathbb Q(x):\mathbb Q]$, arbitrarily large.

Choose the chart of smaller coordinate norm at each place. Its canonical centre sums to $-2h(x)$, its boundary centre to $3h(x)$, and its ample centre to $h(x)$. At infinity any negative boundary centre costs at most the multiplicity times $\log2$. At a finite place the positive contact is at least one full local cap. For $r=a/b$ in lowest terms, let $a',b',c'$ be the sorted absolute values of $a,b,b-a$ with $a'+b'=c'$. At every prime of $a'b'c'$ there is at least one contact in $\mathbb Q(x)$. For a zero or pole this follows from $x^d=r$. For $p\mid b-a$, the ring $\mathbb Z_{(p)}[x]$ is the quotient by $T^d-r$ by the full degree. It has the prime $(p,x-1)$ and a prime of the integral closure above it. Each contributes at least $\log p/d$. Therefore
$$
 C(t)\le (1-t)h(x)-d^{-1}\log\operatorname{rad}(a'b'c')+\log2,\qquad
 d h(x)=h(r)\le\log c'.
$$
For $j\ge1$ take $\eta=1/(j+2)<t$. The printed threshold is $2^{(2^{(2^{64000(j+2)})^{50}})^3}<T_3(3200000(j+2)+2)<T(3,j)$. Above it the radical pays the height, and below it the height is within the printed allowance. At $j=0$ use $t=1$. Equations (5) and §3 finish. Dropping full degree from this argument would lose the guarantee of a prime over the particular factor $x-1$.

### 13. D4 · Geometric representatives and integral lifts in 29

**CONDITIONAL [implication | unchecked | class].** For [29 L31–57,160–166,218–241](../../statements_only/statements_only/ShafarevichVarieties.lean#L218-L241) use $a=n+q$ for smooth forms in $n$ variables of degree $q$, $a=N+q$ for the variety format. Put $d=[K:\mathbb Q]$, $T'=1+R_K+\Sigma_S/d$. The following is a proposed paper reduction with classical geometric inputs identified below. It strengthens the [geometric inputs of Round 1 §9](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L232-L277) in two different directions. It does not yet supply their common effective price.

| Choice | Absolute scalar coefficient height of a geometric representative | Dependence still needed |
|---|---|---|
| EV | $B(a,d)T'$ with $B$ computable | Polynomial in $d$ at fixed format |
| UV | $C(a,u)d^u T'$ for each $u>0$ | Computable majorant in $a$ for one fixed $u$ |
| UV with a halting oracle | $(2d)^{G(a)}T'$ | Ordinary computability of $G$ |

The target representatives are a projectively equivalent form, or an absolutely irreducible hypersurface birational over the algebraic closure in $n+1$ variables in the variety case. Normalize a coefficient to one. The field degree relative to $K$ and the equation degree in this construction are bounded by computable functions of format alone.

**The contact argument.** Start with an irreducible invariant closed locus in the smooth Hilbert parameter space. Resolve it by a smooth quasi-projective $V$ proper over that locus. For the pulled-back smooth projective family of general type take the Stein factor of the canonical-model moduli map and a smooth projective target model $Y$, with rational map $f:V\dashrightarrow Y$. Use [Wei–Wu, Thm. 1.0.4 and Def. 2.1.3](https://arxiv.org/abs/2001.08360) that the Stein fibration is of general type in the orbifold sense. For $r=\dim Y>0$ this supplies the following finite certificate on a neat model. There is an ample generated divisor $A$, an SNC divisor $D$, and a rational section $\tau$ of $mK_Y-A$ with poles of order at most $m$ along $D$ such that each $f^*(s\tau)$ is regular as a section of $(\Omega_V^r)^{\otimes m}$ for generators $s$ of $A$. Indeed take an effective $m(K_Y+\Delta)-A$ for the big orbifold canonical class. Over a component of multiplicity $m_i$, a dominating interior divisor of multiplicity $e$ gives order at least $m(e-1)-em(1-1/m_i)\ge0$. In a neat model exceptional divisors map into codimension at least two on the original smooth source. Use the strict transforms of its interior divisors and extend regular tensors across codimension two. This is where the Stein-fibration conclusion, beyond a Kodaira-dimension inequality, is used.

Choose $\delta>0$ rational such that $A/m-\delta D$ is ample. On a modification $\pi:Y'\to Y$ with reduced inverse boundary $D'$ give its prime components weights
$$
 w_E=1+\operatorname{ord}_E(\pi^*\tau)/m+\delta\operatorname{ord}_E(\pi^*D),
$$
including the Jacobian in the canonical order. They are positive by log smoothness and
$$
 K_{Y'}+D'-\sum_E w_E E\sim_{\mathbb Q}\pi^*(A/m-\delta D)+\text{effective}.
$$
Blow up boundary intersections whose two weights sum to less than one. The new weight is at least that sum. This process terminates because the weights have a fixed common denominator and each new weight below one uses two strictly smaller weights, each pair of strict transforms being separated by their blowup. Thus a contact still priced below one must reduce to a single component.

Resolve the source map to this model, properly over $V$. For a divisor of the boundary pullback over the interior dominating a singleton component $E$, multiplicity $e$ gives $ew_E\ge1$ by regularity of the pullback tensors and a generator nonvanishing at the generic point. Indeed at a general smooth value on that divisor the Jacobian of the dominant map on the divisor contributes exactly $e-1$ in the transverse parameter in characteristic zero. For nondominating components take the closures of their images in $E$. Principalize these proper subloci retaining SNC. Over a singleton interior any new exceptional divisor centred in codimension at least two has weight $\ge1$ by the Jacobian. Over intersections the SNC discrepancy inequality gives at least the sum of the old weights with their multiplicities. Thus the old payments persist. For instance $s=x,t=xy$ pulls back $(ds\wedge dt)^2/s$ regularly, although the singleton weight before adding $\delta$ is $1/2$. The blowup over the origin gives $3/2$.

Spread the finite data and these inclusions outside finitely many primes. For an integral source lift the indicator of a boundary hit is therefore bounded by $\sum w_E\operatorname{ord}_v E$. To see the specialization step, first lift to the resolved source before principalizing the images. A hit lies on some pullback component. Either the local pullback of the single boundary has order at least its dominating multiplicity, or its image is in a principalized locus, where the further target lift meets the divisor of the ideal. Properness supplies the lifts, with generic points taken off the centres. Consequently
$$
 N^{(1)}(D',P)\le\sum_E w_E h_E(P)+\Sigma_S/d+O(1)
$$
in the field of the lift with its own normalized support. The divisor comparison absorbs these heights in EV or UV using a small rational tolerance and a multiple of the big pulled-back ample difference. Exclude also the auxiliary effective divisor. This gives the asserted ample-height estimates off a proper closed set.

**General varieties.** For the finite general-type recognition step use [Round 1 L244–255](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L244-L255) with [trusted_external_import | openai/math@0a7d702b | Log-abundance-in-characteristic-zero, cor:smooth-good-model]. On the smooth Hilbert loci choose complete birational pluricanonical systems. Record their format and the normalized Chow coordinates of the projective orbit closure of their images. Equal orbit closures give the same orbit by existence of a dense open orbit. Complete systems and the least qualifying exponent on a finite stratification ensure birational invariance within the format. The code factors rationally through the Stein target on dense strata by the canonical-model interpretation. The connected projective linear group acts trivially on each finite Stein fibre over a coarse moduli point.

At a good prime the local change of coordinates gives an integral point of the smooth Hilbert locus by flat closure and the tangent test. A further integral matrix moves its generic point into the desired rational domain, by Zariski density. The invariant target point is unchanged. Proper resolutions lift the local model. Take the invariant closed complement of the orbit-saturation of the good domain, and the closure of the invariant inverse image of each arithmetic exception. Recurse on invariant closed components of smaller dimension, retaining proper source resolutions so specializations are allowed. Variation zero gives constant code. The finite certificates here can be sought by enumerating algebraic presentations over number fields, including the tensor extensions, invariant rational map, dominance and code factorization on dense opens. Existence of such finite data over $\mathbb C$ descends by spreading and specialization. This search uses no recognition procedure for the Campana core.

**Smooth forms.** For $n\ge2,q\ge3$ choose the least $b\ge\max(5,n+1)$ with $b\equiv-1\bmod q$ and suspend $F$ to $F+c\sum_{i=n+1}^b X_i^q$. For the scalars $a_v$ in the given good presentations use $I=\prod_{v\notin S}\mathfrak p_v^{v(a_v)}$, choosing trivial scalars at almost all places. Take an integral ideal $J'$ in its class with norm $\le2^d|\operatorname{disc}K|^{1/2}$ by Minkowski and $(c)=J'I^{-1}$. Then the added coefficients are units after the same local scaling away from $S,J',q$. Their additional normalized bad support costs at most $\log(2q)+R_K/2$.

In the Jacobian ring of the suspension $R_{kq-b}=R_1$ for $k=(b+1)/q$. Thus the action on primitive cohomology detects every projective automorphism, since the action on this piece is the linear action up to scalar. The infinitesimal variation detects degree-$q$ directions by multiplication against $R_1$, since the socle is in degree $b(q-2)\ge q+1$. Use a finite étale level and the period-map result of [Javanpeykar–Loughran, Lemma 6.3 and Thm. 6.4](https://arxiv.org/abs/1505.02249). The resulting scheme atlas has every subvariety of log general type on resolution. The finite étale equivariant cover with free projective-linear action and scheme quotient can be searched by finite presentations and torsor certificates. The period argument applies to the resulting atlas. The lift field has bounded relative degree and ramification only at the charged and fixed presentation primes. Apply EV or UV recursively on closed subvarieties there with the ordinary compactifying boundary. A small suspended model recovers the original geometric orbit by finding the conjugated order-$q$ reflections of the extra variables in its finite projective stabilizer. Intersect their distinguished multiplicity-$(b-1)$ eigenspaces. This recovers the original subspace. Isolated polynomial systems bound the heights and degrees of these matrices, and linear minors give a small basis for restriction. Arity zero and one need no suspension.

**Where computability stops.** Before any arithmetic cuts, stratify incidence of the invariant code and a representative, with a generically birational projection to a hypersurface in the variety case. A closed point of the generic fibre supplies a finite multisection after shrinking. Recurse on the complement. Characteristic polynomials of multiplication on finite charts give linear height cost in $1+h(\mathrm{code})$ with computable format constants and field degrees. These are finite algebraic operations. For EV the degree ceiling is now computable in $a,d$. In an extension from the least field to the lift field the normalized contact deficit is at most the increment of the normalized log discriminant as in §3. For UV take the two fields equal to the lift field, use $b=1$, and bound its discriminant by the different and the charged support. Its cut precedes $u$. This gives the first two registers. For the third, enumerate proper cuts and integer constants at $u=1$ for the algebraic height presentations used. A strict violation at a number-field point is recursively enumerable by arithmetic and real interval refinement. The halting oracle decides absence of violations and UV ensures success. Recurse on each proper exception. This argument does not need an equality test.

The [printed $K$-relation, ground twists and lists](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L251-L277) still cost powers of $2d$ and one copy of $1+\Sigma_S+\Delta_K$, with ground raw `logHeight₁` multiplying absolute height by $d$. The missing requirement is a **recursive** polynomial bound in $d$ with format-dependent exponent for the geometric step. For the forms and varieties the two allowed arguments of the exponent are exactly $n+q$ and $N+q$ respectively.

### 14. D4 · The ground coefficient sum in 17

**CONDITIONAL [implication | unchecked | class].** A proposed sufficient input is a geometric $4K_C$ model over relative degree $m_0\le A_{27}(g+d)$ with a basis of defining quadrics of scalar heights $\le H\le A_{27}(g+d)T$, where $T=1+\Sigma_S/d+\Delta_F$. Here is the elementary cost calculation for the [ground presentation](../../statements_only/statements_only/EffectiveShafarevich.lean#L25-L30). It merits independent audit, especially the projective-to-linear passage.

Write $N=7(g-1)$, $D=8g-8$, $b=\max(1000,N,D,d,m_0)$, $Z=2^{b^{10}}$. Put $L=\mathcal O(1)$. For each selection $A$ of $N-2$ quadrics take complementary signed minors $R_{A,ij}$ of the gradients. Write $\beta_{ij}=X_i\,dX_j-X_j\,dX_i$. The affine cone's tangent kernel yields
$$
 R_{A,ij}=\gamma_A\beta_{ij},\qquad \gamma_A\in H^0(L^{N-4}K_C^{-1}).
$$
Indeed the kernel contains the radial and tangent directions, and these span when that minor system is nonzero. The $\beta_{ij}$ have no common zero by immersion. The $\gamma_A$ have no common zero by the Jacobian criterion. The line bundle $4K_C$ is normally generated with ideal generated by quadrics by the degree bound $8g-8\ge2g+2$. With an isomorphism $\psi:L\to K_C^4$ the sections $G_A=\gamma_A^4\psi$ have degree $4N-17$ in $L$. Recover them up to common scalar by solving
$$
 R_{A,ij}^4G_B=R_{B,ij}^4G_A
$$
modulo the quadrics. The ratio of two such systems to the true one is a global regular function by the no-common-zero property. Projective normality gives lifts. Recover a differential basis as $X_iG_A\beta_{jk}^4/R_{A,jk}^4$ on any valid patch. Pullback under a projective isomorphism thus gives a **linear** action by comparison of coefficients in degree $8N-25$.

For the size reserve use the [isolated-root minors](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L50-L56) on isomorphism charts with $N^2+1$ variables and degree $\le N+1$ (a pivot, the quadrics tested in the target quotient, and the inverse determinant equation). Smoothness outside a bounded bad set follows by a nonzero Macaulay minor of the quadrics and Jacobian minors after raising their degrees to $N$ by all monomial multiples, at degree $N(N-1)+1$. Include the fixed Hilbert rank conditions for the $4K$ model by the degree bounds for its quadrics, or use a flat projective closure and the same tangent test. A small integral primitive element prices the coefficient field, taking it generated by the normalized coefficients. The permutation field of its conjugates and their isomorphisms from the original curve has relative degree at most $m_0![84(g-1)]^{m_0}$. At common good primes use stable-curve separatedness and the faithful special-fibre action as in [Q10 steps 3–5](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L121). Take traces of the recovered basis against a Minkowski integral spanning set. Their span contains a ground basis by trace duality, with the scalar fixed by pullback of differentials.

The loose reserve for the final **sum** is $Z^{1000}(H+T)$. For detail, the determinant dimension for the isomorphisms is at most $((N^2+1)(N+1)+1)^{N^2+1}$. Polynomial coefficient spaces through degree $8N$ have size at most $(8N+1)^N$, and there are $\le(N^2)^{N-2}$ row selections. These dimensions, products of the displayed sizes, absolute splitting degree and relevant lists of conjugates are $<Z$. With maximum entry height $H'$ use $s^2 H'+\log(s!)$ for determinants of order $s$, the projective root bound, coefficient products by adding heights and log term counts, and the different and successive-minima estimates of [Round 1 §9](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L239-L244). Each linear-system solve, polynomial substitution, isolated-root elimination, field discriminant bound or trace sum uses at most $Z^{10}$ times the current height-plus-one bound. In order these operations cover the Jacobian and its bad primes, the coefficient field, the isomorphisms, splitting field, scalar recovery, linear pullback, trace spanning set, projection and kernel. Even allowing ten such operations at each of these nine stages leaves room for the sum.

Project to three sections by requiring independence of the degree-$(D-1)$ monomials. A generic birational projection gives a nonzero minor of degree $(D-1)\binom{D+1}2$ in the projection entries, so an integer grid through that degree suffices. No lower-degree relation forces image degree $D$, hence absence of base points and map degree one. The single relation in degree $D$ is irreducible and normalizing its coefficients in a ground basis gives ground coefficients. Charge all $\binom{D+2}2$ of them even if some vanish. The two affine ratios generate the ground field. For $X=A_{27}(g+d)$ one has $b\le X$ and $2^{1000X^{10}}(X+1)<2^{2^X}\le A_{28}(g+d)$ by the Ackermann recursion. This preserves the actual sum at Row 28.

**A priced subfamily.** Suppose the curve is hyperelliptic and its normalized geometric branch cross-ratios are rational. At good primes off 2 the tame quotient has disjoint branch sections after splitting, so each ratio and complement is a unit there. Use [trusted_external_import | openai/math@0a7d702b | The-abc-conjecture, thm:abc] at $\epsilon=1$ on their primitive rational triples. Then
$$
 h(\lambda)\le \log T_6(2\cdot10^{15})+2(\Sigma_S+\log2).
$$
Indeed any rational prime in the radical except 2 lies under a place in $S$. With infinity branched use $y^2=\prod_{i=1}^{2g+1}(x-\lambda_i)$, basis $1,\ldots,x^{4g-4}$ and $y,\ldots,x^{3g-5}y$ times $(dx/y)^4$. Equal-exponent products and reduction of $y^2$ span the quadratic relations by independence of the remaining distinct monomials. Expanding the product adds at most $(2g+1)\log2$ to the sum of root heights. This fits the preceding Row 27 sufficient condition with $m_0=1$ by the recursion. For arbitrary hyperelliptic curves ABC over the splitting field at $b=u=\epsilon=1$, $n=2$, gives the same eventual comparison for sufficiently large $g+d$, with an unspecified constant and splitting degree $\le(2g+2)!$. This leaves the general geometric bound open.

### 15. Row 36 · A number-field separator suffices

**PROVED-FULL [implication | unchecked | universal].** Here is a further reduction of the [Round 1 sampling argument](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L66-L79). It keeps the [actual target](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100) and makes the intermediate separator hypothesis stronger in its numerical budget. Suppose only the following arithmetic separator estimate.

> For $s\ge1$, $N\le s$, $[K:\mathbb Q]\le s$, and **geometrically irreducible** affine $X$ over $K$ cut out by $K$-equations of degree $\le s$, if $X_{\overline{\mathbb Q}}$ admits the printed `Dominates e` for some $e$, then a polynomial of degree $\le f(s)=\operatorname{ack}(21,s+5)$ vanishes on $X(K)$ without vanishing identically on $X$.

This implies all three clauses. First fix **any** separator degree $B\ge s$. A failure of the degree-$B$ assertion in the original field setting already yields a failure over a number field at that **same** degree. Indeed `Dominates` makes $X$ irreducible by the prime evaluation kernel. In degrees $s$ and $B$ the vanishing spaces of the $K$-points equal those of $X$. Choose finite samples spanning the evaluations in these degrees. Their kernels have bases over $K$ by row reduction, so the degree-$s$ kernel cuts out $X$ set-theoretically over $K$. Enlarge the finite coefficient list if needed by generators of the radical ideal descended to $K$. This descent is valid because the degree-$s$ system defines $X$ and characteristic zero is perfect.

Write $K$ as a simple extension of $\mathbb Q(t)$ of degree $\le s$ by the given finite rank. Use only the finitely many independent parameters in its primitive monic equation, the samples and the defining coefficients. Descend the remaining geometric witness to a finite extension of this smaller function field. In detail, realize the generated field of `Dominates e` on a smooth projective variety, with dominant rational map from $X$ and the independent ratios of the specified pluricanonical sections. The DVR test gives regularity on this model by testing its prime divisors. Conversely a regular top tensor satisfies the **single** determinant condition of [L42–48](../../statements_only/statements_only/UniformBombieriLang.lean#L42-L48) at any test DVR by taking étale coordinates at its centre on a proper smooth model. Write the section in their differential basis and pull back the coefficient. All this witness data, including independence as dominance and generation by the ratios in the definition of `Dominates`, spreads to a finite-type parameter space over the smaller field. Shrink to preserve smoothness, geometric integrality, the regular sections and the rational maps with inverse on the indicated image. Take a closed point there for the geometric witness. Its degree need not be charged to the sample field.

Spread once more over the independent parameters, retaining a nonzero sample minor and the dimensions of the filtered coordinate spaces through degree $B$ by a Gröbner basis with degree-compatible order. Preserve the set-theoretic cut by spreading the finite radical identities. Shrink so all these conditions hold over a nonempty open of the rational parameter space, using finite extensions on the witness side. Specialize the independent parameters to rational numbers there. A root of the specialized monic equation gives a number field of degree at most $s$. All sample points remain over this field and the witness remains over its algebraic closure. More explicitly choose a geometric point on the finite witness cover and restrict it to the primitive generator. By the unchanged ranks a degree-$B$ separator is still impossible. This proves the assertion, without specializing a universal *failure* of dominance.

Use $B=f(s)$ to get `Uniform`. To obtain `Lang` start with all irreducible components over the ambient algebraically closed field. Let $S_0=\max(s,s^N)$ bound the total degree by Bézout. Each component of degree $\le S_i$ is set-theoretically cut out in that weight by linear projection and separation, as in [E1](astra63_w20_intake7_batch_e_p1_geometry.md#L119-L131). Retain components with no `Dominates e` for any $e$. On each other component apply the transferred separator at $S_i$, intersect and decompose. All sample-field points remain covered. The next total degree is bounded by $S_{i+1}=S_i f(S_i)$ including retained components. After at most $N$ rounds no component can still dominate, since dimension drops and points have no nontrivial subfield of the indicated kind. For $H(x)=\operatorname{ack}(21,x)$,
$$
 S_0+5\le H(s+5),\quad S_{i+1}+5\le H(H(S_i+5)),\qquad
 S_N\le H^{\circ(2s+1)}(s+5)\le\operatorname{ack}(22,3s+6)\le\operatorname{ack}(23,s+1).
$$
Use $H(x)\ge2^{2^x}$ at $x\ge6$, the successor recursion and $\operatorname{ack}(23,s)\ge3s+6$. This pays cardinality and weight separately. `Count` follows by the generic-point argument of Round 1. For `Uniform` alone the reduction to number fields is an equivalence also at the original Row 23 budget. The stronger Row 21 arithmetic separator remains a sufficient open input for the whole file.

### 16. Row 11 · Isolated points at the original coefficient slope

**PROVED-FULL [implication | unchecked | class].** The printed [off-coset alternative](../../statements_only/statements_only/EffectiveFaltings.lean#L95-L104) holds for all points isolated in the geometric zero set of $\sigma$, including isolated components in a mixed-dimensional set. In particular it holds for every presentation with $r\le3$. Write $C_\sigma$ for the sum of the raw heights `logHeight₁` of the supported coefficients. If $r=0$ the point height is zero. Otherwise choose a nonzero coordinate, dehomogenize, and take $r$ generic linear combinations of the equations with formal independent coefficients. They isolate the point, since at each cut a generic combination avoids every positive-dimensional local component through it. Perform the deformation of §2 at degree $D=\max(2,g)$ in $r$ variables with one final linear equation for a coordinate. Put $N=\binom{rD+1}{r}$. The first nonzero deformation coefficient vanishes at that coordinate. Extract a nonzero coefficient in the combination parameters since the point is independent of them.

Each resulting polynomial coefficient is a sum of at most $N!(m+2)^N$ products of at most $N$ original coefficients. This counts determinant permutations, choices in a linear combination, the perturbation and the final linear form. Homogeneity means no two different monomials of the same input become equal after dehomogenizing. Taking all coefficient norms together, the product formula and univariate root bound give the following **raw** inequality.
$$
 h_F(z)\le rN C_\sigma + rd\big(\log 2+N\log(N(m+2))\big).
$$
Indeed each product is bounded locally by the product of the original maxima with one, raised to $N$. Only archimedean places pay the term count. Use the sum of affine ratio heights for the projective point. For $r,m\le g$, $N\le(2(g+1)^2)^{g+1}$. Thus $rN\le A_{17}(g)$ and the second term fits $A_{17}(g+d)$, already by the lower bound $\operatorname{ack}(4,x)\ge2^{2^{2^x}}$ at $x\ge6$. Extra law heights and $\Delta_F$ are nonnegative. This argument does not require extending the supplied subtraction law outside $X$.

For $r\le3$ the chart immersion of [E1](astra63_w20_intake7_batch_e_p1_geometry.md#L119-L145) forces abelian dimension at most one. A positive-dimensional abelian variety is not projective space, and a smooth surface in $\mathbb P^3$ has $H^1(\mathcal O)=0$ by the hypersurface exact sequence, unlike an abelian surface. On an abelian curve any positive-dimensional closed subset is the whole curve, so the infinite subgroup alternative holds there. In dimension zero use the isolated-point bound. The [E1 stabilizer argument](astra63_w20_intake7_batch_e_p1_geometry.md#L119-L131) gives both geometric cutouts of degree $\max(1,g)^{\min(m,r)}$ for 12 independently of any height bound.

### 17. D3 · Ordinary and logarithmic forms at the same size

**PROVED-FULL [theorem | unchecked | class].** The increase of $mn$ in numerator degree can be necessary in the conversion from [06 L132–147](../../statements_only/statements_only/BombieriLangConjecture.lean#L132-L147) to [07 L122–144,156–164](../../statements_only/statements_only/BombieriLangHeights.lean#L122-L144), even when the denominator may be changed. For $g\ge12$ divisible by six put $n=g/2-1$, $m=g/2$ and
$$
 y^3=1+\sum_{j=1}^n t_j^g,\quad w=(1,t_1,\ldots,t_n,y),\quad
 f_0=y^{-g},\qquad f_i=t_i^g y^{-g}.
$$
Use the ordinary projective closure over $\mathbb Q$, $\theta=0$. On its smooth cyclic-cover model over $\mathbb P^n$ the canonical class is $(2g/3-n-1)H=(g/6)H$ by the ramification formula. The affine generator is $dt_1\wedge\cdots\wedge dt_n/y^2$. Thus these are regular $m$-canonical sections since $mg/6\ge g$, and the ratios are independent. At every printed divisorial valuation pull back a local expression at its centre. All original masses and degrees fit $g$ and $M+m=g$.

In $R=\mathbb Q[t,y]/(y^3-1-\sum t_i^g)$ with the total-degree filtration, $\operatorname{gr}R=\mathbb Q[t,y]/(\sum t_i^g)$ and each $t_i$ is a nonzerodivisor there. For an arbitrary nonzero denominator $b$ and numerator $a$ representing $t_i^g(\prod t_j)^m/y^g$, normality implies $y^g\mid b$ since no component of $y=0$ lies on a coordinate hyperplane $t_j=0$. Write $b=y^g c$. The associated graded calculation gives $\deg_R a=g+mn+\deg_R c$. The minimum is exactly $g+mn$, attained by $c=1$, with $mn=\lfloor(g-1)^2/4\rfloor$.

**Even changing sections can fail on a fixed tuple.** Take the free $\mu_5$ quotient of the Fermat quintic surface with weights $0,1,2,3$. Nonidentity elements fix only coordinate points in ambient space. On the first chart use $s=x^5,t=y^5,u=y/x^2,v=z/x^3$, so $u^5s^2=t$, $v^5s^3=-1-s-t$. The invariant field is generated by these since adjoining $x$ restores the degree-five extension. By adjunction the canonical sections have weights $1,2,3,4\bmod 5$, so the quotient has $p_g=0$. The fifth powers of the residue differential times the factors $1,s,t$ descend and, in the $ds\wedge dt$ basis, have denominator $[st(1+s+t)]^4$ after common constant rescaling. Take the product with the twelve-dimensional cyclic cover $Y^3=1+\sum_{i=1}^{12}T_i^{21}$, of canonical class $H$. Order five with denominator $Y^{10}[st(1+s+t)]^4$ and numerators $1,s,t,T_1,\ldots,T_{12}$ satisfies $g=22,M=17,n=14,m=5$. The denominator has degree 22 and mass 81. All original coordinates are algebraic of size 22 over $(s,t,T_i)$.

On that tuple with **empty boundary**, order zero cannot give independent ratios, and order one is impossible by Künneth. Any coordinate transcendence basis contains twelve cyclic coordinates. Each selected cyclic coordinate has a generically unramified zero divisor for that projection, including when $Y$ replaces one $T_i$ by the equation's derivative in the omitted variable. A nonzero regular tensor of order $h\ge2$ written in the logarithmic basis therefore has numerator vanishing to order $\ge h$ on each such divisor. Over the surface function field the coordinate product is again a nonzerodivisor in the associated graded ring. The numerator costs at least $12h\ge24>22$. This argument concerns a fixed tuple and empty boundary.

**Positive conversion [implication | unchecked | class].** In positive dimension keep the nonzero original coordinates, append a primitive element when needed, use a constant boundary equation one and the basis dual to $t$. To carry $(\prod t_i)^m$ partition its factors among direct monomials and inverses of monomials. At budget $q=g+s$ each direct slot carries $q$ factors and each inverse slot $q-1$. The defining relations have mass two. Multiply the original numerator by the direct entries and its denominator by the inverse entries. At most $s$ of each and at most $m+s-2$ in total suffice for the two quotient degrees, primitive element and boundary. It suffices to take
$$
 s=\max(2,\lceil mn/(2g+3)\rceil).
$$
Indeed $n\le M-1$ for positive-dimensional general type, so for $m\ge4$ we have $s\le m-2$ and $s(2q-1)\ge mn$. For $m=1,2,3$ respectively use one direct, two direct, or two direct and one inverse at $s=2$. Vanishing basis coordinates at specialization are already exceptional. The extended tuple dominates the old height. The divisorial test follows by expressing an ordinary regular top tensor in a basis of unit logarithmic differentials at a smooth centre, as in [Round 1](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L186-L190). In the size-22 example $\theta=0$ is omitted and four direct slots of lengths $22,22,22,4$ fit without enlargement, since the original numerators have degree at most one. In general the new budget $A_{17}(g+s)$ does not pay the original $A_{17}(g)$.

### 18. D3 · The exact numerical target for a Jacobian route

**CONDITIONAL [implication | unchecked | class].** This is an alternative proof programme for 06 and 11, not an imported theorem. The local working draft titled *Program A*, §1.27, equation (94), is mutable. The following is the relevant extra hypothesis in full mathematical terms. Its validity and the local comparisons below are **open in this report**. No dependency on the draft file is required to run the verifier.

Let $F_0(x)=2^{(2x)^{100}}$, $F_{i+1}(x)=F_i^{\circ x}(x)$. A tuple passes $(b,u)$ at scale $H$ if no nonzero polynomial over the point field of degree $\le b$ and affine coefficient height $\le H/u$ vanishes there. For integers $u\ge x\ge10^6$ and $1\le r\le x$, take $z\in F^r$ with $h(z_i)\le xH$ passing $(F_{11}(x),u)$ and $H\ge F_{11}(x+u)(2d)^{1000}(1+R_F)$. Let $S$ include all infinite places and the poles of $z$, $s(S)=d^{-1}\sum_{v\in S,\mathrm{fin}}\log Nv\le xH$. For a list of charts of total description size at most $x$, given by squarefree polynomial equations for nonzero algebraic functions $f_1,\ldots,f_r$ over $F(Z)$ with regular chosen branches at $z$ and joint affine coefficient height $\le H/F_{11}(x+u)$, the requested inequality is
$$
 \sum_{v\in S} n_v\log\max_f\left|\frac{\bigwedge d\log f_i}{\bigwedge dZ_i}(z)\right|_v
 \le s(S)+H/x . \tag{13}
$$
Here $n_v$ are absolute weights, $n_v\log|\pi_v|_v^{-1}=\log Nv/d$. One needs uniformity over the allowed prolongations. The two different arguments $x$ and $x+u$ in the tests matter. The pin UV does not assert (13).

For the proposed selection put $w_0=F_1(10^6(g+2)^2)$, $x_i=F_{10}(w_i)$, $w_{i+1}=F_{11}(x_i)$, $W=w_{g+4}$, $\epsilon_{g+4}=W^{-20}$, $u_i=W^{20}/\epsilon_{i+1}$ and $\epsilon_i=F_{11}(W+u_i)^{-20}$. Use $H=h(P)$ and $C$ the sum of **absolute** scalar coefficient heights. Among at most $g+2$ affine coordinates two consecutive maximal sizes agree for subtuples passing the degree $w_i$, height $\epsilon_i H$ tests, by monotonicity. A stronger passing subtuple $T$ then has each other coordinate algebraic at the weaker test. Differentiate the relation in that coordinate to get a simple specialized root. The stronger test excludes an identically vanishing specialization. To transport identities, take the characteristic polynomial in the finite generic algebra localized off the denominators and remove the maximal generic power of the output variable. A spurious zero on the chosen branch would force a nonzero remaining constant coefficient to vanish. All costs of clearing denominators must fit the stronger test.

For **11**, use the normalized chart $s=z/z_b$ and any nonzero identity coordinate $e$. Differentiate $\ell_{jl}(x,s)/\ell_{je}(x,s)$ in the first variable at $x=s$ along the branch lying on $\sigma=0$. These are restrictions of the invariant cotangent coordinates, so only the supplied law on $X\times X$ is needed. By the diagonal covering test the denominators over all $j$ have no common zero there. An affine Nullstellensatz with minors as in §2 can control this cost linearly in $1+C$. The maximal minors $\alpha_I$ of the differential matrix give the Gauss map. Degeneracy yields an infinite stabilizer by the [abelian Gauss argument](../wave-19/astra_w19_frontier14_cluster1_satellites_and_uf.md#L67). Otherwise isolate the original coordinates over independent Gauss ratios. The two estimates sought, for $B_i\ll x_i$, are
$$
 H\le B_i(1+C+\epsilon_iH+h((\alpha_I))),\qquad
 h((\alpha_I))\le H/x_i+B_i(1+C+\epsilon_iH).
$$
At a finite prime where $T$ or a minor has a pole, use an integral largest-coordinate chart. A leading coefficient of an annihilator over a tuple $s_J$ of independent ratios vanishes on reduction. Away from coefficient and small characteristic primes differentiate to a polynomial still vanishing on reduction with a unit first partial. Replacing that slot by this polynomial in the logarithmic determinant is intended to gain a full $\log Nv/d$ and cancel the finite charge of (13). This still requires a simultaneous verification for all chart minors and coefficient exceptions. If the comparison works with $B_i/x_i+B_i(1+B_i)\epsilon_i\le1/2$, absorption yields a bound of the form $R_g(C+(2d)^{1000}(1+R_F))$, $R_g=F_{11}(W+u_0)^{100}$. Multiplying by $d$ restores exactly the **raw** coefficient slope $R_g$. The intended ceiling is jump five of the actual [seven-jump seed](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L373-L384), using the [Ackermann comparison](../lean_direct/DirectArrow_ConstantSpine_Vojta.lean#L1384-L1418). The conditional cost analysis does not supply jump four for `CosetsUniform` or the jump-six sized subgroup and representative.

For **06**, the sharper route keeps the ordinary wedge. Choose a subtuple $\lambda$ of the small branch coefficients by integer-polynomial tests and complementary horizontal coordinates $\lambda'$ with $D=d(t,\lambda')/d(T,\lambda)\ne0$. The desired tensors on the combined field have coefficients $\Phi_i=f_iD^m$. One needs a uniformly bounded chart list with $|\Phi_i|_v^{1/m}\le c_v\max|J_f|_v$, gaining a further $|\pi_v|_v$ on the good pole primes and charging the $c_v$ linearly in coefficient height. A proposed local construction projects monic equations, tracks discriminants and root differences, then splits over tame root extensions after monomializing the base tests. Average the nearest roots to choose an inertia-fixed centre, subdivide the quotient lattice by comparison of orders, and keep the chosen branch through the subdivision. The integral order on that quotient chart is essential. A fractional order $1/e$ upstairs need not cancel the prime below. Uniform arithmetic specialization of these charts, the exceptional-polynomial costs and the local integral-graph certificate remain unproved. In particular (13) alone is not counted here as a closure.

### 19. D3 · Same-budget number-field test for all of Row 36

**TRUSTED-IMPORT-CONDITIONAL [equivalence | unchecked | universal].** One can replace the stronger sufficient separator in §15 by the two original number-field conclusions at $B=\operatorname{ack}(23,\sigma+1)$. It suffices to prove `Uniform` and `Lang` when $k=\overline{\mathbb Q}$, $t=\varnothing$, $[K:\mathbb Q]\le\sigma$ and $X$ is defined by $K$-equations of the stated weight. Conversely these are instances of the original. The extra input is [trusted_external_import | openai/math@0a7d702b | Uniform-Pluricanonical-Iitaka-Fibrations, thm:main] [L11–35](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Uniform-Pluricanonical-Iitaka-Fibrations-October-3-2026/build/sections/introduction.tex#L11-L35), for a fixed birational pluricanonical degree $m(p)$ on general-type targets of dimension $p$.

The key addition is constructibility of dominance of *some* positive-dimensional general-type target for irreducible members of a bounded family. Stratify and resolve the sources projectively. A dominant rational map to a smooth projective general-type $p$-fold pulls its $m(p)$-canonical space into global sections of $(\bigwedge^p\Omega)^{\otimes m(p)}$ on the resolved source. The map extends across generic divisors by properness and sections extend across codimension two. The tuple has generic rank one and recovers the target field by ratios, since that system is birational. Conversely a generic rank-one tuple with positive-dimensional general-type image gives such a rational map. Its ratios are rational functions of the original affine coordinates with some common denominator. Padding the list gives the finite $e$ of `Dominates e`. The pluricanonical characterization and the printed determinant test agree as in §15, using a generically finite pluricanonical system for independent ratios.

After stratifying for cohomology and base change, tuple lengths are bounded by the relevant dimensions of sections. Generic rank and the image closures can be treated in finite algebraic families by shrinking for flatness and using the graph of the rational map. Stratify and resolve the images. Full image dimension of their prescribed pluricanonical system detects general type, since it is sufficient for bigness and necessary by the pin. Chevalley and complementation therefore test **non-domination** constructibly too. No quantitative bound on $m(p)$ is required.

Expand defining equations in a basis over $K$ of the span of their coefficients. The resulting $X_0\subseteq X$ has the same $K$-points and weight. Proper containment supplies a separator immediately, and any `Lang` cover of $X_0$ works in $X$. For a sample of $\le\binom{N+B^2}N$ points the existence of a separator or of the bounded cover is constructible by finite bases of equations of weight $\le B$, constructibility of irreducibility and inclusion, and the preceding non-domination test. A failure on the full set is witnessed by a sample spanning evaluations through $B^2$, using a product of at most $B$ equations to detect a missed point. A constructible failure containing the generic input persists on a nonempty open. Specialize as in §15 to rational parameter values and a root of degree at most $\sigma$. This contradicts either arithmetic conclusion. The `Count` implication preserves the same bound.

### 20. Scorecard and consequences

**[implication | unchecked | class].** Whole-file totals for this 16-file cohort are **UNCONDITIONAL 0/16**, **TRUSTED-IMPORT-CONDITIONAL 0/16**, **EXACT_REMAINING_GAP 16/16**. Gate C: 0/6 unchanged. Gate D has no new unconditional closure. Each link targets the unmodified `def Statement` in Lean 4.34.1. No entry is ready for a whole-file trusted-import kernel build. A paper calculation for one parameter range is not a theorem at the universal signature.

| Row | SI file | Verdict | Residual at the original signature |
|---|---|---|---|
| 06 | [BombieriLangConjecture.lean](../../statements_only/statements_only/BombieriLangConjecture.lean#L223) | EXACT_REMAINING_GAP | Price the original ordinary pluriform presentation at $A_{17}(g)$ for the cut and $A_{17}(g+d)(1+\Delta_F)$ for absolute height. |
| 07 | [BombieriLangHeights.lean](../../statements_only/statements_only/BombieriLangHeights.lean#L424) | EXACT_REMAINING_GAP | Both General-to-Special reductions survive. The original log slope, General and hyperbolic-modulo heights and the search procedure still need their own budgets. |
| 08 | [BombieriLangHypersurface.lean](../../statements_only/statements_only/BombieriLangHypersurface.lean#L190) | EXACT_REMAINING_GAP | Supply the two pointwise estimates of [R1 §5](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L80-L98) before the one-polynomial conversion. |
| 11 | [EffectiveFaltings.lean](../../statements_only/statements_only/EffectiveFaltings.lean#L119) | EXACT_REMAINING_GAP | Control positive-dimensional off-coset points in $r\ge4$ with raw coefficient slope $A_{17}(g)$ independent of the point field. |
| 12 | [EffectiveFaltingsCosets.lean](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L428) | EXACT_REMAINING_GAP | Simultaneously pay off-coset, logarithmic and representative bounds at the actual jumps $5,4,6$ in `ExplicitWith`. |
| 13 | [EffectiveMordell.lean](../../statements_only/statements_only/EffectiveMordell.lean#L106) | EXACT_REMAINING_GAP | The smooth-point cap in §9 for all remaining degrees, including points on the finite EV output. |
| 14 | [EffectiveMordellSharp.lean](../../statements_only/statements_only/EffectiveMordellSharp.lean#L121) | EXACT_REMAINING_GAP | Prove both special bounds and general Mordell and cubic Siegel. Equation (9) would suffice. |
| 17 | [EffectiveShafarevich.lean](../../statements_only/statements_only/EffectiveShafarevich.lean#L99) | EXACT_REMAINING_GAP | Pay the ground sum at $A_{28}(g+d)$ for arbitrary curves. Section 14 gives a sufficient geometric input. |
| 26 | [MordellPlaneCurves.lean](../../statements_only/statements_only/MordellPlaneCurves.lean#L67) | EXACT_REMAINING_GAP | Same cap as 13, taking the maximum of both coordinates. The large-degree threshold at fixed plane degree is unspecified. |
| 29 | [ShafarevichVarieties.lean](../../statements_only/statements_only/ShafarevichVarieties.lean#L240) | EXACT_REMAINING_GAP | Give one ordinary computable format exponent for polynomial dependence on field degree in §13. |
| 36 | [UniformBombieriLang.lean](../../statements_only/statements_only/UniformBombieriLang.lean#L99) | EXACT_REMAINING_GAP | At the original Row 23 budget it remains to prove the number-field separator and cover of §19. The single stronger separator of §15 would also suffice. |
| 37 | [UniformMordellCount.lean](../../statements_only/statements_only/UniformMordellCount.lean#L70) | EXACT_REMAINING_GAP | Uniform count at $J^{\circ16}(b\mapsto\operatorname{ack}(4b+21,b+5))(g+d)$, with $J(f)(b)=f^{\circ(f^{\circ99}(b))}(b)$. |
| 38 | [UniformMordellCountSharp.lean](../../statements_only/statements_only/UniformMordellCountSharp.lean#L113) | EXACT_REMAINING_GAP | $A_{11}(g+d)$ count and small model when the actual count strictly exceeds $A_{18}(g)$. |
| 39 | [VojtaConjecture.lean](../../statements_only/statements_only/VojtaConjecture.lean#L384) | EXACT_REMAINING_GAP | Nonpositivity of (11) for both branches on the remaining high-height residue points, with (12) and the one-multiplier reduction where valid. |
| 40 | [ZilberPinkConjecture.lean](../../statements_only/statements_only/ZilberPinkConjecture.lean#L310) | EXACT_REMAINING_GAP | Preserve intrinsic special hulls, defects and component weights at rows 22 and 26, with both number and weight bounds. |
| 41 | [ZilberPinkHeights.lean](../../statements_only/statements_only/ZilberPinkHeights.lean#L392) | EXACT_REMAINING_GAP | Control every allowed pure model, individual integer equations and arithmetic Lie generators at the stated heights. |

For 07 keep the absolute count and height of `LangVojtaWith` distinct from the raw counts and heights of [L311–376](../../statements_only/statements_only/BombieriLangHeights.lean#L311-L376). The [R1 General-to-Special implication](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L44-L64) preserves that convention. For 12 the [three simultaneous inequalities](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L289-L301) still apply, including the cost of the representative field and the supplied primitive element. For 37 the conditional consumer [36 or 38 to 37](astra63_w20_41file_archive_closure_map_and_standalone.md#L25) survives. The [inverse-count threshold of 38](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L36-L42) and [40–41 intrinsic dictionary](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L303-L321) are unchanged. Those four rows are carried forward, outside the twelve targets attacked in this round.

**Downstream accounting.** No implication is activated by a proof on the particular charts of §12. The separate [11-file register](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L21-L25) already counts **31** and **27** on paper under EV, with TV also sufficient for 27. A later 39 proof gives another route to those same files. For **22**, the sufficient arrow uses **39 and 23**. The odd-power residual remains. For **18**, the computable cutoff and the literal `singleBound` are separate comparisons, as recorded in [the active guard](ACTIVE_ERRATA.md#L102-L111) and [the Row 18 follow-up](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L1-L5). None of these four consumers is counted in the 16.

### 21. Custody and replay

**EXACT-COMPUTED [theorem | unchecked | finite_test].** Four parallel task receipts returned completed with the following executed models and effort settings. The paper results above incorporate their proposals and the lead calculations. These receipts establish execution settings, without certifying mathematical correctness.

| Work | Executed model | reasoningEffort | Scope |
|---|---|---|---|
| D1 | gpt-6.3-astra | max | 39, extrema, floor obstruction and rational three-marked line |
| D2 | gpt-6.3-astra | max | 13, 14, 26, normalization, contacts and cubic reduction |
| D3 | gpt-6.3-astra | max | 06–08, 11, 12, 36, presentation costs and specialization |
| D4 | gpt-6.3-astra | max | 17, 29, integral lifts, descent and computability |

The *read-only archive* *(private archive)* is 346624 bytes with SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The 41 regular members match the source copies and reconstruct tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. The *manifest* *(pinned Tier-1 external import)* has SHA-256 `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92` and 106 listed files, 922189 bytes. The [Round 1 report](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md) at `43a303a4` and [Batch E, E1](astra63_w20_intake7_batch_e_p1_geometry.md#L119-L145) at `74f7eddc` are pinned by literal digest in the verifier.

The [resumable AWS verifier](../checks/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps_check.py) ran **672,489** finite cases and rejected **187/187** mutations. They comprise 54 changes to SI clauses, 22 to the 11 tagged Lean comparator headers, 16 changed statement anchors, 16 false promotions, eight model or effort changes and 71 arithmetic variants. Each rejection uses a positive baseline and the corresponding failed test on a changed input, independently of the document seals. Source identity is checked separately. The finite tests include the $n=4,M=24,Z_s=1$ scaled successor gain $331776/15625$, the $(3,5,1)$ jet dimensions $147/144$ and slope $7/36$, $504$ root inversions, $9{,}702$ suspension checks, and ranks $36/36,44/45$ on $y^2=x^5-x+1$ modulo 1009 using 1100 nonzero-coordinate points above 550 abscissae. The last projection is $[1:x^4:y+x]$. The verifier does not implement the imported solvers, evaluate giant actual towers, prove the general elimination estimates, or check Lean proofs.

Run `python3 -B attacks/checks/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps_check.py --work "$CHECKPOINT_DIR"` from the repository root. Use `--source "$INPUT_ROOT"` for an independent read-only snapshot of the inputs and `--emit` for each rejected label. Without `--work` nothing is written. A second invocation revalidates input hashes, both Markdown seals and the literal script hash, and reuses all ten matching arithmetic receipts. An interrupted incomplete JSON attempt remains untouched. Reused cases count once.

## HUNCHES & UNEXPLORED BRIDGES

**[conjecture | unchecked | class].** For 39 first seek a bound for the *actual contact deficit* on the three-marked line over primitive high-degree fields. A promising enlargement of §12 would control the joint radical of the evaluations of a primitive minimal form at $0,1,\infty$ without assuming binomial support. For 29 the relevant new input would be an effective varying-field inequality at just one fixed positive exponent for the explicit orbifold targets of §13. For 11 the coefficient degree and the number of primes lost in the chart comparison of §18 must be priced simultaneously.

## FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED [theorem | unchecked | class].** The least feasible modulus need not maximize either defect in cell zero. Section 11 gives a legal family with a strict successor maximum. The original inequality survives that family. The fixed-coordinate, empty-boundary, no-growth conversion from ordinary to logarithmic forms also fails by §17. These are proposed shortcuts examined in this round. Neither assertion was an archive premise.

**REFUTED [theorem | unchecked | universal].** Combining an arbitrary recursive $B(a,d)$ with nonuniform bounds $C(a,u)d^u$ does not entail a recursive format exponent. If program $a$ halts at step $t$, set $B(a,d)=2^{t^2}$ when $t\le d$ and one otherwise. This is computable by simulating $d$ steps and is bounded in $d$ for each $a$. A computable $G(a)$ with $B(a,d)\le(2d)^{G(a)}$ would give $t^2\le G(a)\log_2(2t)$ at $d=t$, hence $t\le G(a)$ for $t\ge2$. That would decide halting. This rules out an inference about arbitrary majorants. It gives no impossibility theorem for the geometric function in 29.

**[theorem | unchecked | class].** Section 10 exhibits the quantifier obstruction to optimizing arbitrary UV constants. Similarly a direct transfer from a fixed smooth plane target of degree $m'\ge4$ through a degree-$a$ cover of the three-marked line, ramified only there, loses the cubic coefficient. If the map to the target has degree $b'$ and genus $g'\ge2$, Riemann–Hurwitz gives $b'(2g'-2)\le 2g_{\mathrm{cover}}-2<a$. Even granting a projective height bound, the leading height conversion costs $a/(m'b')>2/m'$, so direct multiplication by $(m')^A$ exceeds $3^A$. This comparison concerns use of the full printed allowance, not an intrinsic lower bound on actual point heights.

## DO-NOT-REDO & KILL CRITERIA

- For 39 reject any replacement of a positive-cell endpoint by a point with changed $j$ unless monotonicity and identical feasibility apply. Retain the global floor and the $D_N$ loss. A missing chart at an eligible point contradicts §2.
- For 13, 14 and 26 a prescribed constant on the complement of the EV cut leaves its points to be priced. Enforce the exact scalar estimates or a direct proof that avoids them.
- For 06 distinguish original-coordinate obstructions from auxiliary-coordinate constructions. In 11 a degree factor on the coefficient slope is inadmissible. In 12 an Ackermann upper bound on a jump cannot pay an estimate at the jump by reversal.
- For 17 pay the sum over a **ground** equation. For 29 retain the recursive exponent, all twist lists, and the unnormalized support in the final register. A halting oracle does not meet `Computable`.
- For 36 preserve non-domination under specialization or spend the stronger separator budget. No theorem in the immutable statements was used by invoking its placeholder proof.

**EE Feedback**

The instant pack surfaced the Row 18 `singleBound` guard and the independent audit of the Vojta-to-Skolem implication.

It flagged a stale index and missed the landed Round 1 endpoints and E1 cutout argument. Prefer recent exact source matches.

**Seals.** For each Markdown file zero only the two 64-hex `report` and `inbox` slots and hash the complete bytes including the final LF. The verifier hash is literal. Both records are identical. The literal Markdown hashes are reported separately.

```yaml
completion_record:
  proved: "[theorem | unchecked | universal] Quantitative chart coverage and a uniform feasible modulus for 39. [equivalence | unchecked | universal] Descent to the point field and exact truncation and floor losses. [implication | unchecked | class] Both errors paid under the section certificate, and under explicit rational abc for full-degree binomial points on the three-marked line. [theorem | unchecked | finite_test] 187/187 rejected mutations, 672,489 finite cases."
  open_assumptions: "All 16 exact comparisons remain open. No kernel proof. The numerical Jacobian hypothesis (13) is separate and unproved here. Classical inputs and auxiliary paper arguments require review. Rule 9 interfaces used or compared in the conditional sections are [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.height_bound_on_open] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.strong_bombieri_lang] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.coverage] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct] [trusted_external_import | openai/math@0a7d702b | Vojtas-conjecture-and-strong-Bombieri-Lang, thm:vojta] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc] [trusted_external_import | openai/math@0a7d702b | The-abc-conjecture, thm:binary] [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound] [trusted_external_import | openai/math@0a7d702b | OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing] [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] [trusted_external_import | openai/math@0a7d702b | Log-abundance-in-characteristic-zero, cor:smooth-good-model] [trusted_external_import | openai/math@0a7d702b | The-abc-conjecture, thm:abc] [trusted_external_import | openai/math@0a7d702b | Uniform-Pluricanonical-Iitaka-Fibrations, thm:main]"
  hunches: "Bound actual primitive-field contact deficits using the three evaluations of a minimal form. Seek one effective positive varying-field exponent on the moduli targets."
  refuted: "[theorem | unchecked | class] Least-modulus maximization in cell zero and a same-tuple ordinary-to-log conversion without degree loss. [theorem | unchecked | universal] Automatic recursive polynomial domination from degreewise computability and nonuniform subpower growth. These are shortcuts only."
  do_not_redo: "If a proof replaces the upper A endpoint floor by local floors, use the global average. If a family uses degreewise constants, check format computability. If a log calculation adjoins coordinates, charge every slot."
  gate_c_delta: "0/6 unchanged. Unconditional whole files 0/16. Trusted-import-conditional whole files 0/16. Exact remaining gaps 16/16."
  research_leverage: "HIGH — Both Vojta endpoint searches are smaller, and the floor obstruction occurs on legal data. The remaining Siegel and uniform separator problems have arithmetic reductions."
  audit_needed: "Independently check separation and projection at infinity, the prime-by-prime lower price, the exact floor family, Puiseux descent, birational moduli certificates, the ground scalar budget and constructibility of non-domination."
  next_attack: "Price the three-marked-line contact deficit at the least positive-cell modulus for primitive irreducible minimal forms beyond binomials, starting with the translated example in section 10."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md 8d7ff4eb6d925b692c98e32e901da351c9cd2a526ea87abde2a5cf203dabb245"
    verifier: "attacks/checks/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps_check.py a1a76cabd03911b81315e98b089a8db65913894384968b686c3d55e0fb96884e"
    inbox: "wiki/inbox/20261213-052000_astra63-w20_trusted-imports-closer1-r2_525c.md a269498369426340e16e3bc566a12c2205d1353327d7c6a044ace18f4e07845d"
```
