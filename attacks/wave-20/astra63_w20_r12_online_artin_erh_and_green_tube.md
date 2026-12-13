# Which line multiplicities can still be negative?

Wave 20 · Lane 2 · Round 12 · 13 December 2026 · **Gate C: 0/6** · [Corrections](ACTIVE_ERRATA.md) · [Standalone verifier](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py)

**The 240 cases reduce to one order.** Over a fixed $A_5$ extension, all 240 remaining join–meet quotients are entire exactly when a single degree-37 quotient is entire. At a simple base-zeta zero **210** of them are automatically regular. The other 30 admit a sharp negative-order model even with every self-square test over every finite base change.

**At 41959**, under Dedekind ERH all four ordinary nontrivial factors are regular and nonzero through height $1/4$. The spin ten has central order one. Two integral line spectra, one with an individual central pole and one without, fit the same **152** measured sums, including height 13. They also pass the low translated intervals. No arithmetic pole is inferred.

**For the primitive average**, failure of one-sided escape implies that its additional Green pole charge in a sufficiently narrow connecting region is **zero**. An explicit bound on the outer boundary has a linear exponent. It leaves exactly the difference between the rightmost pole abscissa and the seed abscissa as slack in the signed harmonic average. The individual companion twists can still carry large charges. No improved escape endpoint is claimed.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL means a paper proof, EXACT-COMPUTED an interval or finite certificate. New items are tagged `unchecked` pending independent review. No formal certification. All uses of ERH are in §2.

### 1.1 The 240 quotients, including repeated zeros [theorem | unchecked | class]

Let $L/F$ be an $A_5$ extension. Work at a point of the open critical strip. Write $(m,x,y,z,w)$ for the orders of $\zeta_F$ and the two threes, ordinary four and five, respectively. Let $p=x+y$, $j=p+z$. The [seven unconditional Hecke inequalities](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L14-L38) are
$$
 m,\quad m+z,\quad p,\quad j,\quad w,\quad x+z+w,\quad y+z+w\ \ge0. \tag{1}
$$
For example $P_0=3_a+3_b$ and $J=P_0+4$ are the inductions of the nontrivial signs on $D_{10}$ and $S_3$. Here subscripts on dihedral groups give the order. The five is induced from a cubic line on $A_4$ and the last two from nontrivial $C_5$ lines. The field of index five gives $1+4$. Throughout use the true inertia factors. Character equations give equality of all the Frobenius power traces on inertia invariants by averaging over inertia.

For subgroups $H,K$, the join–meet order is given by pairing this vector with the multiplicities in
$$
 \pi_{H\cap K}+\pi_{\langle H,K\rangle}-\pi_H-\pi_K,\qquad \pi_H=\operatorname{Ind}_H^G 1.
$$
[Enumeration](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L515-L597) of 59 subgroups, 3,481 ordered pairs and 28 vectors gives the three exceptions to the entire monomial decomposition below. For the other 25 vectors $(0,a,a,b,c)$, use $\ell=\max(0,b-a)$ copies of the sum of the last two characters in (1), $b-2\ell$ copies of $J$, $a-b+\ell$ of $P_0$ and $c-2\ell$ of the five. All counts are nonnegative. For the exceptional dimensions denote the **orders** by $R_i$.

|Dimension|Unordered types with ordered counts|Order|Sharp maximum possible pole depth from (1)|
|---|---|---|---|
|19|$C_2,C_5$ (120), $D_{10},D_{10}'$ (30)|$p+2z+w$|$\lfloor m/2\rfloor$|
|37|$C_5,C_5'$ (30)|$p+4z+3w$|$2m$|
|43|$C_5,D_{10}'$ (60)|$2p+4z+3w$|$\lfloor m/2\rfloor$|

The counts refer to the exceptional relative positions only. The local witnesses also recover and extend [OA-24](ACTIVE_ERRATA.md#L85). In particular the order-ten pair contributes to the first row. The two identities
$$
 3R_{19}=R_{37}+2j,\qquad R_{43}=R_{37}+p \tag{2}
$$
give the stated equivalence, not requiring the ordinary four itself to be entire. At the strip boundaries, infinity factors and trivial zeros use the usual functional equation of the genuine cokernel representation. It is genuine by taking the quotient of the two fixed-space permutation modules in the intersection-subgroup module, using functions on the group with commuting left action. Its trivial multiplicity is zero. Thus there are no extra polar conditions outside the open strip.

For $z=-l<0$, (1) gives $l\le m$, $p\ge l$, $p+2w\ge2l$. Then $2(p+w)\ge3l$, $2(2p+3w)\ge7l$, $p+3w\ge2l$, proving the bounds. Put
$$
 W_1=(1,1,1,-1,0),\qquad W_2=(2,1,1,-2,1).
$$
The 37 bound is attained by $mW_1$, both others by $\lfloor m/2\rfloor W_2+(m\bmod 2)W_1$. The orders on $W_1,W_2$ are $(0,-2,0)$ and $(-1,-3,-1)$. At $m=1$ the 37 failure is **exactly** $z=-1,w=0,p\in\{2,3\}$, with $x,y\ge1$. Here $w=0$ means the five is nonzero. Consequently a sufficient targeted test at a simple base zero is to exclude that joint multiplicity pattern. The ordinary quotient itself has the different [sharp depth test](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L68-L86).

**Unconditional window [implication | unchecked | class].** For base $\mathbb Q$ this gives **3,451 of 3,481** regular throughout $|\Im s|\le 3\cdot10^{12}$ for every such extension. Use Platt–Trudgian, [Theorem 1 and §2](https://arxiv.org/pdf/2004.09765), as published computational input, not a new zero computation. The relevant extra fact is their count of disjoint sign changes exhausting the Turing count with multiplicity through 3,000,175,332,800. Each counted crossing then consumes one zero. The location assertion of RH alone would not supply simplicity. Reflection covers the lower half and $\zeta(1/2)\ne0$. The 3,241 already entire cases are included.

### 1.2 Why all finite auxiliary fields still leave a signed model [counterexample | unchecked | class]

**Local tower lemma.** Let $\Theta$ be an integral virtual character of a finite quotient $G$ of the absolute Galois group of the ground field. At one marked ordinate assign a representation over a finite extension the inner product with the restriction of the inflated $\Theta$. Compute on any common finite quotient. Refinement preserves the inner product. Restriction of this assignment along induction is exact by Frobenius reciprocity, including for a nonnormal extension. In particular assigning an order to a disjoint nontrivial twist gives zero when the auxiliary factor has no invariants. This is one consistent rule, not independent choices for different fields.

For $W_i$ on $A_5$, restriction to every proper subgroup is genuine. The maximal groups $A_4,D_{10},S_3$ are monomial (induce the nontrivial orbit of a line on $V_4$ for the triplet of $A_4$). Thus (1) suffices. For a subgroup with full image the tests against lines also pass. A line nontrivial on the projection kernel contributes zero by averaging, otherwise it factors through the image. This proves positivity of **all subgroup zetas and linear Hecke factors**, including on larger finite covers. In general this argument transports any virtual character passing the induced-line tests. In particular $\sum |m_\chi|^2\le\Theta(1)^2$ follows already by restricting to cyclics, applying $|\Theta(g)|\le\Theta(1)$ and averaging. It cannot discard these examples.

**Even self-squares in all towers.** Impose additionally nonnegativity against $\chi\bar\chi$ for every honest, possibly reducible, representation over every such field. This extra test is stronger than the Dedekind location axiom as a formal test. Both $W_i$ survive. For an image strictly smaller than $A_5$ this follows from genuineness. For a finite group $E$ mapping onto $A_5$ with kernel $D$, average $\operatorname{End}(\chi)$ over $D$. Its invariant part is the direct sum of endomorphism spaces of multiplicity spaces of the $D$-types. Each orbit contributes the induction from the stabilizer in $A_5$ of the endomorphisms of a **projective** multiplicity representation. Indeed intertwiners of an irreducible type are determined up to scalar, and only conjugation on its multiplicity endomorphisms remains. Proper stabilizers again give genuine tests.

For full stabilizer only ordinary and binary projective multipliers occur. Restriction to a Sylow subgroup is injective on the corresponding primary part of the multiplier by transfer. Cyclic Sylows give zero, and $V_4$ has at most two multipliers by its alternating commutator (a commuting lift splits by rescaling generators). The quaternion preimage of $V_4$ realizes the nontrivial one. Thus test the two blocks of the [ordinary and binary table](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L170-L199). For $\langle W_i,\chi_j\bar\chi_k\rangle$ the only negative off-diagonal pairs, listed with their two diagonals and entry, are

|Block and pair|$W_1$|$W_2$|
|---|---|---|
|ordinary $1,4$|$(1,2,-1)$|$(2,3,-2)$|
|ordinary $3_a,3_b$|$(2,2,-1)$|$(4,4,-1)$|
|binary $2_a,2_b$|$(2,2,-1)$|$(3,3,-2)$|

Each indicated two-by-two block is positive semidefinite, the pairs are disjoint and the remaining entries are nonnegative. This proves copositivity for every nonnegative real multiplicity vector. [Finite checks](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L598-L686) reconstruct the tables, check both blocks, all seven inequalities and the finite depth specializations through $m=24$. Even full semidefiniteness survives for $W_2+1$, with $1$ the trivial character. Its class values are $(6,2,0,6,6)$ and its join–meet orders are unchanged.

**Line realization and scope.** Put the marked vector at a pair of opposite nonzero ordinates. At all other line points add genuine characters with nonnegative integral orders, disjoint from the marks. This can be done simultaneously for all finite-image irreducibles of the absolute group, enumerated countably. For each, use disjoint symmetric unit pairs at inverse quantiles of its positive Riemann–von Mangoldt main density above a sufficiently large height, avoiding collisions by arbitrarily small changes. Use conjugate symmetry for duals. Give real self-dual factors their forced parity at zero and give non-self-dual pairs equal central orders. The finite marked edit does not change the main counts, including conductor terms. Induce from each finite field to the ground field to read all other spectra. Paired canonical products $\prod_{t>0}(1+z^2/t^2)$ with the appropriate central powers in $z=s-1/2$ converge locally after allowing the prescribed finite divisors. For the real characters here the functions have reflection parity, and each permutation product has only nonnegative line orders. For a simple base mark one can keep the actual base spectrum by using $W_1$ in place of its single trivial atom. This is a model of orders and symmetries. It does not prescribe arithmetic Euler products, root constants of general dual pairs or full prime-side identities.

The triplet witnesses $(0,-1,1,1,0)$ and $(0,-1,1,0,1)$ pass all the monomial and subgroup tests. All rational permutation ratios are insensitive to moving the signed difference between triplets. At the centre one can double a witness to respect positive signs. Imposing *all* self-squares kills these $m=0$ examples by the trivial–target minor. The same distinction applies to the binary model below. The models give no proof that a genuine twist has the required Euler or reciprocity data. No self-square axiom is silently attributed to ERH.

### 1.3 Exact prime and line tests at 41959 [theorem | unchecked | instance]

**Ordinary prime test.** Use the nonnegative line function and transform convention
$$
 h(t)=\left(\frac{5\,\operatorname{sinc}(7t)+\operatorname{sinc}(4t)}6\right)^2
 =\int W(u)e^{itu}\,du,\qquad \operatorname{sinc}(x)=\sin(x)/x .
$$
$W$ mixes the convolutions of two centred uniform densities of lengths $(14,14),(14,8),(8,8)$ with weights $(25,10,1)/36$. For $l\ge r$ the convolution has height $1/l$ up to $a=(l-r)/2$, then $(b-|u|)/(lr)$ up to $b=(l+r)/2$. With $P=41959$, degree $D$, conductor $P^{2f}$, shift zero, write the **unconditional** explicit formula with complex test arguments as
$$
 \sum_\rho h((\rho-1/2)/i)
 = (2f\log P+D(\psi(1/4)-\log\pi)) W(0)
  +2D I-2\sum_{p^k\le e^{14}}\frac{b(p^k)\log p}{p^{k/2}}W(k\log p),
 \quad I=\int_0^\infty \frac{e^{-u/2}(W(0)-W(u))}{1-e^{-2u}}\,du. \tag{3}
$$
These are the three entire Hecke functions $T=5,P_0,J$. Integrate the completed log derivative against the test, pair the two sides by reflection and use the digamma difference integral. The horizontal integrals vanish along regular heights by $O(t^{-2})$ test decay on fixed strips and the usual $O(\log^2 t)$ log derivative bound there. For one convolution $I=(F(a)-F(b))/(lr)$, where $F(a)=\sum_{j\ge0}e^{-(2j+1/2)a}/(2j+1/2)^2$. The checker uses $\zeta(2,1/4)/4$ at zero and 45 terms with $10^{-110}$ tail at $a\ge3$.

The [direct sieve](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L394-L484) uses $X^5-X^4-18X^3-15X^2+13X+3$, discriminant $P^2$. At good primes the fixed root counts $5,1,2,0$ give projective orders $1,2,3,5$. At powers use the order divided by its gcd with the exponent. In that order the triples of traces are $(5,6,10),(1,-2,-2),(-1,0,1),(0,1,0)$. At the ramified prime the triple is $(1,2,4)$ by the [inertia computation](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L181-L193). There are 93,117 primes including the bad one, with 1,494, 23,425, 30,851, 37,346 good primes by class order and 93,371 terms. The totals for $(D,f)=(5,2),(6,2),(10,3)$ are respectively
$$
 .7256851665684193,\quad .1491230215433794,\quad .2186164867384605
$$
within $10^{-15}$. Also $2h(1/4)>.7412$. This is a fresh finite computation. The positivity deduction is in §2.

**Central square tests.** Now use the spin notation $a,b,c,H$ for the two doublets, spin four and spin six. In additive divisor notation
$$
 G=c+H,\quad U=G+a,\quad V=G+b,\quad Q_s=H+a+b.
$$
All five $G,H,U,V,Q_s$ are entire by the [monomial and solvable tetrahedral library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L193-L244). The ordinary six $P_0$ differs from $H$. Write $g,h_0,u,v,q_s$ for their orders. The observed moments for each of $G,a,b$ are sums over the respective divisors of
$$
 h_j(z)=\Re\left((\sinh(z/4)/(z/4))^8\cosh(jz/2)\right),\qquad z=s-1/2,
$$
starting at $j=0$ with lengths $39,25,25$. Add the appropriate moments for $U,V$. For each of $G,U,V$ take the symmetric matrix $M_{ij}=m_{|i-j|}$ of observations. Form a real vector $v_*$ by rounding a ball approximation to $M^{-1}\mathbf1$ to a dyadic vector and evaluate $v_*^t M v_*/(\mathbf1^t v_*)^2$ from scratch. The three [certified values](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L687-L707) lie in $(2.21391,2.21392)$, $(5.98436,5.98437)$ and $(5.07929,5.07930)$. The test works with any chosen vector of nonzero sum. On the line it is a nonnegative squared trigonometric polynomial times $\operatorname{sinc}(t/4)^8$, equal to one at zero.

### 1.4 Two integral line spectra with the same 152 measurements [counterexample | unchecked | instance]

**EXACT-COMPUTED with existence proof.** The following quantifiers matter. Take *any* totals in the pinned balls for the 89 splines of §1.3 and the following 21 Poisson rows on each of $G,a,b$. With $w=d+i t$ the even kernel on a line atom $iy$ is $\Re(w/(w^2+y^2))$.

|$d$|$t$|
|---|---|
|2.5|0, 2, 4, 6, 8, 10, 12, 16, 20, 25 and $3/8$|
|2|$.5,1.5,2.75$|
|1.5|7, 8, 9, 10, 11, 12, **13**|

There are spectra with all atoms on the line realizing these totals **exactly**, having either of the following central order tuples. Either doublet may play the negative role.

|Model|$(a,b,c,H)$|$(g,h_0,u,v,q_s)$|
|---|---|---|
|regular|$(1,1,0,1)$|$(1,1,2,2,3)$|
|compensated|$(-1,1,0,1)$|$(1,1,0,2,1)$|

All five entire-factor orders are nonnegative integers at every point. The models also meet $22<\sum_G K_{1.5,0}<33$, local count caps and the separate cutoff intervals **throughout** $.34\le t\le.42$ at $d=1.5$. In the signed model one may additionally require an individual simple pole at the first positive six ordinate in its published box and infinitely many further signed pairs, in the coarse-six model described below.

**Inputs.** The pinned observations have SHA-256 `c598424106f91aa4e0ff84f4c95a62de8a8c870db53e715c2b0adbd6bc6f6da1` on their Python list representation. They are the [Round 11 enclosures](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L121-L143), including the previously held-out 13 and the twelve low probes. The ten uses 42 half-bins through $e^{21}$, the signed splines use support 14 and the long Poisson sieve uses 86 million. This verifier reuses those enclosures, without rerunning the three earlier sieves. The [ten and signed data reconstruction](../checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py#L26-L343) is separate from the fresh projective prime sieve in §1.3.

**Tail.** For $(D,f)=(10,3),(2,1),(2,1)$ use
$$
 r(y)=A\log y+B,\quad A=D/(2\pi),\quad B=(f\log P-(D/2)\log(2\pi))/\pi,\quad R(y)=y(r(y)-A).
$$
Use one unit pair at each inverse quantile $R(y)=R(48)+k+1/2$, $k\ge0$. These are integral spectra with bounded main-count discrepancy. The [replay](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L49-L115) uses the [inverse quantile estimates](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L169-L193). In detail, proposals through $\lfloor R(1100)-R(48)\rfloor$ terms have residual below $10^{-35}$ with derivative above 3. The remaining spline error is below $5\cdot10^{-16}$ by twice $4^8((r(1000)+A/7)/(7\cdot1000^7)+2/1000^8)$. For Poisson sums apply midpoint Euler–Maclaurin in the quantile variable to $w/(w^2+y^2)$, taking twice the real part. Its integral expands in odd powers $m$ of $w/48$ with coefficients $(-1)^{(m-1)/2}(r(48)/m+A/m^2)$. Keep 65 terms and correct through derivative 11. On $|\zeta-y|=y/3$ the nonlinear error in $R$ is at most $Ay\log(3/2)/3<yr(y)/12$. Rouché gives an inverse on radius $yr(y)/4$, where the rational function costs at most $200/y^2$. The integrated twelfth-derivative remainder is bounded by
$$
 \frac{4\cdot200\cdot12!\cdot4^{12}}{(2\pi)^{12}\,13\,r(48)^{11}48^{13}} .
$$
Together with the geometric tail at $26/48$ this is below $10^{-19}$ before doubling.

**Finite atoms and existence.** Start each row with a single central atom. All finite positive ordinates have their negatives, with unit masses. In the ten fix entries 2 through 5 at $.27981644,.40669760,.51884976,.87935736$, allowing independent changes up to $10^{-12}$ about those decimals. These are model choices inside the [six census](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L12-L30), **not** $10^{-12}$ determinations of actual six zeros. Other entries in all rows vary. Let $S(v)$ be the finite sum at height displacements $v$, $J$ its Jacobian on free coordinates, $B_*=J^t(JJ^t)^{-1}$. Subtract tail and seed values to form defect $\delta$, reserving another $10^{-28}$ per equation. Subtract the fixed entries' linear displacement as well, applying $B_*$ before taking interval magnitudes. Set
$$
 r_i=2|(B_*\delta)_i|_{\rm upper}+10^{-9}.
$$
[Ball inversion and nonlinear check](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L130-L285) use the Taylor coefficients $C_j$ of the holomorphic columns before taking real parts. For a pair moving by at most $r$ and any real matrix $D_*$ applied to the rows the nonlinear cost per output is bounded componentwise by
$$
 2\sum_{j=2}^9 r^j (|D_*\Re C_j|+|D_*\Im C_j|)
 +4\frac{(4r)^{10}}{1-4r}\exp\big((2+(n-1)/2)/4\big)|D_*|\mathbf1 ,
$$
where $n$ counts splines. Use Cauchy on radius $1/4$, the box transform for the splines and the rational simple fractions. Include the four prescribed displacements in this sum. For $D_*=B_*$ the following bounds hold.

|Row|Equations|Finite pairs|Maximum radius below|Nonlinear / radius below|Unit-window maximum through 49 before edits|
|---|---:|---:|---:|---:|---:|
|$G$|60|567|.00301|.073|29|
|$a$|46|178|.00147|.016|10|
|$b$|46|178|.00170|.016|9|

Thus $v\mapsto B_*(\delta-\mathrm{nonlinear}(v))$ maps the closed box into itself. Brouwer and $JB_*=I$ give the exact equations. Some boxes overlap. Coinciding unit atoms add as integers and the proof needs no ordering assumption. The first ten pair has $.1389<y<.1391$. All ten pairs after the fifth lie above $.93$.

**Making the sign invisible to the finite data.** One may choose $H$ as a subset of $G$ containing the centre and those four prescribed pairs, with none other through $.93$. Above 48 select the density of $(D,f)=(6,2)$ by taking the increments of the floor of its integrated density along the ten quantiles. These increments are zero or one since $0<r_H<r_G$ there. Finite intervening choices need no extra equations. Put $c=G-H$. For the signed model replace the $+1$ at the centre of $a$ by $-1$ and a new pair at $\pm i10^{-34}$. This costs at most $2\cdot21\cdot10^{-34}$ per row. Additionally at the first prescribed six pair and at an infinite sparse sequence of selected six pairs above 100 put a negative unit pair in $a$ and a positive pair displaced by $\epsilon_j>0$, $\sum\epsilon_j<10^{-34}$. Take the tail sites more than four apart, avoiding both doublet tails. This is possible since $r_H-r_a$ has positive growing integral and the two doublet tails coincide. The finite doublet boxes avoid the first prescribed six height. Each test has real height derivative at most 21 by Fourier support or the Poisson fractions. All these shifts together fit the per-equation reserve. Choose the displacements **before** the fixed-point argument.

At each added negative noncentral atom $G=H=1$, $a=-1,b=0$, so $U=Q_s=0,V=1$. The associated spin vector $(-1,0,0,1)$ is genuine on proper subgroups by the [restriction library](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L191-L241), including the binary tetrahedral test. The central signed vector also passes. All other off-centre atoms are genuine. Thus the subgroup zetas and their linear twists pass, with the tower convention of §1.2. Ordinary positive spectra can be appended. The stronger self-square test involving the trivial character would fail at a negative order with $m=0$. Alternatively, keeping **any** prescribed nonnegative line $H$ with central order one, one may omit the noncentral edits and use $c=G-H$ without demanding $c\ge0$. The extra negative $c$ atoms are allowed by the same library. This second variant does not force the prescribed $H$ to be a subset. No claims about unmeasured six data are needed in the first variant.

**Low interval and counts.** The [correlated interpolation](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L287-L393) uses $t=(43+j)/128$, $0\le j<12$, for the discrepancy from the truncated $d=1.5$ sum. Apply the additional derivative matrix $J_*$ through $\lambda=J_* B_*$. The displacement is $\lambda\delta$ plus the combined nonlinear remainder for $D_*=(-\lambda,I)$ and the prescribed coordinates' remaining linear term. The same $10^{-28}$ edits are allowed, with $10^{-27}$ reserved at the extra nodes. On complex $t$ disks of radius $3/4$ symmetrize the real parts first. The bound $10^4$ follows from fewer than 1,200 finite atoms, the $6/y^2$ tail cost per pair, prime cost at most $10\sum_{n\ge2}(\log n)n^{-5/4}<200$, and the conductor and digamma bound below 100 as in [Round 11](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L155-L164). Count the sparse tail edits separately by the summable displacements on this disk. Cauchy and real interpolation give error at most $10^4\,11!/96^{12}$. Evaluation over 1,408 subintervals bounds the three discrepancies on $[.34,.42]$ by $(4.8, .47, .92)\cdot10^{-9}$ respectively. Each is below $1.224D/(86\cdot10^6)$. This checks membership in separate intervals, without claiming an open set of exact Poisson identities.

The outward event sweep of $[T-1,T+1]$ through $T=49$ has slack above 21 against $\frac52(f\log P+.6D+\frac D2(\log((3+T)/(2\pi))+1))$. Even counting absolute masses, finite edits add at most six. Above 49 use $2r(T+1)+1$ plus at most four for tail changes. It starts below the cap and grows more slowly. The ten's $K_{1.5,0}$ budget uses a direct positive tail integral. These checks concern the three measured rows. The two models establish a failure of finite identification, not an Euler-product counterexample.

### 1.5 The aligned mean has zero extra pole charge and a boundary envelope [implication | unchecked | class]

**PROVED-FULL, no ERH.** Use a genuine even binary icosahedral doublet with a fixed Dirichlet twist, raw $L$, parity $e$, root number $W$, conductor $N$, $\varepsilon=(-1)^eW$, and additive phases $e^{-2\pi i n\alpha}$. Let $\rho=\beta+i\tau$ be a pole of order $j$ with leading coefficient $c_0$, $1/2<\beta<1$. Write
$$
 B=\sup_{\lambda\text{ pole of }L}\Re\lambda,\quad
 X_\lambda=1+|\Im\lambda|,\quad
 J_\lambda=\sum_{l\ge1}\max(4,\log X_\lambda)^{l-1}|[L]_{\lambda,-l}|.
$$
Suppose the positive-end mass on dyadic blocks satisfies $\sum_{R\le\Im\lambda<2R}J_\lambda^2\ll R^{2\beta-1-\eta}$ for some $\eta>0$. Failure of either [escape conclusion](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L122-L164) gives this premise, using the Brauer count for the pointwise one. Conjugate for the negative end. Shrink $\eta$ so $\beta-\eta/3>1/2$. In the strip
$$
 \mathcal S:\quad\beta-\eta/3<\sigma=\Re s<1+\delta_0
$$
for sufficiently small fixed $\delta_0>0$, the following **uniform** refinement holds for positive rational $\alpha$:
$$
 E_\alpha(s)=L_\alpha(s)-\varepsilon N^{s-1/2}\alpha^{2s-1}L^\vee_{-1/(N\alpha)}(s)
 \quad\text{is holomorphic},\qquad
 E_\alpha(s)-L(s)\ll_{\mathcal K,\epsilon}\alpha^{\sigma-B-\epsilon}
 \quad(0<\alpha\le1). \tag{4}
$$
The bound is on compact sets $\mathcal K$ avoiding poles of $L$. For $\alpha\ge1$ there is a bound $O_{\mathcal K}((1+\alpha)^{C_{\mathcal K}})$ for $E_\alpha$ itself. No uniform estimate for individual twisted continuations is assumed.

**Contour proof.** The [reflection estimate](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115) and Cauchy–Schwarz give
$$
 \sum_{R\le\Im\lambda<2R}X_\lambda^{\Re\lambda}J_\lambda
 \ll R^{\beta+1/2-\eta/2}\sqrt{\log R}.
$$
Indeed on the right half the gamma multiplier on radius $2/\max(4,\log X_\lambda)$ transports $J$ with cost $O(X_\lambda^{1-2\Re\lambda})$ from $1-\bar\lambda$. The polynomial part of the principal-part convolution costs at most $\sum 2^{-k}$. This gives the estimate from the left-half bound and $O(R\log R)$ poles.

Choose $\delta_0<d<\min(1/4,\beta-\eta/3-1/2)$. Start at $\Re s>1$ inside the strip with the inverse Mellin integral
$$
 (2\pi i)^{-1}\int_{\Re w=3}
 L(w)\Gamma(w-s)(2\pi\alpha e^{i(\pi/2-\theta)})^{s-w}\,dw,\qquad \theta\downarrow0 .
$$
Shift the upper part to $\Re w=-d$ and leave the distant **lower** tail on $\Re w=B+\epsilon'$ with $0<\epsilon'<\epsilon$ small. For a bounded range of $\Im s$ bend the left contour out to $-3/4$ across that range with two units to spare. Connect back to $-d$ above and below, crossing no left-hand raw poles. Connect the lower end to $B+\epsilon'$ on a fixed regular horizontal below the bend. Thus $w=s,s-1$ lie to the right and $w=s-2$ to the left of the bent portion. Use successively taller regular upper edges as in [Round 1 §2.1](astra63_w20_audit_w20_big5_turn1_and_theorems.md#L27-L40). For fixed $\theta>0$ the exponential decay beats $\exp(O(\log^2 |t|))$. On the lower tail one needs only subexponential growth in a fixed pole-free half-strip. For example bound the entire numerator of the Brauer quotient polynomially in disks centred at $2+it$ and bound the denominator below at the centre by its Euler product. Jensen on a fixed larger disk costs $O(\log(2+|t|))$ zeros. A circle about $B+\epsilon'+it$ of radius between $\epsilon'/4$ and $\epsilon'/2$ stays $\gg_{\epsilon'}1/\log(2+|t|)$ from all those zeros by deleting short intervals from the radius parameter. Removing disk Blaschke factors and applying Harnack on nested disks then costs $O_{\epsilon'}(\log^2(2+|t|))$ in log modulus. Apply the maximum principle inside this circle to the pole-free quotient. This avoids any lower-end residue hypothesis.

The two gamma residues after taking the limit are $L(s)$ and $-2\pi i\alpha L(s-1)$. At a high positive pole $\lambda$ Cauchy on the kernel alone at radius $1/\log X_\lambda$ bounds its residue by
$$
 O_{\mathcal K,\epsilon}\big(\alpha^{\sigma-B-\epsilon}
 X_\lambda^{\Re\lambda-\sigma-1/2} J_\lambda\big)\qquad (0<\alpha\le1)
$$
once the radius is below $\epsilon$. This uses the positive-height Stirling exponential against the phase before taking the limit. The dyadic sum converges normally by the strict margin in $\mathcal S$. For $\alpha\ge1$ replace the $\alpha$ factor by a fixed polynomial, using $0<\Re\lambda<1$. Finite clusters cause no uniform-in-height issue. Sum residues in fixed small circles at collisions of moving gamma poles with fixed $L$ poles. This gives holomorphic combined residues, including at $s-1=\lambda$. Away from collision points the finite terms obey the same estimates since $\sigma<1+B$. Extend estimates over removable points by applying the maximum principle **after** multiplying by $\alpha^{-s}$ for small $\alpha$.

It remains to identify the only nonintegrable upper-tail term. Put $\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)$, $v=1-w-s$. Duplication and reflection give
$$
 \frac{\Gamma_{\mathbb R}(1-w+e)^2}{\Gamma_{\mathbb R}(w+e)^2}
 =4(2\pi)^{2w-2}\Gamma(1-w)^2\sin^2(\pi(w+e)/2).
$$
Replace $\Gamma(w-s)$ by $\pi/(\sin(\pi(w-s))\Gamma(1-w+s))$. The sine quotient tends to $i(-1)^e e^{-i\pi s}/2$ with exponential error on the upper end. The gamma quotient $\Gamma(1-w)^2/\Gamma(1-w+s)$ is $\Gamma(v)(1+O_{\mathcal K}(1/|w|))$. Thus after reflection the leading integrand, omitting $dw$, is
$$
 \varepsilon N^{s-1/2}\alpha^{2s-1} e^{-i\theta(2s-1)}
 L^\vee(s+v)\Gamma(v)
 \left(\frac{2\pi e^{-i(\pi/2-\theta)}}{N\alpha}\right)^{-v}.
$$
The error costs $O_{\mathcal K}(\alpha^{\sigma+d}|w|^{-1/2+d-\sigma})$ on $\Re w=-d$ for $\Im w$ large positive, integrable uniformly. Extend the leading integral down the whole vertical line there, absorbing the added lower segment separately. It decays exponentially at the negative end, with $\Re v=1+d-\sigma>0$. Compact connecting pieces cost the claimed bounds. Changing variables, the reversed limits cancel the minus in $dw=-dv$. Since $\Re(s+v)=1+d$, Mellin inversion and then $\theta\downarrow0$ give exactly the dual term of (4) initially for $\sigma>1$. All the remaining terms extend holomorphically in combination, proving (4) by continuation. This derivation keeps the sign of the dual phase and uses only one controlled end.

**Application to the entire aligned cube.** Let $p$ be an odd good prime, $p\equiv1\bmod N$, $q=p^k$, $q_0=p^2$. Take the [Round 11 cube](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L37-L71) with $k=2+L$, $Nu\mid p^L-1$, $u\equiv1\bmod p^2$, and $u\le q^{o(1)}$ uniformly. Its $M=2^r$ points occur at a single selected depth in each sufficiently large dyadic depth block. Put $P_p(X)=1-a_p X+\Delta_p X^2$, $b=(1,-a_p,\Delta_p)$,
$$
 D_{k,u}=\sum_{i=0}^2 b_i p^{-is} L_{p^iu/q},\qquad
 \mathcal E_{k,u}=\sum_{i=0}^2 b_i p^{-is} E_{p^iu/q},\quad D_\infty=P_p(p^{-s})L(s).
$$
Here $i$ in the sums is an integer index. $D_{k,u}$ deletes $p$-multiples exactly in absolute convergence, hence is the unscaled primitive projection. Since $p^{k-i}\equiv p^{2-i}\bmod Nu$ and $D_{2,u}=D_{2,1}$, the dual terms give the **identity of meromorphic functions**
$$
 D_{k,u}=\mathcal E_{k,u}+(q_0/q)^{2s-1}(D_{2,1}-\mathcal E_{2,u}). \tag{5}
$$
At the bottom, holomorphy in (4) at angles $1/p^2,1/p,1$ and $p\equiv1\bmod N$ identify the principal part of $q_0^{2s-1}D_{2,1}$ throughout $\mathcal S$ with that of $P_p(p^{s-1})L(s)$. In particular no extra poles are available on this strip, even if individual twists have many. This conclusion needs the mass premise on an end. A reciprocity identity at one point alone would not suffice.

Take a bounded smooth tube $\Omega$ with closure in $\mathcal S$ containing $\rho$ and a right disk $E\Subset\{\sigma>1\}$, avoiding every other pole of $L$ on the closure. Let $F=(s-\rho)^j(M^{-1}\sum_u D_{k,u}-D_\infty)$. It is holomorphic there, so the extra Green pole charge in [Round 11 (6)](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L97-L118) is **identically zero**. Equations (4)–(5) give
$$
 F(\rho)=c_0(q^{1-2\rho}P_p(p^{\rho-1})-P_p(p^{-\rho}))\longrightarrow -c_0P_p(p^{-\rho})\ne0,\qquad
 |F(s)|\le q^{B-\sigma+o(1)}. \tag{6}
$$
Indeed $q^{1-2\sigma+o(1)}$ is smaller since $\sigma+B>1$, and the bottom error costs only $q^{o(1)}$ before that multiplier. Apply the maximum principle to $q^s F$ around removed points. The bound is uniform on the two boundaries and also holds on compact subsets of the tube.

**Sharp accounting.** With harmonic measure $\mu$ at $\rho$ in $\Omega\setminus E$ and positive Green function $g$ with singularity $-\log|s-a|$, Poisson–Jensen gives
$$
 \int_{\partial(\Omega\setminus E)}
 \left(B-\sigma-\frac{\log|F|}{\log q}\right)d\mu
 +\frac{\sum_{F(a)=0} m_a g(\rho,a)}{\log q}
 = B-\beta+o(1). \tag{7}
$$
Take regular boundaries, or use the integrable boundary logs. The integrand in the first term is bounded below by $-o(1)$ uniformly. At an attained rightmost seed $\beta=B$, the boundary exponents therefore converge to $B-\sigma$ in $L^1(d\mu)$ and the **zero** charge is $o(\log q)$. The outer boundary must pay at least $\int_{\partial E}(\sigma-B)d\mu-o(1)$ in signed log units. By the orthonormal primitive rows, replace $|F|$ there on the outer boundary by $O(1+(\sum_\chi^*|L(s,\chi)|^2/M)^{1/2})$ for an upper estimate. One must keep the distinction between the log of this bound and the log of the smaller actual difference.

This locates the remaining gap. A boundary exponent saving with integrated size greater than $B-\beta$ or a larger normalized zero charge contradicts failure. The model $F=q^{\rho-s}$ at $\beta=B$ attains the exponents and has zero charge. It even decays faster than $q^{1-\sigma}$ on the right disk. This is sharpness for the two-constants data, without any claim of Dirichlet coefficients. When $B$ is not attained one cannot set $B=\beta$ or take uniform constants along seeds going to infinity.

### 1.6 Additional twist constraints and the companion channel [implication | unchecked | class]

**Shared poles after grouping characters.** In the general cube use factors $U_d=\Phi_{\ell^2d}(p)=\Phi_{\ell d}(p^\ell)$ for squarefree $d$ coprime to the fixed auxiliary prime $\ell>2$ as in Round 11. Since $\Phi_{\ell d}(X)=1-\mu(\ell d)X+O(X^2)$, each factor generates the same subgroup $1+p^\ell\mathbb Z$ modulo $q$ for $k>\ell$. Group primitive frequencies by their restriction to this subgroup, adding their complex Gauss-weighted Laurent coefficients **before** deciding activity. Each restricted frequency is nontrivial. At the seed at least $r+1$ distinct restrictions survive, with the [unchanged squared mass](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L42-L70) $\ge2^r|c_0 P_p(p^{\rho-1})|^2$ after the Round 11 normalization. At any other point of $\mathcal S$ where $L$ is regular, for each negative Laurent coefficient of $D_{k,u}$ either all groups cancel internally or **at least $r+2$** restrictions survive.

For the latter assertion (5) gives zero on the whole cube. With $s_0\le r+1$ active restrictions keep one and kill all others by assigning a different generator to each other restriction $\chi$ and applying $T_{U_d}-\chi(U_d)$ at 1. The surviving factor is nonzero since each generator distinguishes restrictions. The cube values give zero, a contradiction. At the seed keep the nonzero constant on the same cube as the distinguished extra frequency. This argument neither counts internally cancelled poles nor forces equality of the individual residues.

**Coach 3 C1 and a single-conductor version.** Let $d_0=1-\beta$. In the [prime-family result](../coach_reviews/review_03_gpt_20261212.md#L11-L49) keep the actual poles $\lambda$ of the companion at a compensated zero, with $|\Im(\lambda-\rho)|\le T+1$. Their charge at $\rho$ in the disk of radius $8(T+4)$ is
$$
 \sum_{\lambda}\log\frac{8(T+4)}{|\lambda-\rho|}\gg\log X. \tag{8}
$$
Multiplicity counts. The many-poles branch also gives (8) since each costs at least $\log 8$. The exception count is $O_\epsilon(X^{1+2d_0+\epsilon})$ on prime moduli $q\asymp X$. At **one fixed modulus** $q=p^k$ the same conclusion with $X=q$ holds outside
$$
 O_\epsilon\!\left(q^{4d_0/(1+2d_0)+\epsilon}\right)
$$
primitive characters, with constants depending on the fixed data and $\epsilon$.

Here are the details of the change of family. Keep the two vertical integrals of C1 at displacements $\pm2$, weight $Y^z e^{(1+\kappa\log X)z^2}/z$ with $Y=Cq e^u$, $|u|\le l\log X/4$. The conductor is $(Cq)^2$ for every primitive character at this good prime, with two possible shifts. Thus the truncation at $X^{1+l}$, unit first weight through $X^{1-l}$, and the reciprocal polynomial through $X^l$ apply verbatim. For a first sharp block of length $q^t$ after multiplication, coefficients are $O(n^{-\beta+o(1)})$ and $t\ge l-o(1)$. Put $b_*=1/(1+2d_0)$, $k'=\lceil b_*/t\rceil$. Then $b_*\le k't\le2b_*+o(1)$ up to the transition. Orthogonality over all characters and Cauchy on each residue class cost $q+O(q^{k't})$ after powering. Thus the exceptional exponent is
$$
 \max(1-(1-2d_0)k't,\,2d_0 k't)\le4d_0/(1+2d_0).
$$
The two endpoints balance for this choice. For primes the cost is $X^2+O(X^{k't})$ by the multiplicative large sieve, and $1\le k't\le2+o(1)$ gives $1+2d_0$. For the two transitions the unpowered bounds at length $L$ are
$$
 X^{2ld_0+o(1)}(X^b+L)L^{1-2\beta},
 \qquad X^{2-4\beta+2ld_0+o(1)}(X^b+L)L^{2\beta-1}
$$
with $b=1,2$ respectively for the two families. The first uses $X^{1-l}\ll L\ll X^{1+l}$, the second $L\ll X^{1+l}$. They cost at most $b-1+2d_0+O(l)$ in the exponent. Binary maximal subdivision and partial summation give uniformity in $u$. Choose $l$ small and then the detection power $\eta_1$ so that $O(l)+6\eta_1(2/l+1)<\epsilon$. The mollified integral differs from 1 by $O(X^{-2\eta_1})$ off this exception set.

The remaining C1 contour step needs no family average. Here $0<l<1/20$ and $0<\kappa<(l/40)^2$ as in that proof. On the transitions the weights and their log derivatives cost $O(\log X)$ by moving to $1/\log X$. Moving to $40/l$ at the upper cutoff and $-40/l$ on the first initial sum costs $O(X^{\kappa(40/l)^2})$ against a saving of $X^{-30}$, with only the initial kernel residue crossed on the latter shift. On bounded disks the entire ten and twelve have polynomial conductor bounds and the ten is bounded below at the right Euler centre. Jensen and averaging $\log^+(1/|t-a|)$ over a unit interval select horizontal edges with bound $X^{C_0}$ as in C1. Choose $T$ large after $\kappa$ to suppress the edges. At a companion zero the kernel at zero contributes nothing. The remaining residue polynomial in $u$ has exponents $\lambda-\rho$ with polynomial degrees below their pole orders. For total order $\le(l/8)\log X$ apply the product of shifts $S_{1/(T+4)}-\exp((\lambda-\rho)/(T+4))$ with repetitions. It kills the polynomial. Comparing with 1 and using $|1-e^z|\ge|z|/2$, $1+|e^z|\le4$ for $|z|\le1$ gives the product branch of C1, whence (8). This argument uses genuine companion poles and retains every higher jet.

**Bulk consequence.** Write $a_7=3-2.4e^{-.26096/8}$. Under failed escape with $6d_0<1+a_7$, for each $\theta<a_7$ sufficiently near $a_7$ the [Round 10 concentration conclusion](astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md#L327-L338) gives $\gg X^{1+\theta}/\log X$ compensated sightings along infinitely many prime blocks with fixed helpers. We may take $\theta>2d_0$. Each requires a zero of the other doublet when $H$ is nonzero. Fixed helper characters and their inversions cost bounded multiplicity. Removing the prime exceptions still leaves aggregate **individual companion Green charge** $\gg X^{1+\theta}$. This charge lies in a larger disk, on other functions, and before taking means. It cannot be inserted with a positive lower bound in (7). At one powerful modulus even the number $r+1=q^{o(1)}$ is smaller than the single-modulus exceptional allowance. Thus these inequalities alone do not improve $.832297510585634\ldots$ or cross $4/5$.

### 1.7 Replay [theorem | unchecked | finite_test]

[Verifier](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py) · run `python3 -Bu CHECKER --selftest --checkpoint NEW_DIRECTORY` using python-flint 0.9.0. Add `--resume` to reuse completed receipts from that trusted directory, bound to source bytes, interpreter, library and test mode. The fresh run exited zero, **94/94** controls rejected. All five stages resumed. The controls comprise 10 incidence and block corruptions, 7 violated Hecke inequalities, 10 spin and parity failures, 6 collided selector tests, 18 altered input digests, 12 gamma constant or phase errors, 5 Green sign or omitted-term errors 4 absolute-mass substitutions, 16 grid-tail corruptions and 6 central square errors. The [finite phase checks](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L708-L931) use both parities, heights 90, 240 and 1,200, and rank tests on $1,10,73,730$ modulo $3^{14}$ with roots in characteristic 5,314,411. The gamma and charge checks are examples. The uniform contour arguments and all-tower assertion are paper proofs.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The following deductions assume [Dedekind ERH for every number field](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L7-L14). This assumption is open. Independent review of the conditional arguments is also pending.

### 2.1 What the archived statements require [implication | unchecked | class]

By uniqueness the entire function in the ERH statement is the usual $(s-1)\zeta_F(s)$. For a finite Galois closure with group $\Gamma$, let $\Theta_\rho=\sum m_\chi(\rho)\chi$ be its virtual Heilbronn character at a point in the open strip. Its degree is the top zeta order. Its restriction to a cyclic subgroup is genuine by Artin formalism and Hecke entirety, with the trivial line supplied by the intermediate zeta. Therefore $|\Theta_\rho(g)|\le\Theta_\rho(1)$ for every $g$. Off the line the degree is zero by the assumption, forcing **every order zero**. Equivalently one may use $\sum m_\chi^2\le\Theta_\rho(1)^2$. On the line a top order of one permits only a positive linear character. A top zero of higher order requires more data.

The [Artin statement](../../statements_only/statements_only/ArtinHolomorphy.lean#L26-L51) asks for all nontrivial irreducibles over all number fields. Inertia invariants are stable under the decomposition group and inertia acts trivially there. The Frobenius lift and prime choices give conjugate actions on the corresponding spaces, so the determinant functions exist and are unique. A finite image gives absolute Euler convergence for $\Re s>1$. Brauer continuation and the standard functional equation handle the exterior, including regularity at the endpoints for nontrivial irreducibles by Hecke nonvanishing and cancellation of the trivial multiplicity. Hence the missing analytic condition is $m_\chi(1/2+it)\ge0$ for every real $t$. The [Dedekind statement](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) needs both the nested differences and the four-term join–meet orders on this line. These representations are genuine, with zero trivial component, by the permutation inclusion and §1.1 respectively. Artin nonnegativity suffices. The *priority note* *(private archive)* does not supply a proof of the needed signs.

### 2.2 What actually follows at 41959 [implication | unchecked | class]

* For the ordinary $A_5$ field, (3) is now a sum of nonnegative numbers. A central zero costs at least one, and any nonzero pair through height $1/4$ costs at least $2h(1/4)$ by monotonicity of the two sinc factors in that interval. Each exceeds all three observed totals. Thus $p=j=w=0$ there. It follows that $z=0$, then $x,y\ge0$ by (1), hence $x=y=0$. **All four nontrivial ordinary orders are zero** throughout this window. This includes both oriented triplets. No separation assumption about nearby ordinates entered.
* For the binary group all five entire columns in §1.3 now have positive line measures in the sense of nonnegative atomic masses. This follows from the full order support conclusion of §2.1. Their central orders satisfy the [known parity and simple-six census](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L13-L30). The first square bound makes $g<3$ and odd, so **$g=1$**, independently confirming the deduction from the required off-axis quartet for any real virtual pole. This rules out 3 and 5 as well as 7 under ERH. Since $h_0=1$, the genuine spin four has central order zero and the virtual $2H-G$ has order one. The spin four has no poles through $1/4$ since $H$ has no other zero there. The virtual first pole alternative from the same census gives a positive spin-four zero on the line in $(.08,.22)$.
* The other squares give $u,v\in\{0,2,4\}$. Thus the central doublet orders each belong to $\{-1,1,3\}$ with nonnegative sum since $q_s=1+a+b$ is odd and nonnegative. Only $(-1,1),(-1,3)$ and their reversals can be polar. Off centre in this window $H$ has order zero, so a pole of depth $k$ forces an opposite zero of depth at least $k$ and a $G$ zero of order at least $k$. The §1.4 examples concern exact or bounded **retained measurements**. They do not show every remaining order occurs for this field.

**Pair sign and positivity gap.** In the [pair test's function normalization](../persistent/astra63_phase2_unified_lab/ROUND8_REPORT.md#L9-L44), with $s=2-3v_*/2$ write $Z_*=(U-V)^2/5$ using functions, not their orders. The two remaining cases at the centre are cleanly distinguished. In the regular case $G^2-Z_*$ has positive leading square of order two. In the pole case exactly one of $U,V$ has order zero and $G^2-Z_*$ has a strictly negative constant. Thus the coefficients of $(G^2-Z_*)/(1-v_*)^{11}$ have eventual positive degree-eight or negative degree-ten polynomial parts respectively. Subtract the Laurent principal part at $v_*=1$ to leave an entire function. The sign test is exact but **eventual positivity is missing**. Higher up, at any point with $H$ order at most one an individual pole gives a double or higher pole of $Z_*/G^2$. The pair $ab$ alone can hide compensation. ERH for Dedekind functions supplies no tested inequality for the subtraction of these squares.

More generally, pointwise nonnegativity of the order of $(n\mathbf1+\chi)\otimes\overline{(n\mathbf1+\chi)}$ for all integers $n\ge0$ kills a negative real-character order at a base nonzero point by the linear term. On the critical line for a non-real character the two cross orders need not coincide, so the statement here uses a real character. At a base zero the quadratic term can mask the deficit, as §1.2 shows. Alternatively one can test localized Weil positivity on the target itself. A continuous bump around an isolated negative atom gives a negative square integral. Smooth compactly supported frequency truncations approximate the bump in the Schwartz topology, and the Brauer variation is tempered. All such squares characterize nonnegativity on a line. Dedekind measures test only particular sums. A finite selection of kernels or knowledge of exponential growth rate is insufficient.

### 2.3 Exact negative mass from a prime grid [implication | unchecked | class]

**Conditional on the same ERH.** There is a quantitative refinement of the *OA-20 prime maximum* *(private archive)* that directly addresses SC-20. For any genuine finite-image character $\chi$ over a number field with zero trivial multiplicity, including a permutation cokernel, let $m_\gamma$ be its signed order at $1/2+i\gamma$. Fix a Galois realization with group $\Gamma$, and set $\nu=|\Gamma|^{-1}\sum_{g\in\Gamma}\chi(g^2)$. For $T\to\infty$ take $y_j=2\pi j/T$, $|y_j|\le\log T$, and
$$
 S_T(j)=\frac2T\sum_{\substack{\mathfrak p\ \mathrm{unramified}\\q=N\mathfrak p\le e^T}}
 \frac{\log q}{\sqrt q}\left(1-\frac{\log q}{T}\right)
 \Re\big(\chi(\operatorname{Frob}_{\mathfrak p})e^{-iy_j\log q}\big)
 +\frac{\nu}{2}\mathbf1_{j=0}.
$$
The positive part $x_+=\max(x,0)$ gives an exact scalar limit
$$
 \boxed{\displaystyle
 \lim_{T\to\infty}\sum_{|y_j|\le\log T}
 \frac{(S_T(j)-T^{-1/2})_+}{1+y_j^2}
 =\sum_\gamma\frac{(-m_\gamma)_+}{1+\gamma^2}.} \tag{9}
$$
The right side is half the difference of absolute and signed weighted mass. This gives a vanishing criterion, not an upper bound forcing vanishing. Different prime ideals of equal norm are counted separately.

**Proof.** Write $K(x)=\operatorname{sinc}^2(\pi x)$. The triangular explicit formula as in (3), now with centre $y_j$, gives uniformly
$$
 S_T(j)=-\sum_\gamma m_\gamma K(j-T\gamma/(2\pi))+O_\chi(\log T/T).
$$
For clarity, the reflected dual supplies the complex conjugate prime-power sum. The archimedean and conductor terms are $O_\chi((1+\log(2+|y_j|))/T)$ from the translated squared sinc and the digamma bound on the line. Finite ramification and powers at least three cost $O_\chi(1/T)$. For squares, effective Chebotarev under top-field RH (Lagarias–Odlyzko, Theorem 1.1) and partial summation give $\sum_{q\le x}'\chi(\operatorname{Frob}_{\mathfrak p}^2)\log q=\nu x+O_\chi(\sqrt{x}\log^2(2x))$, with the field fixed. Against $x^{-1-2iy_j}(1-2\log x/T)$ the normalized error is $O_\chi((1+|y_j|)/T)$. The main contribution is
$$
 (2\nu/T)\int_0^{T/2}(1-2v/T)\cos(2y_jv)\,dv
 =(\nu/2)K(j).
$$
Thus exactly one grid point needs the square main term. It is $-1/2$ at the centre for a quaternionic doublet and $+9/2$ for the degree-37 character. Vanishing of the square **main term** off centre does not discard its error.

Poisson summation of the triangular transform, or the partial fraction expansion of $\csc^2$, gives $\sum_{j\in\mathbb Z}K(j-u)=1$ for **every** real $u$. Put $a=T/(2\pi)\ge1$. Then
$$
 \sum_{j\in\mathbb Z}\frac{K(j-a\gamma)}{1+(j/a)^2}
 \longrightarrow \frac1{1+\gamma^2},
 \qquad
 \sum_{j\in\mathbb Z}\frac{K(j-a\gamma)}{1+(j/a)^2}
 \ll\frac1{1+\gamma^2}.
$$
For the limit use the uniform $O(1/R)$ tail beyond $|j-a\gamma|>R$. For $|\gamma|>1$, split at $|j|=a|\gamma|/2$. Outside, use the weight and partition of unity. Inside, $K\ll(a\gamma)^{-2}$ and the summed weights are $O(a)$. This proves domination. Eventually the threshold absorbs the entire uniform error **before** summation. Dropping nonnegative orders from the spectral side now gives the upper limit by dominated convergence since Brauer gives finite weighted variation.

For a lower bound keep any fixed finite set of negative atoms and only $|j-a\gamma|\le R$ at each. These windows become disjoint. All other distinct ordinates contribute $o(1)$ uniformly in each fixed window, by discreteness locally and the inverse-square majorant on the tails. The threshold costs $o(1)$ there. Let $R$ grow and exhaust the negative atoms. No uniform separation or rounding of ordinates is required. This proves (9). The [lattice controls](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L804-L851) include displaced nonintegral atoms with both Hurwitz tails.

**Sparse version for the 240.** Use just the degree-37 character and retain only nodes within $\log T$ **indices** of $a\gamma$ for a base-zeta zero with $|\gamma|\le\log T+1$. All possible negative locations are covered by §1.1. The same upper bound and every fixed-window lower bound survive, so the same limit tests all 240 quotients. This requires only $O_F((\log T)^2\log\log T)$ samples by the base zero count, allowing an additional index for outward rounding. It requires base ordinates as auxiliary data, unlike the full grid. The prime horizon remains $e^T$. A bound making this one shrinking-threshold excess tend to zero is the missing arithmetic input.

**Promotion gate.** To go from these special intervals to the archived universal statements requires new arithmetic control of signed orders, including the degree-37 coincidences at generic simple zeros, the oriented triplets and the compensated doublet at the centre. The models leave open an implication using the full simultaneous prime explicit formulas of every field. They cannot demonstrate logical independence of arithmetic conjectures. For the unconditional escape problem a saving relative to (7) on the *same projected functions* is still missing.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** Test differences of two separately aligned numerator averages after analytically subtracting the leading polar response in (4). The difference cancels the transported germ, so it needs a new nonzero calibration before a two-constants argument can be decisive. A natural attempted calibration is a derivative in the additive scale that retains the doublet Euler recurrence. No such lower bound is proved here.

**HUNCH [conjecture | unchecked | instance].** An arithmetic estimate on the first oriented ratio of products at the central point could detect the difference between the two §1.4 spectra. A further smooth scalar kernel at fixed precision may allow another nearby-pair repair. This is a reason to target the central jet itself, not a theorem about every augmented measurement family.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Proposed corrections only.** The tracked errata ledger was left unchanged. These are model barriers, with the stated limits.

|Proposed key|Claim tested|Disposition and scope|
|---|---|---|
|`astra_l2_r12_tower`|All line, subgroup, induced-line and honest self-square tests in finite towers force the remaining join–meet signs.|**REFUTED [counterexample \| unchecked \| class]** by $W_1,W_2$ and the projective tests in §1.2. This leaves arithmetic Euler constraints open.|
|`astra_l2_r12_line`|The 152 spin measurements, simple central ten and six, line support, integer atoms and low translated intervals decide the doublet sign.|**REFUTED [counterexample \| unchecked \| instance]** by §1.4. The two coarse six spectra can be chosen as subsets of their respective tens. No actual Artin quotient is constructed.|
|`astra_l2_r12_charge`|Vanishing extra Green pole charge plus the linear envelope already disproves failed escape.|**BARRIER [counterexample \| unchecked \| class]**. The exponential $q^{\rho-s}$ saturates the scalar data at a rightmost seed. The companion lower bound (8) concerns different meromorphic functions.|
|[SC-20](ACTIVE_ERRATA.md#L80)|Zero exponential growth detects positivity of an abstract line divisor.|**CONFIRMED REFUTATION [counterexample \| independent_audit \| instance]**. For $+1$ at the centre and $-1$ at each of the ordinates $\pm\pi$, the tapered Fourier sum with even nonnegative weight is $w(0)-2w(\pi)\cos(\pi x)$, bounded for fixed weights. Absolute mass minus signed mass is $4w(\pi)$, positive when the pair is seen.|

For general signed multiplicities the exact mass difference is $2\sum_{m<0}|m|w$ by pointwise subtraction. Bounding either mass at an exponential scale discards the unit gap. In the signed model the tiny pair can almost cancel the central change for a smooth test while adding to the absolute mass.

## 5. DO-NOT-REDO & KILL CRITERIA

* If only base simplicity is obtained, retire the 19 and 43 rows there and retain the 37 row. If a proposed auxiliary-field argument also applies to the inflated $W_1$ tower, it has not settled 37.
* If a sign argument transfers from nonnegative zero measures to $G^2-Z_*$ without controlling the subtraction, stop. If it requires a positive minimum spacing, state and justify the spacing premise.
* If an outer bound gives only $B-\sigma+o(1)$ and no excess zero charge, (7) remains compatible. If a lower charge belongs to the partner or to individual twists, first prove a transfer to the projected average. Do not count a cancelled pole.
* If the exact height-13 equation alone is proposed again, the two new line spectra already satisfy it. A new test must control the moving atoms rather than a frozen seed.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] One degree-37 quotient controls all 240 exceptional A5 pairs. At simple base zeros 210 are regular. [counterexample | unchecked | instance] Both central signs fit 152 integral-line measurements. [implication | unchecked | class] Failed escape forces zero extra pole charge and the boundary budget (7)."
  open_assumptions: "Dedekind ERH, vanishing of the negative-mass limit, actual central doublet regularity and a stronger escape exponent remain open."
  hunches: "Calibrate a scale derivative after subtracting the common polar response."
  refuted: "Finite-tower self-squares as a degree-37 sign test, finite line data as a central sign test and scalar tube bounds alone as a contradiction."
  do_not_redo: "If only base simplicity is known, keep degree 37. If companion charge is used, prove it survives projection."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — sharp signed order bounds, arithmetic line tests and an exact projected boundary budget."
  audit_needed: "Check projective restriction, line interpolation, uniform Mellin shifts and the prime-grid limit."
  next_attack: "Bound the degree-37 excess in (9) on the sparse base-zero grid."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r12_online_artin_erh_and_green_tube.md 438032a6f0dcacfd953a527d0a17c06f5a7aa695496f3833d8fe90639f28c160"
    verifier: "attacks/checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py 6341b013a3f004c9436e5c87ad891cc9f87f04bc09d783639f61d18550250153"
    inbox: "wiki/inbox/20261213-020706_astra63-w20_r12-online-artin-erh-green_776e.md db610bfd1ef8a38a45d5a2ec06354086c2866815b97e65855f25d09a345c9f40"
```
