# Round 8 · Detecting an individual pole, cofactor interpolation and moving square divisors

12 December 2026 · Gate C 0/6 · [Active corrections](../../wave-20/ACTIVE_ERRATA.md) · [Wave 21 questions](../../wave-20/wave21_strategic_consensus_sol_fable_carbon.md) · [Round 7](ROUND7_REPORT.md) · [Replay](replay_r8.txt)

The new product detects compensation in a fixed disk using 36 consecutive coefficients per channel. It gives a separate eventual sign test at the centre. The actual sign is certified only through order 18. The prime descent now needs a bound on the largest number of active frequencies in one cofactor character. The two arithmetic problems share a moving-prime reduction. All new proofs await independent review.

## 1. LOAD-BEARING PROVED

### 1.1 A second entire product and the central divisor

**PROVED-FULL [equivalence | unchecked | instance].** Use $P=41959$, $s=2-3v/2$, $z=s-1/2$, $\gamma=\Gamma((s+1)/2)$, and multiply each raw function by $\gamma^{\deg}$ as in [R7 §1.2](ROUND7_REPORT.md#L60-L112). Write $a,b$ for the resulting two doublets in function notation. Put
$$
 H=\mathcal E_{6_s},\quad G=\mathcal E_{4_s+6_s},\quad
 U=Ga,\quad V=Gb,\quad Q=Hab .
$$
All five are entire of order at most one, including the bad Euler factor, by the [spin induction library](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L238). Restoring the conductor and powers of $\pi$ only multiplies each by an exponential of an affine function. Use the stated normalization throughout for differences.

Besides $Q$ use the Euler products $U^2=G^2a^2$ and $V^2=G^2b^2$. Their doublet weights $(2,0),(0,2)$ are each independent of $(1,1)$. These are squares of known monomial inductions. Their symmetric combination gives a single entire companion
$$
 Z=\frac{U^2+V^2-2UV}{5}=\left(\frac{U-V}{\sqrt5}\right)^2,\qquad
 D=Z/G^2=(a-b)^2/5,\quad C=Q/H=ab . \tag{1}
$$
$Z$ need not have an Euler product. The point of (1) is the order of its **quotient**. At a location where $H$ has order at most one, simultaneous individual poles are impossible since $Q$ is entire. If either channel has pole order $k$, the other has order at least $k-\operatorname{ord}H\ge0$. Thus $D$ has order exactly $-2k$ even if $C$ is regular. Equivalently $\operatorname{ord}Z=2\operatorname{ord}G-2k$ there. Moreover, in $\Re s>1$ the coefficients of $(a-b)/(\gamma^2\sqrt5)$ are integers. Indeed the local traces and all coefficients by the two-term recurrence are conjugate in $\mathbb Z[(1+\sqrt5)/2]$, and the local invariant spaces at P are zero. The Dirichlet coefficients of $D/\gamma^4$ are their self-convolution. Each nonzero summand requires one trace-discrepant prime in each factor, counting multiplicity.

At the centre let $g=\operatorname{ord}G$, $u=\operatorname{ord}U$, $w=\operatorname{ord}V$. Use [Lane 2 R9 §§3.1–3.3](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L113-L166), in particular $g\in\{1,3,5\}$, $u,w$ even and $\operatorname{ord}H=1$. The orders of $a,b$ are odd and sum to at least $-1$, hence to at least zero. Define the real sequence
$$
 T_n=[v^n]\frac{G^2-Z}{(1-v)^{11}} .
$$
It differs from a polynomial in n by a sequence of root limsup zero. The following possibilities are disjoint.

|central case|eventual sign of $T_n$|polynomial degree|
|---|---:|---:|
|both individual channels regular|positive|$10-2g\in\{8,4,0\}$|
|one individual pole of order $k$|negative|$10-2(g-k)\in\{10,6,2\}$|

In the first row both doublets vanish, so $G^2$ supplies the leading square. In the second row $u\ne w$ and $-Z$ supplies it. Its sign is strictly negative because all functions are real on the real axis. In either case the numerator order $2m$ is at most ten. Subtracting the Laurent principal part at $v=1$ leaves an entire function. The top polynomial term is the leading coefficient in $(1-v)$ times $\binom{n+10-2m}{10-2m}$. This proves both the sign and degree assertions without a separation hypothesis for other zeros. Comparing to the degree of $[v^n]G^2/(1-v)^{11}$ recovers k in the pole case.

**What information the entire products supply [theorem | unchecked | instance].** Taking just their nonnegative orders still allows the central assignments $(\operatorname{ord}a,\operatorname{ord}b)=(-k,k)$ for every odd $1\le k\le g$. They give $(u,w,\operatorname{ord}Q)=(g-k,g+k,1)$ and $\operatorname{ord}Z=2(g-k)$. For $k=1$ the [R9 integral spectra](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L153-L190) already pass the translated observations with this assignment. The models concern the stated divisor measurements. They do not supply the Taylor data or arithmetic realizations of (1).

### 1.2 A common 36-coefficient test without a zero oracle

**PROVED-FULL [equivalence | unchecked | instance].** Set $R_*=\sqrt{(3/2)^2+.406^2}/(3/2)$. For $n\ge3$ form
$$
 B_n=\min_{.07\le d\le.09}
 \max_{\substack{F\in\{C,D\}\\0\le m<33}}
 \left|[v^{n+m}]\,z(z^2+d)F\right|.
$$
These are two real coefficient blocks from $n-3$ through $n+32$, with one joint scalar fit. They use the full restored germs. Obtaining the product series can require the whole preceding input. Then
$$
 \boxed{\text{both doublets regular in } |v|<R_*
 \quad\Longleftrightarrow\quad
 \liminf B_n^{1/n}\le R_*^{-1}.} \tag{2}
$$
In the regular case even the limsup is at most $R_*^{-1}$. If an individual pole occurs in the disk the limit exists and is $1/R$, where R is the nearest individual pole radius. A pole of height below .40 would give a rate strictly above $15/\sqrt{241}$ by reflection. The disk criterion leaves its boundary open.

**Divisors and count.** In this disk the only possible zeros of H are the simple centre and the first simple imaginary pair in z, by the [six census](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L32). Indeed up to height .93 the second ordinate exceeds .406. Above .93 through height four the strip bound gives $|2-s|^2\ge1.44^2+.93^2$ at a zero. Consequently every individual pole produces a double or higher pole of D there.

Here is a count of **locations**, including the possible compensated centre with $g=1$. In the notation of [R7's Poisson calculation](ROUND7_REPORT.md#L80-L106) put
$$P_t(b,y)=\frac12\sum_{\pm}\frac{b}{b^2+(y\pm t)^2},\qquad
 W=P_0-P_2/4-P_9/200.$$
Sum over G zeros $z=x+iy$ with $b=1.5-x$. The earlier arithmetic gives $\sum W<19.10$, $W>0$ throughout the strip. For a nearest individual pole take $x\ge0$ by reflection, $y^2<.406^2+3x-x^2$, and charge a G zero there. For $x>0$ charge also the reflected zero at $-x+iy$, which is strictly farther. These charges are disjoint. By AM–GM, $P_t\le t/(2(t^2-y^2))$ when $t>|y|$. Write
$$
 L(b,h)=b-\frac1{4(4-h)}-\frac9{400(81-h)},\quad h=.406^2,\quad H_0=h+5/4.
$$
On the axis the charge is at least $L(1.5/(2.25+h),h)>.55$. Off-axis the two contributions together are at least $L(1/(2.25+h),H_0)+L(2/(4+H_0),H_0)>.55$. For the reflected term use that $b/(b^2+H_0)$ decreases for $1.5\le b\le2$. The centre costs $6733/11100>.60$. Without a nearest centre this leaves room for at most 33 nearest locations. With a nearest centre the bound first gives at most 34, and all other nearest points are conjugate pairs since there is just one real point on that circle in the strip. Again at most 33 remain.

**Transverse estimate.** Fix a nearest point $v_j$, and absorb the fixed factor z into D. At the centre the remaining order $k$ is still positive and the factor $z^2+d$ is bounded away from zero. Elsewhere $k\ge2$. In the local variable $w=1-v/v_j$ write the highest two Laurent coefficients of $zD$ as $A\ne0,B$. If $z_j^2+d$ can vanish, then $z_j=iy$ with $.07\le y^2\le.09$. Write $\delta=d-y^2$. The coefficient of the principal part after multiplication, stripped of $v_j^{-n}\binom{n+k-1}{k-1}$, is
$$
 A\delta+\frac{k-1}{n+k-1}\bigl(B\delta+A(2y^2+3iy)\bigr)+O(n^{-2}) .
$$
Indeed $z=z_j+(1.5-z_j)w$. The two real directions $1$ and $2y^2+3iy$ are independent. After division by A the modulus is therefore comparable to $|\delta|+1/n$, uniformly for real d in the interval. At any bounded offset m the normalized expression changes by $O(n^{-2})$, and the binomial factor by a relative $O(1/n)$. At all other points the leading normalized coefficient is uniformly bounded away from zero.

Thus the block of D is a sum of ordinary Vandermonde columns $(v_j^{-m})_{0\le m<33}$ times the exact principal contributions at n, with error at most $O(1/n)$ times their maximum modulus plus an exponentially smaller term. Principal-part subtraction on a slightly larger pole-free circle gives the latter bound uniformly in d. The columns have a fixed bounded left inverse. The maximum amplitude is at least a constant times $R^{-n}$, uniformly even under an n-dependent optimizer. This proves the required lower bound. Cauchy on smaller circles gives the reverse inequality for both channels. With no poles in the disk, Cauchy alone proves the regular case of (2).

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Product verifier](scripts/products_r8.py) · [intervals, rational fits and order fixtures](products_r8.json). In the local models $(a,b)=(z,z),(1/z,z),(z/f,zf),(1,1/(zf))$ with $f=z^2+2/25$, at $n=9,34,91$ the C-only optimum is zero in every case. The joint optimum is zero only for the first, and $7/750$ in the second. The third hides an entire conjugate pair. The last tests a movable simple factor of C. Use the interval intersection formula of [R7 §1.3](ROUND7_REPORT.md#L130-L138) on both sets of rows. For the central test 88 bounded order fixtures with $G=t^g,U=t^u,V=2t^w,t=1-v$ also check signs at indices 100 and 500.

For the actual germs use the [authenticated chart](scripts/ray_r4.py), all 149235 prime powers through two million, $b_G(P)=-4$, $b_a(P)=b_b(P)=0$. Use the trace recurrence and $b_G=x^5-3x^3+x$ on powered elements of doublet trace x. The degree-$d_0$ log tail in $u=2-s$ is coefficientwise bounded in absolute value by $d_0(\log\zeta(2-u)-J_\zeta)$ where $J_\zeta$ is the matching partial scalar logarithm. Exponentiate this majorant, subtract one and convolve with the absolute known germ as in [R7](scripts/spectral_r7.py). Use interval arithmetic for all products. Independently apply the signed binomial change of variable before adding tails. The signs of $T_0,\ldots,T_{18}$ are all positive. In particular $T_{18}$ lies between 8.22 and 10.54 million. These are finite enclosures only.

### 1.3 A cofactor-character rank theorem for the one-population descent

**PROVED-FULL [theorem | unchecked | class].** Write the log group as $C_r\times C_D$, with r prime and $r\nmid D$. Let $\mathcal S$ be the actual character support, in coordinates $(e,h)$ on the two factors. Let m be the minimum number of distinct r-coordinates sampled above any D-coordinate. Then the sampled columns are independent if
$$
 \boxed{\ \max_h\#\{e:(e,h)\in\mathcal S\}\le m.\ } \tag{3}
$$
The union of projected e's can have size much larger than m.

For a fixed h list the distinct nodes $\xi_i=\zeta_r^{e_i}$. Replace its consecutive columns by the divided differences of orders $j=0,\ldots,k_h-1$ on the first $j+1$ nodes. This change is triangular and invertible in the cyclotomic field. At a row $(t,y)$ with $0\le t<r$ the new entry is $\zeta_D^{hy}$ times the divided difference of $X^t$. It is integral, being the complete homogeneous polynomial of degree $t-j$ in the nodes (zero for $t<j$). This follows by taking the coefficient of $T^t$ in $T^j/\prod_{i\le j}(1-\xi_i T)$, indexing from zero. Reduce at any prime above r. The nodes become one, so the polynomial becomes $\binom tj$. At fixed y any relation is now a polynomial in t of degree below m, zero at m distinct elements of $\mathbb F_r$. Its binomial coefficients all vanish since $j!$ is a unit. For each j invert in y, padding missing entries by zero. The D-th roots stay distinct because $r\nmid D$. This proves full rank after reduction and hence in characteristic zero.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Rank calculation](scripts/rank_r8.py) · [rows and support](rank_r8.json). At $q=83$, generator 2, $(r,D)=(41,2)$, the 22 primes below q give 11 rows on each fibre. Take $e=0,\ldots,10$ on $h=0$ and $e=11,\ldots,21$ on $h=1$. The ordinary matrix modulo 83 and the divided-difference reduction modulo 41 both have rank 22. The old projected union count is 22 against a minimum of 11. For sharpness at the other end, delete $t=0$ from both fibres on the full group. With 40 then 41 columns all on $h=0$ the ranks are 40 and 40, and restoring one cell gives 41. The mask concerns selected units.

**Consequences for genuine twists [implication | unchecked | class].** Use [R9 §§1.1–1.4](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L9-L83) for a genuine even binary icosahedral doublet and fixed Dirichlet twist. At a pole $\rho$ with $\beta=\Re\rho>4/5$, put $d=1-\beta$, $X_\lambda=1+|\Im\lambda|$ and
$$
 J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|,\qquad
 M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2 .
$$
The target is, for each end and every $\nu>0$,
$$
 \limsup R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
 \limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty . \tag{4}
$$
Take $2/3<a<.67702489414$ with the published components of [R7 §1.1](ROUND7_REPORT.md#L9-L41). Let $0<\epsilon<.01$ or $\epsilon=.01$. **Failure** of (4) forces infinitely many dyadic scales X with $\gg X/\log X$ primes $q\in[cX,X]$, $q-1=rD$, r prime $>X^a$, having the following property. For some member of a fixed finite list of base twists, one coset of the order-r subgroup in the q-character group contains
$$
 \gg r X^{-\epsilon}
$$
distinct primitive characters $\chi$ for which the twisted ten vanishes at $\rho$, the twisted companion twelve has a zero of order at least two and the twisted six does not vanish. Allow the dual base list, or conjugate the pole and list on reversing the end. The constants and finite list may depend on the fixed data and margins. In particular the multiplicative energy of this part of the simultaneous zero set is $\gg r^3X^{-4\epsilon}$, by counting ratios in the subgroup and Cauchy. This concentration requirement is stronger than a lower bound on total support.

Here are details of the deduction. Under failure the [fixed rational bracket and sparsity inputs](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L32-L51) give exact reciprocity $A_v(u)=B_u^{v\bmod N}(v)$ for positive primitive pairs prime to the conductor. These are the Laurent coefficients of order $-j$ at $\rho$, j the pole depth, of the scaled additive twists in R9 (negative phase on A). Keep all $B_q^t$ and the fixed-helper charts of $A_{\ell q}$, each chart fixing the numerator at $\ell$. A nonprincipal q-frequency requires a pole of a fixed-base primitive q-twist, up to frequency inversion. For a pole of depth k the spin cone gives $g\ge k,\ w+h=q_s+g+k$ with w the companion order and h the six order.

Choose c and a fixed positive lower density of ordinary predecessor primes in each block. Budget half this density for deletions. For each required helper progression fix the finite list in the CRT argument of R9 §1.4 using this reduced density and the additional fixed loss for choosing one conductor class. Explicitly, if the lower list has density $\delta$ in units of $Y/\log Y$, take J primes with $\sum1/(\ell-1)>\log(4/\delta)$. If every helper misses its target $\delta/(4J)$ in some cell, deleting those cells leaves at least $3\delta/4$, whereas CRT and the fixed-modulus prime number theorem give at most $\delta/4+o(1)$. The needed finite twist list is determined before the support deletions.

If in all sufficiently large blocks at least this retained proportion has every chart satisfying $k_h\le rX^{-\epsilon}$ for all h, take those primes and a most frequent conductor class. Choose $x<1$ close enough to one for $1-x<\epsilon$ and $3(1-a)<2x-1$. Sample from the already retained lower block $Y=2^{\lfloor x\log_2 X\rfloor}$. For an A chart use lower primes in the helper cell. For a B chart use a lower prime times its fixed helper. The samples are common for each row type. The multiplicative large sieve on products of two samples gives $\sum_q\sum_{\chi\ne1}|\operatorname{avg}\chi|^4\ll X^{2-2x+o(1)}$. After a power-saving deletion the inner sum is at most $X^{1-2x+\eta}$ for sufficiently small $\eta>0$. Fourier inversion on $C_D$ bounds the relative counting error by $D^{3/4}X^{(1-2x+\eta)/4}=o(1)$. Distinct samples are below q and the minimum fibre count is $\gg r X^{x-1}/\log X$. Thus (3) inverts each actual support. The choices can be made from below upwards with a fixed fraction retained, starting with every needed value in finitely many bottom blocks.

All higher entries therefore lie in one finite-dimensional space over $\mathbb Q(\mu_\infty)$ by exact reciprocity. This is precisely the hypothesis of [R9 §1.3](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L49-L66). That argument realizes all unit cells of finite trace-zero prime products, uses their mean multipliers, then six exponentials and central inertia. It applies for $\beta>3/4$. This step uses cyclotomic linear combinations. It makes **no** bounded integer multiplicity claim or transfer to selectors.

Consequently a positive proportion must have a large coset in some chart on infinitely many blocks. Divide by the fixed number of possible base twists and discard the principal character. The [degree-six sieve](../../wave-20/astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L23-L46) costs at most $X^{\max(1/2+3d,6d)+o(1)}$ zeros in total. This is $o(X^{1+a-\epsilon}/\log X)$, so only a negligible fraction of these primes lose even half the selected coset. The order equation then gives the asserted companion double zeros.

**Numerical boundary [theorem | unchecked | finite_test].** The [receipt](rank_r8.json) evaluates the two endpoint formulas with directed enclosures, giving $.832297510585634\ldots$ for the published components and $.832078115333007\ldots$ for [R9's Li-table input](../../wave-20/astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L82-L102). The latter passes $.8322975$ with the preprint dependency. The outer formula uses R9's rational integral and retains its stated numerical assumptions. The new rank theorem alone leaves the worst-case exponent from the old total count unchanged. For instance $\beta=.81,a=.677,\epsilon=.01,x=.999$ pass the fibre and six margins, while $10d-1-a=.223$. The remaining arithmetic question is now localized to a coset.

### 1.4 Nonprincipal norm and derivative, before Laurent extraction

**PROVED-FULL [theorem | unchecked | class].** For the raw doublet let $\mathcal A_q(u;s)=q^{2s-1}L_{u/q}(s)$ with negative additive phase. For $\ell\nmid qN$ prime, $(u,q)=1$, and $S_\ell f(u)=f(\ell u)$,
$$
 \sum_{\substack{0\le j<\ell\\\ell\nmid u+jq}}\mathcal A_{\ell q}(u+jq;s)
 =\left(a_\ell\ell^s-\Delta_\ell S_\ell-\ell^{2s-1} S_\ell^{-1}\right)\mathcal A_q(u;s) . \tag{5}
$$
Summing all phases restricts to $\ell\mid n$. Use $a_{\ell m}=a_\ell a_m-\Delta_\ell a_{m/\ell}$, with noninteger index giving zero. The omitted lift is the $\bar\ell u$ term at level q. Scaling and meromorphic continuation prove (5). On $\chi$ the multiplier is $a_\ell\ell^s-\Delta_\ell\chi(\ell)-\ell^{2s-1}\overline{\chi(\ell)}$. At $1/2<\Re s<1$ and trace zero it has modulus at least $\ell^{2\Re s-1}-1$. For nonzero trace it is also a unit of the local holomorphic ring at each fixed such s for all sufficiently large helpers, by the finite trace alphabet and $\Re s>2\Re s-1$. Thus every pole depth of a nonprincipal character germ survives the corresponding norm under these hypotheses.

On the lift fibre let $\sigma$ generate the CRT kernel $C_{\ell-1}$ acting on arguments, $D_\ell=\sum_{j=1}^{\ell-2}j\sigma^j$. Direct subtraction gives $(\sigma-1)D_\ell=(\ell-1)I-\sum\sigma^j$, with the last sum over the whole kernel. Applied to the analytic row, the norm term is the pullback of (5). This supplies the derivative relation on the actual twists, including every higher principal part. At a specified Laurent index one must multiply the germs first. In particular invertibility at the leading pole does not imply invariance of an arbitrary lower Laurent coefficient. The norm preserves the indicated support on full polar germs and does not give the coset saving on its own.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [local checks](scripts/rank_r8.py) use $q=83$ and $(\ell,a_\ell)=(3,-1),(13,1),(17,0),(23,0)$ from the authenticated chart. At each helper they check 2,952 coefficient and phase cases, including the excluded lift, the cyclic kernel and all exponents zero through eight. Omitting the determinant summand changes 1,640, 1,640, 1,312 and 1,312 of those cases respectively.

### 1.5 Split primes remove the denominator-two exception and isolate B-type frequencies

**PROVED-FULL [implication | unchecked | class].** This strengthens §1.3 following [Fable §4.1 and §4.3](../../wave-20/fable52_breakthrough_blueprint_v2_review.md#L88-L99). The finite-dimensional closing argument works on the **whole open interval $1/2<\beta<1$**. One can use only completely split primes in the closing step.

Suppose exact reciprocity at $\rho$ and a common finite-dimensional $K=\mathbb Q(\mu_\infty)$ space containing every $B_q^t$ value on positive-relative-size blocks along a subsequence as in §1.3. Pass to simultaneous limits of counts of those q in every fixed unit cell normalized by $X/\log X$. A positive cell modulo m of limiting mass b can miss a unit subclass modulo p for only a set of $p\nmid mN$ with convergent reciprocal sum. Indeed by CRT and the prime number theorem for fixed progressions, for any finite collection of such primes,
$$
 b\le\varphi(m)^{-1}\prod_p(1-1/(p-1)).
$$
Inductively choose primes completely split in the representation and twist fields, avoiding the exceptional sets for all current cells. Their positive Chebotarev density supplies divergence. Thus for every squarefree product v of selected primes, every unit class is represented by arbitrarily large q, and by reciprocity every $A_v$ value lies in the same space.

Divide the means by the nonzero leading coefficient of the seed pole. CRT and the Euler recurrence give every squarefree product of
$$
 z_p=\frac{2p^\rho-1-p^{2\rho-1}}{p-1} .
$$
For clarity the averaging on additive phases gives weight one on multiples of p and $-1/(p-1)$ otherwise. Dividing the weighted local series by the unweighted one and applying $p^{2s-1}$ gives the displayed multiplier at $\rho$. Take the K-span E of these products, including 1. A finite basis uses only finitely many primes. Multiplication by each later $z_p$ therefore preserves E. The scalars preserving E form a finite extension of K by evaluation at 1 and injectivity of nonzero multiplication. So all later $z_p$ belong to $KF$ for one finite Galois number field F.

Now $p^\rho$ is algebraic by the quadratic equation
$$
 2pX-X^2-p=p(p-1)z_p .
$$
Three distinct such primes and the six exponentials theorem on $1,\rho$ and their three logarithms force $\rho=m/n$ rational in lowest terms. Every conjugate of $p^\rho$ has modulus $p^\beta<p$. The other root $2p-p^\rho$ has modulus greater than p. Hence $p^\rho$ itself belongs to $KF$. This small-root argument is where a completely split probe improves on the trace-zero probe.

For $p\nmid n$ unramified in F, Bézout puts $p^{1/n}$ in $KF$. Inertia at p is central in $KF/\mathbb Q$, since the restriction to F is trivial and the other coordinate is abelian. In the splitting field of $X^n-p$ inertia contains the full cyclic radical group by Eisenstein over the unramified cyclotomic base. Inertia surjects onto inertia in this quotient. Complex conjugation inverts a generator, forcing $n\le2$. No such rational lies strictly between $1/2$ and 1. In particular at $\rho=3/4$ the square of a generator fixes the trace-zero expression but changes the split numerator, after multiplication by p, by $4p(p^{1/4})^3$ up to sign. The argument uses a finite-dimensional cyclotomic space. It does not require a bounded alphabet.

**H-type sieve [theorem | unchecked | class].** A nonconstant frequency of the charts in §1.3 requires a twisted pole. Call it H-type when the corresponding six vanishes there and B-type otherwise, with a choice of witnessing base twist if necessary. For each fixed base and $1/2<\beta<1$ the total H-type count over $q\asymp X$ is
$$
 \ll X^{\max(1/2+3d,6d)+o(1)} . \tag{6}
$$
Here are the details extending the [degree-six argument](../../wave-20/astra63_w20_r5_twist_below_13_15_and_grid_diagonal_41959.md#L23-L41) throughout this range. The monomial six stays entire under the twists, since a trivial inducing line would give a linear constituent in the original induction. At a new prime the conductor gains $q^6$, with finitely many fixed archimedean and bad local choices. Split the smoothed functional equation at $\sqrt{C}q^3$ using $e^{z^2}/z$ as in the [Mellin split](../../wave-20/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L43-L58). The first weight is flat at zero, both are rapidly decreasing at infinity and have bounded dyadic variation by contour shift. Use a reciprocal Dirichlet polynomial through $X^\lambda$, $\lambda>0$ arbitrarily small, before powering. Both coefficient sequences have divisor bounds from the unitary local factors.

The first sharp part through $X^{3-\lambda}$ times this polynomial is one plus blocks at lengths $X^t$ between $X^\lambda$ and $X^3$ with coefficients $\ll n^{-\beta+o(1)}$ independent of q. Use $k=\lceil3/(2t)\rceil$, so $3/2\le kt\le3$. Above threshold $(\log X)^{-2}$ the primitive character large sieve on the kth power costs at most $X^{\max(2-(1-2d)kt,2dkt)+o(1)}$. In the transition use maximal partial sums and the trivial reciprocal bound $X^{\lambda d+o(1)}$. In the reflected blocks of length $L\le X^{3+\lambda}$ the cost is
$$
 X^{6-12\beta+2\lambda d+o(1)}(X^2+L)L^{2\beta-1}
 \ll X^{6d+2\lambda+o(1)} .
$$
The transition likewise costs at most $X^{6d+O(\lambda)+o(1)}$. Maximal sums cost logarithms by binary splitting. The discarded tails are negligible to any fixed power. Outside the exceptions the product is one plus $o(1)$ and cannot vanish. Sending $\lambda$ down to zero gives (6). No count of B-type frequencies enters this proof.

**B-type alternative [implication | unchecked | class].** Choose any available $a>2/3$ as in §1.3 and
$$
 \beta>(5-a)/6,\qquad
 0<\epsilon<1+a-\max(6d,1/2+3d).
$$
For failure of (4), the concentrated-coset conclusion of §1.3 holds with these margins, by the split-prime closure above. The fixed-angle bracket used there applies in this range by [the angular estimate](../../wave-20/astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115), which only needs the positive mass saving and $\beta$ above its arbitrarily small remainder exponent. Off the six divisor the spin orders at such a pole satisfy
$$
 n_a=-k,\quad n_6=0,\quad n_4=g\ge k,\quad n_b\ge k .
$$
In particular the common zeros of the four and the partner are forced on $\gg r X^{-\epsilon}$ twists **inside one coset** on each of $\gg X/\log X$ primes along infinitely many blocks. The same twists have a virtual pole in $H^2/G$. The raw pair product loses the pole and the squared difference in (1) has order $-2k$. This last order statement applies to the commonly twisted functions even though the two coefficient embeddings after twisting need not be real.

Consequently a $6d$-scale B-type count (with the same short-block term as (6)) for every fixed base would imply (4) at $\beta>.720495850976057$ using the published components. A power saving from r on the **maximum coset count** on the retained rows suffices as well, even if the total B count is larger. In particular the conclusion is conditional at $.7205$. The corresponding R9 preprint endpoint is $.720130192221678\ldots$. The new input required beyond the $4/5$ retained-data model is a constraint on actual nonprincipal support unavailable from the degree-ten count and means. Neither the six estimate nor the norm equation proves this B bound.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Split probes](scripts/split_r8.py) · [receipts](split_r8.json). The first eight trace-two primes in the oriented table start at 1381. Each fourth-root check reduces the two numerators modulo $x^4-p$. The checker tests the cyclic commutator for denominators 3 through 40 and all reduced exponents in the open interval, and 91 B-order vectors with $1\le k\le\min(g,n_b)\le\max(g,n_b)\le6$. At $(\beta,a,\epsilon,x)=(.7205,.67701,1/200000,1-1/400000)$ the six-count margin after the coset loss is $1/200000$ and the sample-size margin is $1/400000$.

### 1.6 Exact classification of the paired starts

**PROVED-FULL [equivalence | unchecked | class].** For an odd prime p and orientation $j=0,1$ (plus, minus) use the marked polynomial origins of [R7 §1.4](ROUND7_REPORT.md#L140-L219). Explicitly $t=p^4$, $C=t-1$, $F=(2t-1,t-2)_j$, $A=-F^4$, $B=(-16tC,16t^2C)_j$, $G=|A+8B|$, $D=(1-4tC,t^2+4C)_j$ and $T_k=A+kB$. These letters now denote integers. Use $R(x)=|x|/\operatorname{rad}(|x|)$ and
$$
 J_8=R(CF),\quad J=R(CFGD),\quad r=R(T_2),\quad s=R(T_{-4}) .
$$
The two endpoint repeats are odd and coprime by the differences of the pencil factors, since 2 and 3 divide B. Use $y_k=p\xi_k/(Jr_k)$ with $(r_2,r_{-4})=(r,s)$, and $\xi_k$ the unrounded Brox coordinates. Put
$$
 u=Jy_2/p,\quad d=J(y_{-4}-2y_2)/p,\quad
 n=\lfloor u+1/2\rfloor,\quad e=u-n .
$$
Then the exact locus of zero determinant is
$$
 \boxed{\mathfrak h=0\quad\Longleftrightarrow\quad
 -1/(2r)\le e<1/(2r),\qquad -1/(2s)\le2e+d<1/(2s).} \tag{7}
$$
Indeed $m_2=\lfloor ru+1/2\rfloor,\ m_{-4}=\lfloor s(2u+d)+1/2\rfloor$. The kernel of $(m_2,m_{-4})\mapsto r m_{-4}-2s m_2$ is generated integrally by $(r,2s)$. The first rounding interval forces its multiplier to equal n. Conversely the two strips force exactly that multiple. All endpoints here use the specified tie rule. The allowed phase is the intersection of $[-1/(2r),1/(2r))$ with $[-d/2-1/(4s),-d/2+1/(4s))$. It is empty precisely for $|d|\ge1/r+1/(2s)$. For $r=s=1$ and small d, the second strip alone decides. This explains alignment even with large translations, without dividing a bounded rounding error by a small curvature.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Independent strip calculation](scripts/strips_r8.py) · [90 starts](strips_r8.json). The input repeats and comparison values are from the frozen [R7 grids](brox_r7.json). Recompute the two translations on each start using just rational functions and logarithms with outward balls. For sorted nodes $a<b<c$ use $H=c-a,\lambda=(b-a)/H$. As in R7 the coordinate is $(Hf(\lambda)+a-u_k)/(4N_k)$ with polynomial origin $u_k$ and $f(t)=1-E(t)/K(t)+\pi/(4K(t)K(1-t))$ in parameter notation. The [polynomial formulas](scripts/grid_r6.py#L9-L19) fix all signs.

Take $t=\min(\lambda,1-\lambda)$ and use $f(1-t)=1-f(t)$ by Legendre's relation. In the usual hypergeometric expansions set $L=\log(16/t),a_i=\binom{2i}{i}^2/16^i$. For $2K(t)/\pi,2E(t)/\pi,2K(1-t)$ sum respectively the terms
$$
 a_i t^i,\quad a_i t^i/(1-2i),\quad
 a_i t^i\{L-4(H_{2i}-H_i)\},
$$
where $H_i$ here is the harmonic number. These follow by the binomial integral and the zero-balanced Gauss continuation at 1. Through i the tails lie in $[0,b],[-b,0],[0,Lb]$, $b=t^{i+1}/(1-t)$, since $a_i\le1$ and $0\le H_{2i}-H_i\le\log 2$. For the normalized sums $K_0,E_0,T_0$ use $1-E_0/K_0+1/(K_0T_0)$ with these enclosures. Every translation is certified with $i=0$ except both minus-3 coordinates and the second coordinates of minus 5 and 7, which require $i=1$ by this test.

|orientation|both strips pass|first alone fails|second alone fails|both fail|
|---|---:|---:|---:|---:|
|plus|36|0|8|1|
|minus|30|1|14|0|

In particular the only simultaneous failure is plus 157 and the isolated first failure is minus 23. A large r by itself does not predict failure. At plus 163, $r=23,s=1$, the observed pair $(-46,-4)$ is exactly $-2(23,2)$.

**The logarithm and its denominator [theorem | unchecked | class].** Set $L=\log p$, $c_0=2^{-j-1}$. Substituting the [two R7 expansions](ROUND7_REPORT.md#L189-L211) and inverting terms of size $\asymp L^{-1}$ gives
$$
 c_0\left(\frac1{y_2+3/2}-\frac2{y_{-4}+3}\right)
 =\log(27/16)+O(p^{-4}L^2).
$$
For the rounded grids $\widehat y_k=p m_k/(Jr_k)$ put $B_0=2pm_2+3Jr$, $C_0=pm_{-4}+3Js$. The same expression on the rounded arguments is exactly
$$
 \frac{Jp\mathfrak h}{2^j B_0 C_0},\qquad
 \operatorname{den}=\frac{2^j|B_0 C_0|}{\gcd(2^j|B_0 C_0|,J|\mathfrak h|)}\quad(p>3). \tag{8}
$$
Indeed $rC_0-sB_0=p\mathfrak h$. The two denominators are p-units, so their gcd divides $\mathfrak h$ and the reduced numerator retains p whenever nonzero. Plus 3 has a singular rounded reciprocal and is omitted from (8). At minus 23 the reduced value is $4002/263$.

Write $Y=J\min(r,s)/p$. When $Y/L\to\infty$, inversion on the perturbed intervals gives error $O(L^2(p^{-4}+1/Y))$ relative to the fixed logarithm, in absolute value. If $Y/L^2\to\infty$ the rational tends to that positive constant and its denominator is $\gg p$. On the aligned nonsingular rows the rounded expression is exactly zero. Thus the logarithmic approximation is strongest in a large-repeat regime, and even there a moving denominator is compulsory.

### 1.7 A joint moving-parameter reduction and single-square ranges

**PROVED-FULL [theorem | unchecked | class].** Here X is the argument scale. Fix $0<\delta\le1/3$, $Z=X^{1-\delta}$. For any fixed nonconstant separable integer polynomial P, on $X\le n<2X$ excluding polynomial zeros,
$$
 R_{\le Z}(P(n))<X^\delta
 \quad\text{outside } O_{P,\delta,\epsilon}(X^{1-\delta+\epsilon})
 \text{ integers, for every }\epsilon>0 . \tag{9}
$$
Subscripts restrict the primes in a product. This sharpens the cutoff and repeat threshold in [R6 §1.7](ROUND6_REPORT.md#L177-L195) simultaneously. The count applies before restricting to prime arguments.

To prove it, the number of roots modulo $l^k$ is $O_P(1)$ uniformly. At bad primes a fixed Bézout relation for $P,P'$ bounds the valuation of the derivative at sufficiently deep roots by a fixed h. Group such roots modulo $l^{h+1}$. Within a group the divided difference has the valuation of the derivative, so roots agree modulo $l^{k-h}$. This gives a uniform bound there too. Primes $X^\delta<l\le Z$ giving a square cost $\ll X^{1-\delta}+Z$ by counting residue classes. If the remaining repeat reaches $X^\delta$, multiply its prime factors with multiplicity up to the first crossing. The result satisfies
$$
 X^\delta\le d\le X^{2\delta},\qquad d\operatorname{rad}(d)\mid P(n).
$$
The sum of the endpoint errors is $X^{2\delta+o(1)}$. For the main terms use $\sum_{d\ge1}C^{\omega(d)}d^{-\eta}/\operatorname{rad}(d)<\infty$ for every fixed $C,\eta>0$ by the Euler product. This costs $O(X^{1-\delta+\delta\eta})$. This proves (9).

Apply (9) simultaneously to $P_j=CFDG T_2T_{-4}$ for both orientations (drop the absolute sign) and to $P_*=n^{32}-256$. The [degree and gcd checks](strips_r8.json) give degrees and squarefree degrees $64,64,32$ respectively. In the two marked problems all C repeats can be included at the same exceptional cost. A prime above Z with square in C must divide $p^2+1$ twice, by the factorization and size of $p\pm1$. Then $p^2+1=s l^2$ with $s\ll X^{2\delta}$. The next spacing argument bounds the number per s.

In general, for positive pairs $x_i^2+B=s y_i^2$, fixed $B>0$, $x_2>x_1>0$, put $t=x_2/x_1$. Then
$$
 0<x_2 y_1-x_1 y_2
 =\frac{B(x_2^2-x_1^2)}{s(x_2y_1+x_1y_2)}
 \le\frac B{2\sqrt s}(t-t^{-1}). \tag{10}
$$
The left side is an integer. Hence there are $O_B(1)$ solutions for each s in any fixed-ratio interval of x. This works also for square s. For C use $B=1$, so the additional cost is $O(X^{2\delta})$.

By [R7 (4)](ROUND7_REPORT.md#L161-L187) the adaptive stable price is $p^{o(1)}\max(1,J_8^3J\min(r,s)/p^4)$, where the endpoint letters again mean the repeats in §1.6. Define
$$
 W= R_{> Z}(F)^4 R_{> Z}(D)R_{> Z}(G)
       \min_{k=2,-4}R_{> Z}(T_k).
$$
Off the counted set
$$
 W\le J_8^3J\min(r,s)\le X^{4\delta}W . \tag{11}
$$
Indeed each choice of endpoint pays at most the fourth power of the full moderate repeat including C. To include C in this bound discard the cases with a large square in C entirely. This argument does not minimize the two prime ranges independently. Also if there is no large square on the pencil, $Jr,Js<X^\delta$, so both cubic translations are zero for all sufficiently large X by boundedness of the $y_k$.

**Localization at $\delta=1/32$.** Outside $O_\epsilon(X^{31/32+\epsilon})$ arguments, any $J_8^3J\min(r,s)\ge X^{69/16-\eta}$, $0\le\eta<1/8$, requires $W\ge X^{67/16-\eta}$. If there is just one large repeated prime across the six factors and its valuation is two, the following are necessary.

* On F one must have $X^{67/64-\eta/4}\le l\ll X^{97/64}$. Indeed $F=p^4-2$ on minus and $2F=(2p^2)^2-2$ on plus. For an upper tail $l>X^{97/64}$, write $x^2-2=s l^2$ with $s\ll X^{31/32}$. The analogue of (10) for negative B takes absolute values and uses $y_i\ge x_i/(2\sqrt s)$ once $x_i$ is large. The number per s remains bounded.
* On D this is impossible off another set of the same size. The representations $-D=(2t-1)^2-2$ on plus and $D=(t+2)^2-8$ on minus give $l\ll X^{225/64}$ by the same argument. This is below the required $X^{67/16-\eta}$.
* On G the lower bound is $X^{67/16-\eta}$. On plus the identity $G=(4t(t-1)+17)^2-288$ gives $l\ll X^{481/64}$ after the same deletion. No such upper cutoff is used for the reciprocal minus pencil.
* A single endpoint hit drops out of the minimum. Higher valuations and several large hits remain covered by (11), without the single-hit simplification.

This is a moving-parameter exceptional-set theorem. It does not bound every prime start. The weight four on F and the separate weight one on G are retained.

### 1.8 Exceptional sets for moving-base square lifts

**PROVED-FULL [theorem | unchecked | class].** Return to odd arguments $r\ge3$, $X\le r<2X$, $c=r^{16}+16$. An odd short lift is a prime $l>r$ with $l^2\mid c$. Equivalently $r^4/2$ has order eight modulo l and $4q_l(r)=q_l(2)\bmod l$, $q_l(u)=(u^{l-1}-1)/l\bmod l$, by [R7 (8)](ROUND7_REPORT.md#L225-L266). These are specialization conditions. They do not use forced factors of a polynomial source of any dimension, in accord with the [gradient obstruction](../../wave-20/fable52_breakthrough_blueprint_v2_review.md#L71-L74).

For $T\ge2$ the number of pairs $(r,y)$ in the block with **any** positive square divisor $y^2\mid c$ and $c/y^2\le T$ is
$$
 \boxed{\ \ll T/(\log(2T))^{15/16}.\ } \tag{12}
$$
The implicit constant is independent of the argument block. In particular the number of arguments with a short lift $l\ge X^{15/2}/(\log X)^\kappa$ is $O_\kappa(X/(\log X)^{15/16-2\kappa})$ for $0\le\kappa<15/32$. The same estimate holds when a product of square roots crosses the cutoff and its square divides c. A fixed power increase to $X^{15/2+\epsilon}$, $0<\epsilon<1/2$, gives $O_\epsilon(X^{1-2\epsilon}/(\log X)^{15/16})$.

**Spacing.** Fix $s=c/y^2$. Every prime dividing s is at least 17 by the order condition, which applies also at first powers. Also $s\ne1$ by consecutive squares, and $s\equiv1\bmod16$ since every such prime is one modulo 16. Thus $y\equiv\pm1\bmod8$. Use (10) for $x=r^8,B=16$. In each fixed sign class the determinant is a positive multiple of eight since $x\equiv1\bmod16$. Consequently $t-t^{-1}\ge\sqrt{s}\ge\sqrt{17}>4-1/4$. Consecutive x's differ by a factor greater than four in an interval of ratio $2^8$. There are at most four per sign, hence eight per s. Even disregarding the signs the determinant is even and below $2048/\sqrt s$, giving uniqueness for $s\ge2^{20}$.

**Admissible cofactors.** The field $K=\mathbb Q(\alpha)$ with $\alpha^{16}=-16$ is the splitting field of degree 16. The binomial irreducibility criterion applies since $-16$ is neither a square nor $-4$ times a rational fourth power. Alternatively irreducibility is checked over $\mathbb Q$ in the [norm-field calculation](scripts/density_r8.py). Put $\xi=\alpha^4/2$. Then $\xi$ is a primitive eighth root, $(\xi-\xi^3)^2=2$, and $\alpha^2/(\xi-\xi^3)$ is a primitive sixteenth root. All odd prime divisors of c split completely, since a root gives a degree-one place away from the discriminant $2^{124}$ and K is Galois. They are one modulo 16.

Let $\mathcal S$ be the multiplicative semigroup of integers supported on completely split odd primes. For $\sigma=1+1/\log T$, $T\ge3$, the simple pole of the Dedekind zeta function gives
$$
 16\sum_{l\ \mathrm{split}}l^{-\sigma}\le\log\zeta_K(\sigma)
 \le \log\log T+O(1).
$$
Replacing $l^{-\sigma}$ by $1/l$ through T costs $O(1)$ by $\sum_{l\le T}(\log l)/l\ll\log T$. The truncated Euler product gives $\sum_{s\in\mathcal S,s\le T}1/s\ll(\log T)^{1/16}$. Summing $\log s$ by prime powers and applying Chebyshev bounds gives
$$
 \sum_{\substack{s\in\mathcal S\\s\le T}}\log s
 \le\sum_{\substack{b\in\mathcal S\\b\le T}}\sum_{l^k\le T/b}\log l
 \ll T(\log T)^{1/16}.
$$
Split off $s\le\sqrt T$ and divide by $\tfrac12\log T$ on the rest. The resulting count times eight proves (12). No effective Chebotarev error is needed.

**Two other measures of rarity [theorem | unchecked | class].**

* For $r<l\le X(\log X)^\kappa$, $0\le\kappa<1$, there are $O_\kappa(X/(\log X)^{1-\kappa})$ pairs by the [four odd arguments per prime](ROUND7_REPORT.md#L255-L264) and the prime number theorem.
* Counting instead by prime modulus, the number of pairs with $l\le Y$ and $l>c^{(1+\eta)/16}$ for fixed $\eta>0$ is at most $7Y^{1/(1+\eta)}$. Indeed $r<Y^{1/(1+\eta)}$ and eight distinct squares of primes above r exceed c. With prime arguments the bound improves by a logarithm. At the $9/128$ price for a single square, the exponent here is $8/9$. This statement counts moduli, and gives no density bound for middle-range lifts among the arguments.

For the full cost $L_c\min(U_+,U_-)$ of [R7 (8)](ROUND7_REPORT.md#L225-L254), all local exponents are at most the multiplicity minus one. By (9) on $P_*$ the moderate part of each branch is below $X^\delta$ off the counted set. A total above $c^{9/128}$ there requires both remaining branch products to exceed $X^{9/8-\delta}$. This preserves the common choice of endpoint and does not drop the middle range.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Segmented sieve](scripts/lifts_r8.cc) · [resumable driver](scripts/segments_r8.py) · [42 segments](segments_r8.json) · [cofactor controls](density_r8.json). Through $4\,200\,000\,000$ there are 24,873,591 primes congruent to one modulo 16, of which 12,435,525 have roots. All positive $r<l$ giving a square are
$$
 (l,r)=(17,14),\quad(1873,1770),\quad(463297,67121).
$$
The last remains the unique odd argument by modulus in this range. The first segment reproduces R7. The [old factor certificate](mobile_r7.json) and the new modular tests give $463297^{128}>(67121^{16}+16)^9$. No new asymptotic lower exponent follows.

In each interval sieve only $16j+1$, marking every odd factor through the square root starting at its square or later. Test $(-16)^{(l-1)/16}=1$. For $l-1=mk$ with m the full two-part, a nonresidue to the kth power gives a generator g of order m. Choose $16d\equiv1\bmod k$ and start $a=(-16)^d$. The quotient $a^{16}/(-16)$ has order dividing $m/16$. At each halving test the top bit by raising the quotient to half its current order bound. If needed multiply a by g to flip this bit, square g and halve the bound. The resulting a is a root and g has order 16. Enumerate all 16 translates. For each, four repeated squarings use digits $(u,w)$ of $u+lw$ via $(u^2\bmod l,\lfloor u^2/l\rfloor+2uw\bmod l)$, reducing the product $uw$ before doubling. The largest raw product is below $2^{64}$. The low digit is $l-16$ and one carry resolves the upper digit. The [independent small-prime check](scripts/density_r8.py) uses $\gcd(x^{16}+16,x^l-x)$ through 25,000 and finds 165 split primes.

### 1.9 Verification boundary

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Verifier](scripts/verify_r8.py) · [Replay](replay_r8.txt). In a writable scratch copy of this lab use Python 3.12 with python-flint 0.9.0, SymPy, the earlier lab scripts, the R7 grids, the authenticated R4 prime chart and a Linux C++17 compiler. Run `python3 -B -O -u scripts/verify_r8.py --selftest`. The prime segments are keyed by native source digest. Add `--fresh-segments` to regenerate all 42. The full native scan was repeated before the integrated run, which reused those segment files. The other five receipts were regenerated in the final run.

|receipt|distinct rejected|direct invariant|recomputed value|
|---|---:|---:|---:|
|prime intervals|91|91|0|
|period strips|220|220|0|
|rank and norm|51|51|0|
|products|121|72|49|
|density|35|35|0|
|split probes|86|86|0|
|total|604|555|49|

All 604 distinct edits were rejected. They include altered prime counts, strip endpoints, divisibility and sign changes, altered support ranks, missing Euler terms, central degrees and pole orders, joint optima, one-unit outward endpoints, cofactor changes and inertia checks. The replay checks finite arithmetic and receipt sensitivity. The complex analysis, sieve asymptotics, Galois descent and imported modular and spectral theorems require mathematical review.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **Individual channels.** To conclude regularity in (2), prove the liminf bound for the actual series. For just the centre, infinitely many nonnegative $T_n$ suffice. The positive prefix is too short to supply either fact.
* **Prime descent.** To obtain (4) at $.7205$ it suffices to save a fixed power relative to r in the B-type count per cofactor character on the required positive proportion of rows. The exponent six in (6) controls H only. The preprint figures additionally depend on the quoted quadratures.
* **Stable selectors.** A strict exponent below $5/16$ requires $J_8^3J\min(r,s)\le p^{69/16-\eta}$ eventually for some $\eta>0$. Bound W with the margin in (11) and handle the deleted arguments separately. A density-one result alone would still leave exceptional prime starts.
* **Square divisors.** The uniform moving loss remains open, even for individual squares of size between the logarithmic lower range and the cofactor cutoff. A modulus density estimate and a dyadic argument density estimate have different denominators.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** A B-type coset with nearly r twists gives a large family of poles of the anti-invariant difference. Transform the leading polar coefficients along that order-r group while retaining the companion double zeros. A proof would need cancellation for these actual coefficients, beyond the support count. The exact norm (5) can test consistency under a second prime.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new refutation of a standing claim. The R9 compensated spectra remain admissible under the bare induced product inequalities. The earlier product alone is silent on B-type poles, in agreement with Fable §4.4. The fitted difference exposes those poles if present. The logarithmic main term need not approximate the rounded expression on aligned rows. No new forced-contact family is proposed.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a statistic uses only $ab$, test it on $(1/z,z)$ before inferring individual regularity. If a mask has a freely complex parameter, reprove the transverse estimate.
* If a rank argument counts only the total support, test a single concentrated cofactor character first. If the proposed alphabet uses cyclotomic combinations, stop before invoking integer multiplicities.
* If a library system is a left multiple of the original block, do not count its equations again. No (IV) stack enters the replay.
* If a repeat proof uses a generic multivariate polynomial source, apply the gradient bound before claiming contact above $1/16$. If counting only by modulus, retain the intermediate argument ranges as open.

**Next attack.** Bound the largest B-type coset by using the double zero of the companion twelve on exactly the same twists, with the split-prime closing step fixed.

For the two document seals replace the report and inbox digest strings in the record below by 64 zeros before hashing each full UTF-8 document. The verifier digest and handback digests are literal.

```yaml
completion_record:
  proved: "[equivalence | unchecked | instance] At 41959 a shared 36-coefficient test detects individual poles in the stated disk. [implication | unchecked | class] Split-prime closure holds for 1/2 < beta < 1 and the H count isolates B-type cosets. [equivalence | unchecked | class] Two strips classify the paired translations. [theorem | unchecked | class] At most eight odd arguments per dyadic block share a fixed square cofactor. [theorem | unchecked | finite_test] One odd short lift through 4200000000."
  open_assumptions: "The actual late signs, the B-type coset bound needed at .7205, the uniform selector price below 5/16 and the middle square range remain open."
  hunches: "Transform the leading polar coefficients on a dense B-type coset while keeping its companion double zeros."
  refuted: "none"
  do_not_redo: "Do not infer regularity from the paired product, a bounded alphabet from cyclotomic interpolation, or argument density from a modulus count."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — compensation detection and a split-prime closing argument reducing the escape question to concentrated B-type twists."
  audit_needed: "Check the transverse mask estimate, divided differences, six sieve, split-prime descent, repeat cutoffs and splitting-semigroup count."
  next_attack: "Bound the largest B-type coset using the double zero of the companion twelve on those same twists."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND8_REPORT.md e3812dad3b4b9f79a3fa958a634d48122b81f4156a49830418babdcfed37c497"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r8.py 360fcb5800ce34d3ca24f53a1f27cb5a458bfc9468938da5d2ae9a568bf9b463"
    inbox: "wiki/inbox/20261212-235805_astra63-phase2-lab_round8_47e9.md eb44092c233328126b699d50256e00c355576c911987ae2a1d10d35e94fda9ad"
```
