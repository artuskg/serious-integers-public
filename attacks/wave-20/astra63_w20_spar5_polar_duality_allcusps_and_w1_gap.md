# Short integral Hecke frames: polar distance, all cusps, bad-prime gluing and sparse support

Wave 20 · Lane 2 · Round 5 · 12 December 2026 · base `6e5f528` · [standalone replay](../checks/astra63_w20_spar5_polar_duality_allcusps_check.py)

**What changes.** An adaptive support of size $\lceil N^{5/4}\rceil$ in the length-$\lceil N^{3/2}\rceil$ window attains the sharp **real** exponent 2, even while retaining the entire Sturm prefix. This resolves the real half of the adaptive sparse proposal, not its integral half or the prescribed-shell variant. At the record curve the *prescribed* upper shell has mass **898447720**: ternary is impossible, height two is not ruled out. Two other distinctions matter:

* The weight-16 failure has a real near-integer obstruction in the **full** polar dual. Nineteen explicit phases already force height at least 271, before integer enumeration. At weight two the pure dilations cover the entire bad-coordinate kernel rationally at all six larger long windows tested, but at 1110 the index is **4**, not one.
* At $\kappa=1/3$ all eight oldform-containing levels admit **integral ternary bases** of the all-cusp polar lattice. The whole-operator version does not: at 66 and 70 its polar minima are $1/2$ and $7/8$. A primitive targeted ternary operator can exist despite this defect.

At 210 two targets have exact primitive and separating height 2 as operators, versus 1 as functionals. The analytic result at the original one-cusp long window is a **sharp barrier for a specified set of estimates**, not an improvement of $23/12$. Neither radius nor an adaptive real optimum supplies an unconditional degree bound.

## 1. Which lattice, which polar?

Let $C$ be a rational rank-$g$ full coefficient matrix with $M>g$, $U=\operatorname{row}_{\mathbb R} C$, $V=U^\perp$, $r=M-g$, $L=V\cap\mathbb Z^M$, and $K=V\cap[-1,1]^M$. Use $\mu=\mu_K(L)$ **inside $V$**, not in the ambient space. For a target row $a$, let $C_-$ span the complementary forms, $D=\operatorname{dist}_1(a,\operatorname{row}C_-)$, and $r_M>0$ generate the responses of integral $C_-$-relations. Write $h=r_M/D$, $t$ for the minimum height of a separator and $\kappa_1$ for that of a lift of $r_M$. The cusp-width parameter $\kappa$ is unrelated to $\kappa_1$.

### 1.1 Exact duality and phase bounds

Primitivity of $L$ extends every integral functional on it to $\mathbb Z^M$. The dual is $P_V\mathbb Z^M$; the kernel of this projection is $U\cap\mathbb Z^M$. By Hahn–Banach the dual norm of the box **section** is the quotient norm, so
$$
 \lambda=\min_{z\in\mathbb Z^M\setminus U}\min_{v\in U}\|z-v\|_1,
 \qquad \lambda_2\le\lambda\le\sqrt M\lambda_2,\qquad \lambda\le1. \tag{1}
$$
Here $\lambda_2$ is the Euclidean **first** minimum of $L^*$. The last inequality uses a coordinate outside $U$. The ambient $\ell_1$ norm of the orthogonal representative is only an upper bound. For a saturated column basis $B$ of $L$ a dual representative $y$ needs exactly $0\ne B^t y\in\mathbb Z^r$; it then lies in $\mathbb Z^M+U$. Equivalently $\lambda=\min_{0\ne k\in\mathbb Z^r}\min_{B^ty=k}\|y\|_1$. No discriminant or choice of rational eigenbasis enters (1).

For **every** such $y$ and real $x\in V$, the error to $L$ is at least $\|y^t x\|_{\mathbb R/\mathbb Z}/\|y\|_1$. Taking a half-layer gives $\mu\ge1/(2\lambda)$. If $u_0$ is one integral primitive lift, the entire $j$-th fiber is $ju_0+L$. Thus for its minimum height $k(j)$,
$$
 \max\left\{|j|h,\sup_y\frac{\|j y^t u_0\|_{\mathbb R/\mathbb Z}}{\|y\|_1}\right\}
 \le k(j)\le |j|h+\mu . \tag{2}
$$
The upper bound follows by rounding the difference between $ju_0$ and the real LP optimum in $V$. In particular
$$
 \lceil h\rceil\le t\le\kappa_1,\qquad
 0\le\kappa_1-\lceil h\rceil\le \lfloor h+\mu\rfloor-\lceil h\rceil.
$$
One can subtract $\lceil h\rceil$ from the rounded lower bound in (2) with $j=1$. There is **no** positive lower loss from small $\lambda$ alone: use a direct sum with full rows $e_1,(0,1,H)$ and target $e_1$; its $h=\kappa_1=1$ whereas $\lambda=1/H$. The response direction of the deleted dual restricts to zero here, as in [round 4, (9)–(10)](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L218-L251).

### 1.2 Explicit general and frame bounds

For the symmetric flatness constant $\mathrm{Flt}_{\rm sym}(r)$ defined by supremal lattice width of centrally symmetric lattice-free bodies, and the Euclidean Banaszczyk bound, respectively,
$$
 \frac1{2\lambda}\le\mu\le
 \min\left(\frac{\mathrm{Flt}_{\rm sym}(r)}{2\lambda},\frac{r}{2\lambda_2},
 \frac{\sqrt{r\log(4M)/\pi}}{\lambda_2}\right). \tag{3}
$$
The first upper bound applies the Kannan–Lovász width formulation to a translate of $sK$ with no lattice point for each $s<\mu$; its minimum lattice width is exactly $2s\lambda$. The classical symmetric Banaszczyk transference theorem gives $\mathrm{Flt}_{\rm sym}(r)=O(r\log(2r))$; no numerical constant from that asymptotic is used. In the Euclidean or Gaussian terms replacing $1/\lambda_2$ by $\sqrt M/\lambda$ is valid; replacing it by $1/\lambda$ is not.

Here is a proof with explicit constants for the last term. Put $s=\sqrt r/\lambda_2$. By disjoint-ball packing, nonzero dual points in the shell $[j,j+1)$ in units of $\lambda_2$ number at most $(2j+3)^r$. Thus the nonconstant dual Gaussian mass is at most $\sum_{j\ge1}((2j+3)e^{-\pi j^2})^r<1/4$ (the first term is $<0.217$, and the remaining geometric tail is $<0.001$). Poisson summation bounds the Gaussian mass of *every* primal translate between $3/4$ and $5/4$ times $s^r/\det L$. On a fixed translate, exponential tilting by a coordinate and completing the square therefore gives two-sided coordinate tails at most $(10/3)e^{-\pi b^2/s^2}$ at distance $b$; the restricted coordinate has Euclidean norm at most one. A union bound proves (3). This is not a dimension-free polar transference theorem.

For any integer $M\times r$ frame $B$ of independent relations (no saturation needed for these bounds), put $H=\max|B_{ij}|$. Then
$$
 \lambda\ge H^{-1},\qquad
 \mu\le \min\left\{\tfrac12\max_i\|B_{i,*}\|_1,
 \sqrt{\tfrac12\log(2M)}\max_i\|B_{i,*}\|_2,
 \operatorname{herdisc}_{\pm}(B)\right\}. \tag{4}
$$
A nonzero functional pairs integrally and nontrivially with some column. The first two rounding bounds use nearest or independent unbiased rounding of frame coordinates and Hoeffding (take a limit at equality). For the last, round dyadic fractions one bit at a time by a sign coloring of the odd columns; the costs sum to less than the hereditary sign discrepancy. Approximate general fractions by dyadics. The rectangular Spencer bound consequently gives $O(H\sqrt{r\log(2M/r)})$, not $O(H\sqrt g)$ for an arbitrary frame. Conversely bounded-height generation alone need not give a small radius: in $\mathbb R^{2r}$ stack $I_r$ over a Hadamard matrix of order $r$. The resulting graph lattice is saturated and $\lambda=1$; rounding the all-halves parameter costs at least $\sqrt r/2$ by orthogonality. This is a linear-algebra example, not modular data.

### 1.3 A codimension-sensitive extension lemma

This gives a way to avoid paying for all $M-g$ directions when a short reservoir is known. Split $C=[P\ T]$ with $P$ of full row rank on $m$ coordinates and **the same integer column image as $C$**. Let $R$ be any real matrix with $PR=T$, $b=\|R\|_{\max}$, and let $v$ be the largest Euclidean norm of the largest $\min(g,M-m)$ entries in absolute value of a row of $R$. Subscripts on the minima and radii below specify the constraint matrices. Then
$$
 \lambda_C\ge\min\{\lambda_P,1/\max(1,b)\},\qquad
 \mu_C\le\max\{1,\mu_P+v\sqrt{\log(2m)/2}\},\quad v\le b\sqrt g . \tag{5}
$$
If an integer covector is closer than the asserted bound, its prefix lies in the row space of $P$. Extend that prefix by the **same** linear functional on the column space. The resulting tail is integral by image equality; its difference from the proposed integer tail is at most $\max(1,b)$ times the total original $\ell_1$ error, hence zero. This proves the first assertion.

For $(x,y)\in\ker C$, choose a vertex $y'$ of the coordinate floor/ceiling box of $y$ intersected with $Ty'=Ty$. At most $g$ entries are fractional. Independently round them without bias, obtaining $z$ with $\|y-z\|_\infty\le1$ and $\|R(y'-z)\|_\infty\le v\sqrt{\log(2m)/2}$ for some outcome. Then $x+R(y'-z)$ solves $Pu=-Tz$, a fiber with an integral point. Round in that fiber at cost $\mu_P$. This proves (5). The same vertex argument and dyadic coloring replace the additive term by $O(b\sqrt{g\log(2m/g)})$. Simply rounding the tail and calling the remainder a kernel vector would be wrong. For a systematic integral column basis of size $g$ use zero prefix radius and omit the prefix minimum.

**Modular consequence.** At the Sturm index the full column lattice is generated, including bad $U_p$; adjoining more columns costs only a *real* section and codimension in (5). For a polynomial extension of an all-cusp prefix where integral image stability holds, T9 controls the section as well: with $E$ its weighted coefficient map in an orthonormal Petersson basis, $E^*E\ge cI$. For a new column functional $\ell$, $E(E^*E)^{-1}\ell$ has norm at most $\|\ell\|/\sqrt c$; multiply by the prefix row weights to get expansion coefficients. This is not a bound on the prefix integral radius. Deligne and the integral trace basis alone yield only a much weaker global estimate: take the traces of good Hecke translates of primitive packets, and their degeneracies. The good operators span each primitive coefficient field over $\mathbb Q$ by multiplicity one; alternatively use $T_j$ through the primitive Sturm index, which span by the coefficient pairing. The traces $\mathrm{Tr}(a_j a_n)$ are integers, span by nondegeneracy of the trace pairing, and have polynomial size by Deligne for polynomial windows. A nonzero augmented minor therefore gives $\lambda\ge 1/\max|\text{order-}g\text{ minor}|\ge N^{-O(g)}$ for a polynomial one-cusp window. This elementary bound does not exclude tiny distances. T4/T7 constrain a product, not the missing individual minimum. At the first nongap of the prime eta family, (1) actually gives $\lambda=1/\max|b_n|\ll1/\log N$ by [round 4 §5.3](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L254-L265); that window is not W0 or W1.

### 1.4 Measured full dual minima, not deleted minima

Here and below the interval endpoints are certificates, not estimates of the optimizer's accuracy. All finite computations are for trivial character. In weight two [round 1](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L14-L36) supplies independent ternary columns at all **67** positive-genus squarefree levels below 120 at $M_0=\max(2B,4g)$, $B=\lfloor\psi(N)/6\rfloor$, $\psi=\prod_{p\mid N}(p+1)$. Thus $\lambda=1$ exactly, $1/2\le\mu\le\min(r/2,\sqrt{r\log(2M_0)/2})$. Applied to full kernels in higher weights, (1), (4) and explicit dual vectors give:

$N,k,M$ | rank of kernel | $\lambda$ lower | $\lambda$ upper | $\mu$ lower | $\mu$ upper
---|---:|---:|---:|---:|---:
2,16,4 | 1 | 1/5984 | 1/5984 | 2992 | 2992
6,16,32 | 19 | 1/3590 | 0.00095428 | 1792 | 12645
10,10,30 | 19 | 1/74 | 0.07008 | 7 | 262
10,12,36 | 21 | 1/344 | 0.01091 | 45 | 1393
6,16,52 | 39 | 1/282 | 0.03382 | 14 | 1716

For the second line the radius interval is imported from [round 3](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L344-L360); (1) alone gives $>523$ from the displayed dual vector. The checker computes a saturated integral basis $B$, reduces the positive definite rational Gram matrix $(B^t B)^{-1}$, and for each proposed reduced coordinate $k$ solves $B^ty=k$ on a row minor. **All** resulting covectors are checked exactly; the upper endpoint need not be the minimum. Only the first line is a rank-one equality. These are cuspidal Hecke responses, not elliptic degrees in higher weight.

For the second line, target 1 of round 3 has $r_M=15552000000$, $h\approx1.3158$. Even without repeating its enumeration, the 19 phases in (2) give $k(1)>369$, $k(533)>288$, and a minimum lower certificate $>270$ over $1\le j\le823$ (worst at 200); larger multiples already cost more by the real bound. Hence **$t\ge271$ purely from phases and the real LP**. The previous exact $t=1084$ at $j=533$, $1691\le\kappa_1\le1842$ gives the rounded ratio 542. The new replay checks that the two supplied lifts have this exact ratio of responses in the full image and that the primitive one generates its saturated line there. Thus a near-integer cusp vector is a substantial cause, not just dimensional slack in transference. These phases do not recover the entire optimum, and the additive loss of another fiber could be zero.

### 1.5 Larger weight-two one-cusp certificates

Use $M_1=\lceil N^{4/3}\rceil$. The first three numerical columns below are the reservoir length, height and maximum **squared** row norm of an independent integer frame on it. Both windows have $\lambda\in[1/H,1]$, $\mu\ge1/2$; the last columns give upper bounds, not monotonicity. Where §4 gives another long-window bound both are valid.

$N$ | $m$ | $H$ | squared norm | $\mu(M_0)\le$ | $\mu(M_1)\le$
---|---:|---:|---:|---:|---:
210 | 192 | 3 | 183 | 28 | 36
330 | 288 | 4 | 385 | 40 | 51
690 | 576 | 10 | 4148 | 129 | 144
714 | 576 | 6 | 1144 | 68 | 84
1110 | 442 | 24 | 14644 | 247 | 264
1218 | 466 | 23 | 15354 | 253 | 275

The disclosed minus Manin-symbol engine from [round 4](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L307-L365) builds the entire rational row space: impose the two- and three-term relations and conjugation, check genus dimension, find a cyclic vector by exact Sturm rank and expand using all Hecke recurrences. The minus summand has no boundary contribution here (squarefree, rational cusps). A maximal rank modulo $1000000007$ proves rational independence. Column image equality follows from Sturm, with explicit HNF inclusion through $B$ also checked where $m<B$. Indeed on the saturated integral expansion lattice a proper subimage through $B$ would have a nonzero mod-prime annihilator, contrary to Sturm. One may change rational row coordinates freely in this argument.

For (5), let $R_0$ be an integer approximation to $D_0 P^+$, $D_0=2^{33}$, and $E=D_0 I-PR_0$, $e=\|E\|_{\infty\to\infty}<D_0$. The exact choice $R=R_0(PR_0)^{-1}T$ has rank at most $g$. By the geometric series its entrywise error from $R_0T/D_0$ is at most $\|R_0\|_{\infty\to\infty}e\|T\|_{\max}/(D_0(D_0-e))$. Apply this to the largest $g$ entries per row and use $\sqrt{\log(2m)/2}<2$ for $m\le1024$. This certifies each extension without computing a long-window integer null basis or using a floating singular value as proof. No claimed asymptotic follows from these finite upper bounds.

## 2. What the polar algebra actually transports

[T1 and T2](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L23-L36) identify the full lattice with integral principal parts annihilating every holomorphic differential, by the residue exact sequence. This means integer **negative** coefficients admitting a meromorphic solution, not an assertion of good reduction or integrality of every Taylor coefficient. Products mix negative and regular terms. On the other hand $a_n(T_p h)=a_{pn}(h)+p a_{n/p}(h)$ at good $p$ gives the dilation with entries $[p\mid k]u_{k/p}+p u_{pk}$ of height at most $(p+1)H$. At bad $p$, $V_p$ is pure zero insertion. The old pair $b(z),p b(pz)$ has $U_p$ matrix $\left(\begin{smallmatrix}a_p&p\\-1&0\end{smallmatrix}\right)$ and on a primitive bad factor $U_p=\pm1$. Thus it is invertible over $\mathbb Q$, including on all tensor degeneracies. The *entire* kernel supported on multiples of $p$ is isometric to $L(\lfloor M/p\rfloor)$, so has exactly its intrinsic radius. This works also for products of bad primes, with repetition.

**Gluing lemma.** Let $T_I=C_I\mathbb Z^I$ and $L_I$ be the supported integral kernel. Then
$$
 L_{I\cup J}/(L_I+L_J)\simeq (T_I\cap T_J)/T_{I\cap J}. \tag{6}
$$
Split a relation into parts on $I,J$ and take their cancelling image modulo the overlap. Different splits differ by an overlap vector, every common image admits lifts, and an overlap image lets both parts be corrected into relations. This proves the isomorphism over the integers, and over the reals with all groups replaced by their real versions. If all pure bad dilations together span the bad-coordinate kernel over the reals, it has radius at most
$$
 \max_{j\le M}\sum_{p\mid(j,N)}\mu(\lfloor M/p\rfloor), \tag{7}
$$
where the sum is over primes. Decompose over the reals and round separately. This bound **does not need** index one. It replaces a long radius by several shorter ones; iterating it without checking the real span, including the terminal windows, is not valid.

For instance take $6\mid N$, $M\ge6B$. The sets of multiples of 2 and 3 have images $U_2\mathbb T,U_3\mathbb T$ in the full integral Hecke image. Their indices are powers of the respective primes by the determinants above; therefore their sum is the entire image. Their intersection is $U_2U_3\mathbb T$ by the index product and commutation, precisely the overlap image by Sturm. No integral inverse of $U_p$ is assumed. On adjoining another prime $p$, the index in (6) is the index in the column image up to $s=\lfloor M/p\rfloor$ of just those $t\le s$ divisible by a preceding prime: cancel $U_p$. This is one for $s\ge3B$ by the 2,3 sum, otherwise compute by HNF. In particular if $M\ge\max(6B,3B\max_{p\mid N}p)$ the whole bad block glues integrally. If the bad image is full, use (5) with that block as reservoir and the coprime block as tail. This isolates a **second**, real section cost for coprime coordinates, not a proof that they alone determine the radius.

Here are the actual ranks. Defect is *within* bad coordinates, not counting coprime coordinates. Entries with a slash are W0/W1. All W1 real defects are zero.

$N$ | $M_0/M_1$ | coprime counts | dilation ranks | W0 defect | W1 index
---|---:|---:|---:|---:|---:
210 | 192/1249 | 44/287 | 78/921 | 29 | 1
330 | 288/2281 | 70/554 | 110/1662 | 43 | 1
690 | 576/6098 | 146/1555 | 206/4406 | 87 | 1
714 | 576/6382 | 155/1716 | 206/4529 | 78 | 1
1110 | 912/11493 | 236/2983 | 318/8289 | 137 | **4**
1218 | 960/13008 | 264/3589 | 334/9186 | 129 | 1

For rank certification the first $g$ coefficient columns are independent in each case. A functional vanishing on each supported kernel is given locally by a potential $v_p^t C$; these agree on each pairwise intersection. Subtract a single global potential to make $v_2=0$. Every $p$ with $\lfloor M/(2p)\rfloor\ge g$ is then anchored to zero, since $U_2U_p$ is invertible. The defect equals the sum of $\min(g,\lfloor M/p\rfloor)$ for the other primes minus the rank of the remaining pairwise consistency equations (the individual null potentials cancel). This is computed exactly. For W1 all additions before the last have index one, and only the final $p=37$ at 1110 has a nontrivial index, so no multiplication of potentially interacting defects is needed. This is a genuine integral failure of generation by pure bad dilations, not a failure of the real radius comparison or of targeted lifting.

## 3. All cusps: length, distance and the mass boundary

### 3.1 The two distances

Write $J(\kappa)=\{(Q,n):Q\mid N,\ 1\le n\le\lfloor\kappa Q\rfloor\}$. On differentials take $T_n W_Q$ to mean first slash by $W_Q$, then apply $T_n$. The **functional** system `ac` requires only that the first coefficient of the output vanish for every competitor, i.e. tests the entries $a_n(h|W_Q)$. The **operator** system `op` requires every output to vanish on the complementary space. For a full-level new target the objective is the same, since $f|W_Q=\epsilon_Q f$. Define distances by the maximal real response in the unit box; equivalently they are the target's $\ell_1$ distances to the corresponding constraint row spaces. Consequently, with $L=\lfloor\kappa N\rfloor$,
$$
 D_f(L)\le D_{\rm op}(\kappa)\le D_{\rm ac}(\kappa)\le A(\kappa),\qquad
 A(\kappa)=\sum_{d\mid N} S_f(\lfloor L/d\rfloor). \tag{8}
$$
Indeed use just $Q=N$ for the first inequality. The ordinary Hecke sum realizing the prefix response commutes with every $T_j$, so vanishing on the complement at the first coefficient kills **all** coefficients (the complement is stable under $T_j$). Right multiplication by $W_N$ preserves that property. The last equality is reindexing $d=N/Q$, retaining multiplicity. Here $S_f(x)=\sum_{n\le x}|a_n(f)|$. The $Qn$ interpretation of the magnitudes uses the primitive bad-prime recurrence only on the target, not on the mixed complement.

For fixed $\kappa$ with $c(\kappa)=1-3e^{-2\pi(\sqrt3-1)\kappa}>0$, [T9 as audited in round 4](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L192-L210) gives $D_{\rm ac}\ge\sqrt{4\pi c(\kappa)}\|f\|$: each squared weight is $e^{-2\sqrt3\pi n/Q}/(4\pi n)\le1/(4\pi)$. The norm is Petersson with measure $dx\,dy$ in weight two, $\|f\|^2=N^{1+o(1)}$. T9 does **not** directly give this bound for `op`. In what follows $\preceq$ allows $N^\epsilon$ for every fixed $\epsilon>0$ with polynomial lengths.

**Width-sensitive strengthening for fixed $\kappa$.** Put $Q_* = \min\{Q\mid N:\kappa Q\ge1\}$. Then
$$
 D_{\rm ac}(\kappa)\succeq\sqrt{N Q_*}. \tag{9}
$$
In particular at a prime, $\kappa=1/3$, this is $N^{1-o(1)}$ as a lower bound, and applies to `op` too since there is only the $Q=N$ block. For small active divisors it can have the same exponent as T9. Here is the more useful weighted version and proof.

Write $h=f-v$, $v\perp f$, $b_{Q,m}=a_m(h|W_Q)$, $A_Q=\sum_{m\le\kappa Q}|b_{Q,m}|$. Let $P_m$ be the Petersson representer of $a_m/(4\pi m)$ at infinity. Use the classical holomorphic Petersson trace formula (full cusp space, including weight two) between infinity and the cusp scaled by $W_d$. For clarity, the off-diagonal estimate needed here is
$$
 |a_n(P_m|W_d)-[d=1,m=n]|\preceq
 \frac{n\sqrt d}{N^{3/2}}\sqrt{(m,n,N/d)}. \tag{10}
$$
Indeed a determinant-one representative has rows $(a\sqrt d,b/\sqrt d),(q\sqrt d,e\sqrt d)$ with $q$ a positive multiple of $N/d$ prime to $d$ and $dae\equiv1\pmod q$. Conversely these are exactly the positive-lower-left classes of $\Gamma_0(N)W_d$ after quotienting on both sides by translations (multiply by a fixed inverse representative). Hence the geometric sum has modulus $q\sqrt d$ in the Bessel kernel but the ordinary Kloosterman sum is modulo **$q$**, with one frequency multiplied by $\bar d$. Use $2\pi\sqrt{n/m}$ times $J_1(4\pi\sqrt{mn}/(q\sqrt d))/(q\sqrt d)$, the linear Bessel bound and Weil. The remaining sum is $\ll (n/d)\sum_{N/d\mid q}\tau(q)\sqrt{(m,n,q)} q^{-3/2}$. Write $q=(N/d)l$ and bound the extra gcd by $(m,n,l)$; expansion over divisors of $(m,n)$ costs a subpower. This proves (10), including the same-cusp case.

Set $h_0=\sum_{(Q,m)\in J} b_{Q,m} P_m|W_Q$. In every observed coefficient of $h-h_0$ the diagonal terms cancel exactly. For fixed input $(Q,m)$ and output block $Q'$, use (10) with $d=QQ'/(Q,Q')^2$. Its off-diagonal weighted Euclidean norm is $\preceq Q'\sqrt d/N^{3/2}$ since $\sum_{n\le\kappa Q'} n(m,n,N/d)\preceq Q'^2$ by divisors. Prime by prime $Q'\sqrt d\le N^{3/2}/\sqrt Q$. Thus T9 and the triangle inequality give $\|h-h_0\|\preceq\sum_Q A_Q/\sqrt Q$. Also $|\langle h_0,f\rangle|\preceq\sum_Q A_Q$ by the representer identity and Deligne. Pairing with $f$ now gives
$$
 N\preceq\sum_Q (1+\sqrt{N/Q}) A_Q,
$$
which proves (9). This argument does not assume an Atkin–Lehner sign for $h$ or a newspace-only trace. Constants in (9) may depend on the fixed $\kappa$; one may also use a smaller fixed truncation by monotonicity. For $\kappa=N^{\beta+o(1)}$, fixed $\beta>0$, (8) and [round 4 (1)](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L5-L16) give for **both** systems
$$
 D\succeq (\kappa N)^{3/2}\min(1,\sqrt\kappa/N^{1/4}). \tag{11}
$$
This is sharp in exponent for $\beta\ge1/2$. T9's fixed weights exponentially attenuate the largest indices; their uniform lower frame constant does not improve the $1/2$ threshold in (11). No claim of a necessary threshold is made.

### 3.2 Admissible exponents and the exact first jumps

If an integral `op` separator exists, its correspondence acts as $qe_f$. The optimal quotient has connected kernel, hence is surjective on integral homology, with primitive dual inclusion. Since $e_f=\pi^\vee\pi/m_f$, integrality forces $m_f\mid q$, as in [round 4 §4.2](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L210-L217). Pullback reverses order. Integrality of the first-coefficient functional by itself has no such implication on old blocks. For a cap $K$, $m_f\le |q|\le K A(\kappa)\preceq K(\kappa N)^{3/2}$ by Deligne and $\sum d^{-3/2}<\infty$. Thus for $K=N^{\gamma+o(1)}$, $\kappa=N^{\beta+o(1)}$, $\beta,\gamma\ge0$, the direct triangle-budget region is
$$
 \gamma+\tfrac32(1+\beta)\le2 . \tag{12}
$$
For $K=(\kappa N)^{\alpha+o(1)}$ this reads $(1+\beta)(\alpha+3/2)\le2$. This concerns the dense budget, not necessity for a particular sparse or cancelling witness. For fixed positive $\beta$ the target mass already has this growth exponent by the $Q=N$ term and [round 2 §4.2](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L144-L164). At fixed $\kappa$ the upper estimate suffices; no uniform asymptotic equivalent at that endpoint is presumed.

For each of the 15 [period-degree rows](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md), the entries are **$L:A$**, meaning the first real $\kappa=L/N$ with $KA\ge m_f$, followed by the mass exactly there. Each floor can change only at a multiple of $1/N$; the replay verifies $KA(L-1)<m_f\le KA(L)$ using integer arithmetic and the original degree input. No frame lower threshold is imposed on this mass-only question. To require also $\kappa\ge1/3$, take the maximum with $1/3$ and reevaluate (8).

ID | $N$ | $m_f$ | $K=118$ | $K=16$ | $K=2$
---|---:|---:|---:|---:|---:
3 | 2534 | 49500 | 104:420 | 405:3111 | 1651:24751
9 | 1110 | 49280 | 76:432 | 291:3081 | 1183:24661
10 | 1110 | 1728 | 8:15 | 34:111 | 135:865
11 | 1218 | 120960 | 132:1031 | 516:7588 | 2138:60498
15 | 2730 | 430080 | 365:3646 | 1410:26920 | 5690:215115
16 | 2730 | 8192 | 24:73 | 106:523 | 452:4128
17 | 2730 | 6912 | 21:61 | 87:437 | 339:3457
18 | 4290 | 1161216 | 725:9855 | 2785:72598 | 11198:580700
19 | 4290 | 168960 | 221:1440 | 870:10570 | 3516:84502
20 | 4290 | 13824 | 33:121 | 131:866 | 561:6931
21 | 53130 | 1579253760 | **97119:13383533** | **372074:98703467** | **1503534:789628748**
22 | 53130 | 3833856 | 1624:32491 | 6232:239672 | 25309:1917034
23 | 39270 | 18579456 | 4891:157454 | 18806:1161538 | 76421:9289829
24 | 39270 | 61501440 | 10460:521207 | 40086:3843848 | 162222:30751117
25 | 39270 | 1327104 | 834:11288 | 3194:82949 | 12911:663581

For ID 21 the immediately preceding masses are 13383461, 98703303, 789626780; the first successful label counts $\sum_{d\mid N}\lfloor L/d\rfloor$ are **303204, 1161705, 4694459**. At $1/3$ the count is 55280, not 55296, and mass 1064133 forces height $\ge1485$. Passing the mass test certifies neither a nonzero operator nor rounding.

## 4. Oldforms change the meaning of R-9.1

Consider [R-9.1](../persistent/twin_b_fable52_frontier/FINAL_REPORT.md#L71-L77) at $\kappa=1/3$. There are three different questions: generation of the **ring** allowing products, generation of its **additive group** by the displayed labels, and generation of the **functional kernel** by height-one vectors. The second claim is false even rationally at five of the eight levels and fails by **index four** at a sixth. The first and third pass on all eight.

### 4.1 Exact construction and integrality

Use every primitive Galois packet at $L\mid N$ and copies $t b(tz)$ for $t\mid N/L$, writing a packet in rational coordinates and clearing its common denominator. For $p\mid L$, $W_p$ acts by $-a_p(b)$, and for $p\nmid L$ interchanges the two choices of $p$ in $t$; this is the standard squarefree degeneracy formula, obtained by factoring the determinant-$p$ representative against $\operatorname{diag}(p,1)$, or its inverse after a scalar. The factor $t$ is essential. On the output of each $W_Q$, compute
$$
 a_j(T_n h)=\sum_{d\mid(j,n),\ (d,N)=1}d\,a_{jn/d^2}(h),\qquad 1\le j\le B .
$$
Testing $j=1$ gives `ac`; stacking all $j$ gives `op` by Sturm. For each rational level-$N$ target its entire output is its first coefficient times the target, so we keep just that row. Numerical pivoting selects the other independent rows; rank modulo a prime and annihilation of their **entire** integer kernel by every omitted row certify equality over $\mathbb Q$.

Let $H$ be a column HNF basis of the expansion matrix through $B$, and $Y_p$ the matrix of coefficients after $W_p$ through the same bound. The least $d_p>0$ with $d_pW_p S_2(\mathbb Z)\subset S_2(\mathbb Z)$ is the denominator of $H^{-1}Y_p$, by the saturated Sturm pairing. This tests the full integral lattice **at infinity**, not the direct sum of normalized old lines. A form integral at every cusp belongs to the intersection of the inverse images of this lattice under all $W_Q$; that intersection is stable under all $W_Q$ by permutation. These facts are compatible with integrality of the correspondences on homology.

In the table, $d_p$ are in increasing prime order, $J$ is label count, $b/a$ is additive rank versus full order rank, $\lambda_o$ is exact for `op`, and the radius upper bounds are rounded outward. All `ac` polar minima equal one. Each radius is also at least $1/(2\lambda)$.

$N$ | $g$ | $J$ | $d_p$ | $b/a$ | $\lambda_o$ | $\mu_{ac},\mu_{op}\le$
---|---:|---:|---|---:|---:|---:
30 | 3 | 22 | 2,1,1 | 5/5 | 1 | 5,3
42 | 5 | 30 | 2,3,1 | 9/9 | 1 | 7,4
66 | 9 | 46 | 2,3,1 | **22/23** | 1/2 | 9,7
70 | 9 | 44 | 2,5,1 | **16/17** | 7/8 | 10,6
78 | 11 | 54 | 4,3,1 | 21/21 | 1 | 8,5
105 | 13 | 62 | 3,5,7 | **22/23** | 1 | 9,6
110 | 15 | 68 | 4,5,1 | **30/33** | 1 | 9,8
210 | 41 | 188 | 4,3,5,7 | **110/125** | 1/4 | 14,12

**Why this is a rank refutation.** Over $\mathbb C$ good Hecke operators separate the primitive eigensystems by strong multiplicity one, hence give their block projectors by interpolation. For each old prime, on its two-dimensional factor $W_p$ is the swap and the commutator of $U_p$ with $W_p$ has determinant $a_p^2-(p+1)^2\ne0$ by Deligne. Thus both off-diagonals of $U_p$ in the swap eigenbasis are nonzero: together the matrices give all four units. Take tensor products over the old primes. The full rank is therefore $a=\sum_{L\mid N}\dim S_2^{\rm new}(L)\,\tau(N/L)^2$. This proves the reference rank without assuming an integral product decomposition. Equal rational ranks alone do not prove additive index one.

**Why ring generation nevertheless holds here.** The labels give $W_Q$ for every $Q\ge3$, hence also $W_2$ from $W_NW_{N/2}$ when needed. Products with $W_N$ give every $T_n$ through $\lfloor N/3\rfloor$. In all eight cases the verifier proves by HNF that these generate the same ordinary Hecke lattice as through $B$. Thus their **ring** contains $\mathbb Z[T_j,W_Q]$; the other inclusion is automatic. This is not a proof of universal ring generation, and replacing a bounded sum by unrestricted products would lose the height budget.

**The remaining additive indices.** Recover each operator matrix by matching $g$ independent output coefficients and check all coefficients through $B$. In the three full-rank cases these matrices are integral in the packet coordinates used here. Starting with an HNF basis $H$ of the additive span of the flattened matrices, adjoin the identity and all left products of labels with basis elements. Express the enlarged list as $HR/b$ with $R$ integral. The index of the former lattice in this one is $b^a/|\det\operatorname{HNF}(R)|$ in rank $a$. Stop when the lattice is stable: it contains the identity and all words by induction, and only elements of the order have been adjoined. At **30 and 42** the original index is **1**; at **78** the first step enlarges by **4**, the next by 1. Hence only two of eight pass additive generation.

### 4.2 Exact polar tests and a boundary obstruction

Every `ac` result is an integral **basis**, not just a maximal minor: start with GP `matkerint`, then perform only elementary column additions. For `op` this also succeeds at 30, 42, 78, 105. At 66 and 70 the basis is $[H\mid b]$ with $H$ ternary. A functional of norm below one must vanish on $H$, so is an integer multiple of the last coordinate. The reciprocal of its polar norm is $\min_x\|b+Hx\|_\infty$, certified by matching exact primal and dual solutions as $2$ and $8/7$, respectively. Thus in each case the ternary rank defect is exactly one.

At **110** another elementary change yields 37 ternary vectors in rank 38. The same reciprocal is **1**, so $\lambda_o=1$. Nevertheless ternary generation fails. On zero-based labels $J_0=(0,14,15,16,19,20,24,26,30)$, take $w=(1,3,-2,1,-4,-2,-1,-2,-2)$. In increasing $(Q,n)$ order this has $w^t[H\mid b]_{J_0}=(0,\ldots,0,18)$ and $\|w\|_1=18$. Up to sign, any ternary vector using the last coordinate must have that coordinate 1 in the basis and must equal $\operatorname{sgn}w$ on the listed labels. Yet $\operatorname{sgn}w-b_{J_0}$ is not in $H_{J_0}\mathbb Z^{37}$ by HNF. **A polar minimum of one is necessary, not sufficient, for ternary spanning.** This obstruction is on a face, not at strict dual distance below one.

At **210** an integral basis of height four has 59 ternary columns out of 78. Three explicit duals in `face210` have norms $31/46,20/33,1/4$ and pair as the final three coordinate functionals. In particular coordinate 35 is divisible by four on the kernel and not identically zero. Hence $\lambda_o=1/4$, the ternary rank is at most 75, and the minimum spanning height is **4**. This is not a refutation of R-2.1 for the one-cusp lattice.

### 4.3 Actual targeted fibers

Targets are rational primitive packets in GP `mfsplit` order at $N$ (not a database labeling). For each matrix with independent rows and distinguished row $i$, let $H$ be a basis of its column lattice. The primitive response is the denominator of $H^{-1}e_i$. The same $r$ results for `ac`, `op`, W1 and the sparse shell **in these 16 cases**, not by definition. For each $D$ the checker solves both sides of the rational box LP and enforces equality of the objectives. Decimals display the exact results approximately; the verifier prints fractions. Every displayed height is a primitive witness, so $1\le t\le\kappa_1$ is bounded by it. In every entry $0<r/D<1$; subtract 1 to get the upper bound on the rounded loss, or $r/D$ for the continuous loss.

Target | $r$ | mass | $D_{ac}$ | $D_{op}$ | height ac/op
---|---:|---:|---:|---:|---:
30.1 | 2 | 25 | 20 | 18 | 1/1
42.1 | 4 | 41 | 36.889 | 32.800 | 1/1
66.1 | 4 | 55 | 43.231 | 33.615 | 1/1
66.2 | 20 | 75 | 69.663 | 54.286 | 1/1
66.3 | 4 | 77 | 56 | 37 | 1/1
70.1 | 4 | 54 | 51.429 | 46.833 | 1/1
78.1 | 40 | 92 | 67.840 | 59.529 | 1/1
105.1 | 4 | 98 | 56.298 | 42.367 | 1/1
110.1 | 4 | 103 | 69.296 | 53.575 | 1/1
110.2 | 20 | 141 | 94.356 | 71.111 | 1/1
110.3 | 28 | 137 | 102.023 | 92.455 | 1/1
210.1 | 32 | 369 | 185.403 | 100.797 | 1/1
210.2 | 96 | 317 | 198.580 | 101.564 | 1/**2**
210.3 | 16 | 377 | 222.529 | 122.412 | 1/1
210.4 | 128 | 349 | 232.968 | 160.967 | 1/**2**
210.5 | 48 | 301 | 177.422 | 100.260 | 1/1

**The two bold operator heights are exact minima, even allowing nonprimitive responses.** The operator distances are $8424624/82949$ and $499320772/3102013$. Since $D_{op}<2r$, ternary would force the primitive response up to sign. For the chosen lifts $u$ the three small duals of §4.2 vanish, so any ternary point would be $u+Xz$ for integral $z$ and the first 75 basis columns $X$. Compute a rational left inverse $L$ and start with $|z|\le b=\lfloor|Lu|+|L|\mathbf1\rfloor$. Use $Z=[X;I]$ with bounds $l\le Zz\le h$. For any integer multiplier $a$, row objective $v$ and $D_0=2^{31}$,
$$
 D_0 v^t z\ge\sum_i\min(a_i l_i,a_i h_i)-|D_0 v-Z^t a|^t b . \tag{13}
$$
Round up after division for integer row objectives, and certify contradictions at $v=0$ by strict positivity. The search branches only on exhaustive adjacent integer splits. The two trees used **1 and 11 nodes**, **288 and 1243** integer cuts, and **1 and 6** strict Farkas leaves, respectively. No floating LP status proves a negative result. Thus both have $t=\kappa_1=2$, rounded loss one and additive loss $2-r/D_{op}$. These targets distinguish first-coefficient and whole-operator rounding; even the strict polar obstructions need not be active on the chosen affine fiber.

## 5. Sharpness of the high-strip estimate as a scalar argument

This is an obstruction **inside** [round 4 §§2.1–2.3](astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md#L26-L132), not a counterexample to a modular distance theorem. In that notation $X=M/(10^5\log(2NM))$, $Y=X/N$, $P=A/X$, $A=\sum_{n\le M}|a_n(f-v)|$. At width $w=N$ put $J(t)=\int_0^N G_N(x+it)\overline{F_N(x+it)}dx$ after the Fricke change. The two bounds used above $Y$, for $1\ll Y\le\sqrt N$, are
$$
 |J(t)|\preceq(P/Y)\sqrt{N/t}\quad(Y\le t\le\sqrt N),\qquad
 \int_T^\infty|J(t)|\,dt\preceq PN/(Y\sqrt T)\quad(T\ge Y).
$$
Their balance is $PN^{3/4}/Y$. There is more to check than balancing two upper bounds: a single Fourier diagonal saturates the integral **even with the separate line and strip restrictions**. Take prime $N$, $R=\lfloor\sqrt N\rfloor$, and period-$N$ holomorphic test series with Fourier coefficients in the $e(mz/N)$ convention
$$
 F_m=\sqrt m/N,\qquad G_m=P/(Y\sqrt N),\qquad R\le m<2R,
$$
zero otherwise. This is a relaxation, not a claim that either series is modular. It satisfies the Deligne envelope, the high-strip single-coefficient Weil envelope $|G_m| e^{-\pi mY/N}\preceq(P/Y)\sqrt{(m,N)/N}$, and the strip bounds
$$
 \|F\|_{t\ge T}\ll\sqrt{N/T},\qquad
 \|G\|_{t\ge Y}\ll P\sqrt N/Y
$$
by termwise integration (squared norms $\ll R e^{-cT/R}$ and $\ll P^2 N/Y^2$). In particular the latter is below the mixed norm allowance $P\sqrt{N/Y}$. Even the cost of these low frequencies measured as original coefficients, $N\sum |G_m|\ll PN/Y$, fits $A=PNY$. The diagonal is positive, of size $P N^{1/4}/Y$ up to absolute factors for $0\le t\le2R$ and exponentially decreasing thereafter. This fits also the low estimate $P\sqrt N\,t^{-3/2}$ for $t\le Y$. Yet
$$
 \int_R^{2R} J(t)\,dt\asymp PN^{3/4}/Y. \tag{14}
$$
For W1, $R/Y$ tends to infinity with a power. In the unit summand of the signed theta test, this is past the transition: nonhorizontal rows are absent, and the line integral of the bump is zero, so Poisson gives $T_Z-1=-1+o(1)$ there. Mere retention of that sign does not bound this individual term more sharply. This example saturates the listed post-translation estimates, **not** the full modular translation identities or a simultaneous system of cusps. One must use some additional correlation, a different test, or cancellation between terms before absolute values.

Indeed, from $N\preceq P(\sqrt{N/Y}+N^{3/4}/Y)$ one gets $A\succeq N^{23/12}$ at W1. The unit-width-loss ratio is $N^{1/4}/\sqrt Y=N^{1/12+o(1)}$. A power saving in the **integrated** high term improves the exponent by that power up to $1/12$. One sufficient substitute, uniform in the relevant widths, is the low bound $|J_w(t)|\preceq P\sqrt N\,t^{-3/2}$ continued through $t=N/Y$: the old tail there already costs $P\sqrt{N/Y}$. The real difficulty is not the count of old copies. Even if one removes all intermediate widths, (14) remains at a prime.

## 6. Sparse targeted SF: the real assertion with adaptive support is true

Set $M=\lceil N^{3/2}\rceil$, $s=\lceil N^{5/4}\rceil$, $d=g-1$. For an index set $S$ use $D_f(S)$ for the restricted distance. There exists $S$ of size $s$ **containing the Sturm prefix** such that
$$
 D_f(S)\ge\frac{s-B-d-1}{M}\,D_f([1,M])\succeq N^2. \tag{15}
$$
Here and below statements with these exponents are for sufficiently large $N$. In fact replace the prefix by any prescribed reservoir of size $B$. To prove it set $l=s-B-d-1>0$. Maximize $a u$ subject to $C_-u=0$, $|u_i|\le1$ and $\|u\|_1\le l$. Scaling a full optimizer by $l/M$ preserves feasibility. At an extreme optimum at most $d+1$ entries are strictly between zero and one in absolute value: otherwise perturb those entries in both directions in the kernel while fixing their signed sum, without changing signs. At most $l$ entries are saturated, so the support has size at most $s-B$. Adjoin the prefix and pad arbitrarily. This proves the first inequality by real duality. Round 4 at $\beta=1/2$ gives $D_f([1,M])\succeq N^{9/4}$, while $B+d=N^{1+o(1)}$; Deligne gives $D_f(S)\preceq s\sqrt M\preceq N^2$. Thus (15) attains the correct exponent and costs only the expected density $N^{-1/4}$.

The prefix guarantees **exact preservation of the full integral column image**, hence of $r_M$, and permits (5). It does not round the real optimizer. In particular $r_M/D_f(S)$ itself involves the unknown degree scale: even a subpower radius alone would not show it is subpower. Conversely an integral separator with support $N^{5/4+o(1)}$ anywhere in this prefix of length $M$ and height $N^{o(1)}$ gives $m_f\mid q\ne0$, $|q|\preceq N^{5/4}N^{3/4}=N^2$. The support in (15) can depend on the target. This is not a bound for a fixed top shell. The first $s$ indices, for example, have total mass at most $N^{15/8+o(1)}$; even nullity $s-d$ and Sturm saturation do not suffice. A generic box vertex without the $\ell_1$ budget bounds **unsaturated** coordinates, not support. A support of size $O(g)$ at this height would itself have mass $\preceq N^{7/4}$, too small for a sharp real-distance lower bound.

### 6.1 Fixed upper shell, not optimized support

Use $S=(M-s,M]$. For ID 21, $N=53130$, the exact length is $M=12246437$, $s=806631$. The shell contains 66576 zero coefficients; the full mass is 9302742228. The shell satisfies
$$
 S_f(S)=898447720 < m_f=1579253760 \le 2 S_f(S)=1796895440.
$$
So ternary is impossible **on that shell**, whereas height two survives the mass test. Dense W1 of length 1997346 has mass 622718744 and requires at least three. Neither calculation is a positive integral certificate at this level.

At the eight smaller levels, the table reports W1 and fixed-shell full-kernel bounds by (4)–(5), and targeted quantities in the same order as §4.3. Lower endpoints for $\lambda$ are rounded down. The two middle columns with lists are $D/S_f$, approximate only. Every W1 minimum is exactly one. The last column is an upper bound for each shell $\kappa_1$ and hence $t$.

$N$ | $\lambda$ lower W1/shell | $\mu$ upper W1/shell | W1 ratios | shell ratios | shell heights
---|---:|---:|---|---|---
30 | .787/1 | 11/7 | 1 | 1 | 1
42 | .588/1 | 10/10 | .98294 | .98394 | 1
66 | .738/.500 | 14/13 | .99696,.98617,.99022 | .98343,.96794,.98126 | 1,1,1
70 | .551/.500 | 15/13 | 1 | .99923 | 1
78 | .871/.500 | 16/16 | .98799 | .96644 | 1
105 | .420/.500 | 20/19 | .99560 | .99270 | 1
110 | .606/.401 | 17/27 | .98104,.98055,.98529 | .96059,.97686,.96323 | 1,1,1
210 | .591/.125 | 28/65 | .98747,.99359,.98539,.97769,.99744 | .96476,.98623,.98214,.96460,.98750 | 5,5,5,5,4

All these primitive lifts have rounded loss zero except that for the five 210 shell lifts the loss is bounded above by $4,4,4,4,3$ and **not proved positive**. At 210 their support sizes are $100,93,95,108,105$ out of 800, with $\ell_1$ norms $187,183,177,217,210$. In W1 at 210 the corresponding ternary supports are $40,55,16,59,46$ out of 1249. These are witness sizes, not minima. The checker exhausts signed singletons and pairs, and also triples for $N\le110$ (repeated indices allowed) for the **primitive** response. In the shell this proves minimum $\ell_1$ norm 2 at 30 and 3 at 42, and lower bounds 4 at the remaining levels through 110 and 3 at 210. In W1 the corresponding exact minima through 66 are 2, 2, 3, 3, 2; 70 has 3, 105 and 110.1 have 4. Longer witnessed norms without exhaustive exclusion remain upper bounds. The shell experiments do not test an asymptotic law for (15).

## 7. Replay, scope and verdict

On Linux with Python 3.12, NumPy 2.5.5, SciPy 1.18.1 (bundled HiGHS interface), PARI/GP 2.15.4, clang 18 and ld:

```sh
python3 -B attacks/checks/astra63_w20_spar5_polar_duality_allcusps_check.py --selftest --jobs 3
```

No downloaded or checked-in matrix input is needed. `--task mass`, `--task weight`, `--task small`, `--task old-210`, and individual larger levels split the work. Optional `--cache-dir .` retains only large independent basis proposals and rechecks dimensions, entries through the height/row bounds, exact equations and modular independence. No claim of saturation uses a cached basis. PARI exact integer-kernel routines, arithmetic of modular forms and `ellan` are trusted, not formally verified. Floating search can be sensitive to software versions; assertions, rational LP identities, integer equations, HNF, and checked cuts, not tolerance comparisons, certify the claims. The script prints full distances, bounds and jump predecessors. Negative controls include altered thresholds and preceding masses, zeroed and corrupted duals, a broken operator face, corrupt or dependent kernel columns, wrong-signed and wrong-response lifts, and an understated height. The analytic proofs and cited earlier results, in particular the 15 period degrees and the previous weight-16 optimum, are not re-proved by this execution.

**Run record.** On the replacement AWS CPU host the six uncached large-level tasks took 427.677 seconds wall during frame discovery and certification. The final nine-batch three-worker `--selftest --cache-dir .` run, with those six proposals rechecked and all modular inputs rebuilt, exited 0 in **90.656 seconds** wall (298.870 user, 9.547 system). The latter is not a cold-search time. Earlier exploratory failures included overflow of a naive GP HNF at 210 (resolved using the reduction variant) and transcription of two jump masses (corrected against both sides of the exact jumps). No proof assistant or stock whole-wiki validation was run.

### List B — proved / certified

* **Mathematical deductions:** (1)–(7), the distance sandwich (8), the width-sensitive Petersson refinement (9)–(10) using the classical trace formula, (11)–(12) from the prior prefix bound and Deligne, sharpness (14) of the specified scalar estimates, and the adaptive sparse theorem (15). The LP vertex theorem requires no distribution hypothesis about zeros or primes.
* **Finite certificates:** weight-16 polar and phase obstructions; six larger weight-two reservoir and bad-block calculations; 45 all-cusp boundary jumps and the exact record shell; eight oldform-containing levels with 16 rational primitive targets tested in four systems each. At these levels R-9.1 passes for ring generation and ternary functional bases, but fails in six cases if generation means **additive** spanning. All 16 functional and W1 heights are exactly 1. All operator heights are exact, with two equal to 2. A full polar minimum of 1 coexists with a ternary spanning failure at 110.
* **Conditional arithmetic implication only:** either a subpower integral targeted W1 family, the sparse family of §6, or whole-operator integral sums under (12), uniformly on the appropriate squarefree family, implies $m_f\ll_\epsilon N^{2+\epsilon}$. A small radius gives additive rounding control but not an independent upper bound for $r_M/D$; a small polar minimum need not obstruct every translate.

### List A — open gaps, literal archive bindings and Gate C

* R-2.1 at the weight-two one-cusp $M_0$ and its W1 variant remain open. No family with a power-small full polar minimum at these lengths was obtained, and no subpower transference estimate was proved there. The eta first-nongap example and the higher-weight examples do not decide it. The universal ring and polar-basis parts of R-9.1 remain open. No universal integral realization of (15) follows, nor an asymptotic real-distance law on the specified upper shell. The five height bounds above one on the 210 shell are not minima.
* The original W1 exponent remains $23/12$ rather than 2. The scalar relaxation does not rule out new modular cancellation; the distinct adaptive support of (15) does not repair the original window. There is no uniform control of both the odd and dyadic factors of the degree or of $(k-2)U_2$ on the dyadic Frey family. These are post-disclosure data, **not** another blind H4 score.
* **Archive:** the supplied statements do not have literal files named `ModularDegree.lean` or `AbcConjecture.lean`. The degree target is [OBL-Z5-AXD and the six anchors](../../STRENGTH_LEDGER.md#L13-L32). The literal ABC clauses are [NaturalInequalityAt](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) and [tower, AbcInequality and Statement](../../statements_only/statements_only/AbcInequalityRationals.lean#L27-L49), requiring the specified $\mathrm{tower}\ 3\ (12n+90)$ at $1/(n+1)$, not just an unspecified all-epsilon constant. [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean#L169-L193) asks jointly for `OverField`, `ConstantComputable` and `OverRationals`, the last using the explicit twelfth power for the maximum of $|c_4|^3,c_6^2,1728|\Delta|$ on every globally minimal integral model. No such statements are established here.
* **Gate C: 0/6 universal anchors closed.** No implication for ERH, Artin, Dedekind or geometry is claimed. The useful reduction is that preserving a short generating prefix separates the arithmetic index from adaptive real separation, while whole-operator tests expose losses invisible to first coefficients. Neither is a replacement for an integer lifting theorem.
