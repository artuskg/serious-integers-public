# Round 7 · A signed product test, the translation determinant and short square lifts

12 December 2026 · Gate C 0/6 · [Errata](../../wave-20/ACTIVE_ERRATA.md) · [Round 6](ROUND6_REPORT.md) · [Notebook](LAB_NOTEBOOK.md) · [Verifier](scripts/verify_r7.py) · [Replay](replay_r7.txt)

The spectral test distinguishes the actual **pair** of doublets at 41959 from two copies of the Adams quotient. The selector calculation recovers the whole positive stable exponent from one integer formed from the two period translations and a degree-eight radical. The square-lift computation isolates an odd prime argument whose entire mobile charge comes from one larger prime. The three statements have different scopes. All new paper arguments await independent review.

## 1. LOAD-BEARING PROVED

### 1.1 One-population escape below the previous integral endpoint

**PROVED-FULL [theorem | unchecked | class].** In the setting of [R6 §1.1](ROUND6_REPORT.md#L7-L51), take a genuine even binary icosahedral doublet over the rationals with any of the fixed Dirichlet twists there, or the untwisted 41959 Adams quotient of §1.2 below. For a raw pole $\lambda$ put $X_\lambda=1+|\Im\lambda|$, $J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$, and $M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2$, once per location. If there is a pole of real part $\beta$ with
$$
 \beta>\beta_7=(9-a_7)/10,\qquad
 a_7=3-\tfrac{12}{5}\exp(-.26096/8),
 \qquad .83229751058<\beta_7<.83229751059,
$$
then, for **each end separately** and all $\nu>0$,
$$
 \limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
 \limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty. \tag{1}
$$
This makes no assertion of a pole in that range.

**Source of the gain.** Use the components reported by [Baker and Harman, Acta Arith. 83 (1998), p. 356, immediately below (7.4)](https://www.impan.pl/shop/publication/transaction/download/product/110107#page=26). In the integral from $1/2$ to $.6$ the old $C_2$ costs less than $.241$, the subtracted integral saves more than $.002$ and the added integrals cost less than $.00004$. Thus the integral is below **$.23904$**. This uses the paper's own numerical inequalities, including the stated saving. The check here does not re-integrate its multidimensional sieve regions. The more rounded (7.3) alone gives only $.2391$, as in [Lane 2 R8 §1.3](../../wave-20/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L46-L63).

For $2/3<a<a_7$ the limsup of the log charge $X^{-1}\sum_{\sqrt X<r\le X^a}\pi(X;r,1)\log r$ over prime r is therefore at most
$$.23904+8\log(2.4/(3-a))<1/2.$$
Here use [Konyagin–Pomerance–Shparlinski, §3 and Lemma 6](https://arxiv.org/pdf/0712.1080#page=9) for the total $1/2+o(1)$ above the square root and Fouvry's envelope after $.6$. To integrate the fixed-exponent dyadic bounds use moving intervals $(X^u/2,X^u]$ with weight $\log X/\log 2$. Each interior prime gets unit weight after integration, and the two end intervals cost $o(1)$ after division by X by Brun–Titchmarsh. Its uniform majorant also allows reverse Fatou in u. As there is at most one such large divisor per predecessor, of weight at most $\log X$, a positive proportion of ordinary primes in $[c_0 X,X]$ have predecessor $rD$, $r>X^a$ prime, for sufficiently small fixed $c_0>0$.

**Rank and attained values.** Here are the margins and how they enter. Write $d=1-\beta$. Choose $a<a_7$, $x<1$ sufficiently close to their endpoints and
$$
 \max(0,10d-1,3d-1/2)<\theta<x-1+a,\qquad 3(1-a)<2x-1.
$$
For example $(\beta,a,x,\theta)=(.832298,.677024,.999999,.677022)$ works strictly. Import the [fixed-angle and twist-sparsity estimates](../../wave-20/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L21-L46) with [the virtual local checks](ROUND6_REPORT.md#L50-L60). Failure at a pole $\rho$ of order j gives the exact germ identity
$$A_v(u)=[v^{2s-1}L_{u/v}]_{\rho,-j}
=[\epsilon N^{s-1/2}u^{2s-1}L^\vee_{-v/(Nu)}]_{\rho,-j}=B_u^{v\bmod N}(v)$$
for positive coprime $u,v$ prime to the conductor N. The subscripts use the negative additive phase and $\epsilon$ is the signed functional-equation constant. The fixed-point nonprincipal character count for a finite list of the charts below is $\ll X^{\max(10d,1/2+3d)+o(1)}$. Thus we may require at most $X^\theta$ frequencies per row with a power-saving deletion. The input uses the degree-ten entire monomial denominator. The mass saving follows from either failure by the $O(R\log R)$ pole count. Use conjugation for the other end.

Use the two colors and helper primes of [R6 §1.1](ROUND6_REPORT.md#L29-L49), retaining the **unscaled** $A_q$ as well. For precision, color by r independently. The dependency degree $O(X^{1-a})$ makes deletion of a fixed proportion by color preventable on all large dyadic blocks by Chebyshev and summability. In each block and color take a most frequent class w modulo N. For each unit t keep $B_q^t$ and the charts of $A_{\ell q}$ with $\ell\equiv t/w\bmod N$, including $\ell=1$ for $t=w$. Select from a fixed finite list so both lower colors have positive relative density in every required class modulo $\ell$. For lower density $\delta$ take J candidates with sum of $1/(\ell-1)$ above $2\log(4/\delta)$. If each fails at threshold $\delta/(4J)$, assign a failing color and cell. One color has at least half the reciprocal sum and loses at most $\delta/4$ on deleting those cells. CRT and the prime number theorem for the fixed product bound the survivors by $\delta/4+o(1)$, a contradiction.

Take lower primes at scale $Y=2^{\lfloor xi\rfloor}$ when $X=2^i$. For an A chart sample the lower primes p in its specified helper class, giving $B_p^t(\ell q)$. For $B_q^t$ sample $\ell' p$ using the lower list's helper, giving the corresponding $A_{\ell'p}(q)$. For each of these common lists the fourth moment of the normalized character averages, excluding the principal character and summed over q, is $O(X^{2-2x+o(1)})$ by the multiplicative large sieve on products of two samples, of multiplicity at most two. Outside a power-saving exceptional set the row moment is at most $X^{1-2x+\epsilon}$. Filter from the bottom up, testing against already retained lower lists. The uniform power savings preserve a fixed positive fraction of the original lists and every required fixed class.

For each discrete-log fiber modulo D, inversion and Hölder bound the relative error by $D^{3/4} X^{(1-2x+\epsilon)/4}=o(1)$. Thus **every** fiber on actual prime samples has $\gg X^{x-1+a}/\log X$ distinct residues modulo r, as sample integers are distinct and smaller than q. This gives full rank on every union of two candidate supports, even after deleting $o(X^{x-1+a}/\log X)$ entries per fiber. On that fiber group the combination by r-frequency. Every square minor of the prime Fourier matrix is nonzero by the Vandermonde quotient reduced modulo $1-\zeta_r$, giving $\prod_{i<j}(e_j-e_i)/(j-i)\ne0\bmod r$ for ordered exponents. Invert on D next. No composite Fourier minor assertion is involved.

Interpolate blue rows and initially red rows against the lower blues. In coordinates over an algebraic-closure basis of the finite bottom span, sample values use only one fixed number field and ancestor cyclotomic fields. At a high red prime, r is unramified in the fixed field and divides no blue ancestor order, by color and cofactor size. All automorphisms at $\zeta_r$ extend fixing those samples and $\zeta_D$. Uniqueness on unions forces each nonzero r-frequency to bring an orbit of size $r-1>X^\theta$. Hence red rows depend only on D. Sampling now against the lower reds hits every fiber, so every value is actually attained below. Descent gives one finite alphabet $\mathcal C$.

Finally the local recurrence for the unit average of the unscaled $A_q$ gives
$$ [L]_{\rho,-j}(a_q q^\rho-\Delta_q-q^{2\rho-1})=\sum_{z\in\mathcal C}m_{q,z}z,\quad 0\le m_{q,z}\le q$$
with integer counts and finite trace and determinant alphabets. Apply the [short relation of R6](ROUND6_REPORT.md#L15-L28). In detail, $m=3|\mathcal C|+2$ equal-type arguments within $X^\xi$, $0<\xi<1/(2m)$, admit nonzero integer coefficients of size at most $\sqrt X$ killing constants and all count columns, by pigeonholing the sums of vectors in $[0,\sqrt X]^m$. The first nonzero offset moment has magnitude at least one by integrality and order below m by Vandermonde. The Taylor remainder after extracting the corresponding power is $O(X^{-1/2+m\xi})$. The $\rho$ power dominates when the trace is nonzero and the $2\rho-1$ power survives otherwise. This contradicts the relation, bounding the population by $O(X^{1-\xi})$. Thus (1) follows without a second population.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Endpoint and counts](rank_r7.json) · [arithmetic](scripts/rank_r7.py) · [prime samples](scripts/sample_r7.cc). The rounded and component inputs give respectively $.83229925282349\ldots$ and $.83229751058563\ldots$. For each Y below take every prime $p\in[Y/1000,Y)$ away from 41959 with prime divisor $r>Y^{.67702}$ of $p-1$, colored by $r\bmod4$. At each displayed safe q count both fibers by $p^{(q-1)/2}\bmod q$. The table takes the minimum over both q, both colors and both fibers. $K=\lfloor(2Y)^{.67702}\rfloor$.

|Y|upper q|lower primes|minimum|$2K$|margin|
|---:|---|---:|---:|---:|---:|
|$2^{30}$|2147481563, 2147481143|16448039|4109940|4158464|−48524|
|$2^{31}$|4294963787, 4294965887|32098458|8019931|6648696|1371235|

This checks actual unscaled prime samples. The second scale certifies rank under arbitrary deletions up to the stated margin per fiber. Failure of the sufficient count at the first scale does not establish rank loss. The tests use fixed colors and safe upper primes only. Neither assumption enters the asymptotic theorem.

### 1.2 An unconditional joint quiet-block separation at 41959

**PROVED-FULL [theorem | unchecked | instance].** Use $P=41959$, $s=2-3v/2$ and $\gamma(s)=\Gamma((s+1)/2)$. For a character T let $\mathcal E_T=\gamma^{\deg T}L(s,T)$, without conductor or powers of $\pi$. Put $H=\mathcal E_{6_s}$, $G=\mathcal E_{4_s+6_s}$. Write $a,b$ for the conjugate doublets and $\theta=\psi^5(a)=2(6_s)-(4_s+6_s)$. All factors have shift one. Use the signed binomial data of [R6 §1.2](ROUND6_REPORT.md#L48-L78) for each $i=a,b,\theta$ with the bulk **restored**,
$$
 e_{i,n}=[v^n]\mathcal E_i
 =[v^n]D_i(2-3v/2)+2^{-n}\sum_{j=1}^n(-1)^j\binom{n-1}{j-1} b_{i,j},\quad n>0.
$$
Here $D_i$ is the entire bulk, $b_{i,j}$ the split cusp Taylor coefficient in $w=-v/(2-v)$. Include the actual constant term. Form $p_{ij,n}=\sum_{k=0}^n e_{i,k}e_{j,n-k}$. For $h_k=[v^k]H$, $L_n=\lceil n/(2\log n)\rceil$ and $n\ge3$ use
$$
 T_{ij}(n)=\max_{0\le m<33}
 \left|\sum_{k=0}^{\min(L_n,n+m)} h_k p_{ij,n+m-k}\right|.
$$
Then
$$
 \boxed{\limsup T_{ab}(n)^{1/n}\le \tfrac32e^{-1/2}
 <15/\sqrt{241}\ \le\lim T_{\theta\theta}(n)^{1/n}.} \tag{2}
$$
The right limit is the reciprocal distance to the nearest pole of $H^5/G^2$ in v. With $L_n=\lceil n/\sqrt{\log n}\rceil$ the left rate is zero and the right rate is unchanged. Thus all sufficiently late blocks separate. Only the **product** needs a short block of data. Forming it can require the full preceding individual sequences.

**Global input.** The [spin library, §§4.1–4.2](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L228) gives
$$
 H\mathcal E_a\mathcal E_b=\mathcal E_{Q_s},\quad Q_s=6_s+a+b,\qquad
 H\mathcal E_\theta^2=H^5/G^2 .
$$
The first is entire of order at most one by the solvable tetrahedral induction over the quintic field (the natural binary tetrahedral doublet induces $Q_s$). H and G are entire of order at most one by the two monomial inductions. Removing the conductor and $\pi$ multiplies each completion by a nonvanishing exponential of a linear polynomial. The identities include the ramified factor, and neither $\mathcal E_a$ nor $\mathcal E_b$ is assumed entire. By [the low pole input](../../wave-20/astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L216-L270), $\mathcal E_\theta=H^2/G$ has a pole of height below $.40$. At this point H has order at most one by the [six census](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L28). A pole of order k thus leaves a pole of order at least $2k-1$. By reflection take its real part at least $1/2$. In v its radius is below $\sqrt{241}/15$. The strip bounds all radii below by $2/3$.

**Why 33 entries suffice.** For a zero $\alpha=x+iy$ of G in centered coordinates $s-1/2$, put $d=1.5-x$ and define
$$
 P_t(d,y)=\tfrac12\left(\frac d{d^2+(y-t)^2}+\frac d{d^2+(y+t)^2}\right),\qquad
 W=P_0-P_2/4-P_9/200.
$$
Sum over the full divisor with multiplicity. Symmetry equates each total to the corresponding translated Poisson measurement. On the strip W is positive. Indeed for $z=y^2/d^2,\ u=t^2/d^2$,
$$
 P_t/P_0=\frac{(1+z)(1+z+u)}{(1+z+u)^2-4zu}\le B
$$
for $(t,B)=(2,25/8),(9,43)$. The denominator times B minus the numerator is a quadratic in z. Its minimum on the whole real line times $4(B-1)$ is $u(16B(B-1)-(8B+1)u)$, nonnegative on $[0,t^2]$. Now $25/32+43/200<1$.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Poisson and jet arithmetic](scripts/spectral_r7.py) · [enclosures](spectral_r7.json). The paired logarithmic derivative of the completed ten gives the totals at $t=0,2,9$ in
$$
 (26.27141,26.27158),\quad (28.02178,28.02195),\quad (33.94183,33.94200)
$$
respectively, and $\sum W\in(19.09622,19.09642)$. More precisely use
$$3\log P+5\Re(\psi(1.5+it/2)-\log\pi)
 -\sum_{p^k\le M} b_G(p^k)\log p\,\cos(kt\log p)/p^{2k},\qquad M=2000000.$$
Here $b_G$ is the power trace, with $4(-1)^k$ at P. The omitted absolute sum is bounded by $10(\log M+1)/M$ by integration. The authenticated [oriented chart](scripts/ray_r4.py) supplies 148932 good primes. There are 149235 prime powers including P. At a good prime use the two-term trace recurrence, then $H$ trace $x^5-4x^3+3x$ at the powered element of doublet trace x and $G$ trace obtained by adding $x^3-2x$. Check $2H-G$ against the independent Adams trace.

Every nearest pole of $H^5/G^2$ has $x\ge0$ by reflection, and $y^2\le .16+3x-x^2$. Charge one G zero at that point and, when $x>0$, one at $-x+iy$. The latter cannot be nearest. This costs more than $.55$ per **distinct** nearest point. The rational check divides x in steps of $1/200$ and $|y|$ in steps of $1/100$ through 1.20. For $d\in[l,h]$, $|y|\in[v,w]$, use $l/(h^2+w^2)$ below for $P_0$, $h((l^2+(t-w)^2)^{-1}+(l^2+(t+v)^2)^{-1})/2$ above for $P_t$. For each x cell retain all y cells meeting the upper bound at the right endpoint. Add the two reflected lower bounds, halving the sum for the first x cell so it works also at zero. At zero each estimate separately bounds the same value from below. There is also a compulsory central G zero costing more than $.60$. If the center itself is nearest, a pole there requires $\operatorname{ord}_0 G\ge3$ because H has a simple central zero. The separate charge is still available. Since $34(.55)+.60=19.30>19.10$, there are at most 33 distinct nearest locations.

**Passing to the limit.** Full convolution produces the Taylor coefficients of the two displayed global functions. For the virtual one let R be the smallest pole radius and l the largest pole order on it. After division by $R^{-n}n^{l-1}$ the vector at offsets 0 through 32 is a sum of fixed columns $(v_\rho^{-m})_m$ over the order-l poles on this circle, with coefficients of constant nonzero magnitudes and varying phases, plus $o(1)$. This follows by subtracting the principal parts and enlarging the circle slightly. The columns have a bounded left inverse by Vandermonde. This is the rank-one block argument behind the signed Hankel law. It works with ties and without any late sign assumption. The genuine full coefficients have root limit zero by entirety.

For the truncation, $\limsup|p_{ij,n}|^{1/n}\le3/2$ by the open strip bound. For any $\epsilon>0$, Cauchy on radius $k^{1/(1+\epsilon)}$ and order at most one give $|h_k|\le\exp(-k\log k/(1+\epsilon)+O_\epsilon(k))$. Summing the omitted terms at the finitely many offsets gives root limsup at most $(3/2)e^{-1/2}$ on sending $\epsilon$ to zero. The longer cutoff gives zero. Since $e>2.41$, this proves (2).

**Finite sign control [theorem | unchecked | finite_test].** The same file computes full, untruncated-in-k product coefficients through order 15. In both products the signs alternate starting positive through order 7. At 8 the genuine interval meets zero, the doubled virtual interval is positive. These observations play no role in (2). For the intervals take the known log Euler sum J in $x=2-s$, the scalar counterpart $J_\zeta$ including P, and $U=\gamma^{10}e^J$. At $x=3v/2$ bound the error by convolution of the absolute Taylor coefficients of U with those of $\exp(10(\log\zeta(2-x)-J_\zeta))-1$. Every omitted power trace is bounded by ten and the logarithmic Taylor weights are nonnegative. The signed binomial change of variables is checked on the known germ before adding this majorant.

### 1.3 A fixed window on the raw signed products, with no fitted zero oracle

**PROVED-FULL [theorem | unchecked | instance].** The following variant of (2) uses **69 consecutive product coefficients**, no mask coefficients of H, and no oracle for the exact location of any zero. Write $z=s-1/2=3(1-v)/2$. For the same signed product series $p_{ij}$ form the one-variable real minimax problem
$$
 B_{ij}(n)=\min_{.07\le d\le .09}\ \max_{0\le m<66}
 |[v^{n+m}]\, z(z^2+d)\,p_{ij}(v)|.
$$
It is the minimum of the maximum of absolute affine functions of one real variable. Then
$$
 \boxed{\limsup B_{ab}(n)^{1/n}\le\frac{1.5}{\sqrt{2.25+.406^2}}
 <\frac{15}{\sqrt{241}}\le\lim B_{\theta\theta}(n)^{1/n}.} \tag{3}
$$
The last limit is the reciprocal nearest-pole radius of $\mathcal E_\theta$ itself. The optimizer on the right is allowed to change at every n. The polynomial is cubic, so the used indices run from $n-3$ to $n+65$.

**Upper estimate.** We have $p_{ab}=\mathcal E_{Q_s}/H$. The only possible denominator zeros in $|2-s|<\sqrt{2.25+.406^2}$ are the simple center and the first simple imaginary pair in centered coordinates. Indeed the second ordinate exceeds $.406$ by the census. Above $.93$ the taller winding bound gives $|x|<.06$ through height four, so $|2-s|^2\ge1.44^2+.93^2$ there. At greater heights the exclusion is immediate. The first ordinate $y_1$ satisfies $.07<y_1^2<.09$. Taking $d=y_1^2$ proves the upper estimate by Cauchy. The statistic never needs that value as input.

**Uniform lower estimate.** All nearest virtual poles are at radius $R<\sqrt{241}/15$ in v. With g and h the orders of G and H at such a location, its order in $p_{\theta\theta}$ is $2(g-2h)$. Reuse the Poisson charge of §1.2, now paying $g-2h$ copies at that point and at its reflected point if off-axis. The copy at the center reserved for the baseline still exists since h there is one. Hence the **total order** on the nearest circle for $p_{\theta\theta}$ is at most 66. This multiplicity count is essential for an optimizer depending on n.

Write the principal coefficients on that circle in powers $(1-v/v_j)^{-k}$. Multiplication by $z(z^2+d)$ sends them to a continuous vector $c(d)$, allowing leading zero coordinates. Its Euclidean norm has a positive minimum by compactness. Indeed every pole before multiplication has order at least two and the polynomial only has simple roots throughout the allowed interval. Evaluating the resulting sequences at $n+m$ gives columns
$$v_j^{-n-m}\binom{n+m+k-1}{k-1},\qquad 0\le m<66.$$
After factoring $R^{-n}$, the map from $c(d)$ is a fixed full-column-rank confluent Vandermonde in $m^a v_j^{-m}$, multiplied on the right by triangular blocks polynomial in n with constant nonzero diagonal and by unit phases. Its least singular value is bounded below by an inverse polynomial in n. This estimate survives a choice of d that cancels one entry almost exactly. Enlarging the circle slightly after principal-part subtraction gives a uniformly smaller exponential error, since the polynomial coefficients vary over a compact set. This proves the lower bound and the existence of the limit by Cauchy for the reverse inequality.

**A second option with a single complex output [theorem | unchecked | class].** In (2), instead of taking 33 offsets, apply the forward-shift polynomial $(1-2E)^{h}(1+iE)^k$ at n with $h=\lfloor\sqrt{\log n}\rfloor$, $k=\lfloor(\log n)^{1/4}\rfloor$, $(Ec)_n=c_{n+1}$. Keep the same cutoff $L_n$ at all these offsets. The absolute output has the same two rate bounds. More generally this tie-breaking works for a meromorphic germ whose nearest poles have positive real coordinates in v and avoid 2. Among nearest poles keep the maximum order first. The sublogarithmic powers cannot reverse a strict polynomial order gap. On the remaining circle $|1-2/v|$ selects the smallest real part. This leaves at most one conjugate pair, and $|1+i/v|$ separates that pair. Neither multiplier vanishes there. For a pole term $v_j^{-n}P(n)$ of degree l, expanding the shift at offsets at most $h+k$ gives its leading term $v_j^{-n}P(n)(1-2/v_j)^h(1+i/v_j)^k$ with relative error $n^{-1+o(1)}$ for fixed l, by bounding the absolute binomial sums by $\exp(O(h+k))$. The two successive weight ratios tend to infinity in the winning directions. Outer-circle and truncation errors retain their strict exponential gap. This gives an actual limit without conclusions from signs of finite Hankel determinants.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Rational solver](scripts/window_r7.py) · [pole fixtures](window_r7.json). For real entries $A_i+dB_i$ the exact optimum is the maximum of all single-row minima on the prescribed interval and all $|A_iB_j-A_jB_i|/(|B_i|+|B_j|)$ over nonzero denominators. Indeed these are exactly the pairwise intersection conditions for the feasible intervals, including the prescribed one. A constant row imposes just its own bound. This implements (3) on rational inputs. At $n=4,29,95$ the models $1/(z(z^2+2/25))$, $1/(z^2+2/25)^2$ and $1/z^2$ give respectively zero, strictly positive and $7/150$. Deleting every index before $n-3$ preserves each answer. These are synthetic controls. There is no claimed measured late block at 41959.

### 1.4 The mixed selector exponent is an integer translation problem

**PROVED-FULL [equivalence | unchecked | class].** Fix either prime-start orientation $j=0,1$ in plus, minus order. Take $t=p^4$, $C=t-1$,
$$
 F=(2t-1,t-2)_j,\quad A=-F^4,\quad B=(-16tC,16t^2C)_j,\quad
 D=(1-4tC,t^2+4C)_j,\quad G=|A+8B|,\quad T_k=A+kB,\ k=2,-4 .
$$
In this section G is an integer. Put $R(u)=|u|/\operatorname{rad}(|u|)$,
$$
 J_8=R(CF),\quad J=R(CFGD),\quad r_k=R(T_k),\quad
 r_{\min}=\min r_k,\quad r_{\max}=\max r_k,\quad
 X=J_8/p,\quad Y=Jr_{\min}/p .
$$
Thus $Y\ge X$. The curves are the degree-eight triple and the two degree-48 cubics of [R5 B1](ROUND5_REPORT.md#L9-L41). For each take the adaptive real-separation frame containing the Sturm prefix, with the option of all Atkin–Lehner translates. Let $t_8,t_k$ be the real sup-norm minima lifting the primitive marked lines in their **actual integral images**, and set
$$
 \mathcal P=\min_{k=2,-4}\max(1,t_8^3t_k).
$$
By [R6 (5)](ROUND6_REPORT.md#L78-L99) this is the minimum stable integral tensor height, taking tensor powers at each fixed p before varying p.

Use the signed triples $(U,V,W=U+V)$ from those identities. Sort the nodes $0,U,W$ as $a<b<c$, take $H=c-a$, $\lambda=(b-a)/H$, $K=K(\lambda)$, $K'=K(1-\lambda)$ in elliptic **parameter** notation and $f=1-E(\lambda)/K+\pi/(4KK')$. For the cubics let $u_k$ be the [polynomial CRT coordinate of R6 §1.5](ROUND6_REPORT.md#L123-L149),
$$
 u_k=D(A+8B)T_k M_k,\qquad
 \begin{array}{c|rr}
 M_k&2&-4\\\hline
 +&-8tC-1&-20tC-1\\
 -&5t^2-10t+4&11t^2-16t+4 .
 \end{array}
$$
At degree eight use $u_8=F^2$ on plus and $-tF$ on minus. With the corresponding squarefree conductor $N_i$ define
$$
 \xi_i=(Hf+a-u_i)/(4N_i),\qquad m_i=\lfloor\xi_i+1/2\rfloor,\qquad
 \mathfrak h=r_2m_{-4}-2r_{-4}m_2.
$$
The polynomial choice of origin is part of this assertion. Arbitrary independent period translations of the origins would change the integer. Then, as p runs over odd primes tending to infinity in either orientation,
$$
 \boxed{\ \mathcal P=p^{o(1)}\max(1,X^3Y)
 =p^{o(1)}\max(1,X^3|\mathfrak h|/r_{\max}).\ } \tag{4}
$$
The ratios in these comparisons have logarithm $o(\log p)$ in either direction. In particular the strict selector gate for these frames is equivalent to
$$
 \limsup_{p\to\infty}\log_p\max(1,X^3|\mathfrak h|/r_{\max})<5/16 . \tag{5}
$$
This is an equivalence for the **stable** problem. It does not bound one-copy rounding or infer (5) from rounding a fractional part into a bounded interval.

**Integral and real prices.** The supports $p,C,F,G,D,T_k$ are pairwise coprime within each cubic. At a divisor of A or B use their coprimality, and at common divisors of $A-B,A+8B,A+kB$ use their differences, which leave only 2 or 3. The latter primes divide B, and $A-B=-D^2$. Also $T_2,T_{-4}$ are coprime by the same argument. The 27 contributes no new prime and the even gap is divisible by 32. The exact conductors are $N_8=p|CF|/J_8$ and $N_k=p|CFGD T_k|/(Jr_k)$. In particular $H_i/N_i$ is comparable to X at degree eight and $Jr_k/p$ at degree 48.

The marked evaluation of the primitive response is $m_f$, the modular degree of the optimal quotient. For the infinity prefix this is the perfect Hecke pairing, integral Sturm generation, and the squarefree congruence-number equality. On the all-cusp prefix the polar lattice of differentials is $\Lambda_{\rm ac}$, with $\Lambda$ the integral infinity lattice. The [BIG7 projection argument](../../wave-20/astra63_w20_r6_big7_duality_1_31_and_rtrace_audit.md#L212-L224) maps $\Lambda$ into $\Lambda_{\rm ac}$ by $U_2^{2[2\mid N]}\prod_{\ell\mid N,\ell>2}U_\ell$, omitting 2 for odd N. Its square acts as identity on the exact-new part. Thus the projected spacing $1/m_f$ on the rational eigenline is unchanged. Equivalently the primitive dual response is unchanged, since a primitive line in a free lattice admits a functional with value one. This also sandwiches any intermediate frame containing the infinity prefix. No full-lattice index cancellation is assumed.

On the [adaptive frames](../../wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L293-L301) the real response of the unit cube with the other rows killed is $N_i^{2+o(1)}$, by the real lower bound and Deligne above, also after adjoining all $N_i^{o(1)}$ cusp translates. Hence $t_i=m_{f_i}/N_i^{2+o(1)}$. The [primal period and norm inputs](../../wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L161-L170) give $m_{f_i}=N_i^{1+o(1)}/\operatorname{area}_{\rm opt}$, with bounded area ratio to the raw Frey model. The raw area is $16KK'/H_i\asymp(\log p)/H_i$ from the endpoint expansions below. As $p\le N_i\ll p^{49}$ we have $t_i=p^{o(1)}H_i/N_i$, proving the first equality in (4). The same cube upper bound gives a matching exponent lower bound for any allowed frames with the marked line, by B01 for the integral response. Thus changing the adaptive choice cannot evade a positive excess of this exponent.

**Where the angular defect enters.** Define $y_8=p\xi_8/J_8$ and $y_k=p\xi_k/(Jr_k)$. Write $L=\log p$, $b_0=\log(16/27)$, $b_2=b_0-8j\log2$, $b_{-4}=b_0-4j\log2$, $e=8/2^j$, $c_0=1/2^{j+1}$. Then
$$
 y_8=(-1)^{j+1}/2+O(1/L),\quad
 y_2=-3/2+\frac{c_0}{2eL+b_2}+O(p^{-4}),\quad
 y_{-4}=-3+\frac{c_0}{eL+b_{-4}}+O(p^{-4}).
$$
Indeed for large p both U and W of each cubic are negative. The left gap is $|V|$, the height is $|W|(1+O(\lambda))$, and $a=W+O(|V|)$. The ratios $|V|/H$ for $k=2,-4$ are respectively $27\cdot 2^{8j}p^{-2e}(1+O(p^{-4}))$ and $27\cdot 2^{4j}p^{-e}(1+O(p^{-4}))$. The polynomial quotients $u_k/W$ tend to $-2,-5$ on plus and $-5,-11$ on minus with error $O(p^{-4})$. Also $|W|/(4|CFGDT_k|)=c_0+O(p^{-4})$. The standard elliptic expansions $K(\lambda)=\pi/2+O(\lambda)$, $E(\lambda)=\pi/2+O(\lambda)$ and $2K(1-\lambda)=\log(16/\lambda)+O(\lambda|\log\lambda|)$ give $f=1/\log(16/\lambda)+O(\lambda)$. For the small triple the plus left gap is one, the minus right gap is $4C$, and $W-u_8=2tC$ on minus. Legendre gives $f(1-\lambda)=1-f(\lambda)$. These facts give the three expansions.

The leading terms and the first inverse-log terms both cancel. The next coefficient does not,
$$
 \Delta=y_{-4}-2y_2
 =\frac{c_0\log(27/16)}{(eL+b_{-4})(2eL+b_2)}+O(p^{-4}),
 \qquad L^2\Delta\longrightarrow \frac{2^j\log(27/16)}{256}. \tag{6}
$$
The constant follows from $b_2-2b_{-4}=\log(27/16)$, independently of j. Subtraction of the two nearest integers gives
$$
 \left|\mathfrak h/r_{\max}-Y\Delta\right|\le 3/2. \tag{7}
$$
If $Y\Delta>3$ then $\mathfrak h/r_{\max}$ lies between $Y\Delta/2$ and $3Y\Delta/2$. Otherwise $X\le Y\ll L^2$ for large p, so both positive-part expressions in (4) are $O(1+L^8)$. This proves the second equality and (5). More explicitly, if $X^3Y\ge p^\eta$ for any fixed $\eta>0$, then $\mathfrak h/r_{\max}\gg p^{\eta/4}/L^2$ eventually. In particular $\mathfrak h=0$ forces stable height $p^{o(1)}$ on any such subsequence, even without separate translation bounds.

**Surviving repulsion on the exact alignment locus [implication | unchecked | class].** If $\mathfrak h=0$, then
$$
 \max_{k=2,-4}|\xi_k-m_k|\,p/(Jr_k)\ge|\Delta|/3
$$
where the maximum applies to the whole normalized term. Since $e^{s_k}=4N_k|\xi_k-m_k|/(H_k w_k)$ with $w_k=\pi/(4K_k K'_k)\asymp1/L$, at least one cubic has $e^{s_k}\gg1/\log p$. This uses the raw Brox size. It does not assert individual nonvanishing on every curve. The [BIG7 depth-three lower family](../../wave-20/astra63_w20_r6_big7_duality_1_31_and_rtrace_audit.md#L126-L190) prices a different ideal class at fixed power with imposed squarefree conditions on two varying parameters. The calculation above uses neither those conditions nor a transfer of its $1/3715$ to these starts.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Grid program](scripts/brox_r7.py) · [all 90 rows](brox_r7.json). Every odd prime through 199 in both orientations, three grids each. The first twenty rows overlap R6. The receipts include the complete six factorizations, repeat quotients, levels, signed nearest translations, fractional errors, raw sizes and $y_i$ in order $8,2,-4$, followed by $\mathfrak h,\Delta,L^2\Delta$, the residual in (6) and $J_8^3Jr_{\min}$. Non-integral endpoints are in units of $10^{-18}$. Factor primality uses GP `isprime` and elliptic enclosures use 480-bit balls.

|orientation|zero determinant|both cubic sizes below one|positive $\Delta$|
|---|---:|---:|---:|
|plus|36/45|7/45|45/45|
|minus|30/45|6/45|44/45|

The exception to positivity is minus 3, outside the eventual orientation of the cubic roots. Plus 17 gives $(m_8,m_2,m_{-4})=(-133,-412,-824)$, $\mathfrak h=0$, sizes in $(.00854,.00855)$ and $(.02012,.02013)$ on the cubics. Minus 23 gives $(2,-2614,-14)$, $(r_2,r_{-4})=(361,1)$ and $\mathfrak h=174$. The unweighted difference of the two translations would be 5214. No cubic modular degree was computed.

### 1.5 Exact pointwise test for the large-prime exception

**PROVED-FULL [equivalence | unchecked | class].** For odd $r\ge3$ write $c=r^{16}+16$, $B=r^8$, $b(k)=(7k-8+\gcd(8,k))/8$. Use $L_c=\prod_{\ell^k\parallel c}\ell^{b(k)}$, $U_\pm=\prod_{\ell^k\parallel B\pm4}\ell^{\lfloor k/2\rfloor}$. Allow any fixed set of places to be omitted throughout. Here is a pointwise criterion for the **whole remaining cost** after any cutoff Z. It uses a single moving-base Fermat quotient across all three branches.

For each odd prime $\ell\nmid r$ set
$$
 t_\ell=r^4/2\bmod\ell,\qquad m_\ell=\operatorname{ord}(t_\ell),\qquad
 w_\ell=v_\ell\left(\frac{(r^4)^{\ell-1}-2^{\ell-1}}{\ell}\right).
$$
Keep only $m_\ell\in\{1,2,4,8\}$ with $w_\ell\ge1$ and $\ell>Z$. Write
$$
 D_8=\prod_{m_\ell=8}\ell^{b(1+w_\ell)},\qquad
 D_+=\prod_{m_\ell=4}\ell^{\lfloor(1+w_\ell)/2\rfloor},\qquad
 D_-=\prod_{m_\ell=1,2}\ell^{\lfloor(1+w_\ell)/2\rfloor}.
$$
For every positive budget T, with $L_0,U_{0,\pm}$ the original products through Z,
$$
 L_c\min(U_+,U_-)>T
 \quad\Longleftrightarrow\quad
 D_8 D_\sigma>T/(L_0 U_{0,\sigma})\quad\text{for both }\sigma=+,-. \tag{8}
$$
In particular one cannot minimize over the two signs independently at small and large primes. There is no need to factor any power beyond the first lift to **screen** the large primes. With $q_\ell(a)=(a^{\ell-1}-1)/\ell\bmod\ell$ the screen is
$$m_\ell\mid 8,\qquad 4q_\ell(r)=q_\ell(2)\pmod\ell.$$

To prove it set $u=r^4/2$ in the local units. The product of the three targets is $r^{32}-256=256(u^8-1)$. They are pairwise coprime, and their branches correspond respectively to orders 8, 4, and 1 or 2 by $u^4=-1$, $u^2=-1$, and $u^2=1$. Since both $8/m_\ell$ and $(\ell-1)/m_\ell$ are units in the relevant cases, the valuation of $u^8-1$ equals that of $u^{\ell-1}-1$, namely $1+w_\ell$. The first digit follows by the binomial theorem. This proves (8) and also gives the precise deeper digit that would have to be bounded. The product at $\ell\mid r$ is a unit. For $m_\ell=8$ necessarily $\ell\equiv1\bmod16$, since already $\ell\equiv1\bmod8$ makes 2 a square, hence $t_\ell$ a square.

**Size and uniqueness of the remaining list [theorem | unchecked | class].** For $Z=r$ there are at most **eleven** entries, with at most seven for $D_8$ and two per side. In $D_8$ each $\ell\le r^8$, $1+w_\ell\le15$. Eight squares of primes larger than r would exceed c, as would a sixteenth power. The upper limit follows from $c<(r^8+1)^2$. The sides factor as
$$
 B-4=(r^4-2)(r^4+2),\quad B+4=(r^4-2r^2+2)(r^4+2r^2+2).
$$
Each factor is below $(r+2)^4$ and the two factors on each side are coprime, so each supports at most one such prime with exponent at most three. The side price is exactly one prime per hit.

Conversely, at **fixed** $\ell$ there are at most four odd $0<r<\ell$ passing the screen on c, and at most two on each side. Indeed at each residue $t_\ell$ of the prescribed order the lift satisfying $u^8=1\bmod\ell^2$ is unique. Two distinct short odd arguments for the same lift would give $\ell^2\mid (r^2-s^2)(r^2+s^2)$. The factors cannot both be divisible by $\ell$, and $0<|r^2-s^2|<\ell^2$. Thus $r^2+s^2=\ell^2$, impossible by parity. This proves the stated counts by the number of possible $t_\ell$. For example, on $X\le r<2X$ the subfamily with a c-square prime $r<\ell\le AX$ has size $O_A(X/\log X)$ for each fixed A. This conclusion does not extend by summation to $\ell$ up to $r^8$.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Census](scripts/lifts_r7.cc) · [Fermat and factor checks](scripts/mobile_r7.py) · [certificates](mobile_r7.json). Among primes $\ell\le100000000$, there are 720006 congruent to one modulo 16 and 360211 with roots of $x^{16}=-16$. Over **all** these primes the complete list of $0<r<\ell$ with $\ell^2\mid c$ is
$$
 (\ell,r)=(17,14),\quad(1873,1770),\quad(463297,67121).
$$
In particular the last is first by prime modulus for an odd argument. This makes no assertion of minimality by argument.

Use Eratosthenes and test $(-16)^{(\ell-1)/16}=1\bmod\ell$. Write $\ell-1=2^e k$ with k odd. A nonsquare raised to k generates the 2-primary subgroup. For $16d=1+hk$ a trial root $(-16)^d$ is correct on the odd part. Multiply by successive powers of the generator until its sixteenth power is correct, then enumerate all 16 translates by the order-16 subgroup. The code checks their order and cycle and uses widened modular products modulo $\ell^2$. The other check computes the second digits by $a\mapsto a+\ell b$ where
$$ b\equiv ((a^{16}+16)/\ell)\,a/256\pmod\ell .$$
This follows by differentiating at a root. Every listed prime has all 16 digits stored, and the only zero digits give the displayed short lifts. The small-modulus tests also check the direct first-digit congruence on all odd short inputs with order dividing eight through 1999.

**EXACT-COMPUTED [theorem | unchecked | instance].** For $r=67121$, $\ell=463297$, both primes, the Fermat quotients are $232027,1514$ for r and 2. Indeed $4\cdot232027-1514=2\ell$. The residue $r^4/2\bmod\ell^2$ is 205569154062. Also $c/\ell^2\equiv425597\bmod\ell$. The exact factorization is
$$
 c=17\cdot257\cdot2801\cdot463297^2\cdot38402618983089801200017
 \cdot1682517996027450152031979930731959041 .
$$
Both sides $B\pm4$ are squarefree. The receipt lists every prime factor of all four quartics. Therefore the whole product through r is trivial, $L_c=\ell,\ U_+=U_-=1$, and
$$
 \ell^{128}>c^9,\qquad .073363705193065266<\log_c\ell<.073363705193065267 .
$$
The same witness survives omission of any set missing $\ell$. The split triple $256+(r^{32}-256)=r^{32}$ has radical $2r(r^{32}-256)/\ell<r^{32}$. This is a pointwise excess over the unit-constant price. It is compatible with both an implicit constant and a finite exceptional set in the asymptotic problem.

### 1.6 Verification and scope

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Verifier](scripts/verify_r7.py) · [replay](replay_r7.txt). In a writable scratch copy of this lab with Python 3.12, SymPy, python-flint 0.9.0, GP and a C++17 compiler run `python3 -B -O -u scripts/verify_r7.py --selftest`. Retain the frozen helpers on the import path. The earlier authenticated 86-million chart can be reused or regenerated by its existing script. The new native enumerations rebuild from source. The generator files expose the input conventions, so no reliance on assertions enabled by interpreter settings is needed.

|receipt|rejected|direct invariant|comparison with regenerated data|
|---|---:|---:|---:|
|prime rank|34|34|0|
|Euler and Poisson|47|4|43|
|fixed window|32|29|3|
|paired translations|52|52|0|
|moving lift|37|32|5|
|total|202|151|51|

Every mutation changed a different field or index. **202/202 were rejected**. Fresh full regeneration matched all five receipts. The earlier 170-control run preceded the fixed-window addition and is excluded from the count. Controls include count and color changes, endpoint reversals by one lattice unit, power comparisons, translated Poisson totals, synthetic compensation of a genuine pole, adjustable double poles, exact conductor factors, nearest indices, second digits, and split radical data. The counts measure sensitivity of the finite replay. They cannot certify the analytic continuations, asymptotic sieve bounds, uniform estimates or modular input theorems.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Prime descent.** The next sufficient input for (1) at $\beta>4/5$ is an ordinary prime population of positive relative size in fixed-ratio blocks with a predecessor prime larger than $X^a$ for every fixed a sufficiently close to one. Alternatively a smaller exponent than $10d$ for the fixed-point twist count would move the result at the present a. The new unconditional margin uses the published component estimates only. A check independent of those numerical inputs would require upper and lower integration certificates for Baker–Harman's domains.

**Genuine spectra.** Equation (3) separates $ab$ from $\theta\theta$ without individual entirety. For a conclusion on one genuine channel, a missing lemma is exclusion of a negative individual order compensated by a positive order in the partner at the relevant points. For individual entirety the [R6 rate criterion](ROUND6_REPORT.md#L50-L78) still requires a zero first root rate on a subsequence for each channel. No finite determinant gives it.

**Selectors.** For each orientation a sufficient and, on the stated adaptive frames, equivalent gate is (5). In explicit integer terms it requires $J_8^3|\mathfrak h|\le r_{\max}p^{53/16-\epsilon}$ eventually for some fixed $\epsilon>0$. The plus start alone admits the looser $13/16$ version. This joint comparison and the separate sufficient threshold $6\tau_8+12\tau_{48}<5/64$ are different hypotheses. By [R6 (9)](ROUND6_REPORT.md#L230-L249) the joint gate suffices for the depth-four application. A proof of the needed growth bound on $\mathfrak h$ remains missing.

**Specialization.** Equation (8) gives a pointwise finite obstruction, including for the moderate-prime exceptions of [R6 (8)](ROUND6_REPORT.md#L177-L195). To control all arguments, the residual bound is $\min_\sigma D_8D_\sigma U_{0,\sigma}\le c^{9/128+\epsilon}/L_0$ eventually for every $\epsilon>0$, with Z chosen before estimating the digits. Even for $Z=r$ the finite length of the list does not bound the sizes of its entries. The witness does not increase the infinite-family lower exponent $277705471854721/4446073260195840$. No moving-source asymptotic crossing of $1/16$ is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** In the translation determinant, $c_0((y_2+3/2)^{-1}-2(y_{-4}+3)^{-1})$ tends to $\log(27/16)$ with error $O(p^{-4}(\log p)^2)$ by (6) and the preceding expansions. If both nearest displacements are tiny, inserting the rational rounded coordinates gives a constrained rational approximation to a fixed logarithm. The useful missing ingredient is a denominator saving after cancellation of the common repeat factors. This is a direction for testing simultaneous smallness, without a known bound implying (5).

**HUNCH.** Use the affine interval solver for several exterior products sharing the same fitted zero. An obstruction to a shared fit might identify an individual uncompensated pole. No such obstruction for either actual doublet is known here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new refutation of a standing result. The smaller sampled scale falls short of a sufficient cardinality test. The exact product can hide an individual pole, as the synthetic identity $(1-v)(1-v)^{-2}(1-v)=1$ illustrates. On the marked families the finite alignment count is compatible with exceptional unbounded translations. The short odd lift exceeds a unit-constant budget at one point. None of these observations rules out an asymptotic target. The previously documented two-missing-cell rank example, oldform index qualification and fixed-source cap remain in force.

## 5. DO-NOT-REDO & KILL CRITERIA

* If interpolation only preserves a complex span, stop before the bounded integer relation. If the argument uses a composite order, prove sampling rank before invoking any Galois orbit cost.
* If the six is used to cancel the genuine product denominator, restore both entire bulks first. If a proposed one-channel inference also works on the compensating synthetic example, it cannot establish individual regularity.
* If translations are measured from different polynomial origins, recompute (6) before using the determinant. If $Y\Delta$ is bounded, do not divide out the rounding error in (7).
* If an alleged universal pointwise square screen discards every prime above the argument, test the odd lift first. If a moving family uses a fixed rational source, apply [R5 B5](ROUND5_REPORT.md#L130-L141) and charge specialization repeats separately.

**Next attack.** Find an independent entire companion product with a different order vector on the two doublets, and impose both signed window fits at the same low divisor. First test the order vectors against a compensating simple pole and zero.

For the document seals replace the report and inbox digest strings in the record below by 64 zeros before hashing the full UTF-8 file. The verifier and handback use ordinary SHA-256.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] One-sided escape for beta above (6+2.4 exp(-.26096/8))/10. [theorem | unchecked | instance] At 41959 a 69-coefficient test separates the genuine pair from the doubled Adams quotient. [equivalence | unchecked | class] The mixed stable exponent equals the positive weighted translation exponent. [theorem | unchecked | finite_test] The only odd short c-lift through prime modulus 100000000 is 67121 at 463297."
  open_assumptions: "Individual pole compensation, a strict joint price below 5/16 and uniform control of the moving Fermat quotients remain open."
  hunches: "Test the shared zero fit on independent products and the fixed logarithm in the normalized grid reciprocals."
  refuted: "none"
  do_not_redo: "Do not infer individual entirety from a quiet product or an asymptotic violation from a finite square lift."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — fixed-width joint spectral separation and a sharp integer translation criterion."
  audit_needed: "Check the published sieve components, the six census, uniform fitted-pole argument, primitive spacing, period asymptotics and short-lift enumeration."
  next_attack: "Find a second entire product whose order vector detects compensation at the same low divisor."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND7_REPORT.md d1718bdd7b56a08e45cc6d28b388768e8849ade2c034a5751452f36cbb21b7ed"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r7.py 722f7fe09becbabf09140126f2c674dc052164454b7faa90851d6e9bbe3fb67a"
    inbox: "wiki/inbox/20261212-231538_astra63-phase2-lab_round7_c4a7.md 78e988183ba1f6ea8d1b11e0c2f04ff6fd13dbb9c668221160df2a0ff47a7674"
```
