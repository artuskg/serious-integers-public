# Wave 16 · What the canonical forms height detects

Independent audit of W16-6P4 at `0e1c0848cf951a720f6367bbfaeba7b7108abdc0`. The degree-three mass determines the radical of a primitive rational triple. This refutes the proposed conductor obstruction. The principal positive results are an exact base-field dyadic evaluation lattice, a finite-degree cluster-tree formula up to explicit genus-zero constants, and the geometric dyadic radius of the Bolza curve. These are mathematical results on the specified pairs. The foundational definition joining the 41 statements remains open.

| Claim | Verdict | Deciding result |
|---|---|---|
| B1 | Confirm, with coefficient field specified | Exact diameter contribution at every finite place. The real-place extremum for a rational pair ranges over real monic polynomials. A single rational logarithmic derivative can attain every finite maximum. |
| B2 | Confirm on primitive rational triples | An analytic bound holds at every degree $m\ge3$. The all-$\varepsilon$ forms bound restricted to these triples is equivalent to rational abc. The archive quantifies over additional pairs and fields. |
| B3 | Confirm for $m\ge2$, correct at $m=1$ | Odd primes give $m\lambda_p$. At 2 an explicit minimum gives the answer for every $m,q$. The claimed lower bracket fails at degree one. The unbounded archimedean gap survives. |
| B4 | Confirm for genuine pointed curves of positive genus | Two consecutive pole orders suffice to construct the analytic map. The cusp and skeleton bounds use a fixed tangent normalization. The four odd-prime invariants have the stated values. At 2 the geometric radius is $2^{1/4}$. |
| B5 | Split verdict | At a finite place $[2g,2g+1]$ already implies *every* order $k\ge2g$, and one order can fail at every point type. At an archimedean place the endpoint $4g$ is genuinely independent for the specified expansion. |
| B6 | Refute conductor blindness and Z5 minimality | Additivity and conjugation invariance survive. A single normalized mass at $m=3$ recovers $\lvert abc\rvert$. A weaker obstruction holds for uniformly bounded changes of the normalized profile. |

## Sources and conventions

The 346,624-byte archive has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular members (314,896 source bytes) agree with both the working files and the Git blobs at the audit pin. The upstream report hashes to `84af31b1c1d038b71446b596f13d73062ccc8bb5daa19d66ed1bdf972a222740` and its checker to `416bcf6d61c198c0b1a5bfb9c00566c9a9bf0b6345d43ec463324751d21dab7d`. In the proof, “archive” and line numbers refer to `SharpMordellConjecture.lean`. The calibration rates concern scalar multiples of the invariant differential. [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean) · [Upstream List A and List B](opus_w16_hasunitmass_polarforms_disc_duality.md#L308-L333) · [Calibration controls](../../calibration/ATLAS.md#L11-L27)

Write $h_m=\inf\{h:\mathrm{CanonicalLe}(x,\Delta,m,h)\}$ in the extended reals and $h_*=\limsup_{m\to\infty}h_m/m$. All tensor degrees below are positive. Use ordinary Lebesgue area $dA=dx\,dy$, $\lvert p\rvert_p=p^{-1}$ over $\mathbb Q$, and geometric discs over the completed algebraic closure. $M_v$ is a *logarithmic* supremum in the indicated tangent frame. At a real place the coefficients of an archive section lie in the embedded ground field. The proofs use standard Riemann–Roch, valuation extension, analytic uniformization and stable reduction. The Python calculations certify the stated algebra, input bytes and controls. This audit used source inspection for Mathlib and made no new Lean kernel claim.

## 1. The two definitions and the rational line · B1, A1, A3, A13

**Height convention (proved from source).** At Mathlib v4.34.1, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, `Height.mulHeight` takes the product of the local maxima of a nonzero tuple. At zero its assigned value is 1. `logHeight` takes its logarithm, and `logHeight_smul_eq_logHeight` gives invariance under every nonzero scalar. The one-element *affine* height uses the pair $[x,1]$. Archive L27 applies the tuple definition to *all differences*. Thus $\mathrm{diffHeight}=\sum_v\log D_v$ over $\mathbb Q$, where $D_v=\max_{i,j}|z_i-z_j|_v$. For $(0,2,4)$ this gives $\log2$, including the contribution $-\log2$ at 2. For a primitive integral tuple Mathlib also gives the log of the largest absolute entry directly. [Definition](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/Basic.lean#L231-L236) · [Logarithm](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/Basic.lean#L271-L274) · [Scaling and the affine scalar](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/Basic.lean#L550-L556) · [Rational specialization](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/NumberField.lean#L514-L519)

**Quantifiers.** Fix a rational parameter $t$ at the observation point. The evaluations of $s(dt)^m$ at the different places can be chosen independently. A change of frame multiplies all evaluations by the same element of $F^\times$, whose weighted log sum is zero. For the families here there are unit maxima at almost all finite places. Choosing the finitely many other witnesses and approximating the infinite suprema proves $h_m=\sum M_v$ over $\mathbb Q$. If an archimedean witness is impossible the implication is vacuous at that degree and $h_m=-\infty$. Over a number field the multiplicities in L441 apply. [Canonical quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L426-L449)

**Valuations and polar forms.** Suppose $C$ is a smooth proper geometrically integral curve with rational $x$, $A=\Gamma(C\setminus\{x\},\mathcal O)$ in a genuine order-one expansion $j$, and the marks used by $\chi$ are distinct rational points away from $x$. Then $\operatorname{Frac}A=F(C)=K$. Every valuation ring of $K$ extends to one of $F((X))$ contracting to precisely that ring, by the valuation extension theorem for field extensions (arbitrary rank). Conversely an ambient valuation ring restricts to one of $K$. Both preserve the restriction on constants. Writing $\eta=j(s)(j(t)')^m$, the nonzero factor $(j(t)')^m$ cancels in the comparison with $(j(u)'/j(u))^m$. The resulting ratio $s/(du/(u\,dt))^m$ lies in $K$. Its membership in the contracted ring is exactly the coefficient condition at L414. For a nonzero form a zero derivative cannot witness the inequality. This proves the finite equivalence in both directions without assuming completeness, discreteness or rank one.

For completeness, the span of products of $da$, $a\in A$, is the image of the invertible $A$-module $(\Omega^1_{A/F})^{\otimes m}$. At a smooth local ring this image is precisely the regular $m$-differentials. For the ideal $I$ of the marks, the condition “$c^N\eta$ regular for all $c\in I$” allows precisely poles on those marks in the affine chart. Choose $N$ at least the largest pole order for one direction. For the other, use an element of $I$ which is a unit at a given unmarked point. One nonzero $c$ also shows an initially formal $\eta$ is the expansion of a meromorphic form. Regularity and nonvanishing at $x$ are the separate coefficient conditions. For mass take any nonconstant $\phi\in A$, write the rational coefficient of $(d\phi)^m$ as $a/b$ on the affine curve, and use the inverse branches of $\phi$ away from the finite branch and exceptional values. The complex area Jacobian gives $\int_C|\eta|^{2/m}$. Removing poles, zeros of $b$, the omitted point and branch values changes a null set. This also applies to $t$ in L426. Thus the local witnesses agree for these geometric split inputs, up to the common frame change. Arbitrary formal subalgebras in the unqualified signature of `PolarFormsLe` need geometric identification before making this comparison. [Polar predicates](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L97) · [Polar quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L218-L228) · [Expansion](../../statements_only/statements_only/SharpMordellConjecture.lean#L294-L295) · [Geometric predicates](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L441)

**Exact finite computation.** On $(\mathbb P^1,\infty;\Delta)$, choose two marks realizing $D_v>0$. The $m$th power of $d\log((z-z_i)/(z-z_j))$ has coefficient $(z_j-z_i)^m$ at $t=1/z=0$. It satisfies the all-valuation condition with scalar 1. For the upper bound translate and dilate to integral marks with unit diameter. At the Gauss valuation of $t$, differentiation of any polynomial has norm at most its Gauss norm. The quotient rule gives $|u'/u|_G\le1$. A normalized admissible coefficient has the form $P(t)/\prod(1-z_it)^{e_i}$, with polynomial numerator because it is regular away from the indicated poles on the finite $t$-line. The denominator has Gauss norm and value at 0 both 1. Thus $|s(0)|\le|s|_G\le1$. Undoing the tangent dilation gives $M_v=m\log D_v$. The same proof works in characteristic $p$, including the derivative of the lower witness, which has nonzero coefficient for distinct marks. Using the nonarchimedean logarithmic predicate at **all** places of $\mathbb F_q(t)$ gives exact duality with the projective height, with consistent degree weights. This last statement is an analogue of the archive's `NumberField` predicate. It needs no separability of the marks as functions on the base.

Opus L89–90 rules out a single global finite witness by testing one ratio. In fact choose Bézout coefficients $h,k$ such that $ha+kc=1$. The function $u=z^{-h-k}(z-a)^h(z-c)^k$ has $d\log u$ with coefficient $-1$ at infinity. This *one* witness attains all finite suprema for every primitive triple and every $m$. More generally the additive subgroup of $\mathbb Q$ generated by all differences has a rational generator, expressible by an integral linear combination. Its absolute value is $D_p$ at every $p$.

**Exact archimedean extremum.** Fix $H=D_\infty$, center at a mark and scale to diameter one. Let $d=n(m-1)-2m$. Local area integrability at a marked pole of order $e$ says $e<m$. A unit leading evaluation at infinity is therefore a monic polynomial of degree $d$ over the common denominator $\prod_i(z-z_i)^{m-1}$, up to sign. There is no such evaluation when $d<0$. For $d\ge0$ set
$$
 J_m=\inf_{\deg P=d,\ P\ {\rm monic}}\int_{\mathbb C}
        |P(z)|^{2/m}\prod_i|z-\hat z_i|^{-2(1-1/m)}\,dA .
$$
For the rational real place the infimum is over real coefficients. Rational polynomials are dense there and dominated convergence applies locally in coefficient space, including the integrable poles and the $O(|z|^{-4})$ tail. Rational rescaling also approximates the unit-mass threshold from below. Changing variables before normalization multiplies the area functional by $H^{-2}$. Consequently
$$
 \boxed{\, h_m/m=\mathrm{diffHeight}(\Delta)-\tfrac12\log J_m\,}.
$$
For three marks this starts at $m=3$. For genus zero L349–350 forces a generator with a simple pole at infinity, hence an affine coordinate. Scaling invariance and base-change weights in the projective height then give the same disc threshold $\mathrm{diffHeight}$ in L638–642 over $\mathbb Q$. An unrestricted complex-coefficient minimum at a real place would be a different fixed-degree assertion. The bounds below hold for either coefficient class. [Pair predicates](../../statements_only/statements_only/SharpMordellConjecture.lean#L344-L350) · [Disc height](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L642)

## 2. Three points at every tensor degree · B2, A6

Normalize the three real marks to $0,\alpha,1$, $0<\alpha=\delta/H\le1/2$, by a reflection if necessary. Put $L=\log(1/\alpha)$, $A=\alpha^{-2/m}$, and $\Phi_m=1+\tfrac m2(A-1)$. The following uniform bounds involve no fitted constants:
$$
                    \boxed{\,2\pi\Phi_m\le J_m\le72\pi e\,\Phi_m\,}\qquad(m\ge3).
$$

For the lower bound apply arithmetic–geometric mean to the whole density on $|z|=r$. The angular log mean of $|z-b|$ is $\log\max(r,|b|)$, including for the denominator. Each numerator root contributes at least $\log r$. On the intervals cut by $\alpha,1$ the radial powers, including $r\,dr$, are $1-4/m,\ -1-2/m,\ -3$. The three integrals give
$$
 J_m\ \ge\ \pi\,\frac{m}{m-2}A+\pi m(A-1)+\pi\ \ge\ 2\pi\Phi_m .
$$

For the upper bound assign integers $l_i\ge1$ with $\sum l_i=m$, put $\kappa_i=l_i/m$, and use the monic numerator $\prod(z-z_i)^{l_i-1}$. Its exact mass is
$$
 \pi\prod_i\frac{\Gamma(\kappa_i)}{\Gamma(1-\kappa_i)}
          \prod_{i<j}|z_i-z_j|^{-2\kappa_k},\qquad \{i,j,k\}=\{0,\alpha,1\}
$$
where the distance factor in each pair uses the omitted index. A fractional linear change carrying the marks to $0,1,\infty$ gives the distance factors. To evaluate the remaining complex beta integral write each of $|w|^{-2(1-a)},|1-w|^{-2(1-b)}$ as a Laplace integral. Completing the square gives $\pi e^{-st/(s+t)}/(s+t)$. Set $s+t=\lambda,\ s/\lambda=u$ and integrate first in $\lambda$, then use the real beta integral in $u$. This gives the displayed gamma ratio for $a+b+c=1$. If $Z$ is exponential with mean 1, Jensen gives $\Gamma(1+t)=\mathbb E Z^t\le1$ and $\Gamma(1-t)=\mathbb E Z^{-t}\ge1$. The ratio at each index is at most $1/\kappa_i$.

Take $l_1=\max(1,\lfloor m/\max(3,2L)\rfloor)$ at the mark 1 and split the remaining integers as evenly as possible. Then $\kappa_0\kappa_\alpha\ge1/9$: for $m=3s+r$ the minimum occurs at $l_1=s$ and is $s^2/m^2,\ s(s+1)/m^2,\ (s+1)^2/m^2$ for $r=0,1,2$. Both other weights are at most $1/2$. Thus $J_m\le18\pi e^{2L\kappa_1}/\kappa_1$.
If $m\ge2L$, the exponent is $\le1$ and $1/\kappa_1\le2\max(3,2L)\le4(1+L)\le4\Phi_m$. If $m<2L$, then $l_1=1$ and $me^{2L/m}/\Phi_m\le2/(1-e^{-1})$. This proves the claimed bound, including the degrees indivisible by three.

For $\alpha\ge1/8$, $\Phi_m\le\Phi_3(1/8)=11/2$ by monotonicity of $(e^u-1)/u$. The resulting separated bound $396\pi e<3382$ replaces $8.31\cdot10^5$. Taking the limsup gives
$$
 h_*=\log H-\tfrac12\log(1+L)+\theta,\qquad
 -\tfrac12\log(72\pi e)\le\theta\le-\tfrac12\log(2\pi).
$$
The endpoints are approximately $-3.21070,-0.91894$. In particular the disc gap is unbounded on $(1,N-1,N)$. These bounds are uniform and do not assert sharp constants. [Atlas SI-10(a)](../../calibration/ATLAS.md#L25-L27)

**Exactly which abc equivalence holds.** For coprime $a+b=c$ with nonzero terms, good reduction of the four-point pair away from $S$ means $S$ contains the primes dividing $abc$. The indicated integral model has disjoint sections when $abc$ is a unit. Conversely, on any smooth proper genus-zero model with four disjoint sections the cross ratio and its complement are units, by using three sections as $0,1,\infty$ over the valuation ring. For the primitive triple these conditions detect precisely those primes. Thus the minimal prime sum is $\log\operatorname{rad}|abc|$. The fixed-degree upper bound gives the forms inequality from rational abc at the same $\varepsilon$, with a change of additive constant. Conversely the limsup lower bound gives $\log H\le(1+\varepsilon)\log\operatorname{rad}|abc|+\tfrac12\log(1+\log H)+O(1)$. Absorb the last logarithm into $\eta\log H+O_\eta(1)$ for any $\eta>0$. Allowing every positive $\varepsilon$ gives equivalence for this family. Taking **only** the one-parameter atlas test gives only the corresponding one-parameter inequality. The unrestricted `DivisorFormsAt 0 3 d ε B` ranges over every admissible $F,E,P,\sigma,S$, including nonsplit pairs over the base. Its converse from this computation is unproved. [Good reduction](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L344) · [Bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L368-L374) · [Splits](../../statements_only/statements_only/SharpMordellConjecture.lean#L542-L555) · [Receiver](../../statements_only/statements_only/SharpMordellConjecture.lean#L582-L583)

## 3. The general cluster tree · A10

Here is a finite algorithm with a uniform error bound for *every* nonvacuous $m$. It allows unrelated depths in different branches. Work at diameter one and write $d_{ij}=|z_i-z_j|$. Put $D_{ii}=0$, and let $D_{ij}$ be the smallest possible largest edge on any chain of marks from $i$ to $j$. These are the merge heights of the single-linkage tree. The triangle inequality along a simple chain gives $D_{ij}\le d_{ij}\le(n-1)D_{ij}$.

For each vector of nonnegative integers $\sum k_j=d=n(m-1)-2m$ set $\beta_j=(m-1-k_j)/m$. One has $\beta_j<1,\ \sum\beta_j=2,\ \sum|\beta_j|<2n$. Compute
$$
 T(k)=2\pi\sum_i\int_0^\infty r\prod_j\max(r,D_{ij})^{-2\beta_j}\,dr,\quad
 T_m=\min_k T(k),\qquad C_n=n(2n)^{4n}.
$$
This is a finite tree formula. Between successive positive merge radii $u,v$ on the path from leaf $i$, put $b=\sum_{D_{ij}\le u}\beta_j$. Multiply the fixed product over the other leaves by $(v^{2-2b}-u^{2-2b})/(2-2b)$, or by $\log(v/u)$ when $b=1$. The same rule by limits handles zero and infinity. The leaf exponent is $<1$, and the final exponent sum is 2. The result is
$$
             C_n^{-1}T_m\le J_m\le C_n T_m .
$$
Thus $h_m/m=\mathrm{diffHeight}-\tfrac12\log T_m+O_n(1)$ with absolute error at most $\tfrac12\log C_n$. This formulation keeps the finite-degree integer constraint.

**Proof.** For any monic competitor assign each root $\xi$, with multiplicity, to a nearest mark $z_j$. For each center $z_i$, $\max(r,d_{ij})\le2\max(r,|z_i-\xi|)$. The angular Jensen lower bound on circles centered at $i$ is at least $2^{-2d/m}$ times its radial integral using the assigned roots at marks and the *Euclidean* $d_{ij}$. Average these $n$ lower bounds. For the upper bound use the monic polynomial whose roots are the assigned marks for a minimizing integer vector. On the Voronoi region nearest $z_i$, $r=|z-z_i|$ gives $\max(r,d_{ij})/2\le|z-z_j|\le2\max(r,d_{ij})$. Integrate the corresponding upper bound over the entire circle for each $i$. Finally replacing $d_{ij}$ by $D_{ij}$ costs at most $(n-1)^{2\sum|\beta_j|}$ in either direction. The stated constant covers both estimates. For rational real marks all constructed competitors have rational coefficients. This proof also works for arbitrary complex marks with complex coefficients.

**Limiting law in one scale.** Use unscaled distances and choose diameter endpoints $a,b$. Put $\tau=\max_j\min(|z_j-a|,|z_j-b|)>0$. Equivalently, the best minimum spacing of three marks is between $\tau$ and $2\tau$. The lower inequality uses the two endpoints and a maximizing third mark. The upper uses the cover by the two radius-$\tau$ balls and the pigeonhole principle. Then for split rational configurations with $n\ge3$
$$
 \boxed{\quad h_*=\mathrm{diffHeight}(\Delta)
       -\tfrac12\log(1+\log(H/\tau))+O_n(1).\quad}
$$
To see the lower bound on $J_m$, rescale to $H=1$. Radii $r\ge1$ around an endpoint already give $\pi$ by Jensen. If $\tau<1/8$, assign the leaves to the nearer endpoint. At least one of the two exponent sums is $\ge1$ for *every* root allocation. Around that endpoint and on $2\tau\le r\le1/2$, all its leaves are within $r$, and all opposite leaves have distance in $[1-\tau,1]$. The folded-root lower bound just proved gives $\gg_n\int_{2\tau}^{1/2}dr/r$. This is uniform in $m$. For the upper bound use only a diameter triple realizing $\tau$. Its other short-side complement has length at least $1/2$ in normalized units (by the triangle inequality). The beta trial of §2 bounds $J_m$ by $72\pi e\,\Phi_m(\tau)$ for $m\ge3$, also for complex triangles, using the same pairwise-distance formula. Multiplying the numerator by the other denominator factors to power $m-1$ realizes it in the full system. Take $m\to\infty$. A binary top split produces the loss only when **both** children have small diameter relative to $H$. Arbitrarily deep subclusters among three separated directions cause bounded loss. The finite-degree tree still sees integer allocations and can distinguish these configurations.

## 4. The elliptic evaluation lattice · B3, A3, A4, A9

Let $E:y^2=x^3-2x$, $\omega=dx/(2y)$, $\delta f=df/\omega$, and $q\ne O$. All local evaluation formulas use the frame $\omega(q)^m$. A rational parameter with the same first derivative gives the archive evaluation. Put $\lambda_v(q)=\tfrac12\log\max(1,|x(q)|_v)$. A finite-place candidate is $f\omega^m$, $f\in L(mO)$. Indeed, composing the order valuation at $O$ with the given valuation on its residue field gives an allowed rank-two valuation. Its first component bounds the pole of a logarithmic differential by one. Off $O$ regularity is already in `IsSection`.

At every prime, localize the integral Weierstrass ring at the generic point of its special fibre. This is a DVR with uniformizer $p$, also at 2, since the fibre $y^2=x^3$ there is integral and the prime ideal is generated by 2. The derivation $\delta x=2y,\ \delta y=3x^2-2,\ \delta p=0$ preserves this DVR by the quotient rule. It follows that every $\delta u/u$ lies in the DVR (write $u=p^a u_0$ with $u_0$ a unit). The reductions of $x^iy^j,\ j=0,1$, are linearly independent since the equation is monic quadratic in $y$. Hence all coefficients of $f$ in the usual pole basis are $p$-integral. This proves $M_p\le m\lambda_p(q)$, including at 2, with no Henselian comparison.

**Odd places.** Set $t=-x/y,\ H_0=x^2+2$, so $\delta t/t=-H_0/y$. Use additive valuations $v$ below. If $v(x)<0$, then $2v(y)=3v(x)$ and $2v(\delta t/t)=v(x)$. Every pole-basis monomial of order $\le m$ is consequently dominated by this same logarithmic derivative to power $m$. If $v(x)\ge0$ then $x,y$ are integral. Smoothness mod odd $p$ makes $2y$ or $3x^2-2$ a unit. Choose $u=x$ or $x-1$, respectively $y$ or $y-1$, with unit denominator and unit derivative. This works in any ordered value group. At $q$ take $1$ for integral $x(q)$, and otherwise a monomial of order $m$, which exists for $m\ge2$. Thus $M_p(m)=m\lambda_p(q)$ for $m\ge2$ and $M_p(1)=0$. Type-3/4 and nondiscrete valuations give no exception.

### An exact formula at 2

Put $H_0=x^2+2$ and define
$$
 N=2i+3j+4k,\qquad b_{ijk}=i/2+5j/4+5k/2,\qquad
 a_{ijk}=\lceil 5m/4-b_{ijk}\rceil
 \quad(i,j\in\{0,1\},\ k\ge0,\ N\le m).
$$
The entire finite logarithmic lattice in $L(mO)$ has the following $\mathbb Z_{(2)}$-basis:
$$
                     2^{a_{ijk}}x^iy^j H_0^k .
$$
In particular
$$
 \boxed{ M_2(m,q)=-\log2\ \min_{i,j,k}
       v_2\!\left(2^{a_{ijk}}x(q)^iy(q)^j H_0(q)^k\right).}
$$
Use $v_2(0)=+\infty$ and the usual zeroth power 1. The constant basis vector guarantees a finite minimum.

**Necessity.** These monomials have distinct pole orders $0,2,3,4,\ldots,m$ and give a rational basis by genus-one Riemann–Roch. On $\mathbb Q(z)$, $z=H_0/(4x)$, take the Gauss valuation with $v(2)=1$ and extend to $\mathbb Q(E)$. Now $x^2-4zx+2=0,\ y^2=4x(zx-1)$. The first Newton polygon gives $v(x)=1/2$, and the second equation gives $v(y)=5/4$. The four basis vectors $1,x,y,xy$ have distinct weights modulo the integers. The tower of two quadratic equations has degree at most four, so those four independent vectors form an orthogonal basis over $\mathbb Q(z)$.

The identities
$$
 \delta z=y(1-4z^2+zx),\qquad \delta x=2y,\qquad \delta y=12zx-8
$$
give $v(\delta z)=5/4,\ v(\delta x/x)=7/4,\ v(\delta y/y)=5/4$. Formal differentiation in $z$ preserves or increases the valuation of a rational function at Gauss. Apply the product rule in the orthogonal basis. For **every** nonzero $u\in\mathbb Q(E)$, $v(\delta u/u)\ge5/4$. Thus $v(f)\ge5m/4$ is necessary. On the pole basis $v(x^iy^jH_0^k)=b_{ijk}$. Equal weighted leading terms of distinct rational-coefficient monomials cannot cancel. Indeed $H_0=4xz$, $x^2/2$ reduces to $-1$, and $y^2/(4x)$ reduces to $-1$. For tied terms $j$ and the parity of $i+k$ are fixed by the weights modulo $\mathbb Z$. After division by a common term of that weight the residues are distinct powers of the transcendental $\bar z$, times nonzero residue constants. For each $k$ at most one pair $i,j$ can tie at the same weight. This proves the required lower bound on each coefficient valuation individually. The scalar case agrees with the independent archive-predicate theorem. [Earlier scalar threshold](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L2864-L2889) · [Atlas SI-01](../../calibration/ATLAS.md#L11-L13)

**Sufficiency at every valuation ring.** In the divisible hull of its ordered group write $A=v(2)>0,\ B=v(x),\ C=v(y),\ D=v(H_0)$. Take the better of $u=t,H_0$. The smaller of their two derivative valuations is
$$
 R=\min(D-C,\ 2A+B+C-D).
$$
We claim
$$
 R\le5A/4,\quad 2R\le2A+B,\quad
 3R\le5A/2+C,\quad 4R\le5A/2+D. \tag{1}
$$
The complete case calculation follows. The entries are multiples of $A$ where a constant is written. Equivalently, read the table as linear inequalities in $A,B,C,D$ without dividing elements of the value group.

| Region (unit $A$) | $C$ | $D$ | Upper bound used for $R$ |
|---|---:|---:|---:|
| $B<1/2$ | $3B/2$ | $2B$ | $B/2$ |
| $B>1/2$ | $(1+B)/2$ | 1 | $(1-B)/2$ |
| $B=1/2,\ 1\le D<2$ | $1/4+D/2$ | $D$ | $D/2-1/4$ |
| $B=1/2,\ D=2$ | $C\ge5/4$ | 2 | $2-C$ |
| $B=1/2,\ 2<D\le5/2$ | $5/4$ | $D$ | $D-5/4$ |
| $B=1/2,\ D\ge5/2$ | $5/4$ | $D$ | $15/4-D$ |

The entries use $y^2=x(H_0-4)$. Substitution proves (1) by affine inequalities on the indicated intervals and rays. Multiply these four bounds respectively by $m-N,i,j,k$ and add. The result is $mR\le(5m/4-b_{ijk})A+iB+jC+kD$. Rounding the coefficient upwards is allowed. The same choice of $u$ works for the entire sum, by the ultrametric inequality. This proof applies to arbitrary rank, including valuations where $B$ exceeds every integer multiple of $A$. Evaluation and the ultrametric inequality now prove the minimum formula, attained by one of the displayed vectors.

**Consequences and counterexample.** At $m=4,\ q=(-1,1)$ the minimum is 3, attained by $8H_0$. The best constant costs 5. At $2q=(9/4,-21/8)$ the degree-four minimum is $-1$, again attained by $8H_0$. At degree one only constants exist, so $M_2=-2\log2$ for all $q$. Opus L147's claimed lower bound at $2q$ would be $-\log2$. For $m\ge2$ the original coarse bracket holds: for integral $x(q)$ use the constant, and for nonintegral $x(q)$ multiply $2^{\lceil5m/4\rceil}$ by a full pole-order monomial in $x,y$. At $B\ge0$ this preserves logarithmicity, and at $B<0$ use $t$.

In the exact minimum $i,j$ are bounded and $0\le k/m\le1/4$. Taking $i=j=0$ reaches either limiting endpoint even if $x(q)y(q)=0$. Thus for each rational $q$
$$
 \lim M_2(m,q)/m
   =-\left(\tfrac54+\tfrac14\min(0,v_2(H_0(q))-\tfrac52)\right)\log2
   =\begin{cases}
     \lambda_2(q)-\tfrac58\log2,&x(q)\ne0,\ v_2(x(q))\le0,\\
     -\tfrac78\log2,&v_2(x(q))>0\ \text{or }x(q)=0 .
     \end{cases}
$$
Opus L178's proposed $-3m/4$ upper endpoint for points far from $O$ fails already at $m=8,q=(-1,1)$, where the answer is $-5\log2$. The scalar stable slope constrains a different optimization.

**Archimedean gap.** Choose an elliptic parameter $z=\int\omega$ on a fixed disc of radius $r_0$ about $O$, so $x=z^{-2}(1+O(z))$. Write $\rho=|z(q)|$ small. On circles centered at $z(q)$ with $2\rho\le r\le r_0/2$, Jensen for the meromorphic $f$ gives mean $\log|f|\ge\log|f(q)|-k\log(r/\rho)$, $k\le m-1$. Integrating with $k/m\le1$ shows that unit mass forces $2\pi|f(q)|^{2/m}\rho^2\log(r_0/(4\rho))\le1$. Conversely use $f=x^j,\ 2j<m$. Its mass is at most $C/(1-2j/m)$ by polar integration at $O$ and compactness elsewhere. For $T=\log^+|x(q)|$ take $j=\lfloor m(1-1/(2+T))/2\rfloor$ near the cusp, and approximate the normalizing scalar from below in $\mathbb Q$. Then $jT/m\ge T/2-O(1)-T/m$. On the complement of a cusp neighborhood a fixed embedded disc radius gives the upper evaluation bound by submean, and constants give the lower bound. These estimates yield, after taking $m\to\infty$ at each $q$, with an absolute error uniform in $q$,
$$
 h_*(E,q;\{O\})=w_q-\tfrac12\log(1+\lambda_\infty(q))+O(1),\qquad
 w_q=\tfrac14 h_{\mathbb P^1}(x(q)^2/2).
$$
Here $|w_q-\tfrac12 h(x(q))|\le\tfrac14\log2$. The multiple $2(-1,1)$ has nonintegral coordinates, so Nagell–Lutz proves $(-1,1)$ has infinite order. Compactness of the real group then gives distinct multiples approaching $O$. The gap is unbounded. This proof uses no numerical elliptic periods. The comparison with the archive disc bound uses the separate fixed-curve comparison with $w_q$. *Disc comparison* *(private archive)*

## 5. From bounded expansions to analytic discs · B4

Let $A=\Gamma(C\setminus\{x\},\mathcal O)$ with its specified order-one tangent frame, for a smooth proper geometric pointed curve of genus $g\ge1$. In the scalar extension the two witnesses $U_a,U_{a+1}$ with $a=2g$ are functions with their only poles at $x$, of degrees $a,a+1$. They generate the function field: the degree of the common subfield extension divides both degrees. The bounded Laurent coefficients give analytic functions on the punctured open unit disc. Their algebraic relation holds there by the identity principle. The affine curve they parametrize can be singular. Its smooth projective normalization is $C$, by the common-subfield argument. Rational inverse functions on the plane model pull back meromorphically, extending through isolated exceptional points by the valuative criterion at the one-dimensional regular local rings. Equivalently use finiteness of normalization and normality of the smooth disc. At zero the pole of $U_a$ forces the value $x$. Away from zero $U_a$ is finite so $x$ is omitted. The induced map $\varphi$ has nonzero derivative of size $|\mu|$ in the prescribed tangent frame, by L48 applied to a field parameter (take a quotient of elements of $A$). This argument needs only the two consecutive orders. [Literal coefficient conditions](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L50)

At a complex place uniformize $C\setminus\{x\}$ by the upper half-plane. The cover associated to the cyclic peripheral subgroup is a punctured disc, with cusp coordinate $q=\exp(2\pi i z)$ after normalizing the peripheral translation. The map from the punctured source disc lifts to this cover because its loop around zero winds once at $x$. At zero the lift has a removable singularity, takes value zero and has derivative $(dq/dX)(x)\mu$ in the source variable, where $X$ records the chosen cotangent frame. Schwarz gives $\log|\mu|\le \log|dX/dq|=c_x$. This proof also applies to real-coefficient maps by complexification.

At a nonarchimedean place a nonconstant map from an open disc into a proper positive-genus curve avoids its minimal skeleton $\Gamma$. Here are the local details used in that assertion. A type-II source point has rational residue curve, so it cannot map to a positive residual genus vertex (finite residual morphism and Lüroth). At a genus-zero interior point of an edge or a skeletal vertex of residual genus zero there are at least two essential tangent directions. At a type-II preimage the map on tangent directions is surjective, via the finite residue-curve map. At most one of these target directions is the image of the outward source direction. Start in an inward direction over another essential direction. Follow a nonbacktracking path in the finite core graph to a positive-genus vertex or around a cycle indefinitely. It lifts in the closed subdisc bounded by the starting type-II point. Indeed a nonconstant analytic curve map is locally finite at interior points, maps an initial edge with positive integral slope, and each next tangent direction has a lift. At a finite limiting edge parameter compactness of the closed subdisc permits continuation. A nonbacktracking lift in a tree cannot return to the starting point. The first alternative hits a forbidden residual genus. The second repeats a target vertex infinitely often with distinct preimages in a compact subdisc, impossible for a locally finite map. Type-III points alone cannot be an exception since the map is open and type-II points are dense on the edge. For good reduction the whole skeleton is a positive-genus vertex. This proves avoidance also in the circular Tate case. The component $B_x$ of the complement through $x$ is an open disc. In a unit-disc parameter $\beta$ on it, Schwarz's coefficient inequality on every smaller radius gives $|d(\beta\circ\varphi)(0)|\le1$. Hence $|\mu|\le R_v(x)=|dX/d\beta(x)|$ with the same normalization of the absolute value on both sides. These estimates are invariant under reparametrization with the frame transformed accordingly. The geometric hypotheses matter. At $g=0$ the literal interval at L49 is $[0,0]$, the unit witness is 1, and on $A=F[X^{-1}]$ every nonzero scaling works. The unmarked affine line has no finite hyperbolic cusp constant here. [Skeleta and residual genera](https://arxiv.org/abs/1404.0279) · [Local degrees and maps of tangent directions](https://arxiv.org/abs/1303.4812)

**Igusa–Clebsch convention.** For the six roots $(0,1,-1,i,-i,\infty)$ take homogeneous determinants $[ab]$. Sum squared bracket products for the perfect matchings (weight 2), for two disjoint triangles (weight 4), and for two triangles with a cross matching (weight 6). For weight 10 take the complete graph. Direct symmetric-group orbit sums with stabilizers $48,72,12$ give $(-40,-80,320)$. The discriminant of $x^5-x$ is $-256$. At a dilation of finite roots by $r^2$, the infinity brackets stay constant and the respective numbers of finite-finite squared brackets are $2,4,6,10$. Thus the values are $(-40r^8,-80r^{16},320r^{24},-256r^{40})$. The smooth odd-prime model has a unit tangent parameter $x^2/y$ at infinity (its derivative in $X=x^{-1/2}$ is a unit). Its formal residue disc gives $R_p=1$, hence all four invariants are integral for every allowed $r=\mu$ at odd $p$. These values depend on the specified root normalization.

## 6. The Bolza curve at 2 · A11

**Stable fibre and radius (proved).** On $C:y^2=x^5-x$ the geometric stable fibre at 2 consists of **two supersingular elliptic curves meeting at one node**. In the frame $X=x^{-1/2}$, with $y\sim X^{-5}$ and $|2|=1/2$, the maximal open disc at infinity has
$$
                              \boxed{R_2(\infty)=2^{1/4}.}
$$
The following argument computes the disc itself. With an extension absolute value raised to the local-degree power, raise the numerical radius to that same power. The bound is also attained in the finite-place `IsDisc` window after a finite coefficient extension.

1. **Compact type.** Over the algebraic closure, rescale $x=\zeta_8 u$ and scale $y$ to obtain $v^2=u^5+u$. Put $s=u+u^{-1}$ and $t_\pm=v(u\pm1)/u^2$. Then $t_\pm^2=(s^2-2)(s\pm2)$; the two elliptic quotients have $c_4=160,\ \Delta=512,\ j=8000$. Their differential pullbacks $ds/t_\pm=(u\mp1)\,du/v$ are independent. Thus the Jacobian is isogenous to their product. Both quotients acquire good reduction with supersingular $j=0$ in residue characteristic 2, by the potential good reduction criterion. The Jacobian consequently has potential good reduction. For a semistable curve its Jacobian has toric rank equal to the first Betti number of the dual graph (the normalization sequence for the generalized Jacobian). Thus the geometric stable graph is a tree. Stability and total genus two leave a smooth genus-two component or two elliptic components meeting once.

2. **A unique invariant point on the base line.** Let $\pi=i-1$, $s=(x-1)/\pi$. The Gauss point $G$ of $s$ is the disc $|x-1|\le2^{-1/2}$. The transformations $x\mapsto ix$ and $x\mapsto(x+1)/(x-1)$ permute the six branch points, so lift to $C$ over the algebraic closure. At $G$ their tangent actions are $s\mapsto s+1$ and $s\mapsto1/s$, since $2/\pi^2=i$. They have no common fixed direction on the residual projective line. Any other Berkovich point lies in a single direction at $G$. Hence $G$ is their unique common fixed point on the base.

3. **Unique point upstairs and its residue genus.** Use $U=1/(x-1),\ Y=yU^3$. Exactly
$$
 Y^2=U+5U^2+10U^3+10U^4+4U^5.
$$
Put $P=\sqrt5\,U+\sqrt{10}\,U^2,\ V=Y-P$. Then
$$
 V^2+2PV=U+(10-2\sqrt{50})U^3+4U^5. \tag{2}
$$
At the base Gauss point $|U|=2^{1/2}$, scale $u=2^{1/2}U,\ v=2^{1/4}V$. The equation is integral and its residual polynomial is
$$
               \bar v^2=\bar u+\bar u^3+\bar u^5=\bar u(1+\bar u+\bar u^2)^2 .
$$
The right side has odd order at $\bar u=0$, so the residue extension has degree two. The fundamental inequality for valuations implies a unique extension of $G$ to the quadratic function field. Its residual field is $k(\sqrt{\bar u})$, of genus zero. If $C$ had good reduction, its unique genus-two vertex would be invariant under both automorphisms and would have to lie over $G$. This contradicts the residue computation. The stable type is therefore the two elliptics. Both are supersingular because their product is the reduction of the Jacobian and is isogenous to a product of supersingular elliptic curves. The midpoint of their skeletal segment is invariant under every automorphism; it too must lie over $G$. The unique point just computed is this midpoint.

4. **Identify the full disc.** On $|U|<2^{1/2}$ the linear term on the right of (2) strictly dominates its higher terms. Also $|P|\le|U|$ and $|2P|<|U|^{1/2}$ for $U\ne0$. Hence $|V|^2=|U|$. Conversely for $|V|<2^{1/4}$ solve (2) for $U$ by iterating
$$
 U\longmapsto V^2+2P(U)V-(10-2\sqrt{50})U^3-4U^5.
$$
On each closed radius $s<2^{1/2}$, $|V|^2\le s$, this maps the $U$-ball to itself and has Lipschitz constant at most $\max(|2V|,|2|s^2,|4|s^4)<1$. The analytic contractions agree on overlaps. Thus the *entire preimage* of that tangent disc at $G$ is the open $V$-disc. Its only boundary point upstairs is the unique point over $G$. Both positive-genus vertices are outside this disc, so its interior misses their segment. Since its boundary is on the segment, it is precisely the complementary component through infinity. There $U=X^2+O(X^4)$, $Y=X+O(X^3)$, hence $V=X+O(X^2)$. Rescaling $V$ to unit radius proves the formula. Using the bounded disc alone without identifying its boundary would give only a lower bound for $R_2$.

**Attainment and a dyadic invariant counterexample.** Over a number field containing the radicals in (2), take the finite normalization of the $u=2^{1/2}U$ projective line over its local DVR. The integral monic quadratic equation in $v=2^{1/4}V$ above has irreducible reduction at the generic point, so the special fibre of the normalization has a unique multiplicity-one component. The normal surface has no embedded special components. The reduction is geometrically integral by the same calculation over $\bar k$. At $u=v=0$ its partial derivative in $u$ is a unit. The local chart is smooth, hence already normal, with completed ring $O[[v]]$ and the section at infinity cut out by $v=0$. The Riemann–Roch lifting and approximation in §7, steps 3–4, now give monic sections with integral coefficients at all orders $k\ge4$ in this very parameter. The change from the original $X$-frame has $\mu=2^{-1/4}$ as a field element, of absolute value $2^{1/4}$. Thus $R_2$ is attained, and the resulting root-normalized invariants are exactly $(-10,-5,5,-1/4)$. In particular the dyadic window permits a nonintegral scaled discriminant.

## 7. What the pole window proves · B5

**Pole orders, every $g\ge1$.** Write $H(x)$ for the Weierstrass semigroup. Riemann–Roch gives precisely $g$ gaps, all below $2g$. Every $n\ge2g+2$ has at least $g+1$ disjoint unordered pairs $\{j,n-j\}$, $1\le j\le\lfloor n/2\rfloor$, counting the middle singleton. Some pair is gap-free, hence $n$ decomposes into two positive nongaps. Thus the *actual* semigroup is generated in orders $\le2g+1$. An ordinary point has gaps $1,\ldots,g$ and minimal generators $g+1,\ldots,2g+1$. A hyperelliptic Weierstrass point has generators $2,2g+1$. In genus one all points have gaps $\{1\}$; in the conventional gap sense there are no Weierstrass points there. The counting proof applies to all intermediate Weierstrass types too. By contrast, if the **only** supplied positive orders are $\ge2g$, the abstract tail $\{0\}\cup[2g,\infty)$ requires every order $2g,\ldots,4g-1$ to generate it by addition. For $g>1$ this tail has $2g-1$ gaps and cannot be the actual semigroup of a genus-$g$ point. Opus's abstract minimality cannot establish optimality of every individual test in the geometric finite-place predicate.

**Finite endpoint.** The scalar span of the image algebra is an algebra. $U_{2g}^2$ is monic of order $4g$ and its coefficients satisfy the ultrametric bound. Thus the two fixed-map predicates for $[2g,4g-1]$ and $[2g,4g]$ are equivalent at a finite place. The same argument respects the divisor evaluations in L178–181. This applies to all point types.

**A shorter finite window, including at non-Weierstrass points (proved).** For geometric pointed inputs over a number field, *any* two bounded monic witnesses of coprime positive orders $a,b$ force bounded monic witnesses at **every** order $k\ge2g$, for the same map $\iota$. In particular $[2g,2g+1]$ suffices. The following proof explains why counting additive generators of the abstract tail overestimates the number of tests.

1. Complete at the finite place, with field $K$, complete DVR $O$, and variable $X$ of the given expansion. Let $f=U_a,\ l=U_b$. Their pole divisors are $a x,\ b x$, and $K(C)=K(f,l)$ by coprimality. Both Laurent series lie in $O[[X]][X^{-1}]$. Set $T=1/f$, so $T=X^a$ times a unit of $O[[X]]$. The homomorphism $O[[T]]\to O[[X]]$ is finite free of degree $a$: reduce successively modulo $T$ using the basis $1,X,\ldots,X^{a-1}$, and use $T$-adic completeness. Distinct leading orders modulo $a$ give uniqueness. Put $B=\operatorname{Frac}O[[T]]$. Within $\operatorname{Frac}O[[X]]$, the composite $B K(C)$ has degree at least $a$ over $B$, since $\operatorname{ord}_X(B^\times)=a\mathbb Z$ and $\operatorname{ord}_X(l)=-b$. Thus it is the whole fraction field. Also $B\otimes_{K(T)}K(C)$ is this field, by its dimension $a$.
2. Normalize $\mathbb P^1_O$, with coordinate $T$, in $K(C)$. This gives a finite proper flat-over-$O$ model $\mathcal C$, by excellence and torsion-freeness. Above the special point $T=0$ the completed finite algebra is the integral closure of $O[[T]]$ in the preceding field. Indeed its local factors are normal by excellence, and their total generic algebra is the field just computed. This integral closure is $O[[X]]$, which is finite and integrally closed. Thus there is a single rational smooth special point there. The closure $P$ of $x$ has ideal $(X)$ in this completion, since $T=X^a$ times a unit and $x$ is the unique generic zero. It is a Cartier section. Every geometric special component maps onto the projective line by finiteness and hence meets that single smooth point. There is only one component and it has multiplicity one. Normality of the surface gives $S_2$, so the special Cartier fibre has no embedded components. The residue field is perfect. The fibre is therefore geometrically integral and has arithmetic genus $g$ by flatness.
3. For $k\ge2g$, $H^1(\mathcal C_s,\mathcal O((k-1)P_s))=0$. This also holds for an integral singular special curve: its dualizing sheaf is torsion-free of rank one and degree $2g-2$. A nonzero section after twisting by $-(k-1)P_s$ would inject $\mathcal O$ into a sheaf of negative degree. Serre duality gives the vanishing. Properness and Nakayama lift the vanishing to $H^1$ over $O$ (use multiplication by a uniformizer). The exact sequence from $(k-1)P$ to $kP$ now lifts any chosen leading coefficient on $P$. Choose 1 in the $X$-frame. The completed local ring gives $X^k f_k\in O[[X]]$ with constant coefficient 1, exactly the desired bound.
4. Descend the witness from $K$ to the specified number field. Choose a monic global pole basis there, using Riemann–Roch. Each of these finitely many basis elements becomes a section of $\mathcal O(kP)$ after multiplying by a suitable power of the uniformizer, since it is already a generic-fibre section. All its Laurent coefficients hence have a common lower valuation bound. Approximate the lower basis coefficients of the $K$-witness by number-field coefficients and keep its leading coefficient exactly 1. The total coefficient error is integral at every order. The resulting function lies in the required scalar span.

One order alone never gives a uniform criterion at positive genus. At *any* point, choose a normalized function $f$ of an available positive pole order $a$. In characteristic zero $t=f^{-1/a}$ is a formal coordinate with prescribed leading term, defined over the number field after making $f$ monic. Substitute $t=\mu X$. Then $\mu^a f=X^{-a}$ passes the single test for arbitrarily large $|\mu|_v$, whereas §5 bounds the full predicate by the finite geometric disc radius. As a concrete hyperelliptic control at an odd $p$, take $y^2=x^{2g+1}-1/p,\ x=X^{-2}$. The order $2g$ witness is $x^g$, but the monic $y$ of order $2g+1$ has coefficient $-1/(2p)$ at $X^{2g+1}$; lower functions are polynomials in $x$ and cannot change it. Thus two is the least number of finite-place tests in a uniform window, and the first two tests of the archive attain it. For a split geometric `IsDivisorDisc` witness the same implication preserves marked evaluations. Indeed the original integral values of $f=U_a$ at the marks put their specializing sections away from $P_s$ over $T=0$. Every lifted section of $\mathcal O(kP)$ evaluates integrally along those sections. In the descent step one may approximate at the finitely many marked evaluations as well.

**An archimedean counterexample at every point type.** A bad coefficient in one square leaves the possibility of another section. Here is a construction excluding all of them. Fix any smooth pointed curve over a number field at an archimedean place, a rational uniformizer $t$, $K=4g,\ N=K+1$, and rational $1/K<a<1/(K-1)$. For each positive nongap $j\le K$, choose a rational pole function $f_j=t^{-j}(1+O(t))$, also $f_0=1$. Use the expansion
$$
                    t=\frac{sX}{1+aX^N},\qquad s>0\ {\rm rational,\ small}.
$$
Relative to the original $t$ frame, the leading-coefficient condition has $\mu=s$. The monic functions $F_j=s^j f_j(t(X))$ converge in Laurent coefficient sup norm to $X^{-j}(1+aX^N)^j$ as $s\to0$. Indeed after multiplying by $X^j$ the normalized analytic factor $t^j f_j(t)$ tends uniformly to 1 on the closed unit $X$-disc, and Cauchy's inequality bounds every coefficient of the difference. For $j<K$ every nonleading binomial coefficient $\binom jh a^h\le(ja)^h/h!<1$. Hence every required order strictly below $K$ has a bounded witness for sufficiently small $s$.

Every monic function of exact pole order $K$ is $F_K+\sum_{j<K,\ j\in H(x)}c_j F_j$. If its coefficients are bounded by one, its coefficients at the pivots $-j$, including 0, uniformly bound the $c_j$. In fact the finite pivot matrix tends to the identity because $N>K$. In the limiting functions no lower row contributes at exponent $N-K=1$, and the top row contributes $Ka>1$. The uniform bound on the $c_j$ makes their combined error tend to zero. For small $s$ *every* alternative monic witness consequently has coefficient of modulus $>1$ at that exponent. Thus dropping $4g$ genuinely weakens the fixed-expansion archimedean predicate even at ordinary points. The same construction with any last order in place of $K$, when the tested orders are available, explains why multiplication alone supplies no archimedean tail theorem. This counterexample concerns the given $\iota$; the height definition has a further existential choice of $\iota$. [Archive window and height](../../statements_only/statements_only/SharpMordellConjecture.lean#L47-L60)

## 8. The conductor is exactly recoverable · B6 and Z5

For $\{0,a,c\}$ with $b=c-a$, the nonvacuous degree $m=3$ has a *unique* monic numerator, namely 1. Set $w=(a-c)z/(a(z-c))$. The exact cubic tensor identity is
$$
 \frac{dw^3}{w^2(w-1)^2}
       =abc\,\frac{dz^3}{z^2(z-a)^2(z-c)^2}.
$$
Let $B_3=\int_{\mathbb C}|w(w-1)|^{-4/3}\,dA
=\pi(\Gamma(1/3)/\Gamma(2/3))^3$. Therefore the unscaled monic mass is $B_3|abc|^{-2/3}$. For primitive integral triples with the fixed frame $t=1/z$ all finite $M_p(3)=0$, and
$$
      \boxed{h_3=M_\infty(3)=\log|abc|-\tfrac32\log B_3,\qquad
      \log\operatorname{rad}|abc|=\log\operatorname{rad}\!\left(B_3^{3/2}e^{h_3}\right).}
$$
The radical is applied to an exact positive integer. The extraction also uses only the global, frame-invariant height. Hence a functional of the exact local profile reproduces the conductor *with zero error*. It need not be continuous. The two raw profiles at $N=9$ and $p=17$ already differ at $m=3$ by $\log(272/72)>\log2$, refuting Opus's literal raw-distance assertion. The upstream checker compares $\log p-\log N$, which omits the extremal integral. [Upstream argument](opus_w16_hasunitmass_polarforms_disc_duality.md#L240-L258) · [Upstream test](../checks/opus_w16_hasunitmass_polarforms_disc_duality_check.py#L748-L776)

**A valid restricted obstruction.** Put the sup metric on the finite normalized coordinates $h_m/m,\ m\ge3$ on the cusp sequence. For $N\le p\le2N$, the profiles differ by $O(1)$ in this metric, uniformly. Indeed write $t=2/m\le2/3$, $\Phi(N)=1+(N^t-1)/t$. Then $\Phi(p)\le2^t\Phi(N)+(2^t-1)(1/t-1)$, and $(2^t-1)/t$ is bounded on $0<t\le2/3$. Now use §2. On the other hand let $N=3^{2^k}$, $k\ge1$, and choose a Bertrand prime $N<p<2N$. Factoring successive differences of squares gives $v_2(N-1)=k+2$. Thus $\operatorname{rad}(N(N-1))\le3(N-1)/2^{k+1}$, whereas $\operatorname{rad}(p(p-1))\ge p$. The log radicals differ by at least $(k+1)\log2-\log3$. No functional with uniformly bounded oscillation on bounded-distance pairs (in particular no Lipschitz functional in this metric) approximates the log conductor to $O(1)$. This regularity hypothesis is essential.

**Gate verdict.** Gate 1 fails for the additive height on the audited nonvacuous families: independent local witnesses and the product formula give the exact place sum. Gate 2 fails for distinguishing conjugate inputs by this scalar: conjugation permutes places, and the area density and absolute values are invariant. A claim about particular oriented classes additionally needs the conjugacy identification of those inputs. Gate 3 has substantive examples in §§2–7. For Gate 4, ordinary base differentiation in $\mathbb F_q(t)$ yields the Wronskian on separable triples. It vanishes on $p$th powers, while every ordinary derivation of $\mathbb Z$ is zero. This obstructs that literal transfer. Gate 5 supplies no necessity or uniqueness theorem for a nonlinear arithmetic Kodaira–Spencer operator. The proposed metrized line, section, functoriality and sign of local contributions need definitions. With the usual degree convention $\widehat{\deg}=-\sum_v\log\|\kappa\|_v$ for a rational section, a sufficient formulation would majorize $M_v/m$ by the **degree contributions**, then bound their sum by the conductor. Its numerical consequence on primitive rational triples is equivalent to abc with epsilon slack. The reverse construction of a section, a uniquely minimal axiom, and a nonlocality theorem do not follow from abc or this equivalence. The exact extractor above also removes the proposed information-theoretic reason for Z5. The atlas rejects a valuation-linear positivity candidate, while its nonlinear screen is explicitly preliminary. [Gates in the audited report](opus_w16_hasunitmass_polarforms_disc_duality.md#L260-L276) · [Atlas rules](../../calibration/ATLAS.md#L51-L73)

## 9. Verification record

The verifier is 21,605 bytes, SHA-256 `93dbb0bd3049c2346126ab50c117ddb51fb8d5802afbf08736a82b6df592b71e`. Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w16_audit_6p4_duality_and_z5_check.py`. Add `--checkpoint FILE` to save after each successful stage and `--resume` to reuse matching sealed receipts. `--stage NAME` selects individual stages. Mathlib is read from the pinned local checkout; `--mathlib ROOT` selects it explicitly. [Independent verifier](../checks/astra_w16_audit_6p4_duality_and_z5_check.py)

| Run | Verified result | Seconds |
|---|---|---:|
| Fresh check with checkpoint | 11/11, exit 0 | 0.954 internal, 1.248 wall |
| `--selftest` | Eight mathematical mutants rejected, selective resume and corrupted-receipt controls pass, exit 0 | 0.195 internal, 0.386 wall |
| Full `--resume` | All eleven sealed stages reused, exit 0 | 0.014 internal, 0.207 wall |

Stage seconds in execution order were `sources 0.026`, `line 0.063`, `cubic 0.013`, `tree 0.016`, `elliptic 0.009`, `cones 0.002`, `lattice 0.002`, `invariants 0.049`, `stable 0.012`, `window 0.077` and `screen 0.663`. Each fresh stage has a 15-second alarm. Four live `tools/check_calibration_atlas.py --screen` calls accepted the scalar slope $5/4$ and the nonlinear extractor as `NOT_YET_REFUTED`. They rejected the valuation-linear gain with `CONSERVATION_COLLAPSE` and using the evaluation slope $5/8$ as the scalar threshold with `WILD_SLOPE_MISMATCH`. The proofs of the infinite-dimensional bounds and the stable fibre are in the report.

| Upstream technical item | Audit outcome |
|---|---|
| A1 | Closed by the pinned tuple definition and scale-invariance lemma. |
| A3 / A13 | Closed for the geometric split pairs under discussion, by arbitrary-rank valuation extension, contraction and the affine differential module. |
| A6 | Closed by a uniform analytic inequality at all $m\ge3$, with explicit constants. |
| A9 | Closed by the exact lattice and evaluation minimum for every $m\ge1,\ q\in E(\mathbb Q)\setminus\{O\}$. |
| A10 | Closed to additive $O_n(1)$ in the height, by a finite tree expression at each degree and a three-mark spacing in the limsup. |
| A11 | Closed geometrically at 2, including attainment in the finite coefficient window after a finite extension. |

## List A · Remaining technical uncertainties

1. At a real place the exact fixed-degree identity uses the archive coefficient field (equivalently its closure in the real topology, here $\mathbb R$). Equality with the unrestricted complex extremum for every real configuration and every degree is open here. The uniform inequalities apply to both.
2. The rational all-triple abc equivalence leaves the unrestricted `ForSplits` converse, its dependence on field degree and discriminant, and the arithmetic section required by Z5 open.
3. The optimal constants in the three-point band and the bounded remainder in the general cluster formula are undetermined. The tree estimates prove the stated uniform error; they do not give an exact area integral at all degrees.
4. The archimedean genus-two cusp constant in the stated frame, the minimal field and node thickness for stable reduction, and the effect of changing the archimedean window **after optimizing over all** $\iota$ are undetermined here.
5. A common foundational definition of the integers accounting for the 41 archive statements is open. The identities above constrain the proposed architecture on its specified curves.

## List B · New high-impact load-bearing claims

1. **Exact conductor extraction.** On primitive rational triples $B_3^{3/2}e^{h_3}=|abc|$. The unrestricted blindness lemma is false. Bounded-oscillation approximation in the normalized sup metric is impossible.
2. **Genus-zero duality and mass bounds.** Finite contributions equal $m\log D_v$ in every rank, simultaneously attainable by a single rational $d\log$ witness. The exact real-place formula and $2\pi\Phi_m\le J_m\le72\pi e\,\Phi_m$ give the two-sided law and restricted abc equivalence.
3. **General cluster law.** At every nonvacuous degree $|\log J_m-\log T_m|\le\log C_n$. At infinite degree the loss is $\tfrac12\log(1+\log(H/\tau))+O_n(1)$ for any split rational configuration.
4. **Exact wild elliptic lattice.** The coefficient of $x^iy^j(x^2+2)^k$ has least allowed valuation $\lceil(5m-2i-5j-10k)/4\rceil$ in the stated basis. The stable-in-degree evaluation corrections are $5/8$ or $7/8$ in units of $\log2$. The genus-one archimedean loss is unbounded on rational multiples.
5. **Bolza geometry.** The stable fibre is two supersingular elliptics. The attained radius $2^{1/4}$ at infinity gives scaled invariants $(-10,-5,5,-1/4)$ at 2. The four polynomial invariants are integral at all odd primes in the specified disc normalization.
6. **Corrected uniform window.** At a finite place two coprime bounded pole orders force every order $\ge2g$ on the geometric pointed curve. The initial pair $[2g,2g+1]$ works, and a single order can fail at every point type. At an archimedean place the fixed-map test at $4g$ is genuinely independent.
