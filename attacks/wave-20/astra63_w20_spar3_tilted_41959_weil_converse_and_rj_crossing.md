# W20 · Analytic sparring 3 — tilted tails, a missing period, and jets across the first zero

**Decision.** The tilted absolute-divisor method still exceeds the proposed streaming range, even allowing a real split and log-Gaussian smoothing. The virtual doublets pass meromorphic reciprocity, but fail a single modular period and a single fourth-power endpoint test. The two-block quotient jet detects **excess zeros**, not poles. The complementary one-block target detects poles. Both small fields are computed through order 255 (256 rows), without assuming holomorphy of the quotient.

Research pin `84e3290e9948d1fb959779f493ab54b0171a58b2`. [Standalone checker](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py); [field and local proofs](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L133-L180); [previous counterfamilies](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L79), [jet law](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L80-L123), [P factors and transfer](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L149-L181), [untilted frontier](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L266-L321). All analytic uses of functional equations, finite order and strip growth below are for identified Hecke or zeta functions, or explicitly indicated meromorphic identities. No self-square positivity, ERH or conjectural automorphy is assumed.

## List B — Proved / certified load-bearing claims

### B1. 41959: an exact continuous optimum, not a search over a tilt grid

Let $Z=\zeta$, $B=\zeta_K$ for the quintic, $U=B/Z=L_4$, $T=L_5$, $P=L_{3_a}L_{3_b}$. The last two are induced from a nontrivial cubic line on $A_4$ and the sign on $D_5$. For $h=x^5-x^4-18x^3-15x^2+13x+3$ the [discriminant and type checks](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L637-L649) give five real roots, discriminant $p^2$, $p=41959$, good 5- and 3-cycle witnesses, two simple and one triple linear factor at $p$. The index is one (otherwise field discriminant one), so $D=I=C_3$ there. Averaging characters gives fixed dimensions $1,1,2,1$ in $3_a,3_b,4,5$. Thus $T,P$ have absolute conductor $p^4=3099563348128097761$, **root** conductor $q=p^2=1760557681$, all even shifts and sign $+1$ (also from the sextic and degree-twelve zeta ratios). Write $d=5,6$ respectively, $A=q\pi^{-d/2}$, $s=\rho_1=1/2+it$ and $S=|A^s\Gamma(s/2)^d|$. All cutoff comparisons use the entire certified ordinate interval of B6.2.

**Class and cost.** Bound the error in the *finite* $L$-value, not the exponentially small completion. Use the two reflected theta integrals, $|a_m|\le d_d(m)$, rotate each Gaussian before taking absolute values and extend to a full positive moment $r$ with Rankin parameter $1<\sigma<r$. Use a common inclusive cutoff $X$, or equivalently minimize the **larger** of two cutoffs. Allow independent real $r,\sigma$ per side, a real log split $a$, an exponential tilt $b$ and the mixtures below. The table is the exact first integer giving **strict** error $<10^{-j}$ in this class, not the first nonzero partial sum or a universal complexity bound.

The multiplicative convolution of $d$ copies of $2e^{-\pi x^2}$ has Mellin transform $\pi^{-dw/2}\Gamma(w/2)^d$. Multiply the completion by $e^{(a-ib)(w-1/2)}$, $|b|<\pi d/4$. On the direct side this replaces $x=my/q$ by $xe^{-a}$ and rotates each Gaussian to $2\exp(-\pi e^{i\theta}x^2)$, $\theta=2b/d$, with outer modulus $e^{-a/2}$. The reflected side negates both parameters. This follows by the Mellin transform of the rotated Gaussian; absolute convergence on the exterior lines and Stirling decay $e^{-(\pi d/4-|b|)|\Im w|}$ times a polynomial justify inversion and shifting. Reflection uses the **whole** entire completion, not the truncated polynomial. In both sides the normalization at $s$ costs $e^{-bt}/S$. The weight has modulus $y^{1/2}$ on $y\ge1$. Majorize by $y^r$, extend to $y>0$ and use $\sum_{m>X}d_d(m)m^{-r}\le X^{\sigma-r}\zeta(\sigma)^d$. Each side costs at most

$$
 \frac{A^r\Gamma(r/2)^d\zeta(\sigma)^d X^{\sigma-r}}{S}
 \exp\{\pm a(r-1/2)-bt\}\cos(2b/d)^{-dr/2}.
$$

Unequal rotations with the same sum cannot improve this, by concavity of $\log\cos$ on the allowed interval. The exact minimizing tilt is $b=(d/2)\arctan(t/r)$, since the log derivative is $r\tan(2b/d)-t$. The **net log gain** is

$$
 D(r)=\frac{dr}{4}\log(1+t^2/r^2)-\frac{dt}{2}\arctan(t/r).
$$

Thus the apparent gain close to $e^{-\pi dt/4}$ is not free: the real moment diverges at the limiting angle. For example at the displayed unit-budget $T$ witness $b\simeq1.21172$, the exponent $-bt$ is about $-17.13$ but the net change is only $-8.92$.

| Function | $j$ | $r$ witness (abbreviated) | $\sigma$ witness | $b$ | $D(r)$ | Exact $X$ |
|---|---:|---:|---:|---:|---:|---:|
| $T$ | 0 | 26.842361 | 1.179491 | 1.211717 | −8.915537 | 82,066,022,260 |
| $T$ | 2 | 29.150247 | 1.178385 | 1.128721 | −8.259647 | 97,447,537,812 |
| $T$ | 12 | 39.940053 | 1.174050 | 0.850359 | −6.128433 | 195,150,501,947 |
| $P$ | 0 | 25.516876 | 1.206763 | 1.517581 | −11.207496 | 156,387,932,106 |
| $P$ | 2 | 27.485242 | 1.205464 | 1.424985 | −10.467550 | 187,626,542,019 |
| $P$ | 12 | 36.681483 | 1.200288 | 1.103406 | −7.978893 | 397,006,377,959 |

**Proof of sharpness.** Set $F(r)=r\log A+d\log\Gamma(r/2)+D(r)$, $G(\sigma)=d\log\zeta(\sigma)$. $G$ is strictly convex by variance of $\log m$. Since $\psi'(x)=\sum_{j\ge0}(x+j)^{-2}>1/x$,
$$
 F''(r)=d\psi'(r/2)/4-dt^2/(2r(r^2+t^2))>dr/(2(r^2+t^2)).
$$
At $X$ the [full rational witnesses](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L513-L555) make $\log(2\cdot10^j/S)+F(r)+G(\sigma)-(r-\sigma)\log X$ negative. At $L=\log(X-1)$ relax to independent $r,\sigma>1$. For each of $F-rL,G+\sigma L$, both values at offsets $\pm2\cdot10^{-8}$ exceed the central value. Convexity traps the minimum inside; reflection about the center lower-bounds it by twice the center minus the larger neighbor. Adding these lower bounds gives **positive** log margins (all $>6\cdot10^{-12}$). Only the witnesses are numerical proposals. No discretization assertion, derivative rounding or comparison of rounded roots is used.

**Asymmetry and smoothing.** Still at $X-1$, optimize even the two tilts independently as a relaxation. Suppress the common optimized $G$ factor. With $u$ the signed split, put
$$
 E(u)=\inf_{r>1}\exp(F(r)-rL+u(r-1/2)).
$$
For $|u|\ge2\log 2$, the expensive side alone is $\ge2E(0)$. Otherwise both minimizers have $r>6$: the checker shows $F'(6)<L-2\log2$ using $\psi(3)=3/2-\gamma<1$, and $F'$ grows to infinity. Differentiating at the unique minimizer yields $E''/E=(r-1/2)^2-1/F''(r)>0$. Indeed $(r-1/2)^2 dr/(2(r^2+t^2))$ is increasing for $r\ge6$ and exceeds one at 6. Thus $E(u)+E(-u)\ge2E(0)$. This proves the lower comparison for arbitrary real splits; monotonicity for the actual admissible $r>\sigma$ covers every smaller cutoff. Equality of the relaxation at the successful witness is unnecessary: use the same tilt and parameters with $a=0$ on both sides.

This also excludes improvements by a complex mixture $\int e^{(a-ib)(w-1/2)}d\mu(a,b)$ **when the triangle inequality is taken over the mixture**. Assume the relevant absolute moments and contour interchanges exist (e.g. compact tilt support inside the strip and all exponential moments in $a$), with nonzero multiplier at $s$. Its modulus there is at most $\int e^{bt}d|\mu|$. Even optimizing the majorant separately for each atom, the normalized bound is no smaller than the infimum for a single atom. This includes real Gaussian log smoothing $e^{\lambda(w-1/2)^2}$, $\lambda\ge0$, by the normal moment formula. For an unshifted Gaussian multiplier evaluated by positive moments the extra factor is $e^{\lambda((r-1/2)^2+t^2)}$. This argument does not bound a calculation retaining cancellations inside that mixture.

**Sharper $P$ bound with the earlier arithmetic ledger.** As a separate class use the [previously certified mass](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L226-L244) $\sum_{m>N}|a_m|/m^2\le98650854/N^2$ at $N=90000000$. For $X\ge N$ replace $G$ by the log of that bound and fix $\sigma=2$. The same convexity and split proof works on $r>2$. The sharp inclusive cutoffs for $j=0,2,12$ become **108,417,958,794; 135,144,160,291; 319,830,596,819**, respectively. In particular even the $10^{-2}$ arithmetic-ledger improvement from 201,829,330,327 is far from the target. This does not minimize over all possible coefficient estimates. Supplementary replay using the standalone checker in the import path, distinct from its self-test (the old mass is an input, not recomputed):

```python
from astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check import *
t=bracket(rat(GAMMAS[0])); L=2*lni(41959)-3*LNPI
c=lni(2*98650854)-2*lni(90000000)-L/2-6*modulus(gamma((HALF+I*t)/2)).log()
def F(r):return L*r+6*gamma(r/2).log()+3*r/2*(1+(t/r)**2).log()-3*t*angle(t/r)
for j,X,r in [(0,108417958794,'21.8152336662374763'),
              (2,135144160291,'24.0025863446336003'),
              (12,319830596819,'33.829315423235674')]:
    r=rat(r);h=rat('2e-8');a=c+j*lni(10);l=lni(X-1)
    pos((r-2)*lni(X)-F(r)-a)
    v=[F(y)+a-(y-2)*l for y in (r-h,r,r+h)]
    for w in (v[0],v[2]):pos(w-v[1]);pos(2*v[1]-w)
    pos(l-2*LN2-L-3-3*ONE/2*(1+(t/6)**2).log())
    print(j,X)
```

### B2. A wall even before taking moments

Consider the **positive envelope itself**: sum $d_d(m)$ times the absolute rotated integrands on $y\ge1$, divided by the same normalization. Even without any Rankin or moment overestimate, this envelope is $>1$ for every cutoff through **25 billion** for $T$ and **40 billion** for $P$. This is a lower bound on a proposed *upper bound*, not on the signed remainder.

For any split, on one side $y'=ye^{\mp a}$ ranges over a set containing $[1,\infty)$; the factor $e^{\mp a/2}$ cancels under this substitution. For unequal angles rescale each integration variable by the square root of its cosine divided by the square root of their geometric mean; the product and Haar measures are unchanged. Their geometric mean is at most the cosine of the average, so the uniform angle is the favorable case. Write $X_0$ for the specified cutoff and take $X_0<m\le1.03X_0$, $1\le y'\le1.03$. With $H_K=\sum_{k\le K}1/k$, the total divisor mass here is at least $M=.03X_0 H_K^{d-1}-K^{d-1}$: fix the first $d-1$ factors in $[1,K]$ and count the last one by interval length minus one. Put $x_i=(my'/q)^{1/d} e^{v_i}$ and $v_d=-\sum_{i<d}v_i$. Restrict $|v_i|\le h$ for $i<d$. Convexity gives the maximum of $\sum e^{2v_i}$ at a vertex; as a function of the number of plus signs it is convex there too. The larger endpoint is $(d-1)e^{-2h}+e^{2(d-1)h}$ (use $\sinh(kx)\ge k\sinh x$). Hence a lower bound for the log envelope is
$$
 d\log2+(d-1)\log(2h)+\log\log(1.03)+\log M-\log S
 -\sup_{|\theta|<\pi/2}\{C\cos\theta+(dt/2)\theta\},
$$
$$
 C=\pi(1.03^2 X_0/q)^{2/d}((d-1)e^{-2h}+e^{2(d-1)h}).
$$
The [checker](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L557-L569) upper-bounds the concave supremum by the value at $\theta_0$ plus $\pi$ times the absolute derivative there. For $(d,h,K,\theta_0)=(5,.08,100,.7987381),(6,.07,50,.8251239)$ the certified log lower bounds exceed **1.1453** and **0.1806**, respectively. The same pointwise-mixture argument applies. Thus simply streaming the same weights or refining the moment optimization does not bring this proof into the suggested $10^{10}$-index range. No full 41959 sum was attempted. A smaller *actual-coefficient* mass, a bound retaining oscillatory cancellation, a different fast summation or a nonvanishing argument outside this class could change that result.

### B3. Exactly which reciprocity fails: an interior period at conductors 1 and 5

Write $V_D=\chi_D(\chi_{-3}+\chi_{13}+\chi_{-39}-1)$ for $D=1,8$ ($\chi_1=1$), $N=(39D)^2$, $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. For a primitive $\eta$ the finite series is the product of the three primitive $L(s,(\chi_{Dd}\eta)^*)$ for $d=-3,13,-39$ divided by $L(s,(\chi_D\eta)^*)$. This is a single Brauer family. On the biquadratic quotient every nonidentity element has trace $-2$ and the identity trace 2. Restrictions to cyclics are two copies of a line, and the two bad decomposition groups are cyclic since $(13/3)=(-3/13)=1$. Scalar twisting preserves local genuineness. At good primes the denominator is $(1-\sigma_p X)^2$, $\sigma_p=\pm1$, and $|a_m|\le d_2(m)$. The untwisted infinity type is twice odd. The primitive Dirichlet functional equations, including those for ramified products after primitivization, all hold after multiplication and division; the untwisted sign is $+1$. This is finite-order **meromorphy**, not a finite set of poles. See [the CRT and twist calculation](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L11-L79).

#### Two actual modular substitutions, not two numerator differences

Define the odd real-analytic eigenfunction on the upper half-plane
$$
 F(x+iy)=\sqrt y\sum_{n\ge1}a_n K_0(2\pi n y)\sin(2\pi n x).
$$
It is 1-periodic and has eigenvalue $1/4$ for the positive hyperbolic Laplacian, by the Bessel equation. All differentiations on compact sets are allowed by exponential decay. For the vertical line at $l/q$ put
$$
 u=q\sqrt N\, y,\qquad D_{q,l}(u)=(q\sqrt N)^{1/2}(2/\pi)y F_x(l/q+iy).
$$
Then in $\Re s>1$
$$
 \int_0^\infty D_{q,l}(u)u^{s-1/2}\,du/u
 =(q\sqrt N)^s\Gamma_{\mathbb R}(s+1)^2 A^+_{q,l}(s)=:\mathcal A_{q,l}(s),
$$
where $A^+$ uses $\cos(2\pi n l/q)$. Indeed $\int_0^\infty K_0(x)x^{s+1}dx/x=2^{s-1}\Gamma((s+1)/2)^2$ (integrate its Gaussian integral representation); the prefactor $2/\pi$ removes the remaining constant. The divisor bound gives absolute interchange.

Use $(q,l,l')=(1,0,0)$ and $(5,1,4)$ for $V_1$ or $(5,1,1)$ for $V_8$. Here $Nll'\equiv-1\pmod q$. In projective matrix notation
$$
 M=\begin{pmatrix}(Nll'+1)/q&l'\\Nl&q\end{pmatrix}
 \underbrace{\begin{pmatrix}0&-1\\N&0\end{pmatrix}}_{W_N},\qquad
 Mz=l'/q-\frac{1}{Nq^2(z-l/q)}.
$$
The first matrix belongs to $\Gamma_0(N)$. On this geodesic $u\mapsto1/u$, and the horizontal derivative has the negative of the height ratio as multiplier. The modular law with the expected odd Fricke sign $F(Mz)=-F(z)$ would therefore give $D_{q,l}(u)=D_{q,l'}(1/u)$. **This law is tested, not assumed.**

Here is a polar distribution that needs no simultaneous global contour shifts through unknown poles. For $0<u<1$ let $\Delta_{q,l}=D_{q,l}(u)-D_{q,l'}(1/u)$. Its Mellin pairing continues as
$$
 \mathcal A_{q,l}(s)-\int_1^\infty
 [D_{q,l}(u)u^{s-1/2}+D_{q,l'}(u)u^{1/2-s}]\,du/u.
$$
The subtracted function is entire by exponential decay. Thus the polar part is **exactly** that of $\mathcal A$. Locally at a simple pole the functional on holomorphic test germs $\varphi$ is $\operatorname{Res}_{s_0}(\varphi\mathcal A)=R_q\varphi(s_0)$. Equivalently the polar summand in the half-line pairing is represented by $R_q u^{1/2-s_0}$ on $(0,1)$. This does not assert an absolutely convergent sum over all poles.

For $D=1$ use $s_0=\rho_1$; for $D=8$ use $1/2+it_8$ with $|t_8-4.8999739970070365010383048991965160161023988|<10^{-35}$. In both cases $L(s,\chi_D)$ has a **simple** zero there, all three numerator factors are nonzero, and all three primitive mod-5 denominator twists are nonzero. Hence no nonprincipal twist has a pole there. Separating the multiples of 5 and averaging the units leaves the untwisted multiplier $1-5(1-\sigma_5 5^{-s})^2/4$, not just the principal contribution on units. Thus
$$
 R_1= (39D)^{s_0}\Gamma_{\mathbb R}(s_0+1)^2
 \frac{\prod_{d\in\{-3,13,-39\}} L(s_0,\chi_{Dd})}{L'(s_0,\chi_D)},\quad
 R_5=\kappa R_1,\quad
 \kappa=\frac{10\sigma_5-5^{s_0}-5^{1-s_0}}4,
$$
with $\sigma_5=-1,+1$ respectively. The expression for $\kappa$ is reflection-invariant. $R_1$ is pure imaginary by conjugation and the sign-$+1$ FE, and $\kappa$ is real. The [disk computation](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L571-L630) gives the following centers, **each within $10^{-10}$** including display rounding:

| $D$ | $\kappa$ | $\Im R_1$ | $\Im R_5$ | $\Im(R_5-R_1)$ |
|---:|---:|---:|---:|---:|
| 1 | −1.6879268634 | −0.0000000538 | 0.0000000909 | 0.0000001447 |
| 8 | 2.5360193780 | −0.0070256264 | −0.0178171246 | −0.0107914982 |

Thus even the **difference across conductors** retains an explicit nonzero principal part in these natural coordinates. By contrast the within-5 numerator differences kill it. Meromorphic paired FEs are compatible with the residues; a residue-free modular pairing is not. The example does not rely on inventing a pole-free vertical growth estimate for a reciprocal.

**Minimal coprime comparisons.** In fact at *every* prime $q\nmid N$ the average over all $l\in(\mathbb Z/q)^\times$ has polar coefficient
$$
 \kappa_q R_1=\frac{2q\sigma_q-q^{s_0}-q^{1-s_0}}{q-1}R_1.
$$
The average of the cosine is $1$ on multiples of $q$ and $-1/(q-1)$ otherwise. This proof does not need regularity of *any* other twist. On the line $|\kappa_q|\ge 2\sqrt q/(\sqrt q+1)>1$. Thus even this trace minus the untwisted channel has a nonzero residue; the smallest distinct coprime denominators paired with 1 are 2 for $V_1$ (no primitive character at 2) and 5 for $V_8$. No new primitive twists are required to expose the failure.

**How little extra is sufficient?** No number of further *meromorphic* twisted FEs can rule out these families: they already satisfy all of them. One untwisted residue-free Mellin test at this point suffices; a comparison using two distinct conductors is not minimal. More structurally, given the displayed periodic eigenfunction and divisor bound, **one additional period**, invariance under $W_N\bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)W_N^{-1}=\bigl(\begin{smallmatrix}1&0\\-N&1\end{smallmatrix}\bigr)$, already fails. Indeed it would make $F(W_N z)$ 1-periodic. This eigenfunction grows at most polynomially for $0\le x\le1$, $y\to\infty$: the transformed height is comparable to $1/(Ny)$ and the original sum is polynomially bounded at small height by the divisor bound and the logarithmic and exponential bounds for $K_0$. Its nonconstant Fourier modes must be multiples of $\sqrt y K_0(2\pi |n| y)$, since the other solutions grow exponentially. Comparing with the coefficients at $y=1$ proves exponential decay also after horizontal differentiation for $y\ge2$ (the ratios are $O(e^{-2\pi|n|(y-1)})$). The constant terms $\sqrt y,\sqrt y\log y$ disappear under that derivative. On the imaginary axis the chain rule now gives exponential decay in $1/u$ for $D_{1,0}(u)$ at zero, contradicting $R_1\ne0$. This argument does not even need a Fricke eigenvalue. It is a minimal count of **new periods in this test**, not a claim that one generator gives a full converse theorem.

### B4. A single endpoint separates the virtual class

**Theorem.** Let $V$ be an integral virtual character of a finite group, of degree two and genuine on every cyclic subgroup. Let $\delta=\det V$ (the quotient of the positive and negative determinants, a genuine line). Then
$$
 \langle\operatorname{Sym}^4 V\otimes\delta^{-2},1\rangle\ge0,
$$
with equality **if and only if** $V$ is a genuine irreducible doublet with irreducible symmetric square. Consequently for a finite Galois quotient **regularity at 1 alone** of this determinant-normalized fourth power excludes every nongenuine example. No fifth power or twisted functional equations are needed for that separation.

*Proof.* Write $X=V\bar V$ and $m=\mathbb E X=\|V\|^2$. Cyclic genuineness gives two unit eigenvalues $\alpha,\beta$ at each element, so $0\le X\le4$, $X=2+\alpha/\beta+\beta/\alpha$. The normalized fourth power equals $X^2-3X+1$ pointwise. Here $m$ is an integer in $[1,4]$. For $m\ge3$ Jensen gives $m^2-3m+1>0$. If $m=1$, integrality and degree force a genuine irreducible; $X=1+\delta^{-1}\operatorname{Sym}^2 V$. The mean in question is $\|\operatorname{Sym}^2 V\|^2-1$, proving this case.

For $m=2$, $\mathbb E X^2$ is integral and strictly larger than 4 (the identity has $X=4$). **The apparent equality case 5 is impossible.** It would give $\chi=X-2$ of norm one and degree two, so a genuine irreducible. The identity $\chi(g^2)=\chi(g)^2-2$ from the eigenvalue ratios forces $\det\chi=1$. Its invariant alternating form and irreducibility make it quaternionic. But $X$ is a virtual **real-form** character: writing $V=A-B$, each endomorphism representation has the real form of Hermitian endomorphisms with an invariant metric, and $A\bar B+B\bar A$ is a representation plus its conjugate. Thus every quaternionic constituent has even multiplicity in $X$ (on its multiplicity space a real structure induces an antilinear operator squaring to $-1$, hence even complex dimension). This contradicts $X=2+\chi$. So $\mathbb E X^2\ge6$, giving the assertion. This is an integrality and real-structure argument, not a positivity hypothesis on orders at unknown zeros.

By Brauer induction and the endpoint theorem for finite-order Hecke characters, the order at 1 is the negative of this trivial multiplicity, including for virtual characters. For determinant one the extra test is untwisted; over $\mathbb Q$ with arbitrary finite determinant it is among **all** Dirichlet twists. Thus there is no nongenuine $V_{\rm sym}$ satisfying the indicated all-twist fourth-power condition. Untwisted fourth-power regularity for an arbitrary determinant is not the hypothesis. For both counterfamilies, $\operatorname{Sym}^4 V_D=5\cdot1$, $\operatorname{Sym}^5 V_D=3V_D$ by their scalar cyclic restrictions, so the former has a pole of order five at 1, the latter of order three at the respective interior witness.

For a faithful determinant-one binary icosahedral doublet the symmetric square is a triplet, fourth power the five and fifth power the spin six. For instance the two-eigenvalue recurrence $S_{j+1}=V S_j-S_{j-1}$ gives traces of the fourth on projective classes $1,2,3,5$ equal to $5,1,-1,0$, and fifth trace zero at projective orders two and three, $\pm6$ at the center and of modulus one at order five (squared norm $(72+48)/120=1$). The spin six is induced by an order-four line of the index-six subgroup, not $2_a+4_s$; see [the induction audit](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L9-L14). The five and six have nontrivial Hecke realizations remaining nontrivial under all scalar twists over $\mathbb Q$: triviality after restriction would mean the induction contains a line, impossible for these irreducibles. **Correction to the premise:** $1\oplus3_a$ itself is not entire at 1 and cannot be a single monomial induction (there is no index-four subgroup of either perfect group; an action would map to solvable $S_4$). The endpoint theorem separates virtual pretenders; it cannot rule out an interior pole of an already genuine doublet.

### B5. Meromorphic jets: which inequality of orders?

In this section functions are translated by $s=2+z$. Let $f=s(s-1)\Lambda_Z(s)$, $H_B=s(s-1)\Lambda_B(s)$, $g=\Lambda_U(s)=H_B/f$, and $g_P=\Lambda_P(s)$. Both pole-removed zetas and $g_P$ are entire of order at most one; $f(0)=\pi/3$. No analytic extension of the Taylor series for $g$ past its first pole is assumed. In the notation below $T_n(v)$ is lower triangular coefficient convolution by $v(R_n z)$ modulo $z^n$, $R_n=\lceil\sqrt n\rceil$. Write $\beta_n(A,B;h)$ for the smallest Euclidean norm of the concatenated coefficient vectors giving target $T_n(h)e_0$ with blocks $T_n(A),T_n(B)$; a zero column may be omitted.

**Exact dichotomy.** Left multiplication of the *whole affine system* by $T_n(f)$ is invertible, even if $g$ has poles. Hence for every $n$
$$
 \beta_n(f,g;1)=\beta_n(f^2,H_B;f),\qquad
 \beta_n(f,0;H_B)=\|T_n(g)e_0\|_2.
$$
At a zero $w$ of $f$ let $m=\operatorname{ord}_w f>0$, $l=\operatorname{ord}_w H_B$. With $\inf\varnothing=\infty$, define $\rho_+=\inf_{l>m}|w|$ and $\rho_-=\inf_{l<m}|w|$. Then
$$
 \boxed{\lim\frac{\beta_n(f,g;1)^{1/n}}{R_n}=1/\rho_+,\qquad
 \lim\frac{\|T_n(g)e_0\|_2^{1/n}}{R_n}=1/\rho_-.}
$$
Thus a pole alone produces **no** two-column obstruction. Even if there is a nearer pole, a further shared zero still sets the first rate. Equal orders affect neither rate. For $f=1-z$ and $H_B=1,1-z,(1-z)^2$ the ordered pairs of limits are $(0,1),(0,0),(1,0)$; the checker tests the relevant polynomial divisibilities. The same first law for $g_P$ uses ordinary common zeros. This result extends to a quotient $g=H/D$ of order-at-most-one entire functions with $D(0)\ne0$: clear to $(fD,H;D)$, and the local criterion is $\operatorname{ord} f>0$ **and** $\operatorname{ord} g>0$.

*Proof of the law, including the limit rather than a limsup.* For entire inputs $A,B,h$ of order at most one, $A(0)\ne0$, take the nearest defect $\operatorname{ord}h<\min(\operatorname{ord} A,\operatorname{ord} B)$ at distance $\rho$. On each closed disk of radius $r<\rho$ work on a slightly larger defect-free disk. At a zero of $A$ of order $m$, if $B$ has order $k<m$, polynomially interpolate $h/B$ after cancellation to order $m-k$ (match modulo the corresponding power). Otherwise no condition is needed. This gives a polynomial $b$ with $a=(h-Bb)/A$ analytic on the smaller disk. Cauchy supplies an upper bound $C_r\sqrt{2n}\max(1,(R_n/r)^{n-1})$. For a finite defect $w$ of target order $j$, the scaled residual of a minimizing pair vanishes to order $n$ at zero but its $j$th derivative at $w/R_n$ equals $R_n^j h^{(j)}(w)\ne0$. On the unit circle its norm is at most $e^{o(n)}(1+\sqrt{2n}\beta_n)$, by order at most one and $R_n=O(\sqrt n)$. Cauchy and the differentiated geometric tail multiply this by at most $O_j(n^j)(|w|/R_n)^{n-j}$ at that interior point for all large $n$. This forces the matching lower limit. Apply the criterion $m<\min(2m,l)$ for the first array and $l<m$ for the second. It works at multiple zeros and makes no assumption about distances between unrelated zeros.

A finite defect gives $\log\beta_n=\tfrac12n\log n-n\log\rho+o(n)$. A fixed linear saving cannot prove infinite radius. The exact infinite-radius condition here is $\liminf (\log\beta_n/n-\log R_n)=-\infty$. A fixed improvement in the coefficient of $n\log n$ on an unbounded subsequence suffices. On the **single** quotient column the fixed improvement is also necessary for absence of poles in this setting: if $H_B/f$ is entire it has order at most one. To see the growth bound, Jensen gives $\operatorname{mean}\log^+(1/|f|)\le\log^+ M_f(r)-\log|f(0)|$ on circles avoiding zeros. Add $\log^+ M_{H_B}(r)$ and use the Poisson majorant of $\log^+|H_B/f|$ on the half disk (kernel $\le3$). Taking $r$ between $2R_n$ and $3R_n$ bounds the scaled column norm by $\sqrt n\exp(o(n))$. Thus the one-block saving is **equivalent** here to holomorphy; it is not a new a priori bound. The same necessity is not asserted for the two-column problem; see the [separation and near-collision examples](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L92-L123).

### B6. Actually crossing the first zero: 25 certified logarithms

For the two controls use $K$ defined respectively by $x^5-x^4+2x^2-2x+2$ and $x^5+2x^3-4x^2+6x-4$. Labels 136 and 536 are the **square roots of the field discriminants** $\sqrt{|D_K|}$, not the conductor of $P$ or $|D_K|^{1/5}$. For 536 the polynomial discriminant is $1072^2$ and the index is two. In both cases complex conjugation is a double transposition. All normalizations are literal: $\Lambda_L=q^s\Gamma_{\mathbb R}(s)^{d-o}\Gamma_{\mathbb R}(s+1)^o L(s)$, with $q$ the root conductor, including the constant $\pi^{-o/2}$. No fitted column rescaling.

Each displayed number $v$ denotes the interval **$[v,v+10^{-7}]$ in natural log**, rounded down on the left. The first column uses only $f$ for target 1. The others are the two-block target-1 norms; the quotient columns use the identical feasible sets from B5.

| $n$ | $R_n$ | $\log\|T_n(f)^{-1}e_0\|$ | $P$, 136 | $U$, 136 | $P$, 536 | $U$, 536 |
|---:|---:|---:|---:|---:|---:|---:|
| 196 | 14 | 5.1780909 | 5.1538319 | 5.1729020 | 5.1403543 | 5.1671744 |
| 197 | 15 | 15.2553047 | 10.4098961 | 12.6879005 | 9.7700701 | 11.5189115 |
| 225 | 15 | 16.7553613 | 11.5289917 | 14.1809959 | 10.6340703 | 12.9378179 |
| 226 | 16 | 31.0324682 | 19.1252106 | 24.6844449 | 17.2014143 | 22.0859608 |
| 256 | 16 | 34.5807724 | 21.8421432 | 28.2100616 | 19.3965552 | 25.4582514 |

The first crossing is **196 to 197**, since $14<\sqrt{9/4+t^2}<15$; $R_n>15$ starts at 226. At 256 adding $P$ saves more than 12.73 and 15.18 log units, respectively; adding the quotient saves more than 6.37 and 9.12. The jumps also reflect the discontinuous metric. These are not estimates of the leading asymptotic coefficient. The required local Taylor horizon is exactly degrees $0,\ldots,n-1$ (0 through 255 at the largest size); no higher unknown jet is used. The following are sufficient **Dirichlet** horizons, not claimed minimal.

#### B6.1. Arithmetic and contour certificate

For a denominator write $[i_1,\ldots,i_k]=\prod_j(1-X^{i_j})$. At a good prime the number of fixed letters is $5,1,2,0$ for $1,2A,3A,5A/B$. In that order the $B$ denominators are $[1,1,1,1,1],[1,2,2],[1,1,3],[5]$; the $P$ denominators are $[1,1,1,1,1,1],(1-X^2)^2(1+X)^2,[3,3],[1,5]$. At 2 use $[1,1]$ for $B$ and 1 for $P$; at 17 or 67 respectively use $[1,2]$ and $(1+X)^2$. These follow from the permutation and two rotation representations: the wild inertia groups at 2 are $I_0=I_1=V_4$ then trivial, giving no triplet invariants and cost 6 in each triplet, while at the odd bad prime the two invariant lines have Frobenius $-1$. See the [local index and inertia proof](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L145-L180) and [triplet ledger](astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md#L164-L181). The completed $P$ has sign $+1$ as a zeta ratio, and is entire by nontrivial Hecke induction. This is not an assumption about $U$.

The [embedded C sieve](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L193-L305) computes $\deg\gcd(x^p-x,h)$ in the residue algebra, using binary powering, monic reduction and Euclid. All residue products in the five-coordinate multiplication are below $5p^2+64p$ even after descending reduction, with $p\le150000000$. Powers and loop counters use the displayed fixed widths; the recurrence through prime powers has exponent at most 27 and coefficients bounded by $\binom{32}5$ (degree six divisor bound). Signed outputs are range-checked. Multiplication is on exact valuation strata. The four coefficient vectors are hashed as little-endian signed 32-bit words including index zero; fixtures and independent prime-count checks guard drift, not the derivation.

Put $A=q\pi^{-d/2}$, $G(w)=\pi^{-o/2}\Gamma(w/2)^{d-o}\Gamma((w+1)/2)^o$ and $C_N(w)=A^wG(w)\sum_{m\le N}a_m m^{-w}$, **including** an additional factor $w(w-1)$ for $f,H_B$. At $w_j=20+ij/10$ sum $C_N(w_j)/(20\pi)$ times
$$
 \frac{16^k}{(w_j-2)^{k+1}}+\frac{(-16)^k}{(w_j+1)^{k+1}},\qquad |j|\le10Y.
$$
This approximates the coefficient after scaling by 16. The exact infinite vertical formula follows by Cauchy and reflection of the full completion; both distances exceed 16 on that line. Finite parts of the identified zeta and Hecke functions have polynomial bounds on every fixed strip away from endpoint poles by exterior convergence, FE, finite order and Phragmén–Lindelöf. Gamma decay kills the horizontal edges. No contour shift is made for a potentially polar quotient. The [arithmetic kernel](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L307-L425) encloses the full 256 scaled coefficients simultaneously.

| Input | $(d,o,q)$ | $N$ | $Y$ | Tail | Alias | Missing mesh | Finite arithmetic |
|---|---|---:|---:|---:|---:|---:|---:|
| $f$ | $(1,0,1)$ | 2,500 | 340 | −83 | −155 | −89 | −92 |
| $H_B$, 136 | $(5,2,136)$ | 450,000 | 124 | −69 | −150 | −97 | −78 |
| $H_B$, 536 | $(5,2,536)$ | 1,000,000 | 124 | −61 | −146 | −85 | −66 |
| $g_P$, 136 | $(6,4,18496)$ | 9,000,000 | 112 | −42 | −93 | −65 | −67 |
| $g_P$, 536 | $(6,4,287296)$ | 130,000,000 | 112 | −40 | −58 | −41 | −43 |

Each exponent $e$ bounds the respective **absolute scaled coefficient error** by $10^e$ strictly, before any solve. Here are the error accounts. Set $H=10$, $Q(r,b)=A^rG(r)b^{\lceil(dr+o)/2\rceil}$ and $I(c,v)=c^2/v+2c/v^2+2/v^3$ for the two pole-removed series, $I(c,v)=1/v$ for $P$. Rotation of the Euler gamma integral by $\alpha$ toward decay gives $Q(r,b)e^{-d\alpha|y|/2}$ for $w=r+iy$ and $b\ge\sec\alpha$. The polynomial costs at most $(r+|y|)^2$. The following three quantities are summed, not taken in isolation:

1. **Dirichlet tail.** Move the omitted integral to 28. Use $\sigma=5/4$, $\zeta(5/4)<5$, $\alpha=1/4$, $\cos(1/4)>31/32$. The bound is $2Q(28,32/31)5^d N^{-107/4}I(28,d/8)/\pi$.
2. **Aliasing.** Apply Poisson summation to the finite Dirichlet polynomial integrand, shifting nonzero Fourier modes to 3 and 30. There are no crossed poles. The left kernel terms cost at most $16^{255}$ each, the right ones at most 1. With $\alpha=1$, $\cos1>1/2$, the geometric sums give
$$
 \frac{2^{d+1}}{\pi}\left(
 \frac{Q(3,2)16^{255}I(3,d/2)}{e^{34\pi H}-1}+
 \frac{Q(30,2)I(30,d/2)}{e^{20\pi H}-1}\right).
$$
3. **Missing mesh.** Use $\alpha=7/5$, $\cos(7/5)>1/6$ by the alternating series. The decreasing majorant integrated from $Y$ gives $2^{d+1}Q(20,6)e^{-vY} I(20+Y,v)/\pi$, $v=7d/10$.

#### B6.2. Finite arithmetic, zero isolation and the linear certificates

**Dirichlet grid.** For blocks with integer center $c$ and $|c-m|\le c/16$, expand $(1-(c-m)/c)^{-w}$. The exact integer moments are $\sum a_m(c-m)^k$. Write $W=20+Y$. The sum of absolute coefficients times $c^{-20}$ in a block is at most $2^{20}5^d c^{-18}$ by comparison at 2. Choose $K$ separately so the term ratio is at most $1/2$ after $K$ and
$$
 2^{21}5^d c^{-18}\binom{W-1+K}{K}16^{-K}\le10^{-D},
$$
with $D=105,135,165$ for $f,H_B,g_P$. Singleton center blocks need only $k=0$. The moments include the normalization $16^k c^{-20-k}$; the other factors are $(w)_k/(k!16^k)$, modulus at most $(16/15)^W$. Both are floored at $S'=2^{\operatorname{bitlength}(10^{D+20})}$. The checker bounds the total rounding by checking $K(\lfloor2(16/15)^W\rfloor+2^{21}5^d+10)10^D<S'$ (two components, cross term and final rounding included). It allows $4\lceil 2^{1024}/10^D\rceil$ disk units per block including truncation. The phase $c^{-ij/10}$ has true modulus one; if the one-step disk error is $e$ units, center magnitude at most 2 permits $j(2e+3)$ units by induction. This avoids spurious exponential error growth.

**Primitive disks.** The [standalone code](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L21-L189) extends the earlier disk rules to denominator $M=2^{1024}$. Center floors cost at most two units jointly. For products use the 1-norm center bounds, both linear error terms and the error product. For a quotient of centers $A,D$ with errors $u,v$ use $u/(|D|-v)+|A|v/(|D|(|D|-v))$ before rounding, checking the denominator. Integer square roots are rounded outward. For $\exp$ halve into radius $1/8$ and use degree 166, costing $2/(8^{167}167!)<1/M$ before squaring. For logarithms use $2\sum_{k\le1049,\ k\text{ odd}}v^k/k$ on $|v|\le1/2$ after range reduction, error $\le 8/(3\cdot1051\cdot2^{1051})<1/M$. This supplies Machin's $\pi$, $\log2$ and the reduced arctangents too. Stirling after shifting by 320 through $B_{254}$ has error at most $2|B_{256}|/(256\cdot255\cdot320^{255})<1/M$ by Euler–Maclaurin, taking the next term and its integral. Exponentiate before dividing out the recurrence product; for argument counting subtract the individual continuous logs instead.

**Zeros and residues.** The [first five brackets](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L132-L189) are the printed rational seeds plus or minus $10^{-83}$. Opposite signs of the real critical-line completion and the Riemann–von Mangoldt count at 35 isolate exactly five simple positive zeros through that height: $\Re Z>0$ on 300 covering disks of radius $1/400$ across the top from $1/2$ to 2, and also on the arm at 2 by absolute convergence. The continuous argument correction is thus less than $1/2$ in absolute value after division by $\pi$, and $1+\vartheta(35)/\pi$ lies within $1/2$ of 5 (center 4.8718064). Real zeros in $(0,1)$ are excluded by the eta series. Euler–Maclaurin uses $(N,m)=(160,64)$ at the brackets, $(40,24)$ across the top and $(32,32)$ for B1; $m$ counts Bernoulli terms. In a progression with step $b$, first omitted argument $v$, write the last term inside the $v^{-s}$ bracket as $T=B_{2m}(s)_{2m-1}(b/v)^{2m-1}/(2m)!$. The periodic Bernoulli bound gives total absolute remainder at most $|T||s+2m-1|/(2m-1)$, using $v^{-\Re s}\le1$. For B3 use 36 terms per unit progression and $m=32$, with exact fourth roots of unity. The completed $\chi_8$ signs are opposite at the stated endpoints. For both denominator derivatives use the central difference with step $10^{-12}$ at the entire zero box, adding $10^{-18}$. On radius $1/8$ the functions are bounded by 512: partial summation uses character sums $\le8$ for $\chi_8$, while $Z(s)=s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}dx$. Cauchy's odd Taylor tail is $\le512\cdot 8^3\cdot10^{-24}/(1-64\cdot10^{-24})$. Both derivatives exclude zero throughout their boxes.

**Linear certificates.** [Solver and verification](../checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py#L433-L510). Rescale all coefficients by $(R_n/16)^k$ with outward rounding. The quotient problem uses the *actual* scaled convolution square of $f$ and target $f$, not an analytic extension of a formal quotient. For a dyadic approximate inverse column $c$ of the first $f$ block, bound $\delta=\|T_n(f)c-e_0\|_1<10^{-45}$ including input errors. The one-norm of the lower triangular Toeplitz residual matrix is at most $\delta$, as is its Euclidean operator norm by convolution. Hence $C=\lceil\|c\|_1/(1-\delta)\rceil$ bounds the true inverse operator, and the true first-only norm is within $C\delta$ of $\|c\|_2$. Use $C^2$ for the cleared quotient problem.

For the resulting $M=[A,G]$, target $b$, GP proposes rounded primal $x$ and dual $y$ from the central Gram system. **No precision estimate for GP is trusted.** For every true matrix and target inside the coefficient enclosures,
$$
 \frac{|\langle b,y\rangle|}{\|M^*y\|_2}\le\beta_n\le
 \|x\|_2+C_*\|Mx-b\|_2,\qquad C_*\in\{C,C^2\}.
$$
The lower bound is duality; the upper corrects only the first block. Central convolutions and dot products are exact integers with known scales. For each block its column error one-norm bounds the forward and adjoint perturbations in operator norm; multiply by the relevant vector norm. Include the target radius on both sides. The checker verifies both log endpoints against the same $10^{-7}$ bin. This is why a poorly conditioned Gram matrix can still supply a proof, and why a second floating-point precision agreeing by itself would not suffice.

#### B6.3. Independent point test on the two controls

The large norms after the crossing are **not evidence of a pole or common zero at the crossing**. Reuse the Dirichlet grids, not a degree-255 extrapolation. At the rational center $s_*$ of the first bracket, replace the coefficient kernels by
$$
 (w-s_*)^{-1}+(w+s_*-1)^{-1}\quad\text{for }g_P, f,
 \qquad (w-s_*)^{-2}-(w+s_*-1)^{-2}\quad\text{for } H_B'.
$$
The same three bounds from B6.1 apply (all the individual kernel moduli are at most one on the bounding lines). For moving from $s_*$ to $\rho_1$, use the **full** first or second derivative integral on the line 3, not interval dependency through the huge terms on line 20. The additional error is at most $10^{-83} 2^{d+2}Q(3,2)I(3,d/2)/\pi$ by the derivative kernels and $|\Re(w-s)|=5/2$. The $f$ disk contains zero as it must. The table gives integer enclosures after multiplication by $10^{35}$, with no inferred equality from a small disk.

| Label | $10^{35}\lvert H_B'(\rho_1)\rvert$ | $10^{35}\lvert g_P(\rho_1)\rvert$ |
|---|---:|---:|
| 136 | [733451057633615, 733451057633616] | [1632583014, 1632583015] |
| 536 | [3193373013208896, 3193373013208897] | [7188963355, 7188963356] |

Since $J=P U$ is the entire Hecke function induced by the sign of $S_3$, $P(\rho_1)\ne0$ makes $U$ regular there. Then $H_B=f g$ gives $g(\rho_1)=H_B'(\rho_1)/f'(\rho_1)\ne0$. Conjugation gives the negative ordinate too. The first five exhaustive brackets imply **both** two-column defect radii and the single quotient pole radius are at least $|\rho_2-2|>21$ on these two fields. The functions $g_P,g$ may have zeros of their own inside that disk; it is coincidence with an $f$-zero that is excluded. None of these deductions transfers to 41959 by conductor analogy.

### B7. Exact archive bindings and the difference between a linear and a power saving

The local *346624-byte archive* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The following three named members were compared byte-for-byte with their linked source copies in this round. They specify targets, not invoked proofs. The statements below use the classical mathematical interpretation of the definitions; no kernel replay is claimed.

For entire order-at-most-one $A,H$ nonzero at 2, define the **one-block** test on the quotient germ by $b_n=\|T_n(H/A)e_0\|_2$ centered at 2. B5 shows that the following three conditions are equivalent: no pole, $\log b_n=o(n)$, and a fixed saving below $\tfrac12 n\log n$ infinitely often. The constant coefficient gives the necessary lower bound for the middle condition. This gives explicit scope for the test:

* [statements_only/ArtinHolomorphy.lean:24–40](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L40), [42–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51), [57–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L57-L60). The Euler data concern genuine representations. Frobenius lifts give the same determinant on inertia invariants up to conjugacy; the local existence clause is classical and separate. For a nontrivial irreducible, take any Brauer decomposition into induced lines. Form $H,A$ from its positive and negative completed Hecke factors, multiplying every trivial factor by $s(s-1)$. The signed count of trivial lines is zero by reciprocity. Thus $H/A$ is the completed Artin function, with both inputs entire of order at most one. The denominator factors are nonzero outside the open critical strip by exterior convergence, the Hecke zero-free line, endpoint values after pole removal and reflection. In the strip the archimedean factors are units, and elsewhere division by the genuine gamma factors introduces no poles. Hence the analytic conclusion is equivalent to the one-block test for every such input, **not** its validity for virtual doublets.
* [statements_only/DedekindConjecture.lean:10–13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13), [15–24](../../statements_only/statements_only/DedekindConjecture.lean#L15-L24). Write $F_L=s(s-1)\Lambda_{\zeta_L}$. Test $F_K/F_k$ and $F_{K\vee M}F_{K\wedge M}/(F_K F_M)$ over the two indicated domains. These quotients have genuine archimedean differences: pull back permutation functions along the surjection on embeddings in the nested case. In the compositum case the two pullbacks intersect in functions on the cosets of the subgroup generated by the two stabilizers, corresponding to $K\wedge M$. Their sum has a genuine complement. As above the only possible completed poles are in the open strip, so the tests for all the indicated inputs are equivalent to both analytic conclusions. In particular B5's **second**, not first, limit is the direct pole test for the quintic quotient.
* [statements_only/ExtendedRiemannHypothesis.lean:8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14). For every $L$ and rational $v$ take instead the one-block inverse $1/F_L$ centered at $2+iv$. The exact equivalent threshold is
$$
 \limsup_{n\to\infty}\left(\frac{\log b_n}{n}-\log R_n\right)\le-\log(3/2).
$$
Indeed this excludes zeros in every open radius-$3/2$ disk at these centers. Every nontrivial zero strictly to the right of the line lies in one such disk by density; reflection excludes the left side. Conversely line zeros never enter them. In the positive-real-part domain the archive's pole-removed zeta has the same zeros as $F_L$. A **fixed linear** gain thus suffices for a family of finite-radius tests, not for an infinite-radius assertion at a single center.

These equivalences supply no uniform bound in the field, representation, height or jet length. They separate the assertions logically without treating a change of variables as a solution.

### B8. Reproduction and check boundary

Run in a writable working directory with Python 3.10+, SymPy, `clang` and PARI/GP `gp` on the path. The checker is self-contained and does not read previous checker files, the archive, saved results or any wiki files. The supplementary $P$ comparison in B1 is separate.

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_check.py --selftest
```

The executed equivalent used the designated Spot Python environment, `-B`, `--selftest` and `--save run2` for inspection copies of the five dyadic coefficient arrays. A first Spot worker finished the arithmetic components (largest grid and 256 coefficients in 317 s) but was reclaimed during the integrated test. Its partial integrated run is not counted. On the replacement 8-vCPU Spot worker the integrated run exited 0 in **617 s wall**. The largest grid (130 million coefficients) finished at 539 s and its jet and point disks at 592 s. All **19 mutations** were rejected: two removed polar modes, displaced zero bracket, corrupted scalar character, substituted ledger, four neighboring cutoffs, singular inverse, wrong scale bin, and zero dual and corrupted primal for each of four systems. The B1 ledger supplement also exited 0. The checker tests the finite comparisons and polynomial identities, **not** the general complex-analytic, convexity, character or limit theorems by sampling. PARI real arithmetic only suggests witnesses; the proof decisions use integer disk and residual inequalities. The local tasks were source preparation, the scoped archive comparisons and delivery checks; no stock whole-wiki validation was run in this lane.

## List A — Technical uncertainties, open global obstructions and Gate C verdict

1. **41959 remains open at the first zero.** The rigorous optimum is for an independently specified class of absolute tail certificates and error budgets, not a lower bound on the true remainder, on all approximate functional equations, or on a CPU's speed. Even a unit tail bound could be insufficient for a particular nonvanishing proof. B2 excludes the positive divisor envelope before moments, not a coefficient-specific or phase-sensitive calculation. Neither $T(\rho_1)$ nor $P(\rho_1)$ is certified nonzero on this field. With the earlier quintic derivative, nonzero $T$ would exclude either triplet pole; nonzero $P$ would exclude a quotient pole. The small-field results do not prove the antecedents here.
2. **Converse and symmetric powers.** The two families fail a precise modular period, not their twisted meromorphic functional equations. The fourth-power theorem excludes a nongenuine representation under the normalized endpoint test. It neither derives the missing period for a genuine doublet nor proves its interior holomorphy from other powers. Regularity of the untwisted fourth power alone for unrestricted determinant is a different assertion. The binary compensation problem remains open.
3. **Jets.** The measured drop at the first crossing, even with an independently proved defect-free disk on each control, cannot prove an unbounded sequence of savings. Neither the ordinary zero-shift two-column estimate nor the directed single-block estimates are proved at all scales. An entire quotient can share a zero with $f$; a meromorphic quotient can give zero limiting two-column rate despite a pole. Interchanging the arrays would change the claimed theorem.
4. **Gate C** ([rules](../../STRENGTH_LEDGER.md#L3-L8), [six anchors](../../STRENGTH_LEDGER.md#L16-L21), [OBL-Z2-HOLO](../../STRENGTH_LEDGER.md#L33)). **ZFC $\Rightarrow$** the stated class bound, obstruction to a period, determinant-normalized character separation, radius dichotomy and finite certificates. **One-column saving for the specified quotient $\Leftrightarrow$ its holomorphy**, hence on the fixed quintic $\Leftrightarrow$ `DED-A5-RHO4`; the two-column $Z,P$ saving implies that benchmark by the entire $J$ constraint. Neither proves `ARTIN-A5-PAIR`. B7's quantified reformulations of `ANCHOR-ARTIN`, `ANCHOR-DED` and `ANCHOR-ERH` receive **zero gap-reduction credit by equivalence alone**. No general vertical cancellation or independent saving is supplied. **Universal closures: 0/6.** Foundational leverage: changing the target of the same finite convolution separates zeros from poles, while retaining rather than projecting away the constant additive channel exposes the precise periodicity missing from meromorphic reciprocity.
