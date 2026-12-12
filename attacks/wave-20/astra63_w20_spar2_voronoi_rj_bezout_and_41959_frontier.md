# W20 · Lane 1 · Sparring 2 — polar additive twists, arithmetic Bézout jets and 41959

**Decision.** Reject Carbon's induction and the **meromorphic-FE-only** propagation rule. Retain Twin A's **normalized** radius law and all five directions. The half-log saving is a real additional arithmetic condition, neither impossible by Stirling nor automatic for coprime order-one functions. Below I give a zero-separation characterization of that saving, two explicit twist countermodels, and finite enclosures of the arithmetic norms. The direct critical-line computation at 41959 is a different and much larger problem.

Research pin `030196b1062b6039ebf1e94b10970c57665b9ac7`. Inputs: [Carbon, mechanism 2, lines 129–159](carbon_w20_strategic_deliberation.md#L129-L159); Twin A [leads 2, 6, 8](../persistent/twin_a_astra63_cleanroom/MINING_INDEX.md#L11-L41), [B6](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L91-L107), [notebook §§09–13](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L267-L396), [jets](../persistent/twin_a_astra63_cleanroom/scripts/jets.py#L1-L47), [boundary](../persistent/twin_a_astra63_cleanroom/scripts/boundary.py#L1-L13) and [spin](../persistent/twin_a_astra63_cleanroom/scripts/spin.py#L1-L22). Reproduction: [exact verifier](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py) with the [earlier disk engine](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py) SHA-256 `fdbba98361de696a225f646b801871cb7043b1ec0f27a5df3b38f685b82afe99`. Classical Artin formalism, Brauer induction, Hecke continuation/functional equations, elementary complex analysis and exact integer computations are used, not general Artin holomorphy, ERH, self-square order positivity or an automorphic lift.

## List B — Proved / certified load-bearing claims

### B1. What Gauss inversion actually transports

**Two separate errors.** Use $a,b,c,d$ for the binary irreducibles of degrees $2,2,4_s,6$. The index-six subgroup $H$ is nonabelian, with derived group $C_5$ and abelianization $C_4$. Neither order-four line is faithful. Both kill $C_5$, on which the faithful doublet has no fixed vector. By reciprocity neither induction contains $a$ or $b$. In fact **both induce $d$**. The [complete calculation](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L408-L450) uses the character ring and an independent enumeration of the linear characters on subgroup representatives. With the engine's labeling $a^2=1+3_b$, $a\cdot3_b=a+c$, so $c=\mathrm{Sym}^3 a$ is correct. The representation $a+c$ is not even a raw monomial column. The $C_{10}$ line gives $a+c+d$, not $a+c$. Dividing its entire function by the entire six is not a proof of entireness. In the raw order cone $(a,b,c,d)=(-1,0,0,1)$ passes with ordinary orders zero but $a+c<0$.

Now take a self-dual determinant-one degree-two series $L$, a good prime $q$, $X=q^{-s}$, $D_q(X)=1-\lambda_q X+X^2$. For $q\nmid l$ the **complete** additive series is

$$
 A_l(s)=c_q(s)L(s)+\frac1{q-1}\sum_{\eta\ne1}\tau(\bar\eta)\eta(l)L(s,\eta),\qquad
 c_q=1-\frac{q}{q-1}D_q(X).
$$

Indeed the multiples of $q$ contribute $(1-D_q)L$; the untwisted contribution on the units is $-D_q L/(q-1)$. This is initially absolute convergence, then meromorphic continuation. A common principal part in all $A_l$ is **in the kernel of projection onto every nonprincipal character**. Even the meromorphic additive FE does not remove it:

$$
 q^s c_q(s)=\frac{q\lambda_q-q^s-q^{1-s}}{q-1}
$$

is invariant under $s\mapsto1-s$. More explicitly put $A_l^e=(A_l+(-1)^eA_{-l})/2$ for $e=0,1$. Suppose the two untwisted gamma shifts coincide, equal to $u\in\{0,1\}$, the conductor is $N$ and the root number is $W$. Complete $A_l^e$ with $(q\sqrt N)^s\Gamma_{\mathbb R}(s+(u+e\bmod 2))^2$, where $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Under the coprime twist signs $W\eta(N)\tau(\eta)^2/((-1)^e q)$, the completed expression goes to $W$ times the corresponding expression at $1-s$ for $l'=(Nl)^{-1}\bmod q$. Indeed $\tau(\bar\eta)\tau(\eta)=(-1)^e q$, and the principal channel of the even part transforms by the displayed symmetry. This is a diagonal FE in disguise, **including its poles**.

#### A genuine Euler-product counterfamily to the implication from the FEs

Let $\chi_D$ denote the primitive quadratic character of fundamental discriminant $D$. Take $D_1=-3,D_2=13,D_3=-39$, and the dimension-two **virtual** Artin character

$$
 V=\chi_{-3}+\chi_{13}+\chi_{-39}-1
$$

of the biquadratic field. For every primitive Dirichlet character $\eta$ define

$$
 L(s,V\otimes\eta)=\frac{\prod_{j=1}^3 L(s,(\chi_{D_j}\eta)^*)}{L(s,\eta)}
$$

where the star takes the inducing primitive character (restore the correct Euler factors). This is a single Brauer family, not a choice of unrelated meromorphic functions.

* At the identity the trace is 2, elsewhere $-2$. On any cyclic subgroup the restriction is twice one genuine line. Every decomposition group is cyclic: at 3 and 13 use $(13/3)=(-3/13)=1$ in Kronecker notation, and elsewhere use unramifiedness or the real place. Thus even at bad places, after **any** twist, this is locally an actual two-dimensional representation. Good factors are $(1-\sigma_p X)^2$, with $\sigma_p=1$ for complete splitting and $-1$ otherwise. At 3 and 13 the original denominator polynomial is 1. The determinant is trivial; complex conjugation acts as $-I$. The Euler coefficients satisfy $|a_m|\le d_2(m)$, not just a half-plane convergence axiom.
* Completed primitive Dirichlet FEs multiplied and divided give **all** twisted FEs. For $(q,39)=1$ the conductor is $39^2 q^2$, both shifts are $1+e\bmod 2$ for $\eta(-1)=(-1)^e$, and the sign is $\eta(39^2)\tau(\eta)^2/((-1)^e q)$. Indeed $\prod |D_j|=39^2$, all quadratic signs are $+1$, the factors $\chi_{D_j}(q)$ multiply to 1, and flipping parity in two odd lines contributes two cancelling minus signs. This is the CRT Gauss product formula, not fitted phases. For arbitrary ramified twists the exact conductor and sign are the product of the three primitive conductors and signs divided by those of $\eta$; primitive parity factors cancel in the same way. The continuations are quotients of finite-order entire functions after clearing endpoint factors, i.e. finite-order **meromorphic**. They have ordinary exterior bounds and polynomial vertical bounds for the separate finite Hecke factors, not a claimed global bound on reciprocals near their zeros.
* Even a separate entire degree-six product is no cure by itself. With $W_4=1+\chi_{-3}+\chi_{13}+\chi_{-39}$, $V+W_4=2\sum_j\chi_{D_j}$. All twists coprime to 39 of this sum are entire with polynomial vertical growth in fixed strips for the finite parts. Here $W_4$ is a genuine degree-four companion, **not** $\mathrm{Sym}^3 V$; in this example the latter equals $2V$ on characters. This tests product-entireness alone, not a hypothetical theorem using additional icosahedral identities.

Take $q=5$, $\eta_j(2)=i^j$ for $j=1,2,3$, together with $j=0$ meaning the conductor-one twist. At the first positive Riemann zero $\rho_1$ the following are **lower bounds in thousandths for moduli** of the indicated primitive functions. A dash means the known zero, not inclusion in a disk used to infer equality.

| $j$ | $\eta_j$ | $\chi_{-3}\eta_j$ | $\chi_{13}\eta_j$ | $\chi_{-39}\eta_j$ |
|---:|---:|---:|---:|---:|
| 0 | — | 2896 | 3418 | 1011 |
| 1 | 1167 | 2466 | 1478 | 39 |
| 2 | 4221 | 1320 | 2102 | 3400 |
| 3 | 52 | 819 | 1764 | 310 |

So $\operatorname{ord}_{\rho_1}L(V)=-1$ and **all three** primitive twist orders are 0. Here $D_5=(1+X)^2$ and the constant polar coefficient has modulus $>1/100$. The full [first-zero isolation](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L193-L205) is rerun. [Progression code](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L295-L350): in residue class $a\bmod d$ sum 22 terms, then Euler–Maclaurin through $B_{32}$ at $v=a+22d$. In the bracket multiplied by $v^{-s}$ the last term is $T=B_{32}(s)_{31}(d/v)^{31}/32!$. From the periodic Bernoulli bound the remainder is at most $|T|\,|s+31|/31$ since $v^{-\Re s}\le1$. Use exact $\pm1,\pm i$ weights. All 15 primary disks have radii below $10^{-15}$.

**Endpoint control.** To avoid even a trivial constituent in the virtual character, use $V'=\chi_8 V$ and $W'_4=\chi_8 W_4$. Then every constituent is nontrivial for all twists coprime to $312$, both shifts remain odd untwisted, and $N=312^2$ (the extra local twist at 2 contributes $8^2$). The same proof of the signs uses the four discriminants $8,-24,104,-312$. In particular all untwisted finite parts here are regular and nonzero at 1. A critical-line zero of $L(s,\chi_8)$ occurs within $10^{-18}$ of ordinate $4.89997399700703650104$. Throughout that interval the analogous rows of lower bounds are $(\text{—},490,1145,1524)$, $(782,35,1418,843)$, $(2720,2737,2688,81)$, $(1607,1854,711,2294)$. No simplicity needed. Now $D_5=(1-X)^2$. Exact supplementary replay, run separately from `--selftest` using the same verifier primitives:

```python
import sys
sys.path.insert(0,'attacks/checks')
from astra63_w20_spar2_voronoi_rj_bezout_check import *
t=rat('4.89997399700703650104'); h=rat('1e-18')
for u,sgn in [(t-h,1),(t+h,-1)]:
    s=HALF+I*u
    w=(s*(lni(8)-x.LNPI)/2).exp()*x.gamma(s/2)*twist_L(s,8,0)
    assert abs(w.b)<=w.e and sgn*w.a>w.e
s=HALF+I*t.wide(h.hi())
for j in range(4):
    vs=[twist_L(s,8*D,j) for D in (DS if j else DS[1:])]
    assert all(v.lo()*1000>U for v in vs)
    print(j,[v.lo()*1000//U for v in vs])
assert (1-5*(1-(-s*lni(5)).exp())**2/4).lo()*100>U
```

**What is circular?** Meromorphic reciprocity above is legitimate. A **residue-free** Voronoï/Mellin inversion is not: shifting the contour across a pole adds its residue against the transformed test (higher poles also give log terms). For a simple pole it contains a nonzero multiple of $c_q(s_0)\operatorname{Res}_{s_0}L$ for a test nonvanishing there, independent of $l$. Taking differences of numerators kills exactly this mode. A modular transformation with those interior terms absent, or an independently justified cancellation of **all** crossed polar distributions with growth control allowing the shift, is additional input. Entire twists with adequate strip bounds would suffice for the contour step; regularity of finitely many twists at one point does not. Nor does finite-order meromorphy imply finitely many poles. No general converse theorem with its extra hypotheses removed is used here. The examples refute the asserted FE implication at a prime, not Artin for a genuine irreducible, nor every conceivable asymptotic density theorem with stronger hypotheses.

### B2. Exact radius, threshold, and a separation characterization of R-J

Translate $s=2+z$ once. In this section $f,g,h$ denote the translated entire functions, each of order at most one, $f(0)\ne0$. Let $R_n=\lceil\sqrt n\rceil$, and $T_n$ be lower triangular coefficient convolution modulo $z^n$. For $M=[T_n(f(R_n z)),T_n(g(R_n z))]$, $b=T_n(h(R_n z))e_0$, the least coefficient $\ell^2$ norm for $Mx=b$ satisfies

$$
 \beta_n^2=b^*(MM^*)^{-1}b=\det(MM^*+bb^*)/\det(MM^*)-1.
$$

The first block is invertible, so this is ordinary orthogonal projection, followed by the rank-one determinant lemma. For $h=1$ only, it is $\beta_n$ that equals the reciprocal row distance. Twin's `energy` returns its **square**. The transpose in the rational code is valid for those real examples; in general use adjoints.

Let $\rho$ be the distance to the nearest point where $\operatorname{ord}h<\min(\operatorname{ord} f,\operatorname{ord}g)$, with infinity if absent. Then

$$
 \boxed{\displaystyle\lim_{n\to\infty}\frac{\beta_n^{1/n}}{R_n}=1/\rho.}
$$

* On a neighborhood of any closed disk of radius $r<\rho$ choose a slightly larger disk still avoiding defects with no $f$-zero on its boundary. At each $f$-zero of order $m$, if $g$ has order $l<m$, interpolate a polynomial $B$ to $h/g$ modulo order $m-l$ after cancellation. Otherwise $h$ vanishes to at least $m$. Then $A=(h-gB)/f$ is analytic there. Cauchy bounds the scaled cost by $C_r\sqrt{2n}\max(1,(R_n/r)^{n-1})$. This proves the upper limit including $\rho=\infty$.
* At a defect $w$ of target order $j$ the residual $E=h(R_n z)-f(R_n z)A_n-g(R_n z)B_n$ of the minimizing polynomial pair vanishes to order at least $n$ at zero. But $E^{(j)}(w/R_n)=R_n^j h^{(j)}(w)\ne0$. Its unit-circle norm is at most $\exp(o(n))(1+\sqrt n\beta_n)$: use growth $\log M(r)=O_\eta(r^{1+\eta})$ for any $0<\eta<1$, not finite exponential type. Cauchy on coefficients times the differentiated geometric tail gives an additional factor $O_j(n^j)(|w|/R_n)^{n-j}$ for the derivative at $|w|/R_n<1/2$. Taking roots forces the lower limit. The zero target is trivial. Isolated zeros of $f$ guarantee a nearest defect when any exist.
* Stability checks out: the right inverse from $1/f$ on a small fixed disk costs $n^{(1/2+o(1))n}$. Absolute entry errors $n^{-4n}$ have operator norm $O(n)n^{-4n}$; the perturbed right inverse costs at most twice as much by Neumann. Correcting either optimizer with the other right inverse costs $n^{(-3+o(1))n}$ since $\|b\|=\exp(o(n))$ or smaller. This bounds the **absolute** change, also when $\beta_n=0$.
* The polynomial coefficient **horizon** in [§11](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L326-L362) is sound. For the all-even degree $d$ inverse Mellin kernel convolve $2e^{-\pi x^2}$ multiplicatively $d$ times. Split the Gaussian exponent in half, use AM–GM for decay $e^{-c x^{2/d}}$, and absorb one power of the product in the remaining integrals (one bounded factor and $d-1$ integrable factors). With $|a_m|\le d_d(m)\le m^d$, beyond $\lceil\sqrt Q n^{d/2+1}\rceil$ the two theta integrals on a fixed radius-two disk have tails $O_Q(e^{-c' n^{1+2/d}})$, absorbing polynomial factors. Cauchy, a fixed derivative, and $R_n^n$ still allow $o(n^{-4n})$. For $P$ below the horizon is $41959^2 n^4$. This is not a runtime estimate and not the cutoff used in B4.

**Sharp threshold.** For $h=1$ and finite $\rho$, $\log\beta_n=\tfrac12 n\log n-n\log\rho+o(n)$. A fixed linear gain $-Cn$ gives only $\rho\ge e^C$ along an unbounded subsequence. The exact infinite-radius criterion is $\liminf(\log\beta_n/n-\log R_n)=-\infty$. Twin's R-J asks for the stronger sufficient condition $\log\beta_n\le(1/2-\epsilon)n\log n$ for some fixed $\epsilon>0$ along an unbounded subsequence. The unnormalized root law in the question would be false.

#### New quantitative equivalence for the constant target

Assume $g\not\equiv0$. **R-J holds if and only if** for some finite $p>0$ and arbitrarily large $r$ every $f$-zero and every $g$-zero in $|z|\le r$ are separated from each other **across the two sets** by at least $e^{-r^p}$. No within-set separation or simplicity is required. This is a statement about subsequences, not a uniform bound at all radii.

1. **Necessity.** At a successful $n$ let $r=n^{\epsilon/2}$, decreasing $\epsilon$ if needed. The residual estimate just proved gives $|E(z/R_n)|<1/2$ for $|z|\le r$, since the geometric tail saves $\tfrac12\epsilon n\log n+o(n\log n)$. Thus at an $f$-zero there, $|g(z)|\ge1/(4\beta_n)$ by Cauchy–Schwarz on the coefficients of $B_n$. On that disk $\sup |g'|\le e^{O(r^2)}$. Integrating along a segment to a $g$-zero gives the claim, e.g. any $p>2+2/\epsilon$ suffices.
2. **Sufficiency: minimum modulus.** For either function $F$ divide out any zero at the origin. Jensen on a larger disk gives $O_\eta(r^{1+\eta})$ zeros up to radius $r$ with multiplicity. Pick a zero-free **circle** of radius $s\in[3r/4,r]$ and divide by the disk Blaschke factors of all interior zeros. The zero-free quotient has log modulus bounded above by $L=O_\eta(r^{1+\eta})$ on the boundary and bounded below at the center by the fixed log modulus of the normalized function there. Apply Harnack to $L-\log|\text{quotient}|$ (increase $L$ by one). On $|z|\le r/2$ its log modulus is therefore bounded below by $-O_\eta(r^{1+\eta})$. Each factor has modulus at least $|z-a|/(2r)$. Restoring the origin power gives, outside distance $d\le1$ of every zero of $F$ in the large disk,
   $$\log |F(z)|\ge -O_\eta\big(r^{1+\eta}(1+\log(2r/d))\big).$$
   At every point of the half disk at least one function satisfies this with $d=e^{-r^p}/3$. Thus $S=|f|^2+|g|^2\ge e^{-O(r^{p+2})}$ there, with a fixed choice $0<\eta<1$.
3. **A bounded analytic lift.** Set $a=\bar f/S$, $b=\bar g/S$. Then $fa+gb=1$. Put $\omega=b\,\bar\partial a-a\,\bar\partial b$; hence $\bar\partial a=g\omega$, $\bar\partial b=-f\omega$. The Cauchy transform on the half disk gives $\bar\partial u=\omega$ in its interior and $\|u\|_\infty\le O(r)\|\omega\|_\infty$ by the integral of inverse distance. Consequently $a-gu,b+fu$ are analytic and bounded by $e^{O(r^{p+2})}$ there, using Cauchy for $f',g'$. Take coefficients on radius $r/3$, $n=\lceil r^{p+3}\rceil$. Then
   $$\log\beta_n\le(1/2-1/(p+3))n\log n+O(n),$$
   proving a fixed saving. All constants may depend on the fixed functions.

**A generic test with the actual growth class.** For $g(z+i\tau)$, the real shifts failing R-J have Hausdorff dimension zero. On a compact shift interval at dyadic radius $r$ there are $O(r^4)$ relevant pairs by Jensen; each distance $<e^{-r}$ excludes a real interval of length at most $2e^{-r}$. The limsup cover has summable costs in every positive dimension. Outside it the sufficiency proof applies. In fact for almost every shift one can instead take $d=r^{-6}/3$ at all large dyadic radii, by summability. Taking $r$ between $4R_n$ and $8R_n$ above then gives $\log\beta_n=O_\eta(n^{1/2+\eta})$ for every $\eta>0$ (use a smaller exponent in Jensen). This includes shifting the actual completed $P$; it does **not** select $\tau=0$.

**Stirling does not decide R-J.** Order at most one gives the coefficient upper bound $|a_k|\le\exp(-(1-o(1))k\log k)$ by Cauchy optimization, not a universal asymptotic or lower bound. For the usual completed functions the growth bound $\log M(r)=O(r\log(2+r))$ gives $(C\log(2k)/k)^k$ by taking $r\asymp k/\log(2k)$; it follows from Stirling, exterior convergence, reflection and the bounded-strip estimates for the known Hecke functions. Scaling multiplies by $R_n^k$, not $\sqrt{k!}$. With $F$ the pole-removed zeta completion, the pair $(F,1+F)$ already has constant Bézout lift $(-1,1)$. This model preserves order one and dominant gamma growth, not the desired Euler data.

Conversely let $f=\cos\pi z$, $w_j=j+1/2$, $\delta_j=\exp(-\exp |w_j|)$, and
$$
 g=f+\sum_{j\in\mathbb Z}\delta_j\,\frac{\sin\pi(z-w_j)}{\pi(z-w_j)}.
$$
This is real, even and of order one (integral representation of sinc bounds the sum by $O(e^{\pi|\Im z|})$; on the imaginary axis the sum gains $O(1/|\Im z|)$). At each $w_j$, $g=\delta_j\ne0$. Pick $w_j\in[2\log n,2\log n+1]$. Since the one-block upper bound gives $\beta_n\le(CR_n)^n$, the contribution from $g B_n$ there is $o(1)$. The residual is therefore of modulus at least $1/2$ there; its geometric tail forces $\log\beta_n\ge\tfrac12 n\log n-n\log\log n-O(n)$. Thus even with no common zero the leading coefficient can be exactly $1/2$. No better uniform estimate follows merely from the growth class. Invertible row operations applied also to the target do not change the feasible set. A column renormalization and its inverse of norm $e^{o(n\log n)}$ preserve the existence of a fixed saving; factorial-sized metric changes need a new comparison theorem.

### B3. Binary directed imbalances and the corner obstruction

Here $a,b,c,d$ are the **orders** of the four spin factors. The orders of Twin's $u,v,g,h$ are $a+c+d,b+c+d,c+d,d$. These are entire monomial completions. The full 32 distinct raw columns (20 nontrivial-line columns) give **ten** projections to spin. In monomial notation the projections are

$$
 0,\ d,\ 2d,\ c+d,\ 2(c+d),\ u,\ v,\ a+b+c+2d,\ u+v+d,\ 2(u+v+d).
$$

Here $u,v$ in an additive expression denote their orders. The extra inequality $a+b+c+2d\ge0$ is genuine: $(-1,-1,1,0)$ passes the four and fails it. All five generators occur purely in spin; all other projections are nonnegative sums. Hence this also describes the projection of the **feasible order cone**: lifting with ordinary and trivial orders zero always works for a tuple passing these five. This is a cone statement, not an arithmetic realization.

For $p\to q$ the target is $(p,p';q)$; at a zero of multiplicity $m$ the ideal has order $m-1$, elsewhere order zero. Thus global ideal success means $\operatorname{ord}p-\operatorname{ord}q\le1$. Here are the rows, each bounded above by 1, and witnesses failing that row alone even against **all** raw monomial inequalities:

| Direction | Row | Deletion witness $(a,b,c,d)$ |
|---|---|---|
| $u\to v$ | $a-b$ | $(1,-1,1,0)$ |
| $v\to u$ | $b-a$ | $(-1,1,1,0)$ |
| $h^2u\to gv$ | $a-b-c+d$ | $(0,-1,0,1)$ |
| $h^2v\to gu$ | $b-a-c+d$ | $(-1,0,0,1)$ |
| $g^3\to huv$ | $c-a-b$ | $(-1,0,1,0)$ |

If $c<0$, then $c+d\ge0$ forces $d-c\ge2$, impossible. If $a<0$, then $b\le0$ and $0\le c\le1+a+b$ force $c=0$, $a=-1$, $b=0$. The two middle directions now give $d\le0$, contradicting $u\ge0$. Exchange $a,b$; $d$ is already nonnegative. Thus all five directions suffice without ERH. They are necessary **in this deletion sense** only, not logically necessary for Artin: $(2,0,0,0)$ violates one. The [independent check](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L397-L445) counts 13,992 tuples in $[-6,7]^4$ passing the four monomials, **13,820** passing the full projection, 647 passing the four plus the directions, all nonnegative. The proof is unbounded; the box is a control.

**Boundary audit.** At a single scale $R\ge2$ let $f=1-Rz$, $g_\pm=1\pm(R-1/R)z-z^2$. The two $g$ moduli agree on the circle by swapping reciprocal linear factors. For the unilateral truncated shift $S$, the row-Gram difference is $2(R-1/R)(S+S^*-S^2S^*-S(S^*)^2)$, supported only at $(0,1),(1,0)$. On the plus side take $a=(R^2-Rz-2)/(2R^2-2)$, $b=1/(2-2/R^2)$ to solve exactly with squared norm $<2$. On the minus side one must reproduce $1/f$ by $a+(1+z/R)b$ modulo $z^n$; the map has norm at most $\sqrt{1+(1+1/R)^2}<2$. Hence $4\beta_-^2\ge\sum_{j<n}R^{2j}$. The [independent rational checks](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L458-L502) include $n=24$ and a comparison with the disk solver. This is a failure of a per-scale scalar-symbol argument, not of every method using the two arithmetic phases.

### B4. Computing the actual arithmetic Gram problem

**Identification and transfer.** Write $Z=\zeta$, $X,Y,L_4,T$ for the ordinary $3_a,3_b,4,5$ functions, $P=XY$ (Twin's $U$), $J=PL_4$, $H_a=XL_4T$, $H_b=YL_4T$, $B=ZL_4$. In the splitting field $E$, $P$ is induced by the sign of the order-ten dihedral subgroup, hence is the nontrivial quadratic factor for $E^{C_5}/E^{D_5}$ and has completed sign $+1$ by the zeta ratio. It is everywhere unramified over the sextic in the totally real 41959 example since inertia is $C_3$; this assertion is **not** needed for the three controls. $J$ comes from the sign on $S_3$, $T$ from a cubic line on $A_4$, $H_i$ from $C_5$. A pole of $L_4$ in the strip requires **both** $Z=P=0$ by regularity of $B,J$. Outside the strip use the usual completed FE, exterior nonvanishing and the endpoint theorem by Brauer induction (the signed trivial-induction coefficient at 1 is the trivial multiplicity). No pole is contributed to the finite function by division by the gamma factors.

Every nested permutation difference is genuine by pullback. For two subgroups, inside functions on $G/(H\cap K)$ the pullbacks of functions on $G/H,G/K$ intersect in functions on $G/\langle H,K\rangle$. Their sum's complement gives the compositum difference, with no trivial multiplicity. Both kinds of differences have equal multiplicities on the rationally conjugate triplets. Thus $P,T$ entire and $L_4$ entire imply both ordinary Dedekind conclusions **within this splitting field**. Necessity of $L_4$ follows from the quintic quotient. The first jet test excludes even harmless common zeros, so is only sufficient. Two more successes $H_a\to H_b,H_b\to H_a$ imply $|\operatorname{ord}X-\operatorname{ord}Y|\le1$; their sum is nonnegative by $P$, so both orders are nonnegative. These are analytic implications, not assumed signs.

#### Fields, conductors and local arithmetic

Use the [four checked quintics and local proof](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L133-L180); the [field tests](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L207-L253) are repeated. The labels are **square roots of quintic discriminants**, not conductors of the triplet product. For $41959=p$ the polynomial $h(t)=t^5-t^4-18t^3-15t^2+13t+3$ has discriminant $p^2$, five real roots, good cycle witnesses 2 and 3 and index one. The two simple and one triple linear factors at $p$ give $D=I=C_3$ with no Swan term. Invariant dimensions of $3_a,3_b,4,5$ are $1,1,2,1$ by averaging on $C_3$. Thus the **absolute Artin conductors** are exactly:

| Representation or function | Degree | Conductor | Integer |
|---|---:|---:|---:|
| $3_a,3_b$ (each) | 3 | $p^2$ | 1760557681 |
| $4$ | 4 | $p^2$ | 1760557681 |
| $5=T$ | 5 | $p^4$ | 3099563348128097761 |
| $P$ | 6 | $p^4$ | 3099563348128097761 |
| $J$ | 10 | $p^6$ | 5456960060292999485047452241 |
| $H_a,H_b$ (each) | 12 | $p^8$ | 9607292949059063353929336692373213121 |
| $B$ (quintic zeta) | 5 | $p^2$ | 1760557681 |

Conductors multiply on direct sums. Here $p$ alone is not the conductor of any of these seven rows. In particular neither the earlier $B'$ computation nor a scalar-twisted binary conductor can be transferred to $P,T$.

For **all** four jet pairs take the unrenormalized functions
$$
 f(s)=s(s-1)\Gamma_{\mathbb R}(s)\zeta(s),\qquad
 g(s)=q^s\Gamma_{\mathbb R}(s)^{6-o}\Gamma_{\mathbb R}(s+1)^o P(s),\qquad q=\sqrt{\mathfrak f(P)}.
$$
Thus $f(2)=\pi/3$, not $\pi/6$. Do not omit the factor $\pi^{-o/2}$ in the mixed cases. With $[j_1,\ldots]=\prod(1-X^{j_i})$, the good **denominators** for $P$ in class order $1,2A,3A,5A/B$ are $[1,1,1,1,1,1],(1-X^2)^2(1+X)^2,[3,3],[1,5]$. This follows from rotation eigenvalues of the triplets, or Newton sums with trace $(2-13r+8r^2-r^3)/2$ on each power having $r$ fixed letters. At order five the two labels fuse. [Local coefficient ledger](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L31-L81):

| Label | $q$ | $o$ | Bad denominators | Inclusive cutoff $N$ |
|---|---:|---:|---|---:|
| 136 | $136^2$ | 4 | $2:1$, $17:(1+X)^2$ | 1800000 |
| 536 | $536^2$ | 4 | $2:1$, $67:(1+X)^2$ | 7000000 |
| 5567 | $5567^2$ | 0 | $19:(1+X)^2$, $293:(1-X)^2$ | 16000000 |
| 41959 | $41959^2$ | 0 | $41959:(1-X)^2$ | 90000000 |

At each tame bad prime the two triplet invariant lines cost codimension four in total. Frobenius is trivial if decomposition equals inertia (293 and 41959); in the other cases its coset consists of involutions of trace $-1$ on each triplet, giving sign $-1$ on each line. In the two wild cases $I_0=I_1=V_4$, then trivial, with no triplet invariants; each triplet costs exponent 6 at 2. Complex conjugation is either trivial or a double transposition with four odd dimensions in the pair. This proves the table rather than assuming the sextic extension unramified in the controls.

#### Exact analytic enclosure

The [mesh calculation](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L84-L123) uses integer 520-bit disks, not floating-point linear algebra. Details of the primitive operations, including Stirling remainders, are [here](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L182-L193). Put $A=q\pi^{-d/2}$, $G(w)=\pi^{-o/2}\Gamma(w/2)^{d-o}\Gamma((w+1)/2)^o$, with $d=6$, or $d=1,q=1,o=0$ for $f$. Let $C_N(w)=A^wG(w)\sum_{m\le N}a_m m^{-w}$, including the extra multiplier $w(w-1)$ for $f$, where $N=16$ for $f$. By Cauchy contour shift and reflection of the **full** entire completion, the coefficient of $(s-2)^k$ is approximated by
$$
 \frac{1}{2\pi H}\sum_{|j|\le HY} C_N(w_j)
 \left((w_j-2)^{-k-1}+(-1)^k(w_j+1)^{-k-1}\right),\quad w_j=4+ij/H.
$$
Here $H=16$, $Y=60$ for $g$ and 100 for $f$. The finite polynomial alone is not assumed to satisfy an FE. The same kernel is obtained for $g$ by Mellin inversion of the two theta tails. The fixed strips used for shifting have polynomial vertical bounds for the finite parts of these known Hecke/zeta functions by the exterior bounds, FE and Phragmén–Lindelöf, with exponential decay after completion. There is no application to a possibly polar binary quotient.

**Four separate error accounts.** Bounds refer to coefficients **before** $R_n^k$ scaling. [Implementation](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L180-L228).

1. **Arithmetic tail.** The positive kernel for $g$ is the multiplicative convolution $W$ of $6-o$ copies of $2e^{-\pi x^2}$ and $o$ copies of $2x e^{-\pi x^2}$. Its Mellin transform is $\pi^{-3s}G(s)$. For $y\ge1$ the $k$th coefficient kernel is $W(my/q)(y^2+(-1)^k y^{-1})(\log y)^k/k!$ against $dy/y$. Let $B_N\ge N^2\sum_{m>N}|a_m|/m^2$. Then for every $r>2$ the tail is bounded by
   $$ B_N(A/N)^rG(r)\frac{e^{-k}}{k!}\left[(k/(r-2))^k+(k/(r+1))^k\right]. $$
   This uses $\sup_{t\ge0}t^k e^{-bt}=(k/(eb))^k$, with zeroth power one, and extends the **positive** $r$-moment to the whole axis. Minimize separately for each $k$ on $r=33/16,34/16,\ldots,127/16,8,9,\ldots,36$. For the zeta polynomial instead move the omitted contour to 64, bound the Dirichlet tail by $2\cdot16^{2-64}$, rotate gamma by one radian and use $|w(w-1)|\le(64+|\Im w|)^2$. Writing $I(v,b)=b^2/v+2b/v^2+2/v^3$, this gives $4\Gamma(32)2^{32}16^{-62}I(1/2,64)/\pi^{33}$.

   **How to get a useful $B_N$.** Start at $\zeta(2)^6$. For each $p\le N$ replace the divisor-series factor with the **absolute** coefficient series, which has denominator $\prod_j(1-X^{l_j})$ with $\sum l_j\le6$ (replace $X$ by $-X$ at alternating factors). Multiply by $(1-u)^6/\prod_j(1-u^{l_j})$ at $u=\lfloor2^{112}/p^2\rfloor/2^{112}$. This is an upper bound: factor off $1-u$ from each denominator term to see the ratio decreases. Round the mass up at every step. Subtract the lower sum $\sum_{m\le N}|a_m|\lfloor2^{112}/m^2\rfloor/2^{112}$, multiply by $N^2$, round up. Unknown primes use only the divisor bound. The ledger uses gcd with $t^p-t$ at all good primes, reciprocal-polynomial recurrences and multiplicativity, checking the prime count.

2. **Aliasing.** Shift the Fourier modes of the finite-polynomial integrand to real parts $5/2,11/2$, summing the geometric majorant for nonzero modes. Rotate the gamma integrals by one radian towards decay; $\cos 1>1/2$. Each gamma at its real argument is at most 6 by log convexity, $\zeta(5/2)^d<2^d$, and each kernel costs at most $2^{24}$. The resulting common bound is
   $$ \frac{4(1+A^6)6^d2^{4d}2^d2^{24}I(d/2,6)}{\pi(e^{3\pi H}-1)}. $$
3. **Missing mesh.** Rotate by $1.54$ radians with $\cos(1.54)>1/40$ by the alternating series. With $v=1.54d/2$, integrate the decreasing majorant starting at $Y$, bounding both kernels by 1. The bound is $2A^4 2^{2d}40^{2d+o/2}I(v,Y+4)/(\pi e^{vY})$.
4. **Finite arithmetic.** The [earlier block proof](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L242-L259) applies unchanged: $|w|\le104$ and $\sum|a_m|m^{-4}\le\zeta(4)^6<(4/3)^6<32$. Use 76 signed integer moments per block with relative radius $1/64$, per-block error $128\binom{179}{76}/64^{76}+(8\cdot76(2^{180}+65)+4)/2^{520}$ rounded outward. The phase powers use true unit modulus to control cumulative error. The finite Dirichlet grid disks are checked below $10^{-74}$ in radius; all subsequent operations carry their own disk errors. The zeta grid sums its 16 terms directly.

#### Why the large absolute Taylor errors still permit a certificate

[Preconditioning and explicit certificate](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L125-L177), [error comparison](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L231-L294). This stage does **not** use a guessed condition number or simply invert an uncertain Gram matrix. All matrices below are real. Let $F_0,G_0$ be the scaled Toeplitz centers, $C=F_0^{-1}$, $t=Ce_0$, $K=CG_0$, $J_0$ reversal, $H_0=KJ_0=H_0^t$. For $F_0a+G_0b=e_0$ the least-norm normal equations on $(a,J_0b)$ have matrix and inverse
$$
 \begin{pmatrix} I&H_0\\-H_0&I\end{pmatrix},\qquad
 \begin{pmatrix} D&-DH_0\\DH_0&D\end{pmatrix},\qquad D=(I+KK^t)^{-1},
$$
with right side $(t,0)$. In particular $\beta_0^2=t^tDt$. Positive pivots are checked, and the computed squared norm must agree with this expression in disks.

First allow $G_0\mapsto G_0+\Delta G$, with $|\Delta G|\le W$ entrywise from the scaled coefficient errors. Then $\Delta H=C\Delta GJ_0$ is still symmetric. Put $b_* = \max(|a|,|J_0 b|)$ componentwise at the center, and
$$
 \mathcal T=(|DC|+|DH_0C|)WJ_0.
$$
Subtracting the systems shows the componentwise maximum $z$ of both solution changes obeys $z\le\mathcal T(b_*+z)$. Crucially we multiply by $C$ **before** taking absolute values. The verifier produces $e$ and checks $e\ge d_0+\mathcal T e$ with a strictly positive outward-rounded $d_0\ge\mathcal T b_*$. This gives contraction in the $e$-weighted sup norm, hence $z\le e$. The norm changes by at most $\sqrt{2}\|e\|_2$. Iteration merely proposes $e$; the supersolution inequality is the proof.

Finally $F=F_0(I+C\Delta F)$, $\|C\Delta F\|_2\le\delta<10^{-4}$ by the coefficient one-norms. Changing the first unknown accordingly divides the previous lower and upper bounds by $1+\delta,1-\delta$ respectively. Intersect with the constant-row lower bound and the first-block-only upper bound. Compute both endpoint logs with outward rounding. No asymptotic stability assumption was used for these finite arrays.

#### Certified intervals and audit data

For each row the three exponents mean separate strict upper bounds $10^e$ for the largest unscaled tail, alias and mesh errors. These are absolute errors, not relative errors in $g$.

| Series | $B_N$ | Tail | Alias | Mesh |
|---|---:|---:|---:|---:|
| f | — | -42 | -53 | -26 |
| 136 | 1561741 | -30 | -26 | -80 |
| 536 | 4871058 | -16 | -19 | -75 |
| 5567 | 18387863 | 3 | -7 | -70 |
| 41959 | 98650854 | 8 | 4 | -63 |

**Natural log of the actual norm, not its square.** Endpoints are decimal rationals rounded outwards. Same unaltered normalization for every row. All 48 upper bounds are below 0.139. At $n=24$ the 41959 interval is substantially wider than the controls; no equality of norms or asymptotic trend is inferred.

| $n$ | 136 | 536 | 5567 | 41959 |
|---:|---:|---:|---:|---:|
| 2 | [-7.76183064, -7.76183063] | [-12.81004689, -12.81004688] | [-24.93283266, -24.93283265] | [-32.61142844, -32.61142840] |
| 4 | [-4.89195142, -4.89195141] | [-9.02648901, -9.02648900] | [-20.49195415, -20.49195414] | [-27.53286366, -27.53286354] |
| 6 | [-1.84279808, -1.84279807] | [-4.60121069, -4.60121068] | [-15.35315587, -15.35315585] | [-21.69093065, -21.69093014] |
| 8 | [-0.71502534, -0.71502533] | [-2.41640984, -2.41640983] | [-12.33865206, -12.33865200] | [-17.87357749, -17.87357527] |
| 10 | [-0.00264931, -0.00264930] | [-0.19387275, -0.19387274] | [-7.61332224, -7.61332192] | [-12.10789514, -12.10788466] |
| 12 | [0.01655988, 0.01655989] | [-0.00478857, -0.00478856] | [-6.35317827, -6.35317320] | [-8.90850933, -8.90845475] |
| 14 | [0.03649485, 0.03649486] | [-0.00027262, -0.00027261] | [-3.12843102, -3.12842339] | [-6.28856435, -6.28822001] |
| 16 | [0.03997616, 0.03997617] | [0.01710246, 0.01710247] | [-0.95518383, -0.95516434] | [-4.56101515, -4.55723813] |
| 18 | [0.13694860, 0.13694861] | [0.13474870, 0.13474871] | [0.00361554, 0.00361858] | [-0.04294009, -0.03696772] |
| 20 | [0.13777126, 0.13777127] | [0.13557968, 0.13557969] | [0.00716219, 0.00719175] | [-0.00762159, -0.00578467] |
| 22 | [0.13798756, 0.13798757] | [0.13724026, 0.13724027] | [0.10639423, 0.10641656] | [-0.01374245, 0.02257943] |
| 24 | [0.13822635, 0.13822636] | [0.13758563, 0.13758564] | [0.13313281, 0.13316121] | [0.00428555, 0.13836572] |

Ledger checksums (one ASCII line per prime, `prime:class:denominator` as in the verifier, fused 5-class). These are replay identifiers, not a substitute for the factor proof.

| Label | SHA-256 |
|---|---|
| 136 | `e90884263f01ad098da59dbc5416c6a16c5af3cb1280972cb0e5a6b5ed98a788` |
| 536 | `e5eb7578556e2549d8e285c282b83ee2e5394a88f50b556239b7c12ceff4fa66` |
| 5567 | `3bfa52d17097deda97014f5ef7012a4aaa7b5c6a39e02aa713cd59e2f5ce303e` |
| 41959 | `4ae88cb22d8559be13b3f10c7c621dd0351807e1c320167ce09c088b733fae9e` |

**Negative control on interpretation.** In fact ignoring $g$ entirely, $\log\|T_{24}(f(2+5z))^{-1}e_0\|_2\in[0.13836571,0.13836572]$ (apply `inverse` to the scaled `jet_center(None)` and halve the log of the sum of squares). This upper bound works for every smaller $n$ by truncation and decreasing scale. Thus the small common upper bound alone is **not** evidence for R-J. The arithmetic content is in the two-sided enclosures, particularly where the second column matters. All current $R_n\le5$ are far inside the first $f$-zero distance $|\rho_1-2|\in(14,15)$. One needs $n\ge197$ merely for the scale to exceed that distance.

### B5. Direct critical-line frontier at 41959

**No certified nonzero value of $T(\rho_1)$ or $P(\rho_1)$ is claimed.** There is no tolerance-free or algorithm-independent length $X(\rho_1)$. Here is an exact arithmetic boundary for specified error inequalities, plus an obstruction for the dense absolute-tail implementation. Both $T,P$ are entire with sign $+1$; take $d=5,6$ respectively, $q=p^2$, $A=q\pi^{-d/2}$, $s=\rho_1$ in its full certified bracket, $S_d=|A^s\Gamma(s/2)^d|$. In the **untilted**, symmetric theta integrals the modulus of each weight is bounded by $y^{1/2}$ for $y\ge1$. With $|a_m|\le d_d(m)$ and $\sigma=1+1/b<r$ the finite-part tail beyond $X$ is at most

$$
 E_{r,b}(X)=\frac{2A^r\Gamma(r/2)^d\zeta(\sigma)^d}{S_d}\,X^{\sigma-r}.
$$

This follows by using the entire positive $r$-moment of the kernel and $\sum_{m>X}|a_m|m^{-r}\le X^{\sigma-r}\zeta(\sigma)^d$. Minimize on the **declared family** $r=3,\ldots,160$, $b=1,\ldots,24$, both integral. For a tail budget $10^{-j}$ the smallest sufficient integer is the first integer strictly exceeding the minimum of
$$
 \left(2\cdot10^j A^r\Gamma(r/2)^d\zeta(1+1/b)^d/S_d\right)^{1/(r-1-1/b)}.
$$
[Exact comparison](../checks/astra63_w20_spar2_voronoi_rj_bezout_check.py#L353-L395): one candidate beats $X$, and **all 3,792** thresholds exceed $X-1$, using log disks rather than rounded roots. A failed bound at $X-1$ does not prove the true remainder exceeds the tolerance.

| Function | Budget | Winning $(r,b)$ | Inclusive $X$ |
|---|---:|---:|---:|
| $T$ | 1 | $(34,6)$ | 107994968282 |
| $T$ | $10^{-2}$ | $(35,6)$ | 123990847396 |
| $T$ | $10^{-12}$ | $(45,6)$ | 224672700626 |
| $P$ | 1 | $(33,5)$ | 223310766905 |
| $P$ | $10^{-2}$ | $(34,5)$ | 257658199112 |
| $P$ | $10^{-12}$ | $(42,5)$ | 483104532661 |

For the finite polynomial, $H=16,Y=60$ suffice for the following **analytic** mesh errors after division by $S_d$. Shift to 1 and 7, use $X<10^{13}$ so $(1+\log X)^d<33^d$, kernels at most 2, rotation by 1, and on the missing mesh rotate by $1.4$ with $\cos(1.4)>1/10$. With $v=0.7d$ the sum of aliasing and mesh errors is bounded by
$$
 \frac1{S_d}\left(\frac{64 A^7 6^d 2^{4d}33^d}{\pi d\exp(6\pi H)}+
 \frac{2 A^4 2^d 10^{2d}}{\pi v\exp(60v)}\right)<10^{-25}.
$$
These are not roundoff bounds for an unperformed summation. The final disk would still have to exclude zero. Using the **actual** degree-six absolute mass at $N=90000000$ improves the $P$ bound: replace $\zeta(\sigma)^d$ by $98650854/N^2$, set $\sigma=2$, restrict $X\ge N$. At $10^{-2}$ the exact first passing $X$ over the same $r$ grid is **201829330327**, $r=32$.

**A no-go independent of optimizing the moment parameter.** The current dense list needs at least eight bytes per index on a 64-bit Python build, so even 128 GiB of pointers hold fewer than 17,200,000,000 entries. Consider the positive envelope obtained by taking the two theta weights in absolute value and replacing $|a_m|$ by $d_d(m)$. For every such memory-fitting cutoff it still contains all $10^8$ indices $17200000000<m\le17300000000$, each with divisor bound at least 1. Restrict $1\le y\le1.01$ and the first $d-1$ convolution coordinates to $[l/10,(l+1)/10]$, $l=16,15$ respectively. The remaining coordinate is at most $l/10$ by the product constraint. Hence this positive envelope divided by $S_d$ is **at least**
$$
 \frac{2^{d+1}10^8\log(1.01)\log(1+1/l)^{d-1}}{S_d}
 \exp\left(-\pi\frac{(d-1)(l+1)^2+l^2}{100}\right),
$$
which exceeds 692 for $T$ and 354603 for $P$. This rules out even a unit error **by that dense absolute-divisor method**, not streaming, better coefficient majorants, tilted contours, cancellation or all possible nonvanishing proofs. The actual signed tail is not bounded below here. Supplementary exact replay of the last two calculations:

```python
import sys
sys.path.insert(0,'attacks/checks')
from astra63_w20_spar2_voronoi_rj_bezout_check import *
s=HALF+I*x.bracket(rat(x.GAMMAS[0]))
for d,l in [(5,16),(6,15)]:
    assert 17300000000*101*10**d<100*p0**2*l**d
    L=(2*lni(p0)-d*x.LNPI/2)
    norm=(s*L).exp()*x.gamma(s/2)**d
    mass=(2**(d+1)*10**8*(lni(101)-lni(100))*(lni(l+1)-lni(l))**(d-1)*
          (-PI*((d-1)*(l+1)**2+l**2)/100).exp())
    print(d,mass.lo()//norm.hi())
    if d==6:
        c=(x.LN2+lni(98650854)-2*lni(90000000)+2*lni(10)-C(norm.norm(),0,norm.e+1).log())
        cand=[((c+r*L+d*real(x.gamma(ONE*r/2)).log())/(r-2),r,2) for r in range(3,161)]
        w,r,_=min(cand,key=lambda v:v[0].a)
        n=w.exp().a//U+1;check_frontier(cand,w,n);print(r,n)
```

### B6. Reproduction and literal scope

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra63_w20_spar2_voronoi_rj_bezout_check.py --selftest
```

The run returned 0, recomputing all four ledgers, 48 norm intervals, the first-zero isolation, 15 primary Dirichlet disks and the six direct cutoffs. Sixteen deliberately corrupted controls were rejected (scale, interval, zero/wide disks, inadequate supersolution, missing row, all five corrupted witnesses, both adjacent-cut errors, false optimum, displaced zero, wrong discriminant). The two supplementary Python blocks above were also executed separately. The self-test checks numerical and finite algebra assertions, not general analytic theorems by sampling.

The run byte-compares all 41 regular members of *the 346624-byte archive* *(private archive)*, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, with the pinned `9e966fe6d35728efbdbe1f07b2d92709b70ebce7` blobs and working copies. Exact member bindings:

* [statements_only/ArtinHolomorphy.lean:24–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L51), [57–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L57-L60): local invariant-space determinants and entire continuation for **genuine** nontrivial irreducibles over all number-field Galois extensions, not the virtual B1 family.
* [statements_only/DedekindConjecture.lean:10–24](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24): both quotient and compositum assertions. The transfer in B4 is restricted to subfields of one ordinary splitting field at a time.
* [statements_only/ExtendedRiemannHypothesis.lean:8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14): line location for the positive-real-part zeros of the pole-removed zeta of **every** number field. Neither the radius law nor the calculations assume that statement. No terminal placeholder is invoked as a theorem.

## List A — Technical uncertainties, open global obstructions and Gate C verdict

1. **Carbon.** The proof route as written fails twice. $\mathrm{Ind}_{H_{20}}\chi_4=6_s$; even setting this aside, Brauer meromorphy, all the displayed twist FEs, local Ramanujan bounds and a coprime entire companion product do not imply pole propagation at a given prime. The virtual family is not a genuine binary irreducible and has different conductor and root data. It does not disprove a new theorem exploiting those exact Galois data or a separately established global restriction on polar sets. A positive lower-density constant is not supplied by Gauss inversion. No assertion here concerns the distinct composite-shift proposal.
2. **R-J.** The fixed power saving for the unshifted arithmetic pair is **open**. The new separation characterization is not itself a separation estimate at zero shift. Even no common zero need not imply R-J; a common zero need not be a pole. The five directed estimates, lifted Frobenius data, and two ordinary oriented estimates remain separate. The finite calculation does not approach a proof by extrapolation.
3. **41959.** The earlier [quintic derivative and zero census](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L293-L297) do not certify $P(\rho_1)$ or $T(\rho_1)$. Nonzero $P$ would exclude a quotient pole; nonzero $T$ with $B'\ne0$ would exclude either triplet pole. These implications are unconditional; applying either now would be unjustified. A different tail certificate, not simply a few more Taylor coefficients, could change feasibility.
4. **Gate C** ([rules](../../STRENGTH_LEDGER.md#L3-L8), [anchors](../../STRENGTH_LEDGER.md#L16-L21), [OBL-Z2-HOLO](../../STRENGTH_LEDGER.md#L33)). **ZFC $\Rightarrow$** the narrow FE counterexample, exact normalized law, separation equivalence and generic-shift theorem, full-cone deletion result, finite norm bounds and specified cost bounds. **R-J $\Rightarrow$ no $Z,P$ collision $\Rightarrow$ DED-A5-RHO4** and the two ordinary Dedekind tests inside that closure; **plus two ordinary imbalances $\Rightarrow$ ARTIN-A5-PAIR**, plus the five spin imbalances for the specified lift $\Rightarrow$ its spin holomorphy. No reverse arrow from an archive anchor to R-J, no unconditional solution of these benchmarks and no universal `ANCHOR-ARTIN`, `ANCHOR-DED` or `ANCHOR-ERH` closure. The equivalence alone earns no gap-reduction credit. **Foundational leverage:** the same finite convolution problem encodes a simultaneous zeta/Hecke zero and a directed multiplicity excess, while the exact column phases and the residual polar channel explain why boundary norms and meromorphic Gauss recombination lose the needed information.
