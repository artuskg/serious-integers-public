# Euler projections, a one-population escape theorem and the order-five test at 41959

Wave 20 · Round 10 · **Gate C 0/6** · [Active corrections](ACTIVE_ERRATA.md) · [Programme C brief](wave21_strategic_consensus_sol_fable_carbon.md#L45-L69) · [Standalone verifier](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py).

**Verdict.** The leading Booker data have honest Euler projection relations, including on nonprincipal modes. Their primitive kernels are large enough to preserve both periods and *all* these relations on a divisor-closed family containing every sufficiently large prime and every fixed-length product of sufficiently large primes. Cyclic differentiation alone leaves this obstruction intact. A finite-value argument gives a one-population escape theorem for general Euler alphabets. Full reciprocity forces primitive twists at every powerful level in (8). The degree-six frequency estimate is unconditional. Counting the remaining common zeros is open. At 41959, order five survives the enlarged exact integer test. Four harmonic tests nevertheless force a gap around the centre and a first orbit before height $.524$.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL denotes a paper proof and EXACT-COMPUTED denotes a finite certificate with its analytic error argument. The middle tag `unchecked` records pending independent review of this submission. The executable tests below were run. No proof assistant or fresh external audit is claimed.

### 1.1 The actual distribution relations [theorem | unchecked | class]

Use the even doublet notation of [Round 9 §§1.1–1.2](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L9-L45). Fix a pole $\rho=\beta+i\tau$, $1/2<\beta<1$, of order $j$, with $c=[L]_{\rho,-j}\ne0$. The additive sign in $L_\alpha$ is $\exp(-2\pi i n\alpha)$. Let $\epsilon=(-1)^e W$, with scalar infinity shift $e$ and root number $W$. Work first with meromorphic germs
$$
F_m(x)=m^{2s-1}L_{x/m}(s),\qquad
G_m(x)=\epsilon N^{s-1/2}m^{2s-1}L^\vee_{-x/(Nm)}(s).
$$
Here $G_m$ is a row, separate from the spin ten in §1.6. The domains are the units of $hm$ for $h=1,N$ respectively, $(m,N)=1$. Write $Z_m$ for either row and $(a_p,\Delta_p)$ for the corresponding good Euler trace and determinant, dualized on the second side. The CRT slices of $F_{\ell q}$ at $x=c_0\bmod\ell$ and $G_q$ at $x=t\bmod N$ give the requested $A_{\ell q}^{(c_0)},B_q^t$ after extraction. For any positive coprime $u,v$ away from $N$, the leading Booker bracket at $u/v$, multiplied by $(uv)^{s-1/2}$, is exactly $F_v(u)-G_u(v)$. Its regularity means equality of **all** principal-part coefficients at $\rho$.

For $p\nmid N$ let $\pi_p$ sum over the unit lifts from $hm$ to $hmp$, let $\iota_p$ pull a lower row back by reduction, and put $T_p Z(x)=Z(px)$ when $p\nmid hm$. Then
$$
\boxed{
\pi_p Z_{mp}=
\begin{cases}
(a_p p^s I-\Delta_p T_p-p^{2s-1}T_p^{-1}) Z_m,&p\nmid m,\\
a_p p^s Z_m-\Delta_p p^{2s-1}\iota_p Z_{m/p},&p\mid m .
\end{cases}}\tag{1}
$$
In the second line $\iota_p$ maps level $m/p$ to $m$. In the first line the operator also moves the fixed chart index. Thus summing the $\ell$-coordinate acts on $F_q$ by (1), and summing the $q$-coordinate acts on $F_\ell$ with $T_q$ permuting the $\ell$-charts. A single fixed chart generally has no scalar norm.

**Proof.** Sum first in absolute convergence. Among all $p$ lifts only indices divisible by $p$ survive. On writing the index $pn$ use $a_{pn}=a_pa_n-\Delta_p a_{n/p}$, with a nonintegral index contributing zero. The second summand has phase with numerator $px$, which reduces a level when $p\mid m$. When $p\nmid m$ there is one excluded lift divisible by $p$, contributing the old phase at $p^{-1}x$. These give exactly the three coefficients in (1). Continue meromorphically. For example multiplying by $p^s$ at order $-j$ gives $p^\rho\sum_{b\ge0}(\log p)^b[Z]_{-j-b}/b!$. Dropping the higher jets is unjustified away from the top order of that row.

For different primes these projections commute, including on the second line, by CRT. A translation by a unit descends to the translated row on reduction. Also $\pi_p\iota_p$ is multiplication by $p-1$ or $p$ respectively, and $\iota_p\pi_p$ sums the translates by the kernel of reduction. These are actual compatible trace and restriction maps. On a lower character $\chi$ the first line has multiplier $a_p p^s-\Delta_p\chi(p)-p^{2s-1}\chi(p)^{-1}$. In particular, a trace from a new prime kills every mode nontrivial on its kernel. For the mean of $F_q$ at $-j$ this gives
$$
(q-1)\operatorname{avg} A_q=c(a_q q^\rho-\Delta_q-q^{2\rho-1}).\tag{2}
$$

### 1.2 Which derivative acts [theorem | unchecked | class]

For any order-$n$ permutation $S$, let $D_n=\sum_{j=1}^{n-1}jS^j$. Direct subtraction gives $(S-1)D_n=n-\operatorname{Tr}_S$. On the nonconstant eigenspaces over characteristic zero the derivative is invertible with eigenvalue $n/(\lambda-1)$. On constants its eigenvalue is $n(n-1)/2$. For a generator of a full lift kernel the trace is precisely $\iota_p\pi_p$. On the augmentation space of that kernel the derivative preserves every Fourier support. In an integral module reduced modulo a divisor of $n$, invariance of $D_n f$ would require $\operatorname{Tr}_S f=0$ there. Neither a lattice in the polar values nor this divisibility follows from (1). Even formally at $p=83$ modulo 41 the constant-channel multiplier as a polynomial in $Y=p^s$ has quadratic coefficient $-1/83\ne0$.

There are three different actions for $q-1=rD$ with $r$ prime.

* Translation by a generator on the $q$-unit arguments has order $q-1$. On the additive phases this is the action on $\zeta_q$, coefficient by coefficient with the Euler letters held fixed.
* Its order-$r$ subgroup sums over a proper coset when $D>1$. For $q=83,r=41$ the phases at index one have distinct quadratic-residue and nonresidue period sums. Their sum is $-1$. They differ because their difference polynomial of degree at most 82 has zero constant term and is not a multiple of $\Phi_{83}$. So even on the Dirichlet side a proper trace is not the full deletion operator.
* The proposed $\operatorname{Gal}(\mathbb Q(\zeta_r)/\mathbb Q)$ on the Fourier matrix has order $r-1$. It permutes nonzero $r$-frequencies by multiplication. This action is separate from translation. On complex polar coefficients one cannot infer semilinear equivariance by moving roots of unity inside an analytically continued sum. On the nonzero labels its permutation trace keeps their aggregate and forgets all differences. For instance two opposite weights on distinct labels sum to zero while their derivative is nonzero. Section 1.4 supplies a legitimate coefficient-field action **after** interpolation.

[Exact checks](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L249-L326) cover eight cyclic orders from 2 to 82, both Gaussian periods and 2,784 Laurent-polynomial coefficient comparisons modulo the appropriate cyclotomic polynomial, including both signs, nontrivial determinants and prime powers. They check algebraic identities. They do not evaluate a conjectural genuine polar coefficient.

### 1.3 A simultaneous obstruction with nonprincipal norms [counterexample | unchecked | class]

Let $N\ge5$. For each side use every level in the divisor-closed set
$$
\mathcal T=\left\{m:(m,N)=1,\quad \sum_{p\mid m}1/p<1/4\right\}.\tag{3}
$$
It includes arbitrary powers of each good prime at least five, each fixed number of sufficiently large prime factors, all products of a suitably thin infinite prime set, and every helper $\ell q$ with fixed $\ell\ge5$ for sufficiently large $q$. On this set the two periods, reciprocal equality, (1) on every divisor edge, its iterates and all its group-ring translates admit a common model for **arbitrary good local letters**. One can prescribe a nonzero principal part at $(1,1)$ and all $G_1$ entries consistent with it. The construction works in the module of finite principal parts with holomorphic multipliers, hence also with all induced jet equations. The new primitive components may be arbitrarily large.

**Construction.** Attach a value to a terminal primitive pair. Reduce $u$ to its least positive residue modulo $v$ if $u>v$, or $v$ modulo $Nu$ if $v>Nu$. At most one move applies. Both forward period moves $u\mapsto u+v$, $v\mapsto v+Nu$ leave the terminal pair unchanged. Use the same value for $F_v(u)$ and $G_u(v)$, assigning unused terminal cells arbitrarily at the end. This enforces the periods and all positive reciprocal comparisons, including arguments outside the chosen tower. Process $F_m$ at key $m$ and the **whole** $G_m$ at key $2m$, breaking ties toward $F$. At level one assign the base data first.

At a new row write its modulus $hm$. Equation (1) prescribes the sum in every last prime digit, for each $p\mid m$. These face sums are compatible. Indeed summing a second digit commutes with unit translations and with inflation at a different prime. Substitution of the lower equations gives the two commuting Euler recurrences. To realize the sums start with zero. Correct a face by placing its deficit on one distinguished lift in the $p$-coordinate, leaving all other coordinates alone. Choose digit one at exponent one, high digit zero thereafter. The deficit has zero sums in all previously treated directions by compatibility, so this correction preserves those faces. No division is needed.

Only the initial interval $x\le m/2$ on the first side or $x\le2m$ on the second can have been assigned already. Indeed later inputs are terminal, and neither coordinate can increase under reduction from a row of smaller key. Earlier inputs within this row cannot reach later terminal cells. Fix unused cells in the initial interval and correct that interval in **increasing** order. At a unit $x$ use the signed array
$$
\prod_{p\mid m}(1-\mathcal S_{d_p})\,\mathbf 1_x,
\qquad d_p\in\{hm/p,2hm/p\},
$$
where $\mathcal S_d$ shifts a point mass forward by $d$. Choose $d_p$ so $x+d_p$ is a unit at $p$. At a higher power this is automatic, and at exponent one at most one choice is bad. Other shifts preserve that coordinate. All vertices are units, with the same $h$ chart. Every face sum vanishes by pairing. The total displacement is strictly below $hm/2$, so there is no wrap and every other vertex is later. Add the deficit times this array. The late part may now be read off as new terminal values. This proves the assertion inductively without a bounded-rank or independence assumption.

At each sufficiently large prime row one can also arrange **all nonprincipal frequencies** to be present. Differences of two free unit cells in one chart preserve its sum. On the first side the upper half generates by ratios, since it contains $-k$ for $1\le k\le(q-1)/2$, including $-1$, and $2\cdot(q-1)/2=-1\bmod q$. On the other side more than half the units are free per chart for large $q$ when $N\ge5$. No nonprincipal character is constant there. Avoid the finite collection of proper affine hyperplanes at each step. This also shows why higher correlations formed by linearly differentiating these rows supply no automatic smallness.

**Compatibility with the older mean test.** At $N\ge300$ one may additionally impose all out-of-tower $F_m$ sums and all out-of-tower $G_m$ chart sums for $m\ge3$, $(m,N)=1$. Use the same ordering and the single fresh terminal cell in [Round 9 §2](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L91-L104). Prescribe $G_1(2)$ consistently with $F_2(1)$ when needed. No tower row has an outside divisor. At $d=1-\beta=1/5$ the degree-ten support bound permits full rows. Thus these extra nonprincipal relations on (3) still do not cross the $4/5$ information barrier. The model makes **no** claim of all-modulus Euler compatibility outside (3), a global Dirichlet series, common analytic zeros or a bound on genuine nonlinear moments.

[Finite replay](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L331-L462) uses $N=17$ as a test level and specializes the 41959 good trace letters in $\mathbb F_{1000000439}$, with determinant one and $Y^5=p^4$. The fifth root is unique. This tests the formal recurrences at the endpoint without identifying a complex germ with a finite-field element. The 34 rows include $11\cdot13\cdot19$, $11^2\cdot13$ and $7\cdot83$. All 82,501 entries passed the period checks and 16,252 marginal equations passed exactly.

### 1.4 One population, no new cyclotomic ramification [implication | unchecked | class]

Here is a transport criterion without a group classification, six exponentials or a lower density of any Frobenius class. It strengthens the [one-population argument in the Phase 2 lab](../persistent/astra63_phase2_unified_lab/ROUND6_REPORT.md#L7-L53) by removing its auxiliary colour split and allowing a general Euler polynomial.

Fix $N$, $1/2<\Re\rho<1$, $c\ne0$. Assume the two scalar row periods and reciprocal comparisons of §1.1, the prime sums
$$
\sum_{x\in(\mathbb Z/q)^\times} A_q(x)
=c\,q^{2\rho-1}\{q(1-P_q(q^{-\rho}))-1\},\qquad
P_q(X)=1+\sum_{i=1}^h b_{qi}X^i,\tag{4}
$$
with $P_q$ in a fixed finite set, and the following sampling conditions.

1. On every sufficiently large dyadic scale $X$ there are $\gg X/\log X$ ordinary primes in $[\delta_0 X,X]$ with $q-1=rD$, $r>X^a$ prime for a fixed $2/3<a<1$ and fixed $\delta_0>0$.
2. For each fixed finite helper list, including 1, the sum over these moduli of Fourier support sizes on the moving units for $A_{\ell q}$ with a fixed unit input modulo $\ell$ and every $B_q^t$ is $O(X^{1+\theta_0})$ for some fixed $\theta_0<a$. All fixed charts are included. Support here may include the constant.

**Conclusion.** No such system exists. Formula (4) is automatic for an Euler local series $1/P_q$ at a leading pole, since the unit additive mean equals one on $q$-multiples and $-1/(q-1)$ elsewhere. Finite-image Artin representations of any fixed dimension have a finite polynomial alphabet. More generally integral coefficients of bounded algebraic degree with all conjugates bounded suffice, by bounding the integer coefficients of their minimal polynomials. For a bounded-dimensional representation one needs this control on enough power traces to obtain the polynomial, or on the polynomial itself. Bounded complex magnitude and degree without a height or integrality restriction would not give finiteness. For example $a_q=(1+q^{2\rho-1})/q^\rho$ at rational $\rho\in(1/2,1)$ has bounded degree and bounded conjugates, yet makes the determinant-one right side in (2) vanish. The analytic bracket and sparse support hypotheses for higher degree remain separate.

**Sampling.** Choose $x<1$ near 1 and $\theta$ with $\max(0,\theta_0)<\theta<x-1+a$ and $3(1-a)<2x-1$. With $X=2^i$ use the lower block $Y=2^{\lfloor xi\rfloor}$. Retain one most frequent unit class $w\bmod N$ in each block. In what follows $w$ is the class of the current block. Its helpers are selected by looking one block down. The lower block selects its own helpers by looking a further block down. For every $t\in(\mathbb Z/N)^\times$ take a fixed-list helper prime $\ell\equiv t/w\bmod N$ for which the lower prime set has positive relative density in each unit class mod $\ell$. For $t=w$ use **1**, to retain $A_q$ itself. Here is the CRT argument. For a lower density $\delta$ relative to $Y/\log Y$ take $J$ candidate primes with $\sum 1/(\ell-1)>\log(4/\delta)$ in the progression. If all fail at density $\delta/(4J)$ remove one deficient cell per prime. The remaining density is at least $3\delta/4$, whereas CRT and the fixed-modulus prime number theorem give at most $\prod(1-1/(\ell-1))+o(1)<\delta/4+o(1)$. There are only finitely many candidate lists. Make these choices before the sparse deletions.

Sample each chart of $A_{\ell q}$ at lower primes $p$ in its class, using $B_p^t(\ell q)$. Sample $B_q^t$ at $\ell' p$ using the lower block's helper for $t$, obtaining $A_{\ell' p}(q)$. In each comparison the residue modulo $N$ and the correct helper chart are retained. Use a finite bottom band with all needed charts as starting values. Build upward, deleting rows of support above $X^\theta$ and bad sample moduli. For any of the common lower samples, the fourth moment
$$
 M_q=\sum_{\chi\ne1}|\operatorname{avg}_n\chi(n)|^4,\qquad
 \sum_{q\asymp X}M_q\ll X^{2-2x+o(1)}
$$
follows by the multiplicative large sieve on the squared sum. Products have at most two ordered representations after removing the fixed multiplier. Thus keeping $M_q\le X^{1-2x+\epsilon}$ costs only $O(X^{1-\epsilon+o(1)})$ primes. The support cut costs $O(X^{1+\theta_0-\theta})$. Both are uniform power savings, so the required lower densities persist after the deletions by induction, even in the fixed helper classes.

Fourier inversion and Hölder bound relative error on each discrete-log fibre modulo $D$ by $D^{3/4}M_q^{1/4}=o(1)$ for small fixed $\epsilon$. Every fibre therefore has $\gg X^{x-1+a}/\log X>2X^\theta$ sample points with distinct log residues mod $r$, because sample integers are distinct below $q$. A vanishing sum on at most $2X^\theta$ frequencies vanishes identically. Group by $r$-frequency on each fibre, use the prime Fourier minor theorem, then invert in $D$. For the minor, divide the alternating determinant by the Vandermonde and reduce the integral quotient at $1-\zeta_r$. Its value is $\prod_{i<j}(e_j-e_i)/(j-i)\not\equiv0\bmod r$ for distinct increasing exponents in $[0,r)$. This proves uniqueness on a union of two possible supports.

**The new induction.** Take a basis of the span of the finitely many bottom *values* over $\overline{\mathbb Q}$. Their coordinates lie in one number field $E$. Interpolation on the actual support puts all subsequent values in that span, since only roots of unity and sampled values enter. Choose $R_0$ above every ramified prime of $E$, and enlarge the coordinate field once to
$$E_0=E(\zeta_{p^b}:p\le R_0,\ p\text{ prime},\ b\ge1,\ p^b\le R_0^2).$$
Every exceptional row whose large prime $r\le R_0$ has $q-1=rD<r^2\le R_0^2$, since $D<r$. Its interpolation can never introduce ramification above $R_0$. Only finitely many such rows occur.

Inductively the sampled coordinates lie in $E_0$. At $r>R_0$ every automorphism of $\zeta_r$ extends fixing $E_0(\zeta_D)$, by total ramification versus unramifiedness at $r$. In each basis coordinate conjugate the interpolation equations, including their coefficients and Fourier matrix. The right sides are fixed. By uniqueness on the union of the supports, a nonzero $r$-frequency would force all $r-1$ conjugate frequencies at its $D$-index. This exceeds $X^\theta$ for large blocks, taking the bottom cutoff large enough from the outset. The row thus depends only on its $D$-fibre. Each value is **attained by an earlier row** because every fibre was sampled. This returns the coordinates to $E_0$ before the next step, even if the same $r$ divides many ancestors. The finite exceptional rows and bottom rows therefore give a single finite value set $\mathcal C$. No Galois action on arbitrary complex Laurent coefficients, independence of predecessor factors or second population is used.

**Integer closing argument.** Equation (4) is now a sum of values from $\mathcal C$ with multiplicities at most $X$. Set $b=|\mathcal C|$, $m=3b+2$, $0<\xi<1/(2m)$. In any interval of length $X^\xi$ take $m$ distinct $q_i=P+t_i$ with the same polynomial, $P$ integral, $0\le t_i\le X^\xi+1$. Map integer vectors in $[0,\sqrt X]^m$ to their coordinate sum and their $b$ pairings with the multiplicity columns. The number of images is $O_m(X^{(1+3b)/2})$. A collision gives integers $u_i$, not all zero, $|u_i|\le\sqrt X$, annihilating those columns and summing to zero. The first nonzero $S_k=\sum u_i t_i^k$ has $1\le k<m$ and $|S_k|\ge1$ by Vandermonde. For each fixed exponent $\gamma$ on the right of (4),
$$
\sum_i u_i(P+t_i)^\gamma
=P^{\gamma-k}\{\tbinom{\gamma}{k}S_k+O(X^{-1/2+m\xi})\}.
$$
This follows by the Taylor remainder after term $k$. The exponents in (4) are $(2-i)\rho$ and $2\rho-1$. The leading exponent is $\rho$ for nonzero linear coefficient, otherwise $2\rho-1$. It has real part strictly between zero and one, hence nonzero binomial coefficient. Every other nonconstant term has strictly smaller real part, with the same $S_k$. This contradicts the collision. There are only $O(X^{1-\xi})$ possible integers after summing over intervals and letters, contradicting the sampling population. The integer multiplicities are essential to this proof.

### 1.5 Preprint-independent escape bounds [theorem | unchecked | class]

Here is the general-denominator version. Let $m\ge1$ be a degree bound for the entire **denominators** detecting a nonprincipal frequency. Set
$$
 a_* =3-2.4e^{-.2609/8},\quad
 r_m=\begin{cases}4&m=1,\\2&m=2,\\1&m\ge3,\end{cases}
\quad b_m=1-\frac{1+a_*}{\max(m,\ 4+2(1-a_*)/r_m)}.\tag{5}
$$
The [outward computation](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L464-L539) gives

|degree $m$|1|2|3 or 4|5|6|9|10|
|---|---:|---:|---:|---:|---:|---:|---:|
|$b_m$ approximately|.59701815|.61207255|.63904157|.66459851|.72049875|.81366584|.83229925|

**Quantifiers.** Write $X_\lambda=1+|\Im\lambda|$, $J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|$, $M_\pm(R)=\sum_{R\le\pm\Im\lambda<2R}J_\lambda^2$ over distinct poles. For every pole with $b_m<\beta<1$, every $\nu>0$ and each end separately,
$$
\limsup_{R\to\infty}R^{1-2\beta+\nu}M_\pm(R)=\infty,\qquad
\limsup_{\pm\Im\lambda\to\infty}X_\lambda^{1-\beta+\nu}J_\lambda=\infty.\tag{6}
$$
The analytic hypotheses are the following, also for the conjugate object.

* The Euler sum (4) holds, and failure on the positive end forces regularity of the fixed rational leading brackets at the seed. This is the analytic input for the row periods and comparisons in §1.4.
* For fixed helpers and conductor charts each nonconstant mode at large $q$ requires a zero at $\rho$ of one of finitely many fixed entire factors twisted by a nonprincipal character mod $q$, up to inversion and fixed relabelling of bounded multiplicity. A factor of degree $m'\le m$ has conductor $Dq^{m'}$ with $D$ fixed, finitely many archimedean types with real nonnegative shifts, unit root number in modulus, a standard completed functional equation with reflected dual, finite order and Dirichlet coefficients bounded by $O_\epsilon(n^\epsilon)$ also for its dual and reciprocal. Away from fixed primes twisting multiplies each coefficient by the character. Fixed local changes must be absorbed in the fixed bases. Take $1\le m'\le m$.

**Prime arithmetic.** For $2/3<a<a_*$, the shifted-prime log sum above $\sqrt X$ is $(1/2+o(1))X$ by Bombieri–Vinogradov and the log factorization of $q-1$ (prime powers beyond the first cost $o(X)$). The charge through $X^a$ is at most
$$\big(.2391+8\log(2.4/(3-a))+o(1)\big)X.$$
Use the published Baker–Harman estimate, *Shifted primes without large prime factors*, Acta Arith. 83 (1998), §7 (7.2)–(7.3), and Fouvry's $8/(3-u)$ on $[.6,5/7]$. For the latter, sum the almost-all-moduli inequality on $X^u/2<p\le X^u$ with weight $\log p$. Exceptional moduli $O(X^u/\log^A X)$ cost $o(X/\log X)$ by the trivial bound. Normalize by $\log X/(X\log2)$, dominate by ordinary Brun–Titchmarsh and integrate by reverse Fatou. Each interior prime occupies width $\log2/\log X$. Endpoint blocks cost $o(X)$. The strict deficit gives the positive lower block density since a predecessor has at most one such large factor. See [Round 8 §1.3](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L46-L60).

For a separate computation from the published step constants, use Konyagin–Pomerance–Shparlinski, *On the Distribution of Pseudopowers*, Lemma 6 (Harman, *Prime-Detecting Sieves*, Table 8.1 and Theorems 8.2, 8.4). The integral of $1+150(u-.5)^2$ through $.51$ is $.01005$. Right-end steps including $.533$ sum to $.107405$ through $.56$. Continue with $14/(12-13u)$ less $\log(4(1-u)/(3u))$ only up to $4/7$, then without the log to $.6$. The resulting charge is $.24289196507770\ldots$. Substituting this for $.2391$ gives $a_0=.67590612245041\ldots$ and $b_{10,0}=.83240938775495\ldots$. **Both** routes beat $333/400$ and $5/6$. They use published sieve estimates as theorems. Neither depends on Li's tables. The first matches the earlier Round 8 binary number, with a single population and integer closure.

**Fixed-point count.** Put $d=1-\beta$, choose $a<a_*$ near $a_*$ and let
$$
 L_0=(1-a)/(1-2d),\quad U=(1+a)/(2d).
$$
Equation (5) permits $B>L_0$ with $(1+1/r_m)B<U$ and $r_m m/2<U$ (for $m=1,2$ this last left side is 2). On a block of length $X^t$ take $k=\lceil B/t\rceil$. For $t\le m'/2+o(1)$ this gives
$$
B\le kt\le\max(r_m m/2,(1+1/r_m)B)+o(1)<U.
$$
Indeed split at $k\le r_m$, otherwise use $(k-1)t<B$. The primitive large sieve after powering therefore costs
$$
 X^{\max(2-(1-2d)kt,\,2dkt)+o(1)}\quad\text{with both exponents strictly below }1+a.
$$

For details split at $\sqrt D q^{m'/2}$ using the Mellin integral of the raw denominator at $\rho+z$ with $e^{z^2}/z$ and that scale to power $z$, shifting and reflecting as in [Round 4 §2.2](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L39-L60). The first weight is $1+O_A(u^A)$ at zero. The reflected gamma ratio has no poles on $\Re z\ge0$ and is regular a little to its left. Thus both weights have uniformly bounded dyadic variation and rapid decay at infinity. Multiply by the reciprocal polynomial through $X^\lambda$ for fixed small $\lambda>0$. The first sharp part through $X^{m'/2-\lambda}$ becomes 1 plus blocks at $X^\lambda<n\ll X^{m'/2}$ with common coefficients $\ll n^{-\beta+o(1)}$. For fixed $\lambda$, powering gives a bounded-fold divisor loss. The large sieve above threshold $(\log X)^{-2}$ gives the displayed bound. Moving endpoints use maximal partial sums by binary decomposition.

For the first transition up to $X^{m'/2+\lambda}$ use the trivial reciprocal cost $X^{\lambda d+o(1)}$. For the reflected sum the ratio of its absolute envelope to $n^{-\beta}$ is $O(X^{(2\beta-1)(t-m'/2)})$ per block. For $t<m'( \beta-1/2)/(2\beta)$ the entire block is negligible even by absolute summation, taking $\lambda$ small. Else $k$ is bounded independently of $\lambda$ and the same powering estimate costs only $O(\lambda)$ extra in the exponent. In these comparisons $t$ denotes log length divided by $\log X$ and the upper length can exceed $m'/2$ by $\lambda$. Take $\lambda$ sufficiently small **after** fixing the strict margins. Off the exceptional characters the product differs from 1 by $o(1)$, so no zero occurs. This gives hypothesis 2 of §1.4. Conjugation handles the other end.

**Applications.** For a genuine even binary icosahedral doublet and fixed Dirichlet twists take $m=10$, the [degree-ten monomial denominator](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L221). The same degree applies to the untwisted virtual 41959 function $H^2/G$ by the [local and infinity checks](../persistent/astra63_phase2_unified_lab/ROUND6_REPORT.md#L55-L60). To recall the first hypothesis, a failure implies $M_+(R)\ll R^{2\beta-1-\eta}$ by the Brauer count for the pointwise case. Reflection and the analytic gamma multiplier give $\sum X_\lambda^{\Re\lambda}J_\lambda\ll R^{\beta+1/2-\eta/2}\sqrt{\log R}$ on a block. The [fixed-angle Booker calculation](astra63_w20_r4_twist_sieve_below_9_10_and_41959_spectral.md#L105-L115) with an even weight at least four then gives a normalized boundary integral $O(v^{-\beta+\eta/3})$, $v=2\sin(\delta/2)$. The opposite end is exponentially suppressed. Leading Mellin inversion gives regularity at $\rho$, including higher-order coefficients. Separating each fixed additive phase by its finitely many unit characters leaves a normally convergent bad-prime sum in $\Re s>0$. Every moving nonprincipal mode therefore needs the asserted twisted denominator zero. No nonvanishing of the six is used here.

**A concrete non-icosahedral instance.** Let $\sigma$ be the standard representation of the splitting field of $X^3-4X+1$, $\chi_5$ the quadratic character mod 5. The even virtual doublet $\chi_5\psi^2\sigma$ has
$$L=\frac{L(\chi_5)L(\chi_5\otimes\sigma)}{L(\chi_5\chi_{229})},\qquad b_1=.5970181479615799\ldots.$$
Indeed the cubic has no rational root and discriminant 229, positive prime, giving a totally real $S_3$ extension. On identity, transposition and three-cycle the Adams square has values $2,2,-1$ and equals $1+\sigma-\mathrm{sgn}$. It is virtual, with sign multiplicity $-1$. At 229 the tame inertia transposition is normal in the decomposition group, hence that group is $C_2$. The restriction of the Adams square is two trivial characters. At every other place the original decomposition group is cyclic or trivial, so the local Adams square is again genuine. The twist has conductor $5^2$, determinant one, infinity shift zero, and two unit roots at good primes. The standard factor is dihedral and induced from an order-three character on the quadratic subfield. All three fixed factors are entire, and all moving primitive denominators are nonprincipal degree-one Dirichlet functions. The same reflection, Brauer count, contour closure for a quotient of entire finite-order factors and degree-two gamma calculation apply. This verifies the inputs of (6) without asserting the existence of a pole in that range. The [finite checks](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L2107-L2116) cover the cubic and character arithmetic.

### 1.6 What order five forces at 41959 [implication | unchecked | instance]

Put $P=41959$, $z=s-1/2$. Revert to the spin notation $G=4_s+6_s$, $H=6_s$, $U=G+a$, $V=G+b$, $Q_s=H+a+b$ in the representation ring. Use the same letters for completed factors in divisor statements. Let $g$ be the central order of the ten $G$. [Round 9](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L106-L150) gives $g\in\{1,3,5\}$. The actual six has central order one and no other real zero by the [six census](astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md#L9-L65). At $g=5$ the virtual quotient has a pole of order three at the centre.

**New necessary conditions at $g=5$.** Write $y=|\Im z|$. The ten has no other real zero. Its first positive height lies strictly between $.16$ and $.524$. Through height $.316$ its only possible noncentral orbit is a single simple pair on the critical line. In particular every off-axis quartet has $y>.316$. These statements include all multiplicities and the empty-window alternative. No positional assumption on a numerical fit enters their proof.

Use
$$
 h_j(z)=\Re\big[(\sinh(z/4)/(z/4))^8\cosh(jz/2)\big],\qquad
 K_{c,t}(z)=\tfrac12\Re\left(\frac w{w^2-z^2}+\frac{\bar w}{\bar w^2-z^2}\right),\quad w=c+it.
$$
For the four [integer coefficient vectors and edge checks](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L729-L957) divide each entry of `DUALS` by $10^{14}$, with the last denoted $u$. Write $D=\sum_{j=0}^{38}c_j h_j+uK_{1.5,0}$ separately in each row. Let $a$ be the dividing height. The outside domain is $y\ge a$ throughout $|\Re z|\le.5$. Each test is nonnegative on its outside domain.

|row|$a$|additional lower bounds on $y\le a$|upper bound for residual sum|certified edge segments|
|---|---:|---|---:|---:|
|0|.45|$>1/4$, on axes $>1/2$|.995|57,674|
|1|.45|none|−.482|64,585|
|2|.316|$>1/4$|.999|43,204|
|3|.524|none|−.089|85,713|

The residual upper bound starts at $\sum c_j(\sum_G h_j-5)+u(33-10/3)$ since $\sum_G K_{1.5,0}<33$ and $u>0$. Rows 0 and 1 **also** subtract $2(D(.16i)-.0001)$. Their spline coefficients are all positive, so on the real axis $D(x)\ge D(0)$. The lower bound $D(.16i)-.0001$ on the imaginary segment $[0,.16i]$ is checked separately. Thus these two rows apply after removing any additional real pair or any critical-line pair of height at most $.16$. Row 0 then makes every further orbit through $.45$ unaffordable. Row 1 gives a negative upper bound on a sum over the remaining outside region. This excludes both kinds of removed pair. Without removing any pair, row 2 excludes four or more noncentral atoms through $.316$, and row 3 rules out an empty open window up to $.524$. This proves the assertions by symmetry and integer multiplicity.

**Continuous certification.** For the rows in order, $\sum|c_j|\cosh(j/4)<L$ with $L=3,101,1,101$. At $y\ge50$ the spline part costs at most $2L(4/y)^8<u/(4+y^2)$ by monotonicity, and $K_{1.5,0}\ge1/(4+y^2)$ by the simple fractions. On the remaining rectangles apply the harmonic minimum principle. For the outside region check the lower horizontal edge and outer vertical edge, using both reflections. For the inside rectangle check all edges in the positive quadrant. An edge chord of length $\ell$ incurs at most $B\ell^2/8$ error. Up to height ten a second-derivative bound is
$$B=\cosh(1/8)^8\sum_j |c_j|(2+j/2)^2\cosh(j/4)+2u$$
by the compact exponential transform. Beyond ten use $200Le^{1.9}(4\cosh(.15)/9.9)^8+2u$ by Cauchy at radius $.1$ for the spline and direct differentiation of the rational term. Adaptive bisection certified the tabulated inequalities, including closed edges. The sign tests use the full interval enclosures.

### 1.7 An integral spectrum with the first quartet fixed [counterexample | unchecked | instance]

**EXACT-COMPUTED plus existence proof.** The enlarged observations below still admit $g=5$. One may freeze the first quartet at the exact decimals
$$
 \boxed{z=\pm0.26593664185641264\ \pm0.42280695313086558\,i}
$$
with independent signs and unit masses. The entire complementary region through $.70$ is empty in this witness. The next five quartets have positive coordinates within $.0003$ of
$(.343931,.754189),(.413333,1.038504),(.450485,1.305242),(.463794,1.572687),(.468342,1.849229)$. These six quartets account for all 24 noncentral zeros of the model ten through height two. In particular the required $|\Re z|>.08$ quartet is present. The first atom is compatible with the *whole* integral complement in this system. It is not proposed as an actual zero.

**Observations imposed.** On $G$ and the two signed differences $A_0=U-G$, $B_0=V-G$ keep all of [Round 9 §§3.1, 3.3–3.5](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L106-L230). These include $h_0,\ldots,h_{38}$ for $G$ and $h_0,\ldots,h_{24}$ for each difference, $22<\sum_G K_{1.5,0}<33$, all ten $K_{2.5,t}$ with $t=0,2,4,6,8,10,12,16,20,25$ and the five $K_{1.5,t}$ for $t=7,\ldots,11$. Now add **all three** $K_{2,t}$ at $.5,1.5,2.75$ on each measure. Every difference of two rows at equal $c$ cancels the $-c\Re z^{-2}$ term at infinity. In particular two independent new differences are imposed near the first orbit. They are independent as functions of $z$, since each new rational kernel has its own pole pair and its conjugates, disjoint from the old poles, while the splines are entire. The totals below have absolute error less than $7\cdot10^{-10}$ including display rounding.

|measure|$.5$|$1.5$|$2.75$|second minus first|third minus second|
|---|---:|---:|---:|---:|---:|
|$G$|27.472561358|28.149057155|29.376174125|.676495797|1.227116970|
|$A_0$|9.916780594|9.923516991|9.967138855|.006736398|.043621864|
|$B_0$|9.605967265|9.801141365|10.156850351|.195174099|.355708987|

**Euler and infinite tails.** The [inherited spline and Poisson calculation](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L23-L247) uses [Round 7's explicit formula and weights](astra63_w20_r7_multifactor_cyclotomic_and_41959_real_pole_gate.md#L117-L139), the 42 half-bins through $e^{21}$ with radii $4400k\,2^{-60}$, 2,484 nonzero prime-power corrections and the [28-node archimedean error proof](astra63_w20_r6_bsg_gap_collision_energy_and_41959_cusp_laguerre.md#L222-L244). The signed splines use support 14. The inherited $c=2.5$ rows use cutoff two million with integrated integer tail $D(\log M+1/2)/(2M^2)$ there. The centre of that family is recomputed with the longer cutoff and checked for overlap.

The [new sums](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L543-L626) use $M=86\,000\,000$ on prime powers. With $(D,f)=(10,3),(2,1),(2,1)$ for the three measures the real log derivative is
$$
 f\log P+\tfrac D2\Re\big(\psi((1.5+c+it)/2)-\log\pi\big)
 -\sum_{p^k\le M} b(p^k)\log p\,\cos(kt\log p)\,p^{-k(c+1/2)}
$$
up to the omitted tail. The bad traces are $(4,0,0)(-1)^k$. At other primes use the two determinant-one traces and for the ten use $t_k^5-3t_k^3+t_k$ in either embedding. By the [elementary Chebyshev bound](astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L201-L208), $\psi_{\rm Ch}(x)\le1.107x$ beyond $M$ and the verified good-prime logs alone exceed $.99M$. Partial summation gives, per unit degree, $(1.107\sigma/(\sigma-1)-.99)M^{1-\sigma}$ at $\sigma=c+1/2$. For $c=1.5,2,2.5$ this is at most $1.224/M$, $1.08\cdot10^{-12}$ and $9.1\cdot10^{-17}$ respectively.

The [integer tails](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L662-L728) have one simple pair at each $R^{-1}(R(48)+k+1/2)$ for $k\ge0$, with $r(y)=D\log(y)/(2\pi)+(f\log P-(D/2)\log(2\pi))/\pi$, $R(y)=y(r(y)-D/(2\pi))$. Thus the leading count has bounded discrepancy. Use [Round 9 §3.4](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L165-L211) verbatim for the mathematical tail estimates. The spline sum runs to a checked inverse quantile above 1000 with remainder below $5\cdot10^{-16}$. For each Poisson pair the same midpoint Euler–Maclaurin estimate applies since $|w|<26$. There are 65 geometric terms and odd derivatives through 11. On the inverse disk of radius $yr(y)/4$ the rational summand is bounded by $200/y^2$. The integral-series remainder plus the order-12 derivative error is below $10^{-19}$ before taking twice the real part. All new arguments satisfy the very same disk and tail inequalities.

**Actual existence with integer masses.** The [seed list](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L958-L1854) contains every positive-height orbit below 48. Apply the [interval test](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L1856-L2022) to 57 observations on the ten and 43 on each companion. Keep each imaginary ordinate above 35 fixed. On the ten also freeze every orbit below $.5$ and any seed with a neighbouring height closer than $.003$. Move the remaining positive heights and positive abscissas only. Every orbit keeps its multiplicity.

Let $S(v)$ be the finite sums under displacement $v$, $J=S'(0)$, $B=J^\top(JJ^\top)^{-1}$ and $\delta$ the targets after subtracting the tails and $S(0)$. The interval inverse exists. Use radii $r_i=2|(B\delta)_i|_{\rm upper}+10^{-10}$ rounded upward. For an orbit of mass $k$ let $R_0=(r_x^2+r_y^2)^{1/2}$, with $r_x=0$ on the axis. For its complex column $C(z)$ before taking real parts put $C_j=[v^j]C(z+v)$. A componentwise bound for the preconditioned nonlinear remainder contributed by the orbit is
$$
 k\sum_{j=2}^9 R_0^j\big(|B\Re C_j|+|B\Im C_j|\big)
 +k\frac{(4R_0)^{10}}{1-4R_0}\,2e^{(x+1/4)(2+(n-1)/2)}|B|\mathbf1 ,
$$
where $n=39,25$ is the number of splines and $x$ the seed abscissa. The exponential bound on the circle of radius $1/4$ follows from the uniform-box transform. Each simple fraction costs at most $4/3$ there. Cauchy sums the omitted series. This higher-order expansion permits cancellation **after** applying $B$ and **before** taking absolute values. All boxes have $4R_0<.1$.

|measure|orbits|variables|max radius below|max remainder divided by radius below|
|---|---:|---:|---:|---:|
|$G$|537|384|.000250|.007|
|$A_0$|173|126|.000295|.061|
|$B_0$|178|126|.000229|.0065|

The bounds hold for every target in the computed balls. Consequently $v\mapsto B\{\delta-(S(v)-S(0)-Jv)\}$ maps the box into itself. Brouwer and $JB=I$ give an exact solution, with all heights ordered, no strip crossing and no fractional atoms. The proof includes the original and recentered signed companions.

**Coupling and local counts.** Keep the actual $H$. For the baseline put one central atom in each companion. Set $\mu_U=\mu_G+A_0$, $\mu_V=\mu_G+B_0$, $\mu_{Q_s}=\mu_H+A_0+B_0$. This realizes $(g,h,u,v,q_s)=(5,1,6,6,3)$. Either companion can instead have central charge $-1$ and a pair at $\pm10^{-16}i$. The verifier adjusts that observation vector and solves again. This realizes $(5,1,4,6,1)$ and its swap. All five measures are nonnegative with $u+v+h=q_s+2g$ at every point. Coincidences add integer orders. The model retains the ordinary sector independently.

The [sliding counts](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L2023-L2086) impose at every real $T$ the [Round 9 §3.5 cap](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L213-L228) on $|\Im z-T|\le1$,
$$
 \tfrac52\left(f\log P+.6D+\tfrac D2(\log((3+|T|)/(2\pi))+1)\right).
$$
Through $|T|=49$ the respective maxima are 27, 10, 9 with slack greater than 83, 22, 23. For $T\ge0$ the signed pair minus the centre contributes at most the single positive-height atom. Every such window meeting the negative-height atom contains zero. Sweep all outward entry and exit events in that half-line and use reflection. Beyond 49 the bound $2r(T+1)+1$ is below the cap and grows more slowly. Additivity in degree and conductor exponent gives the other three entire-factor bounds. The old $K_{1.5,0}$ budget is checked with a positive integral upper tail.

**A specific missing observation.** The unused $K_{1.5,12}$ has genuine ten total $35.13220437$ within $2\cdot10^{-7}$. The entire displayed ten box, including the tail, exceeds the genuine value by between **.094 and .106**. Baseline companion excesses lie in $(.018,.021)$ and $(.041,.044)$ respectively. The recentered variants still exceed $.017$. The [independent residual test](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L636-L660) separates these boxes only. Its value was held out of the fitted equations.

### 1.8 The three transport memos [implication | independent_audit | class]

The following verdicts cover the mathematical transfers in the three refresh memos at `ca774c0`. Repository inventories and the separate arithmetic-surface programme are outside these verdicts.

***Bounded derivative* *(private archive)* · VERIFIED.** Allow the integer coefficients of $B(S)$ of degree below $n$ to depend arbitrarily on the row $f$. Require $(S-1)B(S)f=(n-\operatorname{Tr}_S)f$. On any active character of order $d>1$ the integer polynomial $(X-1)B(X)-n$ vanishes at a primitive $d$th root. Conjugate the polynomial relation alone to the root nearest 1. Then
$$
 |\operatorname{supp}B|\,\|B\|_\infty\ge\|B\|_1\ge n/(2\sin(\pi/d)),\qquad
 \|B\|_\infty\ge d/(2\pi).
$$
Conversely if all active orders are bounded, take their lcm $D$ and repeat the centered slopes $j\bmod D-\lfloor D/2\rfloor$. The nonconstant eigenvalues of this operator are $n/(\lambda-1)$ on the active support. For prime $d$, grouping the coefficients mod $d$ gives slopes $(n/d)j$ up to a common constant by $\Phi_d$. Hence the height is at least $(d-1)/2$. Before extraction every nontrivial mode in a new prime fibre occurs. Already the first Dirichlet coefficient is a nonzero multiple of a primitive additive phase in that coordinate, whose nontrivial multiplicative transforms have magnitude $\sqrt p$ before normalization. With all modes active the only ambiguity is a constant vector, the least height is $\lfloor n/2\rfloor$ and support is at least $n-1$.

At **fixed** height bound $M$ after extraction, let $D=\operatorname{lcm}(1,\ldots,\max(1,\lfloor2\pi M\rfloor))$. Under reciprocity the primes $q$ admitting such a derivative on $[F_q]_{-j}$ have relative natural density zero. Indeed the row is constant on cosets of $D$th powers. Choose $k$ fixed primes $s_i$ away from $DN$. Where these generate the quotient, each coset has a representative $\prod s_i^{e_i}$, $0\le e_i<D$. Every such fixed argument takes only finitely many values by the opposite period. The equally weighted coset mean then lies in a fixed finite set, impossible by (2) since it tends to zero and is eventually nonzero. For a nonzero trace the $q^\rho$ term dominates by finiteness of the alphabet, otherwise the $q^{2\rho-1}$ term dominates. Failure of generation in a cyclic quotient requires for some prime $r\mid D$ that $q\equiv1\bmod r$ and all $s_i$ be $r$th powers. This is complete splitting outside finitely many primes in $\mathbb Q(\zeta_r,s_1^{1/r},\ldots,s_k^{1/r})$ of degree $(r-1)r^k$. Each fresh prime is unramified in the previous field by the defining discriminants, so Eisenstein gives degree $r$ at that step. Apply Chebotarev at fixed $k$ and then let $k$ grow. The upper density bound $\sum_{r\mid D,\ r\ {\rm prime}}((r-1)r^k)^{-1}$ tends to zero. This concerns integer **operator coefficients**. Arbitrarily large integer **multiplicities** of row values remain allowed. The ordinary derivative in §1.2 and the model with full support in §1.3 have unbounded heights, consistent with the obstruction.

***Full Laurent recovery* *(private archive)* · VERIFIED.** The additive offset $u/q+t/\ell$ has reduction $\ell u\bmod q$, hence gives $T_\ell\pi_\ell$, with the translation on the outside. With fixed reduction and $f_k=[F_q]_{-j-k}$ zero for $k>h$, the correction to the evaluated operator on $f_0$ is precisely
$$
 \sum_{k=1}^{h}\frac{(\log\ell)^k}{k!}
 (a_\ell\ell^\rho I-2^k\ell^{2\rho-1}T_\ell^{-1})f_k .
$$
For fixed lower row an infinite sequence of zero corrections forces all higher terms zero. The largest nonzero power of the log controls the vector norm, and the two trace branches have respectively a dominant first term or only an invertible translate.

For uniform recovery take $m=2h+1$, $\kappa=\min(1-\beta,2\beta-1)$ and $A\ge1$ bounding inverse nonzero traces. At $x_i=\log\ell_i/\log X$ in $[1+i/(2m),1+i/(2m)+1/(4m)]$, $0\le i<m$, put $U_k=(\log X)^kf_k/k!$. Divide a nonzero-trace measurement by $a_\ell\ell^\rho$, or apply $-\ell^{1-2\rho}T_\ell$ at trace zero. The main term evaluates $\sum U_k t^k$ at $x_i$ or $2x_i$, respectively. The errors cost at most $3A\,3^h X^{-\kappa}$ in coefficient sup norm, including the determinant term. Nodes in $[1,3]$ are separated by $1/(4m)$ even across the branches. On any $d+1$ nodes the Lagrange inverse costs at most $\sum_{i=0}^d(16m)^d/(i!(d-i)!)=(32m)^d/d!$. Take $d=h$, or $h-1$ for the discrepancy after dividing by the node. This is at most $B_h=(160e)^h$ since $m/d\le5$ for $d\ge1$. Degree zero is immediate. Hence $3A(480e)^h X^{-\kappa}\le1/2$ suffices for inverse norm $2B_h$. Translation is isometric also on each character. Every lower frequency present in some jet survives in at least $h+1$ of the $2h+1$ projections. The survival count uses **only the trivial auxiliary character**.

For $q=j=1$, $\log X=C(h+1)\max(4,\log X_\rho)$ with $C$ sufficiently large on a compact interior strip gives $J_\rho/(4B_h)\le\max_i\|R_i\|\le2e^{3C(h+1)}J_\rho$ for these normalized measurements. Indeed $\sum_{k\le h}k!/(C(h+1))^k\le2$ and the direct estimate is the exponential series. This uses available auxiliary primes, automatic here by Bertrand for large $C$. For growing lower level one must still ensure eligibility. The costs are subpower at $h=o(\log X_\rho)$. Recovery alone gives no independent upper bound.

***Trace-zero tower* *(private archive)* · VERIFIED with a stronger orbit size.** Let $p$ be odd and good with $a_p=0$. At level $p^k$, $k\ge2$, (1) gives $-\Delta_p p^{2s-1}\iota_p F_{p^{k-2}}$ on summing one digit. Summing two gives $-\Delta_p p^{2s} F_{p^{k-2}}$ for $k\ge3$, and at $k=2$ the **unit average** is $-\Delta_p p^{2s-2}L$. The maximal order $j_k$ at even levels is therefore nondecreasing. For the maximal-order row let $d_k$ count distinct values and $m_k$ count nonzero Fourier coefficients. At every even $k\ge4$,
$$
 d_k m_k\ge\varphi(p^{k-1})
 \quad\text{or}\quad
 j_k=j_{k-2},\qquad f_k=-\Delta_p p^{2\rho-2}\operatorname{infl} f_{k-2}.
 \tag{7}
$$
In fact a primitive mode has order divisible by $p^{k-1}$. On its rational Galois orbit write the Fourier vector as $Cv$ with columns the transforms of the level-set indicators and $v$ the vector of distinct values. Extend each cyclotomic automorphism to the complex numbers. Then for an extension $\gamma$ inducing permutation $P_\gamma$ and indicator matrix $C$ we have $\gamma(C)=P_\gamma C$, so $P_\gamma^{-1}\gamma(Cv)=C\gamma(v)$ belongs to the fixed span. These vectors have supports permuting the original support over the entire orbit. A basis of at most $d_k$ of them covers it. This proves the bound without algebraicity of the row. With no primitive mode the row is constant on each last digit and the one-digit sum alone gives the second alternative, since a strict order increase would make that sum zero at the new top. This improves the memo's $\varphi(p^{k-2})$.

The memo's bounded-gap consequence follows by iterating the modulus $p^{-2(1-\beta)}$ under its two-sided amplitude bounds. With full reciprocity the first alternative must recur infinitely often even without such bounds. Otherwise take a nonzero top entry after stabilization, represented by a fixed integer coprime to $pN$ by CRT. Its inflations shrink strictly to zero while reciprocity confines them to the finite values of one opposite row. This last argument alone gives no uniform gap.


### 1.9 Forcing a primitive twist at the seed order [implication | unchecked | class]

Here full principal-part reciprocity has a consequence beyond the maximum-order argument. Take **any** $m>1$ whose prime factors are odd, good, each $1\bmod N$, with every exponent at least two. At the original order $j$, the row has a nonzero character of conductor exactly $m$, even in the presence of arbitrarily higher twist poles. Put
$$
 E_p=\iota_p\pi_p/p,\qquad \Pi_m=\prod_{p\mid m}(I-E_p).
$$
Each $E_p$ averages over the last $p$-digit. These commuting projections select exactly the modes of conductor dividing $m/p$ and $\Pi_m$ selects the primitive modes. At numerator one,
$$
 \boxed{\displaystyle [(\Pi_m F_m)(1)]_{\rho,-j}
   =c\prod_{p\mid m}\big(1-a_p p^{\rho-1}+\Delta_p p^{2\rho-2}\big)\ne0.}\tag{8}
$$
Indeed on a level $t$ divisible by $p^2$ the value of $E_p F_t$ at 1 is
$a_p p^{s-1}F_{t/p}(1)-\Delta_p p^{2s-2}F_{t/p^2}(1)$. Expand once per prime, commuting the different digits before extracting any coefficient. For every $t\mid m$, the principal part of $F_t(1)$ is that of $G_1(t)=G_1(1)$ by the period, hence that of $L$. This proves (8) at the **germ** level modulo regular terms. Each quadratic factors as $\prod_{\lambda}(1-\lambda p^{\rho-1})$ with $|\lambda|=1$ and $\beta<1$. The higher poles in individual entries have canceled before extraction. The primitive multiplicative transform is a nonzero Gauss constant times $m^{2s-1}$ times a primitive twist of $L$ by the standard Gauss identity, valid also on nonunit indices where the sum is zero. Thus **some primitive twist has pole order at least $j$ at this same point**. This need not be exactly its top order. The support times the number of distinct values at $-j$ is at least $\varphi(m/\operatorname{rad}m)$ by the indicator argument, since the character order contains each $p^{v_p(m)-1}$.

There are two useful extensions.

* For any fixed odd good $p$, let $v(k)$ be the principal part of $G_1(p^k)$ on the cyclic index group of size $\operatorname{ord}_N(p)$, and let $J$ be its largest order, at least $j$. With backward shift $S$, at every $k\ge2$ the projected value at 1 is the $k$th entry of $(I-a_p p^{s-1} S+\Delta_p p^{2s-2} S^2)v$ modulo regular terms. At order $-J$ this operator is invertible, by the same two unit roots and the finite spectrum of $S$. Thus a fixed residue class of exponents forces primitive twists of order at least $J$ at **bounded gaps**. This concerns one coefficient of the row, possibly below its maximum.
* For all sufficiently large good $p$ every $k\ge2$ with $p^k\equiv1\bmod N$ already works at $-j$. The error from the other two terms at that coefficient is $O(p^{\beta-1}(1+\log p)^C)$ with $C$ fixed by the finitely many jets of $G_1$. It tends to zero uniformly in $k$. No assertion of such uniformity in the seed is needed.

**Sharp cyclic cost on the primitive subspace.** At $m=p^k$ let $d=p^{k-1}$. Restrict to the order-$d$ subgroup, on at least one coset of which a primitive $d$-mode survives. Any integral derivative for that shift has height at least $\varphi(d)/2$. Indeed $B-D_d$ is divisible by $\Phi_d=1+X^{d/p}+\cdots+X^{(p-1)d/p}$. Its degree is below $d$, so on each chain of stride $d/p$ the coefficients differ from the slopes by one constant. Their range is $d-d/p$. Center each chain separately to attain the bound on the pure primitive subspace. Other modes may cost more. For the full unit generator the bound $d/(2\pi)$ already follows from §1.8. This is a quantitative obstruction to replacing the derivative by bounded integral weights. It allows unrestricted Laurent multiplicities.

**[41959 witness](astra63_w20_audit_w20_big2_turn1_and_theorems.md#L181-L196) [theorem | unchecked | finite_test].** For $P=41959$ take $p=16P^2+1=28168922897$. The verifier proves primality and the factorization of $X^5-X^4-18X^3-15X^2+13X+3$ modulo $p$ as
$$
 (X+2592507193)(X^2+1733228825X+1116522581)
 (X^2+23843186878X+17141565804).
$$
Both discriminants are nonsquares. The projective double transposition lifts to order four, giving trace zero for both doublets, their scalar twists and the Adams fifth. This prime works for both conductors $P^2,P$. The smaller ledger example $419591=10P+1$ of trace zero meets the congruence for $P$ alone. For the untwisted doublets (8) on the first prime is $c(1+p^{2\rho-2})$. This application concerns a putative seed satisfying reciprocity. No such genuine pole was assumed in the factorization.

### 1.10 What the two types of zeros require [implication | independent_audit | class]

[Architect §4.1 and §§4.3–4.4](fable52_breakthrough_blueprint_v2_review.md#L90-L98) · **VERIFIED split and H count, QUALIFIED threshold**. Let $n_a=-l<0,n_b,n_4,n_6$ be the orders in a single twisted spin packet. The entireness of $H,G,U,V,Q_s$ gives
$$n_6\ge0,\qquad n_4+n_6\ge l,\qquad n_b+n_6\ge l.$$
Thus H-type has $n_6>0$. In B-type, $n_6=0$ forces $n_b,n_4\ge l$ and $\operatorname{ord}V\ge2l$. Here $4$ is the **spin** quartic, known meromorphically. The order vectors $(-1,0,0,1)$ and $(-1,1,1,0)$ pass every displayed constraint. The second is invisible in the product $L_aL_b$ because $n_a+n_b\ge0$. A chart with a fixed additive phase may be a sum over several fixed bases. For its nonprincipal support take the union, allowing inversion, of the individual contributing twists with $l\ge j$. Cancellation can only reduce this support.

The six is induced from a line of the order-20 binary normalizer. Its Dirichlet twists remain monomial and irreducible, so the inducing character stays nontrivial. The conductor at a fresh prime of primitive twisting is $q^6$. Apply §1.5 at degree six with $B=3/2$. For each block $3/2\le kt\le3+o(1)$, giving, over prime moduli at scale $X$,
$$
 \#\mathrm{H}\ll X^{\max(1/2+3d,\,6d)+o(1)},\qquad d=1-\beta.
 \tag{9}
$$
The transition and reflected estimates cost arbitrarily small exponent losses as before. The count holds on each fixed helper list. No joint zero conjecture enters (9). The Laurent recovery in §1.8 retains the trivial auxiliary character, so those repeated sightings of a B-type pole are charged to the same lower twist.

**Published-component improvement.** The component inequalities on Baker–Harman p. 356 immediately after (7.4) give $.241-.002+.00004=.23904$ as an upper bound, as observed in [Lab Round 7](../persistent/astra63_phase2_unified_lab/ROUND7_REPORT.md#L7-L25). Substitution in §1.5 permits
$$
 a_7=3-2.4e^{-.26096/8}=.677024894143658\ldots,\qquad
 b_{10,7}=(9-a_7)/10=.832297510585634\ldots .
$$
Use $a_7$ in place of $a_*$ throughout (5). This is the preprint-independent general-degree corollary of the one-population proof. It matches the lab endpoint for degree ten and applies also to §1.5's other denominators. We used the published component bounds, with the separately integrated step-function fallback in §1.5.

**New necessary concentration of B-type [implication | unchecked | class].** Suppose (6) fails on one end and $\beta>(5-a_7)/6$. Use the corresponding channel, conjugating for the other end. Fix any $a\in(2/3,a_7)$ with $6d<1+a$. On the large-predecessor primes of §1.4 count, per modulus, the union of the restrictions of contributing B-type frequencies to the order-$r$ subgroup, over the finite helper charts of that proof. For **every** $0<\theta<a$, on infinitely many dyadic blocks a positive proportion of those primes must have more than $X^\theta$ distinct such restrictions.

Indeed increase $\theta$ inside $(\max(0,\theta,6d-1,3d-1/2),a)$ and use a still larger exponent below $a$ in the fibre inequalities. The H count permits removing $o(X/\log X)$ moduli by Markov. If the B exception had density tending to zero, delete it too. The sample induction is unchanged with these deletions, since all fixed-class margins are positive. It uses only distinct $r$-frequencies. On one $D$-fibre combine their coefficients, apply the prime minor theorem, and then invert on all $D$ fibres. Conjugating multiplies the $r$ labels and at most doubles their number in the difference. The contradiction of §1.4 follows. The helpers can be chosen before the deletions. This gives positive **upper** relative density and no assertion about every block. In particular for every $\eta>0$ sufficiently small one obtains a fixed finite list with total B count of unbounded limsup after division by $X^{1+a_7-\eta}$. The finite integer relation has no exceptional real value at $\rho=3/4$.


### 1.11 Verification record [theorem | unchecked | finite_test]

**EXACT-COMPUTED.** Run the [checker](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py) as `python -Bu CHECKER prime_traces.csv CLASS_SHARD_DIRECTORY moments10.txt --selftest` with Python 3.12, NumPy and python-flint, assertions enabled. No delivery scripts are imported. The three input digests in order are

* `beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b` for the base table,
* `65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547` for concatenated class shards in increasing order including the overlap,
* `aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e` for the ten supplement.

The run took 170 seconds, exited 0 and rejected **118/118** controls. The [first 100](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L2117-L2208) include changed cyclic coefficients, sieve overshoots, invalid tower moduli, failed face equations, bad parity and coupling, truncated inputs, altered dual coefficients, incomplete or perturbed spectra, invalid offsets and overcrowding. The [additional 18](../checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py#L2209-L2352) reject changes to the quintic and conductor, six altered primitive derivatives, four jet truncations, a projector sign, three repeated-node systems and two missing B partners. The positive controls include 9,650 mixed Lagrange bounds, the four-prime projected tensor $(405/256,81/128,27/256)$ through quadratic order, 3,279 admissible H and 139 B samples in the stated code ranges, and a new sieve of all 4,998,469 good primes through 86 million. Shard class labels and the original half-bin errors use the inherited authentication. The checker verifies their byte identity and overlap. The finite examples do not prove the asymptotic arguments.

**Separate memo replays [theorem | independent_audit | finite_test].** With assertions enabled the *derivative probe* *(private archive)* passed 70,740 comparisons and detected 56,330, 41,920, 47,472 and 20,960 mismatches for its four changes in order. Exhaustive minimum heights through seven and all 517 periodic tests agreed. There were 3,441 generation failures in 12,960 finite trials. The last sample prime 3 divides 12, harmless for the finite group comparison. The field proof uses fresh primes away from $DN$. The *jet check* *(private archive)* passed 55,800 comparisons with 28,224, 37,200 and 37,200 mutant mismatches. All 90 full systems lost rank on truncation. The *tower tests* *(private archive)* reported 1,977 lifts, 504 orbit checks, 1,001 phases and 20 Li tests. These independent replay totals are separate from the 118 mutations.

The two ancillary *signed-probe and Li arguments* *(private archive)* also pass as implications. For the long probes, Cauchy–Schwarz gives exponential error rate $a/2+\delta/2-(1-a)^2/(16\delta)<0$. The quadratic ordinate penalty leaves finitely many competitors. Changing the rational centre avoids their finitely many ties, the four phases capture a negative projection of size at least $\sqrt2$ times the dominant amplitude, and division by $T$ preserves the rate. On the line the short triangular probes resolve each finite set of peaks with vanishing mesh error, and the omitted mass is uniformly summable. This needs the signed explicit formula with the square correction and counts probes only. In the Li calculation a null tangent to all the first $n-1$ quotient coefficients makes the objective affine on that segment, contradicting minimum support at a two-sided extremum. The negative reversal form on $n-1$ coordinates has positive index $\lfloor(n-1)/2\rfloor$ and negative index $\lceil(n-1)/2\rceil$. Adding the constraint rank gives the stated existence bounds for variable weights.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The following limits matter for later proofs.

* **B frequencies.** A bound $X^{6d+o(1)}$ for their count, or their total number of distinct restrictions on the sampled charts, would give (6) at $\beta>(5-a_7)/6=.720495850976056\ldots$. This is **conditional**. A weaker $X^{8d+o(1)}$ already gives $\beta>(7-a_7)/8=.790371888232042\ldots$. One needs an estimate for common zeros of the twisted spin quartic and the other twisted doublet, or an equivalent saving after restriction. H counts, the pair product and repeated trivial-auxiliary lifts supply none. The same caveat applies to every primitive twist forced by (8).
* **Sieve dependency.** The published-input result here is $.832297510585634\ldots$ for degree ten, with fully explicit integration of a weaker published step bound. The [Round 9 value](astra63_w20_r9_cyclotomic_toward_4_5_and_41959_k15_9_gate.md#L49-L89) $.832078115333\ldots$ remains dependent on Li's quoted quadratures. No independent integration of those tables, or of the original multidimensional Baker–Harman sieve regions, is asserted. The one-population generalization, the degree-one example and the explicit fallback are the alternative route requested for this round.
* **Integer gate.** The retained tests are necessary observations of the actual spectrum. The witness is an infinite integer divisor satisfying those observations. No Euler product or functional equation realizing it has been constructed. Actual $g=5$ and the real-pole question remain open. The next observation at $t=12$ must be imposed on the full space of branches to change this conclusion. The held-out residual alone applies only to the displayed boxes.
* **General representations.** Finite image supplies (4). A new application of (6) separately needs a reciprocal leading bracket with the indicated powers, the one-sided analytic implication and a family of entire detectors with the stated conductor growth. There is no assertion that a higher-degree Artin function automatically satisfies the degree-two Booker calculation.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH.** The progression in §1.9 offers a single-prime test for a fixed point. In a $p$-power tower the projected value at 1 repeats exactly in $k$ at the chosen order, while its Gauss expansion uses only twists of *new* conductor. A bounded sequence of those exact sums need not be small. A useful test would bound their Cesàro average after fixing the exponent class, with the Gauss phases intact, by working with the corresponding local conductor differences before division by the common denominator. The missing estimate is uniform in the depth and sensitive to cancellation at that point. Orthogonality after taking absolute values loses precisely this phase information.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

These are the proposed [active errata](ACTIVE_ERRATA.md) rows for incorporation by the landing lane. Existing rows remain untouched.

|Source|Claim or mechanism|Verdict|Replacement and scope|Evidence|
|---|---|---|---|---|
|`astra_l2_r10`|Identify the order-$r$ translate, the Fourier coefficient field action and full prime deletion|REFUTED|At $83$ the two quadratic periods differ. Their sum gives full deletion. The three group orders are $41,40,82$. Use (1) before extraction.|§§1.1–1.2, 1.8|
|`astra_l2_r10`|Cyclic differentiation and all nonprincipal deletion equations on (3) break $4/5$|BARRIER|The terminal-pair construction meets them simultaneously with both periods. Full prime rows remain allowed. Neither all-modulus nor analytic compatibility is claimed.|§1.3|
|`astra_l2_r10`|Order five excluded by three extra low Poisson rows and all their differences|REFUTED|A frozen first quartet and an integral complement solve all 57/43/43 equations with the sliding caps. The omitted translation separates these boxes alone.|§§1.6–1.7|
|`astra_l2_r10`|B count above $X^{6d}$ alone restores the $4/5$ barrier|REFUTED as an exponent inference|The actual comparison is with $1+a$ for the exponent of total restricted support. At $d=41/200$, $6d=1.23<8d=1.64<1.677<10d=2.05$. Thus even exponent $8d$ would suffice there. This is an implication about bounds, without an assertion of actual B density.|§1.10 and §2|

The centered derivative remains available at its natural growing height. The vanishing of one projected discrepancy at one auxiliary prime does not imply absence of higher jets. For example with $h=2$ and zero trace choose $f_1=-(\log\ell) f_2\ne0$ in §1.8. The two translated terms cancel exactly.

## 5. DO-NOT-REDO & KILL CRITERIA

* Retire the [stacked system](fable52_breakthrough_blueprint_v2_review.md#L54-L56) as an independent divisibility test. Multiplication modulo $z^n$ gives $T_n(wVH)=T_n(L_bH)T_n(wG)$ and the same left multiplier on the right side. No additional stack experiments were run.
* IF a norm argument uses only traces and translates on (3), THEN test it against the terminal-pair model before any sieve optimization.
* IF an auxiliary lift keeps only the trivial auxiliary frequency, THEN count the underlying twist once. The projection creates no independent denominator zero.
* IF the proposed B bound on every usable predecessor population reaches or exceeds exponent $1+a$ with no density saving, THEN it fails this sampling proof at that $a$. Failure to attain $6d$ by itself is insufficient.
* IF a new harmonic bound uses only the observations in §1.7, THEN it cannot exclude all order-five spectra. IF the additional $K_{1.5,12}$ test is used, THEN allow the entire spectrum to move before claiming a branch exclusion.
* IF the primitive Gauss average in §3 is shown to vanish on any forced class in (8), THEN the corresponding failed-escape hypothesis is impossible there.

**Record convention.** The report and inbox digests below are SHA-256 of their respective UTF-8 files with the two 64-hex report and inbox digest fields both zeroed. The verifier digest is literal. **Gate C remains 0/6.**

```yaml
completion_record:
  proved: "[implication | unchecked | class] Full reciprocal principal parts force a primitive twist pole of at least the seed order at every odd powerful level on good primes 1 mod N. [counterexample | unchecked | instance] Integral g=5 spectra meet all 57/43/43 tests and sliding caps."
  open_assumptions: "B-type common-zero count, actual g=5 and independent verification of the sharper preprint tables remain open."
  hunches: "Average the primitive Gauss sums on a forced exponent progression before taking absolute values."
  refuted: "Derivative and deletion sufficiency on the specified tower, exclusion of g=5 by the enlarged test, and the proposed 6d stopping rule."
  do_not_redo: "Retire the stacked systems. IF a lift keeps only the trivial auxiliary mode THEN count the same lower twist once."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — exact primitive transport and a certified integer obstruction to the enlarged central test."
  audit_needed: "Check the simultaneous tower, finite-value induction, primitive projection, restricted B count and interval boxes."
  next_attack: "Test cancellation of the primitive projected coefficient on one fixed prime-power progression."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate.md 5aafc74aa37b51a08e27a4d17db087383f569e3252d0492ea335e531cd5b3d04"
    verifier: "attacks/checks/astra63_w20_r10_kolyvagin_transport_and_41959_g5_gate_check.py f1b77232d14d49b6df6fa4a3729e26d3126ffad5fb9b3605012db7d1017ea32d"
    inbox: "wiki/inbox/20261212-234914_astra63-w20_r10-kolyvagin-41959-g5_3077.md d6f1ad6d8996a910ce8e3f8176e6e7ca0fc0a469d410f2d14da8e52f8ed8e71c"
```
