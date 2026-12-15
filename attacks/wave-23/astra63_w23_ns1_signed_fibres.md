# Signed restrictions at the residue degree • OBS-NS1-COMMON

**Scope.** Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`, the named sources and live corrections. Author paper, one lineage, no kernel evidence. A test of a common object, with the archive statements unchanged.
**Limit.** No closure or promotion. Arithmetic instantiation and the loss of information on passing to local isomorphism classes are separate questions.

### W2 prediction fixed before evaluation

I read the specifications of CP-W2-105 and 182 to fix conventions. This block precedes prime selection, label calculation and evaluation. The proposed input is the integral table of all additive restrictions with local Frobenius, inertia, their relations and real parity, up to **local** isomorphism. For the sextic take the induced additive quartic class on the six slots (all forms on that module), without an extra choice of orientation on a five-cycle. Test two consequences separately.

* **Resolution test.** For each of A and B separately, predict equal signed, deweighted contributions from any two good order-five primes with the same central sign and same twist value at the primitive quadratic twist modulo 5. Use the ordered term $(i,j)=(p,1)$ in $\Re(\overline{W_\psi}U_m(x)U_m(1/x))$, divide by the positive product of the two Bessel weights including their prefactors, keep the twist and the sign. Seek the first collision in increasing order of the larger prime, then the smaller, through 200. Opposite signs with isomorphic integral tables falsify sufficiency even for one term. No collision is inconclusive.
* **Whole sample.** Predict positive reflection for **both** genuine orientations at $x=6/5$. Set $Q=1762$, $N=Q^2$, $w=1$ on $[1/2,1]$, supported in $[49/100,101/100]$, with smooth monotone transitions. At $X=7$ test the full primitive even window, no shortening of the Dirichlet series in the claim. Put
  $$U_m(y)=4\sqrt{y/(Qm)}\sum_{i\ge1} a_i\psi(i)K_0(2\pi i y/(Qm)),\qquad W_\psi=\psi(N)\tau(\psi)^2/m,$$
  where $i$ is an integer index, $\tau$ uses positive turns, $a_1=1$, the good reciprocal factors are $(1-a_p T+T^2)^{-1}$, and bad multiples vanish. With weight $w(m/X)/m^2$, $(m,Q)=1$, let $M$ sum $(|U_m(x)|^2+|U_m(1/x)|^2)/2$ and $C$ sum the above real cross term. Predict $M>0$, $C/M>99/100$. Failure for either orientation falsifies this finite prediction. Its motivation is transport without loss with trivial real sign. The inequality is a test, not an inference from parity.
* **Scale limit.** The stronger prediction is $\limsup_{X\to\infty}\Re\mathcal V_{6/5}(X)/b_a=+1$ in CP-W2-182 (3), with $b_a=\pi R_{aa}(1)\mathfrak A_{aa}(1)\int w(y)\,dy/y$. A fixed positive deficit for all sufficiently large $X$ falsifies this. Neither a successful finite sample nor a failure of termwise resolution decides this limit.

Frozen prefix through the blank line above, SHA-256 `156cf1b5eaf09d8d3e888e01b13287d142acece2c1b5cd133a3bc2b3fe82f34c`. The resolution test fails at 11 and 19. The finite window passes with margin. The scale limit remains open.

### Working backwards and subtracting the existing results

I matched all 41 Lean sources bytewise in memory to `attacks/wave-15r/statements_only.tar` (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Row numbers below are alphabetical filenames in `statements_only/statements_only/`. Here $T_0(x)=x$ and $T_{i+1}(x)=2^{T_i(x)}$. The table partitions their final `Statement` conjunctions by the missing output of this construction. It gives no free implication edges.

| Rows | Required output still missing |
|---|---|
| 01–03, 15–16, 18, 33–34, 39 | All stated field, relative, rational, approximation, exceptional-hyperplane, conductor, height and discriminant budgets. In particular 02:17–18,40 needs **every** positive coprime $a+b=c$, every $n\ge0$, $c\le T_3(12n+90)\operatorname{rad}(abc)^{1+1/(n+1)}$. Pricing poles from below cannot supply it. |
| 04, 10, 20 | 04:35–51 uses arithmetic Frobenius on inertia invariants for every nontrivial complex irreducible of every finite Galois extension, every valid Euler family and an entire continuation agreeing on $\Re s>1$. 10:8–22 needs both quotient and compositum laws. 20:8–12 needs the critical-line condition in the open strip for all fields. One doublet window supplies none of these universal statements. |
| 09, 25, 28, 35 | 09:50–73,103–138 needs all five upper bounds twice, including torsion $\le T_5(2^{7((d+1)l+4)^4}(g+1)^6)|D|^{1/(g+1)}$ for every $d,l>0,g\ge0$ at exact degree $d$, and the six-tower bounded-degree version. 25:352–377 needs all embeddings with $B=(2[K:\mathbb Q])^{\mathrm{ack}(32,\dim A)}$, generating sets, regulators, gap and counts. 28:101–109 includes every non-CM curve above $2^{2^{2^{20}}}[F:\mathbb Q]^4$ and three more clauses. 35:82–86 needs uniform torsion and the CM properties. Small-prime examples give no such bounds. |
| 05–08, 11–14, 17, 24, 26, 29–30, 36–38, 40–41 | The model and family identities, effectivity, heights, finiteness and point/coset counts under the actual degree and complexity quantifiers, including auxiliary and computability clauses. No passage from local characters to those models or bounds is proved. |
| 19, 21–23, 27, 31–32 | The stated finite-set expansion, off-lines, injectivity, sector and decision/recurrence assertions with their own thresholds. No deduction here. |

Comparison inputs in `attacks/persistent/` are `astra63_programm_a_wall3/CP-W3-059.md`:17–33 (vanishing, Sylow detection), `060`:34–44 (incidence and cyclic kernel), `063`:8–50 (small-ramification Kummer inclusion), `067`:8–45 (ordinary ray presentation), `astra63_wall1_common_theory/CP-W1-083.md`:8–25 (depth-only optimum) and `astra63_phase2_unified_lab/CP-W2-105.md`:8–56 and `182`:8–66 (label and window specifications). File prefixes continue within each directory. I subtract all those conclusions. In particular $p=3,e=1$ fails $p>2e+1$. The proof below uses no ray reconstruction or class-number computation. The two equations and points come from `attacks/wave-21/fable52_w21_foundational_epoch5_r2.md`:225–245 and `attacks/wave-20/ACTIVE_ERRATA.md`:393. Relevant live guards include 296,359,370,383,393,395,407,410,415–416,423. I used the live errata snapshot with SHA-256 `ccab3b58037faa619515effc05bf932cf5d63642216ccabb6d78859981e5010e`. No raw degree-twelve trace, mask witness, flipped-array transfer or pooled sample is used.

## 1. LOAD-BEARING PROVED

All paper claims here are PROVED-FULL, `exec: false` unless specified. `unchecked` denotes author proof only. Classical theorems used on paper are named where needed. No new Lean import or kernel claim is made.

### R. One integral restriction and its exact defect [theorem | unchecked | class]

Let $D$ be the absolute Galois group of a nonarchimedean local field, $I$ inertia, $F$ a lift of arithmetic Frobenius and $V$ any finite continuous additive module. Use $Y=V^\vee\setminus0$ with values in $\mathbb Q/\mathbb Z$ with **trivial** action, including imprimitive forms. Put $W=V^I$, $C=W/(F-1)W$. Trivialize a genuinely unramified cocycle on $I$. Its value $c$ at $F$ lies in $W$, with exactly the displayed ambiguity. Conversely any $c\in W$ works, since a multiple of the order of $F$ on $W$ by the exponent of $W$ kills the period sum.

For each $D$-orbit choose $f$. Write $D_f$ for its stabilizer and
$$
 e_f=|If|,\quad r_f=[D:ID_f]=\min\{r\ge1:F^rf\in If\},\quad
 R_f(c)=f\left(\sum_{i=0}^{r_f-1}F^i c\right).
$$
These are the ramification index, residue degree and value on arithmetic Frobenius of the local slot. Indeed some $\iota F^{r_f}\in D_f$ with $\iota\in I$ gives that value. Its inertia has value zero. Coboundaries telescope since $fF^{r_f}=f$ on $W$. Moving along the orbit changes neither the value nor $r_f$. Globally, prolongations of each field of a form give precisely these orbits on its conjugates by the double-coset description. In particular a ramified degree-$e_fr_f$ extension need not multiply an unramified value by $e_f$.

Here is an integral presentation with a saturation test. Restriction identifies $(V^\vee)_I=W^\vee$ by finite duality (the annihilator of the differences is $W$). Put $T=C^\vee=(W^\vee)^F$, $t_f=\sum_{i<r_f}fF^i|_W\in T$. For $s$ slots let $L$ be the kernel of $\mathbb Z^s\to T$ with columns $t_f$. Then
$$
 \operatorname{im} R=L^\perp,\quad
 (\ker R)^\vee=T/\langle t_f\rangle,\quad
 [\mathbb Z^s:L]=|C|/|\ker R|.
$$
Indeed characters on the column subgroup extend to $T$ by divisibility. In integer coordinates $T=\mathbb Z^h/J$ take the columns together with **all** columns of $J$. The quotient by that lattice, computed by Smith normal form, is the dual of the undetected subgroup. The slot relations themselves contain $\operatorname{ord}(f)\mathbf e_f$ for each $f$ and have full rational span. Saturating them blindly to $\mathbb Z^s$ erases all nonzero values. Equivalently a proposed list must annihilate each relation in $L$ modulo one, with no division in a torsion group. If the finite inertia image has size $b$, the defect is killed by $b$. Lift $t\in T$ to a form and sum over inertia. The result is $D$-fixed since conjugation permutes inertia and the norm kills inertia differences. Its restriction is $bt$, already a degree-one column if nonzero. This also proves surjectivity of the column map at primes away from $b$.

At a real place with conjugation $\tau$ use $a(\tau)\in\ker(1+\tau)$ modulo $(\tau-1)V$. Each fixed form gives sign $\exp(2\pi i f(a(\tau)))=\pm1$. A swapped pair has complex stabilizer and contributes one positive and one negative eigenvalue to induction, irrespective of phase. Odd exponent kills every fixed-form minus sign. At exponent two the boundary is genuine. The quadratic extension $\mathbb Q(\sqrt3,i)/\mathbb Q(\sqrt3)$ has two negative signs and no finite ramification, by the cyclotomic discriminant $144=12^2$ and the tower formula. Ordinary class characters would discard it.

### R1. The defect on actual division data [theorem | unchecked | class]

Take an odd prime $p$, a local field $K$ of residue cardinality $q\equiv1\bmod p$, uniformizer $\pi$, and unit $u$ with $\bar u^{(q-1)/p}=\bar\zeta$ primitive. Use $g\ge1$, any integer matrix $A$, and the subgroup $\Gamma$ generated by columns of $(\pi^{\delta_{ij}}u^{A_{ij}})$ in $(K^\times)^g$. In the quotient of geometric torus points by $\Gamma$, take the kernel of multiplication by $p$. Choosing column roots identifies it with $V=\mathbb F_p^g\oplus\mathbb F_p^g$ (roots of unity first). Valuations give independence. Choose $F$ fixing $\pi^{1/p}$. A tame generator and $F$ act by
$$
 (w,z)\mapsto(w+z,z),\qquad(w,z)\mapsto(w+Az,z).
$$
This follows by taking the roots coordinatewise, since on $u^{1/p}$ Frobenius has ratio $\zeta$. Thus $C=W=\mathbb F_p^g$ in the first summand. Every $c$ occurs, by dividing the actual point $(u^{c_i})_i$. For the row $(b,d)$ inertia translates $d$ by multiples of $b$ and Frobenius by $bA$ up to sign. When $b\ne0$, $e_f=p$, and $r_f=1$ if $bA\in\langle b\rangle$, $p$ otherwise. The column on $C$ is respectively $b$ or zero. For $b=0$ it is zero. Consequently
$$
 \dim\operatorname{im}R=\sum_{\lambda\in\mathbb F_p}\dim\ker(A^t-\lambda),\qquad
 R\text{ injective}\ \Longleftrightarrow\ A\bmod p\text{ diagonalizable over }\mathbb F_p.
$$
This is the same integral test for units used below, including the loss at moving slots.

Take $K=\mathbb Q_7,p=3,u=2,\bar\zeta=4$. In dimension one $A=0$, $c=1$ is seen with $e=3,r=1$ (multiplying by total degree gives a false zero). In dimension two $A=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ has discriminant $5\equiv2\bmod3$. The point $(2,1)$ has nonzero unramified class, yet **all** evaluations vanish. Here $L=\mathbb Z^s$ and the defect is $(\mathbb Z/3)^2$. Replacing $A$ by a single nontrivial Jordan block loses exactly one dimension. This realizes the failure on a division group with explicit periods over a local field. Passage to a polarized abelian variety is separated in Bucket 2. It is not an elliptic counterexample.

### A. Exact W1 price with all unramified pole units [theorem | unchecked | class]

**Statement.** Fix any finite set $S$ of primes $\ell\ne5$, exact depths $s_\ell\ge1$ and arbitrary classes $U_\ell\in\mathbb F_\ell^\times/(\mathbb F_\ell^\times)^5$. Ask for exactly these poles of $j$ (even at 5 require no extra pole), with
$$
 [\ell^{-s_\ell}j^{-1}]=U_\ell,\qquad B=\prod_S\ell^{s_\ell}.
$$
For $j=b/B$ reduced, $H(j)=\max(|b|,B)$. Among elliptic curves over $\mathbb Q$ with **full** image on $E[5]$, the minimum of $H(j)$ is **$B$**, including empty $S$. The same optimum holds allowing extra poles. Thus a specified positive multiple of five, even with zero inertia label, pays its actual depth. If a positive pole with prescribed depth residue zero is required, its cheapest lift has depth five. For any other prescribed residue at a required pole take its least positive lift. Outside the required poles one can keep all depths zero. This also gives the least price for either square orbit of nonzero depth by minimizing the lift. We use multiplicative rational height only.

**Why these units.** By the Tate uniformization theorem at a pole, up to a quadratic scalar, the torsion action in the basis $\zeta_5,q_E^{1/5}$ has diagonal cyclotomic and trivial entries and upper Kummer class of $q_E$. From $j(q_E)=q_E^{-1}+744+\cdots$, $q_E/j^{-1}\in1+\ell\mathbb Z_\ell$ is a fifth power by Hensel. Normalize tame inertia by $\ell^{1/5}\mapsto\zeta_5\ell^{1/5}$ and subtract the depth cocycle first. With $F$ fixing that root the remaining class is exactly R for $V=\mu_5$, $I=1$ on $V$, $F=\ell$ on exponents. For $\ell\equiv1\bmod5$ the four rows are $(1,2,3,4)c/5$ where $\bar\zeta_5^c=\bar U_\ell^{(\ell-1)/5}$. Otherwise $r_f=\operatorname{ord}_5(\ell)$, $C=0$ and every test is zero. This specifies a splitting of the depth, since changing the Frobenius lift without subtraction could add tame depth. Complex conjugation pairs opposite forms. Both rational signs have identical fifth-power price since $-1=(-1)^5$. When $5\nmid s_\ell$ inertia supplies a transvection. At a multiple of five a nontrivial unit does so by Frobenius. Squaring if needed removes the scalar. In coordinates with fixed Weil pairing, conjugation preserving the invariant line multiplies the shear by a square.

**Price and irreducibility.** Write $j=b/B$ with $1\le b\le B$ and $(b,B)=1$. At each $\ell$ prescribe the coset of $b$ to be $(B/\ell^{s_\ell})U_\ell^{-1}$. The exact number of choices in that interval is
$$
 J=\prod_{\ell\in S}\frac{\ell^{s_\ell-1}(\ell-1)}{\gcd(5,\ell-1)}.
$$
This follows by CRT. The denominator alone forces $H\ge B$. For each chosen $j$ use $y^2=x^3+3d x+2d^2$, $d=1728/j-1$, whose $j$ follows by substitution.

Here is the stable-line obstruction, rederived to include general numerators. On $y^2=x^3+ax+c$ a stable line supplies the two abscissae of generators, roots of $X^2-mX+h$ over $\mathbb Q$. Doubling interchanges them. Reducing
$X^4-2aX^2-8cX+a^2-4(m-X)(X^3+aX+c)$
gives $4c=m^3-6hm-2ma$ and $5h^2-hm^2-2ha-4mc+a^2=0$. Here $m\ne0$ since $j\ne1728$. Set $v_0=h/m^2$, $a_0=a/m^2$. Then $(a_0+1-v_0)^2=(1-4v_0)(2+v_0)$. Distinctness allows $t=(a_0+1-v_0)/(1-4v_0)$, so $v_0=(t^2-2)/(4t^2+1)$. Substituting these into $1728\cdot4a^3/(4a^3+27c^2)$ gives $j=(z^2+10z+5)^3/z$, $z=4t-11$. For $z=u/v$ reduced, $v>0$, this is
$$
 j=(u^2+10uv+5v^2)^3/(uv^5).
$$
Cancellation is supported at 5 and cannot remove any factor of $v$. If $B$ is fifth-power-free this forces $v=1$, incompatible with $|j|\le1$. Indeed $|u^2+10u+5|^3>|u|$ for $u\ne0$ (on $-9,\ldots,-1$ the base has magnitude at least four, at $-10$ it is five, outside this interval and point use the quadratic directly). In general a bad numerator lies in $\{5^i n^3:i=0,1,2,\ n\ge1\}$, fewer than $2B^{1/3}$ possibilities. When a fifth power divides $B$, $J>2B^{1/3}$. In the ratio the depth-one factors $(\ell-1)/(\ell^{1/3}\gcd(5,\ell-1))$ are at least one except at 2 and 11. Including both losses and the gain from depth at least five gives a lower bound $2^{8/3}\cdot 2^{-1/3}\cdot 2/11^{1/3}>4$. Thus one can choose an irreducible example. Given a transvection, a conjugate with a distinct fixed line exists by irreducibility. Powers in the basis of those lines give both elementary groups and hence $\mathrm{SL}_2$. The cyclotomic determinant is onto by the Weil pairing. Over $\mathbb Q(\sqrt5)$ the determinant takes the square values, giving projective $\mathrm{PSL}_2(\mathbb F_5)\simeq A_5$.

**When the prescribed shears all vanish.** Now $B=D^5$ and all units are trivial. If $D\ge8$, take a prime $q$ dividing $D^2-5$ for even $D$, or $(D^2-5)/4$ for odd $D$. This is an odd integer greater than one, prime to $5D$. Thus $q\le D^2$ and $q\equiv\pm1\bmod5$ by quadratic reciprocity. For the plus case choose trace $a$ among $2,-3$, for the minus case among $1,-4$, with $5\parallel a^2-4q$. The differences of the two squares are 5 or 15. Since $q\ge11$ both choices are in the ordinary Hasse range. Use the classical ordinary case of the Deuring–Waterhouse existence theorem (for prime $q$, $|a|<2\sqrt q$, $q\nmid a$, a curve of trace $a$ exists over $\mathbb F_q$). Frobenius gives a repeated eigenvalue modulo five, and a scalar reduction would make the discriminant divisible by 25 by writing the Tate matrix as scalar plus $5M$. Thus a power is a transvection. Its $j_0$ cannot be 0 or 1728. There Frobenius normalizes the Cartan centralizing the order-three or order-four geometric automorphism, whose two eigenvalues are distinct mod five. The normalizer has order prime to five.

Fix one allowed residue of $b$ at each prime of $D$ and impose $b\equiv Bj_0\bmod q$. The model above then has good reduction, a quadratic twist at most of the chosen finite-field curve. In $[1,B]$ the progression has at least $\lfloor D^5/(q\operatorname{rad}D)\rfloor\ge D^2$ terms, more than the bad numerators since $2D^{5/3}\le D^2$. For $D=2,3,4,6,7$ respectively take $b=7,7,7,7,13$. At 11 the reduced $j$ values are $4,7,7,4,9$ with traces $3,-2,-2,3,2$. All those $D$ have trivial unit quotients at their primes. For $D=1$ take $j=1$, giving trace 7 at 41 and discriminant $-115$. These small counts follow by summing $-(\frac{x^3+3dx+2d^2}{q})$ over $x$ (nonzero-square and zero counts for $j=4,7,9$ at 11 and 1 at 41 are $(4,0),(6,1),(4,1),(17,0)$). This finishes full image also on the silent boundary.

**11 and the scope of the price.** At 11 choose $\bar\zeta=4$. For $j^{-1}=11^5,2\cdot11^5$ both depth residues are zero. The normalized units have squares 1 and 4, giving $c=0,1$. The root extensions are trivial and unramified quintic respectively. On split Tate $E[5]$ itself the first action fixes all 24 forms, the second fixes four and has four length-five orbits. The unit cocycle lives on $\mu_5$ before inclusion. Its nonzero value dies in $E[5]/(F-1)$ in the second case because it is the image of $F-1$. Keeping that marking matters. With just the 11-pole, $j=5/11^5$ realizes the second local prescription for $11^5$ since $1/5\equiv-2\bmod11$ and $-1$ is a fifth power. Its numerator 5 alone does not prove irreducibility. A stable line would have $v=1$ or 11 in the fraction above. At $11\mid v$ the normalized reciprocal is a fifth power modulo 11, impossible here. The literal input $2\cdot11^5$ pays also for the 2-pole.

For the two literal inputs the displayed rational models are already split at 11 since $-c_6=1728d^2\equiv1\bmod11$ and $c_4$ is a unit. Both have full image. For $11^5$ the good traces at 19 and 29 are 6 and 2, giving discriminants $-40,-112$ (a transvection power and irreducibility). For $2\cdot11^5$ the trace at 7 is $-4$, giving discriminant $-12$ and irreducibility, and the unit at 11 supplies the transvection.

If units of the raw reciprocal are additionally prescribed at **zero** depth with $v_\ell j=0$, and the exact denominator $B$ is fixed, take the least positive representative $b_*$ over the allowed CRT classes modulo the product of all marked primes (including the pole primes). The exact rational price without an image condition is $\max(B,b_*)$ since both signs are allowed in each coset. At $B=1$, unit 2 at 11 forces $b\equiv\pm5$ and costs 5. Here $j=5$ even has full image by traces 0 at 13 and $-4$ at 19 (discriminants $-52,-60$). At integral $j$ this last unit is a Kummer test of a rational number, with no claim of Tate reduction.

### B. Two global points, the actual cubic splitting and an obstruction at every higher level [theorem | unchecked | instance]

Use $E_{a,b}:y^2+y=x^3+ax^2+bx$ and take $(a,b,P)=(1,-2,(-1,1)),(-5,2,(0,0))$ in that order. Put $V=E[3]$, $\delta P(\sigma)=\sigma Q-Q$ for $3Q=P$. For each curve, every nonzero form has an octic field $L$ and cuts out a cyclic cubic $H/L$ unramified at every finite prime. For the first curve every prime over 3 splits. For the second **four of the five primes over 3 are inert**, two of index one and two of index two. In particular each of those four ideal classes is indivisible by three in $\mathrm{Cl}(L)$. In both cases the Kummer class of the very same point at level nine is ramified at 3.

**Independent input checks.** The invariants are
$\Delta=-16a^2(a-b^2)-64b^3-27+72ab$, $c_4=16a^2-48b$, $c_6=-64a^3+288ab-216$.
They give $(389,112,-856)$ and $(2341,304,4904)$. Both discriminants are prime by trial division through 19 and 47, respectively. The models have one multiplicative prime each, valuation one, hence conductor the indicated prime. The first node is split ($95^2\equiv856\bmod389$), the second nonsplit ($(-4904)^{1170}\equiv-1\bmod2341$). At these primes the component group is trivial, the formal group uniquely 3-divisible and the smooth residue groups have orders 388 and 2342 respectively. Thus the local Kummer classes are zero. Good primes away from 3 are unramified since multiplication by 3 is étale there.

At 2 both have five points, giving Frobenius trace $-2$ and discriminant $-4\equiv2\bmod3$. Thus $V$ is irreducible. At the multiplicative prime, valuation one gives a tame transvection by Tate uniformization (an unramified quadratic twist does not affect inertia). The two-line argument of A and the determinant give full $\mathrm{GL}_2(\mathbb F_3)$ in each case. All eight forms occur on one orbit. Neither point is globally divisible. On the first curve at 5 there are nine points and $3P=(1,0)\ne O$ in reduction, ruling out $P\in3E(\mathbb F_5)$. On the second, already $\#E(\mathbb F_3)=3$ with $\bar P\ne O$.

**389 at 3.** The reduced group has six elements with $\bar P=(2,1)$ of order two. The 3-division polynomial $3X^4+4X^3-12X^2+3X-3$ has root valuations $1/3,1/3,1/3,-1$. Negative abscissa valuations are even over unramified fields by the equation. Thus $V^I=0$. The good formal group over any finite unramified extension identifies by the logarithm with $3\mathcal O$ (the logarithm and inverse preserve valuation for $v>1/(3-1)$). Over $\mathbb Q_3$, reduction therefore gives an isomorphism modulo 3. Indeed both quotients have size three by the finite-index formal subgroup and absence of rational 3-torsion. Hence $P\in3E(\mathbb Q_3)$, $c=0$. The connected line has cyclotomic action and the quotient is trivial, by ordinary reduction, $\#\widetilde E(\mathbb F_3)=6$ and the pairing. Inertia must contain a nontrivial translation, since a prime-to-three complement would split off an invariant line. It also surjects onto the order-two diagonal. Thus $I=D$ in the linear image and the $(e,r)$ slots are $(1,1),(1,1),(6,1)$, all values zero. At level nine any unramified ninth would be unique (no unramified 3-torsion), hence rational. Then $2P=3(6Q_9)$ with $6Q_9$ formal. But $2P=(10/9,-35/27)$ has parameter $-x/y=6/7$ of valuation one, impossible.

**2341 at 3.** Here the division polynomial is $3X^4-20X^3+12X^2+3X-9$. At $X=3t$ divide by 9 to get $27t^4-60t^3+12t^2+t-1$. Its simple root $1\bmod3$ and the simple branch $y\equiv0$ give $T\in E(\mathbb Q_3)[3]$ reducing to $\bar P$. The reduction kernel line $S_0$ on $V$ has cyclotomic action, so $V=S_0\oplus\langle T\rangle$, $I=D$ of order two in this basis, and $C=\langle T\rangle$.

For the unramified third, set $t^3=t+1$ over $\mathbb Z_3$ (irreducible modulo 3). In coordinates $1,t,t^2$ modulo 9 take
$$
 x=(0,0,2),\quad y=(8,7,7).
$$
Direct substitution gives a point. The tangent slope is $(2,4,4)$, twice the point is $((5,1,8),(7,0,5))$, and the chord back has slope $(0,0,8)$ and gives triple $(0,0)$. Both denominators are units. Lift smoothly and correct in the formal group since $[3]$ takes depth one onto depth two. Thus there is an exact third $Q$ over the unramified cubic. Modulo 3, cubing the coordinates gives $((2,1,2),(1,0,1))=\bar Q-\bar P$. Reduction is injective on $\langle T\rangle$, so
$$
 c=FQ-Q=-T,\quad
 f=(a',b')\longmapsto -b'/3\pmod1
$$
with $f(T)=b'/3$. In the order $(0,1),(0,-1),(\pm1,0),(\pm1,1),(\pm1,-1)$ the indices are $1,1,2,2,2$, all residue degrees one, and the numerators are $-1,1,0,-1,1$. In particular the fourth slot has the **same** sign as the first. Total degree would reverse it. The relation lattice is the kernel of that row modulo 3, of index 3.

For saturation, $3P=(37/81,-26/729)$ has parameter $333/26$ of valuation two. Thus $P-T$ has formal depth exactly one. If there were unramified 9-torsion of order nine, some unramified point $Z$ would satisfy $3Z=T$ since $V^I=\langle T\rangle$. Then $3(Q-Z)=P-T$ and $\bar Q-\bar Z$ is killed by three. All geometric reduced 3-torsion lifts via $T$, so subtracting a multiple of $T$ makes $Q-Z$ formal. Its triple cannot have depth one. Thus $E[9]^I=V^I$ and $[3]$ on invariants is zero. An unramified level-nine class could not map to $-T$ at level three. This is an integral lifting obstruction despite exact detection at level three.

**Exact price at every level.** For $n\ge1$ let $U_n$ and $D_n$ be the subgroups of integers $a$ such that $aP$ is divisible by $3^n$ over $\mathbb Q_3^{\rm nr}$ and $\mathbb Q_3$ respectively. Then
$$
\begin{array}{c|cc}
 &U_n&D_n\\ \hline
389&3^{n-1}\mathbb Z&3^{n-1}\mathbb Z\\
2341&3^{n-1}\mathbb Z&3^n\mathbb Z .
\end{array}
$$
In general for $V_j=E[3^j]$ the image of the unramified transition from level $m>j$ is exactly
$([3^{m-j}]V_m^I+(F-1)V_j^I)/(F-1)V_j^I$ by R. Here the invariant groups stabilize immediately in both cases since higher-order invariants would give one of order nine. For 389 uniqueness gives rationality, and $2aP$ has formal depth $1+v_3(a)$ for nonzero $a$. A rational $3^n$-division point $Y$ would give $2aP=3^{n-1}(6Y)$, forcing $v_3(a)\ge n-1$. Sufficiency follows from $P\in3E(\mathbb Q_3)$. For 2341 the rational decomposition into $\langle T\rangle$ and the formal group gives $D_n$ immediately. If $a=3^k b$ with $3\nmid b$, the Kummer class of $aP$ at level $k+1$ is the inclusion of $b\delta_3P$, represented on unramified Frobenius by $-bT$. It stays nonzero since $V_{k+1}^I=\langle T\rangle$ with trivial $F$. It cannot come from any higher unramified level, whose transition image is zero. The third already constructed gives sufficiency for $k\ge n-1$. Thus the factor of three separating unramified and fine **on this cyclic subgroup for 2341** persists to arbitrary depth. The same table holds globally for the multipliers giving everywhere-unramified Kummer classes and those also zero at 3 and the bad prime. Good places away from 3 remain unramified at every level, the bad groups are 3-divisible and the archimedean cohomology vanishes.

**Global consequence.** On $G_L$ the additive character $f\delta P$ is nonzero. Otherwise conjugation gives zero for every form on the kernel of the linear action, so the cocycle descends to the linear group. Commuting with central $-1$ gives $(-2)a(g)=(g-1)a(-1)$ there, a coboundary. This contradicts nondivisibility. R identifies its complete local unramified table above 3. Reciprocity now proves the cubic and ideal-class assertions. Complex conjugation has eigenvalues $1,-1$, giving signature $(2,3)$ on $L$. The cubic is split at real places. The involution of $L$ induced by $-1$ sends the character to its inverse. In particular for the conductor-2341 curve the difference of either pair of opposite nonzero primes over 3 survives in the minus part modulo 3. No rank, class number, or assertion about the entire fine Selmer group enters.

As an additional numerical invariant,
$$
 (\operatorname{disc}L,\operatorname{disc}H)=(-3^7 389^4,-3^{21}389^{12}),\qquad
 (-3^3 2341^4,-3^9 2341^{12})
$$
respectively. At the bad prime inertia has two singletons and two tame triples. At 3 for the second curve there are three tame pairs. For the first, the degree-six completion is the full linear extension since the moving orbit is free. It contains the cubic generated by an abscissa of valuation $1/3$. That abscissa is a uniformizer of the totally ramified cubic. The derivative of the displayed quartic has valuation one there in base units. The removed factor $3(X-\alpha_{-1})$ is a unit at this root, so the cubic different exponent is 3 in cubic units. The remaining tame quadratic makes the exponent $2\cdot3+1=7$. Use the signature and discriminant tower to finish.

**Moving-degree check on the same global points.** At 19 on the first curve and 7 on the second, residue orders are 15 and 12, with $P$ of orders 3 and 12 respectively ($2P=-P$ at 19, $4P=(3,1)$ and $6P=(1,3)$ at 7). Thus neither is divisible in the reduced group. These small counts can be checked by summing $1+(\frac{1+4(x^3+ax^2+bx)}{q})$ and adding infinity. Frobenius on $V$ is nonidentity unipotent by determinant and the simple factor 3 in the group order. Two fixed forms detect opposite nonzero values since they span the dual of $V/(F-1)V$. The two remaining orbits have $r_f=3$ and value zero by $1+F+F^2=0$. Thus in the **same** cubic extension the two degree-one primes are inert and the degree-three primes split.

### C. Genuine W2 input and an orientation obstruction [counterexample | unchecked | instance]

**Recover the field and real sign.** Here and in the replay take
$$
 g=X^5-X^4-11X^3+X^2+12X-4,\qquad
 S=t^6+33t^5+301t^4-33t^3-10332t^2-38178t-39042 .
$$
The power-basis discriminant of $g$ is $7048^2$ by the resultant. Its signs at $-3,-2,-1,0,1/2,1,4$ are $-,+,-,-,+,-,+$. Its splitting group is in $A_5$ and has orders 5 and 3 at 7 and 17 (successive powering of $X$ modulo $g$). Thus it is $A_5$. A proper subgroup divisible by 15 would have order 15, forcing a normal 5-Sylow despite its normalizer of order 10, or index two.

For each unoriented pentagon on the roots take $h=\sum_i x_ix_{i+1}$ cyclically. Their product polynomial is
$$
 \prod_h(T-h)=S(T)S(-11-T).
$$
A small integer certificate is as follows. At 1109 start with $230,368,752,962,1016$. For $k=2,\ldots,9$ replace each $x$ by $x-g(x)/g'(x)\bmod1109^k$. Fix the first root and enumerate orders with the second smaller modulo 1109 than the last. Multiplying the twelve linear factors gives, low first, the centered coefficients
`[-1502570412,-529109064,925147188,643288668,108637448,-18076696,-8273911,-764038,67759,19800,1691,66,1]`.
The residues of $h$ are $242,258,393,529,851,1021$ and their complements $-11-h$ modulo 1109, all distinct. This proves equality over the integers since $|h|<80$ and $2\cdot81^{12}<1109^9$. The stabilizer of each pentagon is $D_5$ inside $A_5$, proving the sextic identification.

At 2 and 881 shift $g$ by 1 and 192 respectively. The reductions are $X^3(X^2+1)$ and $X^3(X^2+78X+484)$ with complementary factor prime to $X$. The constants before reduction have valuation one ($-2$ and $226417\bmod881^2$). The cubic factors are Eisenstein. Inertia embeds in $(S_3\times S_2)\cap A_5$ and is divisible by three. Its normal wild subgroup at 2 must be trivial, and the tame cyclic image is $C_3$ at both primes. Elsewhere finite inertia is trivial.

Use the binary icosahedral double cover $G\to A_5$ in $\mathrm{SU}(2)$, center $\{1,z\}$, $z=-I$. Here is an existence argument to avoid inheriting a lift label. Its pulled-back obstruction in $H^2(\mathbb Q,\mu_2)=\mathrm{Br}(\mathbb Q)[2]$ vanishes locally. At the two ramified places lift a tame generator to the unique order-three lift, and Frobenius arbitrarily. The tame relation holds by uniqueness. Elsewhere lift the procyclic generator, or use the trivial lift at infinity. Brauer–Hasse–Noether injectivity gives a global lift. Its image is full since involutions have no order-two lifts. The local differences from the chosen lifts are quadratic. Twist by the product of the odd primes with ramified difference, then adjust sign and a factor 2 at 2, where $-1,2,5$ generate the square classes and 5 gives the unramified extension. This matches inertia everywhere finite. Two such choices differ by a quadratic character unramified at every finite prime of $\mathbb Q$, hence agree.

Over $F_6=\mathbb Q[t]/S$, the preimage of $D_5$ has quotient $C_4$ by $C_5$ since a lifted reflection squares to $z$. A faithful quartic character $\lambda$ of that quotient sends $z$ to $-1$ and is unramified at finite places by the inertia orders. **The ordinary versus narrow distinction is forced arithmetically.** In the sextic the element with coefficients
`[-10582839,-4070754,-104625,106448,12129,368]/168939`
has integral characteristic polynomial and norm $-49$. At 7 the pentagon permutation has cycles $1,5$, so this ideal is the square of the unique degree-one prime. Its character is $+1$ since the Frobenius above a five-cycle has order 5 or 10. An imaginary lift would send every real conjugation to $z$, giving product $-1$ at infinity on that element, contrary to global reciprocity. Thus the lift is totally real. This argument needs no class group calculation.

**Integral witnesses and orientations.** For the three more elements below the same denominator is understood. The checks reduce to taking the determinant and characteristic polynomial of multiplication modulo $S$. Equivalently form the matrix with rows $t^i\alpha\bmod S$ for $0\le i<6$. Integrality follows because the characteristic polynomial is monic integral.

| Numerator in increasing powers | Norm |
|---|---|
| `[4596237,3493269,507075,-88555,-16008,-577]` | $19$ |
| `[-14049369,-9557415,-713559,240262,33219,1093]` | $167$ |
| `[9569205,4070754,104625,-106448,-12129,-368]` | $-11\cdot167$ |

For good projective order $d=1,3,5$, write $e=\pm1$ for the central sign of $\widetilde F^d$. Every sextic prime above this prime has value $e$. For order three use the two triples. For a five-cycle the fixed slot kills the lift's odd-order part, and the five-slot uses the fifth power. Thus for any integral norm supported on these types,
$$
                    \prod_p e_p^{v_p(|N\alpha|)}=+1
$$
because all residue degrees are odd. This norm relation uses R at the true residue degree and the real sign just proved. In particular $e_{19}=e_{167}=e_{11}=+1$. For the order-five orientation put $o=\prod_{i<j}(X^{p^i}-X^{p^j})/7048$ modulo $(g,p)$ for $0\le i<j<5$. For $p=11,19,167$ the first powers $X^p$ have low-first coefficients $(1,8,0,2,9),(10,17,13,8,2),(43,72,6,146,50)$, order five and $o=-,+,+$ respectively. Order here means Frobenius order. Squaring the cycle changes $o$ by the sign of doubling indices modulo five, namely $-1$. The determinant-one doublet with this global choice of orientation has traces $2e,0,-e,e(-1+o\sqrt5)/2$ at $d=1,2,3,5$ respectively, by summing inverse eigenvalues (a primitive fifth-root pair for the order-five lift). Its conjugate reverses $o$. Tame order-three inertia fixes no vector, so both bad factors are one and the conductor is $1762^2$.

For clarity the real epsilon sign is $+1$ for the two trivial real components. The finite signs can also be read without the disputed trace shortcuts. At $p=2,881$ one has $p\equiv-1\bmod3$. Frobenius swaps the cubic eigenspaces and has determinant one, hence square $-I$. Locally induce a tame character of the unramified quadratic extension with uniformizer value $-1$. For an additive character of conductor zero the usual induction and conductor-one Gauss formulas give the sign $-G/p$ (unramified quadratic induction constant one). The residue character on $\mathbb F_{p^2}^\times$ has order three, is trivial on $\mathbb F_p^\times$ and is one on the nonzero trace-zero line since each such element squares into the base field. The sum there is $p-1$ and the sum on each nonzero trace fibre is $-1$ by scaling and total cancellation. Thus $G=p$, also at 2. The product $(+1)(-1)(-1)=+1$ is consistent with the chosen reflection. These local signs alone do not yield a transformation law.

**Test of the actual table.** Use $V=(\mathbb Z/4)^6$ permuted on the sextic slots and the additive cocycle induced by $\lambda$. Explicitly for representatives $s_i$ carrying a base slot to $i$, put $a(g)_{gi}=\log_{\mathrm i}\lambda(s_{gi}^{-1}g s_i)$ modulo 4. Multiplication proves the cocycle law and changing representatives adds a coboundary. Slot evaluation is precisely restriction. At 11 and 19, $I=1$, the cycle pattern is $1,5$ and $C=(\mathbb Z/4)^2$ by summation on cycles. These two primitive columns already span the dual integrally. Both sums are zero in additive notation. Thus **every** form has zero value at its own residue degree, even after keeping the full relation lattice. A permutation of the slots conjugates the local actions. All forms, their stabilizers, column relations, coboundary classes and the trivial infinite action match. The split real parity is $+$.

For the even quadratic twist modulo 5, $\psi(N)=1,\ \tau^2=5$, $\psi(11)=\psi(19)=1$. Hence the frozen deweighted contributions for A are $(-1-\sqrt5)/2$ and $(-1+\sqrt5)/2$, with signs interchanged for B. The first equal-input pair, 7 and 13, is a control for the resolution test. Both have $o=+$, twist $-1$ and equal central sign. Indeed the two coefficient rows $(9,-1,3,-1,1,0)$ and $(-3,1,-1,1,-1,0)$ on the integral generators in D have norms $13\cdot19\cdot73$ and $-7\cdot73$, and 73 has order five. Thus $e_7=e_{13}$. The first opposite-sign collision in the prescribed order is 11 and 19. Before 19, prime 5 has zero twist, 11 has twist $+1$, 17 has order three and 3 has order two. This incompatibility is on the genuine input. It does not use an artificially flipped Euler array.

The distinction is between local isomorphism and **simultaneous global marking**. The latter can retain the orientation by keeping the ordered quintic discriminant square root. A second sharp restriction is that even labelled, integral virtual sums of inductions of characters valued in fourth roots have traces in $\mathbb Z[\mathrm i]$. Neither doublet trace at 11 lies there. Saturating over $\mathbb Z$ inside their rational span still gives values in $\mathbb Q(\mathrm i)$. Adding a fifth-order rotation character escapes this field obstruction. No assertion about arbitrary subrepresentations or the adequacy of the full global group follows.

### C1. Sharp loss over the actual primes [theorem | unchecked | class]

For every fixed integer $m\ge1$ let $b_p$ be **any fixed function** of the local isomorphism class in the prediction and $p\bmod m$, at good primes $p\nmid m$. Here local isomorphism means simultaneous isomorphism of the finite module, its distinguished inertia and Frobenius actions, unramified class, induced restriction data and real parity. It retains the six-slot structure, with no global identification of the different primes' pentagons or separate residue cardinality as a lookup key. Even granting $d,e$ whenever defined, for either doublet
$$
 \lim_{Y\to\infty}\frac{1}{\log\log Y}\sum_{\substack{p\le Y\\p\nmid mQ}}
 \frac{|a_p-b_p|^2}{p}\ \ge\ \frac12.
$$
This constant is attained. Any deterministic sign prediction from these same data on order-five primes makes errors of natural density at least $1/5$ among **all** primes, also sharp. The same loss holds for the deweighted terms with the quadratic twist at 5 on adjoining $p\bmod5$.

Indeed $G$ is perfect. Its derived subgroup surjects onto the simple nonabelian $A_5$, and the cover does not split. Hence the binary extension is disjoint from every cyclotomic field. By Chebotarev for the compositum, within each invertible congruence class the two five-cycle classes occur equally often at each central sign (each of the four combinations has 12 of 120 elements). For either sign the fixed and long cycle sums both give $e$ multiplicatively. Permutation-coinvariants on a cycle are classified by its sum even integrally modulo four, by successive differences. Thus all these local data are identical at a fixed $e$ regardless of $o$. The two traces are separated by $\sqrt5$ and have opposite signs. The mean square about any common prediction is at least $5/4$, with equality at $-e/2$. Multiplying by $2/5$ and using partial summation gives the asserted limit bound. Outside these cycles the cycle type and the relevant slot value already give the trace, so the conditional mean realizes equality. Twisting by the known quadratic value just changes a common sign. This excludes even finite harmonic squared distance to a genuine doublet for the stated predictor class. Allowing the integer $p$ as an unrestricted lookup key, a common global orientation or arbitrary dependence on other primes would change the class. The result makes no inference from a local prime error to an error of the full signed window.

### D. Signed window on both orientations [theorem | unchecked | finite_test]

**EXACT-COMPUTED, `exec: true`.** With the frozen conventions at $X=7$, $M>0$ and **$C/M>0.999996$** for each orientation. The only moduli are 5 and 7. At 5 use the quadratic. At 7 use $\psi(3)=\omega=\exp(2\pi\mathrm i/3)$ and its conjugate. For the former
$$
 W_\psi=\frac{\omega}{7}\big(2\cos(2\pi/7)+2\omega\cos(6\pi/7)+2\omega^2\cos(4\pi/7)\big)^2
       =0.3865136+0.9222837\mathrm i\quad\text{within }10^{-6}.
$$
Here $N\equiv4\bmod7$. The error follows, for example, by Taylor expansion through degree 24 (arguments below 3). Using $\overline{W_\psi}$ in the reflection itself would rotate this test. At 5 the sign is $+1$.

The table gives centers for $U_m(y)$ with **absolute complex error below $0.00046$**. The conjugate twist conjugates the centers.

| $m$ | $y$ | A | B |
|---|---|---|---|
| 5 | $6/5$ | 1.0356580 | 0.3771361 |
| 5 | $5/6$ | 1.0356580 | 0.3771361 |
| 7 | $6/5$ | $0.4300629+0.2715848\mathrm i$ | $2.3890972+1.6036429\mathrm i$ |
| 7 | $5/6$ | $0.4167033+0.2916689\mathrm i$ | $2.4024322+1.5835956\mathrm i$ |

Hence each magnitude exceeds $0.376$ and every $|U_m(x)-W_\psi\overline{U_m(1/x)}|<0.001$. Summing with the positive prescribed weights gives $1-C/M<10^{-6}/(2\cdot0.376^2)<4\cdot10^{-6}$. A sign reversal instead gives $C/M<-0.999996$. This is a check of the **uncut** primitive discrepancy in 182:57–61. It makes no small-$X$ substitution into the asymptotic with unspecified constants. In particular it gives no estimate for the large nonsquare limit. Finite twist checks themselves are not counted as novelty.

**How the arithmetic certificate works.** The following inline Python is the entire finite replay, no input files. The six rows of `B` divided by 168939 are integral by Newton identities checked on their multiplication matrices. Maximality is unnecessary. To set the nonhomogeneous bit use coordinates $(-2,1,1,0,1,-1)$ on these rows. The norm is $-13\cdot31^2$. Modulo 31 the gcd with $S$ is $t^2+14t+28$ of nonsquare discriminant 22, and 31 divides neither the denominator nor the polynomial discriminant. Thus the 31-part is one **degree-two** prime. Its value is $-1$ since projective Frobenius has order two and its lift squares to $z$. Consequently $e_{13}=-1$. All other equations arise from the odd-order norm rule of C. For each eligible prime find a small element by reducing a congruence lattice, factor its **actual** norm and eliminate the resulting parity rows by largest pivot. Floating lattice reduction and the proposed Gram matrix affect search only. An unsuccessful search cannot silently set a free sign. The matrix calculation, full pivot coverage, and Euler recurrence $a_{pn}=a_p a_n-\mathbf1_{p\mid n}a_{n/p}$ at good primes carry the finite conclusion. The digits are those of 105:26–34. SHA-256 of the regenerated ASCII labels without newline is `4334bffcf32c51d6693c11ad0b719cea4d2eec84d5015440314139705711fc45` through 14000 and `c0f0a9ec83bf0a064a1e785ce55fc96d6e196e81fdc17fff8580fd17afc02435` through 32000. Neither hash supplies any coefficient.

**Analytic enclosure.** Write $T=32000$, $a=2\pi y/(Qm)>a_0=0.000424$. The good roots give $|a_n|\le d(n)$, the divisor function. By $K_0(v)=\frac12\int_{\mathbb R}\exp(-v\cosh t)\,dt\le e^{-v}\sqrt{\pi/(2v)}$, the $n$th term is bounded by $2d(n)e^{-an}/\sqrt n$. For $T<n\le2T$, pair divisors at $\sqrt n$ and sum the geometric progression on each multiple of $d\le252$. Beyond $2T$ use $d(n)\le2\sqrt n$. The total omitted is at most
$$
 \frac{4e^{-a_0 T}}{\sqrt T}\left(252+\frac{1+\log252}{a_0}\right)
 +\frac{4e^{-2a_0 T}}{e^{a_0}-1}<0.000449 .
$$
The mesh $h=1/4$ trapezoid for the full integral costs at most $2K_0(v\cos1)/(e^{2\pi/h}-1)$ in each $K_0$. Indeed periodize the integrand at period $h$ and shift the nonzero Fourier integrals by $\pm\mathrm i$ toward decay. The vertical sides vanish and the coefficient majorants form a geometric series. Summed after weighting, this costs at most $8/(\sqrt{0.54}(e^{8\pi}-1)\,0.54 a_0)<0.0000006$. Removing mesh points with $|j|>48$ costs per kernel at most $\exp(-b)/b<4\cdot10^{-17}$, $b=a_0 e^{12}/2$, by decreasing integral comparison. Over the prefix that costs below $3\cdot10^{-11}$ using $d(n)<358$ and prefactor below $0.05$.

The integer mesh powers at scale $10^{30}$ err by at most $3n/10^{30}$, including a possible floor crossing for the initial exponential, by induction with factors in $[0,1]$. At precision 70 the supplied $\pi$ differs by less than $10^{-63}$ (Machin formula, 50 terms for each arctangent). All initial exponential arguments have modulus below 100, $j/4$ is exact, and correctly rounded decimal exponentials, square roots and arithmetic give initial base errors below $10^{-57}$ before flooring. The two integer coefficients for $2a_n=u+v\sqrt5$ are bounded by 716 using both conjugates. Even summing $32000\cdot97$ copies with this bound, the mesh rounding error is below $10^{-14}$ and the final decimal operations before printing cost below $10^{-50}$ (integer accumulators below $10^{40}$). The printed rounding costs below $10^{-7}$ in complex norm. The bounds fit inside the stated radius.

<details>
<summary>Inline replay, standard library, run with Python 3.10 or newer and -B -O</summary>

```python
import math,itertools,hashlib
g=[-4,12,1,-11,-1,1]
S=[-39042,-38178,-10332,-33,301,33,1]
def matmul(A,B):
 return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def det(a):
 a=[list(r) for r in a]
 den=sgn=1
 for i in range(len(a)-1):
  if not a[i][i]:
   r=next((j for j in range(i+1,len(a)) if a[j][i]),None)
   if r is None:return 0
   a[i],a[r]=a[r],a[i];sgn=-sgn
  d=a[i][i]
  for j in range(i+1,len(a)):
   for k in range(i+1,len(a)):
    a[j][k]=(a[j][k]*d-a[i][k]*a[j][i])//den
  den=d
 return sgn*a[-1][-1]
def powers(poly):
 n=len(poly)-1
 a=[[int(i==j) for j in range(n)] for i in range(n)]
 for k in range(n-1):
  a.append([y-a[-1][-1]*z for y,z in zip([0]+a[-1],poly[:-1])])
 return a
def fac(n):
 f={}
 i=2
 while i*i<=n:
  while n%i==0:
   n//=i;f[i]=f.get(i,0)+1
  i+=1
 if n>1:f[n]=1
 return f
def ev(poly,x,p):
 r=0
 for a in poly[::-1]:
  r=(r*x+a)%p
 return r
def mul(a,b,p,poly=g):
 n=len(poly)-1; c=[0]*(2*n-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 for k in reversed(range(n,len(c))):
  z=c[k]%p
  for j in range(n):c[k-n+j]-=z*poly[j]
 return [x%p for x in c[:n]]
def powr(a,s,p,poly=g):
 b=[1]+[0]*(len(poly)-2)
 while s>0:
  if s%2:b=mul(a,b,p,poly)
  s//=2
  if s:a=mul(a,a,p,poly)
 return b
def proj(p):
 x=[0,1,0,0,0];y=x; z=[]
 for j in range(1,6):
  z.append(y)
  y=powr(y,p,p)
  if y==x:break
 if y!=x:raise ValueError(p)
 if j<5:return j,0
 t=[pow(7048,-1,p),0,0,0,0]
 for a,b in itertools.combinations(z,2):
  t=mul(t,[u-v for u,v in zip(a,b)],p)
 if any(t[1:]) or t[0] not in (1,p-1):raise ValueError(t)
 return 5,1 if t[0]==1 else -1
def primes(n):
 a=bytearray([1])*(n+1)
 for i in range(2,n+1):
  if a[i]:
   yield i
   a[i*i:n+1:i]=bytes(len(range(i*i,n+1,i)))
M=powers(S);D=168939
def mt(a):
 return [[sum(x*y for x,y in zip(a,ij)) for ij in block] for block in T]
T=[[list(c) for c in zip(*M[i:i+6])] for i in range(6)]
def integ(a):
 b=mt(a);u=b;v=[]
 for j in range(1,7):
  tr=sum(u[i][i] for i in range(6))
  if tr%D**j:return False
  v.append(tr//D**j)
  if j<6:u=matmul(b,u)
 w=[1]
 for i in range(1,7):
  s=sum(x*y for x,y in zip(v[:i],w[::-1]))
  if s%i:return False
  w.append(-s//i)
 return True
def lin(a,basis):
 return [sum(x*y for x,y in zip(a,col)) for col in zip(*basis)]
B=[[168939, 0, 0, 0, 0, 0], [-5793687, -2858886, -194151, 75621, 10689, 363], [7020243, 4536198, 417549, -119382, -17448, -582], [4113396, 1211868, -89526, -30827, -1440, -5], [1013634, 168939, 0, 0, 0, 0], [-15400881, -9557415, -713559, 240262, 33219, 1093]]
G=[[6,-2,1,2,3,0],[-2,214,69,78,53,-46],[1,69,287,114,-26,-59],
   [2,78,114,316,98,-50],[3,53,-26,98,307,115],[0,-46,-59,-50,115,522]]
if not all(integ(a) for a in B):raise ArithmeticError("nonintegral")
def norm(v):
 n,r=divmod(det(mt(lin(v,B))),D**6)
 if r or not n:raise ArithmeticError("norm")
 return n
anchor=[-2,1,1,0,1,-1]
if proj(13)[0]!=5 or norm(anchor)!=-13*31**2 or proj(31)[0]!=2:raise ArithmeticError("anchor")
def modpoly(x,b,p):
 a=x.copy()
 for j in reversed(range(len(b)-1,len(a))):
  c=a[j]*pow(b[-1],-1,p)%p
  if c:
   for i,y in enumerate(b[:-1]):a[i+j-len(b)+1]-=c*y
 return [x%p for x in a[:len(b)-1]]
def gcdpoly(a,b,p):
 while b and b[-1]%p==0:b.pop()
 while b:
  a,b=b,modpoly(a,b,p)
  while b and b[-1]==0:b.pop()
 w=pow(a[-1],-1,p)
 return [x*w%p for x in a]
if len(gcdpoly(S,[i*x for i,x in enumerate(S)][1:],31))!=1:raise ArithmeticError('index at 31')
if gcdpoly(S,lin(anchor,B),31)!=[28,14,1] or pow(22,15,31)!=30:raise ArithmeticError("place")
for args in [(-4,1,0,-1,0,0),(4,0,1,-1,1,0),(8,0,0,0,0,1),(-2,-1,0,1,0,0)]:
 print(lin(args,B),norm(args))
def factor(p,j):
 x=[0,1,0,0,0,0]
 if j==5:
  z=powr(x,p,p,S);z[1]-=1
  return gcdpoly(S,z,p)
 for i in range(p):
  z=powr([i,1,0,0,0,0],(p**(1 if j==1 else 3)-1)//2,p,S); z[0]-=1
  b=gcdpoly(S,z,p)
  if j==3 and len(b)==4:return b
  if j==1 and len(b)>1:
   if len(b)==2:return b
   for r in range(p):
    if not ev(b,r,p):return [(-r)%p,1]
 raise ValueError((p,j))
def cmod(a,p):return (a+p//2)%p-p//2
def ker(p,h):
 n=len(h)-1
 A=[list(r) for r in zip(*(modpoly(row,h,p) for row in B))]
 piv=[]
 for i in range(n):
  k=next(k for k,x in enumerate(A[i]) if x%p)
  piv.append(k)
  inv=pow(A[i][k],-1,p)
  A[i]=[v*inv%p for v in A[i]]
  for j in range(n):
   if j!=i:A[j]=[(u-A[j][k]*v)%p for u,v in zip(A[j],A[i])]
 U=[[int(i==j)*(p if j in piv else 1) for j in range(6)] for i in range(6)]
 for i in range(6):
  if i not in piv:
   for j,k in enumerate(piv):
    U[i][k]=cmod(-A[j][i],p)
 return U
def reduce6(b):
 # LLL with adjacent updates
 h=matmul(matmul(b,G),list(zip(*b)))
 u=[[0.]*6 for _ in range(6)];d=[0.]*6
 for i in range(6):
  for j in range(i):
   u[i][j]=(h[i][j]-sum(u[i][k]*u[j][k]*d[k] for k in range(j)))/d[j]
  d[i]=h[i][i]-sum(u[i][k]**2*d[k] for k in range(i))
 k=1
 while k<6:
  for j in range(k-1,-1,-1):
   r=round(u[k][j])
   if r:
    b[k]=[x-r*y for x,y in zip(b[k],b[j])]
    for s in range(j):u[k][s]-=r*u[j][s]
    u[k][j]-=r
  j=k-1;a=u[k][j];cc=d[k]+a*a*d[j]
  if cc>=0.985*d[j]:
   k+=1;continue
  b[j],b[k]=b[k],b[j]
  u[j][:j],u[k][:j]=u[k][:j],u[j][:j]
  t=a*d[j]/cc
  d[k]=d[k]*d[j]/cc;d[j]=cc;u[k][j]=t
  for i in range(k+1,6):
   l=u[i][k]
   u[i][k]=u[i][j]-a*l;u[i][j]=l+t*u[i][k]
  k=max(1,k-1)
 return b
def candidates(U):
 yield from U
 for i in range(6):
  for j in range(i):
   for sign in [-1,1]:
    yield [x+sign*y for x,y in zip(U[i],U[j])]
 for k in range(2,5):
  for sub in itertools.combinations(U,k):
   for a in itertools.product([-1,1],repeat=k-1):
    if k==2:
     for b,c in [(2,a[0]),(1,2*a[0])]:yield lin([b,c],sub)
    else: yield lin([1]+list(a),sub)
cache={}
def proj0(p):
 if p not in cache:cache[p]=proj(p)
 return cache[p]
primes0=list(primes(32000))
def info(p):
 j,o=proj0(p)
 if j==2:return
 h=factor(p,j)
 N=p**(len(h)-1)
 U=reduce6(ker(p,h))
 if abs(det(U))!=N: raise ArithmeticError('index')
 return U,N,j,o,h
def derive():
 rows={}
 signs={13:-1}
 for p in primes0:
  if p in (2,881) or proj0(p)[0]==2:continue
  U,N,j,o,h=info(p)
  if N!=p**(3 if j==3 else 1):raise ArithmeticError("degree")
  for x in candidates(U):
   n,r=divmod(abs(norm(x)),N)
   if r:raise ArithmeticError("division")
   if math.gcd(n,6*881)!=1:continue
   fs=fac(n)
   if max(fs,default=1)>32000 or any(proj0(q)[0]==2 for q in fs):continue
   eq={q for q,k in fs.items() if k%2}^{p}
   e=1
   while eq:
    q=max(eq)
    if q in signs:
     e*=signs[q]
     eq.remove(q)
    elif q in rows:
     eq=eq^rows[q][0]
     e*=rows[q][1]
    else:
     rows[q]=(eq,e)
     break
   if not eq and e<0:raise ArithmeticError("inconsistent")
   if p>300 and p in rows:break
 for p,(eq,e) in sorted(rows.items()):
  signs[p]=e*math.prod(signs[q] for q in eq-{p})
 return signs
def digits(s,lim):
 z=''
 for p in primes0:
  if p>lim:break
  if p in (2,881):z+='9';continue
  j,o=proj0(p)
  if j==2:z+='0'
  elif p not in s:raise ArithmeticError('rank')
  elif j in (1,3):z+=str(j+(s[p]<0))
  else:z+=str(5+(o<0)+2*(s[p]<0))
 return z
s=derive()
z=digits(s,32000)
for t in (digits(s,14000),z):print(hashlib.sha256(t.encode()).hexdigest())
import decimal as dec
from decimal import Decimal as R
dec.getcontext().prec=70
pi=R("3.1415926535897932384626433832795028841971693993751058209749445923")
def coeff(z):
 T=32000
 lp=[0]*(T+1)
 for p in range(2,T+1):
  if not lp[p]:
   lp[p::p]=[p]*(T//p)
 G=[(0,0),(4,0),(-4,0),(-2,0),(2,0),(-1,1),(-1,-1),(1,-1),(1,1),(0,0)]
 H={p:G[int(t)] for p,t in zip((p for p in range(2,T+1) if lp[p]==p),z,strict=True)}
 A=[(0,0),(2,0)]
 for n in range(2,T+1):
  p=lp[n];r=n//p
  if p in (2,881) or n%2==0 or n%881==0:A.append((0,0)); continue
  a,b=H[p];c,d=A[r];e,f=A[r//p] if r%p==0 else (0,0)
  if (a*c+5*b*d)%2 or (a*d+b*c)%2:raise ArithmeticError
  A.append(((a*c+5*b*d)//2-e,(a*d+b*c)//2-f))
 return A
A=coeff(z);scale=10**30
def us(m,y):
 Q=1762;T=len(A)-1
 r=4*(y/(Q*m)).sqrt()
 s=2*pi*y/(Q*m)
 # psi generator 2 mod 5 or 3 mod 7
 o=2 if m==5 else 3
 chars={pow(o,k,m):k%(2 if m==5 else 3) for k in range(m-1)}
 rows=[(chars[i%m],i,a,b) for i,(a,b) in enumerate(A) if i%m and (a or b)]
 c=[0]*3;d=[0]*3
 for j in range(49):
  w=(R(j)/4).exp()
  u=int((-(w+1/w)*s/2).exp()*scale)
  q=scale;pw=[q]
  for i in range(1,T+1):
   q=q*u//scale
   if not q:break
   pw.append(q)
  mult=1 if j==0 else 2
  for k,i,a,b in rows:
   if i>=len(pw):break
   c[k]+=mult*pw[i]*a;d[k]+=mult*pw[i]*b
 def dot(t):
  v=[(R(a)+t*R(5).sqrt()*R(b))*r/(16*scale) for a,b in zip(c,d)]
  if m==5:return v[0]-v[1],R(0)
  return v[0]-(v[1]+v[2])/2,(v[1]-v[2])*R(3).sqrt()/2
 return [dot(1),dot(-1)]
for m in (5,7):
 for y in (R(6)/5,R(5)/6):print(m,[(round(x,7),round(v,7)) for x,v in us(m,y)])
```

</details>

**Verifier limits.** The script block alone through its final newline has SHA-256 `09797da8fe33323f659c6120fffeffbc425d77992bfae4b0ffcde96c2bf7d17a`. I ran it from this report with `python3 -B -O`. It regenerates integer witnesses and centers. The local-global lifting, reciprocity, Frobenius orientations, quadrature inequalities, root number and comparison to the archive are paper obligations. It does not certify these, nor does it estimate a limiting discrepancy. Small point counts, power reductions, norm determinants and the modulo-nine chord were also checked by direct arithmetic. Their short certificates are in the text. No builds, kernel replay or independent review.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**[implication | unchecked | class]** For symmetric $A$ in R1 the period pairing is symmetric with valuation matrix $I_g$. Applying the nonarchimedean Riemann criterion for a split analytic torus with a full lattice would give a principally polarized abelian variety over $K$ realizing the same torsion and division obstruction. For this further claim check precisely the split uniformization theorem over $K$, the descent of the polarization and compatibility of the quotient map on geometric torsion. No such input is required for the stated quotient calculation. No globally defined abelian surface with specified good reduction or specified global image is asserted.

**[conjecture | unchecked | instance]** The positive scale limit at $6/5$ remains open. The finite norm and window calculation uses none of the registered implications linking the signed average to modularity. For an actual limiting conclusion one still needs quantitative control of the signed long sum in 182:43–49 with its genuine masks and no coprimality of $n,m$ added, or an independent proof of the transformation law with a justified passage back to that sum. The finite margin supplies no uniform bound in $X$.

**Subtraction and scope.** Removing every registered implication leaves R1, A (the unit-constrained minimum, including the silent case), B (the actual prime classes, splitting, discriminants and failure to lift) and C–D. Their inputs are the explicit equations, elementary arguments above and named classical theorems. The sign-only minimum, cyclic vanishing test, ordinary ray presentation, old distinction between unramified and fine, and old finite-window evidence receive no novelty credit. The same column map reads the W1 unit, controls W3 division and produces the W2 sextic phases. The loss in C1 prevents claiming sufficiency of this local datum. No Tier-1 theory closing the 41 targets or global impossibility theorem follows.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** Retain one simultaneous global marking of the sextic permutation action and couple the order-four class to the order-five characters of a rotation subgroup. On a fixed rotation the pair $\zeta^a,\zeta^{-a}$ distinguishes the two square classes of exponents up to inversion. The extra information required in C1 is exactly a bit on five-cycles. Whether global reciprocity for that marking can force the long signed correlation remains unclear. Merely adjoining a symbol carrying the target sign is no prediction.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed material errata inline only. Each row concerns the proposed construction.

| Status | GAP | Cheapest falsifier | Escape |
|---|---|---|---|
| `REFUTED` [counterexample \| unchecked \| instance] | All form-stabilizer Frobenius values detect every unramified division class | R1 at 7 with $p=3$, the symmetric two-by-two matrix and $(2,1)$, all values zero, class nonzero | Compute the quotient by the columns first or also test noncyclic subgroups. This leaves elliptic detection intact. |
| `REFUTED` [counterexample \| unchecked \| instance] | Replacing $r_f$ by total degree, or inferring unramified liftability from mod-three visibility | At 3 on the conductor-2341 curve the fourth slot would have reversed sign. At 3 on each curve the level-nine class is ramified | Use $ID_f$ and recompute inertia invariants at each integral level. |
| `REFUTED` [counterexample \| unchecked \| class] | The unmarked integral quartic table with real sign determines the signed terms | At 11 and 19 the quadratic deweighted terms have opposite signs for each genuine doublet. C1 gives sharp harmonic squared loss $1/2$ | Retain a consistent global orientation. This restriction does not refute positive window attainment. |
| `OPEN` [conjecture \| unchecked \| instance] | Positive attainment as $X$ grows | Exhibit $\eta>0$ and an eventual upper bound $(1-\eta)b_a$ at $6/5$ | An unbounded sequence attaining $b_a+o(1)$ together with the upper bound would suffice. |

## 5. DO-NOT-REDO & KILL CRITERIA

* If all proposed predictors factor through the local isomorphism class and one fixed congruence, apply C1. Stop that route to finite harmonic squared distance.
* If a claimed integral lift uses only the mod-three relation lattice, require its value to come from $[3]E[9]^I$. Zero image and nonzero target kill that lift.
* If a proposed analytic proof uses only a fixed window or the product of epsilon signs, it has not supplied the limiting inequality. Test an actual growing family with the same global orientation.
* Next attack the oriented construction by deriving a uniform signed comparison for its rotation pair after the direct terms have been removed. The first quantitative target is a positive fraction of $b_a$ along unbounded $X$ for the genuine array. This would be progress short of saturation.

The report digest below replaces its own 64 hexadecimal digits by 64 ASCII zeroes, preserving every other byte including the final newline. The inline verifier has no separate file.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every finite set of positive pole depths away from five and arbitrary fifth-power unit classes, the full-image minimum is the exact denominator. The restriction defect on the period quotients is dual to the quotient by the left-eigenvector span. [theorem | unchecked | instance] The two cubic extensions split differently above three and at level 3^n both unramified multipliers form 3^(n-1)Z, while the rational multipliers at 3 differ by index three. [theorem | unchecked | class] Every fixed congruence and local-table predictor incurs harmonic mean-square loss at least 1/2. [theorem | unchecked | finite_test] C/M exceeds 0.999996 for both genuine orientations at X=7 and x=6/5."
  open_assumptions: "The growing signed window is open. Polarized algebraization of the explicit two-dimensional period example is fenced separately. Classical paper inputs and the finite replay have no kernel certification."
  hunches: "Use one global rotation marking with the quartic class and test signed cancellation after the direct terms."
  refuted: "Universal unramified detection on the period quotients, total-degree substitution, automatic level lifting and sufficiency of the unmarked local quartic table for genuine signed terms."
  do_not_redo: "If the predicted primes depend only on the local table and fixed congruences, C1 excludes finite harmonic squared distance. Check the invariant lift map before lifting any value."
  gate_c_delta: "0/6. No whole-file or Gate D movement."
  research_leverage: "HIGH — exact unit-constrained price and a genuine sharp separation of the local predictor from the signed prime input."
  audit_needed: "Independent review of the silent full-image realization, cubic lifting and discriminants, the binary lift and norm sign, Chebotarev scope and the finite replay with tail bounds."
  next_attack: "Use a simultaneous global rotation marking to prove a positive signed fraction of the genuine 6/5 window along unbounded scales."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_ns1_signed_fibres.md 590c1715e130ebb196cc067b7d3df5299beb6ca0fecb6b964b9bfb7dfa62cea9"
```
