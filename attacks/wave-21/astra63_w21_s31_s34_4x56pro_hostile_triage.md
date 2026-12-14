# Wave 21 · Four hostile checks on the Lean reductions and Wall 1

13 December 2026 · Stage B · Research leverage **HIGH** · **One lineage [unchecked]** · Gate C and Gate D **+0**

| Scout | Verdict on submitted work | What survives | Operational decision |
|---|---|---|---|
| S31 | **QUALIFIED** | Fibre and level bounds. After additional arguments below, the quadratic sieve and extraction of two lifts **given capture of the power fibres**. | Row 27 **KEEP_PARKED**. Both general arithmetic inputs remain open. |
| S32 | **VERIFIED** for the requested paper theorem `PhaseTests` | The total algorithm makes the exact asymmetric decisions, including the order-six endpoint. Its separate arc search fails the `ArithmeticCharts` specification. | Row 31 **KEEP_PARKED** for whole-row Lean. Prioritize a blind review of the selector before a component-only build. |
| S33 | **QUALIFIED** as written | Correct the restriction formula and restrict the norm assertion to its actual domain. The obstruction survives. The all-degree minimum is exactly $\log(2c)$, with minimum $\log(4c)$ above degree one. | Refer the stronger elementary result. No exclusion of entrance pairs without an existence theorem. |
| S34 | **QUALIFIED** | Saturated quotient, exact shift, rank marks, cheap fixed maps and one binary digit. The printed second matching cancels. Uniform charged evaluation and recovery of the radical from the defect fail. | Refer the quotient with its scope, the rank obstruction and the modified two-prime test. |

**Lean decision.** S32 supplies a formalizable mathematical proof of one open predicate, supported below by explicit finite alternatives to its two largest algorithms. It does not supply a Lean term for `Computable b`. Neither submission discharges both arguments of its row. No whole-row `WAKE_AWS_LEAN`, no Lean run, and no new kernel result. A narrowly scoped implementation of the S32 selector is the only candidate for a future component wake. S31 does not use Hilbert irreducibility (HIT) covertly. Its original geometric argument still spends substantial unproved height and model inputs. S32 avoids the leading-sign error and does not assume a sign oracle.

**Custody.** Both concurrent reviews ran same-family AI, covering S31–32 and S33–34 respectively. They and the Web 5.6 Pro scouts count once. All new proofs, amended versions, negative results and computations in this document are [unchecked] under the *family rules* *(private archive)*. No independent family is credited. The [ledger](../../STRENGTH_LEDGER.md#L5-L41) records Gate C at 1/6 kernel anchors and 1/41 kernel files, 3/41 Tier-1 paper files inclusive. The CONDITIONAL-PREPRINT shelf earns zero. Gate D remains 0/6 and 0/41. No change to these counts or to the register.

### Evidence pins

R numbers below are line numbers in the respective raw response, counted from 1 with LF separators. The inputs are identified by filename and digest so the inbox need not link to raw captures. The batch prompt is `astra63_w21_56pro_batch3_s31_s34_prompts.md`, SHA-256 `c5cd27d164cda8e359619cfb440c006417efde6d4353eca0f97a16ae1781a115`.

| Input | SHA-256 |
|---|---|
| `private-response-archive/w21_s31_56pro_response.md` | `cfca5d838cf0ee09e1c48f98924abf2d216768d439fe42c0574262dbc32fe290` |
| `private-response-archive/w21_s32_56pro_response.md` | `69bcd9873fff7e8dfb95316935ecc19eba84df26924e42f516a79eb115ee5448` |
| `private-response-archive/w21_s33_56pro_response.md` | `9267dd6052778d88023905d334609df662f768ddb36bd1ed4dda07a96d9ee75e` |
| `private-response-archive/w21_s34_56pro_response.md` | `32c6b234fbfe2ec1511eb037b1e55970dca1aadbb2e0eca65b766d8873a7438f` |
| [Row 27 adapter](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2125-L2183) | `38d50fa6b1e74600b8a28358b5cb3d8a95a28d329eb8c53e5662a9eab0051178` |
| [Row 31 adapter](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2234-L2251) | `f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5` |
| [PolynomialValues](../../statements_only/statements_only/PolynomialValues.lean#L19-L56) | `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a` |
| [SkolemPositivity](../../statements_only/statements_only/SkolemPositivity.lean#L67-L109) | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
| [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L75) | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
| [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L49) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| [CP-W1-001](../persistent/astra63_wall1_common_theory/CP-W1-001.md#L1-L49), working copy and `e4a391bfe5bbd64a91bff41a8f7da2cc616b2e6e` | `b88ba8aadd3452d846b46226afc0b65872b176662043befb9c6de1f798b2bfe1` |

The comparison is against the named files directly. The [prior kernel receipt](astra63_w21_lean4341_close_row31_row27.md#L7-L17) reports both whole-type comparisons false and both comparisons true after two arguments. That evidence is reused only for the earlier reductions.

## 1. LOAD-BEARING PROVED

Here PROVED-FULL means a written proof in the stated domain. EXACT-COMPUTED means a reproducible finite check. Neither designation upgrades the lineage count. The claims below are candidates for review.

### S31.1 · Fibre bounds, distinct values and the real strength of the residue test

**PROVED-FULL [theorem | unchecked | class] R5–81.** Over an algebraically closed field let $F,G$ be nonzero coprime bivariate polynomials with bidegrees $(a,b),(c,d)$ in $(X,Y)$. Gauss's lemma gives a nonzero $Y$-resultant. Its Sylvester terms use $d$ coefficients of $F$ and $b$ of $G$, so the degree is at most $ad+bc$. A common zero forces the determinant to vanish, even on a leading-degree drop, by the common evaluation vector. Both specializations cannot vanish identically since that would give a common vertical factor. Hence the affine intersection has at most $\max(b,d)(ad+bc)$ points. When both are independent of $Y$, it is empty. For fibres $F=f-v$, require nonconstancy on **each geometric component** of $G=0$. For crossings remove repeated components first. In characteristic zero, on every irreducible curve of the critical locus of a nonconstant $f$, $df=0$ in its function field forces $f$ constant there by separability. Finiteness of components and isolated points leaves finitely many critical values. A regular affine level is smooth and reduced. For degree $d>0$, $f(x,y)-r=n^e$, $n\ge1$, bounding each monomial gives
\[
 H=\log\max(1,|x|,|y|)\ \ge\ (e\log n-\log(|r|+\|f\|_1))/d .
\]

**PROVED-FULL [implication | unchecked | class] R83–153.** Write $A_S(X)$ for the count of positive integers through $X$ avoiding primes in $S$. Under $A_S(X)\le CX/\sqrt{\log X}$ for real $X\ge2$, an even-valuation integer decomposes uniquely as $s^2b$ with $s$ supported on $S$ and $b$ avoiding $S$. Discard the support constraint only after factoring. Count all $s$ by $\sqrt{X/b}$. Partial summation gives $A_S(X)+\sqrt X\int_1^X A_S(t)t^{-3/2}dt/2$. Below 2 the integral term costs at most $\sqrt X$. Above 2 use
$\int_2^X(t\log t)^{-1/2}dt\le8\sqrt{X/\log X}$.
Indeed up to $\exp(2)$ bound by $2\sqrt X/\sqrt{\log 2}$, then integrate using $(\sqrt{t/\log t})'\ge1/(4\sqrt{t\log t})$. The initial part costs at most four times the minimum of $\sqrt{X/\log X}$ on $X\ge e^2$. Thus $k$ affine families with $u\le A\max(1,|v|)$ give the constant $kA(5C+1)$ for the distinct-level bound. The [adapter](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L1886-L2031) already has the transfer from `CoreSieve`.

**PROVED-FULL [equivalence | unchecked | class] R155–257 plus converse.** For a rational binary polynomial, [`ResidueLevels`](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2033-L2046) is equivalent to an eventual power saving $O(N^{1-\delta})$ for some fixed $\delta>0$ on all finite sets of distinct lattice values of absolute value at most $N$. Summing the bad and good terms gives
\[
 (C+C^2)N^{1-\eta/4}.
\]
A coefficient denominator $D$ clears the image. For $N\ge2$ the initial window has size at most $(2D+1)N$. Beyond $N_0$ use $\sup_{x>1}\sqrt{\log x}\,x^{-\eta/4}=\sqrt{2/(e\eta)}$ to recover the stated Landau constant by taking the maximum with $(2D+1)\sqrt{\log\max(2,N_0)}$. Conversely choose $0<\eta<1$ with $\eta/4\le\delta$, $p=2$, $C$ large and bad set all of $\mathbb Q$. The good fibres are empty. This tests the exact interface. It does not prove the power saving. A counting function of order $N/\log N$ defeats that inference from a logarithmic bound alone.

For $d\ge4$ and $f(z)\ge c\|z\|_\infty^d$ outside radius $R$, $c>0$, the square of radius $\max(1,R,(N/c)^{1/d})$ gives at most $9(\max(1,R)^2+c^{-2/d})N^{2/d}$ points for $N\ge1$. With $\eta=1/2+4/(3d)$, $3\eta/4=3/8+1/d>2/d$. Here $p=2$ and **empty** bad set work. For $X^4+Y^4$ the direct box gives $C=9,\eta=5/6,D=1$.

### S31.2 · Completing the omitted quadratic sieve

**PROVED-FULL [theorem | unchecked | class] R337–386 plus new proof.** Every rational polynomial of degree at most two nonnegative on $\mathbb Z^2$ is `SingleParameter` or has `ParityLevels`. No capture input is required. A negative leading direction would have a rational approximation of the same sign, contradicting nonnegativity on its integral multiples. Rank zero forces a constant, covered by $q(T)=f(0)+T^2$ at zero. In rank one the linear term kills the rational null direction by both signs of translation, so the polynomial is a quadratic in one rational linear form. Scale its lattice image to integer parameters.

In rank two complete the square and clear denominators. Write $v=\ell+rQ(w)$ with $r>0$ rational, $w$ integral on a fixed lattice coset, $Q=aX^2+bXY+cY^2$ integral positive definite, $\Delta=b^2-4ac<0$. For odd $p\nmid2a\Delta$ with $(\Delta/p)=-1$, the identity $4aQ=(2aX+bY)^2-\Delta Y^2$ forces both coordinates divisible by $p$ when $p\mid Q$. Iteration gives even valuation for nonzero values. Set $u=Q(w)$ and $A=\max(1,(1+|\ell|)/r)$. At zero of $Q$ use a second map $u=1$, output $\ell$.

For clarity the only reciprocity input here is the ordinary quadratic reciprocity law with its two supplementary laws. Write $|\Delta|=2^u\prod q^{e_q}$ over odd primes. On units modulo $h=8a|\Delta|$ take
\[
 \chi(n)=(-1)^{(n-1)/2+u(n^2-1)/8}
 \prod_q\left((n/q)(-1)^{(n-1)(q-1)/4}\right)^{e_q},
\]
and zero on nonunits. These sign factors multiply on odd residue classes. Reciprocity gives $\chi(p)=(\Delta/p)$ at good primes and $\chi(-1)=-1$ gives zero period sum. Let $b_0$ indicate integers supported on $\chi(p)=1$. On prime powers the convolution $b_0*b_0$ has values $j+1$ at split $p^j$, zero elsewhere for $j>0$. It is bounded by $1*\chi$, with inert factor $1,0,1,0,\ldots$ and ramified factor one. Consequently
\[
 \sum_{m\le Y}(1*\chi)(m)=\sum_{d\le Y}\sum_{l\le Y/d}\chi(l)\le hY,\qquad
 \left(\sum_{m\le X}b_0(m)/m\right)^2\le h(1+2\log X).
\]
The last bound sums up to $X^2$ by partial summation. Restoring primes dividing $h$ costs at most $P_h=\prod_{p\mid h}(1-1/p)^{-1}$ for the harmonic sum. Let $a_0$ indicate all allowed integers. The elementary bound $\psi(Y)=\sum_{p^j\le Y}\log p\le4Y\log2$ follows by bounding the interval $(n,2n]$ by $\log\binom{2n}n\le2n\log2$ and summing to the next dyadic endpoint. Expand $\log n=\sum_{p^j\mid n}\log p$ and use $a_0(p^jm)\le a_0(m)$. This gives
\[
 \sum_{n\le X}a_0(n)\log n\le 4X(\log2)P_h\sqrt{h(1+2\log X)} .
\]
Split at $\sqrt X$. A valid `CoreSieve` constant is $1+8(\log2)P_h\sqrt{h(2+1/\log2)}$. This pays the analytic debt in (18). It covers polynomial-coordinate pullbacks with the same affine representation, for example $(X-Y^2)^2+Y^2$. It gives no classification of all noncoercive higher degrees.

### S31.3 · From captured power fibres to actual lifts without HIT

**PROVED-FULL [implication | unchecked | class] Replacement for R463–549.** Fix $s<t$, a rational $f$, $r\in\mathbb N$, and coprime $a,b>1$. Suppose for each $e\in\{a,b\}$ **all sufficiently large** integers $T$ have a lattice point in the cone with $f=r+T^e$ lying on a fixed proper algebraic locus defined over $\mathbb Q$ (it may depend on $e$). Then the [exact `TwoCovers`](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L1845-L1857) follows. No uniform bound on the coordinates is assumed.

1. Enclose the locus in the zero set of a nonzero rational polynomial. Work on each irreducible component. A component with $f$ algebraic over $\mathbb Q$ in its function field gives finitely many $T$. Otherwise that field has transcendence degree one and both coordinates are algebraic over $\mathbb Q(f)$. Clear denominators and substitute $r+T^e$ into their nonzero equations. The resulting polynomials in $T$ and one coordinate are nonzero. Coefficient degeneracies cost finitely many parameters.
2. Take squarefree parts over $\mathbb Q(T)$. Beyond all poles and discriminant zeros the finitely many real roots are smooth ordered branches $g(T)$ by the implicit function theorem. Roots cannot switch order there. The elementary polynomial root bound gives $g(T)=O(T^B)$ for some $B$. All derivatives are algebraic by implicit differentiation. A nonzero algebraic branch has finitely many zeros on a sufficiently late tail, by the nonzero constant term of its minimal polynomial after clearing denominators.
3. Choose an integer $k>B$, $k\ge1$. Unless $g$ is polynomial, its $k$th derivative is eventually nonzero of fixed sign and monotone, by applying the same argument to the next derivative. It tends to zero, since a lower bound away from zero would force order at least $T^k$ by repeated integration. For $k+1$ distinct integer arguments with integer values in an interval of fixed integer width $J\ge k$, the divided difference equals $g^{(k)}(\xi)/k!$. It is nonzero, with denominator dividing the Vandermonde product, so has absolute value at least $J^{-k(k+1)/2}$. This fails on the tail. At most $k$ hits per such interval and arbitrarily large $J$ give zero upper density.
4. Discard pairs involving one such branch and pairs with only finitely many hits. Polynomial pairs with infinitely many integer hits have rational coefficients by interpolation, and satisfy the required identity identically. Their integrality is periodic modulo a common coefficient denominator $L_e$ and their cone status eventually constant by [`sector_tail`](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L1617-L1658). The positive-density multiples of $L_e$ cannot all be supplied by the discarded branches. One polynomial pair works eventually on **every** such multiple.
5. Put $L=L_a L_b$. Substitute $T=L^b n$ on the first branch and $T=L^a n$ on the second. The common multiplier is $m=L^{ab}$, giving $r+mn^a$ and $r+mn^b$ separately. The response's equality between these two powers is false. For $L=1,n=2$ the powers $2^7,2^{11}$ differ.

This proves extraction after the first surface capture. It avoids a second log-curve application, normalization lifts, unit counting and any appeal to a thin-set theorem. The premise is a real geometric restriction. For $f=x+y^d$ the points $(r+T^e-y^d,y)$ for all large $T$ and all integer $y$ are Zariski dense by the polynomial change $(x,y)\mapsto(f,y)$.

**Non-vacuity and small $N$.** For $N=2,5,10,20,50,100$ the counts including zero are $3,5,8,13,25,44$ for the sum of two squares and $3,3,3,5,6,9$ for the sum of fourth powers. In the first example $u=1,\ell=-1,r=1$ covers zero. The positive branch uses $u=v$ and excludes 3. For $f=x$ on $y=0$ in the first quadrant, $r=0,m=1$, the exponents 2 and 3 give 101 points each for indices through 100 and respectively 11 and 5 for values through 100. This tests extraction only. The degree and bijection assumptions fail. The branch $\sqrt T$ has infinitely many integer hits of density zero. The two linear branches $T/2,(T+1)/2$ show why selecting an arbitrary infinite branch fails.

### S32.1 · Exact scope of the algorithm

**PROVED-FULL [theorem | unchecked | class] R5–320.** For every `Datum` there is a uniform finite algorithm to recover the merged class form, or to recognize that it has no nonempty presentation. Compare [`dataOf`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L1331-L1342), [`Presented`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L1464-L1476) and the [frozen definitions](../../statements_only/statements_only/SkolemPositivity.lean#L16-L100).

* Reject unequal lengths, $r\ge L$ and, at positive order, zero constant coefficient. At $k=0$ the recurrence forces the zero sequence even though the characteristic polynomial is 1. Use $(\mathrm{false},0)$ on these and every empty merged class. On valid data take the maximum of one and all absolute list entries for $H$. Initial values and the recurrence determine the sequence by strong induction.
* Factor $\chi$ into distinct $\alpha$ with multiplicities $e_\alpha$. The $k$ sequences $n^j\alpha^n$, $0\le j<e_\alpha$, solve the recurrence because $E-\alpha$ lowers the polynomial degree, with $E$ forward shift. To isolate one base apply the product of all other annihilators. It multiplies its leading coefficient by a nonzero product of differences. This proves independence. The first $k$ entries determine any solution, so solving the nonsingular initial system gives unique polynomials $P_\alpha$. Use $D=k!$, $M=(2D)^{D+1}$ and $L=M!$.
* For each distinct $\beta=\alpha^L$ compute $Q_\beta(X)=\sum_{\alpha^L=\beta}\alpha^rP_\alpha(LX+r)$. Delete all zero sums **before** maximizing. A merged degree plus one costs at most the total contributing multiplicities. Subtracting any other complex presentation and applying the same annihilators proves uniqueness up to permutation, including against the empty list. This matches [`unique_form`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L962-L978). Conjugation preserves the list and conjugates the coefficients, since the sequence is real. Thus every sign predicate and the circle identity are invariant under every permitted presentation.

**PROVED-FULL [theorem | unchecked | class] Exact relation lattice and stronger period fact.** Write $\rho$ for the maximum surviving modulus and $\lambda_i=\beta_i/\rho$ on the dominant set. The splitting field of the rational degree-$k$ characteristic polynomial has degree at most $D$. For a torsion element of order $n$ there, $\varphi(n)\le D$ by the cyclotomic degree formula. Since $n/\varphi(n)^2=\prod_{p^e\parallel n}p^{2-e}/(p-1)^2\le2$, we have $2n\le4D^2\le M$. This both kills torsion ratios and proves more. With any contributing root for each surviving base,
\[
 \lambda_i=(\alpha_i/\overline{\alpha_i})^{L/2}.
\]
If $\lambda^v$ is torsion, so is the corresponding product before the $L/2$ power. Its order divides $L/2$, hence $\lambda^v=1$. **The actual relation lattice is saturated.** This does not license saturation for arbitrary algebraic torus input. For $-1$ the relation lattice is $2\mathbb Z$. For $(u,-u^2)$ with $u$ nontorsion the equations are $i+2j=0$ and $j$ even. Neither example is a surviving tuple of this archive period.

The submitted general algorithm is sound as classical computability. The integer kernel of all finite valuations produces unit products. A proposed independent unit tuple of full Dirichlet rank spans the log hyperplane. Enclose its fundamental parallelepiped by rational upper bounds on all conjugate moduli. The inverse embedding matrix of an integral basis bounds the integers to enumerate. Check exact representations, including a generator of the finite roots of unity, for all units in that box. Reduction into the box proves completeness. Dovetail candidates, interval-minor certificates and finite identities so a deficient tuple cannot block termination. The unit theorem gives existence. The final integer kernel includes the torsion congruence as $e\cdot y=t_0z$, with unique auxiliary $z$. Projection therefore preserves a basis. This is a termination argument, unlike waiting for a list of relations to appear complete.

**New finite certificate avoiding ideal factorization and the unit theorem.** For nonzero algebraic numbers $\mu_i$, choose positive integers $D_i$ making $D_i/\mu_i$ integral. Let $A=\prod D_i$ and take any rational $B\ge\prod_i\max(1,\max_\sigma|\sigma(\mu_i^{-1})|)$. A certificate of multiplicative independence is a positive integer $N$ such that **no** $v\in\mathbb Z^r$ with $\|v\|_\infty=N$ makes $A\mu^v$ an algebraic integer with every conjugate of modulus at most $AB$.

Indeed, if $\mu^e=1$ for $e\ne0$, put $m=\|e\|_\infty$, $v_i=\lfloor Ne_i/m\rfloor$ and $mv_i=Ne_i-s_i$, $0\le s_i<m$. A coordinate of absolute value $m$ ensures the required shell. Then
\[
 (A\mu^v)^m=\prod_i D_i^{m-s_i}(D_i/\mu_i)^{s_i}
\]
is integral and has conjugate moduli at most $(AB)^m$. Integrality descends by transitivity, contradicting the certificate. Conversely there are only finitely many such integers of bounded degree, since elementary symmetric functions bound the integral minimal-polynomial coefficients. All products lie in a single finite extension. Independence makes the map $v\mapsto A\mu^v$ injective, so some shell is empty. The test is finite at each $N$.

For the period-killed tuple enumerate unimodular changes of exponent basis, a split index and a shell together. Check that the initial rows give exact relations and the complementary products pass the independence test. The empty complement is independent. The search terminates since a saturated subgroup of $\mathbb Z^q$ is a direct summand by integer normal form. Independence proves the returned initial rows generate the **entire** kernel. This is an alternative proof of the required lattice procedure. It also explains why a bare rank test on discovered equations is inadequate.

### S32.2 · Deciding the exact real quantifiers and returning codes

**PROVED-FULL [theorem | unchecked | class] R324–425, R597–713.** For any exact relation basis $R$, the closure of the nonnegative orbit is
\[
 T_R=\{z\in(S^1)^q:z^v=1\text{ for }v\in R\}.
\]
Indeed the character averages converge by the geometric sum to the indicator of the relation lattice. Haar on $T_R$ has the same coefficients. Integer normal form reduces this assertion to a product of circles and finite cyclic groups, where the annihilator is exactly the given lattice. Density of trigonometric polynomials in the continuous functions gives convergence of averages for all continuous functions. A nonempty relatively open set supports a nonnegative test function of positive integral, hence every tail visits it.

Negative powers become conjugate powers. Put $P(x,z)=\Re\sum Q_i(x)z_i$ on this torus and $F_h=[x^h]P$. Then $D(x,m)=\rho^m P(x,\lambda^m)$. Oscillation is exactly $\exists z\in T_R,\ F_h(z)<0$ by relative openness. Stability is exactly $\exists X\in\mathbb R\ \forall x\ge X\ \forall z\in T_R,\ P(x,z)\ge0$ by continuity **for each fixed real $x$**. The same test with a fixed natural lower cutoff is decidable. Search for its least successful natural only after deciding stability. The Archimedean property gives termination.

Here are explicit finite operations behind the real-closed-field step, so that the proof need not rely on availability of a CAD implementation in the Lean environment.

1. Eliminate an innermost existential real variable from a Boolean combination of polynomial signs. Split into finitely many cases by degrees and vanishing leading coefficients. Record identically zero polynomials separately. For the product $G$ of the nonconstant polynomials, all realized sign patterns occur at real zeros of $G$, at real zeros of $G'$ in bounded complementary intervals by Rolle, or on the two tails by leading signs. Ignore constant test polynomials as root sources. Handle universals by negation.
2. To count patterns at distinct roots of $g=G$ or $G'$, use the trace form on $\mathbb R[t]/(g)$, $(u,v)\mapsto\operatorname{Tr}(m_{uvh})$, for each product $h=\prod f_i^{e_i}$ with $e_i=0,1,2$. Its signature equals $\sum_{g(\alpha)=0,\ \alpha\in\mathbb R}\operatorname{sgn}h(\alpha)$ over distinct roots. Indeed decomposition into real linear and conjugate quadratic local factors kills the nilpotent part in the trace. A real root contributes its sign with a positive multiplicity scalar. At a nonreal pair the real trace of complex multiplication gives zero signature, either zero or opposite signs. Thus repeated roots cause no duplication. The three single-sign columns $(1,s,s^2)$ for $s=-1,0,1$ are independent. Tensoring and solving recovers each count.
3. All matrices use remainder arithmetic and finite sums. Compute inertia by symmetric elimination, combining two coordinates to expose a nonzero diagonal if only an off-diagonal entry is nonzero. Branch on pivot signs. This gives a finite decision tree in signs of rational functions of the remaining parameters. Clear denominators by positive squares on each nonzero branch. Iterate. This proves effective sign elimination with exact endpoints, including equality.
4. Represent algebraic reals by rational polynomials and rational isolating intervals, complex numbers by pairs. Count roots and isolate by the preceding sign tests and rational enumeration. Equivalently isolate the finite complex root set by disjoint rational rectangles until it is covered. Test equality, arithmetic, absolute values and order via their real polynomial graphs. Isolate new algebraic results by searching for a defining polynomial and a unique-root interval. To check integrality in the shell procedure, search for the primitive irreducible polynomial of the element. Irreducibility of an integer primitive polynomial of degree $d$ is decidable by interpolating possible factors from integer divisors at $d+1$ distinct integer inputs with nonzero value, then testing actual division. A positive leading coefficient of one is the integrality test. Cauchy bounds supply $B$, and the leading coefficient for an inverse clears its integrality denominator.

Finite lists, paired integers and rationals, polynomial and matrix arrays, finite syntax trees and bounded loops have effective natural codes. Division checks precede inversions. The finite sign procedures use recursion on decreasing variable count or matrix size. Each indicated unbounded search is least-witness search over a decidable finite-code predicate with the existence proof just given. Pairing, composition, primitive recursion and partial-recursive minimization with totality give a total computable map on the archive list/product encoding. Bad internal codes can be skipped by decidable validation. No angle, height oracle, arbitrary complex input or infinite stream is required as program output. This gives a mathematical proof of `Computable`. The formal derivations for these algorithms are still work.

### S32.3 · The final branch and the AI6 test

**PROVED-FULL [theorem | unchecked | class] R429–683.** For a nonempty canonical form return true with cutoff zero on failure of `FixedTop` or on oscillation. On stability return false and the cutoff above. After both failures return false with zero if $(h,j)\ne(1,6)$, precisely the first false disjunct of [`PhaseTests`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2238-L2251). There is no decision of tameness in this step.

In the remaining case let $p$ count linear dominant polynomials and $q_0$ constants. Then $2p+q_0=6$. The positive fixed top supplies one real base $\rho$, no $-\rho$ survives, and conjugates pair, so $p=1$ or 3. A lone linear term has positive slope and bounded lower terms, hence stability. Thus the three terms have normalized sum
\[
 x(a+2\Re(q l^m))+c+2\Re(d l^m),\qquad a>0,\quad l=\beta/\rho
\]
with $l$ nontorsion. Density, nonoscillation and instability force $a=2|q|$. Set $A=a$, $z=-2\bar q/A$, $g=dz$, $C=-2\Re g$, $B_0=-2\Im g$, $E=c-C$. Then $qz=-A/2$. Conjugate both $l,z$ if $B_0>0$, and set $B=|B_0|$. With $l=e^{2\pi i\xi}$, $z=e^{2\pi i\tau}$, irrationality of $\xi$ follows from nontorsion. The sum is exactly
\[
 (Ax+C)(1-\cos\theta)-B\sin\theta+E,\qquad \theta=2\pi(m\xi-\tau).
\]
For $E>0$, choose $T=AN+C\ge0$ with $B^2\le2ET$. The global minimum for $x\ge N$ is bounded below by $Ax+C+E-\sqrt{(Ax+C)^2+B^2}\ge0$. Also $E=B=0$ gives stability. The remaining split is true for $E<0$ or $E=0,\ B\ge7A$, false for $E=0,\ 0<B<7A$ with cutoff zero and $j=6$. These supply exactly the existential true evidence and universal false evidence, using uniqueness to transport the latter. The algorithm never assumes a sign threshold.

**Non-vacuity and small $N$, R756–981.** With $\alpha=3+4i$ the ascending recurrence list of $(X-5)^2(X^2-6X+25)^2$ is $(-15625,13750,-5775,1460,-231,22)$. For $u_n^\pm=n(5^n-\Re\alpha^n)\pm5^n$ the two initial lists are
\[
 w^-=(-1,-3,39,601,3983,13685),\qquad
 w^+=(1,7,89,851,5233,19935).
\]
The trace of $\alpha/5$ is $6/5$, excluding torsion. At $r=0$, $L=(1440^{721})!$, each of the three polynomials has degree one, with $Q_0=LX\pm1$ and $Q_\pm=-LX/2$. The normalized sums are $Lx(1-\cos(2\pi m\xi))\pm1$. Equal leading phases give opposite outputs. At $m=0$ a critical representation would force $z=1$ by zero slope and thus zero constant, impossible. For irrational $\xi$, convergent denominators $q>2\pi^2 L$ give $Lq(1-\cos(2\pi q\xi))-1<2\pi^2L/q-1<0$ cofinally. The plus case has cutoff zero. The [AI6 warning](../wave-20/ACTIVE_ERRATA.md#L196) is obeyed.

For $v_n=n(5^n-\Re\alpha^n)-cL\Im\alpha^n$ the list is $(0,2,64,726,4608,16810)-cL(0,4,24,44,-336,-3116)$. The choices $c=1,7$ give $B/A=1,7$ and $E=0$, critical false versus true. At equality a competing critical representation must have $z=1$ from $m=0$, and uniqueness of the three frequencies forces the same $A,|B|$. A real or torsion candidate frequency cannot reproduce the pair of distinct nontorsion phases. The verifier works coefficientwise in $cL$, without materializing $L$.

Defaults cover $([1],[],0)$ and $([0],[2],0)$. At $k=1$, $r=23$ is valid and $24$ excluded. For $1+(-1)^n$ with lists $([1,0],[2,0])$, the odd class is empty. For $2^n+(-2)^n-1$ with $([-4,4,1],[1,-1,7])$ the odd class is $-1$ after cancellation. For $n-1$ with $([-1,2],[-1,0])$, the least cutoff at $r=0$ is 1. On $u=(3+4i)/5,v=(5+12i)/13$, $A=65,B=1$ give an empty shell at $N=2$ in the Gaussian integer test. The dependent pair $(u,u^2)$ has no empty shell.

### S33.1 · The exact minimum for every positive primitive pair

**PROVED-FULL [theorem | unchecked | class] R7–264 corrected and strengthened, resolving R604–617.** Fix coprime $a,b\in\mathbb Z_{>0}$, $c=a+b$, $z=(a^2,ab,bc)$, $Q=XZ-XY-Y^2$. For every nonzero homogeneous integral $P$ of degree $e$ through $z$ with $P\notin(Q)$ let $W(P)=2^e\|P\|_1$. Cost is $\log W$ in natural units. Then
\[
 \boxed{\min W=2c,\qquad \min_{e\ge2}W=4c,\qquad
       \text{second distinct } W=2(c+\min(a,b)).}
\]
The only minimizers are $\pm(bX-aY)$. The higher-degree minimum is attained by $X(bX-aY)$. This quantifies the obstruction for arbitrary point-dependent integral sections, including combinations obtained from congruences.

**Restriction.** Let $\Phi(P)=P(A^2,AB,B(A+B))$. Its integral kernel is $(Q)$, since in the coordinates $W'=Z-Y$, reducing $XW'=Y^2$ leaves one distinct monomial for each binary exponent from 0 to $2e$. This also proves the identity across degrees. The correct substitution at R58 is
\[
 \Phi(X^iY^jZ^k)=A^{2i+j}B^{j+k}(A+B)^k .
\]
The printed extra $A^k$ fails on $Z$ at $(A,B)=(0,1)$. Let $m<n$ be the extreme exponents of $A$ in the nonzero restriction, with coefficients $f_m,f_n$. Divide its zero at $(a,b)$ by $a^mb^{2e-n}$ and reduce modulo $a,b$ respectively. This gives $a\mid f_m$, $b\mid f_n$. Thus $\|\Phi(P)\|_1\ge c$. Equality leaves just the two terms, of sizes $a,b$ and opposite signs. Then $a^{n-m-1}=b^{n-m-1}$, forcing adjacency except at $(1,1)$, where $A^2-B^2$ is a boundary example.

**Linear case.** Reducing $\alpha a^2+\beta ab+\gamma bc=0$ modulo $b,a$ gives all and only the integral vectors
\[
 (b\ell,-a\ell-ck,ak),\qquad (\ell,k)\in\mathbb Z^2 .
\]
Their restrictions factor as $(bA-aB)(\ell A-kB)$. In particular $\beta+a\ell=-ck$ keeps the full $c$-adic quotient. If $k=0$ the norm is $c|\ell|$. If $\ell=0$ it is $(a+c)|k|$. If both are nonzero the outside entries already cost $c$, with extra at least $\min(a,b)$ when either magnitude exceeds one. For two unit parameters the middle costs at least $b$. The two competitors $(0,1),(1,-1)$ attain $c+a,c+b$. The minimum sup norm is $\max(a,b)$ by the same split and is attained on the primitive first line. Clearing to primitive coefficients therefore gives minimum rational projective height $\log\max(a,b)$. For primitive linear sections the cost exceeds height by between $\log2$ and $\log6$.

**Higher degrees, first case.** Suppose $e\ge2$ and $[Z^e]P=0$. On restrictions at $B=1$ use
\[
 \Lambda(H)=\operatorname{sgn}(f_m)[A^m]H+\operatorname{sgn}(f_n)[A^n]H.
\]
Then $\Lambda(\Phi(P)(A,1))\ge c$. Its absolute value on $A^j$ or $A^j(1+A)$ is at most one. The only possible double hit is on adjacent endpoints, which have opposite signs because $(a,b)$ is positive and $\Phi(P)(a,b)=0$. For a monomial with $1\le k\le e-1$ expand just $k-1$ of the $(1+A)$ factors. Its contribution per unit coefficient has magnitude at most $2^{k-1}\le2^{e-2}$. The $k=0$ case costs one. Summation proves $2^{e-2}\|P\|_1\ge c$.

**Higher degrees, pure term present.** Write $\zeta=[Z^e]P\ne0$. Reduction modulo $a$ gives $a\mid\zeta$. When $a\le b$, each other monomial evaluated at $z$ has size at most $ab(bc)^{e-1}$. Cancelling the pure term forces the other coefficient mass at least $|\zeta|c/a\ge c$. When $a>b$ and $e\ge3$, $2^{e-2}|\zeta|\ge2a>c$. For $a>b,e=2$, a nonzero $X^2$ coefficient is divisible by $b$, already sufficient. If absent, each other monomial is bounded by $a^2bc$, so the other mass is at least $|\zeta|bc/a^2\ge bc/a>b$. This completes all cases. Multiplication by four gives the claimed bound, and $2(c+\min(a,b))<4c$ orders the costs.

**Independent shorter check on the global optimum.** In the [S30 coordinates](astra63_w21_s25_s30_6x56pro_hostile_triage.md#L285-L304) put $G(T)=P(T^2,T(1-T),1-T)$. Homogeneity makes $G$ nonzero. Its rational root $a/c$ forces $c$ to divide its **actual** leading coefficient. Every monomial becomes $T^{2i+j}(1-T)^{j+k}$, so each coefficient has modulus $\le\binom e{\lfloor e/2\rfloor}\|P\|_1\le2^{e-1}\|P\|_1$ for $e\ge1$. The last inequality follows by Pascal induction. This gives $W\ge2c$ independently, with a degree-sensitive bound for large $e$.

### S33.2 · Local prices, covers and the exact entrance

**PROVED-FULL [equivalence | unchecked | class] R268–403.** Strip $F=\Phi(P)=A^uB^v(A+B)^wG$ maximally over $\mathbb Z$ by Gauss's lemma. Write $\nu_p(0)=\infty$. For every prime and every integer $s\ge1$,
\[
 p^s\mid F(a,b)\ \Longleftrightarrow\
 \nu_p(G(a,b))\ge\max(0,s-u\nu_p(a)-v\nu_p(b)-w\nu_p(c)).
\]
The same factor $a^ub^vc^w$ multiplies the absolute size. For any positive integer $D$, $a^ub^vc^w D\mid F(a,b)$ reduces to $D\mid G(a,b)$. Forcing a zero by size needs strict $D>|G(a,b)|$. At an actual zero the residual has infinite valuation. If $H=(A+B)^wG$ has degree $d$, division once expresses each new coefficient as an alternating partial sum, whence $\|G\|_1\le d(d-1)\cdots(d-w+1)\|H\|_1$ and $\|H\|_1\le2^w\|G\|_1$.

For $p^\alpha\parallel a$ evaluate $G(T,1)$ at $T=a/b$ modulo $p^s$ after removing the unit $b^{\deg G}$. Keep exactly the terms of index $i<\lceil s/\alpha\rceil$ with zeros past the degree. Exchange coordinates for $p\mid b$. For $p^\gamma\parallel c$ use $h(T)=G(1,T)$ and $\delta=c/a$. The unit-normalized value modulo $p^s$ is
$\sum_{j<\lceil s/\gamma\rceil}h^{[j]}(-1)\delta^j$, with $h^{[j]}(-1)$ the coefficient of $U^j$ in $h(-1+U)$. All omitted terms vanish modulo $p^s$. At $(5,27)$ the form $29A-3B$ gives $64$, with $h(-1)=32$ and $h(-1+32/5)=64/5$. At $(3,125)$ the residual $A+B$ has valuation seven at two, so its constant term about $-1$ alone fails already modulo $2^8$.

**PROVED-FULL [implication | unchecked | class] R409–439, limited to coefficient fields.** For $[K:\mathbb Q]=d$, clear coefficients by nonzero $q\in\mathcal O_K$. If $P(z)=0$ and $\Phi(P)\ne0$, then $J=\prod_\sigma\sigma(qP)$ is integral by Galois invariance and integrality. Its restriction is a product of nonzero conjugates. Thus
\[
 2c\le 2^{de}\|J\|_1\le 2^{de}\prod_\sigma\|\sigma(qP)\|_1,
\]
with lower bound $4c$ if $de\ge2$. This is a bound on the stated descent, without any assertion of an arbitrary geometric cover having those coefficients.

**PROVED-FULL [implication | unchecked | class] R522–602.** In [Row 18](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L73) take $K=\mathbb Q,(r,R,d,n)=(3,4,1,0)$. Write $M=\max z$, $R_0=\operatorname{rad}(abc)$ and $C=2^{2^{567}}$, since $128^{79}2^7 2^7=2^{567}$. The forms $X,Y,Z,X+Y+Z$ have all three-row minors of absolute value one and height zero. The point is primitive. Omit a unit at each prime of $abc$. The finite product is $1/(a^3b^2c^3)$, the infinite one $a^3b^2c/M^3$. Thus $1/(M^3c^2)\le M^{-4}$. The strict entrance $\log M>C(1+\log R_0)$ forces $\log\max(a,b)\ge(\log M-\log2)/2>1024$. This contradicts the **conclusion** of the printed assertion on this slice. Hence the assertion on this family is equivalent to absence of the strict entrance. The lower bound alone supplies no such absence. If one assumes the assertion, $c^2/4\le M$ yields $c\le2\exp(C/2)R_0^{C/2}$. Its exponent fails the [Row 02 requirement](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40) for arbitrarily large radical.

**Non-vacuity and small $N$ (R443–520).** The column of margins uses $\exp(2)<8$, from the exponential series bounded by $\exp(1)<11/4$. A positive margin suffices for the strict entrance with $C$ replaced by 2. The last pair fails even this weakened entrance since $\exp(2)>7$. All numbers in the cost columns are before taking natural logs.

| $a,b,c$ by prime powers | $M$ | $R_0$ | $M-8R_0^2$ | best and next $W$ | minimum height |
|---|---:|---:|---:|---:|---:|
| $3,5^3,2^7$ | 16000 | 30 | 8800 | 256, 262 | $\log125$ |
| $1,2\cdot3^7,5^4\cdot7$ | 19136250 | 210 | 18783450 | 8750, 8752 | $\log4374$ |
| $2,109\cdot3^{10},23^5$ | 41426498340963 | 15042 | 41424688246851 | 12872686, 12872690 | $\log6436341$ |
| $5,3^3,2^5$ | 864 | 30 | −6336 | 64, 74 | $\log27$ |

In all four cases $bX-aY$ wins and $aZ-cY$ is next. The negative control $Q$ has $W=12$ and zero restriction. Multiples are excluded. For fixed degree $e$ a fixed nonzero restriction has at most $2e$ projective roots. This says nothing about the existence of a section chosen after seeing a single pair.

### S34.1 · Quotient, intrinsic marks and actual map costs

**PROVED-FULL [theorem | unchecked | class] R7–340.** Work with multiaffine monomials, $m=2r+p$ variables, $r\ge2$ ordered pairs $u_i,v_i$ and $p$ active variables. The submitted case is $(p,r)=(2,30)$. The cubic test below is a separate amendment. On a padding pair take the functional with values $(0,1,-1,0)$ on $(1,u,v,uv)$. It is invariant under simultaneous unit shift since $u+v+1$ is killed. Use its tensor product $\lambda_M$ over the given pairs and $\lambda_{M'}$ over $(u_1,u_2),(v_1,v_2)$ followed by the unchanged pairs. On active degree $i$, $\sigma$ sends every monomial to $A^iB^{p-i}$. Put $U h(A,B)=h(A+B,B)$, $N=U-I$ and
\[
 q=\lambda_M\otimes\sigma+\lambda_{M'}\otimes N\sigma.
\]
Then $qT=Uq$ on the **entire** source by invariance, $\sigma T_{\rm act}=U\sigma$ and commutation. At $p=2$ in order $B^2,AB,A^2$ the induced columns are $(1,0,0),(1,1,0),(1,2,1)$.

Let $P_0=\prod u_i$, $P'=u_1v_1\prod_{j\ge3}u_j$. The two functional pairs are $(1,0)$ and $(0,1)$. Thus $q$ has tensor rank two across the specified split, since $\sigma$ and $N\sigma$ are independent. It kills the source constant and preserves no ordinary full diagonal evaluation, which sends 1 to 1. The section $s(A^i B^{p-i})=P_0y_1\cdots y_i$ has $qs=I$. Replacing each nonpivot monomial $e$ by $e-s(qe)$ gives a determinant-one integral shear $C$ in pivot-first order. This proves saturation and gives a lattice projection. A nonzero image needs exactly $r$ padding variables in the monomial. Active degree $i$ maps to degree at most $i$ in $A$, attained by the pivots. The degree filtration therefore has one free rank jump at each of $r,\ldots,r+p$. Equal weights and uniform rank increments give
\[
 \mathbb EX=1/2,\qquad {\rm RMS}^2=\frac{p(p+2)}{12m^2}.
\]
For the binary case this is $1/5766<1/5476$ at $m=62$ and $1/5400$ at $m=60$, which misses. Sampling the original full cube at $m=62$ instead gives $1/248$.

**Exact prices.** Use induced coefficient $\ell^1$ at infinity, sup at finite primes and add positive log prices in bits. A column of $q$ has absolute sum at most $2^p$ by separation of the top and lower terms. Equality is attained by $u_1v_2\prod_{j\ge3}u_j$ times the active top, with pair $(-1,-1)$. Thus $\|C^{\pm1}\|_1=1+2^p$, $\|U\|_1=2^p$ and $\|s\|_1=1$. Finite norms of these integral maps are one. Division by $p$ on the exact numerator costs $\log_2 p$ at $p$. The price is for maps, without implying efficient dense enumeration of $2^m$ labels.

For $p=2$ take $F=P_0y_1y_2+P'y_1,\ G_0=P_0$. Then $h=qF=A^2+B^2$, $qG_0=B^2$ and
\[
 N h-qG_0=2AB .
\]
Two complete implementations clarify what is paid.

* On direct sums with $\ell^1$ generate $(F,G_0)$, apply $q\oplus q$, duplicate $h$, shift one copy by the full $U$, subtract the other and $qG_0$, halve, and lift by $s$ if desired. The norm factors are $3,4,2,4,1,2,1$, product $192<2^8$. This includes copying.
* With both full basis conversions, generate $F$, apply $C^{-1}$ and project, apply the full $U$, project onto the $AB$ term, halve and embed the output by pivots and $C$. For this prescribed input the projected coefficient **is** the above difference, since $Uh=A^2+2AB+2B^2$. The product is $2\cdot5\cdot4\cdot2\cdot5=400<2^9$. The projection identity is restricted to this witness. The $U$ stage still acts on all three quotient coordinates.

A padding value formula uses differences of the two evaluations $(1,0),(0,1)$ on each pair. Into the maximum norm of all active coefficient packets, specialization costs at most one. Their signed contraction back to coefficient $\ell^1$ costs at most $2^{30}(1+\|N\|_1)=2^{32}$. The count of signed terms alone is incomplete. Even replacing the factor 4 of the direct implementation by this bound and allowing three independent $125^2$ evaluations gives $48\cdot2^{32}\cdot125^6<2^{80}$. The coefficient implementation with one charged evaluation costs at most $400\cdot125^2<2^{23}$. For $k=2^{83}$ the sufficient comparison $2^{249}+1<2^{966}$ proves $3^{2^{k^3}}<\operatorname{tower}(3,966)$. This checks the witness budget only.

### S34.2 · What reaches the decoder

**PROVED-FULL [theorem | unchecked | class] R342–506, R653–717 with corrections.** The decoder is $\mathcal D_{a,b}=\operatorname{ev}_{a,b}q$. For $G_0,F,TF$ its outputs are $b^2,a^2+b^2,c^2+b^2$. Their signed difference divided by two gives $ab$, with the opposite sign to $(a^2+b^2-c^2)/2$ and the same residue modulo two. It detects just the carry out of bit zero by $a_0b_0$. Removing $B^2$ preserves the $2AB$ term with a changed readout such as $h(a,b)-h(0,b)$. Killing both lower layers makes $U$ the identity. The raw signal is nonzero in the positive integer domain. The residue vanishes on $(2,3)$.

**The second matching is dispensable for the submitted statistic.** Its sole contribution to $qF$ is $B^2$, in $\ker N$. Deleting $P'y_1$, or using only $\lambda_M\otimes\sigma$, gives exactly the same result. More generally, let $L=P_0\lambda_{M'}$ on the padding lattice. Then $L^2=0$ and
\[
 q=(\lambda_M\otimes\sigma)(I+L\otimes(T_{\rm act}-I)).
\]
The shear has integral inverse with minus sign, preserves the degree filtration and each direction has norm at most $2^p$. It need not commute with the shift. Tensor rank in the fixed coordinates is genuine, but it cannot prove an arithmetic need for the second matching. The section also realizes the whole active quotient on the first matching.

**PROVED-FULL [theorem | unchecked | class] New two-prime test.** For $(p,r)=(2,30),(3,40)$ take $F_*=P_0y_1\cdots y_p+P'y_1y_2$. Then
\[
 h_*=qF_*=A^p+2AB^{p-1}+B^p,\quad
 \frac{Nh_*-3B^p}{p}=\frac{(A+B)^p-A^p-B^p}{p}
 =\begin{cases}AB&p=2,\\ AB(A+B)&p=3.\end{cases}
\]
For the **fixed** subtraction, deleting the second term changes the numerator by $-2B^p$. Its effect is visible modulo $p^2$ exactly when $p\nmid b$ for these two primes, including $(3,125)$ for both. At $(5,27)$ the ternary erasure is invisible modulo 9. This repairs sensitivity of this particular circuit only. Readjusting the subtraction to $B^p$ again permits a single matching.

The cubic columns in ascending $A$-degree are $(1,0,0,0),(1,1,0,0),(1,2,1,0),(1,3,3,1)$. At $m=83$ the squared RMS is $5/27556<1/5476$, while $m=81$ fails. A complete direct-sum implementation after $C^{-1}$ duplicates $h_*$, applies $U$ and $I+3J$ in parallel with $J(h)=[A^p]h\,B^p$, subtracts, divides and returns by pivots and $C$. Norm factors including input formation and both shears give
\[
 2(1+2^p)^2\cdot2\max(2^p,4)\cdot p =
 \begin{cases}800&p=2,\\7776&p=3.\end{cases}
\]
Even multiplying by $125^p$ costs fewer than 24 and 34 bits respectively. For $p=3$ the output is simply $abc$, giving $48000,4320,2$ at $(3,125),(5,27),(1,1)$. The last two residues modulo three are zero and two. This retains all multiplicities, with no estimate for their removal. In [CP-W1-002](../persistent/astra63_wall1_common_theory/CP-W1-002.md#L5-L18) the related division is by $abc$ and gives $G_3=3$. The normalizations answer different questions.

### S34.3 · S15, CP-W1-001 and a separate rank bound

**PROVED-FULL [obstruction | unchecked | class].** The [S15 constraint](../wave-20/ACTIVE_ERRATA.md#L198) is $P\,\mathbb E[(X-1/2)^2]\ge(\mathbb EX)^2/4$ for the specified degree-filtered product endpoints and retained down-set. At $n=73$ the RMS requirement gives $P\ge72^2/16=324$. Fitting the printed tower with $2^P\le k$ requires $P\le\log_2 k<322$ by two binary logs, so the whole interval $[322,324)$ fails too. The S34 quotient changes both the retained object and the mark distribution. It is outside the S15 theorem.

[CP-W1-001 at the pinned revision](../persistent/astra63_wall1_common_theory/CP-W1-001.md#L8-L48) keeps the whole lattice in the integral basis $b_S=\prod_j(X_{i_j}+\lfloor |S|/2\rfloor-j+1)$. For $D$ deleting one index, the opposite shifts are $I+D+\mathbf1_{2\mid |S|}D^2$ and $I-D+\mathbf1_{2\nmid |S|}D^2$ columnwise. The largest absolute sum is $1+m^2$. With $m=1369$, full-cube variance $1/(4m)$ passes and the two shifts cost below 42 bits. Monomial endpoints would cost at least $m$ by the translated top column. S34 discards that column and the constant. No full monomial conversion is obtained.

On the quadratic quotient $N^2A^2=2B^2,N^3=0$. Equivariance intertwines the **integral** divided operator $W_p=(T^p-I-(T-I)^p)/p$ with its counterpart for $U$ by its binomial polynomial. Here $W_2(U)=N$, $W_2(U)A^2=B^2+2AB$, and for odd $p$, $W_p(U)A^2=pB^2+2AB$. Subtracting the primitive $B^2$ in S34 leaves content two. Neither primitive columns on the full lattice nor support control pass automatically to this quotient. The [two-family receipt](../wave-20/ACTIVE_ERRATA.md#L206) is read with the distinction in CP §4 between the zero **raw numerator** in characteristic $p$ and reduction of a previously divided operator.

**New diagonal obstruction.** Let a translation-equivariant rational quotient of the full $m$-cube have rank $s$, equal weights and marks sampled by rank increments. If ordinary diagonal evaluation at even one rational $t$ factors, then evaluations at $t+j$, $0\le j\le m$, also factor. Their Vandermonde matrix is invertible, so the entire diagonal polynomial factors. The image of the filtration up to degree $i$ surjects onto polynomials through $i$ and the preceding filtration has zero $i$th coefficient. Thus every degree must have at least one jump. In particular
\[
 s\ge m+1,\qquad s\,{\rm RMS}^2\ge\sum_{i=0}^m(i/m-1/2)^2
 =\frac{(m+1)(m+2)}{12m}.
\]
At $m=62$ the tolerance forces $s\ge29677$. The diagonal-polynomial quotient itself has one jump at every degree, giving equality in the sum. The proof requires distinct translates, available in characteristic zero or characteristic $>m$. It gives a necessary condition only. The numerical homogeneous evaluation on $H_2$ has norm $\max(a,b)^2$. The composite decoder on the source has **at least** that norm on the two pivots. At $(1,2^{161})$ a general evaluation already costs at least 322 bits. This obstruction concerns exact coefficient-to-value evaluation, not every conceivable modular decoder.

**Non-vacuity at $m=2$, R508–643.** Columns are written in the order $1,x_1,x_2,x_1x_2$ before restriction. Prices below concern the shift only.

| Object | Column matrix or columns | RMS squared | Bits | Diagonal test |
|---|---|---:|---:|---|
| Full square | $(1,0,0,0),(1,1,0,0),(1,0,1,0),(1,1,1,1)$ | $1/8$ | 2 | ordinary evaluation |
| Delete top as a subspace | $(1,0,0),(1,1,0),(1,0,1)$ | $1/12$ | 1 | ordinary restriction |
| Associated middle of that subspace | $I_2$ | 0 | 0 | linear part only |
| Kill $1,x_1-x_2$ | $(1,0),(2,1)$ | $1/8$ | $\log_2 3$ | first difference $1,2t+1$ |
| Kill $1,x_1+x_2$ | $I_2$ | $1/8$ | 0 | second difference $0,2$ |

The middle span alone is unstable and killing the bottom and top together is not an equivariant projection. In the last row $[x_1-x_2]=2[x_1]$, an index-two replacement with a real bit and a dyadic inverse bit. A genuinely central identity quotient is the single oriented pair functional. Three padding pairs plus two active variables give eight variables, correcting R679. The verifier uses two pairs for the six-variable binary core.

### Mandatory rival examples across the claims

**PROVED-FULL [counterexample | unchecked | class].** The following separates identities which survive changes of field from claims requiring arithmetic over the integers. The Row 27 and 31 algorithms make no inference about radicals.

| Claim group | $a=t^{q}, b=1, c=(t+1)^q$, $q=p^k,\ k\ge1$, over $\mathbb F_p(t)$ | $5+27=32$ over $\mathbb Z$ |
|---|---|---|
| S31 fibre, count, capture and extraction | Coprime elimination survives. $d(t^p)=0$ invalidates the separability argument. Positive integral counting, ordered real branches, integer Vandermonde denominators and number-field heights are outside this setting. | A positive primitive pair is a permissible lattice input. Its squared and fourth-power values are $754$ and $532066$, both outside the 100 window. No radical premise enters the bounds. |
| S32 phases and certificates | Factorization identities alone are insufficient. The complex absolute value, ordered real sign tests, characteristic-zero shift independence and bounded algebraic-integer enumeration are essential. In characteristic $p$ the polynomial $X^p-X$ vanishes on every integer index. | The triple supplies no phase oracle. As a concrete input $a=[5],w=[27],r=0$ gives a single positive base $5^{24}$, constant 27 and cutoff zero. With $r=32$ the datum is malformed. |
| S33 conic and prices | The point $(t^{2q},t^q,t^q+1)$ has height $2q$ in degree units, radical degree 2, and product exponent $-8q$ with the same frames. The endpoint divisibility gives $t^q\mid f_m$. Any nonzero linear relation has coefficient degree at least $q$ by reduction modulo $t^q$ on $\gamma$ and then $\beta=-\alpha t^q$ if $\gamma=0$. $X-t^qY$ attains it. Hasse truncation and the kernel survive. Positive real coefficient mass, number-field models and the asserted entrance do not transfer. | $z=(25,135,864)$, $R_0=30$, $\min h=\log27$, $27X-5Y$ and $5Z-32Y$ give $\log64,\log74$. The weak entrance already fails. The residual $29A-3B$ has exact 2-order six. No substitute radical is needed. |
| S34 quotient and CP | The split injection, filtration ranks and shift equations reduce integrally. The three binary values are $1,t^{2q}+1,t^{2q}+2t^q+2$. The raw defect $2t^q$ vanishes only for $p=2$. For matching prime exponent the Frobenius numerator is zero and division inside the field is impossible. The pre-divided binary and cubic polynomials reduce to $t^q$ and $t^q(t^q+1)$ even in characteristics two and three respectively. The primitive first drop of CP also survives pre-division. The rank proof loses distinct translates for $p\le m$. The real price model supplies no function-field bound. | The three values are $729,754,1753$. Raw $270$, half $135$, first carry one, five carry-outs. The cubic output $4320$ is zero mod three. $\binom{32}5=201376=2^5\cdot7\cdot29\cdot31$ misses both 3 and 5. The radical of $135$ is 15. The raw $270$ happens to have radical 30. |

The binary control $(3,125,128)$ gives $15625,15634,32009$, raw $750$, half $375$ and carry vector $(0,1,1,1,1,1,1,1,0)$ including the initial and final zero. At $(5,27,32)$ it is $(0,1,1,1,1,1,0)$. More decisively $(1,135,136)$ gives the **same** $270$ and $135$ as $(5,27,32)$ but radical $510$ and only three carry-outs. Thus even the exact scalar defect cannot recover the radical or the carry vector. This does not claim indistinguishability of the entire packet of three evaluations.

### Exact replay and mutation outcomes

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standalone verifier](../checks/astra63_w21_s31_s34_4x56pro_check.py) ran on the designated AWS worker with Python 3.12.3, using integers and rational arithmetic. From the repository root run `python3 -B attacks/checks/astra63_w21_s31_s34_4x56pro_check.py --verbose` for every rejected variation. A positive check is a named comparison, sometimes of a whole tuple. A mutation is a specified incorrect change tested against a witness, counted by case, including distinct parameter values. These are mathematical negative controls, with no source file mutation. Any failed positive check or surviving mutation raises an exception even under optimization.

| Suite | Checks passed | Killed / attempted | Examples rejected |
|---|---:|---:|---|
| S31 | 1,586 | 20 / 20 | ground-field irreducibility alone, unsupported uniqueness, wrong denominator, lost discard, common-power identity |
| S32 | 935 | 30 / 30 | leading-only decision, lost merge, coupled parity, false shell, omitted equality, pointwise sign, arc-to-index inference |
| S33 | 8,855 | 22 / 22 | extra $A^k$, missing prime powers, sign-blind endpoint, pure $Z^2$ cap, truncated jets, free norm descent |
| S34 | 1,840 | 57 / 57 | lost term, false descent, insufficient padding, CP parity, free evaluation, division after reduction, support substitution |
| **Total** | **13,216** | **129 / 129** | **0 survivors** |

For S33 the program compares all monomial columns through degree 20, the signed-functional bound on non-pure columns in degrees 2–9, and all $5^6$ quadratic coefficient vectors per chosen small pair, testing nonzero restrictions through the point. For S34 it enumerates the entire two-matching core on four padding variables with two or three active variables. The other identical pair factors are checked on every local monomial and used by tensor factorization. It checks CP expansions on all subsets of seven variables in both directions. It does not enumerate $2^{62}$ inputs, compute $L$ at order six, implement a general sign eliminator, run Lean, or prove the infinite estimates by sampling.

During development an incomplete submask iterator failed the shift test. It was corrected and given an exhaustive submask oracle. A cubic deletion test then failed at $b=27$ because its modular sensitivity premise was false. The integer disagreement and exact modular exception are both retained. Only the final verifier digest and its results count.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**S31 [implication | unchecked | class] R388–461 and R551–580.** The [frozen Row 27](../../statements_only/statements_only/PolynomialValues.lean#L19-L56) asks for `FewIfBelow`, degree two on every real arc, and degree two with rational slope for the natural wedge. The [adapter](../lean_direct/DirectArrow_Tier1_PolynomialValues_Row27_v2.lean#L2154-L2183) still needs both implications from `Capture`. For a regular $r$ and squarefree leading form of degree $d\ge3$, smoothness on the affine chart and simple roots at infinity give the classical transverse divisor $D=C_r+H_\infty$. If its stated height and count models are supplied then $K+D\sim(d-2)H$, $\varepsilon=(d-2)/2$, count $\le\log n+O(1)$ outside fixed bad primes, and the ground discriminant is fixed. The excess is at least
\[
 \left((d-2)e/(2d)-1\right)\log n-O(1),
\]
at least $(1/6)\log n-O(1)$ and $(5/6)\log n-O(1)$ for $e=7,11$ respectively. At $d=3,e=6$ the coefficient is zero. Arc surjectivity supplies the points. The order of quantifiers permits one $Z$ for the two dyadic families, and S31.3 would complete the lifts.

The missing specialization is substantial. *The pinned interface* *(pinned Tier-1 external import)* requires the stalk and crossing data, canonical and divisor lines, and identification of the epsilon-chosen log bundle. It also needs `Big`, a *counting model and actual Weil representatives* *(pinned Tier-1 external import)* with the field and reduction bounds. A repeated top factor may destroy transversality. No discrepancy bound for a resolution is supplied. In `PencilArithmetic` outside the covered classes one still needs a uniform parity family with its base sieve or the power saving including **every discarded level**. Fixed-curve fibre counts cannot bound the number of levels without positive excess. The negative specializations do not refute the full hypotheses of `CoverArithmetic`.

**S32 [implication | unchecked | class] R717–752 and R983–1013.** The frozen [ten conjuncts](../../statements_only/statements_only/SkolemPositivity.lean#L201-L213) use [uniform thresholds and decisions](../../statements_only/statements_only/SkolemPositivity.lean#L125-L173). The selector above satisfies the paper specification for a single datum. [`bounded_of_tests`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2293-L2352) separately takes `SignThresholdEffective`. The adapter already proves [one-sided returns](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L1565-L1645) with $mt\le13$ for small positive angle $t$ and handles $B=7A$. The scout's suggested stronger one-sided approximation constant is unnecessary.

[`SeedSpec`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2521-L2532) requires a computable gap and a finite cover of **every** sufficiently late hit $|D(m,m)|\le w^m$ for $0<w<\rho$, across all presentations. [`Charts` and `fromTrusted`](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2644-L2687) require partial-recursive requests and responses on actual encoded geometry, realized field and patch, heights and contacts, and for **each proper cut** a local cutoff, lower-rank children and hit transfer or quantified exterior excess. R717–752 enumerates visits with error $<2^{-q}$ in the request number $q$. It supplies none of that interface. Even for $u=(3+4i)/5$, target $z=u^{128}\overline{(255+32i)/257}$, the hit at 128 has squared chord $4/257<1/64$ and positive sine, while $128\sin t>13$. No index bound follows from that arc test. The routine is valid for open arcs alone.

**S33 and S34 [implication | unchecked | class].** Neither the minimum through a point nor a fixed-price shift constructs a cheap section at the strict entrance. To infer Row 18 absence one must produce the budgeted rational normal under the entrance or prove impossibility of the entrance independently. To approach Row 02 a replacement decoder needs a priced arithmetic inequality involving actual radical support and the printed exponent and tower. Reading $abc$ or one binary digit leaves that problem open.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **S31 [conjecture | unchecked | class].** Test adapted compactifications only after separating coordinate fibrations such as $x+y^d$. Compare with the polynomial-coordinate quadratic valley $(x-y^2)^2+y^2$. A resolution must actually control the negative discrepancies. The squarefree-kernel dichotomy has no general count here.
* **S32 [conjecture | unchecked | class].** A smaller sufficient circle constant would require uniform indexed one-sided approximations. The fixed archive constant already works. The elementary empty-shell test offers a possible reduction in implementation cost, with no runtime bound claimed.
* **S33 [conjecture | unchecked | class].** Refined jet information could restrict simultaneous roots under a fixed coefficient box. Test successive minima after separating the exact kernel. The all-degree minimum itself is resolved above.
* **S34 [conjecture | unchecked | class].** Test a carry measurement invariant under filtered changes of the source, charging every conversion. Prefix iterations would require a price for digit extraction. The two-prime test supplies no such iteration.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

These entries are proposed errata for the coordinator. The tracked errata and claim register were left untouched.

| Scout and tag | Failed inference | Witness and precise limit |
|---|---|---|
| S31 [counterexample \| unchecked \| class] | R31, ground irreducibility suffices. R101, unrestricted uniqueness. | $G=X^2-2,f=X,v=\sqrt2$ gives a whole line. For $S$ the primes $3\bmod4$, $25=1^2\cdot25=5^2\cdot1$ without support on $s$. |
| S31 [counterexample \| unchecked \| class] | R470–503, affine integrality and an archimedean bound alone control normalized points. R537 equates the two powers. | Singular points can fail to lift rationally, for example the isolated real node of $y^2=x^2(x-1)$ has normalization parameter $y/x$ with square $-1$ at zero. For $S=\{2\}$, $u=2^{-j}$ has bounded $u^2$ for infinitely many $S$-integers. Requiring $T=R(u)\in\mathbb Z$ bounds denominators by the leading coefficient, while a two-puncture count needs control of global height. Use S31.3 instead. |
| S31 [obstruction \| unchecked \| class] | R681, only two remaining black boxes. | Repeated fibres such as $x^d=0$ reduce to one line. Even the regular fibres of $x+y^d$ exhibit the dense power families above. $(x^2-2y^2)^2=1$ admits unbounded Pell points. A polynomial parametrization of $X^2-2Y^2=1$ would factor a unit over $\mathbb Q(\sqrt2)[T]$, hence be constant. None of these is a sector-bijection counterexample. |
| S32 [counterexample \| unchecked \| class] | R356, R1067–1077 as an archive-specific saturation objection. R1027–1035, pointwise first nonzero sign suffices. | The full-period product proof excludes residual torsion. For $4n^2(5^n-\Re\alpha^n)-4n\Im\alpha^n+5^n$, order nine via the three roots each cubed, the normalized form is $4y^2(1-\cos t)-4y\sin t+1$, $y=Lx$. Every fixed phase has positive first nonzero coefficient. Taking $\tan(t/2)=1/(2y)$ gives $1-2/(1+1/(4y^2))<0$ for $y>1/2$. Density defeats a common cutoff. |
| S32 [obstruction \| unchecked \| class] | R717–752 as a construction of `ArithmeticCharts`. | A search for selected open-arc visits has neither the universal exponential hit cover nor solver-cut descent. This objection is separate from `PhaseTests`. |
| S33 [counterexample \| unchecked \| class] | R58 extra power, R620 determinant alone, R707 every resultant is a field norm. | At $Z$ the correct image is $B(A+B)$. The kernel of $(u,v)\mapsto ua+vb\bmod D$ has index $D$ in $\mathbb Z^2$ because $\gcd(a,b)=1$, yet $(b,-a)$ stays short for all $D$. For $2T-1,2T$ the resultant is 2 while $2(1/2)=1$ has rational norm 1. |
| S34 [counterexample \| unchecked \| class] | R361, R701–717, arithmetic necessity of both matchings and a characteristic-zero escape from a binary numerator. | Erasing the second term leaves $2AB$ unchanged. Its reduction at odd characteristic survives. At two the raw numerator dies and the pre-divided polynomial survives. No radical reconstruction follows, even in characteristic zero. |
| S34 [obstruction \| unchecked \| class] | A free scalar output or ordinary diagonal fidelity with this rank. | The source constant is killed. The rank bound and evaluation lower bound apply to the named decoder. A different genuinely modular observable remains possible. |

**Proposed single errata row.** W21-S31–S34 · one lineage · qualify the squarefree specialization and separate power identities, exclude arc search as `ArithmeticCharts`, correct $\Phi(Z)=B(A+B)$ and charge general descent, restrict the rank-three quotient to fixed coefficient maps and the binary digit. Preserve ordinary versus pre-divided reduction, and the raw-defect collision $5+27$ versus $1+135$. Gate C/D +0.

## 5. DO-NOT-REDO & KILL CRITERIA

* If the proposed S31 sieve discards an uncontrolled set, stop before inferring `ResidueLevels`. If a repeat-factor boundary is assigned $(d-2)H$ without the discrepancy estimate, stop before capture. If only infinitely many power indices are covered, the density argument cannot start.
* If S32 selects the modulus before cancellation, tests the leading sign alone or treats a pointwise cutoff as uniform, reject that selector. If a chart does not consume arbitrary proper cuts with decreasing rank, do not use `ev_of_charts`. Never count a placeholder from the frozen statements as an import.
* If a conic section restricts identically to zero or a local modulus includes stripped factors twice, reject the construction. If a descent drops clearing factors or the leading coefficient of a resultant, redo the price.
* If a shift comparison moves the mark law, specify the quotient filtration. If it silently charges only the fixed maps, test $(1,2^{161})$. If it recovers radical support from a scalar carry, test the equal-defect pair above. Reject $P\ge322$ for $n=73$, including the interval below 324.

### Independent referral order

1. **Fable** should check S32.1–3 against both quantifiers of `PhaseTests`, the empty-shell termination argument, sign elimination and the count-six boundary. Retain the separate `ArithmeticCharts` exclusion. Only then consider a component-only Lean effort. Whole rows stay parked.
2. **Carbon** should check S31.2–3, especially the character sieve and the nonpolynomial branch density proof. The residual hypothesis is eventual capture of every power fibre. Ask separately for the missing surface specialization, without presupposing it.
3. **Carbon** should challenge S33.1–2, specifically the two extreme signs, the pure $Z^e$ case for $a>b,e=2$, the $4c$ optimum, Hasse normalizations and the exact entrance implication.
4. **Fable** should check S34.1–3, especially the two implementation prices, filtered shear removal, modulo-$p^2$ erasure exception, diagonal rank bound and radical collision. CP-W1-001 has its earlier separate receipt. No second-family status transfers to this quotient.

Send the exact statements and hypotheses without first-pass verdict labels. Replacement arguments above start at one lineage. No whole-file promotion, global architecture retirement or independent review is recorded. Reassess escalation if a disputed interface, multi-branch dependency or gate claim appears.

### Claim cards for coordinator ingestion

The 28 records use the *register schema* *(private archive)*. Each contains a single JSON object. Mathematically proved candidates enter the qualified queue in bin 2 pending a distinct lineage. Scoped failures use bin 4. Every record is non-executive. Proof references name this working file with a null span pending the coordinator's landing commit. No registered record is edited.

```claim-json
{"id":"CLM-W21-S31-001","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31.1 · Geometric fibre bound","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Nonzero geometrically coprime bivariate polynomials of bidegrees $(a,b),(c,d)$.","statement_tex":"There are at most $\\max(b,d)(ad+bc)$ common geometric affine zeros. This applies uniformly to $f-v$ on components where $f$ is geometrically nonconstant. A nonconstant polynomial has finitely many critical values in characteristic zero.","open_gap_tex":"No bound on the number of exceptional levels follows.","constants_exact":[],"scope_counterexample":"$X^2-2$ with $f=X$ gives whole geometric fibres at the two roots.","next_target":"Split components before using the resultant.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-002","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31.1 · From a core sieve to affine images","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"For primes $S$, the count avoiding $S$ is at most $CX/\\sqrt{\\log X}$ for all real $X\\ge2$. Each level is one of $k$ affine images of a positive integer of even valuations on $S$, bounded by $A\\max(1,|v|)$ with $A\\ge1$.","statement_tex":"The count of distinct levels through absolute size $N\\ge2$ is at most $kA(5C+1)N/\\sqrt{\\log N}$.","open_gap_tex":"The sieve and level representation are inputs.","constants_exact":["5C+1"],"scope_counterexample":"At zero of $X^2+Y^2$ use $u=1$ with shift $-1$.","next_target":"Check the source of the core estimate.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-003","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31.1 · Exact power-saving content of ResidueLevels","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Rational binary $f$, distinct levels of absolute value at most real $N$, one denominator clearing every lattice value.","statement_tex":"ResidueLevels is equivalent to an eventual $O(N^{1-\\delta})$ bound for some $\\delta>0$. Forward use $(C+C^2)N^{1-\\eta/4}$. Conversely take $p=2$, all levels bad and $\\eta/4\\le\\delta$. Under coercive degree $d\\ge4$ growth one can instead use empty bad set and $\\eta=1/2+4/(3d)$.","open_gap_tex":"The general noncoercive saving is missing.","constants_exact":["1-\\eta/4","1/2+4/(3d)"],"scope_counterexample":"A count asymptotic to $N/\\log N$ has no such power saving.","next_target":"Bound the discarded set independently.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-004","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31.2 · Quadratic parity sieve","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Rational lattice polynomial of degree at most two, nonnegative everywhere on $\\mathbb Z^2$. For the positive definite reduction let $h=8a|\\Delta|$ and $P_h=\\prod_{p\\mid h}(1-1/p)^{-1}$.","statement_tex":"SingleParameter or ParityLevels holds. The quadratic character sieve admits constant $1+8(\\log2)P_h\\sqrt{h(2+1/\\log2)}$.","open_gap_tex":"This covers no general classification of higher-degree valleys.","constants_exact":["8a|\\Delta|"],"scope_counterexample":"$X^2$ is single-parameter, $X^2+Y^2$ uses inert parity and a separate zero value.","next_target":"Check the convolution proof and coefficient clearing.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-005","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31.3 · Extraction of two power lifts after capture","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"For $s<t$, rational $f$, $r\\in\\mathbb N$ and coprime $a,b>1$, for each $e=a,b$ every sufficiently large integer $T$ admits a cone lattice point over $r+T^e$ on a fixed proper rational algebraic locus for that exponent.","statement_tex":"TwoCovers holds with one multiplier $L^{ab}$ for a common denominator multiple $L$. Nonpolynomial algebraic branches have integer hits of upper density zero by the divided-difference bound $J^{-k(k+1)/2}$.","open_gap_tex":"The premise still requires geometric capture of all late fibres.","constants_exact":["L^{ab}"],"scope_counterexample":"The branch $\\sqrt T$ has infinitely many hits of density zero.","next_target":"Check algebraic branch separation, derivative decay and congruence selection.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-006","rev":1,"rows":[27],"bin":4,"wall":"W1","title":"S31 · No degree-only power capture","three_axis":"[obstruction | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"$f=x+y^d$, $d\\ge3$, integer $r$ and fixed positive exponent $e$.","statement_tex":"All pairs $(r+T^e-y^d,y)$ with integral $y$ and arbitrarily late integral $T$ form a Zariski dense set by the automorphism $(x,y)\\mapsto(f,y)$.","open_gap_tex":"This does not contradict the sector-bijection premise.","constants_exact":[],"scope_counterexample":"A reduced regular affine fibre still has repeated leading direction.","next_target":"Find a surface specialization using the actual sector hypotheses.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S31-007","rev":1,"rows":[27],"bin":2,"wall":"W1","title":"S31 · Height slack under a squarefree specialization","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Degree $d\\ge3$, squarefree top, regular natural level $r$, arc bijection, Capture with actual plane model, $h_{K+D}=(d-2)H+O(1)$, $h_A=H+O(1)$, and count at most $\\log n+O(1)$ at $f=r+n^e$ over the ground field.","statement_tex":"With $\\varepsilon=(d-2)/2$ the coefficient of $\\log n$ in the excess lower bound is $(d-2)e/(2d)-1$, at least $1/6$ and $5/6$ for $e=7,11$. Capture and the extraction implication give TwoCovers on those hypotheses.","open_gap_tex":"No formal plane instantiation and no arbitrary repeated-leading-factor extension.","constants_exact":["1/6","5/6"],"scope_counterexample":"At $d=3,e=6$ the coefficient vanishes.","next_target":"Build the actual height and counting witnesses before specializing Capture.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-001","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"S32.1 · Canonical merged presentation and saturation","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Valid recurrence lists of positive order $k$, $D=k!$, $L=((2D)^{D+1})!$, residue $r<L$, with a nonempty merged class.","statement_tex":"Merge equal $\\alpha^L$ by summing $\\alpha^rP_\\alpha(LX+r)$ and delete zeros. All presentations agree up to permutation. Normalized dominant phases generate a torsion-free group since $\\lambda_i=(\\alpha_i/\\bar\\alpha_i)^{L/2}$ and every torsion order in the splitting field divides $L/2$.","open_gap_tex":"A computable Lean implementation of the normal form remains outstanding.","constants_exact":["L/2"],"scope_counterexample":"For arbitrary input $-1$ the lattice $2\\mathbb Z$ is not saturated.","next_target":"Bind the computation to Presented.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-002","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"S32.1 · Empty-shell independence certificate","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Nonzero algebraic $\\mu_i$, positive integers $D_i$ making $D_i/\\mu_i$ integral, $A=\\prod_iD_i$, rational $B\\ge\\prod_i\\max(1,\\max_\\sigma|\\sigma(\\mu_i^{-1})|)$.","statement_tex":"Multiplicative independence is equivalent to some shell $\\|v\\|_\\infty=N>0$ containing no $v$ for which $A\\mu^v$ is integral and every conjugate has modulus at most $AB$. A unimodular split then computes a full basis for any saturated relation lattice.","open_gap_tex":"The shell search has no asserted efficiency.","constants_exact":[],"scope_counterexample":"$(u,u^2)$ is dependent. For $u=(3+4i)/5,v=(5+12i)/13$, $A=65,B=1,N=2$ works.","next_target":"Check the signed floor argument and independence search.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-003","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"S32.2 · Exact torus decisions and integer cutoff","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Algebraic unit phases with complete relation basis $R$, real-part polynomial $P(x,z)$ with algebraic coefficients.","statement_tex":"The nonnegative orbit is dense in $T_R$. Strict negative lead is equivalent to a negative point on $T_R$. Uniform stability is equivalent to $\\exists X\\,\\forall x\\ge X\\,\\forall z\\in T_R,\\ P(x,z)\\ge0$. Trace-form sign elimination decides both and returns the least natural cutoff on success.","open_gap_tex":"This does not bound small values at the varying index $m=x$.","constants_exact":[],"scope_counterexample":"The order-nine example in section 4 has positive first nonzero coefficient at each fixed phase but no common cutoff.","next_target":"Formalize the sign elimination and total code search.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-004","rev":1,"rows":[31],"bin":2,"wall":"W1","title":"S32.3 · Exact PhaseTests selector on encoded data","three_axis":"[theorem | unchecked | universal]","status":"qualified","exec":false,"hypotheses_tex":"Every pair of integer lists and natural residue, using the Row 31 v2 definitions of Presented and PhaseTests.","statement_tex":"There is a total computable Boolean and natural selector with the two specified soundness implications. In the unstable nonoscillating fixed-top case $(h,j)=(1,6)$ the oriented circle returns true for $E<0$ or $E=0,\\ B\\ge7A$ and false for $E=0,\\ 0<B<7A$. Malformed and empty inputs return false and zero.","open_gap_tex":"Paper proof only. No kernel term or ArithmeticCharts certificate.","constants_exact":["7A"],"scope_counterexample":"Opposite constant shifts of $n(5^n-\\Re(3+4i)^n)$ have identical leading signs.","next_target":"Check universal false evidence and real quantifiers before component implementation.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-005","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"S32 · Leading sign, pointwise sign and shrinking-arc failures","three_axis":"[counterexample | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Let $\\alpha=3+4i$ and use residue zero in the order-six and order-nine witnesses of sections 1 and 4.","statement_tex":"The two signs in $n(5^n-\\Re\\alpha^n)\\pm5^n$ force opposite phase labels. For $4y^2(1-\\cos t)-4y\\sin t+1$, $\\tan(t/2)=1/(2y)$ gives a negative for $y>1/2$ although each fixed phase is eventually positive. An arc of radius $2^{-3}$ can contain a visit with $m\\sin t>13$.","open_gap_tex":"These examples test shortcuts, not the existence of ArithmeticCharts.","constants_exact":["2^{-3}"],"scope_counterexample":"At $m=0$ the first two constants are $-1,1$.","next_target":"Require a universal hit cover and rank descent for each realized cut.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S32-006","rev":1,"rows":[31],"bin":4,"wall":"W1","title":"S32 · Open-arc search does not instantiate ArithmeticCharts","three_axis":"[obstruction | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"The proposed responder enumerates powers of an algebraic nontorsion unit in a prescribed one-sided open arc of radius $2^{-q}$ after a specified index.","statement_tex":"Density makes each certified arc request total, but the result supplies neither the universal cover of $|D(m,m)|\\le w^m$ for $w<\\rho$ nor a realized EV cut with a rank-decreasing response.","open_gap_tex":"No obstruction to a different geometric procedure is asserted.","constants_exact":[],"scope_counterexample":"At index 128 the normalized unit $(255+32i)/257$ has squared chord $4/257<1/64$ but $128\\sin t>13$.","next_target":"Construct SeedSpec and Charts for the actual encoded solver.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-001","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"S33.1 · Linear conic minima and next cost","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Positive coprime $a,b$, $c=a+b$, $z=(a^2,ab,bc)$.","statement_tex":"The integral normal lattice is $(b\\ell,-a\\ell-ck,ak)$. The least positive coefficient mass is $c$, uniquely up to sign at $bX-aY$, the second is $c+\\min(a,b)$ and minimum rational projective height is $\\log\\max(a,b)$.","open_gap_tex":"Minimum height and logarithmic coefficient cost are distinct.","constants_exact":["c+\\min(a,b)"],"scope_counterexample":"At $(5,27)$ the first masses are 32 and 37.","next_target":"Check both signs and primitive scaling.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-002","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"S33.1 · Sharp all-degree integral section price","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Positive coprime $a,b$, $c=a+b$, homogeneous integral $P$ of degree $e$ through $(a^2,ab,bc)$, outside $(XZ-XY-Y^2)$.","statement_tex":"For $e\\ge2$, $2^{e-2}\\|P\\|_1\\ge c$. The minimum of $2^e\\|P\\|_1$ is $2c$ over all degrees and $4c$ for $e\\ge2$. Only $\\pm(bX-aY)$ attain the global minimum. The second distinct value is $2(c+\\min(a,b))$.","open_gap_tex":"This gives no upper bound at a strict entrance.","constants_exact":["2^{e-2}","4c"],"scope_counterexample":"$X(bX-aY)$ attains $4c$. The conic itself has zero restriction.","next_target":"Challenge the adjacent-sign argument and pure square case.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-003","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"S33.2 · Exact stripping and local unit jets","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"$F=A^uB^v(A+B)^wG$ with integral homogeneous residual, evaluated at coprime positive $a,b$ with $c=a+b$.","statement_tex":"$p^s\\mid F(a,b)$ iff $\\nu_p(G(a,b))\\ge\\max(0,s-u\\nu_p(a)-v\\nu_p(b)-w\\nu_p(c))$. At $p^\\gamma\\parallel c$ retain the Hasse coefficients of $G(1,T)$ at $-1$ through indices $j<\\lceil s/\\gamma\\rceil$ with input $c/a$. The same truncation at zero works on the other charts.","open_gap_tex":"Only independent residual divisibility can improve a size comparison.","constants_exact":[],"scope_counterexample":"$29A-3B$ at $(5,27)$ gives 64 instead of the constant-layer prediction after unit scaling.","next_target":"Require independent divisibility after stripping.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-004","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"S33.2 · Number-field coefficient descent","three_axis":"[implication | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Homogeneous degree $e$ section $P$ over a number field of degree $d$ through the primitive conic point, nonzero restriction, cleared by $q\\ne0$.","statement_tex":"For $J=\\prod_\\sigma\\sigma(qP)$, $2c\\le 2^{de}\\|J\\|_1\\le2^{de}\\prod_\\sigma\\|\\sigma(qP)\\|_1$. The lower bound is $4c$ when $de\\ge2$.","open_gap_tex":"Arbitrary geometric resultants require their own leading factors and descent argument.","constants_exact":["4c"],"scope_counterexample":"$\\operatorname{Res}(2T-1,2T)=2$ whereas $2(1/2)=1$.","next_target":"Specify the cover and clearing factor.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-005","rev":1,"rows":[2,18],"bin":2,"wall":"W1","title":"S33.2 · Exact Row 18 entrance on this conic","three_axis":"[equivalence | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Positive primitive $a+b=c$, $M=\\max(a^2,ab,bc)$, $R_0=\\operatorname{rad}(abc)$, $C=2^{2^{567}}$. Take the four stated forms, field $\\mathbb Q$, $r=3,n=0$ and omit a unit locally.","statement_tex":"The product is $1/(M^3c^2)$. The Row 18 implication on these data is equivalent to absence of $\\log M>C(1+\\log R_0)$ since any such pair has minimum normal height above $1024$.","open_gap_tex":"Neither absence nor the sharp Row 02 radical exponent is proved.","constants_exact":["2^{2^{567}}","1024"],"scope_counterexample":"$(3,125)$ passes the weakened constant 2, while $(5,27)$ fails it.","next_target":"Separate low-height existence from its conditional consequence.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-006","rev":1,"rows":[18],"bin":4,"wall":"W1","title":"S33 · Frobenius and index controls","three_axis":"[obstruction | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Use $q=p^k,\\ k\\ge1$, and $(a,b)=(t^q,1)$ in $\\mathbb F_p[t]$.","statement_tex":"The radical has degree two and the minimum coefficient degree of a nonzero linear relation on $(t^{2q},t^q,t^q+1)$ is $q$. Separately, congruence $ua+vb=0\\bmod D$ for coprime integers has index $D$ yet contains $(b,-a)$ independently of $D$.","open_gap_tex":"The number-field assertion is outside the Frobenius example. Index alone cannot exclude short vectors.","constants_exact":[],"scope_counterexample":"$X-t^qY$ attains the relation bound.","next_target":"Require a characteristic-zero input to any positive comparison.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S33-007","rev":1,"rows":[18],"bin":2,"wall":"W1","title":"S33.1 · Leading coefficient and rigidity controls","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"For a positive primitive pair $a,b$ and a homogeneous integral degree $e$ section $P$ through its conic point, let the nonzero restriction be $F=P(A^2,AB,B(A+B))$.","statement_tex":"The two extreme nonzero coefficients have total magnitude at least $c=a+b$. Equality of $\\|F\\|_1$ with $c$ forces adjacent support unless $a=b=1$. The actual leading coefficient of $P(T^2,T(1-T),1-T)$ is divisible by $c$, giving $c\\le\\binom e{\\lfloor e/2\\rfloor}\\|P\\|_1$.","open_gap_tex":"No estimate producing a new horizontal zero is obtained.","constants_exact":[],"scope_counterexample":"At $(1,1)$ the restriction $A^2-B^2$ attains equality with support gap two.","next_target":"Separate the true leading degree after cancellation.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-001","rev":1,"rows":[2],"bin":2,"wall":"W1","title":"S34.1 · Saturated two-matching quotient","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Use the two invariant matching contractions of S34.1, $m=2r+p$, $r\\ge2$, $p=2,3$, equal weights and degree filtration. Write $U$ for $A\\mapsto A+B$.","statement_tex":"$q=\\lambda_M\\otimes\\sigma+\\lambda_{M'}\\otimes(U-I)\\sigma$ has an integral section, fixed-coordinate tensor rank two and $qT=Uq$. Its jumps are $r,\\ldots,r+p$, with squared RMS $p(p+2)/(12m^2)$. The shift norm is $2^p$, the two integral shear norms $1+2^p$.","open_gap_tex":"The ambient diagonal functional does not descend.","constants_exact":["p(p+2)/(12m^2)","1+2^p"],"scope_counterexample":"For $p=2$ the first even passing size is 62, while 60 fails.","next_target":"Audit the rank measure and endpoint norms.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-002","rev":1,"rows":[2],"bin":2,"wall":"W1","title":"S34.1–2 · Charged binary witness","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Binary rank-three quotient at $m=62$, $F=P_0y_1y_2+P'y_1$, $G_0=P_0$, coefficient one-norm and finite sup.","statement_tex":"$(U-I)qF-qG_0=2AB$. Halving detects the least significant binary carry modulo two after evaluation. A direct packet costs at most $\\log_2 192$ bits, the projected implementation with both full shears costs at most $\\log_2 400$ bits before evaluation.","open_gap_tex":"Evaluation on all coefficient inputs adds an unbounded charge.","constants_exact":["192","400"],"scope_counterexample":"At $(3,125)$ the output is 375, while $(2,3)$ gives zero residue.","next_target":"Keep integer output distinct from an input-independent price.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-003","rev":1,"rows":[2],"bin":2,"wall":"W1","title":"S34.2 · Modified binary and cubic witnesses","three_axis":"[theorem | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"$(p,r)=(2,30),(3,40)$ and $F_*=P_0y_1\\cdots y_p+P'y_1y_2$ in the two-matching quotient.","statement_tex":"$((U-I)qF_*-3B^p)/p$ is $AB$ or $AB(A+B)$ respectively. The charged norm products are at most $800$ and $7776$. Removing the second term changes the numerator by $-2B^p$, visible modulo $p^2$ exactly when $p\\nmid b$.","open_gap_tex":"A changed subtraction can use a single matching. The cubic output is the untruncated product.","constants_exact":["800","7776"],"scope_counterexample":"At $(5,27)$ the cubic erasure disappears modulo nine.","next_target":"Test an observable invariant under reparameterization.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-004","rev":1,"rows":[2],"bin":4,"wall":"W1","title":"S34.2 · Filtered shear and scalar collision","three_axis":"[obstruction | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"The binary contraction with the printed $F,G_0$ and the original subtraction.","statement_tex":"The second matching contributes only $B^2$ killed by $U-I$. With $L=P_0\\lambda_{M'}$, $L^2=0$ and $q=(\\lambda_M\\otimes\\sigma)(I+L\\otimes(T_{\\rm act}-I))$. The raw statistic $2ab$ does not determine radical support or the carry vector.","open_gap_tex":"The full decoder packet contains additional information.","constants_exact":[],"scope_counterexample":"$5+27=32$ and $1+135=136$ both give 270 with radicals 30 and 510.","next_target":"Reject necessity arguments based only on tensor rank.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-005","rev":1,"rows":[2],"bin":4,"wall":"W1","title":"S34.3 · Diagonal rank and evaluation cost","three_axis":"[obstruction | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Translation-equivariant rational quotient of the full $m$-cube preserving evaluation at one rational diagonal, with rank $s$ and marks from equal-weight degree jumps.","statement_tex":"Every degree contributes a rank jump, so $s\\ge m+1$ and $s\\,\\mathrm{RMS}^2\\ge(m+1)(m+2)/(12m)$. At $m=62$ and tolerance $1/74$, $s\\ge29677$. On the quadratic output, exact general evaluation costs $2\\log_2\\max(a,b)$ bits.","open_gap_tex":"This does not exclude every modular replacement.","constants_exact":["29677","1/74"],"scope_counterexample":"Evaluation at $(1,2^{161})$ costs 322 bits. In small characteristic the translates may collide.","next_target":"Demand a priced fidelity specification.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-006","rev":1,"rows":[2],"bin":4,"wall":"W1","title":"S34.3 · Raw and divided Frobenius operations","three_axis":"[counterexample | unchecked | class]","status":"qualified","exec":false,"hypotheses_tex":"Quadratic output $U$, $N=U-I$, $W_p=(U^p-I-N^p)/p$ computed integrally.","statement_tex":"$W_2A^2=B^2+2AB$, and $W_pA^2=pB^2+2AB$ for odd primes. In characteristic $p$ the raw operator numerator vanishes while the integral first drop may survive reduction. The binary scalar numerator survives odd characteristic.","open_gap_tex":"The pre-divided polynomial retains no automatic radical bound.","constants_exact":[],"scope_counterexample":"At $(t^{p^k},1)$ the raw binary signal is $2t^{p^k}$ and the pre-divided one is $t^{p^k}$.","next_target":"Keep the order of reduction and division explicit.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-007","rev":1,"rows":[2,18,27,31],"bin":2,"wall":"W1","title":"Wave 21 · Deterministic four-scout replay","three_axis":"[theorem | unchecked | finite_test]","status":"qualified","exec":false,"hypotheses_tex":"The exact witness ranges and injected changes in the verifier identified by the report digest.","statement_tex":"The AWS replay passed 13216 positive checks and killed 129 of 129 mutation cases.","open_gap_tex":"Finite verification only. No kernel replay or independent-family review.","constants_exact":["13216","129"],"scope_counterexample":"The cubic erasure exception at b=27 is retained.","next_target":"Replay the mathematical claims independently.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

```claim-json
{"id":"CLM-W21-S34-008","rev":1,"rows":[2],"bin":2,"wall":"W1","title":"S34.3 · Two-dimensional source controls","three_axis":"[theorem | unchecked | instance]","status":"qualified","exec":false,"hypotheses_tex":"Two active variables, integral squarefree monomials, simultaneous shift, equal degree weights and integral quotient coordinates.","statement_tex":"The whole square, deleted-top subspace, associated middle, and quotients killing $1,x_1-x_2$ or $1,x_1+x_2$ respectively have squared RMS $1/8,1/12,0,1/8,1/8$ and shift prices $2,1,0,\\log_2 3,0$. In the last quotient the rational difference basis has index two.","open_gap_tex":"These prices do not include arithmetic evaluation.","constants_exact":["1/8","1/12"],"scope_counterexample":"The middle span is not shift-stable. The associated middle has no shift defect.","next_target":"Keep the rational and primitive integral bases distinct.","proof_path":"attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":[],"supersedes":[],"errata_ref":""}
```

### Completion record v2

The verifier digest is the literal SHA-256. For each Markdown file, replace only the final 64 hex digits of the report and inbox values below with 64 zeros and hash that file's UTF-8 bytes including the last LF. The handback gives all three literal byte hashes.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Every nonnegative rational quadratic on the lattice is single-parameter or admits parity levels. Eventual capture of both coprime power families implies two lifts. The exact PhaseTests selector exists on all encoded data at paper level. For every positive primitive pair the minimum section weight is 2c and the higher-degree minimum is 4c. The binary two-matching quotient has squared RMS 1/5766 and a fixed implementation below 9 bits. [theorem | unchecked | finite_test] 13216 checks passed and 129 of 129 mutations were rejected."
  open_assumptions: "Row 27 lacks the general pencil and surface capture arguments. Row 31 lacks Lean certification of the selector and the independent ArithmeticCharts construction. No entrance exclusion or sharp radical inequality. One lineage, Gate C and D unchanged."
  hunches: "Test adapted boundary models after separating coordinate fibrations. Seek a shift measurement whose arithmetic content survives filtered changes of basis."
  refuted: "Unrestricted power capture by degree, the printed cross-power equality, leading-only and pointwise phase decisions, arc search as solver-cut descent, the extra power in the conic substitution, general resultant as a field norm, necessity of the second matching for the original carry and recovery of the radical from the scalar defect."
  do_not_redo: "If the discard is uncontrolled, the chart lacks descending cut responses, the restriction vanishes identically, or numerical evaluation is unpriced, stop that inference. Reject P >= 322 at n=73."
  gate_c_delta: "0/6 anchors and 0/41 files. Gate C stays 1/6 kernel anchors, 1/41 kernel files and 3/41 Tier-1 paper files. CONDITIONAL-PREPRINT credit zero. Gate D stays 0/6 and 0/41."
  research_leverage: "HIGH — the all-degree section optimum and diagonal rank bound separate the available price comparisons from the required arithmetic, and the selector has an explicit terminating certificate."
  audit_needed: "Blind Fable review of PhaseTests, the relation certificate, diagonal fidelity and both pricing implementations. Blind Carbon review of quadratic sieving, branch extraction, the pure-term conic bound and the scope of norm descent."
  next_attack: "Independently verify the finite shell certificate and sign elimination against PhaseTests before considering component-only Lean implementation. KEEP_PARKED for both whole rows."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_s31_s34_4x56pro_hostile_triage.md 1a1e362493e09cf4596ce97c11f494554c232715d6f4c98e14bf6dadf5cec52b"
    verifier: "attacks/checks/astra63_w21_s31_s34_4x56pro_check.py e832f535303a4842f84611188ff4597b6d8c332302105511cc69e84780d65f3c"
    inbox: "wiki/inbox/20261213-195000_astra63-w21_s31-s34-triage_e314.md dd6b9b989fe3d8074da076f0f8a09908250abcae83f11bc58bbb2e8712ba4512"
```
