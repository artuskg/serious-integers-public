# Rational abc from the BMY determinant, and four differential lattices

**From literal BMY, every primitive positive \(a+b=c\) satisfies \(c\le C_\eta\operatorname{rad}(abc)^{35/33+\eta}\) for every \(\eta>0\).** The exponent \(35/33\) is optimal among all odd \(r\ge3\) in \(y^2=(x^r-1)(x^r-\lambda)\) with the rational changes of parameter and termwise estimates in §3. The unrestricted slope infimum lies in \([1,35/33]\). The three-point Sharp Mordell specialization misses the prescribed rational intercept by the positive, explicit logarithmic difference in §1. The documented whole-file minimum is **31**. Inside the class-fields file, **one** of its ten printed clauses generates the whole statement at its printed constants.

At a contracted node the dualizing cokernel has closed-point length \(m\). At the five specified wild vertical DVRs, the ordinary and logarithmic lattices coincide, while the respective dualizing cokernel lengths are **17, 11, 17, 6, 2**. A trace-dual calculation gives each of the four lattices in the original minimal differential. The proposed zero logarithmic jump and length \(m\) belong to different local rings.

The mathematical source is the 41 regular members of the 346,624-byte archive, SHA-256 **fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8**, individually authenticated against commit **66f2c1c299a37bb3b19c8ad934dcf4d3f6e9caed**. The separately requested predecessor report is at **0d71842**, SHA-256 **36d8c1af8dd1140ff578e1373a03c89ba19a621df911621c722ff19712adba8e**. The multiplicative diagnosis matches blob `2dd56b9e443e2dbfde1a5ac09c7b46dc2a6cccde` at `deacc36`, and the dyadic classification matches blob `8df036c8e2ccab9b73f1e03793f5ea3e155775c6` at `7d4212c`. All verification in this study uses source text and exact algebra. *Archive* *(private archive)* · [Predecessor](astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L67-L111) · [Verifier](../checks/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification_check.py)

## 1. The prescribed rational intercept

Put \(R=\operatorname{rad}(abc)\), \(T_0(x)=x,\ T_{i+1}(x)=2^{T_i(x)}\), \(K_n=T_3(12n+90)\), and \(L_n=\log K_n=(\log 2)T_2(12n+90)\). The archive quantifies over natural \(n\), so its exponent is \(1+1/(n+1)\), equivalently \(1+1/N\) for positive \(N=n+1\). Its \(K_n\) is multiplicative. [Rational predicate and target](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40)

Take \(\mathbf P^1_{\mathbf Q}\), the point \(\infty\), and the three points \(0,a,c\). The genus is zero, the marked divisor has degree three, both field degrees are one, and the absolute discriminant is one. The nonzero pair differences in the affine coordinate are \(\pm a,\pm b,\pm c\). Their projective log height is \(\log c\), since they have greatest common divisor one. Every affine coordinate with pole at the distinguished point differs by an affine change, which scales all differences together. Extension to a splitting field multiplies the unnormalized height by its degree. This gives exactly the attained disc height \(\log c\). The field of definition and the splitting field can both be taken to be \(\mathbf Q\). [Height definition](../../statements_only/statements_only/SharpMordellConjecture.lean#L25-L29) · [Three-point disc theorem](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2581-L2628)

Off \(abc\) the four sections are disjoint and étale. Conversely, a smooth proper genus-zero integral model with a section over a strict henselian DVR is a projective line bundle, trivial over that local base. This follows from the relative degree-one line bundle of the section and its two sections by cohomology and base change. A finite étale union with four rational generic marks gives four disjoint sections. Three normalize to \(0,1,\infty\) over the DVR. The fourth must have unit cross ratio and unit complement. For \(t=a/c\) these conditions are precisely \(p\nmid abc\). The conductor is therefore \(\log R\), including at 2 and 3 with coefficient one when present. The prior explicit construction requires only the upper bound. [Good reduction](../../statements_only/statements_only/SharpMordellConjecture.lean#L326-L345) · [Conductor](../../statements_only/statements_only/SharpMordellConjecture.lean#L616-L622) · [Direct construction](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1379-L1426)

For the cubic form \((dx)^3/[x(x-a)(x-c)]^2\), use \(x=acz/(b+az)\). Its coefficient in \((dz)^3\) is \(1/[abc\,z^2(z-1)^2]\). The absolute coefficient at infinity in the parameter \(1/x\) is one. There is one complex embedding and the archive mass is exactly
\[
 (abc)^{-2/3} I,\qquad I=\int_{\mathbf C}|z(z-1)|^{-4/3}\,dA(z)
 =\pi\left(\frac{\Gamma(1/3)}{\Gamma(2/3)}\right)^3 .
\]
The last evaluation is the complex beta integral with both parameters \(1/3\). Convergence follows from radial exponents \(-4/3\) at each finite pole and \(-8/3\) at infinity. The line-height clause used here does not insert \(I\), its reciprocal, a tensor power, or a bad-prime correction in the intercept. [Literal mass](../../statements_only/statements_only/SharpMordellConjecture.lean#L418-L427) · [Cubic mass proof](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1798-L1878)

Write \(A_j(u)=\operatorname{ack}(j,u)\). Projection of the row-16 line-height conjunct gives, for every \(s\ge3\),
\[
 \log c\le(1+1/(s+1))\log R+A_{16}(s+5).
\]
For a slope at least as strong as the requested one, the smallest available intercept on this specialization is obtained at \(s_0=\max(3,n)\). The **exact intercept gap**, before spending any slope slack, is
\[
 G_n=A_{16}(s_0+5)-(\log2)T_2(12n+90)>0.
\]
The multiplicative ratio is \(\exp G_n\). At a specified \(R\) and any \(s\ge s_0\), the exact excess of the source right side over the target right side is
\[
 A_{16}(s+5)-L_n-\frac{s-n}{(s+1)(n+1)}\log R .
\]
Thus stronger exponents do pay for the excess beyond an explicit cutoff. For \(s\ge3\), \(12s+90\le 2^{s+5}-3=A_3(s+2)\le A_4(s+2)\). The first inequality starts at \(126\le253\) and successive increments dominate 12. Three uses of \(2^{A_4(j)}\le A_4(j+1)\) give \(K_n\le A_4(s+5)< A_{16}(s+5)\). [Row-16 conjunct](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L678) · [Diagonal comparison](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4289-L4324)

This gap is sharp even after optimizing the **whole scalar envelope**. Put \(b_s=A_{16}(s+5)\), \(q_s=1+1/(s+1)\), and \(E(x)=\inf_{s\ge3}(b_s+q_s x)\). Adjacent lines \(j-1,j\) cross at \(x_j=j(j+1)(b_j-b_{j-1})\), \(j\ge4\). These crossings increase strictly to infinity. Indeed \(A_{16}(u+1)=A_{15}(A_{16}(u))\), and the strictly increasing integer function \(A_{15}\) makes \(v\mapsto A_{15}(v)-v\) nondecreasing. Thus the positive differences \(b_j-b_{j-1}\) are nondecreasing. Comparing adjacent lines successively shows that line 3 realizes the infimum on \([0,x_4]\) and line \(j\) does so on \([x_j,x_{j+1}]\). It follows that
\[
 \sup_{x\ge0}\big(E(x)-q_nx\big)=b_{\max(3,n)} .
\]
For the scalar domain \(x\ge\log2\) forced by actual radicals, the exact value is the same when \(n\ge3\) and is \(b_3-(3-n)\log2/[4(n+1)]\) when \(n<3\). In both domains the difference from \(L_n\) is strictly positive. This optimization imposes no arithmetic realizability condition on the height coordinate.

Even taking the envelope of **all** these scalar lines fails as a real-variable implication. Set \(r=(n+1)^2(L_n+1)\), \(h=(1+1/(n+1))r+L_n+1\). For \(3\le s<n\) the slope advantage times \(r\) is at least \(L_n+1\). For \(s\ge s_0\), the required extra intercept is at most \((n+2)(L_n+1)\), less than \(A_{16}(s+5)\) by the preceding tower bound and \(e^{L_n}>(n+2)(L_n+1)\). These \(h,r\) satisfy every source line and violate the target by one. This is a counterexample to eliminating the two scalar variables by inequalities. An arithmetic counterexample would require an actual primitive triple.

**Changing the field of definition.** One can also regard the same rational four sections over *any* number field \(F\), \(d=[F:\mathbf Q]\le s\); the splitting extension still cancels out. The height on the left before division by \(d\) is \(d\log c\). The bad primes are exactly those over \(abc\), by the same cross-ratio test. If \(e_v,f_v,d_v\) denote the ramification index, residue degree and different exponent over the rational prime \(p\), the literal normalized bound is
\[
 H\le q_s(\log R+E_F(R))+b_s/d,\qquad
 E_F(R)=\frac1d\left(\sum_{p\mid R}\sum_{v\mid p}f_v(d_v-e_v+1)\log p+
 \sum_{p\nmid R}\sum_{v\mid p}f_vd_v\log p\right)\ge0 .
\]
Indeed \(\sum_{v\mid p}e_vf_v=d\) and \(d_v\ge e_v-1\), including at wild primes. This is an exact accounting identity. Taking \(F=\mathbf Q(2^{1/s})\) gives, for example, a uniform intercept at most \(b_s/s+q_s(\log s+(1-1/s)\log2)\) because the polynomial discriminant has absolute value \(s^s2^{s-1}\). Thus field changes really can reduce the *direct* rational intercept.

Even granting \(d=s\) and zero excess simultaneously for every triple and every \(s\) leaves the positive gap \(b_{s_0}/s_0-L_n\) on \(x\ge0\). For this optimistic scalar bound replace \(b_s\) by \(b_s/s\) in the breakpoint proof. Row growth gives \(b_{s+1}\ge4b_s\), hence \(b_{s+1}/(s+1)\ge2b_s/s\) and convexity of these new intercepts. Also \(A_{16}(s_0+5)\ge A_5(s_0+5)=A_4(A_5(s_0+4))\ge A_4(s_0+6)\ge2^{K_n}\). Division by \(s_0\) leaves more than \((n+2)(L_n+1)\), so the same scalar counterexample works for **all** the field-normalized lines. If \(x\ge\log 2\) and \(n<3\), subtract the same small slope correction as before. This distinguishes the exact gap over \(\mathbf Q\), an optimistic lower bound on the best intercept under base change, and the open arithmetic implication.

Under Sharp Mordell the remaining assertion is exactly decidable **for each \(n\)**. For example take the already proved \(U_n=3^{(4(n+1)+1)A_{16}(2n+8)}\). Test \(c^{n+1}\le K_n^{n+1}R^{n+2}\) for the primitive splits with \(K_n<c\le U_n\). Larger \(c\) are covered by the slope slack, and smaller \(c\) by \(R\ge1\). A universal proof that these finite tests pass is open. **The direct arrow misses its intercept. The full literal implication remains undecided.** [Finite decision equivalence](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4407-L4493)

## 2. Using the determinant in the BMY inequalities

For a curve of genus two, BMY's second and fourth inequalities control the node sum \(\delta\). The first and third control
\(\kappa=\widehat{\deg}(\det H^0(2\omega))-\widehat{\deg}(\det H^0(\omega))\) with the archive norms, divided by the *relative* stable-model extension degree. The third has discriminant coefficient \(2+\epsilon\) and prime coefficient \(\tau+\epsilon\). We use \(F\) for the field of definition, \(E/F\) for a global stable-model extension, and divide the entire inequality once more by \([F:\mathbf Q]\). Write \(\bar\kappa=\kappa/[F:\mathbf Q]\). This pays for the discriminant of \(F\), with geometric nodes counted over the residue algebraic closure. [Determinant, indices and frames](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L209) · [Four inequalities](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) · [Computable additive constant](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L311-L326)

### The stable determinant line has degree ten

Use \(C_\lambda:y^2=(x^3-1)(x^3-\lambda)\), set \(\lambda=s^6\), and take \(\zeta_3\) among the constants. The discriminant of the sextic is \(729\lambda^2(1-\lambda)^6\). Put \(w_0=dx/y,\ w_1=x\,dx/y\). Away from \(0,1,\infty\) in the \(\lambda\)-line, these and their three quadratic products are bases. On the \(s\)-line there is a stable family in characteristic zero. The following are exponents of a local uniformizer multiplying the displayed generic bases to give stable integral bases. In degree two the order is \(w_0^2,w_0w_1,w_1^2\).

| Place | Degree one | Degree two | Exponent for a local generator of \(\det H^0(2\omega)/\det H^0(\omega)\) in the generic frame |
|---|---:|---:|---:|
| \(s=0\) | \(1,0\) | \(2,0,0\) | \(1\) |
| \(s=\infty\), uniformizer \(1/s\) | \(-3,-2\) | \(-6,-6,-4\) | \(-11\) |
| Each \(s^6=1\), and every other finite nonzero place | \(0,0\) | \(0,0,0\) | \(0\) |

At zero separate the three roots of \(x^3=s^6\) from the three roots of unity by \(x=s^2X,\ y=s^3Y\). The inner component is \(Y^2=1-X^3\). The outer one, with \(Z=y/x\), is \(Z^2=x(x^3-1)\). Each is a smooth elliptic curve. The connecting node on the marked base line has parameter \(s^2\), and the double cover ramifies on each side there because the separated cluster has odd cardinality. Étale locally its admissible cover has \(u=U^2,v=V^2,UV=s\), after absorbing units. This can also be seen by taking a square root of the units on the two sides of the annulus \(x\cdot(1/X)=s^2\), where the square class of the branch polynomial is \(x^3\). Thus the total stable special fibre consists of two elliptic components with one thickness-one node. The calculation works in every residue characteristic greater than 3, with thickness multiplied by the valuation of \(s\).

In this model the indicated one-forms specialize to nonzero regular differentials on complementary components. For the middle quadratic \(w_0w_1\) the outer restriction is \((dx)^2/(x Z^2)\) and the inner one is \(X(dX)^2/Y^2\). They have matching nonzero double-pole coefficients at the node. Multiplying this row by \(s\) would lose a basis vector. Regularity vertically follows from the displayed coordinates and horizontally from the smooth-fibre bases. Normality extends the sections across the node. On the two elliptic components the pure squares are independent of the middle quadratic, as is seen from its double pole. The limiting ranks are two and three by duality and Riemann–Roch on the stable fibre. Independence and base change give the claimed integral frames. At infinity use \(r=1/s,\ x=r^{-2}X,\ y=r^{-6}Y\). The old forms become \(r^4w'_0,r^2w'_1\) on the family with parameter \(r^6\). This gives the infinity row.

At \(s^6=1\), the two rational components meet at the three simple roots of \(x^3=1\). The local equation \(y^2=X(X-(\lambda-1))\), \(X=x^3-1\), gives thickness \(2v(\lambda-1)\) by completing the square. On either component the two one-forms are proportional to \(dx/(x^3-1),x\,dx/(x^3-1)\). Their three products restrict to the polynomials of degree at most two times a common differential. Their independence gives the two frames there as well. Consequently the divisor of the **rational** determinant frame has coefficients \(-1,+11\) at zero and infinity. Its degree is **10**, or \(5/3\) per degree on the original \(\lambda\)-line. [Earlier stable chart at one](astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L80-L103)

### From the degree to the archive metric

For algebraic \(s\) of bounded degree, away from the finitely many singular parameter values, the preceding calculation gives
\[
 \bar\kappa=\tfrac53 h(\lambda)+O(\log(2+h(\lambda))).
 \tag{1}
\]
Here \(h\) is absolute logarithmic Weil height. The comparison needs the determinant lattices and the growth of the specified metric. The following details give both.

* After stable reduction, relative duality, cohomology and base change identify the integral lattices with the two pushforwards in the table. In degree one use constancy of genus, and in degree two use \(H^1(2\omega)=0\). The determinant index computes their finite-place degrees. The archive's chart generator is the adjunction generator as in §5. Its section and degree identities give the same modules and independence of global frames. Stable reduction and relative ampleness supply the stable models required by the literal quantifiers. Extension multiplies integral degrees by its degree. Dividing by \([E:\mathbf Q]\) gives absolute height.
* At all good finite primes these are model metrics from the family. A finite set of exceptional residue characteristics changes the comparison with the height of \(\mathcal O(10)\) by \(O(1)\) uniformly, even for parameters approaching zero there. Here is the model comparison argument. Extend the characteristic-zero stable family over the entire parameter line as above. Take the closure of its graph in the product of the integral projective parameter line and the proper stack of stable genus-two curves. One can work on a proper generically finite cover carrying the family, by the stable reduction theorem for families, or use the graph stack. Over the characteristic-zero parameter line the pullback determinant line is \(\mathcal O(10)\). On a graph with residual automorphisms take a common power killing their characters, or take the cover with a chosen identification of the generic family. The generic-fibre isomorphism with the pullback of \(\mathcal O(10)\) and its inverse extend as homomorphisms after multiplication by a fixed nonzero integer. Indeed this is localization of sections of line bundles on a quasi-compact separated model, and one clears finitely many denominators. Every specialized stable fibre lifts to the comparison model after finite extension by properness and uniqueness of stable reduction. Evaluation bounds the ratio of the two integral lattices between that integer and its inverse in valuation, multiplied by the local ramification index. The normalized sum is bounded by a fixed multiple of its log. This argument uses stable determinant lattices on the compactified family, including at the cusps.
* At a complex node with smoothing parameter \(b\), the relative dualizing generator on the collar is \(du/u=-dv/v\). For a bounded linear combination of local stable frame sections in degree \(m=1,2\), its \(2/m\)-mass on the collar is \(O(1+|\log |b||)\), by integration of \(dA(u)/|u|^2\). On the compact parts of the normalization the masses stay bounded. There is also a uniform positive lower bound on the mass for vectors on the Euclidean coefficient unit sphere. Otherwise a convergent subsequence would give a nonzero limiting coefficient vector whose section vanishes on the smooth parts of every component, contradicting the verified independence. Homogeneity gives lower bounds for arbitrary vectors. Hadamard's inequality gives \(\prod_j\|\gamma_j\|\ge1\) when \(\det\gamma=1\), and the identity matrix gives the upper bound in the archive infimum. Thus the logarithm of the determinant norm, measured in a stable frame, is \(O(\log(2+|\log |b||))\). The archive integral agrees with this complex-curve integral by the change-of-variables formula for a nonconstant meromorphic coordinate, discarding its finitely many critical values and poles. Its measure multiplier 2 changes the normalized determinant difference by the constant \(-2\log2\), since the two values of \(nm\) are 6 and 2. For bounded-degree \(s\) the product formula bounds each \(|\log\operatorname{dist}(s,\text{cusp})|\) in a cusp chart by \(O(1+h(s))\). On the rest of the complex parameter line both norms are bounded. Finally \(6h(s)=h(\lambda)\), proving (1).

### The prime weights

Set \(K_0=\mathbf Q(\zeta_3)\), \(F=K_0(\lambda^{1/6})\) for \(\lambda\in K_0\). We use \(d=12\) in BMY for all these inputs. At a prime \(p\ge5\) of the rational base, \(K_0\) is unramified. In the formulas below \(k\) is a positive valuation over \(K_0\). Normalized sums over its primes use \(\log N\mathfrak p/[K_0:\mathbf Q]\).

* At \(\lambda=1\bmod\mathfrak p\), \(k=v(\lambda-1)\). The Kummer extension is unramified and the three nodes of thickness \(2k\) give a coefficient at most \(S(k)=\rho(2,3/(2k))\) before \(\epsilon\). In particular \(S(1)=16/9,\ S(3)=4/3\).
* At zero or infinity, \(k=|v(\lambda)|\). The tame ramification index is \(e=6/\gcd(k,6)\). Taking a sixth root of the unit causes at most unramified extension because 6 is invertible. On the stable model over the local base there is one node of thickness \(j=ek/6\). The normalized tame different contributes \(2(1-1/e)\), and summing the primes above the base prime contributes at most \(\rho(2,1/j)/e\). Put
\[
 W(k)=2-\{2-\rho(2,1/j)\}/e .
\]
In particular \(W(1)=35/18,\ W(3)=11/6\). For positive multiples of \(k\), \(e\) divides its old value and \(j\) is a multiple of its old value. Both \(W\) and \(S\) at those multiples are bounded above by the value at \(k\). At either kind of cusp the additional normalized \(\epsilon\)-cost is at most \(\epsilon\) per base prime. The definition of \(\tau\) only needs these explicit models as upper witnesses.
* Off these cusps the sextic and infinity charts are smooth, and the Kummer field is unramified. The contribution is zero. At 2 and 3 the inserted \(2g-2=2\) bounds \(\tau\). The normalized different exponent is bounded for extensions of degree at most 12, for instance by \(1+\log_p12\) using the Eisenstein different bound after the maximal unramified subextension. The normalized sum of prime log norms over \(p\) is at most \(\log p\). Thus both small primes cost \(O_\epsilon(1)\), even when they divide the input to arbitrarily high order. The single archive term contributes at most \(A(2,12,n)\) for \(1/(n+1)\le\epsilon\).

Take \(\lambda=-a/b,\ b/c,\ c/a\) in turn. Their differences from 1 are \(-c/b,-a/c,b/a\), respectively. Their heights are \(\log c+O(1)\) when the first fraction uses \(\max(a,b)\ge c/2\). Sum (1) and the third BMY bound three times. Each prime of \(abc\) costs at most \(16/9+2(35/18)=17/3\) before \(\epsilon\). This already gives \(17/15+\eta\) for every \(\eta>0\). The next calculation improves it. [Definition of \(\nu,\rho,\tau\)](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L238-L251)

## 3. A cubic Belyi map and the exact scope of its optimum

Take \(t=a/c,\ \zeta=\zeta_3\), and, over the **fixed** quadratic field \(K_0\), put
\[
 z=\frac{\zeta^2t+\zeta}{t+\zeta},\qquad \lambda=1-z^3 .
\]
The images of \(0,1,\infty\) under the first map are \(1,\zeta,\zeta^2\). The identity
\[
 (t+\zeta)^3-(\zeta^2t+\zeta)^3=3(2\zeta+1)t(t-1)
\]
shows directly that all three are simple preimages of the zero cusp, including the one at infinity on homogenization. The transformation has good reduction outside 3. The two remaining cusp preimages are \(z=0\), mapping with degree three to 1, and \(z=\infty\), mapping with degree three to infinity. Neither exceptional point is rational in the \(t\)-coordinate. Every primitive triple is therefore admitted.

Write \(H=\log c\). Functoriality of projective-line height gives \(h(z)=H+O(1)\) and \(h(\lambda)=3H+O(1)\), with absolute constants for these fixed maps. At the three marked preimages the union of prime supports away from 2 and 3 is precisely that of \(abc\). Its normalized weight is at most \((35/18+\epsilon)\log R\). At \(z=0\) the coefficient is at most \(S(3)=4/3\), and at \(z=\infty\) it is at most \(W(3)=11/6\). The normalized truncated count of the finite zeros of \(z\) and that of its finite poles are each at most \(h(z)\), by the product formula. We may use the two bounds even when primes above the same rational prime occur in both counts. Substituting in (1) gives
\[
 (11/6-2\epsilon)H
 \le (35/18+\epsilon)\log R+O(\log(2+H))+O_\epsilon(1),
 \qquad 11/6=5-4/3-11/6 .
\]
Absorb the logarithmic error into an arbitrarily small positive multiple of \(H\) plus a constant, and choose the archive index for that \(\epsilon\). The quotient of leading coefficients is **\(35/33\)**. This proves the claimed all-prime, all-triple bound. Its constant includes the BMY function and the metric comparison. The archive gives computability of its own function without a tower growth estimate.

**Exact method-specific floor.** Fix this genus-two family, its third BMY inequality, and the tame estimates \(S,W\) of §2. Allow every nonconstant rational change of parameter over a fixed number field. Charge each additional geometric cusp separately at its degree-one height bound after splitting the fixed cusp set. For a prescribed cusp above \(0,1,\infty\) on the original abc line, charge its truncated radical. This describes a class independently of the resulting exponent. It includes Belyi maps, power maps, arbitrary rational maps and their permutations.

For a ramification multiplicity \(m\) of the change of parameter,
\[
 S(m)\ge 2-2m/9,\qquad W(m)\ge 2-m/18,\qquad \max\{S(m),W(m)\}\le35/18.
\]
For the first two inequalities the curved branch is exactly the affine lower bound until the formula switches. On the other branch the remainders are \((2m-9)^2/(18m)\) for \(S\), and \((j-3)^2/(3je)\) for \(W\). If the degree is \(D\), Riemann–Hurwitz gives at least \(D+2\) geometric points above the three cusps, since the ramification elsewhere is nonnegative. Multiplicities over each individual cusp sum to \(D\). Thus the sum of **all** charged weights is at least
\[
 2(D+2)-(2/9+1/18+1/18)D=(5/3)D+4 .
\]
The determinant gives \((5/3)D\) per input height. Deduct the extra cusp weights. If the three protected weights are \(w_i\) (zero at an unrepresented mark), the remaining coefficient is at most \(\sum w_i-4\). A positive remaining coefficient therefore gives a radical slope at least \(w/(3w-4)\), where \(w=\max w_i\le35/18\). This function is decreasing on \(w>4/3\). Its minimum here is **\(35/33\)**, attained by the displayed cubic. The bound also survives positive weighted averaging of these certificates, by applying the sum inequality to the averaged weights. It does not impose conditions on other families, the other BMY inequalities, or joint arithmetic estimates of extra prime supports.

**Unrestricted lower endpoint.** A bound with fixed slope \(s<1\) and uniform constant contradicts the triples \(1+2^k=c\), since \(R\le 2c\) and \(c\to\infty\). Thus a genuine uniform rational abc slope has infimum at least 1. The interval \([1,35/33]\) leaves room for other covers. An arithmetic lower bound strictly above 1 would require triples defeating a uniform bound at some exponent strictly greater than 1. A lower bound for a specified proof method can instead be proved geometrically, as above. For example even the second inequality only gives a ratio after one proves the actual normalized discriminant growth of a chosen family. Simply varying \(g\) in \(4g+2\) does not determine that growth.

### A floor for an unbounded sequence of genera

For every odd \(r=2h+1\ge3\), take \(C_{\lambda,r}:y^2=(x^r-1)(x^r-\lambda)\), of genus \(g=r-1\). Write \(G=g-1=r-2\), \(L=2G\), and extend by \(\lambda=s^{2r}\). At \(s=0\) the inner chart \(x=s^2X,y=s^rY\) has normalization \(Y^2=1-X^r\). The outer chart has normalization \(Z^2=x(x^r-1)\), with \(Z=y/x^h\). Both components have genus \(h\), and they meet at one node of thickness one on the \(s\)-line. The odd cluster gives the same ramified double cover of the base node as in §2. At infinity the change of variables is \(x=u^{-2}X,\ y=u^{-2r}Y\) for \(u=1/s\). At each \(s^{2r}=1\) there are \(r\) geometric nodes of thickness two. These charts work away from the fixed primes dividing \(2r\).

Here are direct determinant degrees. Put \(w=dx/y\). The one-forms are \(x^j w\), \(0\le j\le r-2\). The quadratic forms are \(x^jw^2\), \(0\le j\le2r-4\), and \(yx^jw^2\), \(0\le j\le r-4\), with the last list empty for \(r=3\). At zero the exponents multiplying them to give integral frames are respectively
\[
 (r-2j-2)_+,\qquad (2r-2j-4)_+,\qquad(r-2j-4)_+ .
\]
These are their inner-chart pole orders truncated at zero. The outer-chart order is zero. Normality extends the resulting sections across the node. Vectors with zero correction are independent on the outer component, by the two function-field coordinates \(1,Z\) over the rational \(x\)-line. The remaining vectors specialize independently on the inner component, using \(1,Y\) over the \(X\)-line. At the \(r\)-node fibre the two rational components give the two signs of \(y=x^r-1\), which distinguish the two lists of quadratics. Dimensions and base change supply bases, as in genus two.

Summed over the appropriate \(j\), the zero exponents are \(h^2\) in degree one and \((r-2)(r-1)+(h-1)^2\) in degree two. At infinity the changes of the generic forms contribute \(r(r-1)\) and \(r(5r-9)\) before subtracting the same zero exponents. Accordingly the stable determinant difference has degree \(2r^2-8\) on the \(s\)-line. Its degree per original parameter height is \(K_r=r-4/r\). The normalized total boundary degree is \(B_r=2r+1/r\). The collar estimate and integral model comparison of §2 apply for each fixed \(r\).

Consider the rational changes of parameter and individual cusp charges defined above, with the same stable charts and tame field-discriminant estimate. At a preimage of multiplicity \(k\) the reciprocal thickness sum, after ramification \(e\) sufficient for the displayed stable model, is \(r/(2ek)\) over 1 or \(2r/(ek)\) over zero and infinity. Let \(b=r/2\) or \(2r\), respectively. The normalized charge is \(L(1-1/e)+\rho(g,b/(ek))/e\). The two branches of \(\rho\) give
\[
 L(1-1/e)+\rho(g,b/(ek))/e\ \ge\ L-\frac{G^2}{3b}k.
\]
On the branch \(3b/(ek)\le G\) the difference is \((Gek-3b)^2/(3be^2k)\); on the other branch it is zero. Thus the affine losses per multiplicity are \(4\alpha,\alpha,\alpha\), where \(\alpha=G^2/(6r)\), and \(L-6\alpha=K_r\).

For a degree-\(D\) rational map there are at least \(D+2\) distinct points above the three cusps. Their affine charges sum to at least \(K_rD+2L\). Write \(a_i\) for the affine loss at each of the three protected abc marks, using \(a_i=L\) for an unrepresented mark, and \(A=\sum_i a_i\). The actual extra cusp weights are at least their affine charges. Subtracting them from \(K_rD\) leaves a height coefficient at most \(L-A\). Meanwhile the three protected radical weights sum to at least \(3L-A\). For a positive remaining height coefficient the ratio is bounded by
\[
 \text{slope}\ \ge\ \frac{L-A/3}{L-A}
 \ \ge\ \frac{L-\alpha}{L-3\alpha}
 =\frac{11r+2}{9r+6}.
\]
Here \(A\ge3\alpha\), and the displayed function of \(A\) is increasing wherever \(A<L\). Using the average of the three protected weights proves the same floor for positive linear combinations of certificates. The floor is strictly increasing in \(r\); its derivative is \(48/(9r+6)^2\). At \(r=3\) it is \(35/33\), attained by the cubic. At \(r=5\) it is already \(19/17\). This proves an exact optimum of **\(35/33\) over the entire stated class**, including genera tending to infinity. Attainment of the displayed lower bound at individual \(r>3\) is a separate question.

The other printed inequalities can be compared on this class with the same termwise estimates. After multiplication by \(G/(2g+1)\), the fourth has discriminant coefficient \(L\) at \(\epsilon=0\) and the same prime charge \(\tau\) as the third. Its finite node height, per input \(h(\lambda)\), is at most \(G B_r/(2g+1)\) up to an additive bounded error. Indeed the total boundary on the stable-curve stack is the Cartier divisor with local equation the product of the node smoothing parameters. Pullback gives the stated degree on the \(s\)-line. The integral comparison of §2 applied to this divisor and its canonical section bounds discrepancies at the finitely many exceptional residue characteristics. At infinity the local height of an effective divisor with a bounded continuous metric is bounded below, so deleting its archimedean part gives this upper bound on the finite sum. The difference of the two leading height coefficients is strictly positive,
\[
 K_r-\frac{G B_r}{2g+1}=\frac{3(r-1)(r-2)}{r(2r-1)} .
\]
The first inequality's prime coefficient is at least \(\tau\), since \(1/m\le1\) for each thickness, \(\rho(g,s)\le3s\), and \(\tau\le L\). The second after the same rescaling charges \(L\) at every bad prime. Thus none improves this leading-coefficient calculation using the same witnesses, height bounds and termwise charges. The coarse single-cusp calculation from the second inequality alone has slope \((4r-2)/(2r)=2-1/r\). Other curve families, nonrational parameter curves and joint arithmetic information about several cusps remain outside the obstruction.

**Szpiro and Effective Mordell.** The archive BMY bound starts at genus two. Its genus-one local determinants do not instantiate that hypothesis. Even the improved all-prime consequence has a positive remaining slope margin and an unprescribed constant. Ordinary Szpiro requires a field inequality with a specified constant and a rational bound for the maximum of \(|c_4|^3,c_6^2,1728|\Delta|\). Sharp Szpiro adds the field \(j\) and generalized inequalities, rational Faltings height and all Tamagawa bounds. The established joint implication uses field **and** prescribed rational abc. Effective Mordell requires every plane presentation of genus at least two, every rational point in every degree, and two explicit powers of \(15\delta d\). A determinant estimate for the family above gives none of those literal whole-file arrows. Their implication from full BMY remains open here. [Ordinary Szpiro](../../statements_only/statements_only/SzpiroConjecture.lean#L175-L191) · [Sharp Szpiro](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L236-L251) · [Effective Mordell](../../statements_only/statements_only/EffectiveMordell.lean#L47-L52)

## 4. One class-field clause and the 41-file graph

Let \(C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6)\) and \(\theta=1/(g+1)\). Write \(U\) for the **refined** unramified-outside clause with this \(C\), for all \(d,g,m\), \(m>0\). All counts are of embedded subfields of one fixed algebraic closure, as printed. Then
\[
 \boxed{\quad \text{ClassGroupsAndFields.Statement}\ \Longleftrightarrow\ U .\quad}
\]
The forward arrow is projection. The proof back gives exact constants throughout. [Embedded-field index and coarse counts](../../statements_only/statements_only/ClassGroupsAndFields.lean#L30-L68) · [Refined clauses and endpoint](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L138)

1. A fixed absolute discriminant \(D\) restricts the support to \(D\), so monotonicity of finite set cardinality gives multiplicity with \(C(d,g)D^\theta\). Taking \(a=1\) in Malle gives the nearly-linear clause once Malle has been proved. Alternatively sum the fixed-discriminant counts for \(1\le D\le\lfloor X\rfloor\).
2. For a field satisfying the Malle index condition \(a\ge1\), every ramified prime \(p\) has \(v_p(|D|)\ge a\), including wild primes. Take inertia \(I\) in the normal closure on the \(d\) embeddings. Some \(\sigma\in I\) acts nontrivially, and its literal permutation index is \(d-\#\langle\sigma\rangle\text{-orbits}\ge a\). The orbit partition for all of \(I\) is coarser. Thus \(a\le d-\#I\text{-orbits}=\sum_{v\mid p}f_v(e_v-1)\le v_p(|D|)\), using the local different bound. The identity follows by decomposing embeddings over each completion into \(f_v\) inertia orbits of size \(e_v\). Galois automorphisms in the normal closure lift to the algebraic closure as required by the source. Hence \(m=\operatorname{rad}D\le X^{1/a}\). With \(Y=X^{1/a}\), sum \(U(d,g,m)\) over \(1\le m\le\lfloor Y\rfloor\). The union is finite and its cardinality is at most \(C(d,g)Y^{1+\theta}\le C(d,g)X^{1/a+\theta}\). The trivial unramified support \(m=1\) is included. There is no rounding multiplier.
3. For \(K\) of degree \(d\), fix an embedding, and let \(A=\mathrm{Cl}(\mathcal O_K)\). The elementary divisor theorem gives \(|A[l]|=|\operatorname{Hom}(A,\mathbf Z/l)|\). For each \(h\mid l\), the maps with image of order \(h\) have \(\varphi(h)\) choices for each kernel. By the Hilbert class field theorem such kernels give distinct **embedded** cyclic unramified extensions of \(K\) of degree \(h\). Their absolute degrees are \(dh\) and they are unramified outside \(|D_K|\), by transitivity of unramifiedness. This also accounts for \(h=1\). Consequently
\[
 |A[l]|\le \sum_{h\mid l}\varphi(h) C(dh,g)|D_K|^\theta
 \le l C(dl,g)|D_K|^\theta\le C((d+1)l,g)|D_K|^\theta.
\]
The last inequality uses an increase of at least \(l\) in the integer seed and \(T_5(u+1)\ge2T_5(u)\). The exact printed torsion constant pays for generators of a given cyclic quotient, also for composite \(l\).
4. For the sixfold block, \(d\le g\) and in the torsion clause \(l\le g\). Every needed first argument of \(C\) is at most \(k=g(g+1)\) for \(g\ge1\). Taking one logarithm of the refined seed gives \(7(k+4)^4+6\log_2(g+1)\le(g+2)^{27}\). One certificate expands \((g+2)^{27}-7(k+4)^4-6g\) at \(g=1+x\) and gets positive coefficients. Hence \(C(k,g)\le T_6((g+2)^{27})\). Degree zero supplies no number field and the torsion range at \(g=0\) is empty. The fivefold constant is the stronger, **smaller** one in the required range.

This is a one-element generating subset of the ten clauses. Its cardinality is minimal among nonempty subsets. An absolute logical lower bound excluding the empty subset would require a nonderivability theorem or a specified proof system. The proof supplies a single sufficient counting principle. The formerly documented three-clause presentation follows by the same inclusion and restriction arguments. [Previous projections and tower domination](../lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean#L67-L211)

**Ordered-pair audit.** The predecessor supplies twelve whole-file unary or joint rules. The verifier builds all \(31\cdot30=930\) ordered distinct-root pairs from the authenticated member names, computes the full closure for each source, and checks each target. No distinct root is reached. The two-source edges require both premises. The unary graph has 40 components including the mutually reachable plane-Mordell pair. Exactly 31 components remain unreachable from their entire complement; taking one representative of each reaches all 41. This proves minimality for those rules. The hypothetical literal Sharp Mordell arrow gives 30. A clause collapse, a new exponent for abc and a comparison of sheaves each leave that graph calculation at 31. The option \(\texttt{--pairs}\) emits the complete ordered-pair table. [All rules and named generators](astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L117-L145) · [Full literal census](astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L273-L320)

| Quantitative candidate | Exact comparison or remaining literal obligation |
|---|---|
| EffectiveSubspace to EffectiveRoth | Already \(d=3,n=0\) gives target base-two exponent \(2^{64}3^5\). Even the idealized least rank-two source frame with two independent forms, field degree one and source parameter zero has exponent at least \(80^{76}>2^{64}3^5\). Passing to a splitting field costs more. Empty-support Ridout has a larger cutoff as well. Quadratic Roth has the separate elementary proof. [Subspace](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68) · [Roth](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) |
| UniformMordellCountSharp to UniformMordellCount | The identical point type and \(A_{11}(b+5)\le A_{4b+21}(b+5)\le J^{[16]}(b\mapsto A_{4b+21}(b+5))(b)\) give the existing full arrow R5. Ordinary count is already outside the root set. [Sharp count](../../statements_only/statements_only/UniformMordellCountSharp.lean#L89-L114) |
| EffectiveMordellSharp to EffectiveMordell | The all-degree \(H\)-coefficient \(\delta^{2^{420}}\) exceeds \((15\delta d)^{2\cdot10^9d}\) already at \(d=1,\delta=5\). Its special smooth-plane and superelliptic hypotheses cover particular presentations. Conversely the crude all-degree bound does give the ordinary height clause for \(d\ge2^{420}\), since \(1+\log d\le2d\), \(\log|D|/d\le\log|D|\), and the two printed ordinary powers absorb respectively \(\delta^{2^{420}}\) and \(\delta^{2^{420}}(2d)^{2^{55}}\). The plane-genus equivalence is classical. Small degrees in the unrestricted singular-plane case are outstanding. [Sharp clauses](../../statements_only/statements_only/EffectiveMordellSharp.lean#L73-L122) · [Ordinary endpoint](../../statements_only/statements_only/EffectiveMordell.lean#L98-L107) |
| AbcInequalityFields to AbcInequalityRationals | At \(F=\mathbf Q\) the three printed additive bounds have minimum \(T_2(2^{16}(n+2))\). Indeed the other seeds include \(24^{160}(n+2)^2\); the root discriminant is zero and \(1+\log1=1\). This minimum strictly exceeds \((\log2)T_2(12n+90)\). Relative abc gives the fields file already. [Three field clauses](../../statements_only/statements_only/AbcInequalityFields.lean#L57-L85) |
| Sharp Mordell, Vojta, BMY to rational abc or Szpiro | §1 has a scalar countermodel and the finite arithmetic residue. Vojta's direct divisor specialization has exceptional points and a free constant. §§2–3 give the BMY exponent and its restricted optimization. The joint Szpiro rule still requires both literal abc inputs. [Older arithmetic specializations](astra_w17_41file_root_dag_bmy_and_tower_forensics.md#L148-L152) |

For completeness, the following are the target obligations retained by the ordered-pair screen. This states what was checked for mathematical transport beyond closure. A shared noun or a negative entry in a finite graph cannot establish nonderivability in mathematics.

| Remaining target roots | Specific endpoints checked for incoming implications |
|---|---|
| AbcInequalityRelative, ArtinHolomorphy, ExtendedRiemannHypothesis | Relative base discriminant and both all-field slopes; individual entire Artin factors with ramified inertia; all requested zeros. The Artin-to-Dedekind arrow establishes the zeta quotients only. |
| BogomolovMiyaokaYau, SharpMordellConjecture, VojtaConjecture | Two framed determinants and four inequalities; both height families, comparisons and diagonal constants; both Vojta degree regimes with their exceptional loci and modulus. The local chart coincidence proves a shared predicate. |
| BombieriLangConjecture, BombieriLangHeights, UniformBombieriLang | Generated-field logarithmic finiteness and hyperbolicity; equations, forms and a partial-recursive height search; uniform field-rank cutouts with point counts. E08 reaches the hypersurface conjunction. |
| ClassGroupsAndFields, EffectiveShafarevich, ShafarevichVarieties | The single \(U\) for every degree and exponent; a plane equation of degree \(8g-8\) and prescribed total coefficient height for every good-outside curve; varieties, hypersurfaces and rigidity counts with bounded models. |
| EffectiveFaltingsCosets, EffectiveMordell, EffectiveMordellSharp, UniformMordellCountSharp | Sized coset lists with uniform coefficients; both ordinary plane assertions; sharp special classes and all-degree Siegel; row-11 count together with the row-18 model assertion. The four previously derived ordinary endpoints keep their registered status. |
| EffectiveRoth, EffectiveSubspace, FourTermEquation, ErdosSzemeredi | The printed one-real-root cutoff; every nonzero qualifying vector over every number field with bounded normal; every coefficient tuple and allowed exponent \(N\ge7,\ N\ne8\); three-set expansion at the ninefold tower. The prior many-fold implication is internal. |
| FueterPolyaConjecture, PolynomialValues | All five packing/injectivity clauses, including the signed integer and rational obstructions; Landau-few image sizes and sector classification. A single rational injectivity bound only closes FueterPolyaExplicit. |
| HeightConjecture, LangSilvermanConjecture, TorsionConjecture, SerreUniformityQuestion | Stable/Néron equality and slope sharpness; canonical regulator bounds for generated subgroups; CM-fixed torsion in every dimension at its degree polynomial; all elliptic image bounds, including the independent rational cutoff. |
| SkolemProblem, SkolemPositivity | Zero periods, explicit cutoffs and simple signs; effective dominant-part signs for polynomial-coefficient progressions and restricted decision procedures. Qualitative existence does not supply the printed zero threshold. |
| ZilberPinkConjecture, ZilberPinkHeights | Pure and mixed well-definedness, atypical finiteness and arbitrary weight cutouts; integral models, their heights and all-model bounds. Bounded integral heights alone do not construct all of the former file's hulls. |

The remaining named root, rational abc, is tested in §1 and §3. Among all these targets the documented minimum is 31. Absolute pairwise independence and the unrestricted minimum are open.

## 5. Closed nodes and vertical valuations measure different quotients

Let \(R\) be a DVR with fraction field \(K\). Let \(F=K(C)\) be a generically smooth curve function field. All images below are in \(\Omega^1_{F/K}\). For a relative plane chart \(B=R[u,v]/(f)\), adjunction gives the dualizing generator \(\vartheta=du/f_v=-dv/f_u\). The determinant in the archive has the test polynomial first, so
\[
 D(g)=g_u f_v-g_v f_u,\quad dg=D(g)\vartheta,\qquad
 M_B=(f_u,f_v)\vartheta,\quad \omega_{B/R}=B\vartheta .
\]
For a relative complete intersection use the signed maximal minors in place of the two partials. Thus \(\omega/M\) is measured by the Jacobian ideal \(\operatorname{Fitt}_1\Omega^1_{B/R}\). The literal \(\texttt{IsDualising}\) is a predicate on a derivation, and the literal \(\texttt{IsGenerator}\) additionally requires a nodal chart. Adjunction provides the sheaf interpretation on the indicated local complete intersections. A proper normal model with a multiple special fibre need not be a BMY \(\texttt{IsModel}\). [Two literal chart predicates](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L103-L111) · [Model and generator](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L135-L160)

**The split node.** For \(uv=\pi^m\) at its closed node, \(\vartheta=du/u=-dv/v\), \(D(u)=u,\ D(v)=-v\), and
\[
 0\longrightarrow (u,v)\vartheta\longrightarrow B\vartheta
 \longrightarrow R/(\pi^m)\longrightarrow0.
\]
This has length \(m\) over the local ring and over the base in the rational split chart. On the minimal multiplicative Weierstrass chart the invariant differential is a unit multiple of the adjunction generator. Thus \(B\omega_{\min}=\omega_{B/R}\) there. On a regular polygon each thickness is one and the sum is \(m\). Étale change preserves these statements in geometric residue units. BMY's geometric node sum contributes \(m\log N\mathfrak p\) for one such node.

At either **vertical component DVR** of this chart, \(u\) or \(v\) is a unit, the fibre has multiplicity one, and
\[
 W\omega_{\min}=M_W=\Lambda_W^{\rm true}=\omega_{W/R}.
\]
All the pairwise colengths there are zero. In fact the chart is smooth at the generic point of the component, and its uniformizer can be chosen to be \(\pi\), with \(d\pi=0\). The same calculation applies to a descended component of the nonsplit chart. For a genus-two curve an elliptic invariant differential is unavailable; the comparison line is the specified regular local frame.

**Counterexample to the proposed same-stalk length zero.** At the two-dimensional closed node \(B\), the definition \(B\,d\log(F^\times)\) already contains \(du/u\). More strongly it contains
\[
 d\log(u+v)=\frac{u-v}{u+v}\,\vartheta .
\]
At a horizontal prime dividing \(u+v\), \(v=-u\) and \(2u\) is nonzero generically in characteristic zero. The coefficient has a pole. Infinitely many choices \(u+av\) for distinct base units give distinct horizontal prime supports in characteristic zero over the arithmetic DVRs here. A finite fractional \(B\)-module cannot have these poles. Thus the full closed-stalk log span contains the dualizing line strictly, and its quotient by \(M_B\) does not have finite length. A boundary log structure allowing only vertical poles gives \(B\vartheta\) on this standard split chart and hence quotient length **\(m\)** by \(M_B\). Neither interpretation gives the requested simultaneous \(m\) and zero at one stalk. The divisorial zero-jump result resolves precisely the multiplicative blind spot described in the earlier assessment. [Divisorial logarithmic identity and multiplicative diagnostic](fable_deliberation_w17_anchor_lemma_lambdaw_and_z5.md#L54-L60) · [Thickness sum](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L211-L251)

**The nonsplit node at 277.** Use \(f=y^2+(x^3+x^2+x+1)y+x^2+x\). Modulo 277 the reduced Gröbner basis of \(f,f_x,f_y\) is \((x-22,y-101)\). The tangent quadratic is \(120X^2+112XY+Y^2\). Its discriminant is \(153\bmod277\) with \(153^{138}=-1\bmod277\). The point is rational and its two tangents split over the unramified quadratic extension. Moreover \(f(22,101)=277\cdot4106\) with \(277\nmid4106\). Thus the total local ring is regular with maximal ideal \((X,Y)\) and \(277\in(X,Y)^2\). The invertible Hessian shows \((f_x,f_y)=(X,Y)\) by Nakayama. With \(\vartheta=dx/(2y+x^3+x^2+x+1)\), the cokernel at the closed point is \(\mathbf F_{277}\) of length one. At the multiplicity-one vertical DVR all four local frames as above coincide. Each of these assertions descends, including the length. Use of the finite residue field counts one geometric node, not two branches. [Previously audited equation and node](opus_audit_w17_6p1.md#L102-L117)

There is a further distinction over the nonsplit residue field. In this **original closed local ring** \(B\) at 277,
\[
   (B\,d\log F^\times)\cap\omega_{B/R}=M_B,\qquad
   \ell_B(\omega_{B/R}/M_B)=1,\qquad
   \ell_B((B\,d\log F^\times)/M_B)=\infty.
\]
Indeed \(B\) is a regular local ring and hence factorial. Its special fibre is locally integral, since its tangent cone is an irreducible quadratic. The only vertical prime element is 277 up to a unit, and its relative differential vanishes. For each horizontal prime element \(q\), write \(dq=D(q)\vartheta\). Then \(q\nmid D(q)\): at its generic point the characteristic-zero curve is smooth, \(q\) is a uniformizer, and the residue extension is separable. The conormal sequence identifies \(dq\) with a basis there. Factor the finitely many arguments in any sum of logarithmic derivatives into primes and units. If its total coefficient of \(\vartheta\) is integral, reducing at \((q)\) forces the coefficient of \(D(q)/q\) to be divisible by \(q\). All horizontal denominators cancel individually, leaving ordinary differentials. Conversely \(da=a\,d\log a\) for \(a\ne0\). A single horizontal prime already gives a nonzero localized quotient in height one, which proves infinite length. Thus neither the dualizing line nor the full logarithmic span contains the other at this nonsplit closed point. For these genus-two local comparisons the reference regular frame is \(\vartheta\). The normalization by an elliptic minimal Weierstrass form applies to the elliptic examples.

### Factorization on every vertical divisor

Let \(W=\mathcal O_{\mathcal X,V}\) be a vertical divisorial DVR on a normal arithmetic model of relative dimension one, essentially of finite type as above. Write \(P=(\varpi)\), \(e=\operatorname{ord}_V(\pi)>0\). In rank one set \(M_W=\operatorname{im}\Omega^1_{W/R}\) and \(\Lambda_W=\sum_{f\ne0}W\,df/f\). The identity \(f=\varpi^k u\) for \(u\in W^\times\) gives \(\Lambda_W=M_W+W\,d\log\varpi\), and \(\varpi\,d\log\varpi\in M_W\). Also \(e\,d\log\varpi=-d\log(\pi/\varpi^e)\in M_W\). It follows that \(\ell_W(\Lambda_W/M_W)\in\{0,1\}\) and is zero for \(e\) a residue-field unit.

The morphism at this regular local point is locally a complete intersection, by presenting it inside a smooth ambient over the regular base and using regularity of the quotient. Its ordinary image is \(J\omega_{W/R}\), where \(J=\operatorname{Fitt}_1\Omega^1_{W/R}\). If \(e>1\) the fibre \(W/\pi W\) is nonreduced, the morphism is nonsmooth and \(J\subseteq P\) by the flat complete-intersection Jacobian criterion. Hence \(\varpi^{-1}M_W\subseteq\omega_{W/R}\). For \(e=1\) the logarithmic and ordinary images coincide already. This proves canonically
\[
 0\longrightarrow\Lambda_W/M_W\longrightarrow\omega_{W/R}/M_W
 \longrightarrow\omega_{W/R}/\Lambda_W\longrightarrow0 .
 \tag{2}
\]
In particular the middle length is \(\operatorname{ord}_V J\). The reference lattice \(W\omega_{\min}\) for an elliptic curve requires an additional choice of base normalization. Writing each of the three modules as \(P^b\omega_{\min}\) records that choice and recovers every pairwise index by subtraction. The exact sequence requires no universally fixed inclusion of the reference lattice. Properness alone supplies neither a fourth elliptic frame in higher genus nor a closed-point version of (2).

### Horizontal residues at a regular closed point

There is a second exact sequence that explains the nonsplit computation and specifies the boundary. Let \(B\) be any regular two-dimensional local ring on the model, whose generic fibre is smooth over the characteristic-zero fraction field. Write \(H\) for the horizontal height-one primes of \(B\). For each height-one prime choose a generator \(q\), possible since \(B\) is factorial. Set
\[
 M_B^{\rm vert}=M_B+\sum_{q\mid\pi}B\,d\log q,\qquad
 \Lambda_B=B\,d\log F^\times .
\]
Then
\[
 \boxed{\quad
 0\longrightarrow M_B^{\rm vert}\longrightarrow\Lambda_B
 \xrightarrow{(\operatorname{res}_q)_{q\in H}}
 \bigoplus_{q\in H}B/(q)\longrightarrow0,\qquad
 \Lambda_B\cap\omega_{B/R}=M_B^{\rm vert}.\quad}
 \tag{3}
\]
At a horizontal \(q\), the residue of \(a\,d\log q\) is the image of \(a\) in \(B/(q)\subset\kappa(q)\) because the smooth characteristic-zero generic curve has separable closed points. The other prime generators are units there and have regular logarithmic differentials. This proves surjectivity by lifting each coefficient of a finitely supported tuple. Factoring the arguments of all logarithmic derivatives in \(B\) proves that a zero-residue form has only vertical logarithmic terms plus ordinary differentials, as in the calculation at 277. Conversely \(d\log q\) for a vertical \(q\) is regular in the dualizing frame at \((q)\) by (2), and at every other height-one prime because \(q\) is a unit there. The invertible dualizing module is the intersection of its height-one localizations by normality. This proves both assertions and shows independence of the chosen prime generators. On the regular split chart \(uv=\pi\), the vertical span adds \(d\log u=\vartheta\). At 277 its only vertical generator is \(d\log277=0\). Formula (3) explains the two different intersections in the original local rings. At a contracted split node of thickness \(m>1\) the explicit chart calculation applies without factoriality.

For a **normal** closed local ring \(B\) the local divisor class group gives the precise obstruction to surjectivity on horizontal residues. Put \(Q=\mathrm{Cl}(B)/\langle[V]:V\text{ vertical}\rangle\) and let \([D]\) denote a horizontal prime's class in \(Q\). There is an exact sequence
\[
 0\longrightarrow\Lambda_B\cap\omega_{B/R}\longrightarrow\Lambda_B
 \xrightarrow{\mathrm{res}}\bigoplus_{D\in H}B/D
 \longrightarrow (B\otimes_{\mathbf Z}Q)\big/
            \sum_{D\in H}D\,(1\otimes[D])\longrightarrow0. \tag{4}
\]
Indeed projecting principal divisors onto the horizontal primes gives the exact presentation \(F^\times\to\mathbf Z^{(H)}\to Q\to0\). Tensor with the additive group of \(B\) and reduce the \(D\)th coefficient modulo \(D\). The first image consists exactly of the vectors \((\bar a_D\,\operatorname{ord}_D f)_D\) and their sums, which are the residues of \(a\,d\log f\). The last cokernel is the displayed quotient by the images of the coefficient ideals. Each logarithmic sum has at most simple poles horizontally. A zero residue at such a prime is equivalent to regularity there. At every vertical height-one prime (2) already gives regularity. A normal arithmetic surface is Cohen–Macaulay and its canonical module is reflexive, so membership in the relative dualizing module follows from these height-one localizations. This proves exactness on the left as well.

For the contracted split chart \(B[1/\pi]\) is a localization of \(K[u,u^{-1}]\), so \(Q=0\) by the same divisor presentation. The closed-point calculation \(\vartheta=d\log u\) identifies the kernel in (4) with \(B\vartheta\). Thus **for every thickness \(m\)** the full quotient \(\Lambda_B/\omega_{B/R}\) is \(\bigoplus_{D\in H}B/D\), alongside \(\omega_{B/R}/M_B\simeq R/(\pi^m)\). At the closed point at 277, (3) instead identifies \(\Lambda_B/M_B\) with its horizontal residue sum. These quotients specify all four modules in the local reference frames above.

## 6. Trace-dual calculation on the five specified wild models

Work over \(\mathbf Q_2\), with \(w(2)=1\) and normalized integral order \(e w\). Use the exact one-prime normalizations of the dyadic classification. Write \(x=d+r,\ y=z+s_0d+t_0\); the translated equation and invariant derivation are
\[
 z^2+(ld+m)z=d^3+nd^2+pd+q,\quad
 Dd=2z+ld+m,\quad Dz=3d^2+2nd+p-lz,\quad df=(Df)\omega_{\min}.
\]
For a quadratic key put \(T=d^2+(2nd+p)/3\). For a linear key take \(T=d\). The triple of weights is \(u=w(d),v=w(z),h=w(T)\). With \(h=A/B\) in lowest terms, the base parameter is \(q_0=T^B/2^A\). The prime is the unique extension of the generic dyadic prime on the \(q_0\)-line. We compute the dualizing stalk on this normalization, keeping the original \(\omega_{\min}\). [Classification and weights](astra_w17_complete_dyadic_p2_classification.md#L24-L54) · [Valuation basis and normal model](astra_w17_complete_dyadic_p2_classification.md#L154-L185)

| Curve | \((r,s_0,t_0)\) | \((l,n,m,p,q)\) | \((u,v,h)\) | Key |
|---|---:|---:|---:|---|
| \(E_1:y^2=x^3-x\) | \(43,1,44\) | \(2,128,88,5458,77528\) | \(1/2,5/4,17/8\) | quadratic |
| \(E_0:y^2=x^3-2x\) | \(0,0,0\) | \(0,0,0,-2,0\) | \(1/2,5/4,5/2\) | quadratic |
| \(E_*:y^2=x^3+2x+2\) | \(0,1,0\) | \(2,-1,0,2,2\) | \(1/2,3/4,13/8\) | quadratic |
| \(E_2:y^2=x^3+4x\) | \(2,0,4\) | \(0,6,8,16,0\) | \(7/4,9/4,7/4\) | linear |
| \(E_{8,1}:y^2=x(x-8)(x+1)\) | \(24,1,24\) | \(2,64,48,1336,9024\) | \(3/2,5/2,7/2\) | quadratic |

**Result.** Each entry in the four module columns is the integer \(b\) in \(P^bW\omega_{\min}\). A smaller exponent means a larger lattice. In particular the two last columns below are actual lengths over \(W\), while the scalar logarithmic denominator in base units is \(b_{\log}/e\).

| Curve | \(e\) | Function-field degree \(N\) over \(K(q_0)\) | Residue degree \(f=N/e\) | Different exponent | Reference | \(b_M\) | \(b_{\log}\) | \(b_\omega\) | \(\ell(\Lambda/M)\) | \(\ell(\omega/M)\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(E_1\) | 8 | 32 | 4 | 41 | 0 | 7 | 7 | −10 | 0 | 17 |
| \(E_0\) | 4 | 8 | 2 | 15 | 0 | 5 | 5 | −6 | 0 | 11 |
| \(E_*\) | 8 | 32 | 4 | 41 | 0 | 7 | 7 | −10 | 0 | 17 |
| \(E_2\) | 4 | 8 | 2 | 14 | 0 | 5 | 5 | −1 | 0 | 6 |
| \(E_{8,1}\) | 2 | 8 | 4 | 5 | 0 | 2 | 2 | 0 | 0 | 2 |

Thus \(M=\Lambda\subset W\omega_{\min}\subseteq\omega\) in all five rows. The successive colengths from \(M\) through the reference to \(\omega\) are respectively \((7,10),(5,6),(7,10),(5,1),(2,0)\). The last curve exhibits equality of the reference and dualizing stalks together with a nonzero logarithmic denominator.

**Integral basis.** On the generic base DVR \(A_0=\mathbf Z_2[q_0]_{(2)}\) consider \(b'=T^i d^j z^k\), with \(0\le i<B,\ k=0,1,\ j=0,1\) for a quadratic key, and \(j=0\) otherwise. The weights are \(v_{ijk}=ih+ju+kv\). The \(T^i\) form a Gauss basis over \(K(q_0)\) by their distinct value cosets. In the quadratic-key rows the first initial equation has \(\operatorname{in}(d)^2=\operatorname{in}(2)^{2u}\) with \(2u\) odd. Even when value cosets coincide this is irreducible in the graded fraction field \(\mathbf F_2(\operatorname{in}(2),\operatorname{in}(T))\). Put \(\operatorname{in}(2)=S^2,\ X=\operatorname{in}(T)\). The second initial equations in rows \(E_1,E_0,E_*,E_{8,1}\) have respective forms
\[
 Z^2=S^5,\quad Z^2=S^5,\quad Z^2=S^3,\quad
 Z^2+S^5Z=S^3X .
\]
The first three have an odd exponent, and the last has a simple pole at infinity in \(X\) after division by \(S^{10}\), which an Artin–Schreier difference cannot have. For \(E_2\) the initial equation is \(Z^2=\operatorname{in}(2)X^2\) over the original Gauss field. These certificates prove irreducibility and the minimum rule on the displayed basis for every prolongation. The monic equations have exactly the degrees used, hence determine the unique extension. The integral basis of \(W\) over \(A_0\) is
\[
 b_{ijk}=2^{-\lfloor v_{ijk}\rfloor}T^i d^j z^k .
\]
Indeed the coefficients in \(K(q_0)\) have integer value. The minimum rule forbids cancellation of the lowest terms, so all coefficients in this normalized basis must be integral for an integral element. Its value residues \(0,1/e,\ldots,(e-1)/e\) each occur \(f\) times.

**Ordinary and logarithmic indices.** The ordinary image is generated by \(Dq_0\) and \(Db_{ijk}\) in the minimal frame, since ordinary differentials of coefficients in \(A_0\) are generated by \(dq_0\). For a normalized basis element the derivative value is
\[
 \{v_{ijk}\}+w(i(DT)dz+j(Dd)Tz+k(Dz)Td)-h-u-v ,
\]
where \(d,z\) inside the parentheses are functions. Each value is computed by the two monic divisions, followed by the Gauss minimum. The same computation on normalized monomials of value zero, together with the base unit \(q_0\), attains the displayed minimum in each row. For any one of the monomials of value \(1/e\), adjoin its logarithmic derivative as in (2). The minimum stays the same. The verifier computes both minima independently and checks the initial polynomials from the translated equations. The nonzero wild costs on these normalizations are the positions of **both** \(M\) and \(\Lambda\) relative to \(W\omega_{\min}\). Other maximizing divisors on the same elliptic curve can have a one-step logarithmic jump. [Earlier distinct-divisor controls](astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L47-L78)

**Dualizing index.** The monic order on the unnormalized basis is an iterated monogenic complete intersection. Its trace-dual generator relative to \(A_0\) is \(1/J\), with
\[
 J= B T^{B-1}T'(d)(2z+ld+m)=2^A Dq_0 .
\]
For a monic separable generator the power-basis codifferent is the inverse polynomial derivative, and trace transitivity multiplies these generators. Thus the discriminant exponent of the original order is \(N w(J)\). Division by the indicated powers of 2 in the integral basis subtracts \(2\sum\lfloor v_{ijk}\rfloor\) from it. Consequently the different exponent of \(W/A_0\) is
\[
 d_{\rm diff}=\big(N w(J)-2\sum\lfloor v_{ijk}\rfloor\big)/f .
\]
This uses only finite separability in characteristic zero and the trace pairing. It includes the inseparable residue extensions in the table. Finite duality gives \(\omega_{W/\mathbf Z_2}=\mathfrak D^{-1}W\,dq_0\). Its exponent in the original differential is \(e w(Dq_0)-d_{\rm diff}\). Summing the fractional parts by value coset simplifies this to the formula, with \(I=1\) for a quadratic key and 0 for a linear key:
\[
 \boxed{\,b_\omega=1+e(v+Iu-h-1)\,}.
\]
Indeed the sum of the original weights is \(N((B-1)h+Iu+v)/2\) and the sum of their fractional parts is \(f(e-1)/2\). These two evaluations of \(b_\omega\) agree in every row. The nonreduced multiplicities \(e>1\) preclude applying BMY's stable nodal-model inequalities to these wild special fibres; the relative dualizing stalk itself exists and is computed by finite duality.

## Gate C strength ledger

| Scope and anchor | Exact logical relation | Result or residual |
|---|---|---|
| Universal rational arithmetic, ANCHOR-ABC | BMY.Statement \(\Rightarrow\) every-rational-triple bound of slope \(35/33+\eta\) | New determinant and cubic transfer. The literal infimum and prescribed intercept remain open. |
| Universal marked heights, ANCHOR-ABC | SharpMordell.Statement \(\Rightarrow\) all \(1+1/(s+1)\) slopes at the stated row-16 intercept | Exact scalar envelope intercept and a positive gap on both stated radical domains. Arithmetic finite tests remain. |
| Universal field counting | ClassGroupsAndFields.Statement \(\Leftrightarrow U\) | Class field theory and the inertia orbit inequality derive nine printed clauses from one. This is an internal theorem. |
| Universal vertical local algebra, OBL-Z1-LATTICE and ANCHOR-GEOM | ZFC \(\Rightarrow\) (2) and the trace-dual formula for the stated valuation-basis models | Two distinct lengths and the additional reference-line index are computable. |
| Concrete geometric benchmarks | ZFC \(\Rightarrow\) the \(I_m\), 277 and five wild tables | A split node's closed-point length is \(m\); logarithmic jump zero on each specified multiplicity-one component. Wild dualizing colengths are \(17,11,17,6,2\). |
| Concrete numerical/graph benchmarks | ZFC \(\Rightarrow\) sharp \(35/33\) in §3's class and minimum 31 in the twelve-rule graph | The cubic attains the optimum over all the odd-degree double covers in §3. The graph has a matching generating set. |

**Foundational Leverage.** The adjunction map \(df=(Df)\vartheta\) computes nodal thickness and wild vertical indices, and its global determinant on the genus-two family supplies a rational height that can be compared with the same nodes' reciprocal-thickness weights.

## List B — high-impact load-bearing claims

1. The stable determinant has degree 10 on the sixth-root parameter line. The cubic sends all three marked rational points to simple preimages of the weak cusp and yields \(35/33+\eta\) for every primitive triple under BMY.
2. Across the entire odd-\(r\) family the bound \((11r+2)/(9r+6)\) is strictly increasing. Riemann–Hurwitz proves that \(35/33\) is the exact floor for the rational reparameterizations and the termwise estimate in §3.
3. The marked line pays exactly \(\log R\), has height \(\log c\), and has cubic mass \(I/(abc)^{2/3}\). Its direct intercept gap is \(G_n>0\).
4. The refined unramified-outside clause implies all nine others at the printed constants, including arbitrary composite torsion order and wild ramification.
5. The four-lattice comparison gives (2) at vertical divisors and a closed-stalk counterexample at every split arithmetic node. Equations (3)–(4) give the horizontal residue quotient and its class-group obstruction. At 277 the closed logarithmic span intersects the dualizing line in the ordinary image. On the five specified normalizations the trace different gives the full four-lattice table.
6. The 31 root representatives generate all 41 under the twelve documented rules; every one of the 31 components is forced there.

## List A — technical uncertainties and open questions

1. Does a different family or a joint arithmetic estimate for extra cusps reduce the unrestricted BMY slope infimum from the interval \([1,35/33]\) to 1? Even that would leave the prescribed intercept to control.
2. Does the complete Sharp Mordell statement force all the finite integer tests in §1? Their universal truth is the unresolved part of the suggested arrow.
3. Does BMY give either complete Szpiro statement, the full ordinary Effective Mordell statement, or another new whole-file reduction? The supplied benchmarks and the 930 ordered-pair screen give no general nonderivability conclusion.
4. Is there an unrestricted basis of fewer than 31 archive statements? The present lower bound is tied to the twelve documented rules. Whether the single field-counting principle itself admits an unconditional proof is also open here.
5. In general nonfactorial normal closed rings, (4) computes the horizontal residue cokernel. Can its integral kernel always be generated from the ordinary image and principal vertical logarithmic derivatives, as in the factorial case?

## Reproduction

Run the following commands at the repository root. The verifier reads the archived sources and pinned Git blob identities. It checks exact arithmetic, initial equations, trace-dual indices, the graph, the cubic map and degree identities. Stable reduction, the determinant metric comparison, class field theory and the universal inequalities are mathematical arguments in the text. Mutation controls target the archive, source row, node, frame, cusp, map, reference exponent, wild threshold and hypothetical graph edge.

~~~sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification_check.py
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification_check.py --pairs
~~~

On one serial run the default, mutation and pair-table modes took respectively **0.722430 s**, **0.811051 s** and **0.711055 s** wall time including environment startup. Their internal certificate times were **0.503 s**, **0.617 s** and **0.505 s**. All eleven mutations were rejected. The emitted table contained each of the 930 ordered pairs once.
