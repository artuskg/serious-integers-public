# Two local polynomial estimates and a sheared quartic

The four arguments below passed independent paper review. The first two are local estimates under the displayed hypotheses. The last two concern distinct levels of one polynomial. The global geometric and counting hypotheses in [the reduction](findings.md) remain open.

## Conventions for A and B

Let \(F(x,y)=\sum_{(i,h)\in S} c_{ih} x^iy^h\), where S is a nonempty finite set of pairs of nonnegative integers, and all listed coefficients are nonzero and real. For positive real weights a,b set \(w=\max(ai+bh)\). The face consists of all pairs attaining w. Fix \(\sigma\in\{1,-1\}\) and a real \(\alpha\ne0\). Set
\[
P(Z)=\sum_{\rm face} c_{ih}\sigma^h Z^i,\qquad
J_k=\sum_{\rm face} c_{ih}\sigma^h\alpha^i i^k,\qquad 0^0=1.
\]

## A · Double cusp

Assume \(a=3/2,\ b=1,\ w=6,\ P(\alpha)=J_1=0,\ J_2\ne0\). There are constants \(C\ge1,\delta>0\) and two complex functions \(z_+(Y),z_-(Y)\) such that for every sufficiently large real Y, simultaneously for both signs and every real x with \(|x/Y^{3/2}-\alpha|<\delta\),
\[
Y^6\prod_{\pm}|x/Y^{3/2}-z_\pm(Y)|\le C^2 |F(x,\sigma Y)|.
\]
Each \(Y^{3/2}\Re z_\pm(Y)\) has two ordinary derivatives on the same tail and the absolute value of its second derivative lies between \(1/(C\sqrt Y)\) and \(C/\sqrt Y\). The functions need not be algebraic globally.

Argument.

Use the hypotheses in A. This step works for real coefficients. Put \(Y>0,\ t=Y^{-1/2},\ z'=x/Y^{3/2}\). The polynomial
\[
 H(t,Z)=\sum_{i,h}c_{ih}\sigma^h Z^i t^{12-3i-2h}
\]
has nonnegative integral exponents and degree at most four in \(Z\). Then \(H(t,z')=Y^{-6}F(x,\sigma Y)\) and \(H(0,Z)=P(Z)\). The identities \(J_1=\alpha P'(\alpha)\) and \(J_2=\alpha^2P''(\alpha)+\alpha P'(\alpha)\) imply \(P=(Z-\alpha)^2R\) with \(R(\alpha)\ne0\).

Write \(Q_0=(Z-\alpha)^2\). On a monic quadratic and a polynomial of degree at most two the differential of multiplication at \((Q_0,R)\) is
\[
 \mathbb R[Z]_{<2}\oplus\mathbb R[Z]_{\le2}\longrightarrow\mathbb R[Z]_{\le4},
 \qquad (A,B)\longmapsto AR+Q_0 B .
\]
Modulo \(Q_0\), \(R\) is invertible because its constant term in \(Z-\alpha\) is nonzero. Thus a kernel vector has \(Q_0\mid A\), hence \(A=B=0\). The cokernel is zero by dimension five on both sides. Explicitly for target \(L\) take the degree-less-than-two remainder \(A\) of \(LR^{-1}\) in the quotient, then \(B=(L-AR)/Q_0\). This also covers a complementary factor of smaller degree.

The real analytic implicit function theorem applied to the five coefficient equations gives \(H=Q_tR_t\) near zero with real analytic coefficients and \(Q_t=(Z-b(t))^2-d(t)\), \(b(0)=\alpha,\ d(0)=0\). On a fixed small rectangle about \((0,\alpha)\) choose \(\delta>0\) in the second direction and \(c_0>0\) with \(|R_t(Z)|\ge c_0\). Use the two complex roots \(z_\pm=b(t)\pm\sqrt{d(t)}\), counted with repetition. Then throughout this interval
\[
 Y^6|z'-z_+||z'-z_-|\le c_0^{-1}|F(x,\sigma Y)|.
\]
There is no division by a root distance, including at a zero level.

On the positive tail in \(Y\), each real part is \(A_\pm(s)\), analytic at \(s=Y^{-1/4}=0\), with \(A_\pm(0)=\alpha\). Indeed either \(d\) vanishes identically near zero or it equals \(t^m U(t)\) with \(m\ge1,\ U(0)\ne0\). In the zero or negative case both real parts are \(b(s^2)\). In the positive case they are \(b(s^2)\pm s^m\sqrt{U(s^2)}\). This chooses both branches simultaneously. For either \(A\) the first and second derivatives of \(Y^{3/2}A(s)\) are
\[
 \sqrt Y(3A/2-sA'/4),\qquad
 Y^{-1/2}(3A/4-7sA'/16+s^2 A''/16).
\]
The second bracket tends to \(3\alpha/4\ne0\). One \(C\ge1\) with \(C^2\ge1/c_0\) works for both curvature bounds and the factor estimate on a single open tail. Define both root functions, velocities and accelerations arbitrarily elsewhere. Taking a slightly later tail makes the two derivative statements ordinary two-sided statements at every required point.

## B · Quadratic coordinates and the exceptional quartic

Take a=b≥1 and integer j≥2 with w=2jb. Assume rational coefficients, \(\alpha\) real irrational, \(J_i=0\) for \(0\le i<j\) and \(J_j\ne0\). Assume explicitly \(P=A p^j\), where \(p\) is the monic irreducible quadratic minimal polynomial of \(\alpha\) over the rationals and \(A\in\mathbb Q^\times\). Fix a set G of points in \((D_G^{-1}\mathbb Z)^2\) for one positive integer \(D_G\).

The claim is that one can take slopes \(c=\sigma\alpha,c'\) distinct and irrational and a positive integer H clearing both their sum and product. Start with \(u=x-cy,\ v=x-c'y\). For every real r there must be a polynomial \(L_r\) giving \(F(x,y)=L_r(u-r,v)\) identically. In its exact nonzero support the term (j,j) occurs, total degree is at most 2j, and the two separate degrees are equal and independent of r. Write \(a_{ih}(r)=[U^iV^h]L_r(U,V)\). When the second degree is j and \(\sum_i a_{ij}(r)=0\), require r+1 algebraic over the rationals.

In the case j=2 and second degree two, if both \(\sum_i a_{i2}(r)=0\) and \(\sum_i i a_{i2}(r)=0\), require a global expression
\[
 F=A(UV)^2+B\,UV+dU+eV+h,\qquad U=x-cy-\rho,\quad V=x-c'y-\rho'
\]
with real constants, and one positive D such that DUV is integral on all G, including zeros.

Argument.

Let \(p(Z)\) be the given quadratic. It has root \(\alpha\) by the displayed power identity and \(J_0=0\). Its other root \(\alpha'\) is real, different and irrational by the rational trace and separability. Set \(c=\sigma\alpha,\ c'=\sigma\alpha'\). Choose an integer \(H>0\) clearing both \(c+c'\) and \(cc'\), for example the product of the denominators. Use zero initial translations. Over the real quadratic field \(K=\mathbb Q(c)\), use
\[
 (u,v)=(x-cy,x-c'y),\qquad
 (x,y)=((cv-c'u)/(c-c'),(v-u)/(c-c')).
\]
The determinant is \(c-c'\ne0\), the homogeneous kernel is zero and every target has the displayed preimage. Thus the cokernel is zero. Substitution both ways yields inverse polynomial-ring maps, with zero kernel and additive cokernel. Translations are undone by the opposite translations.

All support terms have total degree at most \(2j\) and the face is exactly the homogeneous part of that degree. Specializing it at \(y=\sigma\) gives \(A p(x)^j\), \(A\in\mathbb Q^\times\). A degree-\(2j\) homogeneous polynomial is determined by this specialization since \(\sigma\ne0\). Consequently the top is exactly \(A(uv)^j\). The inverse substitution on the full polynomial gives \(L(u,v)\in K[u,v]\), with lower terms of degree strictly less than \(2j\). The nontrivial field automorphism interchanges the two coordinates under substitution and fixes every coefficient in the original variables. Hence \(\overline{[u^iv^h]L}=[u^hv^i]L\). In particular both separate degrees are the same \(t\ge j\).

For every real \(r\), take **all** nonzero coefficients of \(L(U+r,V)\), using zero outside the finite support. Its top is unchanged, so \((j,j)\) persists. Translation preserves the \(U\)-degree by monicity of the linear substitution and preserves the \(V\)-degree because a nonzero top coefficient polynomial stays nonzero under translation. Evaluation at \((x-cy-r,x-c'y)\) recovers precisely the original value. This constructs the whole family of rows and establishes both degree assertions even for transcendental \(r\). When \(t=j\), the row sum is \(Q_j(r+1)\) for \(Q_j(U)=[V^j]L(U,V)\in K[U]\) with leading coefficient \(A\). If zero, \(r+1\) is algebraic over \(\mathbb Q\), for example by multiplying \(Q_j\) by its coefficientwise conjugate.

Suppose now \(j=t=2\) and the order-zero and order-one row sums vanish. They give \(Q_2(r+1)=Q_2'(r+1)=0\), since the Euler derivative at one equals the ordinary derivative there. Thus \(Q_2(U)=A(U-\rho)^2,\ \rho=r+1=-[U]Q_2/(2A)\in K\). The maximal column is its conjugate. Shift by \(\rho\) in the first coordinate and \(\bar\rho\) in the second. Translation of the second variable preserves the leading row because the degree is two, and the corresponding assertion holds for the column. Subtracting \(A(UV)^2\) leaves degree at most one in **each** shifted variable. This is precisely the global form
\[
 A(UV)^2+B\,UV+dU+eV+h,\quad U=x-cy-\rho,\quad V=x-c'y-\bar\rho .
\]
The norm expands to
\[
 x^2-(c+c')xy+cc'y^2-(\rho+\bar\rho)x+
 (c\bar\rho+c'\rho)y+\rho\bar\rho .
\]
Every coefficient is fixed by conjugation. If \(D_0>0\) clears them all, take \(D=D_0D_G^2\) to make \(DUV\) integral at **all** original points. This includes zero norms. Use the same \(c,c',H\) in the shifted pair.

## C · A sheared polynomial and a moving degree budget

Consider a new F, independent of A and B. On the full integer plane set
$$
u=y-x^6,\qquad \phi(u)=u^4+u+1,\qquad f(x,y)=x^2+\phi(u).
$$
Here f denotes this new F. Write $T(N)$ for all distinct represented values at most $N$. This pencil has $|T(N)|\asymp N^{3/4}$. A nonzero equation of total degree $d$ can meet at most
$$
d\big(2\lfloor\sqrt N\rfloor+1+6(2\lfloor(2N)^{1/4}\rfloor+1)\big)
$$
of them, even if we choose a different representative to suit each equation. Thus any single nonzero equation covering all but $o(N^{3/4})$ levels needs degree $\Omega(N^{1/4})$. This order suffices without spatial restrictions, using the product of the factors $y-x^6-u_0$ over all admissible integer $u_0$.

## Size and simultaneous choices

The triangular substitution is an automorphism over the integers. Since $\phi(u)\ge1$ and $\phi(u)\ge u^4/2$ for integer $u$, all representatives lie in the stated box in $(x,u)$. For $Q\ge1$ the $Q^3$ pairs $1\le x\le Q^2$, $1\le u\le Q$ yield levels through $N_Q=2Q^4+Q+1$. Distinct pairs giving the same value have different $u$, by positivity of $x$. The offsets for positive $u$ are distinct. For each pair of unequal offsets, factoring the difference of the two squares bounds the number of collisions by twice the divisor count of an integer between 1 and $Q^4+Q$. For every $n\ge1$, $\tau(n)\le C n^{1/8}$ follows from $k+1\le 2^k\le p^{k/8}$ at $p\ge256$ and the finite product of the suprema of $(k+1)p^{-k/8}$ at smaller primes. Hence at most $O(Q^{5/2})$ ordered collisions. Deleting repetitions loses no more than this. Consecutive $N_Q$ have bounded ratio, giving the lower estimate for every large real $N$ by monotonicity. The box gives the upper estimate.

After substitution a nonzero polynomial $H(x,y)$ remains nonzero, of $u$-degree at most $d$ and $x$-degree at most $6d$. Choose any nonzero coefficient in $x$. At most $d$ integer rows annihilate it. Charge every point on these rows and at most $6d$ points on every other row. This counts all possible representatives and proves the displayed cap. A union of equations with total degree budget $d$ is covered by their product. Translation, unrestricted lines and separate squares cannot increase this cap. The degree lower bound allows the equation to depend on $N$.

## Whole-plane hypotheses

* A real polynomial of degree at least two on integer inputs has only $O(\sqrt N)$ values of absolute size at most $N$, by its leading term. No such single parameter covers this range.
* A decomposition $g^2+h^4$ would persist in $(x,u)$. Leading even powers cannot cancel over the reals. Degree in $x$ forces $h$ independent of $x$ and $g=\pm x+g_0(u)$. The cross term forces $g_0=0$. The remaining $\phi$ cannot be a fourth power, by its cubic and linear coefficients.
* For the parity condition take any set of primes $S$ for which the number of positive integers through $X$ avoiding $S$ is $O(X/\sqrt{\log X})$. It must be infinite by the progression one modulo the product of a finite set. Suppose a finite list of rational affine maps $\ell_i+r_i a$ covers every value with a positive integer $a$ of even order at every prime of $S$. For each nonconstant map choose a different $p_i\in S$ at least 17 with $\ell_i$ integral and $r_i$ a unit there. Over $\overline{\mathbb F}_{p_i}$ the polynomial $\ell_i-\phi(u)$ is not a square, since a square of a quadratic with zero cubic term would have zero linear term. The standard quadratic character sum bound gives at least $p_i-3\sqrt{p_i}>4$ solutions of $x^2=\ell_i-\phi(u)$ modulo $p_i$. In the repeated-root case, remove the largest square factor, use the squarefree bound and charge its missing roots. At most four solutions have $x=0$. Keeping $u$ fixed and varying $x$ by multiples of $p_i$ forces exact order one for $f-\ell_i$ modulo $p_i^2$, since $2x$ is a unit. Apply CRT to both coordinates $(x,u)$ simultaneously. Vary $x$ by multiples of the combined modulus to avoid every constant image and put $y=x^6+u$. At this point every proposed nonconstant representation forces odd order at its assigned prime. The empty and constant-only lists fail by unboundedness. This excludes even a parity cover without a size cap on $a$.

For the additional exclusion fix any clearing integer $D>0$ and any fixed nonzero polynomial $H$. There are $\asymp_D N^{3/4}$ distinct levels of $Df$ through $N$. Of these at most $O_{D,H}(\sqrt N)$ have any representative on $H=0$. Those having any representative with $|y|\le N$ cost $O_D(N^{5/12})$, since $|u|=O_D(N^{1/4})$ then forces $|x|=O_D(N^{1/6})$. For all large $N$ some level escapes both. In particular no box with $|y|\le K N^b$ for fixed $b<1$ works, even with an arbitrary horizontal translation per row. In particular the union of the box levels with levels on a fixed nonzero curve and a finite prefix cannot exhaust the attained levels.

One proposed selection rule at scale N allows l≤d rational affine lines and one translated square of side 2N. Choose the lines, square and one integral representative of each level jointly. Remove the levels whose chosen point is on a line. Count as loss any remaining point outside the square. On the rest, form the evaluation rows in all monomials of degree at most d−l in the original variables. Let r be their ambient vector-space dimension. A frame means r independent rows. Add r times the maximum number of pairwise disjoint frames to the loss.

The claim is that for this f at d equal to the integer part of N^(1/8) the minimum such cost exceeds √N for all sufficiently large N. Indeed, removing the rows of a maximum packing leaves rank below r. A nonzero equation of degree ≤d−l vanishes there. Multiply by the l line equations. This works also for empty remainder or d=l. The resulting equation has degree ≤d and covers all but at most the charged cost. A cost ≤√N would therefore cover all but √N levels using an equation meeting only O(N^(5/8)) of them.

## D · Sharp radius comparison on the same example

The strict log-radius test requires a representative of n at which
\(\log\max(1,x^2+y^2)<4j\log n\).
The sample may choose the best representative separately for each n.

Put \(u=y-x^6,\ \phi(u)=u^4+u+1,\ f=x^2+\phi(u)\), and fix any positive integer \(D\). For \(g=Df\) count distinct natural levels \(n\le N\), allowing one original integral witness per selected value. With constants depending on \(D\), the orders as real \(N\to\infty\) are

| Admissible witnesses | Number of levels |
| --- | --- |
| All | \(\Theta_D(N^{3/4})\) |
| Some witness with \(\lvert y\rvert\le N\) | \(\Theta_D(N^{5/12})\) |
| Strict log-radius test at \(j=1\) | \(\Theta_D(N^{7/12})\) |
| Same test at any integer \(j\ge2\) | \(\Theta_D(N^{3/4})\) |

At \(j=0\) the strict test admits none. These are paper bounds. They concern the same cutoff and permit the best witness independently for each level.

To prove the upper bounds, the transformation and its inverse preserve the entire lattice, and \(\phi(u)\ge1\) on the integers. Thus \(|x|\ll_D N^{1/2}\), \(|u|\ll_D N^{1/4}\). The original box forces \(|x|\ll_D N^{1/6}\). At \(j=1\) the radius inequality gives \(|y|<n^2\), hence \(|x|\ll_D N^{1/3}\). Counting pairs gives the claimed upper powers, with no assumption on the other representatives.

For the first lower bound set \(M=N/D\). Take positive integers \(M^{1/2}/4\le x\le M^{1/2}/2\) and \(M^{1/4}/4\le u\le M^{1/4}/2\). For all large \(M\) the levels lie between \(N/16\) and \(N\). There are \(\gg M^{3/4}\) pairs. Equal offsets force the same pair. For unequal \(u,u'\), a collision requires
\[
 (x-x')(x+x')=\phi(u')-\phi(u)\ne0.
\]
For each ordered pair of offsets there are at most twice the divisor count of the absolute right side in possible \((x,x')\). For any \(\epsilon>0\), \(\tau(m)\ll_\epsilon m^\epsilon\) by bounding \(e+1\le2^e\le p^{\epsilon e}\) at large primes and using the finite suprema of \((e+1)p^{-\epsilon e}\) at the remaining primes. Taking \(\epsilon=1/8\), all collisions together cost \(O(M^{5/8})\). This bounds the excess of representatives over distinct values. Also \(x^2+y^2=O(M^6)<n^8\) eventually on the same rectangle, giving the last lower bound uniformly for \(j\ge2\).

For the two smaller exponents keep the same \(u\)-interval and use \(1\le x\le M^\gamma/16\) with \(\gamma=1/6\) and \(1/3\), respectively. The successive positive offset gaps are \(\gg M^{3/4}\), exceeding the entire square range \(O(M^{2/3})\). Hence all pairs give distinct values. In the first rectangle \(y\le M/16^6+M^{1/4}/2\le N\). In the second \(n\ge N/256\) and \(y\le M^2/16^6+M^{1/4}/2\). Consequently \(x^2+y^2<n^4\) for all large \(M\). Both have \(n\le N\). This proves the table.

## Independent mathematical findings

* At the double root, reduction modulo the square determines both linearized coefficients simultaneously. The complementary factor is a unit nearby. Even identically zero discriminant causes no division by root separation. The limiting normalized second derivative is nonzero for each branch.
* Conjugation applies before the arbitrary real translation. It determines the second shift from the first when the exceptional row has a double root. One denominator covers the whole mesh. Translating only one variable and then invoking coefficient symmetry would not establish that.
* Under the inverse shear, at most d vertical slices vanish identically. The degree in the remaining variable on each other slice is at most 6d. This bounds all witnesses and hence every moving selection. The separate exclusions also hold at fixed positive integral scaling.
* In the strict radius test the lower rectangles give levels proportional to the cutoff, with multiplicative slack after rounding. At zero no point qualifies. Without a box the fourth-power offset gives many distinct values, while the shear forces most witnesses outside the smaller boxes.

The degree obstruction concerns the specified simultaneous selection and loss. The example has a power saving. None of these conclusions supplies the missing surface or general count.

## Scope of the results

### LOAD-BEARING conclusions

The local inequalities and the moving degree and strict radius bounds hold under the displayed assumptions.

### UNRESOLVED questions

Constructing the required global geometric and counting data remains open.

### HUNCHES

None.

### NEGATIVE REGISTER

Free choice of a level representative does not defeat the sheared degree obstruction.

### DO-NOT-REDO

Retain the rational mesh and the strict radius test.

```yaml
completion_record:
  version: 2
  proved: "The local inequalities and the moving degree and strict radius bounds hold under the displayed assumptions."
  open_assumptions: "Constructing the required global geometric and counting data remains open."
  hunches: "none"
  refuted: "Free choice of a level representative does not defeat the sheared degree obstruction."
  do_not_redo: "Retain the rational mesh and the strict radius test."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The local inequalities and the moving degree and strict radius bounds hold under the displayed assumptions."
  audit_needed: "Constructing the required global geometric and counting data remains open."
  next_attack: "Count distinct levels in the remaining geometric cases."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/values/findings.md 6e7ca6176624e7e8e8352c8004a87cd9b38587e7e73e08b799adf2f54622e9cb"
```
