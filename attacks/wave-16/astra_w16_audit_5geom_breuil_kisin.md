# Wave 16 · Independent audit of the five geometries and the Breuil–Kisin lift

**The proposed dyadic lift fails.** For every primitive even-sum triple, every relation-preserving lift to the specified prism gives unequal Wronskian orders on its Hodge–Tate fibre. Even a coordinatewise lift allowed to violate addition cannot recover all prescribed integer orders. The three odd inputs $1,3,5$ already contradict the ultrametric inequality.

**The base prism does not determine a wild weight.** Four different exact weights occur over the same dyadic base. They even have the same geometric good-fibre crystalline Newton slopes. A marked lattice recovers the rounding law once its weight is supplied. The quartic gives a different test of this distinction. It contains the proposed discriminant scale, but $8\omega_0^4$ fails there. The independent certificate gives $9/16$ at one valuation in rescaled coordinates and an original-coordinate lower bound of $13/16$.

**Custody.** The Opus report and verifier matched commit `29ce3c321c939e341d49b75e87e69c2986a8a135`, with SHA-256 `be9da2cc8c7beef025748f78e6098e256849c5cd3ad5f8aac747363b6ae0b530` and `4f4ede5732126241d64b45ab10db6d70f6db2d132bdcd217329287666b8963c2`. The independent quartic input comprised only lines 67–86 at `987c4bd20ac1a965834d77cefebaccc7e4a06795`, slice SHA-256 `7b25699167685ab18c405c98c269e5fb4b3b6c76f90fa982e771123a5f882cb2`. The 346,624-byte TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular members matched the checkout and the Git blobs at the Opus pin, byte for byte. The proofs below are mathematical arguments with exact SymPy checks. The 41-file check establishes source identity. No new Lean implication or common definition for all 41 files follows from it. [Opus List B](opus_w16_five_foundational_geometries_of_z.md#L493-L507) · [Phase IV proposal](opus_w16_five_foundational_geometries_of_z.md#L417-L425) · [Quartic input](astra_w16_blind_anti_overanchoring_6p3.md#L67-L86) · [Independent verifier](../checks/astra_w16_audit_5geom_breuil_kisin_check.py)

## 1. B-1 and B-2 · Integer orders and the dyadic first jet

Write $n=abc$ for $a,b>0$, $a+b=c$, $\gcd(a,b)=1$. With $\delta_p x=(x-x^p)/p$, direct expansion gives
$$
p W_p(x,y)=p(x\delta_p y-y\delta_p x)=xy(x^{p-1}-y^{p-1}).
$$

**B-1 · PROVED.** For $p\nmid abc$ odd, Fermat gives the factor $p$ in the difference. Since $b\equiv-a\pmod c$ and $p-1$ is even, the difference also contains $c$. Coprimality of $p,c$ gives $abc\mid W_p(a,b)$. It is nonzero for $a\ne b$. At an odd $p\mid n$, exactly one coordinate has positive order $e$. A pair containing that coordinate has exactly $e$ in the numerator, since the power difference is a unit. For the pair of units, choose the sign on the second unit so that their difference is, up to sign, the bad coordinate. For $p\mid c$ use $a-(-b)=c$, for $p\mid a$ use $c-b=a$, and for $p\mid b$ use $c-a=b$. The geometric sum after dividing the power difference by the linear factor reduces to $(p-1)x^{p-2}\ne0\bmod p$. Dividing by $p$ gives order $e-1$ for **each** of the three pairs.

At 2, $W_2(a,c)=W_2(b,c)=-abc/2$. Take these orders using $W_2^*=W_2(a,c)$, and $W_p^*=W_p(a,b)$ for odd $p$. The archive's integer readout and the smallest positive integer satisfying all local lower bounds are
$$
\operatorname{naturalRadical}(n)=\prod_{p\mid n}p^{v_p(n)-v_p(W_p^*)},\qquad
\min\{k>0:v_p(k)\ge v_p(n)-1\ (p\mid n)\}=\frac{n}{\operatorname{rad}(n)}.
$$
The minimum follows by divisibility and is achieved by the displayed integer. The formula uses the prime support and a different $W_p$ at each prime. It supplies no archimedean estimate of abc strength. The verifier used 651 ordered triples, 3,029 good-prime divisibilities and 1,923 bad odd prime–triple cases with all three orders. [Archive radical and inequality](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) · [Opus claim](opus_w16_five_foundational_geometries_of_z.md#L62-L79)

**B-2 · PROVED.** When $c$ is even and $a\ne b$, the other pair has $W_2(a,b)=ab(a-b)/2$. Subtracting $v_2(n)-1$ gives $v_2(a-b)-v_2(a+b)$. Of the two even numbers $a-b,a+b$, one has order 1 and the other has order at least 2. Both signs occurred among 214 cases. At $(1,1,2)$ the first Wronskian vanishes and its order is infinite.

For the SI-05 quintic $h=T^5-T^4-18T^3-15T^2+13T+3$, reduction modulo 2 is irreducible. Write the lift as $T^2+2s$. In the residue field, $h(T^2)/2$, after first taking the integral remainder modulo $h$, is $T^4+T^3+T^2+1$, and $h'(T^2)=T^3+T+1$. The latter is invertible. Hensel's linear equation has the unique solution $s=T+1$. Its five iterates modulo 4 give $V=\prod_{i<j}(\varphi^jT-\varphi^iT)=1\pmod4=-41959\pmod4$. Thus $\delta_2(T)\equiv1+T\pmod2$ and the oriented Vandermonde sign is **−**. Both candidate signs reduce to 1 modulo 2. This establishes the precision needed for this readout. [SI-05](../../calibration/ATLAS.md#L16) · [Hensel check](../checks/astra_w16_audit_5geom_breuil_kisin_check.py#L158-L179)

## 2. B-3 · The graded algebra, its fibre and the prism

**PROVED for the obstruction and the prism. REFUTED for their literal identification.** Put $R=\mathbf Z_2[A,C]/(A^8-2C)$. In $\mathbf Z_2[t]$, take $A=2t, C=2^7t^8$. The monomials $A^rC^q$, $0\le r<8$, give one basis element in every degree $m=8q+r$, with coefficient $2^{7q+r}=2^{\lceil7m/8\rceil}$. Division by the monic relation proves injectivity and identifies the whole graded algebra.

A unital Frobenius lift must have $\varphi(A)=A^2+2X$. The eighth power reduces modulo 4 to $A^{16}=4C^2=0$. Hence $2\varphi(C)\in4R$. Since $R$ is 2-torsion-free, $\varphi(C)\equiv0\pmod2$, contradicting $\varphi(C)\equiv C^2\ne0$ in $\mathbf F_2[C,A]/A^8$. This proves nonexistence independently of a choice of valuation. The proposed valuation proof also works. With $w(2)=1,w(t)=-7/8$, one has $w(A)=1/8,w(C)=0$ and $w(R)\ge0$. Then $w(\varphi(A))\ge1/4$ forces $w(\varphi(C))\ge1$, whereas reduction modulo $2R$ forces $w(\varphi(C))=0$.

Put $S=\mathbf Z_2[[u]],\ E=u^8-2,\ \varphi(u)=u^2$. Then $\delta E=((u^{16}-2)-(u^8-2)^2)/2=2u^8-3$ is a unit. The ideal is Cartier, $(2,E)=(2,u^8)$ gives the complete topology, and $2\in(E,\varphi(E))$ follows from $2\delta E=\varphi(E)-E^2$. The quotient is the bounded, 2-torsion-free DVR $\mathcal O_K=\mathbf Z_2[\pi]$, $\pi^8=2$. There are three precise relationships.

| Construction | Result |
|---|---|
| Set $C=1$ in $R$ | $R/(C-1)\simeq S/(E)$. The map loses the grading. The generic fibre of $R$ is $\mathbf Q_2[A]$, whereas $K/\mathbf Q_2$ has degree 8. No $\mathbf Z_2$-embedding of $R$ into that quotient exists. |
| Embed the graded polynomials in the ambient prism | $t\mapsto u$ identifies $R$ with $\mathbf Z_2[2u,2^7u^8]\subset S$. It is an ordinary subalgebra. The ambient Frobenius sends $2u$ to $2u^2$, outside its degree-2 term $4\mathbf Z_2u^2$. |
| Keep a grading variable after passing to the fibre | $R\simeq(\mathcal O_K[z])^{\mu_8}$ for weights $+1,-1$ on $\pi,z$. The weight-zero monomials give $A=\pi z,C=z^8$. This uses the diagonalizable **group scheme** and works without eight rational roots of unity. |

This corrects the Hodge–Tate assertion at the Opus pin and keeps its graded presentation. [Opus obstruction](opus_w16_five_foundational_geometries_of_z.md#L106-L116) · [Claim about the quotient](opus_w16_five_foundational_geometries_of_z.md#L198-L203) · [Graded anchor](opus_audit_w16_6p1_dyadic_e4.md#L214-L233)

## 3. Phase IV · Nonconstant lifts and pair independence

Use the specialization $\theta:S\to\mathcal O_K$, $u\mapsto\pi$, and normalize $v(2)=1$. Lift the point of $x+y=z$ by $x=a+EF, y=b+EG, z=x+y$. The jet is taken in the prism **before** specialization. Because $\varphi(E)(\pi)=4-2=2$,
$$
\theta\delta(x)=\delta_2a+F(\pi^2),\qquad
\theta\delta(y)=\delta_2b+G(\pi^2).
$$
This allows genuine nonconstant lifts. Denote these jets by $X,Y$. The third is $X+Y-ab$. For odd $a,b$ put $q=(aY-bX)/(ab)\in\mathcal O_K$. In pair order $(a,b),(a,c),(b,c)$, the three specialized Wronskians divided by the common unit $ab$ are
$$
q,\qquad q-a,\qquad -(q+b).
$$
In the residue field $\mathbf F_2$ their residues are either $(0,1,1)$ or $(1,0,0)$. Each pattern has a unit and a nonunit, including when a Wronskian vanishes. **No individual additive lift equalizes the three fibre orders.** Over a larger residue field all three can be units, but the unit difference $a$ still prevents all three orders from being positive. This already obstructs the Mason target whenever $4\mid c$.

| $(a,b,c)$ | $x,y$, with $z=x+y$ | Three fibre orders |
|---|---|---|
| $(1,3,4)$ | $1,3+Eu$ | $0,1/4,1/4$ |
| $(1,3,4)$ | $1,3+E$ | $1,0,0$ |
| $(1,5,6)$ | $1,5+Eu$ | $1/4,0,0$ |
| $(5,27,32)$ | $5,27+Eu$ | $0,1/4,1/4$ |

**Uniform coordinatewise obstruction.** Suppose a single rule attaches an integral lift to each integer $n$, with specialized jet $J_n$, even allowing failures of addition. For odd $n$ write $d_n=J_n/n$. On a pair of odd units the Wronskian order is $v(d_b-d_a)$. The target orders for the coprime pairs $(1,3),(3,5),(1,5)$ are $1,2,0$. The first two force $v(d_5-d_1)\ge1$. This contradiction holds over **any** valued field extending the dyadic valuation. A single rule additive on integer sums is even more constrained. It has $s(n)=nU$, $\theta U=1$, and $W(s(a),s(b))=U^3W_2(a,b)$ identically.

Two controls distinguish other readings of §8.4. At the height-one prime $(2)\subset S$, the lifts $x=a,y=b+Eu$ give order **zero for all three** and every odd $a,b$. Each Wronskian modulo 2 has coefficient 1 at $u^2$, as direct expansion shows. This is a literal solution to equality *alone* upstairs. At this prime the difference of the first two Wronskians is $x^2y$, a unit, so equal positive orders are impossible. Alternatively, independent, triple-dependent jets $0,g,g$ with $g=2^{v_2(c)-1}$ produce the desired order in all three pairs on the fibre. Integral lifts $n+E(J_n-\delta_2 n)$ realize them. Their first two lifts sum to the third minus $Eab$. Thus the example loses the equation defining the point. [Lift calculations and controls](../checks/astra_w16_audit_5geom_breuil_kisin_check.py#L360-L400)

## 4. B-4 and B-5 · Splitting fields and linear evaluation

**B-4 · PROVED at unramified five-cycle primes, on the absolute global or semilocal rings.** The quintic is irreducible modulo 2, has discriminant $41959^2$, and has factor degrees $1,1,3$ modulo 3. Thus its Galois group lies in $A_5$ and has order divisible by 15. $A_5$ has no subgroup of order 15 (such a group would be cyclic) or 30 (index two in a simple group). It is $A_5$. A second check uses SymPy's quintic Galois group routine.

Let $C=\langle c\rangle\simeq C_5$, $L=L_h$, $F=L^C$, $K_h=L^{A_4}$. Enumerating left cosets gives normalizer sizes 10 and 12 for $C,A_4$. A five-cycle has two fixed cosets in $A_5/C$, since $N(C)/C$ has order 2, and two orbits of length 5 on the rest. Hence $\operatorname{Aut}_{\mathbf Q}(F)=C_2$ and $\operatorname{Aut}_{\mathbf Q}(K_h)=1$. An absolute lift fixes every prime over $p$ and induces residue Frobenius there. Indeed $\psi(x)\equiv x^p\bmod p$ implies $\psi^{-1}(\mathfrak q)=\mathfrak q$. Its field automorphism cannot realize a residue action of order 5 on $F$ or $K_h$. On $L$ the lift would have to equal all conjugate Frobenii, by unramifiedness. A noncentral five-cycle has twelve distinct conjugates. Completion changes the question. Each unramified completed local factor has its own Frobenius.

At a fixed coset $gC$, the relative Frobenius is $g^{-1}c^k g\in C$. The two normalizer cosets act by identity and inversion. For the class labeled by $c$ the exponents are $\{1,4\}$, and for that labeled by $c^2$ they are $\{2,3\}$. These lifts commute at unramified primes of the cyclic relative extension. The labels use a chosen generator and orientation. The converse “exactly the five-cycle primes” would be false. At $p=3$ the action on $A_5/C$ consists of four 3-cycles, $K_h$ has a degree-3 residue field, and the Frobenius of $L$ is again noncentral. [Opus absolute and relative claims](opus_w16_five_foundational_geometries_of_z.md#L148-L161) · [Group computation](../checks/astra_w16_audit_5geom_breuil_kisin_check.py#L207-L262)

**B-5 · PROVED for the full locally admissible set and its evaluation supremum.** Fix the shared parameter $t$, the place $v$, and $m$. Form the actual $F$-rational set $B_v$ of sections satisfying *all* archimedean hypotheses there, including the mass conditions for every embedding above $v$. The local value $a=s(x)$ is linear on the space of sections regular at $x$. In a real or complex scalar extension, any $y=\sum\lambda_i s_i$ with $s_i\in B_v,\sum|\lambda_i|\le1$ satisfies
$$
|\mathrm{ev}_x(y)|\le\sum|\lambda_i|\,|\mathrm{ev}_x(s_i)|\le\sup_{B_v}|\mathrm{ev}_x|.
$$
The inclusion of $B_v$ gives equality of supports. This proof requires neither balance nor an assertion that every point of the hull is an archive section. Preserve the exclusion of zero values when taking logs. An empty witness set stays vacuous, since its hull supplies no nonzero evaluation. Holding the finite choices and $t$ fixed makes the weighted log bound equivalent to its archimedean suprema. Then quantify again over $t$ and all finite choices. Thus **100% of the difference between this feasible set and its own absolutely convex hull is erased by this readout.**

The scope matters. The exponent and the allowed section space can affect the hull itself. For $m=4$, the two-point model has mass $|x|^{1/2}+|y|^{1/2}$. The midpoint of the two coordinate vectors has mass $\sqrt2$. On the diagonal the actual support of $|x|$ is $1/4$, while intersecting the ambient convex hull with the diagonal gives $1/2$. This refutes convexifying *before* imposing section restrictions. The example demonstrates a possible nonconvex ball, without implying that every archive section space has a nonconvex ball. Literally, `CanonicalLe` invokes `C.mass`. `FormsLe` and `PolarFormsLe` invoke `HasUnitMass` and take the linear zeroth coefficient. The predicates themselves still test membership. [Mass and FormsLe](../../statements_only/statements_only/SharpMordellConjecture.lean#L95-L105) · [PolarFormsLe](../../statements_only/statements_only/SharpMordellConjecture.lean#L222-L228) · [IsSection and CanonicalLe](../../statements_only/statements_only/SharpMordellConjecture.lean#L423-L441)

## 5. B-6 · Finite precision, tropical derivations and the Weil window

**S-blindness · PROVED at fixed finite precision, with arbitrarily close archimedean data.** Let $S$ be any finite set, including the empty set, and prescribe depths $K_p$ for $p\in S$. Choose an odd prime $\ell\notin S$, a prime $r\notin S\cup\{\ell\}$, $d=\operatorname{ord}_{\ell}(r)$ and a positive $t$ prime to $\ell$. Put $N_k=r^{dt\ell^k}$. Odd-prime LTE gives $v_\ell(N_k-1)=v_\ell(r^d-1)+k$.

The depths $v_p(N_k-1)$ stay bounded at **every** $p\in S$. For odd $p$ they are zero unless $\operatorname{ord}_p(r)\mid dt\ell^k$, in which case they equal $v_p(r^{\operatorname{ord}_p(r)}-1)+v_p(dt)$. For $p=2$ the base $r$ is odd. An odd exponent gives $v_2(r-1)$, and an even exponent gives $v_2(r-1)+v_2(r+1)+v_2(dt)-1$. Pick fixed $K'_p\ge K_p$ strictly above these bounds and put $M'=\prod p^{K'_p}$. This extra digit matters when a residue vanishes at the requested precision.

Let $P_k$ be the least prime above $N_k$ in its class modulo $M'$. All classes used are reduced. The prime number theorem in progressions, **with fixed modulus**, gives $P_k/N_k\to1$. For each fixed $\epsilon>0$ the asymptotic count in $(X,(1+\epsilon)X]$ tends to infinity in each of the finitely many classes. For $S=\varnothing$ this is ordinary PNT. Thus the cusp triples agree modulo the requested modulus, have identical exact $S$-valuation vectors, and their archimedean coordinate differences are bounded by $\log((P_k-1)/(N_k-1))\to0$. Meanwhile
$$
\frac{\operatorname{rad}(P_k(P_k-1))}{\operatorname{rad}(N_k(N_k-1))}
\ \ge\ \frac{P_k}{r(N_k-1)}\ell^{v_\ell(r^d-1)+k-1}.
$$
The log gap diverges. A diagonal choice, fixing the modulus before each application of PNT, also gives $S$-adic distances tending to zero while the conductor gap grows. No uniform PNT estimate in a growing modulus is needed. For the published example $N=10,779,215,329$, $P=10,779,232,609$, the verifier factors both radicals. Their ratio is $403443943153297619/1759108057$. Finite tests also exhibit a small $N$ below the PNT range for $S=\{7,11\}$ and a later successful $N$ in that same construction. [S-blindness at the Opus pin](opus_w16_five_foundational_geometries_of_z.md#L302-L330)

**Archimedean mass comparison · PROVED on these cusp triples.** One can compare the normalized evaluation suprema *uniformly in the degree*, so the closeness of log coordinates need not stand in for an assumption on the mass. Fix $m\ge3$, $H=N$ or $P$, the marks $0,1,H$, the evaluation point $\infty$, and its parameter $1/z$. Finite mass allows poles of order at most $m-1$ at each mark, by radial integrability. A section with evaluation of absolute value 1 has, up to sign, monic numerator $Q$ of degree $m-3$ in the presentation $Q(z)\,dz^m/[z(z-1)(z-H)]^{m-1}$. The degree follows by regularity and nonzero value at infinity. If $I_H(Q)$ is its mass, the normalized evaluation supremum is $M_\infty(H,m)/m=-\tfrac12\log\inf_Q I_H(Q)$. Rational scalings are dense.

Write $\lambda=(P-1)/(N-1)$. The map $F(x+iy)=g(x)+iy$ fixes the half-plane $x\le1$ and has $g(x)=1+\lambda(x-1)$ elsewhere. It sends $N$ to $P$, commutes with conjugation, stretches each distance by a factor in $[1,\lambda]$ and has Jacobian in $[1,\lambda]$ almost everywhere. Send the roots of each monic $Q$ through $F$ to obtain $Q'$. Changing the integration variable gives
$$
\lambda^{-6+6/m} I_N(Q)\ \le\ I_P(Q')\ \le\ \lambda^{3-6/m}I_N(Q).
$$
The three denominator factors each contribute exponent $2(m-1)/m$. The numerator roots contribute $2(m-3)/m$ and the Jacobian contributes at most one further power. The transport is a bijection on conjugation-stable root multisets. Taking the infimum over real monic polynomials gives the rational infimum too, by coefficient density and dominated convergence. The fixed denominator singularities have exponent less than 2 and the integrand at infinity is $O(|z|^{-4})$, uniformly for coefficients in a compact set. The infimum is positive because mass to the $m/2$ power is a continuous, positive homogeneous gauge on the finite-dimensional section space. Consequently
$$
\sup_{m\ge3}\left|M_\infty(P,m)/m-M_\infty(N,m)/m\right|\le3\log\lambda\longrightarrow0.
$$
For $m=1,2$ both have empty nonzero evaluation sets. This derivation controls the actual archimedean readout in the indicated parameter. [Archive section readout](../../statements_only/statements_only/SharpMordellConjecture.lean#L433-L441) · [Cusp chart](opus_w16_hasunitmass_polarforms_disc_duality.md#L93-L107)

**Scope of the class theorem.** A fixed-precision local functional plus an $L$-Lipschitz function of the archimedean log coordinates has bounded oscillation on each pair. It cannot approximate the log conductor within bounded error. The same conclusion holds for a jointly Lipschitz readout of the normalized archimedean profiles just bounded. The two real inputs are *distinct*, and the two integers also differ in every exact $p$-adic field. Exact $\log c$ recovers $c$ on the cusp, and the map from integers into a single $\mathbf Z_p$ is injective. A discontinuous decoder can recover the radical. Thus §8.4's literal “identical” archimedean data and the inference about **all** single-place mechanisms exceed the theorem. [Twin-Blind Gauge](opus_w16_five_foundational_geometries_of_z.md#L417-L425) · [Live SI-10 scope](../../calibration/ATLAS.md#L27)

**Tropical derivations · PROVED.** For finite $x$, set $g(x)=D(x)-x$ with $-\infty-x=-\infty$. Leibniz gives $g(x+y)=\max(g(x),g(y))$. The choices $y=0$ and $y=-x$ yield $g(0)\le g(x)\le g(0)$. At the absorbing element, $D(-\infty)=\max(D(-\infty)+y,-\infty)$ for every finite $y$, forcing $D(-\infty)=-\infty$. Each translation on finite inputs satisfies both axioms, as does the everywhere-bottom map. A finite search over $4^5$ restrictions found precisely four permitted constant offsets. [Axioms at the pin](opus_w16_five_foundational_geometries_of_z.md#L221-L230)

**Weil window · PROVED using the usual Hecke explicit formula.** The two nontrivial order-five characters of $L/F$ under comparison are powers prime to five of each other. Their restrictions have identical kernels on every ramification subgroup, hence equal Artin conductors. The base is the same, all five roots of $h$ are real, and both characters are trivial at infinity. The gamma, discriminant and conductor terms agree, and neither character contributes a pole term. The remaining distribution is supported at $N\mathfrak p^j\ge2$ and the reciprocals $\le1/2$. Thus $W_{\xi_1}(f)=W_{\xi_2}(f)$ for admissible $f$ supported in $(1/2,2)$. At norm 2 the two degree-one primes give a coefficient difference proportional to $\zeta+\zeta^{-1}-\zeta^2-\zeta^{-2}$, whose square is 5. A test with nonzero value at 2 and sufficiently small support around 2 detects it. The support condition is on the function **inserted** in the formula, including when that function is a convolution. [Hecke characters](opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L128) · [Weil claim](opus_w16_five_foundational_geometries_of_z.md#L249-L256)

## 6. Phase IV · Which data predict the Z1 weights?

The comparison fixes the coefficient field and the base log chart $M=\mathbf N$, $1\mapsto u$. With $\varphi(u)=u^p$, the base pair and this chart are common to every curve over the field. A ramified Kummer cover chosen from the denominator of a known weight is additional input. In particular $u^8-2$ is a Breuil–Kisin polynomial for $\mathbf Q_2(2^{1/8})$. A curve over $\mathbf Q_2$ does not by itself single out that cover.

| Prime and coefficient field | Curve or stratum | Stable scale in the given differential | Z1 weight or lower bound | Excess over stable |
|---|---|---:|---:|---:|
| $2,\ \mathbf Q_2$ | $(\mathrm{III},v_2(\Delta_{\min})=6)$, e.g. $x^3-x$ | $1/2$ | $7/8$ exact | $3/8$ |
| $2,\ \mathbf Q_2$ | $x^3-2x$ | $3/4$ | $5/4$ exact | $1/2$ |
| $2,\ \mathbf Q_2$ | $x^3+x$ | $1/2$ | $5/6$ exact | $1/3$ |
| $2,\ \mathbf Q_2$ | $x^3-x+2$ | $7/12$ | $1$ exact | $5/12$ |
| $3,\ \mathbf Q_3$ | $x^3+1$ | $1/4$ | $1/4$ exact | $0$ |
| $3,\ \mathbf Q_3$ | $x^3+27x+18$ | $7/12$ | $5/6$ exact | $1/4$ |
| $2,\ \mathbf Q_2(2^{1/4})$ | $x^3-x$ in quartic coordinates | $1/2$ | $\ge9/16$ | $\ge1/16$ |
| Same quartic field | $x^3-2x$ in original coordinates | $3/4$ | $\ge13/16$ | $\ge1/16$ |

The exact-cell column comes from independent valuative certificates. The verifier recomputes the stable scales from $\Delta=-16(4A^3+27B^2)$ and the discrepancies. It does not count those supplied weights as predictions. The triadic $x^3+1$ is a tame additive control at the wild residue characteristic. The triadic law for additive reduction is $\min(v_3(\Delta)/12,v_3(c_4)/4)+\mathrm{Sw}_3/12$. Its four wild type rows II, IV, IV*, II* give respectively $(1/3,1/2,2/3)$, $(1/2,2/3,5/6)$, $(5/6,1,7/6)$ and $(1,7/6,4/3)$ at Swan $1,2,3$. The tame rows III, $I_0^*$, III* give $1/4,1/2,3/4$, and $I_n^*$ for $n\ge1$ gives $1/2$. This is genuine compression from **curve arithmetic** proved by valuation charts. Transferring the same Swan correction to the dyadic $(\mathrm{III},6)$ row would give $3/4$, missing $1/8$. [Dyadic certificates](opus_audit_w16_6p1_dyadic_e4.md#L155-L197) · [Graded and conductor data](opus_audit_w16_6p1_dyadic_e4.md#L218-L249) · [All triadic types](../wave-13/fable_audit_w13_p01_p06_swarm.md#L42-L57)

**A cohomological test with an actual invariant.** For the displayed potentially good curves $3v_p(c_4)>v_p(\Delta)$, with $v_p(0)=+\infty$. Thus their good geometric fibres have $j=0$ in the indicated characteristic. Over the algebraic closure these fibres are isomorphic. Representatives $Y^2+Y=X^3$ in characteristic 2 and $Y^2=X^3-X$ in characteristic 3 have 3 and 4 rational points respectively over the prime field. The trace is zero, so $X^2+p$ gives crystalline Newton slopes $(1/2,1/2)$ for both representatives. In particular, the geometric good-fibre crystalline realization of the prismatic data loses the distinctions *within* the dyadic column, even between $7/8$ and $5/6$ at identical stable scale. Over the quartic, the two generic equations are themselves isomorphic and the marked differentials differ by $2^{-1/4}$. Unmarked generic cohomology cannot distinguish those coordinate rates. Integral descent, a model carrying a log structure depending on the curve, or a marked filtered prismatic complex retains more input. Whether any such construction computes the all-valuation witness threshold is **OPEN**.

**What a marked prism can encode.** For $\pi^e=p$, the marked line $\pi^k\mathcal O\,\omega$ has degree-$m$ contraction
$$
\{c\in\mathbf Q_p:v_p(c)\ge km/e\}=p^{\lceil km/e\rceil}\mathbf Z_p.
$$
For a ramified coefficient field use its own value group for this intersection. On the *same* dyadic auxiliary cover $e=48$, the choices $k=42,60,40,48$ encode all four exact dyadic weights. The choices $27,39$ encode the quartic obstruction values as thresholds on that cover, with no implication of a sharp endpoint. A triadic cover with $e=12$ permits $k=3$ and $10$. The unit $\delta(u^e-p)(0)=(-p-(-p)^p)/p$ and the base log generator are unchanged as $k$ varies. The contraction proves every rounding exponent **given** the mark. Choosing $k$ has consumed precisely the weight one wants to predict. [Root-stack lattice comparison](opus_audit_w16_6p1_dyadic_e4.md#L218-L233)

## 7. SI-04(b) · Independent quartic certificate

Let $K=\mathbf Q_2(t)$ with $t^4=2$, $v(2)=1$, and $E_0:y_0^2=x_0^3-2x_0$. The change $x_0=t^2x,\ y_0=t^3y$ gives $E_1:y^2=x^3-x$, $\omega_0=t^{-1}\omega_1$, and $8\omega_0^4=4\omega_1^4$. On $E_1$ let $\partial x=2y,\ \partial y=3x^2-1$, so $df/f=(\partial f/f)\omega_1$. Put
$$
c=1+t^2,\quad D=t^2c,\quad d=x-c,\quad a=c+t,\quad
Y=y-D-ad,\quad P=3d^2-2tD.
$$
The 20-line SymPy check reduces both the curve identity and the derivative identities modulo $t^4-2$. It gives
$$
Y^2+2(ad+D)Y=d(P-4tD)/3-2ctd^2,\qquad
\partial Y=P-4ctd-2aY,\quad \partial P=12\,d\,y.
$$
Give $K(P)$ the Gauss valuation of weight $v(P)=2$ and prolong it to the function field. Eisenstein gives $v(K^\times)=\tfrac14\mathbf Z$, also the Gauss base value group. From $3d^2=P+2tD$ the unequal term values $2,7/4$ give $v(d)=7/8$. The quadratic right-hand terms have distinct values $23/8,3$. Its linear coefficient has value $3/2>23/16$, so the Newton polygon gives $v(Y)=23/16$ and then $v(y)=1/2$. In $\partial Y$ the $P$ term is the unique minimum of value 2. The exact rates of $d,P,Y$ are $5/8,11/8,9/16$.

**All witnesses are covered.** Two quadratics span the extension by $1,d,Y,dY$. Their values $0,14/16,23/16,37/16$ are distinct modulo $\tfrac14\mathbf Z$. They are linearly independent and the basis is orthogonal. The Gauss minimum formula gives $v(R')\ge v(R)-2$ for polynomials in $P$, then for rational $R$ by the quotient rule. Hence $v(\partial R)\ge v(R)+11/8$. Leibniz gives a bound $v(\partial f)\ge v(f)+9/16$ termwise on the four basis terms and then for any nonzero $f$ by orthogonality. Equality occurs for $Y$. At this valuation $v(4)=2<4(9/16)=9/4$. In original coordinates $v(8)=3<4(13/16)=13/4$. Restriction to the number field of the real fourth root gives the same obstruction for its rational witnesses. If using the Laurent-series formulation, extend the valuation from the embedded function field to the Laurent field. The allowed witnesses still come from the indicated subfield. **REJECT over the quartic.** The supremum over all quartic valuations is at least $13/16$ in the original coordinates. Restricting quartic valuations to the $\mathbf Q_2$ curve $E_1$ transports its $7/8$ upper bound and gives the bracket $13/16\le\alpha_K(\omega_0)\le9/8$. [Pinned quartic proof](astra_w16_blind_anti_overanchoring_6p3.md#L69-L81) · [20-line independent check](../checks/astra_w16_audit_5geom_breuil_kisin_check.py#L449-L468) · [Archive predicates](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L94) · [Function-field witness](../../statements_only/statements_only/SharpMordellConjecture.lean#L413-L415)

**Good reduction controls.** The 3-division polynomial of $E_1$ is $3r^4-6r^2-1$, giving $(r^2-1)^2=4/3$. Let $U=\mathbf Q_2^{\rm nr}$. It contains $\sqrt{-3}$ from a cube root of unity and excludes $i$, since a putative $i=1+2z$ has $v(i^2+1)=1$. The classes of $2$ and $-1$ differ by valuation parity in $U$. If $U(t)$ contained $i$, it would equal $U(\sqrt2,i)$ by degrees. In $U(\sqrt2)$ both $\sqrt2$ and $-\sqrt2$ have odd normalized value. A square $(a+bi)^2=\sqrt2$ forces $ab=0$, contradicting that parity. Thus $\sqrt3\notin K^{\rm nr}=U(t)$, excluding unramified 3-torsion and hence good reduction over $K$.

For a positive control adjoin a flex abscissa $r$ and $l^2=r^3-r$, and put $s=(3r^2-1)/(2l)$ and $U_0=\sqrt2$. Here $v(r)=0$, $v(l)=1/2$ and $s^2=3r$. Translating by the flex and scaling by $U_0$ gives
$$
Z^2+(2s/U_0)XZ+(2l/U_0^3)Z=X^3,\qquad \Delta'=64/U_0^{12}=1.
$$
This is integral and smooth, and $4\omega_1^4=\omega_{\rm good}^4$. At the centre of an extending valuation on the proper smooth model, relative differentials generate the cotangent line. Pick a regular function whose differential generates there and translate by 1 if needed to make it a unit in the valuation ring. Its logarithmic differential generates the line there. This proves acceptance in this specified larger good field. The rejection and this positive control alone do not classify every intermediate extension. [Pinned negative and positive controls](astra_w16_blind_anti_overanchoring_6p3.md#L83-L85) · [Archive good reduction](../../statements_only/statements_only/SharpMordellConjecture.lean#L276-L282)

The Atlas at `29ce3c3` called the quartic good and accepted the form. During this audit the shared checkout advanced to `a8d904a`. Its SI-04(b) already records the quartic rejection. The new calculation provides independent confirmation for that row. [Current SI-04(b)](../../calibration/ATLAS.md#L23)

## 8. Scores against the common-integer objective

Scores are ordinal judgments about the constructions tested here. For **Information Gain**, 0 repeats supplied data, 1 verifies or narrows one rival prediction, and 2 separates rivals by a theorem or counterexample. For **Explanatory Compression**, 0 supplies the answer as input, 1 accounts for one independent phenomenon, and 2 derives multiple phenomena from the same input. For **Proof Gap Reduction**, 0 closes no mathematical step, 1 closes a local or class-level step, and 2 would supply a new global implication toward the archive objective. Replication and a failed construction can give information without furnishing the proposed theory. [Research criteria](../../PLAN.md#L26-L36)

| Construction or test | Information Gain | Explanatory Compression | Proof Gap Reduction | Mathematical reason |
|---|---:|---:|---:|---|
| Buium integer Wronskians | 1 | 2 | 1 | One factorization gives the good-prime divisibility, all odd KS orders and the radical formula. |
| Dyadic Wronskian and SI-05 first jet | 1 | 1 | 1 | The carry explains the pair anomaly. A separate Hensel calculation determines the sign. A common prime alone gives no bridge. |
| Borger absolute and relative Frobenius | 2 | 2 | 1 | One coset action gives splitting, the absolute obstruction and the two relative labels. The analytic zero-free estimate stays open. |
| Liquid mass through evaluation | 1 | 2 | 1 | One support lemma explains what the three archive evaluation bounds erase. The mass geometry can change their supports. |
| Localized tropical derivation and small-support Weil tests | 1 | 1 | 1 | Each imposes an exact obstruction on its own readout. They impose different conditions. |
| PNT/CRT and archimedean transport | 2 | 2 | 1 | The same pairs defeat bounded-precision readouts even with uniform closeness of the normalized mass profiles. |
| Graded ring and its Breuil–Kisin specialization | 2 | 1 | 1 | The mod-4 contradiction and the explicit $C=1$ specialization correct the proposed identification. |
| Additive and coordinatewise dyadic lifts | 2 | 2 | 1 | The carry rules out every additive lift on this fibre. Ultrametricity rules out the broader uniform target. |
| Height-one equality or independent prescribed jets | 1 | 0 | 0 | Equality at zero loses the conductor, and inserting the target into three unrelated jets loses addition. |
| Base prism, common base log chart and good-fibre Newton slopes as Z1 predictors | 2 | 0 | 0 | Identical inputs give different certified outputs. |
| Marked Kummer lattice | 0 | 0 | 1 | Contraction proves rounding for every $m$ once $k$ is chosen. It predicts no cell weight. |
| Triadic curve-and-Swan law | 1 | 2 | 1 | Actual curve data explain the triadic table. The dyadic $(\mathrm{III},6)$ discrepancy separates the universal extrapolation. |
| Quartic valuation and explicit good model | 2 | 2 | 1 | One orthogonal basis excludes every witness at the quartic valuation. The flex gives a field where the same tensor succeeds. |
| Curve-dependent log/prismatic cohomology as a predictor | 0 | 0 | 0 | No specified functor has yet produced the witness threshold for these cells. |
| IUT valuation-linear $q$-pilot considered in the fifth geometry | 0 | 0 | 0 | The local valuation carrier in the Opus comparison supplies no additional conductor estimate here. The multiradial inequality is outside the six audited claims. |

**Twin-Blind Gauge decision.** Test 1 rules out bounded-precision, bounded-oscillation conductor recovery. Test 2 requires prime-indexed information beyond the small-support Weil functional. Test 3 fails for the proposed specialized Buium Wronskians, including nonconstant lifts. Test 4 is satisfied by the support of the actual admissible set. No tested construction supplies a global positivity estimate, a new implication linking the 41 statements, or a uniquely forced definition of the integers. [Four tests](opus_w16_five_foundational_geometries_of_z.md#L417-L425) · [Pinned account of the fifth geometry](opus_w16_five_foundational_geometries_of_z.md#L277-L294)

## 9. Verification record

Run the verifier from the repository root with `uv run --offline --with sympy python3 -B attacks/checks/astra_w16_audit_5geom_breuil_kisin_check.py`. Use `--stage quartic` for the short certificate, `--selftest` for mutation and checkpoint controls, or supply `--checkpoint FILE` in scratch and later add `--resume`. Each stage has a 15-second elapsed-time limit. The checkpoint binds source pins, live Atlas digests, verifier code and runtime versions and is replaced atomically after each successful stage.

| Stage | Seconds | Stage | Seconds |
|---|---:|---|---:|
| custody | 0.0994 | integers | 0.0060 |
| first-jet | 0.0167 | rings | 0.0104 |
| galois | 0.0041 | convex | 0.0581 |
| blindness | 0.0088 | tropical-weil | 0.0024 |
| lifts | 0.0370 | weights | 0.0048 |
| quartic | 0.0126 | atlas | 0.6940 |

Python 3.14.6 and SymPy 1.14.0. Full run **12/12 in 0.9618 s** after imports, including checkpoint writes. The self-test rejected **19/19** targeted mutations and passed three checkpoint controls in **0.5826 s**. A real resume reused 10 stages and reran custody and live screens in **0.8077 s**, reproducing facts SHA-256 `b438476feb16e64fe73a792ff576bae687dded64dd305ccaf97e8e45d3b3a274`. The verifier is 30,089 bytes with SHA-256 `f0d047f598ca9435ff9b191657fa9ad626bfb79c24ed1a2b92b97075c1d5d544`.

All four live `--screen` subprocesses returned their expected results. The stable-only prediction was `KILLED` with `WILD_SLOPE_MISMATCH` (exit 1). The valuation-linear positivity claim was `KILLED` with `CONSERVATION_COLLAPSE` (exit 1). The supplied-weight candidate and zero-gain rational `8w4_Q` control both returned `NOT_YET_REFUTED` (exit 0). The screen schema has a rational `8w4_Q` key. The quartic decision comes from the independent all-witness argument. A separate live `--verify-atlas` returned **10/10 SI-01–SI-10**, 33/33 documentation literals and exit 0. The live page and checker hashes were `0094b05d80a06e4b6b3ba82732e14487b40a2bf4eea3986af8cd6025687ca8d7` and `49e5ad5f6385c068ef42831eb154372648b211673f92f96336debb9ac7cdd508`. [Atlas controls](../../calibration/ATLAS.md#L9-L27) · [Live screen implementation](../../tools/check_calibration_atlas.py#L806-L873)

## List A · Technical uncertainties

- **A-1.** The sharp quartic original-coordinate weight lies in $[13/16,9/8]$ by this audit. Equality at the lower endpoint for the supremum over *all* valuations is open.
- **A-2.** A marked, curve-dependent integral or logarithmic prismatic complex could retain descent and all-valuation information absent from the geometric good fibre. An intrinsic construction of the mark and a comparison with the archive predicate are missing.
- **A-3.** Exact single-place inputs and discontinuous archimedean readouts fall outside finite-precision blindness. A global conductor bound with the required archimedean control remains open.
- **A-4.** The small-window identity uses the classical Hecke explicit formula and finite abelian Frobenius theory away from ramification. Large-support positivity, a zero-free strip and a global relative Lambda structure including the ramified primes are separate questions.
- **A-5.** Convexification is relative to the already admissible local section set. The full graded family of mass predicates, arithmetic descent and nonlinear membership tests can contain additional information.
- **A-6.** The algebraic and analytic obstructions verified here do not settle the common foundation of the 41 statements. No new archive implication was established.

## List B · High-impact load-bearing claims

- **B-1 · CONFIRM.** The odd-prime orders are exactly $v_p(abc)-1$ on all three pairs. The good-prime divisibility, radical product and minimal glued integer follow.
- **B-2 · CONFIRM.** For distinct odd summands the defect is $v_2(a-b)-v_2(c)\ne0$. The Hensel correction is $1+T$ and the mod-4 oriented sign is negative.
- **B-3 · CORRECT.** The graded algebra has no 2-derivation and the Breuil–Kisin element is distinguished. Its Hodge–Tate quotient is $R/(C-1)$. The full grading requires an extra variable or an ordinary, Frobenius-unstable ambient embedding.
- **B-4 · CONFIRM with domain.** The coset cycle type is $(1,1,5,5)$, $\operatorname{Aut}(F_{12})=C_2$, and the absolute lifts fail at five-cycle primes on all three global or $p$-semilocal integer rings. The two relative pairs are $\{c^{\pm1}\}$ and $\{c^{\pm2}\}$. Completed local factors admit Frobenius.
- **B-5 · CONFIRM with domain.** The evaluation supremum erases all differences from the actual feasible set's absolutely convex hull. Restriction before taking the hull is essential.
- **B-6 · CONFIRM with precision.** CRT, fixed-modulus PNT and the archimedean transport give exact congruences and valuation vectors, arbitrarily close normalized profiles and divergent conductor gaps. Tropical Leibniz forces translations or bottom, and the Weil distributions coincide on $(1/2,2)$.
- **Phase IV and SI-04(b).** The residue theorem and the $1,3,5$ ultrametric counterexample exclude the proposed lift mechanism. The bare prism, base log chart and good-fibre Newton slopes fail to predict Z1. The quartic rejects $8\omega_0^4$ and the specified larger good field accepts it.
