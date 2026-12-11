# Binary icosahedral lifts, tensor cones and the oriented explicit formula

**Stage B · Wave 17 · Lane 1.** All source citations refer to research pin `7d4212cbc9ad1ee71d809e1182ab4d0d001c67a5`. The working checkout was already one commit ahead when the investigation began. The 346,624-byte archive has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The verifier compares all 41 regular members byte-for-byte with the pinned Git blobs. The results below use theorems of classical number theory, finite group calculations and exact certificates. The archive statements themselves end in placeholders. [Artin, lines 42–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L60) · [Dedekind, lines 10–24](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) · [ERH, lines 8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14)

The determinant-one lift with inertia of order three has conductor \(41959^2\), complex conjugation \(-I\), and root number \(-1\). Allowing all finite scalar twists lowers the minimum conductor to \(41959\). A sextic principal ideal detects each of the two signs needed for the complete twist formula. For the quotient group \(A_5\), seven rays describe all proper monomial inductions and two further rays account for every nontrivial irreducible power of degree at least two. An off-line divisor invisible to **all** monomial Weil tests is impossible. A normalized finite-prime deformation realizes such a divisor under weaker axioms and exposes the exact local bound it violates.

## 1. The binary lift and its conductor

Put \(P=41959\) and \(h(t)=t^5-t^4-18t^3-15t^2+13t+3\). Write \(L\) for the splitting field, \(K=L^{A_4}\), \(F_6=L^{D_{10}}\), and \(F_{12}=L^{C_5}\). Here \(D_{10}\) has order ten. The discriminant \(P^8\) belongs to \(F_{12}\). The degree-60 Galois field has discriminant \(P^{40}\). Fix a projective embedding \(A_5\subset \mathrm{PGL}_2(\mathbb C)\). The conclusions also hold for its outer conjugate.

The polynomial has five real roots, discriminant \(P^2\), and is irreducible modulo 2. Modulo \(P\) it is \((t+12190)(t+16862)(t+4302)^3\). The quintic index divides \(P\), and index \(P\) would give a nontrivial field of discriminant 1, excluded by Minkowski. Dedekind factorization gives two fixed roots and a tame totally ramified cubic at \(P\). Thus the decomposition and inertia groups coincide with \(C_3\). Transitivity and inertia give group order divisible by 15 inside \(A_5\). There is no subgroup of order 15 (such a group is cyclic) or 30 (index two), so the group is \(A_5\). On \(A_5/C_5\) inertia has four orbits of size three. This gives \(D_{F_{12}}=P^8\) and complete splitting of the four primes in \(L/F_{12}\). [Pinned local proof, lines 63–75](../wave-16/carbon_w16_attack2_t3_gl1_and_class2_dyadic.md#L63-L75)

### 1.1 The class in the Brauer group

Pull back \(1\to\mu_2\to 2.A_5\to A_5\to1\) from \(\mathrm{SL}_2(\mathbb C)\). This is the spin obstruction \(w_2\) for the projective rotation representation. Its local invariants in \(\frac12\mathbb Z/\mathbb Z\) are all **zero**.

| Place | Reason the local pullback splits |
|---|---|
| Real | The projective conjugation is 1. Either scalar \(+I,-I\) lifts the local homomorphism. |
| \(P\) | The inverse image of \(C_3\) is \(C_6\). Its unique order-three subgroup maps isomorphically to \(C_3\). |
| Every other finite prime, including 2 | Lift Frobenius to any element above its image, sending inertia to 1. The unramified quotient \(\widehat{\mathbb Z}\) admits this continuous lift even when the lift of Frobenius doubles its order. |

The Kummer sequence identifies \(H^2(G_{\mathbb Q},\mu_2)\) with \(\operatorname{Br}(\mathbb Q)[2]\). The Brauer–Hasse–Noether injection into the local Brauer groups gives \(w_2=0\). A global lift exists. Its image surjects onto \(A_5\) and cannot be an isomorphic section, since every lift of a nonidentity involution has square \(-I\). Hence the image is \(2.A_5\).

Two determinant-one lifts over the fixed projective map differ by a quadratic character. At a good prime the unwanted inertia of any one lift is scalar. At \(P\) its discrepancy from the order-three lift is quadratic. These finitely many inertia characters can be prescribed simultaneously by a rational quadratic character. At odd \(q\) use the character of discriminant \(q^*=(-1)^{(q-1)/2}q\). At 2 the characters of discriminants \(-4,8\) generate all quadratic characters of \(\mathbb Z_2^\times\). The product corrects the specified restrictions. A residual character unramified at every finite prime is trivial over \(\mathbb Q\). This constructs and characterizes a unique lift \(r\) unramified away from \(P\) with order-three inertia.

The two inertia eigencharacters of \(r\) are inverse nontrivial cubics. Every determinant-one lift at \(P\) has zero-dimensional invariant space and is tame there. Thus the binary minimum is **\(P^2=1,760,557,681\)**. Precisely \(r\) and its twist by the quadratic character of discriminant \(-P\) attain it for the fixed projective map. The latter has order-six inertia. For a finite \(\mathrm{GL}_2\) lift a scalar character can cancel one eigencharacter. The local exponent is always at least one since the projective inertia is nontrivial. Either primitive Dirichlet cubic modulo \(P\) cancels one line and ramifies nowhere else. The unrestricted minimum is **\(P\)** with nontrivial determinant. Its image is a scalar extension of the binary group.

### 1.2 Two norm certificates determine the signs

The real place in §1.1 supplies no preference between \(+I\) and \(-I\). The following calculation resolves this ambiguity for \(r\) and determines the scalar at a \(P\)-adic uniformizer as well.

Let \(b\) be the sum of adjacent root products on a pentagon on the five ordered real roots of \(h\). The six pentagons in its \(A_5\) orbit have distinct sums. Their stabilizer is \(D_{10}\). Their monic orbit polynomial is
\[
f(t)=t^6+54t^5+937t^4+4572t^3-24918t^2-286363t-674486.
\]
This identifies \(\mathbb Q(b)=F_6\). To certify the coefficients, isolate the five roots of \(h\) in rational intervals of width \(10^{-22}\), form the six orbit sums and multiply the six linear polynomials by interval arithmetic. Each coefficient interval contains exactly one integer. Galois invariance and algebraic integrality supply the integer hypothesis. The sextic polynomial discriminant is \(6151^2P^4\). The field discriminant is \(P^4\) by the two length-three inertia orbits on \(A_5/D_{10}\). In particular the power basis is maximal at every prime used below, including \(P\).

In the binary field of \(r\), the inverse image of \(D_{10}\) is the dicyclic group of order 20. A lift of a reflection squares to the central \(-I\), inverts the rotations, and generates the quotient by the order-five subgroup. This quotient is cyclic of order 4. Its faithful character \(\eta\) over \(F_6\) satisfies \(\eta^2=\theta\), the quadratic character of \(F_{12}/F_6\). The quartic extension is unramified at every finite prime of \(F_6\), including those above \(P\) because the inertia of \(r\) has order three. All six real components have the same sign exponent \(e\in\{0,1\}\), since complex conjugations are conjugate and scalar in the binary field. Global reciprocity on a principal ideal reads
\[
\eta((z))=\operatorname{sgn}(N_{F_6/\mathbb Q}z)^e,\qquad r(c)=(-1)^e I .
\]
The inverse Artin-map convention gives the same signs in these two applications.

The following rows give numerators of elements \(z=n(b)/6151\) in descending powers of \(b\).

| Element | Coefficients of \(n\) | Norm |
|---|---|---|
| \(z_\infty\) | \(-2057,-98333,-1318747,-1248784,58987919,225164126\) | \(-(2^3\cdot23\cdot41^2)^2\) |
| \(z_P\) | \(-672,-31000,-384259,16320,17222786,53410119\) | \(P\cdot89^2\) |

In each case \(\operatorname{Res}_t(f(t),Y-n(t)/6151)\) is monic in \(\mathbb Z[Y]\) and yields the listed norm. The gcd of \(f,n\) at each prime of the norm is a single linear factor. For \(z_\infty\) its roots are \(0,5,-2\) at \(2,23,41\). For \(z_P\) they are \(16930,38\) at \(P,89\). These tests determine each ideal exponent from the rational norm, since the residue degree is one. Write \(\mathfrak q_\ell\) for the corresponding degree-one prime. The quintic at 2 and 41 has type \((5)\), so \(\theta(\mathfrak q)=+1\). At 23 and 89 it has type \((1,2,2)\), so the Frobenius fixing the chosen pentagon is a reflection and \(\theta(\mathfrak q)=-1\).

The negative norm gives
\[
(-1)^e=\theta(\mathfrak q_2)^3\theta(\mathfrak q_{23})\theta(\mathfrak q_{41})^2=-1.
\]
Thus \(r(c)=-I\). The positive norm gives \(1=\eta(\mathfrak q_P)\theta(\mathfrak q_{89})\), so \(\eta(\mathfrak q_P)=-1\). The local decomposition group over the completed sextic at \(\mathfrak q_P\) is central, and its unramified Frobenius acts by \(-I\). [Executable resolvent and norm certificates](../checks/astra_w17_z2_a5_lifts_cone_and_offline_obstruction_check.py)

To identify the full local pair on \(\mathbb Q_P^\times\), put \(a=-4302\). In the cubic factor a root displacement \(y=t-a\) has valuation \(1/3\), normalized by \(v(P)=1\). Taylor expansion gives
\[
 y^3/P\bmod\mathfrak p=
 -\frac{h(a)/P}{(a+12190)(a+16862)}=36258 \pmod P .
\]
The linear and quadratic Taylor coefficients vanish modulo \(P\), and the cubic coefficient is the displayed denominator modulo \(P\). The residue \(36258^{(P-1)/3}\equiv1\pmod P\). Cubing is bijective on principal units, so the totally ramified local field equals \(\mathbb Q_P(\sqrt[3]{P})\). In particular \(P\) is the norm of a uniformizer. By local reciprocity compatibility with that norm, \(r(\operatorname{rec}_P P)=-I\). If \(\kappa\) is either primitive cubic Dirichlet character modulo \(P\), its local component has value 1 on \(P\). We have obtained
\[
 r_P=\nu\otimes(\kappa_P\oplus\bar\kappa_P),\qquad \nu\text{ unramified},\quad \nu(P)=-1.
\]

### 1.3 All finite scalar twists, including the sign characters

Write \(f(\lambda)\) for the conductor of the primitive character inducing a Dirichlet character \(\lambda\), \(a_P(\lambda)=v_P f(\lambda)\), and \(W(1)=1\). For every finite scalar twist \(\chi\),
\[
\boxed{\quad N(r\chi)=f(\chi\kappa)f(\chi\bar\kappa),\qquad
W(r\chi)=-(-1)^{a_P(\chi\kappa)+a_P(\chi\bar\kappa)}
             W(\chi\kappa)W(\chi\bar\kappa).\quad}
\]
Here \(W(\lambda)=\tau(\lambda)/(i^{b_\lambda}\sqrt{f(\lambda)})\) uses the primitive Gauss sum with positive additive exponential and \(\lambda(-1)=(-1)^{b_\lambda}\).

For the proof compare the local epsilon factors to those of \(\chi\kappa\oplus\chi\bar\kappa\). At a finite \(q\ne P\) the two untwisted pairs are unramified of determinant one. If \(\chi_q\) ramifies, the unramified eigenvalues enter to the same power and their product is one. At \(P\) an unramified twist multiplies epsilon by its Frobenius value to the conductor exponent, for the standard additive character of conductor zero. This gives the displayed power of \(-1\). At infinity the two equal parities are both reversed relative to the comparison pair. The quotient of the two-dimensional archimedean root numbers is \(-1\) for either parity of \(\chi\). The local dimension formula for conductors gives the first equality.

* For every quadratic \(\chi\), including the trivial one, the comparison characters are conjugate and their root numbers multiply to 1. Their \(P\)-exponents are both one. Thus **\(W(r\chi)=-1\)** and \(N(r\chi)=P^2(f(\chi)/P^{a_P(\chi)})^2\). The only \(P\)-power conductor in the determinant-one family is \(P^2\). Oddness of the signed central order of the spin \(L\)-function follows from its functional equation. A zero requires holomorphy there.
* For \(\chi=\kappa^{\pm1}\), the conductor is \(P\), and the root number is the Gauss root number of the remaining nontrivial cubic. For primitive \(\chi\) of conductor \(P^k\), \(k\ge2\), both comparison characters have conductor \(P^k\), giving **\(P^{2k}\)**. In the product of Gauss sums, summing over \(1+jP^{k-1}\) first forces the unit being summed over into a single nonzero residue class modulo \(P\). The two cubic characters there cancel. Hence \(W(r\chi)=-W(\chi)^2\).
* For example, on units modulo \(P^2\) choose the even character trivial on Teichmüller lifts with \(\chi(1+Pj)=\exp(2\pi i j/P)\). The inner sum selects residue \(-1\), giving \(\tau(\chi)=P\exp(-2\pi i/P^2)\). This conductor-\(P^4\) twist has root number **\(-\exp(-4\pi i/P^2)\)**. Thus a sign-valued answer for every \(\mathrm{GL}_2\) twist is false.
* The distinct quadratic **Hecke** sign inductions from \(D_{10}\) and \(S_3\) have degrees 6 and 10, rational conductors **\(P^4,P^6\)** and global signs **\(+1,+1\)**. Their \(L\)-functions are quotients of zetas for quadratic extensions of the fixed fields, hence have positive functional-equation sign. For any quotient character \(v\) the tame exponent at \(P\) is \(2(v(1)-v(3A))/3\). On \(1,3,3',4,5\) this gives \(0,2,2,2,4\). On the two \(C_5\) nontrivial inductions it gives 8. For all five \(A_5\) characters the local calculation gives root number \(+1\). At \(P\) each nontrivial cubic local character pairs with its inverse, whose local root-number product is its value at \(-1\), equal to 1. All other finite factors are unramified and the real representations here have trivial complex conjugation. [Signed inductions and cyclic Hecke signs](../wave-16/carbon_audit_w16_6p5.md#L106-L127)

### 1.4 What follows at the centre and on the boundary

Use positive order for a zero and negative order for a pole. Write \(n_i=\operatorname{ord}_{s_0}L(s,i)\). Brauer meromorphy suffices for this notation. At real \(0<s<1\), the alternating eta series is positive and \(1-2^{1-s}<0\), so \(\zeta(s)<0\). In particular \(n_1=0\). Since \(L_4=\zeta_K/\zeta\), **\(L_4\) is holomorphic on the whole real interval**. At \(1/2\), \(L_4\ne0\) is exactly \(\zeta_K(1/2)\ne0\). The Hecke function \(L_5\) is entire by its induction from a nontrivial linear character of \(A_4\). Writing \(\Theta_D,\Theta_S\) for the two Hecke sign inductions gives
\[
  \Theta_D=3+3',\qquad \Theta_S=3+3'+4,\qquad
  n_{\Theta_S}-n_{\Theta_D}=n_4\ge0 .
\]
Every denominator zero cancels in this quotient at the centre. Equality of the two orders there is equivalent to nonvanishing of \(L_4\). All four nontrivial irreducibles have **even** signed central order, by the positive signs and the regular nonzero gamma factors. This permits even positive orders and, for \(3,3'\), even negative orders subject to the induction inequalities of §2. No central nonvanishing for \(3,4,5\) follows from these identities and signs alone. The vector \(2(0,-1,1,0,1)\) obeys these order constraints. Taking nonnegative even coordinates also permits central zeros. These vectors certify compatibility of signed orders with the stated constraints.

More precisely put \(p=n_{\Theta_D}\) and \(q=\operatorname{ord}_{s_0}(L_3/L_{3'})\). Then \(n_3=(p+q)/2,\ n_{3'}=(p-q)/2\). Both factors are regular exactly when \(|q|\le p\), and both are regular and nonzero exactly when \(p=q=0\). At the centre \(p+q,p-q\) are divisible by four. The Brauer reduction identifies \(q\) with the difference of the two cyclic Hecke orders, leaving these integers to be determined.

On \(\Re s=1\) all nontrivial Artin factors are holomorphic and nonzero. For a number field the Euler logarithm and \(3+4\cos u+\cos 2u\ge0\) imply \(\zeta_F(\sigma)^3|\zeta_F(\sigma+it)|^4|\zeta_F(\sigma+2it)|\ge1\) for \(\sigma>1\). The simple pole at 1 excludes a zero at \(1+it\), \(t\ne0\), by passage to the limit. For a finite cyclic extension the zeta product over Hecke characters, their entirety for nontrivial characters, and the simple pole of both zetas give nonvanishing at 1 as well. Brauer's signed linear induction formula transfers these facts. At 1 the Artin order is \(-\langle\chi,1\rangle\) by Frobenius reciprocity. At any other interior complex point where \(\zeta(s_0)\ne0\) the same quintic quotient proves local holomorphy of \(L_4\).

## 2. Positive cones in the representation ring

Use spectral coordinates \(1,3,3',4,5\), class sizes \(1,15,20,12,12\), and classes \(1,2A,3A,5A,5B\). Put \(\phi=(1+\sqrt5)/2,\ \bar\phi=1-\phi\).

| Character | 1 | 2A | 3A | 5A | 5B |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 3 | 3 | −1 | 0 | \(\phi\) | \(\bar\phi\) |
| 3′ | 3 | −1 | 0 | \(\bar\phi\) | \(\phi\) |
| 4 | 4 | 0 | 1 | −1 | −1 |
| 5 | 5 | 1 | −1 | 0 | 0 |

The rotation representation has traces \(1+2\cos(2\pi k/5)\) on rotations of order five. Interchanging the two classes gives its conjugate. The deleted five-point permutation representation gives 4, and the traceless symmetric square of 3 gives 5. Orthogonality and the dimension sum \(1+9+9+16+25=60\) certify the table.

### 2.1 Closed multiplicities and finite generators

For \(d\ge1\) put \(t=(-1)^d,\ L_n=\phi^n+\bar\phi^n\) (Lucas numbers). The following are vectors **before division by 60**. The degree-zero power is the trivial character.

| Power | \(60\) times the multiplicity vector |
|---|---|
| \(3^d,\ n=3^d\) | \((n+15t+12L_d,\ 3n-15t+12L_{d+1},\ 3n-15t-12L_{d-1},\ 4n-12L_d,\ 5n+15t)\) |
| \((3')^d\) | exchange coordinates \(3,3'\) of the preceding row |
| \(4^d,\ n=4^d\) | \((n+20+24t,\ 3n+12t,\ 3n+12t,\ 4n+20-24t,\ 5n-20)\) |
| \(5^d,\ n=5^d\) | \((n+15+20t,\ 3n-15,\ 3n-15,\ 4n+20t,\ 5n+15-20t)\) |

Indeed \(60m_i=\sum_c |c|\chi(c)^d\chi_i(c)\), and \(\phi\bar\phi=-1\). All the irreducibles are real, so their Rankin–Selberg character squares are the displayed tensor squares.

Let \(e_i\) denote the spectral basis. The real cone \(M\) of proper monomial inductions has the following seven extreme rays.
\[
\begin{array}{c|l@{\qquad}c|l}
 A&e_1+e_4&B&e_1+e_5\\
 C&e_3+e_{3'}&D&e_3+e_{3'}+e_4\\
 E&e_3+e_4+e_5&J&e_{3'}+e_4+e_5\\
 G&e_5&&
\end{array}
\]
Here \(A,G\) come from \(A_4\), \(B,C\) from \(D_{10}\), \(D\) from \(S_3\), and \(E,J\) from \(C_5\). Frobenius reciprocity gives all distinct rows within each subgroup type in the table below. Repeated conjugate linear characters yield the same rational row whenever indicated by the count.

| Subgroup | Number of subgroups | Linear characters per subgroup | Distinct rows as sums of rays |
|---|---:|---:|---|
| 1 | 1 | 1 | \(A+3D+5G\) |
| \(C_2\) | 15 | 2 | \(A+D+3G,\ 2D+2G\) |
| \(C_3\) | 10 | 3 | \(A+D+G,\ D+2G\) |
| \(V_4\) | 5 | 4 | \(A+2G,\ D+G\) |
| \(C_5\) | 6 | 5 | \(B+C,\ E,\ J\) |
| \(S_3\) | 10 | 2 | \(A+G,\ D\) |
| \(D_{10}\) | 6 | 2 | \(B,\ C\) |
| \(A_4\) | 5 | 3 | \(A,\ G\) |

In the five-letter action every intransitive subgroup fixes a point or preserves a partition \(2+3\), and lies in \(A_4\) or \(S_3\). A proper transitive subgroup has order \(5,10,15,20,30\). Orders 15 and 30 were excluded above. At order 20 its Sylow 5-subgroup would be normal and its normalizer has order ten. The remaining groups lie in \(D_{10}\). Sylow counts and the point or pair stabilizers give the middle columns. Thus **58/158/16** counts proper subgroups, inductions and distinct vectors. Including \(A_5\) itself adds the single row \(e_1\), recovering the pinned **59/159/17**. Each of the seven listed rays is indispensable by its support and coordinates. For example, support on \(3,3',4\) allows only \(C,D\), and \(C\) has no \(4\).

Adjoining all nontrivial irreducible powers of degree \(d\ge2\) gives exactly
\[
 T=M+\operatorname{cone}(U,V),\quad U=e_1+e_3+e_5,\quad V=e_1+e_{3'}+e_5.
\]
Both new rays are extreme by support. The proof works for every degree. To see that \(M\) is stable under tensoring with any genuine representation, restrict the other factor to the inducing subgroup and decompose there. Every proper subgroup is monomial. The dihedral pairs induce from rotations, and the three-dimensional \(A_4\) character induces from \(V_4\). Transitivity of induction gives stability. Now \(3^2=U,\ (3')^2=V,\ 4^2=A+C+G,\ 5=G,\ 3^3=U+C+E,\ 3^4=3E+3C+2B+A+2G\in M\). Exchange \(3,3'\) for the other powers. The cone for just the three named bases \(3,4,5\) omits \(V\). Allowing \(d=1\) adds the chosen basis characters themselves. Including \(1\) and all four nontrivial degree-one powers gives precisely the full nonnegative spectral orthant. Declaring a degree-one factor holomorphic supplies the desired analytic input already.

### 2.2 Farkas duals, arbitrary squares and pole tests

For a vector \(v=(a,b,c,d,e)\) the complete dual test for \(T\) is
\[
a+d,\ a+e,\ b+c,\ b+c+d,\ b+d+e,\ c+d+e,\ e,\ a+b+e,\ a+c+e\ \ge0.
\]
Drop the last two inequalities for \(M^*\). This is an if-and-only-if by the finite generator proof and the finite-dimensional bipolar/Farkas theorem. A local order lower bound on a target follows from these homogeneous inequalities exactly when its vector belongs to the corresponding primal cone. One may add measured orders or known analytic equalities as separate linear constraints.

The different cone of **pointwise nonnegative** virtual characters consists exactly of the integral vectors (real vectors after scalar extension) for which
\[
 a+3b+3c+4d+5e,\quad a-b-c+e,\quad a+d-e,\quad
 a+\phi b+\bar\phi c-d,\quad a+\bar\phi b+\phi c-d
\]
are all nonnegative. Its real extremal rays are the five inverse-table images of class indicators. To isolate coordinate \(i\), impose \(v_i<0\) and, if isolation means a single negative coordinate, \(v_j\ge0\) for \(j\ne i\). These inequalities are the full classification. The simple example \(\dim(i)\,1-i\) works for **each** \(i=3,3',4,5\). Pointwise positivity applies to traces of powers of Frobenius and their inertia averages, hence to Euler logarithm coefficients and by exponentiation to the Dirichlet coefficients. It supplies no divisorial nonnegativity in the strip. In particular \(a=\langle v,1\rangle=0\) and pointwise nonnegativity imply \(v=0\).

In the intersection with \(T^*\) there are isolated negative coordinates for \(3,3',4\), witnessed respectively by \((3,-1,1,0,1)\), its swap, and \((2,1,1,-1,1)\). No such witness exists for \(5\), since \(G=e_5\) is monomial. The original \((1,1,1,-1,1)\) is also in \(T^*\), but its class value at \(3A\) is \(-1\).

* With \(n_1=0\), \(v=(0,-1,1,0,1)\) and its swap obey the entire dual test. The individual \(3,3'\) poles survive all these homogeneous constraints. The row \(A\) forces \(n_4\ge0\). At a hypothetical nonreal zero of \(\zeta\), allowing \(n_1>0\), the preceding \(4\)-witness also permits a pole. On \(\Re s=1\) the Hecke argument in §1.4 gives the stronger unconditional answer.
* For zero-freeness of \(\zeta_{F_{12}}\), its row is \(B+C=(1,1,1,0,1)\). The order vector \(e_5\) has \(n_1=0\) and gives strictly positive order one on this row. It respects **every** positive combination of genuine characters, including all tensor degrees and degree one. No homogeneous holomorphy test of this kind supplies the required opposite inequality.
* For a reducible \(U_0\) with no trivial constituent, all powers of degree at least two still belong to \(T\). In \(U_0^2\) the only unaccounted mixed term is \(K_0=3\otimes3'=4+5\). With multiplicities \(m,n\) we have \(m^2+n^2\ge2mn\), while \(U+K_0=E+B,\ V+K_0=J+B\). Pair each of the \(2mn\) mixed terms with one square. To multiply further, \(U\otimes3=U+C+E,\ U\otimes3'=D+J+G,\ 3\otimes4=J\), and the swapped identities, together with stability of \(M\), suffice.
* If arbitrary representations **with trivial summands** are admitted, the closed cone for all \(d\ge2\) is exactly \(M+\mathcal L(\mathrm{CP}_5)\), where \(\mathcal L(nn^{\mathsf T})=(\sum n_i i)^2\), and \(\mathrm{CP}_5\) is generated by \(nn^{\mathsf T},\ n\ge0\). Its dual requires \(v\in M^*\) and copositivity of \((\langle v,i\otimes j\rangle)_{ij}\). To prove coverage expand \((k1+U_0)^d\), \(k>0\), subtract the square \(k^d(1+dU_0/(2k))^2\). All remaining coefficients of \(U_0^j,\ j\ge2\), are nonnegative because \(\binom d2\ge d^2/4\). Rational multiples clear denominators. The dimension functional is strictly positive on the squares normalized by \(\sum n_i=1\), so their compact conical base with the finite rays gives a closed cone after taking the stated closure.
* This last distinction changes the logical quantifier. If \(n_1=0\) and **all** \((k1+i)^2\) have holomorphic \(L\)-functions at the point, then \(2k n_i+n_{i^2}\ge0\) for every \(k\), hence \(n_i\ge0\). A fixed finite list of such tests cannot give this implication for \(i=3\) from the homogeneous data. Use the order vector \((0,-1,1,0,M_0)\). Every listed power with any nontrivial constituent and \(d\ge2\) contains \(5\) (the pure nontrivial powers do, by the table or the tensor rules). Taking \(M_0\) sufficiently large absorbs all finitely many deficits. An independent upper bound on \(n_{i^2}\) would change this finite-test argument. With \(n_1>0\) the pointwise-positive \(3,4\) witnesses pair nonnegatively with every square even in this enlarged cone. For odd powers use the preceding reduction. Positivity of the Rankin–Selberg **Euler coefficients** is weaker than holomorphy of the corresponding \(L\)-function at an interior point.

## 3. Pseudo-Artin deformations and the global hypothesis

### 3.1 Two impossibilities and one open interpretation

Fix an off-line point in the open strip. For a meromorphic multiplicative assignment on the additive representation lattice, orders define a linear functional \(v\). Full separate Weil positivity on all monomial characters, with their genuine explicit formula and all autocorrelation tests, puts their nontrivial zeros on the critical line by Weil's criterion. At the chosen point, holomorphy plus this positivity gives **zero order on every monomial**. Five of the proper rows already generate the integral lattice, since \(e_5=G,\ e_1=B-G,\ e_4=A-e_1,\ e_3=E-e_4-e_5,\ e_{3'}=J-e_4-e_5\). Therefore \(v=0\). This proves **impossibility** for the full-positivity alternative in the question. Only these five spanning monomial rows \(G,B,A,E,J\) need be regular and nonzero there. Conversely, under monomial holomorphy and the usual completed-function hypotheses, absence of all off-line irreducible divisors gives absence of all monomial off-line zeros and hence their Weil positivity. This equivalence concerns all coordinates together. For a single coordinate the exact requirement is the corresponding signed order inequality, for example \(n_3=n_E-n_A+n_B-2n_G\) after substitution (\(n_3=n_E-n_4-n_5\)).

If the monomial functions are **the specified actual Hecke functions of this field** on \(\Re s>1\), the same integer identities determine each meromorphic function globally by analytic continuation. The same uniqueness holds upon fixing the genuine local Euler factors and their product on that half-plane. A distinct countermodel under either matching condition is impossible. A singularity in that assignment would be an actual arithmetic result. The complete Wall 3A theorem also assumes holomorphy **and zero-freeness** for the two oriented products on \(\Re s>1/2\), in addition to its bound on \(\log^+|L|\). A postulated divisor in one of those products contradicts that gate directly. [Exact growth hypothesis and sharp theorem](astra_w17_audit_carbon_and_tame_alpha.md#L138-L154)

There is a weaker, distinct interpretation with freely chosen primes, a genuine normalized Euler product with bounded local parameters, analytic functional equations, monomial **entireness**, and only the growth clause of Wall 3A. Entireness gives inequalities on orders. It does not give nonvanishing. Any off-line divisor forces an off-line zero of at least one of the entire monomials by the spanning argument. If all those monomials are genuine Hecke functions, this would violate a Hecke GRH. For arbitrary newly chosen Euler data we have neither a construction satisfying all those conditions nor a theorem that their axioms imply GRH. Standard cuspidal automorphy gives holomorphy. Zero-freeness in the whole half-strip requires a separate result. A mere positive Euler square or a single Weil test cannot be substituted for the full separate Weil criteria.

### 3.2 A normalized model locating the failure at one prime

The strength of an impossibility theorem in the freely variable, additive interpretation can be tested exactly. For any nontrivial primitive even quadratic Dirichlet character \(\lambda\), assign \(L_1=\zeta\) and \(L_i=L(s,\lambda)^{\dim i}\) to all four other irreducibles. This assignment respects every additive induction identity, has genuine unit-bounded Euler products, the indicated degrees, positive functional-equation signs and order-zero vertical upper growth away from the trivial pole. Every induced monomial has at most the allowed simple pole at 1. An off-line zero of this Dirichlet function supplies one for \(L_3\). Thus an impossibility proof in this broader class for a real \(\beta\in(1/2,1)\) would in particular rule out real zeros throughout that interval for every such quadratic character. For complex points in the right half-strip it would imply GRH for that family. The construction imposes additive induction compatibility only. Its local characters need not come from a common \(A_5\) Frobenius class. This reduction supplies no off-line Dirichlet zero.

Take \(q=5,\ \beta=3/4\), and the real primitive even quadratic Dirichlet character \(\lambda\bmod5\). Its completed function has sign \(+1\), by the even quadratic Gauss sum. The positivity of \(D(s)=L(s,\lambda)\) for real \(s>0\) follows by grouping its series into four-term blocks. Each block equals \(f(a)-f(a+1)-f(a+2)+f(a+3)>0\) for \(f(x)=x^{-s}\), by strict convexity. Let
\[
 P_\beta(T)=(1-q^\beta T)(1-q^{1-\beta}T),\qquad
 q^sP_\beta(q^{-s})=q^s+q^{1-s}-q^\beta-q^{1-\beta}.
\]
Take either \(v=e_3\) (zero) or \(v=(0,-1,1,0,1)\) (pole). Assign
\[
 L^*_1=\zeta,\qquad L^*_i=D(s)^{\dim i}\,P_\beta(q^{-s})^{v_i}
 \quad(i=3,3',4,5)
\]
and extend by products and integer powers on the whole representation lattice. The induced assignment on \((H,\theta)\) is the value on its induced character. This realizes every induction/additivity identity, including relations between different inductions. All proper monomials are holomorphic away from the possible simple pole at 1 for a trivial inducing character, since \(v\in M^*\) and \(P_\beta(q^{-1})\ne0\). The completions have \(\Gamma_{\mathbb R}(s)^{\dim i}\), conductor \(5^{\dim i+2v_i}\), and sign \(+1\) for every irreducible. \(\zeta\) uses its usual completion. Every nontrivial monomial also has the induced positive sign. The assignment is normalized on the right and really is a signed Euler product. The pole model has \(L_3^*\) of order \(-1\) at \(\beta\), and the zero model has order \(+1\).

The zero model has \(\log^+|L_i^*|\ll_\delta \log(2+|t|)\) on the closed interior strips for the nontrivial coordinates, by the classical functional equation and polynomial strip bounds for \(D\), and boundedness of the finite polynomial there. Thus it has vertical order zero in the stated sense. The pole model also has repeated poles at heights \(2\pi k/\log 5\), and fails a uniform upper growth bound on a half-plane containing them. In **both** models the finite logarithmic coefficient at \(q^k\) from the polynomial is \(-v_i(q^{k\beta}+q^{k(1-\beta)})\log q\). This violates bounded Satake power sums. In particular the zero model is a counterexample to *entireness plus functional equations plus the growth clause*, and does not meet the Ramanujan alternative. The polynomial has a zero on each reflected vertical line. [Pinned weak-factor precedent](../wave-16/carbon_audit_w16_6p5.md#L125-L127)

There is a general obstruction for every finite-prime deformation of this type. A rational local ratio with all numerator and denominator factors \(1-\alpha p^{-s}\), \(|\alpha|\le1\), is regular and nonzero on \(\Re s>0\). A finite product has the same property. Thus no finite collection of tempered signed local changes to a genuine baseline can plant either divisor. Infinite products need analytic information about continuation beyond absolute convergence. This is the exact class excluded by the finite-prime argument.

## 4. The oriented statistic and a conductor-only envelope

Put \(\epsilon=1_{5A}-1_{5B}\) with \(3(5A)=\phi\), and \(S_X=\sum_{p\le X,\ p\ne P}\epsilon(g_p)\log p\). Let \(Q=L_3/L_{3'}=L(s,\xi_1,F_{12})/L(s,\xi_2,F_{12})\) and \(\Delta m(\rho)=m_1(\rho)-m_2(\rho)\) for the two Hecke zero multiplicities. The ramified local factors cancel. All equations use the natural logarithm.

### 4.1 Sign and the two factors of two

Since \(E-J=3-3'\) and \(3-3'=\sqrt5\,\epsilon\), the unramified logarithmic derivative at every prime power is
\[
 -Q'/Q=\sqrt5\sum_{p\ne P,k\ge1}\epsilon(g_p^k)\log p\,p^{-ks}.
\]
At a zero or pole the left side has residue \(-\Delta m(\rho)\). Perron's kernel for the prime-power sum is \(X^s/s\). Under GRH for the two Hecke functions, writing \(u=\log X\) gives the following central term and paired noncentral term in the normalized sum
\[
 \boxed{\ \mu=-2\Delta m(1/2)/\sqrt5,\qquad
 -\frac{2}{\sqrt5}\Re\sum_{\gamma>0}
       \frac{\Delta m(1/2+i\gamma)e^{i\gamma u}}{1/2+i\gamma}\ }.
\]
The latter uses symmetric summation or logarithmic smoothing. With **both** signs of \(\gamma\) the coefficient is \(-1/\sqrt5\). The factor two at the centre comes from \(1/(1/2)\), and the factor two off the centre pairs conjugates. Both root numbers are \(+1\), so the mean lies in \((4/\sqrt5)\mathbb Z\). Reversing class orientation reverses every signed expression. At \(p=5,7,11\) the Frobenius-ordered Vandermonde divided by \(P\bmod p\) gives \((-1,+1,-1)\) in the pinned prime orientation. In the character table \((\phi-\bar\phi)/\sqrt5=1\). The verifier checks the prime computation and the Perron residue separately. [Oriented relation](../wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L128) · [Calibration definition](../wave-16/fable_review_w17_phase4_and_listb.md#L61)

Prime squares contribute \(-S_{\sqrt X}\) to the prime-power sum, since squaring interchanges the five-cycle classes. Subtracting those powers to recover the prime statistic thus adds \(S_{\sqrt X}\). Under the two Hecke GRHs the latter is \(O(X^{1/4}\log^2 X)\), and powers \(k\ge3\) are \(O(X^{1/3}\log^2 X)\). The Perron pole at zero contributes \(-Q'(0)/Q(0)\) before the factor \(1/\sqrt5\). All these contributions vanish after normalization in the limiting logarithmic mean. For fixed functions \(\sum_{\gamma\ne0}|\Delta m|/(|\gamma||1/2+i\gamma|)<\infty\) by discreteness and \(N(T)=O(T\log T)\), and averaging \(e^{i\gamma u}\) over length \(Y\) costs at most \(2/(Y|\gamma|)\). Hence the mean of the noncentral series vanishes. This argument gives no field-independent lower bound on the first positive ordinate.

### 4.2 A finite Weil observable and its exact normalization

Let \(g\) be real even, compactly supported on \([-L,L]\), with \(\int g=1\), and \(H(t)=\int g(u)e^{itu}\,du\). Use a test for which the sums below converge, including the triangular test proved below. Denote the difference of the two prime-power von Mangoldt coefficients over rational norms by \(\Delta\Lambda(n)\). Equal \(P^8,\Gamma_{\mathbb R}^{12}\) cancel **both** bulk terms in the explicit formula. The prime side occurs on both contour edges, so
\[
 \sum_\rho\Delta m(\rho)H((\rho-1/2)/i)
   =-2\sum_{n\le e^L}\frac{\Delta\Lambda(n)}{\sqrt n}\,g(\log n).
\]
Conjugate ideals give a real total. Therefore the finite estimator normalized to the **same** central mean is
\[
 \widehat\mu_g=\frac{4}{\sqrt5}\sum_{n\le e^L}
 \frac{\Delta\Lambda(n)}{\sqrt n}g(\log n)
 =\mu-\frac{2}{\sqrt5}\sum_{\gamma\ne0}\Delta m(1/2+i\gamma)H(\gamma)
 \quad\text{under the two GRHs}.
\]
If summing only \(\gamma>0\) on the right, the coefficient becomes \(-4/\sqrt5\). If summing over rational prime classes on the left, \(\Delta\Lambda(p^k)=\sqrt5\,\epsilon(g_p^k)\log p\) and its coefficient becomes \(+4\). These conventions explain why using the same prefactor on a one-sided prime sum and a two-sided zero sum gives an erroneous normalization. The finite observable includes the prime powers exactly.

An independent normalization check uses the two symmetric local polynomials \((1\mp\sqrt q\,q^{-s})^2\), \(q=5\), and the triangle with \(L=2\log q\). Their ordinates are the even and odd multiples of \(\pi/\log q\), each double. The transform annihilates every noncentral ordinate and gives zero-side difference \(2\). Only \(k=1\) contributes on the prime side with \(\Delta\Lambda(q)/\sqrt q=-4\log q\) and \(g(\log q)=1/(4\log q)\). The Weil identity gives \(2\), and the normalized estimator is exactly \(-4/\sqrt5\). This is an equality test for the formula, with an independent numerical replay at 48-digit working precision.

### 4.3 A rigorously bounded remainder, with a specified optimality criterion

For \(\sigma=1/2+a>1\), the even Hadamard product of the completed entire Hecke function about \(1/2\) gives under its GRH
\[
 \sum_\gamma m_j(\gamma)\frac{a}{a^2+\gamma^2}
 =\tfrac12\log D+12\,\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}(\sigma)
   +L'_j/L_j(\sigma)
 \ \le\ C(a).
\]
Here \(D=P^8\) and \(C(a)=\tfrac12\log D+6[\psi(\sigma/2)-\log\pi]-12\zeta'/\zeta(\sigma)\), using the universal bound \(|\Lambda_j(n)|\le12\Lambda(n)\) for degree 12. This uses no prime counts of this field, zero spacings, or fitted zero-density constants. Pairing \(\pm\gamma\) in the Hadamard product yields an absolutely convergent logarithmic derivative, and the even functional equation removes the linear exponential term. The moment includes the central multiplicity.

Choose \(g_L=(1-|u|/L)_+/L\), so \(H_L(t)=\operatorname{sinc}^2(Lt/2)\ge0\). If \(La\ge2\sqrt3\) then
\[
 0\le H_L(t)\le\frac{a^2}{a^2+t^2},\qquad
 |\widehat\mu_{g_L}-\mu|\le R(a)=\frac{2a}{\sqrt5}\,C(a).
\]
Indeed \(\operatorname{sinc}^2 x\le1/(1+x^2/3)\). For \(|x|<\pi\) the sine product and \(\log(1-y)\le-y\) bound it by \(\exp(-x^2/3)\). The elementary bound \(1/x^2\) suffices for \(|x|\ge\pi\). The quadratic Taylor coefficient shows that \(La\ge2\sqrt3\) is sharp for this particular pointwise inequality. Dropping the central zeros in either nonnegative sum can only lower it. The absolute difference of the two nonnegative sums is bounded by their maximum. The triangular test follows from smooth approximation or directly from its \(O((1+t^2)^{-1})\) transform.

**Optimality.** Fix the above Poisson moment and minimize, among normalized tests, the coefficient \(c\) in \(|H(t)|\le c\,a/(a^2+t^2)\) on \(t\ne0\). Continuity at zero forces \(c\ge a\). This test attains \(c=a\). This is an exact optimum for the specified conductor-moment method. Optimizing the actual signed residual over all tests also requires information about the signed zero measure. In particular any one unresolved conjugate pair at heights tending to zero contributes arbitrarily close to \(4/\sqrt5\) in magnitude for **every** fixed normalized test, already twice the half-spacing. The existence of a close pair and cancellation between pairs are both field-specific questions.

Taking \(a=1,\ \sigma=3/2\) meets the optimal-majorant condition at every cutoff below. With \(\psi(3/4)=-\gamma_E+\pi/2-3\log2\), the exact bound is
\[
 R_*=R(1)=\frac{2}{\sqrt5}\left[4\log41959+6\big(\psi(3/4)-\log\pi\big)
                             -12\frac{\zeta'(3/2)}{\zeta(3/2)}\right]
       =42.2680106966\ldots
\]
The verifier encloses \(R_*\) in \((42.2680106966,42.2680106967)\) by interval arithmetic. For the Euler transform of the alternating eta series the inner difference in row \(j\) is \(\mathbb E[(1-e^{-T})^j]\), \(T\) gamma-distributed with shape \(\sigma\) and unit rate. Its magnitude is at most 1 and its \(\sigma\)-derivative is at most \(\sqrt{\mathrm{Var}(\log T)}=\sqrt{\psi_1(\sigma)}<2\) in absolute value for \(\sigma\ge1\), by Cauchy–Schwarz. The weights \(2^{-j-1}\) thus bound the two tails after 60 rows by \(2^{-60}\) and \(2^{1-60}\). The identity \(\eta(s)=(1-2^{1-s})\zeta(s)\) gives the certified logarithmic derivative. Independently, for \(\zeta(3/2)\) and \(-\zeta'(3/2)\) the tails past 1024 lie between the integrals starting at 1025 and 1024 of their decreasing summands, giving \((42.26,42.28)\). Taking \(a=3/2\) gives \(R(3/2)=3[4\log P-6(\log\pi+\gamma_E)-12\zeta'(2)/\zeta(2)]/\sqrt5=52.438904263\ldots\). Its certified interval is \((52,53)\) using prime powers through 4096.

Even optimizing the comparison parameter cannot resolve the half-spacing by this method. For a normalized filter the dominating coefficient is at least \(a\), including filters other than the triangle. For all \(a>1/2\), monotonicity of \(\psi\), \(\psi(1/2)=-\gamma_E-2\log2\), and \(-\zeta'/\zeta(\sigma)>0\) give
\[
 \frac{2aC(a)}{\sqrt5}>
 \frac{4\log P-6(\gamma_E+2\log2+\log\pi)}{\sqrt5}
 =10.70108498\ldots>\frac{2}{\sqrt5}.
\]
Thus **every** single-Poisson-moment upper bound formed with this universal Euler majorant and pointwise absolute domination exceeds the half-spacing, for every cutoff. The inequality is a lower bound on that class of certificates. The actual signed residual can vanish.

| Cutoff \(X\), \(L=\log X\) | Same certified GRH upper bound | Absolute contribution of one hypothetical simple real pair at \(3/4,1/4\) |
|---:|---:|---:|
| \(10^7\) | \(R_*\) | \(5.97699\ldots\) |
| \(10^{10}\) | \(R_*\) | \(16.96339\ldots\) |
| \(10^{15}\) | \(R_*\) | \(134.87349\ldots\) |
| \(10^{20}\) | \(R_*\) | \(1349.56845\ldots\) |

For any real simple pair at \(1/2\pm\delta\) the magnitude is exactly \((4/\sqrt5)[\sinh(L\delta/2)/(L\delta/2)]^2\). Its sign is negative for a numerator zero pair and positive for a numerator pole pair or a denominator zero pair. Shared divisors cancel, and other signed terms may cancel the signal. At \(10^7\) this bound cannot resolve the half-spacing \(2/\sqrt5\). At \(10^{15}\) the example pair alone exceeds the null bound, which is a comparison of sizes and gives no detection claim about the actual field. With this envelope there is **no finite cutoff** at which it falls below the half-spacing. An exact universally optimal cutoff cannot be inferred from the data given.

For the *raw* uniform logarithmic average on \([\log(2\cdot10^4),\log(10^7)]\) the noncentral Perron multiplier is \(e^{it u_c}\operatorname{sinc}(t\ell/2)/(1/2+it)\), where \(\ell=\log500\) and \(u_c\) is the midpoint. Squaring and applying the sinc estimate with \(a\ge1/2\) and \(\ell a\ge\sqrt{12}\) bounds its modulus by \(2a^2/(a^2+t^2)\). Summing absolute values gives \(2R_*\) for the zero part. The endpoint term contributes at most \(R_*/\sqrt{2\cdot10^4}\), since \(Q'/Q(0)=-Q'/Q(1)\) and the positive Poisson kernel at \(1/2\) is bounded by \(2a\) times that at \(a\). Prime powers are then subtracted as in §4.1, or bounded explicitly by averaging \(e^{-u/2}\sum_{k\ge2,\,2\le n\le e^{u/k}}\log n\). This distinguishes the original raw statistic from the finite Weil test.

### 4.4 An exact moment using just the conductor and the gamma term

There is also a filter whose controlling moment uses **no local coefficient bound at all**. Set \(l=\log2\), let \(g_l\) be the unit-mass triangle, and denote its sinc-squared transform by \(H_l\). Every finite term in the individual Weil formula vanishes, including \(N\mathfrak p=2\) because \(g_l(l)=0\). Under the individual GRHs the common nonnegative moment is exactly
\[
 M_l=\sum_\gamma m_j(\gamma)H_l(\gamma)
 =\frac1l\left[\log D+12\left\{-\log\pi+\psi(1/4)+
 \frac{\psi_1(1/4)-2^{-1/2}\sum_{k\ge0}4^{-k}/(k+1/4)^2}{2l}\right\}\right].
\]
Here \(\psi_1\) is the trigamma function. To derive this value, the archimedean part for one real gamma factor is \(1/\pi\) times the integral of \(H_l(t)\Re(\Gamma'_{\mathbb R}/\Gamma_{\mathbb R})(1/2+it)\,dt\) over the real line. Fourier inversion and the digamma integral multiply \(1/l\) by
\[
 -\gamma_E-\log\pi+\int_0^\infty
 \frac{e^{-v}-(1-v/(2l))_+e^{-v/4}}{1-e^{-v}}\,dv .
\]
Expanding the denominator gives an absolutely summable series of integrated differences. The \(k\)-th term is \(1/(k+1)-1/(k+1/4)+(1-e^{-2l(k+1/4)})/[2l(k+1/4)^2]\). The elementary special values are \(\psi(1/4)=-\gamma_E-\pi/2-3\log2\) and \(\psi_1(1/4)=\pi^2+8\,\mathrm{Catalan}\).

For \(L>l\), convolve \(g_l\) with \(g_{L-l}\). The result has support \([-L,L]\), central transform value 1, and \(0\le H_l H_{L-l}\le H_l\). The coefficient 1 is optimal for domination by this exact moment, by continuity at the centre. Consequently its residual has absolute value at most \(2M_l/\sqrt5=91.0411803598\ldots\). The verifier certifies \(91.04117<2M_l/\sqrt5<91.04119\) by a geometric tail after 30 terms. Section 4.3 gives a smaller upper bound for its own triangle by using the universal degree-12 Euler bound. Both estimates are conditional on GRH and are independent of field-specific prime counts.

The underlying Weil identity is essential to both arguments. For bare functional equations with the same gamma factors and conductor, multiplying an entire even completion by \(((s-1/2)^2+h^2)^m\) preserves those data and adds \(m\) copies of each ordinate \(\pm h\). This changes the noncentral spectral sum by \(2mH(h)\), arbitrarily large for fixed small \(h>0\). It changes the arithmetic side. Thus a bound using the numerical conductor and gamma factors literally in isolation, without a relation to primes or a zero-counting hypothesis, is impossible.

## Gate C Strength Ledger

| Universal archive statement | Concrete benchmark and exact logical arrow | Foundational Leverage |
|---|---|---|
| Artin holomorphy, all number fields and irreducibles | **Unconditional special case** \(\mathrm{ZFC}\Rightarrow\) lift existence, both conductor minima, all twist signs or phases, regularity on \(\Re s=1\). Positive proper monomial induction plus nontrivial irreducible powers \(\nRightarrow n_3\ge0\) from local order inequalities. | Quartic reciprocity on two sextic principal ideals recovers binary data erased by projectivization. |
| Dedekind quotient and compositum, all fields | **Unconditional special case** \(\mathrm{ZFC}\Rightarrow L_4\) regular wherever \(\zeta\ne0\), including the real open strip, with exact signed-denominator cancellation there. The universal quotient and compositum assertions stay open. | The same finite induction cone supplies both the quintic quotient and its precise obstruction when the base zeta vanishes. |
| ERH, all Dedekind zetas | **Conditional** two cyclic Hecke GRHs \(\Rightarrow\) the stated finite H3 envelope and limiting mean. Full monomial Weil positivity \(\Rightarrow\) no off-line Artin divisor. Divisor absence for all coordinates \(\Rightarrow\) monomial Weil positivity under the explicit-formula hypotheses. | The difference of the two induced characters cancels the entire conductor and gamma terms while retaining the signed zero multiplicities. |

## List B — High-impact load-bearing claims

1. **Proved.** All local \(w_2\) vanish. The determinant-one minimum is \(P^2\) with two minimizers per projective map. The unrestricted finite scalar minimum is \(P\). Two explicit principal ideals give \(r(c)=r(\operatorname{rec}_P P)=-I\) for the order-three-inertia normalization. All determinant-one twists have sign \(-1\), the two sign-Hecke inductions have sign \(+1\), and §1.3 gives every scalar twist.
2. **Proved.** Seven extreme rays describe the proper monomial cone. Two more suffice for all positive combinations of nontrivial irreducible powers of degree at least two. The exact dual separates individual poles where allowed and exhibits a permissible dodecic zero order even with all genuine-character holomorphy inequalities.
3. **Proved.** The quintic quotient is regular on the real open strip. All nontrivial Artin factors are regular and nonzero on \(\Re s=1\). Full monomial Weil positivity excludes any independent off-line divisor. Tempered finite-prime modifications preserve the open right half-plane divisor of their baseline.
4. **Proved with stated hypotheses.** The positive-height Perron coefficient is \(-2/\sqrt5\), the central mean spacing is \(4/\sqrt5\), and the two-sided normalized Weil prime coefficient is \(+4/\sqrt5\). Under the two indicated GRHs the triangular filter attains the optimal Poisson-majorant coefficient and has the explicit upper bound \(R_*\).

## List A — Technical uncertainties and open questions

1. Individual central nonvanishing for \(L_3,L_{3'},L_4,L_5\) is undetermined by the specified input. Individual \(3,3'\) pole cancellation in the interior and \(4\)-cancellation at a possible interior zero of \(\zeta\) require more than the cone inequalities.
2. For freely variable **infinite** tempered Euler products with the specified meromorphic functional equations and monomial entireness, the growth-only countermodel problem remains unresolved. The single-prime example fails temperance explicitly. Matching the actual Hecke functions or imposing the full separate Weil tests gives the impossibilities proved in §3.
3. The actual signed low zeros, their cancellations, the true finite-window residual, and a sub-half-spacing certificate for this field remain undetermined. The optimality in §4.3 is for a specified moment comparison. Neither an optimal arithmetic cutoff nor an off-line zero of \(\zeta_{F_{12}}\) has been established.

**Reproduction.** Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w17_z2_a5_lifts_cone_and_offline_obstruction_check.py` with or without `--selftest`. The checks verify algebraic identities, integer and interval certificates and targeted mutations. The global reciprocity, local epsilon formulas, Brauer induction and Weil explicit formula used above supply the analytic and arithmetic steps of the proofs. [Self-contained verifier](../checks/astra_w17_z2_a5_lifts_cone_and_offline_obstruction_check.py)
