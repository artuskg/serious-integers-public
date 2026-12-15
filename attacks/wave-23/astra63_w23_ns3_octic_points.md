# NS3 · Octic points and a norm obstruction at 881 and 3

**Scope.** Over \(D=\mathbf Q(\zeta _5)\), **the requested quadratic locus is empty**. Even before imposing dyadic inertness, a stable 3-line forces its generator's square class to have norm \(-3\) modulo squares. A generator rational over \(F^{\rm nor}(\zeta _3)\) would force square norm. Both Weil-pairing classes are covered.
**Limit.** This leaves a finite, unevaluated locus with the line alone. The argument concerns quadratic extensions of \(D\). It does not determine the unrestricted least degree.
**Status.** Paper, `exec: false`, one lineage `[unchecked]` throughout. Gate C delta 0/6. Gate D delta 0/6. No downstream premise or promotion pending independent review.

## 1. LOAD-BEARING PROVED

### 1.1 Inputs and statement

**PROVED-FULL [theorem | unchecked | class]** relative to the stipulated field data. Work inside one algebraic closure of \(\mathbf Q\), with \(G_B=\operatorname{Gal}(\overline{\mathbf Q}/B)\). At base `cde35eb6ab04a7302866edfb0e5bff0711589218` I checked the question against `attacks/wave-23/astra63_w23_ns3_dyadic_erasure.md:11–21,153,191`. No conclusion there or in the marked-degree continuation is used.

**Source boundary.** The only case data are `attacks/wave-21/fable52_w21_foundational_epoch3_r3.md:9,35–36,38,47–49` at that base. The raw text gives \(g=X^5-X^4-11X^3+X^2+12X-4\), its \(A_5\) splitting field \(K\), discriminant \(7048^2\), inertia of order 3 at 2 and 881, and the prescribed lift \(\rho:G_{\mathbf Q}\to S=\mathrm{SL}_2(\mathbf F_5)\) unramified over \(K\) at finite places, with field \(\widetilde K\). Thus outside 2 and 881 inertia is trivial, including at 3 and 5. Neither the sextic nor real-place sign computations enter. This is a check of the specified premises against the source, with no new certification of the lift construction. The targeted local context query was used for pointers only. `attacks/wave-20/ACTIVE_ERRATA.md:296` separates the field core from the failed character identity. Lines 498, 520–522 delimit the predecessor. The unchecked continuation at line 524 supplies no premise.

Write \(z=-I\). For **every** quadratic \(F/D\), set \(M=F^{\rm nor}(\zeta _3)\), normal closure over \(\mathbf Q\). For **every** elliptic \(A/F\) with \(A[5]\simeq \rho|_{G_F}\) linearly, the following hold.

* \(F(\mathbf P A[5])=FK,\ F(A[5])=F\widetilde K\). The projective image has order 60.
* If \(C\subset A[3]\) is a stable line, let \(F(Q)=F(\sqrt d)\) for a generator \(Q\) of \(C\), with \(d\) a square for a rational generator. Then
  \[
  \boxed{\,N_{F/D}d\in -3D^{\times2},\qquad F(Q)\not\subset M.\,}                 \tag{1}
  \]
  More precisely, above 3 either the two primes split from \(D\) have opposite ramification bits for the generator, or the prime ramifies in \(F/D\) and the generator ramifies there too. An inert prime at 3 is impossible.
* Let \(L\) be fixed in \(F(A[15])\) by the image elements \((\epsilon I_3,\epsilon I_5)\) with the **same** \(\epsilon=\pm1\), where the subscripts index the residual primes. Write \(N=L^{\rm nor}\) over \(\mathbf Q\). A line with \(Q\in A(M)\) would give \(\widetilde K\subset N\) by §1.2. In fact \(N\cap\widetilde K=K\), even without assuming any line, by §1.6.

In particular no line passes the generator test when \(j(A)\notin D\) and the unique dyadic prime is inert. The assertions are derived independently of prior degree bounds. Sections 1.7–1.11 give the geometry, descent and controls. The exclusion itself ends in §1.4.

### 1.2 Field implications before testing existence

**[implication | unchecked | class]** The image of \(\rho\) surjects onto \(A_5\). Any lift of a projective involution squares to \(z\) since the only nonidentity involution in \(S\) is \(z\). Thus the image is \(S\). This group is perfect. Its elementary upper and lower unipotents are commutators with \(\operatorname{diag}(2,2^{-1})\) since both root multipliers differ from 1, and they generate by elimination. The conjugates of \(F\) are quadratic over the normal field \(D\). Hence \(M/D\) is elementary abelian of exponent at most two and \(\operatorname{Gal}(M/\mathbf Q)\) is a 2-group. Perfectness gives disjointness of \(\widetilde K\) from every solvable Galois extension of \(\mathbf Q\). Restricting the stipulated linear identification now gives both field equalities.

We have \(FK\subset L\) and \(N\supset F^{\rm nor}\). An element of \(G_N\) acts by simultaneous signs on \(A[15]\), so its determinant on \(A[3]\) is 1. The Weil pairing gives \(\zeta _3\in N\). Consequently \(M\subset N\). If the generator were rational over \(M\), the negative sign on \(A[3]\) could not occur on \(G_N\). Thus \(G_N\) would fix \(A[5]\) pointwise and \(N\) would contain \(\widetilde K\). Stability of the line by itself allows the negative sign. Rationality over \(F\) would already remove that sign over \(F\), whereas rationality over \(M\) only requires this argument after taking normal closure.

### 1.3 The line coordinate and local facts

**[theorem | unchecked | class]** The exceptional \(j=0,1728\) cannot occur here, also for \(F=D\). Over a quadratic extension at most, an extra automorphism of order 3 or 4 is defined. It acts nonscalarly on the 5-module (its polynomial is \(X^2+X+1\) or \(X^2+1\), with determinant 1 and order 3 or 4). This contradicts the scalar centralizer of the still full \(S\) image, since \(S\) has no subgroup of index two. Faithfulness here follows also from the fact that a nonidentity elliptic automorphism cannot fix all 25 points.

Twist by the character of \(Q\), so the point becomes rational. Place the point at \((0,0)\) and its flex tangent at \(y=0\) in Weierstrass coordinates. The vertical tangent would give order two. Triple contact kills the constant, linear and quadratic terms on the right, leaving
\[
 y^2+a_1xy+a_3y=x^3,\qquad a_3\ne0 .
\]
Coordinate changes preserving point and tangent are scalings. The ratio \(t=a_1^3/a_3\) is unchanged on replacing \(Q\) by \(-Q\) via the elliptic involution. For \(t\ne0\) a scaling gives
\[
 B_t:\ y^2+txy+t^2y=x^3,\quad u=t-27,\quad
 c_4=t^3(t-24),\quad \Delta=t^8u,\quad j=\frac{(u+27)(u+3)^3}{u}.              \tag{2}
\]
Conversely \((0,0)\) is a flex of exact order 3. We have \(A\simeq B_t^{(d)}\) with marked line, so a discriminant for \(A\) is \(t^8u d^6\) modulo twelfth powers. This identity of valuation classes works also at 2 and 3. The missing \(a_1=0\) has \(j=0\). Geometrically \(u\) is a coordinate on the compact line curve \(X_0(3)\), with cusps \(0,\infty\). The point-generator curve without 5-level has the same coarse coordinate since \([-1]\) identifies the two generators.

**The local theorems used, in the forms needed.** For an elliptic curve over a finite extension of \(\mathbf Q_p\), integral \(j\) is equivalent to potentially good reduction. Néron–Ogg–Shafarevich gives good reduction exactly when inertia on a prime-to-\(p\) Tate module is trivial. With integral \(j\), inertia on such a module is finite, and reduction modulo an odd residual prime is faithful on that finite image (the principal congruence kernel is torsion free by the binomial expansion). For \(v(j)<0\), Tate uniformization gives a split Tate curve after at most a quadratic character, parameter \(q\) of valuation \(-v(j)\), and \(n\)-torsion generated by \(\mu_n,q^{1/n}\) modulo \(q^{\mathbf Z}\). Over the original field its representation is the quadratic twist of this one. A split multiplicative Tate curve has minimal discriminant valuation \(v(q)\), and unramified extension preserves the discriminant valuation class. These are standard theorem inputs, stated here separately from the field data. No check of their upstream proofs is claimed.

At every finite \(v\) of \(F\) normalize \(v(F^\times)=\mathbf Z\). Inertia on \(A[5]\) has order 1 or 3. If \(v(j)<0\), pass to the at most quadratic Tate splitting extension. Its inertia on \(A[5]\) has order dividing 5 since \(\mu_5\subset F\), hence is trivial. Therefore \(q^{1/5}\) lies in an unramified extension there. The ramification index of the splitting step is prime to 5, giving
\[
 5\mid v(j).
\]
This works even at 5. The quadratic twisting character is unramified on inertia since the untwisted diagonal is trivial and the given inertia image has odd order. Thus the original inertia image in this case is trivial and \(v(\Delta_A)\equiv-v(j)\pmod {12}\). At \(v\mid3\) with integral \(j\), unramified \(A[5]\) gives good reduction by the preceding criteria, so \(v(\Delta_A)\equiv0\pmod {12}\).

At each \(v\mid 881\) or \(2\) the image still has order **three** because \(D/\mathbf Q\) is unramified there and the remaining local degree is at most two. Thus \(j\) is integral. For any \(v\nmid3\), writing \(m=v(u)\), (2) gives \(v(j)=-m\) if \(m>0\) and \(3m\) if \(m<0\). Hence \(5\mid m\) everywhere away from 3. At 881 and 2 necessarily \(m=0\). If also \(t\) were a unit, \(B_t\) would have good reduction and its quadratic twist would have inertia of order at most two on \(A[5]\). Thus
\[
 u\equiv-27\pmod v\qquad(v\mid 881\text{ or }2).                            \tag{3}
\]

### 1.4 The obstruction

**[theorem | unchecked | class]** There is one prime \(\mathfrak p\) of \(D\) over 3, unramified of degree four since 3 has order four modulo 5. For \(v\mid\mathfrak p\) write \(e=v(3),\ f_v=f(v/\mathfrak p),\ \delta_v=v(d)\bmod2\) in \(\{0,1\}\), and set
\[
 r_v=\max(0,\min(m,6e)),\qquad m=v(u).
\]
The two congruences that drive the proof are
\[
 \boxed{\quad m\equiv r_v\pmod5,\qquad r_v+6\delta_v\equiv0\pmod4.\quad}      \tag{4}
\]
Here are all local cases.

* For \(m<0\), \(v(t)=m,\ v(j)=3m\). Thus \(5\mid m\), and comparison with the multiplicative discriminant gives \(9m+6\delta_v\equiv-3m\pmod {12}\).
* For \(m>6e\), \(v(t)=3e,\ v(j)=6e-m\). Thus \(5\mid m-6e\), and \(24e+m+6\delta_v\equiv m-6e\pmod {12}\).
* On \(0\le m\le6e\), \(v(j)\ge\min(m,3e)+3\min(m,e)-m\ge0\). Good reduction gives \(8v(t)+m+6\delta_v\equiv0\pmod {12}\). Reduction modulo 4 suffices even at \(m=3e\), where \(v(t)\) can jump.

Put \(R=\sum_{v\mid\mathfrak p} f_v r_v\). It is even and \(0\le R\le12\) since \(\sum f_v e=2\). By (3), (4) and the valuations away from 3,
\[
 N_{F/\mathbf Q}u=3^{4R} a^5,\qquad a\in\mathbf Q^\times,\quad v_{881}(a)=0 .
\]
At 881 the norm reduces to \((-27)^8=3^{24}\), including ramified primes since every conjugate reduces to the same unit. The class of 3 in \(\mathbf F_{881}^\times/\mathbf F_{881}^{\times5}\) has order five. Indeed successive squarings for powers \(8,16,32,64,128\) give \(394,180,684,45,263\), hence \(3^{176}\equiv263\cdot684\cdot180\equiv286\ne1\). It follows that
\[
 4R\equiv24\pmod5,\qquad R\in\{0,2,4,6,8,10,12\},\qquad \boxed{R=6}.
\]
Summing (4) modulo 4 now forces
\[
 v_{\mathfrak p}(N_{F/D}d)\equiv\sum f_v\delta_v\equiv1\pmod2.                \tag{5}
\]

If \(Q\) were rational over \(M\), its character on \(G_F\) would factor through \(\operatorname{Gal}(M/F)\), a vector subspace of \(\operatorname{Gal}(M/D)\) over \(\mathbf F_2\). A linear functional on it extends to the whole space. Thus \(d\in D^\times F^{\times2}\) by quadratic Kummer theory, and its norm would be square. This contradicts (5). In particular adjoining \(\zeta _3\) and *all* rational conjugates of \(F\) does not rescue the generator.

For a line alone, (5) excludes inertness at 3. In the split case \(e=1\) on each side. The interior value \(m=4\) is impossible since \(v(t)=3\) there and \(24+4+6\delta_v\) cannot be divisible by 12. With \(r_v\) even, the only pair summing to 6 is \(\{0,6\}\), with bits 0 and 1 respectively. In the ramified case \(e=2,\ m=r_v=6,\ \delta_v=1\), and \(3\mid v(t)\) by the good discriminant. In particular \(v(j)=3v(t)>0\). No ordinary-reduction assumption was made. For the smaller boundary \(F=D\) the same proof gives even \(0\le R\le6\) with \(4R\equiv12\pmod5\), impossible. This independently excludes every stable line over \(D\).

### 1.5 Exact norm and a further descent for lines

**[theorem | unchecked | class]** At \(v\nmid 3\cdot5\) with integral \(j\), inertia on the 3-module has the same order as on the 5-module. Indeed adjoining either full torsion module gives good reduction by the finite-inertia argument in §1.3, hence kills the other inertia action. The kernels on inertia coincide. In the multiplicative case the unramified quadratic twist of the Tate representation at such \(v\) has unipotent inertia on the 3-module. Thus in both cases the sign of a stable line is unramified. At 881 specifically, the order-three inertia acts on \(A[3]\) by a nonidentity unipotent, so the stable line, if present, is unique.

Norms of unramified quadratic square classes are unramified. At odd residue characteristic this follows from even valuation. At 2 an unramified class has a representative \(1+4x\) with \(x\) integral by lifting a separable quadratic \(T^2-T-\bar x\) of the residue field. Its local norm is again 1 modulo 4. Consequently the quadratic class \(N_{F/D}d/(-3)\) is unramified away from 5 by (5), including at 2.

There is no nontrivial such class over \(D\). Otherwise take the span of its four conjugates in \(D^\times/D^{\times2}\). A cyclic group of order four acting on a nonzero binary space fixes a nonzero vector (orbit parity). Its quadratic extension of \(D\) would be Galois of degree eight over \(\mathbf Q\), abelian since the order-two kernel is central and the quotient cyclic. Inertia at 5 would be the whole group, as the inertia-fixed field would be everywhere unramified at finite places over \(\mathbf Q\), impossible in degree greater than one by Minkowski's discriminant bound. But tame inertia in an abelian extension of \(\mathbf Q_5\) has order dividing 4 by the Frobenius fifth-power relation. This proves (1). In particular for the nontrivial \(\tau\) of \(F/D\), the line characters satisfy \(\chi^\tau\chi=\chi_3|_{G_F}\), with \(\chi_3\) the mod-3 cyclotomic character.

**Field test.** Divide \(d\) by an element of \(D^\times\) to obtain \(w\) of norm exactly \(-3\). This need not preserve the generator character. Since \(-3\) is nonsquare over \(D\), \(w\) generates \(F\) and \(x=\operatorname{Tr}_{F/D}(w)/2\) gives
\[
                 F=D(\sqrt{x^2+3}),\qquad x\in D.
\]
At \(\mathfrak p\) this splits for \(v_{\mathfrak p}(x)\le0\) and otherwise has completion \(D_{\mathfrak p}(\sqrt{-3})\), by factoring out \(x^2\) or 3 and using Hensel's lemma and \(-1\) square in \(\mathbf F_{81}\). No prime over a rational prime \(\ell\equiv11\bmod15\) can ramify in \(F/D\). Indeed \(\ell\) splits completely in \(D\) and \(-3\) is nonsquare in \(\mathbf F_\ell\) (there is no primitive cube root), whereas norms of units in a ramified quadratic extension reduce to squares. Both local cases at 3 survive this field test with dyadic inertness. Take \(x=\zeta _5/2\) or \(3\zeta _5/2\) respectively. At 2, divide the radicand by \(x^2\) and use \(Z^2-Z-3/(2x)^2\), irreducible on reduction because the absolute trace of \(\bar\zeta _5^{-2}\) is 1. These tests concern the field alone.

With dyadic inertness \(F\ne D(\zeta _3)\), since the latter splits at 2. Now \(d,d^\tau\) are independent square classes over \(F\) by (1) and (5). Thus the normal closure of \(F(Q)\) over **\(D\)** is \(F(\sqrt d,\sqrt{d^\tau})\), dihedral of order eight. Indeed its subgroup over \(F\) is a four-group and conjugation exchanges the two quadratic characters, giving the nonabelian group of order eight containing a four-group.

There is also a finite list of quintic equations for the unfiltered pair. Writing \(\varepsilon=(1+\sqrt5)/2\), one has
\[
 \boxed{\quad u\,u^\tau=729\,\varepsilon^i b^5,\qquad 0\le i<5,\quad b\in D^\times.\quad}       \tag{6}
\]
Indeed \(R=6\) makes all valuations of \(N_{F/D}u/729\) multiples of five. The Minkowski ideal bound \((4! /4^4)(4/\pi)^2\sqrt{125}<2\) gives class number one for \(D\). Its units are \(\mu_{10}\langle\varepsilon\rangle\). For a unit \(w\), \(w/\bar w\) has all conjugates of modulus one, hence is a root of unity by Kronecker's theorem. It reduces to 1 at \(1-\zeta _5\), so belongs to \(\mu_5\). Dividing \(w\) by a square root of that ratio in \(\mu_5\) makes it real. The real units are generated up to sign by \(\varepsilon\) since no \(1<s<\varepsilon\) can have integral trace \(s\pm1/s\). Finally at 2 the left side divided by 729 reduces to 1 by (3). In \(\mathbf F_{16}^\times\) the reduction of \(\varepsilon\) lies in \(\mathbf F_4^\times\), the subgroup of fifth powers, whereas \(\zeta _5\) has order five. This removes the root-of-unity factor modulo fifth powers.

### 1.6 What the simultaneous quotient actually retains

**[theorem | unchecked | class]** This part also treats curves without a line. Take all eight embeddings of \(F\) into \(M\), and choose bases on the conjugate 3-modules. The image \(H\) of \(G_M\) lies in \(\mathrm{SL}_2(\mathbf F_3)^8\). Conjugation by \(G_{\mathbf Q}\) transports the factors up to basis changes. On central sign vectors, and on signs of the transported lines when present, this acts by permutation through the transitive 2-group \(\operatorname{Gal}(M/\mathbf Q)\). Any nonzero invariant binary subspace of this permutation space contains the all-ones vector, by orbit parity and transitivity.

* With a stable line, its sign on \(G_M\) is nontrivial by (5). Apply the preceding observation to the image of the tuple of line signs. Lift all negative signs to one element of \(H\). Each triangular component has both diagonal entries \(-1\), so cubing gives the negative scalar simultaneously.
* Without a stable line, inertia at 881 gives a nonidentity unipotent. Conjugating it over \(F\) gives another with different fixed line. Both survive on restriction to \(G_M\) in the sense that the image still contains them, since its index in the original image is a power of two and it is normal. In a basis on these lines their powers give all elementary upper and lower matrices. Each projection of \(H\) is therefore \(\mathrm{SL}_2(\mathbf F_3)\). Its second derived group is the center of order two. Indeed the projective quotient is \(A_4\) on the four lines, with derived group \(V_4\). Its inverse image is \(Q_8\) since the involution is unique and lifts of projective involutions have order four. The first derived group must fill that inverse image, and \(Q_8'\) is its center. Thus \(H''\) is a nonzero subspace of central sign vectors and contains the simultaneous negative scalar.

The compositum of \(M\) and all these 3-division fields is Galois solvable over \(\mathbf Q\) by the same group description. It is disjoint from \(\widetilde K\). Realize the simultaneous negative element there together with \(z\) on \(\widetilde K\). On every conjugate 5-module the latter acts as \(-I\) since \(\rho\) is global and \(z\) central. This element fixes every conjugate of \(L\) and moves \(\widetilde K\). Since \(K\subset N\), this proves \(N\cap\widetilde K=K\).

In fact the last equality also applies for a single \(A/F\) with just \(F(\mathbf P A[5])=FK\) for these same \(F/D\). The determinant is trivial over \(D\). Two surjections to \(\mathrm{PSL}_2(\mathbf F_5)\) with the same kernel differ by an automorphism, all induced by \(\mathrm{PGL}_2(\mathbf F_5)\). To see the latter, \(\operatorname{Aut}(A_5)\) embeds into \(S_5\) by permuting its five Sylow 2-subgroups (the inner action is faithful, so the kernel centralizes all inner automorphisms). Conjugation from \(\mathrm{PGL}_2\) is faithful by centralizing the two elementary root groups and has order 120. After change of basis the linear discrepancy is a quadratic character. Twisting by it gives the prescribed lift and preserves \(L\) because the twist multiplies **both** modules by the same sign. This extension of scope uses no assertion about octics outside the stated tower.

### 1.7 The two levels and their quotients

**[theorem | unchecked | class]** Fix \(V=\mathbf F_5^2\) with the stipulated action and pairing \(\zeta _5^{\det(v,w)}\). For \(\lambda\in\mathbf F_5^\times\) let \(X_\lambda,C_\lambda,Y_\lambda\) be the smooth compactifications of the isomorphism classes of
\[
 (A,\phi),\qquad (A,\phi,C),\qquad (A,\phi,Q)
\]
respectively, with \(\phi:V\to A[5]\) an isomorphism of pairing multiplier \(\lambda\), \(C\) a line in \(A[3]\) and \(0\ne Q\in C\). The maps forget the generator down to its span, then forget the line. Scalar precomposition multiplies \(\lambda\) by a square and leaves exactly two classes, represented by 1 and 2. Any automorphism fixing a full 5-basis is trivial. Consequently a rational noncuspidal class descends to an actual object, since the unique isomorphisms to its conjugates satisfy the cocycle law. In particular the level is linear. Flipping \(\phi\) alone is invisible on \(C_\lambda\), but on \(Y_\lambda\) it acts as \(Q\mapsto-Q\).

Here are the geometric cover calculations. The inputs are complex uniformization of elliptic curves by lattices, the usual fundamental domain of \(\mathrm{PSL}_2(\mathbf Z)\) (orbifold orders \(3,2,\infty\) at \(j=0,1728,\infty\)), and the correspondence of finite covers with monodromy, compactifying by local power maps. Equivalently over the generic \(j\)-line take the finite sets of marks on a Weierstrass model modulo its automorphisms, descend with \(V\), and normalize. Over \(\mathbf C\) lattice basis change gives simultaneous reductions of \(\mathrm{SL}_2(\mathbf Z)\) modulo 5 and 3. These fill the product by elementary generation and the Chinese remainder theorem. They act transitively on the respective marks, dividing by the common \(-1\) on a basis and a generator. Thus the curves are geometrically connected. The degrees over \(j\) are \(60,240,480\). For \(X_\lambda\) the local orders are \(3,2,5\) (the cusp transformation is elementary unipotent), so \(2g_X-2=60(-2+2/3+1/2+4/5)=-2\).

Over \(X_0(3)=\mathbf P^1_u\) the covers \(C_\lambda,Y_\lambda\) are geometrically Galois with deck groups \(S/\langle z\rangle=A_5\) and \(S\). Indeed changing the 5-basis freely and transitively up to the indicated signs fills the generic fibers. In (2) the zero at \(u=-27\) is simple and the one at \(-3\) triple. Above 1728 the two ramification indices are 2, as
\[
 (u+27)(u+3)^3-1728u=(u^2+18u-27)^2 .
\]
The cusp widths are 1 and 3. Thus for the line cover only \(u=-27,0,\infty\) remain branched, of orders \(3,5,5\). For the generator cover the same holds. Over the open elliptic moduli with full basis the two generators form a free étale double cover, including over exceptional \(j\) because the basis kills automorphisms. At cusps take a trace-two parabolic of the relevant width preserving the line mod 3. It acts as 1 on the line and has order five mod 5. Thus there is no extra central ramification. Riemann–Hurwitz gives
\[
 2g-2=|G|(-2+2/3+4/5+4/5)=4|G|/15,\qquad g_C=9,\quad g_Y=17 .
\]
In particular \(Y_\lambda\to C_\lambda\) is everywhere étale of degree two. The twisted deck actions need only be geometric. Twisting the marks by \(V\) uses the projective cocycle on \(C_\lambda\) and the binary one on \(Y_\lambda\).

The dual 3-isogeny operation on the base exchanges the cusps and fixes \(-27\), hence sends \(u\) to \(729/u\). Indeed it preserves the unique orbifold point of order three and permutes the cusps (duality preserves the noncuspidal locus). Fixing both cusps would make it the identity, impossible for a generic curve of endomorphism ring \(\mathbf Z\). For \(\pi:A\to A/C\), the mark \(\pi\phi\) has multiplier \(3\lambda\) by the duality of Weil pairings, giving a \(D\)-isomorphism of the two line curves up to scalar adjustment. On generators choose \(R\) with \(e_3(Q,R)=\zeta _3\) and take \(\pi R\). The choice is independent modulo \(C\) and uses \(\zeta _3\). In particular the line and dual-line characters multiply to \(\chi_3\).

### 1.8 Geometric automorphisms and involutions

**[theorem | unchecked | class]** To lift duality as an automorphism of the *same* geometric curve use \(\pi\phi B\) with \(B=\left(\begin{smallmatrix}0&-2\\1&0\end{smallmatrix}\right)\) on \(V\) in a geometric basis. Then \(3\det B=1\) in \(\mathbf F_5\). Applying twice gives \(3\phi B^2=-\phi\). On the generator it gives \(-Q\), since \(e_3(\pi R,R')=e_3(R,\widehat\pi R')=\zeta _3\) forces \(\widehat\pi R'=-Q\). The simultaneous minus is invisible. These involutions double the deck groups. On \(C_\lambda\) conjugation on the deck group is outer by the nonsquare determinant, so the enlarged group is \(S_5\). On \(Y_\lambda\) it is an extension of \(S_5\) by the central deck sign, of order 240, described by \(S\) and this involution acting by conjugation by \(B\) or its inverse. The signatures for both enlarged groups are \((2,5,6)\) over a sphere. Indeed \(+27,-27\) are fixed by base duality, the latter already has index 3, and the two cusps coalesce.

These are the **full** geometric automorphism groups. A proper overgroup of index \(n\ge2\) would have normalized Riemann–Hurwitz quantity \((2g-2)/|\operatorname{Aut}|=2/(15n)\le1/15\). Its quotient must be a sphere with three branch points. Positive quantities for four or more points are at least \(1/6\), and positive-genus quotients give at least \(1/2\) when positive. For a triangle \(a\le b\le c\) one needs \(0<1-1/a-1/b-1/c\le1/15\), leaving only \((2,3,7\ldots10)\) and \((2,4,5)\) by bounding the smallest entries. None has a point order divisible by 6, although a stabilizer of order 6 persists inside a cyclic point stabilizer.

In \(S_5\) the double transpositions act freely by the \(A_5\) branch orders. A transposition fixes \(12/2+12/6=8\) points. Its centralizer has order 12, and each of the stabilizers of orders 2 and 6 contains one transposition (the order-six generator is of type \((3)(2)\)). Counting conjugating elements and dividing by stabilizer order gives the formula. The quotient genera are 5 and 3 respectively. On \(Y_\lambda\) the central involution is free and every other involution fixes at most \(2\cdot8=16\) points by projection, giving quotient genus at least 5. In characteristic zero any double map to a curve gives an involution. Neither curve is geometrically hyperelliptic or bielliptic.

### 1.9 Degree-two Abel map and the precise finiteness input

**[theorem | unchecked | class]** For either smooth curve \(T=C_\lambda,Y_\lambda\) the Abel map \(T^{(2)}\to\operatorname{Pic}^2T\) embeds the symmetric square as \(W_2\). Every effective divisor \(Z\) of degree two has \(h^0(Z)=1\), since a pencil would give a map of degree at most two to a line. This gives geometric injectivity. The tangent map is the boundary from \(H^0(\mathcal O_Z(Z))\) for \(0\to\mathcal O_T\to\mathcal O_T(Z)\to\mathcal O_Z(Z)\to0\), hence injective even for double points. Properness gives the embedding.

For clarity, an elliptic translate in \(W_2\) would force a double map to a genus-one curve here. By Serre duality the projectivized tangent space at \(P+Q\), translated to the origin of the Jacobian, is the canonical secant through \(P,Q\) (tangent for \(P=Q\)), since its annihilator is \(H^0(K_T-P-Q)\). The constant direction of the translate gives a point \(x\) on every one of its secants. The family cannot be the diagonal or the pairs containing a fixed point, each isomorphic to \(T\). Projection of the canonical embedding from \(x\) therefore identifies a moving family of distinct pairs off its center. The induced map to the normalization of the image has degree \(d\ge2\). The image is nondegenerate in \(\mathbf P^{g-2}\) so has degree at least \(g-2\) (or use \(h^0(L)\le\deg L+1\) on the normalization). Hence \(d(g-2)\le2g-2\), forcing \(d=2\) for these genera. If \(x\) lies on the curve the moving degree is \(2g-3\), impossible by parity. Otherwise the general pair is a whole fiber, so the elliptic translate parametrizes the fibers birationally and the quotient has genus one, excluded above. A two-dimensional abelian translate would equal \(W_2\), forcing all secants to be the same projective tangent line, also impossible.

The arithmetic inputs for **qualitative** finiteness are Mordell–Weil (the Jacobian over a number field has finitely generated rational points) and Faltings's Mordell–Lang theorem in the form that the Zariski closure of a subvariety's intersection with a finitely generated subgroup of an abelian variety in characteristic zero is a finite union of translates of abelian subvarieties in it. If \(W_2(D)\ne\varnothing\), translate by one such point into the Jacobian. The preceding argument excludes positive-dimensional translates. Thus \(T^{(2)}(D)\) is finite, including all conjugate pairs of degree two. These named general theorems are used in the stated forms, without rechecking their proofs. No arithmetic finiteness theorem enters (1).

Cusps of \(C_\lambda\) cannot contribute degree one or two. On the untwisted line curve all 5-level cusps are defined over \(D\) by the Tate description (the two 3-line cusp types are the multiplicative line and the width-three orbit). More explicitly each cusp of \(X(5)\) has one preimage of each of ramification indices 1 and 3, since the fifth power of the parabolic acts on the four lines with cycle lengths \(1,3\). The 5-level cusps themselves are primitive vectors up to sign, with coefficients in \(\mu_5\) in the Tate description. Twisting thus gives two orbits of length \(60/5=12\) under the full projective image. The generator cusps map into these. Hence \(Y_\lambda\) has **no** points of degree at most two over \(D\) by §1.4, and \(C_\lambda\) has no \(D\)-points.

Even the \(j\)-value of a quadratic point of \(C_\lambda\) generates its field. Otherwise take a model \(E/D\) of the same nonexceptional \(j\). Its projective action agrees after basis choice with \(\mathbf P\rho\) on \(G_F\) since the curves are quadratic twists. Because \(G_F\) is normal in \(G_D\), the discrepancy on each element of \(G_D\) centralizes the common full projective image, hence is trivial. Twisting \(E/D\) by the resulting linear sign gives the prescribed 5-module over \(D\). The stable 3-line over \(F\) is unique by inertia at 881 and therefore \(G_D\)-stable (quadratic twists preserve lines). This contradicts the \(F=D\) boundary of §1.4.

### 1.10 Explicit equations and reconstruction

**[equivalence | unchecked | class]** Put \(J=D[X]/(g)\), a field since \(K\) is disjoint from \(D\). Each line curve over \(D\) has the model
\[
 [x]\in\mathbf P(J),\qquad \operatorname{Tr}x=\operatorname{Tr}x^2=\operatorname{Tr}x^4=0,             \tag{7}
\]
with traces to \(D\). The projectivization is of the five-dimensional vector space. Here is a derivation, including why the twist is this one.

Over the algebraic closure take five coordinates \(x_i\), with the three power sums zero. The intersection is smooth. Dependence of the three gradients would put the entries among roots of a nonzero polynomial \(a+bX+cX^3\). At most two distinct entries are impossible by the first two sums. Three distinct roots would sum to zero. Multiplicities \(3,1,1\) force the tripled root to vanish and \(2,2,1\) force the single root to vanish, both contradicting the second sum. This smooth complete intersection of degrees \(2,4\) in the trace hyperplane is connected (by the complete-intersection connectedness theorem, or the Koszul sequence) and has genus nine by adjunction.

Permuting entries acts faithfully, since the curve spans the hyperplane and the standard permutation action there is projectively faithful. A 5-cycle fixes the projective vector of successive fifth roots. An element \((123)(45)\) fixes the vector of successive cube roots on the first three entries and two zeros. Thus point stabilizer orders 5 and 6 occur, maximal cyclic orders of these types. Riemann–Hurwitz forces a sphere with exactly one additional branch order 2. Its inertia is odd by the product relation. There is only one such \(S_5\)-cover geometrically up to relabeling the three branch values. Indeed in a generating triple with product 1, fix the 5-cycle. The transposition must join nonadjacent entries on that cycle so the product has type \((3)(2)\), and the five choices are conjugate by powers of the cycle. The classification of complex covers by monodromy now identifies this model with the untwisted line curve. The same geometric identification exists over the algebraic closure of \(D\) by algebraicity of isomorphisms of curves of genus greater than one. Both models have all their \(A_5\) actions defined over \(D\). Every Galois difference of the isomorphism therefore centralizes \(A_5\) in \(S_5\), hence vanishes. Finally the twist permutes the five slots by \(\mathbf P\rho\), the action on the roots of \(g\) up to relabeling by §1.6. Taking invariants gives exactly \(J\) and (7).

For a quadratic point use \(x\in J\otimes_D F\). Newton identities give
\[
 \prod_i (Z-x_i)=Z^5+aZ^2+b_0,\qquad
 h=\frac{\prod_{i<j}(x_i-x_j)}{25\sqrt5\,b_0^2},\qquad
 h^2=1+\frac{108a^5}{3125b_0^3}.
\]
The last identity follows by the resultant with \(Z(5Z^3+2a)\). The numerator of \(h\) exists over \(F\) up to orientation because the permutations are even. The ratio \(a^5/b_0^3\) determines the unordered generic roots up to scaling (\(\gcd(3,5)=1\)), and \(h\) separates the two orientations, so \(h\) generates the \(A_5\)-quotient. The order-five orbits have \(a=0,\ h=\pm1\). The order-six orbit has \(b_0=0,\ h=\infty\) and the transposition orbit has \(h=0\). Thus
\[
 u=-27\,\frac{h+1}{h-1}                                                       \tag{8}
\]
up to \(h\mapsto-h\), which interchanges \(u\) and \(729/u\). Both choices may be checked. Equations (7)–(8) and (6) give an explicit descent. On \(C_\lambda^{(2)}\) take a fifth root of \(u(P)u(P')/(729\varepsilon^i)\) for each \(i\). The normalized covers are étale since the divisor is five times a divisor on the smooth surface (each cuspal component has multiplicity five, also seen by pullback to the product at its generic point). They are geometrically connected. Restricting to \(P'\) fixed and generic, a fifth-power identity would give a cyclic degree-five intermediate cover of the \(A_5\)-cover via a fifth root of \(u\), impossible by perfectness. Every noncuspidal quadratic pair lifts to one of these covers. This gives finite choices of covers, without a bound for the heights of their points.

**Checking a candidate from either model.** Normalize a nonzero projective coordinate to 1. The coordinates of an irreducible pair over \(D\) lie in the quadratic field they generate, equivalently \(F=D(j)\) by §1.9. Check the dyadic factorization there. For each permissible (8), use (2), excluding cusps and the exceptional \(j\)'s. To make the linear test explicit, take a 5-basis of \(B_t\) by solving its 5-division equations and a basis of \(V\). On the finite Galois compositum over \(F\) of the division field and \(F\widetilde K\), write \(\beta\) for the matrices of the former. Test for a single \(U\in\mathrm{GL}_2(\mathbf F_5)\) satisfying
\[
                 \beta(s)U=\eta(s)U\rho(s),\qquad \eta(s)\in\{1,-1\}
\]
on generators. This is necessary and sufficient for the projective match. The signs multiply and are independent of scalar rescaling of \(U\). The projective centralizer proves uniqueness up to that rescaling. Extract \(d\) by squaring a nonzero element of the \(\eta\)-eigenspace of the compositum (take 1 for trivial \(\eta\)). For instance antisymmetrize any nonfixed element of its quadratic subfield. On \(B_t^{(d)}\) the matrix \(U\) now intertwines **linearly** under the twisting isomorphism, with pairing multiplier computed on its two columns and adjustable by squares. The line is the twist of the span of \((0,0)\), with character exactly \(\eta\). Its generator field is \(F(\sqrt d)\). All tests on one presented algebraic candidate are finite. Equation (5) blocks the final generator requirement independently of such a search.

### 1.11 Nonvacuity and boundary tests

**[theorem | unchecked | instance]** The field and full linear conditions can actually be met together with \(j\notin D\), for either pairing class. The following construction needs no table of curves.

First \(X_\lambda\simeq\mathbf P^1_D\). The untwisted genus-zero curve has a \(D\)-cusp by the Tate basis \(\zeta _5,q^{1/5}\) over \(D((q^{1/5}))\), adjusted for the pairing (specialize by properness). Its deck \(A_5\) lies in \(\mathrm{PGL}_2(D)\). Determinant modulo squares vanishes on this perfect group, so each element has determinant-one representatives. Restrict the projective twisting homomorphism to the subgroup of \(G_D\) mapping to a Sylow four-group in \(A_5\). The corresponding field has odd degree 15. The inverse image of that four-group in \(\mathrm{SL}_2(D)\) is \(Q_8\), since noncentral involutions cannot lift to involutions. The same holds in \(S\). Matching lifts of two independent involutions identifies the extensions over the four-group (the lifts square to \(-I\) and anticommute). Thus \(\rho\) supplies a linear lift there. Matrix Hilbert 90 kills the twist over this odd extension. A genus-zero curve with an odd-degree divisor has a divisor of degree one by adding a multiple of a canonical divisor, and Riemann–Roch gives a rational point. This proves the assertion and gives a conic parametrization procedure.

Take \(s=5+4\zeta _5,\ F_0=D(\sqrt s)\). At 2 use \(Z^2-Z-(1+\zeta _5)\), with discriminant \(s\). Its reduction is irreducible because \(\operatorname{Tr}_{16/2}(1+\bar\zeta _5)=1\). At 3 the norm \(N_{D/\mathbf Q}s=(5^5+4^5)/9=461\equiv2\bmod3\) makes its reduction nonsquare. Both primes are inert. In a \(D\)-coordinate of \(X_\lambda\simeq\mathbf P^1\) choose \(n+\sqrt s\) with \(n\) a rational integer avoiding poles and equality of the two conjugate \(j\)-values. Only finitely many integers fail, since a nonconstant rational function in characteristic zero cannot have period \(2\sqrt s\). This constructs infinitely many \(j\)'s. For direct reconstruction from \(j\), use \(y^2=x^3+3kx+2k\) with \(k=j/(1728-j)\) and the same sign extraction as in §1.10. These examples have no stable line by the inert case of (5).

Conversely \(B_{27+\sqrt s}/F_0\) has the rational flex, trivial line character and \(j\notin D\). Indeed \(j(u)-j(-u)=2(u^4+270u^2+729)/u\) and \(s\) has degree four over \(\mathbf Q\). Its \(u=\sqrt s\) is a unit at 3, giving \(R=0\) and thus excluding the prescribed 5-level. These examples witness the separate constraints.

For an actual recovery witness after changing the degree, use any curve from the \(X_\lambda(F_0)\) construction and adjoin one nonzero 3-point \(P\). The elementary matrices in §1.6 act transitively on eight nonzero vectors, so \(H=F_0(P)\) has degree eight over \(F_0\). It lies in a solvable Galois extension of \(\mathbf Q\) obtained from the conjugate 3-division fields and \(M\) for \(F_0\). Therefore the full linear 5-level persists. Now the generator is rational and the simultaneous sign subgroup is trivial. The fixed field already contains \(\widetilde K\). This is a boundary control outside the degree under test, with no minimality assertion.

For clarity about effectivity of these constructions, one can also enumerate \(j\in F_0\setminus D\) by height and apply the finite projective test to the displayed short model until the prescribed pairing class occurs. Existence above ensures termination for each class. The finite lift data for this test can be recovered in principle by enumerating quadratic extensions \(K(\sqrt c)\) with \(c\in K^\times\), checking relative discriminant one and the Galois group with its map to the specified \(A_5\). Match the quotient by the given identification in \(\rho\). Existence and uniqueness in the stated field premises ensure termination and fix the sign lift (two lifts of the same projective map differ by a quadratic character, which would be unramified at every finite prime for two such lifts). This is a reconstruction procedure, with no enumeration performed.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**OPEN [conjecture | unchecked | class]** The remaining question has no asserted answer here. Is there an irreducible degree-two point of (7) over \(D\) with dyadic prime inert, after dropping only generator rationality over \(M\)? Its 3-line would be unique, with (1), (4)–(6), and its \(j\)-value would generate the field. A certified example via §1.10 or an exhaustive obstruction on the five covers is missing. The finite list of covers and effective checks per candidate do not provide an effective enumeration of their rational points. No bounded search, height bound, Jacobian rank calculation or emptiness claim for this larger locus is made. The requested class itself is decided by (5).

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[theorem | unchecked | class]** The proposed simultaneous conditions are incompatible. The obstruction is the odd 3-adic norm valuation (5), whereas every quadratic character obtained by restriction from \(D\) gives even valuation. A test retaining only the projective 3-line would omit this discrepancy. The field examples of §1.5 show why treating the norm constraint on the field alone as an impossibility would go too far. No predecessor theorem is withdrawn. The single-curve erasure in §1.6 makes no assertion about a joint compositum from multiple octics.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proposed point satisfies the prescribed 5-level and line over quadratic \(F/D\), then apply (5) before any search for a generator over \(M\). A claimed success must break a specific field, valuation or character step.
* If pursuing the larger line locus, reject inertness at 3, split pairs other than \(\{r_v\}=\{0,6\}\), ramified local fields at 3 other than \(D_{\mathfrak p}(\zeta _3)\), and failure of (6). If every cover in §1.10 has empty dyadically inert irreducible locus, then the larger question is settled negatively.
* If the base does not have the indicated tower or the lift data change, rederive the inertia orders, norm exponents and Galois action. No unrestricted minimum follows here.

The report self-digest is SHA-256 of its exact UTF-8 bytes with only the 64 hexadecimal digits after the report path below replaced by 64 ASCII zeros.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every quadratic F/D with the prescribed linear 5-level, a stable 3-line forces generator square-class norm -3 modulo D squares, excluding rationality over F^nor(zeta_3). For each single curve even with just F(P A[5])=FK in this tower, the simultaneous-sign normal closure intersects the binary field in K. Both line twists have finite quadratic locus."
  open_assumptions: "The field and lift are stipulated. Existence and effective enumeration for the larger dyadically inert line locus without the generator test remain open."
  hunches: "none"
  refuted: "Existence in the specified octic passing class, by the norm contradiction in section 1.4. No prior theorem is retracted."
  do_not_redo: "If the tower and lift are unchanged, use (5) to exclude the generator. For a line alone use (6) and the local field tests before searching."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — excludes the entire proposed class and proves single-curve erasure throughout the quadratic tower over D."
  audit_needed: "Independent review of the Tate and good-reduction cases, norm parity, central signs, both moduli covers, rigidity, Abel map and descent."
  next_attack: "Test the five explicit quintic covers of the symmetric square for dyadically inert irreducible pairs satisfying the local conditions at 3."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_ns3_octic_points.md 8912cca84f9f5242e070235dd423bb26165955ca449d8081106fc92a6e6b68d6"
```
