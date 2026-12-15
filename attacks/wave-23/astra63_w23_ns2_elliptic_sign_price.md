# OBS-NS1-COMMON · The price of the projective field

Base `15258957768fff1009041864e47fd5afd1a8c6fc`. Sole report. Source boundary: `attacks/wave-20/ACTIVE_ERRATA.md:296` limits `attacks/wave-21/fable52_w21_foundational_epoch3_r3.md:32–55,61–67` to G, P and the orientation here. I use the stipulated field and lift, including the sextic identification in G. I use no prime trace reconstruction from a virtual character. The other inputs were `attacks/persistent/astra63_phase2_unified_lab/CP-W2-105.md:8–44`, `attacks/wave-23/astra63_w23_ns1_signed_fibres.md:157–192,204–211` and `attacks/wave-23/astra63_w23_field_price_elliptic.md:96–109`. The targeted Tier-0 query `CP-W2-105` returned `[]`. It supplies no premise.

**Result.** Over \(D=\mathbb Q(\zeta_5)\) there is a single explicit nonspecial elliptic curve with the correct projective field, good reduction over every place above 11 and 41, and
\[
 107<h(j)<108,\qquad 28.15<W_D<28.16.
\]
Its signed-level table with the supplied central bit eventually makes no errors. The two separate minima exist. Outside that projective locus even a changing table has asymptotically zero excess at the specified low costs under ERH. For the three other quartics in the question realization succeeds in all three, but the optimal fixed degree-one accuracies are \(3/4,1/2,7/8\). The decisive distinction is whether any input prime is visible.

## 1. LOAD-BEARING PROVED

All tags below are author claims, `unchecked` pending independent review. `exec: false` means the argument is on the page. The two exact finite certificates that use the embedded replay are marked `exec: true`. The structural proofs, including a second quantitative construction, work without that replay. Ordinary mathematical imports and the precise analytic conditional are separated below. No kernel certification is asserted.

### 1.1. The bit and the receiver

**PROVED-FULL [theorem | unchecked | class] `exec: false`.** Put \(k=\mathbb Q(\sqrt5)\), \(D=\mathbb Q(\zeta_5)\), \(G=\mathrm{SL}_2(\mathbb F_5)\), \(Z=\{\pm I\}\), \(\bar G=G/Z=A_5\). Use arithmetic Frobenius. Write \(\bar\rho\) for the projectivization of the stipulated \(\rho\). The polynomial is
\[
 g(x)=x^5-x^4-11x^3+x^2+12x-4 .
\]
The discriminant \(7048^2\) gives the two orderings up to even permutation. On a 5-cycle the numerator in
\[
 o=\prod_{0\le i<j<5}(r^{p^i}-r^{p^j})/7048
\]
is independent of the starting root. Relabeling by multiplication by 2 on the five indices reverses parity, whereas inversion preserves it. Thus \(o\) distinguishes exactly the two \(A_5\) classes, once and for all. For a lift \(u\), \(e=u^5\in Z\) is identified with its real sign. The order-five lift has a primitive inverse fifth-root pair in a faithful complex doublet. Its two possible traces are \((-1\pm\sqrt5)/2\), interchanged by squaring. With the global doublet choice \(s=\pm1\) in the question the sign is
\[
                         Y=s\,e\,o .
\]
A lift of a projective involution squares to \(-I\) (the only nontrivial involution in \(G\) is central). Thus the cover cannot split. The derived group surjects onto \(A_5\), hence is all of \(G\). Every nontrivial quotient contains \(A_5\) as a quotient, since a proper normal subgroup lies in \(Z\). In particular the lift is disjoint from every solvable Galois extension of \(\mathbb Q\). For each pair \((e,o)\) there are **12** elements, by lifting each of the 12 elements of the relevant projective class in the one possible way with that fifth power.

Fix \(F\), \(d=[F:\mathbb Q]\), \(J=\mathbb Q(j)\subseteq F\), \(j\ne0,1728\). A model over \(J\) is
\[
 B_j:\quad y^2=x^3-3t x-2t,\qquad t=j/(j-1728),\quad
 c_4=144t,\quad \Delta=1728t^2(t-1).
\]
All \(F\)-forms differ by quadratic twist since the origin-preserving geometric automorphisms are signs. Use the image of \(G_F\) on 15-torsion modulo the **diagonal** signs for \(L\), and on 3-torsion modulo signs for \(M\). Equivalently take fixed fields of the intersections in the question. Multiplying by a quadratic character changes neither kernel. In particular the fields over \(F\) are the composita with \(F\) of their analogues over \(J\). The projective 5-field \(P_5=F(\mathbb P E[5])\) and \(M\) lie in \(L\). By counting the images in the ambient quotients,
\[
 [M:F]\mid24,\quad [L:F]\mid11520,\quad [L:M]\mid480 .
\]
Indeed \(|\mathrm{GL}_2(3)|=48,\ |\mathrm{GL}_2(5)|=480\), and in the last kernel the first factor can be normalized to \(I\) uniquely. The Weil pairing gives \(\mu_3\subset M\), \(\mu_{15}\subset L\), and the determinant modulo squares of the projective 5-representation cuts out \(FD^{\mathrm{Gal}(D/k)}=Fk\).

Throughout, accuracy is the fraction correct among **all** projective-order-five primes in \([X,2X]\) congruent to 11 mod 15, with ramification in the normal closure scored wrong. Excess means accuracy minus \(1/2\) (a doubled convention changes only absolute constants). A table depends only on \(e\) and the specified multiset. For a fixed field, curve and table the limit is taken with all three fixed. Uniform estimates allow a new curve and table at each \(X\).

### 1.2. The intersection test survives normal closure

**PROVED-FULL [equivalence | unchecked | class] `exec: false`.** For \(d\le4\), put \(B=F^{\rm nor}\mathbb Q(\mu_{15})\) and \(N=L^{\rm nor}B\), with normal closures over \(\mathbb Q\). Then
\[
  N\cap\widetilde K\ne\mathbb Q
       \quad\Longleftrightarrow\quad K\subset N
       \quad\Longleftrightarrow\quad P_5=KF.                       \tag{1}
\]
Moreover on this locus \(k\subseteq F\), \(F\) has no real place, and **\(J=F\)**. Consequently \(L\cap\widetilde K=\mathbb Q\) over \(\mathbb Q\), and \(j\notin k\) on the cyclotomic locus.

Proof. \(B\) is solvable since \(S_d\) is. The first equivalence follows from the normal quotients above. If \(K\subset N\), the group over \(B\) surjects onto \(A_5\) and embeds subdirectly in the product of the groups of \(BL^\tau/B\) over the embeddings of \(F\). A nonabelian simple quotient of such a subdirect group factors through a coordinate. For two blocks the kernels of the projections commute, so at least one has trivial image. Induct on the number of blocks. In a coordinate the kernel of projection to projective level five is solvable (scalars and a subgroup of \(\mathrm{GL}_2(3)\), whose projectivization acts faithfully on four points). Over \(B\) the remaining group is in \(\mathrm{PSL}_2(5)\). Thus the coordinate has to give precisely \(KB/B\) projectively. Conjugating back gives this for \(E\).

On \(G_B\) the projective representation of \(B_j\) now coincides with \(\phi\bar\rho\) for a single isomorphism \(\phi:A_5\to\mathrm{PSL}_2(5)\). This equality extends to \(G_J\). Both sides induce the same conjugation on the image of the normal subgroup \(G_B\), whose centralizer in \(\mathrm{PGL}_2(5)\) is trivial (commute with both opposite unipotent subgroups). This proves the forward implication, even over \(J\). The converse follows from \(P_5\subset L\). The same argument applies directly if \(P_5=KF\), since \(K\cap B=\mathbb Q\).

The determinant condition forces \(k\subseteq J\). At a real place complex conjugation would be projectively trivial since \(K\) is totally real. A scalar squaring to \(I\) has determinant \(+1\), incompatible with cyclotomic determinant \(-1\). Hence \(J\) is totally imaginary, of degree at least four. In these degrees this forces \(F=J\). In particular a model over a smaller field cannot be rescued by twisting after base change.

**Transfer test [theorem | unchecked | class] `exec: false`.** The coordinate argument also applies to any Galois \(A_5\)-field \(K'/\mathbb Q\). Two different ones cannot both lie in \(N\). Indeed \(KB=K'B\) would follow, while \(KB/\mathbb Q\) has group \(A_5\times\mathrm{Gal}(B/\mathbb Q)\) with only one \(A_5\)-quotient kernel. Thus a realization of \(K'F\) is null for this target when \(K'\ne K\), and conversely a receiver for \(K\) is null for a corresponding independently lifted target with projective field \(K'\). Changing just the binary lift of \(K\) multiplies by a quadratic character after aligning projective identifications (automorphisms of \(A_5\) are induced by \(\mathrm{PGL}_2(5)\), by the action on its five \(A_4\)'s and the trivial centralizer). The new supplied fifth power still suffices with the same projective orientation. This is a different experiment from changing \(K\).

### 1.3. Building the cover and fixing the inverse in descent

**PROVED-FULL [theorem | unchecked | class] `exec: false`.** Here is a derivation of the modular interface. Over \(k\) and the \(j\)-line with \(0,1728,\infty\) removed, take projective frames of \(B_j[5]\). A frame \(b\) is an ordered basis up to **all** nonzero scalars. Keep one orbit of pairing values, \(\{\zeta_0,\zeta_0^{-1}\}\) for a primitive fifth root \(\zeta_0\). Scaling changes the pairing exponent by a square, and this pair is stable over \(k\). Over \(D\) this is the usual fixed-pairing level-five cover modulo signs, since one can normalize the pairing to \(\zeta_0\) in exactly two ways. The left deck action is
\[
                  g\cdot[b]=[b g^{-1}],\qquad g\in\mathrm{PSL}_2(5).
\]
It is defined over \(k\), free and transitive in every geometric fibre. Write \(X\) for the smooth compactification.

For clarity, geometric monodromy really is full. Away from the deleted points the model is smooth and 5-torsion is étale. At zero and 1728 scale \(x=u^2 X_1,\ y=u^3 Y_1\) with \(u\) of valuation \(1/6,-1/4\), respectively, for the local parameter of the base. The displayed invariants give good reduction. The inertia actions on the reduced \(X_1\)-coordinate have orders 3 and 2, respectively, from \(u^2\). They are detected on 5-torsion since some nonzero point has nonzero abscissa, and scalars of determinant one are just signs. At infinity the complex uniformization gives \(j=q^{-1}+744+\cdots\), \(q=\exp(2\pi i\tau)\). A loop translates \(\tau\) by one, giving a nontrivial transvection on the period basis divided by five. The possible sign twist dies. Thus the subgroup of \(A_5\) has order divisible by 30, hence order 60 by simplicity. This proves connectedness, including geometric connectedness. Riemann–Hurwitz gives \(2g_X-2=60(-2+2/3+1/2+4/5)=-2\). Over \(D\) a deck element of order five has two fixed points distinguished by their distinct tangent multipliers, both in \(D\). Each point is \(D\)-rational, so \(X_D\simeq\mathbb P^1_D\).

Use the generators \(U=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\), \(V=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) of \(G\). Diagonalize the projective \(U\) over \(D\), choosing a primitive \(\zeta\) so the eigenvalue ratio is \(\zeta^2\). Put
\[
 a=\zeta-\zeta^{-1},\quad b=\zeta^2-\zeta^{-2},\quad
 d_5=1+2(\zeta+\zeta^{-1}),\quad
 A=\begin{pmatrix}\zeta&0\\0&\zeta^{-1}\end{pmatrix},\quad
 C=\frac1{d_5}\begin{pmatrix} b&a\\ a&-b\end{pmatrix},\quad
 W=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]
Here \(d_5^2=5,\ ab=-d_5,\ a^2+b^2=-5\). The image of \(V\) has trace zero. Normalize its lift so the trace after left multiplication by \(A\) is \(-1\). This is possible since the product has projective order three, hence trace squared equals determinant. The normalized matrix has determinant one and upper left entry \(-1/a=b/d_5\). Both off-diagonal entries are nonzero with product \(a^2/5\). Diagonal conjugation makes both \(a/d_5\). This proves the stated form over \(D\). It also gives a linear lift \(\mathcal C:G\to\mathrm{SL}_2(D)\) sending \(U,V\) to \(A,C\). Indeed \(A^5=I,\ C^2=-I,\ (AC)^3=I\), the same relations as for \(U,V\). The presentation with central \(V^2\) of order two has size at most 120 by the spherical \((2,3,5)\) triangle presentation modulo the center (the spherical triangle has area \(\pi/30\), with 60 orientation-preserving symmetries). Since \(U,V\) generate by elementary matrices, it presents \(G\). The projective image has order 60 and the central sign survives.

In homogeneous coordinates define
\[
\begin{split}
 f&=xy(x^{10}+11x^5y^5-y^{10}),\\
 H&=-x^{20}-y^{20}+228(x^{15}y^5-x^5y^{15})-494x^{10}y^{10},\\
 T&=x^{30}+y^{30}+522(x^{25}y^5-x^5y^{25})-10005(x^{20}y^{10}+x^{10}y^{20}).
\end{split}
\]
The identities are \(f\circ A=f\circ C=f,\ H\circ A=H\circ C=H,\ T^2=1728f^5-H^3\). One direct expansion check for either \(R=f,H\) of degree \(m\), writing \(r_i=[x^iy^{m-i}]R\), is
\[
 \sum_i r_i\sum_{u+v=j}\binom iu\binom{m-i}v
 b^u a^{i-u+v}(-b)^{m-i-v}=5^{m/2}r_j .
\]
Reduce with \(1+\zeta+\cdots+\zeta^4=0\). For the last identity simply square the displayed sextic in \(x^5,y^5\). Another way to check invariance is that the 12 zeros of \(f\) are the orbit of \(\infty\) (use \(C\infty=b/a,\ C0=-a/b\), and \(A\)), so \(f\) is invariant by perfectness, and the Hessian of \(f\) is a nonzero multiple of \(H\). The orbit assertion uses that the order-five subgroup fixes \(0,\infty\) and its dihedral normalizer swaps them. No root of \(f\) is a root of \(H\), by transitivity and \(H(1,0)=-1\).

Thus the quotient function is exactly
\[
                         j(x:y)=H^3/f^5.                          \tag{2}
\]
Indeed it has degree 60 and the full invariant field. The poles have order five, the zeros order divisible by three and the fibre at 1728 order divisible by two. Cyclic stabilizers in \(A_5\) have orders only \(1,2,3,5\). The three branch labels determine the fractional linear normalization uniquely. This also shows that \(W\), which preserves (2), belongs projectively to the deck group.

For an actual frame \(b_0\), put \(r_{b_0}(\sigma)=[b_0^{-1}\sigma(b_0)]\). Then \(\sigma[b_0]=r_{b_0}(\sigma)^{-1}\cdot[b_0]\). Consequently over \(D\) the equation we must solve on the free locus is
\[
                \sigma x=\overline{\mathcal C}(\bar\rho(\sigma))^{-1}x. \tag{3}
\]
This is a right change of basis expressed through a left deck action. It identifies the projective representation with the target, up to one fixed identification of the two abstract \(A_5\)'s. After an allowed global basis change the actual linear representation on \(B_j[5]\) is \(\eta\rho\) with \(\eta\) scalar. Since \(\det=\chi_5\), \(\eta^2=\chi_5\). Over \(D\), \(\eta\) is quadratic or trivial. Twisting \(B_j\) by it realizes the **linear** lift as well and preserves all signed fields. We can use \(B_j\) itself for the table. The extra twist need not preserve a particular good Weierstrass equation.

### 1.4. Descent over the other quartics

**PROVED-FULL [equivalence | unchecked | class] `exec: false`.** In degrees at most four there exists a nonspecial realization if and only if \(F\) contains \(k\) and is totally imaginary. In particular this is an existence theorem also when \(F\ne D\).

For \(F\supset k\) with \(D\not\subset F\), write \(\tau\) for the nontrivial automorphism of \(FD/F\). It sends \(\zeta\) to \(\zeta^{-1}\). In the coordinates above the descent on the projective line is \(W\tau\). Indeed \(W\tau(A)W^{-1}=A,\ W\tau(C)W^{-1}=C\), and the centralizer of the projective action is trivial (commuting with \(A\) forces a diagonal matrix, then use \(C\)). The deck action is constant over \(k\), so this intertwiner is forced. The defect of the linear descent is \(W^2=-I\). It disappears exactly when some \(c\in FD\) has \(c\tau(c)=-1\).

Here \(D=k(\sqrt{d_0})\), \(d_0=-(5+\sqrt5)/2\) up to the choice of embedding. The quaternion symbol \((-1,d_0)\) over \(k\) is split at every finite place. At odd places away from 5 both entries are units, at 5 the first is a square, and there is one place at 2 since 2 is inert. Both real symbols are negative. Hilbert reciprocity therefore gives a positive dyadic symbol. Over a totally imaginary \(F\) all remaining symbols split. The Hasse principle for the norm conic gives \(c\) as above. This proves the needed descent input directly. It also explains the determinant obstruction. A square root of the quadratic character of \(FD/F\) with values in \(\mathbb F_5^\times\) requires a cyclic quartic extension containing \(FD\). Given \(c\), choose \(\tau(b_1)/b_1=c^2\) by Hilbert 90. Then \(\sqrt{b_1}\mapsto c\sqrt{b_1}\) over \(\tau\) squares to the negative sign, giving that extension (\(b_1\) cannot already be square). Conversely such an extension gives a norm \(-1\) by taking the ratio of a generator's action on a square root to that square root. No quadratic twist alone can turn determinant one into nontrivial \(\chi_5\).

Now \(cW\tau\) is a semilinear involution commuting with the linear \(\mathcal C(G)\). Its fixed space gives a two-dimensional \(F\)-space carrying these matrices and identifying \(X_F\) with its projective line. In this form take the fixed vectors for \(\sigma\mapsto\mathcal C(\rho(\sigma))\sigma\) over \(\widetilde KF/F\). They span by linear Galois descent. Explicitly the sums of the transforms of arbitrary vectors span, since a row killing all sums would give a linear dependence of distinct field automorphisms by testing one coordinate at a time. Independent invariant columns give a basis, and the coefficients of another invariant column in it are fixed. Infinitely many \(F\)-lines remain after removing the finite branch fibres. They satisfy (3) in this form. Necessity was proved in (1). This argument separates the scalar-character issue from sufficiency on the modular curve.

**A distinct, realizable transfer control [theorem | unchecked | instance] `exec: false`.** Take \(K'\) to be the splitting field of \(x^5+20x+16\). Its discriminant \(5^5 16^4+4^4 20^5=32000^2\) puts the group in \(A_5\). Modulo 3 it has no root, so the only possible even cycle type is a 5-cycle. Modulo 7 its only roots are 4 and 5, giving type \(1,1,3\). This proves \(A_5\), and unramifiedness at 881 separates it from \(K\).

Even this different target can be realized over \(D\). To make the lifting step explicit, pull back the central extension \(1\to\mu_2\to G\to A_5\to1\) along its rational Galois map. The obstruction is the class of the factor set of arbitrary lifts in \(H^2(\mathbb Q,\mu_2)=\mathrm{Br}(\mathbb Q)[2]\). A coboundary exactly allows correction of the lifts by signs. Away from \(2,5,\infty\) the class vanishes by lifting an unramified procyclic generator. At 2 and 5 the local degrees in \(D\) are both four, and real places become complex. The local Brauer restriction formula multiplies invariants by the local degree, so all restrictions vanish. Brauer–Hasse–Noether injectivity gives a lift on \(G_D\). This uses the ordinary Brauer local-global theorem, with no rational totally real lift assertion for \(K'\) (indeed the polynomial has only one real root). Over \(D\) the linear averaging proof of 1.4 now applies using the finite image extension of that lift. There are infinitely many nonspecial \(j\) with \(P_5=K'D\). Each receiver still has limiting accuracy \(1/2\) for the **original** target by 1.2 and 1.9. Thus the transfer exclusion is nonvacuous even within elliptic realizations over the very same base.

### 1.5. Local prices, including the prime 881

**PROVED-FULL [theorem | unchecked | class] `exec: false`.** Normalize finite valuations to value group \(\mathbb Z\). For any number field \(A_0\) put \(\delta_{A_0}=\log|\mathrm{disc}(A_0)|/[A_0:\mathbb Q]\). Write
\[
 P_L(j)=\frac1{[L:\mathbb Q]}\sum_{w(j)<0}\log Nw
       =\frac1d\sum_{v(j)<0}\frac{\log Nv}{e_v(L/F)},\qquad
 W_F=1+\delta_M+P_L(j).
\]
The equality counts primes, using \(L/F\) Galois. In particular \(P_L(j)\le h(j)\), for absolute logarithmic height. All prime support sums below use \(\log Nv/d\) on the base.

Here are the local inputs and proofs.

* At a pole we use Tate uniformization in the precise form of Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, V, Thm 3.1 (ordinary external theorem). There is \(q\in F_v\) determined by \(j=q^{-1}+744+\cdots\), with \(v(q)=-v(j)\), and the curve is geometrically the Tate curve \(\overline F_v^\times/q^\mathbb Z\) on algebraic points, up to an \(F_v\)-quadratic twist. The torsion generators \(\zeta_n,q^{1/n}\) give triangular matrices with last diagonal entry 1. The split image meets scalar signs only at the identity and the twist cancels. Consequently the local fields for \(M,P_5,L\) are \(F_v(\mu_n,q^{1/n})\) for \(n=3,5,15\), respectively. Off \(n\) the ramification index is \(n/\gcd(n,-v(j))\), by extracting the unit over the maximal unramified field. In particular one cannot simply copy pole support up from \(J\).
* At integral \(j\) in characteristic of residue field different from 3, potential good reduction follows already from the Hesse equation in 1.11 below. Solve its degree-12 equation for \(z\) over a finite extension. Negative \(v(z)\) would give \(v(j)=3v(z)<0\), and \(z^3\equiv1\) would also give a pole since \(9\) is a unit. The smooth Hesse model thus gives good reduction after isomorphism. For residue characteristic away from \(3,5\), inertia then acts on both torsions through the same automorphisms of the reduced good curve. To see independence of the integral good equation, an isomorphism has unit scaling by the discriminants. Its \(x\)-translation is integral by mapping a nonzero prime-to-residue-characteristic torsion point, and the two remaining \(y\)-shift coefficients are integral by using two such points with distinct reduced abscissae. Here good reduction identifies prime-to-characteristic torsion by étaleness. Thus the isomorphism reduces, including in characteristic two. A reduced automorphism acting by a sign on either torsion is that sign, since for an automorphism \(u\), \(\deg(u\pm1)\le4\) by the degree parallelogram identity. The cyclotomic determinant is unramified at both levels here. Hence projective 5-inertia, signed 3-inertia and simultaneous signed inertia have the **same kernel** at integral places off 15.
* More explicitly for residue characteristic \(\ell\ge5\) the integral cases \(v(j)=m>0\), \(v(j-1728)=m>0\) use scalings of valuations \(m/6,-m/4\), respectively, in \(B_j\). Otherwise the displayed model is good. The signed 3-inertia orders in the first two cases are \(3/\gcd(3,m),\,2/\gcd(2,m)\), respectively. Over the maximal unramified field use the corresponding roots of a uniformizer. The reduced action on \(x\) has the order of the scaling squared, detected by a 3-torsion point with nonzero abscissa. In the kernel only a sign remains on \(y\). These extensions are tame. The same proof works at level five for \(\ell\ge7\).

For any finite local extension of ramification index \(a\) the different exponent divided by \(a\) is at most \(1-1/a+v_{\rm base}(a)\). Remove the unramified part and differentiate a uniformizer's Eisenstein equation. The leading term bounds the valuation since the terms have distinct valuations modulo \(a\). Thus in the normalized relative global discriminant for a Galois extension of order dividing \(m_0\), all places over \(\ell\) together cost at most \((1+v_\ell(m_0))\log\ell\). Outside 2 and 3 the three supports for \(M/F\) above cost at most \(\tfrac23 h(j)+\tfrac23 h(j)+\tfrac12 h(j-1728)\) (poles, zeros, 1728). Since \(h(j-1728)\le h(j)+\log1729\),
\[
 W_F\le 1+\delta_F+4\log2+2\log3+\tfrac12\log1729+\tfrac{17}{6}h(j)
       < 10+\delta_F+3h(j).                                     \tag{4}
\]
In \(L/M\) off \(2,3,5\) only poles can contribute. There the relative tame index \(a\) divides 5. The contribution is \((a-1)\log Nv/(d\,e_v(L/F))\). Therefore
\[
 \delta_L\le\delta_M+4P_L(j)+6\log2+2\log3+2\log5\le10W_F.          \tag{5}
\]
Over \(\mathbb Q\) these prove \(W\le10(1+h(j))\) and \(\log|\mathrm{disc}L|\le115200W\le161280W\). They include \(h(j)=0\). For \(D\), \(\delta_D=\tfrac34\log5\) by the cyclotomic discriminant.

**PROVED-FULL [theorem | unchecked | instance] `exec: false`.** In increasing powers the coefficients of \(g(192+X)\) are
\[
 (259482491132,6765244812,70551361,367861,959,1).
\]
Modulo 881 this is \(X^3(X^2+78X+484)\), and the constant is \(226417=257\cdot881\bmod881^2\). Hensel separates a cubic with constant of valuation one. It is Eisenstein, so inertia has order divisible by three. It lies in \((S_3\times S_2)\cap A_5\simeq S_3\), and is tame cyclic, hence \(C_3\). At 2 the shift by 1 gives \(X^3(X+1)^2\) modulo 2 and constant \(-2\), again an Eisenstein cubic factor. The possible \(S_3\) inertia has no nontrivial normal 2-subgroup, so here too inertia is tame \(C_3\). At both primes Frobenius inverts this inertia by the tame relation, giving decomposition group \(S_3\). There is no other finite ramification by the discriminant of \(g\). In particular
\[
                 \delta_{\widetilde K}=\delta_K=\tfrac23\log1762 .
\]

Now put \(\mathcal R=\{E/D:j\ne0,1728,\ P_5=KD\}\). All four places of \(D\) over 881 are split from \(\mathbb Q\) and see inertia 3. A pole could give only index 1 or 5 at level five. The integral cases force at **each** place
\[
              v(j)>0,\qquad 3\nmid v(j),\qquad e_M=e_L=3.          \tag{6}
\]
At 2 there is one unramified place of degree four and again no pole. A unit \(j\) would have a good model \(y^2+xy=x^3-u\), with \(u(1-432u)=1/j\) solved by Hensel (unit discriminant). Thus \(v_2(j)>0\) and the common-kernel argument gives \(e_M=e_L=3\) here too. At 3 the subfield \(D(\mu_3)\subset M\) already contributes \(\tfrac12\log3\). Applying the zero support bound to \(1/j\) and the tower formula gives
\[
 h(j)\ge\log1762,\qquad
 W_D\ge1+\tfrac34\log5+\tfrac23\log1762+\tfrac12\log3 .             \tag{7}
\]
These strengthen the two lower tests independently.

### 1.6. A bounded construction by averaging

**PROVED-FULL [theorem | unchecked | instance] `exec: false`.** The following second construction gives \(h(j)<1600\) without any finite search certificate. Let \(T_0=\widetilde K D\), \(n=480\). The group over \(D\) is \(G\) and \(\delta_{T_0}\le\delta_{\widetilde K}+\delta_D<6.2\) (here the discriminants are coprime). For the full ring of integers use the sup of complex absolute values over all embeddings. The lattice covolume in 240 complex coordinates is \(2^{-240}\sqrt{|\mathrm{disc}T_0|}\). Minkowski's second theorem on the product of unit discs gives
\[
 \prod_i\lambda_i\le(2/\pi)^{240}\exp(n\delta_{T_0}/2).
\]
There is a useful saving over bounding just the last minimum by this product. Products of the spans realizing minima \(i,n+1-i\) span the field, since otherwise a nonzero trace functional \(\mathrm{Tr}(a\,\cdot)\) would pair the two spans to zero, impossible by nondegeneracy and the sum of their dimensions. Hence \(\lambda_n\le\lambda_i\lambda_{n+1-i}\) for every \(i\), and \(\lambda_n\le(2/\pi)e^{\delta_{T_0}}<320\). Take \(n\) independent integers of that size. They need not be an integral basis.

Every matrix \(\mathcal C(g)\) is unitary under every embedding by the formulas for \(A,C\). Multiplication by \(d_5\) clears all denominators. Indeed in the projective group the diagonal order-five subgroup has normalizer of order 10 generated with \(W\). The other two double cosets of that subgroup are represented by \(C,WC\), each of size 25 (their conjugate order-five subgroups are distinct from the diagonal one). They differ since their images of \(\infty\) have different absolute values up to the diagonal action. Lifts differ only by signs. This proves the clearing assertion.

Average columns \(w\in\mathcal O_{T_0}^2\) by
\[
             v=d_5\sum_{g\in G}\mathcal C(g)\,g(w).
\]
Reindexing gives \(\sigma v=\mathcal C(\sigma)^{-1}v\). We can ensure a free line and good reduction at all places over 11 and 41 at once. For each place of \(D\) there choose one prime of \(T_0\) and set the residues of \(w\) at the other primes of that fibre to zero. The decomposition group is cyclic generated by \(g\) of order \(m=5\) or 10 by the order test in 1.8 (alternatively use \(X^{p^5}=X\ne X^p\bmod(g(X),p)\) for the quintic). Its matrix has distinct eigenvalues \(\lambda,\lambda^{-1}\in\mathbb F_p\). Take both eigen-coordinates of a vector \(v_0\) nonzero with \(v_0^{(p)}=\mathcal C(g)^{-1}v_0\) over \(\mathbb F_{p^m}\). Each equation \(u^{p-1}=\lambda^{\pm1}\) is solvable since \(\lambda^m=1\) and \(p\equiv1\bmod m\). Use \(w=v_0/(m d_5)\) at the chosen prime. The sum there reduces to \(v_0\), whose line has Frobenius orbit of length five.

For detail on the reductions, the projective deck group remains faithful at these primes by simplicity and the nontrivial diagonal action. All 12 cusp lines are rational, and the 20 and 30 lines above 0 and 1728 are defined over at most \(\mathbb F_{p^2}\). Indeed the orbits of fixed lines of order \(5,3,2\) elements have precisely these sizes since the stabilizer of a point in this tame group is cyclic. Each is made of eigenlines, and for order five the eigenlines split. The orbits belong respectively to \(f,H,T\): the invariant forms at an eigenvector must vanish if the eigenvalue to the form's degree differs from one (use lifts of orders \(5,3,4\), and invariance of \(T\) by its square and perfectness). Degrees exhaust the roots. Thus the length-five orbit avoids every excluded value.

CRT supplies the residues. To bound any integral representative, subtract multiples of \(451=11\cdot41\) times the independent integers above, rounding coordinates in their real lattice basis. This keeps all residues, with each entry bounded in every embedding by \(451n\cdot320\). The two integral entries of \(v\) are consequently bounded by \(B_0=\sqrt5\,120\sqrt2\,451n\cdot320\). Equation (2), of homogeneous degree 60 with coefficient sums bounded by \(952^3,13^5\), gives \(h(j)\le60\log B_0+3\log952<1600\). Finite places add no positive contribution for this integral pair. By (4) the same curve has \(W_D<5000\). This proves both requested upper tests even independently of the explicit curve next.

There is also a specialization avoiding local tests altogether. Average the \(2n\) coordinate columns of the bounded spanning set. Two resulting columns \(v_1,v_2\) are independent over \(T_0\) by the automorphism-independence argument of 1.4 and \(\mathbb Q\)-linearity. The 63 lines of \(v_1+t v_2\), \(0\le t\le62\) integral, cannot all lie among the \(12+20+30\) excluded points. The same height estimate with \(B_0=\sqrt5\,120\cdot320\cdot63\) gives \(h(j)<960\) for a free specialization, without any promise at 11 or 41.

### 1.7. Explicit curve via a trace-zero quadric

**EXACT-COMPUTED [theorem | unchecked | instance] `exec: true`.** Use the **literal** arrays `b,c` in 1.8 as coefficients in increasing powers of \(\zeta\), and set
\[
                  j_0=b(\zeta)/c(\zeta),\qquad E_0=B_{j_0}/D.
\]
This is the promised curve. Here is why it is a realization. The construction uses no fitted prime signs.

Choose the roots \(r_0,\ldots,r_4\) of \(g\) with \(\prod_{i<j}(r_i-r_j)=-7048\). For the three polynomials \(u,v,w\) given by the rows of `A0` below the trace vector in the quintic is zero and the Gram matrix for \(\mathrm{Tr}(\alpha\beta)\) equals
\[
         16\cdot881\begin{pmatrix}2&1&0\\1&2&1\\0&1&2\end{pmatrix}.
\]
They were found by reducing the trace-zero lattice and seeking triples of equal norm with these inner products. Put \(y_i=u(r_i)+\zeta v(r_i)+\zeta^2w(r_i)\). The matrix gives \(\sum y_i^2=32\cdot881\,\Phi_5(\zeta)=0\), and \(\sum y_i=0\). Define \(z_a=\sum_i\zeta^{ai}y_i\). Fourier inversion now gives
\[
             Y_0=\begin{pmatrix}z_3&z_4\\-z_1&z_2\end{pmatrix},
       \qquad \det Y_0=z_3z_2+z_1z_4=0 .
\]
The vector of \(y_i\)'s is nonzero by linear independence, so the column line is well-defined.

For the left permutation action \(y_i\mapsto y_{\pi^{-1}i}\) check the generators \(c_0:i\mapsto i+1\), \(v_0=(1\,2)(3\,4)\), fixing 0 for the latter. They generate \(A_5\) since \(c_0v_0\) has order three. If the superscript \([2]\) means \(\zeta\mapsto\zeta^2\), the transformed matrices are
\[
                   A Y_0(A^{[2]})^t,\qquad C Y_0(C^{[2]})^t .
\]
For the first this is the list of weights \(3,4,1,2\). For the second the Fourier entries in that order before inserting the minus sign are \(\frac15\sum_{j=0}^4\zeta^{ij-hv_0(j)}\) in row \(i\), column \(h\). Conjugating by \(\mathrm{diag}(1,1,-1,1)\) gives \(C\otimes C^{[2]}\) in row-major order, using \(C^{[2]}=d_5^{-1}\left(\begin{smallmatrix}a&-b\\-b&-a\end{smallmatrix}\right)\) with the matrix notation of 1.3. Thus the column line carries exactly the Klein projective action. Galois gives \(y_i\mapsto y_{\pi i}\), so the **inverse** in (3) is correct. The identification of the two projective groups can differ by a single automorphism, harmless by the basis argument in 1.2. The orbit is free: its stabilizer fixes every Galois conjugate because all deck maps are \(D\)-rational, and these conjugates run through the orbit since \(K\cap D=\mathbb Q\). Hence that stabilizer is normal, so trivial (the full group has no common fixed point). In particular (2) lies in \(D\) and is nonspecial.

To certify the displayed \(j_0\), set \((x,y)=(z_3,-z_1)\). The replay lifts the ordered roots at 7211 with the chosen Vandermonde, and all four primitive fifth roots. It checks units \(f,c\) and
\[
                   c H(x,y)^3-b f(x,y)^5=0\bmod7211^{64}.
\]
In particular the first column works. Since (2) is in \(D\), these four computations give \(c\,j(x:y)-b\) divisible locally at **every** place of \(D\) over 7211 to order at least 64. Multiplying by the integral \(f^5\) proves divisibility of the integral difference in \(KD\), including at all other primes over 7211. Each coordinate has house at most \(12\sqrt{8810}<1127\) by Cauchy–Schwarz on each of the three real root vectors, under every embedding. The difference has house at most \(2\cdot10^{47}952^3\,1127^{60}<7211^{64}\). The norm proves equality. This step certifies the rational reconstruction without trusting a numerical choice of roots or a lattice heuristic.

**Cost certificate [theorem | unchecked | instance] `exec: true`.** Write \(Q_0=101\cdot39535681\cdot20077079282393505529511\), \(N_b=|N_{D/\mathbb Q}b|\). The norms of \(b,c\) are coprime and \(|N c|=(3^4\,5\,Q_0)^5\). The coefficient of \(\zeta^2\) in \(b\) dominates the sum of the absolute values of all its other coefficients and all those of \(c\). Thus
\[
 \boxed{\quad h(j_0)=\tfrac14\log N_b\ \in(107,108),\qquad
 W_D(E_0)=1+\tfrac34\log5+\tfrac23\log1762+2\log3+\tfrac14\log(5Q_0)
               \ \in(28.15,28.16).\quad}                          \tag{8}
\]
To check the second equality, 3 is inert, the place above 5 is totally ramified over \(\mathbb Q\), and each prime of \(Q_0\) splits. At every pole \(P_5/D=KD/D\) is unramified, so \(e_L=e_M\) by the local Tate formula. Away from 5 every pole order is a multiple of five. Thus for each rational prime of \(Q_0\) the norm forces one pole of order five, and the orders above 3 and 5 are also five. At the poles away from 3, \(M\) has tame index 3 and the sum of its relative different contribution and pole contribution is exactly the base weight. At 3, adjoin \(\mu_3\) first, a tame quadratic step. The Tate \(q\) now has valuation 10. Dividing by a ninth power of a uniformizer makes its valuation one without changing the cubic extension. The cubic Eisenstein derivative has valuation \(6+2=8\) upstairs. The total different exponent is \(3+8=11\), the ramification index 6, so including the pole gives weight \(2\log3\). On the integral complement only 2 and 881 contribute by the common-kernel argument. At the four places of 881 indexed by \(\zeta\bmod881=268,286,463,744\) the valuations of \(j_0\) are \(1,1,2,2\). The certificate tests both allowed nonzero congruence classes of valuations in (6).

Define \(h_*=\inf_{E\in\mathcal R}h(j)\) and \(W_*=\inf_{E\in\mathcal R}W_D\). By (7) and (8),
\[
 \log1762\le h_*<108,\qquad
 1+\tfrac34\log5+\tfrac23\log1762+\tfrac12\log3\le W_*<28.16 .
\]
**Attainment [theorem | unchecked | class] `exec: false`.** Nonemptiness already follows from 1.6. Northcott gives attainment of the first infimum. For the second, bounded \(W_D\) bounds the integer discriminant of \(M\) because its degree is bounded. The integers \([L:\mathbb Q]\) are bounded too, so a bounded pole support term has only finitely many possibilities (its numerator before taking the log is a bounded positive integer). Thus there are only finitely many cost values below any given bound. This proves separate attainment without any simultaneous minimization assertion or a height bound from support.

### 1.8. Small primes and embedded replay

**EXACT-COMPUTED [theorem | unchecked | finite_test] `exec: true`.** At 11 and 41 the residues of \(j_0\), in increasing order of the primitive fifth roots, are respectively \((7,10,4,9)\) and \((1,19,11,38)\). They avoid \(0,1728\), so the model is good at every such place and \(L^{\rm nor}\) is unramified there. Both primes have projective order five and \(o=-1\). Here is an independent central-sign check using G and P.

In the sextic with polynomial `S0` below the stabilizer is \(D_5\) and in the binary field its preimage modulo \(C_5\) is cyclic quartic (a reflection squares to the central involution). A faithful character \(\lambda\) is unramified at finite places since inertia orders divide three, and at infinity by total reality. It is trivial on principal ideals. A five-cycle fixes exactly one Sylow-five slot and permutes the rest in a 5-cycle. At the degree-one prime \(\lambda\) sees just the central component \(e\). The first integral element in the replay has norm \(-11\), hence \(e_{11}=+1\). The second has norm \(-164=-4\cdot41\). Above 2 the sextic has two primes of \(e=3,f=1\) in local ramification and residue notation. Indeed the inertia has no fixed slot, and the decomposition \(S_3\) has two orbits by Burnside (each of its three involutions fixes two slots). Each stabilizer projects to a reflection, hence \(\lambda^2=-1\) there. The reduction of the sextic is \(t^3(t+1)^3\), so the primes have residues 0 and 1 for \(t\) by lying over. The second numerator is odd at 0 and even at 1 with odd denominator. Its factor at 2 is therefore the **square of one prime**. This gives \(e_{41}=-1\). The two signs \(Y\) are \(-s,+s\), respectively. No table entry uses these primes as keys.

The following single standard-library Python 3 block is the complete replay for the `exec: true` claims. Run with assertions enabled. The characteristic polynomials use Newton sums of multiplication, and the primality steps exhibit full multiplicative order using factorizations already checked.

```python
from math import prod, gcd, isqrt

A0 = [[102,-87,-195,-13,19], [94,-85,-181,-7,17], [126,-143,-143,7,11]]
b = [5979270763463904305145928269039777073309552320,
     -2600527533032203222117910542707987714098702928,
     53668805032799603931002991935947699530246163840,
     -15826021270968247870230508943158525848912941568]
c = [4739880470560174354618658637515229231725820,
     14205734001872403914392092430076575515842820,
     22578170030584879069087849776826120650899535,
     6844631940404770586543591413671865068086250]
G0 = [-4,12,1,-11,-1,1]
S0 = [-39042,-38178,-10332,-33,301,33,1]
def ev(h,x):
    return sum(v*x**i for i,v in enumerate(h))
def mul(u,v,h):
    n = len(h)-1
    t = [0]*(2*n-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            t[i+j] += x*y
    for k in range(2*n-2,n-1,-1):
        for i in range(n):
            t[k-n+i] -= t[k]*h[i]
    return t[:n]
def tr(u,h):
    return sum(mul(u,[0]*i+[1],h)[i] for i in range(len(h)-1))
def char(u,h,den=1):
    t,r,v = [],[1],[1]
    for i in range(1,len(h)):
        v = mul(v,u,h)
        t.append(tr(v,h))
        w = -sum(x*y for x,y in zip(r,t[::-1]))
        assert w%i == 0
        r.append(w//i)
        assert r[i]%den**i == 0
    return [x//den**i for i,x in enumerate(r)]
assert all(tr(u,G0)==0 for u in A0)
assert [[tr(mul(u,v,G0),G0) for v in A0] for u in A0] == [
    [28192,14096,0],[14096,28192,14096],[0,14096,28192]]
assert char([2415123,1064727,32013,-29329,-3117,-76],S0,168939) == [
    1,74,301,-1002,-3563,-1624,-11]
assert char([-3772413,-1570545,-2766,61189,7047,220],S0,168939) == [
    1,-53,-75,1571,-1734,-2264,-164]

def smallprime(q):
    assert q>1 and all(q%u for u in range(2,isqrt(q)+1))
for q in [2,3,5,11,41,101,131,151,163,881,4877,7211,12799,41183,46183]:
    smallprime(q)
for q,a,fac in [
    (39535681,17,[2]*6+[3,5,41183]),
    (566097326317,2,[2,2,3,3,131,151,163,4877]),
    (3396583957903,3,[2,3,566097326317]),
    (20077079282393505529511,7,[2,5,12799,46183,3396583957903])]:
    assert prod(fac)==q-1 and pow(a,q-1,q)==1
    assert all(gcd(q,pow(a,(q-1)//r,q)-1)==1 for r in fac)
NB,NC = [char(u,[1]*5)[-1] for u in (b,c)]
Q0 = 101*39535681*20077079282393505529511
assert NC == (3**4*5*Q0)**5 and gcd(NB,NC)==1
assert b[2] > sum(map(abs,b[:2]+b[3:]+c))
assert 10**187 < NB < 2*10**187 and sum(map(abs,b)) < 781*10**44
assert NB%2**16==0 and NB%2**17!=0

P = 7211
M0 = P**64
def lift(x,h):
    dh = [i*h[i] for i in range(1,len(h))]
    assert ev(h,x)%P==0
    for k in [2,4,8,16,32,64]:
        m = P**k
        x = (x-ev(h,x)*pow(ev(dh,x),-1,m))%m
    assert ev(h,x)%M0==0
    return x
R = [lift(x,G0) for x in (1746,1685,2052,2332,6608)]
assert prod(x-y for i,x in enumerate(R) for y in R[i+1:])%M0 == M0-7048
for z0 in (453,780,2676,3301):
    z = lift(z0,[1]*5)
    Y = [ev([ev(u,r) for u in A0],z)%M0 for r in R]
    Z = [sum(pow(z,i*j,M0)*v for j,v in enumerate(Y))%M0 for i in range(5)]
    x,y = Z[3],-Z[1]
    H = -(x**20+y**20)+228*(x**15*y**5-x**5*y**15)-494*x**10*y**10
    f = x*y*(x**10+11*x**5*y**5-y**10)
    assert f%P and ev(c,z)%P
    assert (ev(c,z)*H**3-ev(b,z)*f**5)%M0==0
assert 2*10**47*952**3*1127**60 < M0

for p,J,Xp in [(11,[7,10,4,9],[1,8,0,2,9]),(41,[1,19,11,38],[12,10,14,18,8])]:
    zs = [z for z in range(2,p) if pow(z,5,p)==1]
    assert [ev(b,z)*pow(ev(c,z),-1,p)%p for z in zs]==J
    assert all(t!=0 and t!=1728%p for t in J)
    traces = []
    for j in J:
        t = j*pow(j-1728,-1,p)%p
        traces.append(p-sum((y*y-x**3+3*t*x+2*t)%p==0
                            for x in range(p) for y in range(p)))
    assert traces == ([2,-3,-3,2] if p==11 else [7,-8,2,-3])
    def m(u,v):
        return [x%p for x in mul(u,v,G0)]
    Q = [[0,1,0,0,0]]
    for i in range(5):
        v = [1]
        for _ in range(p):
            v = m(v,Q[-1])
        Q.append(v)
    assert Q[1]==Xp and Q[5]==Q[0]
    o = [pow(7048,-1,p)]
    for i in range(5):
        for j in range(i+1,5):
            o = m(o,[x-y for x,y in zip(Q[i],Q[j])])
    assert o == [p-1,0,0,0,0]
    if p==11:
        def lin(k,V):
            return [sum(a*b for a,b in zip(k,row))%p for row in zip(*V)]
        Ybad = []
        for r in Q[:5]:
            powers = [[1,0,0,0,0]]
            for _ in range(4):
                powers.append(m(powers[-1],r))
            Ybad.append(lin([9,5,9,9,9],powers))
        assert lin([pow(3,3*i,11) for i in range(5)],Ybad)==[0]*5
        assert lin([pow(3,i,11) for i in range(5)],Ybad)==[3,10,7,6,6]
for z,m in zip((268,286,463,744),(1,1,2,2)):
    t = pow(z,881**2,881**3)
    assert t%881==z and ev([1]*5,t)%881**3==0 and ev(c,t)%881
    assert ev(b,t)%881**m==0 and ev(b,t)%881**(m+1)!=0
print("NS2 explicit certificates OK")
```

#### 1.8a. The full small-prime inputs and what the central bit buys

**PROVED-FULL [implication | unchecked | instance] `exec: true` for the trace and pole premises in 1.7–1.8.** In the order of the four residues above, direct point counting on \(B_{j_0}\) gives traces
\[
              (2,-3,-3,2)\quad\text{and}\quad (7,-8,2,-3).
\]
All are \(2\bmod5\). At 11 the trace 2 modulo 3 with determinant \(-1\) gives projective order four (the eigenvalue ratio has square \(-1\)). Inertia at 881 supplies projective order three. Thus the projective 3-image in \(S_4\) is full: an index-two subgroup would be \(A_4\), without order four. The linear 3-image is \(\mathrm{GL}_2(3)\), since the square of a projective order-four element is a nonidentity projective involution of square determinant and any lift of that involution in \(\mathrm{SL}_2(3)\) squares to \(-I\). The linear 5-image is \(G\) by nonsplitting. These two images occur in full product by Goursat (one perfect, the other solvable).

In the simultaneous quotient normalize the 5-component to trace 2, selecting one of the two simultaneous signs. Its class is then fixed by \(o=-1\) via restriction to \(K\). With determinant \(-1\bmod3\) each 3-trace determines a unique class by separability of its characteristic polynomial. Therefore the actual unordered inputs are described by the common projective orientation and the normalized 3-trace multisets \(\{0,0,2,2\}\), \(\{0,1,1,2\}\), respectively. This description works after a twist as well.

In fact for this witness
\[
                      L^{\rm nor}\cap\widetilde K=K .               \tag{9a}
\]
To see why, take the four conjugate curves over \(D\) and choose individual basis changes and quadratic twists so that all linear 5-actions are the same \(\rho|_{G_D}\). This leaves the four signed level fields unchanged. Let \(H_3\) be the joint linear 3-image in \(\mathrm{GL}_2(3)^4\). Its projections are full by the same projective argument. Each prime above 101 is a pole of exactly one conjugate by (8), since the one pole has degree one and 101 splits completely. At that prime only that coordinate has ramified projective 3-action, of order three. Squaring a suitable inertia element kills all other scalar signs and leaves a nontrivial transvection in that coordinate. Conjugating by the full projection generates the isolated \(\mathrm{SL}_2(3)\) there (both elementary subgroups occur). Hence \(H_3\) contains \(\mathrm{SL}_2(3)^4\), in particular the all-negative scalar. The joint image with \(\rho\) is \(G\times H_3\) by the same perfect/solvable separation. The kernel of its map to the compositum of the four signed fields is exactly the common simultaneous sign of order two. Its nonidentity element negates the binary coordinate. The compositum is the full normal closure, proving (9a).

Consequently, **erasing \(e\)** reduces even a fixed predictor with the entire rational Frobenius class in this normal closure to accuracy \(1/2\). In its compositum with \(\widetilde K\) the two lifts of each eligible element differ by the central kernel of order two and give opposite \(e\) at the same \(o\). Chebotarev pairs them. This is specific to this witness and the stated erasure. It explains why recovering the projective field alone should not be described as observing the binary lift.

### 1.9. Fixed tables, missing primes and the quartic discriminator

**PROVED-FULL [equivalence | unchecked | class] `exec: false`.** Let \(F\) have degree at most four. For fixed \(E/F\) outside \(P_5=KF\), every fixed table has limiting accuracy \(1/2\). On the locus the optimal fixed accuracy is
\[
                    \frac12+\frac12\,\Pr(\text{a degree-one place}\mid p\equiv11\bmod15). \tag{9}
\]
Probabilities are Chebotarev proportions. Over \(D\) this proves the claimed if and only if for existence of a positive limiting excess, with one table eventually perfect on \(\mathcal R\).

Indeed take \(N\) as in (1). A rational Frobenius \(\gamma\) acts on embeddings of \(F\), and an orbit of length \(f\) represented by \(\tau\) contributes the conjugacy class of \((\tau^{-1}\gamma^f\tau)|_L\) over \(F\), using extensions to the normal closure. Changing representatives or extensions leaves the class unchanged. Thus the entire multiset, including emptiness, is a function of a rational conjugacy class. Outside the locus, (1) makes the joint group with \(\widetilde K\) a product. Even after fixing the whole first coordinate, the congruence and \(e\), each orientation has 12 lifts. Ordinary Chebotarev and differencing at \(X,2X\) give the assertion (the finite ramified set leaves the interval). This also handles arbitrary extra residue-degree tags outside the locus.

On the locus restriction to \(K\) maps \(\mathrm{Gal}(L/F)\) onto \(A_5\). At degree one all restricted classes are the same \(A_5\) class of \(\mathrm{Fr}_p\). Conjugation by any extension of an embedding acts on \(K\) by an element of \(A_5\), so even an unordered nonempty multiset gives the orientation. Multiply by \(s e\). On the empty multiset \(e\) alone is uninformative since \(F^{\rm nor}\mathbb Q(\mu_{15})\) is solvable, giving (9) with either fixed guess there. For degree two the restriction is the square class in the sense of **squaring the Frobenius element**, reversing orientation. As \(p\) splits in \(k\), any quadratic extension \(F/k\) here has only degrees 1 and 2 at unramified such \(p\). Hence adding degree-two classes tagged by degree gives eventual perfection on every realized quartic, using the reversed rule if degree one is absent.

More explicitly, the following distributions count degree-one places conditional on the congruence and target order. The latter condition has no effect on the splitting probabilities by disjointness.

| \(F\) | Intersection of \(F^{\rm nor}\) with \(\mathbb Q(\mu_{15})\) | probabilities for \(0,2,4\) places | best fixed accuracy |
|---|---|---|---|
| \(D\) | \(D\) | \(0,0,1\) | \(1\) |
| \(k(i)\) | \(k\) | \(1/2,0,1/2\) | \(3/4\) |
| \(k(\sqrt{-3})\) | \(F\) | \(1,0,0\) | \(1/2\) |
| \(k(\sqrt{-4-\sqrt5})\) | \(k\) | \(1/4,1/2,1/4\) | \(7/8\) |

For \(i\), the quadratic extension over \(k\) ramifies at 2, giving independence from the congruence and the same coin at both primes of \(k\). For \(\sqrt{-3}\) both primes are inert because \(p\equiv2\bmod3\). In the last row the conjugate radicands \(-4\mp\sqrt5\) are both negative and their product is 11. Each has odd valuation at just its own prime above 11. The square classes are independent over \(k\), and each of their three nontrivial products ramifies somewhere above 11 as a quadratic extension. Thus the normal closure is biquadratic over \(k\) with the displayed intersection, and the two signs are independent, interchanged on changing the initial prime of \(k\). This calculation omits ramified primes only in the limit. In particular 11 is ramified in this last base and scores as an error there. All three noncyclotomic realizations follow from 1.4, without assuming that visibility follows from realization.

### 1.10. The uniform bound and its analytic premise

**PROVED-FULL [implication | unchecked | class] `exec: false`.** Grant Tier-1 ERH for number fields in `trusted_imports/openai_math_0a7d702b/ComparatorChallenges/ExtendedRiemannHypothesis.lean:98–112`, SHA-256 `871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d` as in `trusted_imports/MANIFEST.json:161–164`. This is the critical-strip condition on every holomorphic-off-1 continuation of the Dedekind series. The file's theorem ends in `sorry`. We take just that assumption. For \(F=\mathbb Q,D\), uniformly over nonspecial \(E/F\) outside \(P_5=KF\) and every allowed table,
\[
        |\mathrm{accuracy}-1/2|
              \ll \frac{(W_F+\log X)\log X}{\sqrt X}.             \tag{10}
\]
In particular if \(\min(1+h(j),W_F)\le X^{1/2-\epsilon}\) with any fixed \(0<\epsilon<1/2\), (4) gives \(o(1)\). More generally this holds with constants depending on a fixed \(F\) of degree at most four. There is no arbitrary-base assertion.

Here is the effective input with a derivation to make explicit the uniformity and which zeta function is required. For a finite Galois \(T/\mathbb Q\) of group \(\Gamma\), degree \(n\le n_0\), absolute discriminant \(\Delta_T\), and any conjugacy class \(\mathcal A\),
\[
 \pi_{\mathcal A}(x)=\frac{|\mathcal A|}{|\Gamma|}\mathrm{Li}(x)
       +O_{n_0}\!\left(\sqrt x\,[\log(2\Delta_T)+n\log x]\right),\quad x\ge3, \tag{11}
\]
counting only unramified rational primes, assuming ERH for \(\zeta_T\). This is the bounded-degree form of Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem* (1977), Thm 1.1. The following proof of this form uses the classical **abelian** Hecke theorem and class field theory as external inputs. Precisely, for cyclic \(T/T_1\), the Artin factors are primitive finite-order Hecke \(L\)-functions, including \(\zeta_{T_1}\), with product \(\zeta_T\). With the usual real and complex gamma factors and conductor \(A_\chi=|\Delta_{T_1}|N\mathfrak f_\chi\), their completions after multiplication by \([s(s-1)]^{[\chi=1]}\) are entire of order one with functional equation relating \(s\) to \(1-s\) for the conjugate character. The \(A_\chi\) multiply to \(\Delta_T\) by conductor–discriminant. These ordinary theorems and nonvanishing of Dedekind zeta on \(\Re s=1\) are the analytic imports for the derivation. No general Artin holomorphy or ERH for a nonabelian \(L\)-function is used.

Take \(u\in\mathcal A,\ H_1=\langle u\rangle,\ T_1=T^{H_1}\). The nontrivial zeros of every factor are on the half line \(\Re s=1/2\) by the product and absence of poles in the strip. For clarity, with \(B(t)=\log(2\Delta_T)+n\log(3+|t|)\), the number of zeros with \(|\Im\rho-t|\le1\) is \(O(B(t))\). Indeed take the real logarithmic derivative of the entire completion at \(2+it\). In the Hadamard product the real constant after grouping reciprocal terms vanishes by the functional equation on the central line (take a nonzero point). The zero terms are positive Poisson kernels, and the Euler series, gamma derivatives and conductor bound the sum by \(O(B(t))\). Subtract the logarithmic derivative at \(2+it\) from that at \(\sigma+it\), \(1/4\le\sigma\le2\). Zeros farther than one in ordinate contribute \(O(B(t))\) by summing the inverse-square tails. Thus on \(\sigma=1/4\), \(L'/L=O(B(t))\). On horizontal edges at heights chosen in each successive unit interval away from zeros by \(\gg1/B(t)\), the bound is \(O(B(t)^2)\). These estimates also account for the removed pole terms on those contours.

For \(h=x^{-1/2}\), integrate \(-L'/L\) initially on \(\Re s=2\) with kernel
\[
          x^s\,\frac{(1+h)^{s+1}-1}{h\,s(s+1)} .
\]
By Perron this averages the von Mangoldt sum up to \(x(1+v)\) over \(0\le v\le h\). Removing the average costs \(O(n\sqrt x\log x)\) since each rational prime power supports coefficients of absolute sum at most \(n\log p\). Shift to \(1/4\), with horizontal limits justified by the squared decay. The factor after \(x^s\) is bounded by \(O(\min((1+|t|)^{-1},h^{-1}(1+|t|)^{-2}))\). Summing the zero residues by unit intervals up to \(1/h\) and then the tail gives \(O(\sqrt x\,B(x)\log x)\), and the new vertical integral is \(O(x^{1/4}B(x)\log x)\). Only the trivial character contributes \(x(1+h/2)\) at 1. This proves the unsmoothed weighted estimate with main term \([\chi=1]x\) to the first error.

Orthogonality on \(H_1\) selects \(u\). Prime powers and prime ideals of absolute degree greater than one cost \(O_{n_0}(\sqrt x\log x)\). Dropping rational primes ramified in \(T\) costs \(O_{n_0}(\log(2\Delta_T)\log x)\) even counting powers. For each remaining rational prime of class \(\mathcal A\), the number of degree-one primes of \(T_1\) giving \(u\) is \(|C_\Gamma(u)|/|H_1|\), by counting the cosets with conjugate equal to \(u\). Dividing by that number and partial summation give (11). This proof explains why a discriminant factor inside a square or an unbounded family of characters is unnecessary.

Apply (11) to \(T=N\widetilde K\). The degree is bounded absolutely here: at most \(120\cdot8\cdot 4!\cdot11520^4\) for \(d\le4\) by adjoining all conjugates over \(B\). Ramified rational primes are supported on those of \(L,\mathbb Q(\mu_{15}),\widetilde K\) since unramified local extensions compose. Their total log support is \(O(1+\log|\mathrm{disc}L|)=O(W_F)\) by (5). The local different bound with the absolute degree bound therefore gives \(\log(2\Delta_T)\ll W_F\). This step prices the **full normal closure** despite possible nonnormality over \(\mathbb Q\).

The denominator of the accuracy is asymptotic to \((\mathrm{Li}(2X)-\mathrm{Li}(X))/20\), since \(48/(120\cdot8)=1/20\) in the fixed target-cyclotomic product. On the unramified product outside (1) the class function of correct prediction minus \(1/2\), restricted to the eligible set and zero elsewhere, has mean zero by the 12-to-12 pairing, regardless of the table. Sum (11) over a bounded number of classes. The missing ramified primes, counted as errors, affect the numerator by \(O(W_F/\log X)\). This proves (10), including the absolute value and the full interval convention. The same method gives the upper envelope (9) plus the error in (10) on the locus by treating all nonempty inputs as successes and pairing the empty ones in the solvable product. A fixed table reaches the envelope in the limit. A moving realization may still lose ramified primes.

### 1.11. R3, arbitrary finite labels

**PROVED-FULL [theorem | unchecked | class] `exec: false`.** Let \(S\ne\varnothing\) be finite as specified, \(P=\prod_{p\in S}p\). Assign each prime one of two bits. In each \(\mathbb F_p^\times\) fifth powers have index five. Choose \(A\bmod p\) a unit making \(3A\) a fifth power exactly for the first bit. CRT gives \(0<A<P,\ (A,P)=1\). With \(z=A/P^5\), set
\[
 C_z:\ x^3+y^3+w^3=3zxyw,\qquad
             j=\frac{27z^3(z^3+8)^3}{(z^3-1)^3}<0 .
\]
For verification take \(U=w,V=x-y,W=x+y+zw\). In the chart \(W=1\), \(V^2=aU^3-3z^2U^2+2zU-1/3\), \(a=4(z^3-1)/3\). Scaling to \((aU,aV)\) gives \(c_4=16z(z^3+8)\), \(\Delta=64a^3\) and the stated \(j\). The nine points with one coordinate zero are flexes (substitute the tangent at \((1:-1:0)\), then permute and multiply by cube roots preserving the product). With that rational flex as origin they give all of \(E[3]\) over \(\mathbb Q(\mu_3)\). Determinant forces **\(M=\mathbb Q(\mu_3)\)** even after quotient by signs.

At \(p\mid P\), \(v_p(j)=-15\) and the Tate parameter satisfies
\[
              q/p^{15}\equiv (P/p)^{15}/(3A)^3\bmod p.
\]
It is a cube after removing \(p^{15}\). Its fifth-power test is exactly that for \(3A\), unchanged in the unramified quadratic extension since \(2\) is prime to five. The roots of unity \(\mu_{15}\) have residue degree two. Unit roots here give unramified extensions by Hensel, of additional degree one or five by Kummer theory. Thus \(L/\mathbb Q\) is unramified and
\[
                  f_p(L/\mathbb Q)=
                   \begin{cases}2&3A\in\mathbb F_p^{\times5},\\
                                10&\text{otherwise}.\end{cases}
\]
Over \(\mathbb Q\) the input is a single class and its order is this residue degree. A single order table reads all the bits, ignoring \(e\).

The unreduced pair is \(27A^3(A^3+8P^{15})^3,\ P^{15}(A^3-P^{15})^3\). Hence \(h(j)\le60\log P+\log(27\cdot9^3)\). The poles at \(S\) contribute \(\log P\). Outside \(S\) and 15 the possible poles divide \(P^{15}-A^3\). For order \(m\) in that difference the numerator is a unit (the other factor becomes \(9P^{15}\)), pole order \(3m\), and signed index \(5/\gcd(5,m)\). Thus the weight is at most \(m\log p/5\), **including \(5\mid m\)**. Charge 3 and 5 in full. This gives
\[
 P_L(j)\le\log P+\tfrac15\log(P^{15}-A^3)+\log15<4\log P+\log15 .
\]
For instance the first bit at 11 and the other at 41 can be implemented by \(3A\equiv1\bmod11,\ 3A\equiv2\bmod41\) since \(2^8\equiv10\bmod41\). This is a nonconstant order table even on two genuine eligible primes. A whole eligible interval costs \(O(X)\) in both prices by the elementary prime log-sum bound, and the empty interval needs no encoding. Nothing in the construction requires icosahedral labels or implies optimality.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **CONDITIONAL [implication | unchecked | class] `exec: false`.** For changing fields of observation in (10) the missing analytic premise without the licensed import is the square-root prime-class estimate (11) for the indicated bounded-degree composita. ERH as specified suffices by 1.10. Ordinary fixed-field limits require only ordinary Chebotarev. All statements here are mathematical arguments using the named standard theorems. In particular Tate uniformization, the abelian analytic theory, Hilbert reciprocity and the Hasse principle for conics are external mathematical inputs, without a claim of staged formal proof. The modular descent itself was derived in 1.3–1.4.
* **OPEN [implication | unchecked | class] `exec: false`.** For a fixed positive excess off the locus, (10) forces \(W_F\gg\sqrt X/\log X\) and then \(1+h(j)\gg_F\sqrt X/\log X\). R3 gives arbitrary data at \(O(X)\) over \(\mathbb Q\). There is no conclusion about the intervening exponents. A cheaper construction for the true sequence or a stronger uniform cancellation argument in this family is needed to narrow that gap. Optimizing worst-case arbitrary data is a separate question.
* **OPEN [theorem | unchecked | instance] `exec: false`.** The endpoints in (7) and (8) bracket separate attained minima. Locating either one exactly requires excluding every cheaper realizing \(j\) for that objective or finding one at a proved lower bound. For support cost alone Northcott does not give such an exclusion. No proof of a common minimizer is offered.
* **Boundary of the inference.** No signed-window lower bound is derived. To obtain one from these signs still requires a relation to the actual weighted terms (including their magnitudes, other prime powers and products) and control of cancellation at the required heights. A sign classifier has neither premise.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class] `exec: false`.** The useful next discriminator for erasing \(e\) may be reducibility at three. The isolated-transvection proof in 1.8a works whenever the conjugate projective 3-images are full and each has a place of order-three inertia invisible in all other coordinates. With rational 3-torsion the center can behave differently. One test is to decide whether the realized level-five family has a member over \(D\) with a linear level-three vector fixed after the twist matching \(\rho\). This would put \(\widetilde K D\) in its signed field, since a simultaneous negative sign could no longer fix that vector. Existence is open here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

* **BARRIER [counterexample | unchecked | finite_test] `exec: true`.** A discarded triple of trace polynomials had rows \((144,-10,-226,-22,22),(102,13,-123,-9,11),(116,-120,-148,4,12)\). At \(p=11,\ \zeta=3\) with the cyclic numbering in the replay (Vandermonde \(-7048\)), the combined polynomial reduces to \((9,5,9,9,9)\). The replay gives \(z_3=0,\ z_1\ne0\), a cusp in the reduction. This fails the desired good-specialization check. A pole by itself decides neither ramification in the signed field nor global nonexistence.
* **REFUTED [counterexample | unchecked | class] `exec: false`.** Realization alone does not imply nonempty degree-one information on the prescribed congruence class for every quartic. The realized \(k(\sqrt{-3})\) has empty input throughout the unramified eligible set. This refutes only the wider sufficiency inference. The three preregistered numerical predictions all survive.
* **BARRIER [counterexample | unchecked | instance] `exec: true`.** Separate signs would identify the normalized 3-traces 1 and 2 that actually occur at 41 with the same 5-class, losing information in the specified multiset. Even with simultaneous signs the full normal closure for \(E_0\) misses the binary sign by 1.8a. At a different boundary, taking the wrong direction for (3) would require a homomorphic image acting in reverse order on a free orbit of a noncommutative group.
* The simple integral-basis shortcut in averaging is unjustified. Successive minima supply independent integers which can span a proper sublattice. Subtracting multiples of 451 after CRT, instead of prescribing residues in that sublattice, is what preserves the local constraints. A naive Fourier column without the sign on \(z_1\) also fails the rank-one identity.

## 5. DO-NOT-REDO & KILL CRITERIA

* If the compositum is enlarged by conjugates, test the simple quotient on the solvable base first. If \(P_5\ne KF\) and \(d\le4\), discard any fixed positive-excess claim or low-cost moving claim under the assumptions of (10). If the base has larger degree, recheck disjointness and solvability before using this test.
* If the field lacks \(k\) or has a real place in degrees at most four, stop the projective search. If \(j\) fails (6) at even one place, reject that cyclotomic candidate. A nonreal \(j\) alone does not certify realization.
* If a proposed improvement after erasing \(e\) has an isolated order-three inertia place for each conjugate and full projective 3-images, apply the argument of 1.8a before any search for a better table. If the eligible multiset is empty, (9) applies even when the projective field is correct.
* If a cost proof counts only the chosen interpolation primes, recompute the other poles in 1.11. If a proposed inference to a signed window uses classification accuracy alone, stop at the missing premises in bucket 2.

**Nonvacuity, exclusion and boundaries.** The concrete \(B_{j_0}\) is a satisfier with opposite true signs at 11 and 41. The second realizable \(A_5\)-field in 1.4 is an excluded receiver for these signs even over \(D\), and \(B_1/\mathbb Q\) tests the rational height-zero boundary. The empty quartic and its tagged degree-two recovery test the observation boundary. The witness's two different positive 881-valuations and the \(5\mid m\) pole calculation test the local divisibility boundaries.

**What survives deletion of inherited arrows.** Keeping just the stipulated field/lift data, the local price inequalities and the CRT encoder use no true labels. The encoder works for arbitrary bits. The degree-four intersection and descent mechanisms require the stated group, lift and real-place hypotheses, with the particular quintic needed for the 881 obstruction, explicit curve, cost and two-prime certificates. Balance off the locus, the transfer obstruction and the erasure result use the genuine joint Frobenius law. No corresponding balance statement holds for arbitrary prescribed signs. The independent implications between the two questions are (i) a cheap persistent prediction advantage forces the projective field and hence field of definition and local price, under (10), and (ii) a realizing elliptic field plus visibility and the supplied \(e\) gives a fixed exact sign table, witnessed at the prices in (8). Removing the supplied bit destroys (ii) on this very witness. Neither direction requires a previously proposed analytic bridge or yields signed-window attainment.

The report digest below covers the UTF-8 bytes strictly before the opening YAML fence, including the preceding blank line. The verifier digest covers the embedded Python source including its terminal newline. The whole-file digest is external to its own contents.

```yaml
completion_record:
  proved: "[equivalence | unchecked | class] For each fixed nonspecial E over D, positive limiting excess is possible exactly for P5=KD. In degrees at most four realization is equivalent to containing sqrt(5) with no real place. [theorem | unchecked | instance] One explicit curve has h<108, W<28.16, and loses all excess upon erasing e. Both infima are attained separately. [implication | unchecked | class] ERH gives (10) uniformly off the locus for a fixed such base. [theorem | unchecked | class] R3 encodes every finite assignment."
  open_assumptions: "Stipulated G and P, named standard external theorems, Tier-1 ERH for (10). Exact minima, the intermediate moving-cost exponents and any implication to signed-window attainment remain open here."
  hunches: "Test whether a realization with the prescribed linear lift can simultaneously have a fixed nonzero 3-vector, changing the central-sign erasure result."
  refuted: "Projective realization alone need not give degree-one visibility over other quartics. Recovering K need not expose the binary sign. These are scoped negative controls, not withdrawals of an inherited claim."
  do_not_redo: "If the projective quotient is absent in degrees at most four, use (1) before considering tables. If a candidate fails (6), reject it. Do not collapse simultaneous signs or omit the second pole divisor."
  gate_c_delta: "0/6 (no Gate claim)"
  research_leverage: "HIGH — An explicit small elliptic receiver separates genuine orientation, central sign and degree-one visibility, with a distinct realizable field as a null control."
  audit_needed: "Independent review of the modular normalization, inverse action, trace-quadric certificate, local different at 3, common-sign kernel, effective estimate and quartic disjointness."
  next_attack: "Decide whether there is a D-realization with the prescribed linear lift and a D-rational point of order three."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_ns2_elliptic_sign_price.md dc19e2e95e4f74cbf787481b936ea03bf8aee30eb8f3b0fdfa98126e0fae47f4 (prefix before YAML fence)"
    verifier: "attacks/wave-23/astra63_w23_ns2_elliptic_sign_price.md a362dfed78a77c62ddd203c7204e7d9c65ce3263657555d6bde6be46f3f0f5f2 (embedded Python source)"
    inbox: "none"
```
