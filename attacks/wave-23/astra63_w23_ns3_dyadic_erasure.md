# NS3 — Dyadic erasure of the binary sign

**Scope.** Base `7c9e504ebb4ec04afe53297cc9d7cb21c9568f3c`. Paper proof, `exec: false`. The only case-specific inputs are the stipulated G/P excerpts FIELD:35–36,38,47–49. No NS2 result is used.

**Limit.** One fixed nonempty finite family. Prime densities below are ordinary natural densities among rational primes. No uniformity in a varying family or estimate in signed windows is asserted.

## 1. LOAD-BEARING PROVED

**PROVED-FULL** · [theorem | unchecked | class] · Author proof pending independent audit.

Work in a common algebraic closure of \(\mathbf Q\), with \(G_X=\operatorname{Gal}(\overline{\mathbf Q}/X)\). Write \(D=\mathbf Q(\zeta_5)\), \(k=\mathbf Q(\sqrt5)\). Let \(K\) be the splitting field of \(x^5-x^4-11x^3+x^2+12x-4\) from FIELD:35. Take the stipulated lift \(\rho\) unramified over \(K\), with field \(\widetilde K\), and write \(z=-I_2\). For every fixed nonempty finite family \(E_i/F_i\) with
\[
 [F_i:\mathbf Q]\le 4,\qquad F_i(\mathbf P E_i[5])=KF_i,
\]
let \(L_i\) be the fixed field in \(F_i(E_i[15])\) of the scalar signs in the image, and \(N\) the compositum of the rational normal closures of all \(L_i\). The sign must be the **same** modulo 3 and 5. Then
\[
 \boxed{N\cap\widetilde K=K.}
 \qquad
 \boxed{E/D,\quad E[5]\simeq\rho|_{G_D}\quad\Longrightarrow\quad E(D)[3]=0.}
\]
Curves satisfying the second hypothesis exist. In fact there are infinitely many distinct \(j\)-invariants. For every rational Frobenius class in \(N\) over the identity of \(\operatorname{Gal}(K/\mathbf Q)\), both signs occur with relative density \(1/2\). The full binary class is determined exactly on the classes lying over projective involutions.

The key is to put every conjugate curve over one base and twist each so that its 5-action is the prescribed lift. At 2, good reduction over the resulting 5-division field forces Frobenius to be multiplication by \(-4\) on every reduction. This supplies the joint negative sign at 3. Perfectness then lets us pair it with \(z\) at 5 without changing any observed field.

### 1.1 The base fields and the binary image

By FIELD:35,47–49, the projective image is \(A=A_5=\mathrm{PSL}_2(\mathbf F_5)\), \(K\) is totally real, and the lift takes values in \(\Gamma=\mathrm{SL}_2(\mathbf F_5)\). It fills \(\Gamma\). Indeed the only nonidentity involution in \(\Gamma\) is \(z\), by diagonalization and determinant one. Every lift of a projective involution therefore squares to \(z\). A subgroup surjecting onto \(A\) contains the kernel \(\{1,z\}\) and is all of \(\Gamma\). This applies also to the commutator subgroup since \(A\) is nonabelian simple, hence perfect. Thus \(\Gamma\) is perfect.

The image of \(G_{F_i}\) in \(A\) has index at most four. A proper subgroup of such index would give a faithful coset action of the simple group of order 60 on at most four letters. Consequently \(\operatorname{Gal}(KF_i/F_i)=A\) by restriction. The projective 5-image is isomorphic to this group by the field hypothesis. The determinant modulo squares on \(\mathrm{PGL}_2(\mathbf F_5)\) kills that perfect image, so the image is the entire order-60 kernel \(\mathrm{PSL}_2(\mathbf F_5)\).

By the Weil pairing the linear determinant is the mod-5 cyclotomic character. Over \(\mathbf Q\) its square-class character cuts out the unique quadratic subfield \(k\) of \(D\) (the element \(\zeta_5+\zeta_5^{-1}\) satisfies \(t^2+t-1=0\)). Triviality on \(G_{F_i}\) gives \(k\subseteq F_i\). Moreover a real place would give a complex conjugation fixing \(K\), hence acting by a scalar on \(E_i[5]\). Its square is one, forcing determinant \(+1\), contrary to the cyclotomic value \(-1\). Thus each \(F_i\) is totally imaginary of degree four and quadratic over \(k\).

Put \(B=D\prod_i F_i^{\rm nor}\) and \(M=B\widetilde K\), with normal closures over \(\mathbf Q\). Each conjugate of each \(F_i\), and \(D\) itself, is quadratic over \(k\). Restriction embeds \(\operatorname{Gal}(B/k)\) in a product of groups of order two. Thus \(B/\mathbf Q\) is Galois and solvable. Its intersection with \(\widetilde K\) is trivial over \(\mathbf Q\), since the common Galois group is both solvable and perfect. In particular
\[
 \operatorname{Gal}(M/B)=\Gamma,\qquad \operatorname{Gal}(BK/B)=A .
\]
The same conclusions and the local calculation below apply to \(B=D\) alone.

### 1.2 Completions at 2

Fix one prolongation of 2 throughout. The order of 2 modulo 5 is four, so \(D_2/\mathbf Q_2\) is unramified quartic, with \(k_2\) unramified quadratic. For \(v\mid2\) in \(B\), the residue group of \(B_v/k_2\) is cyclic and a quotient of a subgroup of the elementary abelian group above. Its order divides two and \(D_2\subset B_v\) forces equality. Thus \(f(B_v/\mathbf Q_2)=4\), with ramification index a power of two. In particular, even if some quadratic factors ramify, the residue field cannot grow beyond that of \(D_2\).

By FIELD:38 the decomposition and inertia groups in \(K\) are \(S_3,C_3\). Restriction of decomposition groups is onto in a Galois tower. A lift of a transposition squares to \(z\), so the binary decomposition group has order 12. Its inertia maps isomorphically to \(C_3\) by FIELD:48 and multiplicativity of ramification indices. The order-four lift acts by inversion on this inertia, giving \(C_3\rtimes C_4=\mathrm{Dic}_3\) with residue degree four.

Consequently the completion \(\widetilde K_x\) contains the same unique unramified quartic \(U=D_2\) and is totally ramified cubic over \(U\). Since \([B_v:U]\) is a power of two, \(M_u=B_v\widetilde K_x\) has degree three over \(B_v\). Its absolute ramification index is divisible by three, whereas that of \(B_v\) is prime to three. Hence
\[
 M_u/B_v\ \text{is totally ramified cyclic cubic},\qquad
 \kappa(u)=\kappa(v)=\mathbf F_{16}.
\]
In particular inertia over \(B_v\) still has projective image of order three, since the central kernel has order two.

### 1.3 All conjugates and the simultaneous sign

The subgroup defining \(L_i\) is normal over \(F_i\) and fixes the projective lines at 5. It also fixes \(\mu_{15}\) by its determinant. Thus \(N\) contains \(K\) (nonemptiness), all \(F_i^{\rm nor}\) and \(D\). Index the conjugates by \(j=(i,\sigma)\) with \(\sigma\) ranging over the embeddings of \(F_i\) into the algebraic closure. Write \(C_j=E_i^\sigma\) and \(L'_j=\sigma(L_i)\), extending \(\sigma\) arbitrarily. The latter field is independent of the extension by normality over \(F_i\). Then
\[
 N=\prod_j B L'_j,\qquad B(\mathbf P C_j[5])=BK .
\]
Here normality of \(K/\mathbf Q\) handles every conjugate. The subgroup of \(G_B\) defining \(B L'_j\) is exactly the restriction of the simultaneous-sign condition, by intersection of fixing subgroups.

The two projective actions of \(G_B\) from \(C_j[5]\) and \(\rho\) have kernel \(G_{BK}\) and image \(\mathrm{PSL}_2(\mathbf F_5)\). Their relative automorphism is induced by \(\mathrm{PGL}_2(\mathbf F_5)\), including the possible outer automorphism. For each letter the three double transpositions fixing it form a Klein group with the identity. These are all the Sylow 2-subgroups, by conjugacy. The action by conjugation on these groups is faithful. An automorphism permuting them trivially therefore fixes every element, by equivariance of this action. This bounds \(|\operatorname{Aut}(A_5)|\) by 120. Conjugation by \(\mathrm{PGL}_2(\mathbf F_5)\) already gives 120 automorphisms. Indeed \(\mathrm{PSL}_2(\mathbf F_5)\) acts doubly transitively on the projective line (use translations and \(x\mapsto-1/x\)). A centralizing permutation must fix each point since that point is the unique fixed point of its stabilizer.

Lift the conjugating element to a linear change of basis separately for each \(j\). Both determinants on \(G_B\) are one since \(\mu_5\subset B\). The remaining scalar ratio is therefore a continuous character \(\eta_j:G_B\to\{\pm1\}\), by the homomorphism law. Twist \(C_j/B\) via \([-1]\) by \(\eta_j\) to obtain \(A_j/B\). In the chosen bases
\[
 A_j[5]=\rho|_{G_B},\qquad A_j[3]\simeq C_j[3]\otimes\eta_j .
\]
These identities describe actions. The twisting isomorphism multiplies both actions by the same sign, including at the exceptional invariants \(0,1728\). Consequently \(B L'_j\) is unchanged. No compatibility of the choices over \(\mathbf Q\) is required.

### 1.4 Good reduction and one common Frobenius

Consider **any** elliptic curve \(C/B\) with \(C[5]\simeq\rho|_{G_B}\), including the \(A_j\). Its projective inertia at \(v\) has order three by §1.2. If \(v(j(C))<0\), Tate uniformization over the finite extension \(B_v/\mathbf Q_2\) makes \(C\) a quadratic twist of a Tate curve. The latter has an exact sequence
\[
 0\longrightarrow\mu_5\longrightarrow E_q[5]\longrightarrow\mathbf Z/5\longrightarrow0
\]
from \(\overline{B_v}^{\,*}/q^{\mathbf Z}\). On inertia both diagonal characters are trivial, so the projective image lies in a unipotent group of order five. Twisting leaves this image unchanged, a contradiction.

The potential good reduction criterion for elliptic curves over local fields (\(j\) integral) now gives good reduction after some finite extension, also in residue characteristic two. Thus inertia has finite image on \(T_5 C\), since an open subgroup acts trivially by good reduction and \(5\ne2\). Over \(M_u\) all 5-torsion is rational. Its inertia image on \(T_5 C\) lies in \(1+5M_2(\mathbf Z_5)\), which is torsion-free. Indeed if \(X=I+5^rY\) with \(r\ge1\) and \(Y\not\equiv0\bmod5\), the minimum entry valuation of \(X^m-I\) is \(r\) for \(m\) prime to 5, and taking fifth powers increases it by exactly one by binomial expansion. The finite image is therefore trivial. Néron–Ogg–Shafarevich over \(M_u\), with auxiliary prime 5, gives good reduction there.

For good reduction, prime-to-2 torsion specializes isomorphically on geometric points, equivariantly for the residue action, by finite étaleness. Hence \(\bar C(\mathbf F_{16})\) contains all 25 points of \(\bar C[5]\). Hasse gives \(9\le\#\bar C(\mathbf F_{16})\le25\), so equality holds at 25 and the trace is \(17-25=-8\). The 16-power Frobenius endomorphism \(\pi\) satisfies its elliptic curve characteristic polynomial
\[
 \pi^2+[8]\pi+[16]=0,\qquad (\pi+[4])^2=0 .
\]
A nonzero elliptic curve endomorphism is an isogeny and cannot have square zero. Thus \(\pi=[-4]\).

Take one lift \(\phi\in G_M\) of arithmetic Frobenius at the fixed \(u\) (in its decomposition subgroup). For **all** \(A_j\) this element acts by \(+I\) on 5-torsion and \(-I\) on 3-torsion. Even the characteristic polynomial alone gives \(\phi^3=-I\) on every 3-module, since it reduces to \((X+1)^2\), a divisor of \(X^3+1\) modulo 3. The single place, common residue field and good reduction for every twist justify using the very same \(\phi\).

For the separate question take \(B=D\), \(M=D\widetilde K\), \(C=E\) with the specified **linear** isomorphism. No twist is needed. The above \(\phi\in G_D\) fixes no nonzero vector in \(E[3]\), proving \(E(D)[3]=0\). Equivalently a rational point of order three would specialize injectively into a group of order 25.

### 1.5 The global involution and descent to the intersection

Let \(T=B(A_j[3]:\text{all }j)\), \(H=\operatorname{Gal}(T/B)\). This group embeds in a product of copies of \(\mathrm{GL}_2(\mathbf F_3)\), each solvable since its scalar quotient acts faithfully on four projective points and \(S_4\) is solvable. The element \(s=\phi|_T\) is the central involution \((-I)_j\) in this joint image. No independence between the 3-modules was assumed.

Since \(M/B,T/B\) are Galois and have perfect and solvable groups respectively, \(M\cap T=B\) by the common quotient argument. Therefore
\[
 \operatorname{Gal}(MT/B)=\Gamma\times H .
\]
The local element provided \((1,s)\). The product decomposition supplies \((z,1)\) globally, even though \(z\) is absent from the relative dyadic group of order three. In particular \((z,s)\) exists.

Every \(B L'_j\) lies in \(MT\) by §1.3. Write \(h_j\) for the projection of \(h\in H\) to the action on \(A_j[3]\). An element \((g,h)\) fixes all the fields exactly when each pair \((g,h_j)\) is \((I,I)\) or \((-I,-I)\) on the two modules. The common first component forces a single choice across the whole family. Faithfulness on the combined 3-torsion now gives
\[
 \operatorname{Gal}(MT/N)=\langle(z,s)\rangle,\qquad
 N\cap M=M^{\langle z\rangle}=BK,\qquad NM=MT .
\]
The middle equality follows by restricting the fixing group to \(M\). The last follows because \(\langle(z,s)\rangle\) intersects \(\{1\}\times H\) trivially. Since \(K\subset N\) and \(z\) acts on \(\widetilde K\) with fixed field \(K\), this proves \(N\cap\widetilde K=K\). The descent used all rational conjugates before taking the common kernel. It requires no rational descent of any individual twist.

### 1.6 Exactly what a rational class reveals

Put \(J=\operatorname{Gal}(N/\mathbf Q)\). The two rational Galois fields and the intersection just proved give, by restriction and the degree formula,
\[
 \operatorname{Gal}(N\widetilde K/\mathbf Q)=J\times_A\Gamma .
\]
Fix a conjugacy class \(\mathcal C\subset J\) with image \(\overline{\mathcal C}\subset A\) of element order \(r\). Every \(h\in\mathcal C\) has precisely two compatible elements \(g,zg\) in \(\Gamma\).

* For \(r=1,3,5\) their orders are \(r,2r\) in some order, since \((zg)^r=zg^r\) and \(g^r\in\{1,z\}\). Each choice of order gives exactly one binary class over \(\overline{\mathcal C}\), by lifting a conjugator in \(A\) and using uniqueness of the lift of that order.
* For \(r=2\) the two lifts square to \(z\), with distinct eigenvalues \(2,-2\) in \(\mathbf F_5\). In an eigenbasis the determinant-one map swapping the two lines with one minus sign conjugates \(g\) to \(-g\). There is just one binary class above this projective class.

By Chebotarev for the fixed finite Galois compositum, a conjugacy-stable set has prime density its fraction of the group, omitting ramified primes. Above \(\mathcal C\) there are \(2|\mathcal C|\) elements. For odd \(r\) each of the two binary classes accounts for \(|\mathcal C|\) of them, hence density \(|\mathcal C|/(2|J|)\) each. For \(r=2\) the one class accounts for all of them. This counting does not require any assertion about splitting into conjugacy classes inside the fiber product.

For \(p\) split in \(K\), the central element \(\rho(\operatorname{Frob}_p)\) is precisely \(\varepsilon(p)I\). Indeed every prime of \(K_6=K^{D_5}\) (FIELD:36) over \(p\) has degree one, so its Frobenius in \(\widetilde K/K_6\) is this same central element. In the quartic quotient of FIELD:48 the element \(z\) survives because the kernel has order five. A faithful quartic character sends it to \(-1\), agreeing with FIELD:49 for either inverse choice of character.

Both signs thus occur with equal density **within every split-compatible rational \(N\)-class**, even the identity. Each sign has absolute density \(1/120\). Any fixed sign prediction from that class is correct with relative density exactly \(1/2\) on split primes.

More generally a function of the binary class can be recovered everywhere up to density zero from the \(N\)-class precisely when it is invariant under \(g\mapsto zg\), equivalently when it factors through the projective class. For predicting the entire binary class, optimal density of success is \(1/4+(3/4)/2=5/8\), since the 15 involutions account for \(15/60\) of \(A\) and one can always choose either compatible class on each remaining fiber.

### 1.7 Nonvacuity by descent of full level five

Here is an existence proof over \(D\) using only the given lift and general modular curve theory. Give \(V=\rho|_{G_D}\) a pairing into \(\mu_5\) by choosing \(\zeta_5\) and using the determinant form. This is Galois equivariant. We show that the curve parametrizing symplectic isomorphisms \(V\simeq E[5]\) has infinitely many noncuspidal \(D\)-points.

First use the constant symplectic module \(\mathbf F_5^2\). We use the full-level modular curve theorem in characteristic zero with a chosen primitive fifth root in the base. Ordered bases with prescribed Weil pairing give the fine open curve \(Y(5)\) (level \(5\ge3\)), with smooth projective compactification \(X(5)\). Over \(\mathbf C\) this is the connected modular curve for the principal congruence subgroup. Its map to the \(j\)-line has degree 60, the index in the projective modular group, since elementary matrices give surjectivity modulo 5. Ramification indices at \(1728,0,\infty\) are \(2,3,5\), with no other branch points. Indeed the elliptic stabilizers of orders two and three inject modulo 5 (traces \(0,\pm1\) differ from \(\pm2\) modulo 5), and translation by one has order five modulo 5. Riemann–Hurwitz gives
\[
 2g-2=60\bigl(-2+1/2+2/3+4/5\bigr)=-2 .
\]
The Tate curve of parameter \(t^5\) over \(D((t))\) has a basis represented by \(\zeta_5,t\), adjustable to the chosen pairing. Properness specializes this point to a \(D\)-rational cusp since \(j\) has a pole. Hence \(X(5)\simeq\mathbf P^1_D\).

Changing a basis \(\alpha\) by \(\alpha\circ a^{-1}\) defines an action of \(\Gamma\) over \(D\), factoring faithfully through
\[
 \lambda:A\hookrightarrow\mathrm{PGL}_2(D).
\]
Indeed the sign change is realized by \([-1]\) on the elliptic curve, and the generic elliptic curve has no other automorphisms fixing its origin. In a chosen geometric basis of \(V\), the descent action for the twisted compactification \(X_V\) is ordinary Galois action followed by this basis change for \(a=\rho(\sigma)\). Its cocycle is \(\lambda\bar\rho\), where \(\bar\rho\) denotes projectivization. Although this cocycle is projective, a fixed noncuspidal isomorphism class descends with the **linear** level. Indeed for each \(\sigma\) there is an isomorphism \(f_\sigma:{}^\sigma E\to E\) satisfying
\[
 f_\sigma\circ{}^\sigma\alpha=\alpha\circ\rho(\sigma).
\]
It is unique because a full level-five basis has trivial stabilizer in \(\operatorname{Aut}(E)\). Uniqueness gives the cocycle law, and Galois descent gives the required curve and module isomorphism over \(D\).

To prove that \(X_V\) splits, let \(S\subset A\) be a Klein four group and \(D'=(DK)^S\), of degree 15 over \(D\) by §1.1. The determinant square class of \(\lambda(A)\) is trivial by perfectness, so its elements lift to \(\mathrm{SL}_2(D)\). The preimages of \(S\) in \(\Gamma\) and of \(\lambda(S)\) in \(\mathrm{SL}_2(D)\) are isomorphic **over \(S\)**. In either group pick lifts \(a,b\) of the same two distinct generators. The involution argument gives \(a^2=b^2=(ab)^2=-I\), hence \(ba=-ab\). These relations give at most eight elements and both preimages have eight, so matching the generators gives the isomorphism. Composing with \(\rho|_{G_{D'}}\) lifts the restricted cocycle to \(\mathrm{SL}_2(D)\). This is a genuine Galois cocycle since all the matrices are \(D\)-rational. Matrix Hilbert 90 over \(D'\) trivializes it in \(\mathrm{GL}_2\), so \(X_V\) is split over \(D'\).

Summing a \(D'\)-point over the 15 embeddings over \(D\), with multiplicities, gives a \(D\)-rational divisor of degree 15. Adding seven times a canonical divisor gives degree one. Riemann–Roch in genus zero gives an effective representative over \(D\), hence a \(D\)-point. Thus \(X_V\simeq\mathbf P^1_D\). Removing the finitely many cusps leaves infinitely many \(D\)-points with infinitely many \(j\)-values since the map is finite. Every resulting curve has \(D(\mathbf P E[5])=DK\) and \(D(E[5])=D\widetilde K\). This supplies actual singleton families and arbitrarily large finite families.

### 1.8 Exclusion and boundary tests

* **Local extremum.** The smooth curve \(y^2+y=x^3+x\) over \(\mathbf F_2\) has five points by substitution. Its Frobenius satisfies \(\pi_2^2+2\pi_2+2=0\), so \(\pi_2^4=[-4]\). Over \(\mathbf F_{16}\) it realizes the claimed 5- and 3-actions. This checks attainability independently of the global moduli argument.
* **Real places and empty input.** Section 1.1 excludes degree one, degree three, \(k\) itself and every quartic with a real embedding. With the empty family the compositum would be \(\mathbf Q\), losing even the inclusion of \(K\).
* **Removing the scalar quotient.** For the curves of §1.7 the full 5-division field already contains \(\widetilde K\). Erasure concerns the simultaneous-sign fixed fields.
* **Relaxing the base degree.** Choose one curve of §1.7 and \(0\ne P\in E[3]\), and set \(F=D(P)\). Section 1.4 excludes a singleton orbit and there are eight nonzero vectors, so \(4<[F:\mathbf Q]\le32\). Still \(F(\mathbf P E[5])=FK\), with full projective image since \(F\subset D(E[3])\) and this solvable Galois extension of \(D\) is disjoint over \(D\) from \(D\widetilde K\). Now \(-I\) modulo 3 cannot fix \(P\). The simultaneous-sign subgroup in the 15-image is trivial, so \(L=F(E[15])\supset\widetilde K\). Its rational normal closure recovers the lift. This gives a failure beyond the degree bound without claiming a least failing degree.

## 2. CONDITIONAL / PARTIAL / NUMERIC

None for the stated questions under the stipulated inputs. The Chebotarev conclusion is for a fixed finite extension. A moving family would require separate control of changing extensions and prime sets. A signed-window assertion would require a separate estimate for the specified windows. Neither is used.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed errata, inline only.

| Claim or mechanism | Decisive obstruction | Scope |
| --- | --- | --- |
| Recover the split-prime sign by combining finitely many simultaneous-sign 15-division fields and their rational conjugates. | One common Frobenius supplies the joint 3-sign. The diagonal involution fixes all observations and reverses the binary lift. Both signs have positive equal density above every split-compatible class (§§1.4–1.6). | Fixed nonempty families as stated, even with the entire rational class. |
| Supply a rational 3-point on a realization of the prescribed linear 5-module over \(D\). | Good reduction over \(D\widetilde K\) at 2 forces exactly 25 points on the reduction (§1.4). Realizations exist (§1.7). | The stipulated linear module. An arbitrary projective realization can require twisting before this argument applies. |
| Drop the degree restriction in the intersection theorem. | Adjoining a nonzero 3-point kills the negative scalar and exposes \(\widetilde K\) (§1.8). | A larger base of degree at most 32, still with full projective image. |

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proposed statistic factors through the rational class in \(N\) for any fixed family in scope, then discard it as an exact sign detector by §1.6. Adding finitely many more admissible curves preserves the obstruction.
* If a construction requires a nonzero \(D\)-rational 3-point on the specified linear lift, then stop at the dyadic reduction in §1.4.
* If the base degree, torsion level or quotient changes, then check whether the joint negative scalar still exists and fixes the observations before transferring the obstruction. Section 1.8 gives explicit failures.

Gate C delta is 0/6. Research leverage is HIGH because the obstruction applies to the entire fixed finite family class and all its rational conjugates. The report digest below is the SHA-256 of the entire UTF-8 file, including its final newline, with the 64 digest characters replaced by zeros.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Every fixed nonempty finite family in scope has N intersect K-tilde equal to K. Only projective involutions determine the binary class. On split primes each compatible class gives both signs equally. The prescribed linear module occurs over D and excludes rational 3-torsion."
  open_assumptions: "None beyond the stipulated FIELD inputs and standard theorems with hypotheses given in Bucket 1. No moving-family or signed-window claim."
  hunches: "none"
  refuted: "Fixed-family sign recovery, rational 3-points on the prescribed D-lift and the unrestricted-degree extension of the intersection theorem. Inline entries in Bucket 4."
  do_not_redo: "If observations factor through the same fixed rational class, discard exact sign recovery. If changing the base or quotient, recheck the diagonal involution."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — rules out the entire fixed finite simultaneous-sign family mechanism."
  audit_needed: "Independently check the common dyadic Frobenius, simultaneous kernel descent and the linear level in the genus-zero twist."
  next_attack: "Determine the least base degree admitting full projective image and recovery of the lift, starting from the 3-point orbit in section 1.8."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_ns3_dyadic_erasure.md f5056600a1a21f3fd6737817d028f70156a2491fdbc77951d76925319ea1f87f"
```
