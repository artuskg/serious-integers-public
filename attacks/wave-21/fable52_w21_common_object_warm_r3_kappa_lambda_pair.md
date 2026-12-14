# Wave 21 — Common object, warm round 3: the pair $(\kappa_\ell,\lambda_\ell)$ against the three escape doors

**Seat.** Fable 5.2 Bedrock, permanent conceptual seat, warm round 3 of 3. Continues [warm round 2](fable52_w21_common_object_warm_r2_klein_kummer.md) (Theorem KK, Theorem D, the joint law) and [Phase A](fable52_w21_common_object_phaseA_candidates.md). Pure mathematics only; the obstruction matrix of the independent mathematician was not available to this seat and was not looked for.
**Pin.** Working-tree head when this report was frozen: `286d0cc` (nothing below depends on tracked content other than this seat's two earlier reports and `statements_only/statements_only/`).
**Verifier.** [fable52_w21_common_object_warm_r3_check.py](../checks/fable52_w21_common_object_warm_r3_check.py), standard library only, exact arithmetic, `36/36` checks, `5/5` mutations detected, under one second.
**Status in one line.** No door opens. Door 3 is half open: the pair lifts to a class $\mu_P(R)$ of a marked non-torsion point, with exact local laws, but the lift is a homomorphism with finite image and bounds no height. Door 2 is closed for this object by a proved barrier with exactly three facets. Door 1 changes shape: the joint fibres of $(\kappa_5,\lambda_5)$ are finite in characteristic 0 (points of twists of one explicit curve of genus 16) and infinite in characteristic $p$, with no effective bound. One new identity links the two classes: the Fricke involution exchanges them.

## 0. Result table

| Door | Outcome | Status |
|---|---|---|
| 3. Lift to a non-torsion point | $\mu_P(R)=f_P(R)$ modulo $\ell$-th powers, $f_P$ the Miller function of $P$ in closed form; $\mu_P(P)=\lambda$; local laws at the two kinds of cusp primes; $\{\kappa,\mu_P(R)\}=0$. Tested on 8 curves of positive rank on $X_1(5)$ over $\mathbb Q$ | lift `PROVED` from standard results, unaudited; height coupling `REFUTED` in the form asked (finite image) |
| New identity | Fricke duality $\kappa_\zeta\circ w_\zeta=\lambda^{-1}$; at $\ell=5$ it is $tt'-\varphi^5(t+t')=1$ | `PROVED`, exact at $\ell=5$, on residues at $\ell=7$ |
| 2. Non-abelian separation of $A$, $B$, D19 | The gap between honesty on proper subgroups and honesty has exactly three facets $n(\chi_3),n(\chi_{3'}),n(\rho_4)\ge0$, each with its own witness. The marked family has Borel image, so the pair cannot see them | barrier `PROVED` (finite computation); the non-circular input (automorphy of one two-dimensional representation) is recalled literature |
| 1. Joint fibres | $(\kappa_5,\lambda_5)$: fibres are rational points of twists of $x^5y^5-\varphi^5(x^5+y^5)=1$, genus 16, finite by Faltings; no collision among the 1110 values of height at most 30. Characteristic $p$: infinite Frobenius orbits. $\ell=7$: fibres of $\kappa_7$ alone are finite and not singletons: $d=2,-\tfrac16,-\tfrac35$ is exact | finiteness `PROVED` modulo Faltings and a genus count; no effective bound; multi-prime fibres are empty over $\mathbb Q$ |

Notation is that of round 2. $E_t$: $y^2+(1-c)xy-by=x^3-bx^2$ with $P=(0,0)$; $\ell=5$: $b=c=t$; $\ell=7$: $b=d^3-d^2$, $c=d^2-d$. $\varphi=\tfrac{1+\sqrt5}2$. The cusps of width 1 at $\ell=5$ are $c_1=-\varphi^{-5}=\tfrac{11-5\sqrt5}2$ and $c_2=\varphi^5=\tfrac{11+5\sqrt5}2$; at $\ell=7$ they are the roots $c_1\approx0.8629$, $c_2\approx-0.1588$, $c_3\approx7.2959$ of $c^3-8c^2+5c+1$. $\kappa_\zeta(t)=\prod_j(t-c_j)^{j^{-2}}$ and $\lambda_5=t^{-1}$, $\lambda_7=d^3(d-1)^6$. For $t=m/n$ in lowest terms, $F(m,n)=m^2-11mn-n^2$.

## 1. Door 3: the lift to a marked non-torsion point

### 1.1 The class $\mu_P$ and Theorem L

Let $K$ be a number field, $E=E_t$ over $K$ with its point $P$ of order $\ell\in\{5,7\}$, and let $f_P\in K(E)$ have divisor $\ell(P)-\ell(O)$, normalised at $O$. In closed form (checked: divisor by hand at $\ell=5$, multiplicativity on residues for both $\ell$):

$$f_{5,P}=\frac{y^2\,(y-tx)}{(x-t)^2},\qquad f_{7,P}=\frac{y^2\,(y-cx)^2\,(y-(d-1)x)}{(x-b)^2\,(x-c)^2}.$$

Define $\mu_P(R)=f_P(R)\in K^\times/K^{\times\ell}$ for $R\in E(K)$, $R\ne O,P$.

**Theorem L.** Let $\phi\colon E\to E'=E/\langle P\rangle$ and let $\hat\phi$ be the dual isogeny.

1. $\mu_P$ extends to an injective homomorphism $E(K)/\hat\phi E'(K)\to K^\times/K^{\times\ell}$. It is the connecting map of $0\to\ker\hat\phi\to E'\to E\to0$ with $\ker\hat\phi=E[\ell]/\langle P\rangle\cong\mu_\ell$ through the Weil pairing with $P$.
2. $\mu_P(P)=\lambda(t)$, the depth class of round 2. In one line: $\mu_P(P)=\mu_P(-P)^{-1}$ and $f_{5,P}(-P)=t$, $f_{7,P}(-P)=d^4(d-1)$, and $d^{-4}(d-1)^{-1}\equiv d^3(d-1)^6$.
3. Local laws. At a good prime not above $\ell$ the class is unramified. At a prime of a cusp of width 1 (a prime of $F(m,n)$ at $\ell=5$) the class is locally trivial: $f_P(R)\in K_{\mathfrak p}^{\times\ell}$ for every $R$. At a prime of a cusp of width $\ell$ (a prime of $mn$ at $\ell=5$) the class is the Tate parameter of $R$ modulo $\ell$-th powers, up to a fixed exponent prime to $\ell$; in particular if $R+jP$ has non-singular reduction then $\operatorname{ord}_{\mathfrak p}\mu_P(R)\equiv j\operatorname{ord}_{\mathfrak p}(t)\pmod\ell$.
4. Reduction law. At a good prime $\mathfrak p$ with residue field $\mathbb F_q$, $q\equiv1\pmod\ell$, the Tate pairing satisfies $\tau_{\mathfrak p}(\bar P,\bar R)=\mu_P(R)^{(q-1)/\ell}$. If $E(\mathbb F_q)[\ell]=\langle\bar P\rangle$ (by Theorem KK: if $\operatorname{ind}\kappa_\zeta(t)\ne0$) then $\bar R\in\ell E(\mathbb F_q)$ if and only if $\mu_P(R)$ is an $\ell$-th power residue.
5. Cross term. Over $K(\zeta)$ the symbol $\{\kappa_\zeta(t),\mu_P(R)\}$ vanishes in $K_2/\ell$: $\mu_P(R)$ is a norm from $K(\zeta,\kappa_\zeta(t)^{1/\ell})$. For $R=P$ and $\ell=5$ this is an explicit identity in the function field: with $\kappa=(t-c_1)/(t-c_2)$ and $r^5=\kappa$,
$$\lambda_5=\frac1t=\frac{1-\kappa}{c_1-c_2\kappa}=N\!\left(\frac{1-r}{-\varphi^{-1}-\varphi r}\right),$$
because $c_1=(-\varphi^{-1})^5$ and $c_2/c_1=(-\varphi^2)^5$.

### 1.2 Proof

*Item 1.* Descent by the isogeny $\hat\phi$: the connecting map $E(K)/\hat\phi E'(K)\to H^1(K,\ker\hat\phi)$ is injective, and under $\ker\hat\phi\cong\mu_\ell$ and Kummer theory it is $R\mapsto f_P(R)$, the Tate pairing with the generator $P$ of the dual kernel. This is the standard description of descent by an isogeny with kernel $\mu_\ell$; quoted, not reproved.

*Item 2.* Bilinearity gives $\tau(P,P)=\tau(P,-P)^{-1}=f_P(-P)^{-1}$ for the normalised $f_P$; Theorem D of round 2 identifies $\tau(P,P)$ with $\lambda$. The two values of $f_P(-P)$ are computed exactly for five rational parameters each, and the exponents agree modulo 7.

*Item 3.* On the Tate curve $K_{\mathfrak p}^\times/q^{\mathbb Z}$. At a cusp of width 1, $P$ is a root of unity $\zeta$, $E'=K_{\mathfrak p}^\times/q^{\ell\mathbb Z}$ and $\hat\phi$ is the natural projection, which is surjective on $K_{\mathfrak p}$-points; so the local class is trivial. At a cusp of width $\ell$, $P^\ell=q^i$ with $i$ prime to $\ell$, the group $\langle q,P\rangle$ is generated by one $\ell$-th root $q_1$ of $q$, $E'=K_{\mathfrak p}^\times/q_1^{\mathbb Z}$ and $\hat\phi(u)=u^\ell$; the connecting map is $u\mapsto u$ modulo $\ell$-th powers, which is well defined because $q$ is an $\ell$-th power. On the identity component $u$ is a unit, which gives the congruence for $\operatorname{ord}\mu_P(R)$ after translating by $jP$ and using item 2.

*Item 4.* The Tate pairing $E(\mathbb F_q)[\ell]\times E(\mathbb F_q)/\ell\to\mu_\ell$ is perfect and is computed by $f_P$; reduction commutes with $f_P$ at good primes.

*Item 5.* Choose $Q$ with $e(P,Q)=\zeta$ and $S$ with $\ell S=R$. For $\sigma$ fixing $K(\zeta)$: $\sigma P=P$, $\sigma Q=Q+b(\sigma)P$, $\sigma S=S+r_1(\sigma)P+r_2(\sigma)Q$. Here $b$ is the Kummer character of $\kappa_\zeta(t)$ (Theorem KK) and $r_2$ that of $\mu_P(R)$ (item 1). Composing, $r_1(\sigma\tau)=r_1(\sigma)+r_1(\tau)+b(\sigma)r_2(\tau)$, so $b\cup r_2$ is a coboundary: the Galois group is a quotient of the Heisenberg group of order $\ell^3$ and the cup product, hence the symbol, vanishes. The displayed identity for $R=P$ is checked exactly in $\mathbb Q(\sqrt5)$.

The tame symbols of item 5 are items 3: at a width-1 prime $\kappa$ has valuation prime to $\ell$ in general, so $\mu_P(R)$ must be a residue; at a width-$\ell$ prime $\kappa(t)\equiv\kappa(0)$, which is an $\ell$-th power (round 2), so $\mu_P(R)$ is unconstrained.

### 1.3 The test family in characteristic 0

Eight curves $E_t$ over $\mathbb Q$ with a point $R$ of infinite order, found by a search over $x=a/b^2$ with $|a|\le80$, $b\le4$ (no point was found for sixteen other parameters, which says nothing about their ranks).

| $t$ | $F(m,n)$ | $R$ | $\mu_P(R)$ (5th-power-free part) | $j$ with $R+jP$ non-singular at the primes of $mn$ |
|---|---|---|---|---|
| $-3$ | $41$ | $(-6,12)$ | $3$ | $3$: $j=1$ |
| $1/3$ | $-41$ | $(1,2/3)$ | $3^4$ | $3$: $j=1$ |
| $5$ | $-31$ | $(2,12)$ | $1$ | $5$: $j=0$ |
| $-7$ | $125$ | $(-21,98)$ | $7^4$ | $7$: $j=4$ |
| $-8$ | $151$ | $(-24,144)$ | $2^4$ | $2$: none (width 15) |
| $5/2$ | $-89$ | $(10,75/2)$ | $2^4\cdot5^4$ | $2$: $j=1$; $5$: $j=4$ |
| $15$ | $59$ | $(-30,-180)$ | $3^3\cdot5$ | $3$: $j=3$; $5$: $j=1$ |
| $17$ | $101$ | $(3,63)$ | $1$ | $17$: $j=0$ |

Checked exactly on all eight: $R$ is on the curve and $5R$, $10R$ are not $O$; $\mu(2R)=\mu(R)^2$ and $\mu(R+P)=\mu(R)/t$ modulo 5th powers; $\mu(R)$ is supported on the primes of $5mn$; the component congruence of item 3 holds in all `9` instances (`7` with $j\ne0$); $f_P(R)$ is a 5th-power residue at the width-1 primes $41$, $41$, $31$, $151$, $101$ (`5` instances), while at good primes $q\equiv1\pmod5$ the same quantity is a non-residue in `34` of `48` cases, so the test is not vacuous. Reduction law (item 4): `23` good primes $p\equiv1\pmod5$, $p<420$, for $t=-3$ and $t=-8$, no exception.

### 1.4 What the lift gives and where it stops

The class depends on the marked point $R$ and not only on $E[\ell]$: it takes different values on $R$ and $2R$, and it is non-trivial on six of the eight curves. It needs no extension of the base field, because $P$ is rational, and it is unramified outside $\ell$ and the primes of the width-$\ell$ cusps; the device of an Eisenstein quadratic extension has nothing to act on. In this sense both failures named in the brief for unmarked torsion invariants are escaped.

The wall is item 1: $\mu_P$ is a homomorphism with finite image, constant on the cosets of $\hat\phi E'(K)$, and the canonical height is unbounded on each coset. So $\mu_P(R)$ bounds no height from below, exactly as the class of $\kappa$ did not bound the height of $t$ in round 2. What it does record is the vector of components of $R$ at the width-$\ell$ primes modulo $\ell$, which is the datum through which the non-archimedean local heights of $R$ deviate from those of a point on the identity component; and it gives the dichotomy "either $\mu_P(R)\ne1$, or $R=\hat\phi(R')$ and $\hat h(R)=\ell\,\hat h(R')$". Neither statement is an inequality between $\hat h(R)$ and $h_{\rm Fal}$. The naive size of $f_P(R)$ shows no law against $\log|\Delta|$ in the table of the verifier and none is claimed. A genus-2 Jacobian was not computed.

## 2. A new identity: the Fricke involution exchanges the two classes

### 2.1 Theorem F

Fix $\zeta$ and let $w_\zeta(E,P)=(E',P')$ with $E'=E/\langle P\rangle$ and $P'=\phi(Q)$, where $e(P,Q)=\zeta$; this is well defined because $Q$ is determined modulo $\langle P\rangle$, and it is defined over $K(\zeta)$.

**Theorem F.** In $K(\zeta)^\times/K(\zeta)^{\times\ell}$, for every non-cuspidal $x=(E,P)$: $\kappa_\zeta(w_\zeta x)=\lambda(x)^{-1}$.

*Proof.* Choose $P''$ with $\ell P''=P$ and put $Q'=-\phi(P'')$. Then $\ell Q'=-\phi(P)=0$, and $e'(P',Q')=e(Q,\ell P'')^{-1}=e(Q,P)^{-1}=\zeta$, so $(P',Q')$ is a basis of $E'[\ell]$ of the kind used to define $\kappa_\zeta$ on $E'$. For $\sigma$ fixing $K(\zeta)$ write $\sigma P''-P''=a(\sigma)P+d(\sigma)Q$. Then $\sigma Q'-Q'=-d(\sigma)P'$, so the Kummer character of $\kappa_\zeta(w_\zeta x)$ is $-d$. On the other hand $e(P,\sigma P''-P'')=\zeta^{d(\sigma)}$ is the Kummer character of $\lambda(x)=e(P,\delta P)$ (round 2, Theorem D). $\square$

The proof uses nothing about $\ell$ beyond the definitions, so it holds for every odd prime $\ell$ for the two cohomology classes; the closed forms of $\kappa$ and $\lambda$ as functions are known only for $\ell=5,7$. Consequences: the cover defined by $\lambda^{1/\ell}$ is the pull-back by $w$ of the cover defined by $\kappa^{1/\ell}$, which is $X(\ell)\to X_1(\ell)$ by Theorem KK; so both have the genus of $X(\ell)$ (0 at $\ell=5$, 3 at $\ell=7$), and the pair $(\kappa,\lambda)$ is carried to itself by $w$ up to inversion. The isogenous curve therefore adds no third class.

### 2.2 $\ell=5$: an exact involution and a symmetric curve

On $X_1(5)$ the involution is the Möbius map exchanging $\{0,\infty\}$ with $\{c_1,c_2\}$:

$$W(t)=\frac{c_2(t-c_1)}{t-c_2}=\frac{\varphi^5t+1}{t-\varphi^5},\qquad \kappa(W(t))=\frac{W(t)-c_1}{W(t)-c_2}=\frac{t}{\varphi^5}\equiv t=\lambda_5(t)^{-1}.$$

Checked: $W\circ W=\mathrm{id}$ and the identity exactly in $\mathbb Q(\sqrt5)$; $\#E_t(\mathbb F_p)=\#E_{W(t)}(\mathbb F_p)$ for all `74` good pairs at $p=11,31,41$. Equivalently $t'=W(t)$ if and only if

$$tt'-\varphi^5(t+t')=1\iff(\varphi^5-t)(\varphi^5-t')=5\sqrt5\,\varphi^5 .$$

With $t=-R^5$ this is the shape of Ramanujan's reciprocity relation for the fifth power of the Rogers–Ramanujan continued fraction (recalled, not checked against a source). So the Hauptmodul $t$ of $X_1(5)$ is the inverse Tate self-pairing of the marked point, and $W(t)=\varphi^5\kappa(t)$ is the orientation class: the two classes of round 2 are the two coordinates of the graph of the Fricke involution.

Since $W(t)=\varphi^5\kappa(t)$ and $\varphi^5$ is a 5th power, adjoining $x=t^{1/5}$ and $y=W(t)^{1/5}$ is adjoining $\lambda^{1/5}$ and $\kappa^{1/5}$. The joint cover of the pair is therefore the symmetric curve

$$\mathcal C:\qquad x^5y^5-\varphi^5\,(x^5+y^5)=1,$$

a $(\mathbb Z/5)^2$-cover of the $t$-line branched over $0,\infty,c_1,c_2$ with index 5, of genus $16$ ($2g-2=25\cdot(-2)+4\cdot5\cdot4$). Its automorphisms include $(x,y)\mapsto(\zeta^ax,\zeta^by)$, the swap (Fricke) and $(x,y)\mapsto(-1/x,-1/y)$ (the diamond $t\mapsto-1/t$, since $W(-1/t)=-1/W(t)$). As a modular curve it is the fibre product of $X(5)$ and its Fricke pull-back over $X_1(5)$, of level 125 (group $\Gamma_1(5)\cap\Gamma_0(125)$ after conjugation; derived by a matrix computation, not checked against a table).

### 2.3 $\ell=7$

Among the six Möbius maps permuting $\{0,1,\infty\}\to\{c_1,c_2,c_3\}$ the three even ones give isogenous curves. For $W$ with $W(0)=c_3$, $W(1)=c_1$, $W(\infty)=c_2$: $\operatorname{ind}\kappa_7(W(d))=-\operatorname{ind}\lambda_7(d)$ and equal point counts on all `62` good pairs at $p=29,43$; the other two even maps differ by the diamond (ratios 5 and 3 in the exploration), the odd ones fail.

## 3. Door 2: three facets, a barrier, and the input that is not circular

### 3.1 The gap has exactly three facets

Write a packet as $n=(n_1,x,y,z,n_5)$, the orders of $1,\chi_3,\chi_{3'},\rho_4,\chi_5$. Two coordinates are never at stake: $n_1$ is the order of the zeta function of the base field, and $\chi_5=\operatorname{Ind}_{A_4}^{A_5}\omega$ is monomial. The other three are Hecke functionals of proper subgroups (checked on the five basis packets):

$$x,y=\tfrac12\big(n_{D_{10}}(\mathrm{sgn})\pm(n_{D_{10}}(E_+)-n_{D_{10}}(E_-))\big),\qquad z=n_{A_4}(1)-n_{A_5}(1).$$

The third says that $\zeta_{K_5}/\zeta_K$ has no pole, $K_5$ the quintic subfield: $\rho_4=\operatorname{Ind}_{A_4}^{A_5}1-1$.

**Proposition B (barrier).** Each of the inequalities $x\ge0$, $y\ge0$, $z\ge0$ is violated, alone, by a packet that restricts to an honest character on every proper subgroup of $A_5$: $A=(3,-1,1,0,2)$ for $x$, its conjugate $(3,1,-1,0,2)$ for $y$, and D19 $=(2,1,0,-1,1)$ (also B2c $=(1,1,1,-1,0)$) for $z$. Hence no family of inequalities, each valid for all honest characters of all proper subgroups, implies any one of the three.

Restrictions computed ($A_4$: $(1,\omega,3)$; $S_3$: $(1,\mathrm{sgn},2)$; $D_{10}$: $(1,\mathrm{sgn},E_+,E_-)$):

| Packet | $A_4$ | $S_3$ | $D_{10}$ | $C_5$ | $(x,y,z)$ |
|---|---|---|---|---|---|
| $A$ | $(3,2,2)$ | $(5,0,4)$ | $(5,0,1,3)$ | $(5,1,3)$ | $(-1,1,0)$ |
| $B$ | $(4,0,3)$ | $(4,3,3)$ | $(3,2,1,3)$ | $(5,1,3)$ | $(0,2,1)$ |
| D19 | $(1,1,1)$ | $(2,0,2)$ | $(3,1,1,0)$ | $(4,1,0)$ | $(1,0,-1)$ |
| B2c | $(0,0,1)$ | $(0,1,1)$ | $(1,2,0,0)$ | $(3,0,0)$ | $(1,1,-1)$ |
| $\Psi_2$ | $(2,0,0)$ | $(2,0,0)$ | $(1,-1,1,0)$ | $(0,1,0)$ | $(0,-1,1)$ |

$A$ and $B$ have the same restriction to $C_5$ and differ on $C_3$ and $C_2$, in agreement with the brief. $\Psi_2$ is honest on $A_4$, $S_3$ and all cyclic subgroups and fails only on $D_{10}$. D19 is seen by none of the two functionals of round 2 ($x=1$, $y=0$); its defect is the third functional, where $n_{A_4}(1)=1<2=n_{A_5}(1)$.

### 3.2 Why the pair $(\kappa,\lambda)$ cannot help

On $X_1(\ell)$ the image of Galois on $E[\ell]$ lies in a Borel subgroup. By Theorem KK and Theorem L everything this seat has built on the marked family (the classes $\kappa$, $\lambda$, $\mu_P(R)$ and the Heisenberg extension) factors through a group of upper triangular matrices, which is a proper subgroup; by Proposition B such data cannot exclude $A$, D19 or B2c. This is a structural wall for the object, not a gap in the search.

Two elementary facts locate where an unmarked $E[5]$ could reach (checked): the determinant on $E[5]$ is the cyclotomic character, whose values are squares exactly on the subgroup fixing $\sqrt5$, so the projective image lies in $\mathrm{PSL}_2(\mathbb F_5)\cong A_5$ if and only if $\sqrt5$ is in the base field; and complex conjugation, $\operatorname{diag}(1,-1)=2^{-1}\cdot g$ with $g\in\mathrm{SL}_2(\mathbb F_5)$ of trace 0, is then a non-trivial involution, so such $A_5$-fields are never totally real. At $\ell=7$ the same matrix lies outside $\mathrm{PSL}_2(\mathbb F_7)$ because $-1$ is not a square, the sign noted in the brief. Modulo the prime above 5 the two conjugate characters $\chi_2,\chi_{2'}$ of $2.A_5=\mathrm{SL}_2(\mathbb F_5)$ both reduce to the trace of the standard representation (checked on the 120 elements).

### 3.3 The non-circular input (recalled literature, not verified in this seat)

All three facets follow from the automorphy of one two-dimensional representation with character $\chi_2$: the symmetric square gives $\chi_3$ on $\mathrm{GL}_3$ (Gelbart–Jacquet) and its conjugate $\chi_{3'}$, and the Rankin–Selberg product of the two conjugates gives $\rho_4=\chi_2\otimes\chi_{2'}$ on $\mathrm{GL}_4$ (Ramakrishnan); cuspidality gives entire $L$-functions, so $x,y,z\ge0$. This is not circular with Artin holomorphy only where the automorphy of $\chi_2$ has an independent source. The source known to this seat is a pairing of two realisations on one geometric object: over $\mathbb Q$, for a representation that is odd, the reduction with image $\mathrm{SL}_2(\mathbb F_4)\cong A_5$ is realised on the 2-torsion of an abelian surface with multiplication by $\mathbb Z[\varphi]$ whose $\sqrt5$-torsion is $E[5]$ for an elliptic curve $E$ (Shepherd-Barron–Taylor), and modularity passes from $E$ to the surface to the weight-one form (Buzzard–Dickinson–Shepherd-Barron–Taylor, Taylor; completed by Khare–Wintenberger). In that setting the packets $A$, D19, B2c and $\Psi_2$ cannot occur.

### 3.4 Verdict on door 2

A clean barrier (Proposition B, with the facts of the brief for $2.A_5$ and for tensor squares) and an exact list of what is missing: three inequalities, one representation. The explicit finite test asked for is the sign of the three functionals of 3.1; it decides a given packet and proves nothing about $L$-functions. The object that would carry a proof is not the marked family but the surface with multiplication by $\mathbb Z[\varphi]$ with its two torsion modules; this seat did not write equations for it. For totally real $A_5$-fields no elliptic realisation exists (3.2) and no substitute is proposed.

## 4. Door 1: joint fibres

### 4.1 Fibres of $\kappa$ alone are congruence classes

By Theorem KK the class of $\kappa_\zeta(t)$ is the extension class of $E_t[\ell]$ (sub-object $\langle P\rangle$, quotient $\mu_\ell$). So $\kappa(t)=\kappa(t')$ means that $E_t[\ell]$ and $E_{t'}[\ell]$ are isomorphic with their marked points and Weil pairings, and a fibre of $\kappa$ is the set of rational points of a twist of $X(\ell)\to X_1(\ell)$ lying over the given class.

At $\ell=5$ the twists have genus 0 and the fibres are the infinite orbits of round 2. The involution $M(t)=\frac{11t+2}{2t-11}$ keeps the class of $\kappa$ for all `1108` values of the box of height 30 where it is defined, and moves the class of $\lambda$ for all of them.

At $\ell=7$ the twists are twists of the Klein quartic and the fibres are finite, but they are not singletons. In the box of height 25 (`797` values of $d$) there are `20` classes with more than one member. The fibre through $d=2$ is exact:

$$\kappa_7(2)=\Big(\frac{-18-18c+6c^2}{7}\Big)^{7}\kappa_7(-\tfrac16)=\Big(\frac{-50-15c+5c^2}{49}\Big)^{7}\kappa_7(-\tfrac35)\quad\text{in }\mathbb Q(c),\ c^3-8c^2+5c+1=0,$$

with $\kappa_7(d)=(d-c)(d-s^2c)^2(d-sc)^4$, $sc=1/(1-c)$. So the three curves $E_2$, $E_{-1/6}$, $E_{-3/5}$, with bad primes $\{2,13\}$, $\{2,3,7,13\}$, $\{2,3,5,7,13\}$, have isomorphic marked 7-torsion and are pairwise non-isogenous. All three parameters are congruent to 2 modulo 13 and have the same prime above 13 in $d-c_j$; the agreement of the unit part is the coincidence. No fourth point exists with height at most 60 (verifier; at most 150 in the exploration, on residues at 8 primes).

### 4.2 The joint fibres

The class of $\lambda_5=t^{-1}$ fixes $t$ up to 5th powers. A joint fibre of $(\kappa_5,\lambda_5)$ through $t_0$ is therefore

$$\Big\{t_0x^5:\ x\in\mathbb Q^\times,\ \frac{(t_0x^5-c_1)(t_0-c_2)}{(t_0x^5-c_2)(t_0-c_1)}\in\mathbb Q(\sqrt5)^{\times5}\Big\},$$

the rational points of a twist $\mathcal C_{t_0}$ of the curve $\mathcal C$ of 2.2. Genus 16, so every joint fibre is finite (Faltings); at $\ell=7$ the joint cover has genus 78 ($2g-2=49\cdot(-2)+6\cdot7\cdot6$).

Evidence that the fibres are single points. (i) The `1110` values of $t$ of height at most 30 have `1110` distinct joint signatures at 12 primes (against `977` for $\kappa$ alone); a difference of signatures proves a difference of classes, so the map $t\mapsto(\kappa_5,\lambda_5)$ is injective on this box. (ii) Direct search on the curves $\mathcal C_{t_0}$: for the `46` values $t_0$ of height at most 6 and the `181` values $x\ne1$ of height at most 12, no point (`8326` candidates; exploration: `182` values of $t_0$ of height at most 12 and `1957` values of $x$ of height at most 40, no point).

### 4.3 Characteristic $p$

Over $\mathbb F_q(T)$ with $q\equiv1\pmod\ell$, $(T-c)^q=T^q-c$ gives $\kappa(T^{q})=\kappa(T)^{q}$ and $\lambda(T^q)=\lambda(T)^q$, and $q\equiv1$ modulo $\ell$, so $T^{q^k}$ has the classes of $T$ for every $k$: the joint fibre through any point is infinite and of unbounded height. This is the isotrivial exception to the Mordell property, and it is the only mechanism this seat knows; it is absent in characteristic 0.

### 4.4 Several primes

A simultaneous constraint at $\ell=5$ and $\ell=7$ needs a point of order 35. Over $\mathbb Q$ there is none (Mazur's theorem, recalled), so the multi-prime fibre is empty there and the question is void. Within one prime, Theorem F shows that passing to the isogenous curve returns the same pair.

### 4.5 Verdict on door 1

The pair does what $\kappa$ alone could not: it breaks the orbit of $M$ and every other infinite orbit, and it separates characteristic 0 from characteristic $p$, at the level of finiteness. It gives no height bound: an effective statement would be effective Mordell for the family $\mathcal C_{t_0}$, uniform in $t_0$, which is not available. The fibres are not orbits of a group (they are finite and, in every case computed, single points), so the transport barrier of the brief for quantities constant along unimodular or down-set changes of basis does not apply to them; no positive inequality follows from that remark.

## 5. LOAD-BEARING PROVED

All items are `EXACT-COMPUTED` or `PROVED` from standard results by this seat, and **unaudited**. Tags: `[logical_type | verification_status | validity_scope]`.

1. `[theorem | unchecked | class]` **Theorem L, items 1 to 4** (section 1) for $\ell=5,7$: the class $\mu_P(R)$, its value $\lambda$ at $P$, the two local laws, the reduction law. Item 1 quotes the standard description of descent by an isogeny.
2. `[theorem | unchecked | class]` **Closed forms** of the Miller functions $f_{5,P}$, $f_{7,P}$ and the one-line derivation $\lambda=f_P(-P)^{-1}$ of the depth class.
3. `[theorem | unchecked | universal]` **Norm identity** $1/t=(1-\kappa)/(c_1-c_2\kappa)$ with $c_1=(-\varphi^{-1})^5$, $c_2/c_1=(-\varphi^2)^5$: the symbol $\{\kappa_5,\lambda_5\}$ vanishes identically on $X_1(5)$.
4. `[theorem | unchecked | universal]` **Theorem F**: $\kappa_\zeta\circ w_\zeta=\lambda^{-1}$ for the two cohomology classes, every odd prime $\ell$.
5. `[theorem | unchecked | instance]` **$\ell=5$ in closed form**: $W(t)=(\varphi^5t+1)/(t-\varphi^5)$, $\kappa(W(t))=t/\varphi^5$, the relation $tt'-\varphi^5(t+t')=1$, and the joint cover $\mathcal C$ of genus 16.
6. `[counterexample | unchecked | finite_test]` **Proposition B**: three facets, three witnesses honest on every proper subgroup.
7. `[implication | unchecked | class]` **Borel wall** (3.2): every invariant of the marked family built in rounds 2 and 3 factors through a proper subgroup and cannot detect any of the three facets.
8. `[theorem | unchecked | instance]` **Exact 7th powers** in $\mathbb Q(c)$ for $d=2,-\tfrac16,-\tfrac35$; `[implication | unchecked | instance]` the three curves have isomorphic marked 7-torsion (through Theorem KK).
9. `[theorem | unchecked | finite_test]` **Injectivity in a box**: $t\mapsto(\kappa_5,\lambda_5)$ is injective on the 1110 values of height at most 30; no point with $x\ne1$ of height at most 12 on $\mathcal C_{t_0}$ for the 46 values $t_0$ of height at most 6.
10. `[implication | unchecked | class]` **Finiteness and its failure**: joint fibres are finite in characteristic 0 (Faltings, genus 16 and 78) and infinite over $\mathbb F_q(T)$, $q\equiv1\pmod\ell$.

## 6. CONDITIONAL / PARTIAL / NUMERIC

1. **Theorem L item 5 for general $R$** rests on the identification of the two characters $b$ and $r_2$ (Theorem KK, unaudited, and item 1) and on the classical equivalence between the vanishing of the cup product of two Kummer characters and the norm condition. Its local consequences are the checked items 3.
2. **Theorem F at $\ell=7$** is checked on residues only (`62` pairs at $p=29,43$); the map $W$ is given by its values at $0,1,\infty$, not in closed form over $\mathbb Q(c)$.
3. **Level 125**: the identification of $\mathcal C$ with the modular curve of $\Gamma_1(5)\cap\Gamma_0(125)$ is a matrix computation of this seat; only the genus was cross-checked (Riemann–Hurwitz).
4. **Recalled literature, not verified here**: Ramanujan's reciprocity relation (2.2); Gelbart–Jacquet, Ramakrishnan, Shepherd-Barron–Taylor, Buzzard–Dickinson–Shepherd-Barron–Taylor, Taylor, Khare–Wintenberger (3.3); Mazur's theorem on torsion (4.4); Faltings' theorem.
5. **Test family**: characteristic 0 was tested at $\ell=5$ only. At $\ell=7$ the homomorphism property of $f_{7,P}$ is checked over $\mathbb F_{29}$ and $\mathbb F_{43}$; no curve of positive rank on $X_1(7)$ was searched.
6. **The fibre through $d=2$**: three points are exact; that there is no fourth is known only up to height 60 (150 in the exploration).
7. **Components and local heights** (1.4): the statement that the valuations of $\mu_P(R)$ are the component vector modulo $\ell$ is item 3 of Theorem L; its use in local height formulas is standard theory as recalled and was not computed.

## 7. HUNCHES & UNEXPLORED BRIDGES

1. **Injectivity.** $t\mapsto(\kappa_5(t),\lambda_5(t))$ is injective on the non-cuspidal rational points of $X_1(5)$; equivalently $x=1$ is the only rational point of every $\mathcal C_{t_0}$. Falsified by one pair.
2. **A secondary class.** Because $\kappa\cup\mu_P(R)=0$, the entry $r_1$ of the Heisenberg extension is a secondary invariant of $R$, defined up to the two primary classes, and it is the first invariant in this construction that is not a homomorphism in $R$. If any class of this kind can see a height, it is this one. Not computed.
3. **The surface.** On an abelian surface with multiplication by $\mathbb Z[\varphi]$ and a marked point of its $\sqrt5$-torsion the constructions of rounds 2 and 3 should carry over ($\kappa$, $\lambda$, $\mu$ for the $\sqrt5$-isogeny), while its 2-torsion is icosahedral. That would put doors 2 and 3 on one object; the marked locus is again reducible modulo $\sqrt5$, so Proposition B still applies to that half.
4. **Uniform Mordell.** A bound for the points of $\mathcal C_{t_0}$ uniform in $t_0$ would bound $h(t)$ by a function of the pair of classes, which round 2 showed is the signed depth data modulo 5. Whether this is weaker than the height inequalities it would follow from is not known to this seat.
5. **All primes.** By Theorem F the conjecture of round 2 on the two cusp classes for every prime reduces to the class $\kappa$ alone.

## 8. FAILED / REFUTED / NEGATIVE REGISTER

1. **Height coupling through the lift: refuted in the form asked.** Scope: any class of the marked point that is a homomorphism with finite image, in particular $\mu_P$. The canonical height is unbounded on its fibres.
2. **Door 2 through the marked family: closed.** Scope: all invariants factoring through the Borel image; Proposition B.
3. **Fibres of $\kappa_7$ alone are not single points.** `20` colliding classes in the box of height 25; one exact triple.
4. **Several primes over $\mathbb Q$: void** (no point of order 35).
5. **No law for the naive size of $f_P(R)$** against $\log|\Delta|$ on the eight curves.
6. **Two errors of this seat in this round, corrected before freezing.** A first version of one check asserted that $A$ and $B$ agree on every cyclic subgroup; they agree on $C_5$ only. A working note assumed that $E[5]$ over $\mathbb Q$ reaches $A_5$-fields over $\mathbb Q$; the projective image is in $A_5$ only when $\sqrt5$ is in the base field (3.2).
7. **Not done.** No genus-2 Jacobian; no equations for the surface of 3.3; the prediction P6 of round 2 (index law over $\mathbb F_{p^2}$) is still unrun.

## 9. DO-NOT-REDO & KILL CRITERIA

- Do not look for a lower bound of a height in any Selmer-type class of the marked point. Do not look for the separation of $A$, $B$, D19 in any invariant of the family $X_1(\ell)$. Do not repeat the collision counts at $\ell=5$ below height 30.
- IF a prime $q\equiv1\pmod\ell$ of a width-1 cusp has $f_P(R)$ a non-residue for some rational $R$ THEN Theorem L items 3 and 5 are wrong.
- IF $\#E_t(\mathbb F_p)\ne\#E_{W(t)}(\mathbb F_p)$ for some good $t$ and $p\equiv1\pmod5$ THEN the explicit form of Theorem F is wrong.
- IF two different rational $t$ have the same pair of classes THEN hunch 1 is dead; the finiteness statement is not affected.
- Registered and not run, P7: on a curve of positive rank on $X_1(7)$ over $\mathbb Q$, $f_{7,P}(R)$ is a 7th-power residue at every prime $q\equiv1\pmod7$ dividing $m^3-8m^2n+5mn^2+n^3$, and the reduction law of Theorem L item 4 holds.

## 10. Validation and hygiene

| Run | Command | Result |
|---|---|---|
| 1 | `python3 -B attacks/checks/fable52_w21_common_object_warm_r3_check.py` | `36/36`, mutations `5/5`, 0.3 s |
| 2 | same with `--json` | `36/36`; the numbers of this report are read from it |

Stage counts: `lift` 9, `fricke` 4, `ghost` 8, `fibre` 10, `mut` 5. Mutations: Miller function without its last factor; wrong Fricke constant and an odd permutation of the cusps; sign of the $(A_4,1)$ functional; $\lambda$ dropped from the pair together with one changed coefficient of a 7th root; the residue test moved to good primes. The verifier has no loop longer than a few thousand modular powers.

**Numbers not in the verifier.** The two larger searches quoted in 4.1 and 4.2 and the ratios 5 and 3 of 2.3 come from exploration scripts kept in scratch; they are marked as exploration where quoted.
**Scope.** Read in this round: this seat's own round-2 and Phase A deliverables, the completion schema and the landing tool's interface; the five facts of the brief were taken as input and the restrictions of its packets were recomputed. Not read: the Wave 20 common-theory report, any other report, the wiki pages, the ledger. Literature is quoted from memory and marked.
**Hygiene.** No tracked file edited, no commit, no push, no file removal. Scratch is under the AgentScratch volume. The denylist guard counts zero on all three deliverables. The working tree shows modified tracked files that this seat did not touch.
**Gate C.** Unchanged: `1/6` kernel, `3/41` Tier-1 paper, Gate D `0/6`.

- **EE Feedback.** The store was not queried: this seat works without access to the other party's matrix, and the brief forbids the command.
  Friction: literature recalled from memory has no evidence tag of its own; it had to go into the conditional bucket by hand.

```yaml
completion_record:
  proved: "PROVED from standard results or EXACT-COMPUTED, all unaudited: (i) Theorem L: mu_P(R) = f_P(R) mod l-th powers with closed-form Miller functions for l = 5, 7; mu_P(P) = lambda; trivial at width-1 primes, Tate parameter at width-l primes, reduction law; 8 curves of positive rank on X_1(5) over Q, 0 exceptions; (ii) norm identity 1/t = (1 - kappa)/(c1 - c2 kappa): the symbol {kappa_5, lambda_5} vanishes; (iii) Theorem F: the Fricke involution carries kappa to 1/lambda; l = 5 exact: W(t) = (phi^5 t + 1)/(t - phi^5), t t' - phi^5 (t + t') = 1, joint cover x^5 y^5 - phi^5 (x^5 + y^5) = 1 of genus 16; (iv) Proposition B: exactly three facets n(chi_3), n(chi_3'), n(rho_4) >= 0 separate honesty on proper subgroups from honesty, each with a witness (A, its conjugate, D19); (v) kappa_7(2), kappa_7(-1/6), kappa_7(-3/5) differ by exact 7th powers in the cubic field; (vi) the pair (kappa_5, lambda_5) is injective on the 1110 rational t of height <= 30; joint fibres are finite in characteristic 0 (Faltings) and infinite over F_q(T)."
  open_assumptions: "Theorem L item 1 quotes the standard description of descent by an isogeny; item 5 for general R depends on Theorem KK (unaudited); Theorem F at l = 7 is checked on residues only; the level-125 identification is unchecked against a table; the literature of section 3.3, Ramanujan's relation, Mazur's and Faltings' theorems are recalled, not verified; characteristic-0 tests were run at l = 5 only."
  hunches: "Injectivity of t -> (kappa_5, lambda_5) on rational points; the central entry of the Heisenberg extension as a secondary class of the marked point; the same constructions on an abelian surface with multiplication by Z[phi] whose 2-torsion is icosahedral; uniform Mordell for the twists of the genus-16 curve as a height bound by the pair; the conjecture on two cusp classes for every prime reduces to kappa alone by Theorem F."
  refuted: "Height coupling through the lifted class in the form asked (scope: every homomorphic class of finite image; fibres have unbounded height); separation of A, B, D19 by any invariant of the marked family (scope: Borel image, Proposition B); fibres of kappa_7 alone are not single points (20 colliding classes at height <= 25); multi-prime joint fibres over Q are void; two errors of this seat corrected before freezing (A and B agree on C_5 only; E[5] reaches A_5 only over fields containing sqrt5)."
  do_not_redo: "Do not seek height lower bounds in Selmer-type classes of the marked point; do not seek the A/B/D19 separation in any invariant of X_1(l); do not repeat l = 5 collision counts below height 30. IF f_P(R) is a non-residue at a width-1 prime q = 1 mod l THEN Theorem L items 3 and 5 are wrong. IF point counts of E_t and E_W(t) differ at a good p = 1 mod 5 THEN the explicit Theorem F is wrong. IF two rational t share the pair of classes THEN the injectivity hunch is dead."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM-LOW (provisional) - no door opens; the pair gains a lift to non-torsion points with exact local laws, an exact duality (Fricke) and an explicit genus-16 curve carrying door 1; door 2 is closed for this object by a proved three-facet barrier; the height coupling asked for is refuted for homomorphic classes."
  audit_needed: "Theorem L items 1, 3 and 5; Theorem F (sign and the choice of Q'); the genus and level of the joint cover; Proposition B is a finite computation and needs only a recount; the exact 7th powers need only a recomputation."
  next_attack: "Compute the central Heisenberg entry for t = -3, R = (-6, 12); run P6 and P7; decide injectivity on one twist of the genus-16 curve by a quotient of small genus; write equations for the surface with multiplication by Z[phi] with a marked sqrt5-torsion point."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_common_object_warm_r3_kappa_lambda_pair.md 5ab2737fbeb993661abedd3fd5258503aa3e69cbd78a247ec4297b6a7dbc1f70"
    verifier: "attacks/checks/fable52_w21_common_object_warm_r3_check.py 3936314170acd73d892911cce6476dc3f5e389c6ba7c74b8c97f451be9356a86"
    inbox: "wiki/inbox/20261213-170000_fable52-w21_common-object-warm-r3_c0f3.md df56812033ad47a2d5cfe9a8fd2083667ec900655d8c992a079137808239a815"
```

The `report` and `inbox` digests are zero-slot digests: SHA-256 of the file with those two fields set to 64 zeros.

## 11. Pure-Math Baton

Self-contained; 29 lines.

```text
(a) OBJECT.  E_t: y^2 + (1-t)xy - ty = x^3 - t x^2 over Q, P = (0,0) of order 5, t in Q*.  phi = (1+sqrt5)/2,
    c1 = -phi^-5, c2 = phi^5 (the roots of c^2 - 11c - 1).  Two classes modulo 5th powers:
      kappa(t) = (t - c1)/(t - c2) in Q(sqrt5)*   [extension class of 0 -> <P> -> E_t[5] -> mu_5 -> 0]
      lambda(t) = 1/t in Q*                       [Tate self-pairing of P]
    Joint cover  C: x^5 y^5 - phi^5 (x^5 + y^5) = 1  (t = x^5, phi^5 kappa = y^5), genus 16, symmetric in x, y.
    Fibre through t0:  C_t0 = { x in Q* : (t0 x^5 - c1)(t0 - c2) / ((t0 x^5 - c2)(t0 - c1)) is a 5th power in Q(sqrt5) }.
    Class of a rational point R = (x,y) of E_t:  mu(R) = y^2 (y - t x)/(x - t)^2 in Q*/Q*^5;  mu(R1+R2) = mu(R1) mu(R2), mu(P) = 1/t.
(b) IDENTITIES AND ANOMALIES.
 1. W(t) = (phi^5 t + 1)/(t - phi^5) is the involution (E,P) -> (E/<P>, image of Q) with e(P,Q) = zeta_5, and
    kappa(W(t)) = t/phi^5.  Equivalently  t t' - phi^5 (t + t') = 1,  i.e.  (phi^5 - t)(phi^5 - t') = 5 sqrt5 phi^5.
 2. With r^5 = kappa:  1/t = (1 - kappa)/(c1 - c2 kappa) = Norm((1 - r)/(-1/phi - phi r)).  For every rational R,
    mu(R) is a 5th-power residue at each prime q = 1 mod 5 dividing m^2 - 11mn - n^2 (t = m/n); e.g. t = -3,
    R = (-6,12), mu(R) = 3, q = 41.  At good primes q = 1 mod 5 it is a non-residue in 34 of 48 cases tried.
 3. Order 7: y^2 + (1-c)xy - by = x^3 - b x^2, b = d^3 - d^2, c = d^2 - d.  Let g^3 - 8g^2 + 5g + 1 = 0, s(g) = 1/(1-g),
    K(d) = (d - g)(d - s(s(g)))^2 (d - s(g))^4.  Then
      K(2) = ((-18 - 18g + 6g^2)/7)^7 K(-1/6) = ((-50 - 15g + 5g^2)/49)^7 K(-3/5):
    three pairwise non-isogenous curves with isomorphic 7-torsion; no fourth d of height <= 60 in this class.
(c) OPEN QUESTIONS.
 Q1. Is t -> (class of kappa(t), class of lambda(t)) injective on rational t (t != 0)?  Equivalently, is x = 1 the
     only rational point of every C_t0?  True for height(t) <= 30; each fibre is finite by Faltings.  Give a bound.
 Q2. Over F_q(T), q = 1 mod 5, the points T^(q^k) share both classes of T.  Is every infinite joint fibre in
     characteristic p a Frobenius orbit?
 Q3. For R with 5S = R, the Galois group of Q(zeta_5, kappa^(1/5), mu(R)^(1/5), S) is a quotient of the Heisenberg
     group of order 125.  Its central entry is a secondary class of R, not a homomorphism in R.  Compute it for
     t = -3, R = (-6,12).  Does it constrain the canonical height of R against log|t^5 (t^2 - 11t - 1)|?
 Q4. The virtual character 2*1 + chi_3 - rho_4 + chi_5 of A_5 is an honest character on every proper subgroup; its
     only defect is n_{A_4}(1) - n_{A_5}(1) = -1.  Which geometric object carrying an A_5-field (for instance the
     2-torsion of an abelian surface with multiplication by Z[phi]) excludes it without assuming Artin holomorphy?
 Q5. Find all rational d with K(d)/K(2) a 7th power in Q(g) (rational points of a twist of the Klein quartic).
```
