# The elliptic price over the actual marked field

**Result.** The two requested arrows hold on paper. The proposed $A$ even allows degree exponent one. For $g=1$ I reduce the uniform price to one scalar test per $j$, with an attained minimum over fields and twists. I give the distinct minimum for the degree-dependent cap, remove CM using Tier 1, and reduce the remaining test to finitely many algebraic numbers of unknown size. Rational effective abc gives a separate explicit price for **every** quadratic norm-one parameter. Its raw threshold exceeds the small cap in (5) at $D=1$.

**Scope.** Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`. Write [AF](../../statements_only/statements_only/AbcInequalityFields.lean#L15-L33), [L](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L379), [E](astra63_w23_w3_projected_counting_p_and_price5.md#L143-L158), [CP](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L97-L104), and [N](astra63_w23_w3_sep_price5.md#L103-L120) for the raw questions. SHA-256 in that order, including the additional frozen N source, is

```text
6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9
2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1
17354759019deaee00e4f64a2bb6e3f377d3630a53c0820036723d4e588bde53
f06f25fa169580cee421593d870ccf99aed4765ed6af1f61d3ca16fc734acf4c
8e345202f169dff44993c4411bcfc71d98baea5e942737a50ab9addc84d9c3da
```

Live [errata](../wave-20/ACTIVE_ERRATA.md#L128) consulted, especially 128, 150, 158, 357. No verdict is an input. All proofs below are `exec: false`, one lineage, pending independent audit. Ordinary classical results used on paper include semistable reduction, Néron–Ogg–Shafarevich, Tate uniformization, complex multiplication and the Dirichlet class number formula. The three additional Tier-1 interfaces are tagged where used. Their bytes and digests matched *MANIFEST* *(pinned Tier-1 external import)* at lines 129–132, 161–164, 321–324. No Lean run or kernel claim.

## 1. LOAD-BEARING PROVED

### 1.1 The quantifiers and the first arrow

**PROVED-FULL [implication | unchecked | universal].** Use natural logs and absolute logarithmic sup heights. For a number field $E$ of degree $e$ put $\delta_E=e^{-1}\log|\mathrm{disc}(E)|$ and $R_E(x)=e^{-1}\sum_{v(x)\ne0\ \mathrm{or}\ v(1-x)\ne0}\log Nv$ at finite places, with additive orders. In AF:15–21 the multiplicative valuation differs from one exactly at nonzero order, signs do not matter, and each hit counts once. Both sums for height and radical use the absolute degree divisor. The target (E) is the uniform assertion $h(x)\le A(2e)^{1000}(1+R_E(x)+\delta_E)$ with one $A\ge1$ for all these inputs. For $x\ne0,1$ all supports are finite. AF:76–85, third conjunct at the single index $t=0$, says for **every** such field and element
\[
 h(x)\le 2R_E(x)+K\{\delta_E+(1+\log e)^m\},\qquad
 K=2^{2^{131072}},\quad m=2^{16384}.                                      \tag{1}
\]
Indeed the outer coefficient is $1+1/1$, the tower argument is $2^{16}\cdot2$, and the right-associated power exponent is $2^{2^{13}\cdot2}$. Neither of the fixed-degree sharp statements is used. AF:87 supplies no proof here.

For $A=K m^m$, $m\exp((\log e)/m)\ge m+\log e\ge1+\log e$. Thus
\[
 h(x)\le 2R_E(x)+K\delta_E+Ae\le Ae(1+R_E(x)+\delta_E).
\]
This proves (E) with room to replace $(2e)^{1000}$ by $e$. Even the best real relaxation for the degree-only term at exponent $0<q\le1000$ is explicit. The maximum of $(1+s)^m/(2\exp s)^q$ on $s\ge0$ is $(m/q)^m\exp(q-m)/2^q$, by differentiation at $s=m/q-1$. For integer degrees compare the two neighbours of $\exp(m/q-1)$. This optimization concerns the majorant only.

For $E'/E$, contact persists and summing residue degrees gives
\[
 R_{E'}\le R_E,\quad R_E-R_{E'}=
 \frac{\sum_{v\ {\rm hit}}\sum_{w\mid v}(e_{w/v}-1)\log Nw}{[E':\mathbb Q]}
 \le\delta_{E'}-\delta_E.                                                \tag{2}
\]
The different exponent is at least $e_{w/v}-1$, also in wild characteristic. This holds for any fixed union of marked contacts defined downstairs. In particular (E) on intrinsic fields $\mathbb Q(x)$ is equivalent to (E) as written.

### 1.2 The second arrow without extra level or polarization cost

**PROVED-FULL [implication | unchecked | class].** At dimension one the positive-dimensional actual simple subvariety is $B$ itself. For every ground $F$ of degree $D$, put $k=F(B[15])$, $d=[k:\mathbb Q]$, $S=d^{-1}\sum_{v\ {\rm bad\ over}\ k}\log Nv$, $H=1+\max(0,h_{\rm st}(B))$. The desired (5) is
\[
 H\le C_1(2d)^{1000}(1+S+\delta_M),\qquad C_1\le (2D)^b,\quad b=\operatorname{ack}(4,3).
 \tag{3}
\]
Here $M$ is the field of moduli of the polarized elliptic curve with ordered full level three and a primitive cube root $\zeta$. L:169–177 tests inertia on prime-to-residue torsion, the usual good-reduction criterion. At each place take $\ell=3$ or 5 different from the residue characteristic. Inertia is congruent to the identity mod $\ell$ on the Tate module. Its eigenvalues are roots of unity by quasi-unipotence and differ from 1 by elements of $\ell$-adic order at least one, forcing equality to 1 since $\ell$ is odd. Hence there is semistable reduction over $k$ by the unipotence criterion, so $S$ is exactly the normalized pole support of $j$ there. L:335–342 separately uses an **unnormalized** bad sum over $F$. L:306–333,352–379 asks about every embedding, point, generating sublevel, independent generating list with half-pairing determinant, and rank-bounded subgroup at $(2D)^{\operatorname{ack}(32,1)}$. The scalar (3) alone proves none of these assertions.

A polarization as a homomorphism is $n$ times the canonical one, $n>0$, since divisor classes modulo algebraic equivalence on a geometric elliptic curve are classified by degree. This remains true with CM and when $3\mid n$. It imposes no further condition on isomorphisms. Use the canonical Weil pairing to see $\zeta\in k$. Marked automorphisms are trivial. Indeed a nonidentity origin-preserving automorphism has $\deg(\alpha-1)\le4$ by complex uniformization, whereas killing $B[3]$ requires degree at least nine. Hence the marked isomorphisms are unique and satisfy descent to $M\subseteq k$ (effective projective descent using $3[0]$). Write $f=[M:\mathbb Q]\ge2$. The stable height uses the original product-area metric, independent of $n$.

**Stable height calculation.** Over a semistable field take a short equation $y^2=P(x)$, monic cubic, differential $dx/(2y)$ and discriminant $\Delta=16\,\mathrm{disc}(P)$. Relative to a minimal differential its order is $(\max(0,-v(j))-v(\Delta))/12$, by the twelfth-power change of discriminant and the good or multiplicative minimal equation. Its squared area is $J=\frac12\int_{\mathbb C}|P(x)|^{-1}dA(x)$ by the two sheets. Thus the degree of the metrized differential line, after the product formula for $\Delta$, gives the following **exact scalar function** of $j$
\[
 h_{\rm st}=\frac{h_{\rm fin}(j)}{12}
  +\operatorname{avg}_\sigma\left(-\tfrac12\log J_\sigma-\tfrac1{12}\log|\Delta_\sigma|\right). \tag{4}
\]
Here $h_{\rm fin}$ uses negative orders and the average counts all embeddings. The summand is invariant under an affine change of roots, as scaling by $\lambda$ multiplies $J,\Delta$ by $|\lambda|^{-1},\lambda^6$. It may be computed over $\mathbb Q(j)$ with roots $0,1,t$ at each embedding, a farthest pair first, $r=|t|\le|1-t|\le1$. This uses only the stable line, with no assertion about L's other model predicates.

Set $\rho=-\log r$, $h_\sigma=\log^+|\sigma j|$ (zero at $j=0$). Then $1/2\le|1-t|$, $4r^2\le|\Delta|\le16r^2$, and the Legendre formula $j=256(1-t+t^2)^3/(t^2(1-t)^2)$ gives $|h_\sigma-2\rho|\le11$. Use $|1-t+t^2|\le3$ and the lower bound $1/2$ if $r\le1/4$. Also $1+\rho\le3(1+h_\sigma)$. Directly,
\[
 \pi(1+\rho)/80\le J\le160\pi(1+\rho).
\]
The unit disk gives $\pi/8$ below, and for $\rho\ge4$ the annulus $2r\le|x|\le1/2$ gives $(4\pi/9)(\rho-\log4)$. Outside radius two the upper bound is $2\pi$. Inside, when $r\ge1/4$, two distances are at least $1/2,1/8$ respectively, giving at most $8$ times a sum of three inverse distances, each integrating to at most $6\pi$. For $r<1/4$ the disk of radius $2r$ costs at most $24\pi$ by scaling by $t$ and bounding $1/|w(w-1)|$ by twice the sum of inverse distances. The middle annulus costs at most $4\pi\rho$ and the rest inside radius two at most $24\pi$ by $4/|x-1|$. Hence $J/(1+h_\sigma)$ lies between $\pi/960$ and $480\pi$. The error in (4) relative to $h(j)/12-\frac12\operatorname{avg}\log(1+h_\sigma)$ is at most $\frac12\log(480\pi)+(11+\log16)/12<5$. Concavity and $\frac12\log(1+h)\le h/24+1$ yield
\[
 h(j)/24-6\le h_{\rm st}\le h(j)/12+5.                                \tag{5a}
\]

**Explicit level coordinate.** If $j=0$ or $1728$, (5a) gives $H<7$. Otherwise move the first point $P$ of the basis to $(0,0)$ with tangent $y=0$. It is a flex, so the cubic becomes $y^2+a_1xy+a_3y=x^3$ with $a_3\ne0$ and $a_1\ne0$ since $c_4=a_1(a_1^3-24a_3)$. Scale uniquely to $a_1=1$, $a_3=c$. For the second point $Q$ the abscissa $X\ne0$. The tangent flex condition, equivalently $\psi_3(X)/X=0$, is $3X^3+X^2+3cX+3c^2=0$. With $z=-X/c-2$ this gives
\[
 c=\frac{z^2+z+1}{3(z+2)^3},\quad
 \Delta=c^3(1-27c),\quad j=\frac{(1-24c)^3}{c^3(1-27c)}
 =\frac{27z^3(z^3+8)^3}{(z^3-1)^3},\qquad u=\frac{z-1}{\zeta-1}.            \tag{6}
\]
Indeed $1-27c=(z-1)^3/(z+2)^3$, $1-24c=z(z^2-2z+4)/(z+2)^3$. The discriminant for the ordinate of $Q$ is $-c^2(z-1)^2/3$, a square over $\mathbb Q(\zeta,z)$. Thus the invariant coordinate and the explicit model in both directions give **$M=\mathbb Q(\zeta,z)=\mathbb Q(\zeta,u)$**, including either sign of $Q$. Conversely any finite $z$ yielding a nonspecial finite $j$ gives such a marked curve. No auxiliary splitting field enters (3).

Off 3, $u=0,1,\infty$ on reduction implies $z=1,\zeta,\infty$ respectively, each a pole of $j$ since $1+8=9$ and the leading coefficient is 27. Adding the fourth value $1+\zeta$ gives exactly all poles there. Write $R_4$ for this four-point support off 3 over $M$. Each pole persists at every prolongation, so $R_4\le(d/f)S$ by $\sum_{w\mid v} f_{w/v}\ge1$. Each prime above 3 has absolute ramification index at least two. Therefore
\[
 R_M(u)\le R_4+\tfrac12\log3,\qquad \delta_M\ge\tfrac12\log3 .
\]
The homogeneous pair of degree 12 in (6) has coefficient sums $27\cdot9^3$ and $8$. Also $h(z)\le h(u)+\log4$. Thus $H\le6+h(z)+\log(27\cdot9^3)/12\le9+h(u)$. Put $W=1+S+\delta_M$. Under (E) with $A\ge1$ this gives
\[
 \frac{H}{A(2d)^{1000}W}\le
 \frac9{4^{1000}}+1+\frac{\log3}{2+\log3}<1.36 .                        \tag{7}
\]
Here $(f/d)^q$ absorbs $d/f$ for every $q\ge1$. The small additive term in (7) uses $q=1000$. In particular the proposed $C_1=4A$ works subject to its cap. Already a bound $h(u)+9\le C_1(2f)^{1000}(1+R_4+\delta_M)$ on one choice per nonspecial $j$ suffices, because changing the basis preserves the marked field and $R_4$ counts all poles off 3, as justified below.

**Integer budget.** From $A_0(t)=t+1$, $A_{i+1}(0)=A_i(1)$ and $A_{i+1}(t+1)=A_i(A_{i+1}(t))$ one gets $A_1=t+2$, $A_2=2t+3$, $A_3=2^{t+3}-3$. Then $A_4(0),A_4(1),A_4(2),b$ are $13,65533,2^{65536}-3,2^{2^{65536}}-3$. Consequently
\[
 \log_2(4A)=2+2^{131072}+16384\cdot2^{16384}<2^{131073}<b.
\]
This pays the **uniform** minimum cap $2^b$. To check CP:97–104 arithmetically, $d\le|\mathrm{GL}_2(\mathbb Z/15)|D=48\cdot480D\le15^4D<2^{16}D$, counting independent columns modulo 3 and 5. For $R=\max(1,S,\delta_M/(16d))$, $W/R\le2+16d\le(2d)^6$, giving $L=\max(1,H/R)\le C_1(2d)^{1006}$ for $C_1\ge1$. The exponent in CP:18–21 is $2^{28}2^5=2^{33}$. Its log cost to base $2D$ is at most $2^{33}(1+b+1006\cdot17)<A_4(4)\le A_{32}(1)$ by the recursion ($A_4(4)=2^{b+3}-3$ and $A_5(1)=A_4(A_4(1))$). This checks the numerical substitution only.

### 1.3 The least field test, including the sign of level 15

**PROVED-FULL [equivalence | unchecked | class].** Fix one algebraic $j\ne0,1728$. Put $J=\mathbb Q(j)$, $a=[J:\mathbb Q]$. Choose any model $B_0/J$, for instance $y^2=x^3-3t x-2t$ with $t=j/(j-1728)$. Let $G$ be its image on level 15 and define
\[
 K_* = J(B_0[15])^{G\cap\{I,-I\}},\qquad
 M=J(B_0[3])^{G_3\cap\{I,-I\}},\qquad n_*=[K_*:\mathbb Q].
\]
$G_3$ denotes the mod-three image. The sign in $K_*$ acts **simultaneously** at 3 and 5. Any geometric isomorphism preserving the origin differs from another by $\pm1$, including CM outside the two special values. Therefore the stabilizer of a marked level-three class over $J$ is exactly the inverse image of $\{\pm I\}$, independent of basis, and it fixes $\zeta$ by determinant. Fixing the class forces fixing $j$. This proves the formula for the actual $M$, also explaining why the choice in (7) can be made once. Twists only multiply the representations by signs. Thus $M\subseteq K_*\subseteq k$, $f\le24a$, $n_*\le11520a$, and $[K_*:M]\le480$ by projection of the sign quotients.

Let $P_L(j)$ denote normalized finite pole support in any field $L$ containing $J$, and let $\mathcal H(j)$ be $1+\max(0,\text{right side of (4)})$. All data here can be obtained from the scalar $j$, torsion equations and the archimedean integral. The sharp uniform test for (3) at multiplier $C$ is precisely
\[
 \boxed{\ \mathcal H(j)\le C(2n_*)^{1000}\big(1+\delta_M+P_{K_*}(j)\big).\ } \tag{8}
\]
Indeed $S=P_k(j)$ and $dS\ge n_*P_{K_*}(j)$. Conversely over $F=K_*$ the residual representation is scalar sign. Twist by that quadratic character, trivial allowed. The result has full level 15 already over $K_*$, hence equality in the minimum. Every such curve admits a $3[0]$ embedding. This is an attained reduction of all the field, twist and marking quantifiers. In particular replacing $C$ by $2^b$ tests existence of one uniform $C_1$ subject to all caps. Special values already pass.

There is an exact local recipe for the support in (8). At $v(j)<0$ let $q_v$ be the Tate parameter obtained by inverting $j=q_v^{-1}+744+\cdots$, so $v(q_v)=-v(j)$. The completion of $K_*$ is $J_v(\mu_{15},q_v^{1/15})$. Indeed the local curve is a quadratic twist of the split Tate curve, and the split representation is upper triangular with final diagonal entry one, so its image meets the simultaneous signs only in the identity. The twist disappears in that quotient. Since $K_*/J$ is Galois, the pole contributes $\log Nv/(a e_v)$ for this extension's ramification index $e_v$. Off 15 one has $e_v=15/\gcd(15,-v(j))$ by taking roots of the unit over the maximal unramified field. At 3 and 5 retain the full local extension. This also explains why replacing normalized support by an unchanged sum over $J$ could alter the exact minimum.

**If the cap is pointwise in $D$.** The minimum for each $j$ is attained over $J$. If $-I\notin G$ or $G$ has a sign character nontrivial on $-I$, use (8) with $C=(2a)^b$. Indeed exactly in these cases a twist over $J$ has $k=K_*$. To kill the scalar kernel the twist must be trivial on the kernel of the original representation and cancel its scalar signs, which proves necessity too.

Otherwise every $J$-twist has $[k:K_*]=2$. Replace $n_*$ on the right of (8) by $2n_*$, $C$ by $(2a)^b$, and $P_{K_*}$ by
\[
 P_{\min}=\frac{1}{2n_*}\sum_{w(j)<0\ {\rm in}\ K_*} m_w\log Nw .
\]
Here $m_w=1$ if the scalar character over $K_{*,w}$ can be made ramified by multiplying by a restricted quadratic character of $J_v$ ($v$ below $w$), and $2$ otherwise. These are exactly the possible minimum sums of residue degrees in a quadratic algebra. This finite square-class test includes dyadic places. Conjugacy gives the same optimizing choice at every $w$ over a given $v$, since the residual action is central. Weak approximation realizes all chosen square classes in $J^\times$ simultaneously. Finally for any $D\ge2a$ the lower bound from (8) with $C=(2D)^b$ exceeds the achievable $J$ cost because $P_{\min}\le P_{K_*}$ and $2^b>2^{1000}$. This proves the pointwise statement without identifying the two minima.

**Why a universal uniform price is still an abc question [implication | unchecked | universal].** Conversely suppose (3) holds with one $C\ge1$ on all nonspecial curves under consideration. For $u\in E\setminus\{0,1\}$ take the Legendre curve, with $j=256(1-u+u^2)^3/(u^2(1-u)^2)$. Normalize $(X,Z)$ to local max one at $u=X/Z$. At finite places either $XZ(X-Z)$ or $X^2-XZ+Z^2$ is a unit, so the loss for the degree-six homogeneous pair is at most $8\log2$ globally at finite places. At infinity if the three linear factors have moduli at least $1/4$, their squared product is at least $4^{-4}$ as one has modulus one. Otherwise the quadratic has modulus at least $1/2$ by the triangle inequality, using $(X-Z)^2+XZ$ near $X=Z$. Hence $h(j)\ge6h(u)-16\log2$ and (5a) gives $h(u)\le4H+22$.

Every pole upstairs needs a contact, so $P_{K_*}\le P_J\le R_E+\delta_E$ by (2). Over $E$ the extension $EM/E$ has group inside $\mathrm{GL}_2(\mathbb F_3)/\{\pm I\}$ and is unramified outside contacts and primes above 6, by the Legendre discriminant and prime-to-residue good reduction. Thus $\delta_M\le\delta_{EM}\le\delta_E+R_E+\log6+\log24$. In detail the relative different exponent is at most $e_w-1+e_w v_v(e_w)$ after unramified base change, since the leading derivative term of an Eisenstein polynomial has that order and the other orders are distinct modulo $e_w$. Galois indices divide the extension degree, bounding normalized wild excess by its log. We get $1+\delta_M+P_{K_*}\le6(1+R_E+\delta_E)$ since $1+\log144<6$. From (8) and $a\le e$, (E) follows with
\[
 A'=25\cdot11520^{1000} C \le128\cdot15^{4000}C .                       \tag{9}
\]
The extra unit in 25 absorbs 22 since $C(2e)^{1000}\ge2^{1000}$. The special $j$ cases follow directly from the degree-six bound. For a non-CM-only premise this argument applies first to non-CM Legendre invariants. For pointwise caps one cannot suppress the $D$ dependence in this converse.

### 1.4 Removing the entire CM case

**PROVED-FULL [implication | unchecked | class].** Use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.GRH.generalized_riemann_hypothesis], *GRH:73–85* *(pinned Tier-1 external import)*. In fact $H\le2^{24}a^2$ for every CM $j$, enough for (3) with $C_1=1$ even discarding the support and different.

Write the order discriminant as $-q c_0^2$ with $-q$ fundamental. For the primitive quadratic character $\chi$ of conductor $q$ the disk about $21/20$ of radius $1/2$ is zero-free by GRH. On it $|L(s,\chi)|\le q|s|/\Re s<4q$ by partial summation of character sums bounded by $q$. At the center $L\ge1/\zeta(21/20)\ge1/21$ by the Euler product and integral test. Harnack for $\log(4q/|L|)$ at 1 gives factor $11/9$, so
\[
 L(1,\chi)\ge (4q)^{-2/9}21^{-11/9}\ge (64 q^{1/4})^{-1}
\]
using $4^2\,21^{11}<64^9$ and positivity on the real segment. The Dirichlet class number formula gives $h(-q)\ge q^{1/4}/256$. By the classical singular moduli theorem and ring class number formula (e.g. Cox, *Primes of the Form $x^2+ny^2$*, Theorems 11.1 and 7.24),
\[
 a=h(-qc_0^2)\ge h(-q)\varphi(c_0)/3\ge(qc_0^2)^{1/4}/2^{11}.
\]
The factor three bounds the unit index and $\varphi(c_0)^2\ge c_0/2$ follows prime by prime. All conjugates are integral singular moduli from reduced forms, with $\sqrt3/2\le\Im\tau\le\sqrt{qc_0^2}/2$. For $s_0=|\exp(2\pi i\tau)|<1/200$, $|E_4|\le1+240\sum n^4 s_0^n<3$ (sum from 1, numerator $s_0(1+11s_0+11s_0^2+s_0^3)$ over $(1-s_0)^5$). The inverse discriminant product excluding the initial power costs at most $\exp(24s_0/(1-s_0)^2)<2$. Thus $h(j)\le\pi\sqrt{qc_0^2}+\log54$ by $j=E_4^3/\Delta_{\rm mod}$. Apply (5a). This removes CM **without** assuming (1) or (E). Since singular moduli are integral, $S=0$ over $k$ in this case. The original forward arrow covers it even without GRH.

### 1.5 A weaker elementary field hypothesis and the Tier-1 attack

**PROVED-FULL [implication | unchecked | class].** A useful test with no torsion computations uses just $x=j/1728$ in $J$. For places over rational $p>3$ let $\rho_\infty$ count poles, $\rho_{0,3}$ positive orders of $x$ indivisible by three and $\rho_{1,2}$ positive odd orders of $1-x$, each with weight $\log Nv/a$. Put
\[
 W_o=1+\delta_J+\rho_\infty+\tfrac23\rho_{0,3}+\tfrac12\rho_{1,2}.
\]
Then
\[
 W_o\le1+\delta_M+P_M(j)\le W_o+\log144 .                             \tag{10}
\]
Indeed (6) gives $x=z^3(z^3+8)^3/(64(z^3-1)^3)$ and $x-1=(z^6-20z^3-8)^2/(64(z^3-1)^3)$. Off 6 the four zeros, six points over one and four poles including infinity stay distinct within and across fibres. The quadratic in $z^3$ has discriminant 432. All ramification is accounted for by $4\cdot2+6+4\cdot2=22$ in degree 12, also after reduction. Over the strict henselization a target contact of order $l$ with branch index $r=3,2,3$ gives ramification $r/\gcd(r,l)$, since the local parameter is an $r$th power times a unit with an $r$th root. Away from these fibres the lift is unramified, and adjoining $\zeta$ is unramified here. Thus the relative different contributes $1-1/e_v$ times the base weight and at poles $P_M$ restores the other $1/e_v$. Above 2 and 3 the same sum costs at most $\log6+\log24$ by the different bound in §1.3 and $[M:J]\le24$.

It suffices, just on non-CM $x$, to have
\[
 7+h(x)/12\le C(2a)^{1000} W_o .                                      \tag{11}
\]
Indeed $H\le7+h(x)/12$ and $(d/f)(1+\delta_M+S)\ge W_o$, with $f\ge a$. Conversely (8), (10) and (5a) force $h(x)\le152\cdot11520^{1000}(1+\log144) C(2a)^{1000}W_o$ since $h(x)\le24H+120+\log1728$. This locates the loss of the elementary version. Equation (8) retains the exact cut.

Use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc], *SH:9–63* *(pinned Tier-1 external import)*. For $(x,1-x,-1)$ we have $n=2$, $P=1$, no exceptional cut, radical exactly $R_J(x)$, tuple height at least $h(x)$. For $\epsilon=1/11$, cost exponent one, use first base $J$ and ratio degree one, then base $\mathbb Q$ and any fixed degree bound $B_0\ge a$. The charges are respectively zero and at most $\delta_J$. The cost factors are $a(1+\delta_J)$ and 1. Take nonnegative constants $C_*,C_{B_0}$ from these two uses.

Off 6, a zero of order $l$ costs at most $l/3+(2/3)\mathbf1_{3\nmid l}$ and a one contact at most $l/2+(1/2)\mathbf1_{2\nmid l}$. The product formula and $h(1-x)\le h(x)+\log2$ give
\[
 R_J(x)+\delta_J\le(5/6)h(x)+W_o-1+\log6+\tfrac12\log2 .
\]
Since $1-(12/11)(5/6)=1/11$, this yields
\[
 h(x)\le26W_o+11C_*a(1+\delta_J),\qquad
 h(x)\le26W_o+11C_{B_0}\quad(a\le B_0).                                \tag{12}
\]
Here $12(\log6+\frac12\log2)<26$. Consequently the single intrinsic set
\[
 \mathcal X=\{x\ne0,1:\ 1728x\ {\rm non\!-\!CM},\ h(x)>(2a)^{1000}W_o\}
\]
is finite. Indeed $(2^{1000}-26)a^{999}<11C_*$ bounds $a$, then $h(x)\le11C_{B_0}/(1-26/2^{1000})$ by the second inequality and Northcott applies. Outside this set (11) holds at $C=1$. With GRH and SH the **only remaining hypothesis** for the exact uniform (5) is (8) at $C=2^b$ on $\mathcal X$ alone, equivalently its finite maximum test (empty maximum zero). For pointwise (5) use the attained pointwise costs of §1.3 on the same set. Neither constant in (12) has a numerical value supplied by SH. This argument uses no moduli-space exceptional-locus estimate.

### 1.6 Independent quadratic test, with the full support identity

**PROVED-FULL [implication | unchecked | class].** Let $K_2=\mathbb Q(u)$ be quadratic with $N_{K_2/\mathbb Q}u=1$, $u\ne\pm1$. This includes nonintegral elements and imaginary fields. Write $u+u^{-1}=a_0/b_0$ in lowest terms, $b_0>0$, and put
\[
 A_0=2b_0-a_0,\quad B_0'=2b_0+a_0,\quad g_0=\gcd(A_0,4)=\gcd(A_0,4b_0),\qquad
 w=-\frac{(u-1)^2}{4u}=\frac{A_0}{4b_0},\quad
 1-w=\frac{(u+1)^2}{4u}=\frac{B_0'}{4b_0}.
\]
The primitive signed triple is $(A_0,B_0',-4b_0)/g_0$. Let $\ell$ be its log maximum modulus, $U=\max(|u|,|u|^{-1})$ at either embedding. The primitive polynomial $b_0 X^2-a_0X+b_0$ gives $2h(u)=\log(b_0 U)$ by Mahler measure. Since $\max(4b_0,2b_0+|a_0|)$ is between $b_0U$ and $4b_0U$,
\[
 2h(u)-\log g_0\le\ell\le2h(u)+\log(4/g_0).
\]
The triple maximum matters when $w<0$.

Write $\alpha_p=v_p(A_0)$, $\beta_p=v_p(B_0')$, $d_2=v_2(\mathrm{disc}\,K_2)$, and $r_2=\mathbf1_{2\mid b_0A_0}/e_2$ for the absolute ramification index $e_2$. Put $R=R_{K_2}(u)$. The exact transfer is
\[
\begin{aligned}
 R&=\sum_{\substack{p>2\\p\mid b_0 A_0}}\left(1-\tfrac12\mathbf1_{\alpha_p\ {\rm odd}}\right)\log p+r_2\log2,\\
 R_{\mathbb Q}(w)&=R+\delta_{K_2}
 +\sum_{\substack{p>2\\p\mid B_0'}}\left(1-\tfrac12\mathbf1_{\beta_p\ {\rm odd}}\right)\log p
 +(1-r_2-d_2/2)\log2.                                                   \tag{13}
\end{aligned}
\]
Indeed the three odd supports are disjoint. A prime dividing $b_0$ forces opposite nonzero orders at a split pair since the trace has a pole and the norm is one. Otherwise $u$ is a unit and $u\equiv1$ at any place exactly when the trace reduces to 2, by the double root, including at 2. Likewise $-1$ corresponds to $B_0'$. Ramification at odd $p$ is equivalent to odd valuation of $a_0^2-4b_0^2=-A_0B_0'$. An all-place hit weighs $1/e_p$ times $\log p$, and each odd ramified prime contributes half its log to $\delta_{K_2}$. At 2 the primitive rational triple always hits, since three odd integers cannot sum to zero. These facts prove (13) with no unspecified dyadic loss.

The extra odd sum is at most $\frac12\log|B_0'|-\frac12\beta_2\log2\le h(u)+\log2-\frac12\beta_2\log2$ by bounding each coefficient by $\beta_p/2$. If $2\mid b_0A_0$ then $1-r_2-d_2/2\le0$ by the different bound, and $g_0\mid B_0'$ implies $(1-\eta)\log g_0-\frac12\beta_2\log2\le\log2$. Otherwise $g_0=1$ and the dyadic correction is at most $\log2$. In either case
\[
 R_{\mathbb Q}(w)+(1-\eta)\log g_0\le R+\delta_{K_2}+h(u)+\log4 .          \tag{14}
\]

Use [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound], *RA:21–28,59–64* *(pinned Tier-1 external import)*. For $0<\eta<1/2$ set $N_0=\lceil64000/\eta\rceil$. The successive integers are $2^{N_0}$, $2^{2^{50N_0}}$ and $T_\eta=2^{2^{3\cdot2^{50N_0}}}$. Permute and change overall sign to get a positive sum with coprime summands and $\log c=\ell$. Its radical includes exactly the primes of $R_{\mathbb Q}(w)$. At $\ell\ge T_\eta$, $(1-\eta)\ell<R_{\mathbb Q}(w)$, so (14) yields the first bound below. At $\ell<T_\eta$ use the height comparison alone. By (2), for **every** $E\supseteq K_2$,
\[
 \boxed{\ h(u)\le\max\left(\frac{R_E(u)+\delta_E+\log4}{1-2\eta},
                             \frac{T_\eta+\log4}{2}\right).\ }           \tag{15}
\]
There is no exceptional set in (15). One may set $\eta=1/32$, giving coefficient $16/15$, or minimize RA's threshold by $\eta_*=64000/128001$, giving $N_0=128001$, $50N_0=6400050$, coefficient $128001$. Thus (E) holds on the entire family with $A=T_{\eta_*}/4^{1000}$ since $e\ge2$ and $T_{\eta_*}/2>128001\log4$. This multiplier exceeds the proposed $A$ of §1.1.

More precisely, (E) with the **proposed** $A$ on this family is equivalent under RA to a bounded arithmetic test. The first branch already suffices since $128001\log4<A\cdot4^{1000}$. By (2) consider only $E=K_2$. In the remaining branch $\ell<T_{\eta_*}$ forces $b_0<3^{T_{\eta_*}}$ and $|a_0|<4\cdot3^{T_{\eta_*}}$ from the primitive maximum. Keep only coprime pairs with nonsquare discriminant. Check $h(u)\le A\cdot4^{1000}(1+R+\delta_{K_2})$ from (13) and Mahler measure. This is a terminating finite test in principle. Equality would make the exponential of a nonzero integer algebraic, since all log arguments are positive algebraic and all log coefficients rational. Thus certified approximations separate the sides. No such enumeration was run.

**Use in the elliptic price.** At the level coordinate (6), apply (15) over $M$ directly. The first branch with $\eta_*$ pays $H\le(2d)^{1000}W$ by $H\le9+h(u)$, $R_M\le(d/f)S+\frac12\log3$ and $d\ge f\ge2$. The second pays $H\le9+(T_{\eta_*}+\log4)/2$. At $x=j/1728$ itself quadratic norm-one, instead take $\eta=1/32$. The first branch leaves $(15/16-5/6)h(x)=(5/48)h(x)\le W_o-1+\log6+\tfrac12\log2+\log4\le4W_o$. The second gives $h(x)\le(T_{1/32}+\log4)/2$. If the norm-one parameter is in **Legendre** position, its $j=256(a_0/b_0-1)^3/(a_0/b_0-2)$ is rational by inversion invariance. Use RA directly at the rational $x$ outside $0,1$ with $\eta=1/32$. Above threshold the margin is $31/32-5/6=13/96$, with right side at most $W_o-1+\log6+\frac12\log2$, and below it $h(x)<T_{1/32}$. All three readings therefore pay $H\le T_{1/32}(2d)^{1000}W$.

**Which budget this buys.** For all allowed $\eta$, $\log_2 T_\eta\ge2^{3\cdot2^{6400050}}>b+20000$. Thus the explicit intercept alone does not give $C_1\le2^b$, even after dividing by $4^{1000}$. At a given record one can use the first branch, or check that the second fits its actual budget. For the weaker numerical step CP:18–21 the multiplier $T_{1/32}$ already suffices at every $D$. Indeed $\log_2 T_{1/32}=2^{3\cdot2^{102400000}}<A_4(4)$, so $2^{33}(1+A_4(4)+1006\cdot17)<A_4(5)\le A_{32}(1)$. This distinction avoids an inference from the larger printed exponent back to (3).

### 1.7 The precise multiplier test and what is sharp

**PROVED-FULL [equivalence | unchecked | class].** In N:111–120 the evaluations at $0,1,\infty$ are $(b_0,A_0,b_0)$, with $h_3=\log\max(b_0,|A_0|)$. The minimum $L_0$ of the largest modulus of the three **nonzero** integer multipliers in a zero relation is
\[
 L_0=\max(b_0,\lceil |A_0|/2\rceil),\qquad
 \text{except }L_0=2\text{ if } b_0=|A_0|=1.
\]
The middle multiplier is $k b_0$ for a nonzero integer $k$, and the outer two sum to $-k A_0$. Take $k=1$ and split as evenly as possible, using $1,-2$ or their negatives for a unit sum. A unit sum is impossible with both outer moduli one. Thus $N_\eta(u)$ is equivalent to
\[
 (1-\eta)(2h(u)-h_3)+3\log L_0\le 2\eta h(u)+4^{100}.                   \tag{16}
\]
Since $b_0U\le4L_0$ and $\max(b_0,|A_0|)\le4b_0U$, (16) implies $(6-2\eta)h(u)\le4^{100}+(4-\eta)\log4$. Only finitely many quadratic norm-one elements can pass, whereas (15) covers all of them. The degenerate $u=\pm1$ make $w=0,1$ respectively and are excluded.

For either root of $X^2-NX+1$ with $N\in\mathbb Z$, $|N|>2$, the field is quadratic since $N^2-4$ lies strictly between $(|N|-1)^2$ and $N^2$. We have $w=(2-N)/4$ and $2h=\log((|N|+\sqrt{N^2-4})/2)\in[\log(|N|-1),\log|N|]$. In particular $N>\exp(4^{102})$ fails (16) for all $0<\eta<1/2$. The cases $N=0,\pm1$ give roots of unity of height zero, and $N=\pm2$ give the excluded repeated roots.

**PROVED-FULL [counterexample | unchecked | class].** The coefficients of $R$ and $\delta$ in the limit of (15) are individually sharp, allowing an arbitrary fixed additive constant and any fixed nonnegative coefficient on the other term.

* Fix an odd prime $p>3$ and $N=2+p^{2n}$, $n\ge1$. Then $R=\log p$ by (13), $h=n\log p+o(1)$ and $K_2=\mathbb Q(\sqrt{p^{2n}+4})$, so $\delta_{K_2}\le\frac12\log(4(p^{2n}+4))=h+O(1)$. Every coefficient below one on $\delta$ fails. In particular the discriminant-free conclusion N:(7) itself fails on the unrestricted norm-one family at any fixed $\eta$. For example take $p=5$, $n>\big(\log5+T_\eta+4^{100}\big)/((1-2\eta)\log5)$. In (6) these $u$ also give genuine non-CM examples, since reduction $u=1$ above $p$ forces a pole.
* In $\mathbb Q(\sqrt2)$ put $v=3+2\sqrt2$, $u=v^{2n}$ and $v^n=s_n+t_n\sqrt2$ with positive integers $s_n,t_n$. Then $N-2=8t_n^2$, $R\le\log(2t_n)\le n\log v=h(u)$, and $\delta$ is fixed. Every coefficient below one on $R$ fails. This proves sharpness of the limiting slopes, without claiming the limiting inequality with a fixed additive constant.

### 1.8 Satisfiers, excluded cases and boundary controls

**Paper witnesses [theorem | unchecked | instance], exec: false.** In (6) take $z=2$. Then $c=7/192$, $j=884736/343$ is nonintegral, $M=\mathbb Q(\zeta)$, $\delta_M=\frac12\log3$ and $u=1/(\zeta-1)$. Its polynomial is $3X^2+3X+1$, so $R_M(u)=(\log3+\log7)/2$ by the numerator of $1-u$ and the denominator of $u$. The level-three field of this rational flex model equals $M$, since both ordinates above $X=-4c$ are already there. At 7 the reduced equation has tangents $y=0,-x$ and discriminant order 3. Its Tate inertia has order five on level five.

At 11 the point count 18 gives trace $-6$, Frobenius discriminant $-8$ nonsquare mod 5. Thus mod five is irreducible and contains a transvection. Two conjugate transvections with distinct fixed lines give both elementary subgroups by powering, hence $\mathrm{SL}_2$, and the cyclotomic determinant gives $\mathrm{GL}_2$. The unique quadratic subfield is $\mathbb Q(\sqrt5)$ by determinant (elementary matrices of odd order have no sign). Therefore $K_*=k$ has degree $2\cdot480=960$ and $S=\log7/5$ by inertia. A rational point of order three excludes simultaneous $-I$. This passes (3) at $C_1=1$ by (5a), also with polarization $3$ times the canonical class. At $z=1$ the cubic is singular. At $z=0$ one obtains $j=0$, covered separately.

**Opposite sign case [theorem | unchecked | instance], exec: false.** Take the rational Legendre parameter 11. The only poles are 5 and 11, both of order two. At 11 the equation is multiplicative ($c_4$ a unit), so Tate inertia gives the product of the two transvection groups on 3 and 5 by coprimality. At 7 the count 8 gives trace zero, $-28$ nonsquare mod both. Conjugating each separate transvection as above gives the product of special linear groups. The determinant is onto by cyclotomy, so $|G|=23040$, $f=24$, $n_*=11520$. No sign character sees $-I$ since it belongs to the subgroup generated by odd-order elementary matrices. Every rational twist has $d=23040$. This excludes automatic attainability of $n_*$ over $J$.

For detail, at 5 the multiplicative curve splits over an unramified extension. Over the maximal unramified field the Tate parameter has order two. The elements $q_5^{1/3},\zeta_5,q_5^{1/5}$ have degrees $3,4,5$ respectively for that parameter $q_5$ and a primitive fifth root $\zeta_5$ (valuation for the radicals, cyclotomy for the root of unity). These coprime degrees give index 60. At both poles inertia fixes a nonzero 3-vector and thus misses $-I$. Consequently $P_{K_*}=\log5/60+\log11/15$. Quadratic twisting can add ramification over $K_*$ at 11 but cannot at 5, since the respective absolute indices are odd and even and the primes are odd. Indeed over an odd local field a quadratic radical ramifies exactly at odd order. Twisting by 11 attains $P_{\min}=\log5/60+\log11/30$.

**Quadratic boundaries [theorem | unchecked | instance], exec: false.** In $\mathbb Q(\zeta)$ take $u=(3+\zeta)/(3+\zeta^2)$. This nonintegral norm-one element has trace $11/7$, $w=3/28$, $R=\log7+\frac12\log3$ and $\delta=\frac12\log3$. The missing odd contribution is $\log5$ and the dyadic correction is $\log2$, giving $\log210$ in (13). The evaluations $(7,3,7)$ admit $(1,-7,2)$ and $2h=\log7$, so $N_{1/32}$ passes. In (6) the resulting $z$ has a pole over 7, hence $j$ is non-CM. For $N=3,4,6$ the respective field discriminants are $5,12,8$, $R$ equals $0,\frac12\log2,\frac12\log2$ and the corrections in units of $\log2$ are $1,-1/2,-1$. At $N=6$, $w=-1$ has scalar height zero but triple height $\log2$. The trace $9/2$ gives discriminant 65, split 2 and zero correction. A quadratic of norm $-1$, e.g. $1+\sqrt2$, need not have rational $w$.

**EXACT-COMPUTED [theorem | unchecked | finite_test], exec: true.** Ran the following inline with `python3 -B -`. The first two outputs give fibre sizes $(2,0,1,2,2,2,2,0,2,2,2)$ and $(1,1,0,2,1,0,2)$ plus infinity. In input order the last five rows have polynomial discriminants $-75,5,12,32,65$, contents $1,1,2,4,1$, $w=3/28,-1/4,-1/2,-1,-5/8$ and minima $7,2,1,2,3$. The box proves those minima since each attained maximum lies inside it. This checks residues, rational arithmetic and these small relations only. It does not compute local fields, certify Galois images, evaluate the enormous thresholds, verify an import or decide any universal inequality.

```python
from fractions import Fraction as Q
from math import gcd
for p,flex in [(11,True),(7,False)]:
    b=7*pow(192,-1,p)%p
    def f(x,y):
        return y*y+x*y+b*y-x**3 if flex else y*y-x*(x-1)*(x-11)
    ns=[sum(f(x,y)%p==0 for y in range(p)) for x in range(p)]
    print(p,ns,1+sum(ns))
for a,b in [(11,7),(3,1),(4,1),(6,1),(9,2)]:
    s=2*b-a
    w=Q(s,4*b)
    L=min(max(abs(i),abs(j),abs(k)) for i in range(-8,9) for j in range(-8,9)
          for k in range(-8,9) if i*j*k and b*(i+k)+s*j==0)
    print(a,b,a*a-4*b*b,gcd(s,4),w,1-w,L)
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

**OPEN [conjecture | unchecked | class], exec: false.** The archive clause, the proposed numerical (E) without that clause, and the unrestricted numerical (3) remain open here. SH on the same triple with base $E$, ratio degree one, $\epsilon=1$ and cost exponent one already gives $h\le2R_E+C e(1+\delta_E)$ with a single unspecified $C$. Even $C\le2^{b+998}$ would suffice via (7) and the factor four, since $(2e)^{1000}/e\ge2^{1000}$. SH does not state this inequality for its witness. Equations (8) and (12) avoid insisting on it. The remaining finite maximum is not evaluated. For rational $x$ in $\mathcal X$, RA with $\eta=1/7$ at $\ell=\log\max(|\mathrm{num}(x)|,|\mathrm{den}(x)|,|\mathrm{den}(x)-\mathrm{num}(x)|)$ in reduced coordinates gives the explicit restriction $\ell<T_{1/7}$. Otherwise $(6/7-5/6)h(x)=h(x)/42\le W_o-1+\log6+\frac12\log2$, contradicting the defining inequality of $\mathcal X$. The CP counting and original-model implications would require their own premises and verification if used beyond the requested numerical comparison.

**GAP | cheapest falsifier | escape.** On $\mathcal X$ compare $\mathcal H(1728x)/((2n_*)^{1000}(1+\delta_M+P_{K_*}))$ to $2^b$ for the uniform assertion, or use the pointwise minimum above. Start with $a=1$ and $D=1$ for the pointwise version. Discard immediately by $7+h(x)/12$ and (10)–(11), before computing level 15. A single above-cap lower bound from (4) at the attained minimum kills that price only. Conversely an explicit bound on the SH constant as above or pricing every surviving scalar suffices. For norm-one level coordinates the only possible gap after (15) is the explicit finite interval with $\ell<T_{\eta_*}$ and $9+h(u)$ above the actual budget. No claim of feasible exhaustive search.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED [counterexample | unchecked | class], exec: false.** Norm one neither implies $N_\eta$ nor permits deletion of $\delta$ from the recovered height bound, by §1.7. The extra $-1$ support is real even for $N=3$ where $R=0$ and $w=-1/4$. Also $K_*$ need not be achievable as the full division field over the minimal $j$-field, by §1.8. Neither example refutes an arrow requested here. The RA threshold comparison is a limit of that estimate, with no lower bound on the true optimal constant.

Proposed erratum inline only, as a guard on extensions of [N:111–120](astra63_w23_w3_sep_price5.md#L111-L120) and [CP:97–104](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L97-L104). **QUALIFIED [unchecked]**. The norm-one quotient gives (15) with the field different. $N=2+5^{2n}$ has bounded $R$ and unbounded height. The RA intercept fits the larger printed exponent comparison but does not by itself pay the $g=1,D=1$ cap of (5). No change proposed to the original restricted statements.

## 5. DO-NOT-REDO & KILL CRITERIA

If $F$ is enlarged, retain the actual degree and sum of residue degrees. If a twist argument uses two independent signs at level 15, reject that field identification. If the numerical test uses an unnamed SH witness, stop at finiteness. If a quadratic transfer omits the $B_0'$ support or the dyadic correction, test $11/7$ and $N=6$ before continuing. If (8) fails, the uniform sufficient price fails, with no automatic conclusion on L.

The report digest below uses the complete UTF-8 file with just its own 64 hex digits replaced by 64 ASCII zeros, including the final LF.

```yaml
completion_record:
  proved: "[implication | unchecked | universal] AF third clause at zero gives (E) at the proposed A. [implication | unchecked | class] (E) pays (5) for every elliptic input at 4A within the cap. [equivalence | unchecked | class] Attained scalar field tests. GRH pays CM and SH leaves finitely many intrinsic scalars. RA gives (15) for every norm-one quadratic, with sharp limiting coefficients."
  open_assumptions: "AF at zero remains open. No numerical maximum on the non-CM survivors. Conditional paper uses [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.GRH.generalized_riemann_hypothesis], [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc] and [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] in their stated scopes. No kernel replay."
  hunches: "none"
  refuted: "Norm one sufficing for the multiplier test or its discriminant-free bound. Universal attainment of the signed level field over the minimal j-field."
  do_not_redo: "Keep simultaneous signs, the dyadic correction and the extra minus-one contact. Do not spend an unspecified finite maximum or the larger Ackermann budget on (5)."
  gate_c_delta: "0/6 anchors, 0/41 files. Gate D also unchanged."
  research_leverage: "HIGH — one attained test per j, separation of the two caps, all CM removed under GRH and sharp quadratic support costs."
  audit_needed: "Review (4) normalization, simultaneous sign descent and local twisting, tame branch calculation, GRH bound, (13) dyadic term and both integer comparisons independently."
  next_attack: "Bound the intrinsic exceptional maximum in (8) by an explicit upper bound for the SH degree-one relative cost or a direct bound on its surviving scalars."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_field_price_elliptic.md 12abe443608656d78715afb6974b276298c93776255743312a1310debf23a333"
```
