# Wave 20 · Common abscissae, a fixed quartic and a wild cubic orbit

**Lane 3 · Research pin `b29ce42dd2027cff1ba1e4ce26c8e29f76f511b0` · Paper arguments and exact finite computations.**

* **R-W:** yes for the specified fixed centre orbit. With the centre allowed to vary, **no** for a single tame quadratic, even if one also keeps the original spectrum. There is a pair over the *same field*, with the same depth tree and jumps `(1,10)` versus `(4,7)`. For the one-orbit class (1), **four is the minimum single tame probe degree** that always recovers both jumps without marking the centre.
* **Transport:** the generic minimum four checks out. No point-height leakage in the lift discriminant, **including nonintegral parameters**. The all-field Mordell inequality on **one fixed plane quartic** implies the printed degree-five all-field Mordell inequality on the moving models, with room to spare. The field-uniform premise is essential to this argument. Field abc and Vojta also give explicit family bounds, with different budgets.
* **Incidence:** Carbon's genus is the normalization genus; the discriminant sign is reversed. The joint triple exponent really is **5/2** from pair stars, and is already unconditional by line incidences. It is not a two-fold balanced exponent. The direct large-subset transfer gives **9/8**, and the simultaneous sum/ratio anchor gives three-set loss **9/10**, both below the unconditional standard in strength. A genuinely general-type two-label surface exists, even with a rational section on the good open. Varying the j-invariant alone proves neither general type nor uniform count.

### Source custody and conventions

*Archive* *(private archive)*: 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The container was pinned by those bytes, not assumed tracked. All 41 regular members matched the corresponding blob IDs of source tree `8c3d5478ea29beb686fda26c93088e09b2f1e045` under the research pin. The named Carbon, Twin A (including the five scripts), Frontier 15 and ledger inputs were checked against the pin, not a moving branch tip. The requested filename `fable_w19_audit_6p2_and_blind_afb9997.md` is **absent** there; the matching audit by title, blind pin and calculation is [Fable, §§1–2.1](../wave-19/fable_audit_w19_6p2_four_chasms.md#L106-L136), blob `1e1832f8a5bf702d3076695b06bb7dd2749ae7f6`. [Cluster-7 calibration](../wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L93-L114) is used separately. `Name.lean:lines` always means **`statements_only/Name.lean` inside that tar**, not a theorem body. No proof assistant, compilation or kernel check. [Verifier](astra63_w20_twofibre_degree4_rw_check.py) §B4.

## List B — proved results, conditional implications and finite certificates

### B1. The wild test, before splitting the centres

[Precise R-W](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L120) · [Separated argument and non-example](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L478-L520) · [Original scripts](../persistent/twin_a_astra63_cleanroom/scripts/multitail.py) and [single disc](../persistent/twin_a_astra63_cleanroom/scripts/wild.py). We keep the intersections of **stable** lattices, not the lattices of a chosen singular equation or the invariants of a special fibre.

#### B1.1. Statement and decoder

Use a finite extension $F/\mathbb Q_3$, $v(3)=1$, $e=e_F$, uniformizer $\pi$. Let $b_i$ be the three roots of $b^3+U b+V/3=0$ with $U,V$ units of $F$, permuted transitively by wild inertia. Take $a_i=9b_i$, $M=F(b_1)$ and inner roots $t$ of $t^3+u t+v_0/3=0$, with $u,v_0$ common units in $F$. Study the smooth completion
\[
 y^2=(1+x^2)\prod_{i=1}^3\big[(x-a_i)^3+3^8u(x-a_i)+3^{11}v_0\big].                 \tag{1}
\]
This includes the exact R-W centre $U=V=1$. Write $C>0$ for the centre break over $F$, $J\ge0$ for the inner break over the **centre splitting field** (zero denotes unramified). Equivalently they are half-Swans of the respective trace-free root permutations. A nonzero break $j$ gives Artin conductor exponent $2+2j$; the unramified exponent is zero. These definitions refer to permutation representations; §B1.7 separately computes the whole Jacobian for the pair.

For a tame extension of ramification index $m$, put
\[
 E=me,\qquad r=\lceil m C/3\rceil,\qquad l=\lceil m J/3\rceil .
\]
**Spectrum theorem.** The elementary lengths in uniformizer units of the extension, omitting zeros, are
\[
 \boxed{\quad E-r,\qquad E-\lfloor(l+i)/3\rfloor\quad(i=0,1,2).\quad}                 \tag{2}
\]
Here $L_j$ is the space of ground-rational $j$-forms integral on a stable extension and $T=\operatorname{tors}\operatorname{coker}(\operatorname{Sym}^2 L_1\to L_2)$. In particular $\operatorname{length}T=4E-r-l$. For $m=2$ and known $C$, set $l=8e-\lceil2C/3\rceil-\sum\text{lengths}$. Return $J=0$ for $l=0$, otherwise $\lfloor(3l-1)/2\rfloor$. This uses $3\nmid J$ if positive. Root labels and independence of the two splitting fields are unnecessary.

**A coarse inverse without centre information at degree 32.** Take a totally ramified tame extension, e.g. a tower adjoining a 32nd root of a uniformizer. All four lengths are positive since $C\le e$, $J\le3e$. Subtract each length from $32e$. Three defects have diameter at most one and each differs from $32J/9$ by less than one; the remaining $r$ differs from $32C/3$ by less than one. Since $J\ne3C$, the latter is isolated by distance greater than one ($32/9-2>1$). Read it off, let $l$ be the sum of the other three and return $(\lfloor3r/32\rfloor,\lfloor3l/32\rfloor)$. This uses only the two nondivisibility conditions, not the compositum relation below.

#### B1.2. Local approximation input

For either cubic over a local base of absolute index $e_0$, the three roots have value $-1/3$ and differences of value zero: translating at a root gives a quadratic for the other differences with integral coefficients and unit constant. The discriminant $-4U^3-3V^2$ (or its inner analogue) is a unit. After at most an unramified quadratic the splitting field is trivial or cyclic cubic. Define the loss $w$ as minus the best approximation valuation from the base, capped above in precision at zero. Unramified extension does not improve it: the negative digits of any sufficiently close unramified approximant, up to the precision in question, are fixed because the conjugate roots differ integrally. Remove those digits successively in a base uniformizer. In the unramified case this gives $w=0$; in the ramified case an integral difference with a base approximant would force the inertia differences into the maximal ideal.

In the cyclic ramified case subtract a best approximant. The translated root $z$ has integer upstairs order $-j=-3e_0w$ with $3\nmid j$ (otherwise remove its leading residue). For $-dj+3n=1$, $d\in\{1,2\}$, $z^d\pi_0^n$ is a uniformizer. For a nontrivial inertia element the quotient of its conjugate by itself minus one has upstairs order $j$, by the unit root difference. This computes the sole break $j$, and $0<j\le e_0$. A tame extension of index $m$ multiplies the break by $m$: after unramified extension the translated value still lies outside the new base group because $3\nmid m j$. The exact argument also applies over $M$ (absolute index $3e$), since the centre splitting field over $M$ is unramified. Thus the two losses in (1) are $C/(3e)$ and $J/(9e)$. In particular $M/F$ is totally ramified of degree three. This is the approximation lemma of [Twin A §08](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L239-L247) with the different base for the second application made explicit.

#### B1.3. Stable components and the three tests

It suffices to prove (2) at $m=1$ and then change base. There are eleven distinct finite branch points and infinity, so genus five. The nine roots in the main cluster have three distinct subdiscs: between subdiscs the depth is 2, within one it is 4. Indeed the roots are $9b_i+81t_j$; the offsets have value $11/3$. With $\eta=dx/(2y)$ use the following generic valuations over a sufficiently large stable field:

| component | chart | $v(y)$ | order of $\eta$ |
|---|---|---:|---:|
| exterior | $x$ | 0 | 0 |
| middle | $x=9(b_1+Z_0)$ | 9 | $-7$ |
| each inner | $x=9b_i+81(t+Z_0)$ | 12 | $-8$ |

Here the variable of each chart is a Gauss unit. For example the inner square has order $3\cdot4+6\cdot2=24$. On the exterior, stripping squares gives $Y^2=x(1+x^2)$ in the residue field; on the middle the three distinct residues of $b_i-b_1$ have multiplicity three before stripping squares. Each inner reduction is, up to a nonzero scalar, $Y^2=Z_0^3+\bar u Z_0$. They give five elliptic components. On the annuli between these discs the enclosed root counts are 9 and 3, both odd. After extension the units are squares there (factor out constants and use the square root on principal units); each lifts to one annulus of half the depth difference. Thus the four edges have thickness 1 in the normalized valuation. Equivalently take the separating marked line and its tame double cover: each vertex has four branch directions and each of these edges is ramified. This is already a stable tree of genus five, with no residual genus or cycle. Subdivision does not add a pole test: in logarithmic annulus frames the polynomial Gauss order is a minimum of affine functions plus an affine function. Horizontal regularity and nonnegative orders at these components suffice by normality and invertibility of the dualizing sheaf.

In degree one write $P(x)\eta$, $\deg P\le4$. In degree two work **only** in the generic product span $P(x)\eta^2$, $\deg P\le8$; this is rank nine since all powers occur. Intersecting with $L_2$ first gives precisely the saturation needed for torsion. The other three generic directions contribute no torsion to this calculation.

#### B1.4. An integral frame over the nonsplit base

Choose $c\in F$ best for $b=b_1$ and put $Z=x/9-c$, $\beta=b-c$, $H(Z)=(Z+c)^3+U(Z+c)+V/3$. Then $v(c)\ge-1/3$, $v(\beta)=-C/(3e)$, $H'(\beta)$ is a unit. Expand
\[
 q(Z)=3^{-7j}P(9(Z+c))=q_0(Z)+Hq_1(Z)+H^2q_2(Z),\quad \deg q_i<3,
\]
using only terms of total degree at most $4j$. Identify each digit with its value at $\beta$. Write $R=\mathcal O_F$, $O=\mathcal O_M$, $\mathfrak m=\mathfrak m_M$ and
\[
 a_i=\lceil i C/3\rceil\quad (i=0,1,2)\quad\text{in the following digit formulas only}.
\]
The middle condition is exactly $q_i(\beta)\in O$ for every digit. Indeed $H(\beta+Z_0)$ is monic integral and reduction by it preserves Gauss integrality, so each translated digit must be integral. Conversely, in a digit the three monomial values have distinct valuation fractions modulo $1/e$, hence evaluation integral is exactly membership in $\bigoplus_{i=0}^2 R\pi^{a_i}Z^i$. This implies integrality of every translated coefficient. The same argument for $\mathfrak m^l$ replaces $a_i$ by $\lceil(l+iC)/3\rceil$.

Exterior integrality says $v([Z^n]q)\ge2n-7j$; the change by $c$ preserves this weighted test since $v(c)>-2$. The middle test already implies all but the top bound: $H$ has nonconstant coefficients integral and constant of value at least $-1$, so for $j=1$ lower coefficients have value at least $-1$; for $j=2$ they have value at least $-2$ and the degree-seven coefficient is integral. The top bounds are 1 and 2 respectively.

On the inner chart $Z=\beta+9(t+Z_0)$ the displacement has value $5/3$. For degree one the condition is therefore $q_0(\beta)\in3O$. Consequently, suppressing the form factor,
\[
 L_1:\qquad q_0\in3O,\qquad q_1\in R+3RZ,\qquad q_2=0 .                  \tag{3}
\]
For degree two the constant test modulo value 2 is
\[
 v\big(q_0(\beta)+9t H'(\beta)q_1(\beta)\big)\ge2.                        \tag{4}
\]
Indeed the unreduced first-order test initially includes $9t q'_0(\beta)$. It forces $v(q_0(\beta))\ge5/3$; distinct valuation fractions then give $v(q'_0(\beta))\ge5/3$, so the omitted term disappears. Conversely (4) already forces the same bound. All higher terms and the variable displacement are integral at that threshold. Conjugacy and unit root differences make one test sufficient for all tails, even for coincident splitting fields.

Take $s_*$ best for $t$ over $M$, to precision at most zero. By the loss lemma (4) permits precisely $q_1\in\mathfrak m^l$, $l=\lceil J/3\rceil$: divide by $9H'(\beta)q_1(\beta)$ when nonzero. The necessary and sufficient digit description of the saturation is
\[
 q_1\in\mathfrak m^l,\qquad q_0\equiv-9s_*H'(\beta)q_1\pmod{9O},\qquad
 q_2\in R+\pi^{a_1}R Z+9R Z^2 .                                        \tag{5}
\]
The correction is an integral digit, by evaluation, even though $s_*$ need not be integral.

The product of (3) has **independent** digits
\[
 9O,\qquad 3O,\qquad R+3R Z+9R Z^2.                                  \tag{6}
\]
For sufficiency multiply the constant 3 by the first block, $H$ by the first block, and take the three pairwise products (including squares) of $H,3ZH$. For containment the carry on multiplying two degree-at-most-two integral digits has degree at most one. Its linear coefficient is the product of the quadratic coefficients, divisible by $\pi^{2a_2}$, and its constant is integral (division uses only the quadratic coefficient of $H$ here). Thus it evaluates integrally. In a mixed product the carry to $q_2$ is only a constant. The remainders evaluate to the products in $O$. This proves (6), not just equality of determinants.

In (5) the correction vanishes modulo $9O$ on $3O$. Dividing by (6) now gives the actual $R$-module
\[
 T(F)\simeq \mathfrak m^l/3O\ \oplus\ \pi^{a_1}R/3R .                    \tag{7}
\]
Since $\pi O=\mathfrak m^3$, the successive $\pi$-layers of the first quotient have dimensions $\min(3,\max(0,3e-l-3j))$, starting at $j=0$. These give exactly the three floors in (2). This is the extra centre summand and the restriction of scalars missed by applying separated-tail Hermite interpolation directly.

#### B1.5. Exact families and collision

For the specified $F=\mathbb Q_3$, $U=V=1$, $C=1$. Take $\lambda=\pm1$ congruent to $v_0$ modulo 3. Evaluating the inner cubic at $\lambda b$ gives $\lambda(u-1)b+(v_0-\lambda^3)/3$. For $u\equiv1$ this is integral, so $J=0$. Otherwise it has valuation $-1/3$, the error has valuation $-1/9$ and cannot be improved in $M$, so $J=1$. For these alternatives the quadratic spectra are respectively **$(1,2,2,2)$** and **$(1,1,2,2)$**. This settles the question of [§18](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L520) for every common unit pair, not just the samples.

Now let $F=\mathbb Q_3(\rho)$, $\rho^6=3$, and keep (1) with $U=u=1$. Use the following **two explicit curves** (the product in (1) is the norm from the cubic centre field).

| case | $V$ | $v_0$ | $(C,J)$ | $T(F)$ | every ramified quadratic | tame index 4 |
|---|---|---|---|---|---|---|
| A | $1+\rho^4+\rho^5$ | $1+\rho^2$ | $(1,10)$ | 4,5,5,5 | 9,10,10,11 | 19,19,20,22 |
| B | $1+\rho^2$ | $1+\rho$ | $(4,7)$ | 4,5,5,5 | 9,10,10,11 | 18,20,21,21 |

Here use $\operatorname{ord}(\rho)=1$. With $c=-\rho^{-2}$, $H=Z^3-\rho^4 Z^2+(1+\rho^2)Z+\gamma$ where $\gamma$ is $\rho^{-1}$ or $\rho^{-4}-\rho^{-2}$. Thus $\operatorname{ord}\beta=-1/3,-4/3$ respectively, proving wild cubic transitivity and the centre breaks. For the inner cubic use approximants
\[
 s_A=c+\beta/\rho,\qquad s_B=c-\rho\beta^2+1/\rho .
\]
Reducing $s_*^3+s_*+v_0/3$ modulo $H(\beta)$ gives orders $-10/3,-7/3$ respectively. For A the leading term is $-\rho^{-3}(1+\rho^2)\beta$; for B it is $-2\rho^3\gamma(1+\rho^2)\beta$ after the order $-3$ constants cancel modulo higher order. In both cases the translated linear coefficient is a unit and the quadratic coefficient integral. The errors have orders $-10/9,-7/9$, outside $\tfrac13\mathbb Z$, so the approximants are best. In particular inner Swan exponents **20 and 14**, and Artin exponents **22 and 16**, differ. Even the inner cubic over $F$ before adjoining the centre has distinct breaks 4 and 5 (translate by $c$). Formula (2) proves equality for **every** tame quadratic, including the unramified one by the base column. The defect multiset at ramification index two is $\{1,2,2,3\}$: the centre contributes 1 in A but 3 in B. A marked centre different (discriminant exponent $2+2C$ of the cubic field by the different formula after unramified splitting of the resolvent), or the degree-four probe here, separates them. This counterexample changes the centre equation; it does **not** contradict the fixed-centre decoder.

#### B1.6. The optimal unmarked single probe in (1) has degree four

One extra piece of arithmetic improves 32 to **4**. For the common inner coefficients of (1),
\[
                       J>C\quad\Longrightarrow\quad J\equiv C\pmod3 .
\]
To see this, extend the ground field unramifiedly to make both cubic resolvents split. If $J>C$, the centre and inner cyclic cubics $M,L$ over that base must be distinct and ramified. Their compositum $N$ is totally ramified with group $C_3^2$ since $N/M$ has positive break $J$. Write $D$ for the break of $L$ over the base. For $\sigma\ne1$ let $i(\sigma)$ be the integer upstairs order of its displacement of a uniformizer of $N$. By the different sum formula and transitivity, the sum of the $i(\sigma)$ outside $\operatorname{Gal}(N/M)$ is $6(C+1)$, while the two nonidentity elements inside have $i=J+1$. Some outside element has $i\le C+1<J+1$. Its two nonidentity powers have equal $i$, and multiplying either by an element of the subgroup does not change that smaller order by ultrametricity. They exhaust the outside, so all six have $i=C+1$. Computing the different instead through $L$ now gives
\[
 2(J+1)+6(C+1)=2(C+1)+6(D+1),\qquad J=3D-2C .
\]
This argument is why arbitrary independent formal jumps would be too large a test class for the sharper inverse.

**Algorithm.** From the four lengths after a totally ramified quartic take defects $4e-\text{length}$. Try each distinct defect $r$ as the centre, set $l$ to the sum of the remaining three, and require that those three have diameter at most one. Set $C=\lfloor3r/4\rfloor$, $J=\lfloor3l/4\rfloor$; retain only the stated ranges and nondivisibilities, the two ceiling identities in (2), and the congruence just proved. At least one choice works by (2). For uniqueness, all possible centre defects have the form $4k+2,4k+3$. Two distinct valid choices differ by at most two since the two remaining triples share two entries. Thus they must be $A=4k+2$ and $A+1$, and the other two entries must also lie in $\{A,A+1\}$. For the smaller candidate $l$ lies in $\{12k+7,12k+8,12k+9\}$. A positive $\lceil4J/3\rceil$ with $3\nmid J$ is 2 or 3 modulo 4, forcing $l=12k+7$. But then $C=3k+1$, $J=9k+5>C$ violate the congruence. This proves uniqueness. The pair in §B1.5 has identical spectra for indices one and two, and a tame extension of degree below four at 3 has no other ramification index. This proves the claimed minimum **for a single unmarked tame probe of the spectrum over the given base**, not a requirement when $C$ is known.

#### B1.7. Even the wild conductors of the genus-five Jacobians differ

For A and B the compositum of §B1.6 has group $C_3^2$ acting regularly on the nine roots $9b_i+81t_j$ (each sum identifies its two indices). The remaining two finite roots are unramified. On the positive ramification groups one can compute fixed-space codimensions on the 2-adic Tate module by reducing modulo 2: wild image is finite of odd order since the mod-2 kernel is pro-2, and averaging gives a direct summand commuting with reduction. For this odd-degree hyperelliptic equation the 2-torsion is the augmentation module of the eleven finite branch points: the differences with infinity have the single all-ones relation from $\operatorname{div}(y)$, and the all-ones summand splits since eleven is odd. Equivalently the usual even subsets of the twelve branch points are taken modulo complement. Thus fixed-space codimension is 8 for the whole wild group and 6 for the last order-three subgroup (three orbits on the nine roots). This is the standard root description of wild conductor; compare Dokchitser–Dokchitser–Maistret–Morgan, *Arithmetic of hyperelliptic curves over local fields*, arXiv:1808.02936, Theorem 11.3 and proof.

By the displacement calculation the lower breaks are $C,J$, the upper breaks $C,C+(J-C)/3=D$. Thus the positive slopes have multiplicities 2 and 6. The Swan conductor is $8C+6(J-C)/3=6C+2J$, **26 versus 38**, with upper breaks **$(1,4)$ versus $(4,5)$**. The two remaining dimensions are fixed even by full inertia: the tree is of compact type, so after stable reduction the Jacobian has good reduction with special fibre the product of the component Jacobians. The exterior component is fixed with inertia acting trivially in the original coordinates $x,y/x^4$; its two Tate directions are fixed by equivariance of good-reduction specialization. The wild computation leaves room for no others. The full Artin exponents are therefore **34 versus 46**. This is a distinction of the curves themselves, not just of auxiliary marked cubics.

### B2. Degree-four transport: what survives arithmetically

[Frontier 15, lines 14–41](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L14-L41) · [Twin A rigidity](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L175-L213) · [integral masks and abc](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L422-L454) · [anchor](../persistent/twin_a_astra63_cleanroom/scripts/anchors.py), [trace](../persistent/twin_a_astra63_cleanroom/scripts/trace.py) and [collision](../persistent/twin_a_astra63_cleanroom/scripts/collision.py) calculations.

#### B2.1. Independent classification check

Let $C=C_a$ have equation $y^2=f_a(x)=x(x-1)(x-2)(x-3)(x-a)$, $a\notin\{0,1,2,3\}$. Its polynomial discriminant is $144\prod_{i=0}^3(a-i)^2$. Work first over the geometric generic parameter, in characteristic zero. In a connected smooth correspondence $C\xleftarrow{f}Y\xrightarrow{g}D$, let $f$ be étale of degree $n$, $g$ of degree $k$, $D$ constant of genus $d_D\ge2$.

1. No nonzero homomorphism $J(C)\to A_0$ for a constant abelian variety exists even after finite parameter extension. Spread out and work over the complex numbers (descend the finite data first). Lift four disjoint-interior arcs from $a$ to the four finite fixed branch points. In a square-root coordinate their lifts intersect only at the common ramification point with tangent lines cyclically ordered. Orient along a half-circle: the intersection matrix has entries 1 above the diagonal, determinant 1. They span $H_1$. A loop moving the *labelled* $a$ around each endpoint gives a squared transvection by Picard–Lefschetz (local smoothing parameter proportional up to a unit to squared separation). Every finite-index subgroup contains a positive power of each such loop. The images of those powers minus identity still span $H_1$; a homomorphism to constant homology kills them all. Complex abelian-variety homomorphisms are detected on $H_1$.
2. Riemann–Hurwitz gives $g_Y=n+1$ and $k(d_D-1)\le n$. Equality makes $Y$ constant after finite extension by finiteness of fixed-degree étale covers of $D$, contradicting the nonzero $f^*$ into its Jacobian. Degree $k=1$ is also impossible. For $n\le4$ the only remaining triples are $(3,2,2),(4,2,2),(4,3,2)$.
3. The trace divisors $g_* f^*(c)$ have constant class by step 1 and no common point since $g$ is finite. They give a nonconstant map from $C$ into a linear system on $D$. A hyperplane through a general $d\in D$ pulls back to $f_*g^*(d)$, by multiplying local equations on the étale sheets, so the pullback degree is $k$. Riemann–Roch on the genus-two $C$ gives at most two sections for degree 2 or 3. The span is a base-point-free pencil. Its incidences are the fibre product of maps to a line of degrees $k$ on $C$, $n$ on $D$. General pencil members are reduced by separability. Hence all $n$ points occur without repetition, and $Y$ is the normalization of the entire product.
4. At one value the index $b$ on $D$ must divide **every** index $e'$ on $C$: normalized local index over $C$ is $b/\gcd(b,e')$. Prime $k$ forces a totally ramified $C$-fibre at every branch value of $D$, with every $b$ either 1 or $k$. For $(n,k)=(3,2)$ the total available defect on $D$ is at most 6, not 8; for $(4,3)$ at most 8, not 10. For $(4,2)$ the pencil of $C$ is hyperelliptic. Defect 10 on at most six values requires five double transpositions, or four doubles and two singles.
5. In the latter case the singles coincide modulo the normal Klein four in $S_4$ by the product relation, so monodromy preserves a partition into pairs. Write $D\to B\to\mathbb P^1$ with both degrees two. The upper involution on fixed $D$ has finitely many choices. By Riemann–Hurwitz $g_B=0$ or 1. Above lower ramification the upper map must be unramified (no index four). If $g_B=0$, the two further doubles pair two disjoint pairs of the six fixed upper branch points. Three prescribed images determine the lower involution, hence all branch values are constant up to projectivity. If $g_B=1$, the four lower branch values have constant cross-ratio: the involutions $z\mapsto b-z$ are conjugate by translations. Thus all four are fixed labels. At least one single is fixed too. After normalizing the target by the four doubles, the lower map varies only by translation up to finite choices. Specifying the image of one fixed upper branch point leaves only finitely many translations. Again the sixth value cannot move.
6. Five doubles generate the transitive Klein four. Quotients of the fixed $D$ give only finitely many configurations up to projectivity. Taking a cross-ratio with three fixed labels excludes $a$. Conversely assign a nonzero column of $\mathbb F_2^2$ to each of $0,1,2,3,\infty$, with total zero. Each nonzero column occurs oddly, hence multiplicities $3,1,1$; there are 60 ordered assignments or ten marked covers modulo change of basis. Each gives genus two by Riemann–Hurwitz. No quadratic character contains the moving label, so the product with $C$ is connected, and normalization makes the projection to $C$ étale everywhere. This proves the exact geometric generic minimum **four**, not a lower bound at every specialization or for an individual point's residue degree.

The elliptic subcovers omit the two singleton labels. The four-point formula $256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)$ gives, in the displayed label order, $1728,21952/9,21952/9,1728,35152/9$. Thus 0 and 3 are the unique simultaneous 1728 choice. Put
\[
 \alpha=x(x-1)(x-2),\quad \beta=(x-1)(x-2)(x-3),\quad y_1^2=\alpha,\quad y_2^2=\beta .
\]
With $u=y_1/y_2$ and $v=(u^2-1)^2y_2$ the fixed curve and maps are
\[
 D:\ v^2=3(u^2-1)(2u^2+1)(u^2+2),\qquad x=\frac{3u^2}{u^2-1},\quad
 (y_1,y_2)=\frac{v}{(u^2-1)^2}(u,1).
\]
The two points $(x-1,y_1),(x-2,y_2)$ lie on $E_1:Y^2=X^3-X$, pulling $dX/(2Y)$ back to $-3\,du/v,-3u\,du/v$. The image recovers the ratios generically, and the differentials give $J(D)\sim E_1^2$. This is a genus-two subcurve with adjacent abscissae; neither the surface $E_1^2$ nor an elliptic quotient is an `EffectiveMordellSharp` curve input.

#### B2.2. Where the cost goes, for arbitrary $a\in K$

Write $d=[K:\mathbb Q]$, $R_K=\log|D_K|/d$, $L_d=1+\log d$ and $h$ for absolute logarithmic height. Suppose $h(a)\le H$. There is no horizontal ramification of $Y\to C$. Away from 2,3, denominator places of $a$ and collisions $a\equiv i$ the six marked sections are disjoint, the double model is smooth proper and the two functions have even divisors on it (including vertical order zero). Removing local squares gives an étale Kummer cover. This is a good-place assertion, not an assertion of everywhere étaleness on a regular arithmetic model.

More precisely at an odd vertical valuation the inertia index in the biquadratic function extension is 2 iff at least one of the two function orders is odd, else 1. For example at a single integral collision outside 6 of order $m$, pass étale locally to $Y_0^2=t(t-\delta)$, $t=x-i$, $\delta=a-i$. Completing the square gives node equation $UV=\delta^2/4$. On the exceptional chain of the regular resolution $\operatorname{ord}U=j$, $\operatorname{ord}V=2m-j$, $1\le j<2m$, and $\operatorname{ord}t=\min(j,2m-j)$ (at the middle the residual coordinate is nonconstant). The nonzero column at $i$ means precisely the odd $j$ ramify. At a denominator, in the infinity chart the equation is $Y_0^2=t(1-at)\prod_{i=1}^3(1-it)$, $t=1/x$; removing the scalar $-a$ can cost a quadratic extension, then the same collision chart applies with $1/a$. The parity test itself needs no choice of such a chart. The support bound does not count chains of components as distinct primes.

For $P$ not over a fixed branch label the lift is defined over
\[
 K_P=K(\sqrt{\alpha(P)},\sqrt{\beta(P)}),\qquad [K_P:K]\le4 .
\]
Equivalently one has the two simultaneous twists $\alpha(P)Y_1^2=X_1^3-X_1$, $\beta(P)Y_2^2=X_2^3-X_2$ at the indicated abscissae, up to square-class representatives. At $x=i$ remove the local square $y^2$ from each function containing $x-i$ before evaluation, using $(x-i)/y^2=1/((x-a)\prod_{j\ne i,\,0\le j\le3}(x-j))$. This can bring in $\sqrt{a-i}$ but no growing extension degree. At infinity the two cubic leading terms in a branch parameter have square leading unit (use $y/x^3$). At $x=a$ ordinary evaluation works. These branches have bounded coordinate cost directly.

Let $T(P)$ be the sum of $\log N\mathfrak p/d$ at primes outside 6 where the evaluated pair has a nonzero parity column. For nonbranch $x$ these are exactly odd intersections of its primitive projective pair with one of the five fixed marks; the columns in order are $(1,0),(1,1),(1,1),(0,1),(1,1)$. A negative $x$-valuation gives the last column times its parity. If $a$ is integral locally, a negative $x$-valuation must be even by the quintic; for integral $x$ an odd fixed hit forces $x-a$ to have odd valuation, hence $a$ hits the same mark. At nonintegral $a$ charge the denominator prime once, even if $x$ hits a *different* finite mark. In fact at finite nonbranch $x$ the parity bit is $\operatorname{ord}(x-a)+\max(0,-\operatorname{ord}x)$ modulo 2; forgetting the last term fails for fractions. The branch evaluations obey the same **support bound**. Thus
\[
 T(P)\le S(a):=d^{-1}\!\sum_{\mathfrak p\nmid6,\ a\text{ hits one of the five marks}}\log N\mathfrak p
 \le h(a)+\sum_{i=0}^3 h(a-i)\le 5H+\log24 .                        \tag{8}
\]
For integral $a$ drop the first $h(a)$. Each nonzero parity bit outside 6 costs exactly $1/2$ times its weight in the log root discriminant: tame cyclic inertia in an exponent-two group. At 3 the omitted cost is at most $(\log3)/2$. At 2, local relative index $e'\le4$ gives different exponent divided by $e'$ at most $1-1/e'+\operatorname{ord}_{K_{\mathfrak p}} e'$ by the Eisenstein derivative bound. Summing gives
\[
 0\le R_{K_P}-R_K-T(P)/2\le D_*:=\tfrac{11}4\log2+\tfrac12\log3 .       \tag{9}
\]
Each individual quadratic subfield has the same support bound. Equations (8)–(9) control **field/character discriminants**, not the unreduced affine twist coefficients. For fixed $K$ representatives of height $O_K(1+S(a))$ can also be chosen: write each principal ideal as the odd squarefree ideal times a square, move the latter's square root into a fixed finite class-representative list by a principal factor, then balance archimedean logs by twice the unit lattice. This last choice is not used for field-uniform constants.

There is real cost: take rational primes $x=q>3$, $y=\prod_{i=0}^3(q-i)$ and $a=q-y$. Then $P\in C_a(\mathbb Q)$, $T(P)\ge\log q$ and $h(a)=4\log q+O(1)$. Both a constant cost and a single fixed finite supporting field are impossible in general. No term proportional to $h(x)$ is needed in the upper bound.

#### B2.3. A fixed quartic pays the printed quintic budget

Use `EffectiveMordellSharp.lean:53–66,100–105,115–124` (**AllDegrees.Mordell**, not the integral-point clause). Put $w=v/(u^2-1)$ and use just this **one** affine quartic over $\mathbb Q$:
\[
 G(u,w)=(u^2-1)w^2-3(2u^2+1)(u^2+2)=0 .                              \tag{10}
\]
Its coefficients have height at most $\log15$. The two coefficients as a quadratic in $w$ are coprime, their ratio up to sign is nonsquare over $\overline{\mathbb Q}(u)$ (six simple odd places), and its field is that of the smooth genus-two sextic. Thus geometric irreducibility and `HasLargeHeight` hold; the stated large-divisor equality is Riemann–Roch at the normalized places. A smooth *plane* quartic is not being asserted. For $x$ off the fixed anchors the point above is affine and $u^2\ne1$.

Assume the printed bound on (10) over **all** supporting fields (it suffices on this subset of its points). With $M=2^{420},\ b=2^{55}$, the literal exponentiation is right-associated. Equations (8)–(9) give
\[
 \begin{split}
 h(u)&\le4^M\big(\log15+R_K+T(P)/2+D_*+(1+\log(4d))^b\big),\\
 h(x)&\le2h(u)+\log3,\qquad
 2h(y)\le5h(x)+h(a)+\log48 .
 \end{split}\tag{11}
\]
The first coordinate comparison is the projective matrix $[3u^2:u^2-1]$; the second is the product equation. Finite branch points have $y=0$ and $h(x)\le\max(H,\log3)$; the point at infinity requires no affine estimate.

In particular, if $H_0$ bounds each coefficient height in the degree-five plane equation, even after multiplying it by a common scalar, $h(a)\le2H_0+\log7$ by the $x^4/x^5$ coefficient ratio. Write $W=H_0+R_K+L_d^b\ge1$. Since $1+\log(4d)\le3L_d$, (11) bounds both heights by $2^{2b+10}4^M W\le5^M W$; indeed $(5/4)^4>2$ and $M>4(2b+10)$. This proves **the printed all-degree coefficient for this family** from the fixed quartic instance, not just an unspecified linear bound. Taking the sextic as a degree-six plane input without (10) would not give this comparison. The fixed sextic `Superelliptic` clause alone (`:26,34–36,73–77`) also yields a computable linear bound for fixed $d$ by $N=2,m=6$, field degree at most $4d$, and $h_U=2\log6+2\log9$; it has different constants. No transfer of the printed *Special* budget is claimed.

A bound only on $D(K)$ is not this hypothesis. One needs dependence on the varying $K_P$, e.g. affine dependence on $R_{K_P}$ at bounded degree. From (9), Hermite–Minkowski makes the range finite at bounded $H$ and fixed $K$; mere finiteness of each set of rational points gives no effective height bound. The residual effective problem is already visible on adjacent elliptic abscissae with the two prescribed square classes.

#### B2.4. Two other literal receivers

**Field abc.** The member is `AbcInequalityFields.lean:17–21,45–47,57–58,68,76–85`, not a file named `AbcFields`. One can avoid any charge for a moving Belyi map or even constructing $K_P$. For $x=X/Z$ put
\[
 B=Z(X-Z)(X-2Z),\quad C=X(X-3Z)(2X-3Z),\quad q=X^2-3XZ+3Z^2,
 \quad z=27B^2/(4q^3).
\]
The identity $27B^2+C^2=4q^3$ and parity at the five fixed marks give
\[
 h(z)\ge6h(x)-c_0,\qquad \operatorname{rad}(z)\le\tfrac{11}{2}h(x)+T(P)/2+c_1,
 \quad c_0=6\log16+\log108,\quad c_1=\log1050 .                         \tag{12}
\]
For verification, at a primitive finite pair if $q$ is not a unit then all three factors of $B$ are units, so the common loss is at most $3\operatorname{ord}3+2\operatorname{ord}2$. At a normalized complex pair of sup norm one, either $|q|\ge1/16$ or each factor of $B$ has modulus at least $1/16$: small $Z$ forces $|X|=1$, while $|X-iZ|<1/16$ for $i=1,2$ forces $|Z|\ge15/32$ and use $q=(X-iZ)^2\pm Z(X-iZ)+Z^2$. This proves the height constant. For the radical, charge the five linear factors with weight half plus the odd mask with weight half; charge $2X-3Z$ and $q$ fully. By the product formula their costs are bounded by the degrees times $h(x)$ and the archimedean coefficient norms, giving $6\sqrt{24}\cdot5\cdot7<1050$ including 2,3. At $z=0,1,\infty$ the omitted $x$ are fixed zeros of the displayed forms and have height at most $\log7$.

For any clause giving $h(z)\le s\operatorname{rad}(z)+B_dR_K+C_d$, the denominator is exactly $6-11s/2$. Thus it must be positive in this scalar estimate. At $n=11$ the fixed-degree clause has $s=B_d=13/12$, $C_d=2^{2^{((d+3)!)^{160}13^2}}$ and gives
\[
 h(x)\le13T(P)+26R_K+24(C_d+c_0)+26c_1 .                              \tag{13}
\]
For $n>10$ the corresponding sharp slope gives coefficients $(n+2)/(n-10)$ on $T$ and twice this on $R_K$, tending to 1 and 2, with growing intercept. At $t=11$ the last all-field clause instead gives (13) with $26R_K+24C_d$ replaced by
$24\operatorname{tower}(2,2^{16}\cdot13)(R_K+L_d^{2^{2^{13}\cdot13}})$. This has uniform linear coefficients on $H,R_K$ but not the printed log-degree power $2^{55}$. These are conditional implications. Equivalently upstairs all fixed parities outside 6 vanish for this lift; applying the sharp slope there trades $T/2$ for (9) and a possibly larger degree constant.

**Vojta.** Use `VojtaConjecture.lean:22–29,69–85,150–186,218–238,252–263,274–278,294–325,332–359,384–386`. Here the exceptional locus can be paid for explicitly. On the fixed smooth double cover $D$ over $\mathbb Q$ take $K_D=A$ equal to the two points at infinity, the divisor of $du/v$, and boundary zero. The big pencil is $(1,u)$ at $m=1$; the zero boundary has empty normal crossings. Use affine charts $(u,v)$ and $(1/u,v/u^3)$, common transcendence coordinate $u$, form coefficient $1/v$, local equations $1,1/u$ for $K_D,A$ and 1 for the boundary. One may take size $g=16$: the sextic has coefficient sum 30, the reciprocal form satisfies $f(u)(1/v)^2=1$ for sextic $f$, and $(v/u^3)^2u^6=f(u)$. All displayed dependencies fit degree 16 and coefficient sum $2^{16}$; the finite chart generates the field. The local height for both nonzero divisors is $\log\max(1,\|u\|_w)$ off support, measured with the member's place norms, and for the boundary it is zero. These are Weil functions: on the first chart bound the deviation by the coordinate bound, and on the other use $\log^+\|1/u\|_w$. Thus the modulus for $0<\epsilon<1$ permits $N=(G(g))!$, $G=\texttt{fiveExponentials}$; no unknown height constant is needed.

Set $r=4d$, $B=\texttt{threeFold}(g+r,\lfloor\epsilon^{-1}\rfloor)$, $e_*=\max(G(g),B)$, $S=\varnothing$. Off the two chart boundaries, an exceptional point must have $u$ a zero of a nonzero integer polynomial of coefficient sum at most $2^{e_*}$, hence $h(u)\le e_*\log2$ by the Mahler bound. Here $\sigma_0=1$ and $u=0,\infty$ are handled separately. Otherwise the first explicit branch gives
\[
 h(u)\le\frac{R_{K_P}+B+(8+\epsilon)\log N+2\log2}{1-\epsilon}.          \tag{14}
\]
Take the maximum with the exception bound, then (9) and (11)'s coordinate comparisons. This covers **all** points; the qualitative `vojtaBothDegrees` alone does not name the exceptional heights. The other all-degree branch allows a factor $\log(2[K_P:\mathbb Q])^B$ on $1+R_{K_P}$, not the printed additive field term.

**Why no contradiction.** A Belyi map *on* moving $C_a$ of degree $N$ has scalar absorption margin $N-(1+1/(t+1))(N-2)$, which can degenerate since a fixed degree allows only finitely many branch configurations up to projectivity. The fixed map used in (12) need not be Belyi on $C_a$; parity and the extra odd mask replace that requirement. In (10) and (14) the fixed target is reached only **after lifting**. The genus-four family in Frontier 15 already projects via $x^2-a$ without this field change. None of these arguments supplies a controlled correspondence for arbitrary moving plane curves.

### B3. Exactly what the two-fibre jump buys

[Carbon, lines 112–122 and surface question](carbon_w20_strategic_deliberation.md#L112-L122) · [proposed upgrade](carbon_w20_strategic_deliberation.md#L322) · [single-fibre obstruction](../wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L81-L91).

#### B3.1. The scheme is not its normalization

Use $p\ne0$ and characteristic zero. In the triple $x+y+z=s,\ xyz=p$ put
\[
 Q(x)=x(x-s)^2-4p,\quad w=x(y-z),\quad w^2=xQ(x),\quad
 (y,z)=\tfrac12(s-x+w/x,\ s-x-w/x).                                  \tag{15}
\]
Thus for fixed labels $(s_i,p_i)$ an **ordered** pair of triples with the same first entry maps bijectively onto the points of the affine product with $x\ne0$ for which all five recovered entries belong to $A$. For just $x$ and the labels there are at most four ordered lifts, one choice of each unordered remaining pair. This is not a claim that every point on a singular fibre product lifts rationally to the normalization.

The monic cubic discriminant is **$+16p(s^3-27p)$**, not its negative. The plane cubic $xy(s-x-y)=p$ has no singularities at infinity (differentiate its homogenization). In the torus its only possible singular point has all three coordinates $s/3$, at $s^3=27p$. In the good case the quartic model is a smooth double cover after completing with $w/x^2$ at infinity. The branch set is $\{0\}\cup Z(Q)$; $Q(0)\ne0$, and **infinity is split unramified**, with leading values $\pm1$. The equivalent cubic in $X=-4p/x,\ Y=-4p(y-z)/x$ is
\[
 Y^2=X^3+s^2X^2+8spX+16p^2,\qquad j=\frac{s^3(s^3-24p)^3}{p^3(s^3-27p)} .
\]
Thus the sign error does not propagate to the proposed j-invariant.

For distinct good labels write $r=\deg\gcd(Q_1,Q_2)$ over the algebraic closure. Three common roots force equality of the monic cubics and hence of both labels. Equal $s$ and unequal $p$ give $r=0$. Equal $p$ with unequal $s$ gives at most one, since the difference is a nonzero multiple of $x(2x-s_1-s_2)$ and zero is excluded. Examples for $r=0,1,2$ respectively are $((1,1),(1,2))$, $((0,1/4),(2,1/4))$, $((13,36),(7,9))$; the last root triples are $1,9,16$ and $1,9,4$. No exclusion of $s=0$ is needed.

The two square classes are nonzero and different over $\bar K(x)$ by their branch sets. Hence the generic algebra is a biquadratic field; finite flatness over the line gives geometric integrality of the product (no vertical or embedded piece). Over one branch of just one map it is smooth. Over **each** common branch, including zero, there is one ordinary node with completed geometric equation $u^2=v^2$ after removing units. There are exactly $1+r$ such points and no others. At a common branch the inertia in the normalization has order **two**, not four: all units are squares in the geometric completed local ring. There are two geometric points above it. Thus
\[
 2g-2=-8+2(7-r),\qquad g=4-r,\qquad p_a=5 .                           \tag{16}
\]
A nonsplit rational node need not give a rational normalized point. Charge at most $r\le2$ nonzero abscissae separately. At $r=3$ the product is the union of the diagonal and the involution graph meeting at four nodes; its normalization is two genus-one curves, not a connected genus-one curve.

For completeness if $p=b^3,s=3b\ne0$ then $Q=(x-b)^2(x-4b)$ and the singularity is a node. On normalization divide $w$ by $x-b$; the two branch points are $0,4b$. For a pair of **normalized factors** with independent square classes the same formula $g=|B_1\cup B_2|-3$ applies: one bad and one good gives 1 or 2, two distinct bad ones give 0. Identical branch sets split the product. On the unnormalized affine equations the Jacobian loses rank exactly if one row vanishes (a repeated root with $w_i=0$) or both $w_i=0$; after removing repeated square factors the common-branch description applies. If $p=0$ the original cubic is a union of lines and (15) omits a component. Discard zero from a nonsingleton set before counting; the singleton case is immediate.

For $k\ge2$ distinct good labels let $b$ be the size of the branch union and $\rho$ the binary rank of the branch indicators. On each of $2^{k-\rho}$ normalized components the degree is $2^\rho$ and
\[
 g=1+2^{\rho-2}(b-4)\ge2 .                                           \tag{17}
\]
Indeed all relations are squares already over $K(x)$ by monicity, factoring polynomials by their even orders. Local inertia is still order two, $b\ge5$, $\rho\ge2$. A point is singular on the raw product exactly over a branch in at least two factors; for $j$ simultaneous branches its local model identifies $j$ squares and has $2^{j-1}$ geometric branches. One must not assume $\rho=k$: for the four pairs $(i,j)=(1,3),(4,8),(3,8),(1,11)$ take cubics with roots $i^2,j^2,(i+j)^2$ and labels $s=i^2+ij+j^2$, $p=(ij(i+j))^2/4$. Every root, including the extra zero, occurs evenly across the four words.

#### B3.2. Literal uniform inputs and the sharp star calculation

* `UniformMordellCountSharp.lean:65–91,101–114`: apply **Count**, not Model, to the smooth proper geometrically integral normalization. The archive's intersection of local differential spans gives regular differentials on a smooth curve (a local parameter is a frame), hence its genus is (16). A common-abscissa bound is
\[
 G_d=2+\max_{2\le g\le4,\ 1\le d'\le d}\operatorname{ack}(11,g+d'+5).
\]
It works for every $k$ by projecting to any two distinct labels, even when the entire product splits.
* `UniformBombieriLang.lean:42–48,66–75,86–100`: take $k_0=\overline{\mathbb Q}$, the independent set empty, and embed the number field there. On the affine equations (15), in $k+1$ variables of defining degree at most 4, take $\sigma=\max(d,k+1,4)$. In **Count** an arbitrary field-valued specialization has prime kernel, so gives the generic field of a component as in (17) or a point. In dimension zero use the empty basis, coefficient one and determinant one. In positive dimension on a smooth proper general-type model take one pluricanonical section and independent ratios of others to it forming a transcendence basis; the dual derivations exist by separability. The first coefficient and its products by the ratios are regular in the printed sense: every DVR containing the constants has a centre by properness and smooth local parameters give the determinant frame there. At nonclosed centres use local étale coordinates. For curves the required ratios exist already by Riemann–Roch. Thus even the raw affine point count, including singularities, is bounded by $\operatorname{ack}(23,\sigma+1)$. Again $k=2$ suffices for all common abscissae. Neither `Uniform` nor `Lang` alone says that an arbitrary general-type surface has boundedly many points.

Write $J_h(A)=\{(\sum x_i,\prod x_i):x_i\in A\}$, $M_h=|J_h|$, $S_h=|hA|$, $P_h=|A^{[h]}|$. These are **three different quantities**. Take nonempty nonzero $X,Y,Z$ of sizes $b_0,b_1,b_2$, and let $M$ be the number of good joint outputs of $X\times Y\times Z$. For each $x\in X$ join it to its possible good labels. Fixing $x,y$, the bad equation in $z$ is monic cubic, hence removes at most three values. With $b_2\ge6$ the row degree $d_x\ge b_1(b_2-3)/2\ge b_1b_2/4$ by (15). Interchange $Y,Z$ if necessary.

With $I=\sum d_x$ the exact pair inequality and the distinct $k$-star inequality, for either uniform input with common bound $G$, are
\[
 I^2/b_0-I\le\sum_x d_x(d_x-1)\le G M(M-1),\qquad
 \sum_x(d_x)_k\le G(M)_k,                                           \tag{18}
\]
where the falling factorial counts **ordered distinct** neighbours. The first left inequality is Cauchy–Schwarz; the right inequalities interchange the summations. In particular whenever $\max(b_1,b_2)\ge6$ and $b_1 b_2\ge8k$,
\[
 M\ge (b_0/G)^{1/k}\, b_1 b_2/8 .                                  \tag{19}
\]
Alternatively Hölder gives $\sum d_x^k\ge I^k/b_0^{k-1}$; repeated columns must then be subtracted, not treated as hyperbolic intersections. In fact $\sum d_x^k\le I+G(M^k-M)$ by separating just the completely constant tuples. For $|A|=n$ the diagonal is $O(n^3)$, not $n^{2k+1}$. Thus the star exponent on $M_3$ is exactly $2+1/k$, maximized at **$5/2$**. Large $k$ hurts; even $G=1$ would not improve this exponent in (18). Small $n$ can be absorbed using the full joint set instead of good outputs.

**Sharpness of the information used.** Here is a matching model, not a number-field counterexample. On the $n=q^2$ points of $\mathbb F_q^2$, colour unordered triples with distinct first coordinates $t_1,t_2,t_3$ by a polynomial of degree at most four. Prescribe its cubic and quartic coefficients to be $\sum t_i,\sum_{i<j}t_it_j$ and interpolate the remaining three coefficients through the points. For a fixed colour and one point, the sum and product of the other two first coordinates are determined, and their ordinates are fixed by the polynomial. So a colour is a matching of triples. Distinct colours share at most four vertices. Give every other triple, including repetitions, a private colour; there are $O(q^5)$ of these by choosing a colliding first coordinate. Each vertex sees $\binom{n+1}2$ colours and there are $O(q^5)=O(n^{5/2})$ colours in all. Even the matching rule and **all** constant intersection estimates of this form with bound at least four cannot force a larger exponent. This model does not preserve the field equations, so it is not a ceiling on other arithmetic methods.

#### B3.3. What reaches the archive and what does not

`ErdosSzemeredi.lean:17–21,29–31,43–54,60–63` defines **separate** sum and product images, a strict asymmetric alternative for $A+B,AC$, and $\max(S_h,P_h)$ at exponent $h-1/(n_0+1)$ with specified tower-nine constants. It has no joint-image endpoint. The index $n_0$ here is not the set size. The immediate consequences are
\[
 n^{5/2}\ll_d M_3\le\min(n^3,S_3P_3),\qquad S_3P_3\le n^6,\qquad
 \max(S_3,P_3)\gg_d n^{5/4} .                                       \tag{20}
\]
For $h\ge3$ padding by a fixed nonzero element preserves the same lower bounds on the joint image and rectangle. At $h=2$ the joint image is exactly $n(n+1)/2$ by the quadratic, irrespective of point counts. For unequal sets, under the displayed size conditions, (19) gives the product-of-projections bound $|X+Y+Z|\,|XYZ|\gg_d b_1b_2\sqrt{b_0}$ and permutations. In particular if $S_3\le n^s$, then $P_3\gg_d n^{5/2-s}$, and conversely. There is no incompatibility with $n^6$ and no passage from the $5/4$ of (20) straight to two-fold growth.

Here are precise transfers and their optimization domains. Use the elementary large-subset Plünnecke lemma: if $|U+V|\le K|U|$, for $0<\delta<1$ one can keep $U'\subset U$ of size at least $(1-\delta)|U|$ with $|U'+jV|\le(K/\delta)^j |U|$. While the remainder has size at least $\delta |U|$ its ratio is at most $K/\delta$; choose a nonempty Plünnecke subset of it at step $j$, remove and sum the estimates. Ordinary $|jV|\le K^j|U|$ uses one nonempty subset. This works in the multiplicative group as well.

* **Balanced.** Keep a common $X\subset A$, $|X|\ge n/2$, by taking $\delta=1/4$ separately on both sides with $j=2$. Then $|X+2A|\le16 S_2^2/n$, $|XAA|\le16 P_2^2/n$. By (19),
\[
 (S_2P_2)^2/n^2\gg_{d,k} n^{2+1/k},\quad S_2P_2\gg_{d,k}n^{2+1/(2k)},\quad
 \max(S_2,P_2)\gg_{d,k} n^{1+1/(4k)} .                                \tag{21}
\]
The optimum here is **$9/8$**. Plain $|3A|\le S_2^3/n^2$ and its multiplicative counterpart instead give $1+1/(6k)$, at best $13/12$. Replacing the exponent 3 in that full-set estimate by 2 without the subset step would not be justified.
* **Literal asymmetric setting.** Put $a=|A|,b=|B|,c=|C|\le N$, $T=\min(ab/|A+B|,ac/|AC|)$ with the nonemptiness and exclusions of lines 43–46. Plain Plünnecke with bases $B,C$ gives $S_3 P_3\le bc(a/T)^6$, hence $T\ll_{d,k} N^{1-1/(6k)}$, best $11/12$ as a loss exponent. Retain at least half of $B,C$ in $B',C'$ with $|B'+2A|\le4b(a/T)^2$ and $|C'AA|\le4c(a/T)^2$. Some $s_0\in A+B'$ gives $U=\{x\in A:s_0-x\in B'\}$ of size at least $T/2$. Taking $X=-U$ only, one has $X+2A\subset B'+2A-s_0$, $XAA\subset-AAA$, so $a^2 T^{1/k}\ll_{d,k}bc(a/T)^5$, best loss $10/11$.

**Simultaneous anchor.** A popular product $xc'=p_0$ would put $x$ in $p_0/C'$, the wrong orientation. Instead, for the *same* $U$, the multiplicative energy identity gives
\[
 \max_q r_{C'/U}(q)\ \ge\ \frac{\sum_q r_{C'/U}(q)^2}{|U||C'|}
 =\frac{\sum_p r_{UC'}(p)^2}{|U||C'|}\ \ge\ \frac{|U||C'|}{|UC'|}\ \ge\ \frac{T^2}{4a} .
\]
Here $r$ counts representations: interchange the two $U$ variables in a product coincidence. Choose such a ratio $q$ and put $X=-(U\cap q^{-1}C')$, $Y=Z=A$. Now $X+2A\subset B'+2A-s_0$ **and** $XAA\subset-q^{-1}C'AA$. By (19),
\[
 a^2(T^2/a)^{1/k}\ll_{d,k}bc(a/T)^4,\qquad
 T^{4k+2}\ll_{d,k} a^{2k+1}(bc)^k,\qquad T\ll_{d,k} N^{1-1/(4k+2)} .    \tag{22}
\]
Small $a$ costs a constant since $T\le a$. The best loss in these transfers is **$9/10$**. In fact, retaining the two different ratios $K_+=|A+B|/b, K_\times=|AC|/c$ throughout gives $|X|\ge a/(4K_+K_\times)$ and $a^{2+1/k}\ll_{d,k}bc(K_+K_\times)^{2+1/k}$. Equivalently $|A+B||AC|\gg_{d,k}a(bc)^{(k+1)/(2k+1)}$; use $k=2$ for power $3/5$. This is not the balanced transfer (21), where one can keep a constant fraction of $A$ instead.

These exponents are sharp for the displayed moment and cost inequalities: they increase in strength up to $k=2$ and the exponent assignments $S_2=P_2=n^{9/8}$ in (21), or $a=b=c=N$, $T=N^{9/10}$ in (22), saturate their respective strongest scalar inequalities. They are **not** claims of sharpness for field subsets or all consequences of the hypotheses. An implied-constant loss is not the literal strict loss (one may enlarge the divisor by a factor two); even the first positive index needs $T<N^{1/2}$, not $O_d(N^{9/10})$. At $h=3$ even index zero of `ManyTerms` asks for exponent 2. No tower comparison cures these exponent gaps.

**A best-case barrier, even if the surface step succeeded.** At three folds suppose one could replace (19) by *perfect* order $|X|n^2$ (there are no more input triples). In the same balanced transfer the optimum could rise only to $1+1/4=5/4$; the simultaneous-anchor substitution $a^2(T^2/a)\ll bc(a/T)^4$ gives only loss $5/6$. Thus even the proposed $3-\epsilon$ joint-image upgrade would not beat Elekes through these conversions. Extra information distinguishing the two projections would be needed. This is not a barrier to other small-set arguments, for example [the different two-coordinate discriminant graph](../wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L39-L43) already gives conditional $6/5$ in the balanced case, also below $5/4$.

One can quantify a further tempting extrapolation. For $h\ge3$ share an ordered prefix of $h-2$ variables, leaving a quadratic in the two other entries of each tuple. If one granted a uniform cap on common prefixes of $k$ distinct labels, the same moment gives exponent $2+(h-2)/k$ on $M_h$ (there are $n^{h-2}$ rows of degree $\asymp n^2$). With one coordinate in a common large subset, the rectangle is at most $O_h(n^2(S_2P_2/n^2)^{h-1})$ by the large-subset lemma. The resulting balanced exponent is
\[
 1+\frac{h-2}{2k(h-1)}<5/4.
\]
With one coordinate anchored on both sides as in (22), there are $\gg T^2 a^{h-4}$ rows and at most $O_h(bc(a/T)^{2h-2})$ outputs. The resulting loss exponent is $1-(h-2)/((2h-2)k+2)>3/4$. These are **optimistic cost calculations, not theorems assuming only the archive** for $h\ge4$. The required unrestricted cap is actually false: share $(x,-x)$ and $h-4$ ones, and append $(c_i/x,-c_i/x)$ with distinct nonzero squares $c_i^2$. Every nonzero rational $x$ works simultaneously for labels $(h-4,c_i^2)$, choosing the constants off any stated singular values. Taking finite unions of the entries gives arbitrarily large finite examples. If one shares only the first entry instead, the remaining $h-1$ entries are no longer determined up to a swap. Neither variant extends (19) for free.

**Delete the conjectural premises for the balanced and three-set numerical consequences.** In a complex embedding use the distinct lines $p=v(s-u)$ indexed by $(u,v)\in J_{h-1}$, with $v\ne0$. Each has $n$ distinct points in $J_h$. Complex Szemerédi–Trotter, $I\ll (ML)^{2/3}+M+L$, gives (for bounded $n$ adjust constants)
\[
 M_h\gg n^{3/2} M_{h-1}^{1/2},\qquad M_h\gg_h n^{3-2^{2-h}}\quad(h\ge2).  \tag{23}
\]
Indeed the linear point term gives $M_h\gg nM_{h-1}$ and $M_{h-1}\ge n$; the linear line term forces bounded $n$. Start with $M_2=n(n+1)/2$. This proves even the **joint** $5/2$ unconditionally, also for a restricted row $X$ of size comparable to $n$. In fact reorder $X,Y,Z$ so $b_0\le b_1\le b_2$. Use $X,Y$ to index the lines (at least $b_0b_1/2$ distinct pairs of sum and product), and the **largest** variable $Z$ along each line. This gives $|J_3(X,Y,Z)|\gg\min(b_0 b_1 b_2,b_2^{3/2}\sqrt{b_0 b_1})\ge b_1b_2\sqrt{b_0}$ when $b_2$ is large, and bounded sizes are trivial. Thus even the strongest permutation of the pair-star **full joint** bound is unconditional at every aspect ratio. Bad labels do not defeat this comparison for good outputs when $b_2$ is large: at most three points along each line are bad by monicity. For the separate asymmetric archive use $bc$ lines indexed by $B\times C$, and $|A+B||AC|$ points. The three cases imply $a\ll1$, $T\ll\sqrt a$ or $T\ll(abc)^{1/4}$. This is the unconditional **$3/4$ loss, $5/4$ balanced**. In addition, Basit–Lund §§4.2–4.3, embedding into the quaternions, give the two limiting exponents $(79-60\kappa)/59$ and $4/3+\kappa/18$. At $\kappa=6/1139$ both equal $1519/1139$; with the input losses take **every strictly smaller exponent**, not an asserted endpoint. Hence (21) beats none of the three benchmarks. For separate $h$-fold outputs (23) alone gives $3/2-2^{1-h}$; the independent rectangle iteration in [Wave 19, lines 102–114](../wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L102-L114) is stronger ($3/2-2^{-h}$, and every exponent below $31/22$ at three folds using a weighted input). What the line bound does **not** replace is the conditional constant codegree itself. Background inputs: Tóth, *The Szemerédi–Trotter theorem in the complex plane*, arXiv:math/0305283; Basit–Lund, *An improved sum-product bound for quaternions*, arXiv:1809.02214v2, final inequalities of §§4.2 and 4.3. No priority claim.

#### B3.4. Varying j: both outcomes, and a dual surface count

Carbon specifies no unique surface. The space with **two freely varying labels** and a common $x$ has dimension five, not two: eliminate each label by (15) or use $x,y_1,z_1,y_2,z_2$. It is rational on its open. A product of two varying elliptic curves over a common one-dimensional parameter has dimension three without another constraint. The following tests separate the different two-dimensional interpretations.

**Ruling test.** One moving cubic over a rational parameter has elliptic general fibre even if j varies. Two labels affine-linear in $t$, with common $x$, have an alternative projection to $x$. Over $\overline{K(x)}$ they adjoin square roots of polynomials of degree at most two in $t$ (i.e. $d_i^2=(x-s_i(t))^2-4p_i(t)/x$). Their branch union has size at most four, counting infinity for odd degrees. Each component of the normalized generic fibre thus has genus at most one. For two distinct, nonconstant affine labels the two square classes are generically independent: for $s=a+bt$, $p=c+dt$, $b\ne0$, the discriminant is $16(bdx^2+(b^2c-abd)x+d^2)/x^2\ne0$, and two equal branch pairs would force proportional polynomials. Comparing the coefficient of $t$ after making quadratics monic forces the same slope of $s$, then the same intercept and product slope, then the same product; for two linear polynomials compare their single finite zeros. A linear and a quadratic cannot have the same branch pair. If one label is fixed, the intermediate base is its genus-at-most-one double cover. Hence there is no domination of a positive-dimensional proper general-type field: a generically finite map to a general-type surface would make the source general type by pullback, impossible by restriction of pluricanonical systems to the general fibre; a hyperbolic curve quotient would have to factor through the genus-at-most-one Stein base. In particular a varying product with both sums fixed does not cure the ruling. This is a scope restriction, not a theorem about all parameter changes.

**A genuine two-label general-type example.** Set $s_1=2,s_2=4$, $z_1=t,z_2=(t+2)/(t+3)$, $r_i=z_i+1/z_i$ and
\[
 4p_i(t)=(1-s_i)^2-r_i^2 .                                             \tag{24}
\]
Both j-functions vary. For $z_i=v_i/w_i$ write $D_i=v_iw_i$, $N_i=v_i^2+w_i^2$ with linear homogeneous coordinates on the parameter line. Clearing square denominators gives the bidegree $(3,4)$ branches
\[
 H_i=D_i^2\{x(x-s_i)^2-(1-s_i)^2\}+N_i^2
\]
on $\mathbb P^1_x\times\mathbb P^1_t$, homogenizing the cubics in $x$. Each is smooth at finite $x$: the possible critical values of $x(x-s_i)^2$ are $0,4s_i^3/27$, disjoint from $(1-s_i)^2,(1-s_i)^2-4$, the finite critical values in (24). At infinity the two simple poles of each $r_i$ give ordinary cusps, with local equation a unit times $v^2+u^3$ after analytic coordinate changes. The pole pairs are disjoint. The verifier computes the $x$-resultant, of degree 24 in $t$, squarefree and coprime to $t(t+2)(t+3)$. This exhausts intersection number $3\cdot4+4\cdot3$ by 24 transverse intersections away from the cusps.

The simultaneous surface contains the subfield of the double cover $W^2=H_1H_2$ (multiply the two square roots, clearing the common $x$ and denominators). Its branch class is $(6,8)$, so the canonical class is the pullback of $(1,2)$ by the double-cover canonical formula. The crossings and cusps give only $A_1,A_2$ double points ($UV=z^2,z^3$), crepant on resolution. Thus this field, and also the finite cover by the simultaneous surface, is of general type. The horizontal branches distinguish the two square classes. This is a positive example for `Uniform` and a dimension drop in `Lang` on an affine open of bounded presentation: use the coordinate field itself and pad the coordinate list in `Dominates` with denominator one. **But** $x=1$ gives $d_i=\pm r_i$ in (15)'s difference coordinates. This is a rational section over $\mathbb Q$, surviving deletion of zero products and singular fibres and even ordinary equal-entry diagonals generically. Thus literal `Count` fails its all-specializations hypothesis and in fact there are infinitely many rational points on the good open. A single section is not a sweeping family. Conversely there is no reason for arbitrary popular pairs of labels to sit on (24) or to avoid all the exceptional curves. This resolves the geometric ambiguity without assuming a new incidence estimate.

**Dual incidence surface.** There is also an intrinsic way to let the label vary. Fix $r$ distinct nonzero possible first entries $x_i$ and allow one common $(s,p)$:
\[
 d_i^2=(s-x_i)^2-4p/x_i\quad(1\le i\le r),\qquad p(s^3-27p)\ne0 .        \tag{25}
\]
Eliminating $p$ and homogenizing gives $r-1$ quadrics in $\mathbb P^{r+1}$, equating $x_i((s-x_i T)^2-d_i^2)$. The affine field has degree $2^r$ over the $(s,p)$-plane by the distinct simple branch graphs. At $T=0$ the common value and $s$ leave only finitely many signs for the $d_i$ up to scale, so no extra surface component; at most one $d_i$ vanishes there and the other derivative columns give smoothness. In the affine plane any two branch graphs meet transversely since the discriminant of their difference in $s$ before dividing by 4 is $4x_ix_j(x_i-x_j)^2$. At most three meet, since they are roots of one cubic. At a triple meeting use the first two graphs as local coordinates: the third has nonzero linear coefficients in both, giving a nondegenerate quadratic after taking the three square roots. Hence there are at worst ordinary double points. Adjunction gives $K=(r-4)H$, so the surface is of general type exactly from $r=5$ on. This does not suffice for `Count`: at $s=13$ choose three anchors $1,9,16$ and two roots of $Q_{13,1}$ over a fixed splitting field. There are just two distinct branch levels in the $p$-line, 36 and 1. Over the algebraic closure this slice is a union of rational curves, still meeting the open. For this counterexample only the geometric subfield test is needed.

**Positive uniform result for (25) at $r\ge13$.** Every geometric curve meeting that open has normalization of genus at least two. Here are the details to account also for collisions and poles. Suppose instead the functions $s,p$ on a smooth complete curve $B$ of genus $g\le1$ satisfy (25) nonconstantly. At least one of $s,p$ is nonconstant by finiteness. Put
\[
 D_b=\max(0,-2\operatorname{ord}_b s,-\operatorname{ord}_b p),\qquad D=\sum_b D_b>0 .
\]
Every $D_b$ is even: an odd maximum would give a strictly dominant $p$-pole in each square. Clear this pole divisor in $Q(z)=z(z-s)^2-4p$ on $B\times\mathbb P^1_z$. There is no vertical fibre component since a coefficient attains the maximum, and the divisor is reduced by generic separability. Remove any constant $z$-components. There is at most one, since two different constant roots force $s$, then $p$, constant by subtraction. Let $m=3$ or 2 be the residual degree in $z$, and discard the corresponding test anchor if present. The residual divisor has bidegrees $(D,m)$ and meets every remaining slice $z=x_i$ in total multiplicity $D$, **all multiplicities even**, since $Q(x_i)=x_i d_i^2$ and the clearing orders are even. Removing a constant component contributes nothing on these slices.

For clarity let $\Delta$ be the total delta-invariant of the residual divisor. On its normalized components sum Riemann–Hurwitz for the nonconstant maps to the $z$-line. Total ramification is
\[
 2D+(2p_a-2)-2\Delta=2mD+m(2g-2)-2\Delta\le2mD-2\Delta,
\]
using adjunction on the product; the formula includes disconnected normalizations. At an intersection of total multiplicity $n$ across $b'$ local branches, the ramification contribution is $n-b'$. Passing to $n-1$ costs $b'-1\le\delta$ there. Hence the sum of $n-1$ on all tested slices is at most $2mD$. Each slice contributes at least $D/2$. With no constant root this gives $r\le12$, with one it gives $r\le9$. Contradiction.

Together with the point convention and surface calculation, this proves the hypothesis of `UniformBombieriLang.Count` on (25) for $r\ge13$. Add one variable inverting $p(s^3-27p)$; $\sigma=\max(d,r+3,5)$ suffices. Thus any 13 fixed distinct abscissae admit only boundedly many good common labels, without any coset restriction. This **dual** bound still does not improve (18). Counting $r$-stars in reverse with $I\gg n^3$ gives either $M\gg_r n^3$ if average label degree is small, or $I^r/M^{r-1}\ll_{r,d} n^r$ by convexity after discarding low degrees. The guaranteed exponent is $2r/(r-1)$, only $13/6$ at 13. Even perfect uniformity from five onward gives at most $5/2$ by this calculation, and the matching construction already has at most one colour through any five distinct points. This distinguishes a genuine general-type gain from a gain in balanced sum–product strength.

### B4. Executable scope

Run `uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_twofibre_degree4_rw_check.py --selftest`. No archive extraction or package download is needed with the cached dependency. The following are **finite** receipts:

* [Archive and fibre checks](astra63_w20_twofibre_degree4_rw_check.py#L34-L182): 41 members, 34 line anchors, discriminant, ordered inverse, j, common roots, dependent rank example, the branch resultant in (24), moment arithmetic through $k=64$, the simultaneous ratio anchor, and the $q=7$ matching test (12,005 triples with distinct abscissae, 9,604 occupied polynomial colours).
* [Transport checks](astra63_w20_twofibre_degree4_rw_check.py#L185-L275): transvections, full small-defect partitions, 60 assignments, all cross-ratio permutations, maps and differentials, quartic conversion, rational mask events at the five marks $222,219,216,225,84$ including denominator tests, the sextic identity and absorption arithmetic. These counts are sampled events with repetitions, not a global enumeration of points.
* [Wild checks](astra63_w20_twofibre_degree4_rw_check.py#L278-L471): reduce the proposed approximation residual in the cubic algebra and evaluate the three distinct valuation fractions. Form all 15 products in (3), divide twice by the monic $H$, undo the correction in (5), and compute **all nine** Smith valuations by minimum-valuation Schur pivots over the exact Eisenstein field, keeping scalar offsets instead of truncating. This matrix calculation does not use (7) to generate its answer. Four rational unit choices and A/B were tested at base and both ramified quadratic uniformizer signs, and A/B also at tame index four. The known-centre quadratic and coarse degree-32 inversions were checked on 52,272 formal triples through $e=48$, the optimal quartic on the 30,888 satisfying the additional necessary congruence; not all such triples need be attainable.
* [Extra checks](astra63_w20_twofibre_degree4_rw_check.py#L474-L492): affine discriminant, repeated-prefix sweep and barrier arithmetic for $3\le h\le50$, $2\le k\le32$, and the two whole-Jacobian conductor sums.
* [Mutation controls](astra63_w20_twofibre_degree4_rw_check.py#L495-L520): ten rejected, including the opposite discriminant sign, an overclaimed star power, using a product as a ratio, erasing the inner jump, ignoring infinity and dropping the compositum restriction. The scripts do not certify stable reduction, rigidity, the general-type arguments, asymptotic arithmetic, or the assumed statements by enumeration.

## List A — remaining obligations and Gate C verdict

[Strength ledger, rules and anchors](../../STRENGTH_LEDGER.md#L3-L21) · [refutation scope](../../STRENGTH_LEDGER.md#L39-L54).

1. **Cluster 7.** `ZFC ⇒` normalization, the star-method sharpness example, surfaces and the unconditional joint (23) with the named line-incidence theorem. `UniformMordellCountSharp.Count OR UniformBombieriLang.Count ⇒` pair codegrees; the latter also gives the dual 13-row count. Neither the individual $5/2$ consequence nor (21)–(22) creates an archive dependency. The escaped hypothesis is working on **one** swept cubic; what remains is a bound using more than constant common-neighbour caps, uniform over arbitrary inputs. The strict `ThreeSets`, near-$h$ `ManyTerms` and printed thresholds are not obtained. No global upper barrier to these conjectures has been proved.
2. **Moving heights.** `ZFC ⇒` classification, ramification accounting and (8)–(9). `Fixed quartic AllDegrees.Mordell ⇒` printed moving **quintic Mordell** slice; `AbcInequalityFields` or `VojtaConjecture ⇒` explicit linear bounds as specified. The escaped hypothesis is a bounded Belyi degree **on the varying curve**, not a refutation of the degree obstruction. The fixed quartic height input on varying fields, the general moving model problem, and the other sharp clauses remain separate. No determinant bound, horizontal KS positivity, or height estimate on a whole abelian surface is inferred.
3. **R-W.** `ZFC ⇒` (2), the fixed-orbit inverse, a same-field refutation of unmarked quadratic decoding in the larger class, and an optimal single tame quartic inverse for (1). Unlike the separated benchmark, the digit expansion works before ramified splitting. It uses the full multiplication inclusion, not filtered inertia as a predictor of an unrelated integral slope. It does not address arbitrary nested trees, multiple interacting orbits, residue characteristic two, analytic Artin holomorphy or an arbitrary unstable lattice.

**Foundational leverage.** The same finite-cover operation has three distinct measurable costs: shared abscissae in the star count, parity support in a lifted field, and the extra elementary divisor from descent through a ramified centre. Keeping these costs separate prevents a genus jump, a fixed target or a split lattice from being mistaken for a uniform global theorem. **Zero of six universal anchors closed; no Gate B claim, no analytic growth inference and no credit for a renaming.**
