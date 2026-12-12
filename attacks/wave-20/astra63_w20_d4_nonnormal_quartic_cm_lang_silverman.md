# Dihedral quartic CM and the three Lang–Silverman bounds for all CM surfaces

**Paper result, pending independent audit.** The two-dimensional Artin factor occurs twice in the normal closure. Positivity there gives a lower bound for the factor at 1 using only upper bounds for the three real characters. On the geometric side the two nonisogenous types of a single quartic field must be separated even when their normal closures coincide. Distinct monomials of the common reflex action give integral separation. These two steps extend the height argument to every CM surface. **Gate C stays 0/6.**

## 1. LOAD-BEARING PROVED

### 1.1 Statement and scope

**PROVED-FULL [theorem | unchecked | class].** Let $F$ be any number field of degree $D$, and $A/F$ an abelian variety of dimension $g\ge1$. Suppose every geometric simple isogeny factor has CM and has dimension at most two. For every [archived embedding](../../statements_only/statements_only/LangSilvermanConjecture.lean#L306-L333), all three [printed conclusions](../../statements_only/statements_only/LangSilvermanConjecture.lean#L348-L377) hold with the same integer

$$
 U=(2D)^{1024g^4},\qquad V=U^{g^3},\qquad
 \boxed{B=V^{1400g}=(2D)^{1\,433\,600 g^8}}.
$$

In dimension two this is $(2D)^{367\,001\,600}$. This includes twists, arbitrary polarizations, arbitrary geometric isogeny kernels between the factors, nonmaximal orders and repeated factors. A simple CM surface has a primitive quartic CM type by the classification of simple complex CM abelian varieties. A biquadratic CM type is induced from an imaginary quadratic field and contributes elliptic factors. The other possibilities are cyclic quartic and nonnormal quartic with dihedral closure. Thus the hypothesis includes **every CM abelian surface**. At dimension zero the group is a point, both dimension implications are vacuous and the count is immediate with coefficient 1.

For a simple dihedral polarized surface defined over $F$, write $K$ for its endomorphism field, $E=K^*$ for its reflex field, $\Delta_J=|\mathrm{disc}(J)|$ and $\mathcal O$ for its geometric endomorphism order. Write $d_E$ for the orbit size of its unmarked polarized isomorphism class over $E$. We obtain

$$
 H_I\,|\mathrm{im}\,R|\mid d_E,\quad d_E\le D,\qquad
 \max(\Delta_K,\Delta_E)\le 2^{1232}(d_E/H_I)^{16},\qquad
 [O_K:\mathcal O]\le (2^{1244}D^{16})^3 .
 \tag{1}
$$

Here $H_I$ is the **input** unit index in §1.4, and $R$ on ordinary classes goes from $E$ to $K$. The numerical claims are upper bounds. Section 1.5 gives the exact local procedure and shows why a least span multiplier cannot be a function of just discriminants and index.

**EXACT-COMPUTED [theorem | unchecked | instance].** The *read-only TAR* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular members, 314,896 bytes total, matched the checkout and Git blobs at `b5ccbc59a8a141ec2b4db4ee933580ad7dbb2c3d`. The 16,864-byte `statements_only/LangSilvermanConjecture.lean` hashes to `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`. Line references use its identical mirror. No Lean build, use of `sorry` or claim of kernel verification. I checked the [active errata](ACTIVE_ERRATA.md) and the [completion schema](../../tools/LANE_COMPLETION_SCHEMA.md).

**Inputs.** [theorem | independent_audit | class] [Carbon Run 5, T2](carbon_w20_crossfamily_audit_e18da90_3b65a17_31842f1.md#L78-L86) at `0b4bcde` covers [R4 §§1,8](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L7-L153) at `3b65a17`, including the elliptic results and cyclic $14400\Delta^3 H^8$ span. The [cyclic paper](astra63_w20_cyclic_quartic_cm_lang_silverman.md) at `b5ccbc5`, the *short multiples paper* *(private archive)*, *class and unit argument* *(private archive)* and *second check* *(private archive)* at `ca774c00e785e1fb727cc821908e02b8a8101ee4` are paper inputs reviewed below. The earlier Carbon status does not transfer to these papers or to this proof.

### 1.2 The two fields and both norm directions

**PROVED-FULL [theorem | unchecked | class].** Write $N$ for the normal closure, $G=D_4$ of order eight acting on the square with vertices $i\bmod4$, $j$ the central half-turn (complex conjugation). The four embeddings of $K$ are the vertices. A type consists of one vertex from each opposite pair, hence an edge. Take $\Phi=\{0,1\}$, renumbering if necessary. The field $K$ is fixed by a vertex reflection and $E$ by the stabilizer of this edge. The reflections are nonconjugate, with trivial intersection, so $E$ is nonisomorphic to $K$ and $KE=N$. The two real quadratic subfields are different, obtained by adjoining $j$ to the respective stabilizers. The remaining quadratic field is fixed by the rotations. All three are real. The normalizer of a vertex stabilizer acts on its field by $\{1,j\}$. Thus there are **two** types up to field automorphism for this $K$, even though all four types are conjugate under $G$. Its only roots of unity are $\pm1$, since a further root would give an imaginary quadratic or a normal quartic subfield.

Use [Milne, *Complex Multiplication*, v0.10, §§1,3,4,9](https://www.jmilne.org/math/CourseNotes/CM.pdf), especially Props 1.30 and 3.13, Cor. 3.14, and the cocharacter description on p. 35. A primitive pair determines a simple geometric isogeny class up to isomorphism of pairs. For the norm from $E$ the cocharacter at edge $i$ has ones at vertices $i,i+1$. Thus over $N$, in edge variables $y$ and vertex variables $x$, the reflex norm $R=N_{\Phi^*}$ and its reverse $S$ are

$$
 R(y)_i=y_{i-1}y_i,\qquad S(x)_i=x_ix_{i+1},\qquad
 R(y)\overline{R(y)}=N_{E/\mathbf Q}(y),\qquad
 RS(x)=N_{K/\mathbf Q}(x)\,x/\bar x .
 \tag{2}
$$

Indeed in the last product $x_i$ occurs twice and $x_{i+2}$ is missing. Equivariance gives the maps on finite ideles by base change, including at ramified primes. Products of integral conjugates belong to the output integers by intersection inside the splitting algebra. The same holds for inverse units, so the maps descend to ideals and ordinary classes. In particular $\mathrm{im}\,R$ **contains** $\mathrm{im}(1-j)$ on $\mathrm{Cl}(K)$ because the rational norm ideal is principal. There is no extra squaring or norm-surjectivity assumption here.

### 1.3 An effective lower bound from multiplicity two

**PROVED-FULL [theorem | unchecked | class].** Put $A_1=\Delta_{K^+}$, $A_2=\Delta_{E^+}$ and $A_3$ the third quadratic discriminant. Write $\rho$ for the standard two-dimensional representation of the square, and $Z(s)=L(s,\rho)$ for its finite Artin function. The vertex and edge permutation representations are each the sum of the trivial character, their respective real quadratic character and $\rho$. The regular representation contains the four linear characters once and $\rho$ twice. Artin formalism (including inertia invariants) gives

$$
 \zeta_K/\zeta_{K^+}=\zeta_E/\zeta_{E^+}=Z,\qquad
 \zeta_N=\zeta\,L_1 L_2 L_3 Z^2,\qquad
 q=\Delta_K/A_1=\Delta_E/A_2,\qquad
 \Delta_N=A_1 A_2 A_3 q^2.
 \tag{3}
$$

Here $L_i$ are primitive quadratic functions and $q$ is the Artin conductor of $\rho$. Indeed the conductor of the permutation representation is the field discriminant. Equivalently $\rho$ is induced from the order-four character of the rotations over the third quadratic field, and also from the quadratic character for $K/K^+$. The induced conductor is the base discriminant times the norm of the finite character conductor. This proves $A_i\mid q$ for all three (use $E/E^+$ for the second). In particular $\Delta_K,\Delta_E\le q^2$, $\Delta_N\le q^5$. We use only standard Artin induction and conductor formulas and Hecke's theorem for a nontrivial finite-order character. In particular $Z$ is entire of finite order, real and positive for real $s>1$. Since $\rho(j)=-1$, its completed function is $q^{s/2}\Gamma_{\mathbf R}(s+1)^2Z(s)$ with $\Gamma_{\mathbf R}(s)=\pi^{-s/2}\Gamma(s/2)$ and functional equation under $s\mapsto1-s$ up to a phase.

Set $\ell=1+\log q$, $u=1/\ell\le1/2$. For $0<\delta\le1$, $\zeta(1+\delta)\le2/\delta$, while $|L_i(1+\delta)|\le\log q+3/2\le2\ell$. For the latter, the first period costs $1+\log A_i$ and any prefix has absolute sum at most $A_i/2$ by complete cancellation. Partial summation from the end of that period costs at most $1/2$. Since $\zeta_N(1+\delta)\ge1$, (3) gives

$$
 Z(1+\delta)\ge\frac{\sqrt{\delta}}{4\ell^{3/2}} .
$$

Here are the constants for transport to 1. On $\Re s=1+u$ we have $|Z(s)|\le\zeta(1+u)^2\le4\ell^2$ by the local eigenvalues. On $\Re s=-u$ use the functional equation. For $x=(1-u)/2$, $y=1+u/2$, $x<y\le x+1$, the beta integral gives

$$
 \frac{|\Gamma(y-it/2)|}{|\Gamma(x+it/2)|}
 \le |x+it/2|\,\frac{\Gamma(y)}{\Gamma(x+1)}
 \le \mathrm e(1+|t|).
$$

Use continuity at $y=x+1$, log convexity on $[1,2]$ and $\Gamma(x+1)\ge\int_1^\infty e^{-v}dv$. The powers of $\pi$ on the left boundary cost at most one. Thus $Z(s)q^{(s-1-u)/2}/(s+2)^2$ is bounded on both boundaries by $64\ell^2$, using $8\mathrm e^2<64$ and $(1+|t|)^2\le2|s+2|^2$. The strip bound follows by Phragmén–Lindelöf. On a circle of radius $u/2$ about any real point in $[1,1+u/2]$ we lose at most $16\mathrm e$ on undoing the weight. Cauchy gives $|Z'|\le2^{14}\ell^3$ on that interval. Taking $\delta=2^{-34}\ell^{-9}$ gives

$$
 Z(1)\ge (2^{-19}-2^{-20})\ell^{-6}=2^{-20}\ell^{-6}.
 \tag{4}
$$

This answers the exceptional-zero question directly. A possible exceptional zero in a quadratic factor cannot spoil the inequality. One can also see the distinction in the classical Stark argument. For real $s$ just above 1 the completed Dedekind logarithmic derivative gives $\sum_\beta\Re(1/(s-\beta))\le1/s+1/(s-1)+\frac12\log\Delta_N$ over nontrivial zeros with multiplicity, since the gamma derivatives are negative there (pair zeros by the functional equation). At $s=1+1/(8\log\Delta_N)$ two real zeros counted with multiplicity in $[1-1/(32\log\Delta_N),1)$ would contribute at least $(64/5)\log\Delta_N$, impossible. Any such zero of $Z$ would occur twice. Only the three quadratic factors could supply a real exceptional zero, since $\zeta$ has none there. Inequality (4) does not need that zero-counting argument. The section determinant in §1.8 starts after the field bound. [R4 §1.2](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53) uses a different Frobenius minor and finishes with an imaginary quadratic class-number formula.

Let $Q=[O_K^\times:\mu(K)O_{K^+}^\times]$, $w=2$. The regulator quotient is $2/Q$ by doubling the real logarithms and then dividing out the index. Dividing the two analytic residues $4\pi^2 h_K\mathrm{Reg}_K/(w\sqrt{\Delta_K})$ and $2 h_+\mathrm{Reg}_+/\sqrt{A_1}$ gives

$$
 h^-=\frac{h_K}{h_+}=\frac{Qw\sqrt q}{4\pi^2}Z(1)\ \ge\ 2^{-51}q^{3/8}.
$$

Indeed $\ell\le19 q^{1/48}$ by maximizing at $\log q=47$, $19^6<2^{26}$ and $\pi^2<10$. For ordinary classes [Chevalley's ambiguous class formula](https://arxiv.org/abs/1309.1071) gives

$$
 |\mathrm{im}(1-j)|=\frac{h^- e_U}{2^{t-1}},\qquad
 e_U=[O_{K^+}^\times:O_{K^+}^\times\cap N_{K/K^+}K^\times],
 \qquad t\le2+2\omega(q).
$$

The denominator uses ramified places in $K/K^+$ including **both** real places. Each finite one lies over a prime dividing $q$. The 54 primes below 256 satisfy $4^{4\cdot54}\le 2^{100}\prod_{p<256}p$ by integer multiplication, and $4\le p^{1/4}$ thereafter. Hence $4^{\omega(q)}\le 2^{25}q^{1/4}$. Together with (2) this proves

$$
 r_R:=|\mathrm{im}\,R|\ge 2^{-77}q^{1/8}.
 \tag{5}
$$

### 1.4 The exact polarized stabilizer and the scalar action

**PROVED-FULL [equivalence | unchecked | class].** Let $(Y,\lambda)$ be a simple surface of this type with any polarization. Identify rational homology with $K$ and the periods with a full lattice $I\subset K$, so $\mathcal O=(I:I)$. The positive Rosati involution on the field is $j$. We do not assume invertibility of $I$ over $\mathcal O$, or even that $j$ preserves this order. Let $\mathbb I_E$ be the finite ideles, $\mathcal U_E=\widehat O_E^\times$ and $\pi:\mathbb I_E\to\mathrm{Cl}(E)$ the ordinary ideal projection. Use inverse Artin throughout. By [Milne Thm 9.10, Rem 9.11(c) and Lemma 9.5](https://www.jmilne.org/math/CourseNotes/CM.pdf#page=78), if $\gamma\in G_E$ lifts the Artin class of $s$, there is a $K$-linear quasi-isogeny $\alpha:Y\to{}^\gamma Y$ with

$$
 \gamma x=\alpha(R(s)x)\quad (x\in V_fY),\qquad
 \alpha^*({}^\gamma\lambda)=c(s)\lambda,\qquad
 c(s)=\chi_{\rm cyc}(\gamma)/N_{E/\mathbf Q}(s)\in\mathbf Q_{>0}.
 \tag{6}
$$

The multiplier follows from (2) and the alternating Tate pairing. Its finite orders are the negatives of those of the idele norm. A quasi-isogeny carrying every Tate lattice onto the corresponding lattice is an isomorphism. Clear a denominator $m$ and factor the numerator through $[m]$ since it kills all $m$-torsion, then do the same for the inverse. In particular the kernel on $E^{\rm ab}$ stabilizes the polarized class by taking $s=1$. The finite ideles map onto this abelian Galois group by reciprocity since the archimedean group is connected and the unit and class quotients are compact.

Every isomorphism back over $G_E$ is $K$-linear for the transported CM actions. It induces a field automorphism preserving the tangent type because $\gamma$ fixes $E$. Only the identity does so. Consequently the inverse image $P$ of the **unmarked polarized** stabilizer is given exactly by

$$
 s\in P\quad\Longleftrightarrow\quad
 \exists a\in K^\times:\quad a R(s)\widehat I=\widehat I,\qquad a\bar a=c(s).
 \tag{7}
$$

In one direction compose $\alpha$ with the isomorphism back. In the other take $a\alpha^{-1}$, using both tests. Saturate the equality of lattices by $\widehat O_K$ only to see that $aR(s)$ is an adelic unit, since a saturated rank-one lattice is locally free over the maximal order. Thus $\pi(P)\subseteq\ker R$. For $s$ a unit, $c(s)=1$, and $a$ is a global unit of absolute value one at every embedding. Kronecker and $\mu(K)=\{\pm1\}$ give $a=\pm1$. Hence

$$
 P\cap\mathcal U_E=T_I:=\{u\in\mathcal U_E:R(u)\in\widehat{\mathcal O}^{\,\times}\},\qquad
 H_I=[\mathcal U_E:T_I],\qquad
 d_E=[\mathbb I_E:P]=H_I[\mathrm{Cl}(E):\pi(P)] .
 \tag{8}
$$

Here $P$ contains principal ideles, and the multiplier of the actual lattice commutes with completion. This proves the divisibility in (1) and gives $q\le2^{616}(d_E/H_I)^8$ by (5). For the absolute orbit let $J$ be the full polarized stabilizer in $G_{\mathbf Q}$. An element of $J$ takes $\Phi$ to $\Phi$ or $j\Phi$ since those are the automorphism translates. Thus $[J:J\cap G_E]$ is 1 or 2 and $d_{\mathbf Q}=4d_E/[J:J\cap G_E]$. For an exact test on the second coset choose complex conjugation $\iota$. With the conjugate CM identification by $j$, the conjugate has lattice $\bar I$ and the same trace parameter as $Y$ (both conjugations reverse the sign of the alternating form). Then $\iota\gamma\in J$ precisely when the $\gamma$-conjugate is polarized isomorphic to the $\iota$-conjugate, equivalently (7) with $\widehat{\bar I}$ on the right. In particular $jI=I$ gives $d_{\mathbf Q}=2d_E$. A model over $F$ implies $d_E\le d_{\mathbf Q}\le D$. These orbit degrees are degrees of fields of moduli, with no descent assertion to a minimal field.

**Actual points [theorem | unchecked | class].** The same type test shows that all endomorphisms of the simple model are defined over $FE$. Let $P_F$ be the inverse image in $\mathbb I_E$ of the image of $G_{FE}$ in $G_E^{\rm ab}$ and put $h=[\mathcal U_E:P_F\cap\mathcal U_E]$. By (7)–(8), $P_F\subseteq P$, and $r_Rh\le[\mathbb I_E:P_F]\le [FE:E]$. On the compact group of matching unit-lift pairs $(u,\gamma)$ in $\mathcal U_E\times G_{FE}$ the ratio of the actual Tate action to $R(u)$ is a continuous homomorphism to $\{\pm1\}$ by (6). Project its kernel onto $\mathcal U_E$. This gives a closed, hence open finite-index subgroup of index $H\le2h\le2D/r_R$ on which every norm occurs as an actual Galois scalar. A rational torsion point of order $n$ forces $x^2=1\bmod n$ on the intersection with rational units of index at most $H$. Thus $|((\mathbf Z/n)^\times)^2|\le H$, where the superscript denotes the squaring image. The square of this cardinality divided by $n$ is at least $1/30$ by CRT. For odd $p^a$ the image size is $p^{a-1}(p-1)/2$, with losses $1/3,4/5$ at 3,5 only, and at $2^a$ the size is $2^{\max(0,a-3)}$ with loss at most 8. Therefore the exponent is at most $30H^2$.

This checks the joint index and torsion mechanism in *CM §§1.2–1.3* *(private archive)* and *CHECK_CM* *(private archive)*. In the cyclic case replace 2 in the actual-action index by $w=|\mu(K)|\le10$. For lattice stability one may quotient by $\pm1$, giving $w/2$. The sign saving does not apply to pointwise fixation. For powers the common scalar acts on every copy after defining all matrix units or a power isogeny, as in §1.7. The argument below also supplies torsion independently of this shortcut.

### 1.5 An integral span bound, including ramified primes

**PROVED-FULL [theorem | unchecked | class].** The following lemma works for both a single dihedral field and the shared closure in §1.7. Let $M$ be a number field of degree $e$, $O'$ a product of output integer rings, and $f$ a map whose split coordinates are distinct squarefree monomials of the same even degree $n$ in the input embeddings, equivariant under Galois. Use integral bases. All coefficient vectors lie in $O'$ since each coefficient in each output is a sum of products of integral conjugates invariant under the appropriate stabilizer. For an open subgroup $T\subset\widehat O_M^\times$ of index $H$, write $T_p$ for its projection, $h_p$ for the local index, and

$$
 P_0=\prod_{p\le e+nh_p}p,\qquad
 C_f=2^n\Delta_M^{n/2} H^n P_0^n .
$$

The closed additive span of $f(T)$ contains $C_f\widehat O'$. Indeed it is a closed $\widehat{\mathbf Z}$-module by density, so idempotents split its local projections independently. The product $\prod h_p$ divides $H$ since $T\subseteq\prod T_p$. No independence of these projections is needed.

At a prime $p$ put $t=2p^{1+v_p(h_p)}$. Then $1+tO_{M,p}\subseteq T_p$. The logarithm and exponential are inverse on $1+2pO_{M,p}$ and $2pO_{M,p}$, including at 2 and with ramification, and $h_p$-th powers of units are in $T_p$. Take the $n$-fold additive difference of $f$ at 1 with increments $t x_j$. This gives $t^n$ times the multilinear polarization (the coefficient of $z_1\cdots z_n$ in $f(\sum z_j x_j)$). No division by a factorial occurs.

To bound the image of this multilinear map extend scalars faithfully flatly to integers of a local splitting field and use the input embedding matrix on an integral basis. Its determinant $b$ has $b^2=\pm\Delta_M$. By the adjugate its image contains $b$ times each split coordinate vector. Feed in the $n$ different vectors indexed by one output monomial. Its value is $b^n$ in this coordinate and zero elsewhere, since only one permutation survives. The split output lattice is contained in the product of the split integer rings in these coordinates, even at ramified primes. Thus the polarized image spans at least $\Delta_M^{n/2} O'_p$ by descent. In particular the coefficient lattice $J_p$ contains this much and the local unit span contains $t^n\Delta_M^{n/2}O'_p$.

For $p>e+nh_p$ we get **all of $J_p$**, even at a ramified prime. The image of $T_p$ modulo $p$ has size at least $p^e(1-1/p)^e/h_p>np^{e-1}$ by the unit proportion in the residue algebras. If its evaluations failed to span $J_p/pJ_p$, a nonzero functional on that quotient would give a nonzero polynomial in $e$ variables of degree at most $n$ vanishing on these inputs. It is nonzero since the coefficients generate $J_p$. The usual polynomial zero bound contradicts the count. Nakayama proves the claim. This use of the coefficient lattice avoids assuming that reduction modulo a ramified prime splits. Combining all primes gives $C_f$.

For (2), $e=4,n=2$. Exceptional primes above 5 satisfy $p\le4+2h_p\le h_p^3$ when $h_p\ge2$, so $P_0\le30H^3$. In particular

$$
 C_f=4\Delta_E H^2 P_0^2
 \le3600\Delta_E H^8\le3600\Delta_K^2 H^8.
 \tag{9}
$$

For $T_I$ the span preserves $\widehat I$ by definition, so $C_fO_K\subseteq\mathcal O$. Since 1 is primitive, $[O_K:\mathcal O]\le C_f^3$ and the conductor ideal contains $C_f O_K$, with norm at most $C_f^4$. Now $C_f\le2^{1244}d_E^{16} H_I^{-8}\le 2^{1244}D^{16}$ by (1) and $H_I\ge1$. This completes (1). The cyclic norm has the same squarefree property. For an elliptic maximal order the map is the identity up to conjugation, so first differences give $tO_{M,p}$ directly, and the good-prime proof uses $e=2,n=1$. In both cases the looser $14400\Delta_M^3 H^8$ suffices.

**Exact multiplier [theorem | unchecked | class].** The least positive integer multiplier is the product of the local exponents of $O'_p$ modulo the evaluation span. Outside the exceptional set use the coefficient lattice. At each exceptional $p$ choose $p^s$ with $s\ge1$ such that $1+p^sO_{M,p}\subseteq T_p$. For each permitted residue $x$ take all mixed forward differences of total order at most $n$ of $f(x+p^s z)$ at $z=0$ in an integral basis, including order zero. Their columns generate the entire local span by the multivariate Newton formula, integrality of $\binom{z}{k}$ on $\mathbf Z_p$ and the converse difference identities. Take the $p$-part of the largest Smith invariant. Only primes dividing $C_f$ need checking. The two orders in §1.11 show that $\Delta_K,\Delta_E,H$ alone do not determine this least integer.

### 1.6 A bounded good source for each isogeny class

**PROVED-FULL [theorem | unchecked | class].** Write the distinct simple geometric isogeny classes as $(K_i,\Phi_i)$, $1\le i\le k$, of dimension $a_i\in\{1,2\}$, with multiplicities $m_i$, $\sum a_i m_i=g$. Write $E_i$ for the reflex field, $N_i$ for the normal closure and $O_i=O_{K_i}$. A primitive pair determines the complex structure on rational homology and lattices there are commensurable. Different blocks have zero geometric Hom. For elliptic and cyclic quartic blocks the field determines the pair up to isomorphism. For dihedral blocks retain the type as well.

Define all endomorphisms of $A$ over a preliminary extension of absolute degree $d_0\le D3^{4g^4}$. Indeed the endomorphism lattice has rank $\sum 2a_i m_i^2\le2g^2$, the Galois action has finite image, and reduction mod 3 is injective on it since the principal congruence kernel is torsion-free by the 3-adic logarithm. Clear denominators in one primitive diagonal idempotent in each block and take its image. This gives the simple factor with a polarization by restriction over that extension. No bound on this first isogeny is needed.

For dihedral blocks, $q_i\le2^{616}d_0^8\le U$. For cyclic blocks we recall the input from [Round 1 §§1.2–1.4](astra63_w20_cyclic_quartic_cm_lang_silverman.md#L22-L116). With $f$ the conductor of an odd quartic primitive $\chi$, $\Delta_K=f^2 f_+$, $f_+\mid f$, the quotient is $|L(1,\chi)|^2$ at 1. Set $l=\log f$, $M=l+3/2$, $J=l(l+1/2)$. The nonnegative Euler combination $3+4\cos t+\cos(2t)$ and periodic summation give $|L(1,\chi)|\ge M^{-1/4}(\delta/(1+\delta))^{3/4}-J\delta$ using $\chi^2$ modulo $f$ for positivity. Take $\delta=81/(256MJ^4)$ to get $>1/(10MJ^3)$. The same regulator ratio then gives $h^->2^{-80}f^{3/4}$ using $l^{14}f^{-1/4}\le(56/\mathrm e)^{14}$, $M\le2l$, $J\le(4/3)l^2$. Apply Chevalley as in §1.3 with $f$ in place of $q$ and $(1-\sigma)(1+\sigma)=1-j$. By (7) the class image alone costs at most $d_0$, hence $f\le2^{212}d_0^2\le U$ and $\Delta_K\le2^{636}d_0^6\le U$. For elliptic blocks the ring class theorem gives $h_{K_i}\le d_0$ and [R4 §1.2](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53) gives $\Delta_{K_i}^{1/4}\le8000d_0$. Thus throughout

$$
 \Delta_{K_i},\Delta_{E_i}\le U^2,\qquad \Delta_{N_i}\le U^5,\qquad \Delta_{K_i^+}\le U.
 \tag{10}
$$

Choose $X_i$ with periods $O_i$ in the **specified** type. It is isogenous to the factor and algebraic over $\overline{\mathbf Q}$ by an isogeny through a torsion kernel. In $\mathbf C^{a_i}$ the period lattice has covolume $2^{-a_i}\sqrt{\Delta_{K_i}}$ and minimum at least 1 by the field norm. Minkowski II gives a basis of the real space consisting of lattice vectors of length $\le4\sqrt{\Delta_{K_i}}$, using unit ball volume $\ge1$. Pick $b_i$ among them outside $K_i^+$ and take $\xi_i=b_i-\bar b_i$. Make the imaginary parts positive at the chosen type by a sign and, if the signs disagree, by multiplying by $\sqrt{d_i}$ for $K_i^+=\mathbf Q(\sqrt{d_i})$, $d_i$ squarefree. This also replaces $b_i$ by the corresponding integral multiple. Put $d_i=1$ if no quadratic correction is needed. This sign correction is essential when the other type is a different block. The Riemann form $\operatorname{Tr}(\xi_i x\bar y)$ gives a polarization by [Milne §2, (24)](https://www.jmilne.org/math/CourseNotes/CM.pdf). Pull back the Poincaré bundle along its graph with the ample sign to get a symmetric rigidified $L_i$ with trace parameter $\theta_i=2\xi_i$. The alternating determinant gives

$$
 |N\xi_i|\le |N\theta_i|\le16^4\Delta_{K_i}^2 d_i^2\le U^7,\qquad
 \rho_i=\chi(L_i)=\sqrt{\Delta_{K_i}|N\theta_i|}\le U^6 .
 \tag{11}
$$

**Descent at level 15.** Use the ray field $B_i=E_i(15O_{E_i})$. Any element of $G_{B_i}$ restricts on $E_i^{\rm ab}$ to the Artin symbol of a unit $u\equiv1\bmod15$ by the ray quotient. The integral polynomial $R_i$ is 1 modulo 15 there, even at ramified primes. In (6) the multiplier is 1, the Tate lattices are carried onto one another and the transport on 15-torsion agrees with the Galois action. Thus the polarized CM object with an ordered full basis of 15-torsion is isomorphic to its conjugate. The automorphism group of the polarized object is finite, and its kernel on level 3 is trivial by the congruence test. Hence the unique isomorphisms satisfy the cocycle. All data and finitely many conjugacy representatives spread over a finite Galois extension, giving effective descent by the ample Poincaré construction. This descends $X_i$, $L_i$, all endomorphisms and all 15-torsion. The level is a basis of the full group, without a symplectic basis or coprimality condition on the degree of polarization.

CM gives potentially good reduction. Indeed after semistable extension a torus of positive dimension would carry a unital action of $K_i$ on its rational character space of dimension at most $a_i<2a_i$. Inertia is therefore finite on an auxiliary Tate module. Use $T_3$ away from 3 and $T_5$ above 3. The torsion-free congruence kernel and rational full level make inertia trivial. Néron–Ogg–Shafarevich gives everywhere good reduction already over $B_i$.

Minkowski's ideal bound is at most $\sqrt{\Delta_{E_i}}$ in these degrees, so $h_{E_i}\le8\Delta_{E_i}$ by counting ideals with $\zeta_{E_i}(2)\le\zeta(2)^4<8$. Thus $[B_i:\mathbf Q]\le4\cdot15^4h_{E_i}\le U^5$ and only primes dividing $15\Delta_{E_i}$ can ramify. Put $B_0=F\prod B_i$ (compositum), $X=\prod X_i^{m_i}$, and take $L/B_0$ the Galois field defining the whole lattice $\mathrm{Hom}(X,A)$. By quasi-inversion all reverse maps are also defined there. Its rank is at most $2g^2$, so again

$$
 d=[L:\mathbf Q]\le D U^{5k}3^{4g^4}\le U^{6g}\le V^6 .
 \tag{12}
$$

The preliminary endomorphism field need not be retained.

**Height.** Let $h_{\rm D}$ use squared top norm $(2\pi)^{-a_i}\int|\eta\wedge\bar\eta|$ and let $h_N$ use the original Néron lattice and product-area norm $2^{-a_i}\int|\eta\wedge\bar\eta|$. On a good source $h_N=h_{\rm D}-(a_i/2)\log\pi$. For dihedral $K_i$ all four types are Galois conjugate. The maximal-order height depends only on the type and is invariant under conjugation, so it equals the average, even for the two nonisogenous blocks. [Yuan–Zhang, *On the averaged Colmez conjecture*, §1.1, Thm 1.1](https://arxiv.org/abs/1507.06903) with precisely this metric (also [AGHM, Thm A](https://arxiv.org/abs/1508.00178)) gives

$$
 h_{\rm D}=-\tfrac12 Z'/Z(0)-\tfrac14\log q
          =\tfrac12 Z'/Z(1)+\tfrac14\log q-\log(2\pi)-\gamma_{\rm Euler}.
$$

Use the functional equation in §1.3 and $\psi(1/2)=-\gamma_{\rm Euler}-2\log2$. The logarithmic derivative at 1 is bounded in modulus by $2^{34}\ell^9$ by (4). For a cyclic block apply the very same average to $L_\chi L_{\bar\chi}$, $q=f^2$, using $|L'_\chi(1)|\le J$ and the preceding lower bound. For elliptic blocks [R4 §1.3](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L55-L65) bounds the original height of a maximal-order model by $(2D)^{80g^4}$ and base change can only lower it. Consequently $h_N(X_i/B_i)\le h_{\rm D}(X_i)\le V^{12}$ throughout.

### 1.7 Simultaneous scalar actions and completely arbitrary kernels

**PROVED-FULL [theorem | unchecked | class].** Let $\mathcal R$ be the closed $\widehat{\mathbf Z}$-span of the tuples of Tate scalars of $G_L$ on $X$. These are common scalars on the copies in each block because the full endomorphism algebra is defined. They are units since the source lattices are maximal. Their span is a ring. For any $L'\supset L$ of degree at most $d^2$ over $\mathbf Q$, the subgroup of $\mathcal U_{E_i}$ congruent to 1 modulo 15 whose Artin symbols lift to $G_{L'}$ has index

$$
 H\le15^4[L':E_i]\le U^{13g}.
$$

Every such lift acts on $X_i$ by $R_i(u)$ **exactly**. The possible scalar correction in (6) is an automorphism preserving the polarization and full level and hence trivial. The projected span over $L'$ therefore contains $c_{i,L'}\widehat O_i$ with $c_{i,L'}\le14400\Delta_{E_i}^3 H^8\le U^{114g}$ by §1.5.

We need, for each ordered pair $i\ne j'$, a tuple in $\mathcal R$ zero at $j'$ and equal to $c_{ij'}\xi_i$ at $i$, with $c_{ij'}\le U^{114g}$. There are two cases.

* **Distinct closures.** Their intersection is totally real. Indeed every nontrivial normal subgroup of $D_4$ or $C_4$ contains the half-turn, and the same assertion holds for the order-two case. Thus every proper normal subfield is real and neither distinct closure can contain the other. Choose $\tau$ acting as complex conjugation on $N_i$ and identically on $N_{j'}$, using the Galois compositum. Take $L'=L\tau L$. For $\gamma\in G_{L'}$ both $\gamma$ and $\tau^{-1}\gamma\tau$ fix $L$. Their restrictions to $E_{j'}^{\rm ab}$ agree because $\tau\in G_{E_{j'}}$. Their scalars there agree by (6) for the quotient with idele 1 and level rigidity. At $i$, lifts of $u$ as above go to lifts of $\bar u$ by Artin functoriality. The corresponding scalars are conjugate by (2) or its cyclic or elliptic counterpart. Subtract tuples and take closed linear combinations realizing $(1-j)c_{i,L'} b_i=c_{i,L'}\xi_i$ at $i$.
* **Same closure.** Distinct blocks here require a dihedral $N=N_i=N_{j'}$ and $g\ge4$. Work over $LN$ only for this calculation. The units of $N$ congruent to 1 modulo 15 lifting to $G_{LN}$ have index at most $15^8[LN:N]\le U^{6g+1}$. By compatibility of reciprocity with field norm, the simultaneous scalars are $R_l(N_{N/E_l}u)$, $l=i,j'$. For each output embedding $\alpha$ the split monomial has support
  $$
   \{\sigma\in G:\alpha\in\sigma\Phi_l\}.
  $$
  It has size four. To see distinctness for **every** possible pairing, identify the two quartic field classes with vertices and edges of the square. In each take types $\{k,k+1\}$ for $k=0,1$ modulo the half-turn. Write $\sigma$ as $i\mapsto r+(-1)^s i$ on vertices. Its action on edge labels has an extra $-s$. For output $i$, field flag $b=0,1$ and type $k$, the rotation slice of the support has $r\in\{i-k-1,i-k\}$ and the reflection slice has $r\in\{i+b+k,i+b+k+1\}$. Each slice determines its starting point modulo 4. The difference of the starts is $1+b+2k$, determining $b,k$, then $i$. All 16 labels are distinct. Relabeling a pair by field isomorphism simply permutes its output coordinates.

  Apply §1.5 to the joint map with $e=8,n=4$. Since $p\le8+4h_p$ implies $p\le16$ for $h_p\le2$ and $p\le h_p^3$ otherwise, $P_0\le30030 H^3$. A multiplier for the product of the two integer rings is
  $$
    C_f\le (60060)^4\Delta_N^2 H^{16}\le U^{96g+27}\le U^{114g}.
  $$
  In particular the desired tuple exists. This case avoids any assertion of independent Galois projections or a conjugation acting differently on identical closures.

Multiply the separating tuples over $j'\ne i$. Use the projection over $L$ once more to multiply the value at $i$ by arbitrary elements of $c_{i,L}(N\xi_i/\xi_i)^{k-1}\widehat O_i$. This is allowed because $N\xi_i/\xi_i$ is integral. Thus $\mathcal R$ contains individually supported ideals with integer coefficients $c_{i,L}\prod_{j'\ne i}c_{ij'}|N\xi_i|^{k-1}\le U^{121g^2}$. Their product $c_0\le U^{121g^3}$ gives $c_0\widehat O\subseteq\mathcal R$, $O=\prod_i O_i$.

Take any $L$-isogeny $X\to A$ with kernel $T$. The ring preserves $T$ by reduction modulo its exponent. The subgroup $T_0=\{x\in T:Ox\subseteq T\}$ is defined over $L$ and contains $c_0 T$. In particular $c_0 O$ acts integrally on $A$ and lies in its central order. The map $X/T_0\to A$ has a reverse map with both composites $[c_0]$. The period lattice of $X/T_0$ is an $O$-stable overlattice. Split by the idempotents and use Steinitz to identify each block with $O_i^{m_i-1}\oplus J_i$ for an integral ideal of norm $b'_i\le\sqrt{\Delta_{K_i}}$ by Minkowski. Then $b'_i O_i\subseteq J_i\subseteq O_i$. Inclusion and multiplication give maps between $X/T_0$ and $X$ with both composites $[\prod b'_i]$. These analytic homomorphisms are algebraic and geometric by invariance of Hom under algebraically closed extension. Precompose the map back to $X$ with the core quotient to obtain an endomorphism of $X$ over $L$, and descend by surjectivity. Descend the other by rational inversion. We have

$$
 \phi:X\longrightarrow A,\qquad f_A:A\longrightarrow X,\qquad
 \phi f_A=f_A\phi=[C],\qquad C=c_0\prod_i b'_i\le V^{124}.
 \tag{13}
$$

Both degrees are at most $C^{2g}$. This includes $k=1$, with empty separating product. No PID or original integral splitting is assumed.

### 1.8 The two determinant improvements and the height gap

**PROVED-FULL [theorem | unchecked | class].** I use the two observations from *DETERMINANT §§1.1–1.2* *(private archive)* with the following proofs and checks.

**Selection.** On a geometrically simple abelian variety $Y$ of dimension $a>0$ in characteristic zero let $\mathcal M$ be ample and $b=c_1(\mathcal M)^a$. If $P$ has order $>b$ or infinite order, the progression $P,\ldots,(ab+1)P$ imposes full rank. Suppose a nonzero section vanishes there with divisor $Z$. For any intersection of translates of $Z$, the sum of the $\mathcal M$-degrees of its reduced components is at most $b$. Start with $Y$. A component contained in the next translate keeps its degree, a positive-dimensional component cut properly gives components whose degrees with multiplicity sum to the old degree by numerical equivalence, and a point survives or disappears. Removing redundancies only decreases the sum. Noetherianity reduces any intersection to a finite one.

Now $W_i=\bigcap_{j=1}^i(Z-jP)$ is nonempty through $ab+1$. Among the $a$ successive comparisons at $i=1,1+b,\ldots,1+ab$ there is an equality of dimensions, since the starting dimension is at most $a-1$. For that pair $W_i,W_{i+b}$ take a top-dimensional component $C'$ of $W_{i+b}$. Then $C'+jP\subset W_i$ for $0\le j\le b$. The set $\bigcap_{x\in C'}(W_i-x)$ is finite. Each admissible translate of $C'$ is a top-dimensional component of $W_i$, and the stabilizer of a proper nonempty component is finite by simplicity. But this finite intersection locus of translates of $Z$ contains $b+1$ distinct points, contradicting the degree bound. Translation gives the same result for shifted progressions.

**Local length.** Over a complete DVR with uniformizer $\pi$ let a point $R$ of a smooth group be zero modulo $\pi^e$, $e\ge1$. For evaluations of $r$ integral sections at arbitrary nonnegative multiples $k_iR$, trivialize the line on the completed neighborhood of the common special point. Each section is a single formal function there. Translation $\tau$ by $R$ acts as identity modulo $\pi^e$, so $(\tau-1)^j f$ is divisible by $\pi^{ej}$. The exact formula
$$
 f(k_iR)=\sum_{j=0}^{\max k_i}\binom{k_i}{j}((\tau-1)^j f)(0)
$$
and Cauchy–Binet force valuation at least $e\binom r2$ in the determinant, since every nonzero minor uses $r$ distinct indices. Frame changes at evaluations cost units. The same proof works after translating a progression, in any residue characteristic, without a logarithm or a global equivariant frame.

**Metrics and slope.** Apply this on $Y=X_i$ over $L$ with $a=a_i$, $\mathcal L=L_i$, $\rho_0=\chi(\mathcal L)$, $h=\hat h_{\mathcal L}$, $n=V^{20}$, $\mathcal M=\mathcal L^n$, $r=h^0(Y,\mathcal M)=\rho_0 n^a$. Then $n\le r\le V^{46}$, $b=a!r\le V^{47}$ and $ab+1\le M=V^{48}$. Use the good abelian scheme over $O_L$. The polarization extends as a polarization by the abelian-scheme criterion (Milne Prop. 6.7), giving the rigidified Poincaré construction with cubist metric. The finite flat kernel of the polarization of $\mathcal M^2$ is the required Mumford subgroup. Any finite set of $L$-points extends by properness. These are exactly the model conditions of [Pazuki, *Theta height and Faltings height*, §§2.2,3.1, Def. 3.1 and Thm 3.4(ii),(v)](https://arxiv.org/abs/0907.1458), for a symmetric ample line. The auxiliary rational torsion condition in Def. 3.2 is not needed for Thm 3.4. For $\mathcal E=\pi_*\mathcal M$ with probability-Haar $L^2$ metrics,

$$
 \mu=\frac{\widehat{\deg}\mathcal E}{d r}
 =-\tfrac12 h_{\rm D}(Y)+\tfrac14\log(r/(2\pi)^a)\ge -V^{13},
 \qquad \widehat{\deg}(P^*\mathcal M)/d=n h(P).
$$

In particular the first height appears with no factor of $n$. For any $r$ generically independent evaluation rows at $P_i$ the determinant of the evaluation morphism is a nonzero integral section of $(\det\mathcal E)^\vee\otimes\bigotimes P_i^*\mathcal M$. With local lengths $l_w\ge0$ and embedding norms $D_s$, its degree gives

$$
 \frac1d\sum_w l_w\log Nw=n\sum_i h(P_i)-r\mu+\frac1d\sum_s\log D_s .
 \tag{14}
$$

The section lattice need only be locally free. At every complex embedding the flat metric of $c_1(\mathcal L)$ has real covolume $\rho_0$. Periods form a fractional $O_i$-ideal and the form has imaginary trace parameter $\theta$ of the correct signs. Testing a nonzero period $x$ against $O_i x$ shows $\theta x\bar x\in\mathfrak D_i^{-1}$, the codifferent. Thus $|N(\theta x\bar x)|\ge1/\Delta_{K_i}$ and its squared metric length is
$$
 2\sum_{\varphi\in\Phi}|\varphi(\theta x\bar x)|
 \ge2a\,\Delta_{K_i}^{-1/(2a)}
$$
using the conjugate type at that embedding. Balls of radius $R_0=V^{-2}$ inject at any center. An analytic frame on the ball has norm $\exp(-\pi n\|z\|^2/2)$ in unitary coordinates by removing the pluriharmonic part. The mean-value inequality on radius $R_0/\sqrt n$ bounds a unit section everywhere by $\exp(\pi/2)\sqrt{\rho_0} V^{2a} n^{a/2}\le V^{50}$ since the unit ball volume is at least one. Hadamard applied to the evaluation **functionals** gives $D_s\le V^{50r}$.

For any nontorsion $R$ select $r$ independent rows among its first $M$ multiples. With depth $e_w(R)$ zero if the reduction is nonzero and otherwise the greatest congruence depth, the local length and (14) give

$$
 \sum_w e_w(R)\log Nw
 \le\frac{2d}{r-1}\big(V^{116} h(R)+V^{13}+50\log V\big).
 \tag{15}
$$

**Archimedean gain.** Fix one complex embedding. Some $1\le q'\le V^{223}$ brings $q'P$ within $V^{-6}/M$ of zero. Otherwise disjoint balls of half that radius around the first $V^{223}+1$ multiples starting at zero would violate the packing bound $\rho_0(2V^6 M)^{2a}\le16V^{222}$. If $P$ has infinite order or order $>V^{271}$ then $q'P$ has order $>M$ with the same convention. Select $r$ independent rows among the first $M$ multiples of $q'P$. All are within $V^{-6}$ of zero.

Choose an orthonormal basis adapted to sections vanishing to order $s_0=\lfloor n/4\rfloor$ at zero. At most $\binom{s_0+a-1}{a}\le r/2$ linear conditions are imposed. On radial lines apply Schwarz's lemma to the functions in the frame on radius $R_0$. Each vanishing basis section at our points costs at most
$$
 V^{50}\exp(\pi nV^{-4}/2)(V^{-4})^{s_0}\le V^{50}e^{-n}
$$
since $s_0\ge n/5$ and $V\ge2^{1024}$. Hadamard now applied along the **sections** gives $\log D_s\le50r\log V+(r/2)\log r-rn/2\le50r\log V-rn/3$. At all other embeddings retain $50r\log V$. By (14),

$$
 0\le n(q'M)^2h(P)+V^{13}+50\log V-\frac{n}{3d}.
$$

Since $V^{13}+50\log V<n/(6d)$ by (12), we have $h(P)\ge1/(6dV^{542})\ge V^{-550}$. This excludes torsion of order $>V^{271}$. A finite abelian group contains an element of its exponent, and the $m$-torsion has order $m^{2a}$. Thus

$$
 h(P)\ge V^{-550}\quad(P\text{ nontorsion}),\qquad
 \#Y(L)_{\rm tors}\le V^{1084}.
 \tag{16}
$$

### 1.9 Arbitrary embeddings, generation and wild descent

**PROVED-FULL [theorem | unchecked | class].** In [lines 105–165](../../statements_only/statements_only/LangSilvermanConjecture.lean#L105-L165) a proper geometrically integral group over a number field is a connected smooth abelian variety by characteristic zero. Points and dimension have their usual meanings. In [lines 304–333](../../statements_only/statements_only/LangSilvermanConjecture.lean#L304-L333) the field-valued chart relations hold at generic points of overlaps and glue to a projective morphism by integrality. The basic-open condition identifies the domains with inverse images of the corresponding coordinate charts. Properness and injection on geometric fibres imply finiteness. The pullback of $O(1)$ is ample. All active vectors represent the same projective point and inactive charts give zero vectors, which cannot raise the nonnegative log height. Division by $D$ gives absolute height. The limit on multiples kills both bounded and linear terms, giving the canonical quadratic height $h_A$ of the ample numerical class. Its symmetric representative is half the sum with pullback by $[-1]$ and has the original integral polarization homomorphism.

**Short rows.** Pull back to $X$ by $\phi$ in (13). Relative to $L_i$, this class is represented by block diagonal positive Hermitian matrices $P_i\in M_{m_i}(K_i)$ by the Rosati description, since distinct blocks have no Hom. Testing the integral Riemann form on two coordinate vectors with arbitrary $O_i$ scalars gives $\theta_i(P_i)_{jk}\in\mathfrak D_i^{-1}$. For $b\in O_i^{m_i}$ a row set
$$
 p(b)^2=\sum_{\varphi\in\Phi_i}\varphi(bP_i^{-1}b^*).
$$
Hermitian Cauchy–Schwarz implies $p(b)^2 P_i-b^*b$ is semipositive at every place. By continuity from the ample cone and linearity of canonical heights on numerical classes, (13) implies
$$
 h_i(b\,\mathrm{pr}_i f_A P)\le p(b)^2 C^2 h_A(P),\qquad h_i=\hat h_{L_i}.
 \tag{17}
$$

For the pairing $\sum_{\varphi}\Re\varphi(b z^*)$ the dual lattice is $(2\mathfrak D_i^{-1})^{m_i}$ and the dual squared norm is $\sum_\varphi\varphi(zP_i z^*)$. For nonzero dual $z$, $y=zP_i z^*$ is totally positive and $\Delta_{K_i}^3\theta_i y\in O_i$, since $\Delta_{K_i}\mathfrak D_i^{-1}\subseteq O_i$. Hence $|Ny|\ge V^{-20}$ by (10)–(11) and AM–GM gives dual squared norm at least $V^{-20}$. In real dimension $l=2a_i m_i$ opposite successive minima have product at least 1 by integral pairing and dimension. The product of all $2l$ minima is at most $l^l$ by Minkowski II on the reciprocal Euclidean balls (inscribe the side $2/\sqrt l$ cube and use reciprocal covolumes). Thus there are $l$ independent rows with $p(b)^2\le l^{2l}V^{20}\le V^{21}$. They span over $K_i$ and their joint kernel over the blocks is finite. Using (13), (16) and (17) gives
$$
 h_i(b\,\mathrm{pr}_i f_A P)\le V^{269}h_A(P),\qquad
 h_A(P)\ge V^{-820}\ \text{off torsion},\qquad
 \#A(F)_{\rm tors}\le V^{1332g}.
 \tag{18}
$$
Indeed some row is nontorsion on any nontorsion input and $550+269=819$. Count torsion by the kernel of $f_A$ of size at most $V^{248g}$ and the product of the target torsion groups of size at most $V^{1084\sum m_i}$.

**Inertia witnesses.** Suppose $S\subseteq A(F)$ satisfies [`Generates`, lines 319–323](../../statements_only/statements_only/LangSilvermanConjecture.lean#L319-L323) with $h_A\le t$ on $S$. The module uses $F$-endomorphisms. If all inputs were torsion, both the module and its rational inverse image under the witness $[n]$, $n\ne0$, would be finite by Mordell–Weil. Thus $t\ge V^{-820}$.

Put $G_0=\mathrm{Gal}(L/B_0)$. For $\gamma\ne1$ in $G_0$, $u_\gamma=\gamma f_A-f_A$ is nonzero. Fixing one isogeny would fix all rational Hom by composition with the endomorphisms of $X$, contradicting the definition of $L$. For $e\in\mathrm{End}_F A$, $f_A e f_A^{-1}$ is a rational endomorphism of $X$ fixed by $G_0$, hence $u_\gamma e=(f_A e f_A^{-1})u_\gamma$. If $u_\gamma S$ were torsion, clearing denominators would imply torsion on the entire module. The finite torsion exponent of $X(L)$ times the witness $n$ would then annihilate the image of a dense set, impossible. Density of $F$-points persists over $L$ by expanding coefficients in an $F$-basis. Some $P_\gamma\in S$ and a short row therefore give
$$
 Q=b\,\mathrm{pr}_i f_A P_\gamma,\qquad R_\gamma=\gamma Q-Q\ \text{nontorsion},\qquad
 h_i(R_\gamma)\le4V^{269}t
$$
by the parallelogram law and definition of the rows and metrics over $B_0$.

Let $W$ be the sum of $\log Nv$ at places **of $F$** dividing $15\prod_i\Delta_{E_i}$ or ramifying in $L/F$. Outside the first set $B_0/F$ is unramified. At each remaining ramified place choose a ramified continuation and a nontrivial inertia element in $L/B_0$. Every prime upstairs with that inertia element has $R_\gamma$ reducing to zero on the good model. A single upstairs norm dominates its downstairs norm. By (15), $2/(r-1)\le4V^{-20}$ for each source, and $|G_0|d\le V^{12}$. Therefore
$$
 \begin{split}
 W&\le D\log(15\textstyle\prod_i\Delta_{E_i})
 +4|G_0|dV^{-20}\big(4 V^{385}t+V^{13}+50\log V\big)\\
 &\le V^{380}(1+t).
 \end{split}
 \tag{19}
$$
The height term costs at most $16 V^{377}t$. This works for nonnormal $L/F$ since $L/B_0$ is Galois. Outside the set, good reduction follows by Tate unramifiedness from (13). The required sum has never been divided by $D$.

**Original Néron height.** For local valuation rings $R\subset R'$ the Lie lattices satisfy
$$
 R'\Lambda\subseteq\Lambda'\subseteq\mathfrak D_{R'/R}^{-1}R'\Lambda .
$$
The first map is Néron base change. For the second, extend the generic trace by the Néron property on the smooth restriction of scalars of an affine identity neighborhood, differentiate, and test $\operatorname{Tr}(a x)$ for every $a\in R'$. As in [R3 §7.4](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L460-L470), after completion remove the unramified part and differentiate an Eisenstein polynomial. The nonzero derivative terms have distinct orders modulo the ramification index $e$, so the different exponent is at most $e-1+e v_R(e)$. With $m=[L:F]$ the determinant cost after dividing by $d$ is at most $g(W/D+\log(m!))$, by $\sum_{w\mid v} e_w f_w=m$ and $e_w\mid m!$. This includes wild ramification. Pullback of differential lattices under $\phi$ is integral and the complex norm scales by $\sqrt{\deg\phi}$. Thus
$$
 h_N(A/F)\le h_N(A/L)+g(W/D+\log(m!))
 \le g V^{12}+g\log C+g(W/D+\log(m!)).
$$
The height over $L$ is stable because of good reduction. Since $\log(m!)\le d\log d$, for every such $S,t$ we obtain
$$
 M_A:=\max\left(1,h_N(A/F),\sum_{v\ {\rm bad}}\log Nv\right)
 \le V^{400}(1+t)\le V^{1221}t .
 \tag{20}
$$

### 1.10 The exact three conclusions

**PROVED-FULL [theorem | unchecked | class].** The remaining dictionary uses [R3 §§3.1–3.3](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L171-L220) at `cafe139`. The model predicates do not require an arbitrary smooth model to have a group law.

* [Lines 17–35 and 64–66](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L66). The affine top-form chart is birational to $A$ and the separating coordinates give a generically finite étale map over a dense open. Summation over sheets and change of variables give the product-area squared norm of the indicated form. Exceptional fibres over null sets have no mass even if a fibre sum is infinite. A divisorial pole would give a divergent transverse integral. Thus `Regular` represents a nonzero regular and hence invariant top form. Such charts exist by adjoining its coefficient to separating coordinates and finitely many field generators.
* [Lines 39–91 and 183–188](../../statements_only/statements_only/LangSilvermanConjecture.lean#L39-L91). The ratio of orders of the norm integer in `normalizedLogAbs` is $1/e(w'/w)$. The tensor injection and generation conditions impose the constant compositum by geometric integrality. Over good reduction write the form as $a\eta$ with $\eta$ a local Néron generator. At the generic vertical DVR the ordinary and logarithmic lattices agree, since any field unit is a uniformizer power times a local unit, and $df=f\,d\log f$ for nonzero $f$. On restriction from a common further good extension this DVR is admissible in the supremum for any earlier extension, including the cofinality requirement. Pulling a candidate expression up to it forces $v(c)\le v(a)$ in common units. Conversely over a good field every permitted valuation has a center by properness and the integral form $\eta$ belongs to its log lattice by the same differential identity. Thus $c=a$ works at all of them. Good identity lattices persist, and normalized orders agree at conjugate prolongations by passing to a Galois extension. The outer infimum gives $-v_{w'}(a)\log Nw/e(w'/w)$. Only finitely many terms are nonzero. With the outer minus sign and half log of the squared norm, `relFaltingsHeight` is $D h_{\rm st}$ for the stable product-area height.
* [Lines 206–258 and 284–286](../../statements_only/statements_only/LangSilvermanConjecture.lean#L206-L286). Smooth multipliers give the Néron fractional ideal with local order $-v(a)$ relative to the **original** generator. Indeed a noetherian valuation ring in `IsSmoothPlace` is a field or DVR and spreads to a smooth neighborhood by essential finite type and formal smoothness. At a horizontal DVR use properness on the generic fibre. At a vertical DVR the generic map is defined after inverting the base uniformizer there, so extends on the generic fibre of a neighborhood by clearing finitely many denominators. Apply the Néron property and pull back integral differentials. Conversely the generic DVR of a Néron special component detects the order. The smooth-model local rings in the file are precisely stalk images by flatness and generic density. Hence every `IsNeron` model gives this ideal. Its norm and the embedding sum in `DegreeBelow` give the stated normalized height. For `Eventually` take a good extension as witness. Every further `IsCompositum`, including any isomorphic copy, tests the stable height.
* [Lines 169–177, 221–245, 270–272 and 335–342](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342). The residue condition applied also to inverses of nonintegral elements shows preservation of the valuation ring. Thus the automorphisms are inertia, and fixation of all prime-to-residue-characteristic torsion is the good reduction test. A proper smooth model gives good reduction by smooth proper base change and Néron–Ogg–Shafarevich. Its proper comparison to the Néron model is surjective, and the dominating vertical DVRs agree. In the semistable alternative the positive powers of the identity in the Hom monoid are multiplication maps. At residue characteristic $p$ apply [R3's periodic component theorem](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L177-L195) to $[p]$. Its assumptions are exactly smoothness, separatedness, quasi-compactness, nonempty special fibre and a locally quasi-finite extension. It gives an open immersion and semiabelian reduction, hence good reduction in this potentially good case. In either alternative the integral forms pull back and a dominating component tests the full order. If there is no such model the universal test is vacuous. Finally $h_{\rm st}\le h_N(A/F)$ by base change. Thus any $H\ge M_A$ suffices for both `Below` and `Over`.
* [Lines 348–377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L348-L377). Apply (20) to a generating singleton, then to the full generating sublevel for any real $t$. In both cases $t>0$ by (18). This proves `LangSilverman` and the first two `OverGround` assertions. For an independent generating list of length $r$, $r=0$ is impossible by finiteness of rational torsion. Take successive minima $\lambda_i$ in its generated lattice for $\sqrt{h_A}$. Independent vectors realizing them still generate in the printed sense, by multiplying the witness integer by their finite index. Apply (20) with $t=\lambda_r^2$ and use (18) for the earlier minima. For the Gram determinant with the factor $1/2$ of lines 332–333, Minkowski II with the inscribed cube gives
  $$
   r^r\,\mathrm{reg}(P)\ge\prod_i\lambda_i^2
      \ge V^{-820(r-1)-1221} M_A.
  $$
  Since $820(r-1)+1221\le1400gr$, the literal `((B * r) ^ r * c.reg P)` suffices. The rational rank was unrestricted.
* The first `HeightGap` test follows from (18). Every subgroup of rank $s\le r$ has free quotient a Euclidean lattice by Mordell–Weil and positivity of the canonical height. Packing disjoint balls of half the minimum and counting the torsion lifts gives at integral $T\ge1$
  $$
   \#\{P\in\Gamma:h_A(P)\le T\}
     \le V^{1332g}(1+2\sqrt{V^{820}T})^s
     \le B(\lfloor\sqrt{BT}\rfloor+1)^r .
  $$
  Use $\lfloor x\rfloor\ge x/2$ for $x\ge1$ and $B\ge16 V^{820}$. At $T=0$ only torsion occurs. This includes $r=0$ and gives the printed `encard` and natural square root.

Finally $\mathrm{ack}(4,1)=65533$, $\mathrm{ack}(4,n+1)=2^{\mathrm{ack}(4,n)+3}-3$. Thus $\mathrm{ack}(4,2)>1\,433\,600\cdot 2^8$ and successive ratios exceed 256. At $g=1$ use $\mathrm{ack}(5,1)=\mathrm{ack}(4,\mathrm{ack}(4,1))$. By monotonicity and $(1+1/g)^8\le256$ the printed $\mathrm{ack}(32,g)$ dominates the exponent throughout. The conclusions are monotone under this increase since the active heights and determinants are positive. This proves §1.1. ∎

### 1.11 Certified examples and independent controls

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standalone verifier](../checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py#L26-L136) specifies 36 pairs $(a,d)$ with distinct squarefree $d>1$ and $b=a^2-d>1$ also squarefree and different from $d$. Take $\alpha^2=-a+\sqrt d$, $\beta^2=-a-\sqrt d$, both positive imaginary, and $w=\alpha+\beta$. Then

$$
 K=\mathbf Q(\alpha),\quad P=x^4+2ax^2+b,\qquad
 E=\mathbf Q(w),\quad Q=x^4+4ax^2+4d .
$$

The other real field is $\mathbf Q(\sqrt b)$ and the third is $\mathbf Q(\sqrt{bd})$. The independent square classes give the dihedral closure, also checked by degree-eight compositum, nonisomorphism and automorphism counts. The different real subfields for different $d$ distinguish the 36 target fields. PARI/GP 2.15.4 certifies $K,E$ and both real subfields of the quartics with `bnfcertify` in every case (**144** successes). Relative discriminants give the finite ramified places. For a generator of the free units the ratio to its conjugate is a root of unity, which detects $Q_K$ since the roots are $\pm1$. Test the four real unit square classes by the global Hilbert symbol for the quadratic extension to obtain $e_U$ by the norm criterion. The code verifies (3) for discriminants and **1,116** local Euler tests at all primes through 127, including every ramified prime of this sample. It checks (4) by rational intervals from the certified relative class numbers, Machin's formula with alternating tails, integer square roots and the positive atanh series with geometric tail for $\log q$. The intervals for $Z(1)$ have width $<10^{-28}$.

In the common field the maps are $R(z)=z(w)z(\alpha-\beta)$ and $S(x)=x(\alpha)x(\beta)$ in polynomial representatives. The verifier lifts ideals, multiplies the two images, descends by an integral kernel, and checks equality after re-extension, including the double reflex ideal for every class of $K$. The [SymPy 1.14.0 checks](../checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py#L259-L386) use exact integral basis tables and the 56 simplex nodes with coordinate sum five for both directions of (2). These nodes are unisolvent for homogeneous degree five by restriction to that affine hyperplane and the triangular binomial basis in the first three variables. For degree four one can homogenize by the coordinate sum. The checks also recover the polarized coefficient lattice, the local Smith invariants of §1.5 at 2,3,5 and the coefficient lattice elsewhere. For these orders all input projections away from 2,3,5 are full, so this computes the exact global multiplier and span index.

For each field take $\Lambda_m=\mathbf Z+mO_K$, $m=1,2,3$ and additionally $m=4,5$ for $d=2,3,5,10,15$. This lattice is its own multiplier order and is $j$-stable. The trace form with parameter $2\alpha$ is integral and positive for the indicated type. Its polarization degree is $16\Delta_K b m^6>1$ by the trace determinant and $[O_K:\Lambda_m]=m^3$. These give actual nonprincipally polarized complex CM surfaces over $\overline{\mathbf Q}$ by CM algebraicity. Equation (7) factors through the ray group of $E$ modulo $m$. Indeed principal ideles and units congruent to 1 mod $m$ stabilize. For a ray ideal $J$ prime to $m$ choose an idele with component 1 at primes dividing $m$ and put $v=NJ$. Then $c=1/v$ and the kernel test is exactly

$$
 R(J)=(z),\qquad z\bar z=v,\qquad z\bmod m O_K\in(\mathbf Z/m)^\times .
$$

Use $a=z^{-1}$ in (7), omitting the residue test when $m=1$. The code finds a principal generator $z_0$ when possible. Conjugation acts trivially modulo torsion on units, so the free exponent of $v/(z_0\bar z_0)$ must be even. Adjust by half this exponent, test the norm exactly and try every root of unity for the residue. The full set of ray representatives is checked for distinctness by `bnrisprincipal`. Divide by the kernel count for $d_E$, and use $d_{\mathbf Q}=2d_E$ by §1.4. The unit index $H_I$ is separately enumerated by the scalar-unit test on $R(u)\bmod m$. The code checks the divisibility in (1) and comparison with the maximal order.

Here $r_R,r_S,r_-$ denote the two class image sizes and the size of $\mathrm{im}(1-j)$ on $K$. The last two columns give the absolute orbit sizes and least multipliers for $m=1,2,3$.

| $(a,d)$ | $\Delta_K,\Delta_E$ | $h_K,h_+,h_E,h_{E^+}$ | $q$ | $r_R,r_S,r_-$ | $d_{\mathbf Q}$ | least $C$ |
|---|---|---|---:|---|---|---|
| 3,2 | 7168,25088 | 2,1,2,1 | 896 | 2,1,1 | 4,8,32 | 2,4,18 |
| 3,3 | 13824,27648 | 2,1,2,1 | 1152 | 1,1,1 | 4,8,36 | 2,4,18 |
| 6,7 | 363776,376768 | 8,1,8,1 | 12992 | 4,8,4 | 8,32,64 | 2,4,18 |
| 5,10 | 384000,576000 | 8,2,8,2 | 9600 | 4,2,1 | 8,16,96 | 2,4,18 |
| 8,51 | 8656128,551616 | 40,2,20,1 | 42432 | 10,20,10 | 20,80,120 | 2,4,18 |
| 9,55 | 20134400,9518080 | 32,2,32,2 | 91520 | 8,16,8 | 32,64,256 | 2,4,18 |
| 8,57 | 90972,44688 | 2,1,2,1 | 1596 | 1,1,1 | 4,24,24 | 1,8,9 |

All 36 have $h^->1$, 11 have $h_+>1$. There were **7,658 ray ideals, 118 polarized orbits, 82 nonmaximal orders**, maximum absolute orbit 256 and maximum least multiplier 50. In 21 fields $r_R\ne r_S$ and in 20 fields $d_E>r_R$ already at $m=1$. In 68 order cases $d_E>r_R H_I$. The [mixed and local checks](../checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py#L388-L478) verify the full 16 by 16 identity by fourth differences, the biquadratic rank-two control, and 180 translated progressions on $\mathbf G_a\times\mathbf G_m$ by Newton factorization and exact determinant. The pinned *external script* *(private archive)* SHA-256 `cfd0c47bc377620e20deb3e9d0618f8fb6dcabeda35f5e443ba9c7e8cb726da5` separately passed 5,040 determinants and its exponent checks.

**Adversarial outcomes.** All [36 mutations](../checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py#L486-L551) were rejected by their specified predicates, with no catch-all exception. Equal square classes, merged real fields, merged quartic discriminants, missing third quadratic, single Artin factor and omitted Euler test failed the six field checks. Replacing relative $h$ by absolute, changing the Hasse index or adding roots failed the three relative checks. Omitting real ramification, ignoring unit norms, altering reflex ramification or changing the minus image failed the four ambiguous tests. Corrupting the ordinary image, the second decimal, either norm polynomial or conjugation failed five separate tests. Replacing polarized by ordinary degree, dropping a kernel class and copying maximal degree to an order failed ray counts or polarized divisibility (3). Forcing rank four on the biquadratic, merging two dihedral types, dropping the local restriction, inflating the multiplier and forcing equal least multipliers failed five span checks. Simple-zero multiplicity, halved analytic loss, rounded prime loss and uncontrolled auxiliary degree failed four budget checks. One extra valuation digit, inadequate $n$, lost packing constant, linear length only, lost last minimum and omitted torsion lifts failed the final six checks. These outcomes test finite calculations and exponent accounting. The geometric and analytic proofs above stand separately.

**Reproduction.** Run `python3 -B attacks/checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py --selftest --checkpoint DIR`. Optional `--archive attacks/wave-15r/statements_only.tar` adds the local custody checks, also run separately here. The AWS worker stores per-field GP scripts, version and source keyed checkpoints, and checked JSON under `~/w20_d4_quartic_cm_ls_ckpt/`. The script and staged copy have SHA-256 `3385ce182f916ccb687f6240f4ce36a4d61192a34afaddcfa6abe37780c6d6b7`. The resumed `-B` run and a fresh `-I -O -B` run in `audit-3385ce182f916ccb/` exited 0 with identical stdout SHA-256 `86af745241a7cc1bb0331eaad27cf9025185404435f2b4bcf909b8e9480ecf53` and identical `checked-3385ce182f916ccb.json` SHA-256 `70250d232a7c6664a6c51382b5b3870a8ba92e751a0930ce25a58522a3493396`. The TAR stayed local.

For source custody the SHA-256s of Milne v0.10, Yuan–Zhang v3, AGHM v3 and Pazuki v2 are respectively `0ac337a885d72f6938f15724b897f568fe350d0d754d0b52370b8f3a01d2e2b5`, `d6184c74703906c6c9a8a2ba9c62924bbf4e131e7a72d3766f54f209c61d1622`, `ecf6c8c08cf81867c40a58381830ff3d6ee53aa3857262790f717f5466b05118` and `dcf7f4b08619ef27c63358fe9b67668fc618e5fa704de794e02556681e96ec27`.

## 2. CONDITIONAL / PARTIAL / NUMERIC

[theorem | unchecked | finite_test] The two GP evaluations of the Artin quotient at 1 are decimal cross-checks only. The proved lower comparisons use rational intervals. To promote any further claimed digits, shrink both endpoints until they force the desired rounding.

[implication | unchecked | class] No conjectural input remains for §1.1 on paper. The independent review gate is to recheck (3)–(9), the level descent and common-closure rows, the slope in (14), and the unaveraged descent and model dictionary. The finite suite cannot supply that review. No conclusion for arbitrary higher-dimensional simple CM factors or universal Lang–Silverman is included. A first missing step for extending the class is effective growth of the polarized reflex orbit of a primitive sextic type in terms of its discriminant.

## 3. HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | class] For a primitive sextic type, start with a cyclic sextic closure and separate the imaginary quadratic factor from the complex odd characters in the minus quotient. The imaginary quadratic estimate from R4 may pay for its individual value. The test is whether the double reflex map has a controlled cokernel on the minus class group, including the extra eigenspace. The progression lemmas already work in dimension three.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | refuted | instance] The following are proposed rows for [ACTIVE_ERRATA](ACTIVE_ERRATA.md), left here under the no-tracked-edits contract. No flaw was found in the two short-multiple lemmas or the joint index inequalities in the supplied submissions. They do need the hypotheses in the last two rows.

| Source | Failed shortcut | Status | Replacement or witness | Check |
|---|---|---|---|---|
| Dihedral quartic | Treating $K=E$ or interchanging the two class images | REFUTED | At $(8,51)$ the discriminants are 8656128 and 551616, and $r_R=10$, $r_S=20$. Twenty classes of $K$ have nonprincipal $I\bar I$, so the rational-norm condition for a reflex ideal is substantive. | §§1.2,1.11 |
| Polarized classes | Equating $d_E$ to the ordinary image size or even to $r_R H_I$ | REFUTED | At $(3,3,1)$ the image has size 1 and $d_E=2$. At $(6,7,2)$ one has $r_R=4,H_I=2,d_E=16$. | (7)–(8) |
| Integral span | Least multiplier determined by both discriminants and $H$ | REFUTED | At $(8,57)$ orders $m=2,3$ both have $H_I=6,d_{\mathbf Q}=24$, yet the least multipliers are 8,9 and span indices 32,81. | §1.5, `same_index` |
| Block separation | Conjugate one closure while fixing another copy of that same closure, or use a biquadratic involution as a rank-four norm | REFUTED | The first request is incompatible on the intersection. Use the 16 supports instead. On $\mathbf Q(i,\sqrt2)$ the involution fixing $\sqrt2$ gives values in its real quadratic subfield and rank two. | §1.7 |
| Point action | Ignoring a sign because it preserves the lattice | BARRIER | $-1$ moves points of order greater than 2. Use the full scalar kernel or level rigidity. | §§1.4,1.6 |
| Determinant | Extending the progression argument to any product, or the quadratic length to unrelated nearby points | REFUTED | An elliptic factor in a product can lie in a divisor forever. At $(0,0),(3,0),(0,3)$ in the additive plane, the columns $1,x,y$ have determinant 9 of 3-adic order 2 below $\binom32$. | §1.8 |

A development check caught an incorrect cancellation of local Euler denominators. Writing $D_J$ for the reciprocal local zeta factor, the identity used in the finished script is $D_N D_{K^+}(1-t)^2=D_{E^+}D_{K_3}D_K^2$ by (3), including at ramified primes. No rejected receipt is used.

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a degree argument stops at $h_K$, a class exponent or an ordinary image, THEN require (7) and the unit subgroup of the actual order before using it.
* IF a quartic estimate needs an effective lower bound for any of the three real quadratic characters, THEN return to the multiplicity in (3) and the upper-bound argument in (4).
* IF a simultaneous action supposes independent projections on two fields with the same closure, THEN reject it and check the individual monomial supports.
* IF a proof assumes a split period lattice, a principal polarization, a bound for the given polarization degree or an uncontrolled splitting field, THEN it does not cover §1.1.
* IF the local determinant has no common progression, THEN do not charge the quadratic length. IF the bad sum is averaged, or a last-minimum argument drops the earlier gap or the factor $r^r$, THEN reject the literal conclusion.

The two Markdown digests in the record use 64 zero characters for **both** the report and inbox digest slots before hashing each file. The verifier digest is literal.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every number field of degree D and every g-dimensional abelian variety with only simple geometric CM factors of dimension at most two, all three archived clauses hold for every embedding with (2D)^(1433600 g^8). For simple dihedral CM, both quartic discriminants are at most 2^1232 D^16 and the order index at most (2^1244 D^16)^3. [theorem | unchecked | finite_test] 36 fields, 118 polarized orbits, 36 targeted rejections."
  open_assumptions: "No conjectural premise for this class. Auxiliary GP decimals are numerical. Higher simple dimensions and universal Lang-Silverman remain open here."
  hunches: "For cyclic sextic types isolate the imaginary quadratic eigenspace in the double reflex calculation."
  refuted: "The two image sizes can differ. The polarized orbit can exceed the class image times the unit index. Equal field discriminants and input index do not determine the least multiplier."
  do_not_redo: "Reject class-exponent substitutes, independent projections on shared closures, assumed integral splitting, uncontrolled polarization loss, averaged bad sums and quadratic length for unrelated points."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — covers every CM abelian surface and products with arbitrary geometric isogeny kernels, including nonisogenous types sharing a closure."
  audit_needed: "Independently check (3)-(9), level 15 and the 16 supports, the slope and length in (14)-(15), and the model dictionary and final constants in (18)-(20)."
  next_attack: "Compute the double reflex cokernel on minus classes of primitive cyclic sextic types, tracking the quadratic factor."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md 7b9f5e0a9b3ba2ef0b134bdfb0868254b057c4745dbcb09a94f69a738e3e3a3f"
    verifier: "attacks/checks/astra63_w20_d4_nonnormal_quartic_cm_lang_silverman_check.py 3385ce182f916ccb687f6240f4ce36a4d61192a34afaddcfa6abe37780c6d6b7"
    inbox: "wiki/inbox/20261213-000608_astra63-w20_d4-quartic-cm-ls_08d5.md ed5ec9af35908f04e2c293e363ddb69e0fa687ff54b23edee186a39ce13500b2"
```
