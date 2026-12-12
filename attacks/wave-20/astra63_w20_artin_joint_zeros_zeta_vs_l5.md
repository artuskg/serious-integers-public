# Wave 20 · Joint zeros of the base zeta and the icosahedral five

**Lane 1 · Astra 6.3 · analytic pivot.** At the first five positive Riemann zeros, **both triplets are regular** in each of the three splitting fields labelled 5567, 536 and 136 below. This is an unconditional result about 15 field–point pairs, plus conjugates. It uses a nonzero Hecke value **and** a quintic-zeta derivative, not a positivity conjecture. At 41959 the entire quintic zero count through height 35 is certified, but the five Hecke values on the critical line are not. For **all four** fields, including 41959, §6.1 also proves $L_5$ nonvanishing and triplet regularity in two explicit edge strips through height 35. No global Artin, Dedekind or ERH conclusion is claimed.

**Reproduction.** [Verifier](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py) · [Gate C](../../STRENGTH_LEDGER.md#L1-L21) · *archive* *(private archive)*. Run from the repository root:

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py --selftest
```

The run uses exact integer/polynomial operations and outward complex disks, not machine floating-point evaluations. `--primes` additionally streams every local row. The verifier reads the 346,624-byte TAR (SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`) and compares **all 41** distinct regular members to both the corresponding Git blobs at research pin `9e966fe6d35728efbdbe1f07b2d92709b70ebce7` and their checked-out copies. The TAR itself is bound by hash, not assumed tracked. The sole imported project engine is the [Wave 19 group engine](../checks/astra_w19_universal_analytic_tensor_stabilization_check.py#L63-L304) read from that pin, SHA-256 `c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980`. This is a paper proof with an exact finite computation, not a formal replay. The classical inputs are specified below; there is no input file of assumed zeros or numerical function values.

## 1. Orders, two different zetas, and Sol's tests

Let $E/K$ be Galois with group $A_5$, and $F=E^{A_4}$. Throughout the order arguments take an interior point $0<\Re s<1$, positive order for a zero, negative for a pole. Write

$$
 Z=\zeta_K,\qquad B=\zeta_F,\qquad (X,Y,U,T)=(L_{3a},L_{3b},L_4,L_5),\qquad
 (m,x,y,z,w)=\operatorname{ord}(Z,X,Y,U,T).
$$

**Here $Z$ in Sol's second test is the base zeta.** In the numerical applications $K=\mathbb Q$ and $B$ is the quintic zeta. One must not substitute $B$ for $Z$ in that test. Nor is $T$ the zeta of the quintic. All $L$'s here are the finite parts with inertia factors. We use Brauer meromorphy, Artin induction formalism, the Dedekind zeta theorem and entirety of nontrivial finite-order Hecke $L$-functions. In particular one may take orders of the individual irreducibles without assuming Artin holomorphy.

Use $D_5$ of **order ten**, $S_3=N(C_3)$ and the nontrivial abelianization characters indicated. Identify a character with its Artin function in the following table. The two faithful $C_5$ pairs are labelled so that $H_a$ contains $X$. These are direct Frobenius-reciprocity identities, also checked in §2.

| Function | Source | Product | Order |
|---|---|---|---|
| $P$ | $\operatorname{Ind}_{D_5}\mathrm{sgn}$ | $XY$ | $p=x+y$ |
| $J$ | $\operatorname{Ind}_{S_3}\mathrm{sgn}$ | $XYU$ | $j=p+z$ |
| $T$ | $\operatorname{Ind}_{A_4}\chi_3$, character of order 3 | $T$ | $w$ |
| $H_a,H_b$ | $\operatorname{Ind}_{C_5}\chi_5^{\pm1},\operatorname{Ind}_{C_5}\chi_5^{\pm2}$ up to swapping | $XUT,YUT$ | $h_a=x+z+w,\ h_b=y+z+w$ |
| $B$ | $\operatorname{Ind}_{A_4}1$ | $ZU$ | $b=m+z$ |

All seven orders $m,b,p,j,w,h_a,h_b$ are nonnegative. They give the **whole raw monomial order cone** here. The other ten distinct rows are $j+w,j+2w,2j+2w,m+w,b+w,b+2w,m+p+w,b+j+w,b+j+3w,b+3j+5w$. In particular $z\ge0$ is **not** an available row. Projecting $1+4$ to $4$ would insert the desired Dedekind quotient. See the [cone distinction](../wave-19/astra_w19_universal_analytic_tensor_stabilization.md#L14-L26) and [basis verification](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L696-L742).

### 1.1 Both triplets, without self-square positivity

The exact two-way tests are

$$
 x=j+w-h_b,\quad y=j+w-h_a,\quad z=j-p=b-m.
$$

Thus $X$ has a pole iff $h_b>j+w$, $Y$ iff $h_a>j+w$, and $U$ iff $p>j$ (equivalently $m>b$). These identities alone are reformulations. The useful simplification is a sufficient certificate using only values and **first** derivatives.

If $x=-k<0$, then $y=p+k$, $z+w=h_a+k$, hence

$$
 h_b=p+h_a+2k\ge2k,\qquad j+w=p+h_a+k\ge k.
$$

Consequently $H_b=H_b'=JT=0$ at the point. Interchange $a,b$ to handle $Y$. Contrapositively, each of

$$
 |H_i|+|H_i'|+|JT|>0\qquad(i=a,b)
$$

excludes a pole of the **opposite** triplet. Both inequalities exclude the pair. The product here is essential: $JT\ne0$ means **both** factors are nonzero. For the raw order vectors $(0,-1,1,1,0)$ and $(0,-1,1,0,1)$ the lower bounds are attained with respectively $J$ alone or $T$ alone vanishing among these two factors. In particular no implication from $T\ne0$ alone holds on this cone.

**A second unconditional test at a base zero.** If $m\ge1$ and $x=-k$, then

$$
 b+w=m+z+w\ge m+k.
$$

Thus $T\ne0$ would force a multiple zero of $B$. Equivalently, at **any** base zero, $T\ne0$ and $B'\ne0$ exclude both triplet poles. A nonzero $B$ or known simplicity of all nearby $B$-zeros works in place of the derivative. We do not need $B(s)=0$, simplicity of $Z$ or positivity of a tensor square. Conversely $B'\ne0$ alone is insufficient: $(1,-1,1,0,1)$ has $b=1$. The first-derivative argument is a pointwise result at the actual base zero, not at a rounded approximation to it.

### 1.2 The quintic quotient, without self-square positivity

If $z=-\ell<0$, then $b,j\ge0$ give $m,p\ge\ell$; $h_a,h_b\ge0$ give $x,y\ge\ell-w$, so $p+2w\ge2\ell$. Thus $Z=P=0$ and either $T=0$ or $p\ge2\ell$ and $P'=0$. This proves the other test:

$$
 |Z|+|P|+|T P'|>0\quad\Longrightarrow\quad U\text{ regular}.
$$

In fact the **exact maximum possible pole depth given just $(m,p,w)$** in the integer raw cone is

$$
 D(m,p,w)=\min\{m,p,w+\lfloor p/2\rfloor\}.
$$

For every $0\le\ell\le D$, take $x=\lfloor p/2\rfloor$, $y=\lceil p/2\rceil$, $z=-\ell$; all seven defining inequalities hold. The displayed jet test passes **iff** $D=0$: $m=0$, $p=0$, or $p=1$ and $w=0$. This is an exact information limit, not a claim that a possible pole occurs. $(1,1,1,-1,0)$ and $(1,0,1,-1,1)$ have $b=0$ (quintic zeta **nonzero**) and exhibit the double-$P$ and zero-$T$ branches respectively. If $Z$ were interpreted as the quintic zeta, the claimed implication would fail on both vectors.

The converses of the sufficient tests as statements about **actual orders** must not be inferred. All three jet inequalities can fail for $(1,1,1,0,1)$, $(1,-1,2,1,2)$ and $(1,0,1,-1,3)$, respectively with no pole, a triplet pole and a quotient pole. Order models respect the stated linear inequalities; they are not examples of arithmetic singularities.

## 2. Entire-Hecke supports and the positivity boundary

Write $I(H,\lambda)=\operatorname{Ind}_H^G\lambda$. Only **nontrivial linear** $\lambda$ generate the entire-Hecke cone in this section. In $2.A_5=\mathrm{SL}_2(5)$ write $a,b$ for the doublets, $c,d$ for the faithful 4 and 6, and $x,y,z,w$ for the inflated $3a,3b,4,5$. Here letters in a word mean **addition of characters**, repetition is multiplicity; the same word evaluated on orders is their sum. The label $b$ here is a spin coordinate, not the quintic-zeta order of §1.

| Group | All distinct nontrivial linear inductions (one word per column) |
|---|---|
| $A_5$ | `w xy xyz xzw yzw xyzw xyzww xxyyzzww` |
| $2.A_5$ | all eight above and `d dd cd ccdd acd bcd abcdd abccddd aabbccccdddddd axzcwd byzcwd abxyzcwwdd` |

[Multiplicity tables by subgroup and character order](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L673-L694) · [recomputation](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L744-L818). The groups are built as even permutations and determinant-one matrices over $\mathbb F_5$. The engine closes subgroups and takes conjugacy representatives. It diagonalizes the class algebra modulo 2521: the group orders are units and the exponents divide 2520. Ordinary central characters reduce to distinct homomorphisms (orthogonality with dimensions and group order invertible); a separating class-algebra element gives all of them. Character norms recover the uniquely checked positive dimensions $\le\sqrt{|G|}$; the multiplicities in these products and restrictions are smaller than 2521, so the nonnegative residues recover the integers. For each normal kernel with cyclic quotient of order $o$, the verifier runs through all primitive exponents modulo $o$, pairing the coset sums with the inverse roots of unity. It checks the dimension sums, the full multiset and equality with the engine's independently accumulated columns, including the abelianization cardinality check. There are 59 and 76 subgroups, respectively; 14 and 35 nontrivial linear characters **on representatives**, giving 8 and 20 distinct vectors. The raw cones including trivial inductions have 17 and 32 distinct rows.

For each target letter, intersect the supports of **all** entire-Hecke columns containing it. In $A_5$ every intersection is its singleton. In the cover the only nonsingletons are $a\mapsto\{a,c,d\}$, $b\mapsto\{b,c,d\}$, $c\mapsto\{c,d\}$. This also answers the question for arbitrary nonnegative combinations, since supports take unions. A singleton intersection does not supply a singleton generator. Neither target triplet nor either doublet is a pure ray. A pure ray requires every summand used to lie on that ray. For $A_5$ the only pure ray is `w`, from the two cubic lines on $A_4$: the Hecke base has degree **five**, not one or twelve. In the cover `w` is inflated, and `d` comes from the two order-four lines on the order-20 subgroup; the order-two line on $C_{10}$ gives `dd`. No cyclic line gives the single `d`.

In $A_5$, for $x=-k$ the individually forced positive entire columns are precisely `yzw`, `xyzw`, `xyzww`, `xxyyzzww`, with lower bounds $2k,k,k,2k$. This follows from §1 and the two scaled witnesses there. For $a=-k$ the analogous list is `cd`, `ccdd`, `abccddd`, `aabbccccdddddd`, with bounds $k,2k,k,2k$: use `acd` and `abccddd = abcdd + cd`. Put all inflated orders zero and take $(a,b,c,d)=(-k,0,k,0)$ or $(-k,-k,0,k)$. Substitution in the table and the trivial inductions shows all raw inequalities hold for $m\ge0$, and every other nontrivial column is zero in at least one witness. In particular the pure `d` need not vanish. These are coincidences at one point, not aggregate zero counts.

### 2.1 Additional premise: positivity of self-squares

At a point impose in addition

$$
 D_{ij}=\operatorname{ord}L(\chi_i\overline{\chi_j}),\qquad
 u^tDu\ge0\quad\text{for every genuine multiplicity vector }u\ge0.
$$

By homogeneity and density this is copositivity over the reals. The trivial coordinate is allowed. This is a **hypothesis**, for example supplied on the line by Weil positivity for all those completed self-squares. It is not mere positivity of prime-side log coefficients, and it is not just positivity for monomials. The [Wave 19 localization argument](../wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md#L238-L249) separately shows that full monomial Weil positivity kills off-line orders in the strip. It leaves signed compensation on the line.

For a target pole $-k$ the trivial–target block has diagonal $m$ and $d_*$ and off-diagonal $-k$. Testing $r\cdot1+s\chi$ gives $m>0$ and $md_*\ge k^2$. For the triplet, $3a\otimes3a=1+3a+5$; for the doublet, $2a\otimes2a=1+3b$ in the chosen labels. Therefore

$$
 A_5:\quad w\ge v=\max(0,k-m+\lceil k^2/m\rceil),\qquad
 2.A_5:\quad y\ge\lceil k^2/m\rceil-m.
$$

The doublet inequality need not force any positive inflated order at $k=m=1$. For $A_5$, a simple base zero forces $w\ge k^2+k-1$; a zero-free base point precludes any pole. At $m=2,k=1$ even this strengthened system allows $w=0$: $(2,-1,1,1,0)$ passes. **The multiple-zero exception is real for the inference**, not an assertion that a multiple Riemann zero or an Artin pole exists.

Sharpness for all positive integers $m,k$ follows by substitution. In $A_5$ take $(m,-k,k,\max(0,k-v),v)$. In the cover take $(m,a,b,x,y,z,c,w,d)=(m,-k,0,0,v,0,k,0,0)$ with $v=\max(0,\lceil k^2/m\rceil-m)$. These satisfy raw and projected monomial inequalities. In the first matrix the only negative pair is $(1,3a)$ (here 1 denotes the trivial character); in the second the only negative pairs are $(1,2a),(2b,4_{\rm inflated})$, disjoint, each with diagonals $m,m+v$ in the latter case. The blocks are positive semidefinite and the remaining entries nonnegative. Thus the positive part forced in the companion coordinate is sharp. In both groups the smallest possible **maximum** order over the entire columns is $2\max(k,v)$: `xxyyzzww` equals twice `xyz` plus twice `w`, and also twice `xzw` plus twice `y`; use `ccdd` as well in the cover. The witnesses attain the bound. For the quotient, even $(1,1,1,-1,0)$ passes all self-squares (negative blocks $(1,4),(3a,3b)$), though not the projected $4$ inequality. The [fusion checks](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L781-L811) exercise finite ranges; the formulas and block proof, not those ranges, prove the general statements.

## 3. A genuine global obstruction when the base may vary

For a fixed nontrivial monomial $\tau=\operatorname{Ind}_J^G\theta$, $\theta\ne1$, count nontrivial zeros of the **base** zeta, with multiplicities, in $0<\Im s\le H$ at which $L_K(s,\tau)\ne0$. Divide by the total number of base zeros with the same convention. There is **no positive lower bound uniform in number-field bases**, even for $G=A_5$ and the fixed five. The following construction makes the limsup arbitrarily small using actual shared Hecke factors, not a spectral order model.

Start with a fixed realization $L/\mathbb Q$ of $G$ (use the splitting field at 41959 for $A_5$). Put $g=|G|$. For each $r\ge1$ take $r$ distinct rational primes splitting completely in $L$ and choose a prime above each. By weak approximation choose $\alpha_i\in L^\times$ with valuation 1 at its chosen prime and 0 at every other prime over those $r$ primes. The $rg$ conjugates $\sigma\alpha_i$ have independent square classes by these valuations. Adjoin all their square roots. The extension $E/\mathbb Q$ has group $\Gamma=V\rtimes G$, $V=(C_2)^{rg}$ with $r$ regular blocks: the sign changes are independent and permuting the chosen root symbols together with their radicands gives a section. Put $K=E^G$ for this complement. Then $E/K$ has group $G$ and $[K:\mathbb Q]=|V|$.

As a $\Gamma$-module the base permutation representation is $\operatorname{Ind}_G^\Gamma 1$. Fourier decomposition on $V$ gives one summand $\operatorname{Ind}_{V\rtimes G_\chi}^\Gamma(\chi\otimes1)$ per $G$-orbit on $\widehat V$, with $G_\chi$ the stabilizer. The $\chi=1$ term gives the Riemann zeta and the others give entire Hecke functions. Likewise $\operatorname{Ind}_G^\Gamma\tau=\operatorname{Ind}_J^\Gamma\theta$ splits by $J$-orbits with factors induced from $\chi\otimes\theta|_{J_\chi}$: this follows by taking the character basis of the regular $V$-module tensored with $\theta$ before inducing to $\Gamma$. **Every** such factor is entire, including at $\chi=1$. Each free $G$-orbit splits into $[G:J]$ free $J$-orbits and contributes the same Hecke function over $L$ that many times. Thus free-orbit zeros cannot be canceled. For another fixed ground field realizing $G$ the same argument works with all degrees scaled by its degree over $\mathbb Q$.

Write $D=2^{rg}$ and $e$ for the number of nonfree characters. A nonidentity element fixes at most $2^{rg/2}$ colorings. The union bound gives $e/D\le(g-1)2^{-rg/2}$. The remaining base factors have total degree $e$. The classical Riemann–von Mangoldt formula for each fixed Hecke function of absolute degree $d$ gives $\frac{d}{2\pi}H\log H+O(H)$ positive-ordinate zeros, counted with multiplicity. Apply this first for **fixed** $r$, then vary $r$. The limsup of the requested nonvanishing fraction is at most $e/D$. For $r=1$ the exact nonfree counts are $16\,116\,276\,856$ out of $2^{60}$ and $1\,152\,932\,499\,813\,277\,696$ out of $2^{120}$ for the two groups. The verifier subtracts larger stabilizers from $2^{[G:S]}$ down the subgroup lattice. No effectiveness uniform in $r$, distinct-zero denominator, or counterexample for **fixed $K=\mathbb Q$** is asserted. Over $\mathbb Q$ the trivial character does not occur in the five; absence of a shared representation is not a theorem about distinct analytic zeros.

## 4. Arithmetic inputs and Euler ledger

Use the following polynomials, with $R$ denoting the verifier's polynomial `P` (not the Hecke product $P$). The labels are **square roots of quintic field discriminants**. Let $q_B=\sqrt{|D_F|}$ and $q_T=\sqrt{\mathfrak f(T)}$ for the absolute Artin conductor. The cutoff $N$ is inclusive. A dash means no such analytic evaluation.

| Key | Polynomial | Signature $(r_1,r_2)$ | $q_B$ | $q_T$ | $N$ | Positive zeros of $B$ through 35 |
|---|---|---:|---:|---:|---:|---:|
| F | $t^5-t^4-15t^3+36t^2-21t+1$ | $(5,0)$ | 5567 | 5567 | 2,200,000 | 117 |
| W | $t^5+2t^3-4t^2+6t-4$ | $(1,2)$ | 536 | 536 | 400,000 | 91 |
| O | $t^5-t^4+2t^2-2t+2$ | $(1,2)$ | 136 | 2312 | 1,000,000 | 76 |
| R | $h(t)=t^5-t^4-18t^3-15t^2+13t+3$ | $(5,0)$ | 41959 | $41959^2$ (not evaluated) | 16,600,000 for $B$ only | 138 |

**Conductor convention.** The name “41959 window” refers to this ramification prime and the specified $h$. $D_F=41959^2$, and the five has conductor $41959^4$, **not** 41959. The scalar-twisted degree-two conductor in [Wave 17](../wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md#L7-L27) is a different invariant. We do not transfer a zero calculation between representations.

### 4.1 Field and local checks

[Exact field checks](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L207-L253). The polynomial discriminants are $5567^2,1072^2,136^2,41959^2$ in table order; the real-root counts are exact. Irreducibility and a good prime of type $(1,1,3)$ are witnessed respectively by $(2,7),(3,5),(3,11),(2,3)$. The group is transitive in $A_5$ and divisible in order by 15; a subgroup of order 15 would be cyclic, and order 30 is excluded by simplicity. This proves $A_5$. For F, O, R the Dedekind index criterion is checked at every possible prime: write the product of the distinct lifted factors as $a$, the product of the remaining multiplicities as $c$; $a,c,(f-ac)/p$ have trivial common gcd modulo $p$. The signatures in `(residue degree, multiplicity)` notation are

- F: $19:(1,1),(2,2)$; $293:(1,1),(1,2),(1,2)$.
- O: $2:(1,1),(1,4)$; $17:(1,3),(2,1)$.
- R: $41959:(1,1),(1,1),(1,3)$. Here $D=I=C_3$ locally because the two simple roots are fixed and the triple is tame.

For W at 67 the pattern is $(1,1),(2,2)$, with no index there: if the index were divisible by 67, the field discriminant would be prime to 67. Then the two roots in each of the two repeated residual clusters would differ by a multiple of 67 in an unramified splitting field, forcing polynomial discriminant valuation at least 4 rather than 2. At 2 the Newton polygon has slopes $-1,-1/4$, hence a linear and a totally ramified quartic factor. The index is divisible by 2 by Dedekind's test ($f\equiv t^5\bmod2$, $4\mid f(0)$), so the field discriminant exponent is at most 6.

For both wild cases the decomposition group fixes the singleton and lies in $A_4$. Inertia is transitive on four letters, so is $V_4$ or $A_4$. In the latter case decomposition equals inertia and the tame quotient of order 3 is impossible over $\mathbb Q_2$ with residue degree one (Frobenius acts by squaring). Thus $I=V_4$ and the first two lower groups are $V_4$. Each contributes 3 to the permutation conductor, forcing exponent 6 and no further groups; W therefore has index exactly 2. Decomposition cannot be $V_4$: a totally ramified biquadratic extension of $\mathbb Q_2$ with break one would require three ramified quadratic characters of conductor exponent 2, whereas the units modulo 4 have only one nontrivial character. Thus $D=A_4$, $D/I=C_3$. The five has two $I$-invariants and conductor exponent 6; the Frobenius trace there is $-1$ by averaging over the order-three coset. This gives the indicated quadratic polynomial below.

For clarity, two extra polynomial controls are **not** part of the zero sample. For $t^5+t^4-11t^3-t^2+12t+4$ the group witnesses are 5 and 17, all roots are real, and the polynomial discriminant is $(8\cdot881)^2$. At 881 a triple linear root and a simple quadratic force ramification (three coalescing roots in an unramified splitting field would cost at least 6 in the discriminant). At 2 the shift by 1 has a length-three slope $-1/3$, giving discriminant exponent at least 2. The integral element $(2+t+3t^2+3t^3+t^4)/4$ certified by its monic integral resultant gives index divisible by 4, hence exactly 4 and field root 1762. The square-discriminant $t^5-2t^4+2t^3-t^2+1$ at 47 has transitive group of order **10** by the exact quintic group test, not $A_5$.

### 4.2 Factors including bad primes

Write $[d_1,\dots,d_k]=\prod_i(1-X^{d_i})$, $X=p^{-s}$. Entries are **denominator** polynomials. The sextic coset character on $G/D_5$ is $1+5$, so divide its polynomial by $1-X$ for $T$. Equivalently $T=\zeta_{E^{D_5}}/Z$ and is entire by its cubic Hecke realization. Both $B$ and $T$ have completed sign $+1$ by these zeta identities. At a complex conjugation of type $2A$ the five has two negative eigenvalues, just as the degree-five permutation module has. Thus the number of odd gamma factors is $r_2$ for both.

| Place | $T$ | $B$ |
|---|---|---|
| Unramified identity | $[1,1,1,1,1]$ | same |
| $2A$ | $[1,2,2]$ | same |
| $3A$ | $(1-X^3)^2/(1-X)$ | $[1,1,3]$ |
| $5A,5B$ | $[5]$ | same |
| F: 19; W: 67 | $[1,2]$ | same |
| F: 293 | $[1,1,1]$ | same |
| O, W: 2 | $1+X+X^2$ | $[1,1]$ |
| O: 17 | $[1]$ | $[1,2]$ |
| R: 41959 | $[1]$ | $[1,1,1]$ |

At a tame involution the five has invariant dimension 3, so exponent 2; on the four-letter orbit the decomposition group is $V_4$ at 19 and 67 and $C_2$ at 293. In the former case the residual involution has trace 1 on invariants, in the latter it acts trivially. At tame inertia of order three the five has invariant dimension 1 and exponent 4; even for the $S_3$ decomposition at 17 the coset consists of involutions of trace 1, so the invariant line is fixed. These statements also follow from the sextic cycle types $(1^6),(1^2,2^2),(3^2),(1,5)$ and the averaging projector onto inertia invariants. They give exactly the two conductor columns in §4.

[Local ledger algorithm](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L255-L398). At good primes count fixed roots via $\gcd(t^p-t,f)$; in $A_5$ this determines the type except for splitting the five-cycles, unnecessary for either polynomial. For F, W, O the extra distinction at odd primes compares the Vandermonde of the ordered Frobenius orbit to the positive polynomial discriminant root modulo $p$; a relabelling of odd parity exchanges the labels. At the inert prime 2 of F the two parity orbits of pentagons each yield an integral sextic in the sum of edge products. The sorted roots orient the Vandermonde positively. Exact root intervals enclose the coefficients tightly enough to recover the unique integers (the orbits are Galois-stable); the adjacent and diagonal sums reduce to different residues and only the even sextic vanishes at the adjacent sum. R fuses the cycles, including at 2. No class-splitting calculation is used to impute a sign to a triplet value.

The reciprocal polynomial recurrence computes each prime-power coefficient; multiply the coefficient for $p^i$ into exactly those $n$ of valuation $i$. All primes through $N$ are taken, with count checked against $\pi(N)$. In order `(1,2A,3A,5A,5B,ramified)` the ledgers count F `(2691,40817,54367,32311,32474,2)`, W `(563,8480,11291,6760,6764,2)`, O `(1279,19587,26150,15783,15697,2)` and R `(17851,266675,355716,426942 combined,1)`. [SHA-256 fixtures](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L821-L835) detect drift; they do not replace the algebraic derivation.

## 5. Numerical proof and error budget

### 5.1 Disks and primitive functions

[Disk code](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L36-L146). Set $M=2^{520}$; store $(a,b,e)$ for the disk of center $(a+ib)/M$ and Euclidean radius $e/M$. Integer square root supplies lower and upper norm bounds. Component floors cost less than two units jointly. Products include both linear error terms using the center 1-norms, the error product, and three units to cover center rounding and the floor of the error. For centers $A,D$ with errors $u,v$ in ordinary units, the quotient error before rounding is at most $(u|D|+|A|v)/(|D|(|D|-v))$ for $|D|>v$; the code uses lower denominator norms and upper numerator norms. No reciprocal is taken through zero. All printed decimals are rounded centers, **additional** to internal radii.

- For $\exp$, halve to modulus at most $1/8$, use degree 85, add one unit since $2/(8^{86}86!)<1/M$, then square back. For logarithms use $2\sum_{j=1,3,\ldots,525}v^j/j$ for $v=(u-1)/(u+1)$ after range reduction, with $|v|\le1/2$. The remainder is at most $2\cdot2^{-527}/(527(1-1/4))<1/M$. This also gives $\log2$ and Machin's $\pi=16\arctan(1/5)-4\arctan(1/239)$.
- For $\log\Gamma(z)$ shift to $u=z+80$, $\Re u\ge80$, and use Stirling through $B_{126}$. Euler–Maclaurin and the periodic Bernoulli bound give error at most $2|B_{128}|/(128\cdot127\cdot80^{127})<10^{30}/M$ (allow the first omitted term and its integral). For $\Gamma$ exponentiate **before** dividing by $\prod_{j=0}^{79}(z+j)$. For a continuous argument, instead subtract the individual right-half-plane logs, rotating by $-i$ and restoring $i\pi/2$ where needed; a principal log of the product would lose the winding.

### 5.2 The actual base zeros

[Base brackets and exhaustion](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L148-L205). The five rational centers there, beginning $14.134725141734,21.022039638771,25.010857580145,30.424876125859,32.935061587739$, are **seeds**. The brackets use the full strings, each with endpoints $\pm10^{-83}$ from its center. For $s=1/2+it$, $\pi^{-s/2}\Gamma(s/2)\zeta(s)$ is real by the functional equation. Opposite strict signs are certified at each pair of endpoints. With Euler–Maclaurin summed through $B_{2r}$ at $n$, use

$$
 \sum_{a<n}a^{-s}+n^{-s}\left(\frac n{s-1}+\frac12+
 \sum_{k=1}^r\frac{B_{2k}(s)_{2k-1}}{(2k)!\, n^{2k-1}}\right),\qquad
 |R|\le\frac{|B_{2r}|\,|(s)_{2r}|\, n^{1-\Re s-2r}}{(2r)!(\Re s+2r-1)}.
$$

Here $(s)_k$ is rising. The implementation majorizes $n^{-\Re s}$ by 1 and the last denominator factor from below by $2r-1$. Use $(n,r)=(160,64)$ at the brackets and $(40,24)$ on the top segment $[1/2,2]+35i$, covered by 300 disks of radius $1/400$ (rounded outward). Every top disk has $\Re\zeta>0$; the arm at 2 has this property from absolute convergence and $\zeta(2)<2$. Therefore the continuous argument correction at height 35 has absolute value $<\pi/2$. In the Riemann–von Mangoldt argument formula the term $1+\vartheta(35)/\pi$ is within $1/2$ of 5 (center $4.871806417917\ldots$), with $\vartheta(t)=\Im\log\Gamma(1/4+it/2)-(t/2)\log\pi$. The only possible integer count is 5. The five brackets therefore isolate simple zeros, with no unaccounted positive zeros up to 35. The eta series excludes real zeros in $(0,1)$. All subsequent point evaluations enclose the **whole** corresponding $t$-bracket.

### 5.3 Two reflected integrals

Let $L=B$ or $T$, $q=q_B$ or $q_T$, $o=r_2$, $A=q\pi^{-5/2}$ and $b_0=3/2$. With $R_B(s)=s(s-1)$, $R_T(s)=1$, set

$$
 G_o(s)=\Gamma(s/2)^{5-o}\Gamma((s+1)/2)^o,\quad
 C(s)=R_L(s) A^s G_o(s)L(s),\quad D(s)=e^{-ib_0(s-1/2)}C(s).
$$

The omitted $\pi^{-o/2}$ is constant. By the Dedekind functional equations, $C(s)=C(1-s)$, $C(\bar s)=\overline{C(s)}$, and $C$ is entire. For $T$ this also uses its nontrivial Hecke realization; the sextic quotient alone would not prove entirety. Classical finite order and the functional equation give polynomial vertical growth of the finite parts on fixed strips away from the pole (apply Phragmén–Lindelöf from absolute convergence and the reflected gamma ratios). Thus the gamma decay $e^{-5\pi|t|/4}$ dominates the tilt on the closing edges. This growth argument concerns the known zeta and Hecke functions only.

Put $D^*(u)=\overline{D(\bar u)}$, which has the opposite tilt. Shifting a Cauchy contour from 4 to $-3$ and reflecting gives

$$
 D(s)=\frac1{2\pi i}\int_{(4)}\left\{\frac{D(u)}{u-s}+\frac{D^*(u)}{u-(1-s)}\right\}du.
$$

On the line the second integral is the conjugate of the first; for $D'$ it is the **negative** conjugate of the first squared-kernel integral. The sample points are $u=4+ij/H$, $H=11$, $|j|\le1100$. Thus for the value use the real part of the first kernel sum divided by $\pi H$; for the derivative use $i$ times the imaginary part of the squared-kernel sum divided by $\pi H$. [Grid and integration](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L400-L530).

### 5.4 Three analytic errors, before division by the scale

Let $I(d,r)=r^2/d+2r/d^2+2/d^3=\int_0^\infty(r+y)^2e^{-dy}dy$. For each angle below put $d=5\alpha/2-b_0>0$. Rotate the defining gamma integral through angle $\operatorname{sgn}(y)\alpha$ in the open right half-plane. Then

$$
 |G_o(r+iy)|\le C_o(r,\alpha)e^{-5\alpha|y|/2},\qquad
 C_o=\Gamma(r/2)^{5-o}\Gamma((r+1)/2)^o (\cos\alpha)^{-(5r+o)/2}.
$$

For integer $r$ the code replaces $\sqrt\pi$ in half-integer gammas by 2, rounds the cosine exponent up, and uses the positive degree-10 alternating lower bound for cosine. Below $C_o$ may denote this larger bound. In all cases $|R_L(r+iy)|\le(r+|y|)^2$ on the indicated lines. The estimates include both signs of $y$ and both reflected integrals. [Exact bounds](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L473-L508).

1. **Dirichlet tail.** Both coefficient sequences satisfy $|a_n|\le d_5(n)$ by the local factors. In the difference from truncating after $N$, shift the tail integrals to $r=56$ (no kernel crossed). There $\sum_{n>N}d_5(n)n^{-56}\le N^{9/8-56}\zeta(9/8)^5\le8N\,9^5/N^{56}$, since $N\le8^8$. For $\alpha=0.612$ use
   $$E_N=\frac{2 A^{56} C_o(56,\alpha) I(d,56)\,8N\,9^5}{55\pi N^{56}}<10^{-46}.$$
   The line distances exceed 55, also sufficient for the squared kernel. Double $E_N$ on the top segment, where the minimum distance exceeds 54.
2. **Infinite trapezoid error.** Apply the analytic-strip trapezoid estimate to the **finite Dirichlet polynomial** times the gamma and kernel factors. For each boundary at distance $a$ the bound is its absolute integral divided by $e^{2\pi Ha}-1$, with the original $1/(2\pi)$ normalization. Indeed Poisson summation and shifting each nonzero Fourier mode to the decaying boundary give a geometric series; exponential decay justifies the shifts and summation. At $r=1,7$ the distance is 3, the polynomial is bounded by $(1+\log N)^5\le18^5$, and the kernels on the critical line by 2 or 4. With $\alpha=0.8$ an overestimate is
   $$E_A=\frac{16\cdot18^5\sum_{r=1,7} A^r C_o(r,\alpha)I(d,r)}{\pi(e^{6\pi H}-1)}<10^{-51}.$$
   On the top $s=1/2+x+35i$, $0\le x\le1$, replace the left boundary by $7/4$, keeping the right one. The first-power kernel costs at most 4; here $A^{7/4}\le A^2$, each gamma at its real argument is at most 2 by log convexity, the cosine cost at most $2^6$ and the series at most $3^5$. It suffices to **add**
   $$E_L=\frac{16 A^2 2^5 2^6 3^5 I(1/2,2)}{\pi(e^{9\pi H/2}-1)}<10^{-52}.$$
3. **Missing mesh points.** At $r=4$, $\zeta(4)^5<32$. For $\alpha=1.45$ the bound decreases beyond 100. Integrate from 100 to dominate the mesh with $|j|>1100$:
   $$E_J=\frac{2 A^4 C_o(4,\alpha)\,32 I(d,104)}{\pi e^{100d}}<10^{-64}.$$

These absolute inequalities hold for the **seven** actual grids in §4, not for the uncomputed five at 41959. On the top the combined bound $2E_N+E_A+E_L+E_J<10^{-45}$ is checked. On the line at the five brackets, after division by $|S(s)|$ with $S=D/L$ given by the explicit factors, the three errors $(E_N,E_A,E_J)$ are individually below $(10^{-14},10^{-24},10^{-34})$ for F, W, O, and $(10^{-16},10^{-21},10^{-35})$ for R. The code uses the actual higher-precision bounds at each point, not rounded table cutoffs.

### 5.5 Finite-sum acceleration and rounding

For $u=4+ij/H$, group consecutive integers into blocks with integer center $c$ and $|c-n|/c\le1/64$. Accumulate exact signed moments $\sum a_n(c-n)^k$ for $0\le k<76$. Multiply the resulting sum by the phase $c^{-ij/H}$ after applying coefficients $(u)_k/(k! c^{4+k})$. This is the binomial expansion of $n^{-u}$. Since $|u|\le104$, the omitted coefficient at $k$ is at most $\binom{103+k}{k}$ before the geometric factor; the successive ratio after $k=76$ is $<1/2$. Also $\sum|a_n|c^{-4}\le2\zeta(4)^5<64$. Thus the error **per block** is bounded by

$$
 128\binom{179}{76}/64^{76} + \big(8\cdot76(2^{180}+65)+4\big)/M
$$

with the first term rounded upward in units of $1/M$. The second term pays for flooring each normalized real moment (size at most 64) and both components of each binomial (size at most $2^{180}$), cross-errors and final floors. Vanishing rounded higher moments may be skipped under this same bound. Phase powers have true modulus 1: multiplying sequentially costs at most $2e_{\rm phase}+3$ more units per step since the previous center has modulus at most 2, checked inductively. The accumulated disk radii of all finite Dirichlet grid values are checked $<10^{-74}$. All subsequent multiplications and summations propagate those disks, in addition to §5.4.

For each quintic derivative the integral first gives $D'/S$. The reported disk is for **$B'$**, obtained by widening by $500|B|$ to cover $(S'/S)B$. Indeed $14<t<35$, $|\log A|<8$, and for $v=(s+\mu)/2$, $\mu=0,1$, the series $\psi(v)=-\gamma+\sum_{n\ge0}(v-1)/((n+1)(n+v))$ bounds $|\psi(v)|\le1+6|v-1|<115$ since $\Re v\ge1/4$. Including the tilt and $1/s+1/(s-1)$ gives $|S'/S|<500$. No division by a suspected zero is used.

### 5.6 Counting all zeros, not just finding sign changes

[Top lift and signs](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L578-L671). The completed $C$ has no poles and no zeros outside the critical strip: the two endpoints are removed with nonzero limiting values and the Euler product and reflection cover the exterior (use classical nonvanishing on the 1-line). Count on the rectangle $[-1/2,3/2]+i[-35,35]$.

**Right arm.** Start at $3/2$ with the positive real value of $C$. At $s=3/2+35i$ the continuous phase of $D$ along the right arm is enclosed by the imaginary part of

$$
 \log s+\log(s-1)+s\log A+(5-o)\log\Gamma(s/2)+o\log\Gamma((s+1)/2)-ib_0
$$

plus an interval of radius $4\log2$. This uses $|\log B(s)|\le\log B(3/2)<\log16$ from the absolutely convergent Euler logarithm. Specifically with $y_p=p^{-3/2}$ and $D_p$ the actual $B$ denominator, check

$$
 B(3/2)\le 3^5\prod_{p=2,3,5,7}\frac{(1-y_p)^5}{D_p(y_p)}<16.
$$

The four factors are selected separately for each field: e.g. 5 is of type $3A$ for W and 3 is of type $3A$ for R. Treating both as inert would give an invalid bound. The tilt changes the starting phase by $-b_0$ and vanishes in argument at the critical line.

**Top arm.** Write $q_j=(u_j-1/2-35i)^{-1}$, $v_j$ for the tilted finite-polynomial sample including the factors, $a_i=\sum_j v_jq_j^{i+1}$. On $0\le x\le1$ evaluate the degree-164 polynomial with coefficients $a_i+(-1)^i\overline{a_i}$ for **$2\pi H D(1/2+x+35i)$**. Since $|q_j|\le2/7$, both geometric remainders together are bounded by $4\sum_j|v_j q_j^{166}|<10^{-50}$, checked with disks. Add $8H(2E_N+E_A+E_L+E_J)$ for the scaled analytic errors. Horner evaluation over each dyadic subinterval must place its whole image, after rotation by $-k\pi/32$, in $6|\Im|<\Re$ including errors. This excludes zero and puts the original image within $\pi/16$ of $k\pi/32$. Bisect until this holds. At $x=1$ exactly one lift of the selected wedge meets the right-arm enclosure. On adjoining arcs the centers differ by at most four units of $\pi/32$ after lifting because the common endpoint belongs to both. The center at $x=0$ determines a unique multiple $n\pi$ since $D$ is real there.

This is also the lifted argument of the **untilted** $C$ at the top midpoint, starting at positive $C(3/2)$: the subtracted phase is $-b_0(\Re s-1/2)$ throughout. By conjugation and $C(1-s)=C(s)$ the complete perimeter variation is $4n\pi$, hence the rectangle contains $2n$ zeros **including** any real ones. No presumption of a zero-free real interval for the quintic was needed.

**Line saturation.** Use $t=i/100$, $0\le i\le3500$. Here $D$ is real and the tilt is positive. The verifier takes the real kernel sum for $\pi H D$, flooring each integer rational term once. Its total error in disk units is bounded by $4H$ times the sum of the three absolute analytic bounds in units plus $\sum_j(e_j+2)$ for sample radii and floors, since $|u_j-s|\ge7/2$. Every sign is strict. Each sign change gives a zero in an open interval of width $1/100$; the printed indices are the left endpoints in hundredths. There are respectively $117,91,76,138$ changes, **equal to** the four independently lifted $n$'s. The conjugate brackets already account for all $2n$ zeros. Thus all are simple, on the line, with no real zeros and none on the horizontal edges. This is a certificate for each **whole box**, not an extrapolation from the five base ordinates.

## 6. Certified output and interpretation

Let $\rho_j=1/2+i\gamma_j$ denote the isolated base zeros in §5.2 in increasing order. Each printed pair in the table is a complex center $(\Re,\Im)$ in ordinary units, with **Euclidean error less than $10^{-12}$**, including center display error. These inequalities are checked against the decimal fixtures by disk subtraction, not inferred from the print precision. [Checks and bounds](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L532-L574) · [five-value fixtures](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L825-L835).

| $j$ | $T_{5567}(\rho_j)$ | $T_{536}(\rho_j)$ | $T_{136}(\rho_j)$ | $B'_{41959}(\rho_j)$ |
|---:|---|---|---|---|
| 1 | (0.152082864832, −0.025453259674) | (4.607682603547, −0.325590278930) | (0.412512927717, 1.281596146872) | (1.841759420417, 3.898682849168) |
| 2 | (0.155905641246, 0.779398900767) | (−1.230207361716, 3.847145163993) | (3.710073882898, −2.399061756882) | (0.089180703980, 0.353664118312) |
| 3 | (1.631367415789, 3.760952998564) | (0.045986726688, −5.339189623348) | (2.205163863879, −0.990840029313) | (1.296035606061, −1.009258872932) |
| 4 | (2.289882820854, 0.900739713174) | (3.617540452330, 4.536895375844) | (1.701661041265, 0.733303886925) | (1.866825211891, 0.344612195754) |
| 5 | (1.704180633416, −0.015799994554) | (13.583097572415, 1.438043259272) | (4.217727225605, −5.458538800367) | (5.338034331711, 8.528132421649) |

- **Unconditional.** All 15 evaluated $T$ disks have modulus $>0.154$. All 20 $B'$ disks have modulus $>0.3$. At each of the 20 base points the disk lower bound for $|B|$ is zero and the upper bound is $<10^{-15}$. Each base bracket lies inside exactly one sign-change bracket of the corresponding $B$. Inclusion is **not equality**. By §1.1 the 15 pairs in the first three fields exclude poles in **both** $X,Y$ at the actual $\rho_j$ and likewise at their conjugates, whether or not the $B$ zero coincides with $\rho_j$.
- **41959.** The certified window is $0<\Re s<1$, $|\Im s|\le35$. There are 138 positive-ordinate quintic zeros, 138 conjugates, no real zeros; all are simple on the line. The first positive bracket is $(0.58,0.59)$ and the last $(34.86,34.87)$. The five brackets containing the base intervals have left indices $1413,2102,2501,3042,3293$ in hundredths. At those base zeros $z=b-1$ is either $-1$ or 0. Any depth-$k$ triplet pole there would require $w\ge k-z\ge k$. No $T_{41959}$ disk, $P$ zero or $H_i$ jet is certified here. In particular the last column is **not** a nonvanishing test for $T$.
- **All four fields.** In this window every zero or pole of $U=B/Z$ is on the line and at most simple. Only the five positive base points and their conjugates can be poles; at every other base-free point any zero of $U$ is a simple quintic zero. Neither tiny disks nor matching brackets prove exact divisibility. If one additionally assumes self-square order positivity throughout the window, it rules out triplet poles away from the base zeros. That would upgrade the first three triplet results to the whole window; it is not part of the unconditional count.

The [self-test](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L838-L888) rejects **24 mutations**, including damaged custody, incorrect axes, wrong discriminant/signature/type, a displaced base bracket, a wrong $3A$ denominator, swapped or weakened jet claims, the wrong zeta, derivative disks, a short 41959 tail cutoff, missing or overlapping sign brackets and overextended edge bounds. The unmutated field, sign, argument, value and derivative checks are required in the same run. These controls test the implementation; they are not a proof of the unconditional analytic inputs or an independent second numerical implementation.

### 6.1 An unconditional five and triplet window even at 41959

Write $\delta(s)=\min(\Re s,1-\Re s)$ inside the strip. In **each** of the four fields, for $|\Im s|\le35$:

- If $0<\delta(s)\le3/1000$, then $T$ is nonzero and $X,Y$ are regular.
- If $0<\delta(s)\le1/1000$, then **all four** nontrivial irreducible functions are regular and nonzero.

This uses the splitting-field zeta, not extrapolation of a critical-line sample. Here are the [exact constants](../checks/astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py#L890-L907). The degree-60 splitting fields have absolute discriminants $5567^{30},2^{90}67^{30},2^{90}17^{40},41959^{40}$ in table order: tame exponent $60(1-1/e)$ and wild exponent $(60/4)(3+3)$ from §4. Thus $\log |D_E|<300$ in the first three and $<440$ in the last, which is totally real.

For $u=\sigma+it$, $\sigma=1+a$ with $0<a\le3/1000$, let $S_E(u)=\sum_\rho\Re(1/(u-\rho))$ over the nontrivial zeros of $\zeta_E$ with multiplicity. Each summand is nonnegative. The order-one Hadamard product of the pole-removed completion, paired about $1/2$ by its even functional equation, gives

$$
 S_E(u)=\tfrac12\log|D_E|+\Re\left(\frac1u+\frac1{u-1}+\frac{\zeta'_E}{\zeta_E}(u)
 +\tfrac12\sum_{j=1}^{60}\left[\psi((u+\mu_j)/2)-\log\pi\right]\right),
$$

where $\mu_j=0,1$ are the real gamma shifts. Pairing removes the exponential ambiguity: the product of the paired factors converges by the inverse-square sum, and the remaining exponential is constant by evenness (include a central power if present). Add the formula at $\sigma$ to that at $u$. The two zeta logarithmic derivatives have nonpositive combined real part by $1+\cos(t\log n)\ge0$ term by term. This is ordinary Euler positivity of a **Dedekind zeta**, not self-square order positivity.

For $0<x\le2$, $|y|\le35/2$, the digamma limit $\lim_N(\log N-\sum_{n=0}^{N-1}1/(n+x+iy))$ gives $\Re\psi(x+iy)\le\log20+18^2/(2\cdot17^2)<4$: discard the first 18 positive real terms and bound the rest below by $1/(n+2)-18^2/n^3$. For real $x$, $\psi(x)\le\log x$ by integral comparison, so $\psi(x)<1$ and, in the totally real last case, $x=\sigma/2<3/5$ gives $\psi(x)\le\log(1+x)-1/x<-1$. Using $\log\pi>1$ yields

$$
 S_E(\sigma)+S_E(u)<\frac1a+\frac a{a^2+t^2}+472,
$$

since the remaining terms cost at most $\max(300+2+30(4+1-2),440+2+30(4-1-2))$. A zero at $\beta+it$ with $\beta\ge1-\delta$ and multiplicity at least $r$ contributes at least $r/(a+\delta)+ra/((a+\delta)^2+t^2)$ to the same sum. For $(1000a,1000\delta,r)=(3,3,5)$ or $(2,1,3)$ one has $ra^2\ge(a+\delta)^2$ and $r/(a+\delta)>1/a+472$. The second lower term covers the extra pole term even at $t=0$. This is a contradiction. Reflect for the left edge. There is no omitted zero-tail estimate: all other contributions were discarded with the correct sign.

Finally $m=b=0$ there by the exhausted counts, hence $z=0$. The regular character gives $\operatorname{ord}\zeta_E=3p+5w$, with both $p,w\ge0$. Multiplicity below 5 forces $w=0$, so $h_a=x,h_b=y$ give regularity. Below 3 we have $p=0$ as well, so $x=y=0$. This proves the two claims. Neither strip reaches a critical-line base point.

## 7. Literal archive bindings

Paths in this table are member names inside `attacks/wave-15r/statements_only.tar`; links open the byte-matched copies. The terminal declarations are placeholders, not invoked theorems.

| Member and exact lines | What is actually quantified | Member SHA-256 |
|---|---|---|
| [statements_only/ArtinHolomorphy.lean:24–40](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L40), [42–51 and 57–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L60) | Inertia invariants, Frobenius at a prime above the base prime and determinant polynomial; every number-field Galois extension and finite-dimensional nonzero irreducible nontrivial complex representation; local existence and, for every valid choice, an entire function with that reciprocal product on $\Re s>1$. The five is a monomial case. A finite set of regular points for the triplets does not give the global function. | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| [statements_only/DedekindConjecture.lean:10–13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13), [15–24](../../statements_only/statements_only/DedekindConjecture.lean#L15-L24) | `Quotient` asks for entire $g$ with $g\zeta_k=\zeta_K$ on $\Re s>1$ for every extension. `Compositum` asks for entire $g$ with $g\zeta_K\zeta_M=\zeta_{K\vee M}\zeta_{K\wedge M}$ for number fields in the rational algebraic closure; `Statement` is **both**. $U$ is a particular quotient, not the conjunction. | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
| [statements_only/ExtendedRiemannHypothesis.lean:8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14) | Every number field has an entire extension of $(s-1)\zeta_F$ from $\Re s>1$, with **every** zero in $\Re s>0$ on $\Re s=1/2$. The pole removal and Euler-product exterior are classical; the finite-height verification concerns five specified fields including $\mathbb Q$, not all fields or all heights. | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |

## List B (Proved / Certified Load-Bearing Claims)

1. **Unconditional order theorem (§1).** Both orientations of Sol's triplet test and the base-zeta quotient test follow from entire Hecke functions and the two zetas. The exact quotient depth envelope is $\min(m,p,w+\lfloor p/2\rfloor)$. At a base zero $T\ne0$ plus $B'\ne0$ excludes either triplet pole without any positivity premise.
2. **Exact finite group results (§2).** The complete entire-Hecke columns, support intersections and sharp forced-column orders for the two groups are determined. The cubic line realizing the five lives over a quintic. With the **additional** copositivity premise the stated quadratic forcing bounds are sharp as order constraints; a multiple base zero defeats the simple-zero inference. This is not an arithmetic pole construction.
3. **Arithmetic obstruction (§3).** For the independently specified family of regular binary semidirect extensions the free-orbit Hecke factors are shared. With a multiplicity denominator the nonvanishing limsup can be arbitrarily small as the base varies. This does not settle a single fixed rational-base proportion.
4. **Certified arithmetic (§§4–6).** Four $A_5$ quintics, their local factors, the complete counts $117,91,76,138$, the five base zeros, 20 nonzero derivatives and 15 nonzero five-values are certified through height 35 as specified. This proves the stated 15 two-triplet exclusions and confines any quintic quotient poles to simple base points. At 41959 the five is proved nonzero in the edge strips, not evaluated at the critical-line base zeros.
5. **Unconditional edge theorem (§6.1).** For all four fields through height 35, the triplets have no poles within $3/1000$ of either edge inside the strip; within $1/1000$ all nontrivial factors are regular and nonzero. This uses multiplicity bounds for the degree-60 zeta and the exhaustive low-degree counts.

## List A (Technical Uncertainties, Open Global Obstructions & Gate C Verdict against `STRENGTH_LEDGER.md`)

1. **Unknown arithmetic coincidences.** It is open here whether each tiny quintic disk hides an exact shared zero. Proving the corresponding $B/Z$ regular requires exact divisibility, a separate pole-exclusion certificate, or another argument. At 41959 the five at the base zeros and the $H_i,P,J$ tests are unevaluated. A rigorous $T_{41959}$ disk excluding zero at even one base point would combine immediately with its certified derivative. Extending the present $N$ unchanged to $q_T=41959^2$ would not meet the tail bound.
2. **Open global mechanism.** No proof of self-square order positivity, no control of all multiple base zeros, no uniform separation or positive-density result for the fixed rational base and the five, and no all-height Hecke-jet bound are supplied. Density alone would still leave exceptional points. The order counterexamples exclude specific inference rules, not new arithmetic arguments. A pointwise separation proof using the fixed Euler data would escape the varying-base obstruction.
3. **Gate C.** Apply the [rules at lines 3–8](../../STRENGTH_LEDGER.md#L3-L8), [benchmarks at 16–21](../../STRENGTH_LEDGER.md#L16-L21), [OBL-Z2-HOLO at 33](../../STRENGTH_LEDGER.md#L33) and [compensation baseline at 80](../../STRENGTH_LEDGER.md#L80) at the stated pin. The exact order equivalences score **zero** as reformulations. Credit is for proved restricted implications, falsifiable finite checks and the independently defined obstruction classes.

| Anchor | Logical arrow and verdict |
|---|---|
| `ANCHOR-ARTIN` / `ARTIN-A5-PAIR` | $\mathrm{ZFC}\Rightarrow$ the monomial five, the 15 local pair exclusions and the edge theorem. Global passage of the two $H_i$ tests throughout the strip $\Rightarrow$ pair holomorphy (outside, use the Euler product, Brauer–Hecke nonvanishing on the 1-line and reflection). No reverse jet implication, no proof of that premise, no global 41959 pair or universal closure. |
| `ANCHOR-DED` / `DED-A5-RHO4` | $\mathrm{ZFC}\Rightarrow$ the exact raw-cone depth bound and finite-height divisor restriction. The second jet test throughout the strip $\Rightarrow$ the corresponding entire quintic quotient. No proof at all base zeros; the remaining join–meet cases and the universal conjunction stay open. |
| `ANCHOR-ERH` / `ERH-F12-SIZE` | $\mathrm{ZFC}\Rightarrow$ five bounded-height Dedekind-zeta cases. Universal ERH implies the location part, not by itself the counted simplicity certificate. No all-height zero-free half-plane for the oriented degree-twelve Hecke pair, signed prime-sum bound, or vertical-growth certificate for a cancellation argument. The contour estimates are for the seven stated grids, not a Wall 3A bound. |
| `ANCHOR-ABC`, `ANCHOR-AXD`, `ANCHOR-GEOM` | No implication obtained to their universal statements or concrete benchmarks. Neither local orders nor these zero counts bound heights, modular degrees or geometric interfaces. |

**Foundational leverage.** Linear induction on one finite group converts inertia determinants, two zeta quotients and Hecke zero multiplicities into the same small set of integer orders; this lets an independently certified derivative and a value rule out an Artin pole without assuming positivity of the unknown factor.
