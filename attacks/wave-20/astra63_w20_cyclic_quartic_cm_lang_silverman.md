# Cyclic quartic CM and the three Lang–Silverman bounds over every number field

**Result.** The polarized orbit controls the maximal field discriminant and the actual endomorphism order. A separate determinant argument on a good CM source gives both the point gap and an unaveraged sum over primes. Together they give a paper proof for simple cyclic quartic CM surfaces, their powers and products, including products with CM elliptic curves. **Gate C stays 0/6.** The new proof awaits independent audit.

## 1. LOAD-BEARING PROVED

### 1.1 Statement, scope and custody

**PROVED-FULL [theorem | unchecked | class].** Let $F$ be any number field, $D=[F:\mathbf Q]$, and let $A/F$ be an abelian variety of dimension $g\ge1$. Suppose each simple geometric isogeny factor of $A/F$ is a CM elliptic curve or a simple CM abelian surface with cyclic quartic CM field. Allow arbitrary multiplicities, geometric isogenies, fields of definition, orders and polarizations. For every archived `Embedding`, all three assertions of [the statement](../../statements_only/statements_only/LangSilvermanConjecture.lean#L348-L379) hold on these inputs with the common coefficient

$$
 U=(2D)^{1024g^4},\qquad V=U^{g^3},\qquad
 \boxed{B=V^{10000g}=(2D)^{10\,240\,000g^8}}.
$$

In particular one may use $(2D)^{2\,621\,440\,000}$ for a surface. The larger printed coefficient follows in §1.10. The exponent is a sufficient explicit bound. No exceptional discriminant, height cutoff, polarization-degree bound or pre-existing splitting field is required. The status axis `unchecked` means no independent review of this new argument yet. No Lean proof or use of the archived `sorry` is claimed.

**EXACT-COMPUTED [theorem | unchecked | instance].** I read *the archive* *(private archive)* without extraction to disk or modification. Its SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular members (314,896 payload bytes) matched the checkout and Git blobs at `545219c44d5edf9d4cab8e54a8479b97ed5acc92`. The 16,864-byte member `statements_only/LangSilvermanConjecture.lean` hashes to `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`. Links below use its byte-identical mirror. I checked the [active errata](ACTIVE_ERRATA.md), including the later BIG3-SALVAGE and Carbon Run 6 guards, and the [v2 schema](../../tools/LANE_COMPLETION_SCHEMA.md).

**Imported [theorem | independent_audit | class].** [R4 §1](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L7-L153) at `3b65a17` and [Carbon Run 5, T2-C01–03 and C09](carbon_w20_crossfamily_audit_e18da90_3b65a17_31842f1.md#L78-L86) at `0b4bcde` cover the elliptic coefficients $(2D)^{1400g^5},(2D)^{5600g^8}$ and the [cyclic quartic span](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L360-L370). Only the optional elliptic blocks use R4's imaginary quadratic class-number estimate. For the quartic factors the following argument starts afresh.

### 1.2 The real quadratic factor costs only an upper bound

**PROVED-FULL [theorem | unchecked | class].** Write $K/\mathbf Q$ cyclic quartic CM, $G=\langle\sigma\rangle$, $j=\sigma^2$, $K^+=K^{\langle j\rangle}$, $O=\mathcal O_K$. Choose an order-four primitive character $\chi$ cutting out $K$. It is odd. Put $f=f_\chi\ge5$, $f_+=f_{\chi^2}^{\rm prim}$, $w=|\mu(K)|$, $Q=[O^\times:\mu(K)O_{K^+}^\times]$. By the abelian conductor–discriminant formula the three nontrivial conductors are $f,f_+,f$, with $f_+\mid f$. Hence

$$
 \Delta=|\Delta_K|=f_+f^2,\qquad |\Delta_{K^+}|=f_+.
$$

With doubled logarithms at complex places, a fundamental real unit contributes twice its old regulator in $K$, on an index-$Q$ subgroup modulo torsion. Thus $R_K/R_+=2/Q$. The two analytic residues are $4\pi^2 h_K R_K/(w\sqrt\Delta)$ and $2h_+R_+/\sqrt{f_+}$, respectively. Dividing, using the **primitive** $L$-factors in the zeta functions, gives

$$
 |L(1,\chi)|^2=\frac{4\pi^2}{Qw f}\frac{h_K}{h_+},
 \qquad h^-:=\frac{h_K}{h_+}=\frac{Qw}{4\pi^2}f|L(1,\chi)|^2.
$$

Here $\sqrt{\Delta/f_+}=f$. No assumption on capitulation or on $Q$ enters. These uses of the conductor–discriminant formula and the analytic class number formula are the standard abelian and Dedekind versions, respectively.

For positivity take $\psi(n)=\chi(n)^2$ **as a character modulo $f$**, retaining its missing Euler factors. At each unramified prime power the logarithmic coefficient in $\zeta^3|L_\chi|^4|L_\psi|$ is $3+4\cos\theta+\cos2\theta=2(1+\cos\theta)^2$ apart from a positive weight. At the other primes the coefficient is 3. For real $s>1$ this product is at least one.

Put $l=\log f$, $M=l+3/2$, $J=l(l+1/2)$. Either character has zero complete sums and a prefix of length $r$ in a period has modulus at most $\min(r,f-r)$. For $s\ge1$ the first $f$ terms of $L_\psi(s)$ cost at most $1+l$, and the tail at most $1/2$ by partial summation from a complete period. For $L'_\chi(s)$ the corresponding bounds are $l^2$ (omit 1) and $l/2$, since $\log x/x^s$ decreases for $x\ge f$. The bounds also justify the endpoint by uniform tail convergence. With $\zeta(1+\delta)\le1+1/\delta$ this gives every $\delta>0$ the bound

$$
 |L(1,\chi)|\ \ge\ M^{-1/4}\left(\frac{\delta}{1+\delta}\right)^{3/4}-J\delta.
$$

The sharp maximum of **this expression** is $J\delta_*(1+4\delta_*)/3$ where $\delta_*(1+\delta_*)^7=81/(256MJ^4)$, by differentiation and strict monotonicity. For a simpler closed form take $\delta=81/(256MJ^4)<1/1000$ (already $l>8/5$). The tangent bound $(1+\delta)^{-3/4}\ge1-3\delta/4$ gives $J\delta(1/3-\delta)>1/(10MJ^3)$. Consequently

$$
 |L(1,\chi)|>\frac1{10MJ^3},\qquad
 h^->\frac{f}{2000 M^2J^6}>2^{-80} f^{3/4}.
$$

Indeed $Qw\ge2$, $\pi^2<10$, $M\le2l$, $J\le(4/3)l^2$, $l^{14}f^{-1/4}\le(56/e)^{14}<21^{14}$ and $8000(4/3)^6\,21^{14}<2^{80}$. No lower bound for a real quadratic $L$-value enters.

### 1.3 From the ambiguous classes to a polarized stabilizer

**PROVED-FULL [theorem | unchecked | class].** In multiplicative ideal notation put $\rho(s)=s\sigma(s)$ and write $R=1+\sigma$ for its class-group map. A CM type is an adjacent pair and the reflex field is $K$. Changing the pair or inverting the generator precomposes the norm by a field automorphism. Relabel the idele inputs accordingly, leaving the target lattice in place. On the ordinary class group $(1-\sigma)R=1-j$, so $|\operatorname{im}(1-j)|$ divides $|\operatorname{im}R|$. Chevalley's cyclic ambiguous class number formula for ordinary classes gives

$$
 |\mathrm{Cl}(K)^j|=\frac{h_+2^{t-1}}{e_U},\qquad
 |\operatorname{im}(1-j)|=\frac{h^- e_U}{2^{t-1}},\qquad
 e_U=[O_{K^+}^\times:O_{K^+}^\times\cap N_{K/K^+}K^\times].
$$

Here $t$ counts **places of $K^+$**, including the two real places. The numerator in the first formula uses $\prod_v e_v/[K:K^+]$ with the two infinite factors 2. The norm test is on elements of $K^\times$. In particular $e_U\ge1$ and $t\le2+2\omega(f)$. For any $\epsilon>0$ use $2^{\omega(f)}\le f^\epsilon\prod_{p<2^{1/\epsilon}}2p^{-\epsilon}$. More specifically $4^{\omega(f)}\le2^{25} f^{1/4}$ because $4^{4\pi(255)}\le2^{100}\prod_{p<256}p$ (54 primes, integer check). Thus

$$
 |\operatorname{im}R|\ \ge\ |\operatorname{im}(1-j)|\ >\ 2^{-106}\sqrt f. \tag{1}
$$

Now let $(Y,\lambda)$ be a geometrically simple surface of this type with **any** polarization. Identify rational homology with $K$ and the period lattice with a full $\mathbf Z$-lattice $I$ in $K$. Its multiplier order is $\mathcal O=(I:I)$, without invertibility or local freeness assumed. The Rosati involution on the CM field is conjugation. Write $d_K$ for the size of the orbit of the geometric polarized isomorphism class under $G_K=\operatorname{Gal}(\overline{\mathbf Q}/K)$, $d_{\mathbf Q}$ for the absolute orbit size. These are degrees of fields of moduli relative to the indicated bases. If the pair is defined over $F$, then $d_K\le d_{\mathbf Q}\le D$. No field-of-moduli descent is needed for this inequality.

Use [Milne, *Complex Multiplication*, v0.10, Thm 9.10, Remark 9.11(c), Lemma 9.5](https://www.jmilne.org/math/CourseNotes/CM.pdf) with inverse Artin. For a finite idele $s$ and a lift $\gamma$ of its Artin class there is a $K$-linear quasi-isogeny $\alpha:Y\to{}^\gamma Y$ with
$$
 \gamma x=\alpha(\rho(s)x)\quad (x\in V_fY),\qquad
 \alpha^*({}^\gamma\lambda)=c\lambda,\qquad
 c=\chi_{\rm cyc}(\gamma)/N_{K/\mathbf Q}(s)\in\mathbf Q_{>0}.
 \tag{2}
$$
The second equality follows by applying the alternating form to the first and using $\rho(s)\overline{\rho(s)}=N(s)$. Equality of all integral Tate lattices under a quasi-isogeny makes it an isomorphism, by clearing denominators and factoring through multiplication on their torsion kernels. In particular lifts differing trivially on $K^{\rm ab}$ give the same polarized class (use $s=1$ for the difference). Every unmarked isomorphism back to $Y$ is $K$-linear with the transported actions. Indeed it induces an automorphism of $K$ preserving the tangent type, whose stabilizer in $C_4$ is trivial.

Let $S$ be the inverse image of this polarized stabilizer in the finite ideles, of index $d_K$. If $s\in S$, composing $\alpha$ with an isomorphism back gives $a\in K^\times$ with
$$
 a\rho(s)\widehat I=\widehat I,\qquad a\bar a=c.
$$
Conversely these conditions suffice by (2), using $a\alpha^{-1}$. Saturating the lattice by $\widehat O$ makes it an invertible fractional ideal locally. Cancellation shows the ordinary ideal of $\rho(s)$ principal. Therefore $S$ projects into $\ker R$ on classes. This is the step that works for non-invertible $I$.

For $u\in S\cap\widehat O^\times$, saturation gives $a\in O^\times$ and $c=1$ by positivity and finite valuations. Hence $a\in\mu(K)$ by Kronecker. Put
$$
 T_I=\{u\in\widehat O^\times:\rho(u)\in\widehat{\mathcal O}^{\,\times}\},
 \qquad H_I=[\widehat O^\times:T_I].
$$
This is open, and is contained in $S$. The quotient by $T_I$ of the units in $S\cap\widehat O^\times$ injects via $\rho$ into the image of $\mu(K)$ modulo $\widehat{\mathcal O}^{\,\times}$, of order dividing $w/2$ since $\pm1$ always stabilize. Factoring the index first by $S\widehat O^\times$, then by its unit quotient, proves
$$
 d_K\ \ge\ |\operatorname{im}R|\,[\widehat O^\times:S\cap\widehat O^\times]
 \ \ge\ |\operatorname{im}R|\,H_I/(w/2),\qquad
 |\operatorname{im}R|\mid d_K. \tag{3}
$$
In fact $|\operatorname{im}R|H_I$ divides $(w/2)d_K$. This bounds the actual polarized orbit including its unit stabilizer. It uses neither class-group exponents nor a principal polarization.

### 1.4 Explicit order and reciprocity bounds

**PROVED-FULL [theorem | unchecked | class].** Since $\varphi(w)\le4$ we have $w\le12$. For a pair defined over $F$, (1)–(3) and R4 §8 applied to $T_I$ give

$$
 f\le2^{212}D^2,\quad \Delta\le2^{636}D^6,\quad H_I\le6D,\qquad
 c_I\widehat O\subseteq\widehat{\mathcal O},\qquad
 c_I\le14400\Delta^3 H_I^8\le 2^{1952}D^{26}.
$$

Thus $[O:\mathcal O]\le c_I^3$ since $1$ is primitive, and the conductor ideal $\mathfrak f_{\mathcal O}$ contains $c_IO$, so $N\mathfrak f_{\mathcal O}\le c_I^4$. The same bounds with $d_K$ replacing $D$ use only the polarized moduli orbit. The number $f$ above is the **character** conductor.

One can also ask for norm scalars acting exactly on the Tate module over $FK$. The geometric endomorphisms are defined there by the same type-stabilizer argument. In pairs $(u,\gamma)$ of units and lifts in $G_{FK}$, the ratio of the actual action to $\rho(u)$ is a homomorphism to $\mu(K)$ by (2) with the chosen $F$-model. Its kernel projects to a subgroup of index at most $w[FK:K]\le12D$ in the units, by class field theory and the subgroup index bound for a projection. This is an input index. The norm image itself lies in the proper similitude torus.

For use below recall why the imported multiplier is integral. For $T$ of index $H$, local projection indices $h_\ell$ have product dividing $H$. The closed additive span of $\rho(T)$ is a ring and splits by the idempotents of $\widehat{\mathbf Z}$. Locally $t=2\ell^{1+v_\ell(h_\ell)}$ gives $1\pm tx$ in the projection by the log on $1+2\ell O_\ell$. Subtraction gives $2t(1+\sigma)x$. Products of adjacent edges after splitting span a module containing $\Delta O_\ell$ before the factor $4t^2$, by the integral embedding matrix adjugate and faithfully flat descent. Away from $\Delta$ and $\ell\le2h_\ell+4$, a nonzero linear functional on the four distinct neighboring monomials cannot vanish on more than $2\ell^3$ inputs. The unit projection modulo $\ell$ has more than this many, so Nakayama applies. The product $P$ of exceptional primes is at most $30\Delta H^3$, since extra primes above 5 satisfy $\ell\le h_\ell^3$. Thus $16\Delta H^2P^2\le14400\Delta^3H^8$ works. For a quadratic CM block the reflex norm is the identity up to conjugation. Subtraction gives $2tO_\ell$ directly and the same good-prime count uses degree one in two variables. The same loose multiplier works.

### 1.5 A source with bounded degree, ramification and height

**PROVED-FULL [theorem | unchecked | class].** Separate the distinct simple isogeny classes into $k\le g$ blocks indexed by $i$. Write $a_i=1,2$ for their dimensions, $m_i$ for multiplicities, $K_i$ for their geometric CM fields, $\sum a_i m_i=g$. Each field determines a single geometric isogeny class here. Indeed the two elliptic types are conjugate, and the four adjacent pairs in a cyclic quartic field form a single automorphism orbit. After identifying the types, any two full period lattices are commensurable. Distinct blocks have zero geometric Hom.

First define all geometric endomorphisms of $A$ over a field of degree $d_0\le D3^{4g^4}$. Their lattice has rank $\sum 2a_i m_i^2\le2g^2$. The Galois image is finite and injects after reduction modulo 3, since $1+3M_n(\mathbf Z_3)$ is torsion-free by logarithm. Clear a primitive diagonal idempotent in each block and take its image. This gives a simple factor over that field with the polarization restricted from the given ample class. No bound on the degree of this first map is used. Now $2^{212}d_0^2\le U$, so $f_i\le U$, $\Delta_i\le U^3$ on the quartic blocks. For elliptic blocks the ring-class theorem gives $h_{K_i}\le d_0$, and [R4 §1.2](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53) gives $|\Delta_i|^{1/4}\le8000d_0$, hence $\Delta_i\le U$. This is the only use of that separate real-character argument.

For each block choose the complex torus $X_i$ of period lattice $O_i=\mathcal O_{K_i}$. It is isogenous to the simple factor and defined geometrically over $\overline{\mathbf Q}$ by the lattice isogeny and algebraicity of torsion. We construct a small polarization. Suppress $i$ and put $a=a_i$. In ordinary $\mathbf C^a$ the lattice has covolume $2^{-a}\sqrt\Delta$ and minimum at least 1 by the integral norm. Minkowski II using the unit ball (volume at least 1 for $2a\le4$) gives $2a$ independent vectors of length $\le4\sqrt\Delta$. Choose one $b$ outside $K^+$, put $\xi=b-\bar b$ and choose the CM type making $\Im\phi(\xi)>0$ at its embeddings. This choice stays in the selected block. The integral trace Riemann form $\operatorname{Tr}(\xi x\bar y)$ gives a polarization $\lambda_i$ by [Milne §2, (24)](https://www.jmilne.org/math/CourseNotes/CM.pdf). We use the symmetric rigidified line bundle $L_i$ for **twice** this polarization, supplied by pulling back the Poincaré bundle on the graph of $\lambda_i$ with the ample sign. Write $\theta_i=2\xi_i$. The determinant of the alternating trace matrix is $\Delta_i|N\theta_i|$, giving
$$
 |N\xi_i|\le |N\theta_i|\le16^4\Delta_i^2\le U^7,\qquad
 r_i=\chi(L_i)=\sqrt{\Delta_i|N\theta_i|}\le U^6. \tag{4}
$$
This construction requires no generator of the different or prescribed unit signs.

Use the ray field $E_i=K_i(15O_i)$ of modulus $15O_i$. Any element of $G_{E_i}$ restricts on $K_i^{\rm ab}$ to the Artin symbol of a unit $u\equiv1\bmod15$ by the ray quotient. In (2), $c=1$ and $\rho_i(u)$ preserves the full lattice and is trivial mod 15. Thus $\alpha$ is an isomorphism preserving the polarization, CM action and a chosen ordered full 15-level basis under transport. These data have trivial automorphism group by finite polarized automorphisms and the level-3 test. The unique isomorphisms satisfy the cocycle and descend the data by Galois descent (all data over a finite extension, with the ample Poincaré construction for effectiveness). In particular $L_i$, all endomorphisms and all 15-torsion are defined over $E_i$. The source has everywhere good reduction there. Indeed CM gives potentially good reduction, also seen from semistable reduction since a nonzero torus would give a faithful action of the degree-$2a$ field on a rational character space of dimension $\le a$. Finite inertia acts trivially on $T_3$ away from 3 and on $T_5$ above 3 by the same torsion-free congruence test. Apply Néron–Ogg–Shafarevich.

Minkowski's ideal bound here is $\le\sqrt\Delta$. Counting ideals with $\zeta_{K_i}(2)\le\zeta(2)^4<8$ gives $h_{K_i}\le8\Delta_i$. Hence
$$
 [E_i:\mathbf Q]\le4\cdot15^4 h_{K_i}\le U^5.
$$
The source field ramifies only over $15\Delta_i$. Put $E=F\prod_i E_i$ (compositum), $X=\prod_i X_i^{m_i}$ and let $L/E$ be the Galois field of definition of the entire lattice $\operatorname{Hom}(X,A)$, of rank $\le2g^2$. It defines reverse maps too by quasi-inversion. Then
$$
 d=[L:\mathbf Q]\le D U^{5k}3^{4g^4}\le U^{6g}\le V^6.
 \tag{5}
$$
The preliminary endomorphism field has been discarded.

For heights write $h_{\rm D}$ for the Deligne normalization with squared top norm scaled by $(2\pi)^{-a}$, and $h_N$ for the original Néron height with product-area norm $2^{-a}$ as in the archive. Over the good field $h_N=h_{\rm D}-(a/2)\log\pi$. By [Habegger–Pazuki, §4.1, Thm 4.2 and Prop 4.3(iii)](https://arxiv.org/abs/1506.02485), the abelian case of Colmez with the dyadic correction gives on a maximal cyclic quartic block
$$
 h_{\rm D}(X_i)=\Re\frac{L'}{L}(1,\chi_i)+\tfrac12\log f_i-\log(2\pi)-\gamma_{\rm Euler}.
$$
Indeed the zeta quotient there is $L(\chi_i)L(\bar\chi_i)$. Section 1.2 bounds the absolute first term by $10MJ^4$. On a maximal elliptic block [R4 §1.3](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L55-L65) bounds the original height of this geometric source on a Weierstrass model by $(2D)^{80g^4}$, and its stable height is no larger. In both cases
$$
 h_N(X_i/E_i)\le h_{\rm D}(X_i)\le V^{12}. \tag{6}
$$

### 1.6 Simultaneous scalar control, including mixed kernels

**PROVED-FULL [theorem | unchecked | class].** For $\gamma\in G_L$ let $\lambda_i(\gamma)$ in this paragraph denote its common Tate scalar on each copy of $X_i$. It belongs to $\widehat O_i^\times$ by CM and full integral multiplication. Let $\mathcal R$ be the closed $\widehat{\mathbf Z}$-span of these tuples. It is a ring. If $L'\supset L$ has absolute degree at most $d^2$, take the subgroup of units of $K_i$ congruent to 1 mod 15 whose Artin symbols lift to $G_{L'}$. Its index is at most
$$
 H\le15^4[L':K_i]\le U^{13g}.
$$
For each lift the scalar equals $\rho_i(u)$ **exactly**, by (2) and triviality of an automorphism preserving polarization and level. Thus the projected span over $L'$ contains $c_{i,L'}\widehat O_i$ with $c_{i,L'}\le14400\Delta_i^3 H^8\le U^{114g}$.

Fix an ordered pair $i\ne j$. There exists $\tau$ acting by complex conjugation on $K_i$ and trivially on $K_j$. The intersection of two distinct cyclic quartics is at most their real quadratic subfield, and an imaginary quadratic cannot lie in a cyclic quartic. Take $L'=L\tau L$. For $\gamma\in G_{L'}$ both $\gamma$ and $\tau^{-1}\gamma\tau$ fix $L$. At $j$ their restrictions to $K_j^{\rm ab}$ agree since $\tau\in G_{K_j}$. Their scalar actions agree too, by (2) for the quotient with idele 1 and level rigidity. At $i$ take $\gamma$ lifting $u$ as above. By functoriality of Artin, $\tau^{-1}\gamma\tau$ lifts $\bar u$, also 1 mod 15. Its scalar is $\overline{\rho_i(u)}$. Subtract the tuples. Their closed linear combinations therefore contain a tuple vanishing at $j$ with value $c_{i,L'}\xi_i$ at $i$ (apply $1-j_i$ to $c_{i,L'}b_i$, with $j_i$ conjugation).

Multiply over $j\ne i$, then use the projection over $L$ to supply arbitrary multiples of $(N\xi_i/\xi_i)^{k-1}$, an algebraic integer. This gives individually supported ideals
$$
 e_i\, c_{i,L}\left(\prod_{j\ne i}c_{i,L\tau_{ij}L}\right)|N\xi_i|^{k-1}\widehat O_i\subset\mathcal R .
$$
Here $N\xi_i/\xi_i$ is integral because it is the product of the other conjugates. Each integer coefficient is at most $U^{121g^2}$. Their product $c_0\le U^{121g^3}$ gives $c_0\prod\widehat O_i\subset\mathcal R$. Only the auxiliary scalar calculation used $L'$.

Take **any** $L$-isogeny $X\to A$ and let $T$ be its kernel. The ring $\mathcal R$ preserves $T$ by reduction modulo its exponent. Put $O=\prod O_i$. The core $T_0=\{x\in T:Ox\subseteq T\}$ is defined over $L$, and $c_0T\subset T_0$. This also puts $c_0 O$ in the central endomorphism order on $A$ via descent through $T$. The map $X/T_0\to A$ has a reverse map with both composites $[c_0]$. The core quotient has an $O$-stable overlattice of the product periods. Split by idempotents and use Steinitz on each block to write it up to isomorphism as $O_i^{m_i-1}\oplus I_i$, with $I_i$ integral in the indicated class of norm $b'_i\le\sqrt{\Delta_i}$. Then $b'_i O_i\subset I_i\subset O_i$. Inclusion and multiplication give maps with common composite $[\prod b'_i]$ after scaling blockwise. These analytic homomorphisms are algebraic by the algebraicity of homomorphisms of complex abelian varieties, are geometric by invariance of Hom under algebraically closed field extension, and descend to $L$. Indeed precompose a map back to $X$ with the core quotient map to obtain an endomorphism of $X$ defined over $L$, then use surjectivity and quasi-inversion in the other direction. We have proved
$$
 \phi:X\to A,\qquad f_A:A\to X,\qquad
 \phi f_A=f_A\phi=[C],\qquad C=c_0\prod b'_i\le V^{124}. \tag{7}
$$
Both degrees are at most $C^{2g}$. The argument includes $k=1$, trivial kernels and primes of bad order or wild ramification. No PID assumption is present.

### 1.7 Evaluation determinants on one simple factor

**PROVED-FULL [theorem | unchecked | class].** On $Y=X_i$ write $\mathcal L=L_i$, $a=a_i$, $\rho_0=r_i$, $h=\hat h_{\mathcal L}$. Over the field $L$ of (5) we claim
$$
 \#Y(L)_{\rm tors}\le V^{9200},\quad h(P)\ge V^{-4610}\ \text{off torsion},\quad
 \sum_{w:\,\widetilde R_w=0}\log Nw\le d\,V^{86}
 \big(V^{940}h(R)+V^{13}+50\log V\big) \tag{8}
$$
for every nontorsion $R\in Y(L)$. Here the last test is reduction on the good model, at **all** finite places. The next argument replaces the elliptic discrepancy and coordinate estimates simultaneously.

**The determinant and its metrics.** Take $n=V^{40}$, $\mathcal M=\mathcal L^n$, $r=h^0(Y,\mathcal M)=\rho_0 n^a$ by Riemann–Roch, so $n\le r\le V^{86}$. Use the abelian scheme over $\mathcal O_L$, the rigidified cubist extension from the Poincaré construction, and the cubist metric. These data are a Moret–Bailly model for any finite list of $L$-points. Sections extend by properness, and the kernel of the polarization for $\mathcal M^2$ is finite flat on the abelian scheme. The polarization extends by the generic polarization criterion for abelian schemes (Milne, Prop 6.7). The line has invariant curvature and unit rigidification. Thus [Pazuki, *Theta height and Faltings height*, Def 2.1, §3.1 and Thm 3.4(ii),(v)](https://arxiv.org/abs/0907.1458) applies without a field enlargement. For the section bundle $\mathcal E=\pi_*\mathcal M$ with probability-Haar $L^2$ metrics,
$$
 \mu=\frac{\widehat{\deg}\mathcal E}{dr}
    =-\tfrac12 h_{\rm D}(Y)+\tfrac14\log\big(r/(2\pi)^a\big)\ge -V^{13},
 \qquad \widehat{\deg}(P^*\mathcal M)/d=n h(P).
$$
In particular the height term in the slope has **no factor $n$**. If evaluation at $r$ points $P_i$ is generically invertible, take its determinant into $\bigotimes_i P_i^*\mathcal M$. Write $l_w$ for its nonnegative integral local length and $D_s$ for its norm at embedding $s$. The degree of this determinant section gives exactly
$$
 \frac1d\sum_w l_w\log Nw
   =n\sum_i h(P_i)-r\mu+\frac1d\sum_s\log D_s. \tag{9}
$$
There is no assumption that the global module of sections is free.

**Uniform geometry at infinity.** At any embedding use the flat metric of $c_1(\mathcal L)$ on the covering space. The Euclidean covolume is $\rho_0$ since the volume form is $c_1^a/a!$. The period lattice is a fractional $O_i$-ideal $J_0$ with form $\operatorname{Tr}(\theta x\bar y)$ for some imaginary $\theta$ positive on the type. For every nonzero $x\in J_0$, integrality tested against $O_i x$ gives $\theta x\bar x\in\mathfrak D_i^{-1}$, the codifferent. Thus $|N(\theta x\bar x)|\ge1/\Delta_i$, and the squared metric length is
$$
 2\sum_{\varphi\in\Phi}|\varphi(\theta x\bar x)|
 \ \ge\ 2a\Delta_i^{-1/(2a)} .
$$
This controls even highly unbalanced real embeddings. A ball of radius $R_0=V^{-2}$ injects at every center. In unitary Euclidean coordinates an analytic frame on that ball has norm $\exp(-\pi n\|z\|^2/2)$ for $\mathcal M$, by translation-invariant curvature (remove the pluriharmonic term). The mean-value inequality on radius $R_0/\sqrt n$ then bounds every $L^2$-unit section pointwise by
$$
 e^{\pi/2}\sqrt{\rho_0}\,V^{2a}n^{a/2}\ \le\ V^{50}.
$$
Here the unit ball volume is at least one. Hadamard gives $D_s\le V^{50r}$ using evaluation rows.

**Enough distinct multiples.** Set $M_0=V^{450}$. If $P$ has order greater than $M_0$ or infinite order, the first $M_0$ positive multiples impose full rank on $H^0(\mathcal M)$. For $a=1$ use degree $r$. For $a=2$, a nonzero section vanishing on those points would cut a divisor $Z$ with $b=Z^2=2r\le V^{87}$. Every curve component $C'$ is ample on the simple surface. For example translates give nefness, and the connected stabilizer of an effective divisor is the connected polarization kernel, trivial by simplicity for a nonempty proper divisor. Thus $Z$ has at most $b$ components by intersecting with $Z$, and each $(C')^2\le b$. Its translation stabilizer has size at most $((C')^2/2)^2\le b^2$ by the polarization degree. For each ordered component pair the translations identifying them form at most one coset of this stabilizer. Among $P,\ldots,(b^4+1)P$ choose $uP$ avoiding all these translations. Then $Z$ and $Z+uP$ have no common component but contain at least $M_0-u>b$ common distinct points, contradicting the intersection number. Select $r$ independent evaluation rows.

For nontorsion $R$ make this selection from its first $M_0$ multiples. If $R$ reduces to zero, the whole selected matrix has rank at most one in that residue field as a map into the evaluation lines. Then $l_w\ge1$. Equation (9) gives the last bound of (8), since $nM_0^2=V^{940}$. This argument needs no affine coordinates or discriminant of a defining equation.

**Close multiples force the gap.** Fix one complex embedding. There is $1\le q\le V^{1850}$ with $qP$ within $V^{-6}/M_0$ of zero. Otherwise the balls of half that radius around $0,P,\ldots,V^{1850}P$ would be disjoint in volume $\rho_0\le V^6$, whereas the packing bound is at most $V^6(2V^6 M_0)^{2a}<V^{1850}$. Suppose $P$ has infinite order or order $>V^{2300}$. Then $qP$ has order $>M_0$ in the same convention. Select $r$ evaluation points from $qP,\ldots,M_0 qP$, all within $V^{-6}$ of zero.

At the chosen embedding choose an orthonormal basis adapted to vanishing to order $s_0=\lfloor n/4\rfloor$ at zero. At most $\binom{s_0+a-1}{a}\le r/2$ conditions are imposed. For every basis vector in the vanishing subspace apply the one-variable Schwarz lemma on radial lines in the frame of radius $R_0$. Its norm at each selected point is bounded by
$$
 V^{50}\exp(\pi n V^{-4}/2)(V^{-4})^{s_0}
 \le V^{50}e^{-n}
$$
using $s_0\ge n/5$ and $V\ge2^{1024}$. Hadamard now applied to the **section** rows bounds $\log D_s$ by $50r\log V+(r/2)\log r-rn/2\le50r\log V-rn/3$. The other embeddings still cost $50r\log V$ each. By (9)
$$
 0\le n(q M_0)^2h(P)+V^{13}+50\log V-\frac{n}{3d}.
$$
Since $V^{13}+50\log V<n/(6d)$, we obtain $h(P)\ge1/(6d V^{4600})\ge V^{-4610}$. This excludes torsion of order $>V^{2300}$. A finite abelian group has an element of its exponent, and $Y[N]$ has size $N^{2a}$. The first two bounds of (8) follow.

### 1.8 The archived embedding and arbitrary polarization

**PROVED-FULL [theorem | unchecked | class].** [Lines 105–165 and 294–334](../../statements_only/statements_only/LangSilvermanConjecture.lean#L294-L334) use a proper geometrically integral group over a number field, hence a smooth connected abelian variety by characteristic zero. Its dimension and rational points have the usual meanings. The field-valued transition relations hold at generic points of overlaps, so by integrality the charts glue to a morphism to projective space. The basic-open condition identifies each chart with the inverse image of the corresponding coordinate chart. Injection on geometric fibres and properness give finiteness. Pulling back $O(1)$ gives an ample line bundle. The actual chart vectors represent the same projective point and excluded charts give zero vectors, which cannot increase the nonnegative log height. The printed division by $D$ gives absolute height. Symmetrization and the canonical height limit kill the linear and bounded terms on multiples, so `c.canon` is the quadratic height $h_A$ of the ample numerical class. The symmetric rational class means half the sum with its inverse-image by $[-1]$, with the original polarization homomorphism.

Pull back by $\phi$ in (7). Relative to the chosen $L_i$, this class is block diagonal with positive Hermitian matrices $P_i\in M_{m_i}(K_i)$ at every embedding of the real subfield. This follows from the trace Riemann form on the product, or the Rosati description of numerical classes. Testing each entry on two integral coordinate vectors with arbitrary $O_i$ scalars gives $\theta_i(P_i)_{jk}\in\mathfrak D_i^{-1}$. For a row $b\in O_i^{m_i}$ define
$$
 p(b)^2=\sum_{\varphi\in\Phi_i}\varphi(bP_i^{-1}b^*).
$$
It dominates each individual summand. By Hermitian Cauchy–Schwarz $p(b)^2P_i-b^*b$ is semipositive at every place. Approximating from the ample cone and using linearity in numerical classes gives
$$
 \hat h_{L_i}(b\,\operatorname{pr}_i f_A P)\le p(b)^2 C^2 h_A(P). \tag{10}
$$
This also follows by applying the inequality to $\phi^*h_A$ on $X$ and using $\phi f_A=[C]$. No smallness assumption on the given polarization enters.

For the pairing $\sum_\varphi\Re\varphi(bz^*)$, the dual lattice is $(2\mathfrak D_i^{-1})^{m_i}$ and the dual squared norm is $\sum_\varphi\varphi(zP_i z^*)$. If $z\ne0$ in the dual, $y=zP_i z^*$ is totally positive and $\Delta_i^3\theta_i y\in O_i$, since $\Delta_i\mathfrak D_i^{-1}\subseteq O_i$. Hence $|N y|\ge V^{-20}$ by (4) and $\Delta_i\le V^3$ (loss at most $12+7$ powers). The dual squared norm is at least $V^{-20}$ by AM–GM. In real dimension $l=2a_i m_i$ opposite successive minima have product at least one by dimension and integral pairing. Their total product is at most $l^l$ by Minkowski II on reciprocal ellipsoids and the cube inscribed in the unit ball. Thus $l$ independent rows exist with $p(b)^2\le l^{2l} V^{20}\le V^{21}$. They span over $K_i$, so the joint kernel of all these rows across blocks is finite.

Together (7), (8) and (10) yield
$$
 \hat h_{L_i}(b\,\operatorname{pr}_i f_A P)\le V^{269}h_A(P),\qquad
 h_A(P)\ge V^{-4900}\ \text{off torsion},\qquad
 \#A(F)_{\rm tors}\le V^{9448g}. \tag{11}
$$
For the gap, $4610+269=4879$. For torsion, count the kernel of $f_A$ by $C^{2g}$ and all target torsion by $V^{9200\sum m_i}$.

### 1.9 Generation, the bad sum and wild descent

**PROVED-FULL [theorem | unchecked | class].** Let $S\subset A(F)$ satisfy [`Generates`, lines 319–323](../../statements_only/statements_only/LangSilvermanConjecture.lean#L319-L323), with $h_A(P)\le t$ throughout. Its endomorphism module uses $F$-endomorphisms. If $S$ consisted of torsion, this module and the rational inverse image under the nonzero witness integer would be finite by Mordell–Weil. Hence $t\ge V^{-4900}$.

Write $G=\operatorname{Gal}(L/E)$. For $\gamma\ne1$ in $G$, $u_\gamma=\gamma f_A-f_A$ is nonzero. Fixing one isogeny would fix the whole rational Hom space by composition with the endomorphisms of $X$, and hence fix $L$. For $e\in\operatorname{End}_F A$, $f_A e f_A^{-1}$ is fixed by $G$ as a rational endomorphism of $X$, so
$$
 u_\gamma e=(f_A e f_A^{-1})u_\gamma .
$$
If $u_\gamma S$ were torsion, clearing denominators would give torsion on the whole module. Its image lies in $X(L)$, whose torsion has finite exponent. Multiplying also by the witness integer would annihilate the image of a dense set, impossible. Density of $F$-points persists under finite extension by expanding coefficients in a field basis. Thus some $P_\gamma\in S$ and one short row give $Q=b\,\operatorname{pr}_i f_A P_\gamma$ with $R_\gamma=\gamma Q-Q$ nontorsion. All rows and $L_i$ are defined over $E$, so $h_i(R_\gamma)\le4V^{269}t$ by the parallelogram law.

Let $W$ sum $\log Nv$ over **places of $F$** dividing $15\prod\Delta_i$ or ramifying in $L/F$. The first set costs at most $D\log(15\prod\Delta_i)$. Elsewhere $E/F$ is unramified. At a ramified continuation choose a nonidentity inertia element in $L/E$ at that place. The same $R_\gamma$ reduces to zero at every prime of $L$ with this inertia element since $X_i/E$ has good reduction. A single upstairs norm dominates its downstairs norm. Thus, by (8),
$$
 W\le D\log(15\textstyle\prod\Delta_i)
   + |G|d V^{86}\big(4V^{1209}t+V^{13}+50\log V\big)
 \le V^{1320}(1+t). \tag{12}
$$
Indeed $|G|,d\le V^6$. Outside this set the rational Tate module is unramified by (7) and good reduction of $X$. This argument works for nonnormal $L/F$ by choosing one local tower, since $L/E$ is Galois. It never divides the required bad sum by $D$.

For the original height use [R3 §7.4](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L460-L470). Explicitly for a local tower of valuation rings $R\subset R'$ the Néron Lie lattices satisfy
$$
 R'\Lambda\subseteq\Lambda'\subseteq\mathfrak D_{R'/R}^{-1}R'\Lambda .
$$
The first inclusion is base change. Differentiate the generic trace extended by the Néron property on the smooth restriction of scalars of an affine identity neighborhood. Testing $\operatorname{Tr}(a x)$ for every $a\in R'$ gives the second inclusion. The different exponent is at most $e-1+e v_R(e)$ by removing the unramified part and differentiating an Eisenstein polynomial (terms of distinct orders modulo $e$). With $m=[L:F]$ the determinant cost after dividing by $d$ is at most $g(W/D+\log(m!))$, since $e\le m$ and $e\mid m!$. This includes wild primes. Pullback of differential lattices under $\phi$ is integral and its complex norm scales by $\sqrt{\deg\phi}$. Consequently
$$
 h_N(A/F)\le h_N(A/L)+g(W/D+\log(m!))
 \le g V^{12}+g\log C+g(W/D+\log(m!)).
$$
Here $h_N(A/L)$ denotes the base-changed variety's original height. It is stable there by good reduction. Since $\log(m!)\le d\log d$, we obtain
$$
 M_A:=\max\left(1,h_N(A/F),\sum_{v\ {\rm bad}}\log Nv\right)
 \le V^{1400}(1+t)\le V^{6301}t. \tag{13}
$$

### 1.10 All literal quantifiers

**PROVED-FULL [theorem | unchecked | class].** Here is the remaining interface check, using [R3 §§3.1–3.3 at `cafe139`](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L171-L220) only in the potentially good case.

* [Lines 17–35, 64–66](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L66). The affine top-form chart is birational to $A$. Away from lower-dimensional sets its coordinates give an étale covering of an open in affine space. Summation over sheets and change of variables yield the product-area squared norm. Infinite exceptional fibres over null sets have no mass. A divisorial pole would give divergent transverse integral. Every `Regular` chart therefore represents a nonzero regular, hence invariant, top form. Such charts exist by adjoining its coefficient in separating coordinates to field generators.
* [Lines 39–91, 183–188](../../statements_only/statements_only/LangSilvermanConjecture.lean#L39-L91). The order ratio in `normalizedLogAbs` is $1/e(w'/w)$. The tensor-injection and generation tests give the constant compositum by geometric integrality. Over good reduction write the form as $a\eta$ with $\eta$ a local Néron generator. A vertical generic DVR has ordinary and logarithmic lattices equal because a field unit is uniformizer power times local unit and $df=f\,d\log f$. Its restriction from a common further good extension is admissible in any earlier supremum, including the cofinality condition. Base changing a candidate expression to this DVR forces $v(c)\le v(a)$ in common units. Conversely over the good field every permitted valuation has a center by properness. Regularity and $df=f\,d\log f$ give the upper bound with $c=a$. Good identity lattices persist and conjugate prolongations agree after normalization. Thus the infimum is $-v(a)\log Nw/e$ for scalars upstairs. Only finitely many nonzero terms occur. The outer minus sign and half log of the squared archimedean norm give `relFaltingsHeight` $=D h_{\rm st}$.
* [Lines 206–258, 284–286](../../statements_only/statements_only/LangSilvermanConjecture.lean#L206-L286). Smooth multipliers are the Néron fractional ideal with local order $-v(a)$ relative to the **original** local generator. A noetherian valuation ring in `IsSmoothPlace` is a field or DVR and spreads to a smooth neighborhood by essential finite type and formal smoothness. The generic map extends after shrinking by properness at a horizontal DVR or by clearing its finitely many denominators on the generic fibre at a vertical DVR. The Néron property pulls back integral differentials. Conversely the generic DVR of a Néron special component detects the order. The literal smooth-model local rings are stalk images by flatness and generic density. Hence all `IsNeron` models give the same ideal. The norm and embedding divisors in `DegreeBelow` average exactly this height. Taking a good extension as witness for `Eventually` works for every subsequent `IsCompositum`, including arbitrary isomorphic copies, and tests $h_{\rm st}$.
* [Lines 169–177, 221–245, 270–272, 335–342](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L342). The residue test preserves the valuation ring by testing inverses of nonintegral elements, so its automorphisms are precisely inertia. Fixing every prime-to-residue-characteristic torsion point is the good-reduction test. For the additional smooth models, a proper smooth model gives good reduction by smooth proper base change. Its comparison is surjective on the Néron model and the dominating vertical DVRs agree. In the semistable alternative the positive powers on the identity morphism are multiplication maps. At residue characteristic $p$ apply [R3's periodic-component theorem](astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md#L177-L195) to $[p]$. Its hypotheses are exactly smoothness, separatedness, quasi-compactness, a nonempty special fibre and a locally quasi-finite extension. It gives an open immersion and semiabelian reduction, hence good reduction here. In either case integral forms pull back and a dominating component tests their full order. If no such model exists the universal model clause is vacuous. In all cases $h_{\rm st}\le h_N(A/F)$ by base change. Thus $H\ge M_A$ suffices for both `Below` and `Over`.
* [Lines 348–377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L348-L377). Use (13) first with a generating singleton, then with the entire generating sublevel, including real $t$. Both have $t>0$ by (11). This proves `LangSilverman` and the first two `OverGround` tests. For an independent generating list of length $r$, $r=0$ is impossible by finiteness of the rational torsion. In its lattice for $\sqrt{h_A}$ take successive minima $\lambda_i$. Independent realizing vectors still generate in the archived sense, by multiplying the witness integer by the finite index. Apply (13) with $t=\lambda_r^2$ and (11) to the earlier minima. With the half-polarized Gram of lines 332–333 and the cube bound in Minkowski II,
$$
 r^r\,\mathrm{reg}(P)\ge\prod_i\lambda_i^2
      \ge V^{-4900(r-1)-6301}M_A .
$$
  Hence the **actual** `((B * r) ^ r * c.reg P)` is enough. This uses no assumption about the rational rank.
* For `HeightGap` the nontorsion part follows from (11). For each subgroup of rank $s\le r$ its free quotient is a Euclidean lattice by Mordell–Weil and positivity of the canonical height. Packing disjoint balls of half the minimum and counting torsion lifts gives at integral $T\ge1$
$$
 \#\{P\in\Gamma:h_A(P)\le T\}
 \le V^{9448g}(1+2\sqrt{V^{4900}T})^s
 \le B\big(\lfloor\sqrt{BT}\rfloor+1\big)^r .
$$
  Indeed $\lfloor x\rfloor\ge x/2$ for $x\ge1$ and $B\ge16 V^{4900}$. At $T=0$ only torsion occurs, including $r=0$. This proves the printed natural-square-root and `encard` inequality.

Finally $\mathrm{ack}(4,1)=65533$ and $\mathrm{ack}(4,n+1)=2^{\mathrm{ack}(4,n)+3}-3$. Thus $\mathrm{ack}(4,2)>10\,240\,000\cdot2^8$ and subsequent ratios exceed 256. At $g=1$ use $\mathrm{ack}(5,1)=\mathrm{ack}(4,\mathrm{ack}(4,1))$. Monotonicity in the first argument and $(1+1/g)^8\le256$ give $\mathrm{ack}(32,g)>10\,240\,000g^8$ throughout. Every coefficient increase here is monotone by positivity in the active cases. This proves §1.1. ∎

### 1.11 Exact finite checks and orbit witnesses

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standalone verifier](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L1-L121) ran on the designated AWS worker with PARI/GP 2.15.4 and SymPy 1.14.0. The 29 conductors are $5,13,16,17,29,37,40,41,53,61,65,73,80,85,89,97,101,109,145,149,157,173,181,185,197,221,229,269,293$. Enumeration modulo character inversion found **33 CM and 18 totally real quartic fields**. Counts were independently checked by counting order-dividing-$k$ characters for $k=2,4$, testing whether $-1$ is a $k$th power, and subtracting proper conductors. Each CM field and its real subfield passed `bnfcertify`. The relative unit index $Q$ uses the image of $u\mapsto u/\bar u$ in $\mu/\mu^2$ on a fundamental unit. The norm index $e_U$ tests the four real unit square classes by the global Hilbert symbol for the quadratic radicand. Prime decompositions give $t$. Ordinary images enumerate the whole certified class group.

For the primitive odd character put $S_\chi=\sum_{a=1}^f a\chi(a)$. The functional equation and $L(0,\chi)=-S_\chi/f$ give
$$
 |L(1,\chi)|=\pi |S_\chi|/f^{3/2},\qquad
 4 f^2 h^-=Qw |S_\chi|^2 .
$$
The second identity is checked over the integers. The [first test](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L187-L215) uses rational enclosures for $\pi$ by Machin's formula, square root by integer squaring and log by the positive atanh tail after dyadic reduction. It checks interval width below $10^{-30}$ and separates every value from the explicit lower bound. GP `lfun` is an additional numerical comparison.

**Which polarized orbits were counted.** For $m=1,2,3$ throughout, also $4,5$ for conductors $5,13,16,65,85$, take the lattice $\Lambda_m=\mathbf Z+mO$ (multiplier order itself, index $m^3$). For a defining integral generator $x$ use the Riemann form of $\eta=(x-jx)y$ with $y\in O_{K^+}$ totally positive and the type selected by the signs of $\eta$. Its degree is $m^6\Delta|N\eta|$. This finite test uses its own polarization, independent of the small one in §1.5.

Over $K$, (2) factors through the ray group of $mO$ because a unit 1 mod $m$ has $c=1$ and preserves $\Lambda_m$. For an integral ray representative $I$ prime to $m$, use an idele trivial at $m$, with ideal $I$. Now $c=1/NI$ by the finite valuations. With $J=I\sigma I$, $J\bar J=(NI)$, the [exact kernel criterion](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L37-L72) is
$$
 J=(z),\qquad z\bar z=NI,\qquad z\bmod mO\in(\mathbf Z/m)^\times .
$$
Indeed in §1.3 take $a=z^{-1}$ and check the lattice at $m$ separately. For $m=1$ the last test is empty. Conjugating $J$ by a field automorphism does not change this criterion, so either order-four generator works. For one generator $z_0$ of $J$ the requisite unit norm is $NI/(z_0\bar z_0)$. Conjugation is identity on units modulo roots of unity, so the free exponent of that unit must be even. Correct by half its exponent, test the resulting norm exactly, and try every root of unity for the residue. The script verifies distinct ray representatives by `bnrisprincipal` and divides the ray size by the kernel count. It also independently enumerates $H_{\Lambda_m}$ modulo $m$ and verifies (3), including its divisibility refinement.

For an **absolute** orbit certificate, the code chooses $p>5$ unramified, split in $K^+$ and prime to $N(x-jx)$. It takes $y$ supported above just one of the two primes there locally at $p$, with $v_p(N_{K/\mathbf Q}y)=2$. The sign test uses $\operatorname{Tr}_K y>0$ and $(\operatorname{Tr}_K y)^2>2\operatorname{Tr}_K(y^2)$. The [matrix test](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L282-L332) verifies $\sigma(\eta)/\eta\notin O\otimes\mathbf Z_p$. At $p$ the annihilator of the polarization kernel as an $O_p$-module is $\eta O_p$, by dualizing the trace form ($p\nmid m\Delta$). It is fixed by $j$ and moved by either generator. A polarized isomorphism to a conjugate by $\tau$ must intertwine the CM actions up to $\tau^{-1}|_K$, since the tangent types are $\Phi$ and $\tau\Phi$ with trivial stabilizer. Thus no lift of an order-four generator can stabilize the pair. Actual complex conjugation does stabilize its unmarked class, by $x'\mapsto jx'$ on the lattice, which reverses the sign of the alternating form as required on the conjugate torus. The image of the absolute stabilizer in $C_4$ therefore has size two. The **full rational orbit is twice the $K$-orbit** for the examples with this choice of polarization. These are moduli degrees, without an assertion of descent to the field of moduli.

Here $a$ is the Conrey label, $u=e_U$, $R_0=|\operatorname{im}R|$, $J_0=|\operatorname{im}(1-j)|$. The final triple gives absolute polarized orbit sizes in order $m=1,2,3$. All displayed $Q=1$. The last digits of the $L$ column are truncated for display.

| $f,a$ | $\Delta$ | $h_K/h_+$ | $t,u$ | $R_0,J_0$ | $\lvert L(1,\chi)\rvert$ | absolute orbits |
|---|---:|---:|---:|---:|---:|---|
| 5,2 | 125 | 1/1 | 3,4 | 1,1 | 0.888576 | 2,2,4 |
| 16,3 | 2048 | 1/1 | 3,4 | 1,1 | 1.110720 | 2,4,20 |
| 65,12 | 21125 | 2/1 | 4,4 | 1,1 | 0.779333 | 2,10,20 |
| 80,53 | 256000 | 20/2 | 4,4 | 10,5 | 1.570796 | 20,40,80 |
| 221,21 | 10793861 | 40/2 | 4,2 | 10,5 | 1.336545 | 40,200,400 |
| 221,135 | 634933 | 4/1 | 5,4 | 2,1 | 0.597721 | 4,20,32 |
| 229,107 | 12008989 | 51/3 | 3,4 | 17,17 | 1.210518 | 34,170,136 |

In all, **6,214 ray representatives, 115 polarized orbits, 82 non-maximal orders**, maximum absolute orbit 500 at $(85,38,m=5)$. The [span checks](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L218-L280) compute the integral HNF of all 16 products of edge columns and test containment of $\Delta O$. They test $1\pm t e_i$ on an integral basis and local divisibility of the multiplier at **447** exceptional field/order/prime triples, using $P=\operatorname{rad}(30\Delta m)$ and $H=H_{\Lambda_m}$. All remaining projections are full unit inputs at unramified primes $>5$. The resulting $C$ is divisible by $m$ and at most $14400\Delta^3H^8$. For example at conductor 16 the edge lattice alone has index 64.

**Reproducibility.** Run `python3 -B attacks/checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py --selftest`. Optional `--archive attacks/wave-15r/statements_only.tar` checks archive and member locally. The worker uses `--checkpoint ~/w20_cyclic_quartic_cm_ls_ckpt`. GP source plus version keys each conductor's script and data, checked for digest and completion on resume. Final staged worker source and repo verifier have SHA-256 `710597cfc966ce35c0b71ccafc32e02ae9f85fd1abcae4f5ee17fbf696fb0970`. Checkpoint reuse with `-B` and fresh computation without cache with `-I -O -B` both exited 0 with byte-identical stdout SHA-256 `d952f4bf271a4f534d0ea3b6acd70cabbdff1a4b9a6cb4fe18c2d5c71ad81682`. Worker receipt `checked-710597cfc966ce35.json` hashes to `e8c2bfe9320311f040f4a1566f938a6c9cdfd997d9dcc8518451424069738758`. The archive stayed local. Initial GP development exposed a finite-field comparison and a scalar-versus-vector coercion. The final script selects an integer root modulo $p$ and always converts the generator to integral-basis coordinates.

**Adversarial outcomes.** All [24 mutations](../checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py#L368-L446) were rejected at the specified test, without catching arbitrary exceptions. Wrong $f_+$ and imprimitive square failed discriminant (2). Dropping fifth roots, doubling $Q$, replacing relative by absolute $h$ and corrupting the Bernoulli sum failed relative $h$ (4). Omitting infinite places or unit norms and equating the two images failed Chevalley (3). Wrong reflex size, identity type, real conductor 17, altered $L$ decimal and erased asymmetric prime each failed its own check (5). Substituting ordinary size without changing the kernel, changing the kernel, and ignoring order loss failed ray count or polarized divisibility (3). The biquadratic edge, lossless span and oversized multiplier failed containment, local valuation and global size respectively (3). Rounding the prime loss down, cutting the analytic allowance, omitting row loss and underpaying torsion failed the four budget tests (4). These controls check the described computations and arithmetic, not the general geometry.

Primary text digests used for (2), (6), (9), in that order, are `0ac337a885d72f6938f15724b897f568fe350d0d754d0b52370b8f3a01d2e2b5` (Milne v0.10), `59b1b13d80fe6c663af85b2d68b27e0e589aacecfdc2d54999792bc319d8ab9e` (Habegger–Pazuki v1), `dcf7f4b08619ef27c63358fe9b67668fc618e5fa704de794e02556681e96ec27` (Pazuki v2).

## 2. CONDITIONAL / PARTIAL / NUMERIC

[theorem | unchecked | finite_test] The independent GP decimal for $|L(1,\chi)|$ is numerical only. To certify more digits, extend the rational Machin and integer-root enclosures until they imply the specified rounding. The lower-bound comparison already uses exact intervals. No numerical conjecture is used in §1.

[implication | unchecked | class] Extending the argument to arbitrary primitive quartic CM would require the corresponding reflex-field orbit growth and integral simultaneous scalar bound with polynomial dependence, plus a height upper bound in those parameters. The smallest initial gate is to prove the analogue of (1)–(3) for a nonnormal quartic and its distinct reflex field. The current class needs no such extension. Independent review of §1.3–1.10 remains open. Gate C is 0/6.

## 3. HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | class] The section determinant should work beyond surfaces if one replaces the translate count in §1.7 by an effective zero estimate for consecutive multiples on a simple abelian variety. The required output is a polynomial bound, for fixed dimension, on how many distinct consecutive multiples a divisor can contain. This would address the point and reduction estimates separately from the orbit problem.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | refuted | instance] For prime $f\equiv1\bmod8$ the quartic characters are even, since on $-1$ they take $(-1)^{(f-1)/4}$. Thus 17, 41, 73, 89 and 97 in the proposed list are totally real controls. At 16 both signatures occur and $f_+=8$, giving 2048 instead of $16^3$.

[counterexample | refuted | instance] At $(221,21)$ the ordinary image size 10 falls short even of the $K$-polarized orbit 20. The ambiguous subgroup has order 8. At $m=3$ one gets 200 over $K$, index 27 in the maximal order and absolute orbit 400. Of the 40 ordinary classes, 20 have $I\bar I$ nonprincipal and cannot admit the polarized-ideal datum $I\bar I=(a)$ with $a$ totally positive. This obstruction concerns a polarized ideal **relative to the reference**, not polarizability of the complex torus. Across the suite there are 82 such classes. At $(5,2,m=2)$ the unit index is 5 while the $K$-orbit is 1, so dropping the root-of-unity quotient fails too.

[counterexample | refuted | class] For $\mathbf Q(i,\sqrt2)$ with $\sigma$ negating $i$ only, $x\sigma x$ always lies in $\mathbf Q(\sqrt2)$. The two-edge products have rank two even rationally. The cyclic generator hypothesis is essential. These controls do not refute R4 or the archived statement.

**Proposed ACTIVE_ERRATA rows for the coordinator only.** The tracked ledger is untouched.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| W20 cyclic quartic sketch | Every listed conductor gives CM, or $\Delta=f^3$ | GUARD | Prime 1 mod 8 gives real quartics. Use odd primitive characters and $\Delta=f_+f^2$ including 16. | This report §1.2, 1.11, 4 |
| W20 cyclic quartic sketch | Identify ordinary image with polarized degree, ignore orders or omit units | REFUTED shortcut | Conrey 221.21 gives sizes 10, 20, 200 for ordinary, polarized over K and order of index 27 over K. Conrey 5.2 requires the roots of unity. Use (3). | This report §1.3, 1.11, 4 |
| W20 cyclic quartic extension | Use the same edge span in a biquadratic field | REFUTED extension | An involutive norm is fixed by the involution. Require a cyclic generator for §1.4. | This report §4 |

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a discriminant argument only bounds an exponent or absolute class number, THEN stop before inferring any polarized degree.
* IF a norm-image argument needs finite index in the full quartic units, THEN stop and use the input index and additive span instead.
* IF a proposed map assumes the order lattice invertible, a principal polarization, independent Galois projections or a PID, THEN reject it for the claimed family.
* IF a point bound uses only a Weil-height comparison with an additive constant, THEN require an independent positive gap before absorbing that constant.
* IF a bad-place estimate averages by $D$, loses wild primes or charges an uncontrolled splitting field, THEN reject it for `Below`.
* IF a regulator argument pays only for a singleton or drops the $r$th power on $Br$, THEN recheck lines 370–372.

Digest convention for both Markdown records follows R4. Hash each Markdown file with the report and inbox SHA-256 fields alone replaced by 64 zeros, preserving UTF-8 and the final LF. The verifier digest is literal. The handback supplies all three literal file hashes.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For every degree-D number field, every positive-dimensional A with only cyclic quartic simple CM surface or CM elliptic geometric factors, and every archived embedding, all three clauses hold with (2D)^(10240000 g^8). For a simple quartic pair Delta <= 2^636 D^6, H_I <= 6D and [O:order] <= (2^1952 D^26)^3. [theorem | unchecked | finite_test] 115 polarized orbits and 24 named rejections."
  open_assumptions: "No conjectural input for the stated class. The extra GP decimal is numerical. Other simple types and universal Lang-Silverman remain open here."
  hunches: "Effective bounds on consecutive multiples on a divisor could extend the evaluation determinant to larger simple factors."
  refuted: "The listed prime conductors 1 mod 8 are real. Ordinary image size misses polarized and nonmaximal degrees at 221.21. Roots of unity matter at 5.2. The biquadratic involution span has rank two."
  do_not_redo: "Kill exponent-only orbits, full unit openness, PID assumptions, uncontrolled splitting fields, averaged bad sums and singleton-only regulator arguments."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — controls the polarized stabilizer and uses one section determinant for both the gap and the bad sum on simple surfaces."
  audit_needed: "Independently check (2)-(3), level-15 descent, the mixed scalar separation, the determinant slope and local lengths in (8)-(9), and the original model tests."
  next_attack: "Test the polarized stabilizer estimate on primitive nonnormal quartic types with a distinct reflex field."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_cyclic_quartic_cm_lang_silverman.md a57d03124740682e4ebf95761f5f214d87abac5cb2cab0681b9df10afa023a6e"
    verifier: "attacks/checks/astra63_w20_cyclic_quartic_cm_lang_silverman_check.py 710597cfc966ce35c0b71ccafc32e02ae9f85fd1abcae4f5ee17fbf696fb0970"
    inbox: "wiki/inbox/20261212-233331_astra63-w20_cyclic-quartic-cm-ls_448c.md e1016dc0dbe20a95bcf129a4c6ece25ce0e2be6ddca5d2f744c5ff91a60a1443"
```
