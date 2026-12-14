# Round 10 · Signed Artin orders, moving square divisors and the cost of integral lifts

**Research report · 13 December 2026 · Phase 2 unified lab.** [Replay](replay_r10.txt) · [verifier](scripts/verify_r10.py) · [checkpoint](CHECKPOINT.md) · [notebook](LAB_NOTEBOOK.md) · [index](MINING_INDEX.md).

**Main results proposed for audit.** For an irreducible finite-image doublet over the rationals with scalar complex conjugation, failure to match a cusp form forces arbitrarily large total pole order on a positive proportion of primitive twists below **$(\log\log m)/(2\pi)-C$ for every fixed C**, with m the twist conductor. This uses no location assumption. See (220)–(222) for the exact quantifiers, including parity, phase restrictions and uniform lower mass on long logarithmic conductor blocks. The proof uses a direct Euler polynomial of length $X^2$ and the full opposite wave on a moving strip. With all-twist top-field ERH, (197) and (209) instead force arbitrarily many **distinct** poles in each prescribed open interval, with a positive separation scale at each count in (209). One can even remove pole copies paid for by transport to positive orders in (240) or (250). Under all-twist top-field ERH, **(251)–(252) reduce matching to a finite first-prime test per conductor** with $O_J((\log m)^2)$ real variables. With prime powers and the archimedean term included, **(257)–(259) require only a fixed power of m and a Toeplitz matrix of dimension $O(\log m)$**. Equation (263) even allows entry errors $\exp(-2B(\log\log m)^2)$ for sufficiently large fixed B. The upper estimates are open. For the even determinant-one binary icosahedral pair with any fixed Dirichlet twist, a pole above $.83165287842918\ldots$ forces Laurent mass to escape at **both** ends by (42)–(46), improving $.83229751058563\ldots$. This comes from cancellation on the reciprocal side of a sixth moment on each large character coset separately. For the common geometric bound on all tensor cuts see (30), and for the composite power theorem see (63).

**Gate accounting.** Under the [Tier-1 ledger at 7b75f51](../../../STRENGTH_LEDGER.md#L16), Gate C has 1/6 anchors kernel-compiled (ERH) and 3/41 whole files paper-closed with trusted imports (20, 31, 27). The 02:11 UTC boundary puts the V/W manuscript arguments for rows 22 and 23 on the CONDITIONAL-PREPRINT shelf with zero credit. Gate D has 0/6 and 0/41. **Delta zero at both gates.** No new kernel claim. The older 0/6 Gate C entries in the frozen lab refer to the earlier definition. New paper proofs and computations are marked *unchecked* pending independent review. Only audited premises may be exported. The only uses here of the new trusted comparisons as premises are explicit implications in §1.9. The location hypotheses in (E)–(G), (80), (104), the nonprincipal version of (137), (143), the second cutoff in (163), (165), (185), (197), (209), (250)–(252), (257)–(259) and (263) are stated independently.

**Composite powers.** Sections 1.18–1.21 give a direct power saving for large **composite** k-th power divisors. It covers quartic squares, degree-eight cubes and eventually $k\ge d/4+O(\log d)$ in every degree. On $r^{16}+16$ the surviving square-root exponents are strictly between 1.007 and 7.153 outside a power-saving set of arguments. The two-event criterion of (28a) becomes unconditional there, with the tighter endpoints in §1.21. The uniform claim stays open.

**Foundational leverage.** The common object tested here is an integral tensor with specified labels, local lattices and a chosen complex realization. Its height after determinant-normalized changes controls both the rank needed to represent a signed spectrum and the loss from replacing an integral lattice by a quotient. Retaining the labels matters. A rank obstruction detects the sign of an order only after the analytic input constructs the diagonal, and a marked lift can require every label even when its projection has smaller real cost. The all-cut inequality (30) supplies a common arithmetic bound. No argument here derives all 41 files from it.

| Archive question and arrow | New input or conclusion | Limit |
|---|---|---|
| Artin and Dedekind, rows 04 and 10 | Literal statements $\Longleftrightarrow$ two-error tests on raw Euler grids in §1.0. With top-field ERH, a second equivalence uses four disjoint windows of first primes. | Neither equivalence alone earns gate credit. The one-sided estimate (F) is missing. For scalar even doublets over the rationals a finite family admitting the saving (79) or (80) suffices. See (137) for the subpower exception count and (125) for an independent rank test without a location assumption. With location, tightness of the number of distinct poles in one interval for one parity and local product would suffice along one sequence of long logarithmic conductor blocks by (209)–(210). Without location use (220)–(222) with multiplicities, or the signed test (240). Under location use (251) for the finite first-prime cutoff or (259) for the polynomial cutoff with powers. |
| Off-line Artin poles | ZFC $\Rightarrow$ (3), (3a)–(3f) as stated, the local alternative (36)–(39) and the escape implication (43). | §1.2 constructs common Euler data satisfying the specified finite tests up to a sharp power. It does not have full reciprocity. |
| 41959 | Certified coefficients $T_0,\ldots,T_{35}>0$ in §1.3 and a pair of smaller eventual-sign tests. | Finite signs do not determine the centre. |
| Rational abc and the four-way section | ZFC $\Rightarrow$ two polynomial cuts in argument density, §§1.4–1.6. Effective abc $\Rightarrow$ uniform MEB, (25). ZFC also gives (28a) by §§1.18–1.21, including joint roots. | The strict uniform bound and the archive's tower-three threshold are open here. |
| Integral selectors | Both orientations in (23), both endpoints in (26), no surviving quartic charge in (77). Exact marked cost for the level-2730 rectangle in §§1.7–1.8. | Uniform exponent zero in (26) uses effective abc. The 2112-label result is for a fixed alphabet. |
| Adelic comparison | ZFC $\Rightarrow$ (29a)–(35), every cut and different finite-place witnesses. | A determinant-normalized cost alone need not bound an individual integral lift or a signed multiplicity. |

Numbers (A)–(G) and (1)–(264) are local to this report. Letter names are local to each argument. In particular G can denote the degree-ten function, a selector polynomial, a trace metric or a divisible error. The arithmetic sections use natural logarithms. The section loss $\ell$ is a weighted sum of logs. A square divisor there has positive integer root y, while a single large prime is denoted by l.

## 1. LOAD-BEARING PROVED

Here **PROVED-FULL** records a complete paper argument, including both sides of any claimed equivalence. **EXACT-COMPUTED** records finite arithmetic or enclosing intervals, with the tested domain stated. Neither label asserts an independent audit. The review and reproduction map is in §1.22.

### 1.0 The universal archive target and the tensor test

This section works backwards from rows 04 and 10 of the [archive map](../../wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md#L16-L34). It gives two arithmetic tests, the first without a location assumption. The second uses **four disjoint windows of first primes**, with a reference supplied by the regular representation. I do not assume the external ERH manuscript. A new three-site estimate below is elementary. In particular it does not need the global comparison theorem from the December manuscripts.

#### Two errors with three readers

**PROVED-FULL [theorem | unchecked | universal].** Let $D_m=\sum_{i=1}^m e_i\otimes e_i\otimes e_i$. Write
$$
 D_m=Z+G+E,\qquad 2^b Z\in\mathbb Z^{m\times m\times m},
 \qquad G\in 2^q\mathbb Z^{m\times m\times m},\qquad q\ge1,\quad b\ge0,             \tag{A}
$$
where b and q are integers and $b/q\le B$ for any **fixed** B. There are $c_B,\epsilon_B>0$ such that for all sufficiently large m and $\|E\|_F\le\epsilon_B\sqrt m$ the **complex slice rank** of Z is at least $c_Bm$. A slice is a vector in any one factor times an arbitrary matrix in the other two. The rank minimizes the total number of slices over all three orientations. Divisible entries can be arbitrarily large. This extends the two-terminal [determinant argument](../../wave-20/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L38-L46) in a direction suggested by [ATG 234–301,457–516,2030–2065](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L301). The ratio here need not tend to zero. We use just three factors and the diagonal.

**Proof.** If the assertion fails there is a sequence with $m\to\infty$, $s=\max(1,\mathrm{sr}_{\mathbb C} Z)=o(m)$ and $\|E\|_F=o(\sqrt m)$. Fix
$$
 B/(1+B)<\theta<h<1,\qquad k_0=\lfloor\alpha m\rfloor
$$
with $\alpha>0$ sufficiently small in terms of these margins. For S a uniform $k_0$-set take a vector $x_S$ of independent signs on S and zero elsewhere. Write $U(x)$ for contraction on the third leg. The mean square Frobenius error is $(k_0/m)\|E\|_F^2=o(k_0)$. Thus a $1-o(1)$ fraction of sets admit a choice of signs with $\|E(x_S)\|_F=o(\sqrt{k_0})$ uniformly. Pick these signs. Greedily choose a family of L such sets intersecting in at most $h k_0$ at a time. A random set contains any prescribed t elements with probability at most $(k_0/m)^t$. Take $t=\lfloor h k_0\rfloor+1$ and a union bound over $\le2^{k_0}$ subsets of a given set. Hence one can achieve
$$
 h k_0\log(1/\alpha)-O(k_0)\le \log L\le O_\alpha(k_0).
$$

Set $U=Z+G=D_m-E$. For every chosen S, $U(x_S)$ on $S\times S$ is within $o(\sqrt{k_0})$ in Frobenius norm of a signed identity. All but $o(k_0)$ singular values are at least $1-o(1)$ by the sum of squared singular-value differences bound. Take k common to all sets with $k=(1-o(1))k_0$ such good values. On each S choose one $k\times k$ minor of modulus $\ge\exp(-o(k))$. Indeed the Frobenius norm of the kth exterior power dominates the product of the largest k singular values, and $\binom{k_0}k=\exp(o(k))$.

Form the $L\times L$ matrix M whose row S evaluates that minor polynomial of $U(x)$ on all chosen vectors. Its diagonal entries have modulus at most $\exp(o(k))$ by the Frobenius bound and arithmetic-geometric mean. At $x_{S'}$ for $S'\ne S$, at least $k-h k_0\gg_h k$ of the chosen rows have zero main term. Their product of row norms is $o(1)^{\Omega_h(k)}$ by the squared error bound. The other rows cost at most $\exp(O(k))$, since a sum of squared norms $O(k)$ on any number $u\le k$ gives a product at most $(Ck/u)^{u/2}$. Hadamard therefore makes all off-diagonal entries smaller than $\exp(-Ak)$ for every fixed A eventually. Diagonal dominance gives nonsingularity, and the row norms give $|\det M|\le\exp(o(kL))$.

Expand each minor by rows from $Z(x)$ or $G(x)$. Terms with $j<\theta k$ rows from G lie in a common small space of polynomials. Indeed $Z(x)$ is a sum of a matrix of rank at most s (the first two slice directions) and at most s fixed matrices multiplied by fixed linear forms (the third direction). More than s rows from the first matrix kill the term. At least $k-j-s$ of its linear factors must therefore belong to the same span of at most s forms. The low part of M, obtained by evaluating these polynomials, has rank at most
$$
 \sum_{0\le l\le\theta k+s}
 \binom{m+l-1}l\binom{s+k-l-1}{k-l}
 \le\exp\{\theta k\log(1/\alpha)+O(k)+o_\alpha(k)\}=o(L).
$$
Here the second binomial is $\exp(o_\alpha(k))$ for fixed $\alpha$, and the first uses $\binom{m+l-1}l\le(e(m+l)/l)^l$ for $l>0$, with $l\log(k/l)=O(k)$. Choose $\alpha$ small **before** taking the limit. The low part is dyadic of denominator dividing $2^{bk}$, although its rank was estimated over the complex numbers. Every high entry belongs to $2^{q\lceil\theta k\rceil-b(k-\lceil\theta k\rceil)}\mathbb Z$. In the determinant expansion at most $o(L)$ low rows can be used. It follows that the nonzero determinant belongs to $2^{\lceil c qkL\rceil}\mathbb Z$ for some $c>0$ eventually, since $\theta-B(1-\theta)>0$. This contradicts its archimedean bound. This proof handles the two errors on the **same** tensor.

**Price in pair dimensions [theorem | unchecked | class].** Consider any sum of complex linear images of products of pairwise shared indices at the three sites, with maps acting separately at each site. If the three dimensions in term j are $d_{12},d_{23},d_{31}$ (use one for an absent index), put $P_j=d_{12}d_{23}d_{31}$. The slice rank is at most $\sum_j P_j^{2/3}$ by slicing each term at a site with least incident product. Thus (A) forces this sum to be $\gg_B m$. With $m^{o(1)}$ terms, some term has $\log_2 P_j\ge(3/2-o(1))\log_2 m$, the equilateral price. This uses no bound on the height of the maps themselves.

The order of the price is attainable even for the full arithmetic input tables below. Let $A_m=\{a_1,\ldots,a_m\}\subset[1,M]$ have no nonconstant three-term arithmetic progression, with $m=M^{1-o(1)}$. For instance take $d=\lfloor\sqrt{\log M}\rfloor$, $u=\lfloor M^{1/d}/2\rfloor$, digits $0,\ldots,u-1$ in base $2u$ and a most frequent sum of squared digits, then add one. There are at least $u^d/(1+du^2)$ points. No carries occur and a sphere contains no such progression. **Every** table
$$
                  T_{ijk}=f(a_i+a_j-2a_k)                                   \tag{B}
$$
has ordinary tensor rank $O(M)$ by Fourier inversion modulo $4M+1$. One product of three pair indices of size $v=m^{1/2+o(1)}$ realizes any diagonal of this length. Indeed take triples $(x,x+t,x+2t)$ with $x\le v/3$ positive and t in such a progression-free subset of $[1,\lfloor v/3\rfloor]$. Every adjacent pair determines its triple. Any triangle of allowed pairs forces $t_1+t_2=2t_3$, hence is one listed triple. Keep as many triples as required, with all other pairs mapped to zero. Each site reads its pair and outputs the triple label. The count is $v^2\exp(-O(\sqrt{\log v}))$, sufficient after increasing v by a subpower factor. Compose with the maps giving the Fourier sum. Thus the upper coefficient $3/2$ holds for (B), including arbitrary arithmetic aliases rounded **once per scalar argument** if one chooses to round the table. These complex maps do not supply integral pullbacks of any marked geometric word.

#### A whole-file criterion from raw Euler coefficients, without ERH

**PROVED-FULL [equivalence | unchecked | universal].** For each finite Galois extension of $\mathbb Q$ take every nontrivial irreducible complex character. Let $A(v)$ be its raw Dirichlet coefficients, with all inertia factors, and $F(s)$ the series. The same test works for any sum of nontrivial irreducibles. This suffices for the archive's arbitrary base fields. Take a Galois closure over $\mathbb Q$, inflate to the subgroup over the base field, and induce. The induced character has no trivial constituent by reciprocity. Artin induction formalism gives equality at **all** primes by the decomposition and inertia formula. One can likewise test just the induced nested and join–meet differences for the Dedekind file. The local witness and endpoint details are given below. This uses the same literal Euler-factor convention as [Batch D, D2](../../wave-20/astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L190-L206).

For integers $n\to\infty$ put $H_n=\lceil\log n\rceil$, $h_n=H_n/\lfloor\sqrt n\rfloor$, $M=\lfloor\sqrt n/H_n^2\rfloor$ in (B). At this n use the full finite grid given by
$$
 a\in[1,2]\cap n^{-2}\mathbb Z,\quad y\in[-n,n]\cap n^{-2}\mathbb Z,\quad
 j=1,\ldots,n^2,\quad l=0,\ldots,H_n,\quad
 \pi\in\{\Re,-\Re,\Im,-\Im\}.
$$
Use the scalar table
$$
 f(z)=\frac{j}{n^{1+l}}\,
 \pi\!\left(\sum_{2^{\lfloor n/128\rfloor}\le v\le2^{32n}}
 \frac{A(v)}{v^{2+i(y+h_nz)}}\frac{(a\log v)^n}{n!}\right).                   \tag{C}
$$
An absolute error $\le2^{-n}$ per scalar is harmless. One can use a fixed rational interval algorithm to this tolerance, since the coefficients come from finite-order matrices. The cost here is an information bound, not a claim of efficient enumeration.

The following condition is equivalent to entirety of F. On arbitrarily large n, **uniformly over these choices**, (B) admits a decomposition $T=Z+G+E$ with $2^n Z$ integral, $G$ in $2^n\mathbb Z$ entrywise, $\|E\|_F=o(\sqrt m)$ and $\mathrm{sr}_{\mathbb C}Z=o(m)$. One can replace the last condition by $\sum_j P_j^{2/3}=o(m)$ in the preceding model, or by $m^{o(1)}$ terms all costing at most $(3/2-\delta)\log_2 m$ for some $\delta>0$. Independently one can **round every scalar to its nearest integer** before testing, with any fixed tie convention. In that version it already suffices to have slice rank below m of the resulting table over $\overline{\mathbb F}_2$ in every row at arbitrarily large n. No reference to unknown pole locations enters the test.

**Proof.** The Euler coefficients have $|A(v)|\ll v^{1/4}$ by the fixed degree divisor bound. The omitted early terms before multiplication by the scalar cost $O((2e\log 2/128)^n)$ by $n!\ge(n/e)^n$. For the late tail use $x^n/n!\le 2^n e^{x/2}$ at $x=\log v$, giving $O(4^n 2^{-8n})$ with that divisor bound. The full complex sum is $[w^n]F(2+i(y+h_nz)-aw)$. If F is entire, Cauchy at radius 2 gives $O(2^{-n}(1+n)^{C_F})$ uniformly. Indeed it has finite order by Brauer continuation and the finite-order quotient theorem, and has polynomial growth on fixed vertical strips by the right Euler bound, reflection with Stirling on the left and Phragmén–Lindelöf. Thus the zero tensor suffices.

If F has poles, one pole $\rho=\beta+it$ is uniquely nearest to $2+it$. To see this, start at any pole and whenever another is no farther from the point directly to its right on the 2-line, move to it. Real parts strictly increase and $(\Delta t)^2\le4\Delta\beta$. An infinite chain has unbounded heights by local finiteness. Up to its first crossing of absolute height Y it uses $O_F(Y\log Y)$ distinct poles, by the Hecke zero counts in Brauer's formula and bounded step lengths. Cauchy–Schwarz would require squared variation $\gg Y/\log Y$, impossible. Thus a strictly exposed pole exists. This argument does not assume a rightmost pole.

Write $\alpha=2-\beta$ and principal part $\sum_{\lambda=1}^k c_\lambda(s-\rho)^{-\lambda}$ with $c_k\ne0$. Choose the nearest grid points to $(\alpha,t)$ for $(a,y)$. Since $|h_nz|\ll1/\log n$, after subtracting this principal part the next singularity leaves a fixed larger circle uniformly for these shifts. The full complex sum is
$$
 \sum_{\lambda=1}^k c_\lambda\binom{n+\lambda-1}{\lambda-1}
 \frac{a^n}{(\alpha+i(y-t+h_nz))^{n+\lambda}}+O(e^{-c n}) .                  \tag{D}
$$
At $z=0$, division by $n^{k-1}$ gives limit $c_k/((k-1)!\alpha^k)$. Elsewhere on the integer table the ratio to the nth power saves $\exp(-c'\log^2 n)$, since $|y-t+h_nz|\ge h_n/2$. Choose $l=k-1$, the projection making a nonzero component positive and $j/n$ approaching the reciprocal of that projected limit. We obtain $D_m+o(\sqrt m)$ in Frobenius norm and exactly $D_m$ after rounding, since $z=0$ occurs precisely at $i=j=k$ in (B). Here i, j and k are the three indices of (B). Apply (A) with $B=1$, absorbing the norm error. The diagonal also has slice rank m over the algebraic closure of the binary field. In a putative decomposition of smaller total rank, annihilate the third-direction vectors by a contraction supported nontrivially on at least m minus their number of coordinates. Such a vector exists by solving the linear equations with free coordinates equal to one. The resulting diagonal matrix has larger rank than the first two directions together. This proves all versions.

At a *specified* pole on the line, given top-field ERH it is automatically strictly exposed, with $\alpha=3/2$. For example at a putative 41959 central pole in one doublet, (D) uses just the centre row with that a. For comparison with the [order kernel](../../wave-20/astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L29-L51), (C) builds the archimedean approximation to a diagonal first. Divisibility and the denominator are conditions on the same tables. Complex analytic orders are never reduced modulo a prime.

#### Signed line orders and a normalization for the Gaussian test

**PROVED-FULL [implication | unchecked | universal].** Work backwards from the quantifiers of [Artin](../../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L51) and [Dedekind](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23). Frobenius lifts preserve the inertia invariants, where lifts at a given prime act identically. Changing the prime conjugates this endomorphism, so every permitted determinant family gives the same absolutely convergent Euler product for $\Re s>1$. Use Brauer induction for its meromorphic continuation. At a point $\rho$ in the open strip let $m_\chi(\rho)$ be the integer order. The Heilbronn class function $\Theta=\sum_\chi m_\chi\chi$ restricts to a genuine character on every cyclic subgroup by abelian Hecke holomorphy. Its degree is the order of the top-field zeta, so if that degree vanishes then $\Theta=0$. Consequently top-field ERH confines all strip orders to the line. This location assertion is a **hypothesis** when used here. The trivial multiplicity, functional equation, reciprocal gamma factors and Hecke nonvanishing at one handle the exterior and endpoints for every nontrivial irreducible. An entire witness is forced by uniqueness of analytic continuation. Positivity of all these orders in all extensions suffices for both Dedekind clauses by [R12 §2.1](../../wave-20/astra63_w20_r12_online_artin_erh_and_green_tube.md#L286-L291). For the compositum the two fixed spaces have intersection the space fixed by the generated subgroup and sum inside the space fixed by the subgroup intersection. The virtual difference is genuine and has no trivial constituent.

Here is the precise Gaussian convention used in this report. For a genuine nontrivial irreducible, or any finite sum without trivial constituent, put $W_T(u)=(4\pi T)^{-1/2}\exp(-u^2/(4T))$. At a fixed real y, under top-field ERH,
$$
 2\sum_{\mathfrak p}'\frac{\log q}{\sqrt q}W_T(\log q)
 \Re(\chi(\mathrm{Fr}_{\mathfrak p})q^{-iy})
 +\frac{\nu_\chi}{2}e^{-Ty^2}
 =
 -\sum_\gamma m_\chi(1/2+i\gamma)e^{-T(\gamma-y)^2}+O_{\chi,y}(T^{-1/2}),
 \qquad \nu_\chi=|G|^{-1}\sum_g\chi(g^2).
$$
Here $q=N\mathfrak p$, prime ideals are counted separately and the prime denotes good primes. Indeed the Fourier transform of the normalized Gaussian is $e^{-Tt^2}$. Apply the explicit formula by Brauer, retaining both prime-power halves. The conductor and gamma integrals cost $O(T^{-1/2})$ by integration against the translated Gaussian and the digamma bound. Bad-prime terms and powers at least three cost this much by absolute convergence. Partial summation on squares with fixed-field Chebotarev gives $2\nu_\chi\int_0^\infty W_T(2u)\cos(2yu)\,du=(\nu_\chi/2)e^{-Ty^2}$ and error $O_{\chi,y}(T^{-1/2})$ since the error in the prime sum is $O(x/\log^3 x)$ for large x. All other ordinates are exponentially suppressed for fixed y by local finiteness and the Brauer counting bound. The limit is the negative signed order.

**Normalization guard [counterexample | unchecked | instance].** In [Seat 6 §1.4](../../wave-20/carbon_w20_ultrab_seat6_fourterm_n7_deg37_artin_polyval.md#L70-L78) the prime sum must therefore have factor 2 with that W, without the extra $\sqrt{4\pi T}$. At $y=0$ a degree-37 integer order cannot cancel the half-integer $9/2$ in the limit of the prime part. The simple-base-zero alternatives in [R13 (1)](../../wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md#L15-L36) have $-R_{37}=1,2$ for the two witnesses $(1,2,1,-1,0)$ and $(1,1,1,-1,0)$ respectively, so the sufficient strict upper bound on the **normalized** limit is 1. The averaged integral group-algebra combination of the two pairs of squares (including the factor $1/8$) has coefficient function $7\chi_{37}$, since pairing by ordinary summation gives $420R_{37}$ and $|G|=60$. This leaves the actual scalar identity $3Q_2+4Q_3=420R_{37}$ unchanged. At the identity alone the coefficient is $259=7\cdot37$.

#### Four disjoint windows, a split reference and the actual sign

**PROVED-FULL [equivalence | unchecked | universal].** Under top-field ERH there is a different test for each F above. It uses only first primes in an interval $[e^{T-W},e^{T+10W}]$, where $W\to\infty$ **arbitrarily slowly** with $W=o(T)$. T may itself run through any sequence going to infinity. Work over $\mathbb Q$ by the induction reduction above. Use
$$
 \psi=\mathrm{Reg}-1,\qquad
 \psi(g)=|G|\mathbf1_{g=1}-1,\qquad
 b_\gamma=m_\psi(1/2+i\gamma).
$$
By the cyclic argument $\sum_\varphi m_\varphi^2\le m_{\rm top}^2$ over irreducibles. Thus $b_\gamma=m_{\rm top}-m_1\ge0$, with strict inequality whenever any nontrivial irreducible has nonzero order. In particular $b_\gamma\ge1$ wherever $m_\chi\ne0$, for any character being tested. This reference has no pole at 1. Its use avoids a main-term subtraction of size exponential in T.

Choose a fixed real even smooth function w supported on $[-1,1]$, nonnegative of integral one. Write $H(t)=\int w(u)e^{itu}du$. Put $l_j=T+3jW$ for $0\le j\le3$ and for either test character $\varphi$ define
$$
 P_{\varphi,j}(y)=-
 \sum_p'\frac{\log p}{\sqrt p}\,\varphi(\mathrm{Fr}_p) p^{-iy}
 \frac1W w\!\left(\frac{\log p-l_j}W\right)
 -\frac{\nu_\varphi}{2}e^{-il_j y} H(Wy).
$$
The four supports of the prime variables are disjoint. Define
$$
 C_T(y)=\Re\!\left(P_{\chi,0}(y)\,
       \overline{P_{\psi,1}(y)}\,\overline{P_{\psi,2}(y)}\,P_{\psi,3}(y)\right).
                                                                             \tag{E}
$$
For every fixed $A>0$,
$$
 \lim_{T\to\infty}
 \max_{\substack{y\in W^{-2}\mathbb Z\\|y|\le A}}
 (-C_T(y))_+
 =
 \max_{|\gamma|\le A}(-m_\chi(1/2+i\gamma))_+\,b_\gamma^3,                   \tag{F}
$$
where an empty maximum is zero. Hence for every positive integer A a liminf **strictly below one** suffices and is necessary. It suffices to control the lower tail of a real product. No absolute non-cancellation bound on either raw factor is required.

To prove it use the explicit formula with a one-sided log test of transform $H(W(t-y)) e^{il_j(t-y)}$. In the convention with $-\Lambda_\varphi(n)$ on the positive log ray, the reciprocal term has empty support. Its zero sum is absolutely convergent by rapid decay and the Hecke counts. The conductor has zero weight. The gamma term is $O(e^{-c T})$ by the digamma expansion off zero, whose log kernel on the positive ray is $O(e^{-u/2}/(1-e^{-2u}))$ for $u\gg1$. The finitely many bad prime powers and powers at least three cost $O(e^{-c'T})$ for some $c'>0$. For squares use fixed-field Chebotarev on $\varphi(g^2)$, with error $O(x/\log^D x)$ for arbitrary fixed D. The normalized main term is
$$
 \nu_\varphi\int_0^\infty e^{-2iyv}W^{-1}w((2v-l_j)/W)\,dv
 =\tfrac12\nu_\varphi e^{-il_j y}H(Wy).
$$
Partial summation costs $O_{A,D}(T^{-D})$ on bounded y. The sign of the correction in P subtracts this prime contribution. Thus
$$
 P_{\varphi,j}(y)
 =\sum_\gamma m_\varphi(1/2+i\gamma)e^{il_j(\gamma-y)}
                H(W(\gamma-y))+O_{A,D}(T^{-D}).
$$
Equivalently one can apply bilateral explicit formulae to real and imaginary parts of the full test separately, retaining both halves.

In a fixed enlarged compact interval there are finitely many distinct ordinates. Choose disjoint fixed neighborhoods, treating coincident orders as a single signed order in each function. Outside them both responses are $O_{A,D}(W^{-D})$ for all D. Inside one only the indicated term remains up to the same error. The remote tail follows from $\sum|m_\gamma|/(1+\gamma^2)<\infty$ and rapid decay. In (E) the four phases cancel **exactly** since $l_0+l_3=l_1+l_2$. The main term in a neighborhood is
$$
          m_\chi(1/2+i\gamma)\, b_\gamma^3\,|H(W(\gamma-y))|^4 .              \tag{G}
$$
This proves (F) by $|H|\le1$ and a nearest grid point from inside the interval even at an endpoint. In a single shared window the two-factor expression $\Re(P_{\chi,0}\overline{P_{\psi,0}})$ instead gives $m_\chi b_\gamma |H|^2$. The four-factor version avoids any coincident prime labels between factors. In particular the base-simple degree-37 examples above give (G) at the mark equal to $-16,-125$ respectively for $(1,1,1,-1,0),(1,2,1,-1,0)$, with the same second value after interchanging triplets. The ordinary four-point identity prices the first factor exactly. The other three factors depend only on complete splitting.

**Transfer to (A) [implication | unchecked | universal].** For an alternative smaller output use $M=\lfloor W/(\log W)^2\rfloor$ in (B), $h=\log W/W$ and
$$
 f(z)=\min(1,(-C_T(y+hz))_+).
$$
Test $|y|\le A$ on the same grid. If all orders are nonnegative, every such tensor is $o(\sqrt m)$ in norm. At any negative atom, taking the nearest grid centre gives a diagonal entry $1+o(1)$ and off-diagonal entries $O_D((\log W)^{-D})$ for every D. To make the off-diagonal error negligible even after summing all $m^3$ entries, choose here a smooth w with $|H(t)|\ll\exp(-c|t|^{2/3})$ and **replace** $h$ by $(\log W)^2/W$ and $M$ by $\lfloor W/(\log W)^3\rfloor$. Such a w is the law of a sum of independent uniforms on $[-c_0 j^{-3/2},c_0 j^{-3/2}]$, $j\ge1$, with $c_0$ chosen so their half-lengths sum to one. Its transform is a product of sinc factors, with $\gg |t|^{2/3}$ of them bounded by $1/2$ in modulus. Fourier inversion gives the desired smooth density. Alternatively just round at threshold $1/2$ with the original parameters. In both versions at a pole there is a choice of grid centre giving (A) up to the allowed error, now with $m=W^{1-o(1)}$. Test only a fixed bounded denominator-to-depth ratio. The unknown estimate is still arithmetic, either (F)'s one-sided upper bound or a saving in the actual three-reader cost. Neither is supplied by an abstract sign pattern.

### 1.1 Signed exterior test with the actual Euler convolution

**PROVED-FULL [theorem | unchecked | class].** Fix the determinant-one even binary pair, allowing one fixed base twist in this subsection. Write $a,b,c,H$ for its two doublets, spin four and spin six, in raw function notation. Put $G=Hc$, $U=Ga$, $V=Gb$ and $Q=Hab$. The last four products and H are entire by the [spin inductions](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L168-L228). In these products twist **each** factor by the same additional character. Take a fixed $\rho=\beta+i\tau$, $1/2<\beta<1$, $d=1-\beta$ and $q\asymp X$ prime. On one coset $\psi\langle\omega\rangle$ of prime order r label additive modes by $\chi_j=\psi\omega^j$, raw coefficient multipliers by $\xi_j=\chi_j$. Restrict to nonprincipal B modes with a pole of a at $\rho$ and $H_{\xi_j}(\rho)\ne0$. Interchange the two names for the other direction. If the depth is k, then $G$ has order at least k, b order at least k and V order at least $2k$. In (1)–(3) all coordinates are zero off the chosen set. We use the coefficient convention of [Lane 2 R11 (1)](../../wave-20/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L19-L32). If $\chi(u)$ is the additive Fourier column then its factor is $\tau_-(\bar\chi)L(s,\chi)$ up to the common scalar, where the raw coefficients are multiplied by $\chi(n)$. This specifies the label even when a dual representation is used. See §4 for the guard on the conjugation convention.

Use [R9 (3), (6), (7)](ROUND9_REPORT.md#L32-L135) for $J=12$, $L_q=\sqrt{\mathrm{cond}}$, $N=X^6$, with the true root number. Denote by $\mathcal I_j$ the **real-linear** operation on a pair of theta sums which does the following.

1. Take the two ordinary split integrals at one.
2. For the missing band use the negative of the first sample minus the reflected sample (i.e. negate the **whole** defect). At each sample divide by $t_i^{2M+e}$, extrapolate with the repeated-node interpolation in R9, restore $t^{2M+e}$ and integrate on $1\le t\le(B\log X)^6$. Use the conjugate reconstruction for the other row in the real base case, or the dual row for a fixed twist.
3. Add these integrals to step 1. Divide by $L_q^s B_e(s)$ with $B_e(s)=\Gamma_{\mathbb R}(s+e)^{12}$.

All these steps, including the divisions, precede any absolute values. For the true exterior the result at $\rho$ and each fixed derivative is $V_{\xi_j}^{(i)}(\rho)+O(X^{-A})$ for any fixed A with suitable constants in the mesh. One can equivalently take the derivative after the operations in s. In the dual row use conjugate coefficients and character. At a chosen fixed base, $\Delta_\ell$ below denotes the common twisted determinant. The proof of [R9 §1.3](ROUND9_REPORT.md#L107-L131) uses only the local growth bound, inversion at the indicated probes and the split data for this conclusion.

Here is an explicit signed quantity. Write $v_0(n)$ for the Dirichlet coefficients of V before the moving twist, $m_0$ for those of $1/V$, $Z=X^l$ for a sufficiently small fixed positive l, and omit all nonunits via the characters. Set
$$
 M_{V,j}=\sum_{n\le Z}m_0(n)\xi_j(n)n^{-\rho},\qquad
 S_{V,j}=\sum_{n\le Z}v_0(n)\xi_j(n)n^{-\rho}.
$$
Define $E_j=M_{V,j}(\mathcal I_j-S_{V,j})$ at $\rho$, feeding $\mathcal I_j$ the pair built from the **outside** sum
$$
 \sum_{m_1m_2m_3\notin(N,2N)}
 H[m_1]c[m_2]b[m_3]\,\xi_j(m_1m_2m_3)
 f_e(m_1m_2m_3 t/L_q)                                                        \tag{1}
$$
and its dual. Brackets indicate raw Dirichlet coefficients. This is the unfolded expression, including prime powers. One can truncate the product index at $N(\log X)^{36}$ with power-negligible error even after the interpolation loss. No separate truncation of the three factors is needed. If desired replace $\mathcal I_j$ by $(1+\partial_s/\log X)\mathcal I_j$ at $\rho$ in E. The double zero gives the same estimate below.

We use the following consequence of [Coach 3 C1](../../coach_reviews/review_03_gpt_20261212.md#L11-L51). With the sharper exponent $\vartheta(d)=6d/(1+d)$ and exception $O(X^{\vartheta(d)+\epsilon})$ pairs, for $|u|\le l\log X/4$, let $P_j(u)$ be the sum of residues at actual poles of
$$
 b_{\xi_j}(\rho+z) (Q_{b,j}e^u)^z e^{(1+\kappa\log X)z^2}/z
$$
in its bounded box, $Q_{b,j}$ the square-root conductor of b. Write $R_j(u)=M_{b,j}P_j(u)$ using the analogous reciprocal. On B modes outside the exceptions, uniformly in u for some $\eta>0$,
$$
 E_j=-1+O(X^{-\eta}),\qquad R_j(u)=1+O(X^{-\eta}).                           \tag{2}
$$
In particular the short term in E is evaluated before summing the signed difference. For clarity, here is a direct check of the analytic input.

* For either short product $MS$ the terms through Z cancel apart from one. On a remaining sharp block of length $X^t$ the coefficients are common and bounded by $n^{-\beta+o(1)}$. We can include the longer first sharp sum for b through $X^{1-l}$, so $l+o(1)\le t\le1+o(1)$. At threshold $X^{-3\eta}$ the primitive large sieve on power k costs
$$
 X^{\max(2-(1-2d)kt,\,2dkt)+6k\eta+o(1)}.
$$
Use **either adjacent integer** around $2/t$. On $2/(k+1)\le t\le 2/k$, $k\ge2$, the better exponent before threshold losses is $\min(2-(1-2d)kt,\,2d(k+1)t)$. Its maximum is $4d(k+1)/(k+2d)$ at $t=2/(k+2d)$. Thus the worst exponent is
$$
 \vartheta(d)=6d/(1+d)<1+2d .
$$
This also bounds the short product in E. The estimate sharpens the exceptional exponent in the C1 conclusion. It does not change the size of the pole product on a specified row.
* The two vertical lines $\Re z=2,-2$ for b, subtracted upwards, give the first and reflected sums at $Q_{b,j}e^u,Q_{b,j}e^{-u}$ by the degree-two functional equation. In the first replace the weight by one through $X^{1-l}$. Truncate both at $X^{1+l}$. Shifting to real part $40/l$ for the tails or $-40/l$ for the first initial range saves $X^{-30}$ against $X^{\kappa(40/l)^2}$ and the polynomial endpoint costs. Choose $\kappa(40/l)^2<1$. Only the first weight crosses the simple kernel pole. On $1/\log X$ the weights and their dyadic variations are logarithmically bounded by Stirling and Gaussian decay. The reflected gamma numerator has no pole in this right half-plane. With $|M|\le X^{ld+o(1)}$, use maximal **fourth** moments at lengths D on the two remaining parts. The costs above $X^{-3\eta}$ are respectively
$$
 X^{4ld+12\eta+o(1)}(X^2+D^2)D^{2-4\beta},\qquad
 X^{4-8\beta+4ld+12\eta+o(1)}(X^2+D^2)D^{4\beta-2}.
$$
The first uses $X^{1-l}\ll D\ll X^{1+l}$, the second $D\ll X^{1+l}$. Both exponents are at most $4d+O(l)+12\eta+o(1)$, including the shortest dual lengths. For a fourth moment form the square with cutoff on the larger of the two factors, then use binary decomposition of that cutoff. Squared norms summed over the tree lose only log and divisor factors. Partial summation therefore gives simultaneity in u. Choose l first much smaller than $\epsilon$, then $\eta$ much smaller than $l\epsilon$. The short blocks determine $\vartheta$. The same Dirichlet estimates hold uniformly on any fixed number of right nodes within $O(1/\log X)$ of $\rho$. For a moving node use partial summation on the sharp product itself, after its exact reciprocal cancellation.

* To close the box choose each edge at imaginary displacement in $\pm[T,T+1]$. Bound the quotient $V/G$ there by $X^{C_0}$ as follows. In a disk of radius 12 centered at $2+i(\tau\pm(T+1/2))$ the two entire functions are polynomially bounded and G is bounded below at the center by its Euler series. Jensen gives $O(\log X)$ zeros through radius 9. Remove them with radius-12 Blaschke factors. The new holomorphic quotient of G by the factors has the same upper bound on the outer circle and a fixed lower bound at the center. On radius 6 its negative log is $O(\log X)$ by Harnack on radius 9. The removed factors cost a bounded integral per zero in negative log along the unit height range, even taking the maximum over the horizontal segment by using vertical distance. This proves the edge estimate with $C_0$ independent of fixed T once X is sufficiently large. Choose $\kappa(T^2-4)>C_0+30$ to discard the edges and vertical tails. The kernel pole contributes zero at a b zero. This proves (2). Applying the step $1/(T+4)$ shift annihilator to $1-R_j$ as in C1 gives the stated pole-number or pole-product alternative. This check uses no sum of absolute residues on an unbounded line.

Let $z_j$ be any complex weights on the remaining B set, e.g. the phase of the actual leading polar coefficient at each depth. Put $\mathscr F(z)_t=\sum_j z_j\zeta_r^{jt}$. For one fixed trace-zero helper $\ell$ off the conductors, set $\omega(\ell)=\zeta_r^h$, $A=\Delta_\ell\psi(\ell)$, $B=\ell^{2\rho-1}\bar\psi(\ell)$ and $T_\ell x=-A x_{\cdot+h}-B x_{\cdot-h}$. In [R8 (5)](ROUND8_REPORT.md#L121-L127) sum the unit lifts of the two doublets, subtract, take each leading coefficient and project. This gives precisely $T_\ell$ on the polar vector. Multiplying the modes by a filter commutes with this multiplier. It does not assert that (1) has the doublet Euler factor. For u and v in any two disjoint subintervals of the C1 range form
$$
 \mathscr B(u,v)=
 -\Re\left\langle T_\ell\mathscr F(z E R(u)),\,T_\ell\mathscr F(z R(v))\right\rangle ,
$$
using normalized counting measure. In particular each coefficient from (1) is multiplied, **before taking absolute values**, by the character phase in (1) and the two helper factors after expansion. Explicitly,
$$
 \mathscr B(u,v)=-\Re\sum_j |z_j|^2
 (1+|B|^2+A\bar B\zeta_r^{2jh}+\bar A B\zeta_r^{-2jh})
 E_j R_j(u)\overline{R_j(v)} .                                                \tag{3}
$$
The two cross terms are the autocorrelation at shift $2h$. By (2) this is $\|T_\ell\mathscr F(z)\|_2^2+O_\ell(X^{-\eta}\|z\|_2^2)$. In particular the main size is between $(|B|-1)^2\|z\|_2^2$ and $(|B|+1)^2\|z\|_2^2$. The same follows for probability averages on the two ranges. One helper cannot extract a power from its two translates on this statistic.

**PROVED-FULL [implication | unchecked | class].** For unit phases, a bound $\mathscr B\ll rX^{-\delta}$ with any fixed $\delta>0$ on the maximum B coset, on enough primes for the [R8 sampling and CRT argument](ROUND8_REPORT.md#L91-L180), gives the same saving on the remaining population. The two deleted sets cost $X^{\vartheta(d)+\epsilon}$ and $X^{\max(1/2+3d,6d)+o(1)}$ in total. At $\beta=.795$ their exponents before losses are $246/241\simeq1.020747$ and $1.23$. For example $a=.67$ clears both and also $8d=1.64<1+a<10d=2.05$. For this comparison the weaker published [predecessor supply](https://arxiv.org/abs/0712.1080) through $.6759$ suffices. No bound on unnormalized residues can replace the phase-normalized estimate without a separate lower bound. The calculation is a necessary size and a precise sufficient input. The arithmetic upper estimate at $.795$ remains open. See (44) for a range in which it holds.

#### A magnitude bound on genuine Laurent coefficients

**PROVED-FULL [implication | unchecked | class].** Here is a second signed consequence, which does not choose phases after looking at the coefficients. Suppose the [seed reciprocity](../../wave-20/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L28-L45) holds at order $-j$, where the seed has depth j and coefficient $c\ne0$. This is the consequence of failure of the one-sided escape bound on the indicated end. Write $N_0$ for the fixed conductor. With the sign and scaling of that identity put
$$
 R_{q,\chi}=[q^{2(s-\rho)}L(s,\chi)]_{\rho,-j},\qquad\chi\ne1\bmod q.
$$
For every $\epsilon_1>0$, on at least $\gg_{\epsilon_1} X/\log X$ primes $X\le q\le2X$, $q\equiv1\bmod N_0$,
$$
 \|R_q\|_{4/3}\ge X^{-1/2+3d/2-\epsilon_1}.                               \tag{3a}
$$
The constants may depend on the fixed seed. This is a size requirement on actual coefficients, including the cross terms from higher poles. It concerns the full nonprincipal row. It does not restrict q to the large-predecessor supply or replace the row by its B part.

Choose $0<\delta<\min(1/16,\epsilon_1/4)$. Use primes p completely split in the fixed representation, twist and $N_0$-cyclotomic fields in
$[X^{1/2-2\delta},X^{1/2-\delta}]$. Their reciprocal sum tends to a positive constant by Chebotarev. By Bombieri–Vinogradov, apart from a set with reciprocal sum $o(1)$, **every** unit cell modulo p among our q has count at least $c_0 X/(p\log X)$ for a fixed $c_0>0$. Indeed in each dyadic p range the maximum discrepancy on modulus $N_0p$ is summed with an arbitrary log saving, and one needs a discrepancy of this size to lose a cell. The estimate applies on the dyadic q interval by subtraction.

We may discard an arbitrary sufficiently small fixed proportion of the upper primes and still keep a positive reciprocal sum of p with every cell at least half this large. Otherwise for each failing p choose one cell losing at least half the lower bound. On the deleted q the sum of their cell indicators has first sum $\gg_\delta X/\log X$. Its second sum is $O_\delta(X/\log X)$ even over **all** upper primes. For two distinct p this follows by CRT and Brun–Titchmarsh at modulus $N_0pp'\le N_0X^{1-2\delta}$, then summing $1/(pp')$. Use the one-modulus bound for the diagonal. Cauchy forces too many deletions. Dyadic subdivision therefore gives some $T$ with $\gg_\delta T/\log X$ such p in $[T,2T]$.

For each p weight the retained q equally **within each unit cell**, giving every cell mass $1/(p-1)$. Each weight is $O(\log X/X)$. By reciprocity the weighted average of the scaled additive coefficient $A_q(p)$ equals that of the dual row $B_p^1(q)$, hence equals
$$
 c z_p,\qquad z_p=(2p^\rho-1-p^{2\rho-1})/(p-1).
$$
Indeed the lift to $N_0p$ of the fixed numerator at $N_0$ is averaged in full. In (5) of R8 both shifts fix that numerator since $p\equiv1\bmod N_0$. Its base coefficient is c by reciprocity at $(1,1)$, but its **higher** terms need care. The seed bracket under failure is holomorphic at $\rho$ before extraction, so at $(1,1)$ the scaled fixed dual germ has depth j, with no higher polar terms. More generally it suffices to assume the reciprocal identities through all higher orders there. The q-principal term in $A_q$ is $O(X^{-d})$ by the same averaging calculation on the seed. Since $|z_p|\gg T^{-d}$, align these averages by the phases of $c z_p$ before summation over p. The resulting nonprincipal contribution is $\gg T^{1-d}/\log X$.

For each q the Fourier scalar multiplying $R_{q,\chi}$ has modulus $q^{2\beta-1}\sqrt q/(q-1)$. On the dual side
$$
 \left(\sum_{\chi\bmod q}\left|\sum_{p}b_{q,p}\chi(p)\right|^4\right)^{1/4}
 \ll q^{1/4}\sqrt T\,(\log X)/X
$$
for the phased cell weights. Products of two sampled primes are below q and have at most two ordered representations. Hölder therefore gives
$$
 \sum_{q\ {\rm retained}}\|R_q\|_{4/3}
 \gg \frac{X^{9/4-2\beta}T^{1/2-d}}{\log^2 X}
 \ge X^{1/2+3d/2-2\delta(1/2-d)-o(1)} .
$$
Deleting the rows above the threshold in (3a) proves the assertion by contradiction. By [R9 (1)](ROUND9_REPORT.md#L9-L22), on a positive proportion one also has at most $X^{m_0-1+\epsilon_1}$ nonzero coordinates, where $m_0=\min(2,\max(10d,1/2+3d))$ when this is at least one. Thus some coordinate on each such row has size at least $X^{-1/2+3d/2-3(m_0-1)/4-2\epsilon_1}$. At $.795$ this is $X^{-.9425-2\epsilon_1}$. No independence of the phases or of the zeros enters this bound.

#### Many balanced squarefree conductors under the same failure

**PROVED-FULL [implication | unchecked | class].** The unit-lift identity gives another genuine consequence. It uses prime factors of exponent **one**. Assume the reciprocal principal parts from failed escape, seed order j and $c\ne0$ as in (3a). Fix any integer $L\ge1$ and $0<\varepsilon<1$. Put
$$
 b=\lceil8L/\varepsilon\rceil,\qquad k=2L+b+2 .
$$
For every sufficiently large X, for some $L<i\le k$, there are more than $X^{i(1-\varepsilon)}$ distinct products D of i distinct trace-zero primes in $[X,2X]$, all $1\bmod N_0$, with
$$
 {\cal M}(D)=
 D^{2\beta-1}\frac{\sqrt D}{\varphi(D)}
 \sum_{\chi\bmod D}^{*}\sum_{a\ge0}
 \frac{(3k\log X)^a}{a!}\left|[L(s,\chi)]_{\rho,-j-a}\right|
 \ \gg_{k,c}\ X^{2d(k-i)} .                                                 \tag{3b}
$$
The star requires **primitive conductor D**. Thus each such D has a primitive pole at this point of depth at least j. This lower bound does not count repeated sightings of an old twist at inflated levels. It is a necessity theorem with an index i allowed to change with X. This theorem also holds at $\beta=1/2$ **if** the same reciprocity of principal parts is given. When $2\rho-1=0$ simply use the polynomial weight space below without the duplicate constant, omitting the exponential distance argument.

Use k disjoint fixed-ratio subintervals of $[X,2X]$ for the k positions, with a positive-density prime list in each satisfying the two conditions and $\Delta_p=1$. These are obtained by Chebotarev. The involution in the projective group lifts to trace zero and the binary group is perfect, allowing the required cyclotomic congruence. A fixed base twist is trivial on a further fixed progression. For a tuple put $m=\prod p_i$. The scaled additive germ at 1 has coefficient c at $-j$ by reciprocity, since $m\equiv1\bmod N_0$. Decompose by the set I of primes on which the character is nontrivial. For $D=\prod_{i\in I}p_i$ an individual primitive term **before Laurent extraction** is
$$
 D^{2s-1}\frac{\tau_-(\bar\chi)}{\varphi(D)} L(s,\chi)
 \prod_{r\notin I}
 \frac{-\chi(p_r)-p_r^{2s-1}\bar\chi(p_r)}{p_r-1},                           \tag{3c}
$$
where $\tau_-$ is the negative-phase Gauss sum. This is the primitive Fourier coefficient at D followed by the full unit **averages** of R8 (5) at the other primes. The empty set uses the seed. All higher polar terms are included. Expanding the product, the logarithmic derivatives in the $-j$ coefficient cost at most $(2\log m)^a/a!$ against order $-j-a$. Hence each I contributes at most $C_k X^{-2d(k-|I|)}{\cal M}(D)$, and the empty term is $O_k(|c|X^{-2dk})$.

We show that the low terms $1\le|I|\le L$ cannot approximate this constant on a suitably chosen prime rectangle, **regardless of coefficient sizes**. Use normalized product counting measure. Scale the whole identity at each tuple by $\prod (p_r-1)/X^k$. The new target is c times the product of $(p_r-1)/X$, with norm bounded above and below by positive constants for fixed k and c. A low term is now in the span of the following unit product columns.

* In the coordinates of I use point masses at the specified primes, normalized to norm one.
* In every remaining coordinate p use $\alpha(p) w(p)$ where $\alpha=\chi$ or $\bar\chi$. Use an orthonormal basis for w in the complex space
$$
 {\cal W}=\operatorname{span}\{1,\ e^{(2\rho-1)t}t^a:0\le a\le H\},\qquad
 t=\log(p/X),\qquad H=\lceil C_L\log X\rceil .
$$
The basis may depend on the position. The uniform order bound follows by Jensen on the entire ten at conductor $\ll D^{10}$ using its right Euler lower bound and fixed-disk polynomial upper bound, since it cancels every pole of the doublet. Thus (3c), including its jets, really lies in this span. Remove duplicate columns, in particular for the two choices of label on a real character.

Here are details controlling the conditioning of this growing weight space. On a fixed t interval a continuous $L^2$-unit vector has supremum and derivative bounded by a polynomial in H, also for the density proportional to $e^t$. To check this divide by the exponential. One gets $P_H(t)+a e^{-(2\rho-1)t}$. The distance of the exponential from polynomials of degree H in $L^2$ is at least $(c_1/H)^{H+1}$ for some $c_1>0$. Indeed rescale to $[-1,1]$ and take the Legendre coefficient at $n=H+1$. For $e^{zt}$, $z\ne0$ fixed, Rodrigues and integration by parts give a factor $z^n/(2^n n!)$ times $\int_{-1}^1 e^{zt}(1-t^2)^n dt$. The integral divided by $\int(1-t^2)^n$ tends to one by concentration, and the latter integral is $\gg n^{-1/2}$. Hence $|a|\le(C H)^{H+1}$. Replacing that exponential by its Taylor polynomial through $3H+3$ now costs $o(1)$ even in first derivative. Apply the ordinary polynomial sup versus $L^2$ bound from Legendre polynomials and the Markov derivative bound. The fixed-field prime theorem in the preceding Chebotarev set with error saving every log power, followed by partial summation, gives equivalent discrete norms on the full prime lists. The main density there is proportional to $e^t/(\log X+t)$, uniformly comparable after normalization. These bounds also hold after any power-small relative deletion.

For each position r and each primitive nonprincipal $\nu$ of conductor at most $(2X)^{2L}$ let $M_r(\nu)$ be the maximal absolute prefix sum of $\nu(p)$ on the original list, divided by its length. Then
$$
 \sum_{\nu} M_r(\nu)^{8L}\le X^{o(1)}.                                     \tag{3d}
$$
Raise the sum to power $4L$. Products are at most $(2X)^{4L}$ and have bounded multiplicity by unique factorization. The primitive large sieve costs $O_L(X^{4L})$ times the squared coefficient norm. For a maximal prefix decompose the cutoff on the **largest prime factor** in a binary tree, with only logarithmic losses as in R9. Divide by the original list length to power $8L$. This proves (3d). Delete all primes in the k lists dividing any conductor with some $M_r>X^{-1/(16L)}$. This costs $O(X^{1/2+o(1)})$ primes by (3d). In any comparison using the remaining primes, a nonprincipal product character on a free position reduces to a primitive one supported on the fixed positions. Its conductor survived this deletion. It has exactly the same evaluations there since the lists are disjoint. By partial summation every full-list average against a product of two continuous normalized weights, also allowing $(p-1)/X$, is bounded by $(\log X)^{O(1)} M_r$ before deletion.

In each remaining list take an independent Bernoulli sample of expected size $n=X^{\varepsilon/2}$. With probability tending to one all sample sizes are $(1+o(1))n$. All the weighted averages just considered differ from their post-deletion values by $O(X^{-\varepsilon/5})$, allowing log factors. Indeed use a continuous orthonormal basis and the bounded independent variable variance inequality with expected sample size n. Only polynomially many entries occur, including the principal Gram. The bound extends to arbitrary weight unit vectors by summing the basis entries with log losses. The empirical Gram remains uniformly invertible, so one can use the promised discrete orthonormal basis. Thus each nonprincipal free-coordinate inner product is bounded by
$$
 (\log X)^{O(1)}(M_r(\nu)+X^{-\varepsilon/5})=o(1)
$$
with a power saving. For a principal comparison the unit-column bound is one.

For clarity, consider a fixed column and sum its absolute inner products with all the others. With the same fixed tuple and underlying character up to conjugacy, orthogonality holds for identical choices of free characters and different basis entries. If some free label differs, at least one nonprincipal comparison occurs, sufficient against the $O_k((\log X)^{O(k)})$ possibilities. Incompatible point masses have zero product. Otherwise, when the underlying primitive characters differ even up to conjugacy, at least $k-2L$ free positions give nonprincipal comparisons. Use b of them and Hölder to sum the product over the other columns. At each such position the sum of b-th powers is $X^{o(1)}$. Indeed fixing the signs of the characters and the index sets, the primitive reduction of the quotient with a fixed character determines the other primitive character uniquely, hence its conductor and fixed primes. Basis choices cost only log powers. Use (3d) and $b\ge8L$. The sample error to power b costs at most
$$
 X^{(1+\varepsilon/2)L-\varepsilon b/5+o(1)}=o(1),
$$
since there are $O_k(n^L X^L)$ choices of fixed tuples and primitive characters up to a constant. The remaining free comparisons give a power saving. All fixed-coordinate factors cost at most one by Cauchy. This proves that the off-diagonal row sums are $o(1)$. The same proof works against the normalized target as one extra column with no fixed coordinates and principal character. Its own row also has off-diagonal sum $o(1)$. The joint Gram therefore has least eigenvalue $1-o(1)$, so the target cannot be approximated in norm by the low terms to less than half its norm.

Finally suppose for every $L<i\le k$ at most $X^{i(1-\varepsilon)}$ conductors attain (3b) with a sufficiently small fixed implicit constant. Each such conductor corresponds to at most one subtuple by the separate prime positions. Its inclusion probability is $X^{-i(1-\varepsilon/2)+o(1)}$. With probability tending to one **none** occurs on the sampled rectangle. By (3c) the entire sum of the remaining high terms, even with the scale factor at most $2^k$, can be made smaller than a quarter of the target norm. The empty term tends to zero. This contradicts the joint Gram bound and proves (3b). The exponent is a lower count of distinct conductors. It does not supply $X^a$ primitive frequencies per conductor.

#### A condition on the whole translated correlation, with no support oracle

**PROVED-FULL [implication | unchecked | class].** The mask in (3) is useful for lower bounds. Here is a test whose **input** does not use it. Take all nonprincipal rows of one coset. Use $R_j^\circ(u)$ defined by the full vertical-line difference in the C1 argument multiplied by $M_{b,j}$ (infinite vertical lines, using the reflected series on the left). Thus a kernel contribution at zero is retained on a general row. Both lines are evaluable by absolute convergence after reflection. Their tails give arbitrary power accuracy. Define
$$
 c_j=-\Re\left[
 \frac{|A\zeta_r^{jh}+B\zeta_r^{-jh}|^2}{(|B|+1)^2}
 E_j R_j^\circ(u)\overline{R_j^\circ(v)}
 \right],\qquad
 f(x)=\frac1r\sum_j c_j\zeta_r^{jx},\qquad
 {\cal Y}_{i_1 i_2 i_3}=f(i_1+i_2+i_3),                                      \tag{3e}
$$
with zero at the principal row. Use both exterior Euler lists in E and any fixed choice of disjoint positive split ranges as in (3). The real part in the frequency weights can equivalently be taken by symmetrizing a correlation with its conjugate reversal **after** translation. Thus the same f supplies all the entries. It can be evaluated without deciding any twisted pole. The weights are polynomially bounded in X on all rows by the vertical-line estimates, (1), its power-accurate reconstruction and fixed-strip bounds for V. On each retained B row one has $c_j\ge c_*>0$ for large X by (2), where $c_*$ depends on the fixed data including the helper. In particular the lower bound is uniform in the row. On these rows $R^\circ$ and R differ by the discarded edge terms.

Take $r>X^{a_0}$, $a_0>0$, and $0<\delta<a_0$. Suppose estimates on enough primes for the R8 argument provide, on each required **whole** coset, with $s_0=rX^{-\delta}$,
$$
 {\cal Y}=Z+G_0+E_0,\quad
 2^{b_0}Z\ \text{Gaussian integral},\quad G_0\in2^Q\mathbb Z[i],\quad
 b_0=O(Q),\quad Q/\log X\to\infty,\quad
 \|E_0\|_F=o(\sqrt{r s_0}),\quad\mathrm{sr}_{\mathbb C}Z=o(s_0).               \tag{3f}
$$
Then there are fewer than $s_0$ retained B modes, so the same coset saving follows. A sufficient pair-dimension estimate is $\sum P_j^{2/3}=o(s_0)$. The point of (3f) is that the high and low errors are on the **physical translation** array. There is no congruence assertion about a transcendental residue.

Indeed apply the unnormalized Fourier transform (negative exponent) on each of the three legs. The target is $r^2\operatorname{diag}(c_j)$ and the error norm is multiplied by $r^{3/2}$. Suppose there were $m=\lceil s_0\rceil$ detected rows. Restrict all legs to the same m labels at the chosen complex embedding. After archimedean normalization by $r^2$ the error is $o(\sqrt m)$. The diagonal entries are bounded above and bounded away from zero by (2). Repeat the signed-subset proof of (A) on this block. The diagonal signs in a contraction now have magnitudes in a fixed compact subinterval of $(0,\infty)$. The chosen minors after normalization are at least $\exp(-O(k))$ by the same singular-value argument. The off-diagonal comparison and nonsingularity are unchanged.

For the determinant comparison use the **unnormalized** entries in $K=\mathbb Q(i,\zeta_r)$. The Fourier entries are integral in K. The same low-rank polynomial bound and divisibilities make the nonzero determinant a member of $2^{\lceil cQkL\rceil}{\cal O}_K$ for fixed $c>0$. At every embedding, entries of the transformed $Z+G_0$ are polynomially bounded in X. Indeed before transformation the sum is Gaussian dyadic and polynomially bounded by (3e) and the norm error. Its conjugates have the same absolute values. At an embedding the Fourier entries still have modulus one. This argument needs no control of the individual summands or of the detected set in other embeddings. Every evaluated minor is at most $\exp(O(k\log X))$ and the determinant at most $\exp(O(kL\log X))$ by Hadamard and $\log L=O(k)$. Taking the norm contradicts $Q/\log X\to\infty$. No degree factor is lost. This proves the test and also explains why a single-embedding entry estimate **without** the Gaussian dyadic pullback would not justify it.

### 1.2 Sharp power for common Euler products with finite moving tests

**PROVED-FULL [theorem | unchecked | class].** Take the real determinant-one 41959 pair before twisting. Fix $2/3<\beta\le5/6$, any fixed ordinate, any fixed jet order $h_0\ge2$, any finite list of positive splits including one and **any fixed** mesh constant K in [R9 §1.3](ROUND9_REPORT.md#L107-L131). Put
$$
 m=\min(2,10d),\quad x=\log X,\quad P=41959,\quad N_0=P^2 .
$$
For each sufficiently large X there are common real Euler factors, shared by all twists in that array, with the following properties.

1. Leave all factors below $X^{5-o(1)}$ genuine, including the bad prime. At every other prime use determinant-one pairs $1-tT+T^2$, $t\in[-2,2]$, in the two doublets, spin four and six. Use the literal products $G=Hc$, $Q=Hab$, $U=Ga$, $V=Gb$, so $UVH=QG^2$. Both the coefficients and their reciprocals (coefficients of the reciprocal series) satisfy the ordinary divisor bound. On the entire changed set $\mathcal P_X$ one has $\sum_{p\in\mathcal P_X}(\log p)^B/p=o(1)$ for every fixed B.
2. On all but $o(X/\log X)$ primes $X\le q\le 2X$ take $X^{m-1-o(1)}$ distinct nonprincipal characters. For any preassigned prime divisor $r\mid q-1$ of polynomial size the selection can include $\min(r,X^{m-1})X^{-o(1)}$ in **one** order-r coset. At $\rho$ the orders of $(a,b,c,H,G,Q,U,V)$ on the selected rows are
$$
                 (-1,1,1,0,1,0,0,2).
$$
At $\lambda_\chi=\rho+\Delta_\chi$, with $0<|\Delta_\chi|\le X^{-2\eta}$ for a sufficiently small fixed $\eta>0$, interchange a with b and U with V. Add the finite auxiliary clusters in (9b) below. Reflect all divisors across the critical line and impose conjugate data on conjugate characters. Count the rows bearing the specified $\rho$ data, adjoining their conjugates as needed. The same prescriptions can be made on a further family using a fixed base twist. There are no other doublet poles on these rows in $\Re s>0$.
3. At these nodes and their reflections the completed continuations obey the functional equations **on jets** through $h_0$ with the true conductor, root number and gamma factors. Use the regularized jets at poles. For G, Q, U and V the reflected split expressions [R9 (3)](ROUND9_REPORT.md#L34-L46) at every indicated split give exactly those completed Euler jets. Their separate theta values at all the moving samples **and reciprocal samples** agree exactly with the true theta values. Thus the inversion defects vanish there. The genuine helper lift identities hold meromorphically. The signed exterior tests (1)–(3) apply with power accuracy on a smaller symmetric C1 interval. At the two primary zeros even the signed residue averages (9a) agree **exactly** with the specified Dirichlet sums for any preassigned fixed number of separated positive split ranges there.
4. There is also a simple untwisted seed pole with unit residue in modulus. Both reciprocal identities (9c) for **all** the indicated small rational rays hold exactly. This includes all fixed squarefree helpers away from the bad prime eventually. It prices magnitudes as well as phases.
5. In version A the six H is genuine everywhere. Every primitive Dirichlet twist of each adjusted factor continues meromorphically through the plane, with the standard trivial zeros, prescribed divisors and finite order in every fixed vertical strip. In particular G, Q, U and V continue to entire functions. In version B all four raw series can change, but outside $O(X^{m+o(1)})$ primes **all** local factors together come from a single genuine binary class at each prime, including every power. In the distant tail only central sign changes are used. Continuation is asserted on $\Re s>0$, where G, Q, U and V are holomorphic. H has the genuine jets on the selected rows and exponentially accurate theta and split data there. A primitive Dirichlet twist here uses the character extended by zero on nonunits. For the marked moving families this convention agrees on the initial segment with the genuine twist, also at P.

**Upper bound.** With the common degree-ten split equation for a value zero and the indicated coefficient and inverse bounds, the total population is at most $X^{m+o(1)}$. Apply the [R9 (1)](ROUND9_REPORT.md#L9-L22) proof to the split at one. For clarity about the difference of kernels, normalize the two split integrals by the forward completion factor. For the forward sum at $n/L_q\ll1$ the omitted integral from zero to one costs $O((n/L_q)^{\beta-o(1)})$ relative to the main $n^{-\rho}$ weight, by the residue expansion of $f_e$. On a block $n\asymp X^t$, $t\le5-\lambda_0$ for an arbitrarily small reciprocal length exponent $\lambda_0>0$, the **absolute** error per coefficient and dyadic variation are $O(X^{-5\beta+o(1)})$. After multiplying by the trivial reciprocal bound $X^{\lambda_0 d+o(1)}$, maximal second moments cost at most
$$
 X^{-10\beta+2\lambda_0 d+o(1)}(X^2+X^t)X^t\le X^{10d+O(\lambda_0)+o(1)} .
$$
The dual sum and transition use the same bounds as R9, the initial sharp product uses the same powers. Let $\lambda_0$ decrease to zero. All estimates are uniform for X-dependent Euler data here. Markov gives the matching maximal-coset exponent for almost all q. This proves sharpness **in power**, including $r X^{-o(1)}$ at $.795$, for these specified tests.

**Scope.** This is a triangular array. There is no claim of an Artin representation, a common choice for all X, conductor-uniform polynomial growth, a global functional equation or full inter-level reciprocity. The signed tests do not impose the C1 contour proof on the entire box of the model. In particular they do not identify two functions of the split variable on an open interval. The failure at one repeated prime is given below. The theorem identifies the amount of information retained even after Euler unfolding. It leaves open estimates using the full arithmetic or analytic hypotheses.

#### Prime sampling for the linear responses

We give details since an integer sampling lemma would leave a gap in this construction. Put $b_0=5$ or 6, $N=X^{b_0}$. Use primes in a smooth probability bump centered at $Y=NX^{o(1)}$ of width $Y X^{-o(1)}$, with weights proportional to $\log p$ times the bump. The fixed nonnegative smooth profile has nonzero integral and compact support, and its dilates stay within $[Y/2,2Y]$. All subpower widths and centers used below are bounded by fixed envelopes $\exp(O(\log X/\log\log X))$ and their reciprocals. The normalizer is comparable to the width by the fixed-field prime theorem used for (10) below.

After deleting $o(X/\log X)$ whole moduli, uniformly over these bumps let $\widehat\mu(\nu)$ be the average of $\nu(p)$. On the remaining prime moduli,
$$
 \sum_{q,\ \nu\bmod q}^{\rm nonprincipal}|\widehat\mu(\nu)|=o(1),\qquad
 \sum_{q\ne q'}\sum_{\chi,\chi'}^{\rm nonprincipal}
 |\widehat\mu(\chi\overline{\chi'})|^2=o(1) .                                \tag{4}
$$
Both errors save a power. For a direct proof take $c_0=1/32$. For primitive Dirichlet functions of conductor $R\asymp X$ or $R\asymp X^2$, height $\le X^{o(1)}$ and real part at least $1-u$, $0\le u\le1/2$, the zero count summed over all such conductors is
$$
 \ll_\epsilon R^{5u+\epsilon},\qquad
 \ll_\epsilon R^{5u-c_0^2+\epsilon}\quad(c_0\le u\le1/2).                     \tag{5}
$$
Here and below the conductor is in a fixed ratio range around R. To see (5), split the degree-one completed function at square-root length using the smooth $e^{z^2}/z$ contour. For arbitrarily small fixed $\alpha>0$ cut at $R^{1/2+\alpha}$. Multiply by the common reciprocal polynomial at the zero through $R^\alpha$ and first replace the initial weight through $R^{1/2-\alpha}$ by one. The first kernel without gamma in the forward integral has an arbitrarily small power error there by shifting left, and both tails have this error by shifting right. The dual gamma ratio is holomorphic to the right of the small positive line and has subpower bounds there and on each fixed positive line at the indicated heights. On dyadic $n\asymp R^t\le R^{1/2+\alpha}$ the dual factor $R^{1/2-\sigma}n^{\sigma-1}\ll R^{O(\alpha)}n^{-\sigma}$ for $\sigma\ge1/2$. Dyadic variations, including $n^{-i\gamma}$, cost another subpower. Above the sharp initial range use the trivial reciprocal bound $R^{O(\alpha)}$ and the powers on transition blocks below. For the **short** dual lengths retain the extra factor $R^{-(1/2-t)(2\sigma-1)}$ or power the corresponding maximal partial sums. The sharp product starts at $R^\alpha$ after cancellation.

More explicitly, on every block with $t\ge\alpha+o(1)$ power by $k=\lceil2/t\rceil$ or, for the second estimate, by $\lceil(2-c_0/2)/t\rceil$. The powers cost
$$
 R^{\max(2-(1-2u)kt,\,2ukt)+o(1)}
$$
apart from the following endpoint losses. On transition blocks $k=O(1)$, hence $O(\alpha)$ in the exponent suffices. On the dual blocks use the factor just displayed and the reciprocal bound, or take $\alpha$ in the reciprocal much smaller than the **separate** small-length cutoff as described next. The maximal sums follow by binary partition of the largest factor in a product, using the divisor bound, as in [R9 §1.2](ROUND9_REPORT.md#L91-L104). This allows each character to choose its own ordinate and real part. On $t<\alpha_0$ the dual is negligible by the trivial bound $R^{1/2-\sigma+\alpha_0\sigma+O(\alpha)}$ if $\sigma\ge.55$, taking $\alpha_0=.01$ and $\alpha$ sufficiently small. When $1/2\le\sigma<.55$ the total $R^{2+o(1)}$ suffices. On the remaining dual blocks $k$ is bounded independently of $\alpha$. On the sharp first product there is no reciprocal loss. Thus the first choice has $2\le kt\le 5/2+O(\alpha)$, and the second has $2-c_0/2\le kt\le 5/2-c_0/2+O(\alpha)$. In the latter case the two exponents are at most $4u+c_0/2$ and $5u-c_0u$ up to $O(\alpha)$. A character contributes at most $R^{o(1)}$ zeros by the ordinary zero count. This proves (5), with an arbitrarily small loss. The usual limiting interpretation of a dyadic endpoint changes nothing.

Delete both prime factors of any relevant conductor with a zero of real part above $1-c_0$ through a sufficiently large subpower height. The cost is $X^{10c_0+o(1)}$ up to arbitrarily small fixed losses. The smooth explicit formula for $\sum\Lambda(n)\nu(n)$ gives per zero an average contribution $O(Y^{\sigma-1})$ through the chosen height. For precision, for any fixed small loss one may instead take height $X^\delta$ with $\delta$ sufficiently small depending on it. The proof of (5) then uses $\alpha$ fixed first, the maximal variations gain $O(\delta)$ in each bounded power, and the number of zeros per character is $X^{\delta+o(1)}$. Repeated integration by parts of the bump makes the remaining sum $O(X^{-20})$. Equivalently use the diagonal choice of these fixed losses. In applying the explicit formula pair a near-zero trivial factor with its elementary term, or use a compactly supported bump away from zero, whose Mellin transform is entire. The prime-power removal costs $Y^{-1/2+o(1)}$ per character. Zeros left of $1/2$ contribute the same size up to the chosen small loss. For the first sum use (5) at $R\asymp X$ and integrate $Y^{-u}$ against the count for $u\ge c_0$. For the second, each primitive product of distinct prime conductors occurs at most twice. Cauchy on the zeros of each character costs $X^{o(1)}$ or the small fixed height loss. Now use $R\asymp X^2$ and $Y^{-2u}$. The strict margin in (5) covers both errors at **$b_0=5$**. The deletion is independent of the chosen bump. This proves (4).

Let $v_q$ be independent uniform **units**, $F_q(v_q)$ real centered functions and $\mathcal N(F)=\mathbb E|\sum F_q(v_q)|$. On the prime sample,
$$
 X^{-o(1)}\mathcal N(F)\ \le\ \mathbb E_\mu\left|\sum F_q(p)\right|
 \ \le\ X^{o(1)}\mathcal N(F).                                                \tag{6}
$$
First, (4) gives near-isometry of the second moment on all centered coordinate sums plus a constant. In each q-block the Gram error is bounded by the first sum by translation on the character group, and between blocks by the Frobenius norm from the second sum. For fourth moments of nonnegative expressions one can dominate the prime measure by the integer bump at cost $O(\log X)$. Extend each variable by zero off units. At up to four distinct primes the integer law agrees with independent full residues up to $O_A(X^{-A})$ in total variation by smooth summation, since the product modulus is $O(X^4)$. Scale to $\mathcal N(F)=1$, so $\max|F_q|\le q-1$ by conditioning. All such negligible errors are then harmless.

Here are the truncation details. Write $\varepsilon=(\log X)^{-6}$, $Y_q=F_q1_{|F_q|\le t}$, $Z_q=F_q-Y_q$ and $A_1=\sum\mathbb E|Z_q|$, $P_1=\sum\Pr(Z_q\ne0)$, $S^2=\sum\mathbb E Y_q^2$ in the independent unit law. Choose t with $\sum\mathbb E\min(F_q^2/t^2,1)=\varepsilon$, or zero when the total support probability is smaller. Thus $P_1\le\varepsilon$, $A_1\ge tP_1$, $S^2=t^2(\varepsilon-P_1)$ and $\sum|\mathbb E Y_q|\le A_1$. The independent norm is at most $2A_1+S$. It also dominates $A_1+t$ up to log powers by the following same lower-bound argument with the independent law. In the prime law the large mass before collisions is $(1+o(1))A_1$ by the first sum in (4), applied to nonnegative one-coordinate functions. The loss from collisions is $\ll(\log X)P_1 A_1$ using integer domination on two coordinates. The small terms on single-large events cost $\ll(\log X)P_1(A_1+S)$ using three coordinates and Cauchy conditional on the specified large entry. Factors $1-1/q$ from the full-residue law only decrease the individual probabilities, absolute means and second moments. Since $P_1 S\le\sqrt\varepsilon A_1$, this suffices if $A_1\ge t\varepsilon^3$, including the zero-threshold case. Otherwise $P_1<\varepsilon^3$. The small sum has prime second moment $\gg\varepsilon t^2$ by near-isometry and independent variance at least $S^2-A_1^2$. Its fourth moment is $\ll(\log X)\varepsilon t^4$ by integer domination and centering the four-coordinate expansion. Interpolating gives first moment $\gg\varepsilon t/\sqrt{\log X}$ before subtracting the large terms. The matching upper bound up to log powers follows from the same one-coordinate estimate and near-isometry on the small sum. This proves (6). Complex estimates follow on real and imaginary parts.

#### Moving kernels with the Euler factor still present

Use a prime window $|\log(p/N)|\le C/h$ where $h=b_0\log\log X/R$, $R=J(\lceil K\log X\rceil+1)$ and $J=2b_0$. The moving arguments are $t_i=\exp((-3R+i)h)$ for $0\le i<R$. In each window independently vary the trace of one unitary pair, initially zero. If its real variation at p is $x_p$, the exact first response for a channel with baseline Dirichlet coefficients $A_n$ at index $p n$ is $x_p A_n$ when $p\nmid n$. In the linear map use all n. Terms that this idealization changes or misses have at least two window-prime factors with multiplicity. For all theta and split kernels in that window their aggregate is $O(\exp(-X^{c_1}))$ for some fixed $c_1>0$, by the large-argument decay in [R9 (6)](ROUND9_REPORT.md#L107-L130) and the divisor bounds. This is an expansion in actual prime factors before any absolute-value estimate.

We impose the two halves of each split separately. For each raw character use the kernels
$$
 f_e(ut_i),\quad f_e(u/t_i),\qquad
 W_{s;y}(u)=\int_y^\infty f_e(ut)t^s\,dt/t .
$$
Include both y and its reciprocal in the fixed list of lower limits. Include the right and left s nodes, their conjugates, and the desired derivatives. Merge duplicates and use Newton divided differences with repeated nodes within each cluster tending to a common point, e.g. $\rho$ and $\lambda$ each with multiplicity $h_0+1$. This is an invertible basis for the jets at finite X and tends to ordinary divided derivatives. Require the natural conjugacies of rows. No root numbers need to be absorbed into a character large sieve for this step.

For data b in these coordinates write
$$
 \mathcal D(b)=\|b\|_2+\max_q\|b_q\|_1.
$$
The real linear response of the prime cube $|x_p|\le1$ contains the ball
$$
 \mathcal D(b)\le N X^{-o(1)}.                                                \tag{7}
$$
The subpower factor can be fixed uniformly for every permitted row selection. Here is a proof. Pair with an arbitrary real linear functional on the data, symmetrized with its conjugate. For each kernel the corresponding character polynomials have coefficients $w_{q,\chi}$ and are centered. Let D be the sum of their independent first norms $\mathcal N$, with the parities separated. The dual pairing is $\ll D\mathcal D(b)$ by [R9 (5)](ROUND9_REPORT.md#L73-L82). Directly, with constant truncation parameter, the small components cost their combined $L^2$ norm times $\|b\|_2$ by Bessel, and each Fourier coefficient of a large component costs at most its first moment. Both contributions are $O(\mathcal N)$ times the corresponding data norm. Coordinatewise multiplication by bounded scalars costs an absolute constant in $\mathcal N$ by symmetrization with an independent copy and contraction for independent signs. Independent unit translations are isometries and parity projection is a contraction.

Let $F(y,v)$ be the real dual response at $p=N e^y$ with the residues replaced by independent $v_q$. We first give the proof for common nodes and a single unshifted base. The linearized kernel is summed over $n\ge1$ against $A_n\chi(n)$ with argument $e^y nN/L_q$ and character $\chi(v_q)$. Take the Fourier integral in y of $e^{2y}F(y,v)$ with factor $e^{iuy}$, writing $z=2+iu$. After parity projection, the common factor on each character is
$$
 B_e(z)(L_q/N)^z L_A(z,\chi).                                                \tag{8}
$$
This includes the Euler convolution by all n. On this line multiplication by $L_A$ and by $1/L_A$ costs a bounded factor in the independent norm. Indeed both are absolutely convergent sums of translations $v_q\mapsto nv_q$, zeroing coordinates at $q\mid n$, with total absolute coefficient mass bounded by $\zeta(2)^J$. Dilation and its inverse cost a constant by coordinate contraction. For $|u|\le 4\pi/h+O(1)$ the inverse gamma product costs $\exp(O(1/h))=X^{o(1)}$ by Stirling.

After division, the moving kernels give $t_i^{\mp z}$, hence distinct integer Fourier harmonics with period $2\pi/h$ in u. Their scalar moduli and inverses are at most powers of $\log X$. The other kernels give the indicated divided differences in s of $y_0^{s-z}/(z-s)$ for fixed split $y_0$. Take the difference at u and $u+2\pi/h$ on a fixed bounded interval. It kills **both moving lattices** exactly. The translated fixed family tends uniformly to zero there. The untranslated fixed family tends to independent functions by distinct exponentials and triangular principal parts at the distinct limiting nodes. Indeed a relation analytically continues in z, and ordering the real exponents along the positive ray first separates distinct bases, then principal parts separate the derivatives. Thus a fixed nonsingular evaluation minor extracts these coefficients with uniformly bounded inverse. Subtract them and integrate against each harmonic on a period. These operations recover all the polynomials counted in D at total cost $\exp(O(1/h))$ in the largest transform norm. Conjugate terms from the real pairing are already included in the symmetrized representation.

On the lines $\Re z=2\pm1/2$ the same absolute Euler estimates and gamma decay, including an extra factor z, give
$$
 \mathcal N(e^{2y}F)+\mathcal N(\partial_y(e^{2y}F))
 \ll (\log X)^{O(1)} e^{-|y|/2}D.
$$
All the divided differences are uniformly bounded there by the integral formula for divided derivatives. Thus the transform tails beyond $|y|\le C/(2h)$ can be absorbed by taking C large, after paying the preceding inverse cost. Some node in this interval has $\mathcal N(F)\ge X^{-o(1)}D$, and $\mathcal N(\partial_y F)\le X^{o(1)}D$ throughout the larger window. Apply (6) in a sufficiently narrow subpower bump at this node, first freezing y. Integrate the derivative bound under that same law to unfreeze it, using the upper bound in (6) at every intermediate y. The loss can be made less than half the lower bound with width $\exp(-C'/h)$ in log scale for fixed large $C'$. The normalization and the maximum prime weight give
$$
 \sum_p |F(\log(p/N),p)|\ge N X^{-o(1)}D .
$$
Convex separation proves (7). There is a continuous right inverse on any smaller closed concentric ball. For example choose the unique minimum Euclidean norm lift in the compact cube. Continuity on the interior follows by convex mixing with a lift of a slightly extended displacement, and compactness. This also lets us handle the very small nonlinear terms without rounding.

Several fixed bases can be imposed at once. We use $1,\xi_0,\bar\xi_0$ as below. In (4)–(6) one can condition the prime on any single fixed unit class modulo $N_0$, expanding its indicator in characters of that group. Each nonprincipal moving character or product acquires one fixed twist, with primitive conductor still comparable to X or $X^2$. Each primitive product occurs with bounded multiplicity. The fixed-class normalizer has the required asymptotic by the fixed-compositum short interval result used below in (10). There are only finitely many classes. Integer domination in (6) loses another fixed factor. Thus the prime estimates also apply on a prescribed fixed unit class.

Use $N_0$-unit variable $v_0$ and project the dual response in it onto each fixed character **before** Mellin inversion. This separates the three systems, including the two conjugate ones. In the norm take the average over $v_0$ of the independent first norms in the moving unit variables. Each projection costs at most a fixed factor. For a fixed base the coefficients in (8) now include that base twist on n. Its modulus is at most one, and its conductor and parity are fixed. The Euler-series inverse estimate and the contraction by the scale factor still hold. All upper bounds used in unfreezing hold also for a fixed $v_0$. The lower bound selects a single such class. This proves the assertion for the joint system.

There is one uniformity issue for a **row-dependent** gap. The other supplementary nodes tend to $\rho$ or its conjugate and reflections, but are independent of the row. At $\rho$ and $\lambda_\chi$ use divided differences of the two consecutive groups of $h_0+1$ nodes, starting with the $\rho$ group. Adjoin the divided derivatives at $\rho$ of orders $2h_0+2,\ldots,D_0$ for a sufficiently large fixed $D_0$. For an analytic kernel the resulting $D_0+1$ coordinates are, up to remainders, an invertible matrix $I+O_{D_0}(|\Delta_\chi|)$ on the Taylor coefficients at $\rho$ through $D_0$. Indeed for order j the divided difference of $(s-\rho)^l$ is zero for $l<j$, one for $l=j$, and bounded by $\binom lj|\Delta_\chi|^{l-j}$ otherwise. The remainder costs
$$
                  O_{D_0}(|\Delta_\chi|^{D_0-2h_0})
$$
times the bound on a fixed small circle by the Cauchy formula. Use the inverse matrix, then merge this surrogate Taylor cluster with the supplementary clusters via ordinary contiguous Newton differences. Within supplementary clusters use their own actual divided differences first. Between clusters the denominators are $\gg1/\log X$, so this step costs at most fixed powers of the log. When needed at the reflected nodes use the reflected germs, including derivatives of their true completion factors. The inverse changes from the final coordinates back to data on the common nodes have bounded or log-power norm by Newton evaluation. These operations apply to data, to the actual linear maps and to their small errors.

All kernel bounds on the small circles are polynomial with an exponent independent of $D_0$ by absolute summation and the small-argument log bound. The same is true of the target product germs on the primary cluster, which are polynomials times H and fixed completion multipliers. Use a circle disjoint from the gamma poles. Their auxiliary continuation for this estimate uses their **own** germ even when another cluster is inside the circle. Thus by increasing $D_0$ the perturbation can be made $O(X^{-100})$ per column and on the targets, including the polynomial number of entries and log losses. This choice precedes the large-X limit. Apply the common-node support argument just proved. On D equal to one, the coefficients of each dual character polynomial are bounded by a constant by conditioning on one coordinate. Hence the perturbation of its total support function is negligible, uniformly even if different gaps are chosen after the prime set. This proves (7) with these additional coordinates. It avoids a division by a possibly arbitrarily small gap.

#### Sparse windows and genuine class directions

The proof of (7) allows thinning at probability $\pi_X=\exp(-\sqrt{\log X})$. This is useful in **both** versions. We give the precise variant. A window uses one finite family of real trace directions at each prime. In the continuous version use one type of prime with independent trace variables for the two designated channels, as described below. In the class version use either of two types with probability $1/2$ each on the thinned primes. In the order $(a,b,c,H)$ use the four genuine trace columns
$$
 v_1=(2,2,4,6),\quad v_2=(1,1,-1,0),\quad
 v_3=(\phi,\phi',1,-1),\quad v_4=(\phi',\phi,1,-1),
 \qquad \phi,\phi'=(1\pm\sqrt5)/2 .
$$
Take the classes with those traces and all their genuine eigenvalues. The central negatives are also classes. Write each local polynomial as a product over determinant-one pairs. For the scalar variable $-1\le x_p\le1$ replace every pair trace t by $x_p t$. The two endpoints give genuine full classes **at all prime powers**. The first window uses types 1 and 2 and the second uses 3 and 4. On $(G,Q)$ the first two columns are $(10,10),(-1,2)$, and the last two vanish. On $(U,V)$ the last two are $(\phi,\phi'),(\phi',\phi)$. Both two-by-two controls are invertible. Here Q has degree ten and square-root conductor $P^4q^5$ in the untwisted 41959 base, with $P=41959$.

To see why a thinning works uniformly, first use **genuine** coefficients in the responses for all n. Changing this choice at the thinned primes and beyond only changes the same-window maps by $O(\exp(-X^{c_1}))$ on the unit cube. In the two-channel dual problem, sum the absolute responses in the chosen coordinates. In expectation the sum is at least $\pi_X N X^{-o(1)}D$, now with D summed over both channels. For the class case first sum the two absolute linear combinations at the **same** prime, using invertibility to lower-bound the result by a constant times the separate absolute values. Then use (7). On $D=1$ each contribution is at most $X^{2+o(1)}$ by the Fourier coefficient bound, divisor bounds, the subpower effective n range and the divided-difference integral. For clarity the Fourier coefficient bound here follows by conditioning on one coordinate in the independent first norm, then Fourier inversion on its unit group. The probability of losing half the expectation is at most $\exp(-X^{b_0-2-o(1)})$ by the bounded independent variable lower-tail inequality. Take a net of radius $X^{-6}$ in D on the conjugacy-compatible dual for **all** nonprincipal nonreal rows, of dimension $X^{2+o(1)}$. The volume bound and the same absolute contribution bound extend the estimate to the full sphere. Subsets of rows are included by zero extension. By Markov the number of chosen primes and the weighted sums $\sum (\log p)^B/p$ can simultaneously be kept below $\exp(\sqrt{\log X}/2)$ times their expectations for the counts and the two weighted sums with $B=0,\lfloor(\log X)^{1/4}\rfloor$. Thus the weighted bounds tend to zero for every fixed B. Thus (7) remains true with subpower losses. The two windows together contribute $o(1)$ to $\sum_{p\ {\rm changed}}(\log p)^B/p$ for any fixed B. In fact one can use the elementary bound $\sum_{p\ {\rm in\ windows}}1/p=O(1+\log X)$ before thinning.

#### Primary germs

At each selected right-hand pair write $\lambda=\rho+\Delta$, allowing a row-specific complex $0<|\Delta|\le X^{-2\eta}$ respecting conjugacy, and write $s$ for the raw variable. Set $A=1+\kappa\log X$ and prescribe analytic or Laurent jets from the germs
$$
 \begin{split}
 b_\chi(s)&=t_\chi (s-\rho)/(s-\lambda),&
 t_\chi&=[M_{b,\chi}(\rho)Q_{b,\chi}^{\Delta} e^{A\Delta^2}]^{-1},\\
 a_\chi(s)&=u_\chi (s-\lambda)/(s-\rho),&
 u_\chi&=1/M_{a,\chi}(\rho),\\
 c_\chi(s)&=(s-\rho)(s-\lambda).
 \end{split}                                                               \tag{9}
$$
Here M uses the genuine initial coefficients. At a real node use conjugate data on conjugate rows. In (9) and (9b) the character subscript is the raw twisting character, with fixed twist included as appropriate. Otherwise select at most one of a conjugate pair for the right-hand $\rho$ prescription and impose the conjugate at $\bar\rho$ on the other. Drop real characters. Supply the reflected germs using the **actual** local functional equation multipliers for the corresponding factors. For c this multiplier is the ten divided by the six. The multipliers multiply correctly in each product by Artin formalism. Prescribe enough regularized derivatives, e.g. $h_0+4$, to give all claimed product jets. The desired G, Q, U, V are H times, respectively,
$$
 (s-\rho)(s-\lambda),\quad u_\chi t_\chi,\quad
 u_\chi(s-\lambda)^2,\quad t_\chi(s-\rho)^2 .
$$
In particular no inverse power of $\Delta$ appears in their right-hand divided differences.

#### Opposite poles matching two (or any fixed number of) signed averages

Write $x=\log X$. We sharpen the prescription at the primary pair before choosing the rows. Start with the $l,\eta$ in the Dirichlet part of §1.1 for a sufficiently small fixed exceptional loss. They may be fixed independently of all sufficiently small positive $\kappa$. Let
$$
 b_*=\eta/10,\quad a_*=3\eta/10,\quad
 0<\nu<b_*/10,\quad h_* = X^{-b_*}/x,\quad e_* = X^{-a_*}/x .
$$
Reduce $\eta$ below $1/4$. Take $\nu<l/4$. Take any fixed number J of probability measures $\mu_j$ on ordered, pairwise separated closed subintervals of $[\nu/2,\nu]$. These may be the uniform measures on two disjoint ranges. Use $u=vx$ with v distributed by these measures. Write $S_b(u)$ for the **two Dirichlet sums** in the proof of (2), using the model coefficients and the designated genuine conductor, root and gamma factors. For the other direction write $S_a(u)$ at $\lambda$. The exact extra tests imposed are
$$
 \int(P_b-S_b)(vx)\,d\mu_j(v)=
 \int(P_a-S_a)(vx)\,d\mu_j(v)=0\qquad(1\le j\le J).                         \tag{9a}
$$
Here P is the sum at the actual nontrivial poles, including reflections. Use only the designated nontrivial poles in this test. In A these are all poles. No functional equation of the Euler series on the entire vertical line is being assumed in defining S.

For $1\le i\le J$ put $w_i=\rho+i/x$ with i a **real index**. Use two b poles $w_i\pm h_*$ and two a poles $w_i\pm(h_*+e_*)$. At the four nodes prescribe local germs in $z=s-w_i$ by
$$
 b=t_i(1+B_i xz)\frac{z^2-(h_*+e_*)^2}{z^2-h_*^2},\qquad
 a=u_i(1+A_i xz)\frac{z^2-h_*^2}{z^2-(h_*+e_*)^2},\qquad
 c=(z^2-h_*^2)(z^2-(h_*+e_*)^2),                                           \tag{9b}
$$
where $t_i=1/M_b(w_i)$ and $u_i=1/M_a(w_i)$, suppressing the twist in all these symbols. We will use $A_i,B_i=X^{o(1)}$ in the sense of upper bounds. The residues in the two directions, with $\sigma=\pm1$, are respectively
$$
 -\sigma e_*(1+e_*/(2h_*))t_i(1+\sigma B_i xh_*),\quad
 \sigma e_*(1-e_*/(2(h_*+e_*)))u_i(1+\sigma A_i x(h_*+e_*)).
$$
Thus all the germ factors designated as units really are units. Impose the conjugate and functional-equation jets as for (9). Every product G, Q, U, V in a cluster is H times a polynomial with coefficients at most subpower. Divided differences within the cluster are bounded by derivatives. Between clusters, order each cluster contiguously and use the divided-difference recursion with endpoint distances $\gg1/x$. This costs only log powers. These nodes can all be included in (7), merging in the limit with their respective primary points.

We verify solvability in complex amplitudes, interpreted real-linearly, uniformly on the good rows of the selection below. In expressions such as $\exp(i v)$ below i is a positive integer. On $|v|\le\nu$ every **additional** right zero passes (2)'s C1 conclusion with a possibly smaller power. At that zero the paired pole at distance $e_*$ gives one within $O(X^{-b_*+o(1)})$ after reciprocal normalization, since the short reciprocals and their derivatives and inverses at the centres have subpower bounds. The other pole in the pair costs $O(X^{-a_*+b_*+o(1)})$. Poles in different clusters cost $O(X^{-a_*+o(1)})$ or less. A pole at w on the right gives a conjugate reflected residue at $1-\bar w$ of modulus $\ll Q_{\rm raw}^{2\Re w-1}$ times the original modulus. In P this conductor factor cancels up to bounded factors against $Q_{\rm raw}^{1-\Re w-\Re s}$ at the test point s. Thus the reflected terms cost at most $X^{-a_*+\nu+O(\kappa)+o(1)}$. The same bounds apply at the two primary zeros with their own main term from (9). In fact the direct b term is $e^{u\Delta}$ after multiplication by $M_b(\rho)$, and the a term is $M_a(\lambda)u_\chi Q_a^{-\Delta}e^{A\Delta^2-u\Delta}$. The normalized Dirichlet estimates of (2) hold at all the indicated right points by the same sieve and the unchanged prefix. In particular every signed test on the **whole** smaller interval has power accuracy.

For (9a) first freeze S to the genuine sums. The primary mismatch after normalization is $O(X^{-\eta})+O(X^{-2\eta+\nu+O(\kappa)+o(1)})$ by (9) and the estimate before (9c) for the variable gaps. Each auxiliary pair at zero amplitudes contributes $O(X^{-a_*-b_*+o(1)})$ to a primary test. Indeed the opposite residues have equal moduli and opposite signs, and the kernel without the residue is $O(x)$ with first derivative $O(x^2)$ in that cluster. For the coefficient of $B_i$ at the primary b test, multiply by $X^{a_*+b_*}$. From the displayed residues the direct part is
$$
 -2t_i M_b(\rho)\frac{\exp(i)}{i}
 \left(\int \exp(i v)\,d\mu_j(v)+o(1)\right).
$$
Again i denotes an integer index. For a the corresponding coefficient of $A_i$ has the plus sign and $u_i M_a(\lambda)$. The error **inside** the parentheses is uniform. The reflected terms in these scaled columns are power-small for $\kappa$ sufficiently small, since $v\ge\nu/2$, $2\beta-1>0$. The reflected constant terms also gain the factor $xh_*$ by subtracting the two opposite residues, since the smooth reflection multiplier after extracting the conductor has bounded derivatives and the remaining exponentials cost $O(x)$ per derivative. The matrix of integrals is invertible. Multilinearity writes its determinant as the average of a positive Vandermonde in the ordered $\exp(v_j)$ times their product. This is the monomial case of the [ordered exponential minor](../../wave-20/carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L16). The elementary determinant here suffices. The complex diagonal column factors and their inverses have subpower size. Consequently the real inverse to the original linear system has cost at most $X^{a_*+b_*+o(1)}$, including the conjugate reflection terms. The solution has subpower size.

Changing coefficients only above $X^{5-o(1)}$ changes the Dirichlet targets in (9a) by $O(X^{-R_*})$ for any **preassigned** large $R_*$ on taking $\kappa$ sufficiently small. This follows by shifting the two Dirichlet kernels to a sufficiently large fixed positive line B and then taking $\kappa B^2<1$. The same estimate holds for first derivatives in the finite window controls with the sup norm, by differentiating the local recurrences, costing at most another divisor power. We couple this small residual to the other exact tests below. The construction does not identify two functions of v on an open interval.

#### Seed, helpers and simultaneous small reciprocal rays

This step increases the number of imposed inter-level identities to a power of X. Write $N_0=P^2$ for the base conductor, $P=41959$. At the marked point write
$$
 F_m(t)=\mathop{\rm Res}_{s=\rho}\ m^{2s-1}L_{t/m}(s),\qquad
 C=\epsilon N_0^{1/2-\rho},
$$
where L is the first raw doublet with real coefficients and negative additive phase, and $\epsilon$ is the fixed genuine factor in [the seed reciprocity](../../wave-20/astra63_w20_r8_cyclotomic_toward_5_6_and_41959_integer_gate.md#L28-L45). Thus the relation at a simple pole is $F_v(u)=C F_{N_0u}(-v)$. A fraction in an argument of F means its unit reduction modulo the subscript. Take $Y=\lfloor\sqrt X/10\rfloor$.

Use also a fixed even primitive character $\xi_0$ of order P and conductor $N_0$ and, where needed, its conjugate. Such a character exists by cyclicity. At the untwisted base prescribe a simple pole of a at $\rho$ with residue c of modulus one. Here c in the seed calculation denotes a scalar. At a real $\rho$ its sign is determined by the prescribed real divisor and the Euler series positive on the real ray above one. At a nonreal point take both conjugate prescriptions. Also prescribe a simple pole on the fixed raw twist $\xi_0$ at $\rho$, with the conjugate pole on $\bar\xi_0$ at $\bar\rho$. In both cases use the companion and spin-four orders of (9) with a distinct nearby right node, and impose the reflected divisors. No split or jet reflection is required at these **fixed** conductors. The finite log targets for the residues are allowed by the tail construction below. For a real character and a real node only the log modulus is needed. For a nonreal node on the real character use conjugate log data, just as on a character pair. The exponential polynomial argument works on real densities here by taking real and imaginary parts of the conjugate nodes.

The local factor of a at P has degree zero. Hence at level $N_0$ only primitive Fourier modes can contribute, by summing a last digit. The negative Gauss coefficient on the designated primitive mode is a unit. Choose its residue to give
$$
 F_1(1)=C F_{N_0}(-1)=c .
$$
For $\rho$ real the two conjugate even modes share the right side equally and C is real. In particular $CF_{N_0}(-q)$ is c times $\xi_0(q)$ or its real part respectively. No value vanishes since P is odd. On the growing prime moduli prescribe right poles on raw characters $\chi$ and $\xi_0\chi$, with the associated conjugates as needed. There are **no other conductors** with poles of a at $\rho$. For these prescriptions we allow a different nonzero gap $\Delta_\chi$ per raw character in (9), $|\Delta_\chi|\le X^{-2\eta}$, respecting conjugation. We take $u_\chi=1/M_{a,\chi}(\rho)$ in (9), where the subscript here refers to the raw character. Then the primary a residue is $-u_\chi\Delta_\chi$. The primary a test at $\lambda=\rho+\Delta_\chi$ incurs an initial $O(X^{-2\eta+o(1)})$ error by the derivative and reciprocal bounds. The reflected primary terms cost $O(X^{-2\eta+\nu+O(\kappa)+o(1)})$. These errors are small enough for the same (9a) solution, including its uniform power bounds after decreasing the final saving. All supplementary nodes are kept distinct from the primary pair.

For $p\nmid N_0q$ a good prime, write $S_p f(t)=f(pt)$ and
$$
 {\cal R}_p=(a_p p^\rho-S_p-p^{2\rho-1}S_p^{-1})/(p-1).
$$
With squarefree $D\le Y$ prime to $N_0$, $F_{Dq}$ is constant in the unit coordinates at D since no pole involves a prime of D. The character expansion in absolute convergence proves this also in the presence of nonunit coefficients, by separating valuations at the level primes. Thus (5) of R8 divided by $p-1$, iterated at distinct primes, gives $F_{Dq}(u)=(\prod_{p\mid D}{\cal R}_p)F_q(u)$ on units. The same holds with $N_0q$ in place of q. On the other side $F_u$ and $F_{N_0u}$ for $u\le Y$ prime to $N_0$ have size $X^{o(1)}$ at every unit. Indeed only the fixed modes can contribute. For $p^j\Vert u$ apply the full unit-lift formula of [R9 §1.4](ROUND9_REPORT.md#L150-L163) divided by $\varphi(p^j)$. Its norm is at most an absolute constant times $j+1$, since $|a_{p^i}|\le i+1$ and $\beta<1$. Multiply these bounds over the primes. All poles here are simple.

It follows that the two lists
$$
 \begin{split}
 F_{Dq}(u)&=C F_{N_0u}(-Dq),\\
 C F_{N_0 Dq}(-u)&=F_u(Dq)
 \end{split}
 \quad \gcd(u,D)=\gcd(uD,N_0)=1,\quad uD\le Y,\quad D\ {\rm squarefree}             \tag{9c}
$$
are triangular requirements on $F_q(u/D)$ and $F_{N_0q}(-u/D)$, respectively. To make this explicit substitute
$$
 S_p^{-1}=p^{1-2\rho}\big(a_p p^\rho-S_p-(p-1){\cal R}_p\big)
$$
in $\prod_{p\mid D}S_p^{-1}$. Each term uses a specified target with a divisor of D and an integer argument multiplied by a disjoint divisor. The product of the resulting two positive indices is still at most Y. This transformation is invertible by triangularity in D with nonzero diagonal. The absolute coefficient sum is $\le D^{2d}X^{o(1)}$, since each prime costs at most $4p^{2d}$. Thus all the required rational data have size at most $X^{d+o(1)}$. Distinct reduced signed fractions of this size are distinct modulo q, by cross multiplication.

At $F_q$ subtract the known q-principal contribution from the seed. Each other column is
$$
 \frac{q^{2\rho-1}}{q-1}
 \left(\sum_{w\bmod q}^{\times} e^{-2\pi i w/q}\overline{\chi(w)}\right)\chi(y)
$$
times the residue of the raw $\chi$ at $\rho$. At $F_{N_0q}$ separate the fixed unit coordinate t and the moving coordinate y. After subtracting the q-principal part the result is $\xi_0(t)f(y)$, plus $\bar\xi_0(t)\overline{f(-y)}$ at real $\rho$, since $\xi_0$ is even. This uses the primitive Gauss coefficients at $N_0q$ in f. All these moving scalar factors have modulus comparable to $X^{2\beta-3/2}$, independent of the character within each list. For the second list prescribe f at the required negative fractions by dividing the target remainder by the corresponding $\xi_0(t)$. At real $\rho$ prescribe zero for f at the opposite positive fractions. In the first list at real $\rho$ include the negative fractions with conjugate targets. A solution there can be symmetrized on the conjugate raw pair, since conjugating the residue exchanges the evaluations at y and $-y$. The fixed terms subtracted here have at most subpower size by the same unit-lift bound. Consequently both finite problems reduce to Fourier interpolation on a set of at most $K=X^{1/2+o(1)}$ signed rational arguments.

**Stability after deletions.** For any coefficients $z_y$ on these arguments one has
$$
 \frac1{q-1}\sum_\chi\left|\sum_y z_y\chi(y)\right|^4
 \le X^{o(1)}\Big(\sum_y|z_y|^2\Big)^2.                                     \tag{9d}
$$
Separate signs and dyadic numerator and denominator intervals by the triangle inequality, costing log powers. In one block with lower endpoints U,V a congruence of two products of two ratios is a rational equality since each crossed integer is at most $16(UV)^2\le16Y^2<q$. Orthogonality therefore gives the same fourth moment as on independent uniform unit circles for the prime variables, with the signed prime valuations as exponents. For one Laurent polynomial
$$
 \Big\|\sum_k b_k z^k\Big\|_4^2\le |b_0|^2+C_1\sum_{k\ne0}(1+|k|)^2|b_k|^2
$$
with an absolute constant $C_1$. Indeed the nonconstant part has mean zero and sup norm bounded by a constant times the square root of the weighted sum by Cauchy. Expand the fourth power and absorb the terms of degrees two through four in that part into the square of the right side. Iterate by Minkowski in $L^2$ on the squared norms. For a reduced ratio $u/v$ the resulting weight is $C_1^{\omega(uv)}\tau(uv)^2=X^{o(1)}$ by the divisor bound. This proves (9d). Thus removal of **any** fraction $O(X^{-\delta})$ of characters at a q costs $o(1)$ in the normalized second moment by Cauchy. The remaining Gram is $(1+o(1))I$ in operator norm. The sign separation in this proof handles negative numerators without a positivity assumption on the characters.

**Sampling and sizes.** Apply the H and reciprocal deletions below on both fixed bases and conjugates. Apart from $o(X/\log X)$ primes the deleted fraction is power-small for some fixed $\delta>0$. Write $n_X=X^{m-1}/D_X$ with a sufficiently fast subpower thinning divisor $D_X$ as below. Sample a reserve of order $n_X$ characters uniformly from the remaining ones. The unnormalized Gram on this reserve has eigenvalues comparable to $n_X$ with probability tending to one, uniformly in q. For example independently retain each character with probability $n_X/(q-1)$ and use [matrix Chernoff](https://arxiv.org/abs/1004.4389), on rank-one summands of norm at most K, with mean operator between $(1-o(1))n_X I$ and $n_X I$. The failure probability is $\ll K\exp(-c_2 n_X/K)$. At real $\rho$ in the first list retain pairs together, doubling the norm bound. At nonreal $\rho$ there one can instead retain at most one character per pair chosen uniformly, with twice the inclusion probability for the pair. The expectation is unchanged. The number of reserve columns is comparable to $n_X$ by the diagonal. The same argument holds after dropping any one further column since $K=o(n_X)$.

Add the indicated concentrated coset rows to the first list. The same lower Gram bound remains. If the Fourier data to be interpolated have maximum modulus $X^{d+o(1)}$, the adjoint times the inverse Gram gives individual raw residues of size at most
$$
 X^{3/2-2\beta+d+o(1)} K/n_X
 \le X^{1+3d-m+o(1)} .
$$
This saves a fixed power throughout $1/6\le d<1/3$, since $m=\min(2,10d)$. Symmetrize at real $\rho$ as above. An arbitrarily small null vector perturbation can make all residues nonzero. Indeed removing any one column still allows arbitrary data, so the kernel projects nontrivially at every coordinate. In the real case remove its pair and set that pair to arbitrary conjugate values before solving and symmetrizing on the rest. A finite union of proper real subspaces cannot exhaust this kernel. Choose $\eta$ sufficiently small. Multiplying the residues by $-M_a(\rho)$ gives the required gaps. In particular the signed sums in (9c) are exact **without normalizing away the magnitudes of the residues**.

#### Cost of the simultaneous requirements

For the split constraints set the forward W data equal to the desired completed product jets on the right and zero on the left, at every chosen lower limit. At the left nodes reflection supplies the desired completed jets. At the right nodes the other integral vanishes. Prescribe the true theta values on both sides of every moving sample. These choices are consistent with the conjugacies. Here are the bounds for selecting rows without circular dependence on their gaps.

1. Use a common baseline with zero traces for the adjustable pairs at the **thinned** primes of the two windows and genuine factors elsewhere. In A vary one pair of c and the pair of b in the first window, separately controlling G and Q. In the second vary a and b to control U and V separately. In B use the indicated two class types in each window. Either way (7) applies to each joint diagonal block. If the first changes affect the second, retain the full first linear response as a spill. The reverse effect is exponentially small.
2. Except for a power-small proportion of the $O(X^2)$ possible rows, H is nonzero and H and the two short reciprocals and their inverses have subpower size at every right node in question. Here use **genuine** H. For H use [R8 (6)](ROUND8_REPORT.md#L155-L173) in its mollified form, since $\max(1/2+3d,6d)<2$. For the short reciprocals use the two short products in §1.1. The partial series and reciprocals themselves have subpower size on the retained rows by splitting at $X^\alpha$ for arbitrarily small fixed $\alpha$, using the trivial $X^{O(\alpha)}$ there and the same powered blocks above. For H and any fixed derivatives the analogous argument uses the smooth split and the same powers with logarithmic losses. Partial summation on the already cancelled sharp products and uniform weight bounds give the value assertions throughout $O(1/x)$ neighborhoods of $\rho$ without a grid loss. The derivative bounds on H itself use the unmollified series on that neighborhood. Delete also the exceptions of §1.1 for the Dirichlet sums at all the right nodes. All deletions can have exponent $\max(1/2+3d,6d,\vartheta(d))+\epsilon$ for fixed sufficiently small $\epsilon$. In taking $\alpha$ slowly to zero use the margin in this fixed exponent. Include both fixed bases and their conjugates. By Markov only $o(X/\log X)$ primes then have to be dropped for (9d).
3. The Euclidean norm of the baseline data over **all** rows of each channel is $\ll NX^{o(1)}$ for the theta tests and $\ll (N+X N^\beta) X^{o(1)}$ for the W tests. To verify the latter normalize by $N^\beta$. On a block $n\asymp X^t\le N$ the supremum and dyadic variation of the kernel cost $X^{-\beta t+o(1)}$ by the W integral, also for left kernels and the common divided differences. Above $X^\alpha$ use $k=\lceil3/(2t)\rceil$. The $2k$ moment costs $X^{\max(1/2+3d,2b_0 d)+o(1)}$ by the same largest-factor argument. Hölder with $O(X^2)$ rows gives squared cost at most $X^{\max(2,2b_0 d)+o(1)}$. Below $X^\alpha$ use the trivial bound and send $\alpha$ to zero. For the theta samples use the ordinary large sieve directly, since the small-argument kernel and its variation grow at most by log powers and the effective length is $N X^{o(1)}$. In the tails use rapid decay. The estimates hold for the genuine theta targets too. They use only common divisor-bounded coefficients.
4. The desired right W jets have size $N^\beta X^{o(1)}$ on good rows by (9), (9b) and the H estimates, also after the changes to common coordinates. One may first bound the amplitudes by a deterministic subpower envelope by the solution of (9a) with the genuine sums. Neither this bound nor the uniform target costs depend on the gaps within their assigned range. Thus the sum of squared upper costs **divided by $N^2$** over all good rows is at most $X^{2-m+o(1)}$, since $m\le2b_0 d$. Use the sum of costs of a row and its conjugate for selection. The Bernoulli reserve in (9d) has expected squared normalized cost $\le X^{o(1)}/D_X$. Markov permits the same bound up to a fixed factor simultaneously with all the Gram constraints. For an extra concentration set discard rows of normalized cost above $X^{-m/2+o(1)}$, choosing the subpower loss so only $o(X^2/\log X)$ are discarded, **without** discarding any reserve columns. Drop $o(X/\log X)$ primes so a positive fraction of characters are available on each. One coset has a positive fraction of its r rows available. Include as many as possible up to $\lfloor X^{m-1}/D_X\rfloor$, respecting the conjugacy choices for the reserve. For nonreal $\rho$ a reserved opposite row can prevent using its partner. Choose this coset before sampling and use the Bernoulli bound to keep fewer than a quarter of its available pairs occupied, simultaneously for all q with $r\ge X^{c_3}$, any fixed $c_3>0$. At real $\rho$ take both rows. These additions preserve the squared cost bound. Thus both required counts hold.
5. The squared normalized absolute costs per q sum to at most $X^{1+o(1)}/D_X$ by Cauchy, since each q has at most $O(X)$ rows up to log factors. Drop $o(X/\log X)$ primes so their maximum absolute cost is at most $D_X^{-1/4}$. Take $D_X=X^{o(1)}$ growing fast enough to dominate fixed powers of all earlier subpower losses and all log powers. The reserve estimate uses $n_X\gg K X^{c_4}$ for some fixed $c_4>0$, true uniformly because $m-1\ge2/3$. Now perform the interpolation (9c) and assign the baseline amplitudes by (9a). Each unit target at any fixed seed conductor will be handled separately by the tail.

First solve the smaller joint linear system at cost at most $\alpha_X=D_X^{-1/8}$ per prime. Freeze the solution for the moment. Its linear spill into the larger systems costs $\alpha_X X^{o(1)}$ in Euclidean norm divided by $X^6$. Indeed the linear coefficient differences at all relevant lengths are bounded by $\alpha_X$ times a fixed divisor bound, by the local recurrence and summing over changed factors. They vanish below $X^{5-o(1)}$. Thus only the long blocks of step 3 occur with $k=1$. By Cauchy the sum of squared normalized per-q absolute costs is at most $X\alpha_X^2 X^{o(1)}$. Discard $o(X/\log X)$ q with cost above $\alpha_X^{1/2}$, keeping the already chosen coefficients. The larger linear solve now fits well inside the unit cube too. In both systems the nonlinear part is exponentially small. Products of any two window primes have size at least $X^{10-o(1)}$, and second-window terms in the first system already have size $\ge X^{6-o(1)}$ at length $X^5$. The estimates hold even at the smallest moving probe.

#### A tail which respects powers and arithmetic sparsity

Here X and all tested rows are **fixed**. We give the details for two versions. In version A the six is literal everywhere, and the tail adjusts the first three raw channels. In version B it adjusts all four and uses only central sign changes in the tail. Let M be a common multiple of the tested moduli, all fixed conductors and all helpers in any fixed finite list. Use every character of the unit group modulo M, evaluating at primes by its **primitive inducing character** $\chi^*$. Write $g=\varphi(M)$. Local corrections to pass back to imprimitive series are finite. In the formulas below use a separate density for each adjustable raw channel.

Let $d_{\chi,w}$ be the integer order desired at w, zero if unspecified. Respect conjugation. In A include also the standard trivial zeros $w=-e-2j$, $j\ge0$, of order the degree of the raw factor, where e is its genuine gamma shift after twisting. With $v\in(\mathbb Z/M)^*$ the real target density at height $y=\log p$ is
$$
 D_v(y)=-\frac1{gy}\sum_{\chi,w}d_{\chi,w}\overline{\chi(v)} e^{wy}.             \tag{10}
$$
The added series in A converges geometrically at positive y. We may include real correcting densities on a distant unit interval. Require their **supremum** on $n<y\le n+1$ to be at most $e^{(1-\delta)n}$ for some fixed $\delta>0$ smaller than $1-\max_w\Re w$. The same estimate holds for (10) once n is large. We work above an arbitrarily large integer cutoff $m_0$, after the windows and any finitely many reserved primes. All constants in this tail construction may depend on X and M.

Partition $(n,n+1]$ into $J_n=\lceil e^{n/1024}\rceil$ equal half-open intervals I, $n\ge m_0$. In each I write $t=J_n(y-\inf I)$. The compositum of the actual binary field and the cyclotomic field has group the direct product, since the binary group is perfect. For each of the nine classes and each unit v, the distribution of primes in I is its Chebotarev share of $e^y\,dy/y$, up to an error $O_A(e^n/(J_n n^A))$ on **all initial subintervals** for every fixed A. This uses [Thorner, Theorem 1.1](https://arxiv.org/pdf/1405.5486v6#page=3) with progression modulus one on the fixed compositum, $\theta=0$, exponent $1/500$. The fixed field of a largest abelian subgroup meeting the class has degree at most 120 since the subgroup can include the entire cyclotomic coordinate. Thus $1/500<2/(5\cdot120)$ is admissible. Take the interval length parameter comparable to $e^n/J_n$, exceeding the required power. The maximum over shorter lengths gives the stated initial intervals. Removing powers costs $O(ne^{(n+1)/2})$ before partial summation. This use needs no uniformity in the discriminant.

For each v match the first $n+1025$ polynomial moments (degrees 0 through $n+1024$) of the measure $D_v(y)\,dy$ on I. The measure on the Euler side is formed at **power height** $y=k\log p$. A local eigenvalue list $(\alpha_i)$ contributes at that height the vector over $\chi$
$$
 \frac1k\sum_i\alpha_i^k\,\chi^*(p)^k ,
$$
Fourier inverted onto v. In particular when $p\nmid M$ it contributes exactly in the class $p^k\bmod M$. This rule includes every lower prime, even below $e^{m_0}$ and at the bad places. For $k\ge2$ the prime has already been assigned, and the total variation of these terms over a whole shell is $O_M(n e^{(n+1)/2})$. The only new variables are at first powers. This is a causal prescription with the old powers retained.

Here is the feasibility proof. Use orthonormal shifted Legendre polynomials on $[0,1]$, with polynomial bounds on suprema and derivatives by the elementary Legendre bound and Markov's inequality. The number of primes in each class and interval is comparable, with fixed-field constants, to $L=e^n/(nJ_n)$. The empirical Gram divided by that number has eigenvalues bounded above and below by absolute positive constants eventually. Indeed the reference probability density in t tends uniformly to one and the prime errors even summed over the matrix entries are smaller than every power of $1/n$. The genuine first trace moments in each channel at each v are $O_A(L/n^A)$ by cancellation of the group mean.

Select an adjustable fraction $\theta_n$ per class, decaying faster than any inverse power of n but with $\log(1/\theta_n)=o(n)$. Use a sufficiently slow staircase of powers $n^{-B}$ so the last errors are $o(\theta_n L/n^{10})$. The selected primes may be taken to have the same Gram bounds and the same signed first-moment cancellation to this precision after subtraction from the unselected sum. Indeed independently thin each class. Entrywise deviations above $\theta_n L/n^{20}$ have probability at most $\exp(-e^{c n})$ by the bounded variable inequality, for some $c>0$. This covers all intervals and all the polynomially many entries per interval, including counts. Take the same fraction on opposite classes. Outside the selected primes keep the genuine factors.

* In A set all but one determinant-one pair in each adjustable channel at each selected prime to trace zero. The remaining trace can vary in $[-1,1]$. The normalized Gram inverse gives exact prescribed moments. Explicitly, if columns are the basis evaluations P and the moment deficit is b, use the weights $P^t(\sum PP^t)^{-1}b$. Their sup norms are $o(1)$ since the deficit from genuine primes is $o(\theta_n L/n^{10})$ in each coordinate, and all higher powers and densities cost exponentially less than $\theta_n L$ even after fixed polynomial factors. The choices are continuous in the preceding controls and in the correcting densities.
* In B use the selected primes of the four pairs of opposite classes $\pm v_i$ from the windows. The trace-zero class contributes zero at first powers. The four columns are invertible by the two displayed channel matrices, or by character orthogonality. Thus the same Gram argument after this fixed change of basis gives weights in $[-1,1]$ on each pair. Round to genuine signs at a vertex of the moment polytope, so at most $O_M(n)$ nonendpoint weights per interval require rounding. Each rounded error in a basis moment is bounded by a polynomial in n. Carry the **constant** error vector into the next interval by subtracting it from the next target constant, restarting at each shell. This changes the preceding feasibility bounds by only a polynomial. No other error is carried. Every rounded choice uses a genuine full class, so later powers are computed from that class. No continuity in the rounded signs is needed.

In either case the total weight $\sum_{p\ {\rm selected},\,p>e^{m_0}}(\log p)^B/p$ can be made arbitrarily small for every fixed B by increasing $m_0$. For the asymptotic array choose it sufficiently large for all integers $0\le B\le\log X$ simultaneously.

The Euler logarithm for $\Re s>1$ is now the finite sum at heights $y\le m_0$, plus
$$
 \sum_v \chi(v)\int_{m_0}^\infty D_v(y)e^{-sy}\,dy
$$
and a holomorphic error. Here D includes the correcting densities. In A the error is entire, tends to zero on fixed compacta as $m_0$ increases and has at most polynomial growth on every fixed vertical strip. In B the same holds on $\Re s>0$ on closed substrips. To verify this, approximate $e^{-sy}$ on each I by Taylor expansion about its left endpoint through a **fixed** degree K. On any fixed vertical strip the remainder is
$$
 \ll_K e^{-n\Re s}(1+|s|)^{K+1} J_n^{-K-1},
$$
with a constant also depending on the strip. This follows from the real-variable integral remainder, with no exponential cost in the imaginary direction. The shell variation is $O_M(n e^n)$. Choose $K>1024(1+\max(0,-\inf\Re s))$ and ignore finitely many initial shells if needed. In B the positive-degree rounding errors cost only $\mathrm{poly}_K(n)(1+|s|)^K e^{-n\Re s}$ after summing the intervals, by the extra $1/J_n$. The constant errors telescope against successive endpoint weights, with the same bound by the first derivative and the one terminal error. All estimates are uniform in the correction budget, including the higher powers of earlier controls. Cauchy gives the small derivative errors as well.

The noncompact part of the integral gives
$$
 -\sum_w d_{\chi,w}\int_{m_0}^\infty e^{-(s-w)y}\,\frac{dy}y .
$$
Its derivative is $\sum_w d_{\chi,w}e^{-(s-w)m_0}/(s-w)$. Thus exponentiating gives a single-valued meromorphic function of exactly the required orders. The trivial-zero series in A converges locally after continuation by leaving all sufficiently negative w in the original integral. The logarithms have at most polynomial size in fixed vertical strips at large height, by the derivative formula and horizontal integration from absolute convergence. The resulting functions have **finite order on each such strip** for fixed X. This assertion does not give a conductor-uniform polynomial bound on their values there.

#### Exact joint correction, including real logarithms of the Euler products

The count of real constraints in the moving and split systems is $d_*=X^{m+o(1)}$ at most, after imposing conjugacies, with the same bound for the later finite regular jets. Use the joint **linear** map on the retained rows, including the first-to-second spill. The support estimate supplies a polynomially bounded inverse in the following sense. Each diagonal linear map can lift data of sup norm at most one at polynomial cost in sup norm by (7). The off-diagonal spill has polynomial norm, by summing the absolute weights. Solve in order. Consequently, if one takes a maximum absolute determinant column basis of this full real map, the basis inverse also has polynomial cost. Each column has coordinates bounded by one in that basis by Cramer's rule, and there are only polynomially many columns. Use independent coordinates for the real conjugacy conditions throughout.

Fix the entries on this basis at the strict-interior solution already obtained with (9a)'s genuine right sides. In B take a vertex of the remaining cube slice at the same joint right sides, including the spill. At most $d_*$ of its coordinates can be strictly inside their intervals. Thus all but at most $2d_*$ first and second window primes are now genuine binary classes. We will make the remaining window corrections **only** in the reserved basis. This rounding step would be invalid if the spill were recomputed by discarding its sign.

Temporarily take all primes above the windows genuine, apart from an optional much more distant finite reserve specified below. The exact split equations differ from the linear ones only by the exponentially small errors already described, **including first derivatives** in window variables. Differentiating a local reciprocal at real traces up to the endpoints costs at most another fixed divisor bound per differentiated factor by the power series recurrence. We may use just real controls. Higher derivatives of the split targets in the amplitudes have polynomial bounds by (9b). Solve (9a) for the amplitudes with the actual Dirichlet sums in place of their genuine versions. As functions of the window entries these differ from the starting amplitudes by $O(X^{-R_*+a_*+b_*+o(1)})$, with the same bound for their first derivatives. In particular the changes to the split right sides and their first derivatives can be made smaller than any predetermined inverse power required for the reserved basis. The exponents in the polynomial inverse and in the split targets can be chosen independently of sufficiently small $\kappa$. For instance each individual kernel weight is bounded by $X^{12+o(1)}$, there are at most $X^{6+o(1)}$ relevant terms per kernel before rapidly decaying tails, the number of data coordinates is below $X^3$, the diagonal cube lifts of a unit sup ball have cost at most one eventually and at most $X^7$ columns occur. One first chooses $R_*$ with room for these fixed costs and then $\kappa$.

Subtract the resulting errors and apply the reserved inverse. This is a contraction on a small fixed cube about the starting reserved entries, and gives exact window equations with invertible derivative. The amplitude equations also have invertible real derivative when taken jointly, by the preceding elimination. An arbitrarily distant finite reserve at its initial setting or an arbitrary later tail changes these equations and first derivatives by arbitrarily little for fixed X. This follows from absolute decay for theta and W. For the two Gaussian sums use any fixed positive Mellin line, as far right as desired for fixed X.

We explain the log targets used with (10). At every specified point factor out the prescribed integer powers and take logarithmic jets of the remaining units, through $h_0+4$ for example. In B also take the genuine jets of H on the moving rows there. These H jets are held fixed when prescribing the W data. Local branches suffice, using conjugate logarithms on conjugate characters. No real moving character was selected. For the real seed use the log modulus at real points with fixed sign, and the two components at nonreal points with conjugate data. A real order at a real point fixes the sign of the leading coefficient by the parity of all larger real divisors and Euler positivity above one. At the fixed conductors we need only the specified residues of a, so we do not impose H data there. The finite polynomial part below $m_0$ and the explicit regular parts of the noncompact integrals are known. Before the small holomorphic error in (10), any remaining complex log data can be supplied by real correcting densities in an interval $(n,n+1]$ far beyond $m_0$. First invert the finite character matrix, assigning conjugate densities on the conjugate characters before inversion. For one character the needed linear functionals are integration against $(-y)^j e^{-wy}$ for distinct w with repeated derivatives. Translating by n leaves the fixed independent exponential polynomials $t^j e^{-wt}$ on $[0,1]$ after triangular changes and scalar multipliers. Their Gram inverse gives a right inverse in supremum norm costing at most $\mathrm{poly}_X(n)\exp(n\max\Re w)$, the maximum over the finitely many jet nodes. Independence follows by applying the other exponential factors' annihilating differential operators. Thus the correction fits the density budget on taking n large, after $m_0$ and the finite targets have been fixed. It varies continuously with the log data.

**Version A.** Include the window variables in the preceding small cube and use as amplitude variables the values solved from their own Dirichlet sums, or include a small ball for their corrections. For precision, take the local inverse of the finite joint system just constructed at its solution. Let the new unknowns be small right-side corrections in this inverse and a unit ball of extra log corrections. For each input compute the finite parameters, recompute the target log differences at this point and apply the correcting densities with the extra log corrections. In the causal construction all choices are continuous. The output corrections are the negatives of the changes to the finite equations from the distant primes and the negative of the small holomorphic log error. The first changes tend uniformly to zero as $m_0$ increases. The same holds for the last error including derivatives, independently of the size of the finite logarithms used in choosing n. Rearrange conjugate data together. For large enough $m_0$ this gives a continuous self-map of the indicated finite product of closed balls. Brouwer gives exact simultaneous data. Uniform convergence of the errors and of the split series justifies continuity.

**Version B.** Before choosing $m_0$ reserve at most one new prime per real log coordinate in a finite interval $(e^{n_1},e^{n_1+1}]$ much later than the windows. They can impose a full-rank derivative on the log jets. In one raw factor at its assigned prime take one determinant-one pair initially at zero trace, varying the trace. All other pairs there can be held fixed. At node s the derivative is
$$
 \frac{\chi(p)p^{-s}}{1+\chi(p)^2p^{-2s}},
$$
with the associated s derivatives. After scaling by $e^{n_1s}$ and undoing the shift on polynomial jets, the columns tend to the character evaluations times the fixed exponential polynomials just used. On all unit classes and $0<t<1$ these span the full real data space with conjugacies, by the same inversion argument. Choose a nonsingular evaluation minor and actual distinct primes approximating its points by the fixed-progression prime number theorem. The denominator perturbation tends to zero even after polynomial losses. The inverse cost is at most $\mathrm{poly}_X(n_1)\exp(n_1\max\Re w)$. First derivatives in these new primes in the split and amplitude equations decrease faster than $e^{-C n_1}$ for every fixed C, by the arbitrarily distant positive line bound above. Thus after eliminating the finite equations their effect on this rank test tends to zero even after multiplication by the inverse cost. Derivatives in the windows of the regular finite Euler logarithms are bounded independently of $m_0$ since their local log series converge absolutely at the jet nodes. Use the reserve at zero in the finite solution, taking $n_1$ large first.

Now send $m_0$ sufficiently far beyond $n_1$. At this finite solution choose the discrete sign tail of (10) to meet the regular log targets up to its arbitrarily small error. **Freeze all those signs.** The full finite equations and the regular log discrepancies have arbitrarily small values there, with uniformly invertible joint derivative for these choices of $m_0$. Indeed the log derivatives with respect to a changed finite factor are exactly its ordinary local log derivatives, as is seen by taking the ratio of the two Euler products in absolute convergence. The split derivatives converge uniformly to those before the tail. The second derivatives on a fixed neighborhood are bounded independently of $m_0$ for the same reasons, including the desired regular log data, which are analytic in a neighborhood of the amplitudes. Thus a single local inverse radius suffices, by the elementary contraction argument with the derivative at the centre. Vary the reserved finite controls and amplitudes to solve exactly. The frozen tail retains its divisors since finite Euler factors are units on $\Re s>0$. There are $O(X^{m+o(1)})$ possibly nonbinary primes altogether, all $\ge X^{5-o(1)}$. This argument requires no continuous choice in a discrete alphabet.

At a fixed helper the lift identity follows by phase summation in absolute convergence and the local recurrence, then on germs by continuation. Indeed all the finite additive expansions continue on $\Re s>0$ by character expansion and the finitely many local factors. For H in B all changes start at $X^{5-o(1)}$, while its length is $O(X^3)$ times fixed base factors. The theta values and split data therefore have the asserted exponentially small errors there. For the four exactly imposed channels the split values and the genuine separate theta values together give R9's exterior reconstruction with the **model** Euler convolution and power accuracy. In particular the full signs in (3) are retained.

**All primitive twists.** The fixed modulus argument also supplies them simultaneously. Leave M fixed through the compact correction interval. Then pass in successive shells, as slowly as necessary, through $M\,\mathrm{lcm}(1,\ldots,j)$, $j=1,2,\ldots$, using the original M in this expression. Each new character is represented by its primitive inducing character. The previously specified densities agree under summation on the finer unit fibres, since character orthogonality preserves old Fourier coefficients. Thus the marginal measure at any old character has the very same prescribed data. On a newly admitted character the finitely many earlier shells are just a finite exponential polynomial in its logarithm. The later integral with a new lower endpoint gives the desired divisor. In A include the trivial-zero series for every new character, in B use zero unspecified orders. The primes dividing a new modulus cause no difficulty because the higher powers were Fourier inverted from their primitive evaluations.

Choose the entry time of each new stage sufficiently large for the fixed-field, thinning and Gram estimates throughout that stage, with the new modulus at most n. More explicitly one can first take thresholds for each fixed modulus and each integer decay power in the selected fraction, then delay each increase until all required estimates with that power hold, keeping $\log(1/\theta_n)=o(n)$. In the moment and Taylor bounds summing over the unit classes then loses only polynomial factors in n, since Fourier inversion uses averages and all character values have modulus at most one. The bound for total selected primes can be imposed on each shell with an absolute factor two by the independent thinning estimate. For each desired fixed B use $\theta_n\le n^{-B-3}$ eventually, and delay the starting point as needed for $B\le\log X$. The small-error conclusions for the tested characters are consequently uniform through all later stages. In A the thresholds can be chosen for the whole closed control budget, since the earlier powers were bounded by absolute values. This proves the simultaneous continuation assertion.

**A separating identity.** Pick a fixed trace-zero $p\equiv1\bmod N_0$ by Chebotarev. For all large X, no a pole at the mark involves p in its primitive conductor in this model. By unit averaging at $p^2$ and [R9's exact lift calculation](ROUND9_REPORT.md#L155-L163),
$$
 F_{p^2q}(1)=-p^{2\rho-2} F_q(1)\ne C F_{N_0}(-p^2q).
$$
Indeed (9c) gives $F_q(1)=C F_{N_0}(-q)\ne0$, and the right side is unchanged on multiplying q by $p^2$. The factor on the left has modulus less than one. The genuine squarefree-conductor conclusion (3b) also distinguishes this array from full reciprocity, by the absence of mixed poles. Thus the model can accommodate the exterior signed tests, all local Euler powers, the indicated finite signed C1 averages and the small reciprocal rays at the degree-ten power. An argument imposing additional reciprocity or a global functional equation still has room to succeed.

#### What the finite analytic checks cover

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Archive and tensor script](scripts/atg_r10.py) · [receipt](atg_r10.json) · [Euler and ray script](scripts/ray_r10.py) · [receipt](ray_r10.json). The first matches all 41 tar members to the literal Lean files, records the five statement spans used here and computes the averaged class function by all sixty conjugations. In (A) the 125 graphs of quadratics over $\mathbb F_5$ give 15,500 off-diagonal evaluations, all zero for the all-ones error divided by 1024. A separate nine-minor fixture with one fixed form at denominator 2 and $G=16D$ has determinant valuation 32 against the lower bound 13. Integer span and packing comparisons at ratios $0,1,4,9$ use $k=480$. A 30-element sphere gives 1,590 induced triangles. The grid test checks the integer suppression margin at $n=2^{30}$. These examples exercise the estimates, without proving their asymptotics.

For (3) take $q=83$, generator 2, $\psi$ quadratic, $\omega(2)=\zeta_{41}$, helpers 17 and 23 and $\rho=4/5+i/7$. The fixture uses the true three factors through 350, with the artificial weight $(158/(158+n))^3$ outside $41<n<82$, reciprocal and sharp terms through 13, and the b products with reciprocal through seven and forward lengths 11 and 29. Set $z_j=\zeta_{41}^{3j^2+1}$ off $5\mid j$, zero otherwise. The transformed formula agrees with both explicit cross terms by interval arithmetic. Omitting them changes the real parts by more than 46 and 50 respectively. On changing the local b trace at 17 from zero to one, all 19 first-power positions have the single-prime response. The first discrepancy is at 289. There are 486 additive phase comparisons including a nonunit, as detailed in §4.

The exact tests include adjacent large-sieve powers through 259, nine rectangle budgets, the two class controls, the opposite residues, a four-range averaged Vandermonde and the confluent inverse at gaps down to $2^{-120}$. In (9c) the $q=65537$ sample has 112 signed arguments, 308 triangular terms and 608 same-block product lifts. The consecutive-frequency minor reduces to 613301567 modulo 998244353. These are checks of formulas. There is no numerical observation of a pole, and the finite kernel does not purport to evaluate a genuine moving theta mesh.

### 1.3 The actual 41959 centre with a projective majorant

**EXACT-COMPUTED [theorem | unchecked | instance].** In the [R8 normalization](ROUND8_REPORT.md#L9-L44) put $s=2-3v/2$, $\gamma=\Gamma((s+1)/2)$. Include $\gamma^{\deg}$ and omit the conductor and $\pi$ exponentials. For the true functions the signed square test now has
$$
 D=(a-b)^2/5,\qquad T_n=[v^n]\,G^2(1-D)/(1-v)^{11}>0\qquad(0\le n\le35).
$$
In particular $864\cdot10^6<T_{35}<12832\cdot10^6$. The next interval contains zero. The coefficients of D itself are positive through six and negative from seven through twelve. At order 13 that enclosure contains zero. [Input stream](scripts/stream_r10.py) · [quintic bins](scripts/quintic_r10.cc) · [quintic contour](scripts/zeta5_r10.py) · [tail calculation](scripts/centre_r10.py) · [all endpoints](centre_r10.json).

**PROVED-FULL [equivalence | unchecked | instance].** A smaller signed test uses the two entire numerators $G\pm(U-V)/\sqrt5$. Put
$$
 T_n^\pm=[v^n]\frac{G(1\pm(a-b)/\sqrt5)}{(1-v)^6}.
$$
Both regular at the centre is equivalent to the two sequences having the **same** eventual sign. A pole is equivalent to opposite eventual signs. In the regular case the eventual polynomials have even degree $5-g$, where $g=\operatorname{ord}G$ at the centre. In the pole case the degree is odd, $5-g+k$ for pole depth k. Indeed $g\in\{1,3,5\}$, the individual orders are odd and sum to at least zero, and $k\le g$, by the R8 hypotheses and proof. If regular they both vanish. Otherwise exactly one has a pole. The leading coefficient in $1-v$ in each numerator is respectively common or opposite and real, and the order is g or $g-k$. Subtracting the principal part after division leaves an entire function, whose coefficients have root limsup zero. This proves the equivalence without any zero-spacing assumption. The two prefixes are certified positive only through 24 and 26 respectively. The smaller degree does not give a longer certified prefix here. None of these finite sign runs decides the central order.

#### Projective arithmetic

Use the [authenticated oriented chart](ROUND9_REPORT.md#L173-L203) at $Q_0=1206000000$, with 60,741,361 good primes and 4,011 higher powers. The ordinary projective field is the [totally real quintic](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L262) of polynomial $X^5-X^4-18X^3-15X^2+13X+3$ and discriminant $P^2$. Let $f$ denote the permutation trace on five letters at a prime power. For a signed doublet trace t the ten has trace $t^5-3t^3+t$. Checking the nine classes gives the following bounds on **traces** at every good power,
$$
 |b_G|\le 2f,\qquad |(b_a+b_b)/2|\le 1/2+3f/10,\qquad
 |(b_a-b_b)/\sqrt5|\le1-f/5.                                                \tag{11}
$$
Here $b_\varphi$ denotes a powered eigenvalue sum, without the logarithmic $1/j$ at exponent j. At P the quadruple is $(4(-1)^j,0,0,3)$ in order $G,a,b,f$, so (11) still holds. At the good primes $f=0,1,2,5$ corresponds to cycle types $5,221,311,11111$. Use one geometric factor per cycle length, at P three of length one, and compute the quintic Dirichlet coefficients up to $Y=20000000$ by ascending in-place summation. Integer moments in each prime bin also give the projective partial logarithm. The common truncation uses the same bound as R9. In $u=2-s$, centre h, m primes, $|p-h|\le h/16$, Cauchy on $|u|=|p/h-1|=1/2$ gives error at most $2^j100m h^{-3/2}8^{-46}\cdot8/7$ per coefficient of degree j after retaining 46 terms. Powers above exponent one use direct arithmetic. The scalar log includes P.

For the **full** projective logarithm use
$$
 Z(z)=z(z-1)P^z\Gamma_{\mathbb R}(z)^5\zeta_{K_5}(z).
$$
By the entire completion and reflection, $[u^j]Z(2-u)$ is the upward integral on $\Re z=4$ with measure $dz/(2\pi i)$ and multiplier
$$
                 (-1)^j/(z-2)^{j+1}+1/(z+1)^{j+1}.
$$
Enclose degrees 0 through 48, then divide by the elementary factors and take the series log. The bounds below concern each **completed** coefficient before this division.

* Move just the $n>Y$ tail to 72. Use $\sum_{n>Y}a_n n^{-72}\le32Y^{-70}$ from $\zeta(2)^5<32$. Rotating the gamma integral by $\pi/12$ gives exponential rate $5\pi/24$ and factor $[\Gamma(36)/(\pi\cos(\pi/12))^{36}]^5$.
* For the truncated polynomial use a trapezoidal rule of step $1/36$ through absolute height 88. On $3\le\Re z\le5$ rotation by $\pi/3$ bounds each gamma by $16e^{-\pi|\Im z|/6}$. Write $c=5\pi/6$, $M=2\cdot32\cdot16^5 P^5$ and $I(t,c)=t^2/c+2t/c^2+2/c^3$. The multiplier costs at most two. The strip bound by integration of the geometric correction kernels on both edges and the decreasing tail give errors $\le4M I(6,c)/(2\pi(e^{72\pi}-1))$ and $\le2M e^{-88c} I(94,c)/(2\pi)$.
* In integer bins put $w=n/h-1$, $|w|\le1/16$. Expand $(1+w)^{-z}$ through degree 115. On $|w|=1/2$ its modulus on the 4-line is $\le16e^{|\Im z|\log2}$ by the absolute log series. Also $h^{-4}\le2 n^{-4}$. Thus the expansion error uses the same integral with $c-\log2$ and additional factor $32\cdot8^{-116}\cdot8/7$. The nonnegative decreasing majorant bounds the two-sided grid sum with its centred term by the two-sided integral plus one step times its value at zero. The code uses the slack $P^4\le P^5/P$ on this line to absorb this last term.

The [budget routine](scripts/zeta5_r10.py) checks a total below $10^{-55}$. Complex balls use 450 bits with blockwise outward decimal rounding. The resulting logarithm intervals use scale $10^{46}$. Input digests bind the new integer sums and the R6 and R9 chart summaries.

#### Propagation with sign retained

Write $R,R_5$ for the full scalar and quintic logarithms minus their respective partial logs, after changing to v. By (11) the omitted logs of G, the geometric mean of a and b, and the ratio $a/b$ have respective absolute termwise majorants
$$
 j=2R_5,\qquad h=R/2+3R_5/10,\qquad e=\sqrt5(R-R_5/5).
$$
Here the ratio and geometric mean refer to the **omitted Euler factors** on their convergence half-plane. Put $A,B,G_0$ for the partial products including gamma, $W=G_0^2/(1-v)^{11}$, $D_0=(A-B)^2/5$, $F=W(1-D_0)$. For the T error sum the following pairs of known germs and majorants of unknown multipliers,
$$
 (F,e^{2j}-1),\quad (WD_0,e^{2j}(e^{2h}-1)),\quad
 (W(A^2+B^2)/5,e^{2j+2h}(\cosh e-1)),\quad
 (W(A^2-B^2)/5,e^{2j+2h}\sinh e).
$$
These follow by grouping $A^2\exp(e')+B^2\exp(-e')$ with the actual log difference $e'$ before taking magnitudes. For D alone keep the last three pairs with $W=1,j=0$. For the linear tests put $w=G_0/(1-v)^6$, $r=(A-B)/\sqrt5$, $t=(A+B)/\sqrt5$. The pairs are $(w(1\pm r),\exp(j)-1)$, $(wr,\exp(j)(\exp(h)\cosh(e/2)-1))$, $(wt,\exp(j+h)\sinh(e/2))$. In each pair $(U,V)$ convolve the absolute coefficients of $U\exp(Lv)$ with those of $V\exp(-Lv)$, $L=3\log Q_0/2$. Every unknown term contains at least one index $n>Q_0$ and thus after this shift still has nonnegative exponential rate. The termwise majorants therefore justify the translation before taking absolute values. Final ball precision is 500 bits and the endpoint scale is $10^{18}$.

### 1.4 A polynomial cofactor cutoff by one varying coordinate

**PROVED-FULL [theorem | unchecked | class].** Let $P=P_0(x^m)\in\mathbb Z[x]$ be irreducible over $\mathbb Q$, positive for large x, with $f=\deg P_0$ even, $m\ge2$, $d=fm$. All degrees and $k\ge2$ are fixed. The counting variable is an **argument** $X\le x<2X$, and the divisor y can be composite and can use bad primes. Here are sufficient inequalities for
$$
 \#\{(x,y):y\ge1,\ P(x)=s y^k,\quad 1\le s\ll X^{a_*},\ s\in\mathbb Z\}
       \ll_\epsilon X^{1-\Delta+\epsilon}.                                  \tag{12}
$$
Equivalently the cutoff on y is $X^{(d-a_*)/k}$ up to fixed factors. Take $0<\Delta\le.01$, $.99\le a_*<d$ and $0<\kappa<.99/f$. For a positive rational K put
$$
 \begin{split}
 E&=m k^{f-1},\quad C=k^{f-2}\gcd(k,m),\quad A=K+f/(2k),\\
 M(a)&=\frac mk+\frac af\frac{K^2/2-f/(4k^2)}A,\qquad
 \kappa>\max_{a=.99,a_*}\frac{9 M(a)^2}{8m C A},\\
 a_*-(1-1/E)(a_*/f-\kappa)&\le 1-\Delta .                                    \tag{13}
 \end{split}
$$
The power in (12) is a sufficient bound. No optimality of the inequalities is assumed. We use two special features. All conjugate errors depend on the *same* small variable $x^{-m}$. Also the moving coordinate of an ideal factor has a distinguished algebraic specialization, which forces high degree in the subsequent curve count.

#### Fixed s and balancing

For each $s\ll X^d$ there are $O_\epsilon(X^\epsilon)$ arguments. Here is the extension of [R9 (14)](ROUND9_REPORT.md#L233-L253) needed for arbitrary k. In a fixed splitting field of P enlarged by $\mu_k$ use the factors $x-\alpha_i$ over all d roots. Omit primes dividing the leading coefficient, discriminant or field discriminant. For each remaining prime of s record x modulo that prime, at most $d^{\omega(s)}$ choices in total. At each good place this fixes the valuations of all factors modulo k, by disjointness and unramifiedness. The kernel of valuations modulo k outside the omitted primes on field elements modulo kth powers is finite by the class group and S-unit theorem. For each of the boundedly many tuples of classes adjoin kth roots of representatives. In this field of bounded degree put $z_i^k=x-\alpha_i$. Every $z_i-z_j$ with $i\ne j$ is a unit outside the fixed bad rational primes, by the product over rotations. Apply the uniform unit equation theorem of Beukers and Schlickewei (1996) to $U=(z_1-z_2)/(z_1-z_3)$ and $1-U$. The ranks are bounded by the degree and number of bad rational primes. For fixed U put $H=z_1/(z_1-z_3)$. Then
$$
 \frac{H^k-(H-U)^k}{H^k-(H-1)^k}=\frac{\alpha_2-\alpha_1}{\alpha_3-\alpha_1}.
$$
The two polynomials are nonproportional by their first two coefficients since $U\ne0,1$. Thus there are boundedly many H, hence x by using the denominator and the root difference. This proves the fixed-s bound. It settles $s\le X^{.99}$.

In a remaining dyadic block write $s\asymp X^a$, $.99\le a\le a_*$. Set $Y=X^{a/f}$. Write L for the leading coefficient of $P_0$, $\theta$ for L times a root of $P_0$, and $F=\mathbb Q(\theta)$ for the degree-f field. The element $\theta$ is integral and $N(Lx^m-\theta)=L^{f-1}P(x)$. There are algebraic integers $\alpha,\beta\in F$ satisfying, for a fixed finite choice of positive integer D,
$$
 \alpha\beta^k=D(Lx^m-\theta),\qquad
 |\alpha_i|\asymp Y,\quad |\beta_i|\asymp X^{m/k}Y^{-1/k}                       \tag{14}
$$
in **every** embedding i. To see this, take an integral ideal $\mathfrak b$ with $\mathfrak b^k$ dividing the principal ideal on the right before multiplication by D and $N\mathfrak b\asymp y$. At good primes use the unique degree-one factor at the indicated root (omit also the index of the order). At a bad prime take at most the componentwise floors of valuations divided by k, with total residue-degree-weighted valuation within $O(f)$ of the exponent in y. Indeed the floors lose at most f in the weighted sum, and each available increment costs at most f. Multiply $\mathfrak b$ by a fixed integral representative of its inverse class. Take a generator $\beta$, balancing all embeddings by the log-unit lattice, and clear the kth power of the representative by D. The ratio $N\mathfrak b/y$ takes only finitely many values. In particular $|N\alpha|$ determines s up to a fixed finite list of factors.

Use an integral basis beginning with 1. Fix all but the first coordinate of $\alpha$, say $\mathbf u\in\mathbb Z^{f-1}$ of size $O(Y)$, and write $\alpha_i=v+c_i(\mathbf u)$ with $v\in\mathbb Z$. Equalities $c_i=c_j$ for $i\ne j$ are proper linear equations, costing $O_\epsilon(Y^{f-1} X^\epsilon)$ including v by the fixed-s estimate. From now on the $c_i$ are pairwise distinct. Divide the v interval into $O(X^\kappa)$ intervals of length $B=Y X^{-\kappa}$.

#### A surface cut with integral mixed columns

Use coordinates $(v,x)$ and the f integral-basis coordinates of $\beta$. Over $\mathbb C$ these last coordinates can be replaced by all $\beta_i$. On the open set with nonzero denominators and numerators in (14), the equations give an irreducible surface finite over the corresponding $(v,x)$ region. Indeed the kth-root classes are independent, by the distinct simple zeros in x of each $Lx^m-\theta_i$, or directly by successive Eisenstein at such zeros where the other extensions are unramified. Put
$$
 z=x^{-m},\qquad w_i=\beta_i/x^{m/k},\qquad
 w_i^k=D(L-\theta_i z)/(v+c_i).
$$
Use a large fixed J divisible by k and the denominator of K. For $0\le e_i<k$, $k\mid m\sum_i e_i$, put $n=\lfloor(J-\sum e_i)/k\rfloor$. Take columns with common factor $x^{mJ/k}w^e$ times

* $v^i z^j$ for $0\le i\le KJ,\ 0\le j\le n$,
* for each of $f/2$ disjoint pairs $(b,c)$ and $1\le t\le n$, a selection of $n+1$ products
  $(w_b^k)^h(w_c^k)^{t-h} z^j$ with $0\le h\le t,\ 0\le j\le n-t$.

These are algebraic integers at the points since all resulting x powers are nonnegative integers. To make the selection, take $j=0$ with all h, then $h=t$ with $1\le j\le n-t$. At $v=\infty$ the coefficient of $v^{-t}$ runs over a basis of polynomials of degree $\le n$ in z. The two independent linear forms $L-\theta_b z,L-\theta_c z$ give a basis through degree t by homogenization, and the extra terms have successively higher degrees. Taking the smallest t first proves independence within that pair. Different pairs have disjoint poles in v and vanish at infinity. This gives independence together with the polynomial part. Different e are independent by the kth-root basis over $\mathbb C(v,x)$, with the common x powers cleared. There are $k^{f-1}\gcd(k,m)$ choices of e. The number of columns and their mean log-height exponent in base X are
$$
 H=C A J^2+O(J),\qquad J M(a)+O(1).
$$
Indeed the exponents are $mJ/k+(a/f)i$ or $mJ/k-(a/f)t$ up to $O(1)$, uniformly in the conjugates. Per e the sum of i less the sum of t is $(K^2/(2k)-f/(4k^3))J^3+O(J^2)$. Keeping the mixed terms gives the latter discount.

Here are details of the determinant estimate. Use the positive real power of x and separate the finitely many choices of branches for the $w_i$. About one sample $v_0$ in the interval, the normalized variables $(v-v_0)/Y,z$ have sizes $O(X^{-\kappa}),O(X^{-m})$. After factoring the row power $x^{mJ/k}$ and the column powers of Y, the remaining functions are bounded in a fixed polydisk about zero, by (14). This works for every conjugate and common partition into branches, since conjugating just permutes all embeddings. In a determinant on H points only distinct Taylor monomials can contribute. The sum of the H smallest weights $\kappa i+m j$ is
$$
 \tfrac23\sqrt{2m\kappa}\,H^{3/2}+O(H),
$$
by summing lattice triangles. Cauchy bounds and absolute convergence give the corresponding saving in powers of X, with an implied constant allowed to depend on J (for fixed H the geometric tail after the first H weights is summable). Thus every conjugate has log-size at most
$$
 [H(J M(a)+O(1))-\tfrac23\sqrt{2m\kappa}\,H^{3/2}+O(H)]\log X+O_J(1).
$$
By (13) this is negative, uniformly for large fixed J followed by large X. The norm of an algebraic integer forces vanishing. A nonzero auxiliary equation therefore cuts the surface properly, even if there are fewer than H points. Bézout bounds the number and degrees of the resulting curves and isolated points independently of X. Work on the stated open set throughout, taking closures of its components only after the cut. A component with v constant contributes $O_\epsilon(X^\epsilon)$ arguments by (14) and the fixed-s bound, and one with x constant contributes at most $X^\epsilon$ pairs by the divisor bound.

#### High degree forced by the specialization of one conjugate

For each remaining irreducible curve over $\mathbb C$ write e for its degree over $\mathbb C(v)$. We will show that except for $O_\epsilon(X^\epsilon)$ points per curve one has
$$
 e\ge m\quad\text{always},\qquad
 e\ge E=m k^{f-1}\quad\text{for all but }O_\epsilon(Y^{f-3/2+\epsilon})
            \text{ choices of }\mathbf u.                                   \tag{15}
$$
The larger bound is arithmetic. Its proof uses many integral points only to descend a projected equation and control its height.

Fix the identity embedding as 1. In a **fixed** Galois field R containing all roots of P and $\mu_k$, form
$$
 b_j=D(\theta_1-\theta_j)/(c_j-c_1),\qquad j>1.
$$
Except for the indicated number of $\mathbf u$, adjoining all $b_j^{1/k}$ to R has degree $k^{f-1}$. Otherwise Kummer theory gives a prime $q\mid k$ and a nonzero vector of exponents modulo q for which the product of the corresponding powers of the $b_j$ is a qth power in R. Indeed a proper subgroup of the rotation group admits a nontrivial order-q character killing it. For one such vector, reduce at a place over a sufficiently large rational prime l splitting completely in R. The linear forms $c_j-c_1$ are independent modulo l by expansion of the embedding determinant along the first basis column. Among tuples with nonzero entries the product test retains exactly $1/q$ of them. Allowing every zero entry still omits a fixed positive fraction of the whole residue space.

For completeness take $h=f-1$ and collect the exceptional tuples for this vector in a set S. Fourier orthogonality and Cauchy give
$\sum_{\mathbf a\bmod l,\ \mathbf a\ne0}|\sum_{\mathbf u\in S}e^{2\pi i\mathbf u\cdot\mathbf a/l}|^2\gg |S|^2$.
All frequencies over $l\le\sqrt Y$ are separated by at least $1/Y$ in the maximum torus metric. The multidimensional large sieve bounds the combined sum by $O(Y^h|S|)$. To see this by duality, majorize the source box indicator by a constant times
$\prod_{j=1}^h\operatorname{sinc}^2(\pi u_j/(C_1Y))$ with $\operatorname{sinc}(t)=\sin(t)/t$ and $C_1$ sufficiently large. Poisson summation kills every off-diagonal term by Fourier support and gives $O(Y^h)$ on the diagonal. The fixed-field prime theorem supplies $\gg\sqrt Y/\log Y$ primes. Summing finitely many tests proves the exception bound.

At the formal fiber $v=-c_1$, the equations ignoring $\beta_1$ become
$$
 L x^m=\theta_1,\qquad \beta_j^k=b_j\quad(j>1).                               \tag{16}
$$
The first polynomial is irreducible over F, since any of its roots has degree $fm$ over $\mathbb Q$ by P. In the generic case the E choices in (16) form one orbit over F. Over R all rotations of the last $f-1$ entries are already available independently, and conjugation over F is transitive on x and permutes the other embeddings. Select
$$
 W=x+\operatorname{Tr}_{F/\mathbb Q}(\gamma\beta)-\gamma\beta_1
   =x+\sum_{j>1}\gamma_j\beta_j
$$
with $\gamma$ in a bounded grid of integral-basis combinations, separating all E choices. Each collision is a proper affine hyperplane by independence of the embedding matrix or is empty. W is a linear form over F in the actual coordinates. In the exceptional case take $W=x$ and use only $Lx^m=\theta_1$.

The plane image $(v,W)$ of the irreducible curve has irreducible equation $A_0(v,W)$ of bounded total degree and W-degree at most e. Unless the number of points is bounded we may take its coefficients in $\mathcal O_F$ with every conjugate of size $X^{O(1)}$. Indeed each projected point has boundedly many preimages by Bézout. Given more than the square of the degree in distinct projected points, polynomials through them of at most that total degree form exactly one line, by Bézout again. The maximal minors of the evaluation matrix give the claimed coefficients. In particular $A_0(-c_1,T)$ is nonzero as a polynomial since the curve is nonvertical.

If e is below the asserted bound in (15), $A_0(-c_1,W)$ cannot vanish on any choice in (16), by transitivity and separation. Multiply over all choices. This is a nonzero element of F of polynomial height with denominators cleared by a bounded power of $L\prod_{j>1}(c_j-c_1)$. More explicitly in the finite free algebra given by the monic versions of (16), the product is the determinant of multiplication by $A_0(-c_1,W)$. The adjugate expresses it as a multiple of $A_0(-c_1,W)$ modulo (16). Clearing denominators gives a nonzero algebraic integer of size $X^{O(1)}$ in all embeddings, in the ideal generated by that value and the original unnormalized equations. At every actual point $v+c_1$ divides $D(Lx^m-\theta_1)$, divides
$(c_j-c_1)\beta_j^k-D(\theta_1-\theta_j)$, and divides $A_0(-c_1,W)$ in the fixed normal field. Consequently its absolute norm divides a fixed nonzero rational integer $\ll X^{O(1)}$ after including D and taking norms. This argument does not invert any moving denominator modulo $v+c_1$. In the exceptional case the same calculation is the univariate resultant with $Lx^m-\theta_1$ alone. The divisor bound gives $O_\epsilon(X^\epsilon)$ possible norms, each fixing v up to bounded multiplicity. Each v has boundedly many preimages on this curve. This proves (15).

#### The final curve count

Now use a **rational** integral linear projection $(v,T)$ separating the e generic sheets over v. A bounded grid suffices as before, with T formed from x and the integral coordinates of $\beta$. The irreducible plane equation has degree e in T and bounded total degree. Again either there are boundedly many points, or interpolation gives a primitive integer equation of height $X^{O(1)}$. Translate v by an integer center so $|v|\ll B$ and $|T|\le X^{O(1)}$. There are
$$
 O_\epsilon(B^{1/e} X^\epsilon)
$$
integral points in the image. Here are details to keep uniformity in the moving equation. Set aside its bounded singular locus. At a nonsingular point one of the partial derivatives is a nonzero integer of size $X^{O(1)}$. Choose sufficiently many (bounded in terms of $\epsilon$) distinct primes $p\asymp B^{1/e}X^\epsilon$ so at least one works at each point. For each p there are $O(p)$ residue classes on the equation. On a nonsingular class, the implicit p-adic power series around one lift has integral coefficients in the difference of the free coordinate. Hence a determinant of $H'=eI$ monomials $v^i T^j$, $0\le i<I,\ 0\le j<e$, is divisible by $p^{H'(H'-1)/2}$, using distinct Taylor powers. Its ordinary size is at most $O_I(B^{e I(I-1)/2}X^{O(I)})$, where the exponent constant is independent of I. Taking I sufficiently large forces vanishing. The auxiliary polynomial has T-degree less than e, so Bézout bounds the points per class. This also proves the stated count upstairs by bounded fibers.

Multiplying by the number of slices and intervals gives
$$
 Y^{f-1} X^\kappa B^{1/E}
   +Y^{f-3/2}X^\kappa B^{1/m}
 \ll X^{a-(1-1/E)(a/f-\kappa)}
$$
up to $X^\epsilon$, since $B\le Y$ and $m\ge2$. The exponent is increasing in a. This proves (12) after dyadic summation. The fixed-field, large-sieve and determinant arguments give asymptotic exponents, with no computationally useful starting X asserted.

### 1.5 A polynomial cutoff at the other end

**PROVED-FULL [theorem | unchecked | class].** Fix **any** irreducible $P\in\mathbb Z[x]$ of degree $d\in\{4,8,16\}$ with positive leading coefficient. Apart from $O_\epsilon(X^{1-1/2000+\epsilon})$ arguments in $[X,2X)$, there is no positive integer y with
$$
 y^2\mid P(x),\qquad X^{31/32}\le y\le X^{t_*},\qquad
 \begin{array}{c|ccc}d&4&8&16\\\hline t_*&1.08&1.021&1.007\end{array}.           \tag{17}
$$
Fixed multiplicative factors at the ends are harmless. We count all such divisors, including composite ones. This uses the opposite factor in the ideal decomposition. The preceding argument cannot simply be reversed, since in this direction a rational graph over v really is possible.

#### A second family of integral columns

Write $y\asymp X^t$ in a dyadic block. Use (14) with $m=1$, $f=d$ and $k=2$. Here $P_0=P$ and we freeze the last $d-1$ coordinates of **$\beta$**, so $\beta_i=v+c_i$, $|\beta_i|\asymp Y=X^{t/d}$, with $\mathbf u$ and v of size $O(Y)$. For fixed $\beta$ there are boundedly many y up to the fixed factors in the balancing proof. For each such y the number of x is $O_\epsilon(X^\epsilon)$ by the congruence modulo $y^2>X$ and the root bound $O_\epsilon(y^\epsilon)$. For this bound even at bad primes, the resultant with $P'$ bounds the derivative valuation at all sufficiently deep roots. Two roots in one class modulo $p^{1+v_p(\operatorname{Res}(P,P'))}$ must then agree to within this bounded loss of the full depth by Taylor expansion.

Assume distinct $c_i$. We will remove a further small set of $\mathbf u$ below. With $z=x^{-1}$ use
$$
 w_i=\alpha_i/x=D(L-\theta_i z)/(v+c_i)^2.
$$
The equations give a rational surface in $(v,x,\alpha)$ off the denominators. Use $x^J$ times the following columns, $K\ge0$ rational and $KJ$ integral.

1. $v^i z^j$ for $0\le i\le KJ$ and $0\le j\le J$.
2. For each $1\le r\le J$ take $w_1^h w_2^{r-h} z^j v^b$, $b=0,1$, with $j=0$ and all $0\le h\le r$, then $h=r$ and $1\le j\le J-r$.
3. For **each** $i>2$ take $w_i^r w_1^h w_2^{J-r-h} v^b$ with $1\le r\le J$, $0\le h\le J-r$, $b=0,1$.

All third-family columns use the full J powers. To prove independence look first at $v=-c_i$ for each $i>2$. Change the two powers of v to $1,v+c_i$. For fixed r and b the leading terms of order $2r-b$ have the common nonzero polynomial factor $(L-\theta_i z)^r$ times a basis of polynomials of degree $\le J-r$ up to nonzero constants. Different $(r,b)$ give distinct orders. Remove these families, then use the orders $2r-b$ at infinity in family 2 as in §1.4. The columns are integral at the points and their number and mean height exponent are
$$
 H=(K+d)J^2+O(J),\qquad
 J\left(1+\frac td\frac{K^2/2-2(d-1)}{K+d}\right)+O(1).
$$
The contribution to the numerator from family 2 is $-2$ and from family 3 is $-2(d-2)$. Partition into $O(X^\kappa)$ intervals of v of length $B=Y X^{-\kappa}$. The same Taylor determinant in two variables, now of weights $\kappa,1$, cuts the surface to boundedly many curves when
$$
 0<\kappa<t/d,\qquad
 \kappa>\frac9{8(K+d)}
 \left(1+\frac td\frac{K^2/2-2(d-1)}{K+d}\right)^2.                         \tag{18}
$$
Use the $(v,x)$ plane directly after clearing denominators. As before, verticals cost $O_\epsilon(X^\epsilon)$ each, and curves of x-degree at least two cost $O_\epsilon(B^{1/2}X^\epsilon)$. It remains to bound degree one.

#### Congruences among differences of conjugates

We record the elementary estimate used to handle denominators. In a fixed normal field R with all embeddings put $M=\binom d2$, and take the M linear forms $\lambda=c_i-c_j$, $i<j$, in $h=d-1$ variables. Every two are independent over R because the full embedding matrix is invertible and all differences annihilate the first basis vector. Let $0<\sigma<1/2$. Outside $O_\epsilon(Y^{h-\sigma+\epsilon})$ tuples $\mathbf u$, all $|\lambda|\ge Y^{1-\sigma}$ in every embedding and
$$
 \left(N_R\operatorname{lcm}_{\lambda}(\lambda)\right)^{1/[R:\mathbb Q]}
       \gg Y^{M-(2M-1)\sigma}.                                               \tag{19}
$$
The ideal lcm uses the maximum at each prime ideal. The archimedean assertion follows by fixing all but one coordinate with a nonzero coefficient and counting in a strip.

For a place over p let b be the second largest of the M valuations of the forms. Put $q=\prod p^{a_p}$, $a_p$ the maximum of $\lfloor b/e_{\mathfrak p}\rfloor$ over places at p, with $e_{\mathfrak p}$ the ramification index. The ratio of the product norm to the lcm norm, raised to $1/[R:\mathbb Q]$, is $\ll q^{M-1}$ by summing over places. The rounding costs a constant only at ramified primes. We show $q\le Y^\sigma$ with the claimed exceptions.

* If $p>Y^{1-\sigma}$ divides q, eliminate one variable between the two vanishing forms, using a fixed nonzero coefficient. A nonzero linear form in the other variables results. Its identically zero **value** costs $O(Y^{h-1})$ tuples. Otherwise its norm has polynomial size and only boundedly many such prime divisors for each choice of the other variables. The remaining variable has $O(1+Y/p)$ choices, as all sufficiently large primes avoid the fixed coefficients.
* Otherwise $q>Y^\sigma$ gives a divisor $Y^\sigma\le n\le Y$ by multiplying prime factors with multiplicity. For each $p^a\parallel n$ choose a place and two forms vanishing there to depth at least $ae_{\mathfrak p}$. There are $O_\epsilon(n^\epsilon)$ assignments. At each prime a fixed nonzero minor determines two integer coordinates from the others modulo $p^a$, up to bounded loss at a fixed finite set. This follows by multiplying by the adjugate and using $v_{\mathfrak p}(z)=e_{\mathfrak p}v_p(z)$ for integer z. Thus CRT gives $O_\epsilon(n^{h-2+\epsilon})$ classes modulo n, even if different coordinates are used at different primes. Counting in the box and summing over n gives $O_\epsilon(Y^{h-\sigma+\epsilon})$.

Together with the archimedean lower bound on all norms this proves (19).

#### Rational graphs have large denominators

Assume a curve $x=A(v)/C(v)$ has more than boundedly many integral points. As in §1.4 its coprime integer polynomials can be taken of polynomial height. If C is nonconstant, $C(v)$ divides their nonzero resultant at each such point, giving $O_\epsilon(X^\epsilon)$ points. Otherwise write $x=G(v)/D_0$ with $D_0>0$ and $\gcd(D_0,\operatorname{content}(G))=1$. Constants cost $X^\epsilon$ pairs, so let $n=\deg G\ge1$.

At the points $(v+c_i)^2$ divides $D(L G(v)-D_0\theta_i)$. Hence unless
$$
 L G(-c_i)=D_0\theta_i,\qquad G'(-c_i)=0
$$
for every i we have $O_\epsilon(X^\epsilon)$ points, by first taking the value, then dividing the polynomial by $v+c_i$ and taking the value again. At the first nonzero value use its norm of polynomial size and the divisor bound on $N_R(v+c_i)$. With the two conditions, $G'$ is divisible by $(v+c_i)(v+c_j)$ for each pair. Integrate between $-c_i$ and $-c_j$ after the linear change to $[0,1]$. Clearing the bounded factorial gives
$$
 (c_i-c_j)^3\mid n!\,D_0(\theta_i-\theta_j).
$$
Consequently $D_0\gg Y^{3(M-(2M-1)\sigma)}$ by (19). With $\sigma=1/3$, $t\ge31/32$, $d=4,8,16$, this exceeds X for large X.

For $p^a\parallel D_0$, the solutions to $G(v)=0\bmod p^a$ occupy at most n classes modulo $p^{\lceil a/n\rceil}$. Otherwise interpolate at $n+1$ distinct such classes. Every Lagrange denominator has p-valuation at most $n(\lceil a/n\rceil-1)<a$, forcing all coefficients divisible by p. Hence there are $O_\epsilon(X^\epsilon)$ progressions of step $H_0\ge D_0^{1/n}$. On each one the number of points is
$$
 \ll_n 1+\min(B D_0^{-1/n},X^{1/n})\ll_n 1+B^{1/2}.
$$
For the second bound in the minimum interpolate the leading coefficient of G at $n+1$ points separated by $\gg_n H_0$ times the count, possible for counts larger than $2n$. Its absolute value is at least one, while $|G|\ll X D_0$ at each sample. This completes the curve count.

The total exponent up to $\epsilon$ is therefore
$$
 \max\{t(1-1/(3d)),\ t-(t/d-\kappa)/2\}.                                    \tag{20}
$$
For the first term we used all v in the exceptional tuples. Use $(d,K,\kappa)$ equal to $(4,0,.115)$ up to $t=1.05$, $(4,0,.105)$ above that, $(8,2,.083)$ and $(16,8,.0475)$ respectively. It suffices to check (18) and (20) at the two ends of each interval by convexity. This proves (17).

**Two higher powers [theorem | unchecked | class].** We also use $y^k\mid P(x)$ with $(d,k)=(8,6),(16,14)$ on $31/32\le t\le 1.053,1.02$ respectively (the upper endpoints in that order). Take $K=0$, $\sigma=.42$, $\kappa=.007,.0012$. In family 2 and 3 use $0\le b<k$ and replace the denominator exponent two by k. The distinct pole orders are now $kr-b$. The two leading quantities in (18) are
$$
 H/J^2\longrightarrow K+dk/2,\qquad
 \frac{\text{mean exponent}}J\longrightarrow
 1+\frac td\frac{K^2/2-(d-1)k^2/2}{K+dk/2}.
$$
Use these in the determinant price, i.e. $9/8$ times the square of the second divided by the first. The same graph proof uses only two of the k powers. Equations (19) and (20) apply with this $\sigma$ and the exceptional term $t(1-\sigma/d)$. The exact comparisons at the endpoints give the same power saving.

### 1.6 Consequences for the two moving problems

**PROVED-FULL [theorem | unchecked | class].** Use $Z=X^{31/32}$ and $Y_k(P)=\prod_{l>Z}l^{\lfloor v_l(P)/k\rfloor}$. Here and below l is prime. Absolute values are understood. With $t=p^4$, $C=t-1$ and signs in order $+,-$, put
$$
 F=(2t-1,t-2),\quad D=(1-4tC,t^2+4C),\quad
 A=-F^4,\quad B=(-16tC,16t^2 C),\quad G=|A+8B|,\quad T_j=A+jB .
$$
For sections take $B=r^8$ instead and $c=r^{16}+16$, with the [Theorem O loss](../../wave-20/fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L150-L205). Write
$$
 \mathcal N_-=\{r^4-2,r^4+2\},\qquad
 \mathcal N_+=\{r^4-2r^2+2,r^4+2r^2+2\}.
$$
These are the two factorizations of $B-4,B+4$.

Except on $O_\epsilon(X^{1-1/2000+\epsilon})$ **arguments** in the dyadic block, the following hold simultaneously. Every repeated prime above Z on the indicated factor exceeds $X^b$, the entire $Y_2$ is below $X^u$, and every valuation above Z is at most h.

| factor | b | u | h | $(f,m,a_*,K,\kappa)$ in (13) for $k=2$ |
|---|---:|---:|---:|---|
| both F and every member of $\mathcal N_\pm$ | 1.08 | 1.349 | 2 | $(2,2,1.302,1.57,.246994)$ |
| both D | 1.021 | 3.35 | 5 | $(2,4,1.300,4.65,.306211)$ |
| both G and all four $T_j$ | 1.007 | 7.365 | 14 | $(4,4,1.270,9.74,.037727)$ |
| c | 1.007 | 7.3544 | 13 | $(2,8,1.2912,10.90,.333844)$ |

Here (17) gives b and (12) gives u. This first table records the output of just those two methods. The stronger conclusions of §§1.18–1.21 supersede the upper endpoints and caps. Apply (12) to the whole divisor, so the upper cutoff includes joint hits. For c one can see (14) directly from $r^8+4i$ in the Gaussian integers. For the valuation caps, the third-root cutoff on the quartics is $11/12$, the sixth-root cutoff on D is $1.052$, the fourteenth-root cutoff on c is $14.149/14$, and the fifteenth-root cutoff on G and the endpoints is $14.671/15$. Each overlaps the pertinent lower deletion. These are sufficient bounds derived here. Classical higher-power estimates can also be imposed, for example [Heath-Brown, Lemma 1](https://arxiv.org/abs/1103.2028v1) on c at $k=10$ with its own unspecified positive saving, using ordinary residue counting below that lemma's range. The table and the numerical rate stated here require no such input.

Thus for c the surviving **single-square** window is
$$
 X^{1.007}<l<X^{7.3544}.                                                       \tag{21}
$$
This cuts inside both logarithmic ends of [R9 §1.7](ROUND9_REPORT.md#L210-L269). The number of pairs $(r,l)$ in the deleted ranges has the same power bound by the divisor estimate. This is a statement with denominator $X$ or, on restricting to primes, $\asymp X/\log X$. It neither gives a uniform bound at every r nor uses a density with denominator the number of moduli. The known short lift $463297^2\mid 67121^{16}+16$ survives the two power comparisons with $X=67121$.

#### A finite list of alternatives for MEB on the retained set

Let $h_\pm$ count how many of the two members of $\mathcal N_\pm$ have a repeat above Z. Each member has at most one and it is double. Indeed the third-power cutoff rules out higher powers and the product of two surviving primes exceeds the square-root cutoff. Let $h=\min(h_+,h_-)$. At the indicated large primes these factors and c are pairwise disjoint by separability of $r^{32}-256$ and fixed resultants. Write $\ell_{>Z}$ for the exact loss retaining only those primes and still minimizing over the two branches. For each fixed $0<\delta\le1/32$, off a further $O_{\epsilon,\delta}(X^{1-\delta+\epsilon})$ arguments,
$$
 0\le\ell(r)-\ell_{>Z}(r)\le\delta\log X .                                    \tag{22}
$$
Use [R8 (9)](ROUND8_REPORT.md#L232-L248) at $X^{1-\delta}$ on $r^{32}-256$, with the nonnegative local costs bounded by the repeat. This also handles the common endpoint choice. The alternatives are as follows.

* With no c repeat above Z and $h\le1$, $\ell_{>Z}/\log X\le1.349$. With $h=2$ it is greater than $2.16$.
* With exactly one such c prime and $h=0$, the price at multiplicity two is $\log_X l$, at multiplicity three it is $\tfrac74\log_X l$. The respective boundaries for a price of two are $X^2$ and $X^{8/7}$. Multiplicity at least four already gives a price above three.
* With two or more such c primes, or one and $h\ge1$, the price is greater than $2.014$ in either case. Every hit costs at least one log of its prime.

In particular the density version of MEB, meaning $o(X)$ exceptions for each fixed positive excess over two, is equivalent to density-zero bounds for the robust excess patterns just listed and for the two single-prime tails with **each fixed positive exponent margin** above their boundaries. One direction uses the lower bounds. The other takes $\delta$ smaller than the requested margin, then shrinks the two tail margins accordingly. There is no control here of all exceptional odd arguments. The strict unconditional inequality in Theorem O remains open. Section 1.9 separates the trusted implications.

#### The selector, including higher valuations

Put $R(P)=\prod_{l>Z}l^{(v_l(P)-1)_+}$ locally in this paragraph and $W=R(F)^4R(D)R(G)\min_{j=2,-4}R(T_j)$. As in [R8 (11)](ROUND8_REPORT.md#L248-L276), for either orientation at prime starts after the same additional deletion,
$$
 W\le J_8^3J\min(r_2,r_{-4})\le X^{4\delta} W,                                 \tag{23}
$$
where $J_8,J,r_j$ retain **all** primes in the notation of [R7 (4)](ROUND7_REPORT.md#L145-L187). Use (9) there on the product of the six factors through $X^{1-\delta}$ and include the C large squares by R8 spacing at Z. The stable height is $p^{o(1)}\max(1,J_8^3J\min(r_2,r_{-4})/p^4)$ for the stated adaptive frames.

Thus on the retained set each orientation has an exact dichotomy on F. Either $R(F)=1$, or it consists of a single prime in
$$
                              (X^{1.08},X^{1.349}).
$$
In the latter case $W>X^{4.32}$, already larger than $p^{69/16}$ by a power for large X. The stable height exponent there is at least $.32-o(1)$. This is an implication about surviving hits, with no assertion of their infinitude. In the former case if
$$
 h_D+h_G+\min(h_{T_2},h_{T_{-4}})\ge5,\qquad h_P=\sum_{l>Z}(v_l(P)-1)_+,
$$
then $W>X^{5.035}$. Below this count the individual log weights still matter. A sole double hit could matter only on G or F. The surviving lower and upper square-root cuts on G both apply before imposing the price condition. To obtain a strict selector exponent below $5/16$ it still suffices to bound $W$ with a fixed power margin on the retained set, choosing $\delta$ accordingly, and to handle excluded prime starts separately.

#### Simultaneous price certificates

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Determinant script](scripts/divisors_r10.py) · [inputs and rational margins](divisors_r10.json) · [valuation optimizer](scripts/repeat_r10.py) · [primal and dual witnesses](repeat_r10.json). For each factor collect $z_v=\sum_{l>Z,\ v_l(P)=v}\log_X l$ for $2\le v\le h$. Every nonempty entry exceeds b. For every k including 1,
$$
 \sum_v\lfloor v/k\rfloor z_v\le b_k+O(1/\log X)
$$
with $b_1=d$ and $b_k$ given by (12) or the size bound $d/k$. For c both $f=2$ and $f=4$ are available. For D take $f=4$ at k three. Enumerate the nonempty possible support sets with $b\sum v\le d$. Shift by b on each coordinate. The checker verifies infeasibility by a negative residual budget, or a nonnegative dual majorant and matching feasible solution at zero error. Strictly infeasible supports stay infeasible eventually. Fixed dual prices absorb $O(1/\log X)$ with a bounded multiplicative constant after exponentiation. These are optima of a relaxation.

| factor | supports tested | feasible | maximum price | maximizing valuation support |
|---|---:|---:|---:|---|
| F | 1 | 1 | 1.349 | 2 |
| D | 8 | 8 | 5.679 | 2,5 |
| c | 73 | 70 | 12.8702 | 3,8 |
| G and endpoints | 74 | 71 | $18993/1375$ | 3,11 |

The price is $\log_X R$ except on c where it is the exact $L_8/\log X$ above Z. In particular $\ell_{>Z}/\log X\le 15.5682+O(1/\log X)$, also immediate from $L_8\le(7/4)\log Y_2$ on these primes and the branch bounds. This coarse corollary does not give the price two. The useful content is the two-ended deletion and the list of surviving configurations.

The field checks include both signs, all endpoints, the four quartic factors and the Gaussian identity for all three short lifts in the R8 census. Eight sample evaluation matrices over $\mathbb F_{1009}$ have full ranks $121,59,136,126,124,220,147,226$. Sampling covers distinct base points as well as all rotations. An initial test with too few distinct bases had ranks 48 of 59 and 134 of 136, so the generator now sizes the sample by the largest residue block. These small matrices exercise the column selection and integrality. They do not certify the asymptotic determinants, specialization argument or denominator sieve.

### 1.7 The full signed word, its inactive lattices and its price

**EXACT-COMPUTED [theorem | unchecked | instance].** The [R9 example](ROUND9_REPORT.md#L301-L337) has **66 sources**, a Sturm prefix of 42 indices, a **19-dimensional** simultaneous sign target and a **two-dimensional** pair projection. The $.21389$ figure is an inverse slope test on four grouped images. It is not a measured variance of a rank-66 positive definite matrix.

**Arithmetic identification.** Work at 2730 with the actual [R3 word](selectors_r3.json), Atkin–Lehner signs $(+,-,+,+,+)$ at $2,3,5,7,13$, and the 66 labels in increasing n order. In Fourier normalization write $a_j$ for the **signed** column including its R3 sign $t_j$. Number columns from one. Use a basis of the integral span of the sign-coefficient operators on $1\le n\le42$. The metric G is the positive definite trace form $\operatorname{tr}(UV)$ on this algebra, i.e. Euclidean metric on the 19 real packet entries. This metric is specified for this experiment. No comparison with a Hodge lattice is built in.

[PARI replay](scripts/sector_r10.py) · [integral coordinates](sector_r10.json). On plus modular symbols take the five simultaneous eigenspaces and kill the Eisenstein part by $T_{11}-12$. Verify all five actions. On the sign slice use the completed bad coordinate $U_p+W_pU_pW_p+\epsilon_p I$ and the prime-power recurrence with the shift $-\epsilon_p p$ as in [R1 B2](FINAL_REPORT.md#L35-L54). In particular the scalar on a raised packet is the coefficient of the normalized sign vector $h_\epsilon=\sum_{t\mid N/D}\epsilon(t)t h(tz)$ on that packet. The coefficient functional evaluated at $T_n h_\epsilon$ at index one is $a_n(h_\epsilon)$. This identifies the actual cusp labels. One must not restrict a bare bad U operator as an endomorphism of this sign space.

The calculation verifies linear reconstruction on **whole matrices** from a cyclic column, commutation on a basis and integral prefix generation. The 99 indices are the union of prefix and word. The trace matrix has determinant $25377171913194053991274325427093504000000$ and passes Sylvester's test. Both projected elliptic rows are compared with the R9 columns. The signed operator sum has rank one, acts by 13440 on $2730\mathrm{k}1$ and kills the other packets by the checked eigenrelations and line dimension. Write $A=[a_1,\ldots,a_{66}]$, $M=A\mathbf1$ and $e=M/13440$. Then $\|e\|_G=1$, $e^T G$ is the k evaluation and $M$ is primitive. The saturated elliptic cup has absolute value $430080=32\cdot13440$.

**Lattices.** Both A and the tail alone (columns 4 through 66) have all 19 Smith factors one. Even after **any one** deletion from A they are one for the remaining matrix. Write $u=\sum_{j=4}^{66}a_j$. The four-column sublattice $[a_1,a_2,a_3,u]$ has rank four with all four factors one, hence is saturated in its own span. Projecting onto the k and l rows changes this conclusion. The 66 projected columns have Smith factors $1,10$ and the four blocks $1,13440$. Thus grouping on those two rows costs index 1344, exactly as in R9. The simultaneous signed lift to the original 32 cusp labels multiplies each column by 32 on this sign slice. Its image in the unscaled prefix lattice has index $32^{19}$, exponent 32. The lift itself has disjoint supports and primitive signed columns in the free original-label lattice. On the marked line $M$ is the primitive response in the unscaled lattice. The integral splitting into $\mathbb Z M$ and the marked kernel costs index 13440, since $e^T G M=13440$ and the functional is primitive.

#### Protected rank and principal angles

Use *BS-20* *(private archive)* and *BS-22* *(private archive)*. Write $Q=A D^{-1} A^T G$ on the indicated target, with $D_{jj}=a_j^T G a_j$ in the unit-column metric and $D=I$ in the raw metric. The latter charges the same Euclidean source cost for each original Fourier generator. A symmetric lift with 32 entries per generator has squared source cost 32 times as large in original label coordinates, before any grouping. On the four-block target use its own induced metric and the four unit columns. For each Q use **its actual** $\eta=d\operatorname{tr}(Q^2)/\operatorname{tr}(Q)^2-1$. The least rank protected by that cap and determinant alone is $k=1+\lfloor d\eta/(1+\eta)\rfloor$ here. With $s=1-\sqrt{(d-k)\eta/k}$ the floor in the table is
$(\det Q)^{1/d}((d-k)s/(d-ks))^{(d-k)/d}$.

| target and metric | d | $\eta$ | k | BS-20 floor | $\lambda_k$ |
|---|---:|---:|---:|---:|---:|
| pair, four unit blocks | 2 | .625056 | 1 | .418791 | .418791 |
| pair, 66 unit columns | 2 | .291491 | 1 | 15.183346 | 15.183346 |
| sector, four unit blocks | 4 | .131616 | 1 | .377776 | .429884 |
| sector, 66 unit columns | 19 | .648161 | **8** | .339399 | 1.698550 |
| sector, 66 raw columns | 19 | 2.534471 | **14** | 593355.754 | 4057976.233 |

Thus there is no nonzero weak space in the two-row test. For the sector put $W$ equal to the spectral space of the first $k-1$ eigenvalues. These eigenvalues are all positive. Weak means unprotected by the two input statistics. Specify three arithmetic tests before using angles.

* $I_\Sigma=\mathbb Z u$ is the same **aggregate** inactive tail as in R9. Its angle to W is $80.629449^\circ$ in the unit metric and $71.161167^\circ$ raw. Removing the 63 separate tail columns instead leaves a zero quotient.
* $I_0=\ker(e^TG)\cap\mathbb Z^{19}$ uses all integral mark-zero combinations. The principal angles with W are $k-2$ zeros and one angle $9.373059^\circ$ or $18.823811^\circ$ respectively. The sine squared of the latter is $\|P_W e\|_G^2$, respectively $.02652405$ and $.10410888$. For example the compressed eigenvalue in this quotient is at least $\lambda_k(1-\|P_W e\|^2)$ by orthogonal expansion.
* $I_r$ uses precisely $r=k-1$ independent mark-zero letters, chosen by the initial index order. Since $e^T G a_1=-1$, use $a_j+(e^T G a_j)a_1$, $2\le j\le r+1$. These cost 64 original labels each, height at most one for $r=7$ and two for $r=13$. Their saturation indices are 1 and 2. In the latter case half the sum at positions $1,6,7,10,13$ in the list of thirteen represents the nontrivial torsion class. An integral word for it costs at most height 4 and support 1664. The nonzero principal angles in degrees are

| r | zeros | nonzero angles, rounded |
|---|---:|---|
| 7 | 0 | 40.68612, 50.70812, 60.04828, 73.41134, 77.22026, 80.22516, 86.11949 |
| 13 | 7 | 15.98616, 18.42517, 43.50424, 60.62117, 84.52928, 89.22292 |

For equal ranks, $\|P_W|_{I_r^\perp}\|=\sin\theta_{\max}$. Thus just matching rank leaves nearly all of some weak direction. The compressed least eigenvalues are $.545081$ and $1071173.319$, strictly below the respective $\lambda_k$. For $I_\Sigma$ they are $.462626$ and $176645.407$.

[Frame script](scripts/frame_r10.py) · [spectra](frame_r10.json) · [angle and pullback script](scripts/angles_r10.py) · [angles and quotient certificates](angles_r10.json). The scripts use exact rational characteristic polynomials, opposite signs at disjoint rational endpoints for the displayed target spectra and directed enclosures throughout the angle tests. For a line the mass in an eigenspace of eigenvalue x is the characteristic polynomial of the orthogonal compression divided by the derivative of the full polynomial, evaluated at x (Cramer's rule). For equal ranks use the Lagrange spectral projector and the eigenvalues of its compression to the inactive subspace, giving squared cosines. For the 13-dimensional test use the pair of orthogonal complements to remove the seven forced zero angles. The remaining six angles are strictly between zero and ninety degrees. Interval endpoints are integers scaled by $10^{13}$, with angles in degrees.

#### Quotient norms and witnessed costs

Record squared lattice minima separately, in the spirit of the [S05 check](../../wave-20/astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md#L82-L96). The quotient is by the **saturated** inactive lattice, retaining its index charge above. For each coset use its G-orthogonal representative in columns one and two of prices below. Measure this representative in G and $GQ$ respectively. In columns three and four minimize the $GQ$ and $GQ^{-1}$ lengths over real inactive translations first. Then minimize over nonzero integral quotient classes. Thus projection and change of metric are not silently interchanged.

| inactive and metric | G | compressed | forward quotient | inverse quotient |
|---|---:|---:|---:|---:|
| $I_\Sigma$ unit | 17.999257 | 57.340415 | 57.153991 | 8.110713 |
| $I_\Sigma$ raw | 17.999257 | 59119365.249 | 58963390.833 | .000023143 |
| $I_7$ unit | 3.992990 | 12.996577 | 12.634225 | 2.356676 |
| $I_{13}$ raw | 2.411952 | 10469895.926 | 7438045.288 | .00000080434 |
| $I_0$ unit | 1 | 4.320107 | 3.615749 | .231476 |
| $I_0$ raw | 1 | 5674724 | 4550481.873 | .00000017622 |

The exact first price for $I_\Sigma$ is $812939444/45165167$. The **marked** G price after this projection is $8444620800/45165167$. For $I_0$ multiply the entries by $13440^2$ for the marked class. For the two-row tail quotient the G price is $m^2/(13441^2+1)$ with $m=10,13440$ for the 66 terms and four blocks respectively. Its compressed eigenvalue is $20.059705$ or $1.499777$. All these figures are in Fourier units. Multiplying image generators by 32 multiplies squared G prices by $32^2$. Under corresponding rescaling of source lengths Q stays unchanged. A raw fixed-source comparison would rescale Q as well.

The computations use the unimodular completion of a primitive line or row Hermite reduction on the inactive columns. On the complement the quotient metric is the Schur complement. For $I_0$ the quotient of a positive form H has squared generator length $1/(e^TG H^{-1}G e)$. For the other full-sector quotients an exact rational triangular decomposition exhausts all vectors up to a candidate diagonal value after a checked unimodular reduction. At each step the remaining integer interval is bounded by an integer square root. Each minimum has just two signed witnesses. For $I_\Sigma$ all four prices in both metrics have integral pullbacks of height at most 3 and support at most 1536. For $I_7$ the first single Walsh generator witnesses all four minima, costing 32 original labels at height one. For $I_{13}$ the recorded pullbacks cost height 6 and support 1600. For $I_0$ the first generator has marked value $-1$. These are upper costs for the witnesses, not optimal lifts unless proved separately. The computations check the difference from the certificate in the integral span of the inactive letters, and check the torsion representative itself without any inactive shift.

### 1.8 A strict support certificate before allowing any padding

**PROVED-FULL and EXACT-COMPUTED [theorem | unchecked | instance].** On this very rectangle of 66 indices and 32 cusps, even with arbitrary real coefficients, the minimal sup norm for the primitive marked response is **one** and the R3 signed word is its **unique** minimizer. Hence all 2112 labels are compulsory at height one. The same statement holds for every tensor power of this rectangle for the tensor of the same mark, with all $2112^j$ labels at order j. Both statements concern the specified support alphabet.

In the integral basis above take the functional
$$
 w=(-1,1,1,9,0,7,-17,17,1,17,-26,2,1,-24,1,-7,1,25,14).
$$
The 66 **integers** $w a_i$ are between 1 and 2579, with sum 33588. For a cusp coefficient $x_{i,h}$ at the original index and cusp mask h put $z_{i,h}=t_i\chi(h)x_{i,h}$, $\chi(h)=(-1)^{\operatorname{bit}_1(h)}$ with bits numbered from zero. The sign packet response requirement implies
$$
              \sum_{i,h}(w a_i) z_{i,h}=32\cdot33588.                          \tag{24}
$$
At height one every term must attain its maximum. This also applies to complex coefficients by taking real parts. Conversely the signed word saturates every term, the Walsh sum kills the other signs, and the full packet computation gives precisely the desired response. Tensor the functional, retaining all positive products. No repeated rounding is necessary. On the 66 abstract signed columns one may optimize this dual margin. The 19 columns J listed as the sharp simplex in the receipt have $\mathbf1^T J^{-1}A\ge\mathbf1^T$ and $J^{-1}M>0$. Thus $\min_{wA\ge\mathbf1^T}wM=686795085162702366/23583554471065$ by matching feasible certificates.

This gives a cost test for the [D1 presentation change](../../coach_reviews/review_03_gpt_20261212.md). A claimed exact response at price t via a linear pullback P to this same rectangle must satisfy $t\|P\|_{\infty\to\infty}\ge1$. Equality forces full support with the prescribed signs. For a rational lift the common denominator, saturation and actual mark after clearing must be counted. In particular the 66-column **pair projection alone** has exact real price $672/673$. The dual is the difference of the two rows, whose absolute sum is 13460. At unequal entries take the sign of the difference times $672/673$, and on equal entries take the sign of the second times $(1047/1083)(672/673)$. This gives $(13440,0)$ exactly. It cannot realize the full mark at the same price by (24). The four projected blocks have price one by the same difference test. No homological interpretation of a derivative or transfer to varying levels enters.

**Single-index erasures.** Deleting one whole 32-label group leaves integral index one as computed above. The new real optimum over all remaining cusp coefficients is the same as the signed optimum on the remaining 65 columns. The lower bound follows by taking signed averages and the upper bound by the symmetric lift. All 66 optima are strictly above one. The least, at $n=1$, is
$1720027117909171/1719897603548597$. The greatest, at $n=130321$, is
$16455752374036923467948555753195/13009562443888945582335462493851$.
[Certificate evaluator](scripts/erasures_r10.py) · [66 exact primal and dual bases](erasures_r10.json). For each pattern put the 18 free columns and the signed saturated sum in a square matrix. Its inverse gives the primal solution and its last row gives a dual witness of $\ell_1$ cost one on the columns. The evaluator checks both exact constraints. The floating search was used only to propose the patterns.

**Integral heights through two, restricted to whole signed sums.** There are exactly two integral coefficient vectors $y$ on the signed columns with $Ay=M$, $\|y\|_\infty\le2$. One is $\mathbf1$. The other changes the entries at $n=1,2,9,18,50,81,150$ to $-2,2,-1,0,0,0,2$ respectively. It costs 2016 original labels at height two. Thus only deletion of 18, 50 or 81 permits this height in the symmetric integral alphabet. This last classification does not impose symmetry on arbitrary height-two cusp solutions.

[Enumeration](scripts/box_r10.py) · [integer recursion](scripts/box_r10.cc) · [kernel, nine slices and solutions](box_r10.json). Here are details of exhaustiveness. The 47 rows of K in the receipt belong to the kernel and $\det(KK^T)=\det(AA^T)$. Since the Smith factors of A are one, this proves full integral kernel generation by complementary covolumes (equivalently the primitive complementary maximal minors). Write $y^T=\mathbf1^T+x^TK$. Reduction modulo two shows that M is neither zero nor any column, forcing at least two odd coordinates and hence $y^Ty\le258$. Form the 48-row Gram H of K with $\mathbf1^T$ appended. For $v=(x,1)$, $\|y\|^2=v^T H v$ bounds every $|x_i|\le b_i=\lfloor\sqrt{258(H^{-1})_{ii}}\rfloor$.

In the exact triangular sum $\sum_i d_i(v_i+\sum_{j>i}\mu_{ij}v_j)^2$, use $S=2^{19}$ and $D=2^8$. For integral lower bounds on $D S^2\|y\|^2$ use terms
$$
 \lfloor Dd_i\rfloor\,
 \left(\left|S v_i+\sum_{j>i}\lfloor S\mu_{ij}\rfloor v_j\right|
                 -\sum_{j>i} b_j\right)_+^2
$$
with $b_{48}=1$. Round the final fixed term down as well. Enumerate from the nearest bracketing integers in both directions, stopping each side as soon as its nondecreasing cost exceeds the remaining budget. The script bounds the integer operations. In particular $\lfloor Dd_i\rfloor>258D/64$ permits stopping before squaring any residual above $8S$, and every retained product fits in signed 64 bits. At a leaf multiply out the actual integral vector and enforce the box. The last free coordinate runs from $-4$ to 4. The nine slices visited 1,745,436,883 nodes, reached 17,137 leaves and accepted two. The basis reduction used in discovery is dispensable for replay.

### 1.9 Two consequences under the trusted imports, including a power-saving distribution theorem

**PROVED-FULL [implication | unchecked | class].** In this section only, write E for [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound] from *the frozen statement* *(pinned Tier-1 external import)*. Use R for [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.GRH.generalized_riemann_hypothesis] from *the same release* *(pinned Tier-1 external import)*. The imports here use the designated Gate C convention. The cited comparison files specify the statements. They are not kernel replay receipts. The printed [rational abc file](../../../statements_only/statements_only/AbcInequalityRationals.lean#L16-L47) would by itself suffice in place of E in all the asymptotic conclusions below. The reverse implication to its tower-three constant is **not** obtained.

#### All starts, with the height price charged separately

For E let $H(\eta)=2^{(2^{(2^{\lceil64000/\eta\rceil})^{50}})^3}$ for $0<\eta<1/2$. For every odd $r\ge3$ with $32\log r\ge H(\eta)$ one has
$$
 \ell(r)\le W(r^{32}-256)
 <\log(2\operatorname{rad}r)+32\eta\log r .                                  \tag{25}
$$
Here $W(n)=\log R(n)$ for the full repeat, in Theorem O notation. Apply E to $256+(r^{32}-256)=r^{32}$ and use the disjointness of the three odd factors and the local inequalities in Theorem O. Thus E gives the **strong** MEB at coefficient one, even with the larger loss, uniformly. In Theorem O this puts the normalized log minimum at most $(-1+o(1))\log r$ on both branches.

For either orientation and **each** endpoint j in §1.6, sort the [primitive triples in R5 (1),(2)](ROUND5_REPORT.md#L9-L29) into positive-sum form. Their largest terms have sizes $\asymp p^{48},\asymp p^8$. Their radicals at odd prime starts are $p|CFDG T_j|/(J r_j)$ and $p|CF|/J_8$. In this display J and $J_8$ are the repeat products of R7, including the small primes. For fixed $\eta$ and all sufficiently large p, E gives
$$
 \log J_8\le(1+8\eta)\log p+O(1),\quad
 \log(J r_j)\le(1+48\eta)\log p+O(1),\quad
 J_8^3J\max_j r_j\ll p^{4+72\eta}.                                         \tag{26}
$$
In particular $\eta=1/256$ saves $1/32$ against $69/16$ even with the maximum. Letting $\eta$ decrease to zero gives stable selector exponent **zero**, with both endpoints and no exceptional primes. This last implication uses the [frame and period inputs of R7](ROUND7_REPORT.md#L144-L188). By the same argument each individual real price is at most $p^{o(1)}$. This does not supply a one-copy integral bound. The strict exponent deduction uses only the two individual radical comparisons and actual label pricing, without any balance or sign choice in (23).

#### A degree-uniform lower deletion without imports

**PROVED-FULL [theorem | unchecked | universal].** For any fixed irreducible integer polynomial of degree $d\ge3$ in (17) one can take
$$
        31/32\le t\le 1+1/(256d),\qquad \Delta=1/(16d)                         \tag{27}
$$
in the argument exception $O_\epsilon(X^{1-\Delta+\epsilon})$. Indeed the argument in §1.5 used only distinct roots, a nonzero constant coefficient and $d\ge3$, except at the final comparisons. In (18) set $K=3d/4$, $\sigma=1/3$, $\kappa=13/(15d)$. The mean in parentheses is positive and at most $1+(1+1/768)9/56$. Hence d times the determinant price is at most $2492905041/2877292544<13/15$. The graph denominator has lower exponent $(\binom d2+1)t/d>1$. In (20) the second exponent is at most $1-(1/15-1/256)/d<1-\Delta$ and the first is smaller still. This proves (27). In degree two, for $y\ge X^{31/32}$ the cofactor costs $O(X^{1/16})$ choices, each with $O(1)$ arguments by (10) of R8 after completing the square and allowing a fixed nonzero constant of either sign. In degree one this range is empty eventually.

#### The complete distribution of repeats

**PROVED-FULL [implication | unchecked | universal].** Fix nonconstant polynomials $P_1,\ldots,P_b\in\mathbb Z[x]$ whose product P is separable. Let $D\ge3$ bound the degrees of its irreducible factors, allowing the total degree to exceed D. At a positive integer n outside the zeros, set
$$
      U_i(n)=|P_i(n)|/\operatorname{rad}(|P_i(n)|),\qquad \Delta=1/(16D).
$$
The limiting vector U is formed by choosing independent Haar variables $x_l\in\mathbb Z_l$ and putting
$$
             U_i=\prod_l l^{(v_l(P_i(x_l))-1)_+}.                             \tag{28}
$$
Use normalized additive Haar, and replace by normalized Haar on units for the **prime** version. Correlations between all coordinates at the **same** prime are retained. In the following assertions the error is in **total variation**, hence uniform over arbitrary subsets of $\mathbb N^b$, even moving with X.

1. E implies that on uniform integer arguments $X\le n<2X$ the error is $O_{P,\epsilon}(X^{-\Delta+\epsilon})$. Any fixed residue progression of arguments is allowed after conditioning the local measures accordingly.
2. E and R imply the same error on uniform **prime** arguments in the block, with the unit law. E alone gives $O_{P,A}((\log X)^{-A})$ for every fixed A on primes. In all three cases a fixed unit progression for prime arguments is also allowed.
3. **Without either import**, the power estimate comparing integer arguments with (28) still holds if, in both vectors, one discards all primes $> X^{1+1/(256D)}$. For primes this truncated comparison uses R for the power rate or neither import for the log rates. These assertions include all small powers and all coincidences at the bad primes.

**Proof.** We first record exactly where the unrestricted claim needs E. For any fixed separable P of degree d it gives
$$
                         R(P(n))\ll_{P,\epsilon} n^{1+\epsilon}.             \tag{29}
$$
Here is an elementary reduction. Choose a nonconstant rational-coefficient polynomial f carrying all roots of P into $\{0,1\}$ and with all its finite critical values there. Start with the Galois-stable list of roots. If there are h nonrational members, apply the monic polynomial with those h roots, adjoining its critical values to the list of images. There are now at most $h-1$ nonrational members. Iterate, then affinely send the rational extremes to zero and one (for a singleton send it to zero). For any interior rational $a/(a+b)$ use $z^a(1-z)^b$ normalized to have value one there. It maps the interval to itself, merges its endpoints and has no other finite critical values. Include both endpoints before each such step. The number of distinct entries decreases. Composition preserves the required marking of all previous critical values.

Write $f=A/M$ with integral A of degree e and fixed positive integer M. The squarefree part of $A(A-M)$ has degree $e+1$ since exactly $e-1$ units of multiplicity are lost at the derivative zeros. Thus the radical of $M A(n)(A(n)-M)$ is at most a fixed multiple of $\operatorname{rad} P(n)\,n^{e+1-d}$. Sort the three signed terms and divide by their gcd, at most M. The resulting largest term has size $\asymp n^e$. By E the radical is $\gg n^{e(1-\eta)}$. Take $e\eta<\epsilon$ to get (29). No comparison of this degree with the printed tower is made. For the unrestricted claims, choose $\epsilon<1/(256D)$ here. Every repeated prime is then below the stated truncation eventually.

By (27) applied factor by factor, apart from $O_\epsilon(X^{1-\Delta+\epsilon})$ arguments, all repeated primes up to that truncation lie below $X^{31/32}$. Distinct irreducible factors can meet only at bounded primes. By [R8 (9)](ROUND8_REPORT.md#L232-L248) the product of all the remaining repeats is $<X^\Delta$ apart from the same number of arguments, since $1-\Delta>31/32$. This step applies to the truncated P even without E. It costs only an additional log factor to restrict to primes. For the reference law put $U_*=\prod_i U_i$. The local root bound of §1.5 gives $\Pr(d\mid U_*)\ll_{P,\epsilon}d^{-1+\epsilon}/\operatorname{rad}d$ by comparison with the repeat of P. More precisely the $d^\epsilon$ can be replaced by $C^{\omega(d)}$ with fixed C. This bound holds also under unit conditioning, and up to a fixed factor under fixed progressions. Consequently the product in (28) is finite almost surely, and
$$
       \mathbb E\big[U_*^{1-\epsilon}\tau(U_*)^B\big]<\infty
$$
for every $\epsilon>0$, fixed B, by the Euler product for the divisibility majorant. All statements also hold after the truncation.

For any event function $|g|\le1$ on the repeat vectors use coordinatewise divisor inversion $g(u)=\sum_{d_i\mid u_i} h(\mathbf d)$, with $|h(\mathbf d)|\le\prod_i\tau(d_i)$. Truncate at $d=\prod_i d_i\le X^\Delta$. The loss is $O_\epsilon(X^{-\Delta+\epsilon})$ in both laws by the preceding bounds, since the absolute sum costs at most $\tau(U_*)^{2b}$ and on the arithmetic sample $U_*\ll X^{\deg P}$. At these d the events are just
$$
                         d_i\operatorname{rad}(d_i)\mid P_i(n)
$$
for every i. Their modulus divides $d\operatorname{rad}d$ and the number of classes **at the lcm modulus** is $O_{P,\epsilon}(d^\epsilon)$ by using one deepest equation at each prime. For a fixed progression include its modulus as well, at a fixed extra cost. The error per class is $O(1/X)$ on integer arguments and $O(X^{-1/2+\epsilon})$ on primes under R, by the standard GRH prime number theorem for progressions (the primitive Dirichlet explicit formula and removal of Euler factors). Nonunit classes give zero on these primes. The summed error is smaller than claimed. Without R truncate the prime comparison instead at $(\log X)^{2A+4}$. In the arithmetic tail between this and $X^\Delta$, use $U_*=d$ only as the necessary divisibility $d\operatorname{rad}(d)\mid P(n)$ and the ordinary root count. Its normalized cost, including divisor weights, is
$$
 \ll_\epsilon \log X\sum_{(\log X)^{2A+4}<d\le X^\Delta}
           d^\epsilon(1/(d\operatorname{rad}d)+1/X)\ll_A(\log X)^{-A}.
$$
The main comparison now follows by Siegel–Walfisz with an arbitrarily high log saving. This completes the proof.

#### A narrower assumption for the two moving problems

**PROVED-FULL [implication | unchecked | class].** The next reduction is first given with an external premise for comparison. Sections 1.18–1.21 prove it without the premise. In place of E one may use just the large-prime proposition of [F20, introduction lines 197–206](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/01-introduction.tex#L197-L206) [CONDITIONAL-PREPRINT, no gate credit]. Use its proof in [§11](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/11-tail-proof.tex) only as an external input. The proposition states an unspecified positive saving for each fixed primitive irreducible quartic with positive leading coefficient on arguments $X<n\le2X$ with some **prime** $l>X$ and $l^2\mid f(n)$. It needs no local admissibility. This is stronger information on a particular event than the comparator's density assertion. Compare [Batch B §1.7](../../wave-20/astra63_w20_intake4_batch_b_p0p1_arithmetic.md#L246-L271). We need no numerical value of its saving.

By this input and (17), after a power-saving deletion **all** of $R(F)$ and the four $R(\mathcal N)$ in §1.6 equal one simultaneously, at integer or prime arguments, in both orientations. The quartics are Eisenstein at 2 or reciprocal to one such. The open interval at the lower endpoint of F20 costs at most one input. Thus (23) reduces the selector on this retained set to $R(D)R(G)\min_j R(T_j)$ within $X^{4\delta}$. The same proof as for (28) gives a power rate on integers for the **untruncated** joint law of any fixed tuple there whose irreducible factors all have degree four, or degree at most two. The rate exponent may be taken to be the minimum of $1/64$ and the finitely many power savings of the proposition, allowing an $\epsilon$ loss. For the prime power rate add R. For the prime log rates F20 alone suffices.

More precisely, among odd arguments, integer or prime, density MEB is now **equivalent**, separately on either population, to the following two counts being of relative density zero for every fixed $\epsilon>0$.
$$
 \begin{split}
 &\exists\,y\in\mathbb Z_{>0}\quad y^2\mid r^{16}+16,\qquad
                          X^{2+\epsilon}<y<X^{7.3544},\\
 &\exists\, l\ {\rm prime}\quad l^3\mid r^{16}+16,\qquad
                          X^{8/7+\epsilon}<l<X^{16/3+\epsilon/2}.
 \end{split}                                                               \tag{28a}
$$
The same equivalence holds for a power saving, allowing the power to depend on the margin. For necessity use $L_8(c)\ge\log Y_2^{\rm full}(c)$ and the price at least $7/4$ for each cubic prime, directly from $\lambda(j)=(7j-8+\gcd(8,j))/8$. Here $Y_2^{\rm full}$ includes all primes. For sufficiency apply (22) with arbitrarily small fixed loss. Two distinct retained repeated primes give $y$ their product of exponent $>2.014$ and any multiplicity at least four gives $y=l^2$ with the same lower bound. Both choices are below the upper cutoff by (12). This leaves only one double or one triple, exactly the two boundaries above. A prime whose cube divides c automatically meets the second upper cutoff for large X. Conversely the first event permits composite y built from **any** primes. A single-prime version of that test would miss double hits at different primes. Neither test is a uniform assertion over individual arguments.

### 1.10 A common inequality for integral tensors at all places

**PROVED-FULL [theorem | unchecked | universal].** This unconditional comparison works for any fixed number of factors. Its inputs are the tensor, linear maps on its factors and the actual integral lattices. The proof uses no conjectural comparison theorem.

Let $T\ne0$ over a number field K have $d\ge2$ legs of dimensions $r_i$. For an embedding $\sigma$ write
$$
 C_\sigma=\inf_{g_i\in{\rm GL}_{r_i}(\mathbb C)}
  \log\frac{\|(\bigotimes_i g_i)\sigma T\|_F}{\prod_i|\det g_i|^{1/r_i}}.
$$
At a finite place v use the discrete order $v(\pi)=1$. For arbitrary invertible matrices $g_i$ over $K_v$ the local **gain** is
$$
 c_v=\min_{\mathbf j} v\big(((\bigotimes_i g_i)T)_{\mathbf j}\big)
                 -\sum_i v(\det g_i)/r_i .
$$
Use identity at all but finitely many places. Suppose $C_\sigma>-\infty$ at every embedding, the usual tensor semistability condition. With a,b the two largest leg dimensions, **counting repetitions**, we have
$$
 \boxed{\quad
 \frac{\sum_{\sigma:K\hookrightarrow\mathbb C} C_\sigma-
                  \sum_{v\ {\rm finite}} c_v\log Nv}{[K:\mathbb Q]}
                      \ \ge\ \frac14\log(ab).
       \quad}                                                                \tag{29a}
$$
All logarithms here are natural. Each finite gain can be optimized. Improvements over the identity can occur at only finitely many v, since their nonzero values have a fixed positive lower bound by discreteness and any finite set can be used simultaneously. On extension the old choices scale both sums by the degree, including ramification. New competitors are allowed over the extension too. For a full-rank square matrix the optimized left side is exactly $\frac12\log a$ by SVD, Smith reduction and the product formula for its determinant. The diagonal of ones gives equality in every arity by taking identities and applying the result. We recover a determinant comparison with no loss for a large-place set.

Three points in the proof are useful for the archive. A contraction at a single complex embedding has to come from an integral vector. The surviving minor can be a vanishing fraction of the full matrix. The high-weight directions at different primes need have no common flag.

#### Obtaining a pair of equal dimensions

Pass to $K(i)$ if necessary and use one embedding per conjugate pair in constructions. Determinants at infinity count both. At each embedding take a tensor of smallest norm in the closure of the normalized orbit, by a bounded minimizing sequence. We can use determinant modulus one on every leg. Call the minimizing tensor, divided by $\exp C_\sigma$, the unit vector $\psi$. Its density matrix $\rho_I$ on a subset I is the Gram matrix of the rows when the I-indices form the row index. The nonzero spectra agree on complementary subsets. Differentiation at zero along $\exp(tB)$ for traceless Hermitian B on one leg gives $\rho_{\{i\}}=I/r_i$. Conversely a tensor with these marginals minimizes its norm since, after polar decomposition, its squared norm on a simultaneous exponential path is a positive sum of exponentials, convex with zero initial derivative. This gives a sufficient check for semistability when the balanced vector is reached in the orbit.

For power n choose normalizing matrices $g_{i,\sigma,n}$ and their inverses of norm $\le n^{C(T,K)}$ such that the transformed tensor, divided by $\exp C_\sigma$, is within $n^{-4}$ of $\psi$. In fact the feasible pairs of tolerance and matrix bound form a real semialgebraic set by elimination. The least bound, or its infimum plus one, grows at most polynomially in the inverse tolerance by one-variable semialgebraic growth. Use conjugate choices at conjugate embeddings. The normalized powers differ by $O(n^{-3})$ in norm.

Take two copies, interchanging positions 1 and 2 in the second, with the two largest dimensions first. Group corresponding sites. At every place use the tensor products of the indicated transformations, so the log costs of this construction double. At a chosen embedding let $\Psi$ be the corresponding product of the two limiting unit vectors. In the new format the first two dimensions are $m=ab$, and each remaining leg has dimension $r_i^2$. Every singleton density is uniform. Write $h(I)=-\operatorname{tr}\rho_I\log\rho_I$ for the original $\psi$, with zero terms omitted. The entropy for **every** separating cut of $\Psi$, containing the first leg, excluding the second and including a subset S of the other legs, is
$$
                h(1S)+h(2S)\ge h(1)+h(2)=\log m.                            \tag{29b}
$$
This is finite-dimensional strong subadditivity (Lieb and Ruskai) applied to $1S$ and the complement of $2S$, using purity. Below we work in this grouped format. Write $B_\sigma=2 C_\sigma$, $b_v=2 c_v$, $M=m^n$ and $N_i$ for the dimension of each nth-power leg, $N_1=N_2=M$. If $m=1$ the product formula suffices.

#### Local exceptional coordinates

Fix $\epsilon>0$. Include the finite primes with nonidentity maps and all primes of nonzero content or denominator in a finite set S. Use the local Smith form on **each** grouped map, dropping the outer integral unimodular matrix. In the inner integral unimodular basis the diagonal factors give weights equal to their valuations minus their average on that leg. Every entry has valuation plus the sum of its weights at least $b_v$. On powers, on each leg all but $O(N_i e^{-c n})$ words have weight at most $\epsilon n$ by the bounded-sums inequality. All entries away from those exceptional words have valuation at least $n(b_v-d\epsilon)$. Here c can depend on the fixed choices and $\epsilon$.

At each leg $i\ge3$ impose on $x_i\in{\cal O}_K^{N_i}$ vanishing on the exceptional coordinates in the **contragredient** basis modulo $\mathfrak p_v^{Ln}$ at every such v. Take a fixed integer L large enough to dominate the worst valuation loss per copy plus $|b_v|+1$ at each v. The resulting lattice $\Lambda_i$ has log index $O(nN_i e^{-c n})$ by the product of the sizes of all target modules. Contracting on these legs gives a matrix. In the two surviving local bases outside the exceptional rows and columns its entries have valuation at least $n(b_v-d\epsilon)$, and everywhere at least $-O(n)$. The exceptional row and column counts are $O(M e^{-c n})$.

#### An integral Gaussian approximation at the archimedean places

Work separately on each $i\ge3$. Write $N=N_i$, $\Lambda=\Lambda_i$ and $A_\sigma=g_{i,\sigma,n}^{\otimes n}$ for the archimedean transformation with the two copies already grouped. It has determinant modulus one. We need integral contractions giving normalized vectors in the transformed coordinates
$$
                     Y_\sigma=t^{-1} A_\sigma^{-{\rm t}}\sigma(x),
       \qquad t=e^{\epsilon n},\qquad x\in\Lambda.                            \tag{29c}
$$
Use inverse transpose for bilinear contractions. In the direct sum over one embedding per conjugate pair use real coordinates $\sqrt2(\Re,\Im)$ on each component. A standard real Gaussian then gives standard circular complex coordinates of second moment one. We can choose Y centered, with covariance at most identity in these real coordinates, and couple it to a standard Gaussian Z with
$$
                        \mathbb E\|Y-Z\|^2=o(N).
$$
The field is fixed in this limit.

Use the image lattice $\Gamma$ in (29c) with the discrete Gaussian of variance parameter $1-u$, $u=1/n$ for $n\ge2$. For any full lattice L in real Euclidean space set
$$
 \theta_L(s,z)=\operatorname{vol}(L)\sum_{l\in L}
             (2\pi s)^{-\dim(L)/2}\exp(-\|l-z\|^2/(2s)).
$$
Poisson summation gives $\theta_L(s,z)\le\theta_L(s,0)$ and $\theta_L(s,0)\ge1$. Completing the square bounds the moment generating function by that of the ordinary Gaussian of the stated variance, hence the covariance bound. Add independent centered Gaussian noise of covariance $uI$. The resulting density relative to standard Gaussian at z is
$$
        \theta_\Gamma(u(1-u),(1-u)z)/\theta_\Gamma(1-u,0).
$$
The denominator is at least one. For the numerator first enlarge the underlying lattice to all algebraic integer vectors, losing the index $\exp(o(N))$ in the upper bound on the normalized sum.

To estimate this centered sum work in the original Minkowski lattice with ellipsoid axes given by $\sqrt{u(1-u)}\,t$ times the singular values of $A_\sigma^{\rm t}$. Each log singular value is a sum of n choices with mean zero and range $O(\log n)$ per choice. The fraction of axes below $\exp(\epsilon n/2)$ is $O(\exp(-c n/\log^2 n))$. Increasing these short axes to this length increases the unnormalized sum and costs just $\exp(o(N))$ in volume, since the log ratio on any one is $O(n\log n)$. In the Poisson dual sum the quadratic form now dominates $\exp(\epsilon n)$ times the identity. The sum is at most $(1+O(\exp(-c_1 e^{\epsilon n})))^N$ since the original lattice is a product of N copies of one fixed field lattice. The density ratio is therefore $\le\exp(o(N))$.

For clarity this gives mean square coupling at cost $o(N)$ by Gaussian transportation. In one dimension an increasing map v from a standard Gaussian G to a smooth positive density gives relative entropy
$$
 \mathbb E[(v(G)^2-G^2)/2-\log v'(G)]
  =\mathbb E[(v(G)-G)^2/2+v'(G)-1-\log v'(G)] .
$$
Use integration by parts. The mixtures here have smooth Gaussian tails above and a positive Gaussian lower bound from the zero lattice vector, also on each fixed conditional line, justifying truncation. The last two terms after the square have nonnegative sum. Use conditional increasing maps one coordinate at a time and the chain rule for relative entropy. The cost is at most twice the relative entropy, which is $o(N)$ by the density bound. Removing the noise costs another $o(N)$ in squared distance. This proves the coupling without paying per-coordinate rounding errors or assuming independent integral coordinates.

#### Why a large minor survives

Use independent couplings for the legs. At every embedding, apply (29c) to the archimedean transformed tensor divided by $\exp(nB_\sigma)$. By the covariance bound, contraction on any list of legs has expected squared norm at most the input squared norm, here $O(1)$. At the selected embedding we can replace the input by $\Psi^{\otimes n}$ at mean square cost $O(n^{-6})$. On this tensor replacing Y by Z costs $o(1)$ in mean square. Indeed telescope in the contracted legs. For a difference on one leg first average over the other legs by the covariance bound. The remaining expected squared error is at most $\mathbb E\|Y_i-Z_i\|^2/N_i$ by the **original** uniform singleton. No assertion about uniformity of a marginal after a preceding contraction is needed.

Here is the continuous Gaussian calculation. Set $v_n=n^{5/6}$. On every cut separating legs 1 and 2 one may delete a part of Frobenius norm $o(1)$ from $\Psi^{\otimes n}$ to obtain squared operator norm at most $e^{v_n}/M$. Indeed sample a positive Schmidt weight (squared singular value) by that weight. The mean of minus its logarithm is at least $\log m$ by (29b). The mass above the cutoff in the nth product tends to zero by the bounded-sums inequality. There are finitely many cuts. The deletions are allowed to differ from cut to cut.

After each contraction by an independent standard circular Gaussian the same assertion holds with probability tending to one, allowing another factor $e^{v_n}$ in the squared operator bound. For a remaining cut $A|B$ and the leg C about to be removed, use the two bounds on $A|BC$ and $AC|B$. If the previous squared bound was R, projecting off the actual top singular vectors on side A with squared singular values above $4R$ costs $o(1)$ in Frobenius norm by the singular-value perturbation inequality. Do the same on B. These two projections commute. The resulting tensor has both squared marginal operator norms at most $4R$, and the deletion has norm $o(1)$. Its contracted deletion still has norm $o(1)$ in probability by the second moment. For the retained tensor, with slice matrices $T_j$ on $A|B$, Wick's rule gives
$$
 \mathbb E\Big\|\sum_j Z_j T_j\Big\|_{S_4}^4
  =\operatorname{tr}\Big(\sum_j T_j T_j^*\Big)^2
    +\operatorname{tr}\Big(\sum_j T_j^* T_j\Big)^2
  \le8R\sum_j\|T_j\|_F^2 .
$$
Thus deleting squared singular values above $R e^{v_n}$ again costs $o(1)$ in probability, by dividing the fourth moment by the threshold. The intermediate norms are bounded in probability by their second moments. More explicitly, restrict before the step to norm at most n and previous errors below deterministic cutoffs tending to zero, then use the conditional estimates and Markov. This proves the induction simultaneously on the finite list of remaining separating cuts. It avoids a joint spectral projection for overlapping cuts.

At the end the Gaussian output has expected squared norm one and fourth moment at most $2^{d-2}$, by conditioning on each vector and using the ordinary Gaussian fourth moment of a Hilbert-valued linear image. Thus with fixed positive probability its norm is at least $1/2$. Use the coupling and the preceding estimates. By taking a sufficiently large constant in the second-moment bounds on all embeddings we obtain an actual integral choice for which

* the normalized transformed matrices have bounded Frobenius norms everywhere at infinity,
* at the selected embedding the norm is at least $1/3$ and the matrix is within $o(1)$ in Frobenius norm of one with squared operator norm at most $e^{(d-1)v_n}/M$.

The physical matrix over K therefore has rank at least $k=\lfloor M e^{-d v_n}\rfloor$. Otherwise project the approximant to the true column space. Its norm would be at most $\sqrt{k e^{(d-1)v_n}/M}=o(1)$ there. The argument includes $d=2$ without any Gaussian choices.

#### Paying for the same minor everywhere

Take any nonzero k-rowed minor $\Delta$ of the physical matrix. At each v in S, expansion in the chosen local bases shows
$$
             v(\Delta)\ge nk(b_v-d\epsilon)-o(nk).
$$
Indeed at most $O(M e^{-c n})=o(k)$ rows or columns are exceptional. The other entries have the indicated valuation floor. Any minor in the original basis is an integral local combination of these minors by Cauchy–Binet. At all other finite places the valuation is nonnegative.

At infinity we must still undo the two surviving leg transformations. For each one the product of the k largest inverse singular values is at most $\exp(o(nk))$. Indeed only a fraction $O(\exp(-c n^{11/12}/\log^2 n))$ of the M log singular values exceed $n^{23/24}$, by the same bounded-sums estimate. Even charging $O(n\log n)$ each on that fraction costs $o(nk)$. Use the operator norm of the kth exterior power, then AM–GM on the squared singular values of the transformed matrix. We obtain
$$
 \log|\sigma\Delta|
       \le nk(B_\sigma+(d-2)\epsilon)-\tfrac k2\log k+o(nk).
$$
The term $(d-2)\epsilon$ restores the scales in (29c). Apply the ordinary product formula to this one minor, divide by $nk$, use $\log k/n\to\log m$, and send $\epsilon$ to zero with the finite data fixed. Dividing the resulting inequality by two proves (29a).

**Subspace form [implication | unchecked | class].** For example take a rank-r rational subspace W in $E\otimes F$, with $\dim E=e,\dim F=f$, and use a basis to form the tensor of format $(r,e,f)$. Assume tensor semistability, as in (29a). Give E,F arbitrary local determinant-normalized metrics induced by matrices, standard almost everywhere. The log exterior height of the basis $h_\wedge(W)$ uses the Hilbert exterior norm at infinity, maximum of minors at finite places, and the same place weights as (29a). Then
$$
               h_\wedge(W)/r\ \ge\ \tfrac14\log(\max(re,rf,ef)/r^2).         \tag{29c'}
$$
Indeed optimize only on the first leg in the given E,F metrics. On the full-row-rank matrix archimedean orthogonalization gives $\frac12\log r$ plus log exterior norm divided by r. At finite places Smith reduction gives the corresponding exterior valuation divided by r. To equalize its valuations exactly one can work after an extension with ramification index a multiple of r at each of the finitely many relevant primes, using an Eisenstein polynomial at all of them by CRT. This proves (29c'). It gives nonnegative exterior height for $r\le\max(e,f)$ under the stated hypothesis. It gives no general assertion of semistability of arithmetic tensor products. The same inequality uses arbitrary determinant-one positive forms, so a metric supplied by a Hodge realization is eligible once the underlying algebraic tensor, its lattice, and the metric determinant are identified.

#### A weighted slice theorem with local witnesses that can differ

**PROVED-FULL [theorem | unchecked | universal].** There is a robust version with no semistability assumption. Fix any arity $d\ge2$, let $m\to\infty$, let W be rational of format $m^d$ and take integers $D\ge1$ and $H=\prod_{p\mid H}p^{h_p}\ge2$. Suppose $DW$ is integral and $\|W-D_m\|_F=o(\sqrt m)$ where $D_m$ now has d legs. For each $p\mid H$ take *any* integral $L_p\equiv DW\bmod p^{h_p}$ with complex slice rank $s_p$. Then
$$
                 \sum_{p\mid H}(1-s_p/m)h_p\log p
                         \le\log D+o(\log H).                                \tag{29d}
$$
No moduli are fixed. For (A) this gives the **sharp fraction** $q/(q+b)-o(1)$ on taking $D=2^b$, $H=2^{q+b}$, $W=Z+G$. In particular the loss need not be estimated by an entropy bound multiplied by the number of tensor entries in log scale. This direct statement is for rational coordinates. In (3f) we use the selected-embedding argument already given there.

**Rational slices.** First an integral tensor with complex distinguished subspaces of dimensions $t_i$ in a slice decomposition admits rational ones of dimensions at most $dt_i$. We include the proof to justify the subsequent integral cost. The polynomial equations for a decomposition have algebraic coefficients and have a solution over a number field by the weak Nullstellensatz. Take all conjugate decompositions over a finite normal closure. On one leg let U be the distinguished subspace of a uniformly chosen conjugate. Maximize
$$
                         \mathbb E\dim(V\cap U)-\dim V/d
$$
over complex subspaces, choosing maximal dimension among maximizers. This V is unique by supermodularity under sum and intersection. Its dimension is at most $dt_i$ by comparison with zero, and it is rational by invariance under all automorphisms of $\mathbb C/\mathbb Q$ (use the unique reduced basis).

In the quotient by V the images B of U satisfy $\mathbb E\dim(J\cap B)<\dim J/d$ for every nonzero J by taking its inverse image. In a nonzero quotient choose $a<1/d$ strictly larger than all these finitely many ratios. Choose orthonormal basis matrices A for B and minimize
$$
          \mathbb E\log\det(A^* P A)-a\log\det P\qquad(0<P\le I).
$$
Empty determinants are one. A minimum exists. Along a sequence tending to singularity pass to a convergent subsequence of orthonormal eigenframes with eigenvalues in decreasing order. In the limiting eigenframe of each A take the first independent rows greedily. Their minor stays bounded below. The number taken in each tail is the dimension of the intersection with that limiting tail. Thus the average sum on these rows of minus log eigenvalues is bounded by $a'<a$ times the total sum, by summation by parts with $a'$ the largest intersection ratio. Cauchy–Binet shows that the objective tends to infinity. Differentiating towards $P^{1/2}(I-txx^*)P^{1/2}$ shows that the average orthogonal projector onto $P^{1/2}B$ is at most $a I$.

Apply the quotient on all legs. A zero quotient already suffices. Otherwise transform by these positive square roots. For each conjugate, the projected tensor is supported on the union of the corresponding slice subspaces. Its squared norm is at most the sum of squared projections to the separate legs' subspaces, since the projectors commute. Averaging gives a factor strictly less than one, so the tensor vanishes in the product quotient. This proves rational descent. For an integral tensor extend bases of the primitive integral intersections with the distinguished subspaces to unimodular bases. In them the entries are supported on the indicated union, giving actual integral slices. No coefficient height of an individual slice is used.

**Amplification.** Suppose the claimed inequality fails with excess $3\delta\log H$ for fixed $\delta>0$. Take $n\to\infty$ so slowly that $n\|W-D_m\|_F/\sqrt m\to0$, and put $M=m^n$. Then $W^{\otimes n}$ differs from $D_M$ by $o(\sqrt M)$ in Frobenius norm by telescoping. Put
$$
 a_p=h_p\lceil n(1-s_p/m-\delta)_+\rceil,\qquad H'=\prod p^{a_p}.
$$
We have $n\log D+2n\delta\log H\le\log H'\le n\log H$. Expand $(DW)^{\otimes n}$ using at each p its own $L_p+p^{h_p}R_p$. Terms containing at least $a_p/h_p$ copies of the second summand vanish modulo $p^{a_p}$. The **entire remaining sum** is integral of complex slice rank $\le dM e^{-2n(\delta/d)^2}$. Indeed for the p decomposition let $t_i$ be the dimensions of distinguished directions, $\sum t_i\le s_p$. In every remaining expanded word some direction has more than $n(t_i/m+\delta/d)$ distinguished occurrences. In bases adapted to these directions the dimension of all such words on that leg is at most $M e^{-2n(\delta/d)^2}$ by the binomial tail bound. Summing over the d legs proves the estimate. Apply rational descent *after* this amplification. We obtain integral local slice descriptions of ranks $o(M)$ uniformly at every p.

For each leg beyond the first two require the contraction vector to annihilate the distinguished integral vectors modulo $p^{a_p}$ for all p. This is a sublattice of $\mathbb Z^M$ of log index $o(M\log H')$. Take independent discrete Gaussians on the lattices with scales at most $t=(H')^\eta$, for a fixed small $\eta>0$. The covariance bound from (29c) applies. We can arrange that the normalized covariance has trace $(1-o(1))M$. To see this with possibly growing H, write $Z_\Lambda(s)=\sum_{\ell\in\Lambda}\exp(-\|\ell\|^2/(2s^2))$. Its log derivative in $\log s$ is the expected squared norm divided by $s^2$. At $s=t$ Poisson gives $\log Z_\Lambda(t)\ge M\log t-O(M)-\log[\mathbb Z^M:\Lambda]$, and at $s=1$ the upper bound is $O(M)$. Choose the scale of each vector anywhere in $[1,t]$ attaining at least the average derivative, using variance parameter one at the chosen scale. This gives the asserted trace for these choices, which suffice below.

For all but $o(M)$ indices every normalized coordinate in every contracted leg has variance at least $1/2$. Fourth moments are bounded by the Gaussian moment generating bound. By Paley–Zygmund and an upper tail cutoff a fixed positive fraction of labels in expectation have all their entries of absolute value between $1/2$ and a fixed constant. By boundedness there is a fixed positive probability of a positive fraction. Independently across legs the covariance upper bounds give expected squared norm $o(M)$ for the contracted normalized error. Thus some outcome on a positive fraction of indices gives a matrix within $o(\sqrt M)$ of a uniformly well-conditioned diagonal. Its rank is $\gg M$. For $d=2$ no contraction is needed.

Choose a nonzero k-rowed minor with $k\gg M$ of the integral contraction of $(DW)^{\otimes n}$. Its absolute value is at most $(C D^n t^{d-2})^k$ by Frobenius and AM–GM. At each p only $o(M)$ rows of a nonzero determinant term can come from the remaining low-rank integral matrix. The other entries are divisible by $p^{a_p}$. The lower bound is $(H')^{k-o(M)}$. Taking $\eta$ sufficiently small contradicts the preceding log bounds. This proves (29d).

**Sharpness at every rational ratio.** Choose integers $m>r\ge1$, $u=m-r$. There is a cyclic list of m integral vectors in $\mathbb Z^u$ such that every u consecutive vectors give a unimodular basis. Start with one cyclic basis. To insert one more vector at a gap prescribe determinant one in each of the u new windows. These linear forms are unimodular together. In the basis of the u preceding vectors in order, the window with $u-1-j$ preceding and j following vectors vanishes on the last $u-1-j$ basis entries and has coefficient $\pm1$ on the immediately previous one, for $0\le j<u$. This proves the induction.

Take an integral matrix P with diagonal one whose row i is supported on cyclic columns $i,\ldots,i+u$ and annihilates the list. Solve with the u following columns. Then $\operatorname{rank} P=r$, since the leading r-square is unit upper triangular and the list gives u kernel vectors. Replace the identity between the first index and the common label of all other legs by
$$
                          Z_{ij}=2^{l(i-j)}P_{ij}.
$$
Every nonzero strict lower entry has $i-j\ge r$ and every nonzero strict upper entry $j-i\le u$. Cancel the former by G and the latter by E. Use $q=lr,b=lu$ and repeat the block arbitrarily many times on disjoint labels as $l\to\infty$. The relative error tends to zero and the slice fraction is at most $r/m=q/(q+b)$. The identity handles $b=0$. Thus the coefficient in the modular comparison is sharp throughout. A continuous choice of ratio follows by approximation with fixed rational ratios followed by a diagonal limit.

### 1.11 A sharp inequality for every cut, including an approximate witness at one embedding

**PROVED-FULL [theorem | unchecked | universal].** Here is a second proof, with stronger conclusions and no Gaussian contractions. It makes the arithmetic and entropy requirements separate. The tensor power used in this proof tends to infinity **after fixing every datum** of a single instance. In particular the final estimates hold for fields, dimensions and primes varying without any restriction on their relative sizes.

In the notation of (29a) take any nonempty proper set I of legs, $J=I^c$, $\kappa=\max(|I|,|J|)$. At just **one** embedding suppose the projective orbit closure under independent invertible changes on all legs contains the line of a unit vector U. Let $\psi$ be any unit vector with uniform singleton density matrices. Suppose
$$
 |\langle U,\psi\rangle|\ge e^{-l},\quad l\ge0 .
$$
For $\rho=\psi_I\psi_I^*$, where $\psi_I$ denotes the matrix on this cut, put $H_p(\rho)=\log(\operatorname{tr}\rho^p)/(1-p)$ for $1<p<\infty$, $H_\infty=-\log\|\rho\|_{\rm op}$ and $H_1=-\operatorname{tr}\rho\log\rho$. The last is the von Neumann entropy. Take $\delta>0$ with $\kappa l<\delta^2$.

Put $W=T$. At each finite v choose integers $a_v,t_v$, with $t_v\ge0$, for which $\pi_v^{a_v}W$ is integral and has an integral lift $L_v$ modulo $\pi_v^{t_v}$ supported on the union of slice subspaces of dimensions $s_{vi}$ on the respective legs. In other words it belongs to the sum of the tensor subspaces obtained by restricting one leg to its indicated subspace. The distinguished subspaces may be over the algebraic closure of the local field. For global $L_v$ one may use complex subspaces instead. Take trivial data $a_v=t_v=0$ almost everywhere. Write $\nu_v=\sum_i s_{vi}/r_i$ and $d_v=\#\{i:0<s_{vi}<r_i\}$. Then for every $1<p\le\infty$,
$$
 \frac{\displaystyle\sum_v [t_v(1-\nu_v-d_v\delta)_+-a_v]\log Nv}
      {[K:\mathbb Q]}
 \ \le\
 \frac{\displaystyle\sum_\sigma\log\|\sigma W\|_F}{[K:\mathbb Q]}
         -\frac12 H_p(\rho)+\frac{p}{p-1}l .                                \tag{30}
$$
At infinity in the p parameter use coefficient one on l. For $l=0$ take $\delta=0,p=1$ by limits, with last term zero. One may use arbitrary determinant-normalized local changes for this last case, pricing the transformations at finite places as in (29a). In particular (29a) strengthens to
$$
 \boxed{\qquad
 \frac{\sum_\sigma C_\sigma-\sum_v c_v\log Nv}{[K:\mathbb Q]}
       \ \ge\ \tfrac12 \max_I H_1(\psi_I\psi_I^*) .
 \qquad}                                                                     \tag{31}
$$
Use any balanced orbit limit at the chosen embedding, in particular a minimizing one. Take a maximum also over choices of embedding. For $d=3$ this gives half the log of the **largest** dimension. With four legs of dimension m, $\sum_{i,j} e_i\otimes e_j\otimes e_i\otimes e_j$ has cost exactly $\log m$ by the cut $12|34$ and identity choices. All singletons give only $(\log m)/2$.

#### A small subspace and a bound for all heights in its quotient

Let $V_i=(K^{r_i})^{\otimes n}$ of dimension $N_i=r_i^n$. On a leg discard a subspace $A_i$ generated by all $g^{\otimes n}$ translates of all basis words for which some subset of letters S occurs more than $n(|S|/r_i+\delta)$ times. Each matrix entry is polynomial in $r_i^2$ variables of individual degree at most n. Thus evaluation on the integer grid $0,\ldots,n$ in every variable already spans every such translate, over every characteristic-zero extension. Singular evaluations are allowed, by polynomial density of invertible matrices. Consequently $A_i$ is invariant under all these linear changes and under permutation of the n positions. Its dimension is at most
$$
                N_i\,2^{r_i}(n+1)^{r_i^2}e^{-2\delta^2 n}
$$
by the binomial tail bound. It has integral spanning vectors of log Euclidean norm $O(n\log(n+1))$.

On either side of the cut let V be the tensor product of its legs $V_i$, $N=\dim V$, and A the sum of insertions of $A_i$ in any one leg. Thus $\dim A\le N\,{\rm poly}(n)e^{-2\delta^2 n}$ with the same log norm bound on generators. Use standard metrics on V, Hilbert exterior norms at infinity and the maximum norm of exterior coordinates at finite places. Denote by h the log Plücker height divided by $[K:\mathbb Q]$, summing at all embeddings and at the finite places with the weights of (29a). In particular $h(0)=0$ and $h(F)\ge0$ for any K-subspace F of V by using one nonzero minor everywhere. Taking a basis from the generators gives
$$
                       h(A)+\dim A\le N\,{\rm poly}(n)e^{-2\delta^2 n}.
$$
Choose B of largest dimension minimizing $h(B)+\dim B$ among K-subspaces containing A. This exists by Northcott in the finitely many Plücker spaces for this n and field. It is unique. Indeed
$$
           h(F+G)+h(F\cap G)\le h(F)+h(G).
$$
Extend a basis of the intersection in F and G separately. Modulo the intersection the volume of the concatenation is at most the product of the two volumes, by orthogonal projection at infinity and by integral coordinates adapted to the saturated intersection at finite places. The dimension term is modular. Hence the sum of two minimizers minimizes too.

We have
$$
 \dim B\le N\,{\rm poly}(n)e^{-2\delta^2n},\qquad
 h(C)-h(B)\ge-(\dim C-\dim B)\quad(C\supseteq B).                            \tag{32}
$$
With the quotient metrics on $V/B$ the left difference is exactly the height of $C/B$, by the same adapted bases. The choice of B is invariant under the **independent** permutation groups of the legs, since they preserve A and all the metrics. We do not require B invariant under the independent general linear groups.

#### Which representations survive

On each complex leg decompose under the permutation group $S_n$. The dimension of the commuting algebra is at most $(n+1)^{r_i^2}$ since its entries are constant on pair orbits of words, classified by the table of ordered letter-pair counts. By complete reducibility and Schur's lemma this bounds both the number of isotypic components and each multiplicity. Choose
$$
                    2l<\alpha<2\delta^2/\kappa .
$$
Let $P_i$ be the orthogonal projection onto all the isotypic components whose irreducibles have dimension at least $N_i e^{-\alpha n}$. It commutes with the tensor powers of all leg maps, and the dimension proportion it removes is at most $\operatorname{poly}(n)e^{-\alpha n}$. On a side of the cut the image of $\bigotimes P_i$ consists of irreducibles of the product group of dimensions at least $N e^{-\alpha\kappa n}$. This projection kills B by (32) for large n. It therefore factors through the quotient by B at the chosen embedding.

Let k be the matrix rank of $W^{\otimes n}$ after the two K-quotients. It dominates the rank after all the $P_i$. The latter rank is unchanged by any invertible leg transformations on W at this embedding. By the closed minor equations the rank on $P U^{\otimes n}$ is also at most k, with $P=\bigotimes P_i$. By the uniform singleton densities and the union bound on commuting projections,
$$
 \|(1-P)\psi^{\otimes n}\|^2\le{\rm poly}(n)e^{-\alpha n}.
$$
Thus the unit ball contains a matrix of rank at most k having absolute inner product at least $e^{-nl}(1-o(1))$ with $\psi^{\otimes n}$. Its squared inner product is at most the sum of the k largest eigenvalues of $\rho^{\otimes n}$ by projection onto its column space. That sum is at most $k^{1-1/p}(\operatorname{tr}\rho^p)^{n/p}$ by Hölder, or $k\|\rho\|_{\rm op}^n$ at infinity. It follows that
$$
                 n^{-1}\log k\ge H_p(\rho)-2pl/(p-1)-o(1).                    \tag{33}
$$
In particular the quotient matrix is nonzero. Sending p down to one when $l=0$ gives the entropy assertion without a joint typical-subspace assumption.

#### The same quotient matrix at every place

Let M be the actual K-matrix in the two quotients. Define its log height by using the product Hilbert norm at infinity and the quotient lattice tensor norm at v. Its $k$th exterior matrix is a simple tensor in the two exterior powers, spanning the determinant lines of its two support spaces. Each line has height at least $-k$ by (32). At finite places the exterior norm is at most the kth power of the matrix norm by integral minors. At infinity the exterior Frobenius norm is at most $(\|M\|_F/\sqrt k)^k$ by AM–GM on the k nonzero squared singular values. Add these inequalities, using the product formula on the scalar identifying the exterior tensor with any product of generators. Thus
$$
                     h(M)\ge\tfrac12\log k-2 .                               \tag{34}
$$

For the reverse bound first pass only to the quotient by A on each side. Passing further to the quotient by B cannot increase any norm. At infinity we may bound by $\|\sigma W\|_F^n$. At v expand $(\pi^{a_v}W)^{\otimes n}$ using $L_v+\pi^{t_v}R_v$. Terms with fewer than $n(1-\nu_v-d_v\delta)_+$ copies of the error vanish **identically** after the A quotients. Indeed in adapted bases each copy of $L_v$ uses a marked letter on some leg. If none of the exceptional counts occurs, at most $n(\nu_v+d_v\delta)$ positions can be so marked. The vanishing follows over any field on which we have the slice presentation. It descends to the field of the term since A is defined over K. All other terms are integral before division by the scale and carry the displayed valuation. This proves the required upper bound for $h(M)$, without a price for heights of bases of slice subspaces. Combine with (33) and (34), divide by n and let n tend to infinity. This proves (30).

For (31) fix all the local matrices first. At infinity undo the determinant-normalized transformations on the A quotient. By singular-value decomposition the unitary factors are isometries there. The diagonal factor on any surviving word has log modulus $O_g(n\delta)$, since the empirical letter distribution on every subset differs from uniform by at most $\delta$. The estimate holds in quotient norm since the diagonal preserves A and the weight spaces are orthogonal, or by lifting a shortest representative and dropping the exceptional words. At v undo the Smith factors in the same way. The unimodular factors are isometries, and all surviving words have sum of valuations within $O_g(n\delta)$ of n times the mean. Equivalently use the normalized gains of (29a), without adjoining roots. Thus the upper bound for $h(M)/n$ is the left side of (31) with the chosen maps and $O_g(\delta)$ loss. The argument uses only finitely many nontrivial choices. Let $\delta$ tend to zero **before** optimizing. This completes the proof. For a subspace as in (29c') the same optimization on the first leg gives
$$
                 h_\wedge(W)/r\ \ge\ \tfrac12\log(\max(r,e,f)/r)\ \ge0
$$
in all semistable ranks. The greater of the other two dimensions can be arbitrarily small relative to r.

#### Consequences for genuine signed tests

**PROVED-FULL [implication | unchecked | class].** In (3f) replace the slice condition by
$$
                \frac{\mathrm{sr}_{\mathbb C} Z}{s_0}
                     \le\frac{Q}{Q+b_0}-\epsilon,                            \tag{35}
$$
for any fixed positive $\epsilon$. The same conclusion holds. Indeed take W to be the **unnormalized** m-row Fourier block of $Z+G_0$ in that proof. At the chosen embedding we may scale one leg by $1/(r^2c_j)$ on the selected labels, then take unit norm. This yields U with $l=o(1)$ against the unit diagonal. This use of the archimedean scaling only tests the rank in (33). The costs at every embedding use **unscaled** W and are bounded above by $O(\log X)$ on average. Take $a_v=b_0v(2)$, $t_v=(Q+b_0)v(2)$ and use the corresponding Fourier block of $2^{b_0} Z$ as lift, trivial data off 2. Then $\nu_v\le\mathrm{sr}_{\mathbb C} Z/m$ even if the slice directions are nonalgebraic. Since $\sum_{v\mid2}v(2)\log Nv=[K:\mathbb Q]\log2$, (30) with $p=\infty$ and small fixed $\delta<\epsilon/6$ contradicts $Q/\log X\to\infty$. This proves (35). It also works with the pair-dimension upper bound on slice rank from §1.0.

For (29d) take $\psi$ the unit d-leg diagonal, U the normalized W. Here $l=o(1)$, $H_\infty=\log m$, and $\log\|W\|_F-\tfrac12\log m=o(1)$. Use $(a_v,t_v)=(v(D),v(H))$ at all primes. This gives (29d) directly. For (A) the constant is sharp by the cyclic construction, in every arity. For the Euler application there remains the arithmetic problem of actually **constructing** the low-complexity congruence on the signed array. No such estimate follows from the size bound on the entries alone.

**Prior art.** After the power-quotient argument was found, a literature check identified [H. Chen and Y. Yuan, arXiv:2611.28474v1, Theorems 6.2 and 1.2](https://arxiv.org/abs/2611.28474v1) (PDF SHA-256 ab008356bc475a3fa39d5e0c0660cb98b286e4a4b75b8ba84e97e862a5644e1e). Their geometrically semistable subspace inequality already gives the singleton bound by taking the support on the complementary legs. They use a Specht lattice argument and an instability induction for general tensor semistability of Hermitian bundles. The all-cut and approximate forms here use no result from that manuscript. I did not audit its formalization or establish priority. Accordingly the older description of Bost as open in [the dream seat](../../wave-20/fable52_bedrock_w20_dream_seat_41file_breakthroughs.md#L288) needs a literature update, with independent verification still appropriate.

### 1.12 What global inversion adds on the genuine degree-twelve rows

**PROVED-FULL [theorem | unchecked | class].** The moving tests in §1.2 stop short of a functional equation with strip bounds. Restoring those assumptions gives a power saving on several parts of the B population, a local test at **all** nearby poles and a signed bound even when poles collide. The proof compares the five entire functions simultaneously. Estimating any one of the five by absolute moments loses this conclusion.

Fix $d_0\in[1/6,.169]$, $A_0=10d_0$, $\beta_0=1-d_0$ and any fixed height T. Use the genuine functions of §1.1, with one fixed base twist, primitive moving twists of prime conductor $q\in[X,2X]$, and put
$$
 S_F(s)=\sum_{n\le X} F[n]\chi(n)n^{-s},\qquad F^\circ=F_\chi/S_F
       \quad(F=G,Q,H,U,V).
$$
Here the coefficients include the fixed twist as in (1). There are constants $w,c,\epsilon>0$ such that, except on $O(X^{A_0-\epsilon})$ pairs, **if** $G_\chi$ has even one zero with $|\Re s-\beta_0|\le w,\ |\Im s|\le T$, then throughout that closed rectangle
$$
 |Q^\circ-1|+|H^\circ-1|+
 |U^\circ-G^\circ|+|V^\circ-G^\circ|\le X^{-c}.                              \tag{36}
$$
The short polynomials are units with absolute values and reciprocal absolute values $\le X^{o(1)}$ off the same exceptional set. The constants can be taken independent of the fixed base, allowing the threshold in X to depend on it. No location assumption on number-field zeros is used. The test also holds with primitive characters of conductor q in a fixed-ratio block of all moduli coprime to the fixed conductor, using the primitive large sieve and the corresponding conductor and gamma types.

In particular the **common** zero condition on $G,Q$ at any two locations in the rectangle costs at most $O(X^{10d_0-\epsilon})$. So does an a-pole with $n_a+n_b>0$ there, where $n$ denotes signed order. At the published endpoint $d_0=(1+a_7)/10$ this clears a fixed neighborhood through and below $\beta_7$ for those alternatives. Here is the remaining possibility, including the scale of its required cancellation.

**Local form [implication | unchecked | class].** Take any sufficiently small **fixed** $R>0$, enlarging T by one in the initial test. Decrease the width and the power in the exceptional count if necessary, depending on R. Outside that exceptional set, for any pole $\rho$ of $a_\chi$ in the smaller rectangle there is a radius $r\in[R,2R]$ on which
$$
 \left|a_\chi(s)\frac{S_G(s)}{S_U(s)}-1\right|
 +\left|b_\chi(s)\frac{S_G(s)}{S_V(s)}-1\right|
 \le X^{-c/2}\qquad(|s-\rho|=r).                                             \tag{37}
$$
One may decrease c once, independently of R. In the disk the two signed divisors are opposites. In particular $b_\chi$ has a zero at $\rho$ and its **actual poles** in this disk obey
$$
 \boxed{\quad
       \prod_{\lambda\ {\rm pole\ of}\ b_\chi,\ |\lambda-\rho|<r}
                  \frac{|\lambda-\rho|}{r}\ \le X^{-c/2} .
       \quad}                                                                \tag{38}
$$
Repeat poles by order. For at most k such poles this forces one within $2R X^{-c/(2k)}$. There is no alternative involving a large number of distant poles. Both the number and the total order of poles in this disk are $O(R\log X)$ for large X with an absolute implied constant in the allowed formats. For either raw doublet f and any holomorphic weight D on a neighborhood of this closed disk we have
$$
 \left|\sum_{|\lambda-\rho|<r}\operatorname{Res}_{s=\lambda}
                  f_\chi(s)D(s)\right|
       \le r X^{-c/2+o(1)}\max_{|s-\rho|=r}|D(s)| .                           \tag{39}
$$
All these statements allow the interchange of the two doublets. For example the Laurent weight $(s-\rho)^{j-1}q^{2(s-\rho)}$ of (3a) costs at most $r^{j-1}(2X)^{4R}$, absorbable by choosing R small. This is a signed estimate on the genuine outside and inside contributions taken together. It bounds a full cluster. It does not bound each residue at a prescribed pole in a cluster.

#### The five simultaneous moment bounds

Write $x=\log X$, $t=\beta_0-\Re s$, $d=d_0+t$, and $b=\deg F/2$. For parts of the proof take a sequence of rows with large-sieve bounds at threshold exponent $A_0-o(1)$, on each fixed compact of the infinite vertical strip
$$
                              -.084<t<.15 .
$$
We give the precise passage from sequences to power savings below. The estimates needed on such a sequence are
$$
\begin{split}
 X^{-o(1)}\le |S_F|&\le X^{o(1)},\\
 |F_\chi-S_F|&\le X^{o(1)}
     \big(X^{-J(d)}+X^{bd-5d_0}\big),\qquad
 J(d)=\tfrac52d_0-(2-5d_0)d> .04,\\
 |S_U S_V S_H-S_Q S_G^2|&\le X^{-c_0}\qquad(|t|\le.04)
                                                                              \tag{40}
\end{split}
$$
for an absolute $c_0>0$. The last bound uses the actual Euler multiplication **before** taking absolute values.

For details split the smoothed functional equation with $e^{z^2}/z$ at square-root conductor as in [the degree-ten proof](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L62-L77). The primitive twist adds $q^{2b}$ to the conductor as a factor. At each bounded height the two weights and dyadic variations are bounded, with arbitrary power decay at the far end, and the first weight differs from 1 by arbitrary powers of its small argument. On the dual weights use the ratio of the reflected and forward gamma factors. Its numerator has positive real part in each gamma argument on the right of the integrating kernel's zero abscissa, and the reciprocal denominator is entire. The usual contour estimates are uniform on compact subsets of the strip. Both sums can be stopped at $X^{b+o(1)}$ with power-negligible tails, using for example a fixed sufficiently small extra power and arbitrary decay first, then a diagonal limit. The first weight can be replaced by one for $n\le X$.

For a common divisor-bounded coefficient list on $n\asymp X^u$ the maximal sharp block after the $n^{-s}$ weight has upper exponent
$$
        \frac{\max(2,ku)-A_0}{2k}-(1/2-d)u
$$
by the primitive large sieve on its kth power. This uses the largest-factor cutoff in §1.1 and partial summation, so it holds simultaneously on each compact, without a separate cardinality cost for ordinates. For $1\le u\le2$ use k equal to one or two. The better bound is the smaller of $1-5d_0-(1/2-d)u$ and $du-5d_0/2$. The intersection is at $u=2-5d_0$. For $u\ge2$ use $du-5d_0$. On the dual side the exponent is
$$
             b(2d-1)+\tfrac12\max(2,u)-5d_0+(1/2-d)u ,
$$
maximal at $u=b$ with value $bd-5d_0$. This proves the middle estimate of (40).

For $0<u<1$ use the two adjacent k around $2/u$ as in (2). The zero-threshold exponent before comparison with $A_0$ is at most $6d/(1+d)<A_0$. On blocks below $X^\lambda$ use the trivial bound and send $\lambda$ to zero after the other fixed choices. This gives the short upper bound for either series or reciprocal coefficients, and the lower bound follows by multiplying the two short lists. Everything but the constant lies on lengths $1\le u\le2$ by exact inverse cancellation. Finally the triple product difference has zero terms through X, common divisor-bounded coefficients up to $X^3$, and for $|t|\le.04$ the additional exponent $3d-5d_0$ is negative with fixed room. This proves (40). All lists on the selected primes are twisted by the same character, including the zero on nonunits.

More explicitly, for each fixed slack $\theta>0$, all block bounds above with upper exponents increased by $\theta$ lose $O_\theta(X^{A_0-\theta})$ pairs, for sufficiently large X, by the $2k$th moments and a union bound over lengths and fixed formats. The trivial initial ranges and extra length allowances may be made small enough for any prescribed final slack. Constants depending on the conductor, heights or fixed coefficient estimates can all be absorbed by increasing the lower threshold on X. When using this with varying but previously fixed bases in a contradiction sequence we take X past those thresholds on successively larger compact sets.

#### Saturation of one ten forces a deficit in the other

We use standard subharmonic compactness in one complex variable. For analytic functions with locally bounded upper exponents, normalized logs $x^{-1}\log |f|$ on a connected strip admit a subsequence tending to minus infinity locally uniformly, or converging in local $L^1$ to a subharmonic function. In the second case the limsup along points tending to z is at most the upper semicontinuous representative at z, by the submean inequality. We use the ordinary subharmonic compactness theorem here, with **no lower point bound** unless the first alternative must be excluded. Equality of two subharmonic functions almost everywhere gives pointwise equality by shrinking ball averages. Log identities for products therefore pass to sums of limits whenever the limits are finite in local $L^1$.

For each of the five entire functions the identically minus-infinity alternative is excluded by (40) on a fixed open right part. Denote their log limits by $g,q_*,h,u,v$ respectively in order $G,Q,H,U,V$. They are unchanged upon division by the short units. In particular
$$
 u+v+h=q_*+2g,\qquad
 g,q_*\le(5t)_+,\quad h\le(3t-2d_0)_+,\quad u,v\le(6t+d_0)_+ .              \tag{41}
$$
Each is zero where the quantity inside its positive part is strictly negative, by (40).

Suppose there are G zeros tending to one point of $t=0$. On $-.04<t<.15$ the analytic functions
$$
                   (G^\circ-1)X^{5(s-\beta_0)}
$$
have locally uniform upper exponent zero by (40), since $J(d)+5t>0$ there. At the moving zeros their exponent tends to zero. Their log limit must therefore be identically zero by the strong maximum principle. On the connected left part $0<t<.15$ it follows that $g=5t$. Indeed the normalized difference tends in exponent to $5t>0$ almost everywhere along a further subsequence, so adding 1 cannot affect the limit there.

For Q take the identical scaled difference. If its log limit anywhere on this strip were zero, the same reasoning would give $q_*=5t$ throughout the left part. Then $u+v+h=15t$ there. Three subharmonic summands with harmonic sum are harmonic, by positivity of their distributional Laplacians. Since h vanishes on $0<t<2d_0/3$ it would vanish everywhere on the left. But $u+v\le12t+2d_0<15t$ for $2d_0/3<t<.15$. This contradiction proves strict negativity of the log limit of the scaled Q difference, allowing also the identically minus-infinity case. In particular $Q^\circ-1$ is power-small on some neighborhood of each compact interval of the line $t=0$ along the subsequence. The neighborhood and saving at this stage can depend on the subsequence. H has this property directly from (40).

#### A gap between the two growth slopes

On $-.084<t<0$ we have $u+v=0$. Both summands are harmonic, and both vanish on the rightmost open part by (40), hence on this whole strip. In particular the value on $t=0$ is zero by subharmonicity and local upper bounds on both sides. For detail, the product identity gives sum zero on that line since g is $(5t)_+$, h vanishes and $q_*$ vanishes there. Alternatively compare on $-\delta<t<.145$ with the linear interpolation of the upper bounds at $-\delta$ and $.145$ and let $\delta$ tend to zero. Upper semicontinuity then gives the reverse bound. Throughout such comparisons bounded-above subharmonic functions on the **infinite** vertical strip are bounded by the affine interpolation of constant boundary bounds. This follows by the rectangle maximum principle, adding a small positive harmonic multiple of $\cos(\alpha(t-t_{\rm mid}))\cosh(\alpha\Im s)$ with sufficiently small $\alpha$, then sending the height to infinity and that multiple to zero. Consequently
$$
                 u,v\le 7.2t\qquad (0\le t\le.145)
$$
since $6+.169/.145<7.2$. Only the limiting functions need the unbounded height range.

On $t=-.08$ the log upper exponents of $U^\circ-1,V^\circ-1$ are at most $-.304$ by (40), since $6(-.08)+d_0\le-.311$ and $J(d_0-.08)>.31$. Their limits at zero are at most zero by the preceding bounds on $u,v$. Passing to subsequences for the differences and interpolating now gives log upper exponents at most $3.8t$ for $-.08\le t\le0$. For $G^\circ-1$ we have $5t$ near zero.

On a fixed neighborhood of any bounded closed segment of $t=0$ the short product identity, the power savings for H and Q, and the pointwise bounds just proved imply for some $c_1>0$
$$
                U^\circ V^\circ=(G^\circ)^2+O(X^{-c_1}).                  \tag{41a}
$$
Indeed shrink the neighborhood until the upper bound on twice the G exponent is below half the available saving. On the right of the line, expand about 1. Writing $D=U^\circ+V^\circ-2G^\circ$, (41a) gives
$$
 D=(G^\circ-1)^2-(U^\circ-1)(V^\circ-1)+O(X^{-c_1}).
$$
Take a log limit for D. Just to the right of the line ($t<0$) it is bounded by $7.6t$, and just to the left by $7.2t$. These are bounds in a neighborhood, so they force **strict** negativity on the line. At any centre on it the average of these two bounds on a small circle of radius r is $(7.2-7.6)r/\pi<0$. Shrinking to a sufficiently small open band around the compact height range yields a uniform power saving on D. Finally
$$
             (U^\circ-V^\circ)^2=D(4G^\circ+D)+O(X^{-c_1})
$$
does the same for the difference, after one more shrinkage. This proves (36) along the subsequence.

To check the power quantifiers, if no fixed constants worked, take proposed $w,c\downarrow0$. For each proposal first take sufficiently accurate block inequalities with positive fixed slack, hence a power-saving exceptional count. Some arbitrarily large X and a row satisfying all those inequalities must violate the proposal. Otherwise this proposal and the block deletion prove the theorem. Take slacks tending to zero and height ranges exhausting the strip. The offending G zeros have a subsequence tending to the line at bounded height, so the preceding argument gives fixed positive width and power saving on this sequence after subselection. This contradicts the violations. The same selection permits varying fixed bases if needed, with X chosen as in (40). For the $X^{o(1)}$ bounds on the short units one can also use a separate deletion at a fixed smaller exponent $A_0-\epsilon'$ throughout. The inequalities for the short blocks have strict room, so one can let the initial trivial length exponent decrease arbitrarily slowly with X, retaining that fixed deletion exponent. This gives the asserted simultaneous subpower estimates.

#### A small circle charging every pole of the other sign

The same compactness argument gives the following useful simultaneous bounds after another power-saving deletion. For any fixed sufficiently small R and $|\Re\rho-\beta_0|\le R/2$ one has
$$
 \log|G_\chi(s)|\le 200 R x \quad (|s-z_0|\le 16R),\qquad
 \log|G_\chi(z_0)|\ge -R x,\qquad z_0=\rho+4R .
$$
In fact (40) gives them directly. For (37) we use the smaller width at most $R/2$.

For the inner band Jensen at $z_0$ bounds the number of zeros in radius $12R$ by $O(Rx)$. Remove those zeros with the Blaschke factors of the disk of radius $16R$. The remaining function has the same upper bound on the outer circle and at least the same lower bound at the centre. Its log is harmonic through radius $10R$, giving lower bound $-C R x$ on radius $7R$ by Harnack. At radius r about $\rho$ the total additional negative log from the removed factors is at most
$$
                \sum_\lambda\log^+\frac{32 R}{\big|r-|\lambda-\rho|\big|}.
$$
Its average over $R\le r\le2R$ is $O(Rx)$ by integrability. Hence some entire circle has $|G_\chi|\ge X^{-C'R}$. Take R small enough compared with the saving in (36). In this argument R is fixed **before** the final choice of the smaller width and deletion exponent. Thus taking the width at most $R/2$ already suffices, including for the possible left displacement. No assertion of uniform deletion as $R\downarrow0$ is needed.

On this circle divide (36) by $G^\circ$. This gives (37), decreasing the exponent c once if necessary to absorb the short factors. Throughout the disk $Q_\chi/H_\chi$ is a holomorphic unit and equals $a_\chi b_\chi$. Multiply $b_\chi S_G/S_V-1$ by the Blaschke product for the poles of $b_\chi$ in the disk. At the centre its modulus is exactly the left side of (38). The maximum principle proves the inequality. Every pole counted here uses a zero of G with at least its order. Finally the integral of $D S_U/S_G$ around the circle is zero, and likewise with V. Subtract these integrals and use (37) to obtain (39).

**Consequence for the R8 contradiction [implication | unchecked | class].** Fix the published $a_7$ and $A_0=1+a_7$. Take R as above. Use the resulting width on both sides of $\beta_7$ and a fixed height bound. In [R8 §1.5](ROUND8_REPORT.md#L169-L180) choose a just below $a_7$ and the coset loss so small that the forced population exponent exceeds $A_0-\epsilon$. This is possible by shrinking the width too if needed for the six and C1 margins. Each chart uses a fixed base after these choices. A power-saving fraction of upper primes can be deleted to retain the large cosets after the exceptional-row deletion, as in R8. Thus failed escape there would require genuine large cosets of **exactly compensated** orders $(-k,k,g,0)$ with $g\ge k$, with the local product (38) and the signed bound (39). In particular it is enough to save on this more restricted population. The new restriction is unconditional. The next five sections obtain the saving on a larger population through a new threshold $\beta_{10}<\beta_7$. The local test gives additional information on the arrangement of the remaining poles.

### 1.13 A coset sixth moment and escape through the previous threshold

**PROVED-FULL [theorem | unchecked | class].** For the genuine even determinant-one binary icosahedral doublet over $\mathbb Q$ with any fixed Dirichlet twist as in [R8 §§1.3 and 1.5](ROUND8_REPORT.md#L91-L180), put
$$
 a_7=3-\tfrac{12}{5}\exp(-.26096/8),\qquad
 l(a)=(a-1/2)/2,\qquad
 \beta_{10}=1-\frac{3(1+a_7)}{2(10-l(a_7)+3(1+a_7))}.
                                                                            \tag{42}
$$
Thus $\beta_{10}=.83165287842918\ldots$. If the raw function has a pole at $\rho$ with $\beta=\Re\rho>\beta_{10}$ in the critical strip, then **on each end**, for every $\nu>0$,
$$
 \limsup_{R\to\infty} R^{1-2\beta+\nu}
                  \sum_{R\le\pm\Im\lambda<2R} J_\lambda^2=\infty,
 \qquad
 \limsup_{\pm\Im\lambda\to\infty} X_\lambda^{1-\beta+\nu}J_\lambda=\infty,
 \qquad
 J_\lambda=\sum_{k\ge1}\max(4,\log X_\lambda)^{k-1}|[L]_{\lambda,-k}|,
 \quad X_\lambda=1+|\Im\lambda| .                                             \tag{43}
$$
The sum uses one entry per pole location. This improves the published-input threshold $.83229751058563\ldots$ and crosses the previous preprint-input threshold $.83207811533300\ldots$ **without** that preprint's predecessor table. It is an unconditional *if-pole-then-escape theorem*. It neither produces a pole nor excludes all poles in any open strip. The proof uses classical analytic and finite-field theorems specified below, with no ERH, Artin holomorphy, December external comparison theorem or exclusive hypothesis about small pole clusters. Like the other new arguments it needs independent review before downstream use.

Here is the actual signed bound in the notation of (1)–(3). Keep $\beta>\beta_{10}$. At every sufficiently large dyadic scale X there are, in $[c_0X,X]$ for a sufficiently small fixed $c_0>0$, $\gg X/\log X$ predecessor primes $q\asymp X$, $q-1=rD$, r prime, $r>X^a$, for some fixed $2/3<a<a_7$, on which **simultaneously for every order-r coset**, and any fixed finite list of base twists,
$$
 \#\{\chi\ {\rm primitive\ in\ that\ coset}:G_\chi(\rho)=0\}
       \ll r X^{-\delta},\qquad
 \sup_{u,v,\,|z_j|\le1}|\mathscr B(u,v)|\ll_\ell r X^{-\delta}.                \tag{44}
$$
Here $u,v,z$ use the retained B modes and ranges of §1.1, with the genuine exterior mesh and signed opposite-pole sums. The second bound follows by (2)–(3) and the first, also for arbitrary probability averages on the two ranges. The exceptions among these predecessor primes number $O(X^{1-\delta_2})$ for some $\delta_2>0$, so any fixed positive-fraction restriction of that population is allowed. We use the fixed-ratio block from R7, with no lower bound asserted in each half-block. The new cancellation used to prove (44) occurs on the **dual** side of the Hecke moment of the true Euler denominator. In particular the estimate does not use a claim of contraction for the single helper or exchange the sum of absolute residues with a moving contour.

**General moment theorem [theorem | unchecked | class].** Let K be a fixed totally real field of degree ten and $\theta$ any fixed finite-order Hecke character of K. Let q be a sufficiently large rational prime, $\chi$ a nonprincipal character modulo q and
$$
                    G_\chi(s)=L_K(s,\theta(\chi\circ N)).
$$
Use primitive local factors, with $\chi$ on ideals acting on the rational norm. Let $2/3<a<.68$, $l=l(a)$, $L=q^l$. Let C be any coset of an odd prime-order r subgroup of characters modulo q with $r\gg q^a$. For every $\eta>0$, outside a subset of C of size $O(rq^{-c})$, $c>0$, one has
$$
 \sum_{\chi\in C_{\rm good}}\int_{|t|\le q^\epsilon}
                   |G_\chi(1/2+it)|^6\,dt
 \ll_\eta q^\eta\left(\frac{r q^{10}}{L}
             +q^{10+1/2}L
             + r q^{10/3+25/4} L^{5/3}\right)
 \ll_\eta r q^{10-l+\eta} .                                                  \tag{45}
$$
Here $\epsilon>0$ is sufficiently small in terms of $\eta$ and we omit the principal character. In fact one may include the discarded nonprincipal characters at the cost of an arbitrarily small increase of $\eta$, as shown below. Constants throughout may depend on the fixed field, character and margins. The last inequality uses $1/2+2l=a$ and $10/3+25/4+(8/3)l<10$. The argument in §§1.14–1.17 proves this theorem with explicit attention to **all** residue degrees over q.

To see why this moment applies, in the [spin library §4.2](../../wave-20/astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L204-L228) the character $G=c+H$ is induced by a line on the binary inverting subgroup of order 12. Its central element of order two belongs to every conjugate of that subgroup. Complex conjugation is central, so the fixed field of the subgroup is totally real, of degree ten. Induction and tensoring by the base line give precisely the norm twists in (45), at ramified primes as well. In particular there is no need to assume automorphy of the binary doublet. It is the **same** G that divides the degree-twelve rows in §1.1.

#### Passing to zeros and to both ends

For $\beta>\beta_7=(9-a_7)/10$ one can already use the [degree-ten zero count](ROUND7_REPORT.md#L9-L41) with $10d<1+a$, $d=1-\beta$, to get (44) and (43). In the remaining interval take $a<a_7$ sufficiently close and choose a constant y with
$$
                  \frac{10-l}{6(\beta-1/2)}<y<\frac{1+a}{2d},
                  \qquad 4<y<5 .                                            \tag{46}
$$
This is exactly where the strict inequality in (42) enters. Put $Y=X^y$. Except for $O(X^{1+a-\delta_1})$ pairs over all primes $q\asymp X$, the direct smoothed polynomial
$$
 P_\chi=\frac1{2\pi i}\int_{(2)}
             G_\chi(\rho+z)Y^z e^{z^2}\frac{dz}{z}
$$
has modulus $\ge X^{-\gamma}$, with $\gamma>0$ arbitrarily small and $\delta_1>0$. For completeness, through $n\le X$ the weight can be replaced by 1 with arbitrary power accuracy by shifting its Mellin integral to the left. The short sum $S_G$ has this lower bound with room by multiplying by the reciprocal list through X. The difference from 1 has common divisor-bounded coefficients times $n^{-\rho}$ past X through $X^2$. For $1\le u\le2$ the two powers $1,2$ on a block of length $X^u$ cost at most
$$
 X^{\min(2-(1-2d)u,\,4du)+O(\gamma)+o(1)}
$$
above a small power threshold by the primitive large sieve. This exponent before losses is at most $8d/(1+2d)<1+a$. The reciprocal itself is $\le X^{\gamma/2}$ after deleting the short exceptions as in (2), splitting trivially below $X^\lambda$ for sufficiently small fixed $\lambda$. For the remaining smoothed blocks the same estimate works through $X^2$, then use power one at cost $X^{2du+O(\gamma)+o(1)}$ through $X^{y+\lambda}$. The weight and dyadic variation are bounded and the remaining tail saves arbitrary powers by shifting to the right. Take $\lambda,\gamma$ small enough for (46), also shrinking the short-block threshold in (2) as necessary. All sums can be taken with a common X and Y on the block.

If $G_\chi(\rho)=0$, move the direct integral to $\Re z=1/2-\beta$. There is no residue. Outside $|\Im(\rho+z)|\le q^\epsilon$ the Gaussian absorbs polynomial conductor growth by convexity. Hölder therefore gives
$$
           \int_{|t|\le q^\epsilon}|G_\chi(1/2+it)|^6dt
                        \gg X^{6y(\beta-1/2)-6\gamma}.
$$
Choose the losses inside the strict margins. The large sieve estimates just used hold also for $c_0X\le q\le X$ with common X throughout. The global exceptions cost $O(r X^{-\delta_1/3})$ per prime outside $O(X^{1-\delta_1/2})$ primes, on using $r>X^a$. On every remaining prime (45) now gives (44), **without summing its bound over the cosets**. The same deletion applies to the finite base list, its dual and either conjugate argument. Apply [R8 §§1.3 and 1.5](ROUND8_REPORT.md#L91-L180), with the positive-density supply and published constants of [R7 §1.1](ROUND7_REPORT.md#L9-L41). Failure on either end forces one coset of size $\gg r X^{-\delta'}$ of G zeros on a positive fraction of upper primes for arbitrarily small fixed $\delta'>0$. This contradicts (44). The choices of power margins can be made before the finite helper list since the **exponents** above are independent of the fixed base. This proves (43) subject only to the proof of (45) which follows.

### 1.14 The amplified formula with its exact local weights

The analytic source is [O. Balkanova, D. Frolenkov and H. Wu, arXiv:2108.12283v5](https://arxiv.org/abs/2108.12283v5), abbreviated BFW, PDF SHA-256 b4e1514197d6ed5b0bae16772baf66e7c2d9702dccffc07d1b90945cd5120532. We use the identity of Theorem 1.2, **before** the majorization in Proposition 1.8. Its cubic side has nonnegative central values on $\mathrm{PGL}_2$ as in their §1.3. Its continuous part is the integral of $|L_K(1/2+it,\xi)|^6/|L_K(1+2it,\xi^2)|^2$ with the local weights, up to the fixed constants in (1.4). Its dual is the weighted fourth moment plus the degenerate terms $D_G,D_S$. The fourth-moment upper bound we use is precisely their Theorem 1.9, with a prescribed *multiple* of the conductor and bounds at each archimedean place. We never assume a sixth moment over a thin family as input.

At the real places use BFW (3.31) centred on the target parameters, with their parity, on unit windows. We can work at centres $\ll q^\epsilon$. On the target window the weights are $\gg q^{-O(\epsilon)}$ by (3.31). For bounded centres use one sufficiently large **fixed** T there, since the function is strictly positive on the real parameter line of the selected parity. The weights are nonnegative on the unitary spectrum, including the complementary interval, with discrete series killed by the principal-series test of §3. Theorem 1.6(1) with §3.3.2 gives upper bounds $\ll q^{O(\epsilon)}$ on the dual weights and rapid tails beyond $q^{O(\epsilon)}$. One may first fix a narrow power margin, then take the exponent of the target window smaller. At the two degenerate evaluations the bounded list of Laurent coefficients required is at most polynomial in the centre by BFW Corollary 5.3 and Lemma 5.4. Throughout, a loss $q^{O(\epsilon)}$ can be made smaller than any prescribed $q^\eta$ by this order of choices. For tail removal use dyadic archimedean boxes in Theorem 1.9 and arbitrarily high fixed decay beyond a slightly larger power window.

At a finite target place of norm P and conductor exponent $n>0$ use BFW (4.1). It depends only on the target character on units. Its primal weight is nonnegative and on the target $\gg P^{-2n}$ by Lemma 4.1. Indeed the principal series twisted by the inverse inducing character has one trivial inducing factor and the other of conductor at most n. On unitary targets the normalizing factors of BFW (1.3) are bounded above and below by fixed constants at each place. The dual vanishes for conductor exponent $m>n$ by §4.2.1. For $n\le2$ the normalized dual weight, after multiplying by $P^{2n}$, is bounded by Corollary 4.7. At the finitely many **fixed** primes, even if $n>2$, the same holds with a fixed implied constant. Indeed there are only finitely many unit tests, the absolute integral in (2.6) converges on their compact supports by separate local integrability of the four inverse square roots, and the reciprocal Euler factors are bounded. The places of the different and unramified test factors use the convention of (1.4) and §5, with any resulting fixed discriminant factor absorbed. These facts work also for the auxiliary Weyl estimate below. No assertion of uniformity at growing wild conductor is used.

The term $D_S$ vanishes whenever a target finite prime ramifies by Lemma 5.1. For $D_G$ the finite normalized factors and each fixed derivative of order j at $\pm1/2$ are $\ll_j P^{-n}(1+\log P)^j$ by (5.1), *before* the multiplication by $P^{2n}$. Thus the product, after scaling at all finite target primes, costs $\ll q^{10+O(\epsilon)}$ here. The factor $|L_K(1+2it,\xi^2)|$ in the continuous denominator is $\ll q^{O(\epsilon)}$ up to an arbitrarily small power by convexity at 1 on our target windows. For the $\chi$ with $\chi^2=1$ one may simply use the separate Weyl bound below, since there is at most one nonprincipal such character and its $\theta$-twist squared could be trivial. **Keep** that character in the sum of tests for dual cancellation, using only positivity on its primal side. The same convention works if the choice of local Artin reciprocity replaces every unit character by its inverse.

**Individual estimate including the fixed primes.** With fixed possible wild factors and moving cubefree level of norm $\le q^{O(1)}$, write M for the full conductor norm. For any unitary Hecke character $\xi$ with these levels and all real parameters bounded by $q^{O(\epsilon)}$,
$$
                 |L_K(1/2,\xi)|\ll M^{1/6}q^{O(\epsilon)}                    \tag{47}
$$
allowing arbitrarily small further power losses. For clarity, in the bounded-level case use convexity, also for any pure norm power. Otherwise use the preceding local bounds in (1.4) at the level of $\xi$ without any amplifier. Its square is nontrivial on some units unless the finite order there is quadratic at every ramified place. Even in that case one can use the following precaution around a possible pole of the denominator. We give the argument including all such characters.

Write $\xi=\xi_0|\cdot|^{it_0}$ with $\xi_0$ trivial on the positive global norm section. If $\xi_0^2$ is a nontrivial character, its L-function has no pole. Apply the convexity bound above, with the same parameters, and Theorem 1.9 on the dual. After multiplication by $M^2$ this gives the sixth integral on each unit interval about the point in question bounded by $M q^{O(\epsilon)}$. If $\xi_0^2=1$, use the bound $O(q^{O(\epsilon)}(1+|t|^{-1}))$ instead. It gives the same integral estimate with the extra weight $\min(1,t^2)$ in the integrand. This includes the interval containing zero. The argument also applies to $O(\log q)$ adjacent unit intervals. To pass to the point use
$$
 \frac1{2\pi i}\int_{(0)}
 L_K(1/2+it_0+z,\xi_0)
       \frac{Z^z-Z^{-z}}{z}e^{z^2}\,dz,\qquad Z=q^B.
$$
For B a sufficiently large fixed constant this differs from the desired value by $O(q^{-100})$. First move the entire kernel to real part one, then separate and move the first term to $-2$ and the second to 2. Only the value at zero is crossed and the errors follow by polynomial bounds. We have already separated pure norm powers. On the original line the kernel is $O((\log Z)e^{-|\Im z|^2})$. Hölder with the weighted sixth integral costs at most a log factor, since the inverse weight to exponent $1/5$ is locally integrable, uniformly under translation against the Gaussian. This proves (47) in the required uniformity. It is exactly the fixed-wild adaptation of the BFW deduction, without extending their growing-level conductor range.

#### A local identity for the amplifying places

**PROVED-FULL [theorem | unchecked | class].** At a new prime $\mathfrak p$ of norm P away from the different put $\mathcal O=\mathcal O_{\mathfrak p}$, choose a uniformizer $\pi$ and use volume one on $\mathcal O$. For $k=0,1,2$ use
$$
 \Psi_k(g)=P^{k/2}\!\!\sum_{[\mathcal O^2:\Lambda]=P^k}
                           1_{g\mathcal O^2\subseteq\Lambda}.                \tag{48}
$$
Relative to the standard spherical test this multiplies the primal weight by $\lambda_\pi(\mathfrak p^k)$, the coefficient of the ordinary standard local L-factor of the **representation** (also denoted $\pi$ when it occurs in $\lambda_\pi$). Indeed in (3.3) the operator integrates $|\det g|\Psi_k(g)$. This is the convolution of $|\det g|\Psi_0(g)$ with the $P^{-k/2}$ normalized all-index-$P^k$ sublattice sum, using probability on the maximal compact for this Hecke action. This proves the assertion by the spherical Hecke identity, including the scalar sublattice at $k=2$. Equivalently the chains of two index-P inclusions give $\lambda(\mathfrak p)^2=1+\lambda(\mathfrak p^2)$. On ramified representations the operators vanish by bi-invariance.

The dual normalized weight for (48) is
$$
                   \ll P^{-k/2}1_{m\le k},                                   \tag{49}
$$
where m is the conductor exponent of the dual line. For the unramified line at either degenerate point the jth derivative costs at most an extra $O_j((1+\log P)^j)$. To check this exactly let $\zeta=(1-P^{-1})^{-1}$, and for a local character $\xi$ let
$$
 J_\xi(\Lambda)=\zeta^2\int_\Lambda \xi(x/y)|xy|^{-1/2}dx\,dy,\qquad
 J_0=L(1/2,\xi)L(1/2,\xi^{-1}).
$$
The two columns in BFW (2.6) give $P^{k/2}\sum_\Lambda J_\xi(\Lambda)J_{\xi^{-1}}(\Lambda)$, to be divided by $J_0^2$ in (1.3). Each lattice is uniquely of the form
$$
 \Lambda=\{(\pi^a x,\pi^b y):x,y\in\mathcal O,\ x\equiv u y\bmod\pi^c\},
 \quad a+b+c=k,\quad u\in(\mathcal O/\pi^c)^\times .
$$
Take the projection ideals for a and b. The remaining subdirect product identifies the two coordinate quotients by a unit, giving c and u, with a single choice at $c=0$. Direct summation gives
$$
 J_\xi(\Lambda)=\xi(\pi)^{a-b} P^{-(a+b)/2-c}
   \left(1_{m=0}J_0+\zeta(c-m+1_{m>0})_+\,\xi(u)\right).                     \tag{50}
$$
Ignore the u term if its coefficient is zero. Indeed $v(y)=j<c$ forces both valuations j and the quotient of the unit parts fixed modulo $\pi^{c-j}$, contributing only for $m\le c-j$. The remaining deep square gives the first term. The phases of the powers of $\pi$ cancel between the columns. There are at most $P^c$ choices of u. This proves (49), and after division the unramified expression is polynomial in $J_0^{-1}$ of bounded degree, giving the derivative bound too. This square-root saving at each auxiliary place is important in (45).

#### A one-prime amplifier retaining its phase

Take one degree-one prime $\mathfrak p_p$ over each rational $p\in[L,2L]$ splitting completely in a fixed Galois closure trivializing the base line. Their count $P_L\gg L/\log L$ by Chebotarev. At a window centre $t_0$ multiply the cubic side by
$$
            \left|\sum_p\overline{\chi(p)}p^{it_0}
                                  \lambda_\pi(\mathfrak p_p)\right|^2 .      \tag{51}
$$
This means a **linear combination of identities** (1.4), expanding the square and using (48), since the Hecke eigenvalues of unitary spherical $\mathrm{PGL}_2$ are real. The combined primal test is nonnegative also outside the target. The test at every unmarked auxiliary prime is the standard spherical one.

At the target Eisenstein parameter t the inner sum is
$$
            \sum_p p^{i(t_0-t)}
                  +\sum_p\overline{\chi(p)}^2p^{i(t_0+t)} .
$$
The first term has modulus at least $.9P_L$ for $|t-t_0|\le .01/\log q$. For the second, the sixteenth moment over **all** of C at $t=t_0$ is at most
$$
                  r D\,8!\,P_L^8 .
$$
Every product of eight of the primes is below q since $8l<1$. With one product fixed the other belongs to at most D residue classes by orthogonality, because squaring is invertible on the order-r subgroup. Each class has at most $8!$ realizations. By the derivative bound $P_L\log(2L)$, outside $O(r q^{1-a-8l+o(1)})$ characters the square (51) is $\gg P_L^2$ throughout that window. Cover the target by $O(q^\epsilon\log q)$ such windows. Since $7l>1-a$, even their union of bad characters costs less than the first term of (45) using (47). The same is true of the single possible nonprincipal quadratic target.

Use the full nonprincipal coset in every sum of tests **including** bad characters, dropping positive primal contributions only when taking the lower bound. At the fixed finite places the varying q-characters are unramified, so the unit tests do not change. The real parities are common since r is odd. After the $q^{20}$ normalization at the places over q, divide by $P_L^2$. For $D_G$, (49) costs $O(L^{-1})$ per off-diagonal pair or index-two term and $O(1)$ on each identity diagonal, up to logs, giving altogether $\ll r q^{10+O(\epsilon)}/L$ up to arbitrarily small powers. In the dual fourth moment the only varying $\chi$-factors left are $\chi(p'/p)$ and the local transforms at q. The next section estimates their sum **before** taking absolute values.

### 1.15 Square-root cancellation in the common twisting character

**PROVED-FULL [theorem | unchecked | class].** Let $k=\mathbb F_q$, q an odd prime tending to infinity. Take a product of finite extensions $E_i/k$ of total degree ten and local characters $\xi_i$ of $E_i^\times$. In this paragraph the $\xi_i$ are **dual** labels. Write $\mu$ for a character of $k^\times$, and $Q=|E|$ for one factor. For $\xi\ne1$ on that factor define
$$
 g_\xi(\mu)=\frac1Q\sum_{x,y\in E}
       \xi\!\left(\frac{(1+x)(1+y)}{xy}\right)
                       (\mu\circ N_{E/k})(1+x+y),                            \tag{52}
$$
with undefined arguments and zeros contributing zero. Make a list of ten geometric labels by taking $f_i=[E_i:k]$ Frobenius conjugates, **with multiplicity**, of each $\xi_i$, viewed as tame characters over a common splitting field by norm pullback. If at least one label $\alpha$ of order **not dividing 8** has no other label $\gamma$ with $\alpha^2=\gamma^{\pm2}$, then for every $z\in k^\times$,
$$
       \left|\sum_{\substack{\mu\in C\\\mu\ne1}}
                  \mu(z)\prod_{\xi_i\ne1}g_{\xi_i}(\mu)\right|
                    \ll\sqrt q                                               \tag{53}
$$
on **any** multiplicative character coset C. There is an absolute implied constant for this fixed total degree. The use of 8 is conservative.

Here is the connection to the previous formula. For $\mathfrak q\mid q$ we have $n=1$ and the target on residue units is $\mu\circ N$, with $\mu=\chi$ or $\bar\chi$ in one common convention. For $m=1$ in (4.3) all terms with $x,y,1+x,1+y$ not all units vanish. Indeed on a nonunit coordinate vary its leading unit, preserving the other unit characters and the target. To do this at $1+x$ or $1+y$ use the translated variables of (4.4). The remaining unit cells each have area $Q^{-2}$, so the normalized transform after the $Q^2$ scaling is **exactly** $\zeta_{\mathfrak q}(1)^3g_\xi(\mu)$. There is no factor involving a uniformizer value. For $m=0$ use BFW §4.2.3, cases 1–5. The only dependence on the nontrivial target unit character is the $k=\ell=0$ contribution $Q^{-2}(1+(\mu\circ N)(-1))$ inside (4.4). The entire normalized scaled factor is bounded uniformly by Corollary 4.7, and constant as $\mu$ varies in the nonprincipal part of an odd-order coset. Thus (53) applies to all varying factors in §1.14, with $z=p'/p$ or its inverse and $z=1$ on the diagonal. In particular the sum is over the actual characters even when q does not split in K.

#### The rank-two object

Use Katz's hypergeometric and Mellin theory in the form of [A. Forey, J. Fresán and E. Kowalski, arXiv:2109.11961v6](https://arxiv.org/abs/2109.11961v6), abbreviated FFK, PDF SHA-256 6dce4677f7444171f3a9ef37387051f24355754b3d62b15ce4acaae48e959598. We detail the object and the steps using uniformity. Choose an auxiliary prime different from the field characteristic, and the usual complex realization of traces. For $t\in E^\times$ let $F_\xi(t)$ be the inner sum over $x+y=t-1$ in (52), without the last character. The changes $x\mapsto-1-x$, $y\mapsto-1-y$ give $F_{\bar\xi}(t)=F_\xi(-t)$. With $\phi$ quadratic, for $t\ne\pm1$ put
$$
 z_t=-4t/(t-1)^2,\qquad
 H_\xi(z)=\sum_{v\in E}\bar\xi(v)\xi(1-v)\phi(1-zv).
$$
Then
$$
 F_\xi(t)=-1+\xi(-1)H_\xi(z_t),\qquad F_\xi(t^{-1})=F_\xi(t).                \tag{54}
$$
Indeed the quotient is $1+t/(xy)$, and $4xy/(t-1)^2=z_t v$ has $1+\phi(1-z_t v)$ solutions for x. The constant part is $\sum_{v\ne0}\xi(1-1/v)=-1$. At $t=1$, summing $\xi(1-x^{-2})$ gives $F_\xi(1)+1=J(\phi,\xi)$, with J the Jacobi sum. Thus the missing two values are $O(\sqrt Q)$, also when $\xi=\phi$.

Fix a nontrivial additive character $\psi$ and write $\tau(A)$ for the Gauss sum with that additive character. With the trivial character extended by zero, for every multiplicative $\nu$,
$$
 \begin{split}
 \sum_{z\ne0}\nu(z) H_\xi(z)
 &=J(\bar\xi\bar\nu,\xi)J(\nu,\phi)\\
 &=\frac{\xi(-1)\tau(\xi)\tau(\phi)}{Q^2}\,
     \tau(\nu)^2\tau_{\bar\psi}(\bar\xi\bar\nu)
                         \tau_{\bar\psi}(\phi\bar\nu).
 \end{split}                                                                 \tag{55}
$$
Use $J(A,B)=(AB)(-1)\tau(A)\tau(B)\tau(\overline{AB})/Q$ when at least one of A,B is nontrivial. This includes $AB=1$ since $\tau(1)=-1$. By FFK (B.1) the four varying factors are the Mellin transform of the disjoint hypergeometric perverse sheaf with lists $(1,1)$ and $(\xi,\phi)$ and scalar 1. Take its Tate twist by 2, pull the lisse part back along $t\mapsto z_t$ and take the middle extension to $\mathbb G_m$, with its perverse shift. Call the resulting object $M_\xi$. Equivalently the rank-two local system on the open curve has weight $-1$, placed in degree $-1$. Its perverse weight is zero. On the open curve
$$
                    F_\xi(t)+1=\tau(\xi)\tau(\phi)\,t_{M_\xi}(t).
$$
The same formula holds over extensions with trace and norm lifts. The ratio $\tau(\xi)\tau(\phi)/Q$ has modulus one and over degree n it goes to its nth power by Hasse–Davenport.

We record the local monodromy explicitly, since equality of two **convolution** representations must be tested on the correct local systems. By Katz, *Exponential Sums and Differential Equations*, Theorem 8.4.2 and the equal-length case of its local monodromy description (also FFK Appendix B), the original system is tame of rank two, geometrically irreducible, with a nontrivial single unipotent block of length two at zero. At infinity there are the two indicated denominator characters, inverted if using inertia in the inverse coordinate, with a single Jordan block when they coincide. At one there is a pseudoreflection. Its determinant is determined by the other two determinants. The map $z_t$ is étale of degree two on the punctured curves, with index two at $1,-1$ above infinity and one respectively. At $0,\infty$ in t the unipotent block is unchanged. At $1,-1$ both inertia drops are one, the two determinants are $\xi^2,\xi^{-2}$ in some order. Indeed the quadratic eigenvalue disappears on squaring. If $\xi=\phi$ both special monodromies become nontrivial unipotents, also of drop one. Restriction to the index-two subgroup stays irreducible. Otherwise the invariant line for that subgroup is unique by the surviving unipotent, and normality makes it invariant for the original group. The tame Euler characteristic formula now gives
$$
                        \chi_c(\mathbb G_m,M_\xi)=2 .
$$
This also shows why replacing the curve by a torus unramified at both special points would be wrong.

For nonprincipal $\mu$, subtracting the constant $-1$ in (54) costs nothing. The two omitted values cost $O(Q^{-1/2})$ in (52), including the middle-extension values by the weight bound. Consequently
$$
 g_\xi(\mu)=\frac{\tau(\xi)\tau(\phi)}{Q}
     \sum_{t\in E^\times}(\mu\circ N)(t)t_{M_\xi}(t)+O(Q^{-1/2}).              \tag{56}
$$
The Mellin sum is uniformly bounded, even for $\mu=1$. A Kummer twist of this middle extension is still simple of rank two on the open set. Its compact cohomology is concentrated in degree zero, since there is neither a point subobject nor a geometrically constant quotient on that open set, and its dimension is two by the Euler characteristic. The weights are at most zero. Formula (56) therefore has uniform errors even in products.

#### Independence for convolution

Work over the algebraic closure in the neutral Tannakian category of FFK Appendix B.1 and §3, using **multiplicative middle convolution**. Each $M_\xi$ is simple of fibre dimension two, with no Kummer subobject or quotient. Its convolution dual is inverse pullback of its Verdier dual. By (54), $F_\xi(-t)=\overline{F_\xi(t)}$ and invariance under inversion, this dual is geometrically the translate by $-1$ of $M_\xi$. Indeed on the common open set these are the conjugate trace identities in every extension, up to a scalar to the extension degree by (55) and Hasse–Davenport. Purity identifies conjugation with the perverse dual trace there. Apply Chebotarev to the irreducible lisse parts and then middle extend. A translate acts by tensoring with a skyscraper, of order two in this case. Taking determinants shows that the **Tannakian determinant** has square one. This statement concerns the two-dimensional Mellin fibre. The determinants of local inertia on the t-curve above need not have order two.

For $\xi^4\ne1$ no nonidentity multiplicative translate preserves the geometric object. It would have to permute the exact singularities $\{1,-1\}$ on the torus, and the nontrivial permutation would exchange distinct inertia determinants. The geometric group contains $\mathrm{SL}_2$. Here is a group argument in detail. It is reductive by purity and semisimplicity, and finite image is impossible for this nonpunctual object by Katz's theorem FFK B.2(2). A one-dimensional tensor character of finite order in this category is a skyscraper, by FFK B.3–B.4, or by B.2 after descent. If the identity component were a nontrivial torus, the finite determinant condition would give two distinct weights. The full group must interchange their lines by irreducibility. The sign of the permutation gives a nontrivial self-twist, using the diagonal intertwiner $(1,-1)$ in those lines. This would be a nontrivial translate. The only remaining connected reductive possibility in $\mathrm{SL}_2$ is $\mathrm{SL}_2$ itself.

In a product of these fibre representations, if two projections with connected image $\mathrm{SL}_2$ use the same simple Lie factor, they are projectively conjugate on the identity component by simplicity and innerness of all automorphisms of $\mathrm{PGL}_2$. They remain projectively conjugate on the full group. After the conjugation, each component induces the same conjugation on the common connected projective image, whose centralizer in $\mathrm{PGL}_2$ is trivial. The two linear representations thus differ by a character with fourth power one by the determinant bound. Again this gives a translate. The local determinants then force $\xi_i^2=\xi_j^{\pm2}$. This reasoning includes any small-order leg with connected image $\mathrm{SL}_2$. Components having connected image smaller than that cannot receive a nontrivial action of that simple Lie factor. Formally, in the common reductive group each surjection of its derived Lie algebra onto $\mathfrak{sl}_2$ uses just one simple ideal, because the images are commuting ideals. Hence the single unmatched label in (53) supplies an $\mathfrak{sl}_2$ acting in just one two-dimensional factor. The tensor product has **no** one-dimensional subrepresentation, so its middle convolution has no punctual constituent.

#### Frobenius cycles and the uniform complete sum

For a place of degree f use the f conjugates of $M_\xi$, including repeated objects. Their middle convolution has a Weil structure given by the cyclic permutation with the original $q^f$-Frobenius at the wrap. Take the convolution of these objects over the ramified factors, and call the result N over k. One can construct it by first doing the multiple compact convolution, with the canonical permutation isomorphisms of the complexes and the cyclic descent, then passing to the middle object. Equivalently over a common finite extension take the image in the ordinary convolution, which is functorial for these permutations. The descent is effective since the power returning all slots is the given Frobenius over that extension. Purity of weight zero follows by the two weight inequalities for the middle image (FFK Theorem 3.33 and its proof), or by checking it after that extension.

Here are the details on exceptional Mellin fibres. The compact convolution and its middle representative agree modulo negligible objects in the derived convolution category by FFK §3, in particular Lemma 3.8, (3.1) and Example 3.21(1). On $\mathbb G_m$ the extra perverse constituents are shifted Kummer systems. Twisting by a base character and taking compact cohomology kills each such system except for at most one base character, since a geometrically nontrivial tame character on $\mathbb G_m$ has zero compact cohomology. These assertions can be applied to the canonical map from multiple compact to multiple ordinary convolution, using perverse degree zero and taking its image. The kernel and cokernel there are negligible. Alternatively apply them successively and use functoriality of the quotient tensor structure. All exceptional sets here have bounded cardinality **independent of q and the orders of the labels**. The starting tame middle extensions have bounded complexity by their ranks, drops and Euler characteristic on the projective line. FFK Theorem 1.5 bounds the complexities of the two convolutions for the fixed multiplication maps, and Proposition 1.9 bounds the sum of the complexities of their perverse constituents. In particular subquotients and all relevant Kummer lists are bounded. The middle representatives have no Kummer subobjects or quotients.

For the other characters the compact Mellin fibre of N is therefore the tensor of the compact fibres of all the conjugates, with these Frobenius cycles. This follows from the multiplicativity of the Kummer sheaf and Künneth for compact convolution. Each input fibre is in degree zero, so no sign arises from the permutations. The trace of a cycle on a tensor is the trace of the composition around the cycle. It gives exactly the Mellin sum over E with the norm pullback of $\mu$. Even on the bounded exceptional set the input sums and the Mellin sums of N are bounded by compact cohomology in degree zero and weights, as for (56), also allowing punctual summands. This proves the comparison of the product in (53) with the Mellin transform of N up to a common unit scalar, an $O(q^{-1/2})$ pointwise error and $O(1)$ bounded exceptions. Include $\mu=1$ only on the latter transform side.

By the independence just proved N has no geometric punctual constituent under the stated hypothesis. Its trace at every $t\in k^\times$ is $O(q^{-1/2})$ by purity and bounded complexity on the curve, equivalently FFK Proposition 1.11 on simple constituents. Thus the complete sum with weight $\mu(z)$ costs $O(\sqrt q)$ by character orthogonality, which evaluates the transform at $z^{-1}$ with factor $q-1$. The same is true on any coset by expanding the coset indicator over its annihilator, with coefficient absolute sum one. This proves (53).

### 1.16 The exceptional torus and a height count

**PROVED-FULL [theorem | unchecked | class].** Let $T=\operatorname{Res}_{(\mathcal O_K/q)/k}\mathbb G_m$ for the unramified prime q and the fixed degree-ten field. Write $T(k)=(\mathcal O_K/q)^\times$. Let $\mathcal X$ be the complementary set of local characters for which (53)'s unmatched-label hypothesis fails. For a fixed auxiliary ideal $\mathfrak a$ prime to q, with a bounded number of prime divisors, norm $\ll L^2$ and exponents bounded by fixed constants, permit also fixed conductor factors. For unitary Hecke characters $\xi$ with conductor dividing that multiple of $q\mathfrak a$, with restriction to the q-units in $\mathcal X$ and all archimedean parameters $\ll q^{O(\epsilon)}$, we have
$$
               \sum_{\xi_0}\int |L_K(1/2+it,\xi_0)|^2\,dt
                        \ll q^{25/4+O(\epsilon)}N\mathfrak a .               \tag{57}
$$
Here and below arbitrarily small further power losses are allowed. The sum and integral parametrize $\xi=\xi_0|\cdot|^{it}$ as in (47) with the indicated bounds. We may intersect the family with any further restrictions. No unproved moment estimates for characters over subfields enter this bound.

#### The subgroup for orthogonality

Over $\bar k$ number the ten coordinates by the embeddings of the residue algebra, so that Frobenius permutes them. Remove labels of order dividing 8 and group the others by equality of their squares up to inversion. There are $v\le5$ blocks, each of size at least two. In each block choose signs $s_i=\pm1$ making the signed squares equal. They are determined up to a simultaneous reversal in each block, since these squares do not have order at most two. Frobenius therefore preserves the partition and takes signs to the corresponding signs up to block reversal. The equations
$$
                \prod_{i\in B} t_i^{s_i}=1\qquad(B\ {\rm a\ block})           \tag{58}
$$
define a k-subtorus H of dimension $10-v$. The rows are disjoint primitive vectors, hence H is connected.

For each choice of this bounded combinatorial data the allowed characters lie in $O(1)$ cosets of the annihilator of $H(k)$. To check this, take a common finite splitting field $k_m$ of the residue algebra. Pull the character back by the finite-field norm $T(k_m)\to T(k)$. On the split coordinates its components are precisely the Frobenius conjugates of each residue-field character extended by norm, in cyclic order up to orientation. This also follows by multiplying the Frobenius translates of a tuple supported in one slot. Its eighth power is trivial on $H(k_m)$ by (58). The norm on the connected torus H is onto $H(k)$ by Lang's theorem. Explicitly for $h\in H(k)$ solve $F^m(x)/x=h$ over $\bar k$, then $F(x)/x\in H(k_m)$ has norm h. Thus restriction to $H(k)$ has order dividing 8, with at most $8^{10}$ choices since these finite groups embed into products of ten cyclic groups. The annihilator has size $\ll q^v$, using the finite-field point count of a torus, or the determinant of $qI$ minus a finite-order matrix on its character lattice. This argument imposes all the relations over the true residue algebra, without treating nonsplit coordinates as independent rational residues.

#### Principal ratios of bounded height

Fix one such H. For $t\in K^\times$ integral and invertible at all primes over q, let $B(t)$ be the **unnormalized** multiplicative height of $[t:1]$ over K. If $(t)=\mathfrak b/\mathfrak c$ with coprime integral ideals, it is
$$
               B(t)=N\mathfrak c\prod_{\sigma}\max(1,|\sigma t|).
$$
Let $R_H(Y)$ count these t with $Y\le B(t)<2Y$ and reduction in $H(k)$. Set $h=\log_q Y$, $\tau=h/10$, $0\le h\le 5+l+O(\epsilon)$. We claim
$$
          q^v R_H(Y)/Y\ \ll\ q^{25/4+O(\epsilon)} .                          \tag{59}
$$

Write $t=\alpha/\beta$, with integral $\alpha,\beta$ having common ideal in a fixed list of class representatives. This is possible by multiplying the coprime numerator and denominator ideals by a fixed ideal of their common inverse class. Indeed their quotient is $(t)$, so after choosing a generator for the new denominator take its product by t. By multiplying both generators by a unit one can take every conjugate of both to have modulus $\ll q^\tau$, since the product of the local maxima is $B(t)$ times a bounded constant and the log-unit lattice has bounded covering radius in the sum-zero hyperplane. Thus both lie in a fixed integral-basis cube of side $O(q^\tau)$, and both are units at q for sufficiently large q.

For each fixed $\beta$ the allowed residues of $\alpha$ lie on an algebraic set of bounded degree and dimension $10-v$ over $\bar k$, by multiplication with $\beta$ in (58) and passage to closure. The coordinate change from a fixed integral basis is invertible since the algebra is étale. A Cartesian grid of side S less than q has $O(S^e)$ points on a bounded-degree variety of dimension e in a fixed ambient dimension. One proof is to separate irreducible components and slice a nonconstant coordinate through all its S allowed values, decreasing dimension and controlling the degree by Bézout. The same holds for cubes of side a fixed multiple of S, by partition. Hence
$$
                    R_H(Y)\ll q^{(20-v)\tau}.                               \tag{60}
$$
Also $|H(k)|\ll q^{10-v}$. For each fixed residue a box of pairs of diameter $c\min(q^\tau,q^{1-\tau})$, c a sufficiently small constant, contains at most one quotient. Indeed $\alpha\beta'-\alpha'\beta$ lies in $q\mathcal O_K$ and its conjugates have modulus $<q$ by differencing the two pairs first. The norm forces equality of the quotients. This gives
$$
                   R_H(Y)\ll q^{10-v+4(h-5)_+}.                             \tag{61}
$$
The extra exponent comes from twenty coordinates, each partitioned into $O(1+q^{2\tau-1})$ pieces.

For $h>5$ the exponent in (59) is at most $5+3l+O(\epsilon)$. For $h\le5$ and $v\le4$ it is at most
$$
                  v+\max_{h\ge0}\min((10-v)h/10,10-v-h)
                         =100/(20-v)\le25/4.
$$
At $v=5$ every slot belongs to a pair and (58) says that its two coordinates are equal or inverse. On the locus where some $t_i=-1$ both slots in one pair are fixed. This locus has dimension at most four and bounded degree over $\bar k$, so the grid bound and the residue bound use four in place of five as dimension. The exponent is at most $5+16/14<25/4$. This argument does not require the chosen pair to be individually rational over k.

#### Matched pairs and the short vector

It remains to treat $v=5$ with no coordinate $-1$. On this open set apply the Cayley transformation
$$
                        z=(t-1)/(t+1).
$$
On residues it turns equal or inverse into equal or opposite. Thus z belongs modulo q to a five-dimensional k-linear space U whose defining equations over $\bar k$ are disjoint signed pair equalities. It is closed under coordinatewise inversion of units. The homogeneous pair for z can be taken to be $(\alpha-\beta,\alpha+\beta)$, in the same sized cube up to fixed constants, with the second entry a unit at q. This argument uses only the **original** height restriction on t. The transformed pair need not be primitive. Rename the entries $(x,y)$.

For $\tau\ge3/8$ use (61) when $h\le5$, giving exponent $\le 10-10(3/8)=25/4$. For $0\le\tau\le3/8$ count the pairs by y, with x in the lattice $\Lambda_y$ of integral points reducing into $yU$. The desired upper bound on the pair count is $O(q^{10\tau+5/4})$. There are $O(q^{10\tau})$ choices for y. A fibre of $\le q^{5/4}$ points is harmless. For any larger fibre let m be the rank of the lattice vectors in the cube. If $\lambda_i$ are the successive minima for the unit cube then
$$
 \#\{\text{fibre points}\}\ll
      \frac{q^{m\tau}}{\prod_{i\le m}\lambda_i},\qquad
             \prod_{i\le m}\lambda_i\gg q^{(m-5)_+}.                        \tag{62}
$$
The first bound is the standard successive-minima lattice count (or use a basis of controlled lengths in the span and Minkowski's second theorem). For the second take independent vectors attaining the minima. Their matrix has rank at most five modulo q, so every nonzero m-minor is divisible by $q^{(m-5)_+}$ by integral row reduction. For $m\ge6$ the exponent in (62) is at most $6(3/8)-1=5/4$. To exclude the case of equality from the large fibres use a fixed sufficiently large constant times $q^{5/4}$ as the small-fibre threshold.

Now $1\le m\le5$. A large fibre forces a nonzero vector $x_*\in\Lambda_y$ of size $\ll q^{\tau-1/4}$ by (62) and monotonicity of minima. This vector is a unit at q. Indeed a zero in its reduction forces a second zero by the pair equations and the fact that y is a unit. The norm would be divisible by $q^2$ because the number of geometric zero slots, equal to the sum of the residue degrees of the zero factors, is at least two, whereas its absolute value is $O(q^{10\tau-5/2})\ll q^{5/4}$. Therefore $y\bmod q\in x_*U$ by inversion. If $\tau<1/4$, either the small vector is impossible or $q^{\tau-1/4}$ is bounded below by a fixed positive constant. There are in all cases $O(q^{10\tau-5/2})$ possible nonzero $x_*$ when any exist. For each there are $O(q^{5\tau})$ choices of y and then $O(q^{5\tau})$ choices of x by the grid bound. So the large fibres together cost
$$
                   O(q^{20\tau-5/2})=O(q^{10\tau+5/4}).
$$
This proves (59). The short vector need not occur among the ratios of ideals counted on the analytic side. Its only role is to restrict y in a second direction. Counting only the five-dimensional residues, or simply using the dimension for fixed y throughout, gives a weaker exponent.

#### From height to the exceptional moment

Separate the pure norm characters, whose contribution on these windows is $q^{O(\epsilon)}$ by the fixed-field bound. The ordinary two-piece approximate functional equation for the remaining Hecke lines, with a Gaussian factor as in (40), has length
$$
                \le q^{5+O(\epsilon)} (N\mathfrak a)^{1/2}
                       \ll q^{5+l+O(\epsilon)}
$$
up to an arbitrarily small power. This follows from the degree-one completed Hecke function over K with conductor at most a constant times $q^{10}N\mathfrak a$, using Stirling on the given archimedean box. Equivalently use a direct Mellin integral at the square root of the analytic conductor and reflect. Both weights have bounded dyadic variation up to arbitrarily small power losses on this range and arbitrary inverse powers beyond it, by shifting the integral on the right. The root number has modulus one. It suffices by partial summation to estimate dyadic sharp prefixes with coefficients $(N\mathfrak b)^{-1/2}$ on ideals, also with conjugate characters.

We give the uniformity details of this reduction, as the archimedean characters are correlated with the finite labels.

* Split off powers of all primes dividing q, the fixed factors or $\mathfrak a$, including possible unramified ones. There are a bounded number of primes, hence at most logarithmic powers of choices up to the length cap. Use the triangle inequality for their phases and the trivial bound on their inverse square-root weights. There are $O(N\mathfrak a)$ possible auxiliary unit labels, with a fixed extra factor, and only a bounded number of choices of signs. Fix these labels.
* For each q-unit label, the archimedean parameters trivial on the positive norm section satisfy a translate of the fixed dual unit-lattice condition in dimension nine. Within the window there are $O(q^{O(\epsilon)})$ choices, and at most the fixed class number of extensions for each, by the idèle class exact sequence (compare BFW Lemma 8.1). Integration in the remaining norm parameter costs $O(q^{O(\epsilon)})$. We may thus take the supremum over a full archimedean box for each finite label.
* Split the ideals into ideal classes. For each use a representative prime to the removed primes, of bounded norm. One can preselect finitely many pairwise coprime representatives for each class off the fixed support, more than the number of varying removed primes. For each ideal divide by that representative, fix a generator of the resulting principal fractional ideal and balance its conjugates by a unit. The Hecke value is now a common phase for the class times the finite characters on that generator (or all inverses) times the real signs and archimedean phases. The dependence on the continuous parameters is through exponentials with frequencies $O(\log q)$, uniformly for the balanced generators. The absolute values of derivatives of any fixed order cost only logarithms on these coefficients.
* Remove the supremum over the archimedean box by the one-variable Sobolev inequality on unit intervals successively in all ten coordinates, bounding the supremum by the sum of squared integrals of the mixed derivatives of order at most one in each coordinate on a slightly enlarged box. The volume costs $q^{O(\epsilon)}$. For a maximal sharp prefix use dyadic binary decomposition on an ordering by norm, costing logarithms. At each tree depth any ordered pair of ideals occurs together at most once. This justifies orthogonality with fixed coefficient lists even though the original parameters and smooth weights varied with the finite label.

On an ideal block of norms $\asymp W$, completing the q-labels to an annihilator coset and squaring now costs at most $O(q^{v+O(\epsilon)}/W)$ times the number of same-class ordered ideal pairs whose principal quotient generator t reduces into $H(k)$. The ratio is the quotient of the two chosen generators and all the individual archimedean comparisons between them are bounded by fixed constants. Thus if $(t)=\mathfrak b/\mathfrak c$ in coprime terms, $B(t)\asymp N\mathfrak c\ll W$. The two ideals must equal these coprime ideals times a common ideal of norm $O(W/B(t))$, giving $O(W/B(t))$ possibilities by elementary ideal counting in a fixed field. This is an **upper bound** even if the balancing convention selects only one of several generators. Sum over dyadic heights using (59), then over the auxiliary labels. This proves (57), including for the reflected characters by inversion.

### 1.17 Adding the conductor costs

**PROVED-FULL [implication | unchecked | class].** We finish (45). In a term of (51) let M be the norm of its auxiliary modulus. It is $pp'$ for two different primes, $p^2$ for the index-two piece at p, and 1 for the identity piece. All are prime to the target level. By (49) the auxiliary product costs $\ll M^{-1/2}$, supported on conductor dividing that modulus. Constants from BFW's normalizations away from the selected primes are independent of the size of the amplifier. Indeed for a given term use the standard test outside its at most two selected places and the common target places, with the same local Haar measures as in (48).

For the labels satisfying (53), sum over the twisting coset before majorizing, then use BFW Theorem 1.9 on the full dual family for that modulus. The cost per term, before division by $P_L^2$ and up to arbitrarily small powers, is at most
$$
                         \sqrt q\, M^{-1/2} q^{10} M .
$$
The other labels cost at most r in the coset sum by the local bounds. Their fourth moment is at most their second moment (57) times the square of (47), so their cost per term is at most
$$
                r M^{-1/2}\,(q^{10}M)^{1/3} q^{25/4}M .
$$
Both estimates concern the modulus of the **summed** dual terms. Neither requires the transformed weight itself to be nonnegative. The rapid real-weight tails may first be removed using the trivial r and Theorem 1.9 on larger boxes. There are $P_L^2$ ordered choices and only $O(P_L)$ additional diagonal terms. Since $M\ll L^2$, division by $P_L^2$ gives the second and third terms of (45). The first is the degenerate bound of §1.14. This completes the proof of (45) and hence of (43)–(44).

The exponent comparison is worth making explicit. At $a=a_7$ the limiting $l=.0885124470718\ldots$ gives $10-l=9.9114875529281\ldots$ and $10/3+25/4+5l/3=9.7308540784530\ldots$. The active costs are the scaled degenerate term and the ordinary dual fourth moment after complete Mellin cancellation. The exceptional torus has slack. The meeting length in (46) is $y=4.9808540784530\ldots$. At $\beta=.795$, keeping these same inputs would require both $y>5.59$ and $y<4.10$. The improvement therefore has a measurable boundary well before that target. In particular these estimates do not prove the proposed $.7205$ conclusion or the signed on-line order inequality of §1.0.

### 1.18 Composite divisors in all degrees and a sharper window for the two moving problems

**PROVED-FULL [theorem | unchecked | universal].** Here is a second argument for the two tails. It also gives a new way to reach the reduction (28a) without the extra hypothesis in §1.9. In this section and the next three, $P$ is **any fixed irreducible integer polynomial** of degree $d\ge3$, $X\le x<2X$, $k\ge2$ is fixed and y is a positive integer. After changing sign we can assume a positive leading coefficient. Count the pairs
$$
                  y\ge X^{31/32},\qquad y^k\mid P(x).                          \tag{63}
$$
The count is $O_{P,k,\epsilon}(X^{b+\epsilon})$ with the following b. The same b works for every larger k. No local admissibility hypothesis is needed.

| d | k | b |
|---|---:|---:|
| 3–4 | 2 | .960 |
| 5–8 | 3 | .993 |
| 9–11 | 4 | .980 |
| 12–15 | 5 | .996 |
| 16 | 6 | .900 |

In general there is an absolute constant C such that a power saving holds whenever
$$
 k\ \ge\ \frac{d+(1+\log 2)\log d-(\log 2)\log\log d}{4}+C.                     \tag{64}
$$
In particular, for $k$ as here or in the table, any fixed **separable product** with all irreducible factors covered by k has the usual Euler-product density of k-power-free values. For this corollary only, first count with finitely many primes by CRT. Above that finite list and through $X^{31/32}$ the root bound at good primes costs at most $O(\sum_{l>B} X/l^k+X^{31/32})$ if the list includes all primes through B. Beyond that range a prime power must lie in one factor. For degrees one and two use §1.9 after (27). Let B increase after X. The density is positive exactly when no local factor vanishes.

There is a second conclusion for smaller k. Outside $O_{P,\epsilon}(X^{1-1/2000+\epsilon})$ arguments, **every** y in (63) lies strictly between $X^{t_-}$ and $X^{t_+}$ in these rows.

| d | k | $t_-$ | $t_+$ |
|---|---:|---:|---:|
| 8 | 2 | 1.021 | 3.199 |
| 16 | 2 | 1.007 | 7.153 |
| 16 | 3 | 1.007 | 4.486 |
| 16 | 4 | 1.007 | 3.133 |
| 16 | 5 | 1.306 | 2.004 |

These are sufficient bounds. The left boundaries except the last still use (17). The count is on arguments or pairs, including composite roots on both sides. Neither table estimates a proportion taken over moduli.

**Provenance and audit boundary.** I used the proof ideas of [F20 §3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/03-affine-counting.tex) on adaptive primes, [§7](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/07-hilbert-bounds.tex) on selected pairs and [§§8](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/08-quartic-geometry.tex)–[9](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/09-curves.tex) on surfaces and curves. These are direct sources, particularly for the deletion argument. The needed proofs are given below. We do **not** invoke the truth of a December theorem in (63)–(64). In particular this path bypasses the initial real direction cuts and changes of lattice in that proof. The new steps are the successive projections with a separate pole at each omitted coordinate, the reversed field count, the extensions to the other degrees and the resulting prices. In terms of the common question of §1.0, the determinant is an actual integer top exterior coordinate. Its simultaneous local divisibility is effective only after exhibiting enough independent **integral** columns. The cost at an omitted label here is visible as an entire family of pole orders.

#### The coordinates and the thresholds

For $y\gg X^{(d-7/8)/k}$ the fixed-s argument of §1.4 gives $O_\epsilon(X^{7/8+\epsilon})$. On the remaining range split $\log_X y$ into finitely many intervals $[l,r]$ and work on one. Use (14) with $m=1,f=d$. The construction needs no parity hypothesis here. The integral coordinates in the two blocks come respectively from $\beta,\alpha$. Put
$$
          U=r/d,\qquad V=1-kl/d,\qquad Q=kU+V .
$$
Their boxes have sizes $O(X^U)$ and $O(X^V)$ in each coordinate. In a fixed normal field take the embedding coordinates $a_i,b_i$ of the blocks, specifically $a_i=\beta_i$, $b_i=\alpha_i/(DL)$ in the notation of (14), to write
$$
            a_i^k b_i=x-\theta_i,\qquad 1\le i\le d.                         \tag{65}
$$
Here $\theta_i$ denote the original distinct roots of P. Work separately for the finite set of scalings in (14). Within each block the coordinate change is invertible over the normal field. The common x is itself a rational polynomial in the integral coordinates, by averaging (65) over the embeddings.

Select one point for each x represented. Counting the others as pairs costs $X^\epsilon$ by the divisor bound. A fixed x costs one point. A fixed a, even a fixed absolute norm of a, costs $O_\epsilon(X^\epsilon)$ by the finite norm ratios and the root estimate modulo $y^k>X$ in §1.5. A fixed b costs as little by the fixed-s argument, which works in every degree at least three. In particular fixing **one embedding** of either block costs that little, since the original coordinates are rational.

For any irreducible variety Y of dimension h in the equations, give polynomials in the integral coordinates the two weights U and V. The span of their restrictions of weight at most T has dimension $H_Y(T)$. Working over $\mathbb C$, this filtration is unchanged in (65). For every fixed degree cap on Y, uniformly in its coefficients, we will have either $O_\epsilon(X^\epsilon)$ selected points on Y, or
$$
        H_Y(T)\ge \frac{T^h}{h!\delta_h^h}-O(T^{h-1}+1).                       \tag{66}
$$
It suffices to consider varieties defined over $\mathbb Q$ in the integral coordinates, meeting the open set in (65) where the two blocks have no zero entry. The first dimension is $d+1$. In that dimension we may take $\delta_{d+1}^{d+1}=(UV/Q)^d$. For $2\le h\le d$ put
$$
 \begin{split}
 W_h&=(UV)^h/Q^{h-1},\quad N_h=W_h/V,\qquad
 A_h=\frac{W_h}{U(1+(d-h)kU/Q)},\\
 B_h&=\frac{W_h}{\min(U,k^{d-h}\min(U,V))},\qquad
 \delta_h^h=\min\{\max(N_h,A_h),B_h\}.                                      \tag{67}
 \end{split}
$$
For $h=2$ and $d=8,16$ replace $N_2$ before taking the maximum by
$$
           \min\{N_2,\max(W_2/\min(2V,U+V,4U),U^2/3)\}.                       \tag{68}
$$
Finally take
$$
          \delta_1=\min\{V/2,\max(U/2,\min(U,V/((d-1)(k-1))))\}.             \tag{69}
$$
The price on this interval, proved in §1.20, is $X^{E+\epsilon}$ with
$$
             E=\sum_{h=1}^{d+1}\max_{h\le j\le d+1}\delta_j .               \tag{70}
$$

#### A calculation for selected pairs

Take h pairs in (65), with x nonconstant and the projected image of dimension h, $2\le h\le d$. The selected a's together with x generate the projected field, so they satisfy a single irreducible equation
$$
       F(a,x)=\sum_I a^I f_I(x)=0,\qquad
       e_i=\min_I(I_i+k\nu_{i,I}),\quad
       \nu_{i,I}=\operatorname{ord}_{x-\theta_i} f_I.
$$
Use nonzero coefficients only. The filtered Hilbert dimension on the image is
$$
 \frac{D}{W_h}\frac{T^h}{h!}+O(T^{h-1}+1),\qquad
                 D=\max_I(U|I|+Q\deg f_I)-U\sum_i e_i.                      \tag{71}
$$
To verify it write $f_I=g_I\prod_i(x-\theta_i)^{\nu_{i,I}}$, substituting $x=a_1^kb_1+\theta_1$ after relabeling. The additional equation to the $h-1$ product differences is
$$
                     C_1=\sum_I a^{I+k\nu_I-e} b^{\nu_I}g_I(x)=0 .
$$
On the open where the a's are nonzero these are precisely the Laurent presentation by F. At $a_i=0$ every other $a_j$ is nonzero. Before imposing $C_1$ the coordinates $a_{-i},b_i$ are free. The terms surviving have $I_i+k\nu_{i,I}=e_i$ and, up to nonzero constants, are $a_{-i}^{I_{-i}-e_{-i}}b_i^{\nu_{i,I}}$. They are distinct since these exponents recover I. Thus this part has dimension at most $h-1$ after the equation.

At weighted infinity the products coincide, say at q. On their nonzero-a open the part of weight D is $a^{-e}$ times the top $(U,Q)$ part of $F(a,q)$, a nonzero Laurent polynomial. Thus D is exact, and positive since a nonzero constant cannot vanish on the image. If one a vanishes at infinity the product is zero and the h pairs lie on a union of coordinate h-planes. Consequently after clearing denominators of the weights and homogenizing with one variable of weight one, there are h equations of codimension h. Both boundaries have dimension at most h in the resulting cone of dimension $h+1$. This complete intersection has no embedded components, by the regular sequence criterion in a polynomial ring. Its dense open is integral and generically reduced by the Laurent presentation, so its ideal is prime and saturated for the homogenizing variable.

Let M clear the weight denominators. Dehomogenizing the degree $\lfloor MT\rfloor$ part gives exactly the filtered space by saturation. Its Hilbert series is
$$
         \frac{(1-z^{MQ})^{h-1}(1-z^{MD})}
              {(1-z)(1-z^{MU})^h(1-z^{MV})^h}.
$$
Away from 1 the pole order is at most h, since if both block factors vanish so do all numerator factors, D being a monomial weight. The leading pole at 1 gives (71). The degrees of F are bounded by graph and projection degrees, so all errors are uniform for fixed rational weights. With m independent a's over $\mathbb C(x)$ and no F, the same argument gives coefficient $Q^{m-1}/(UV)^m$ in dimension $m+1$, in units of $T^{m+1}/(m+1)!$. The affine and infinite boundaries again drop dimension. This proves the first threshold.

If h of the a's are independent on Y, apply (71) to those pairs. Then $C_1$ must involve some b, so $D\ge V$ and $N_h$ works. Alternatively, if h b's are independent on Y, their pairs have dimension h, and $D\ge U$ by the reverse argument. If the b-image has smaller dimension, it must have dimension $h-1$ since b and x determine a up to finitely many choices. Now x is transcendental over the b-image field. Adjoining the a's to that field with x has degree $k^d$. The classes $(x-\theta_i)/b_i$ have independent simple zeros in the rational function variable x. Equivalently use Eisenstein successively at these zeros, where earlier radicals are unramified. Select $h-1$ independent b's and one more. The h pairs have dimension h. The monomials with exponents below k in the remaining a's are independent over the selected field, even over its compositum with all b's. Multiplication by these monomials increases the coefficient in (71) by a factor at least $k^{d-h}$, since the shifts in T are bounded. Here $D\ge\min(U,V)$. This proves the bound $B_h$ in both cases.

### 1.19 A separate pole for each omitted coordinate

**PROVED-FULL [theorem | unchecked | class].** It remains to price the case where the a-image has dimension $m=h-1$, so x is transcendental over its field. Call this case vertical. We will use the affine zero sets in the **a-image**, before adjoining b.

First, for each j there is a point of the closed a-image with
$$
                         a_j=0,\qquad\prod_{i\ne j}a_i\ne0,                  \tag{72}
$$
unless the sample on Y costs $O_\epsilon(X^\epsilon)$. Here and below a selected point has all coordinates nonzero. If (72) fails, a bounded power of the product in (72) is $a_j H$ on the image for a polynomial H of bounded degree.

Here are details about both uniformity and coefficient heights in this step.

* In fixed dimension, an irreducible variety of bounded degree has set-theoretic defining equations of bounded degree. Indeed for a point outside its projective closure project to one dimension more than the variety from a general center disjoint from the join of that point and the closure. The image hypersurface has degree at most the original degree and separates the point. The projection on the closure is finite, since a positive-dimensional projective fiber would meet the center. For an existing hypersurface take its own equation. A basis of the bounded-degree equations suffices. Apply this to the a-image, whose degree is bounded by linear projection.
* Use the Nullstellensatz with those equations, $a_j=0$ and a new variable inverting the product. The degrees in the identity for 1 can be bounded using only the number of variables, number of equations and degrees. For example, if this failed for fixed bounds, take a sequence with no identity of degree up to the sequence index. In a nonprincipal ultraproduct of the coefficient fields the system still has no zero, by the finite list of equations and Łoś's theorem. This is an algebraically closed field. A Nullstellensatz identity there has some finite degree, and the finite coefficient equations for that degree give the identity back for almost all indices in the ultrafilter, a contradiction. Substitution and clearing denominators now give the required bounded power and H.
* We only need H on the actual finite sample. With the preceding bounds its coefficient system on those points is linear, consistent over $\mathbb C$, and written over the fixed normal field. Its width is bounded and its entries have polynomial height, with fixed denominators, by (65). Selecting a basis of rows and using minors supplies a solution with algebraic integer numerators and one nonzero algebraic integer denominator, all of size $X^{O(1)}$ in every embedding. This does not require small equations for the original variety.
* For each point the two algebraic integers giving any two distinct conjugates of a have gcd ideal bounded by fixed differences of roots after clearing the fixed scaling. This follows by subtracting the two products in (65). Thus the ideal of $a_j$ divides the common denominator just found times a fixed ideal, at every sample point. Indeed the loss at a prime ideal from the product of the other conjugates is bounded by a fixed multiple of the sum of the pairwise minimum valuations. Its absolute norm therefore divides a fixed nonzero integer of size $X^{O(1)}$ for this sample. In the normal field this norm is a fixed power of the absolute norm of the a block. The divisor bound and the fixed-norm estimate prove the exception.

Order the coordinates with $a_1,\ldots,a_m$ independent. Project successively to the first j a's, using the closure $S_j$ at each step. It has dimension m for every $j\ge m$. The projected pairs are obtained generically by adjoining **free** x and using (65). At $j=h$ the additional F in (71) involves only the a's and has no coordinate factor, so $D\ge U$. Start with this lower bound $U/W_h$ on the coefficient.

For each $j>h$ take in $S_j$ an irreducible component of $a_j=0$ through the image of a point (72). It has dimension $m-1$ by the principal ideal theorem. All earlier a's are generically nonzero there, and the first $j-1$ a's generate its field. These statements are the reason for using **successive** projections. An arbitrary projection of a divisor of the full a-image can contract it.

On this component, still adjoining free x, one can use $m-1$ independent earlier a's and one more earlier pair. The same argument as at $j=h$ supplies the lower coefficient
$$
                           UQ^{m-1}/(UV)^m                                 \tag{73}
$$
in dimension m. For $m=1$ one earlier nonzero a is constant there, so the corresponding b is linear in x and gives exactly the required lower coefficient $1/V$ by its powers. For $m>1$ a constant or proportional extra a causes no problem in (71).

In addition to the functions already obtained from the first $j-1$ pairs, take
$$
        b_j^r a_j^z M,\qquad r\ge1,\qquad 0\le z<k,\qquad
                       \operatorname{wt} M\le T-rV-zU.                       \tag{74}
$$
For each $(r,z)$ use earlier monomials M independent on this component with x free, in the quantity supplied by (73). In a relation, multiply by the largest occurring power $a_j^{kr-z}$ and restrict to the component away from the earlier zeros. Only one $(r,z)$ survives. Its leading coefficient is $(x-\theta_j)^r$ times a combination of the independent restrictions. The factor is nonzero. This removes all new columns successively. Earlier independent columns remain independent by dominance of the successive projection. Summing in r for each z multiplies (73) by $k/V$ in the new leading coefficient, with error $O(T^{h-1}+1)$. Relative to $U/W_h$ this is $kU/Q$ per omitted index. This proves $A_h$ with **$d-h$** extra families. The h-th pair was already charged in the base.

#### The two-dimensional improvement in degrees eight and sixteen

Suppose two a's are algebraically independent on a surface Y, and $d=8$ or 16. Let S be the a-image closure. If its degree is at least three, a general two-coordinate linear projection of S has degree at least three. Take a further general linear form separating the generic sheets. Its first three powers (starting at zero) times monomials in the two projected coordinates give a leading coefficient at least $3/U^2$. This proves that case of (68). In every case where a pair $a_i,a_j$ is independent but has $D<D_0=\min(2V,U+V,4U)$ in (71), the equation must have the form
$$
       c_i b_i+c_j b_j=S_{ij}(a_i,a_j),\qquad
       \deg S_{ij}\le3,\quad(c_i,c_j)\ne (0,0).                              \tag{75}
$$
In particular x is rational in these coordinates since
$$
       (c_i a_j^k+c_j a_i^k)x
       = c_i\theta_i a_j^k+c_j\theta_j a_i^k+a_i^ka_j^k S_{ij}.               \tag{76}
$$

If S has degree two it spans an affine three-space and is a quadric there, by the elementary degree bound $\deg S\ge1+\operatorname{codim}_{\rm span} S$. In the projective plane of directions of the span take the lines given by the linear parts of $a_i$. None of the linear parts is zero since the span is rational in integral-basis coordinates and each nonzero rational direction has all conjugates nonzero. The lines have no common point since the linear parts span the dual. Their distinct number divides d by Galois transitivity, and so is at least four. Each line meets the others at three or more distinct points. In fact take a triangle of lines. A fourth distinct line gives a new intersection on at least one side since a line through two vertices would already be a side. Then use transitivity. A nonzero quadratic cannot vanish at all pair intersections, since it would contain every line. At one intersection the quadratic part of the quadric is nonzero. The corresponding two coordinates project S with degree two, by the quadratic equation along that direction. If (75) holds, the selected pairs generate just the two-coordinate field by (76). Thus the full field has degree at least two over it. Multiply the families for (71) also by one coordinate outside that field. This doubles the coefficient, sufficient since $2D\ge 2V$. If (75) was not needed because $D\ge D_0$, (71) already suffices.

It remains to consider a plane S. Connect two indices when their linear parts are independent. This graph is complete multipartite with at least two classes. Assume every edge has (75), else we are done. Formula (76) gives a common rational x on the plane. If it is polynomial it has degree at most $k+3$ by independence. Each index has nonzero coefficient in **some** such relation by transitivity applied to one nonzero coefficient, even if the selected representatives of the equations were not invariant. For such an index i, at the generic point of $a_i=0$ the partner $b_j$ is regular. Thus $b_i$ is also regular there, and $a_i^k$ divides $x-\theta_i$. These zero lines are distinct. On a general affine line differentiation now forces $\deg x\ge 1+d(k-1)>k+3$.

If x is nonpolynomial both coefficients in every relation are nonzero. An irreducible factor of the reduced denominator divides every $c_i a_j^k+c_j a_i^k$ by (76). It defines a line transverse to the two zero lines of each edge and through their intersection. Connectivity gives a common intersection O of all the zero lines. Scale coordinates centered at O by a variable tending to zero in (76). On the projective line of directions the limit is a fractional linear transform of $(a_i/a_j)^k$ with nonzero determinant for every edge. Its only two branch values are $\theta_i,\theta_j$. Distinct edges with different endpoint sets cannot give the same function. This proves the contradiction and (68).

#### Curves from either end

For an expensive curve each block has nonconstant image. A generic linear function t on the a block either has function-field degree at least two on the curve or the a-image is a line and that projection has degree one. In the first case take powers of t alone and times a coordinate outside $\mathbb C(t)$, giving coefficient $2/U$. The same alternative works with b and V. In the line case choose a nonconstant integer coordinate s of that block as parameter, so all conjugate slopes are nonzero. Every other integral coordinate is a rational function of s over the rationals by the rationality of the patch and uniqueness of a reduced expression. Its degree is bounded by the plane projection degree.

If any rational function is nonpolynomial the sample is small. Indeed from more than the sum of its numerator and denominator degrees in distinct input-output pairs, interpolation by minors recovers primitive numerator and denominator of polynomial height. Uniqueness follows by cross multiplication. The nonconstant denominator at each integer input must divide the nonzero resultant, so there are $O_\epsilon(X^\epsilon)$ such inputs. The line fixes a block at each input. A genuine pole at a finite input cannot give a point of the affine curve since the reduced graph equation holds there.

Otherwise all coordinates are polynomial in s. On an a-line the d distinct roots of the $a_i$ are critical points of x of multiplicity at least $k-1$ in the derivative. Thus every $b_i$ has degree at least $g=(d-1)(k-1)$. The functions $s^j b_i^t$ for $0\le j<g,t\ge0$ have distinct degrees and give coefficient at least $g/V$, while powers of s give $1/U$. On a b-line the $a_i$ have a common degree e with $\deg x=1+ke$. But the pairwise coprime $a_i$ have $\prod_i a_i^{k-1}$ dividing the derivative of x, so $d(k-1)e\le ke$, forcing $e=0$. This fixes a. Together these results give (69).

### 1.20 Why the same primes can be used after a dimension drop

**PROVED-FULL [implication | unchecked | universal].** We prove (70) from (66), including the necessary uniformity for moving varieties. The following argument is adapted from the prime deletion proof in F20 §3 cited above. Work in ambient dimension $N=2d$, with $R=d+1$ cuts scheduled in dimensions $h=R,\ldots,1$. Keep the entire selected set S fixed when constructing auxiliary equations.

At any bounded-degree intersection Z, cover its sample by a bounded list of pieces. Each piece consists of an irreducible rational variety A of dimension j in Z, $N-j$ integer equations vanishing on A and a corresponding square Jacobian minor $\Delta$ nonzero at the covered points. Degrees are uniformly bounded, coefficient heights at most $X^{O(1)}$. The construction can depend just on Z and the global S.

To see this, split into irreducible varieties. A nonrational component can be intersected with a distinct conjugate under an automorphism of $\mathbb C$ fixing $\mathbb Q$, since all sample points are rational. If all conjugates agree, the unique row-reduced bases of the spaces of equations are fixed and hence rational. For a rational component A of degree e, equations of degree at most e have generic Jacobian rank $N-j$. Indeed keep j independent coordinates, project to them and each remaining one in turn. The hypersurface equations of degrees at most e have nonzero derivative in the additional variable by separability, giving a diagonal minor. Evaluate all monomials of degree at most e on $S\cap A$. The kernel has a spanning set of integer polynomials of polynomial height by minors. If they do not all vanish on A we obtain a proper cut and recurse. Otherwise they span the indicated equations, so supply the minor, and we recurse on its vanishing set for the uncovered part. All recursions lower dimension. Bézout controls the resulting degrees and counts. Single points use the coordinate differences. Make choices deterministically for each input Z and S, ignoring how Z arose.

On such a piece with $j=h$ take L independent monomials of successively lowest weights. By (66) the i-th has weight at most $\delta_h(h!i)^{1/h}+O(1)$. Write $s_h(L)$ for the sum of the first L total degrees in h variables, with monomials counted separately. Simplex counting gives
$$
               s_h(L)=\frac h{h+1}(h!)^{1/h}L^{1+1/h}+O_h(L).
$$
The total weight is at most $\delta_h s_h(L)+O(L)$. Consider a residue class containing a covered point z. At a prime p in its modulus and prime to $\Delta(z)$, all points of the class on A have integral p-adic series in h free differences from z, by successive solution with the invertible minor and Hensel uniqueness. These differences are multiples of p. In the L-column determinant an expansion with repeated free monomial vanishes. Thus $p^{s_h(L)}$ divides the determinant, by expansion modulo arbitrary powers of p. If the distinct such primes have product $\ge X^{\delta_h+\gamma/2}$, choose L sufficiently large in terms of the fixed $\gamma>0$ and the uniform error, then X large. The divisibility exceeds the integer determinant bound. We obtain a rational polynomial of bounded ordinary degree, vanishing on the **whole** class on A and cutting A properly. A class with fewer than L points works as well. This uses (66) only outside the small-sample alternative.

The next pieces depend on earlier primes. We give the selection argument because ordinary smoothness for a single preselected variety would leave a gap. Put $E_h=\max_{h\le j\le R}\delta_j$, $E_{R+1}=0$ and $a_h=E_h-E_{h+1}$. Use a block of distinct primes for each h, accumulating the blocks in descending h. Fix successive ordinary degree bounds for the L-column cuts **before** choosing primes. After each step, intersecting with all equations of that bounded degree and constructing the next list has bounded complexity even on a path where no dimension dropped. This follows because the number of equations can be bounded by the dimension of the polynomial space. Thus the bounds can be fixed recursively over R steps.

For every point z and every block selection make a full path, whether or not the determinants work. Start at its first covering piece. At stage h record the codimension of the space of **all** rational polynomials of the scheduled bounded degree vanishing on its cumulative residue class in $S\cap A$, for its current variety A. Intersect A with that kernel's zero set. Use the first piece of the new list covering z. Continue also at small pieces. Encode the ordered list of codimensions in mixed radices one larger than their respective upper bounds, the earliest digit most significant. Its range has some fixed size M. Under adding one prime to a block the record is nonincreasing. Indeed until a codimension changes, nested kernels have equal dimension and agree, giving the same next lists. The first changed codimension must decrease. Equal records force identical minors on the entire path.

Choose a small $\xi>0$ with $\xi(E_1+R\gamma)<\gamma/2$, a large fixed integer T, then $\zeta>0$ so small that $\zeta(T+1)\le\gamma$. Use disjoint pools of primes in $[X^\zeta,2X^\zeta]$, each growing without bound. Choose each block independently with size t uniform on T consecutive integers starting at $\lceil(a_h+\gamma)/\zeta\rceil$, then as a uniform t-subset. Thus $a_h+\gamma\le t\zeta\le a_h+2\gamma$.

Delete a uniform prime of that block. For each point the probability its record changes is at most $M/T$, since the nonnegative expected record increase telescopes over the consecutive sizes and a change costs at least one. Conditional on the remaining subset and all other blocks, the deleted prime is uniform among the remaining pool candidates. The deleted-path minors at z have a fixed nonzero product of polynomial size, so only $O(1/\zeta)$ prime divisors this large. The probability of dividing that product is $o(1)$, **without conditioning on stability**. If the records agree the full-path product is identical. Hence the expected fraction of the block bad for any full-path minor is at most $M/T+o(1)$. Choose T sufficiently large before $\zeta$. By Markov and a union bound, some realization makes at least half of S good in the sense that the bad fraction is at most $\xi$ in every block.

Count only these good points in the resulting tree. At each step stop at small-sample or zero-dimensional parents. Otherwise the parent dimension j is at most the scheduled h by induction. The good cumulative prime product at z is at least $X^{(1-\xi)(E_h+\gamma)}\ge X^{\delta_h+\gamma/2}$. For $j=h$ the determinant therefore puts a proper cut in the recorded kernel. If $j<h$, no cut is needed to meet the next dimension bound. In a new block each good reduction with nonzero current minor costs $O(p^j)$ possible residues. Fix the j free entries and apply Bézout to the remaining square system at the isolated zeros with invertible Jacobian. For at most $\xi t$ bad primes charge $p^N$, allowing every such subset of the block, a constant number. Thus at most $O(X^{(a_h+2\gamma)(h+N\xi)})$ classes branch at this stage, each with a bounded list of next pieces. On a node the recorded kernel is the same for all points in the same cumulative class. No thinning of the original sample was used in its definition.

Summing exponents gives $\sum_h h a_h=\sum_h E_h$ plus errors made arbitrarily small by choosing first $\gamma$, then $\xi$ small. These choices precede the block sampling. Small-sample losses are also arbitrarily small powers. The bounded number of levels and the factor two for covering at least half of S preserve (70).

#### The large-degree estimate

For (64) take the least integer k allowed there. For large d this is $d/4+O(\log d)$, and it suffices by monotonicity in k. First take point weights $U=t/d$, $V=1-kU$, $31/32\le t\le(d-7/8)/k$, so $Q=1$. The inequalities will be strict uniformly for each fixed large d, hence by continuity apply on a sufficiently fine finite rational subdivision with the actual two endpoint weights. It suffices to use just the forward maximum in (67), with (69) in dimension one.

Write $z=kU$, $w=4z(1-z)\le1$. The two scaled bounds $4k\delta_h$ before taking the forward maximum are
$$
             w V^{-1/h},\qquad w [U(1+(d-h)z)]^{-1/h}.
$$
The first dimension $d+1$ gives $w^{d/(d+1)}(4k)^{1/(d+1)}$. The scaled curve bound is at most 4. If $|z-1/2|>d^{-1/4}$, then in dimension $3\le h\le d$ both displayed bounds are at most
$$
                   w^{1/3}(16d/(d+1-h))^{1/h}.
$$
Indeed $w/V\le4$ and $w^2/[U(1+(d-h)z)]\le16k/(d+1-h)$. In dimension two this gives a bounded cost with the $w^{1/3}$ omitted. Thus for $h\ge3$ the running maxima are bounded by $w^{1/3}\max(32^{1/h},(16d)^{2/d})$, splitting at $d/2$. Their sum is at most $d-\Omega(\sqrt d)+O(\log d)$ by $w<1-4/\sqrt d$.

In the remaining region, the log of the second scaled bound is at most
$$
     \frac{\log(d/(d+1-h))+O(d^{-1/4})}{h}
       \le \frac{\log d}{d}+O(d^{-1/4}/h)
$$
by convexity of the numerator's main term, which is negative at zero. The first has log at most $(\log 2+O(d^{-1/4}))/h$. The dimension $d+1$ contributes log at most $(\log d)/d+O(\log d/d^2)$. Taking the running maxima and summing their exponentials, the squared log errors sum to $O(1)$. Thus
$$
 4k E\le d+\sum_{h=2}^{d+1}\max\{(\log 2)/h,(\log d)/d\}+O(1)
       =d+(1+\log 2)\log d-(\log 2)\log\log d+O(1).
$$
The switch is at $h=d\log 2/\log d$. The constants in these estimates can be chosen absolutely, for example work throughout with $|k-d/4|\le 2\log d$ for sufficiently large d. This proves (64) by taking C large and increasing it for the finitely many remaining d, where $k>2d$ leaves (63) empty. At $z=1/2$ the first dimension and the normal term alone give the same main expression through $O(1)$ **for this forward schedule**. They are costs of a proof, without lower bounds on the actual number of pairs.

### 1.21 Exact prices, remaining events and the untruncated law

**EXACT-COMPUTED [theorem | unchecked | finite_test].** [Arithmetic](scripts/powers_r10.py) · [receipt](powers_r10.json). For the finite tables in §1.18 take $l=31/32$, $r=(d-7/8)/k$ in each full row. For the upper deletions replace l by the displayed $t_+$, and for the extra lower deletion at $(16,5)$ replace r by 1.306. Evaluate (67)–(69) with the stated endpoint weights and round every $\delta_j$ **up** to a multiple of $10^{-8}$, by bracketing its j-th power with integers. Bisect a box if (70) exceeds the claimed price. The 20 intervals close on 209 subintervals, with these largest rounded prices.

| family | number of subintervals | largest price |
|---|---:|---:|
| complete, $k=2$ | 13 | .95855180 |
| complete, $k=3$ | 48 | .99299844 |
| complete, $k=4$ | 28 | .97937615 |
| complete, $k=5$ | 45 | .99567372 |
| complete, $k=6$ | 13 | .89553527 |
| five upper | 36 | .99942829 |
| one lower | 26 | .99948897 |

The additional finite-field test works in characteristic 1009 with weights 1 and 2 and five pairs. The first h form a linear or quadratic graph, with $h=2,3$ and $k=2,3$. Each added a is the first a minus a distinct constant. Independent prefix columns and the predicted restricted columns in (74) give full ranks 52, 83, 53 and 76 on the deterministic samples. A duplicate column lowers each by one. These examples test the order accounting at low degrees.

The receipt includes each original interval, its maximizing subinterval, all rounded thresholds there and the hash of the full ordered subdivision. The verifier regenerates the subdivision including the covering check. This verifies arithmetic, not the incidence or prime arguments.

#### The two moving applications

**PROVED-FULL [theorem | unchecked | class].** Apply the tables to the polynomials of §1.6. The simultaneous deletion costs $O_\epsilon(X^{1-1/2000+\epsilon})$ arguments. In (22)–(23) the additional sample loss for any $0<\delta\le 1/32$ remains as stated. Use $Y_j$ above $Z=X^{31/32}$ as in §1.6.

* All quartics F and $\mathcal N$ lose their entire large repeat, on **both** orientations and both branches. Thus the two-event equivalence of (28a) now holds **without a quartic assumption**, with 7.3544 replaced by **7.153** and the second upper exponent replaced by **4.486**. Indeed any hit in a newly removed upper range has a power-saving count. The proof of necessity for a compound y and the two distinct double hits in the proof of sufficiency are unchanged. In (22) the remaining large loss is the same on both branches.
* On D every remaining repeat is double. In particular $R(D)=Y_2(D)<X^{3.199}$ and at most three large primes are repeated there. On c, G and each $T_j$ the only large repeat multiplicities are $2,3,4,5$. A fifth power uses a prime in $(X^{1.306},X^{2.004})$, and there can be only one on a given polynomial since the upper cutoff holds for the entire $Y_5$.
* The exact local prices simplify. With the same large-prime convention,
$$
 \begin{split}
    4\ell_{>Z}&=\log(Y_2(c)^4Y_3(c)^3Y_4(c)Y_5(c)^2),\\
     R(P)&=Y_2(P)Y_3(P)Y_5(P) \qquad(P=G,T_2,T_{-4}),\\
 W&=Y_2(D)\,R(G)\min_j R(T_j).
 \end{split}                                                                 \tag{77}
$$
Check the exponents on valuations zero through five. In the middle identity the coefficients of the floor functions are $-\mu(k)$ for $k=2,\ldots,5$. In particular there is **no** separate fourth-root charge in that identity. In the first identity it is essential. No level-dependent frame is replaced by the fixed 2730k alphabet in using (77).
* At either orientation take $\delta=1/2000$. A prime start with $J_8^3J\min_j r_j\ge p^{69/16-\eta}$, $0\le\eta<1$, on the retained set must have
$$
                    R(G)R(T_j)>X^{1.1115-\eta}\qquad\text{for both }j.          \tag{78}
$$
This follows from (23) and $69/16-3.199-4/2000=1.1115$. As an example, each start with one endpoint and G both free of large repeats now has stable height $p^{o(1)}$ off the deletion, even allowing all remaining D hits. This removes the former F-only obstruction on this population. It does not establish the required strict uniform selector exponent.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** Repeating the relaxation of §1.6 with these constraints gives the table below. For each valuation subset use lower bound 1.306 at five, otherwise the square lower cutoff, and the full upper cuts on the joint extractions. Every nonempty support shown by the enumeration is feasible in this closed relaxation. The checker enumerates vertices in exact rationals and verifies a feasible dual of the same value on each support.

| price | supports | maximum | maximizing support |
|---|---:|---:|---|
| $\log_X R(D)$ | 1 | 3.199 | 2 |
| $\ell_{>Z}/\log X$ | 15 | 11.17 | 3,4,5 |
| $\log_X R(P)$ for G or an endpoint | 15 | 12.1958 | 3,4,5 |

Thus the arithmetic implication includes $\ell/\log X\le11.17+\delta$ up to an $O(1/\log X)$ error on the retained set. The stronger content is the exact event description. The support optima only refer to the relaxation, and neither a worst-case integer nor density MEB has been proved.

#### A family satisfying every literal rational abc test

**PROVED-FULL [theorem | unchecked | class].** Return to [row 01](../../../statements_only/statements_only/AbcInequalityRationals.lean#L16-L47). Outside $O_\epsilon(X^{31/32+\epsilon})$ odd arguments, **both** primitive triples
$$
                  4+(r^8-4)=r^8,\qquad 4+r^8=r^8+4
$$
satisfy **every printed index simultaneously**, even with multiplier and radical exponent both equal to one, for X large enough. Indeed $r(r^8-4)(r^8+4)$ is separable with factor degrees at most four. By (63) and R8 (9) its repeat is below $X^{1/32}$ outside that error. The odd factors in either triple are coprime, so each radical is $\gg X^{9-1/32}$. For the two degree-eight prime-start triples of §1.9 the same result follows from $p|CF|/J_8$ by applying the estimates to C and F. The assertion for prime arguments has a power saving relative to their count as well. The coefficients and all exponents in this family statement are unconditional. The all-triple quantifier of row 01 and the uniform bound on the four-way c are distinct obligations.

#### Exact limiting distributions of high valuations

**PROVED-FULL [theorem | unchecked | class].** There is a further unconditional consequence. In (28) let the polynomials still have separable product. Assign each $P_i$ a fixed $k_i\ge2$ large enough for every irreducible factor of that polynomial by the full table or (64). Use
$$
       U_i(n)=\prod_l l^{(v_l(P_i(n))-k_i+1)_+}
$$
in both the sample and the corresponding local law. The full comparison now holds without E with a power rate on integers, including fixed progressions, and arbitrary log rates on primes. The power rate on primes still uses R. The exponent may be taken to be the minimum of $1/32$ and the savings on the relevant rows, up to $\epsilon$. In particular one obtains the full repeat law of (28) for degrees **through four**, including cubics, at $\Delta=1/32$ on integers. Here degree means the maximum irreducible factor degree.

To see this, the new large-prime contributions past Z have the required exceptional bound by (63), or by the degree-one and degree-two cases after (27). Distinct factors share only fixed primes. Below Z use R8 (9) for the whole product, whose ordinary repeat dominates $\prod U_i$. For the Haar law use the identical dominance and moment estimate of §1.9. In the divisor inversion a coordinate condition $d_i\mid U_i$ requires the modulus $d_i\operatorname{rad}(d_i)^{k_i-1}$ on that polynomial. At their lcm the number of classes is still $O_\epsilon(d^\epsilon)$ for $d=\prod d_i$ by the deepest equation at each prime. The new modulus is polynomial in d of fixed degree. Thus the ordinary count, the progression error under R and the log-truncated Siegel–Walfisz comparison all apply with the same summation bounds. For the intermediate arithmetic tail the necessary condition $d\operatorname{rad}d\mid \prod_iP_i(n)$ is unchanged. This proves the assertion in total variation.

### 1.22 Finite coverage, replay and adverse controls

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [tensor checks](scripts/capacity_r10.py) and [receipt](capacity_r10.json) cover all 66 cyclic block choices $1\le r<m\le12$, including the integral windows and rank and price comparisons for three precision parameters, four discrete Gaussian moment examples, 50 crossed-pair cuts and 21 quotient examples for $3\le n\le9$. These test (29a)–(35) on finite inputs.

The [sixth moment checks](scripts/motohashi_r10.py) and [receipt](motohashi_r10.json) use cyclotomic reduction of integer group-ring sums. Field sizes are $5,7,11,13,17,19,3^2,5^2,7^2,3^3,3^4,3^5$. The script enumerates 68,002 admissible ordered pairs in the original coordinates of (52) across the twelve fields. It uses 102 nontrivial local labels, exhaustive through field size 19 and selected thereafter. It checks (54), 1286 Jacobi and Gauss products in (55), the Hasse–Davenport sign, the parity contribution and 834 transforms with the norm pullback. Omitting conjugation at $-t$, removing $\xi(-1)$ in (55) and using raw logs instead of norm pullback change 3126, 674 and 82 comparisons respectively.

* For $q=11,23,31$ the direct ten-factor coset sum including the principal term for this check agrees with a separate evaluation by orthogonality on every coset and every z, in $20+44+180$ cases. Reversing z changes 112 values at index six, none at index two.
* The local tests enumerate all sublattices of indices $p^k$ at $p=3,5,7$, $0\le k\le2$, with $84+848+3636$ checks on the linked quotients. Cyclic Frobenius trace tests have lengths 1 through 10. The torus calculations exhaust both dual labels for two copies of each of the fields of sizes $25,49,27,81,243$. The signed pair and power comparisons include the Cayley map and the short-vector exponents.
* Rational error bounds give $.8316528784291842<\beta_{10}<.8316528784291843$. The power comparisons target (42), (45), (46), (59)–(62) and the slope argument of §1.12. No test here certifies a monodromy group, a global moment theorem or an asymptotic zero count.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [polar converse checks](scripts/flow_r10.py) and [receipt](flow_r10.json) concern (89)–(101). They cover all nonprincipal modes and unit conductor residues at eight primes through 23. Of 1274 cyclotomic comparisons in (90), 682 change when the minus in $\chi(-N)$ is dropped. Among 2796 two-root group-ring recurrences, inverting just the determinant changes 1976. There are 58 coprime level and prime pairs, 692 Fricke matrices, every coset of (100) at those pairs and denominator checks on nine successive powers for each. The sieve tests include 32 actual matrix factorizations and all nonempty residue subsets at the five odd primes through 13 against all nonidentity multipliers. Ten synthetic dyadic partitions with 15,749 leaves test the adjacent lengths and enlarged charges. With $e^{k/2}\in\{1,2,4,8,16,32,64\}$, $\sqrt H\in\{2,4,8,16\}$ and five rational centre matrices the relaxed events in (99) give 5412 primitive-row intervals up to sign, before union. In these finite cases H times their union probability is at most two. The calculation does not establish the continuous estimates, any instance of (79)–(80), or the spectral conclusion.

**Reproduction.** From the root of an archive checkout use the following integrity check, which requires no chart or GP. The two document seals are checked in this mode too.

~~~sh
lab=attacks/persistent/astra63_phase2_unified_lab
python3 -B -O -u "$lab/scripts/verify_r10.py" --offline --seals
~~~

For full verification use Python 3.12 with python-flint 0.9.0 and SymPy 1.14, PARI/GP with elldata, a C++17 compiler and GMP. Use a writable scratch directory for the outputs. In this invocation set SCRATCH and CHART to those directories. CHART is the R4/R6 chart root of [the streaming reader](scripts/stream_r10.py). The full rebuild uses its original ordered prime prefix and 112 consecutive class files. Supply the three earlier files in [the cache manifest](scripts/centre_r10.py#L8-L12) in the cache or its indicated predecessor directories, including the R9 g9 summary. The rebuilt two quintic files and all three inherited files are checked against fixed digests. Alternatively use all five authenticated cache files and omit the chart and bin rebuild options.

~~~sh
python3 -B -O -u "$lab/scripts/verify_r10.py" \
    --work "$SCRATCH/work" --cache "$SCRATCH/cache" \
    --chart-root "$CHART" --rebuild-bins --selftest --seals
~~~

The [worker transcript](replay_r10.txt) preserves the first full rebuild for ten receipts, including the 60,741,361-prime chart, contour, GP and integral enumeration. That run rejected 12,154 single-value changes and 793 structural controls. After adding the last two receipts the second run used the same work directory, the authenticated cache and `--resume` for the keyed contour blocks, GP result and complete integer slices. In the detached worker layout `--repo` names the archive checkout and `--old` the read-only predecessor lab copy. The second run matched all twelve receipts. A third resumed run also regenerated all of the power ranges, vertical tests and sharper prices. A fourth resumed run regenerated the new transport controls as well. A fifth run added the transfer and signed sieve. A sixth run added the rank and modular-curve checks. A seventh run added the all-conductor controls. An eighth run added the interval argument. A ninth run added the simultaneous phase and parity tests. A tenth run added the bounded-count probe. An eleventh run added the logarithmic averaging checks. A twelfth run added the balanced exponent and moving strip. A thirteenth run added the signed transport and first-prime controls. A fourteenth run added component interpolation and Toeplitz signs. Its totals for twenty-three receipts **include** the earlier receipt categories. The seal check is separate, after document assembly.

| Receipt | Rejected individual changes | Proof or computation tested |
|---|---:|---|
| [atg](atg_r10.json) | 100 | archive bytes, rank examples and group average |
| [capacity](capacity_r10.json) | 786 | integral blocks, cut and quotient examples |
| [motohashi](motohashi_r10.json) | 359 | local transforms, cyclic traces, torus labels and powers |
| [ray](ray_r10.json) | 128 | Euler phases, signed correlations, jets and small rays |
| [divisors](divisors_r10.json) | 1162 | fields, column ranks and rational margins |
| [repeat](repeat_r10.json) | 1528 | feasible supports and dual prices |
| [centre](centre_r10.json) | 706 | oriented inputs and coefficient intervals |
| [sector](sector_r10.json) | 2661 | GP sign packet, basis and trace |
| [frame](frame_r10.json) | 612 | spectra, Smith data and exposing functional |
| [erasures](erasures_r10.json) | 134 | exact feasible and dual erasure bases |
| [angles](angles_r10.json) | 1438 | interval projectors, minima and original lifts |
| [box](box_r10.json) | 3685 | integral kernel and enumeration |
| [powers](powers_r10.json) | 844 | rational boxes, vertical projections and revised support prices |
| [flow](flow_r10.json) and [transfer](transfer_r10.json), plus [rank](rank_r10.json), [population](population_r10.json), [band](band_r10.json), [phase](phase_r10.json), [probe](probe_r10.json), [shell](shell_r10.json), [strip](strip_r10.json) and [transport](transport_r10.json) | 1163 + 1089 + 869 + 723 + 863 + 589 + 459 + 649 + 220 + 223 | twist and diamond phases, rational group action, partitions, cusp intervals, §1.36, period minors of §1.43, composite conductors in §1.52, opposite cusp frames in §1.59, local phase projections in §1.64, tilted Euler identities in §1.69, heights in §1.75, strip checks in §1.82 and signed prices and matrices in §§1.88–1.90 |
| **Total** | **20990** | **zero survivors** |

The [verifier](scripts/verify_r10.py#L409-L655) changes every scalar leaf once and compares to a fixed regenerated value. These are equality checks, with no per-case digest test. Separately **7851 of 7851** structural and mathematical changes were rejected by invariant checks. They include damaged cyclic windows, wrong Mellin phases and powers, damaged order and class identities, reversed or falsely positive enclosures, omitted valuation supports, infeasible prices, both directions of power-threshold rounding, damaged vertical ranks, wrong principal-mode lifts, invalid odd cycles, excessive stopping weights, false homology ranks and cusp dimensions, incorrect translation moduli, repeated divisor labels, imprimitive census errors, altered spacing and derivative bounds, wrong cusp widths, changed local phase and determinant counts, tilted moments, parity counts, height ranges, strip widths, disk powers, assignment capacities, residue counts and Toeplitz signs, lost prime multiplicities, wrong Hecke reductions, spurious prime factorizations, changed cusp prices, nonexposing weights, unsound erasures, a false lattice basis and zero pullbacks. They test the listed predicates. The search bases in the erasure, quotient and box receipts are witnesses supplied to the checker. Those tests verify witnesses or exhaust the specified finite region, without reproducing the heuristic that first found the bases.

### 1.23 A finite family forcing nearly linear pole populations

**PROVED-FULL [theorem | unchecked | class].** The following is a separate converse argument for the literal [Euler and analytic clauses](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51). The input is a nontrivial irreducible finite-image two-dimensional complex representation of the absolute Galois group of $\mathbb Q$, with **scalar** complex conjugation. Absorb any fixed Dirichlet twist into this input. Use all the actual inertia factors and let N be the resulting conductor. Write $J_\lambda,X_\lambda$ as in (43), for the **raw** Artin function of each twist being tested. Count a pole location once. In this argument the height signs are pooled. All implied constants can depend on the fixed representations. No estimate uniform as the modulus of a twist grows will be needed.

Take a finite set of primes as follows. In $\Gamma=\Gamma_0(N)$ modulo sign take any finite generating set. For each generator with first column $(a,c)^t$, $c\ne0$, take **one** odd prime
$$
                      p\equiv a\bmod |c|,\qquad p\nmid N.
$$
Use integer lifts of the generators and positive primes. Such a list is effective by coset enumeration, Schreier generators and searching the reduced progressions. Let $\mathcal W$ consist of the input and its twists by all nonprincipal characters at the selected primes. The list depends only on N and these choices. A simultaneous saving on this list forces cuspidal automorphy. We give two versions.

* **ZFC.** Suppose for each member there exists $\epsilon>0$ such that
$$
              \sum_{X_\lambda\ge 4}
              \frac{(\log X_\lambda)^{3+\epsilon}}{X_\lambda}
                   J_\lambda^2 <\infty .                                  \tag{79}
$$
* **With location.** Assume top-field ERH for the finite composita through which the representations being tested factor. Write $U(T)$ for the number of unit intervals with integer endpoints in $T\le |t|<2T$ containing at least one pole ordinate, using half-open intervals on each end. For a sufficiently large finite $A>0$ depending on the fixed Brauer data it suffices that, on each member and all large dyadic T,
$$
                                U(T)\ll T(\log T)^{-A}.                      \tag{80}
$$
In particular **any** fixed power saving suffices. This version charges neither Laurent coefficients nor zero separation. One can use the same A for all fixed Dirichlet twists of the input, with the implicit constants and starting heights allowed to depend on the twists. For $2.A_5$ one A works across all the rational realizations of the two doublets and their Dirichlet twists.

The conclusion in either case is a cuspidal representation with the prescribed unramified factors at $p\nmid N$, with central character the determinant. In particular **every Dirichlet twist** has an entire Artin function. The alternatives are interchangeable member by member where applicable. Location is used only for (80). We prove (79) and (80) suffice by constructing a nonzero $L^2$ Hecke eigenfunction on the **full frame bundle**, starting with no automorphic transformation law.

**Contrapositive [implication | unchecked | class].** If even one twist has a pole, at *any* real part including the critical line, some single member of every such finite list has (79) divergent for **every** $\epsilon>0$. On that member, writing $M(T)=\sum_{T\le|\Im\lambda|<2T}J_\lambda^2$, for each $\nu>0$,
$$
 \limsup_{T\to\infty}\frac{(\log T)^{4+\nu}}T M(T)=\infty,\qquad
 \limsup_{X_\lambda\to\infty}(\log X_\lambda)^{5/2+\nu} J_\lambda=\infty .
                                                                            \tag{81}
$$
Indeed a finite first limsup gives (79) with $\epsilon<\nu$, and a finite second one does so with $\epsilon<2\nu$ by $O(T\log T)$ poles in a dyadic block. One height sign already carries the divergence for all positive $\epsilon$, since summability is nested. With location, some member, possibly a different one, satisfies $\limsup U(T)(\log T)^A/T=\infty$. Nonexistence of a matching cuspidal representation suffices in place of the initial pole. Conversely if the base member passes the saving under consideration but there is no such representation, then in **one fixed generator progression**, every sufficiently large prime has at least one nonprincipal twist failing that saving. Otherwise one can make all the choices simultaneously. For this last assertion with (80) impose the location premise for the twists used and use a common A.

This is a finite-list theorem. Compare the [finite-pole criterion on a single input](../../wave-20/astra63_w20_spar4_41959_ideal_majorant_booker_and_eisenstein.md#L142-L199) and [Booker's theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf). The list permits a quantitative weakening of finiteness. The conclusion (43) concerns each original input and each end separately, so (81) does not subsume it. Neither (79) nor (80) has been established for the open cases.

### 1.24 A polar expansion with a summable quadratic error

For any one of the functions, reusing N locally for its own conductor, write $a_n$ for its raw coefficients, $e=0,1$ for the common gamma shift, $\Delta$ for the determinant Dirichlet character and W for the root number. The determinant is even and its conductor divides N by the conductor formula on ramification groups. Put $\varepsilon=(-1)^eW$, $w_N z=-1/(Nz)$ and $\mathrm e(x)=\exp(2\pi i x)$. A superscript $\vee$ uses the contragredient with conjugate coefficients. Use
$$
 \begin{aligned}
 F(x+iy)&=\frac{\sqrt y}{2}\sum_{n\ge1}a_n K_0(2\pi n y)
             \big(\mathrm e(nx)+(-1)^e\mathrm e(-nx)\big),\\
 D(z)&=F(z)-\varepsilon F^\vee(w_Nz),\\
 d_L(D)&=e^{-L}\int_{B(i,L)} |D|^2\,d\mu_{\mathbb H},\qquad
 d\mu_{\mathbb H}=dx\,dy/y^2 .
 \end{aligned}                                                               \tag{82}
$$
B denotes a hyperbolic ball. The property needed of an error D is
$$
                 \sum_{L=1}^{\infty} L^{2+\epsilon}d_L(D)<\infty
                 \quad\text{for some }\epsilon>0.                           \tag{83}
$$
It is stable under finite linear combinations and composition with each **fixed** hyperbolic isometry, by ball inclusion and taking a common smaller exponent. We write $\simeq$ for equality modulo such errors. Each function in (82) is an eigenfunction of the positive hyperbolic Laplacian of eigenvalue $1/4$ by the Bessel equation. We need no automorphy to assert that.

For $z=r e^{i\theta}$ write $R=\log r$, $u=\min(\theta,\pi-\theta)$, $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and
$$
 \Lambda(s)=N^{s/2}\Gamma_{\mathbb R}(s+e)^2 L(s).
$$
Let $\phi_s$ be the angular solution
$$
 \phi''+\left((1/2-s)^2+\frac1{4\sin^2\theta}\right)\phi=0,\qquad
                (\phi,-\phi')(\pi/2)=(1-e,e).
$$
It is entire in s, $\phi_{1-s}=\phi_s$ and $\phi_s(\pi-\theta)=(-1)^e\phi_s(\theta)$. With $c_0=1/4$, $c_1=i\pi/2$,
$$
 F(z)=\frac{c_e N^{-1/4}}{2\pi i}
       \int_{(7/4)}\Lambda(s)(\sqrt N r)^{1/2-s}\phi_s(\theta)\,ds .          \tag{84}
$$
Indeed the active Cauchy datum on the imaginary axis is F for $e=0$ and $y\partial_x F$ for $e=1$. The odd wave uses $i\sin$. The transform of $K_0$ is $2^{s-2}\Gamma(s/2)^2$ with measure $x^s dx/x$. This gives both constants. The integral satisfies the same equation and matches both Cauchy data, giving (84) by analytic uniqueness. The bounds just below justify differentiation on compact sets. This is the extension of the [axis calculation](../../wave-20/astra63_w20_spar4_41959_ideal_majorant_booker_and_eisenstein.md#L146-L167) to a grouped, potentially infinite polar sum.

For $\sigma=\Re s$ in a fixed bounded range and $T\asymp|\Im s|$ large, the kernel of (84) with $L(s)$ and $r^{1/2-s}$ removed satisfies
$$
  \ll \sqrt u\, T^{\sigma-1/2}
           (1+\log_+(1/(uT)))\exp(-c uT),\qquad
  \log_+(v)=\max(0,\log v).                                                  \tag{85}
$$
To check this, first take $u\ge1/T$. Solve from the middle by variation of constants for the constant coefficient part. The free solution and its derivative divided by T cost $O(T^{-e}\exp(|\Im s|(\pi/2-u)))$. In the integral equation after this weight is removed the perturbation is bounded by $C/(T\sin^2 u)$, of bounded integral. Gronwall gives the same bound. For $x=Tu\le1$ divide the solution by $\sqrt x$ and use $v=\log x$. Its equation becomes $g''(v)=O(e^{2v})g(v)$, since $1/\sin^2 u-1/u^2=O(1)$ there. Integrate twice backwards from zero, dividing the resulting inequality by $1+|v|$ and using the integrable majorant $C(1+|v|)e^{2v}$. This gains $\sqrt x(1+|\log x|)$ relative to the initial bound at $u=1/T$ with the exponential taken at zero. Stirling gives (85), also on the first range by absorbing a polynomial factor into the exponential. For s in a compact set clear any gamma poles or stay away from them and use the same regular singular estimate with $T=1$.

By the completed meromorphic functional equation the integral on $-3/4$ is exactly $\varepsilon F^\vee(w_Nz)$. Thus D is the sum of the interior residues with the normalization $c_eN^{-1/4}$ in (84). For the initial contour shifts one can take unbounded positive and negative heights avoiding the Hecke ordinates by $c/\log T$ with c small. Each fixed primitive Brauer factor has $O(\log T)$ zeros per unit interval from its completed logarithmic derivative at $2+it$. Factoring the nearby zeros, or integrating the Hadamard logarithmic derivative horizontally from 2, bounds both the factor and its reciprocal there by $\exp(O(\log^2 T))$. In the latter argument zeros farther than a fixed large constant contribute $O(\log T)$ to the derivative difference by the unit bound and inverse-square summation. Equation (85) suffices on compact angular subintervals. The exterior and endpoints have no poles of the completion by the argument in §1.0.

#### The radial estimate for both versions

We record how to price packets of residues before applying (79) or (80). Put $T=2^j$ for $j\ge1$. Partition by unit intervals I of ordinates, retaining the height sign. A packet in such an interval will be represented by an integral over $s=\sigma+it$ in a fixed enlargement of I, $|t|\asymp T$. We use either a small circle applied to the kernel times a Laurent principal part, or a rectangle enclosing an entire group of poles. Suppose $|1/2-\sigma|\le1/2-\xi_j$ on these curves. For each I let $b_I$ bound the total variation of these integrals with $r^{1/2-s}$ removed, **after** factoring out
$$
                \sqrt u(1+\log_+(1/(uT)))\exp(-c uT).
$$
Write $B_j=\sum_{I} b_I^2$ in this block. Harmless shifts by a bounded number of unit intervals and a bounded number of separate families are allowed. Include bounded heights by one more fixed block with positive $\xi$.

On each window $v\le|R|\le v+1$, $v\ge0$ integral, insert a smooth nonnegative majorant supported within distance two of the window, with uniformly bounded derivatives. When squaring, **integrate R first**. The integral of a product of the radial factors with this majorant is at most
$$
 C\exp((1/2-\xi_j)v+(1/2-\xi_{j'})v)
                     (1+|t-t'|)^{-2}.
$$
This follows by two integrations by parts, with the bounded real exponents in the amplitude. Summing over unit intervals in **all** blocks at once uses the summable convolution on $\ell^2(\mathbb Z)$. Hence the squared integral in R costs at most a constant times the sum over j of $B_j$ times the squared angular factor and $\exp((1-2\xi_j)v)$. The estimate holds for finite sums, hence for locally convergent packet limits by Fatou.

Here $d\mu_{\mathbb H}=dR\,d\theta/\sin^2\theta$ and $\cosh d(i,z)=\cosh R/\sin\theta$. The ball forces $u\gg e^{v-L}$. Squaring (85) leaves the angular integration $du/u$ times the log and exponential weights. With $a=L-v-\log T$, multiplication by $e^{v-L}$ gives an upper bound
$$
 \frac{C}{T}e^{-a}\int_{c_1'e^{-a}}^\infty
        (1+\log_+(1/x))^2 e^{-c_2'x}\,\frac{dx}x
 \ll T^{-1}\exp(-c_3'|a|).
$$
Thus
$$
 d_L(D)\ll
 \sum_{j,v\ge0} 2^{-j}B_j\,
                \exp(-2\xi_j v-c|L-v-j\log 2|).                              \tag{86}
$$

#### Individual poles with no location hypothesis

For (79) use Cauchy's formula on the analytic **kernel**, pairing with the principal part of $L$ at each pole $\lambda=\beta+it$. Other poles can lie inside this circle. Radius $1/\max(4,\log X_\lambda)$ gives exactly the weight in $J_\lambda$. For distances from either edge of the critical strip below $2/\log T$ use instead $c_0'/\log T$ for a sufficiently small fixed constant. The classical fixed-field Hecke zero-free region gives distance $\ge 2c_0'/\log T$ at these heights, including the reflected edge. Here pole orders are bounded independently of T. Indeed each such zero near one contributes $\gg\log T$ to the positive sum in the real completed logarithmic derivative at $1+1/\log T+it$, whose total is $O(\log T)$ by the Euler estimate and Stirling. Reflect for the other edge. Thus the radius change costs a bounded factor. Low poles use individual circles strictly inside the strip.

The contribution to $b_I$ from this pairing is $O(T^{\beta-1/2}J_\lambda)$. For $\beta\ge1/2$ one has
$$
            J_\lambda\ll T^{1-2\beta} J_{1-\bar\lambda}.
$$
In fact the same-function reflection multiplier is holomorphic and bounded by $O(T^{1-2\beta})$ on the circle of twice the original radius by Stirling. Taylor convolution costs $\sum_{l\ge0}2^{-l}$ in the weighted norm, as in the [moving-angle proof](../../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L169-L183). No distance to another pole enters. On $1/4\le\beta\le3/4$ take a fixed $\xi>0$ for high T. The local count and Cauchy–Schwarz give $B_j\ll(1+j)M(T)$. On the complementary edges take $\xi_j\gg1/(1+j)$ and gain a factor $T^{-1/2}$ in this **squared** bound by reflection and the distance of $\beta$ from $1/2$. These bounds imply absolute convergence on compact sets and identify the grouped sum with the original shifts. Summing (86) against $L^{2+\epsilon}$ costs $O((1+j)^{2+\epsilon})$ on the middle and $O((1+j)^{3+\epsilon})$ on the edges. The extra power is absorbed by $T^{-1/2}$. This proves (83) from (79).

### 1.25 Charging only occupied intervals under top-field ERH

**PROVED-FULL [implication | unchecked | class].** For (80) we prove (83) without bounding the Laurent coefficients at single poles. We include the adaptive choice of packet widths because a fixed small strip would only give a power threshold. Throughout, a primitive Hecke factor f means a finite-order line over a fixed number field in a Brauer decomposition. It may be the trivial line. Top-field ERH confines all of its nontrivial zeros to the line by the cyclic restriction argument of §1.0, applied also to the character induced from that line. In making this assumption use a Galois compositum containing the fields and characters in the decomposition. In the case of a Dirichlet twist one can tensor a fixed Brauer identity with its line, by the projection formula for induction. Thus the numbers, degrees and powers of factors stay bounded. The conductor-dependent constants below can be absorbed by taking T sufficiently large for each fixed twist.

#### Good centres

For $T\le |t|<2T$ dyadic and h a dyadic length at most $1/256$ take the centres of the dyadic intervals of length h. Put
$$
        V=h\log T,\qquad V\ge K\log\log T,\qquad
        x=\exp(1/h),\qquad s_0=1/2+4h+it .
$$
K will be a sufficiently large constant. For $-f'/f=\sum\Lambda_f(n)n^{-s}$ one has $|\Lambda_f(p^l)|\le d\log p$ where d is the degree. Use the weight $w(n)=1$ through x, then $\log(x^2/n)/\log x$ through $x^2$, then zero. A centre is good if for **every** factor the prime parts of both
$$
           hP(s_0)=h\sum_n \Lambda_f(n) w(n)n^{-s_0},\qquad
           Q(s_0)=\sum_{n\ge2}\frac{\Lambda_f(n)}{\log n}w(n)n^{-s_0}
$$
have modulus $\le V$. The sums at powers of order at least two are $O_d(1)$ and $O_d(1+\log(1/h))$, respectively, by the usual prime harmonic bounds and $h\log x=1$.

For any prescribed $M>0$, choosing $K=K(M)$ sufficiently large gives, at **each** such scale, at most
$$
                                 T\exp(-M V)                                 \tag{87}
$$
bad centres. Indeed take $k=\lfloor V/8\rfloor$. Each prime polynomial raised to k has length $x^{2k}\le T^{1/4}$, with sum of squared coefficients at most $k!(C_d\log\log T)^k$ by unique factorization and the multinomial formula. For the derivative polynomial in t of this kth power multiply this bound by $\log^2 T$. The ordinary Dirichlet polynomial mean-square bound gives the continuous bounds with an additional factor $O(T)$ on a slightly enlarged slab. It also follows by integrating each cross term and summing the reciprocal index differences at this length. On disjoint intervals of length $1/\log T$ about the centres, the one-dimensional Sobolev inequality bounds the sum of the sampled squares by
$$
                         C T\log T\, k!(C_d\log\log T)^k .
$$
Divide by $V^{2k}$. Here $k\ge V/16$ eventually and the ratio inside the kth power is at most $C_d/K$. Increasing K absorbs the prefactor and the finite union. In particular there are no bad centres at all above any specified positive fixed length for sufficiently large M.

At a good centre,
$$
       |\log |f(s_0)||+h |f'/f(s_0)|+h\,\mathcal P(4h)\ll_d V,\qquad
       \mathcal P(b)=\sum_\gamma\frac b{b^2+(t-\gamma)^2}.                   \tag{88}
$$
Here the ordinates are those of f with multiplicities. We give details for the reciprocal estimate. For $s=1/2+b+it$, $4h\le b\le2$, the smoothed logarithmic derivative formula gives
$$
 |f'/f(s)+P(s)|\le 2 e^{-b/h}h\,\mathcal P(b)/b+O_f(T^{-1}).
$$
To see this integrate $-f'/f(s+z)$ against $(x^{2z}-x^z)/(z^2\log x)$ starting to the right of all poles. Its residue at zero gives $-f'/f(s)$. Crossing the line zeros gives the displayed absolute majorant by the location premise. The possible pole at one costs $O(x/T^2)$, and the nonpositive trivial terms $O_f(T^{-2})$ by geometric decay. One may first close at zero-avoiding heights as for (84), with logarithmic derivatives $O_f(\log^2(2+|\Im(s+z)|))$ on bounded strips from Hadamard, then on negative half-integral lines by the functional equation. At $b=4h$, Hadamard and Stirling give
$$
            \mathcal P(b)=\Re f'/f(s)+(d/2)\log T+O_f(1).
$$
The coefficient on $\mathcal P(4h)$ in the error is at most $e^{-4}/2$. Absorption bounds $\mathcal P(4h)$ and $|f'/f(s_0)|$ by $O_d(\log T)$. Integrate horizontally to $b=2$ using that $\mathcal P(b)/b$ decreases, so the integrated error is $O_d(h\log T)$. The integral of P is the difference of Q values, the far endpoint being absolutely bounded as is $\log|f|$ there. This proves (88). The constants in (88) for large T do **not** grow with K or M.

For $|s-s_0|\le6h$, take the real part of the logarithm of the Hadamard product, subtracting its constant and linear Taylor terms at $s_0$. For zeros with $|\rho-s_0|>12h$ the remaining total costs
$$
                O\left(h^2\sum_\rho |s_0-\rho|^{-2}\right)=O_d(V).
$$
The smooth gamma, exponential and endpoint terms after linear subtraction cost $O_f(1)$ by Stirling. The number of nearer zeros is $O_d(V)$ by (88), and their distances to the centre are at least $4h$. Retaining their logarithms gives
$$
        |\log |f(s)||\ \le C_d V+
                 \sum_{|\rho-s_0|\le12h}\log_+(h/|s-\rho|).                 \tag{89}
$$
In particular the vertical sides at $1/2\pm h$ in this disk are controlled. Horizontal edges can be selected by averaging over an interval of length comparable to h. The integral of each last term, even maximized over the real direction, is at most $2h$ in the height variable.

#### A partition with shared edges

Here is a construction to prevent a large concentration at one scale from imposing its cost on every pole in the slab. Work at all sufficiently large positive heights and separately at the negative end, using $u=|t|$ temporarily. For all dyadic h as above mark every bad centre where $V\ge K\log\log T$. Define the function
$$
        r(u)=\max\left\{8K\frac{\log\log u}{\log u},
          \ \sup_{(t',h')\ {\rm marked}}\big(20h'-|u-|t'||\big)_+\right\}.
$$
Use just the centres on the end in question. It is 1-Lipschitz at large heights. Choose M large enough that by (87) the marked lengths are eventually below $1/(100\cdot256)$. Split each unit interval dyadically until its length h is at most the infimum of r on it. On the resulting leaves
$$
                        h\le r(u)\le4h.
$$
Indeed the parent failed the stopping test and has length $2h$. Thus every centre is tested, falls in the specified length range and is good, since at a marked centre $r\ge20h$. Neighboring lengths are within a factor four, including across dyadic slab boundaries.

Displace each common endpoint by at most $1/16$ of the lesser neighboring length. Choose the displacement by averaging (89) over this interval for both neighbors and all factors. The contribution of each local zero to the average is bounded by an absolute constant since the lengths are comparable. Also exclude heights within $c_f\min(h,h')/\log T$ of any nearby Hecke ordinate, with small enough common constant, losing less than half the available measure by the unit count. This gives the control $|\log |f||\le C V$ on all four sides of every rectangle with the displaced endpoints and vertical sides $1/2\pm h$. All sides lie within the disk of (89). The extra exclusion permits closing the original long contours at these heights, since the distance is $\gg(\log T)^{-2}$ and the same coarse horizontal growth bound used in (84) suffices. Only the partition of **ordinates** is needed. Adjacent rectangles may have different widths. All the relevant poles lie on the central line. Bounded remaining heights can be treated by finitely many individual circles.

Apply (84) to each occupied rectangle by taking its boundary integral, leaving empty rectangles out. Its contribution to $b_I$ is at most $C h\exp(C V)$ by (85), including the factor $T^h$ and all Brauer powers. Assign by the original centre. The sum of h within a unit interval is at most one. Thus by Cauchy–Schwarz
$$
                      B_j\ll\sum_{\rm occupied} h\exp(C_1 V).
$$
Constants $C_1$ here can be fixed before M and K, since the neighboring length ratio is absolute. Leaves of length $\le16K\log\log u/\log u$ contribute at most $(\log T)^{C_2}$ times the number of occupied unit intervals in the slab enlarged by two units on each side. Here $C_2$ may depend on K. For every larger leaf, at its centre there is a marked length $h'\ge h/20$ within $20h'$. The total lengths of disjoint leaves charged to a given mark are $O(h')$. Moreover $V\le 40h'\log T'$ for its possibly adjacent slab $T'$. Hence by (87) their total contribution is
$$
 \ll\sum_{T'\in\{T/2,T,2T\}}\sum_{h'} h' T'
                   \exp(-(M-40C_1)h'\log T')
 \ll T(\log T)^{-10}.
$$
Take M sufficiently large first, then K. Changing the small-leaf cutoff by a bounded factor at an endpoint leaves the same estimates. This proves the required bound with any $A>C_2+10$ in (80), since one can include the two adjacent slabs when counting occupied intervals. We have fixed positive $\xi$ throughout these packets. The growth also gives absolute convergence of the packet integrals on compact angular subintervals. Equation (86) proves (83), for example with $\epsilon=1$.

The exponent in (80) is an existence bound. Dependence on the number, degrees and integer exponents of the Brauer factors suffices, by the large-height convention after (88). One may choose their lists on the fixed binary group, pull back and twist each inducing line. This verifies the indicated uniformity in the **exponent**. The estimates do not grant a common starting height over all conductors.

### 1.26 From the finite Weil list to all congruence relations modulo (83)

Return to the input with conductor N. The input and each tested prime twist have the Fricke relation of (82) modulo (83). The dual base relation also follows by applying $w_N$ and multiplying by $\varepsilon^{-1}$. For an odd prime $p\nmid N$ from the list and nonprincipal $\chi\bmod p$ write $\tau(\chi)=\sum_a\chi(a)\mathrm e(a/p)$. Then
$$
 F_\chi(z)=\frac1{\tau(\bar\chi)}
               \sum_{a\ne0\bmod p}\bar\chi(a)F(z+a/p),\qquad
 \frac{\varepsilon_\chi}{\varepsilon}
       =\Delta(p)\chi(N)\frac{\tau(\chi)^2}{p}.                             \tag{90}
$$
The first identity uses both signs of n and the shift $(-1)^{e_\chi}=(-1)^e\chi(-1)$. For the second, the conductor becomes $Np^2$. In the arithmetic Frobenius convention for the Euler coefficients the standard local epsilon-factor rules give the unramified-twist multiplier $\chi(l)^{v_l(N)}$ at $l\mid N$ for the standard global additive character. At p decompose the unramified two-space into its two unramified lines. The two conductor-one Gauss factors give $\tau(\chi)^2/p$ times the product of the two Frobenius eigenvalues $\Delta(p)$, by the unramified-line twist rule. At infinity changing the common parity on two real lines costs $\chi(-1)$ in the root number. Equivalently the one-dimensional Dirichlet root number is $\tau(\chi)/(i^{e(\chi)}\sqrt p)$. The extra parity in $\varepsilon$ removes that sign. These rules are the ordinary local functional equation, direct sum and unramified twist for Artin epsilon factors. There is no epsilon-factor formula for a ramified-on-ramified twist being used here.

For $a\ne0\bmod p$ choose b with $Nab=-1\bmod p$. We claim
$$
             F(z+a/p)\simeq
                     \varepsilon\Delta(p)F^\vee(w_{Np^2}z+b/p).             \tag{91}
$$
Indeed multiplying by $\bar\chi(a)$ and summing gives (90) and the twisted Fricke relation, since
$$
       \tau(\bar\chi)\varepsilon_\chi
             =\varepsilon\Delta(p)\chi(-N)\tau(\chi),\qquad
       \bar\chi(a)=\chi(-N)\chi(b).
$$
For the principal component use the exact coefficient identity
$$
               \sum_{a\bmod p}F(z+a/p)
                  =\sqrt p\,a_p F(pz)-\Delta(p)F(p^2z).
$$
It follows by selecting multiples of p and using the unramified recurrence. Subtract $F(z)$, and do the same for the dual at $w_{Np^2}z$. The three scales match in reverse order by base Fricke, using $a_p=\Delta(p)\bar a_p$ and $|\Delta(p)|=1$. Fourier inversion on the units proves (91).

Apply base Fricke again and put $w=z+a/p$. Since
$$
        w_N\big(w_{Np^2} z+b/p\big)
            =\frac{p^2 z}{1-Nbpz}
            =\begin{pmatrix}p&-a\\-Nb&(1+Nab)/p\end{pmatrix}w,
$$
we have
$$
           F(\gamma w)\simeq\omega(\gamma)F(w),\qquad
           \omega(\gamma)=\Delta(d_\gamma),                                \tag{92}
$$
for these matrices, where $d_\gamma$ is the bottom-right entry. The character is well defined modulo sign. For a selected generator with lower-left entry c, left-multiply by an integral translation to make its upper-left entry the chosen p. The resulting matrix is of the displayed form by its determinant. Integral translation is exact and a generator with $c=0$ is already a translation modulo sign. Since each fixed composition preserves (83), (92) holds for every $\gamma\in\Gamma$. So far (92) is a statement about errors at infinity, with potentially different constants for different matrices.

### 1.27 Recovering an actual automorphic form by backward geodesic motion

**PROVED-FULL [implication | unchecked | class].** Here we use (92), the unramified Hecke recurrences and the mean square of the **original** coefficients. The construction also explains why the analytic errors were measured on balls. A small mean square of a discrepancy on the imaginary axis alone does not supply (92).

Use $G=\mathrm{PSL}_2(\mathbb R)$, $n(x)z=z+x$, $a_t z=e^t z$ and the compact rotation group $K_i$ fixing i. Haar probability on $\Gamma\backslash G$ is denoted by $\mu$. Use the measurable section S consisting of finitely many
$$
        h=\sigma_b n(x)a_{\log Y}k,\qquad x+iY\in\mathcal F,\quad k\in K_i,
$$
where $\mathcal F$ is the usual modular fundamental domain and the $\sigma_b$ are representatives of $\Gamma\backslash\mathrm{PSL}_2(\mathbb Z)$, including the identity. Ignore the null boundaries. The measure in each chart is a fixed multiple of $dx\,dY\,dk/Y^2$. The height $Y(h)$ is the maximum of the imaginary part over full modular translates of $hi$, hence defined on the quotient.

For integral $t\ge1$, write $h_t=\gamma_t g a_{-t}\in S$ and define
$$
                f_t(g)=\omega(\gamma_t)^{-1}F(\gamma_t g i)
                      =\omega(\gamma_t)^{-1}F(h_t a_t i).                   \tag{93}
$$
Changing g to $\gamma g$ multiplies this by $\omega(\gamma)$. Absolute values, moduli of differences and inner products at the same g therefore make sense on the quotient. We first establish almost-everywhere convergence and then guard against loss of all the mass.

#### Two local estimates

For any eigenfunction D used here and any $u\in G$, the normalized average satisfies
$$
              \int_{K_i}|D(u k a_t i)|^2\,dk
                 \ll e^{-t}\int_{B(ui,t+1)}|D|^2\,d\mu_{\mathbb H}.           \tag{94}
$$
The local elliptic mean-square estimate at each point costs the integral on its unit ball, with uniform constant by isometry. A given point belongs to those balls for a fraction $O(e^{-t})$ of the directions, by the hyperbolic cosine law at distance t. This proves (94).

We also have
$$
 \sum_{n\le X}|a_n|^2\sim c X\quad(c>0),\qquad
 \int_0^1 |F(x+iy)|^2\,dx\ll1,\qquad
 \liminf_{y\downarrow0}\int_0^1|F(x+iy)|^2\,dx>0.                           \tag{95}
$$
For the first assertion divide the Dirichlet series of $|a_n|^2$ by the Artin function of the tensor product of the input with its dual. The good first coefficients agree, with uniformly bounded prime-power terms of polynomial growth in the exponent. The remaining Euler product is holomorphic near $\Re s\ge1$ and nonzero at 1, including the finite exceptional factors by positivity there. Brauer and Schur give just a simple pole at 1 on the closed right half-plane. The residue is positive by positivity and nonvanishing. Apply Wiener–Ikehara. For the other two assertions Parseval gives $(y/2)\sum_n |a_n|^2 K_0(2\pi n y)^2$. Use (95) on $1\le ny\le2$ for the lower bound and dyadic summation with the logarithmic singularity and exponential decay of $K_0$ for the upper bound. In particular
$$
                       \int_{B(i,L)}|F|^2\,d\mu_{\mathbb H}\ll e^L.
$$
Indeed $e^{-L}\le y\le e^L$ and the x-width is $O(\sqrt{ye^L})$, so integrate $O(1+\sqrt{ye^L})dy/y^2$. Equations (94)–(95) give a uniform upper bound on the squared norm of $F(h a_t i)$ integrated over **any fixed compact** subset of G. On the compact chart portion $\mathcal K$ given by $\sigma_b=1$, $2\le Y\le3$, one full x period and k in a fixed positive-measure closed arc avoiding the direction to infinity, the integral also has a uniform positive lower bound for large t. Indeed the height is then $\asymp e^{-t}$ and the real part is x plus a shift independent of x.

#### Transition estimates with excursions included

Write $h_{t+1}=\gamma' h_t a_{-1}$ and $E_t=f_{t+1}-f_t$. Up to a unit factor this is the discrepancy of $\gamma'$ in (92) evaluated at $h_t a_t i$. We claim that for some nonnegative sequence $d_l$ with $\sum_l l^{2+\epsilon}d_l<\infty$, after reducing $\epsilon>0$ if necessary,
$$
         \left\|E_t\,{\bf1}_{e^m\le Y(h_t)<e^{m+1}}\right\|_2
                     \ll e^m\sqrt{d_{t+m+C}},                               \tag{96}
$$
where the first shell $m=0$ includes all smaller heights, and C is a fixed positive integer. Right invariance permits integration in $h_t\in S$. In any bounded range of Y, $\gamma'$ has finitely many possibilities by proper discontinuity. Use (94) for the fixed discrepancies. Enlarge radius by a fixed constant for the possible centres.

For large Y the step by $a_{-1}$ leaves imaginary part comparable to Y and changes the real part by $O(Y)$ before applying $\sigma_b$. Full modular reduction then uses just a translation $n(q)$ with integer $|q|\ll Y$. Hence $\gamma'=\sigma_j n(q)\sigma_b^{-1}$. For clarity on the constants in (92), choose a positive integer w with $\sigma_j n(w)\sigma_j^{-1}\in\Gamma$ for all j, for example N. Write $q=q_0+lw$ with $0\le q_0<w$. The residual $\sigma_j n(q_0)\sigma_b^{-1}$ belongs to a fixed finite subset of $\Gamma$ whenever that transition occurs. Telescope its discrepancy followed by $|l|$ copies of the indicated parabolic or its inverse. All multipliers are unitary. Cauchy–Schwarz costs $O(Y)$ in the **squared** bound. Dominate the sum of squares by all the possible prefixes, of which there are $O(Y)$ total, since the residual and the sign range over fixed finite sets and each prefix length is used just once in a given word. There is no further sum over final q.

Each prefix centre is either $\sigma_b(x+iY)$ or $\sigma_j(x+q_0+l'w+iY)$ with $|l'|\ll Y$, at distance $\le\log Y+O(1)$ from i. By (94) the directional integral for each fixed prefix and discrepancy costs at most $O(e^m d_{t+m+C})$, taking $d_l$ to be the sum of (82) for all the fixed discrepancies needed. The measure of the shell in $dx\,dY/Y^2$ is $O(e^{-m})$. Multiplying these costs proves (96) and (83) gives the summability asserted there.

Choose $H_t=(t+2)^{1+\alpha}$ with $0<\alpha<\epsilon$. The events $Y(h_t)>H_t$ have summable measures. For the other transitions, (96) and the shell measure give summable $L^1$ norms, since
$$
 \sum_t \sum_{0\le m\le\log H_t}
           e^{m/2}\sqrt{d_{t+m+C}}
      \ll \sum_l l^{(1+\alpha)/2}\sqrt{d_l}<\infty.                          \tag{97}
$$
Regroup by l, sum the geometric weights and apply weighted Cauchy–Schwarz. By Borel–Cantelli and absolute convergence on the included steps, $f_t(g)$ converges almost everywhere to a finite $\omega$-equivariant $f_\infty(g)$. It lies in $L^2$. Indeed right translation by $a_{-1}$ is ergodic on the lattice quotient by the classical mixing theorem for the geodesic flow. For almost every g the frequency of $h_t\in\mathcal K$ is $\mu(\mathcal K)>0$. Thus the averages of $\mathbf1_{\mathcal K}(h_t)|f_t(g)|^2$ tend to $\mu(\mathcal K)|f_\infty(g)|^2$. Integrate by Fatou and use the compact upper bound following (95).

#### No loss of all the mass

The positive bound following (95) alone would not exclude concentration on a set of vanishing measure. What is needed, for any $j\ge t$ and $H\ge1$, is
$$
        \int_{\{h_t\in\mathcal K,\ Y(h_j)>H\}}
                         |f_t(g)|^2\,d\mu(g)\ll_{\mathcal K} H^{-1}.         \tag{98}
$$
Change variables to $h=h_t$, insert a uniform average over $-1\le v\le1$ and write $h=h_0 n(v)$. Enlarge the domain of $h_0$ to the fixed compact $\mathcal K n([-1,1])$ in G. The two points $h_0 n(v)a_t i$ and $h_0 a_t i$ are at distance $O(e^{-t})$. Along the short path the imaginary part is $\gg_{\mathcal K}e^{-t}$. The hyperbolic gradient of F is $O_\delta(y^{-1/2-\delta})$ for $y\le1$ and bounded higher up, by differentiating the Bessel series with $|a_n|\le d_2(n)\ll_\delta n^\delta$. Therefore the squared integrand is bounded by $2|F(h_0a_t i)|^2+O_{\mathcal K}(1)$ uniformly in v.

For fixed $h_0$, put $k=j-t\ge0$. If the height of $h_0 n(v) a_{-k}$ exceeds H, some primitive integer row $(c,d)$ gives $(A,B)=(c,d)h_0$ satisfying
$$
                  |A|<e^{k/2}/\sqrt H,\qquad
                  |Av+B|<e^{-k/2}/\sqrt H .                                \tag{99}
$$
This follows from the bottom-row norm formula for the imaginary part. For H above a fixed compact-dependent constant the nonzero row has length bounded below, so $|A|\gg_{\mathcal K}1$ and $|B|\ll_{\mathcal K}|A|$. There are $O_{\mathcal K}(U^2)$ such rows with $|A|\le U$. Sum the interval lengths $2e^{-k/2}/(\sqrt H |A|)$ over dyadic ranges up to $e^{k/2}/\sqrt H$. Their total is $O_{\mathcal K}(1/H)$. For smaller H enlarge the constant. This fraction bound is uniform in $h_0$ and k. Integrating the preceding uniform majorant on the enlarged compact proves (98).

Discard from $h_t\in\mathcal K$ the union of events $Y(h_j)>H_j$ for $j\ge t$. Its $|f_t|^2$ mass is $o(1)$ by (98). On the retained set the integral of $|f_t|\,|f_\infty-f_t|$ is bounded by the tail of (97). Indeed for each shell at time j use Cauchy–Schwarz with (98) at $H\asymp e^m$ and (96), and then telescope. Thus if the limit vanished the positive mass on $\mathcal K$ from (95) would be $o(1)$. This proves $f_\infty\ne0$.

#### Hecke correspondence and the conclusion

For a prime $p\nmid N$ use
$$
 \mathcal T_p f(g)=p^{-1/2}\left(\sum_{b=0}^{p-1}
     f\left(\begin{pmatrix}1&b\\0&p\end{pmatrix}g\right)
       +\Delta(p) f\left(\begin{pmatrix}p&0\\0&1\end{pmatrix}g\right)\right)
                                                                            \tag{100}
$$
with positive determinants normalized to one. These are the standard cosets for $\Gamma_0(N)$. To check the phase, under $A_j\gamma=\gamma' A_l$ the bottom-right entries multiply modulo N and all determinants of $A_j$ equal p. Thus $\Delta(a_{A_j})\omega(\gamma')=\omega(\gamma)\Delta(a_{A_l})$ using the integral upper-left entries. This gives equivariance of (100). For the original wave $F(gi)$ the expression equals $a_pF(gi)$ **exactly** by the recurrence, before any reduction.

In $\mathcal T_p f_t-a_p f_t$ write $g=h a_t$ with $h\in S$, permissible up to the common unit multiplier by equivariance. On a fixed compact portion of S each $A_j h$ reduces using one of finitely many matrices. Hence (92) and (94) show that this difference tends to zero in mean square on that part in h coordinates. In detail remove the reductions in each term of (93), at the cost of a fixed discrepancy evaluated at $A_j h a_t i$. Bound its squared integral by a constant times $d_{t+C'}$ for that discrepancy, then use the exact wave identity. The complement in h can have arbitrarily small measure, independent of t. Consequently the differences tend to zero in measure on the quotient. Almost-everywhere convergence passes through the finitely many nonsingular left translations in (100), using the equivariant functions on G. Thus $f_\infty$ is a nonzero simultaneous $L^2$ eigenfunction with eigenvalue $a_p$ at every good prime.

Apply the classical spectral decomposition of the congruence quotient with character, including all rotation types. The continuous part has no such eigenvector. On each Eisenstein family the good-prime multiplier is $\psi_1(p)p^{iv}+\psi_2(p)p^{-iv}$ for unitary characters and real v, nonconstant analytic, so a fixed eigenvalue has measure zero. The one-dimensional residual spectrum has good-prime modulus $\sqrt p+1/\sqrt p>2$, whereas $|a_p|\le2$. Thus a cuspidal constituent occurs. In classical language one can first take a nonzero right rotation Fourier component, which commutes with (100), and then take a cuspidal constituent there. No invariance of the limit under rotations was presumed. Its good local polynomials are $1-a_p X+\Delta(p)X^2$ by the normalization of (100). For any fixed further twist, remove the finitely many exceptional local factors from the entire cuspidal standard function by multiplying by polynomials. Restore the Artin factors, which introduce no pole in $\Re s>0$ because the inertia-space eigenvalues have modulus one. The completed functional equation and the boundary argument of §1.0 finish the continuation. This proves §1.23.

### 1.28 A square-root exceptional set of twisting primes

**PROVED-FULL [theorem | unchecked | class].** The progression conclusion of §1.23 can be strengthened. Say a prime $p\nmid N$ is good here if every nonprincipal twist at p satisfies the saving being used in §1.23. Assume the input itself satisfies the saving but there is **no** matching cuspidal representation. Then
$$
            \#\{p\le X:\ p\text{ good}\}\ll_N \sqrt X\log(2X).               \tag{101}
$$
This also holds if the test is simply (83) for the Fricke discrepancies. For (80) retain the location premise and a single common exponent as stated there. In particular, conditional on that premise, if an initial pole exists but the base has few occupied height intervals, then at almost every prime **some one** twist needs nearly linear populations along a sequence of heights. The twist and the height sequence may depend on the prime. We give both the generation and the character descent details.

#### A smaller group suffices

Suppose first that (92) holds just on $\Gamma_1(N)$, taken in the projective group, using lifts with diagonal entries $1\bmod N$. Its multiplier is trivial. Apply (93)–(99) on this group instead. The cusp argument is unchanged because it has finite index and contains the principal group of level N. This constructs a nonzero $L^2$ function f invariant by $\Gamma_1(N)$. We still have (100) with the specified $\Delta(p)$ as a literal identity $\mathcal T_p f=a_p f$ almost everywhere **on G**. Here one cannot assume equivariance of the sum on the smaller quotient. Instead pass to the finite cover for
$$
             \Lambda=\Gamma_1(N)\cap \bigcap_j A_j^{-1}\Gamma_1(N)A_j
$$
for the $p+1$ matrices in (100). It has finite index since these are rational projective matrices. Each summand on $f_t$, and $f_t$ itself, is invariant on the left by $\Lambda$. In the proof after (100) use $g=h a_t$ with h in a section for $\Lambda$. On compact portions the reductions of h **and** $A_j h$ into the original section for $\Gamma_1(N)$ require just finitely many matrices. Remove them all by (94). The same convergence in measure and almost-everywhere passage now give the literal identity. Integrating on the finite cover with probability measure, each term before its scalar multiplier has the same mean as f downstairs by Haar invariance and finite index. Thus f has mean zero, since $|p+\Delta(p)|/\sqrt p>2$ for large p.

Let $U f(g)=f(\delta g)$ for any $\delta\in\Gamma_0(N)$ with lower-right entry $p\bmod N$. This depends only on the residue because $\Gamma_1(N)$ is normal there. Denote the matrices in (100) by $A_b,A_\infty$ in that order. Compare the literal identity at g and at $\gamma g$ for
$$
          \gamma=\begin{pmatrix}1&0\\N&1\end{pmatrix}.
$$
For a finite b with $1+bN\ne0\bmod p$, write $A_b\gamma=\gamma' A_{b/(1+bN)}$ using a representative of the indicated residue. The reducing matrix belongs to $\Gamma_1(N)$. The remaining finite index, $b=-1/N\bmod p$, goes to infinity with lower-right entry p in the reducing matrix. Infinity goes to $b'=1/N\bmod p$ with reducing lower-right entry $(1-Nb')/p$. Hence cancellation of the unchanged terms gives
$$
          Q(A_\infty g)=(U^{-1}Q)(A_{b'}g),\qquad Q=Uf-\Delta(p)f .
$$
This forces Q to be constant. In detail Q is invariant almost everywhere under left translation by $\Gamma_1(N)$ and by $M=\delta^{-1} A_{b'} A_\infty^{-1}$, a determinant-one rational matrix with $pM$ integral and nonzero modulo p. Choose $\eta\in\Gamma_1(N)$ with $\operatorname{tr}(pM\eta)\ne0\bmod p$. The reductions contain both elementary unipotent groups since $p\nmid N$, hence all of $\mathrm{SL}_2(\mathbb F_p)$, which spans the matrix algebra. The powers of $M\eta$ have unbounded denominators, since modulo p the rank-one matrix $pM\eta$ has nonzero trace and no power zero. The generated group is nondiscrete. A discrete overgroup of the lattice would have finite index over it by covolume, hence bounded denominators here. The identity component of the closure has nonzero Lie algebra stable under both integral unipotent progressions. Polynomial dependence of the adjoint actions gives stability under both real unipotent groups, making it an ideal in the simple Lie algebra. The closure is therefore G. Continuity of left translation in local $L^2$ now gives constancy. Its mean is zero, so $Uf=\Delta(p)f$. This holds for every $p\nmid N$ and the prime residues generate the unit group. We have recovered exactly the character of (92) on f. The spectral conclusion of §1.27 follows.

#### A missing generator forces a sieve

By the preceding paragraph some generator of $\Gamma_1(N)$ must fail (92), if there is no matching form. Fix a finite generating set once in terms of N. Write a failing lift as
$$
                  \gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}.
$$
The base relation and dual periodicity imply (92) for $w_N n(1) w_N$ and its powers, hence all lower translations at level N. Upper translations are exact. If $d=\pm1$, the matrix modulo sign is a product of one of each. If $d=0$, then $N=1$ and the elementary translations generate the modular group. Thus $|d|>1$.

Restrict good primes $\sqrt X<p\le X$ to one unit class modulo N and write S for this set. For every prime $B\le\sqrt X$ in the reduced progression $B\equiv b\bmod |d|$ with $B\nmid N(d-1)$, replace $\gamma$ by $n(k)\gamma$ where $k=(B-b)/d$. Its top row is $(A,B)$ with $A\equiv1\bmod N$ and $A\equiv d^{-1}\bmod B$. If $p,q\in S$ satisfy $q\equiv Ap\bmod B$, then $q\ne p$, and
$$
                         m=\frac{q-Ap}{NB}\in\mathbb Z .
$$
Since $p\nmid Nm$, complete $(p,Nm)^t$ to the first column of a matrix $\delta\in\Gamma_0(N)$. Both $\delta$ and $n(k)\gamma\delta$ have (92) by (91), their upper-left entries being p and q respectively. Equation (92) is closed under products and inverses. This gives (92) for $\gamma$, a contradiction.

Consequently the residue support of S modulo B and its multiple by $d^{-1}$ are disjoint, and S occupies at most $(B-1)/2$ residues. Orthogonality and Cauchy–Schwarz give
$$
                 \sum_{j=1}^{B-1}\left|\sum_{p\in S}\mathrm e(jp/B)\right|^2
                            \ge |S|^2 .
$$
There are $\gg_\gamma\sqrt X/\log X$ such B by the fixed-progression prime number theorem. The additive large sieve bounds the total by $O(X |S|)$, since the reduced fractions are spaced by at least $1/X$. This gives (101) after summing the finitely many classes and including the small primes. The constants can use the entire fixed generator set. No distribution assertion over growing twist conductors was used.

### 1.29 Consequence for the archive and a prime-only global bound that would suffice

**PROVED-FULL [implication | unchecked | class].** Return to (E)–(G) under their location premise, first for one of the two binary doublets over $\mathbb Q$ and then each member of its finite list. Use its own split reference in a top field as in §1.0. For $R>2$ choose an even smooth cutoff $\kappa_R$ between zero and one equal to one on $[-R,R]$ and zero off $[-R-1,R+1]$. Then
$$
 \mathcal P_\chi(R)=\lim_{T\to\infty}
 \frac{W\int \kappa_R(y)(-C_T(y))_+^2\,dy}{\int_\mathbb R |H(v)|^8\,dv}
  =\sum_\gamma \kappa_R(\gamma)(-m_\chi(1/2+i\gamma))_+^2 b_\gamma^6.          \tag{102}
$$
Indeed on the fixed compact set the disjoint neighborhoods in the proof of (G) give precisely these contributions by rescaling, and the error there and outside costs $O_D(W^{1-D})$ for arbitrarily large D. The denominator is positive. The order of limits matters. There is no assertion of uniform resolution of all zeros up to a growing height at a specified prime cutoff. A pole at an ordinate contributes at least one away from the cutoff edges by integrality and the split reference. Thus (80) follows if
$$
                           \mathcal P_\chi(R)\ll R(\log R)^{-A}               \tag{103}
$$
on every member, for the sufficiently large fixed A in §1.23. One can replace the right side of (102) in this test by the **smaller** sum with $b_\gamma^6$ deleted. This too has a first-prime expression, using the [doubled Fejér sampling in (2)](../../wave-20/astra63_w20_6subagent_closure_pusher_r2_s1_s6.md#L284-L348) with multiplier $\kappa_R(t_j)$ and T tending to infinity at fixed R. The sampled error on that support has squared norm $O_R(T^{-1})$. Each separated atom has sampled squared kernel mass $4/3$ before normalization, independent of its phase by the Fourier support there. Multiplication by the fixed continuous cutoff tends to multiplication by its value at the atom by localization. Distinct atoms have disjoint small fixed neighborhoods and the distant inverse-square tail vanishes. Both forms of the test measure signed orders and require no numerical matching of a zero to a denominator.

In particular **a power saving on a growing height interval** would now suffice on the finite lists for both doublets. Even (103) suffices. For the $2.A_5$ splitting field, this would prove the nontrivial Artin signs over $\mathbb Q$ and both [Dedekind clauses](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23) inside the field. Indeed apply §1.23 and use the [symmetric cube, adjoint and tensor product argument](../../wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md#L20-L32). The adjoints give the two ordinary triplets, the symmetric cube gives the spin four and the product of the two doublets gives the ordinary four. The possible self twists are excluded by perfectness, and the two doublets have different absolute traces at the five-cycle lifts. The ordinary five and spin six are induced from lines. Restore all omitted local factors as after (100), then use the permutation complements of §1.0. If a desired sign fails, at least one doublet has no matching cuspidal form, so for that doublet either (103) fails on the base or it fails on at least one twist at each prime outside the exceptional set of (101).

This gives a different use of the integral sign than the diagonal in (A). One negative unit anywhere forces large total populations somewhere in a specified family. Disjoint prime supports or a tensor lower bound do not provide the upper estimate (103). Also a failure of (103) could come from large multiplicities. No converse from that failure alone to a particular negative order in the original doublet is asserted. The unmodified statements remain universal in the field and the representation, well beyond this implication.

### 1.30 Eliminating the condition on the original member

**PROVED-FULL [implication | unchecked | class].** Here is a stronger version of (101). Assume top-field ERH for **all Dirichlet twists** of the input in §1.23, including the inducing lines for the input and its dual. Under this premise there are a sufficiently large finite A depending only on the fixed Brauer data and an exponent $\vartheta_N<1/2$ with the following property. If there is no matching cuspidal representation, then
$$
 \#\{p\le X:\ p\nmid N,\ \text{all nonprincipal twists at }p
                         \text{ satisfy (80)}\}\ll_N X^{\vartheta_N}.        \tag{104}
$$
There is **no** condition on the original member's poles. Failure of (80) means that the normalized count has infinite limsup. In particular if a pole exists anywhere on any twist, then for all but the exceptional primes in (104) at least one primitive twist of prime modulus p must itself have almost linearly many occupied pole intervals along a sequence of heights. This also forces failure of (103) there for the split reference. The sequences of heights, the constants in the tests and the twists may depend on p.

In fact this requires just **one sufficiently full dyadic block** of primes passing the tests to force a matching form. See (119) and §1.35 for the exact condition on a single block. The new inputs are a bound on very short horizontal intervals, algebraic removal of the diamond ambiguity and a convergent substitution for the missing principal mode. We use only fixed primes in any one substitution. The growing conductors enter the proof of the interval bound even if the tests (80) are made on a fixed finite list.

Write $|g|_{\mathbb H}=d(i,gi)$, $l(g)=1+|g|_{\mathbb H}$ and $\|f\|_L^2=d_L(f)$ as in (82), now also for real $L\ge1$. A right action $f|g$ means composition with g. Use
$$
        v=F,\qquad w=\varepsilon F^\vee|w_N,\qquad D=v-w .
$$
The interval result needed is
$$
 \|D|g\|_L \ll_{B} L^{C_0}\exp(5|g|_{\mathbb H}/16),
              \qquad |g|_{\mathbb H}\le B\log L .                           \tag{105}
$$
Here and below constants may also use the fixed input. Crucially $C_0$ is **independent** of the fixed B, which may be arbitrarily large. This saves on the exponent $1/2$ from ball inclusion. We give details since allowing the logarithmic loss to grow linearly with B would defeat the argument.

### 1.31 Local energy by an adaptive contour to the right of the line

We prove (105) under its location premise. We need both signs of the powers in the Brauer decomposition. It does not suffice to bound the numerators by a positive moment. Write $J=\log(1/y)$ here, with y small and positive. First, for any fixed B and every interval I of length $J^{-B}\le h\le1$ we claim
$$
                      \int_I |F(x+iy)|^2 dx\ll_B J^{C} h^{3/8},              \tag{106}
$$
with C independent of B. By Dirichlet approximation with denominator cap $\lfloor h^{-1/2}\rfloor$, the interval is within $|x-a/c|\le H=4\sqrt h/c$ for $1\le c\le h^{-1/2}$. If H exceeds one, h is bounded below by an absolute constant and (95) suffices. Otherwise it suffices to give the bound $J^C c^{5/4}H$ on this larger interval, since $c^{1/4}\sqrt h\le h^{3/8}$.

Take a smooth dyadic partition in $n\asymp M$ with a fixed window supported in $[1/2,2]$. Terms with $M<y^{-2/5}$ are in total $O(y^{1/20})$ pointwise by the divisor bound and the logarithmic singularity, and those with $M>y^{-2}$ are exponentially small. For the other $O(J)$ pieces, $\log M\asymp J$. Put $x=a/c+\theta$, and treat the two signs separately. Expand the additive phase at $a/c$ by first writing $n=dj$ with $d\mid c$, $(j,c/d)=1$, then using all unit characters modulo $c/d$ on j. By orthogonality the sum of the absolute Fourier coefficients for this d is at most $\sqrt{c/d}$, including the one-element case.

The resulting Dirichlet series for one character $\chi$ is
$$
        L_{d,\chi}(s)=\sum_j a_{dj}\chi(j)(dj)^{-s}
                =d^{-s} L(s,\rho\otimes\chi^*) E_{d,\chi}(s),               \tag{107}
$$
where $\rho$ is the input and the star means the primitive line. Here the coefficients use the character with its actual zeros off the units. On $\Re s\ge1/2$, $E_{d,\chi}$ is holomorphic and $O_\epsilon(c^\epsilon)$. Indeed at $p\mid c$ with $p^r\Vert d$ or $r=0$, a local numerator series has coefficients bounded by $r+j+1$ at exponent j, including the omitted-prime case. Its absolute sum there is $O(r+1)$. Multiplication by the reciprocal of the genuine inertia factor costs at most four. The product of these bounds is $O_\epsilon(c^\epsilon)$ by the divisor bound. Outside c the coefficients agree. The Artin factor itself has no poles to the right of $1/2$ by location and irreducibility, including at one.

#### Uniformity of the contour

For clarity let $v_* =1/256$. The fixed Brauer fields and powers for (107) give primitive Hecke factors of conductor norm $O((2c)^{C_1})$ by tensoring with the Dirichlet line and the conductor formula. For $1/2+v_*\le\sigma\le2$ the factors and their reciprocals away from the possible pole at one have a bound $(2+c+|t|)^{C_2}$, with a fixed constant outside a fixed small disk at one. Indeed the real completed logarithmic derivative at $2+it$ gives $O(\log(2+c+|t|))$ zeros in a unit interval. Subtract its value at that point in Hadamard, sum the inverse-square differences for the distant zeros, and use distance at least $v_*$ for the nearby ones. Integrate horizontally from 2, detouring the fixed disk if necessary. This also gives the bound on the vertical line $\sigma=1/2+v_*$ at small heights. Enlarge $C_2$ to cover the fixed product. Increase $C_2$ in advance to dominate the constant $C_3$ from (108) below, which does not depend on $\delta$. Choose a fixed $\delta>0$ so small that
$$
                         2v_*+(1+2C_2)\delta<1/2 .
$$

Apply §1.25 separately to the product in (107) on each end for dyadic slabs $T\gg M^\delta$ and their neighbors. All bounds (87)–(89) hold with the **same exponents and choices of constants** once M is large enough for B. In detail $\log(2+c)=O_B(\log\log M)=o(\log T)$, so the conductor term in the completed logarithmic derivative, the zero count and the smooth terms in the Hadamard argument are absorbed with constants independent of B. The endpoint and trivial terms in the smoothed formula use the same bounded degrees and $x=T^{o(1)}$. The prime power bounds and (87) depend only on those degrees and the bounded number of factors. The construction can start one further dyadic slab below the needed heights to avoid an initial endpoint. There is no summation over characters in the exceptional-centre estimate.

Use the leaves with their **original** endpoints. At a point of a leaf of length l all dyadic lengths $b\ge l$ up to $v_*$ are eligible and the containing b-centres are good. Indeed a marked one would give $r(u)\ge19 b$ there, contradicting $r(u)\le4l$. Use one-sided limits at endpoints. For $l\le v\le v_*$ take $b\le v<2b$ dyadic. Equation (89) at this centre controls $\sigma=1/2+v$ since the imaginary separation from the centre is at most $b/2$ and the distance to every line zero is at least b. Thus
$$
           |L(1/2+v+it,\rho\otimes\chi^*)|\le \exp(C_3 v\log T)              \tag{108}
$$
throughout this range. All constants in $C_3$ are fixed before choosing the large moment and mesh constants in (87). This control on an interval of real parts permits joining two neighboring vertical segments without a search for zero-free ordinates.

Fix $t_0=\lceil M^\delta\rceil$, $t_1=\lceil100 HM\rceil$. We have $HM=M^{1-o(1)}$ since $H\gg J^{-B}$. Between $-t_0$ and $t_0$ use the vertical line $1/2+v_*$. For $t_0\le |t|\le t_1$ use the vertical line $1/2+l$ in each leaf, connecting adjacent pieces horizontally at their endpoints, including the connection at $t_0$ and its negative. Call the resulting path $\mathcal C$. On each unit height interval let $m_n$ be the total variation of
$$
                        M^{s-1/2} L(s,\rho\otimes\chi^*)\,ds
$$
on the path, assigning shared endpoints to one interval. Then
$$
                  \sum_n m_n^2\ll_B HM(\log M)^{C_4}.                       \tag{109}
$$
The low piece costs $O_B(M^{1/2})$ by the choice of $\delta$, as do the two attachments there by (108). On the high piece charge each connection to the larger leaf. For a leaf of length l the bound is $O(l\exp(C_5 l\log T))$, since $\log M\le 2\log T/\delta$. Within an original unit interval the lengths sum to one. Apply Cauchy–Schwarz and the small- and large-leaf estimates following (89), now with **all** leaves counted and with the constant for bad centres in (87) chosen larger than $100 C_5+100$ and sufficiently large for the geometry there. The result is $O(T(\log T)^{C_4})$ per slab. Summing to $t_1$ gives (109). The choice of $\delta$ precedes this use of (87), so $C_4$ is independent of B.

#### Plancherel and then the ball

For one dyadic window $\psi$ and character, Mellin inversion gives the integral on $\Re s=2$ of
$$
   \sqrt y M^s L_{d,\chi}(s)
      \int \psi(u)K_0(2\pi Myu)\mathrm e(\pm M\theta u)u^{s-1}\,du
                              \,\frac{ds}{2\pi i} .
$$
For $|\theta|\le H$, the part with $|t|\ge t_1$ and the horizontal attachments at $\pm t_1$ from 2 to $\mathcal C$ are $O_B(M^{-10})$. Indeed the derivative of $t\log u\pm2\pi M\theta u$ has magnitude $\gg |t|$ on the support. Each fixed number of integrations by parts costs only a fixed constant times $(1+J)\exp(-c' My)$ from the smooth amplitude using the Bessel bounds. The other factors have fixed polynomial growth there by (107), (108) and the fixed-strip bound. Take sufficiently many integrations. No pole was crossed. The integral on $\mathcal C$ is
$$
 \sqrt{yM}\int \psi(u)K_0(2\pi Myu)\mathrm e(\pm M\theta u)u^{-1/2}
      \left(\int_{\mathcal C} (Mu)^{s-1/2}L_{d,\chi}(s)\frac{ds}{2\pi i}\right)du .
$$
The squared integral of the parenthesis over $[1/2,2]$ is
$O_{\epsilon,B}(d^{-1}c^\epsilon HM(\log M)^{C_4})$.
Use a smooth majorant and two integrations by parts in $\log u$ as in (86). This yields the kernel $O((1+|t-t'|)^{-2})$ on the path with bounded real parts, and (107), (109) give the claim by summable convolution. Plancherel in $\theta$ on the whole real line for this **truncated** expression gains $1/M$. Its squared norm on the desired interval is therefore
$$
                 \ll_{\epsilon,B} d^{-1}c^\epsilon H J^{C_6}
                                         (My)\exp(-c' My).
$$
Combine the character norms by the triangle inequality and the $\sqrt{c/d}$ bound, then sum over $d\mid c$ and the dyadic pieces. The divisor bound and a sufficiently small fixed $\epsilon$ give $O_B(J^C c^{5/4}H)$ for the squared norm, including the negligible terms. This proves (106).

Finally let $g i=x_0+iy_0$, so $e^{-|g|_{\mathbb H}}\le y_0\le e^{|g|_{\mathbb H}}$. At height $s=y_0 e^{-L+u}$ for $0\le u\le2L$, the ball has width at most $2y_0 e^{u/2}$ and its normalized vertical measure is $e^{-u}du/y_0$. At width bound at least one, (95) costs a total $O(1)$ on integration. At width bound below one we have $u=O_B(\log L)$ and $\log(1/s)\asymp L$. Enlarge to the full width bound and apply (106) with B increased by a constant. This costs
$$
                       O_B\left(L^C y_0^{-5/8}
                               \int_0^\infty e^{-13u/16}\,du\right).
$$
Take square roots, and repeat for the dual at $w_N g$ using the triangle inequality for hyperbolic distance. This proves (105).

### 1.32 Finite transfer of the diamond character

**PROVED-FULL [theorem | unchecked | class].** The following algebraic form of part of §1.28 will retain control of the size of the errors. Put $E(\gamma)=v|\gamma-\Delta(d_\gamma)v$. For each **fixed** $\gamma\in\Gamma_0(N)$,
$$
     E(\gamma)\in\operatorname{span}_{\mathbb C}
          \{ E(\eta)|g : \eta\text{ a fixed generator of }\Gamma_1(N),
                         \ g\in\mathrm{PGL}_2^+(\mathbb Q)\}.                \tag{110}
$$
The expression for each target uses a finite sum. It uses only the unramified Hecke equations, upper periodicity and $|a_p|\le2$. No approximation or continuity is needed.

Pass algebraically to the quotient by the right submodule on the right. There v is fixed by $\Gamma_1(N)$ by telescoping, including inverses. For units t modulo N denote by $U_t$ the diamond operator on the fixed vectors, given by right action of any integral determinant-one lift in $\Gamma_0(N)$ of lower-right entry t. This is well defined by normality and the operators commute. At $p\nmid N$, $p\ge7$, abbreviate $U=U_p$, $z=\Delta(p)$, and use $A_b,A_\infty$ as in (100). On the fixed vectors the operator
$$
                 \mathcal H f=\sum_{b\bmod p} f|A_b+(Uf)|A_\infty
$$
preserves the space and commutes with all diamonds. Indeed $A_j\delta=\delta' A_l$ for $\delta\in\Gamma_0(N)$ permutes the cosets, with $a_{A_j}d_{\delta'}\equiv a_{A_l}d_\delta\bmod N$ as in (100). The extra diamond is exactly $U_{a_{A_j}}$. This proof is valid in any such right module.

Set $Q=(U-z)v$ and $R=Q|A_\infty$. The literal recurrence gives $\mathcal H v=\sqrt p\, a_p v+R$, so R is fixed as well. Comparing the literal recurrence before and after the lower translation by N, as in §1.28, gives $R=(U^{-1}Q)|A_{1/N}$ where the index is read modulo p. Right translation by $n(j)$ leaves R fixed and replaces that index by $1/N+j$. Thus
$$
               R=(U^{-1}Q)|A_b\quad\text{for every }b,\qquad
               R|A_\infty=U^{-1}Q .                                        \tag{111}
$$
To move a diamond past $A_0$ or $A_\infty$ in these formulas, choose its lift congruent to the identity modulo p by the Chinese remainder theorem and surjectivity of integral reduction of $\mathrm{SL}_2$. Conjugating the lift by either diagonal matrix preserves integrality, the level and the diamond. Thus (111) at $b=0$ gives $UR=Q|A_0$, and upper translations give $UR=Q|A_b$ for all b. Consequently
$$
       (p+1)UR=\mathcal H Q=(U-z)\mathcal H v,\qquad
                     (pU+z)R=\sqrt p\,a_p Q .
$$
Translate the last identity by $A_\infty$ using (111) and the same choice of lift. Elimination gives
$$
                         (pU+z)^2 Q=p a_p^2 UQ .                            \tag{112}
$$
On every eigenspace of the finite-order U the left multiplier has modulus at least $(p-1)^2>4p$. Hence $Q=0$. Choosing finitely many such primes generating the unit group by Dirichlet proves (110). For a finite set of target matrices the translations and the number of terms can be fixed in terms of N and those targets. The coefficients can be uniformly bounded as well. Indeed the inversions in (112) on the finitely many diamond modes are bounded by the strict gap, and the other operations are finite sums and products with $|z|=1$, $|a_p|\le2$. Equivalently each equality in this quotient can be lifted by adding the finitely many translated generator relations used in its coset reductions.

### 1.33 Keeping the missing principal component

Fix a positive number R, to be chosen in §1.35. Call S negligible here if $\|S\|_L\ll_S L^{-R}$. Such errors form a right submodule for fixed translations by ball inclusion. For a sufficiently large A depending on R and the fixed Brauer data, the nonprincipal tests (80) at any one fixed prime imply that their Fricke discrepancies are negligible. Indeed in §1.25 replace the target $(\log T)^{-10}$ by $(\log T)^{-2R-4}$ by increasing first the constant for (87), then K and A. In (86) the exponential kernels and fixed $\xi$ preserve this power of $1+L$. Use $\equiv$ in this section for equality modulo these errors. All primes in the chosen block will be held fixed as $L\to\infty$.

Call a prime passing those nonprincipal tests good. At a good odd $p\nmid N$, put $V_b=\left(\begin{smallmatrix}p&0\\-Nb&1\end{smallmatrix}\right)$. For $Nab\equiv-1\bmod p$, (90) with argument $z/p$ gives
$$
 \begin{aligned}
       v|A_a-\Delta(p)w|V_b&\equiv C_p,\\
       (p-1)C_p&=\sqrt p\,a_p D-D|A_0-\Delta(p)D|A_\infty .                \tag{113}
 \end{aligned}
$$
Indeed nonprincipal Fourier inversion makes the left side constant in the unit a, since $w_N V_b z=(w_N z+b)/p$. Take the exact average, using (100) for v and its dual with argument $w_N z$ and $a_p=\Delta(p)\bar a_p$. This gives the second line. No base test has been applied.

For $\delta=\left(\begin{smallmatrix}p&\eta\\Nm&d\end{smallmatrix}\right)\in\Gamma_0(N)$ take $a=-\eta$, $b=-m$ and multiply on the right by $M=\left(\begin{smallmatrix}p&\eta\\0&1\end{smallmatrix}\right)$. Then $A_a M=pI$, $V_b M=p\delta$. More generally if $y,x$ are top and bottom rows of possibly different integral $\Gamma_0(N)$ lifts $Y,X_0$ and $\det\binom yx=p$, apply this to $Y X_0^{-1}$ and multiply by $X_0$. This gives the useful edge identity
$$
         v|X_0-\Delta(p)w|Y\ \equiv\ C_p\bigg|\binom yx .                    \tag{114}
$$
Here $\binom yx$ means the matrix with rows y and x. The choice of lifts does not matter by upper periodicity of v and lower periodicity of w at level N.

Measure the cost of a **displayed** expression $S+\sum_i c_i D|g_i$ by
$$
             \sum_i |c_i|\exp(\kappa l(g_i)),\qquad \kappa=3/8,               \tag{115}
$$
with S negligible, all sums finite. Right translation by h multiplies the cost by at most $\exp(\kappa l(h))$ by the triangle inequality. Suppose $X\le p<2X$ and the row matrix in (114) has entries $O_N(X)$. Its displacement is at most $\log X+O_N(1)$ by $2\cosh |g|_{\mathbb H}=\operatorname{tr}(g^t g)/\det g$. The extra diagonals in (113) have displacement $\log p$. Thus the cost in (114) is
$$
                  O_N(X^{-1/2+\kappa}+X^{-1+2\kappa})=O_N(X^{-1/8}).         \tag{116}
$$

Two ways of adding the edges will be used. First let $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma_1(N)$ with $c\ne0$. If distinct good primes $p,q$ lie in the same class modulo N in the block and $q\equiv dp\bmod |c|$, put $\eta=(pd-q)/c$. The row $(p,\eta)$ lifts in $\Gamma_0(N)$ since $p\nmid N\eta$. Subtract (114) with bottom row $(0,1)$ from that with bottom row $(c,d)$. This gives
$$
  v|\gamma-v\equiv
            C_q\bigg|\begin{pmatrix}p&\eta\\c&d\end{pmatrix}
            -C_p\bigg|\begin{pmatrix}p&\eta\\0&1\end{pmatrix}.              \tag{117}
$$
In particular for $U_N=\left(\begin{smallmatrix}1&0\\N&1\end{smallmatrix}\right)$, if the class has more than $|k|$ such primes, (116) applies to $U_N^k$ by pigeonholing modulo $N|k|$ whenever $0<|k|\le X$. This directly prices long powers without telescoping.

Second let $1\le s\le N$ represent this unit class. Take $p<q$ from it with $q\equiv p\bmod Ns$, and put
$$
       b=(q-p)/s,\qquad y=(p,b),\quad z=(s,-1),\quad
                       x=(p-s,1+b),\quad e=(0,1).
$$
The determinants of the pairs $(y,e),(y,x),(z,x)$ are $p,q,q$ in that order. The top rows are primitive with first entry prime to N, since $0<b<p$. The bottom x is primitive since a common divisor divides q and $0<p-s<q$ for large X. It has first entry divisible by N. Write $\delta_s$ for a **fixed** lift with top z. Applying (114) with alternating signs gives
$$
        v-\Delta(s)w|\delta_s\equiv
                    C_p\bigg|\binom ye-C_q\bigg|\binom yx+C_q\bigg|\binom zx .
                                                                            \tag{118}
$$
All three expressions cost $O_N(X^{-1/8})$. The fixed top z will allow us to use (110) with no growing lift in the final substitution.

### 1.34 Strictly below the square-root exponent

**PROVED-FULL [theorem | unchecked | class].** For each N there exists $\vartheta_N<1/2$ with the following property. In a block $[X,2X)$ let $\mathcal S$ be the good primes of one fixed reduced class modulo N. For all sufficiently large X, if
$$
                            |\mathcal S|\ge X^{\vartheta_N},                 \tag{119}
$$
then (117), upper periodicity and finite composition give cost $O_N(X^{-1/8})$ for every generator discrepancy in (110). The constant uses a fixed choice of generators. We give the proof, including the sign of an auxiliary lift and the source of the strict inequality. All progressions for the auxiliary **prime** variable B below have fixed moduli, possibly very large.

It suffices to treat one fixed $\gamma=\left(\begin{smallmatrix}a&b\\NC&d\end{smallmatrix}\right)\in\Gamma_1(N)$ at a time, taking the largest of finitely many exponents. We can make the following fixed changes by upper and lower unipotents on either side. They cost at most a fixed multiple of $X^{-1/8}$ by (117). First make C odd by a left lower translation if needed, since then a is odd. Next make $a<-1$ and $a\equiv1\bmod4$ by a left upper translation. This is possible since $\gcd(4,NC)=\gcd(4,N)$ divides $a-1$ before this change. In particular $b\ne0$.

Suppose some fixed such change gives a top entry u with $|u|>1$ and lower-left entry $NC_0$. For auxiliary primes $B\equiv C_0\bmod |u|$, left multiply by $U_N^{(B-C_0)/u}$, making the lower-left entry NB. The new lower-right entry is $v=O_N(B)$ and $uv\equiv1\bmod B$. If the residue support $\mathcal S_B$ meets $u\mathcal S_B$ modulo B, we obtain $q\equiv v p\bmod B$ with $p,q\in\mathcal S$. They are distinct for $B>|u|+1$ and $B<X$. This gives $q\equiv v p\bmod NB$ when $B\nmid N$, with $(pv-q)/(NB)=O_N(X)$. Equation (117) applies. The variable power on the left can be removed by the direct pigeonhole case of (117) at that power, composed only with a fixed matrix. Thus, for any **finite** set of such changes and $B\le Q=o(|\mathcal S|)$, either we already have the required cost for $\gamma$ or
$$
                     \mathcal S_B\cap u\mathcal S_B=\varnothing              \tag{120}
$$
in all the specified progressions, omitting a fixed finite set of B. Fixed changes can be undone with the same order of cost. Explicitly $E(gh)=E(g)|h+E(h)$ within $\Gamma_1(N)$. To undo a variable left change use this identity with h fixed, so no translation by a growing matrix is charged.

#### Two multipliers giving an odd cycle

Let $m=-a\equiv3\bmod4$. Choose the sign $\sigma$ such that the Jacobi symbol $(\sigma C/m)=1$, possible since $\gcd(C,m)=1$ and $(-1/m)=-1$. Choose a fixed prime $P\nmid N$ with $P\equiv3\bmod4$ and $P\equiv\sigma C\bmod m$ by Dirichlet. Then
$$
                    (a/P)=-(m/P)=(P/m)=1
$$
by quadratic reciprocity. Make $C_*=\sigma P$ the new C by a fixed left lower translation. The order k of a modulo $NP$ is odd, since $a\equiv1\bmod N$ and the squares modulo P have odd order. Keeping the lower row unchanged, an upper translation can now make the top-left entry $a^{k+1}$, as $NP\mid a^{k+1}-a$. Thus for every large prime
$$
                             B\equiv C_*\bmod m^{k+1}                       \tag{121}
$$
we can impose (120) with **both** $u=a$ and $u=a^{k+1}$. For any unit x list the $k+2$ entries $x,ax,\ldots,a^{k+1}x$ in cyclic order. Adjacent entries cannot both be in the support, including the last and first. This remains true counting positions in case of repetitions. Averaging over x gives
$$
              |\mathcal S_B|\le \frac{k+1}{2(k+2)}(B-1).
$$
The progression (121) has relative prime density $\delta=1/\varphi(m^{k+1})>0$.

#### Nearly full coverage by single multipliers

Start again with a fixed lift having $b\ne0$. Take a finite set of distinct primes $u\equiv a\bmod |Nb|$, larger than two and coprime to $Nb$. This progression is reduced. For each such u use right multiplication by $U_N^{(u-a)/(Nb)}$ to give top row $(u,b)$. By the determinant the corresponding $C_0$ is $-1/(Nb)\bmod u$. Consequently (120) gives $|\mathcal S_B|\le (B-1)/2$ throughout the union of those progressions in B. Their complement has relative prime density
$$
                               \prod_u(1-1/(u-1))
$$
by the Chinese remainder theorem and the prime number theorem in fixed progressions. By divergence of the prime reciprocal series in the progression for u this can be made less than $\delta/(2(k+1))$ with **finitely many** u. There is no independence assumption between this union and (121).

Write $\nu(B)=|\mathcal S_B|$. On the remaining primes use $\nu(B)\le B-1$. The two estimates and partial summation give
$$
              \sum_{B\le Q}\frac{\log B}{\nu(B)}
                       \ge (2+\lambda+o(1))\log Q,\qquad
                        \lambda=\delta/(k+1)>0 .                            \tag{122}
$$
Indeed (121) gains $2/(k+1)$ over the coefficient two, and the uncovered primes lose at most one. Here and below this sum is over primes. Choose $1/(2+\lambda)<\theta<\vartheta<1/2$, take $Q=X^\theta$ and suppose $|\mathcal S|\ge X^\vartheta$. Then $Q=o(|\mathcal S|)$ as required. Counting prime divisors of all ordered nonzero differences $p-q$ in $\mathcal S$ gives the larger sieve inequality
$$
 |\mathcal S|^2\log X\ \ge\
        \sum_{B\le Q}\log B\big(|\mathcal S|^2/\nu(B)-|\mathcal S|\big).
$$
This follows from Cauchy–Schwarz within the residue classes and $|p-q|<X$. It contradicts (122) since $\sum_{B\le Q}\log B=O(Q)$. Thus the cost is obtained. Taking a common $\vartheta_N$ proves (119). This is an existence exponent. The proof supplies no practical short list at a large level.

**Without location, if the base passes.** The same power improvement to (101) holds for the original tests of §1.28 including (79) under their original hypotheses. In that setting D itself satisfies (83), so every instance of (117) holds modulo (83) with zero remaining cost. The same proof gives the generator relations and now §1.27 with (110) applies directly. Thus even in the unconditional Laurent test the exceptional count drops to $O_N(X^{\vartheta_N})$ if the base passes. The new location premise in §1.30 is used for eliminating the test on the base.

### 1.35 A finite substitution and its stopping rule

Assume (119). By (110), (116) and §1.34 we have expressions of cost $O_N(X^{-1/8})$ for $E(\delta_s^{-1})$ for the fixed matrices in (118). Multiply (118) on the right by $\delta_s^{-1}$ and then by the scalar $\Delta(s)^{-1}$. Since $d_{\delta_s^{-1}}=s$, its left side is $D+\Delta(s)^{-1} E(\delta_s^{-1})$. Thus for sufficiently large X we have a single **finite** identity
$$
             D=S+\sum_i c_i D|g_i,\qquad
             \sum_i |c_i|\exp(\kappa l(g_i))<1/2,                           \tag{123}
$$
where S is negligible. This construction is algebraic on one block. There is no limiting interchange between the sizes of p and the height parameters.

Iterate (123) in the norm at radius L. Stop a branch when the **sum** of its lengths $l(g_i)$ first reaches $B_0\log L$. All lengths are at least one, and the overshoot is at most the largest length of a fixed finite list. For the product matrix on a branch the displacement is at most the sum t of these lengths. Summing the absolute coefficients multiplied by $\exp(\kappa t)$ over **all nodes** of the resulting tree costs at most two, by the geometric series. At the terminal nodes (105), used with $B=B_0+1$ for large L, therefore costs in total
$$
                   O(L^{C_0-(\kappa-5/16) B_0}) .
$$
On earlier nodes the translated S has norm at most $\exp(t/2)\|S\|_{L+t}$ by ball inclusion, hence total cost $O(L^{-R+(1/2-\kappa) B_0})$. Choose first $B_0>16(C_0+4)$, then $R>4+B_0/8$, then the common A in (80). The bounds in (105) were independent of this choice of R. The constants in estimates for S may use the entire chosen block, which is fixed only after those choices. We obtain $\|D\|_L=O(L^{-4})$, in particular (83). Now every term of the finite generator expressions satisfies (83). Apply (110) and §1.27. This proves the one-block implication and (104) with the exponent $\vartheta_N$ of §1.34 by summing the dyadic bound over classes and blocks.

For the binary problem this changes the target in (103). It suffices for each doublet to find **some** sufficiently large block and at least $X^{\vartheta_N}$ primes in a single unit class on which every nonprincipal twist satisfies the required saving, with the location premise of §1.30. The two blocks may be different. Alternatively, in the absence of a matching form, for all but $O_N(X^{\vartheta_N})$ primes up to X there is a twist with unbounded normalized interval count in (80), regardless of the behavior of the original function. We do not have an upper estimate for that count on the needed twists. One observation at a common ordinate or one signed residue surviving the conductor average need not decide it.

### 1.36 Controls for the one-block argument

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [transfer checks](scripts/transfer_r10.py) and [receipt](transfer_r10.json) supplement §1.22. The script reduces 8816 Hecke cosets at 30 level and prime pairs against all unit classes with two lifts per diamond. Ignoring the change of the reducing lower-right residue fails 648 of those equalities in the unit group before projecting to characters. The 38 examples of (118) use three separate pairs of lifts each and compare both matrices of (113) after multiplication. The test retains the principal term and checks the cancellation of the shared vertices.

The 52 sign examples in §1.34 include both choices of sign, composite Jacobi denominators and odd orders through 3245. In the small case $N=4,a=-3,C=1,P=7$ one has $k=3$. For **all seven** primes $88\le B<3000$ with $B\equiv7\bmod81$, the exact largest support disjoint from its multiples by $-3$ and $81$ has at most $2(B-1)/5$ elements. At $B=331$ it has 132 elements, versus 164 if only the first multiplier is imposed. This is a maximum in the abstract residue test. Each orbit of multiplication by $-3$ is a cycle with forbidden steps one and four. The program maximizes the number of selected positions given the first four and the current last four bits, and checks both step sizes across the seam. The other controls cover nine integral local Euler patterns in (107) and six exact stopping trees with three branch lengths through depth threshold 128. They do not establish the uniform analytic estimates, the general group identities, the sieve asymptotics or the automorphic conclusion.

### 1.37 A rank criterion on the original wave, with no twist test

**PROVED-FULL [equivalence | unchecked | class].** Return to the original input in §1.23, with $\Gamma=\Gamma_0(N)$. The next argument uses its **own** Euler coefficients and no estimates on the poles of any twist. For fixed $\alpha>2$ put
$$
 \mathcal I_\alpha=\{f:\ \sum_{L=1}^\infty L^\alpha d_L(f)<\infty\},
 \qquad
 W_\alpha=\operatorname{span}_{\mathbb C}\{v|\gamma:\gamma\in\Gamma\}
                              \pmod{\mathcal I_\alpha},\qquad v=F.           \tag{124}
$$
As before the space of errors is stable under all fixed real projective isometries. Any one of the following suffices, and they are equivalent.

1. For **some** $\alpha>2$, $W_\alpha$ is finite dimensional.
2. There is a matching cuspidal representation outside a finite set, with determinant character as in §1.23.
3. All Dirichlet twists have entire Artin functions.
4. The original wave transforms **exactly** by (92). In particular $\dim W_\alpha=1$ for **every** $\alpha>2$.

The fourth item includes both assertions. The norm of v does not vanish in (124). In fact the ball contains a full horizontal period for $4e^{-L}\le y\le 5e^{-L}$ at large L by the hyperbolic distance formula, and (95) gives $\liminf d_L(v)>0$. The implication from 2 to 3 uses the argument after (100). For 3 to 4 shift (84) without residues on the finite Weil list and apply §1.26 exactly. The difficult direction is from 1 to 2. We will show that the orbit in (124) factors through a **congruence** quotient. Upper periodicity then suffices to start (110) at a possibly larger level.

**An increasing matrix test [equivalence | unchecked | class].** Fix a finite symmetric generating set of $\Gamma$ and take the list of elements of word length at most d, including the identity, for each integer $d\ge1$. Form the Hermitian matrix indexed by this list with entries
$$
  Q_{d,J}(\gamma,\delta)=
      \sum_{L=1}^J L^\alpha e^{-L}\int_{B(i,L)}
                     F(\gamma z)\overline{F(\delta z)}\,d\mu_{\mathbb H}(z).
                                                                            \tag{125}
$$
The first condition holds precisely when for **some** d and $\alpha>2$ the $(d+1)$-st **largest** eigenvalue stays bounded as $J\to\infty$. Missing eigenvalues count as zero. Indeed on a finite list the subspace of bounded directions is precisely the kernel of passage to (124). On its orthogonal complement the quadratic forms increase to infinity uniformly on the unit sphere by compactness and monotonicity. Apply the variational principle. The dimensions of the word spans start at one and strictly increase until two consecutive ones agree, after which right translation by every generator preserves the span. This proves the test. Thus a pole anywhere on any twist forces divergence of every indicated eigenvalue, at each fixed d. The integrals at fixed d and J use only a compact set and exponentially convergent Bessel series. Boundedness in J is an unsolved arithmetic estimate here.

The proof combines three constraints. The curvature of a positive harmonic matrix makes the successive irreducible pieces unitary. The unramified correspondence then gives a congruence level on those pieces. Finally, on a modular curve we separate the different pullbacks of an additive period by its cusp values and by its harmonic representative. This rules out extensions after using the $\mathbb Q$-linear independence of square roots of the splitting primes. The Hodge input below is classical in complex dimension one. We do not invoke a conjecture on the Hodge groups of general varieties.

### 1.38 A harmonic metric on a quotient

Suppose $W_\alpha$ finite dimensional. Every nonzero invariant subspace U of it has a nonzero quotient with an invariant positive-definite inner product. To see this take representatives $f_1,\ldots,f_b$ of a basis of U, each a finite linear combination of translates. Write f for the column of functions. For each $\gamma\in\Gamma$,
$$
                      f(\gamma z)=R_\gamma f(z)+e_\gamma(z),                 \tag{126}
$$
with every coordinate of $e_\gamma$ in $\mathcal I_\alpha$. The right action on row coefficients is by $R_\gamma$. We have $d_L(f)=O_f(1)$ by (95) and fixed ball inclusion, summing over coordinates. Put $r(z)=d(i,z)$, $w(r)=(1+r)^\alpha e^{-r}$ and
$$
       A(t)=\int_{r(z)\le t}w(r(z))\|f(z)\|^2\,d\mu_{\mathbb H}(z).
$$
By summing the series of weights for $L\ge\max(1,\lceil r\rceil)$, finiteness of the integral on the whole plane for a scalar is equivalent to membership in $\mathcal I_\alpha$. Hence $A(t)\to\infty$, and $A(t)\ll_f (1+t)^{1+\alpha}$ by the same ball bounds. Take a sequence $t\to\infty$ with
$$
          (A(t+C)-A(t-C))/A(t)\ \longrightarrow\ 0
                       \quad\text{for every fixed }C.
$$
Indeed for each integer C one can make $A(t+C)/A(t-C)$ arbitrarily close to one at arbitrarily large t by the polynomial upper bound. Take an increasing diagonal sequence.

Push $w(r) f f^*\,d\mu_{\mathbb H}/A(t)$ inside this cutoff to the circle of directions at i. The trace is a probability measure. Take a weak limit M along a further subsequence, a positive matrix measure. Write $P_z(\xi)$ for the Poisson kernel normalized by $P_i=1$ on the ideal boundary, identified with that circle. The positive semidefinite harmonic matrix
$$
                    H(z)=\int P_z(\xi)\,dM(\xi)
$$
is also the limit of the normalized integrals of $f f^*$ with weight $w(d(z,u))$ in the integration variable u, cutoff $d(z,u)\le t$, and the **same** denominator $A(t)$. In fact the translated cutoff differs only in the discarded boundary band. For fixed z the weight ratio is bounded and tends uniformly in direction to $P_z$ as $r(u)\to\infty$. In polar coordinates the hyperbolic cosine law gives the limit $(\cosh r(z)-\sinh r(z)\cos\theta)^{-1}$ with the intervening angle $\theta$. Every fixed compact has limiting mass zero.

Changing variables in the translated integral and using (126) yields
$$
                   H(\gamma z)=R_\gamma H(z)R_\gamma^*.                    \tag{127}
$$
The error has bounded weighted square integral before normalization and the mixed terms vanish by Cauchy–Schwarz. The kernel on row coefficients is independent of z by positivity of the kernel $P_z$. It is invariant by (127). Divide out this kernel, equivalently choose a basis adapted to it and use the induced positive block and the quotient representation in (127). The block is nonempty since $\operatorname{tr}H(i)=1$ before the quotient.

For this positive-definite block, still denoted by H, the gradient of $\log\det H$ descends to the finite-area surface. The function itself may change by additive constants. Its gradient is bounded since $|\partial_e P_z|\le P_z$ in every hyperbolic unit direction e. With $\Delta_{\rm div}=\operatorname{div}\nabla$ and $e_j$ an orthonormal frame we have
$$
  \Delta_{\rm div}\log\det H=
           -\sum_{j=1}^2\|H^{-1/2}(\partial_{e_j} H)H^{-1/2}\|_F^2.           \tag{128}
$$
This is differentiation of the determinant and entrywise harmonicity. On a torsion-free finite cover integrate against nonnegative compact cutoffs equal to one on balls of radius R and zero past $2R$ with gradient bounded by $2/R$. Lipschitz cutoffs suffice by integration by parts. The integral tends to zero by bounded gradient and finite area. The nonpositive integrand therefore vanishes identically. Thus H is constant and supplies the required metric. Repeating the argument on the kernel and splitting each unitary quotient into irreducibles gives a filtration of $W_\alpha$ with unitary irreducible factors. No uniform bound over $\gamma$ in (126) was assumed.

### 1.39 Congruence on each irreducible piece

Work with integral matrices, allowing the redundant central sign. Abbreviate $T=n(1)$ and $U=U_N$. Let $\mathcal R$ be the finite list of unitary irreducibles just obtained. For all sufficiently large primes $p\nmid N$ with $a_p\ne0$, **each** $\rho\in\mathcal R$ matches some $\rho'\in\mathcal R$ in the sense
$$
   \rho(\gamma)=\rho'(A_0\gamma A_0^{-1})\quad
   (\gamma\in K_p=\{\gamma\in\Gamma:p\mid b_\gamma\}),\qquad
   A_0=\operatorname{diag}(1,p),                                             \tag{129}
$$
after a change of basis that can depend on p. Here $b_\gamma$ is the upper-right entry.

Indeed take the formal sum of $p+1$ copies of $W_\alpha$ labelled by the $A_j$ of (100). The group acts by the coset reductions there, sending the jth copy to the lth by the action of $\gamma'$ when $A_j\gamma=\gamma' A_l$. These are genuine group actions by uniqueness of reduction, and the permutation is transitive by reduction modulo p on the lines of $\mathbb F_p^2$. Sending the jth copy f to $f|A_j$ maps this module equivariantly into the ambient quotient by $\mathcal I_\alpha$. The image contains v by (100) and $a_p\ne0$, hence all of $W_\alpha$. Filter the formal module by the given filtration in each copy. Its successive factors are unitary for the direct sum metrics. Thus by composition factors each $\rho$ is a quotient of one such factor, formed from some $\rho'$. This quotient map is nonzero on the $A_0$ copy by transitivity. On $K_p$ it intertwines the two actions in (129).

Both restricted actions are irreducible. To see this, the closure of each unitary image is a compact Lie group with finite component group. The preimage of its identity component contains powers $T^m,U^m$ with m fixed. Thus it surjects modulo p for all sufficiently large p, by the two elementary subgroups. Both $K_p$ and $A_0 K_p A_0^{-1}$ contain the kernel of reduction modulo p, so have full image in the component group. Their closures also contain the identity component by finite index. They are therefore dense in the corresponding full compact images. This proves (129).

Use the infinitely many primes splitting completely in the fixed input field, at which $a_p=2$. In (129) compare $T^p$ and U. The spectra of $\rho(T)^p$ and $\rho(U)$ are respectively those of $\rho'(T)$ and $\rho'(U)^p$. Finiteness of the list and unitarity imply that $\rho(T)$ and $\rho(U)$ have finite order for every $\rho$. For the second assertion pass to a subsequence on which the same $\rho'$ is used. Every fixed eigenvalue of $\rho(U)$ is then a power of the same one of finitely many eigenvalues on an infinite subsequence.

Choose m a common multiple of these orders, of N and of the conductor of the maximal abelian subfield of the input field, with $mN\ge3$. From now on require $p\equiv1\bmod mN$ in (129). The two representations agree on T and U in the indicated bases. If
$$
 \gamma=\begin{pmatrix}p&b\\Nc&d\end{pmatrix}\in\Gamma,\qquad
 \gamma_0=\begin{pmatrix}p&1\\p-1&1\end{pmatrix}=T U^{(p-1)/N},
$$
then $\gamma\gamma_0^{-1}\in K_p$ and direct multiplication gives
$$
       A_0\gamma\gamma_0^{-1}A_0^{-1}=U^c T^{b-1} U^{-(p-1)/N}.
$$
Since $m\mid(p-1)/N$, the last U-power acts trivially. Also $\rho(\gamma_0)=\rho(T)$. Thus
$$
                         \rho(\gamma)=\rho(U^c T^b).                          \tag{130}
$$

Given $\eta=\left(\begin{smallmatrix}a&b\\Nc&d\end{smallmatrix}\right)\in\Gamma(mN)$ with $c\ne0$, choose a sufficiently large prime $p\equiv a\bmod |mNc|$ splitting completely in the input field. This is possible by Chebotarev on the compositum with the indicated cyclotomic field. The automorphism prescribed by a is a unit action and trivial on the intersection, which lies in the maximal abelian subfield. Also $p\equiv1\bmod mN$. Left multiply $\eta$ by $T^{(p-a)/(Nc)}$ and use (130). The power is a multiple of m, c is a multiple of m and the new upper-right entry is a multiple of m. Thus $\rho(\eta)=1$. For $c=0$ use upper periodicity of the representation with period m. This proves congruence on every irreducible factor.

In the finite-image case this already proves the full congruence assertion by averaging a positive metric over the finite group. In general put $M=mN$ and $K=\Gamma(M)$. Each $k-1$ for $k\in K$ lowers the filtration by at least one. We must still remove the resulting possible extensions. Semisimplicity of the graded pieces alone does not do this.

### 1.40 Separation of the different pullbacks of a period

For a prime $p\equiv1\bmod M$ put $K'=\Gamma(Mp)$ and
$$
                     B_j=T^{-j} A_j\quad(0\le j<p),\qquad B_\infty=A_\infty .
$$
Every $B_j$ is the identity modulo M and sends $K'$ into K by conjugation. The latter assertion follows by using its adjugate and dividing by p. Let $\mathcal H=\operatorname{Hom}(K,\mathbb C)$ and $\mathcal H'=\operatorname{Hom}(K',\mathbb C)$ for additive homomorphisms. Put
$$
            \Phi_i f(\gamma)=f(B_i\gamma B_i^{-1})\quad(\gamma\in K').
$$
The map
$$
 \mathcal H\otimes\mathbb C^{p+1}\longrightarrow\mathcal H',
        \qquad f\otimes e_i\longmapsto\Phi_i f                              \tag{131}
$$
is equivariant for conjugation of the arguments by K and the permutation of the slots, with trivial action on $\mathcal H$. Indeed $B_i k=k' B_j$ for the coset permutation, where the reducing matrix $k'$ is in K by reduction modulo M. Here $k'$ denotes an element, not the subgroup $K'$. The action is the full projective permutation action of $\mathrm{SL}_2(\mathbb F_p)$, since K surjects modulo p by elementary matrices. It is doubly transitive by translations in a point stabilizer. The sum-zero space $P\subset\mathbb C^{p+1}$ is therefore irreducible, since the commuting algebra of the permutation action has dimension two from its two orbits on pairs.

**Claim [theorem | unchecked | class].** The restriction of (131) to $\mathcal H\otimes P$ is injective. By irreducibility and Schur's lemma it suffices to rule out any nonzero f for which all $\Phi_i f$ are equal. The spaces are finite dimensional since these groups have finite index in a finitely generated group.

For $g\in\mathrm{SL}_2(\mathbb Z)$ let x be its first column and take $\gamma=g T^{Mp}g^{-1}\in K'$. Put $h_i=\gcd(B_i x)$ using the positive gcd of the two entries. It divides p by the adjugate, and equals p for exactly one i, since the kernels of the $B_i$ modulo p run once over all lines. The primitive vector $B_i x/h_i$ is congruent to x modulo M. Thus it can be completed to a determinant-one integral matrix $g_i\equiv g\bmod M$. Indeed after one completion, the two second columns modulo M differ by a multiple of the first, as seen in the basis given by g. Adjust the completion by that multiple. The matrix $g_i^{-1}B_i g$ is upper triangular with diagonal $h_i,p/h_i$, so
$$
                   \Phi_i f(\gamma)=h_i^2 f(gT^M g^{-1}).                    \tag{132}
$$
We used $g_i g^{-1}\in K$ to remove conjugation. If all the pullbacks agree, f kills these parabolics at every cusp.

View f now as a period on the compact modular curve $X(M)$. Indeed K acts freely, the uncompactified surface has fundamental group K and filling the punctures kills the conjugates of the cusp loops just considered. By the Hodge theorem for compact Riemann surfaces represent this period by a complex harmonic one-form $\omega$. The holomorphic maps $X(Mp)\to X(M)$ induced by the $B_i$ extend over the cusps by the same calculation as (132), with local degree $h_i^2$. The pullbacks are harmonic, since a harmonic form is a sum of holomorphic and antiholomorphic forms, and their periods agree by hypothesis. By uniqueness the pullbacks agree as forms. In particular on the upper half-plane the lift of $\omega$ is invariant by $B_\infty B_0^{-1}$, acting by $z\mapsto p^2z$. Conjugating the upper and lower integral translations of step M in K by powers of this dilation gives dense subgroups of both real unipotents. Smoothness gives invariance by both groups, hence by the full $\mathrm{PSL}_2(\mathbb R)$. Rotations at each point then force the form to vanish. This proves the claim.

### 1.41 Removing the extensions at the splitting primes

Assume some element of K moves v in $W_\alpha$. Let h be the greatest length for which the following map on $K^h$ is nonzero, writing group ring actions by linear extension.
$$
          u(\gamma_1,\ldots,\gamma_h)
             =v|(\gamma_1-1)\cdots(\gamma_h-1).                              \tag{133}
$$
Here $h\ge1$, and it is finite by §1.39. The map is additive in each argument by $xy-1=(x-1)+(y-1)+(x-1)(y-1)$ and maximality. It has values in the K-fixed space. Denote its span by E. We may regard u as an element of $\mathcal H^{\otimes h}\otimes E$ by using abelianizations. The coefficient action below takes place in the **ambient quotient** of functions by $\mathcal I_\alpha$, so does not require $W_\alpha$ to be stable under the $B_i$.

Take any sufficiently large prime $p\equiv1\bmod M$ splitting completely in the input field. There are infinitely many by Chebotarev. We have $a_p=2$, $\Delta(p)=1$, and $v|B_i=v|A_i$ by upper periodicity. Right multiply (100) by the successive differences on $K'$ to obtain
$$
      \sum_i (\Phi_i^{\otimes h}u)|B_i
                      =2\sqrt p\,\operatorname{res}_{K'}^{\otimes h}u .       \tag{134}
$$
The right action on the left affects only the value coordinate. In each of the h period coordinates project away the invariant part for conjugation by K, by subtracting the group average. This action factors through the finite $K/K'$. The right side vanishes since homomorphisms on K are invariant under inner conjugation. On the left this replaces $e_i$ by $z_i=e_i-(p+1)^{-1}\sum_j e_j$ in (131). By the injectivity just proved, tensoring over the field gives
$$
                  \sum_i z_i^{\otimes h}\otimes(u|B_i)=0.                    \tag{135}
$$
When $h\ge2$ the displayed powers are linearly independent. Their Gram matrix has diagonal $(p/(p+1))^h$ and off-diagonal $(-1/(p+1))^h$, strictly diagonally dominant. This contradicts $u\ne0$ because the translations are invertible.

For $h=1$ the only relation among the $z_i$ is their sum. Thus all $u|B_i$ agree. In particular $D_p$ given by right action of $B_0$ satisfies $D_p^2=1$ on E since $B_\infty=B_0^{-1}$ projectively. Applying $D_p$ to (134) gives
$$
        \sum_i u(B_i\gamma B_i^{-1})=2\sqrt p\,D_p u(\gamma)
                                  \qquad(\gamma\in K').                    \tag{136}
$$
Every element of K has a positive power in $K'$. Thus $D_p$ preserves E by additivity. These involutions commute since the matrices are diagonal. There is a common eigenfunctional $\ell\ne0$ on E with eigenvalues $\epsilon_p=\pm1$, by simultaneous diagonalization in finite dimension. Then $f=\ell u$ is a nonzero additive homomorphism on K. Choose $\gamma\in K$ with $f(\gamma)\ne0$ and use (136) at a positive power of it in $K'$ for each p. It follows that
$$
                        \sqrt p\, f(\gamma)\in
                              \operatorname{span}_{\mathbb Q}f(K)
$$
for every such p. The right side is finite dimensional over $\mathbb Q$ by finite generation of K. The square roots of distinct primes are linearly independent over $\mathbb Q$ by the independent changes of sign in each finite multiquadratic field, using independence of the prime square classes. This is a contradiction.

We have proved that v is K-fixed in (124), whence the whole orbit is since K is normal. Since T fixes v, so does $\Gamma_1(M)$, whose image modulo M consists of translations. Apply (110) at level M, with determinant character inflated to M. Only primes outside M are needed there. We obtain (92) at that level modulo $\mathcal I_\alpha$, and §1.27 applies unchanged since $\alpha>2$. Omitting the additional finite set of primes in the spectral conclusion still gives entirety of all the twists. This proves (124)–(125). The proof never assumes an entire original function, equality of the automorphic and Artin conductors or an a priori bound on the dimension in (124).

### 1.42 A subpower exceptional set by nested divisors

**PROVED-FULL [theorem | unchecked | class].** In (104) and in the version at the end of §1.34 with a test on the base, the bound can be improved to
$$
       \#\{p\le X:p\nmid N,\ p\ \text{good}\}\ll_{\rho,\epsilon}X^\epsilon
                                       \quad\text{for every }\epsilon>0,   \tag{137}
$$
where $\rho$ here denotes the fixed Artin input, in the absence of a matching form. The same A as in §1.35 suffices, independent of $\epsilon$. In particular a block of size $X^\epsilon$ in any one class, for **any fixed** positive power and sufficiently large X, suffices. Under the all-twist location hypothesis the required saving is still on the **nonprincipal** twists alone. Without location the version using (79) here still assumes the base passes.

We use an algebraic quotient, separately in each of the two cases.

* With the base passing use the errors of (83), taking the union over the positive logarithmic margins. This is a right submodule since any finite sum permits a common smaller margin. Equation (117) is then exact in this quotient.
* For the proof without a base test, assume the location hypotheses of (104) and use the choices of $B_0,R,A$ in §1.35. Use as errors all functions admitting expressions as in (115) of **arbitrarily small cost**. Each expression is finite and all its parameters fixed in the height limit. This is a right submodule by the cost inequality following (115). In particular a fixed discrepancy which admits costs $O(X^{-1/8})$ along any unbounded sequence of blocks vanishes in this quotient. We have not yet asserted that these errors satisfy (83).

In either case put $H=\{\gamma\in\Gamma_1(N):v|\gamma=v\}$ in the indicated quotient, using integral matrices. Suppose (137) fails. Restrict to an unbounded sequence of blocks $[X,2X)$ with at least $X^\eta$ good primes in a common reduced class s, with some $\eta>0$, by dyadic summation and reduction of the exponent. Write $\mathcal S$ for this set in a block. The upper and lower unipotents T and U belong to H by periodicity and (117).

#### Finite index suffices

If $[\Gamma_1(N):H]$ is finite, v has a finite orbit under $\Gamma_0(N)$ in this quotient. The representation on its span has finite image since it permutes that finite orbit. Apply §1.39 in this quotient, which needs only unitary irreducible factors, the coefficient recurrence and a right action of rational projective matrices. We obtain invariance under $\Gamma(M)$ for some multiple M of N. In this application v is fixed by **both** T and U, so it is fixed by $\Gamma_1(N)$. Indeed the images of T and U generate the image of $\Gamma_1(N)$ modulo M. By the Chinese remainder theorem one can use independent powers at each prime power. Away from N these give both elementary groups. At a prime dividing N use elementary row operations to eliminate the lower-left and upper-right entries, since the upper-left a is a unit congruent to one modulo the local ideal generated by N. The remaining diagonal $(a,a^{-1})$ is a product of allowed elementary elements, by eliminating the off-diagonal entries of $T\left(\begin{smallmatrix}1&0\\a-1&1\end{smallmatrix}\right)$.

Apply (110) for full equivariance at level N in this quotient. In the base case this already gives (83) on each generator and §1.27 applies. In the second case (118) gives $v=\Delta(s)w|\delta_s$ in the quotient, since there are more than s primes in the class in the selected blocks and the lift is fixed. Thus $D=0$ there by equivariance. Choose **one** expression of cost below $1/2$ and use (123). Now every error used in the quotient has (83), since D does and each such error has at least one finite expression. Section 1.27 applies again. Both cases contradict nonexistence of a matching form. We must therefore treat an infinite-index H.

#### Extracting a finite list of pairwise constraints

Pass to the projective group for counting, which affects counts by at most two. For infinite index,
$$
              \#\{h\in H:\|h\|_F\le Y\}=o_H(Y^2).                            \tag{138}
$$
Here H need not be finitely generated. To justify (138), take a small positive-volume neighborhood V of the identity in G projecting injectively to $H\backslash G$. The matrix coefficient of the indicator of its image against its right translate tends to zero at infinity by the Howe–Moore theorem. Indeed there are no nonzero G-invariant vectors in $L^2$ on this infinite-volume quotient. The Haar volume of $\|g\|_F\le C Y$ is $O_C(Y^2)$ by the hyperbolic ball formula. Integrating the coefficient on this larger set gives $o(Y^2)$. On unfolding the two indicators each h counted on the left gives a contribution $\operatorname{vol}(V)^2$ for a fixed sufficiently large C, since $V^{-1}h V$ is contained in the larger set. This proves (138).

For an integer $b>1$ coprime to N let
$$
  G_b=\{\alpha\in(\mathbb Z/Nb\mathbb Z)^\times:\alpha=1\bmod N\},\qquad
  A_b=\{\alpha\in G_b:\ \begin{pmatrix}a&b\\Nc&d\end{pmatrix}\in H
                                      \text{ for a lift }a\text{ of }\alpha\}.
$$
The lift has determinant one. Membership is independent of the choices, by multiplying on the right and left by powers of U. In detail choose $1\le a,d\le Nb$ inverse modulo $Nb$ and $c=(ad-1)/(Nb)$. Varying a by $Nb$ is right multiplication, and with a fixed, all choices of d differ by multiples of $Nb$, obtained on the left. Each selected matrix has norm $O_N(b)$, and distinct pairs $(b,\alpha)$ give distinct matrices. Since $|G_b|=\varphi(b)$ and $\sum_{b\le Y,(b,N)=1}\varphi(b)\gg_N Y^2$ by elementary summation of the totient, (138) gives arbitrarily small proportions $|A_b|/|G_b|$.

Decrease $\eta$ below one if needed. Choose an integer $L_0>2/\eta$ and then one such b with proportion below $1/(2L_0)$. Choose $L_0$ residues $\alpha_i\in G_b$ such that
$$
                         \alpha_j/\alpha_i\notin A_b\qquad(i<j).              \tag{139}
$$
Indeed in each step avoid the translates $\alpha_i A_b$ from earlier steps. They include the previous choices since $1\in A_b$. It is important that the ratios are oriented. No assertion about inversion symmetry of $A_b$ is needed.

For each $1\le i<L_0$ choose a **finite** pool of primes $\ell\equiv\alpha_{i+1}/\alpha_i\bmod Nb$. Use pairwise disjoint pools, omitting 2 and primes dividing Nb. For auxiliary primes B we want a choice $\ell_i$ from each pool such that
$$
                               \ell_i\mid 1+Nb B.                            \tag{140}
$$
By the prime number theorem in fixed progressions and the Chinese remainder theorem, the relative prime density missing one given pool equals $\prod_\ell(1-1/(\ell-1))$ over that pool. The sum of prime reciprocals diverges in each reduced progression, so choose the pools large enough that the union of the missing sets has density below $1/2$. All these choices precede X.

For any B admitting all the choices put $t_1=1$, $t_j=\prod_{i<j}\ell_i$. For $i<j$, $u=t_j/t_i$ is an integer greater than one from a fixed finite list, congruent to $\alpha_j/\alpha_i\bmod Nb$. By distinctness of the primes it divides $1+Nb B$. The matrix
$$
             \begin{pmatrix}u&b\\NB&(1+Nb B)/u\end{pmatrix}                 \tag{141}
$$
is a left U-power times a **fixed** matrix outside H by (139). For $B\le Q=X^\theta$, $0<\theta<\min(\eta,1)$, excluding a fixed finite initial set of primes, a meeting of the residue support $\mathcal S_B$ with $u\mathcal S_B$ would give (117) for (141) exactly as in §1.34. Undo the left power directly, since its magnitude is $O(Q)=o(|\mathcal S|)$, multiplying only by a fixed matrix on the right. This gives the fixed discrepancy with zero error in the first quotient or with cost $O(X^{-1/8})$ in the second. Thus for all sufficiently large blocks here **no** meeting occurs. Otherwise one of the finitely many fixed matrices would belong to H by a subsequence of such expressions.

Consequently all $L_0$ sets $t_i\mathcal S_B$ are pairwise disjoint modulo B on these progressions. Thus $\nu(B)\le(B-1)/L_0$. These primes have relative density greater than $1/2$, whence the sum on the left of (122) exceeds $(L_0/2+o(1))\log Q$. Choose $2/L_0<\theta<\eta$. The ordered-differences inequality after (122) is impossible. This proves (137).

For comparison, [Bettin et al., arXiv:1704.02570v2, Theorems 2.2 and 3.2](https://arxiv.org/abs/1704.02570v2) use finite-index symmetry in a holomorphic converse theorem and prove density-one generation for fixed upper-left entries. The algebraic reduction here works even modulo the errors in (115). The nested-divisor argument uses many primes **together**. It does not prove the single-modulus generation conjecture in that paper. In particular (137) still permits an infinite set of primes passing all the nonprincipal tests.

### 1.43 Independent finite tests of the period maps

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [rank script](scripts/rank_r10.py) and [receipt](rank_r10.json) check (129)–(141) on finite data. In particular they test (131) beyond the parabolic part. The primes used test modular curves without any assertion about Frobenius of the unknown Artin input.

| M | p | Rank on the punctured curve | Cusp loops | Compact part | Rank witnessed for $\Phi_0-\Phi_\infty$ |
|---:|---:|---:|---:|---:|---:|
|3|7|3|3|0|3|
|4|5|5|5|0|5|
|5|11|11|11|0|11|
|6|7|13|11|2|13|
|7|29|29|23|6|29|
|8|17|33|23|10|33|
|9|19|55|35|20|55|
|10|11|61|35|26|61|
|11|23|111|59|52|111|
|12|13|97|47|50|97|

Here is the integer check. Use $\mathrm{PSL}_2(\mathbb Z)=C_2*C_3$ with generators S (inversion) and $ST$. The quotient of its tree by the projective image of K has edges indexed by the group modulo M up to sign, vertices the cycles of the two generators and free covering action since $M\ge3$. A closed word gives a circulation. Count the difference of the arriving and departing edge at every step using S. This orients each edge from its order-two vertex to its order-three vertex. Steps using $ST$ simply pass through the other vertices. Record just the edges outside a spanning tree, which give integral cycle coordinates. The cusp loops come from the T-cycles and have one relation in these coordinates.

The program constructs actual integral matrices in $K'$, conjugates by $B_0,B_\infty$ and computes these cycle coordinates by the Euclidean algorithm, checking each word product up to sign. Gaussian elimination on the differences modulo 1000003 gives the last column. A nonzero minor there is nonzero over the rationals and over the complex numbers. In total 418 independent source rows are retained across the ten tests, including 166 dimensions beyond the cusp ranks. There are also 2696 ordered distinct slot pairs in the transitivity tests, 2848 comparisons in (132), 64 exact Gram spectra in (135) and 170 contiguous ratios in synthetic tests of (139)–(141) with $A_b=\{1\}$.

The tests for (130) use $m=N$ and the first prime $p\equiv1\bmod N^2$ at each of those ten levels. They compare the literal conjugation and then a reduction modulo $N^2$ in 11,868 cases. Reversing $b-1$ changes 11,848. The simplification in (130) is **in the representation**. It is false as a literal integer identity. Also $p\equiv1\bmod m$ alone need not kill $U^{(p-1)/N}$. For example take $m=N=3$ and $p=7$. Modulo nine, divide the image of $\Gamma_0(3)$ by the subgroup generated by $T^3$ and the central sign. It is normal by conjugation of the elementary upper entry. Both indicated generator orders divide three in the quotient. The top-left entries of $\gamma_0$ and $U^2T$ still differ up to sign, being 7 and 1 modulo nine. The stronger progression used in §1.39 avoids this loss. These checks do not test any unbounded eigenvalue in (125), the general Hodge argument, the analytic limit or the sieve asymptotics.

### 1.44 Low poles on a positive proportion of all primitive twists

**PROVED-FULL [theorem | unchecked | class].** Take the irreducible scalar-at-infinity doublet over $\mathbb Q$ of §1.23. Use its actual gamma factors, N and determinant. The following are two new consequences of **no matching cuspidal representation**, which is implied by a pole anywhere on even one Dirichlet twist. Here a twist is counted just once, irrespective of pole order, clustering, separation and the number of poles. A primitive twist of conductor m means a primitive Dirichlet character of conductor m applied to this fixed input. Only $(m,N)=1$ are counted. Heights are absolute imaginary parts.

1. **ZFC.** Fix $\delta>0$. There are $c,\lambda>0$ such that for every sufficiently large X, at least $cX^2$ primitive twists with $\lambda X\le m\le 2X$ have a pole at height
$$
                         \le (1/\pi+\delta)\log\log X .                       \tag{142}
$$
2. **With location.** Assume top-field ERH as in §1.30. There are $c,\lambda,H>0$ such that for every sufficiently large X, at least $cX^2$ such primitive twists have a pole at height
$$
                                      \le H .                                 \tag{143}
$$
Here H is **fixed as X grows**. Its existence is all we need. Constants can depend on the input. We do not assume a pole at a common point, a quantitative residue lower bound or the absence of poles on the original member. In (143) any finite set of fixed primes may also be excluded from m. The same is true in (142). There are only $O(X^2)$ characters in the full range, including imprimitive ones if counted once per modulus. Thus these bounds have full order in the conductor parameter.

There is a prime version with a logarithmic loss, proved separately below. The quantitative novelty relative to (137) consists of both the **number of characters** and the **height of a pole**. The earlier result concerns the eventual population as height tends to infinity for each fixed twist. This one counts many different twists at low heights. For (143) we shall in particular need a short bilinear argument using actual multiplicativity. Uniform conductor estimates by absolute summation in (84) do not suffice.

Here is the direction toward the unmodified [Artin clause](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51). For the two binary doublets, if in each family the number of primitive twists of conductor at most X carrying any negative order below **each fixed height** has lower density zero on the scale $X^2$, then under the location premise both doublets match cuspidal forms. The heights are tested one at a time, and even the subsequences can depend on the height. This gives all signs over the binary field and the subfield [Dedekind inequalities](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23) as in §1.29. In the converse direction if every twist is entire then all these counts vanish. For a version in terms of first primes alone use (102) with a positive cutoff on the height interval, taking its limit separately for each fixed twist. It suffices that $o(X^2)$ of the limits be nonzero along a subsequence for each fixed interval. That upper estimate is open. The two doublets are one class in the universal statements.

### 1.45 All conductors in the two-row identity

Use $v,w,D$ from §1.30. For a positive integer M prime to N and $a\in(\mathbb Z/M)^\times$, choose b by $Nab=-1\bmod M$, and put
$$
 P_{M,a}(Z)=F(Z+a/M)-\varepsilon\Delta(M)F^\vee(w_{NM^2} Z+b/M).
$$
Here P is an actual difference of waves. We will use the exact identity
$$
 F(\gamma z)-F(z)
 =P_{q,-h}(\gamma z+h/q)-P_{p,-\eta}(z+\eta/p),\qquad
 \eta=(dp-q)/c,\quad h=(p-aq)/c,                                             \tag{144}
$$
where $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma_1(N)$, $c\ne0$. The letters in this matrix are independent of the first definition. The **integers** p and q are positive, coprime, prime to c and $q=dp\bmod |c|$. Both are automatically prime to N. The subscripts are units and the two arguments are, for $t=cz+d$,
$$
                    Z_p=(t-q/p)/c,\qquad Z_q=(p/q-1/t)/c .                 \tag{145}
$$
Indeed $(p,\eta)\gamma^{-1}=(q,h)$. Take a lift $Y\in\Gamma_0(N)$ with top row $(p,\eta)$. Direct multiplication as for (114) shows that the second wave of the p expression including its scalar is $\Delta(p)w(Yz)$, and the q expression uses $Y\gamma^{-1}$ at $\gamma z$ with $\Delta(q)=\Delta(p)$. They cancel. Also $-\eta=q/c\bmod p$ and $-h=-p/c\bmod q$. These **different** unit labels are important.

For a primitive character $\psi\bmod m$, $m\mid M$, let $D_\psi$ be (82) at conductor $Nm^2$ for the twist. The trivial primitive line at $m=1$ is allowed, with Gauss sum one. Write $j=M/m$, $R_u f(Z)=f(uZ)$. Then
$$
 \begin{split}
 P_{M,a}(Z)&=\frac1{\varphi(M)}
   \sum_{mj=M}\sum_{\psi\bmod m}^{*}\psi(a)\tau(\bar\psi)
                     \mathcal L_{j,\psi}D_\psi(Z),\\
 \mathcal L_{j,\psi}&=\sum_{r\mid j,\ l\mid r}
       \mu(j/r)\bar\psi(j/r)\mu(l)\Delta(l)\psi(l)
                          a_{r/l}\sqrt{r/l}\ R_{rl}.
 \end{split}                                                                 \tag{146}
$$
This includes repeated primes and overlapping prime support of j and m, with the usual zero convention for the character.

**Derivation.** Inclusion-exclusion for the additional units gives
$$
 \sum_{a\bmod M}^{\times}\bar\psi(a)\mathrm e(na/M)
   =\tau(\bar\psi)\sum_{r\mid j}
        \mu(j/r)\bar\psi(j/r)\,r\,\mathbf1_{r\mid n}\,\psi(n/r).
$$
Indeed after extracting $j/r$ from a, lifts modulo mr force $r\mid n$. The negative frequencies have exactly the corresponding sign $\psi(-1)$. Use
$$
                 a_{rn}=\sum_{l\mid(r,n)}
                          \mu(l)\Delta(l)a_{r/l}a_{n/l}
$$
at $(r,N)=1$, by the degree-two recurrences. This gives the first wave in (146), with the square roots from its height normalization.

The multiplier for the conjugate wave after substituting b in the unit sum is $\psi(-N)\tau(\psi)\varepsilon\Delta(M)$. This is $\tau(\bar\psi)\varepsilon_\psi\Delta(j)$ by (90), with the same formula for a primitive character of any conductor prime to N. For this extension, at each prime of m the two unramified lines each contribute the primitive local Gauss factor and the Frobenius eigenvalue raised to the conductor exponent. Their product over primes gives the global Gauss square divided by m and determinant $\Delta(m)$, including the local units from the Chinese remainder formula for the primitive Gauss sum. The places of N and the two parities contribute as in (90). Equivalently apply the one-dimensional primitive Gauss formula twice and the unramified twist rule at every prime dividing m. No restriction to odd squarefree m occurs.

The coefficient at $R_u$ in $\mathcal L_{j,\psi}$ is $\Delta(j)$ times the conjugate of that at $R_{j^2/u}$, with absent coefficients read as zero. To check this use multiplicativity in j. At $j=\ell^k$ the middle coefficient at $u=\ell^k$ is
$$
 \ell^{k/2} a_{\ell^k}
 +\mathbf1_{k\ge2}\Delta(\ell)|\psi(\ell)|^2
                      \ell^{(k-2)/2}a_{\ell^{k-2}} .
$$
Those at $u=\ell^{k-1},\ell^{k+1}$ are respectively $-\bar\psi(\ell)$ and $-\Delta(\ell)\psi(\ell)$ times the same $\ell^{(k-1)/2}a_{\ell^{k-1}}$. Use $a_{\ell^i}=\Delta(\ell)^i\bar a_{\ell^i}$. Since $u w_{NM^2}Z=w_{Nm^2}((j^2/u)Z)$ this proves (146). This reversal is where one needs the lower coefficients of the Euler polynomials even on the auxiliary, imprimitive part.

### 1.46 From one fixed discrepancy to a positive proportion

Write $\|\cdot\|_{\mathcal K}$ for the supremum norm on a fixed compact subset of the upper half-plane with all real derivatives through order two. Arguments of functions inside this norm vary with Z. We can take finite unions of closed disks. Let $\mathcal C(Y)$ contain the primitive characters of moduli $Y\le m\le 2Y$ prime to N. Dropping any rows is allowed in upper bounds. For $Y\ge1/2$ and $u>0$ we have
$$
 \left(\sum_{\mathcal C(Y)}\|D_\psi(u\,\cdot)\|_{\mathcal K}^2\right)^{1/2}
               \ll_{\mathcal K} Y\left(1+u+\frac1{Y^2u}\right)^{1/2}.         \tag{147}
$$
The same holds for any fixed number of derivatives. For the direct and dual terms of (82), the natural lengths are respectively $L=1/u$ and $L=Y^2u$, within fixed factors. On $n\asymp W$, a smooth dyadic block, the norm for either term costs at most
$$
     C L^{-1/2}(1+|\log(W/L)|)e^{-c W/L}
                       \sqrt{(Y^2+W)W}.                                    \tag{148}
$$
Indeed after taking out $L^{-1/2}$ the smooth factor in $n/W$ and any fixed number of its derivatives are bounded by the logarithmic and exponential factors, uniformly on the compact set, also after differentiating in Z. This follows directly from the small and large argument estimates for $K_0$ and the scaled exponential phases in (82). Mellin inversion in $n/W$ then gives an integrable majorant in the Mellin frequency with the same bound, uniformly even as the parameter $m/Y$ varies. Apply Minkowski and the primitive multiplicative large sieve at each frequency with (95). The conjugations, parity and unit root factors are harmless. This proves (148), whose dyadic sum gives (147). A fixed finite union of blocks gives the same bounds with $m\asymp Y$.

If there is no matching form, choose $\gamma\in\Gamma_1(N)$ and $z$ such that the left side of (144) is nonzero. Indeed otherwise (110) gives exact (92), implying a matching form by §1.27. Here $c\ne0$ by periodicity. Fix a multiple C of $|c|$ divisible by all extra primes to be excluded. Sum (144) over coprime p and q in fixed unit progressions modulo C satisfying $q=dp\bmod |c|$. Use a product of nonnegative, nonzero smooth weights supported in $(1,2)$, at $p/X,q/X$. The sum of the weights on these pairs is asymptotic to a positive constant times $X^2$, by Möbius inversion with factor $\prod_{\ell\nmid C}(1-\ell^{-2})$ over primes. For example the contribution from common divisors above B is $O(X^2/B)$.

For the p term put $p=mj$ in (146), so $m\asymp Y=X/j$. First take $m>1$. After extracting constant phases the q sum carries $\psi(q)$. Its vanishing at nonunits allows the remaining coprimality restriction to be imposed by inclusion over divisors b of j coprime to $mC$. For each b write $q=bq'$. On the resulting fixed progression the smooth sum of the character with amplitude from $D_\psi(rl Z_p)$ is
$$
                \ll_C \sqrt m\ \|D_\psi(rl\,\cdot)\|_{\mathcal K_0} .        \tag{149}
$$
The compact set contains all shifted Z in (145). The first two derivatives in $q/X$ are controlled there. In fact the complete transform in the progression parameter has zero constant and modulus at most $\sqrt m$ at any nonzero frequency, by primitivity and $(m,C)=1$. Poisson summation and two integrations by parts cost at most a fixed multiple of
$$
        \frac{X/b}{\sqrt m}
                     \sum_{k\ne0}(1+|k|X/(bm))^{-2}\ll\sqrt m .
$$
The q term in (144) has the same estimate summing in p, since $p/q$ varies smoothly and $\psi(-p/c)$ has the same property.

Put $w_m=m/\varphi(m)$. For any fixed positive power A, $\sum_{m\le 2Y}m w_m^A\ll_A Y^2$ by expanding the Euler factors of $w_m^A$ as a nonnegative divisor sum, with local increment $O_A(1/\ell)$. After (149) and the Gauss factor the price in (146) contains $m/\varphi(mj)\le w_m w_j/j$. By Cauchy and (147) we get
$$
 \sum_{\mathcal C(Y)}
             w_m\sqrt{r/l}\,\|D_\psi(rl\,\cdot)\|_{\mathcal K_0}
                  \ll Y^2 r,\qquad 1\le l\mid r\mid j .
$$
Thus the total cost at j is at most $O_\epsilon(X^2 j^{-2+\epsilon})$, using $r\le j$, $|a_{r/l}|\le\tau(j)$ and the divisor bound. The case $1/2\le Y<1$ does not require a nonprincipal estimate. The tail $j>J$ for $m>1$ is arbitrarily small compared with $X^2$ for J large and fixed.

For $m=1$ the fixed-field estimate on the same compact set is
$$
             \|D(u\,\cdot)\|_{\mathcal K_0}
                    \ll_{A}\sqrt u\,(\log(2u))^{-A},\qquad u\ge1.           \tag{150}
$$
The direct term decays exponentially. For the dual near zero in (84) use the ordinary fixed-field Hecke zero-free region on the finite Brauer list. There is no pole at one by irreducibility. To detail the shift, for large u take $T=\exp(\sqrt{\log u})$, truncate at $\pm T$ and shift from $1+1/\log u$ to $1-c_0/\log T$ with $c_0$ sufficiently small. For each fixed line outside a fixed neighborhood of one the logarithmic derivative throughout this narrow strip is $O(\log^2(2T))$ by the unit zero count, the zero-free region and Hadamard. Any fixed exceptional zero stays to the left for large u. Starting at $1+1/\log T$ and integrating across the strip gives a bound polynomial in $2+|t|$ if one instead uses there the local width $c_0/\log(2+|t|)$ and starts at $1+1/\log(2+|t|)$. Near one use the holomorphic product. The angular exponential in (85) absorbs those polynomial bounds and all derivatives. This proves (150), since the remaining radial factor is $O(\sqrt u\exp(-c_0\sqrt{\log u}))$ and the original tails are negligible. Now $j=p$. Terms with $rl\le\sqrt p$ cost $O(\sqrt p)$ each before dividing by $\varphi(p)$ and allowing divisor powers, since $\sqrt{r/l}\sqrt{rl}=r\le rl$. Larger terms give arbitrarily large log savings after division, up to fixed powers of $\tau(p)$ and $w_p$. Such powers have at most polylogarithmic mean by the ordinary divisor moment bound (or comparison with a fixed higher divisor function). Summing q absolutely proves a total $o(X^2)$, and likewise on the other side.

Consequently, for some fixed $\lambda>0$, enlarged compact $\mathcal K$ and $\delta_0>0$, for every sufficiently large X,
$$
 X^{-2}\sum_{\lambda X\le m\le 2X}\ \sum_{\psi\bmod m}^{*}
                  w_m\|D_\psi\|_{\mathcal K}\ \ge\ \delta_0 .               \tag{151}
$$
Here and below impose $(m,C)=1$. Indeed choose the tail bound less than half the nonzero weighted discrepancy. The remaining $j\le J$ cost a fixed constant times the sum in (151) without normalization, since all the dilations are now fixed. One may take $\lambda=1/J$. For any set of M individual rows its contribution on the left is
$$
                 O_{\mathcal K,\lambda}((M/X^2)^{1/4})                       \tag{152}
$$
by (147) at one and the fourth moment of $w_m$. This proves the required nonconcentration. We next show that most of (151) must come from rows actually carrying low poles.

### 1.47 A filter without a location hypothesis

For $\mathcal K$ write $\omega>0$ for its minimum angle from either real ray. On a fixed vertical strip, at $|t|\ge1$, the bound for the kernel in (84) with $L(s)$ and $r^{1/2-s}$ removed, including any fixed number of compact-variable derivatives, is
$$
                  \ll_{\mathcal K}(1+|t|)^D e^{-\omega |t|}.
$$
This uses the first angular estimate in the proof of (85) before weakening the exponential, and the angular equation for higher derivatives. The conductor powers cancel identically.

Choose $0<b<1/4$, $0<\alpha<\pi/(1+2b)$ and $H_0\ge1$. Insert in (84)
$$
            f(s)=\exp\{-e^{-\alpha H_0}\cos(\alpha(s-1/2))\}.
$$
This is entire, symmetric about $1/2$ and on $-b\le\sigma\le1+b$ satisfies
$$
 |f(s)|\le e^{-c\exp(\alpha(|t|-H_0))},\qquad
 |1-f(s)|\ll \min(1,\exp(\alpha(|t|-H_0))).
$$
Use the two original right lines $1+b$ for the waves in $D_\psi$, with the new factor, to define $D_{\psi,f}$. Under the functional equation this is the difference of the right and left integrals for the same completion. Parity is as in (84). For any $0<\omega'<\min(\omega,\alpha)$ we have
$$
 \left(\sum_{m\asymp X}\sum_{\psi}^{*}
                 \|D_{\psi,f}-D_\psi\|_{\mathcal K}^2\right)^{1/2}
                              \ll X e^{-\omega' H_0}.                      \tag{153}
$$
For the direct wave use absolute convergence and the angular estimate. For the dual expand in smooth dyadic blocks $n\asymp W$. Move **the kernel for a finite block only** to $\sigma=1/4$ if $W\le X^2$, and keep $1+b$ otherwise. There is no gamma pole in this shift. Integrate the angular majorant times $|1-f|$ and apply the primitive large sieve to the block with coefficient $a_n$ or its conjugate times $n^{-it}(n/W)^{-\sigma}$ and the block weight. The bound is
$$
             \ll X^{-1}(W/X^2)^{-\sigma}
                       \sqrt{(X^2+W)W}\ e^{-\omega'H_0}.
$$
Here $|w_{Nm^2}Z|\asymp X^{-2}$ and the angular distance to the real rays is unchanged. The two tails sum geometrically. This proves (153), also with arbitrary fixed derivatives.

For $|t|\le 2(\log X)^2$ the primitive Hecke factors on our fixed Brauer lists twisted by $\psi$ have conductor at most $X^{O(1)}$ and degree bounded. On horizontal lines in this range at distance $\gg1/\log X$ from the ordinates of their nontrivial zeros, and $|t|\ge2$, both the factors and their reciprocals on $[-b,1+b]$ are bounded by
$$
                         \exp(O(\log X\log\log X)).                         \tag{154}
$$
Indeed subtract the logarithmic derivative at $2+it$. Zeros beyond a sufficiently large fixed distance cost $O(\log X)$ in the difference by the inverse-square sum as for (84). For each of $O(\log X)$ nearby zeros the **horizontal integral** of the simple kernel costs $O(\log\log X)$. The remaining gamma and endpoint terms give at most $O(\log X)$. The count follows uniformly from the positive completed sum at $2+it$. Thus we can choose a line in any specified unit interval here for each sign and twist with this bound, using the finite list.

Take $H_0$ large but fixed. If there is no pole up to
$$
                H_0+(\alpha^{-1}+\delta')\log\log X
$$
for fixed $\delta'>0$, close the filtered difference at such heights within the last unit at both ends. There are no completed poles outside the critical strip, including the endpoints. On the horizontal sides (154) is absorbed by $\exp(-c(\log X)^{1+\alpha\delta'})$. The tails of the two right integrals are negligible by absolute convergence with the same filter. This proves $\|D_{\psi,f}\|_{\mathcal K}=O_A(X^{-A})$ there for every A. By (153) and the second moment of $w_m$ the difference on **all rows** in the first mean (151) costs $O(e^{-\omega'H_0})$. Choose this less than $\delta_0/3$ and use (152) on the rows with poles. Taking $\alpha$ sufficiently close to $\pi$, then $\delta'$ sufficiently small, proves (142). All choices are fixed before letting X tend to infinity.

### 1.48 Uniform rectangles under the location premise

We now assume the location premise of §1.30. Enlarge the fixed set of excluded primes to contain all ramified primes in a fixed Brauer decomposition, including the discriminants of its number fields. This is allowed in (151). At every other prime dividing m each local norm in these fields maps units onto units and respects all higher unit conductors, since the extensions are unramified. Thus each fixed inducing line tensored with $\psi$ pulled back by norm has the original local data twisted unramifiedly away from m, and the new ramification at all primes above m. For $m>1$ the new line is nontrivial. The primitive inducing L-functions are given by twisting the **same rational Dirichlet coefficients** by $\psi$, including zero at multiples of the new primes. These facts also follow from induction and the Euler factors. In particular there is no pole of a line at one in this family. Use both signs and either dual where necessary.

For any fixed $A>0$ one can discard $O_A(X^2(\log X)^{-A})$ individual primitive twists of the indicated conductors $m\asymp X$. On each remaining row all the residue integrals in (84) up to heights close to $\pm(\log X)^2$ can be taken on rectangles with
$$
 \begin{split}
 &\Re s=1/2\pm h\text{ on their vertical edges},\qquad
             h=K\log\log X/\log X,\\
 &\text{lengths of the ordinate intervals between } h/2\text{ and }2h,\\
 &|L(s)|\le(\log X)^{C_A}\quad\text{on every edge}.
 \end{split}                                                                 \tag{155}
$$
Here K is fixed depending on A and the list. The union of the intervals has no gaps. Multiplication by the kernel including the radial powers, for Z in a fixed compact set and its fixed derivatives, costs at most a further fixed power of $\log X$ by (84), (85). The same is true when writing the left side by the functional equation, since $m^{O(h)}$ is a power of $\log X$. The other two **outer horizontal** segments back to $-b,1+b$ at the extreme heights contribute $O_D(X^{-D})$ for every D, with or without a multiplier bounded by a fixed power of $\log X$ there and on the tails of the original lines.

Here are details of uniformity. Take a single grid of length h through $|t|\le(\log X)^2+1$ with $O((\log X)^3)$ intervals. At each centre use §1.25 with $\log X$ in place of $\log T$ in V and the threshold. For a fixed inducing line the prime parts are the same polynomials for all twists, with coefficients multiplied by $\psi(p)$ at each prime p. For $k=\lfloor V/8\rfloor$ their kth powers have length $\le X^{1/4}$ and sum of squared coefficients at most $k!(C\log\log X)^k$ as in (87). The primitive large sieve thus bounds the exceptional population at this centre by
$$
             \ll X^2\, k!(C\log\log X)^k/V^{2k}.
$$
Increase K to cover the union of the grid and the finite list with the stated saving. The same K works for every fixed ratio range of m, adjusting constants.

For each surviving row the proof of (88) goes through. In detail the new conductor term in the positive sum is $\frac12\log Q_f=O(\log X)$ and the gamma derivative is $O(\log(2+|t|))$, also at zero for $\sigma\ge1/2$. The endpoint pole term vanishes. Nonpositive trivial zeros in the smoothed derivative identity cost $O(1)$ even when t is small, since the real part stays at least $1/2$. Their multiplicities are bounded by the degree. Absorption at $4h$ and integration thus give (88) with $V=h\log X$. The conductor term is linear and disappears on subtracting the Taylor terms in (89). Local gamma derivatives there stay bounded for small t. This proves (89) uniformly on these disks. Use the horizontal-edge averaging there within $h/8$ of each grid endpoint, for both adjacent intervals and all factors simultaneously. Near the two outer endpoints also require distance $\gg1/\log X$ from each zero ordinate. Indeed only $O(V)$ zeros are close enough by (88), and the excluded subintervals have total length at most a small fraction of h upon choosing the constant small. This proves (155), while (154) on the two outer horizontal segments is dominated by the angular exponential $\exp(-c_{\mathcal K}(\log X)^2)$. Use the same exponential and absolute convergence on the tails. All poles inside the large contour are captured by the rectangles by location. The argument controls whole groups and allows arbitrarily close, multiple or cancelled zeros.

### 1.49 A weighted first moment on a growing radial interval

The second ingredient for (143) uses no location premise. For $m\asymp X$ and $\mathcal K$ as before, any fixed number of Z derivatives is allowed in
$$
 X^{-2}\sum_{m\asymp X}\sum_\psi^{*}
              w_m\|D_\psi(e^R\,\cdot)\|_{\mathcal K}
        \ll_{\mathcal K} (1+|R|)^2,\qquad |R|\le B=\tfrac1{20}\log\log X .   \tag{156}
$$
Only the growth as $R\to+\infty$ of the dual wave is an issue by (147)–(148). Put $u=e^R>1$ and $L=X^2u$. The cruder bound from (147) would be $O(\sqrt u)$, too large for the filter below.

We record two elementary estimates. First, for a Dirichlet polynomial of length $\ll X$ the large sieve holds with the additional weight $w_m^2$ on the squared modulus, still with constant $O(X^2)$ multiplying the coefficient square sum. Write $w_m^2=\sum_{d\mid m} b_d$ with $b_d\ge0$, supported on squarefree d, and $\sum b_d/d<\infty$. For $d\mid m$ the distinct reduced fractions of denominator m in this collection have spacing $\gg d/X^2$ on the circle, since their cross differences are divisible by d. Expand the primitive characters with Gauss sums and extend the resulting nonnegative squares to all characters to apply orthogonality. The factor is $\varphi(m)/m\le1$. The additive large sieve thus costs $\ll X^2/d+X\ll X^2/d$, giving the assertion.

Second, let $P_0\le P\le X$ be larger than all the fixed bad primes. Uniformly for $Y\ge P$,
$$
 \sum_{\substack{n\le Y\\\ell\nmid n\ \forall\text{ primes }\ell\in[P_0,P)}}
          |a_n|^2\ll Y\,\frac{\log P_0}{\log P}.                            \tag{157}
$$
Indeed for the nonnegative multiplicative function g in this sum, expand $\log n$ by the exact prime powers $\ell^j\Vert n$. By $|a_{\ell^j}|\le j+1$ and Chebyshev, $\sum_{\ell^j\le Z}g(\ell^j)j\log\ell\ll Z$. Hence $\sum_{n\le Y}g(n)\log n\ll Y\sum_{k\le Y}g(k)/k$. The last sum is at most the truncated Euler product
$$
                  \ll \log(2Y)\,\log P_0/\log P .
$$
For this use $\sum_{\ell\le y}|a_\ell|^2/\ell=\log\log y+O(1)$ for $y\ge 3$, by fixed-field Chebotarev with its classical error and character orthogonality, or by the pole and positivity in (95) with the prime bound. Higher powers cost $O(1)$ in the logarithm. Split off $n\le\sqrt Y$ by (95) to give (157).

Take dyadic $P_0\asymp u^2$ above all fixed bad primes, and a dyadic $P_1$ with $\log P_1\asymp u^2$ and $P_1>2P_0$, choosing fixed factors as needed. In our range $P_1=X^{o(1)}$. On $n\asymp W$ with $W\ge X^2$ classify n by the first dyadic prime block $[P,2P)$ in $[P_0,P_1)$ containing a divisor. For smaller W, (148) gives the desired bound directly after summation and Cauchy. Write $\omega_P(b)$ for the number of distinct prime divisors of b in this block. Replace $a_n$ on all the classified n by the sum, over these blocks, of the convolutions
$$
       \sum_{\substack{\ell b=n,\ \ell\in[P,2P)\ {\rm prime}\\
                        b\ {\rm avoids}\ [P_0,P)}}
                  a_\ell\,\frac{a_b}{1+\omega_P(b)} .                       \tag{158}
$$
On n with no hit the replacement is zero. The error on these n has square sum $\ll W\log P_0/\log P_1$ by (157). Otherwise let k be the number of distinct hits in the first occupied block. All $\ell\Vert n$ there contribute $a_n/k$ by multiplicativity. For a repeated prime $\ell^j\Vert n$, $j\ge2$, the corresponding discrepancy from $a_n/k$ is at most $C(j+1)|a_{n/\ell^j}|/k$. Cauchy on the at most k summands, (95) and
$$
                    \sum_{\ell\ge P_0}\sum_{j\ge2}(j+1)^2/\ell^j
                       \ll 1/P_0
$$
give total squared error $\ll W/P_0$ on the classified n. The same assertions hold with conjugate coefficients.

To see the size after the smooth weighting, factor out
$$
              A_W=\sqrt{W/L}\,(1+|\log(W/L)|)\exp(-cW/L).
$$
Apply (148) with the new coefficient square sum to the error, using Cauchy with the second moment of $w_m$ to pass to the first mean. The cost after removing $A_W$ is
$$
          \ll \sqrt{1+W/X^2}\,
                 \big((\log P_0/\log P_1)^{1/2}+P_0^{-1/2}\big).
$$
For (158), put b in the fixed enlarged dyadic range $b\asymp W/P$. Separate the smooth function of $\ell b/W$ by Mellin inversion as in (148). At each frequency we now have a product of two Dirichlet polynomials. In Cauchy put the **full** factor $w_m$ on the short one and apply the first estimate of this section, using $\sum_{P\le\ell<2P}|a_\ell|^2\ll P/\log P$ over primes. On the other use the ordinary primitive large sieve of length $\ll W/P$ with (157), which applies since $P\le P_1=X^{o(1)}$. The weights $1/(1+\omega_P(b))$ are bounded by one. Thus the normalized cost after removing $A_W$ is
$$
 \ll
  \frac1{X^2\sqrt W}\,
           X\sqrt{\frac P{\log P}}\,
        \sqrt{(X^2+W/P)\frac WP\frac{\log P_0}{\log P}}
   =\frac{\sqrt{\log P_0}}{\log P}
                  \sqrt{1+\frac W{PX^2}}.                                  \tag{159}
$$
The phases from Mellin inversion cost nothing here. The integrated smooth majorant and all Z derivatives were included in $A_W$, with c decreased if needed. Since $W/X^2=u W/L$ and $P_0\gg u^2$, the two displayed costs, summed over the dyadic P where applicable, are
$$
              \ll(1+\log u)^{3/2}(1+W/L)^{1/2}.
$$
Here $\sum_{P_0\le P<P_1,\ P\ {\rm dyadic}}1/\log P\ll1+\log u$. Summing with $A_W$ over W proves (156). It matters that this is a first mean and that the primitive twists run over a full range of moduli.

### 1.50 Capturing a pole below a fixed height

Take a real Schwartz function K of integral one with smooth Fourier transform of compact support, and dilate it once as an approximate identity. We can take it even and nonnegative by using the absolute square of another such band-limited function, then normalizing. With the convention $e^{-itR}$ denote its resulting Fourier support bound by $H_0$. This use of K is independent of the constant in (155). We will choose $H\ge 4H_0+4$ sufficiently large and fixed. With B as in (156) put
$$
 \begin{split}
  n&=\lfloor HB/100\rfloor,\qquad
   b_n(R)=(1-(R/B)^2)_+^n,\\
  S_\psi(Z)&=\int K(R)b_n(R)D_\psi(e^R Z)\,dR,\qquad
  g(s)=\int K(R)b_n(R)e^{(1/2-s)R}\,dR .
 \end{split}                                                                 \tag{160}
$$
Here $n\ge1$ for all sufficiently large X. Choose the dilation so that
$$
       X^{-2}\sum_{m\asymp X}\sum_\psi^{*}w_m
                      \|S_\psi-D_\psi\|_{\mathcal K}<\delta_0/3               \tag{161}
$$
on the range (151), eventually for **every fixed** choice of H as above. Indeed the mean of $\|D_\psi(e^R\,\cdot)-D_\psi\|_{\mathcal K}$ is $O(|R|)$ for $|R|\le1$ by (147) with one more derivative on an enlarged compact set. Otherwise on the support use (156). The integral of these bounds against the dilated absolute kernel can be made arbitrarily small. Also $0\le b_n\le1$ and $b_n(R)\to1$ for fixed R since $n/B^2\to0$. Thus the mass discrepancy tends to zero by dominated convergence and (147).

In the difference of the right and left lines of (84), (160) inserts exactly $g(s)$. This follows directly by integration at $e^R Z$ since the left line accounts for the second wave there. The multiplier has modulus $\ll_K e^{2B}$ on $[-b,1+b]$. On $|\sigma-1/2|\le h$ as in (155), for $|t|\ge H/2$,
$$
                           |g(s)|\ll_K B e^{-c_1 HB}                         \tag{162}
$$
with absolute $c_1>0$. Indeed separate K by Fourier inversion. For the transform of $b_n$ the frequency now has modulus at least $H/4$. Integrate by parts n times using the whole complex exponent. The boundary terms vanish and the $L^1$ norm of the nth derivative is $\le 2B(4n/B)^n$ by the binomial expansion on $[-B,B]$. Since $hB=o(1)$, this costs
$$
                    2B e^{hB} (16 n/(HB))^n ,
$$
which proves (162).

Use (155) with a fixed A, say 12. If a surviving twist has no pole up to height H, every occupied rectangle has $|t|\ge H/2$ throughout its boundary. Enclose all such packets and apply (162). The sum of their boundary lengths is $O((\log X)^2)$, and the analytic integrand and derivatives before insertion cost at most a fixed power of $\log X$ there by (155). Since $B=(\log\log X)/20$ we may now fix H so large that $\|S_\psi\|_{\mathcal K}=o(1)$ on these twists. The remote segments and tails remain negligible. The discarded rows and the rows with low poles can be priced on the **original** $D_\psi$ by (152). Thus (151) and (161) force at least $cX^2$ twists carrying a low pole, giving (143).

One quantitative refinement follows by the same proof. Fix any D. Increase H if necessary to make the high-packet total $O((\log X)^{-D-1})$. A positive proportion of rows then have a sum of the compact norms of their individual **filtered packet integrals below the cutoff** bounded below by a positive constant. To see this, on rows with small such sum bound $D_\psi$ by that sum plus the high tail plus the approximation error in (161). Price the remaining original rows by (152). One can assign a packet to the low portion if it meets $[-H,H]$ and enlarge the final cap by one. The assertion is on sums over packets. Cancellation of very close principal parts within a packet has already been allowed.

### 1.51 What almost every prime must carry

**PROVED-FULL [theorem | unchecked | class].** In §1.44, with no matching form, fix $\delta>0$. For a set of primes p of relative density one the number of nonprincipal twists at p with a pole at absolute height at most
$$
       (3/\pi+\delta)\log\log p\quad\text{in ZFC},\qquad
       (2/\pi+\delta)\log\log p\quad\text{under the location premise}          \tag{163}
$$
is at least $p/(\log p)^{5+\delta}$. No saving on the original untwisted member is assumed. More precisely the proportion with count at most $\epsilon p/(\log p)^5$ in $[X,2X]$ has upper limit tending to zero as $\epsilon\downarrow0$. The two assertions refer to the respective height cutoffs, possibly with different sets of primes.

Suppose to the contrary that on an unbounded sequence of dyadic-size blocks there are $\gg X/\log X$ primes with only $o(p/(\log p)^5)$ such twists, uniformly along the sequence. This is exactly the contrary subsequence needed for the quantitative statement. Restrict the primes to one fixed unit class s modulo N and one fixed sufficiently short interval of ratios $p/X$ in $[1,2]$, retaining positive relative mass. Call the retained set S. The interval length will depend only on $\delta$.

First fix any $\gamma\in\Gamma_1(N)$ with $c\ne0$ and suppose two subsets $P,Q\subset S$ of size $\gg X/\log X$ have $q=dp\bmod |c|$ identically on $P\times Q$. It suffices that this holds on a subsequence. For distinct pairs use (144)–(146). Each principal term is $o(1)$ uniformly by (150) and the three terms at a prime in (146). To control the others choose an open disk of z with compact closure in the upper half-plane such that **both** arguments in (145) have angle at least $\pi/2-\epsilon_1$ from either real ray, for $\epsilon_1>0$ as small as needed. Indeed take $t=cz+d$ close to $1+i\,\mathrm{sgn}(c)\tau$ for small fixed $\tau>0$, and $|q/p-1|$ sufficiently small in terms of $\tau,\epsilon_1$. The two real-to-imaginary ratios are then bounded by $O(\tau+|q/p-1|/\tau)$ up to a small perturbation. This works for either sign of c and a single initial interval length independent of the matrix. Compact sets for the arguments may depend on the fixed matrix.

For the exceptional twists, those carrying a low pole, the total number on these primes is $M=o(X^2/(\log X)^6)$. At the p end of (144) the coefficient is bounded by $O(X^{-1/2})$ and the q dependence before the amplitude is $\psi(q)$ up to a fixed phase for each row. For any subset $Q'\subset Q$,
$$
          \sum_{p\in P}\ \sum_{\psi\bmod p,\ \psi\ne1}
              \left|\sum_{q\in Q'}\psi(q)\right|^4
                                     \ll X^4/(\log X)^2 .                   \tag{164}
$$
Square inside and apply the primitive large sieve to products of two primes of Q. The coefficient square sum is at most $2|Q|^2$. Exclusion of $q=p$ is automatic by the character. For amplitudes depending on $q/X$ use the fundamental theorem of calculus on the common short interval, taking $Q'=Q$ or $Q'=\{q\in Q:q/X\ge y\}$ at the integration variable y. The amplitude and its derivative are bounded by the same compact norm of $D_\psi$ for each row. Thus Hölder with (147), (164) and the indicator of the M rows bounds the contribution in the **sum over pairs** by
$$
             \ll X^{-1/2} X (X/\sqrt{\log X}) M^{1/4}
                                      =o(X^2/(\log X)^2).
$$
This is uniform on the open disk. At the other end interchange p and q, using the phase $\psi(-p/c)$ and varying $p/X$.

For the remaining twists first bound the aggregate $\ell^2$ norm of the compact norms. Use (153) with $H_0=(2/\pi+\epsilon_2)\log\log X$ and $\omega'$ so close to $\pi/2$ that $\omega'(2/\pi+\epsilon_2)>1$. Take $\epsilon_2$ small compared with $\delta$ and then $\epsilon_1$ sufficiently small. This costs $o(X/\log X)$. For the filtered part in ZFC, (154) and §1.47 give arbitrary savings with $\alpha$ sufficiently close to $\pi$, since $2/\pi+\epsilon_2+\alpha^{-1}<3/\pi+\delta$. With location use (155) and discard at most $O(X^2/(\log X)^{12})$ additional twists, which can be included in the preceding M. The occupied rectangles are now all above $H_0+(\delta-\epsilon_2)\log\log X-O(1)$ in absolute height. On them $|f|$ is smaller than every negative power of $\log X$, absorbing (155) and the total lengths. The respective ceilings at p are valid since $p\ge X$. This again gives aggregate norm $o(X/\log X)$.

Integrate the squares for these remaining sums over the z disk with hyperbolic measure. For fixed p and varying q change variables to $Z_p$ and extend each integral to the same enlarged compact set **before** summing q. Each label $q/c\bmod p$ occurs a bounded number of times, so Parseval on the units bounds the sum over q by a constant times the sum of the squared compact norms over the retained characters at p, using $p/(p-1)\ll1$. At the other end $z\mapsto Z_q$ is also an isometry and the same bound holds with the other labels. Thus the $L^2$ norm of the average over pairs costs at most $O(\log X/X)$ times the aggregate norm, giving $o(1)$. The left side of (144) is independent of the pair. It vanishes on this disk, hence identically by real analyticity.

Finally pass to a subsequence with limiting relative masses of S in each fixed residue cell, normalized within S. We have proved invariance under $U_N$ by taking $P=Q=S$. For all primes B away from N except a set of convergent reciprocal sum, **every** unit cell modulo B has positive limiting mass. Otherwise for any finite list of exceptional B one missing cell at each would force the relative mass of S among the primes in its initial progression to be at most $\prod_B(1-1/(B-1))$, by the Chinese remainder theorem and the prime number theorem in fixed progressions. A missing cell at two is already impossible. The product must be bounded below by a fixed positive constant, proving the assertion.

For any $\gamma$ as above write $c=N c'$. If $a\ne0$ choose a prime $B\equiv c'\bmod |a|$ with the full cell property and $B\nmid N$. This is possible by $(c',a)=1$ and Dirichlet's theorem on reciprocal sums. Left multiply $\gamma$ by $U_N^{(B-c')/a}$ to make the lower left entry NB. The lower right entry $d'$ is still 1 modulo N and is a unit modulo B. Take a unit cell modulo B for P and its $d'$ multiple for Q. They have the required sizes and congruence by the fixed class modulo N. We have proved invariance for the product, hence for $\gamma$. If $a=0$ then $N=1$ and the upper and lower translations generate the group. The case $c=0$ already follows from periodicity modulo sign. Now apply (110) and §1.27. This contradiction proves (163), first in the block form and then in relative density by summing dyadic blocks.

### 1.52 Finite controls on the new population argument

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [conductor program](scripts/population_r10.py) and [receipt](population_r10.json) test (144)–(146), the elementary arithmetic of (156)–(159) and the derivative calculation in (162).

* At $1\le M\le20$ and $M=24,25,27,28,30,32,36,40,45,48$ enumerate every unit character by subgroup extension and check its conductor by descent. There are 278 characters including 129 imprimitive, 76 with primitive conductor divisible by four and 39 with $(m,M/m)>1$. Reduce in the exact cyclotomic ring for every frequency modulo M. Among 6931 comparisons, flipping the reduced character phase changes 1940 and dropping all $r<j$ in the Gauss identity changes 1156. The primitive Gauss pair is checked as well.
* Two formal roots at every prime give a second test in a cyclic group ring, separating the square classes in $\sqrt{r/l}$. All 278 reversals hold. Omitting the determinant changes 128. After multiplying by the wave normalization the 3812 selected frequency coefficients agree, including overlapping prime powers. Retaining just $l=1$ changes 904.
* Exact integral matrices give both labels and the same projective map on 29,376 pairs at eight levels, 3632 pairs with both entries composite and half the tests at negative c. A wrong dual translation changes all 58,752 separate maps. The spacing and totient tests use 50,856 adjacent gaps with wraparound across five size ranges, restricting denominators to multiples of each d.
* Six choices of the lower block, all $n\le32768$, and $a_n=\tau(n)$ test (158). Of 196,608 cases, 104,463 have no hit, 76,255 have only simple primes in the chosen block and 15,890 have a repeat there. The exact error is nonzero in 15,073. The local Cauchy bound used in the proof holds in every case. Removing the denominator in (158) changes the comparison with $a_n$ to a failure on 22,731 of the classified cases. Endpoint and derivative tests for (160) use all orders 1 through 24.

These are finite algebraic checks. No numerical zero test, no estimate for arbitrary moduli, no proof of location and no observed positive proportion of actual Artin poles is claimed. The conclusions (142), (143) and (163) are implications from failure of matching, as specified there.

### 1.53 Forcing poles in any prescribed open interval

**PROVED-FULL [implication | unchecked | class].** Here is a strengthening of (143) relevant to the exact signed orders in [Artin](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51) and [Dedekind](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23). Use the scalar doublet of §1.23 and the **all-twist top-field ERH** of §1.30. Suppose there is no matching cuspidal representation. For **each nonempty open interval** $I\subset\mathbb R$ and any fixed finite list of additional primes to exclude, there are $c_I,\lambda_I>0$ such that for all sufficiently large Y,
$$
 \#\{(m,\psi):\lambda_I Y\le m\le Y,\ (m,N)=1,\
     \psi\bmod m\text{ primitive},\
     L(s,\rho\otimes\psi)\text{ has a pole with }\Im s\in I\}
                                 \ \ge\ c_I Y^2 .                            \tag{165}
$$
Here m also avoids the excluded primes. The constants may depend on the input and exclusions. The interval is chosen **before** Y. One may choose a very short interval far up **either** end. There is no lower bound imposed on pole separation, order or residue.

Thus for the two binary doublets in §1.29 it would suffice, separately for each, to find **one** open interval on which the number of primitive twists up to Y with a negative order has liminf zero after division by $Y^2$. It is equivalent to use (102) with one smooth nonnegative cutoff supported in that interval and positive on some open subinterval. Indeed the reference multiplicity is positive whenever a signed order occurs. Take the prime limit first, separately at each conductor. An interval upper bound of this kind is still open. No claim of simultaneous poles in different intervals for one twist follows from (165).

The proof uses a different consequence of the imprimitive formula. Almost no poles in a prescribed interval would imply equality of two frequency-filtered waves. One is evaluated on ordinary horocycles. The other is the projection of the dual wave onto a congruence quotient from the opposite cusp. We show equality forces the projection to preserve the **full norm**, including the exact normalization in both cusp coordinates. Then even one such frequency band transfers all Hecke equations to the quotient. In particular the argument does not presume that any weak limit of a wave gives an automorphic eigenvector.

Put $M$ equal to a fixed multiple of N divisible by the extra primes and by the ramified primes of the fixed inducing data. We now exclude all its prime factors from the variable moduli. Assume by contradiction an unbounded sequence of Y with only $o(Y^2)$ of the twists in (165) up to Y, without a lower cutoff. This suffices since there are at most $\lambda^2 Y^2+O(Y)$ twists up to $\lambda Y$. Choose a nonzero Schwartz function K on the real line with smooth Fourier transform
$$
                          \widehat K(t)=\int K(R)e^{-itR}dR
$$
compactly supported inside I. We allow a complex kernel so the interval can have either sign. All uses of §1.48 are at fixed ratios and all extra prime restrictions there hold by our choice of M.

### 1.54 The radial interval needed for a narrow frequency band

In (156) one may take
$$
                        |R|\le C\log\log X                                  \tag{166}
$$
for **any fixed C**, under the location premise. We give the additional argument since a fixed small C in (162) would leave a minimum band width.

Only $\tfrac1{20}\log\log X\le R\le C\log\log X$ needs attention, by (147) on the negative side. As before let $u=e^R$, $L=X^2u$. For $W<X^2$ sum (148). For $W\ge X^2$ we can restrict to $W\le X^{2+1/16}$ by the exponential tail in (148). Use (158) with $P_0\asymp u^2$ dyadic and now $P_1\asymp X^{1/4}$ dyadic. The estimate for repeated primes is unchanged. The sum of (159) is still sufficient since $\log\log X\ll R$ in this range.

For n with no hit in $[P_0,P_1)$ there are two cases.

* If every prime divisor is below $P_0\ll(\log X)^{2C}$, apply Rankin's elementary inequality to the square sum. With $0<\xi<\min(1/4,1/(8C+8))$ it is
$$
     \ll W^{1-\xi}\prod_{p<P_0}\sum_{j\ge0}
                    |a_{p^j}|^2p^{-j(1-\xi)}
           \ll W^{1-\xi}\exp(O_C(1+P_0^\xi)) .
$$
This is more than adequate in (148).
* Otherwise single out **all** primes $\ell\ge P_1$ dividing n with denominator $1+\#\{p\ge P_1:p\mid b\}$ on $b=n/\ell$ in (158), still requiring b to avoid $[P_0,P_1)$. The repeated-prime squared error is $\ll W/P_1$ by exactly the same proof. Use a smooth dyadic partition of $\ell$ with scale P, keeping the lower restriction at $P_1$. As before $b\asymp W/P$ within fixed factors. Scales with $P\ll X^2$ can be handled by two large sieves. For the weight $w_m$ put it on the b polynomial if P exceeds X and $W/P\ll X$. If both lengths exceed X, the following elementary extension also works. With length Z the weighted sieve in §1.49 costs
$$
                       \ll X^2+Z(\log X)^{O(1)}
$$
by summing $b_d$ there up to $2X$. Thus it suffices to put the weight on the shorter factor, whose length is $O(\sqrt W)\ll X^{1+1/32}$.

More explicitly, for $P_1/2\le P\le X^2$ put $V=\max(2,W/P)$ and use (157) on b up to a fixed multiple of V, cutting the omitted interval at $\min(P_1,V)$ or taking the trivial bound when $V\le P_0$. After removing $A_W$ as in §1.49 the cost at P is
$$
    \ll \frac1{\sqrt{\log X}}
        \min\left(1,\sqrt{\frac{\log P_0}{\log\min(P_1,V)}}\right).
$$
Indeed both lengths are $O(X^2)$, since $W/P_1\ll X^{2+1/16-1/4}$, and $\log P\asymp\log X$. If a dyadic partition overlaps the initial boundary, one can start at a fixed fraction of $P_1$ instead. Summing for $V\ge P_1$ costs $O(\sqrt{\log P_0})$. Below $P_1$ sum the inverse square roots of the dyadic indices of V to obtain the same bound.

At $P>X^2$ the prime factor is long. For a smooth amplitude f supported in a fixed compact subinterval of $(0,\infty)$ and either dual, we have uniformly
$$
       \left|\sum_{\ell\ \mathrm{prime}} a_\ell\psi(\ell)
                         f(\ell/P)\ell^{it}\right|
                    \ll_f \sqrt P(1+|t|)^D,\qquad P>X^2.                    \tag{167}
$$
Here and below the dual uses conjugates of the displayed coefficients and character, with t allowed either sign. To verify (167) apply Mellin inversion to the twisted logarithmic derivative with amplitude $f(v)v^{it}\log P/\log(Pv)$. Its Mellin transform on fixed strips decreases as any inverse power at a cost polynomial in $1+|t|$, uniformly for large P. Moving to $-1/4$ gives a sum over the Hecke zeros from the fixed Brauer lists. Each line is nontrivial, the nontrivial zeros are on $1/2$ and there are $O(\log(X(2+|\gamma|)))$ per unit interval, by §1.48. The possible terms at zero have bounded multiplicity. The integrals on the new line are bounded by the functional equation and absolute convergence on the reflected line, with the usual logarithm of conductor and height. Close on heights avoiding zeros as in §1.24. This costs $O_f(\sqrt P(1+|t|)^D\log(XP))$ before dividing by $\log P$. Prime powers of exponent at least two cost $O_f(\sqrt P\log P)$ there by the bounded-degree coefficients. Division proves (167).

Use (167) after the same Mellin separation of the product weight in (158), retaining the smooth factor on the prime. Apply Cauchy with the totient second moment and the ordinary sieve to the b factor of length $O(W/P)\ll X^{1/16}$. The cost after removing $A_W$ is $O(1)$ per such scale. The polynomial frequency loss in (167) is absorbed by extra fixed derivatives in the Mellin majorant. There are only $O(1+\log_+(W/X^2))$ such scales. Summing W with $A_W$ proves (166) with the bound of (156), with constants allowed to depend on C.

### 1.55 From primitive poles to filtered identities at boundary labels

Denote by $I_0$ the compact support of $\widehat K$. Suppose for a block $m\asymp X$ the number of primitive twists with any pole in I is $o(X^2)$. Choose $0<\delta<1$ smaller than half the distance of $I_0$ to the complement of I. In (160) take $B=C\log\log X$ and $n=\lfloor \delta B/100\rfloor$, with our new K. Use (155), say with $A=12$. On any occupied rectangle of any surviving row with no pole in I the distance from t to $I_0$ is at least $\delta$. The integration by parts in (162) therefore gives $O_K(B\exp(-c\delta B))$. Choose C sufficiently large, depending only on the interval, kernel and the fixed data, to beat (155), including all lengths. On the outer segments and tails the polynomial logarithmic multiplier bound still suffices. Thus the filtered discrepancies tend to zero on these rows. The remaining $o(X^2)$ rows contribute $o(1)$ in the weighted first mean. Indeed truncate to $|R|\le A_0$ for fixed $A_0$, use (147) and Hölder there as in (152), and then use (166) and the Schwartz tail of K. Since $b_n(R)\to1$ uniformly on fixed compact sets, this proves
$$
 \lim_{A_0\to\infty}\limsup_{X\to\infty}
 X^{-2}\sum_{m\asymp X}\sum_\psi^* w_m
  \left\|\int_{-A_0}^{A_0}K(R)D_\psi(e^R\,\cdot)\,dR\right\|_{\mathcal K}=0.
                                                                            \tag{168}
$$
We may equally use a smooth truncation. The modulus exclusions from §1.53 remain in force.

For an integer $p\ge1$ prime to M, use $P_{p,a}$ as in §1.45. The label variable x is periodic of period one. For $s\in\mathbb R$, $0<\theta<\pi$ set $Z=e^{s+i\theta}$. In each block $X\le p<2X$ consider the nonconstant Fourier coefficients
$$
      C_{X,k}(Z)=\sum_p p^{-2}\sum_{a\bmod p}^{\times}
                              \mathrm e(-ka/p)P_{p,a}(Z),\qquad k\ne0.       \tag{169}
$$
Subintervals of the block are allowed in the estimates. We need both a limiting bound on many coefficients and an identity for each fixed one.

For $D\ge1$ fixed and s in a fixed compact range, uniformly on any fixed closed angular subinterval of $(0,\pi)$, one has
$$
   \limsup_{X\to\infty}\left(\sum_{1\le |k|\le D}|C_{X,k}(Z)|^2\right)^{1/2}
                         \ll (1+|s|+\log(2D))^2 .                           \tag{170}
$$
The constant is independent of D and s. The proof gives the bound on any unit interval of s with its maximum $|s|$ on the right. For clarity we detail how this follows without estimating D terms separately.

If $A_\psi=\sum_{1\le k\le D} c_k\psi(k)$ with $\sum|c_k|^2\le1$, insert $|A_\psi|$ into the mean in (156) **in the limit of fixed D and R and increasing conductor**. The bound becomes $O((1+|R|+\log(2D))^2)$. Conjugated characters, negative indices and either dual are allowed since conjugating a polynomial changes neither its modulus nor the coefficient norm, and the two signs can be separated. In all Cauchy estimates with a single wave use the weighted short sieve on $A_\psi$. For the bilinear estimate take $P_0\asymp(2D+2)u^2$ above the fixed bad primes for $u=e^R>1$, and $\log P_1\asymp (2D+2)u^2$. These are fixed as the moduli grow. Put $A_\psi$ with $w_m$ on the short prime polynomial in (159), using the correct conjugation. Every product $\ell k$ on it is unique since $\ell>D$. Its squared coefficient sum therefore retains the same upper bound and the length is eventually below X. The no-hit and repeated-prime bounds and the dyadic sum of (159) have the stated cost. For $R\le0$ use (147) as X grows. These bounds are uniform in a fixed compact interval of R, since one can use the same dyadic thresholds within each unit interval.

Write $p=mj$ in (146). The second Gauss factor, from the label, is
$$
 \sum_{a\bmod p}^{\times}\psi(a)\mathrm e(-ka/p)
        =\tau(\psi)\sum_{d\mid j,\ d\mid k}
                    \mu(j/d)\psi(j/d)d\bar\psi(-k/d).                       \tag{171}
$$
Pair (169) with arbitrary coefficients of unit Euclidean norm in $1\le|k|\le D$. The Gauss product has modulus m. At a fixed j, after taking the mean at scale $X/j$, the total weight before the d sum and the dilations is at most a fixed multiple of $w_j j^{-3}$, retaining $w_m$ inside. For each d the surviving polynomial in $k/d$ has coefficient norm at most one. Thus the limsup of the contribution is
$$
    \ll_\epsilon j^{-3/2+\epsilon}
              (1+|s|+\log(2D)+\log(2j))^2 .
$$
Here the d sum costs at most $j\tau(j)$ and each coefficient before a dilation in (146) costs at most $\sqrt j\,\tau(j)$. For the tail **before taking limits** use instead $d\le D$, a trivial bound for this fixed polynomial and (147) at scale $X/j$. With $\sqrt{r/l}$ the wave bound costs $O_s(j)$ aside from the number of rows in the normalized mean, giving $O_{D,s,\epsilon}(j^{-2+\epsilon})$. This includes $m=1$ using (147) with $X/j\ge1/2$. This summable domination proves (170).

To pass (168) through (169), take any sequence of blocks where for every fixed j the bad twists with $p=mj$ are $o((X/j)^2)$. Here one can use (168) on the restricted sets of m by its identical proof. For fixed k the coefficients (169) are locally bounded, also with any fixed number of s and angular derivatives, by the preceding estimates. Take a locally convergent subsequence for each k, and also for each fixed j contribution. Every fixed j limit is killed by convolution in s with K by (168), applied to finitely many dilations. The displayed $j^{-3/2+\epsilon}$ bound with its polynomial log factors permits summation **after** taking these limits, even in the integral over R. The bound $O_{D,s,\epsilon}(j^{-2+\epsilon})$ gives equality with the full limit on compacts. Hence every such limit $C_k$ satisfies
$$
                 \int_{\mathbb R} K(R) C_k(e^{R}Z)\,dR=0 \quad(k\ne0).        \tag{172}
$$
This argument avoids a uniform tail in the dilation parameter at finite X.

We shall use a logarithmic average. Choose $L=L(Y)\to\infty$ sufficiently slowly on the contrary sequence and sum (169) over $Y e^{-L}\le p<Y$, dividing by $A_M L$, where
$$
             A_M=\frac6{\pi^2}\prod_{\ell\mid M}(1+1/\ell)^{-1}
                  \quad\text{over primes }\ell .
$$
Take L an integer multiple of $\log 2$ with $Ye^{-L}\to\infty$ and the exceptional count up to Y equal to $o(Y^2 e^{-2L})$. Then the preceding argument applies to this average and yields (170) and (172) for its limits, with a change of constant in (170). Indeed each fixed j has vanishing exceptional proportion uniformly on the included blocks, and each of the estimates applies to every sequence of such blocks. The normalization uses
$$
  (A_M L)^{-1}\sum_{\substack{Ye^{-L}\le p<Y\\(p,M)=1}}p^{-2}
                 \sum_{a\in\mathbb Z,\ (a,p)=1}\delta_{a/p}
                       \ \longrightarrow\ dx                               \tag{173}
$$
locally weakly. This follows by Möbius inversion for the reduced fractions and the mean of $\mathbf1_{(p,M)=1}\varphi(p)/p$, which is $A_M$. For example the discrepancy on a fixed bounded interval at each p before the factor $p^{-2}$ is $O(\tau(p))$.

### 1.56 The opposite cusp and the exact norm of the projection

Let $G=\mathrm{PSL}_2(\mathbb R)$, $\Gamma=\Gamma_0(M)$ modulo sign and use $\omega(\gamma)=\Delta(d_\gamma)$ pulled back to this level. Write $n_x z=z+x$, $a_s z=e^s z$, $S z=-1/z$, and $h=M/N$. Use Haar measure with unit rotation mass, $d g=d\mu_{\mathbb H}\,d k$. Its quotient volume is $V=\pi M\prod_{\ell\mid M}(1+1/\ell)/3$, so $A_M=2M/(\pi V)$. Our norm on the quotient uses **probability** Haar measure.

We use the usual equidistribution of expanding closed horocycles. Specifically $n_x a_{-t}$ with $0\le x<1$ and $w_N n_u a_{-t}$ with $0\le u<h$ each give probability Haar in the limit $t\to+\infty$, with normalized uniform parameters. The second period follows by conjugating the lower translation at level M. For compact smooth tests this also follows immediately from mixing on the finite-volume quotient. Thicken the starting periodic orbit by a small smooth density in the diagonal and opposite unipotent directions on the right. After translation by $a_{-t}$ the extra displacement is uniformly small by conjugation, the lower unipotent contracting. Apply mixing to the thickening, then decrease its support. Fixed right translates of these orbits have the same limit.

Let $I_Y=[2\log Y-2L,2\log Y]$, and write $\mathbb E_Y$ for the normalized integral over $0\le u<h$, $t\in I_Y$. Put
$$
       g_{u,t}=w_N n_u a_{-t},\qquad
       W(u,t)=\varepsilon F^\vee(u+i e^{-t}).
$$
By (95) the squared means of W are uniformly bounded. After a subsequence there exists H in the character space $L^2(\Gamma\backslash G,\omega)$ such that for every smooth compactly supported section f,
$$
        \lim_Y\mathbb E_Y W(u,t)\overline{f(g_{u,t})}
                                    =\langle H,f\rangle.                    \tag{174}
$$
Indeed take a diagonal subsequence on a countable dense family of tests with approximation on compact supports, use equidistribution on $|f|^2$ and apply Cauchy and Riesz. The character is trivial on the stabilizing lower translation, so the lifted test along this orbit has period h.

Here is the identification of H with the second term of (169). A frame with endpoint x and base point $z=x+Z$, $Z=e^{s+i\theta}$, is uniquely
$$
   g(x,s,\theta)=n_x a_s b_\theta,\qquad
           b_\theta=S n_{-\cos\theta}a_{\log\sin\theta}.
$$
Indeed $g\infty=x$ and $gi=z$. In this chart, missing a set of measure zero,
$$
        dg=d\mu_{\mathbb H}(z)\frac{\Im z}{\pi|z-x|^2}\,dx
                         =\frac{e^{-s}}{\pi\sin\theta}\,dx\,ds\,d\theta .    \tag{175}
$$
The first factor in x is the image of uniform rotation measure at z, as seen by taking the tangent of the rotation angle at i and translating and scaling.

At the atom $x=a/p$ in (173) lift the row $(p,-a)$ to $\gamma\in\Gamma$. Such lifts exist since $(p,Ma)=1$ and are unique modulo left multiplication by the lower translations of level M. Write the lower left entry as $-Nb$. Then
$$
 \begin{split}
     w_N\gamma z&=b/p-1/(Np^2 Z)=u+iv,\qquad v=\sin\theta/(Np^2 e^s),\\
     \gamma g(x,s,\theta)&=g_{u,t},\qquad t=-\log v,\\
     \Delta(p)&=\overline{\omega(\gamma)},\qquad
      p^{-2}d\mu_{\mathbb H}(z)\frac{\Im z}{\pi|z-x|^2}
                                              =(N/\pi)\,du\,dt .
 \end{split}                                                                 \tag{176}
$$
The second line follows by the same two points defining the frame. The determinant gives $Nab=-1\bmod p$. Thus the second term of $P_{p,a}(Z)$ before subtraction is exactly $\overline{\omega(\gamma)}W(u,t)$.

In (175) substitute the sampling measure (173) for dx. Integrate the second wave against the conjugate of a smooth test J compactly supported in the chart. Use (176) and unfold the lower translations to $0\le u<h$, summing over all $\gamma\in\Gamma$. The cutoff on p may be replaced by $t\in I_Y$ since
$$
                           t=2\log p+\log N+s-\log\sin\theta.
$$
On this compact test the shift is bounded. The endpoint errors are $O_J(1/L)$ by (95) and the bounded overlap of translates of a compact set in G. There are no missing lifts with first entry zero on this chart, since those give endpoint infinity. The resulting expression is
$$
       V\,\mathbb E_Y W(u,t)\overline{J_\omega(g_{u,t})}+o(1),\qquad
       J_\omega(g)=\sum_{\gamma\in\Gamma}\omega(\gamma)J(\gamma^{-1}g),
$$
because $2Nh/(\pi A_M)=V$. This tends by (174) to $\int_G H(g)\overline{J(g)}\,dg$, now using the equivariant lift of H. In particular the weak limit of the second wave in the full frame chart is H, with no scalar loss. The first wave has limit $F(x+Z)$ by (173).

For $k\ne0$ this gives, with equality of locally integrable functions of $s,\theta$,
$$
   C_k(Z)=\int_0^1 \mathrm e(-kx)
                   \big(F(x+Z)-H(g(x,s,\theta))\big)\,dx.                   \tag{177}
$$
To pass from the chart to the period use a smooth partition of unity under integral translations of x. The automorphic multiplier on this translation is one. The smooth positive Jacobian in (175) can be divided out on compact tests. We use the locally convergent subsequences from §1.55. No values of an arbitrary $L^2$ representative on a single specified horocycle are needed.

### 1.57 Comparing a single band on the two sides

For the direct wave define
$$
 \begin{split}
    F_{K,\theta}(x,s)&=\int K(R)F(x+e^{s+R+i\theta})\,dR,\\
    H_{K,\theta}(g)&=\int K(R)H(g b_\theta^{-1}a_R b_\theta)\,dR .
 \end{split}                                                                 \tag{178}
$$
The first integral exists in the period $L^2$ by (95), the second in quotient $L^2$ by unitarity. Let $c_a>0$ be the constant c in (95). For the first wave as $s\to-\infty$, the squared norm over x tends to
$$
 \begin{split}
  c(K,\theta)&=\frac{c_a}{4}\sum_{\pm}
                \int_{\mathbb R}\left|\int K(R)q^\pm_\theta(v+R)dR\right|^2 dv,\\
  q^\pm_\theta(v)&=\sqrt{e^v\sin\theta}\ K_0(2\pi e^v\sin\theta)
                                         \mathrm e(\pm e^v\cos\theta).
 \end{split}                                                                 \tag{179}
$$
Indeed each frequency $\pm n$ has coefficient $a_n/(2\sqrt n)$ times the indicated convolution at $v=\log n+s$, up to a unit sign. The convolutions decrease faster than any inverse power of $1+|v|$ uniformly on closed angular subintervals. By (95) the measures $\sum_{n\ge1}|a_n|^2 n^{-1}\delta_{\log n+s}$ have bounded mass on each unit interval and converge locally weakly to $c_a\,dv$. This also proves that for $-s\in[A,A+1]$ retaining just
$$
                     1\le |k|\le D_A=\lceil e^{2A}\rceil
$$
has the same limit as $A\to\infty$.

We claim
$$
                     c(K,\pi/2)\le \|H_{K,\pi/2}\|_2^2 .                     \tag{180}
$$
There are two issues here. The area measure sees all angular variables whereas a specified axis has measure zero. Also large positive R in (178) can move a shrinking horocycle very far into a cusp.

For the first issue fix a closed angular interval J in $(0,\pi)$ of positive length. On $0\le x\le1$, $A\le t\le A+1$ and $\theta\in J$ take the product measure $dx\,dt\,d\theta/|J|$. For any square-integrable equivariant f and any $A'\ge0$,
$$
 \int_J\int_{A'}^{A'+1}\int_0^1 |f(n_x a_{-t} b_\theta)|^2
                                  dx\,dt\,d\theta\ll_J\|f\|_2^2 .             \tag{181}
$$
In fact the change to Haar measure in (175) costs $O(e^{-A'})$. To count representatives of a fixed g in the chart, their base heights are between constant multiples of $e^{-A'}$. For a representative $\gamma g$ the height is $1/|(c,d)g|^2$, using a determinant-one lift and its bottom row $(c,d)$. There are $O_J(e^{A'})$ possible primitive rows, **uniformly in g**. To see this, primitive vectors of a unimodular lattice in a ball of radius $D\ge1$ either lie on one line, giving at most two, or have shortest length $\lambda\le D$ with $1/\lambda\le D$. The parallel layers at distance $1/\lambda$ then give $O((1+D\lambda)(1+D/\lambda))=O(D^2)$. For each bottom row only boundedly many upper translations can place the real part of the base point in the range of the chart. This proves (181).

Let $K_B=K\mathbf1_{[-B,B]}$ for fixed B. As $A\to\infty$, the squared mean on this box of
$$
                      \int K_B(R)H(n_x a_{-t+R}b_\theta)\,dR
$$
tends to $|J|^{-1}\int_J\|H_{K_B,\theta}\|_2^2\,d\theta$. For a smooth compactly supported section this follows by equidistribution for each fixed $\theta$ and bounded convergence, since the integrand before taking its squared modulus is $H_{K_B,\theta}(n_x a_{-t}b_\theta)$. For general H approximate by those sections, using (181) with $A'=A-R$ and Minkowski. Right translations preserve the quotient norm. This also bounds the mean-square **norm** of the contribution for $B<|R|\le A/2$ by a constant times $\int_{|R|>B}|K(R)|dR$.

For the second issue project in x onto the finite band $1\le |k|\le D_A$. By (172) and (177) the projection of $F_{K,\theta}(x,-t)$ equals the integral with K of the projections of $H(n_x a_{-t+R} b_\theta)$. These identities hold almost everywhere in $t,\theta$ by Fubini on compact ranges and by the following bound for the projected tails. The norm of the vector of projected coefficients at each shifted scale is
$$
                         \ll_J (1+A+|R|)^2                                  \tag{182}
$$
by (95), (170) and (177), since $\log(2D_A)=O(1+A)$. In particular we can omit $|R|>A/2$ in that integral with error tending to zero, by Schwartz decay. This step uses (170) **after** taking the conductor limits, with finite $D_A$ at each A. A bound growing as a power of $D_A$ would not suffice.

Projection is a contraction. Apply the preceding box estimate to the remaining integral, let A tend to infinity and then B tend to infinity, and use (179). We get
$$
                       \int_J c(K,\theta)d\theta
                       \le\int_J\|H_{K,\theta}\|_2^2 d\theta .
$$
Both integrands are continuous by the uniform estimates in (179) and strong continuity of right translation on quotient $L^2$. Shrinking J to the middle angle proves (180).

Set $H_K=H_{K,\pi/2}$, so $b_{\pi/2}=S$ and the translate in (178) is by $a_{-R}$. On the opposite cusp put
$$
        W_K(u,t)=\int K(R)W(u,t+R)\,dR .
$$
For each compact smooth section f, translation in (174) gives
$$
 \lim_Y \mathbb E_Y W_K(u,t)\overline{f(g_{u,t})}=\langle H_K,f\rangle,
 \qquad \lim_Y\mathbb E_Y |W_K|^2=c(K,\pi/2)>0.                              \tag{183}
$$
Indeed shift the t interval by each fixed R. Endpoint losses vanish by (95), and $g_{u,t+R}=g_{u,t}a_{-R}$. Integrate with the $L^1$ majorant for K. The norm limit is (179) with conjugated coefficients and R reversed. The full period h consists of integral unit periods. The reversed convolution has the same norm because $q^\pm_{\pi/2}$ is real, with even squared Fourier modulus. Its Fourier transform has no real zeros by the $K_0$ Mellin transform in §1.24 at real part $1/2$. This gives strict positivity for our nonzero K.

Cauchy with equidistribution in (183) proves the reverse of (180). Equality gives for **every** such f
$$
               \lim_Y\mathbb E_Y|W_K(u,t)-f(g_{u,t})|^2
                                      =\|H_K-f\|_2^2.                        \tag{184}
$$
This norm identity supplies the missing strength of convergence. Weak projection alone does not justify transferring the recurrence.

### 1.58 The filtered wave transfers the actual Hecke equations

Change cusp coordinates by $g\mapsto w_N a_{\log h}g$. This normalizes $\Gamma_0(M)$. Indeed conjugation first by $w_N$ turns $\Gamma$ into the integral determinant-one group with upper right divisible by h and lower left by N, and conjugating this by the inverse of $a_{\log h}$ gives $\Gamma_0(M)$. The transformed character is $\bar\omega$ by the diagonal switch at the inversion. Write
$$
             f^*(g)=f(w_N a_{\log h}g),\qquad H_K^*(g)=H_K(w_N a_{\log h}g).
$$
Then $f(g_{u,t})= f^*(n_v a_{-s})$ with $v=u/h$, $s=t+\log h$. Use (100) on the transformed quotient with character $\bar\omega$. For a fixed prime $\ell\nmid M$ the original filtered wave in these coordinates,
$$
                       U(v,s)=W_K(hv,s-\log h),
$$
is periodic of period one in v. Its Hecke equation involves **a choice of representatives**. For the first $\ell$ slots choose the numerators j modulo $\ell$ so that $hj$ runs through all classes modulo $\ell$ and use $A_j$ of (100). Their values for U sum to
$$
          \sum_{j\bmod\ell}W_K\big((u+hj)/\ell,t+\log\ell\big)
                  =\sum_{j\bmod\ell} W_K\big((u+j)/\ell,t+\log\ell\big),
$$
using the unit period of $W_K$ in u. The last slot is $W_K(\ell u,t-\log\ell)$. Thus the Hecke expression for U with the conjugate determinant is exactly $\bar a_\ell U$ by (100) for $F^\vee$. The vertical filtering commutes with all these operations, by the upper triangular formulas.

Use (184) on a smooth compactly supported $f^*$ approximating $H_K^*$. Under each of the finitely many slot substitutions at $\ell$, the normalized error in (184) has squared limsup at most $O_\ell(\|H_K^*-f^*\|_2^2)$. In fact v uniform on $[0,1]$ maps to a distribution of density at most $\ell$ modulo one. Each s interval is translated by a fixed amount, with vanishing endpoint cost since the period means of $|U|^2$ are uniformly bounded by (95) and Minkowski. By the literal recurrence and equidistribution on the compactly supported Hecke difference of $f^*$,
$$
       \|(\mathcal T_\ell^{\bar\omega}-\bar a_\ell) f^*\|_2
                              \ll_\ell\|H_K^*-f^*\|_2 .
$$
Take the limit of approximants. The Hecke operators at fixed primes are bounded on the quotient by finite-index change of variables. Thus the **same nonzero** $H_K^*$ is a Hecke eigenvector for every $\ell\nmid M$. Conjugate and apply the spectral argument of §1.27. This gives a matching cuspidal representation outside a fixed finite set, enough to give entirety of every twist by the local restoration argument there. It also gives a match at the original good primes. For example, if matching has been defined to require all primes away from N, now apply the entire finite-list result §1.23 at the original conductor. This contradicts the premise of §1.53 and proves (165).

For reference, the result about the **existence of a fixed interval** can equivalently be stated with any smooth nonnegative test not identically zero of compact support. Use weighted negative orders of (102) and count only whether the test returns a positive value. In applying (102) at a noncentral interval use the indicated cutoff in place of the even cutoff there. The localization proof is unchanged. No rate, common zero, height growth, simplicity or numerical resolution of close ordinates is required. The order of limits in (102), (168), (170) and (182) is essential.

### 1.59 Checks for the interval argument

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [interval script](scripts/band_r10.py) and [receipt](band_r10.json) use the following finite data.

* Use $N\in\{1,2,3,5,8,11,14\}$ and $h\in\{1,2,3,5\}$ in §1.56. Compare the Euler normalization against the group index and test the cusp switch with all 6130 reduced labels of denominators $1\le p\le32$ prime to the respective M. The three rational unit directions and three positive rational radii at each label give 55,170 exact frame equalities in (176). Reversing the cosine changes 36,780 values. Imposing period one on the coordinate shift for every h changes 39,231. For primes through 37 prime to M there are 5332 upper slots in the Hecke comparison. The permutation by h changes 3762 indices, with all periods accounted for.
* For ten choices of D from 4 through 101, multiplication of probe indices by primes between D and $3D+5$ with strict lower endpoint has 6956 distinct products counted within the separate tests. Allowing primes at most D in their place gives 1197 excess occurrences. In §1.54 five pairs of cutoffs through 128 with $n\le32768$ and local roots 1 and a prime-dependent sign have 89,290 residual cases with only simple large primes and 757 with repeats. The comparison is exact in all simple cases. The repeated-prime estimate holds also on the 342 nonzero errors.
* The estimate behind (181) is tested on 75 sheared unimodular lattices and radii, retaining 4704 primitive vectors with sign. One-dimensional sets of short vectors need the primitive restriction in the uniform counting argument.

These tests do not certify a uniform estimate, equidistribution, a character-space limit or transfer of an operator identity. For (165) audit the signed functional equation as well as all the normalizations in (169)–(184). In particular (181) on a thickened set does not assert pointwise convergence on a chosen orbit for an arbitrary $L^2$ representative.

### 1.60 Fixing the parity and local twist phases at the same time

**PROVED-FULL [implication | unchecked | class].** The following is a refinement of (165) under exactly its location premise. Fix either $\kappa\in\{1,-1\}$, distinct rational primes $\ell_1,\ldots,\ell_b$ and nonempty open arcs $U_i$ of the unit circle. The primes, which may include bad primes of the original input, are excluded from the variable conductors. Impose all the conditions
$$
                    \psi(-1)=\kappa,\qquad
                    \psi(\ell_i)\in U_i\quad(1\le i\le b).                  \tag{185}
$$
The conclusion of (165) still holds with these restrictions, with constants depending on the choices. One can simultaneously keep the other fixed exclusions in that statement. In particular, under all-twist top-field ERH, absence of a matching form would force actual negative orders in **every prescribed open product of an ordinate interval, a parity and finitely many local phases**, on $\gg Y^2$ primitive twists up to Y in each case. No same-ordinate assertion is involved.

The use for the literal archive is the following. For each of the two binary doublets take **one** such product, possibly different between them. It suffices to have liminf zero in the count on scale $Y^2$ for each product, using (102) on any nonzero smooth nonnegative compact cutoff in the corresponding interval. This is a joint test on honest Euler products of twists. Its sufficient upper bound remains open. A test of polynomiality at all individual primes allows the proper-subgroup examples in the [local Euler obstruction](../../wave-20/carbon_w20_atg_core_dissection_and_common_theory.md#L162-L170). Here a prescribed local behavior is linked to an additive transform on a whole family. The additional information comes from that transform and its two different cusp realizations.

We prove (185) by contradiction. Enlarge M in §1.53 to include all specified primes. Use a sequence of Y with $o(Y^2)$ twists up to Y satisfying (185) and having a pole in I. Use the same K and L as for (168)–(173), now with this restricted count. In the character expansion (146) before the label sum in (169) insert
$$
                  \frac{1+\kappa\psi(-1)}2\,
                        w(\psi(\ell_1),\ldots,\psi(\ell_b)),                 \tag{186}
$$
for w smooth on the torus. If w is supported inside the product of the arcs, (168) applies to these rows. Thus **(172) holds for every such mask**. The earlier first-moment bounds, including (170) and its fixed derivatives, cost at most a further factor $\|w\|_\infty$ for any mask. The same polynomial in k from the proof of (170) can be kept intact since the mask multiplies its value at each character. The fixed-j estimates and the summable domination preceding (172) are unchanged.

For $\nu\in\mathbb Z^b$ put
$$
             R=\prod_i\ell_i^{\max(\nu_i,0)},\qquad
             D=\prod_i\ell_i^{\max(-\nu_i,0)} .
$$
The monomial $z^\nu$ inserts $\psi(R)\bar\psi(D)$. For it the exact replacement in (169) is
$$
        \mathrm e(-kDa/p)\ \frac{P_{p,Ra}(Z)+\kappa P_{p,-Ra}(Z)}{2}.       \tag{187}
$$
Indeed R changes the first factor in (146), while D may be moved to the additive frequency in (171) since $(D,p)=1$. This holds for imprimitive rows as well. The bound (170) is in the **original** label range and is independent of R and D. We take a simultaneous subsequence as in (172)–(174) for the countably many monomials and levels below. Smooth masks then have the corresponding Fourier sums as limits, by absolute summability and (170) on compacts, also after convolution with K by the polynomial bounds. Individual monomials need not satisfy (172).

### 1.61 What the two signs of a phase power do at the cusps

For each R work on
$$
 \Gamma_R=\Gamma_0(M)\cap\Gamma^0(R),\qquad
 \Gamma^0(R)=\{\gamma\in\mathrm{SL}_2(\mathbb Z): R\mid\gamma_{12}\}           \tag{188}
$$
modulo sign, with the same character $\omega$. This has index R inside $\Gamma_0(M)$ since the diagonal entries there are units modulo R and translation on the right can put the top right entry into $R\mathbb Z$ in exactly one class of shifts modulo R. The upper period is now R and the opposite one is still h. Choose $H_R$ by (174) at this level with the same W, with probability normalization. Its norm is bounded independently of R.

Write $\mathcal P_\kappa f(x)=(f(x)+\kappa f(-x))/2$. The limit of (187) with the averaging in (173) is the kD Fourier coefficient in x, on $[0,1]$, of
$$
 \mathcal P_\kappa\left(F(Rx+Z)-H_R(n_{Rx}a_s b_\theta)\right).               \tag{189}
$$
In fact for $x'=Rx$ the sampled top rows are exactly $(p,-Ra)$ in the new group. Primitivity of the row uses $(p,R)=1$. Every such row lifts by solving the determinant with lower left entry divisible by M, since $(p,MRa)=1$. Its ambiguity by lower translations and the relation to W are precisely (176). In the unfolding over $x'$ the measure of the first wave is $dx'/R$. For the second wave (176) still has factor $N/\pi$. The former $V$ in front of the average in §1.56 is now $V_R/R$, where $V_R=RV$ is the new volume. Thus the lifted limiting density is $H_R\,dx'/R$ with the same remaining Jacobian. This proves (189) by periodization of length R and reflection. In (181) with $n_{Rx}$ the constant stays uniform in R. The change of variable costs $1/R$, each admissible bottom row now has its possible upper translates spaced by R over an interval of length $R+O_J(1)$, and the volume factor is R times the old one.

We use either zero or one angular derivative. Set $j=0$ if $\kappa=(-1)^e$ and $j=1$ otherwise, where e is the parity in (82). In (189) take $\partial_\theta^j$ before putting $\theta$ near $\pi/2$. The derivative of $H_R$ there is the section
$$
      (X_+ +\cot\theta\, X_0)H_R,\qquad
      X_+ f(g)=\left.\partial_v f(gn_v)\right|_{v=0},\quad
      X_0 f(g)=\left.\partial_v f(ga_v)\right|_{v=0}.                         \tag{190}
$$
This follows by differentiating $b_\theta$ on the right. These weak derivatives exist in quotient $L^2$ with uniform bounds. At $g_{u,t}$ the two derivatives on a test equal $e^{-t}\partial_u$ and $-\partial_t$ respectively. Integrate by parts in (174), with vanishing u boundary by periodicity and t boundary $O_f(1/L)$ by (95). The two differentiated waves have uniformly bounded squared period means by the same Bessel estimate as in (95). This proves the claim by Riesz, including the identification of $X_+H_R$ as the weak projection of $e^{-t}\partial_u W$. It also justifies (190) against chart tests. All these sections have zero constant component. When the character permits a constant, approximate it by smooth compact cutoffs in (174) and use Cauchy with equidistribution on the complement. The u averages of W and its two derivatives vanish. For a nontrivial character the constant is absent.

At the central angle the direct wave and its angular derivative are $F(x+iy)$ and $-y\partial_x F(x+iy)$ when $R=1$, $y=e^s$. The chosen one has parity $\kappa$ in x and so survives projection with its entire norm. The opposite derivative is $+e^{-t}\partial_u W$. The opposite signs follow from the real parts $e^s\cos\theta$ and $-e^{-s}\cos\theta/(Np^2)$ before (176).

### 1.62 A bound for rational translations uniform in the other primes

Here is the estimate we need. Fix $\ell\mid M$ with $\ell\nmid R$. For $C=\ell^r$, let f be a section on (188) with zero constant component. Use probability Haar on a common finite congruence cover on which f and all the following translates are functions. Then
$$
  0\ \le\ \int \left|\frac1C\sum_{d\bmod C} f(n_{Rd/C}g)\right|^2dg
       =\frac1C\sum_{d\bmod C}\int f(n_{Rd/C}g)\overline{f(g)}dg
       \ \ll_{\ell,M}\ (1+r)\ell^{-2r/5}\|f\|_2^2 .                          \tag{191}
$$
The equality follows by expanding, using the period R and changing variables on common covers. Such integrals do not depend on further finite covers. One can work on the intersection of the conjugates of the kernel of the character, which contains the upper translation by R. The implied constant in particular is independent of **all other exponents in R**.

We give the details linking (191) to the classical spectral gap for $\mathrm{GL}_2$, since replacing rational translations by local averages without accounting for the determinant could change the test. Write
$$
 \mathcal U_R=\{k\in\mathrm{GL}_2(\widehat{\mathbb Z}):
                    M\mid k_{21},\ R\mid k_{12}\},\qquad
 \xi(k)=\Delta(k_{22}\bmod N).
$$
The determinant maps $\mathcal U_R$ onto all finite units. Work on $\mathrm{GL}_2(\mathbb Q)\backslash\mathrm{GL}_2(\mathbb A_{\mathbb Q})$ modulo the positive real scalar group, with probability measure. Lift f by
$$
                     \Phi((g,k))=\xi(k)^{-1} f(g)
        \quad(g\in\mathrm{SL}_2(\mathbb R),\ k\in\mathcal U_R).
$$
Indeed these representatives suffice by the class number one property and strong approximation for $\mathrm{SL}_2$. First normalize determinant valuations and sign by a rational matrix, and the real magnitude by a positive scalar. Use the unit determinant image and then strong approximation on determinant one. The remaining relation is simultaneous left multiplication by $\Gamma_R$ before quotienting by sign. This gives the stated lift isometrically, integrating g on a fundamental domain and k by Haar. Its unitary central character is fixed by the level character. Its projection on one-dimensional automorphic representations vanishes. Such characters are functions of the determinant and constant in g on the displayed chart. If $\omega$ is nontrivial the integral in k against each of them vanishes already on the determinant-one subgroup. Otherwise use the zero mean.

Take $U_d=n_{-Rd/C}$ at $\ell$ alone with all other components trivial. Then $\Phi((g,U_d))=f(n_{Rd/C}g)$ by rational left translation since the other upper translations belong to $\mathcal U_R$ and have character one. We claim that the middle expression of (191) equals
$$
                     \frac1C\sum_{d\bmod C}
                          \langle \mathcal R(U_d)\Phi,\Phi\rangle ,           \tag{192}
$$
where $\mathcal R$ acts by translation on the right. In the inner product, at k the two right characters cancel after conjugating $U_d$ by k. Write $k=k_0\operatorname{diag}(\det k,1)$. The diagonal factor merely permutes d modulo C, up to a local integral upper translation, still of character one after conjugating it by $k_0$. Approximate the determinant-one $k_0$ by $\gamma_0\in\Gamma_R$ sufficiently closely on the finite adeles. This is possible by onto reduction of $\mathrm{SL}_2(\mathbb Z)$ at every modulus. Conjugations of the finitely many $U_d$ then agree up to the right kernel of $\xi$. Now
$$
        \Phi((g,\gamma_0 U_d\gamma_0^{-1}))
                    =\omega(\gamma_0)\Phi((\gamma_0^{-1}g,U_d)).
$$
In the product with $\overline{f(g)}$ the character disappears on changing g to $\gamma_0^{-1}g$. For this argument one can integrate over a common normal finite-index cover of $\Gamma_R$ first, since the k average is invariant and all the integrands after conjugation descend to that cover. Take the normal core of the common group used above. Its normalized measure is unchanged by $\gamma_0$. This proves (192).

For clarity, the standard spectral inputs for the estimate of (192) are the automorphic spectral decomposition of $\mathrm{GL}_2$ with unitary central character, the local unitary dual of $\mathrm{GL}_2(\mathbb Q_\ell)$ and the unramified bound of Luo, Rudnick and Sarnak, *On the generalized Ramanujan conjecture for GL(n)*, Proc. Sympos. Pure Math. 66, Part 2 (1999), 301–310. For the last input we use only $s\le1/2-1/5=3/10$ for the real Satake exponent of an unramified unitary cuspidal local component at a finite prime over the rationals. In the continuous spectrum the local components are tempered. For a cuspidal component a nontempered local representation is a unitary determinant twist of the unramified complementary series of exponents $s,-s$ with $0<s<1/2$. Untwist its finite unit character by a global Dirichlet character of $\ell$-power conductor. This keeps cuspidality and makes the component unramified, so the bound applies here too. A one-dimensional local constituent cannot occur in a cuspidal representation by its nonzero Whittaker model. The one-dimensional residual spectrum was removed above.

Here are local norm details, writing $q=\ell$, $E=v_\ell(M)$, $K_0'=\mathrm{GL}_2(\mathbb Z_\ell)$ and $K(E)$ for its principal congruence subgroup of exponent E. The local vectors are $K(E)$-fixed, independently of R. For $d\ne0\bmod C$ put $a=r-v_\ell(d)$, so $U_d$ has Cartan distance $2a$. This follows by clearing the denominator and taking elementary divisors $1,q^{2a}$.

* For tempered representations, compress to $K(E)$-fixed vectors. The operator for $U_d$ then uses probability measure on $K(E)U_d K(E)$, dominated by $[K_0':K(E)]^2$ times probability on the large double coset by covering it with translates of the smaller one. Use weak containment in the regular representation and pointwise domination there. The large probability averages over a sphere of radius $2a$ in the $(q+1)$-regular tree of lattices up to homothety. Indeed on actual lattices the determinant valuation is fixed by the step, so on each such layer there is a unique lift of every vertex of the corresponding parity. The Schur weight $q^{-\mathrm{dist}(v,o)/2}$ gives the bound $(2a+1)q^{-a}$ for the operator norm. For overlap i of the first steps towards the origin o the weight ratio is $q^{-a+i}$ and the proportion with at least i such steps is at most $q^{-i}$. The averaging operator is symmetric.
* For the complementary case, use the compact model on primitive projective rows u with invariant probability for $K_0'$. Normalize the maximum norm of the rows to one. Apart from the unitary twist the action is
$$
        f(u)\longmapsto
        |\det g|_\ell^{1/2+s}\|ug\|_\ell^{-1-2s} f([ug]).
$$
The norm squared uses the kernel $|u\wedge v|_\ell^{-1+2s}$ on two rows, normalized to have integral one. Indeed the change of measure has factor $|\det g|_\ell/\|ug\|_\ell^2$ and the distance transforms by the geometric mean of the two such factors. Positivity and the needed uniform comparison follow by expanding in balls. With the constant projection of weight one, add the projections onto residue classes modulo $q^n$, $n\ge1$, with weights
$$
                 \big(q^{(1-2s)n}-q^{(1-2s)(n-1)}\big)
                                      \frac{q^{1-n}}{q+1}.
$$
Normalize their sum. The total normalized weight at $n\ge E$ is bounded below for $0<s\le3/10$, since it tends to one at zero and is positive and continuous elsewhere. A nonzero $K(E)$-fixed vector requires the twisting character to be trivial on $1+q^E\mathbb Z_\ell$ by the stabilizer of any row where it is nonzero. Such vectors are constant on the classes modulo $q^E$, the orbits of $K(E)$. Hence their sup norms are bounded by a constant depending on $q,E$ times their representation norms. These observations also follow first on locally constant vectors and then by compact averaging.

  For unit vectors integrate the absolute multiplier against probability measure, since the normalized kernel has marginal one. Reduce g by compact factors and a scalar to $\operatorname{diag}(q^{2a},1)$. For a primitive row the probability that the second entry has valuation at least i is at most $q^{-i}$. Splitting at $0\le i\le2a$ bounds the coefficient up to the fixed constant by
$$
       q^{-a-2as}\sum_{i=0}^{2a}q^{2si}
                           \le(2a+1)q^{-(1-2s)a}.
$$

Both estimates are uniform on the spectral decomposition. The fraction of d with denominator $q^a$ is at most $q^{a-r}$, including $a=0$ for the identity. Summing with $1-2s\ge2/5$ proves (191). The argument needs only some fixed positive exponent, so it is insensitive to improvements in the known Satake bound.

### 1.63 Recovering the unrestricted coefficients from one open product

Fix a closed angular interval J of positive length inside $(0,\pi)$. For each monomial take the kD coefficients of (189) after $\partial_\theta^j$ and integration with K in the s variable as in (178). At $s=-t$ retain $1\le|k|\le D_A$ and call the resulting vector $B_\nu(A)$, including the variables $t\in[A,A+1]$ and $\theta\in J$ in its Hilbert norm, using $dt\,d\theta/|J|$. The conductor limit has **already** been taken. We claim
$$
 \begin{split}
     \sup_{\nu,\ A\ge1}\|B_\nu(A)\|&\ll_J1,\\
     \limsup_{A\to\infty}\|B_\nu(A)\|&\ll_{J,\ell_i}
             (1+r)\ell_i^{-r/5}\qquad(\nu_i=-r<0).
 \end{split}                                                                 \tag{193}
$$
Constants can depend on the fixed data, M and K. The second bound holds independently of all the other entries of $\nu$. The limsup is taken separately for each fixed $\nu$.

Indeed for radial shifts v with $|v|\le A/2$ use (181) at the level (188), (190) and the direct Bessel estimate (95). The indices kD are distinct, so coefficient restriction and parity projection are contractions. The contribution with $|v|>A/2$ is smaller than every inverse power of $1+A$ by (170) applied to (186) with a monomial, with $\log(2D_A)=O(1+A)$. This uses the bound for the **difference**, so no separate estimate for the cusp on a very large positive radial shift is being assumed. This proves the first line and lets us take a fixed truncation $|v|\le B$ before a limsup, losing at most $O_J(\int_{|v|>B}|K(v)|dv)$ in that limsup.

When $\nu_i=-r$, all selected frequencies are divisible by $C=\ell_i^r$ and $R$ is a unit at $\ell_i$. Bound their norm by that of the orthogonal projection averaging over $x\mapsto x+d/C$. This commutes with parity. For the direct part the frequencies come from multiples of C in the original series. Uniformly in y,
$$
  y\sum_{C\mid n}|a_n|^2 (1+ny)^{O(1)}
          (1+|\log(ny)|)^2 e^{-cny}\ll_{\ell_i}(1+r)^2\ell_i^{-r}.           \tag{194}
$$
Here $c>0$ and the fixed polynomial power may be chosen for the angular interval and the one derivative. Factor $n=\ell_i^u b$ with $\ell_i\nmid b$, use $|a_{\ell_i^u}|\le u+1$ even at bad primes and (95) at scale $\ell_i^u y$, and sum $u\ge r$.

For the second term, first take a compact smooth section f in place of $H_R$ or either derivative in (190). At each fixed $\theta,v$ the limit of the projected squared norm over x and t as $A\to\infty$ is the left side of (191) for this section. This is equidistribution of the upper horocycle of length R in the parameter $Rx$ on the common cover, followed by a fixed right translate. Its period is R since the translations commute and the cover in (191) can be chosen to retain that period. Integrate in $\theta$ and v on compact ranges. To extend the conclusion to the actual sections, approximate in quotient $L^2$ and use uniform (181) with the shifted t interval, and the contraction on x. The Haar projection on the common cover is also a contraction. Thus we may apply (191) to the actual mean-zero sections. Equivalently, take the square norm on the box for each of the three sections first, then use Minkowski with K and the bounded coefficient in (190). Let B tend to infinity after the limsup. Combining (191) and (194) proves (193).

For every smooth w supported in the open product the vector
$$
                   \sum_{\nu\in\mathbb Z^b}\widehat w(\nu)B_\nu(A)=0          \tag{195}
$$
by (172) with (186). Our convention is $w(z)=\sum_\nu\widehat w(\nu) z^\nu$. We show that
$$
                               \|B_0(A)\|\longrightarrow0.                   \tag{196}
$$
Otherwise along a sequence tending to infinity take a norm-one functional at each A pairing with $B_0(A)$ to a value bounded below by a fixed positive number. Pass to a diagonal subsequence so all its monomial pairings converge, say to $b_\nu$. By (193) these bounded coefficients satisfy $|b_\nu|\ll_i(1+r)\ell_i^{-r/5}$ whenever $\nu_i=-r<0$. By (195) the distribution on the torus with values $b_\nu$ on $z^\nu$ vanishes on the open product.

For one variable write this distribution as T. Its Cauchy transform
$$
                  \left\langle T(z),(1-\zeta z)^{-1}\right\rangle
$$
is analytic off the reciprocal support. Inside the unit disk it is $\sum_{n\ge0} b_n\zeta^n$. Outside it is $-\sum_{r\ge1} b_{-r}\zeta^{-r}$. The latter series extends to an annulus across the whole circle by the exponential bound. The open gap in the support makes the two functions agree through that gap, hence on an interior annulus by analytic continuation. Uniqueness of the Laurent expansion forces all coefficients, including the constant, to vanish. In several variables test all but the first with smooth bumps in their open arcs. The decay survives by absolute Fourier summability with the bound independent of the other indices. This removes the first support restriction on product tests. Repeat one variable at a time, allowing unrestricted smooth tests in the variables already handled. In the end $b_0=0$, a contradiction. For no prescribed primes, (196) follows directly from (195).

Finally repeat the comparison of §1.57 at $R=D=1$ with (196) in place of exact equality of the projected vectors. On the left use the parity projection after the indicated angular derivative. Its limiting squared norm is given by (179) with the amplitudes there differentiated j times in $\theta$ and projected in the two signs, including the $(-1)^e$ sign on the negative frequency. It is continuous in $\theta$ by the same estimates. On the right drop the parity and frequency projections by contraction. The quotient sections are $H_1$ for $j=0$ and (190) for $j=1$ inside the radial integral, so again the norm after integration is continuous by unitarity. Let J shrink to $\pi/2$. The left norm is now the full direct norm by the choice of j. For $j=1$ the two amplitudes there acquire factors $\mp 2\pi i e^v$, and the opposite ones acquire the opposite signs. The positive energy agreement in (183) still holds since the real Bessel shape times $e^v$ has nonvanishing Mellin transform on the line with real part $3/2$ for $K_0$. Reversing the shift again preserves squared norm. For the weak projection use (190) with $X_+H_1$ at the axis. Cauchy therefore gives equality and (184) for the selected wave, which is nonzero.

Both the original opposite wave and $e^{-t}\partial_u W$ obey the same Hecke recurrence. In the second case differentiate before the slot changes in §1.58. The horizontal chain factors $1/p,p$ are exactly the respective height ratios. The radial convolution is applied **after** taking this scaled derivative. The proof of §1.58 now forces matching, a contradiction. This proves (185). The upper estimate suggested after (185) cannot be deduced just from equidistribution of twist phases. The constant there can decrease as the product is narrowed.

### 1.64 Scope of the phase tests

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [phase script](scripts/phase_r10.py) and [receipt](phase_r10.json) cover the following finite identities.

* For 32 moduli up to 45 take all primitive rows at all dividing conductors, both parity projectors, ten signed labels and all admissible pairs among the thirteen displayed in the script. The 48,020 cyclotomic comparisons in (187) include 4480 cases with $(m,p/m)>1$. Reversing the phase changes 11,476 results, dropping the denominator phase changes 10,493 and flipping parity changes 35,914.
* Nine enlarged levels have 1263 lifted rows and 3789 frame comparisons. Omitting the factor R on the endpoint alters 3762. At three directions, the derivative of the full real projective action agrees with the scaled horizontal and vertical expressions in 594 slot tests on the direct and opposite sides.
* At primes 2, 3, 5 and 7 take respectively $1\le r\le 6,4,3,2$. The determinant permutation in (192) gives 22,770 pairs of unit and residue, with 21,416 moved. Check the integral character correction and the Cartan distance on this grid. At the corresponding depths $2r$, the projective charts have 40,360 rows in total. Check the tree weight for 95 possible lengths of approach to the origin, and the finite kernel sums for $q^{2s}=6/5,3/2$.

The last checks concern finite truncations of the elementary local formulas. They do not certify strong approximation, the unitary dual, the unramified bound, the weak limits or the one-sided continuation argument. In particular the phase checks do not sample actual poles.

### 1.65 Arbitrarily many distinct poles on the same twist

**PROVED-FULL [implication | unchecked | class].** Under the all-twist location hypothesis, there is a further strengthening of (185). For **every fixed integer $H\ge1$**, one may require the same twist to have at least H **distinct** poles in the prescribed nonempty open interval. In particular, in the absence of a matching cuspidal representation, for each choice of all these data
$$
 \#\left\{
 \begin{array}{l}
 (m,\psi):\lambda Y\le m\le Y,\ (m,M)=1,\ \psi\bmod m\ {\rm primitive},\\
 \text{(185) holds and at least H distinct poles have ordinate in }I
 \end{array}\right\}
                          \ \ge\ cY^2                                        \tag{197}
$$
for some $c,\lambda>0$ and all sufficiently large Y. These constants may depend on H. All the counted poles lie on the line by location. There is no prescribed lower bound for their separation, and their multiplicities need not be bounded.

The new sufficient upper estimate for matching follows by contraposition. On a single fixed product as in (185) it suffices that, for **some finite bound** on the number of distinct poles in I, the number of twists violating it up to Y is $o(Y^2)$ along a sequence. As before this can be tested separately for each binary doublet. For example, a fixed finite bound for (102) with a nonnegative cutoff equal to one on a subinterval, off such a negligible set, suffices. It counts at least one per distinct pole on that subinterval. This estimate is open.

The argument below uses the multiplicativity of the **actual direct coefficients** a second time. Under the contrary bound, the filtered defect in a limiting family can contain only finitely many oscillations. Their frequencies can be random and arbitrarily dependent on the Euler phases. We test it against the direct wave on the same labels. This probe tends to zero in first mean although its second moment can stay positive. That mismatch suffices. Estimating the probe by its second moment at the outset loses the conclusion.

### 1.66 A first-moment cancellation lemma at the critical variance

Let $z_p$ be independent uniform unit phases, let $z_n$ be their completely multiplicative extension, and take the doublet coefficients of (82) or their conjugates. For every Schwartz function f on the real line,
$$
     P_T=\sum_{n\ge1}a_n z_n n^{-1/2} f(\log n-T)
       \quad\text{satisfies}\quad
       \sup_T\mathbb E|P_T|^2<\infty,\qquad
       \mathbb E|P_T|\longrightarrow0\quad (T\to\infty).                    \tag{198}
$$
The sums are taken in mean square. The bounds are uniform under arbitrary fixed or T-dependent deletion of primes, meaning that terms divisible by any deleted prime are omitted. Indeed that operation is conditional expectation over the corresponding phases. The second moment follows directly from (95) by orthogonality. What matters for the first is the coefficient **one** in $\sum_{p\le B}|a_p|^2/p=\log\log B+O(1)$, from §1.49, together with the Euler recurrence. This is the critical case of a random multiplicative sum. We give the needed argument.

Condition on the phases at $p\le B$. Put
$$
 \sigma_p=\sum_{j\ge0}|a_{p^j}|^2 p^{-j},\quad
 M_p(v)=\sigma_p^{-1}
        \left|\sum_{j\ge0}a_{p^j}z_p^j p^{-j/2+ijv}\right|^2,\qquad
 Z_B=\int_{\mathbb R} h(v)\prod_{p\le B} M_p(v)\,dv ,
$$
where $h=|\widehat f|^2/\int|\widehat f|^2$, assuming $f\ne0$. Then
$$
        \limsup_{T\to\infty}\mathbb E|P_T|
                \le \sqrt{c_a}\,\|f\|_2\ \mathbb E\sqrt{Z_B}.                \tag{199}
$$
To prove this, separate $n=db$ with d supported on the primes at most B and b prime to all of them. Orthogonality in b gives the conditional second moment
$$
   \sum_b \frac{|a_b|^2}{b}\left|
              \sum_d \frac{a_d z_d}{\sqrt d} f(\log b-T+\log d)\right|^2.
$$
The inner function of $\log b-T$ is Schwartz, with bounds uniform in the finitely many phases for fixed B, since all log moments of the absolute weight in d converge. The b measures converge locally to $c_a\prod_{p\le B}\sigma_p^{-1}$ times Lebesgue measure, with bounded unit interval mass. This is (95) with these local factors removed. One can repeat its proof with the corresponding Euler factors omitted from the start. Equivalently the removed Dirichlet factors for the square coefficients are products of local geometric factors times $1-p^{-2s}$ at unramified primes, with the evident smaller-degree versions, so are nonzero on the line at one. Plancherel in $\log b-T$ now gives $c_a\|f\|_2^2 Z_B$ as the limit. Take the square root before averaging the small phases. This proves (199).

We verify that $\mathbb E\sqrt{Z_B}\to0$ directly. The $Z_B$ form a positive martingale of mean one. On a new probability space first draw v with density h, then independently draw the phases at all p with their individual laws tilted by $M_p(v)$. Write $\mathbb Q_*$ for this law. On the phases through B its marginal has density $Z_B$ relative to the old law. Under the tilted law at the sampled v, the independent log factors satisfy
$$
  \mathbb E_* \log M_p(v)=|a_p|^2/p+O(p^{-3/2}),\qquad
  \operatorname{Var}_*(\log M_p(v))=2|a_p|^2/p+O(p^{-3/2}).                 \tag{200}
$$
Indeed $M_p=1+2\Re(a_p z_p p^{iv})/\sqrt p+O(1/p)$ with mean one under the original measure. Expand $x\log x$ and $x(\log x)^2$ at one and integrate. The local Euler factors are bounded above and away from zero at each fixed prime, and the large-p errors are uniform by the finite unitary roots. The conditional laws of the logs are independent of v by rotation.

Put $S_B(w)=\sum_{p\le B}\log M_p(w)$, and $s_B=\log\log B$. Under the same tilted law
$$
  \mathbb E_*\sup_{|w-v|\le1/\log B}|S_B(w)-S_B(v)|\ll1 .                   \tag{201}
$$
The local log derivative in w is $O((\log p)/\sqrt p)$ with mean zero before tilting by rotation. After tilting at v its mean is $O((\log p)/p)$ uniformly in w. Conditional independence and the elementary prime sums bound the absolute first moment of the sum of derivatives by $O(\log B)$, since the sum of the variances is $O((\log B)^2)$. Integrate the absolute derivative on the displayed interval.

Choose a sequence $B_j$ so that $s_{B_j}\sim 2^{j^2}$. The centered previous partial sum divided by $\sqrt{s_{B_j}}$ tends to zero almost surely by (200), Chebyshev and summability of $s_{B_{j-1}}/s_{B_j}$. The centered independent increments on these blocks have variances asymptotic to $2s_{B_j}$ and bounded individual summands, so the elementary Lindeberg central limit theorem gives a probability bounded below for each to exceed $2\sqrt{s_{B_j}}$. By independence this occurs infinitely often almost surely. The variation in (201) divided by $\sqrt{s_{B_j}}$ tends to zero almost surely by Markov and summability. Thus infinitely often
$$
  S_{B_j}(w)\ \ge\ s_{B_j}+\tfrac12\sqrt{s_{B_j}}
                   \qquad (|w-v|\le1/\log B_j).
$$
Continuity and $h(v)>0$ almost surely for the sampled v imply $\limsup Z_B=\infty$ under $\mathbb Q_*$. But $1/Z_B$ is a positive martingale for the phase filtration under that law, by the marginal density formula. It converges almost surely, hence tends to zero. Its square root tends to zero in first mean by the bounded second moment of the square root. This is exactly $\mathbb E\sqrt{Z_B}\to0$ in the original law, proving (198).

For any fixed d with $(d,N)=1$ one may also replace $a_n$ by $a_{dn}$. This follows by the finite reindexing
$$
                   a_{dn}=\sum_{b\mid(d,n)}\mu(b)\Delta(b)a_{d/b}a_{n/b},    \tag{202}
$$
obtained by the good Euler recurrence one prime at a time. The shifts of T are fixed. The same conclusion holds with the sum cut at $n\le e^{2A}/d$ for $A\le T\le A+1$ up to a fixed translation of T, by the uniform second moment bound on the Schwartz tail. No assertion of independence involving the eventual pole locations is needed.

### 1.67 A limiting law with finitely many frequencies

Suppose (197) fails. It suffices to rule out a sequence up to Y with $o(Y^2)$ qualifying twists, since a sufficiently small fixed lower cutoff removes at most $\lambda^2Y^2+O(Y)$ twists. Shrink I to a bounded open subinterval if needed. Take K as in §1.53 and L as after (172). Retain (186) and use $j=0,1$ with the meaning in (190). In this proof write J for the integer formerly called j in (146), using $\mathcal J$ for a fixed closed angular interval of positive length.

For each fixed positive J prime to M, consider the finite measures on primitive pairs $(m,\psi)$ given by
$$
       \frac{1}{A_M L m^2}
       \quad\text{per pair},\qquad
         Ye^{-L}\le mJ<Y,\qquad (m,M)=1 .                                  \tag{203}
$$
Their masses are bounded. Record the parity, the coordinates $z_p=\psi(p)$ at **all** primes, the positive weight $w_{mJ}=mJ/\varphi(mJ)$ and the smooth function $D_\psi(Z)$ with its topology of local convergence of all derivatives. Take simultaneous subsequential weak limits of the resulting finite measures, denoted by $\mu_J$, in addition to the limits of §1.61. Tightness follows from compactness of the parity and phase spaces including the isolated zero coordinate, bounded moments of all fixed orders for $w_{mJ}\le w_J w_m$, and (147) for any fixed derivative on compact subsets. For the weights, expand each fixed power into a sum over squarefree divisors with coefficients $O_k(1/p)$ at primes and use the harmonic sum in (203), or bound block by block. For the functions, use a countable compact exhaustion and one extra derivative on each set before applying Arzelà–Ascoli. These are separable complete metrizable spaces. We use the usual weak compactness theorem for tight finite measures, passing to convergent masses too.

The limiting phase marginal has independent uniform phases at the nonzero coordinates **conditionally on the deleted coordinates, weight and parity**. This does not condition on the wave. To check it, take a nonconstant monomial on a finite set of undeleted primes, hence a ratio $a/b$ of distinct coprime positive integers. The sum of $\psi(a)\bar\psi(b)$ at fixed m over primitive characters, even after parity restriction, is $O_{a,b}(1)$ by inversion over divisors of $a-b$ and $a+b$. Indeed the all-character sum at a divisor u of m vanishes unless $u\mid a\mp b$, in which case it is $\varphi(u)$ for the corresponding sign. Multiply by arbitrary bounded tests of $w_{mJ}$ and finitely many deletion indicators. The error tends to zero in (203) since the smallest m tends to infinity. Fourier uniqueness and a monotone class argument prove the marginal assertion. In particular events at endpoints of the arcs have limiting mass zero.

Denote the limiting random function by $\mathcal D$, writing $\mathbb E_J$ for integration against $\mu_J$. For any fixed $0<\theta<\pi$ set $U(s)=\partial_\theta^j \mathcal D(e^{s+i\theta})$. We have
$$
       \sup_{s\le0}\mathbb E_J|U(s)|^2\ll1,\qquad
       \mathbb E_J|U(s)|\ll(1+|s|)^2 \quad(s\in\mathbb R).                  \tag{204}
$$
For the first use (147) **after** the conductor limit at each fixed s. The second follows from (156) at fixed s by taking limits. Constants can be uniform over $\mathcal J$. In particular U defines a tempered distribution almost surely by weighted absolute integration.

On the event (185), its radial frequency distribution on I has at most $H-1$ support points, counting distinct points. Here the sign convention tests U by $\int K_0(v)U(v)dv$ with $\widehat K_0$ supported in I, where in this paragraph $K_0$ denotes a test kernel. To see this, take H pairwise disjoint open intervals with rational endpoints and closures inside I, fixing one such smooth Fourier test in each. Except for a set of mass tending to zero in (203), every selected row has no pole in at least one of the intervals. Indeed the contrary count is $o(Y^2e^{-2L})$ by the choice of L. For each of these H choices, on just the rows missing the respective interval, (168) gives a vanishing truncated first mean in the specified order of limits. Its proof requires the small count only in the selected subfamily, where it is zero. The bounds apply uniformly on the blocks used in (203). Consequently the minimum of the H absolute truncated readings, capped at one, has vanishing mean on (185) in that order of limits. At fixed truncation pass to the weak limit by continuity and the null boundaries. Then remove the truncation by (204). The minimum of the full readings is zero almost surely on (185). Use countable dense smooth Fourier tests on compact subintervals and the definition of distributional support. H different support points would give H disjoint intervals and simultaneous nonzero readings. This proves the assertion for each fixed angle, which suffices below.

Put
$$
                        V(t)=\int K(v)U(v-t)\,dv .
$$
By the point-support theorem for distributions, on (185) this is a finite sum of exponentials of real frequencies times polynomials in t. The reversal of the radial variable in this definition just chooses the sign of the frequencies. We claim that the polynomials are constant and
$$
                \mathbb E_J\left[\mathbf1_{(185)}
                       \sup_{t\in\mathbb R}|V(t)|^2\right]\ll H .            \tag{205}
$$
In particular this does not assume a bound for residues at neighboring poles before taking limits.

For $t\ge1$ split the integral at $v=t$. The part $v\le t$ has bounded second moment by Minkowski and (204). The remaining part has first moment $O_{K,B}((1+t)^{-B})$ for every B. Thus the expected first absolute mean on $[A,2A]$ is bounded. A nonzero top polynomial degree $l>0$ would make this time mean grow at least as a positive multiple of $A^l$ for that sample. Indeed the sum of the leading oscillations has limiting positive mean square by distinctness and is bounded, giving positive lower first mean. Apply Fatou to rule out this event. Now take the time mean of $\min(|V|^2,B_0)$ on $[A,2A]$ for fixed $B_0$. The cap makes this function of V Lipschitz, so the part $v>t$ can be discarded in expected time mean as $A\to\infty$. The remaining expectation is bounded independently of $B_0$. Use Fatou for the liminf of these time averages, restricted to (185), then monotone convergence as $B_0\to\infty$. For each sample the cap eventually exceeds the squared uniform bound of its finite sum, whose uncapped time average converges to the sum of the squared absolute coefficients. That sum therefore has bounded expectation on (185). Cauchy on at most $H-1$ terms proves (205).

### 1.68 Scalar comparison before absolute values

Use $B_\nu(A)$ of §1.63 and let $U_A$ be the vector of projected filtered **direct** coefficients there for $R=D=1$, with parity and derivative, on the same box, for $1\le|k|\le D_A$. Its norm is bounded by (95), also on each horizontal slice. Define the scalar
$$
               b_\nu(A)=\langle B_\nu(A),U_A\rangle,
$$
linear in the first entry. We still have (193) as a bound for these scalars. This did not use absence of poles. In place of (195) we prove, for every smooth w supported inside the specified product of arcs,
$$
                   \lim_{A\to\infty}\sum_\nu\widehat w(\nu)b_\nu(A)=0 .      \tag{206}
$$

Here is the precise use of the actual probe. Insert (146), (171) and (186) in the pairing before any triangle inequality over k. At a fixed J the product $\tau(\psi)\tau(\bar\psi)=m\psi(-1)$ cancels the minus in $\bar\psi(-k/d)$, leaving $\bar\psi(k/d)$ for $d\mid(J,k)$. The overall factor relative to (203) is $J^{-3}w_{mJ}$. Thus for $d\mid J$, $l\mid r\mid J$, apart from the mask and fixed scalars
$$
       J^{-3} d\,\mu(J/d)\mu(J/r)\mu(l)
                         \Delta(l)a_{r/l}\sqrt{r/l},
$$
the integrand in the limit at $t,\theta$ is
$$
      w_*\,z_{J/d}\bar z_{J/r}z_l\
      V(t-\log(rl))\
          \sum_{\substack{1\le |k|\le D_A\\d\mid k}}
                  \bar z_{k/d}\ \overline{(U_A)_k(t,\theta)} .               \tag{207}
$$
Here $w_*$ is the limiting $w_{mJ}$, $z_n$ is extended multiplicatively with the recorded sign at $-1$, and the letter $\mu$ in the scalar denotes the Möbius function. There is no independence between V and the last sum.

For justification first keep A and each of $J,d,r,l$ fixed. For every fixed radial shift and finite label range the weak limits pass through the first moments by (147), bounded moments of $w_{mJ}$ and truncation. This also applies to compact shift integrals. The limiting functions under the remaining radial integration have at most polynomial first-mean bounds **with the weight**, by (156) and its proof with the label polynomial in §1.55. For fixed labels this just uses $w_{mJ}\le w_J w_m$. Hence one may perform the full Schwartz integration on the limits. The convergence of the sum over J on compact sets, and after integration of the limits, is as after (171). The equality for arbitrary smooth w follows by its absolutely convergent Fourier expansion. This proves the representation (207) of the pairing in (206).

At fixed $d,\theta$ the final sum in (207) tends to zero in first mean and is bounded in second mean, even with the weight $w_*$ included **inside** both norms. Indeed for each sign, $(U_A)_k$ is a constant times
$$
             a_{|k|}|k|^{-1/2} f_{\theta,\pm}(\log|k|-t),
$$
with Schwartz functions from (179), (190) and projection on the two signs. Substitute $|k|=dn$ and apply (198) and (202) conditionally on deletion pattern, weight and parity in the **marginal** of (203). Its L² bound is uniform also in $\theta\in\mathcal J$. The convergence of the first mean is uniform for $A\le t\le A+1$ at the fixed angle. By (205) the selected rows have a single square-integrable envelope for the other, oscillating factor in (207). Truncate this envelope at a large fixed constant, use the first mean for the bounded part and Cauchy with the second mean for the remainder. This proves vanishing for every fixed choice of the divisors and angle. Integrate over the angular interval by bounded convergence using (205) and the uniform second moment. The argument is valid for arbitrary dependence on the wave, including pole positions chosen as functions of the character.

We check the tail over J uniformly as A grows. The estimate just before (172) with the unit probe, radial shift v and label cutoff $D_A$ gives the majorant
$$
                \ll_\epsilon J^{-3/2+\epsilon}
                                   (1+A+|v|+\log(2J))^2
$$
before multiplying by $|K(v)|$, since $\|U_A(t,\theta)\|\ll1$ on each slice. This makes the part $J>e^{A/8}$ negligible, as well as $|v|>A/2$ for all J. On the remaining range, $-t+v+\log(rl)\le -A/4$. Apply (147) in the conductor limit to the wave, and the weighted short sieve of §1.49 to the probe, with the finite label bound held fixed during that limit. The whole parenthesis can then be replaced by a constant. This gives a summable majorant for J and proves (206).

Now take scalar subsequences as in §1.63. By (193) and (206) the same Cauchy transform argument forces $b_0(A)\to0$. Thus
$$
            \|U_A\|^2=\langle U_A-B_0(A),U_A\rangle+o(1).                  \tag{208}
$$
Cauchy gives the lower estimate (180) by the box argument, just as (196) did. More explicitly the first vector in the inner product is the projected opposite term. Its far radial tail is bounded using (170) on the difference and (95) on the direct term. Its remaining norm has limsup bounded by the corresponding angular mean of quotient norms in §1.63. The direct squared norm has a limit by (179) with the parity and derivative. Thus if that limit is positive one may divide by its square root, and otherwise the estimate is automatic. Shrink the angular interval to the central angle and use (183)–(184) and (190) as before. We obtain matching, a contradiction proving (197).

In this argument the sparseness assumption concerns the **number of distinct ordinates per selected twist**, with an arbitrary fixed threshold. It is stronger than an estimate for the average of a bounded continuous function of the phases alone. There is no inference here that the constants in (197) stay positive uniformly as H increases.

### 1.69 Finite checks of the bounded-count proof

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [probe script](scripts/probe_r10.py) and [receipt](probe_r10.json) have four parts.

* The order census of the 120 matrices of $\mathrm{SL}_2(\mathbb F_5)$ at orders $1,2,3,4,5,6,10$ is $1,1,20,30,24,20,24$. For the faithful determinant-one doublet, an order-five element and its square have squared traces the two roots of $x^2-3x+1$. Negation gives the order-ten elements. The normalized second and fourth trace moments are one and two.
* For zero, one or two local roots chosen among the fourth roots of unity, take all 21 ordered choices. Compute in rational Laurent polynomials in the phase with coefficients in $\mathbb Q(i)$, to degree six in the indeterminate $p^{-1/2}$. Check the square-coefficient Euler series and normalization. In all 16 cases of nonzero first trace the leading tilted log mean changes sign if the tilt in (200) is omitted.
* For 42 moduli up to 64 and reduced positive ratios $a/b$ with $1\le b<a\le19$ prime to the modulus, both parities give 4482 cyclotomic tests of the primitive sum used in (203). The parity correction is nonzero in 3294 of them.
* In (202) take the eleven d in the script, $1\le n\le128$ and the two formal local roots of the [population test](scripts/population_r10.py) with period twelve. All 1408 comparisons agree. Omitting the terms indexed by $b>1$ changes 723. Conjugating the determinant alone also changes 723.

These are finite calculations. In particular the first part does not test a Chebotarev error, and the second does not test almost-sure divergence after the change of measure. The location premise, the passage to the limiting law, cancellation in (198), the point-support step and the uniform tail in (207) are paper arguments.

### 1.70 A lower proportion independent of the number of poles

**PROVED-FULL [implication | unchecked | class].** The following version of (197) interchanges the order of two quantifiers. It uses a logarithmic conductor average and the same all-twist location premise as (197). In the absence of matching fix I, M, the parity and the phase arcs as in (185). There is a **single** $c>0$ such that for **every** integer $H\ge1$ there is a $\delta_H>0$ with
$$
 \liminf_{\substack{Z\to\infty\\Y/Z\to\infty}}
 \frac1{\log(Y/Z)}
 \sum_{\substack{Z\le m<Y\\(m,M)=1}}\frac1{m^2}
 \sum_{\psi\bmod m}^{*}
 \mathbf1_{\left\{\begin{array}{c}
     \text{(185) holds, and there are H poles in } I\\
     \text{with pairwise ordinate distances }>\delta_H
 \end{array}\right\}}\ \ge\ c .                                             \tag{209}
$$
As before, “in I” refers to the ordinate condition $\Im s\in I$. For $H=1$ the separation condition is vacuous. The two-variable liminf concerns all sequences with both divergences. There is no asserted common positive separation as H increases. This is a count of **characters**, one per selected row. The lower bound is on the displayed logarithmic scale, not a positive proportion uniform in H on each single dyadic block.

In fact in every subsequential limit of the indicated laws of the closed sets of pole ordinates on a bounded closed interval containing the test interval in its interior, a positive mass on the prescribed phase event must contain a nonempty **perfect compact set** inside I. We will give the precise probability statement using a measurable event in the joint law. For unbounded I apply this statement to a bounded open subinterval. At each finite conductor the pole set on that closed interval is finite.

One consequence for the archive is an average upper test. For $N_\psi(I)$ the number of distinct poles there, it would suffice under location to find one choice of (185), a bounded open I, and **any** nonnegative increasing function $\Phi$ on the nonnegative integers with $\Phi(n)\to\infty$, for which
$$
 \liminf_{\substack{Z\to\infty\\Y/Z\to\infty}}\frac1{\log(Y/Z)}
       \sum_{\substack{Z\le m<Y\\(m,M)=1}}\frac1{m^2}
          \sum_{\psi\bmod m}^* \mathbf1_{(185)}\Phi(N_\psi(I))<\infty.        \tag{210}
$$
Indeed (209) would give a lower bound $c\Phi(H)$ for **every** H. It suffices even to have tightness along one such sequence. That means the limsup of the same weighted fraction with $N_\psi(I)\ge H$ in place of $\Phi$ tends to zero as H increases. A bounded ordinary first mean over all conductors up to X for every large X also suffices by dyadic summation. One may use the statistic (102) with a nonnegative cutoff equal to one on I in place of $N_\psi(I)$. Keep the order of limits specified there. These are still open upper estimates. They require no rate in the cutoff in (102) and no observation of nearly coincident zeros. They would give matching for **one** doublet at a time and hence the consequences in §1.29. This is a smaller target than the universal Artin and Dedekind clauses.

The new step is cancellation for the **dual** wave in (203). The ordinary large sieve has no general product of local densities for the set of moduli with selected primes deleted. A character vanishes at those primes. Simply clearing negative powers of all phases in a trigonometric test would set the test to zero on some of the very rows we have to estimate. We recover the needed density factor after logarithmic averaging. An excess of nearby reduced fractions is possible only in a restricted range of cusp heights. Both ends of this range matter. Different radial shifts give disjoint ranges **at the same coefficient length**, after the conductor integration is changed to a length integration. This use of the lattice of a point of the modular surface does not assume the wave is automorphic.

### 1.71 A density estimate outside one range of cusp heights

**PROVED-FULL [theorem | unchecked | universal].** Fix a squarefree positive integer P and a set S of its prime divisors. The condition $p\mid m\iff p\in S$ for $p\mid P$ has density
$$
     \alpha_S=\prod_{p\in S}p^{-1}\prod_{\substack{p\mid P\\p\notin S}}(1-p^{-1}).
$$
Write $\mathcal N(x)$ for the number of reduced fractions $a/m$ with $X\le m\le 2X$, this pattern and $|x-a/m|\le r$, allowing all integer numerators. For a fixed real $C_0\ge1$ take
$$
       B_0=X^2 e^{-t},\qquad r=1/(C_0 B_0),\qquad T=X^2 r=e^t/C_0 .
$$
Here $B_0$ is a length, unrelated to the small-prime cutoff B. Introduce the unimodular lattice height
$$
                 \mathcal H(x,B_0)=
        \left(\min_{(b,c)\in\mathbb Z^2\setminus\{(0,0)\}}
                    \{b^2/B_0+B_0(bx-c)^2\}\right)^{-1}.
$$
For t sufficiently large depending on $P,C_0$ and X sufficiently large, there are constants $c_1,c_2>0$ depending only on $P,C_0$ such that
$$
   \frac{\mathcal N(x)}{T}
        \ \ll\ \alpha_S+
             \mathbf1_{\{c_1 e^t\le\mathcal H(x,B_0)\le c_2 e^t\}} .        \tag{211}
$$
The implied constant **outside the indicator** is absolute. There is no level loss in the first term.

Use the lattice of vectors
$$
                  \left(m/X,\ (mx-a)/(Xr)\right)
$$
of covolume $1/T$. The points in question lie in $[1,2]\times[-2,2]$. If the second Euclidean successive minimum is at most $1/P$, the lattice multiplied by P has covering radius at most one, by using any two independent vectors of length at most one in this latter lattice and rounding both coordinates in their basis. Thus every residue class of $(m,a)$ modulo P has $O(T/P^2)$ points in the box, by tiling with bounded Voronoi cells. There are exactly $\alpha_S P^2$ permitted classes before imposing reduction. This gives the first term.

Otherwise Minkowski's second theorem gives a primitive vector from integers $(b,c)$ with
$$
                     |b|\ll PX/T,\qquad |bx-c|\ll P/X .                     \tag{212}
$$
We only need consider $\mathcal N(x)>0$. The vector of a counted reduced fraction must be independent of this primitive vector, because for $T$ sufficiently large the small vector has $|b|<X$. For the unimodular lattice defining $\mathcal H$ the vector in (212) has length at most $C_1(P,C_0)e^{-t/2}$, while the counted vector has length at most $4 e^{t/2}$. Their determinant is a nonzero integer. Hence the length in (212) in this unimodular metric is at least $e^{-t/2}/4$. For t large it is less than one, and a primitive vector that short is shortest, again by the integral determinant. This gives both bounds in the indicator in (211). Use the ordinary spacing $1/(4X^2)$ of distinct fractions in the interval to finish. One may take $c_2=16$. The lower bound for the vector, or equivalently the **upper** bound for the cusp height, is what makes the next summation possible.

For arbitrary coefficients $c_b$ supported on $1\le b\le C_0 B_0$, let $F(x)=\sum c_b\mathrm e(bx)$ in this paragraph, and put
$$
                         \mathcal E(x)= |F(x)|^2+r^2|F'(x)|^2 .
$$
Expand primitive characters by Gauss sums and extend the squares to all characters as in §1.49. At each modulus this gives at most $\sum_{a\bmod m}^\times |F(a/m)|^2$. The one-dimensional Sobolev inequality on intervals of radius r then gives
$$
 \begin{split}
 X^{-2}\sum_{\substack{m\in[X,2X]\\\text{pattern }S}}
            \sum_\psi^* \left|\sum_b c_b\psi(b)\right|^2
      &\ll \int_0^1\mathcal E(x)\mathcal N(x)/T\,dx\\
      &\ll \alpha_S\sum_b|c_b|^2+
          \int_{\{x\in[0,1]:\,c_1e^t\le\mathcal H(x,B_0)\le c_2 e^t\}}
                                         \mathcal E(x)\,dx .                \tag{213}
 \end{split}
$$
Indeed $\int_0^1\mathcal E\le(1+4\pi^2)\sum|c_b|^2$ by the specific choice of r. The constants in the two inequalities are absolute. One can take $X$ large after t to ensure $r<1/2$. The periodization is exact with the unrestricted numerator convention.

### 1.72 Conditioning long sums on the small phases

**PROVED-FULL [theorem | unchecked | class].** Take the actual coefficients or their conjugates in (198), a fixed smooth compactly supported f on the real line and the sums
$$
     W_\psi(t)=\sum_{n\ge1} a_n\psi(n)n^{-1/2}
                              f(\log n-2\log m+t).
$$
Use logarithmic averaging
$$
       \mathcal A_{Z,Y} D=
       \frac1{L}\sum_{Z\le m<Y}\frac1{m^2}\sum_{\psi\bmod m}^*D(m,\psi),
                                 \qquad L=\log(Y/Z).
$$
This notation includes all primitive characters. We may restrict moduli or characters when bounding a nonnegative quantity. We prove an unconditional estimate valid on any sequence $Z,L\to\infty$. The auxiliary letter n in the next two displays counting shifts is independent of the summation variable in the polynomial.

Fix B, put $P=\prod_{p\le B}p$ and fix a pattern S as in (211). Let g be a trigonometric polynomial in the coordinates outside S among these primes, evaluated at $z_p=\psi(p)$ on the pattern. Define, with the factors from §1.66,
$$
 V_{B,S}(z)=\int h(v)\prod_{\substack{p\le B\\p\notin S}}M_p(v)\,dv,\qquad
        h(v)=\frac{(1+v^2)|\widehat f(v)|^2}
                      {\int_{\mathbb R}(1+w^2)|\widehat f(w)|^2dw}.
$$
Assume $f\ne0$. For any finite collection $t_1,\ldots,t_n$ of sufficiently large positive numbers with pairwise distances sufficiently large depending on $B,g,f$, we have
$$
 \limsup_{Z,L\to\infty}
     \frac1n\sum_{i=1}^n\mathcal A_{Z,Y}
            \mathbf1_S |g(z)W_\psi(t_i)|^2
      \ \le\ C_f\,\alpha_S\int_{\mathbb T^{\{p\le B:p\notin S\}}}
                          |g|^2 V_{B,S}\,dz+\frac{C_{B,g,f}}n .             \tag{214}
$$
Haar measure on the torus has mass one. The constants may depend on the input doublet. Only the second one may depend on the pattern, level and polynomial, and the choices of thresholds may depend on all of these. The estimates below work for either conjugation.

**Proof.** Multiply g by a monomial in the nondeleted coordinates so its exponents are nonnegative. This preserves its absolute value on the selected rows. Thus use $g=\sum_d g_d z_d$, with d supported on these primes. On a block $X\le m\le 2X$ write $\lambda=m/X$ and
$$
          f_\lambda(v)= f(v-2\log\lambda),\qquad
          B_0=X^2 e^{-t}.
$$
The product is an ordinary Dirichlet polynomial with coefficients
$$
             c_b(\lambda,B_0)
               =\sum_{dk=b} g_d a_k k^{-1/2}
                                 f_\lambda(\log k-\log B_0) .
$$
No coprimality condition is placed on k. The characters themselves enforce all zeros. Both these coefficients and their $\lambda$ derivatives have support in $[1,C_0 B_0]$ for some fixed $C_0\ge1$. To remove the dependence on $\lambda$ use the Sobolev inequality on $[1,2]$ **before** applying (213), integrating the squared moduli of the polynomials for $c_b$ and $\partial_\lambda c_b$ in this free variable. Thus the finite coefficient lists depend only on $B_0,\lambda$ and the fixed data.

Cover the conductor average by the integral of these block upper bounds against $dX/(XL)$ on $[Z/2,Y]$, up to an absolute factor. Indeed each m is covered for $m/2\le X\le m$, and $\int_{m/2}^m X^{-2}dX/X=3/(2m^2)$. On the exceptional term in (213), for each $t_i$ change variables to $\log B_0=2\log X-t_i$. Now **at the same** $B_0,\lambda,x$ the two energy densities $\mathcal E$ for the ordinary and differentiated lists are identical across all i. The indicator intervals for $\mathcal H(x,B_0)$ are disjoint if
$$
                       |t_i-t_j|>\log(c_2/c_1)\quad(i\ne j).                \tag{215}
$$
Each full energy integral is $O_{B,g,f}(1)$ by Parseval, the finite sum in d and (95). The union of the $\log B_0$ integration intervals lies in an interval of length at most $2L+2\log 2+\max_i t_i-\min_i t_i$. Dividing by $Ln$ and taking the conductor limit **with the shifts fixed** yields the last term of (214). No uniformity in the number of shifts or in the maximum shift at finite Y was used.

For the first term in (213), Parseval on completely multiplicative unit phases identifies $\sum |c_b|^2$ exactly with the full-torus integral of the squared product. Use the conditional second moment in the proof of (199) at $T=\log B_0$ for $f_\lambda$ or its derivative. Thus the limiting integral at a fixed $\lambda$ for the first list is
$$
   \frac{c_a}{2\pi}
        \int |g(z)|^2
                 \int |\widehat f(v)|^2 \prod_{p\le B}M_p(v)\,dv\,dz ,
$$
where the torus now includes the deleted coordinates. Their factors integrate to one since g does not involve them. Differentiating $f_\lambda$ gives an additional multiplier $4v^2/\lambda^2$ inside the v integral for the second list. The bounds and convergence hold uniformly in $1\le\lambda\le2$, by the same Schwartz estimates and compactness. Both $\log B_0$ and its lower endpoint tend to infinity for each fixed finite set of shifts. Summing the two terms and integrating in $\lambda,X$ proves (214) with $C_f$ independent of g and B. In particular an estimate with an extra factor equal to the length multiplier from clearing g has been avoided.

### 1.73 Vanishing in first mean, including the dual

Here is the consequence of (214) in the order of limits needed for (209). For the sequence of blocks $Z,L\to\infty$ take any subsequence. Then
$$
                  \lim_{t\to\infty}
                    \liminf_{\text{that subsequence}}
                      \mathcal A_{Z,Y}|W_\psi(t)|=0 .                       \tag{216}
$$
More precisely, for every $\epsilon>0$ there are thresholds $t_0,g_0,n_0$ such that for every fixed collection of $n\ge n_0$ shifts above $t_0$ separated by more than $g_0$,
$$
              \limsup_{Z,L\to\infty}\frac1n\sum_i
                                  \mathcal A_{Z,Y}|W_\psi(t_i)|<\epsilon.    \tag{217}
$$
The latter implies (216) by selecting arbitrarily many separated violations and using the lower limit of a finite sum. The lower limit in (216) cannot simply be changed to an upper limit by that reasoning.

For fixed B and S, the limiting phase marginal of $\mathcal A_{Z,Y}$ on that pattern is bounded by $\alpha_S$ times unit Haar on the remaining coordinates. Indeed its mass is at most $\alpha_S+o(1)$ by dropping primitivity in the count and using periodicity of the pattern in the harmonic sum. The conditional uniformity follows as in (203), without requiring mass convergence, by testing trigonometric polynomials. Now $V_{B,S}$ is strictly positive continuous on a compact torus. Approximate $V_{B,S}^{-1/4}$ uniformly by a trigonometric polynomial g between half and twice this function in absolute value. Apply Cauchy to $|g W_\psi|$ and $1/|g|$ with the pattern imposed, including the average over shifts. Using (214) and the marginal bound gives
$$
    \limsup_{Z,L\to\infty}\frac1n\sum_i
                    \mathcal A_{Z,Y}\mathbf1_S |W_\psi(t_i)|
          \ \ll_f\ \alpha_S \int\sqrt{V_{B,S}}\,dz
                                     +O_{B,g,f}(n^{-1/2}).                  \tag{218}
$$
There are finitely many S once B is fixed. We can meet all their separation and size conditions simultaneously.

To sum the first terms, form a random subset of **all** primes by independent deletions with probabilities $1/p$. Its pattern up to B has probability $\alpha_S$, and almost surely the full deleted set has finite sum of reciprocals by $\sum_p 1/p^2<\infty$. For each such set apply (200)–(201) to the remaining primes only. The omitted part of $\sum_{p\le B}|a_p|^2/p$ is bounded, so the means and variances still have the same leading constants. This proves $\int\sqrt{V_{B,S}}\,dz\to0$ along the corresponding patterns. The integrals are at most one by Jensen. Hence the sum of the leading terms in (218) tends to zero as B increases. First choose B, then all the polynomials and separation thresholds, then n sufficiently large. This proves (217).

The result also holds for the fixed Schwartz functions in (179), with any fixed angular derivative and any fixed translation of their argument. To justify this step for the functions used here, cut off smoothly at $|\log n-2\log m+t|\le B'$ with a transition of width one. For the negative tail the Bessel amplitudes and any fixed number of derivatives have a bound $O((1+|v|)^D e^{v/2})$ at log argument v. For positive v they decay like $O(\exp(-c e^v))$. On a block $X\le m\le2X$ apply the Sobolev argument in $\lambda$ to each unit log interval, using the ordinary large sieve. At fixed t in the conductor limit the root mean square cost is bounded by a constant times the indicated amplitude and derivative bound times
$$
                         (1+e^{v-t})^{1/2}
$$
by (95), since the length is $O(X^2 e^{v-t})$. These bounds are summable, with tail tending to zero uniformly for $t\ge1$. The same summation applies before that limit by the uniform unit-interval mass bound from (95). Hence (217) transfers without requiring any uniform constants for (214) as the cutoff tends to infinity.

Take now any limiting law from (203), with $Z=Ye^{-L}\to\infty$ and $L\to\infty$. For this step there is no contrary sequence assumption. For $U(s)$ of (204) we conclude
$$
       \mathbb E_J|U(-t)|\longrightarrow0,\qquad
       \mathbb E_J\left|\int K(v)U(v-t)\,dv\right|\longrightarrow0
                                          \qquad(t\to+\infty).              \tag{219}
$$
Indeed the direct wave has the first assertion by (198) and the marginal of (203). At each fixed t this direct term is an absolutely convergent continuous function of the phases, including their zero values. For the second term of the discrepancy use
$$
          w_{Nm^2}\big(e^{-t+i\theta}\big)
                         =e^{t+i(\pi-\theta)}/(Nm^2).
$$
Thus its two signs have exactly the form in (217) with conjugated coefficients and character, the Bessel shapes just considered and a fixed log translation. Unit root factors and parity signs do not affect this upper estimate. Apply (217) to each sign on the same set of shifts, shifting the conductor interval by the fixed J. If the first assertion in (219) failed, take sufficiently many separated large t with the expected absolute value bounded below. At each fixed t the expectation of the absolute value in the limit is at most the lower limit before passage to the law, by weak convergence with caps. The direct estimate and (217) give a contradiction after summing over these t. Finally apply (204) and dominated convergence to the Schwartz integral, with the bound $O((1+|v|)^2)$ independent of $t\ge0$. This proves (219) without any location input.

### 1.74 The limiting sets and a uniform lower mass

Return to the location hypothesis. Fix a bounded open I with closure inside a larger bounded open interval. In recording the laws (203) at $J=1$, include the finite closed set $\mathcal F$ of actual pole ordinates in the closure of that larger interval. Use the Hausdorff metric on nonempty compact subsets and an isolated empty set. This is a compact metric space. We use the collection $\mathfrak M$ of **all** subsequential limiting laws along $Z\to\infty$, $L\to\infty$, with the normalization $1/A_M$ of (203). It is compact in the weak topology by tightness and diagonal extraction. For $J$ fixed, shifting both endpoints by division by J changes the measures on the original coordinates by total variation $O_J(1/L)$, by the bound on the number of primitive characters at each m. The extra weight $w_{mJ}$ in (203) may still be recorded separately. The marginal with this extra coordinate forgotten agrees with the law at $J=1$.

For a fixed angle and derivative, the frequency support of U on I, tested with the convention in §1.67, lies in the recorded limiting set $\mathcal F$ almost surely. For details take an open subinterval with rational endpoints and closure inside I. Apply (168) to just the rows with no pole there. Test the limiting law with continuous nonnegative cutoffs in the compact set variable supported where the closure of this subinterval is avoided, and with the absolute truncated reading capped at one. The truncated reading is continuous in the wave. The conductor limit followed by removal of the truncation, using (204), gives zero. Countably many such cutoffs, intervals and smooth Fourier tests dense on compact supports prove the inclusion as in §1.67.

There can be **no isolated point of this frequency support inside I**. If there were one, some kernel with smooth Fourier transform supported in I would give a nonzero exponential times a polynomial on filtering U. One can take a countable list of such kernels by using rational inner and outer intervals with the Fourier test equal to one on the inner interval. For any one of them a nonzero polynomial times an oscillation has strictly positive lower limit of the absolute value at positive infinity. This contradicts (219) by Fatou on an event of positive mass. Thus whenever the frequency support meets I, $\mathcal F$ contains a nonempty perfect compact subset inside I. For example choose two distinct support points in a compact subinterval of I, take disjoint smaller closed neighborhoods in its interior and repeat in each, with diameters tending to zero. Every new neighborhood is chosen with a support point in its interior. The binary construction gives such a compact subset because the support is relatively closed. These statements concern support in the limit, not the order of a pole at a finite conductor.

We now show that the event where this happens on the selected phase rows has mass bounded below **over the whole compact collection of laws**. Fix one nonzero K as in §1.53. For each real rational s and each angle in a countable dense set inside $(0,\pi)$ use the nonnegative reading
$$
     R_{s,\theta}(\mathcal D)=
      \min\left(1,\left|\int K(v)
                   \mathcal D(e^{s+v+i\theta})\,dv\right|\right).
$$
Multiply by a continuous phase cutoff between zero and one vanishing off (185) and positive throughout that event, including the indicated parity. Expectations of these products are continuous on $\mathfrak M$. Indeed the truncated readings are bounded continuous and the errors in expectation tend uniformly to zero by (204) on the whole collection, also for a fixed shift of s. The phase cutoff can be constructed from distances to the closed complements. The coordinates equal to zero are excluded.

If every such expectation were zero for some law, on the selected event the integrated wave would vanish for all the indicated parameters almost surely. It would vanish for all $s,\theta$ by continuity. To justify the latter apply (156) on compact parameter sets to the norm with first derivatives and then (204) with these norms, which gives almost sure local uniform convergence of the Schwartz integral. This also shows why an almost-everywhere identity in the angle is enough. The assertion survives the shift to each fixed J because the wave and phase marginal is the same. Hence (172) holds with (186) for all the supported masks. In fact use (207) at a fixed finite label, omitting the direct test vector, and the same bounds for passing to and summing the J limits. The V factor with zero derivatives vanishes for every fixed dilation on the selected rows. This gives exactly (172), including its differentiated version by the derivative bounds. Take the further subsequences needed for (174) at each level. The proof of §§1.60–1.63 would give matching. This contradicts the premise.

Consequently the open sets on which one of these expectations is positive cover $\mathfrak M$. A finite subcover and the positive minimum of the maximum over it give a constant $b>0$. Under **every** law in the collection the event that (185) holds and some reading in the finite list is positive has mass at least b. This is a measurable event on which the previous perfect-set assertion holds almost surely. This formulation does not need measurability of a choice of a perfect subset. In particular any subsequential limit of the pole-set and phase marginal admits this conclusion by passing further to a joint law.

For each fixed H the condition on the compact set that it have H points in I at pairwise distances $>\delta$ is open. So is the phase event relative to the phase space. As $\delta\downarrow0$ the masses of their intersection have lower limit at least b for every law, by the preceding result. By lower semicontinuity of open-set mass and compactness once more, one $\delta_H>0$ suffices to give mass $>b/2$ for every law. If the original measures had liminf below $b/2$, a subsequential limit and the open-set inequality would contradict this conclusion. Multiplying back by $A_M$ proves (209), for instance with $c=A_M b/2$.

A useful distinction is that (209) gives a **uniform lower proportion on the logarithmic scale** and thus a common positive lower bound along some ordinary subsequence as the required count increases. Indeed partition the logarithmic blocks into dyadic pieces, discarding at most two end pieces of bounded logarithmic mass. For each H at least one piece then has a positive fraction on its own $X^2$ scale bounded below independently of H. Take those pieces successively farther out. In (197) the ordinary lower bound holds for all sufficiently large Y at fixed H. The ordinary constants can depend on H. No relation between a requested growth function of the conductor and the attainable H has been proved.

### 1.75 Finite checks for the logarithmic test

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [height script](scripts/shell_r10.py) and [receipt](shell_r10.json) use integer Gauss reduction and rational comparisons.

* At $X=32768$, take $P\in\{2,3,5,6\}$, $C_0\in\{1,4\}$ and $T\in\{256,1024\}$ with $T>4P^2C_0$. There are 496 direction tests across fourteen grids. Of these, 184 satisfy the second-minimum condition, 214 are in the other case with a nonempty interval of reduced fractions, and 98 are in the other case with no hits. There are 517,114 hits counting each direction separately. The determinant is nonzero on all 255,046 pairs used for the second case. On that case the script checks (211) with $c_1=1/(4P^2 C_0^2)$ and $c_2=16$. Indeed the two-dimensional first minimum is at most $2P/T$ in (212), and passing to the unimodular metric costs at most $\sqrt{C_0T}$ in length. At $x=0$ all unreduced labels with numerator zero would be parallel and violate the upper height bound.
* At a common length, five successive height ranges with ratio $(16P C_0)^2$ have no overlap on any of the 706 test values, including endpoints. Dropping the upper height restriction gives multiple coverage on 190.
* Use small phases at 2, 3, 5 and 7 on all primitive rows at the 42 moduli listed in the script. Use the test $\prod(3+z_p+z_p^{-1})$ over the active coordinates times the short model with coefficients $1+(n\bmod 3)$ up to 17. All 312 cyclotomic comparisons agree when denominators are cleared within the pattern. On 182 rows some coordinate is missing. Multiplying by a monomial involving **all** the primes would erase 177 nonzero readings there.

These checks do not bound a limiting measure. In particular the height calculation tests the finite lattice part of (211), not the interchange of the conductor and shift integrals, the endpoint dependence in (214), the first mean at critical variance or the topological assertion after (219).

### 1.76 Large total pole order without any location hypothesis

**PROVED-FULL [theorem | unchecked | class].** Use §1.44 with **no location hypothesis** on the base input, twists or auxiliary functions. Write $\rho_0$ for the fixed irreducible scalar-at-infinity doublet, allowing any fixed twist, and put
$$
 \begin{split}
 L_\psi(s)&=L(s,\rho_0\otimes\psi),\qquad
 p_\psi(\rho)=\max(0,-\operatorname{ord}_{\rho} L_\psi),\\
 \mathcal B_\psi&=\sum_{\rho=\beta+i\gamma}
                          p_\psi(\rho)e^{-2\pi|\gamma|}.
 \end{split}                                                               \tag{220}
$$
The sum is over actual poles. It is finite at each conductor. Keep M, either prescribed parity and any fixed finite list of open arcs as in (185). Suppose there is no matching cuspidal representation. Then there is $c>0$ such that for **every** fixed $H>0$
$$
 \liminf_{\substack{Z\to\infty\\Y/Z\to\infty}}
 \frac1{\log(Y/Z)}
 \sum_{\substack{Z\le m<Y\\(m,M)=1}}\frac1{m^2}
 \sum_{\psi\bmod m}^{*}
           \mathbf1_{(185)}\mathbf1_{\mathcal B_\psi>H}
                        \ \ge\ c .                                         \tag{221}
$$

In particular the following strengthens the height, local prescriptions and multiplicity conclusion of (142).

* For **every fixed real C** we may count just the poles at
$$
                  |\gamma|\le (2\pi)^{-1}\log\log m-C                       \tag{222}
$$
in (220)–(221), with the same c. Indeed the total order per unit interval is $O(\log(m(2+|\gamma|)))$ by the fixed Brauer list and its completed logarithmic derivatives at $2+it$ as in §1.47. Thus the omitted weight is $O_C(1)$, which can be absorbed by increasing H. This forces arbitrarily large total order **on the same twist**, counting multiplicities. It need not give H distinct poles in this version. The result for distinct poles in a prescribed interval in (209) uses location.
* For each fixed H and C there are also $c_{H,C},\lambda_{H,C}>0$ such that in $[\lambda_{H,C}Y,Y]$ the corresponding count of primitive twists is at least $c_{H,C}Y^2$ for all sufficiently large Y. Otherwise a sequence up to Y would have $o(Y^2)$ such twists, contradicting (221) on taking $Z=Ye^{-L}$ with $L\to\infty$ sufficiently slowly, as after (172). A small fixed lower cutoff then costs at most $\lambda^2Y^2+O(Y)$. In this ordinary count the constants can depend on H and C.

Matching for a doublet is therefore equivalent to tightness of (220) on just **one** sequence of such long logarithmic blocks and one choice of (185). Matching implies entireness of the twists as in §1.23. Conversely either tightness of the charge or tightness of the multiplicity count in (222) for one fixed C suffices. As for (210), a bounded mean of any increasing unbounded nonnegative function of the charge on that sequence would do. We have no such upper estimate. This is an unconditional reduction for the scalar doublets relevant to [Artin](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51). The other representations in the universal statement are not covered by this test.

**Mechanism.** A bounded analytic multiplier with zeros of the specified orders cancels the actual poles. A bounded charge must give a nonzero limiting multiplier on the frequency axis. The limiting wave can then have only discrete frequency support, which contradicts (219) unless it vanishes. Mapping the ordinary unit-width critical strip to the disk would naturally give $\pi$ in (220). To get **twice** that exponent we use three additional facts.

1. The primitive large sieve at length $X^2$ makes the direct approximation error have the *same affine exponent* as the reflected wave on both outer lines. Clearing poles on a wide strip now permits evaluating the direct wave on a moving interior edge just to the right of $1/2$.
2. Work on a strip of width $1/2$ in a new variable. Its image widens near the middle and near two heights that grow like the cutoff in (222). The small extra width in between is paid for by the exponential weight. This retains the **endpoint** $2\pi$ without a logarithmic loss.
3. The other edge still has to pass to the left of zero. A bilinear first mean supplies the uniform integrability as its extra width shrinks. In this argument the multipliers can depend on **all** the poles of their respective rows.

The proof does not assert optimality of $2\pi$ among all possible methods.

### 1.77 A moving strip and its multiplier

Use the unique dyadic block $X\le m<2X$, $X=2^j$, for each large m. Fix H in (221). Throughout this proof use
$$
 l=\log X,\qquad d=l^{-1/4},\qquad T_*=\frac{\log l}{2\pi},\qquad
                       T=T_*-C_0 .
$$
Choose $C_0>2$ sufficiently large depending on H below. It is independent of the desired shift C in (222). Take X large after all fixed constants. On $0<\Re z<1/2$ use
$$
 \Omega(z)=\tfrac14+(1+d)(z-\tfrac14)
       +\eta\sum_{j\in\{0,T,-T\}}\tan\!\left(\kappa(z-\tfrac14-ij)\right),
           \qquad \kappa=1/4,\quad\eta=1/100 .                              \tag{223}
$$
This map is bi-Lipschitz on the closed strip, with $|\Omega'-1|<1/40$ eventually. Indeed $|\tan|\le1$ and $|\sec|^2\le\sec^2(1/16)$ there. Integrate the derivative difference on any segment. The image $\mathcal S$ of the open strip is exactly
$$
                    -h(y)<\sigma<1/2+h(y),\qquad s=\sigma+iy .
$$
To see this, on each vertical line the imaginary part increases strictly from minus to plus infinity. On every horizontal image line the real part varies strictly with the original real coordinate by injectivity and orientation. At the two edges the same original ordinate t gives the same image ordinate y, and
$$
 \begin{split}
 |y-(1+d)t|&\le3\eta,\\
 h(y)&=\frac d4+\eta\sin(\kappa/2)
           \sum_{j\in\{0,T,-T\}}
                  \frac1{\cosh(2\kappa(t-j))+\cos(\kappa/2)}\\
     &\asymp d+\sum_{j\in\{0,T,-T\}}
                       e^{-|y/(1+d)-j|/2}.
 \end{split}                                                               \tag{224}
$$
All comparison constants here are absolute. For large X, $d/4\le h(y)<1/100$ and $|h'|<1/10$ by (223). In particular uniformly for $|y|\le T+2$,
$$
    h(y)\gg \exp\big(-(T-|y|)_+/2\big),\qquad h(y)\gg e^{-|y|/2}.            \tag{225}
$$
We use the second bound also for all real y. For the first, $dT=o(1)$ is important.

Map the original strip in z to the disk by $\Phi(z)=\tan(\pi(z-1/4))$. At each actual pole in $\mathcal S$ take the disk point $a_\rho=\Phi(\Omega^{-1}\rho)$. Let $B_\psi(s)$ be the Blaschke product of these points repeated with multiplicities $p_\psi(\rho)$, composed with $\Phi\circ\Omega^{-1}$. Use the usual factors $(|a|/a)(a-u)/(1-\bar a u)$ in the disk variable u for $a\ne0$, and u for $a=0$. It converges for each row by the unit-interval count and
$$
 1-|\Phi(z)|^2=
 \frac{2\cos(2\pi(\Re z-1/4))}
      {\cosh(2\pi\Im z)+\cos(2\pi(\Re z-1/4))}.
$$
This bounded multiplier cancels all the poles of the completion inside $\mathcal S$ by the endpoint argument of §1.24.

On $\mathcal B_\psi\le H$ we have
$$
            \sum_{\rho\in\mathcal S}p_\psi(\rho)(1-|a_\rho|)
                          \ll 1+H .                                        \tag{226}
$$
Indeed $|\Im\Omega^{-1}\rho|\ge(|\gamma|-3\eta)/(1+d)$. Through $T_*$ use $dT_*=o(1)$, then bound the tail by $O(l e^{-2\pi T_* /(1+d)})=O(1)$ using the unit count. No lower bound for distance to either vertical boundary is required. The disk products on such rows cannot converge locally uniformly to zero. In fact the mean of the negative logarithm of their modulus on $|u|=1/2$ equals
$$
       \sum_{\rho\in\mathcal S}p_\psi(\rho)
                   \big(-\log\max(1/2,|a_\rho|)\big)
                 \le 2\sum_{\rho\in\mathcal S}p_\psi(\rho)(1-|a_\rho|).
$$
Use the circle mean for one factor and monotone convergence. Thus the maximum modulus there is bounded below independently of X.

For a sufficiently large fixed R chosen after $C_0$, set
$$
 q_\psi(s)= B_\psi(s)
          \exp\big((s-1/2)^2-R\cos(2\pi(z-1/4))\big),
          \qquad z=\Omega^{-1}(s).                                        \tag{227}
$$
Throughout $\mathcal S$ we have $|q_\psi(s)|\ll e^{-y^2}$. The real part of the cosine is $\sin(2\pi\Re z)\cosh(2\pi\Im z)$. For $T\le |y|\le T+1$, on the segments
$$
                   -d/8\le\sigma\le 1/2+h(y)/2
$$
it is $\gg e^{2\pi T}$. Indeed by (224)–(225) the distance to each edge has a fixed lower bound there, hence so does the corresponding real distance in the original strip by bi-Lipschitz control. For $|y|\ge T$ on the line $\sigma=-d/8$ it is also $\gg e^{2\pi T}$. In detail the distance to the edge is $\gg h(y)$ by the slope bound, and the term at the nearer signed T in (224) gives
$$
                h(y)e^{2\pi |y|/(1+d)}
                              \gg e^{2\pi T}
$$
on that whole range. These estimates will pay for the horizontal edges **and** the tails of the reflected integral. Constants in these lower bounds are independent of the fixed $C_0$ for X sufficiently large.

### 1.78 Clearing the wide strip before the narrow one

Define the polynomial and a second strip by
$$
            S_\psi(s)=\sum_{n\le X^2} a_n\psi(n)n^{-s},\qquad
               -b<\sigma<1+b,\qquad b=1/16 .
$$
Use Q for the Blaschke product of the actual poles repeated by order in this **wide** strip, composed with its disk map
$$
        s\longmapsto\tan\!\left(\frac{\pi(s-1/2)}{2(1+2b)}\right).
$$
It is unrelated to the character function Q of §1.1. The products converge by the same estimate as in (226), now for each conductor separately. They extend across compact boundary segments with modulus one. Indeed all poles have real parts in $(0,1)$, so the only possible limit points on the circle are the two images of the infinite ends. Alternatively use interior limits on the sides with $|Q|\le1$.

Outside $o(X^2)$ individual primitive twists in each block we have
$$
       |Q(s)(L_\psi-S_\psi)(s)|
           \le X^{1-2\sigma}\exp\{O((1+\log l)^2)\}
          \quad(-b<\sigma<1+b,\ |y|\le T+2).                               \tag{228}
$$
No bound on $\mathcal B_\psi$ is used here. On the vertical sides first take $|y|\le 2l^2$. At $1+b$ apply the primitive large sieve to the tail above $X^2$ using (95). The root mean square normalized by division by X on $n\asymp W$, $W\ge X^2$, is at most
$$
                  O_b(X^{-1}W^{-b}).
$$
After summation this costs $O_b(X^{-1-2b})$. At $-b$ use the functional equation and absolute convergence for $L_\psi$, giving $O(X^{1+2b}(2+|y|)^D)$, and the primitive large sieve for the whole polynomial, costing $O(X^{1+2b})$ in normalized root mean square. First derivatives on the polynomials and the right tail cost a factor $O_b(1+\log W)$ on each block. Thus by one-dimensional Sobolev on unit intervals and Markov, apart from the stated exception, the two vertical bounds on $|L_\psi-S_\psi|$ are at most $X^{1-2\sigma}l^{C_1}$ for some fixed $C_1$. This is the balance at length $X^2$.

Choose horizontal edges with absolute heights between $l^2$ and $l^2+1$ as in (154). Apply the maximum principle to
$$
             Q(s)(L_\psi-S_\psi)(s)X^{2s-1} e^{(s-1/2)^2}.
$$
The Gaussian absorbs (154) and the trivial polynomial bound there. This proves (228) by removing the Gaussian at the indicated heights.

We show that for those surviving rows with $\mathcal B_\psi\le H$, on the curved edge
$$
 \boxed{\quad
 |B_\psi(s)(L_\psi-S_\psi)(s)|\le e^{-c_1 h(y)l},
      \qquad \sigma=1/2+h(y)/2,\quad |y|\le T+1 .
 \quad}                                                                     \tag{229}
$$
Here $c_1>0$ is absolute. Put $\lambda=\pi/(1+2b)$. For such y, by splitting at $T_*$ as in (226),
$$
        \sum_\rho p_\psi(\rho)e^{-\lambda|\gamma-y|}
              \ll (1+H)l e^{-\lambda(T_*-|y|)} .                           \tag{230}
$$
Indeed below $T_*$ compare with the charge, costing $e^{\lambda|y|+(2\pi-\lambda)T_*}$. Above $T_*$ use the unit count. The constants are independent of $C_0$.

Take the point on the edge as centre and radii between $h(y)/16$ and $h(y)/8$. Each disk stays inside $\mathcal S$, with $\sigma'\ge 1/2+3h(y)/8$ throughout. There exists such a circle on which
$$
             -\log |Q|\ll (1+\log(1/h(y)))
                        \sum_\rho p_\psi(\rho)e^{-\lambda|\gamma-y|}.
                                                                            \tag{231}
$$
For one pole the negative logarithm of its factor is the Green function of the wide strip. By vertical translation in its disk distance, translate y to zero. At distances $|\gamma-y|\ge2$ the logarithm is $O(e^{-\lambda|\gamma-y|})$, by the disk identity after (225) with the rescaled strip and the formula for a factor. Explicitly $1-|b_a(u)|^2=(1-|a|^2)(1-|u|^2)/|1-\bar a u|^2$, u is in a fixed compact disk, and the modulus is bounded away from zero there for these separated points. At nearer poles the negative log is at most a fixed constant plus $\log^+(1/|s'-\rho|)$ by compactness and the nonvanishing conformal derivative. Its circle supremum has radial average $O(1+\log(1/h(y)))$ on the stated range by integrating the logarithm of inverse distance to the radius $|s-\rho|$. Summing the averages proves (231).

By (225), with $v=(T-|y|)_+$, the right side of (231) divided by $h(y)l$ is at most
$$
              O\big((1+H)e^{-\lambda C_0}(1+v)
                                  e^{-(\lambda-1/2)v}\big).
$$
This also covers the overhang of one unit. Fix $C_0$ large enough that the ratio is below $1/8$ throughout. Also $(1+\log l)^2=o(h(y)l)$ by $h\ge d/4$. On this circle divide (228) by Q and multiply by $B_\psi$. The product in (229) is analytic **inside** the circle, so the maximum principle proves (229). This is where cancellation of the actual poles by a row-dependent multiplier replaces any need to split a cluster of residues.

### 1.79 The two different tails of the contour

Let $F_\psi^{\le}$ denote the direct wave in (82) truncated at $n\le X^2$. In $D_\psi$ replace just the direct wave by $F_\psi^{\le}$ and denote the result by $D_\psi^{\le}$. The opposite wave, including the root number and Fricke scale, is unchanged. Set
$$
 K_\psi(v)=\frac1{2\pi}\int_{\mathbb R}q_\psi(1/2+it)e^{itv}\,dt .
$$
For each row this is a Schwartz kernel with transform
$$
 \int K_\psi(v)e^{(1/2-s)v}\,dv=q_\psi(s)
                         \qquad(-d/4<\Re s<1/2+d/4).                       \tag{232}
$$
Indeed any fixed vertical line in that smaller strip admits a shift by Cauchy's theorem and the Gaussian, then use Fourier inversion. For decay at a given real part use lines a little farther to the two sides. Uniform bounds needed later are
$$
       |K_\psi(v)|\ll
          \begin{cases}
            e^{-(1/2+d/8)v},&v\ge0,\\
            C_n(1+|v|)^{-n},&v<0
          \end{cases}                                                       \tag{233}
$$
for every fixed n. For the first shift to $-d/8$. For the second use (225) and the slope bound there. The distance from $1/2+it$ to the boundary is $\gg e^{-|t|/2}$. On a disk of a sufficiently small constant times that radius the Gaussian bound is $O(e^{-t^2/2})$. Hence every fixed derivative on the line costs at most $O_n(e^{-t^2/2+n|t|/2})$, uniformly, and we may integrate by parts. These estimates are independent of the row.

Use the following convention here. A quantity is small in block mean if the sum of its absolute value over the indicated rows divided by $X^2$ is $o(1)$. For fixed Z in the upper half-plane, on the rows with $\mathcal B_\psi\le H$ outside the exceptions of (228), we have in block mean
$$
                       \int K_\psi(v)D_\psi^{\le}(e^v Z)\,dv=o(1).          \tag{234}
$$
We may take Z in a fixed compact and include fixed derivatives.

To prove this, multiply the integrand of (84) including its normalization by $q_\psi(s)$. In twisted notation replace N by $Nm^2$. After removing $L_\psi(s)$ the conductor powers cancel exactly and we have the gamma and angular bounds of §1.47. Consider the region between the left edge $-d/8$ and the right edge $1/2+h(y)/2$. For each sign choose one horizontal segment between absolute heights T and $T+1$ on which $|L_\psi|\le X^{C_2}$, with a constant independent of fixed $C_0$ for X large enough. This follows by averaging the argument of (154) in the height as well. Each nearby zero contributes $O(1+\log^+(1/|y-\gamma|))$ to the horizontal integral of the simple kernel, of bounded integral over that unit interval. There are $O(\log X)$ such zeros, and distant ones cost $O(\log X)$ altogether. Here T tends to infinity. The argument applies to the fixed lists of numerators and denominators together.

The integrand is holomorphic in this region by the cancellation in (227), including at the potential gamma pole at zero by the completion. On the two chosen horizontal segments and also on the full left tails outside them, the last estimate of §1.77 gives
$$
                 |q_\psi(s)|\ll e^{-y^2}
                        \exp\{-c_2 R e^{-2\pi C_0}l\}.                     \tag{235}
$$
On the left tails the functional equation on $-d/8$ and absolute convergence on $1+d/8$ give $|L_\psi|\ll X^{1+d/4}d^{-2}(2+|y|)^D$ by the degree-two Euler bounds. Choose R fixed after $C_0$ sufficiently large to absorb both estimates and the trivial bound for $S_\psi$ on the horizontal segments. Thus the compact right integral differs negligibly from the **whole** upward left integral. This latter integral is exactly the $K_\psi$-average of the opposite term of (82), with the factor $\varepsilon_\psi$ included. For (232) at the left edge, convergence of the interchange for each fixed row uses a line strictly between $-d/4$ and $-d/8$ to estimate $K_\psi$ at positive infinity. The multiplier on the left has the original argument s. No invariance of $q_\psi$ under reflection is assumed.

On the right curve replace $L_\psi$ by $S_\psi$ by (229). The integrated loss tends to zero by $h\ge d/4$, the slope bound and the Gaussian. For this polynomial the integrand on the right moves to $\Re s=1/2$ with no residue, using (235) at the ends. Extend that vertical line to infinity. The extension error is small **in block mean**, since on $1/2+it$ the normalized root mean square of $S_\psi$ is $O(\sqrt{1+\log X})$ by the primitive large sieve and (95). The Gaussian beyond $T=T_*-C_0$ absorbs this, since $T^2/\log l\to\infty$. This estimate allows the two chosen heights to depend on the row by bounding the entire tail beyond T for all rows. Fourier inversion on the central line now gives the $K_\psi$-average of $F_\psi^{\le}$. Indeed (84) for a finite polynomial alone may be shifted there, since no gamma pole is crossed. This proves (234).

The two extensions to infinite contours were different. On the direct term replacing the raw function by the polynomial **before** extending is essential to this proof. On the left the uniform Gaussian alone at T does not pay for $X^{1+d/4}$. The extra decay in (235) does.

### 1.80 Uniform radial integrability for the truncated discrepancy

For any compact $\mathcal K$ as in (147) we claim
$$
 \lim_{A\to\infty}\limsup_{X\to\infty}
 X^{-2}\sum_{X\le m<2X}\sum_\psi^*
       \int_{|v|>A} |K_\psi(v)|\,\|D_\psi^{\le}(e^v\,\cdot)\|_{\mathcal K}\,dv
                                =0.                                      \tag{236}
$$
The bound holds without imposing the charge condition. On the negative side of v the direct polynomial and the untruncated dual term both have bounded normalized root mean square uniformly. For the dual use (148) with length $X^2 e^v\le X^2$. For the direct use it with length $e^{-v}$, keeping $W\le 2X^2$ by the sharp coefficient cutoff. The factor $\sqrt{1+W/X^2}$ is bounded, and the ordinary dyadic sum remains bounded even for $e^{-v}\gg X^2$. The sharp cutoff may be imposed on the coefficient lists before Mellin separation. This is one reason to retain the direct polynomial in (234). On the positive side through $v_0=\frac1{20}\log\log X$, use (156) with (233). The discarded direct tail there is exponentially small by (82).

Here is the extra estimate for **all** $v\ge v_0$ with $l=\log X$,
$$
 X^{-2}\sum_{X\le m<2X}\sum_\psi^*
          \|D_\psi^{\le}(e^v\,\cdot)\|_{\mathcal K}
      \ll_{\mathcal K} (1+\log l)^2+
                     e^{v/2}\left(\frac{1+\log l}{l}\right)^{1/2}.          \tag{237}
$$
The direct wave is bounded here. Write $u=e^v$. Use (148) for the dual blocks $W<X^2$. For the remaining W repeat (157)–(159) with dyadic cutoffs $P_0\asymp l^4$, $P_1\asymp X^{1/4}$, **fixed across v**. The first prime factor is short enough for the weighted sieve, and $W/P\gg P$ throughout, as required by (157). Neither the error count in (158) nor (159) has an upper restriction on W. In the sum over the prime blocks use
$$
 \sum_{P_0\le P<P_1,\ P\ {\rm dyadic}}\frac1{\log P}
                        \ll 1+\log l,\qquad
 \sum_{P_0\le P<P_1,\ P\ {\rm dyadic}}\frac1{\sqrt P\log P}
                        \ll \frac1{\sqrt{P_0}\log P_0}.
$$
Thus after removing $A_W$ the bilinear terms cost
$O((1+\log l)^{3/2}+\sqrt{W/X^2}/l^2)$, and the two squared-error bounds after taking square roots cost
$O((1+\sqrt{W/X^2})\sqrt{(1+\log l)/l})$. The sums of $A_W$ and of $A_W\sqrt{W/(X^2u)}$ are bounded independently of u. This proves (237). In particular integrating from $v_0$ with (233) now costs at most
$$
              O\big((1+\log l)^2 l^{-1/40}
                      + l^{-1/4}\sqrt{1+\log l}\big)=o(1).
$$
This proves (236). Merely integrating the bound of (147) would have cost order $1/d$ on this end. The gain in (237) is obtained on the growing term before integration. No estimate of B or its derivatives at its zeros is needed.

### 1.81 Passing a different multiplier on every row to the limit

In (203) with $J=1$, $Z=Ye^{-L}\to\infty$ and $L\to\infty$, record also the indicator of $\mathcal B_\psi\le H$ and the **disk** products underlying $B_\psi$. Use the discrete indicator and the topology of locally uniform convergence on the disk. The holomorphic functions bounded by one there form a compact metrizable space by the normal family theorem. Take any joint subsequential limit including the original waves, parity and phases, and call the limiting indicator $J^\prime$ and disk function b. The bound after (226) gives $b\not\equiv0$ almost surely on $J'=1$.

In the limit the map of (223) is
$$
          \Omega_\infty(z)=z+\eta\tan(\kappa(z-1/4)).
$$
The two other tangents have opposite imaginary limits, cancelling on compact subsets. Local inverses converge on compact subsets of the image by the derivative bound and local uniform convergence, or Rouché's theorem. The entire line $\Re s=1/2$ lies in this open image by the middle term of (224). Replace the disk product and the map by their limits in (227) to define q, and use (232) on the line to define K. The kernels converge uniformly on bounded v intervals whenever the disk products converge on compact sets, by the uniform Gaussian. This also gives convergence for the bounded continuous readings below when passing to a joint weak law, since the tail bound in the frequency integral is independent of the disk product. We have a Schwartz multiplier by the derivative estimates of (233), analytic in a neighborhood of each point of the frequency line. On $J'=1$ it cannot vanish identically.

For every fixed angle $\theta$, almost surely on $J'=1$,
$$
                    \int K(v) U(s+v)\,dv=0
                \quad(s\in\mathbb R),\qquad
                  U(s)=\mathcal D(e^{s+i\theta}).                           \tag{238}
$$
Indeed take a rational s. Truncate at $|v|\le A$, cap the absolute reading at one and multiply by the indicator. At fixed A we can use the original $D_\psi$ in place of $D_\psi^{\le}$ in the truncated integral with negligible error by (82) on a fixed compact. The resulting reading passes to the limiting law by continuity. Its expectation tends to zero as A increases, by (234), (236) and dyadic summation. Exceptional pairs of (228) have vanishing mass and cost at most one per pair with the cap. On the limiting side remove the truncation using (204) and (233). Since U is almost surely tempered by (204), continuity gives the assertion for all s.

Consequently on $J'=1$ the frequency support of U is discrete. Indeed in the convention of §1.67 its distribution is killed by $q(1/2+it)$, analytic near the line with only isolated zeros there. But this support has **no isolated point**, by the argument following (219) on rational bounded intervals. That argument only requires (219) for deterministic smooth tests of compact Fourier support. More explicitly take a countable family of Fourier cutoffs equal to one on rational inner intervals and zero outside rational outer intervals. An isolated support point would give a nonzero exponential times a polynomial after filtering by some cutoff on an event of positive mass. Its absolute value would have positive liminf, contradicting (219) by Fatou. There is no independence assumption between the multiplier and U. Applying this at countably many dense angles and using continuity gives
$$
                      \mathcal D\ne0\quad\Longrightarrow\quad J'=0
                       \qquad\text{almost surely}.                          \tag{239}
$$

For clarity, the **unconditional** part of the compactness proof in §1.74 gives a common lower bound $b_*>0$ for the mass where (185) holds and $\mathcal D\ne0$ in every limiting law if there is no matching. Use the compact collection of laws on the original coordinates alone, independent of H. The event is open by nonzero point evaluations and openness of (185), so its mass is lower semicontinuous. If this mass were zero for any law, then $\mathcal D=0$ on the selected event, also for every fixed J by the shift of endpoints in §1.74. This directly gives (172) for all supported masks by the fixed-label bounds there, taking any one nonzero K with smooth compact Fourier support. The angular derivative is zero on the same event. Equations (173)–(196) starting from this masked identity yield matching. This implication uses (170) at fixed shifts, (156) and the geometric and Hecke steps. It needs neither (155) nor (166)–(168), whose role was to **deduce** the masked identity from an interval without poles under location. Compactness gives the claimed positive minimum even when the joint laws and multipliers are subsequently chosen separately for each H.

By (239) the open event (185) and $J'=0$ has limiting mass at least $b_*$. The open-set inequality for any subsequence attaining a putative smaller lower limit gives (221), for instance with $c=A_M b_*/2$. All the auxiliary thresholds and kernels may depend on H, while c does not. This proves (220)–(222).

### 1.82 Finite checks for the moving strip

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [strip script](scripts/strip_r10.py) and [receipt](strip_r10.json) use rational arithmetic. The Machin expansion with signed remainders gives $.1591549430918953<1/(2\pi)<.1591549430918954$.

* At polynomial length $X^u$ take $u=j/16$ for $1\le j\le64$, $b=1/(2k+4)$ for $1\le k\le12$ and $\sigma=i/32$ for $1\le i\le31$. The direct large sieve at the two outer edges, including reflection at the left, gives exponents $\max(1+2b,u(1/2+b)+(u/2-1)_+)$ and $(u/2-1)_+-u(1/2+b)$, respectively. Among 23,808 affine interpolations there are 372 equalities with $1-2\sigma$ exactly at $u=2$. The other 23,436 are strictly larger. This concerns these upper envelopes only.
* In (224) use $T=2k\log 2$ for the ten k in the script, $t=2n\log 2$ with $|n|\le 2k$, and five independent values of d from $2^{-7}$ to $2^{-32}$. The width calculation uses alternating bounds for the sine and cosine at $1/8$. There are 2730 interior or endpoint cases and 2680 beyond. The excess over $d/4$ lies between $1/1800$ and $1/400$ times the sum of the three exponentials in original t coordinates. Deleting the two moving terms would make even the **full width increment h** at an endpoint smaller than $1/1800$ in 80 cases.
* In the ordinary half-strip disk map take $\tan(\pi(\Re z-1/4))=i/5$ for integers $-4\le i\le4$ and $e^{2\pi\Im z}=2^n$ with $-8\le n\le8$. Take the second point on the same grid with n restricted to $-7,-1,0,1,7$. There are 6885 comparisons of the disk distance formula in (231). Omitting conjugation in the denominator changes 5184. The four multiplicities give 27,540 evaluations of the squared modulus to the indicated power. Replacing that power by one changes 20,520 readings off the diagonal. At the 45 coincidences the zero value alone would not distinguish higher orders.

The finite grids do not test a distribution of arithmetic poles. They do not certify (228), passage to the limit in (238), the implication from (172) to matching, or any assertion that a critical-line zero has a specified sign.

### 1.83 A signed transport test at the scale of the mean zero spacing

**PROVED-FULL [theorem | unchecked | class].** The preceding result admits a signed strengthening, still **without location**. A negative order is now allowed to move to a nearby positive order of the *same* function. Keep all restrictions of (221), including the fixed parity and local prescriptions. Use each order as a number of individual integer copies. At conductor m, take the copies of actual poles in (222), for any one fixed C. Permit partial matchings of these copies to copies of actual zeros of the same raw $L_\psi$ in the open critical strip. A zero of order j has capacity j. The price of leaving a pole at $\rho$ unmatched is $e^{-2\pi|\Im\rho|}$. The price of a pair $(\rho,\zeta)$ is
$$
                 (\log m)\,m^{|2\Re\zeta-1|}\,|\rho-\zeta|.
$$
Let
$$
 \mathcal P_\psi=
  \min_{\text{partial matchings}}\left\{
    \sum_{\text{unmatched }\rho} e^{-2\pi|\Im\rho|}
          +(\log m)\sum_{\text{pairs }(\rho,\zeta)}
                    m^{|2\Re\zeta-1|}|\rho-\zeta|\right\}.                  \tag{240}
$$
The minimum exists. A pair more expensive than omission can be dropped, leaving a finite set of possible zeros. Use only large m. If there is no matching cuspidal representation, **(221) holds with $\mathcal P_\psi$ in place of $\mathcal B_\psi$**, with the same lower bound independent of the required price H. The ordinary positive proportion for each fixed threshold follows as before. The word matching in (240) refers only to the finite order assignment.

This is a signed version of the upper test. On the line the total distance of arbitrarily many removed pairs may be as large as a fixed multiple of $1/\log m$. This is the scale of the mean spacing, even though the relevant pair distances need not be comparable to one another. Tightness of the **minimum** price on one sequence and one prescribed product suffices for a matching form, separately for each doublet. An upper bound meeting this condition remains open. A relation of signed multiplicities at a single ordinate, such as at the central point of an untwisted input, is not such an estimate.

We first prove an averaged estimate for the original dual wave. In §1.72, for either choice of conjugations, we have
$$
      \lim_{Z,L\to\infty}
        \mathcal A_{Z,Y}
          \left(\frac1{\log m}\int_0^{2\log m}|W_\psi(t)|\,dt\right)=0 ,
                            \qquad L=\log(Y/Z).                              \tag{241}
$$
This estimate is stronger than simply integrating the **iterated** limits (216). Fix the small primes, pattern and polynomial g as there, at first with smooth f of compact support. For the second moment of $gW_\psi$ with the pattern imposed use (213), including the Sobolev argument in $\lambda=m/X$. Integrate over $Z/2\le X\le Y$ as in (214), now also with $dt/\log X$ in $0\le t\le 2\log X+2\log 2$. This is an upper bound up to an absolute factor by the same covering argument. In the two ends where t or $2\log X-t$ is below any fixed cutoff, the ordinary sieve and (95) cost $O_{g,f}(1)$ at each t, hence negligible total by division by $\log X$. The limiting coefficient bound for the first term of (213) follows as before, letting that fixed cutoff tend to infinity after the conductor limit.

For the second term set $x_0=\log X$, $v=2x_0-t$ and $a=\log(Z/2)$, $b=\log Y$. At each common length $e^v$, fixed free $\lambda$ and fixed additive variable x, the exceptional condition (211) confines $x_0$ to an interval of bounded length, since
$$
           c_1 e^{2x_0-v}\le\mathcal H(x,e^v)\le c_2 e^{2x_0-v}.
$$
The energy is independent of $x_0$ in these coordinates. For $v\ge0$ the integrated weight $dx_0/x_0$ on that interval costs $O_{B,g,f}(1/\max(a,v))$, since $x_0\ge a$ and $x_0\ge v/2$. The energy integral in x is bounded uniformly in v by (95) as in (214). Integrating $0\le v\le2b$ leaves an error
$$
                   O_{B,g,f}\left(\frac{1+\log(b/a)}{L}\right)=o(1).
$$
Thus the bound (214) holds here with only the first term up to an absolute factor. The other factor of Cauchy in (218) has t mass two per row. Apply that argument and the same critical first moment with deleted coordinates to obtain (241). The Bessel shapes and fixed translations follow by the cutoff proof after (218). The estimate on each unit interval of the log argument there holds before taking limits uniformly in $t\ge0$ by the ordinary sieve with $1+e^{v-t}$ and (95), with v there denoting the log argument. The small tail in the root mean square thus remains small after averaging.

In particular define, at fixed Z in the upper half-plane,
$$
           V_\psi(w)=\varepsilon_\psi
                     F_\psi^\vee(w_{Nm^2}(e^{-w}Z)).
$$
Here Z inside a function is the wave argument, separate from a lower conductor limit. By (241) the logarithmic mean of $(\log m)^{-1}\int_0^{2\log m}|V_\psi(w)|\,dw$ tends to zero. Indeed its two terms are exactly the Bessel shapes of (219). The root number causes no change to this assertion.

### 1.84 Moving the assigned poles without losing the right estimate

Restrict to rows with $\mathcal P_\psi\le H$, and choose an optimal partial matching. Use l, d and X of §1.77. List the pairs as $(\rho_j,\zeta_j)$ ordered by **nondecreasing** $\beta_j=\Re\zeta_j$. Write
$$
 \begin{split}
 \delta_j&=\zeta_j-\rho_j,\qquad
 D=\sum_j|\delta_j| X^{|2\beta_j-1|}\le H/l,\\
 C(s)&=\prod_j(1+c_j(s)),\qquad c_j(s)=\delta_j/(s-\zeta_j),\qquad
                     L^\circ(s)=C(s)L_\psi(s).
 \end{split}                                                               \tag{242}
$$
Here the rational function C replaces the name of the fixed height shift for this calculation. There are $O_C(l(1+\log l))$ pairs by the unit count, with $|\Im\zeta_j|\le T_*+O_C(1)$, allowing also a fixed dependence on H. The only poles of the modified function in the strip are unassigned poles, with remaining multiplicities. The same holds for the completion since the changes are interior. Their full charge (220), including the poles above (222), is $O_C(1)+H$. Hence we can use (223)–(227) with these poles only, and the wide-strip Q for the same remaining poles. We do **not** assert that $L^\circ$ has the previous functional equation. We must keep the correction on the reflected integral.

There is a second issue. On $1+b$ the correction to the raw function can be much larger than the error in (228). To avoid this, put
$$
   A(s)=X^{2s-1}S_\psi(s),\qquad
   P(s)=\text{sum of all principal parts of } A(s)(C(s)-1),\qquad
   E(s)=A(s)(C(s)-1)-P(s).
$$
Thus P is a proper rational function and E is entire. On the wide strip use
$$
 \begin{split}
   J(s)&=X^{2s-1}(L_\psi-S_\psi)(s) C(s)+P(s)\\
       &=X^{2s-1}(L^\circ-S_\psi)(s)-E(s).
 \end{split}                                                               \tag{243}
$$
In particular $QJ$ is holomorphic there. We prove
$$
    |Q(s)J(s)|\le \exp\{O_H((1+\log l)^2)\}
           \qquad(-b<\sigma<1+b,\quad |y|\le T+2).                          \tag{244}
$$
Fixed data including the height shift may enter the constants.

Outside $o(X^2)$ rows we have
$$
           |A(s)|\le l^{C_3} X^{(2\sigma-1)_+}
       \qquad(-b\le\sigma\le1+b,\quad |y|\le 2l^2).
$$
Indeed use the primitive large sieve on the polynomial $S_\psi$ of length $X^2$, giving normalized root mean square $\ll (1+l)^{1/2} X^{(1-2\sigma)_+}$ by (95). For the supremum apply the submean estimate on disks of radius $1/l$ after normalizing locally by the bound at their centres. This changes the displayed power of X by at most a constant on each disk. Integration over the enlarged rectangle costs only a power of l, so a sufficiently large $C_3$ suffices by Markov. This estimate is valid independently of which assignments are subsequently chosen.

Use the telescoping expansion
$$
          C-1=\sum_j c_j\prod_{i<j}(1+c_i).
$$
For the jth term after multiplication by A, enclose the poles by the boundary of the union of disks about **only** $\zeta_i$ with $i\le j$, with one common radius between $1/l$ and $2/l$ avoiding tangencies. Orient all components as the boundary of the union, including any holes, counting coincident centres once for the geometry. Every boundary point is at distance at least $1/l$ from the indicated centres. The product before j is bounded by $\exp(lD)\le e^H$. Also $\sigma\le \beta_j+2/l$, by the ordering. Hence
$$
     |A(s)c_j(s)|\le e^4 l^{C_3+1} X^{(2\beta_j-1)_+}|\delta_j|
                       \ll_H l^{C_3}.
$$
The total boundary length is polynomial in l. For each term its sum of principal parts at any exterior point s is the integral of that term at z times $1/(s-z)$ around the boundary, with factor $1/(2\pi i)$. This follows by residues including all repeated poles. Thus P is bounded by a power of l on the two vertical and remote horizontal edges of the proof of (228).

On these edges C is bounded by $\exp(O_b(D))$. Use the first line of (243) on the edges and the second for the interior cancellation. The proof of (228) with its Gaussian now gives (244). It is important that the ordering avoided multiplying a small-real-part displacement by the cost of A at a large-real-part zero.

On the curved edge $s_*=1/2+h(y)/2+iy$, $|y|\le T+1$, use (230)–(231) on the unassigned poles and apply the maximum principle to $B_\psi X^{1-2s}J(s)$. By (244) we obtain
$$
          |B_\psi(s_*)X^{1-2s_*}J(s_*)|\le e^{-c_1 h(y)l}.
$$
We next control the analytic remainder in (243). Write $h=h(y)$, and let $C_-$ be the product of factors with $\beta_j\le 1/2+h/4$. On the disk $|s-s_*|\le h/8$ this product is holomorphic with $|C_--1|\ll_H 1/(lh)$. In the annulus of (231) choose a circle with distance at least $l^{-3}$ from **all** the $\zeta_j$. This is possible by the number of pairs and $h\ge d/4$. The omitted, rightmost factors have
$$
            \sum_{\beta_j>1/2+h/4}|c_j(s)|
                       \le l^3D\,X^{-h/2}
$$
on that circle. Also P is bounded by a power of l there. To see the last assertion even if the circle meets some of the previous unions, use the same integral for each j with radius between $1/l$ and $2/l$ chosen so the circle **point** under test has distance at least $l^{-4}$ from the boundary. There is room by the number of centres. At an interior point the integral is the principal part sum minus the value of the term there. This latter value can contain a product over nearby poles. On our chosen circle, however, every partial product is bounded by the preceding estimates for the two groups of factors. If the point is interior to the jth union it also satisfies $\sigma\le\beta_j+2/l$. The bound for A there and $|c_j|\le l^3|\delta_j|$ therefore give the same polynomial conclusion. This argument works pointwise with uniform bounds. It does not divide by a separation between assigned zeros.

Consequently on the circle, and then at the centre by analyticity,
$$
       |X^{1-2s}E(s)-S_\psi(s)(C_-(s)-1)|
                      \ll_H l^{C_4}\exp(-c_3 hl).
$$
Here on the circle use $E=A(C-1)-P$, the upper bound for $S_\psi$ there and $\sigma\ge1/2+3h/8$. At the centre $S_\psi(s_*)$ has normalized root mean square $O(\sqrt l)$ by the primitive large sieve, since the edge depends on X and the fixed constants alone. We conclude that
$$
     \left|B_\psi(s_*)(L^\circ-S_\psi)(s_*)\right|
       \ll_H l^{C_5}e^{-c_4 hl}+\frac{|S_\psi(s_*)|}{lh}.                   \tag{245}
$$
The right side is small in block mean uniformly in y, since $h\ge l^{-1/4}/4$. Multiplication by the remaining bounded and Gaussian factors in the edge integral is harmless.

Use (245) in place of (229) in §1.79. For the horizontal choices there, additionally avoid the ordinates of the assigned zeros by $l^{-3/2}$. Their excluded total length is $o(1)$ and the height average still gives the polynomial bound. There $|C(s)|\le\exp(l^{3/2}D)=X^{o(1)}$. On the full left line $|C(s)|\le\exp(8D/d)$, so both tail extensions still work. The remaining issue is the contribution of $C(s)-1$ on the **whole** left line.

### 1.85 A signed correction on the reflected side

Use the left integral of §1.79 for the original completion times $q_\psi(s)(C(s)-1)$. The goal is a negligible logarithmic first mean on the rows in question. We can restrict the original range of m to the same selected rows. Our upper estimates will subsequently include all rows.

Expand $C-1$ over nonempty subsets of the assigned pairs. At $s=-d/8+iy$ insert for each selected factor
$$
             \frac{\delta_j}{s-\zeta_j}
                   =-\delta_j\int_0^\infty e^{(s-\zeta_j)v_j}\,dv_j .
$$
One may interchange integrals for each fixed row. The original lines have absolutely convergent angular integrals and the new factors integrate absolutely since $\beta_j>0$. Put $v=\sum v_j$. As $(e^{-v})^{1/2-s}=e^{(s-1/2)v}$, the left integral for that subset becomes
$$
   \int_{v_j\ge0}
        \prod_j\big((- \delta_j)e^{(1/2-\zeta_j)v_j}\big)
               \left(\int_{\mathbb R}K_\psi(u)V_\psi(v-u)\,du\right)
                                  \prod_j dv_j .                            \tag{246}
$$
The product in (246) is over the subset and includes the exponential for each j. This follows by (232) and reflection for the **original** function, as for (234), at the radial argument multiplied by $e^{-v}$. The negative sign and the shift $v-u$ both depend on using the left side.

For nonnegative $v_j$ we have
$$
 \sum_j\big((1/2-\beta_j)v_j-|2\beta_j-1|l\big)
                      \le \tfrac12(v-2l)_+ .
$$
Indeed only terms with $\beta_j<1/2$ and $v_j>2l$ can contribute positively. A subset of size k has simplex density $v^{k-1}/(k-1)!$ in the v integral. The sum of its amplitude weights $\prod_j|\delta_j|X^{|2\beta_j-1|}$ over such subsets is at most $D^k/k!$. Hence the absolute total correction in (246) is bounded by
$$
     \frac H l\int_0^\infty
          e^{Hv/l+(v-2l)_+/2}
                    \int_{\mathbb R}|K_\psi(u)|\,|V_\psi(v-u)|\,du\,dv .      \tag{247}
$$
All dependence on the zero assignment is removed from the upper bound except that the kernel still uses the unassigned poles. There are no inverse powers of a gap between two distinct assigned zeros. In particular the argument allows arbitrary multiplicities within the stated budget.

Here is the tail check for (247). Set $w=v-u$. On a dyadic block the normalized first mean of $|V_\psi(w)|$ is bounded by a constant times
$$
       \begin{cases}
          e^{-w/2},& w<0,\\
          1,&0\le w\le 2l,\\
          \exp(-c e^{w-2l}),&w>2l .
       \end{cases}                                                         \tag{248}
$$
The first two bounds are (148) on the dual side alone. The last follows also by the Bessel series at imaginary part $\gg e^{w-2l}$, decreasing c to absorb fixed powers. For $v=w+u\ge0$,
$$
      e^{Hv/l+(v-2l)_+/2}
          \le e^{Hw_+/l+(w-2l)_+/2}\ e^{Hu_+/l+u_+/2}.
$$
On $(w<0)$ we have $u\ge-w$. For this case retain the sharper original $(v-2l)_+/2$. When $0\le v\le2l$, $e^{Hv/l}\le e^{2H}$, and
$$
       e^{-w/2}|K_\psi(v-w)|
                     \ll e^{-v/2}e^{-d(v-w)/8}.
$$
Its integral in $w<0$, $v\ge0$ costs $O(1/d)$. For $v>2l$ the additional factor $e^{(v-2l)/2}$ leaves $e^{-l}$ instead of $e^{-v/2}$. The further $e^{Hv/l}$ is absorbed by half the remaining d exponent for large X. This costs $O(e^{-l}/d^2)$. Both are negligible after multiplication by $H/l$.

For $w>2l$ use the separated bound and (233). Integration in u costs $O_H(1/d)$ and the w integral against the last line of (248) is bounded, giving $O_H(1/(ld))$. For $0\le w\le2l$ the part $u\le0$ costs at most a constant depending on H times
$$
                     \frac1l\int_0^{2l}|V_\psi(w)|\,dw .                    \tag{249}
$$
For $u>0$ with $v\le2l$ the same bound holds by $e^{Hv/l}\le e^{2H}$ and (233). Finally for $u>0$, $v>2l$, (233) leaves the weight $O_H(e^{-(2l-w)/2}e^{-du/16})$, since $H/l<d/16$ eventually. This costs $O_H(1/(ld))$ in block mean. The logarithmic mean of (249) tends to zero by (241) since $l\le\log m\le l+\log 2$. This proves the required negligible logarithmic first mean of (247).

Thus (234) holds in **logarithmic mean** on the rows with $\mathcal P_\psi\le H$ after discarding the same negligible exceptions. The kernel in that formula uses only the unassigned poles and satisfies (233) uniformly. Equation (236) applies unchanged. In §1.81 record the indicator of $\mathcal P_\psi\le H$ and the associated disk product, using for instance the original product if the row is outside this event. Now the full charge of the unassigned poles is bounded on the indicator event, so its limiting disk product is nonzero by (226). The proof of (238)–(239) works with the logarithmic first mean directly. The positive minimum $b_*$ again concerns just the original waves. This proves the claim after (240), with the same c.

This argument prices the signed motion of orders on one and the same twist. The factor involving $|\Re\zeta-1/2|$ pays for the larger of the two shift losses in (243) and (246). No estimate assuming a uniform minimum gap between Artin zeros, or a generic simplicity property of Hecke zeros, has been used.

### 1.86 Transport in any fixed interval under location

**PROVED-FULL [implication | unchecked | class].** Assume the all-twist location premise of §1.30. Fix a bounded open interval I. The positive lower mass in (221) holds also with the price
$$
       \mathcal P_\psi(I)=
          \min\left\{\#\{\text{distinct unassigned pole ordinates in }I\}
                      +(\log m)\sum_{(\rho,\zeta)}|\rho-\zeta|\right\},      \tag{250}
$$
minimizing over partial matchings of copies at poles in I to copies at zeros on the whole line. If any copy at a pole is unassigned it counts as one location in the first summand, irrespective of how many copies are left. The lower mass may depend on I. It is independent of the required threshold H. In particular one can instead count **all** unassigned copies in that summand. The signed price is a weakening of the upper estimate in (210). Neither the tightness of (250) nor matching is proved for the open cases.

Here are details of why the distinct-pole allowance survives transport. On rows with $\mathcal P_\psi(I)\le H$ use (242), now with $\beta_j=1/2$, $D\le H/l$ and all assignments in a fixed enlarged ordinate interval. The modified completion has at most $\lfloor H\rfloor$ distinct pole ordinates inside I. We show for each fixed angle that the limiting U on these rows has at most that many support points inside I in the convention of §1.67. In the joint laws record the indicator of the price condition.

Choose a subinterval of I with compact closure in I and a Schwartz K with smooth Fourier transform compactly supported inside that subinterval. On just the rows with no **unassigned** pole in the subinterval use the multiplier (160) of §1.55 with $B=C_1\log\log X$, writing $k_X(u)=K(u)b_n(u)$. Move the contours for the **corrected** completion with C as in (242). On every edge of (155) the extra multiplier C is bounded by a constant depending on H. On the vertical edges this follows from $|\Re s-1/2|=h$. On each horizontal edge one can additionally require distance at least $c_0/l$ from the ordinates of the assigned zeros. Indeed the proof of (155) gives $O(h l)$ zeros in each relevant local interval and the assigned zeros are among the same Brauer zeros. The excluded length is at most a sufficiently small fraction of h by choosing $c_0>0$ small, so the same averaging proof works with a larger fixed constant. Now $|C|\le\exp(H/c_0)$ there. At the two remote edges and tails C is bounded as well. Thus the packet argument of (168) gives a vanishing reading for the corrected integral on these rows, by taking $C_1$ sufficiently large. It encloses just the occupied packets after the assigned orders have been removed.

To compare with the original truncated radial integral, on the direct line $1+b$ we have $|C-1|=O_b(H/l)$. The original series is absolutely bounded and the multiplier from $k_X$ there may grow with B. Use instead (246) in the **right** direction, inserting
$$
             \frac{\delta_j}{s-\zeta_j}
                        =\delta_j\int_0^\infty e^{-(s-\zeta_j)v_j}\,dv_j .
$$
Now $v=\sum v_j$ shifts the direct radial argument from u to $u+v$ and the extra exponential has modulus one. The cost is bounded by
$$
             (H/l)\int_0^\infty e^{Hv/l}
                     \int |k_X(u)|\, |F_\psi(e^{u+v}Z)|\,du\,dv .
$$
On $v\le 2B$ the direct term has bounded normalized first mean by (148) since the length is at most $e^B$ up to fixed factors. For $v>2B$ it decreases superexponentially. This cost tends to zero.

On the left use (246) with $k_X$ and all $\beta_j=1/2$. Hence **omit** $e^{(v-2l)_+/2}$ in (247). For $w=v-u<0$ we have $-B\le w<0$, $u\ge-w$, $v\le B$. In (248) the normalized first mean there can be replaced by $O((1+|w|)^2)$ by (166), subtracting the bounded direct term at positive radial argument. Integration against $|K(u)|$ costs $O_K(1)$ before the factor $H/l$. On $w\ge0$ the u integral costs at most $e^{HB/l}\|K\|_1$. The tail $w>2l$ is negligible by (248), and (249) handles the rest. Thus the left correction vanishes in logarithmic first mean by (241). These estimates justify the interchanges first at each row with bounded u support, by the absolute right lines and their reflected counterparts, then in the stated means.

Consequently the **original** filtered readings vanish on the indicated rows in the two limits of (168), in unweighted logarithmic mean. As in §1.55 truncate to a fixed radial compact before passing to a law. Use (166) for the original integral tails, (147) on fixed compacts for the discarded rows of (155), and (204) in the limit. Take $\lfloor H\rfloor+1$ disjoint rational subintervals and one Fourier test inside each. At least one has no unassigned pole on each qualifying row, so the minimum of the capped absolute readings vanishes in the limit. The countable dense test argument of §1.67 proves the support bound. By (219) there is no isolated point, so the support is empty inside I. This works simultaneously for a countable dense set of angles.

Finally use the fixed nonzero kernel with Fourier support inside I and the common positive lower mass for the selected readings in §1.74. On the qualifying rows these readings would all vanish. Thus the complementary rows have a lower mass independent of H by recording the discrete indicator and using the open-set inequality as in §1.81. This proves (250). The stronger input (166) is needed here for the correction of the left integral. It was not used for (240).

### 1.87 A finite first-prime linear program on the actual twist

**PROVED-FULL [equivalence | unchecked | class].** Continue with all-twist top-field ERH. There is a consequence for the archive with a **finite prime cutoff at every conductor**. Unlike (102), it does not require a separate prime limit for each fixed conductor or recovery of individual signed orders. No zero separation or multiplicity conjecture enters. Fix any bounded nonempty open interval $J=(a,b)$ and a nonempty open interval I with closure inside J. Use one choice of the parity, open arcs and exclusions in (185). Put
$$
        l_m=\log m,\qquad R=l_m^2,\qquad
        n=\lceil (b-a)R\rceil .
$$
Use large m only. On the uniform mesh of n intervals of $[a,b]$ take all real piecewise linear functions f with endpoint values zero, extended by zero outside, with node values in $[0,1]$ and adjacent node differences at most $l_m(b-a)/n$ in absolute value. Thus they have Lipschitz constant at most $l_m$.

Take a fixed even, nonnegative integrable kernel K of integral one on the line with smooth compactly supported Fourier transform inside $[-1,1]$. It may be constructed as the normalized square of a real Schwartz function with smooth even Fourier transform supported in $[-1/2,1/2]$. Use such a Schwartz K and write $\widehat f(u)=\int f(t)e^{-itu}dt$. Let $a_p$ be the good trace of the specified base doublet including any fixed twist. With N its conductor, compute
$$
 \boxed{\quad
 B_\psi(J)=\max_f\left\{
   \frac1\pi\Re\sum_{\substack{p\le\exp R\\p\nmid N}}
       \frac{a_p\psi(p)\log p}{\sqrt p}\,
                 \widehat f(\log p)\widehat K(\log p/R)
          -\frac{\log(Nm^2)}{2\pi}\int_{\mathbb R} f(t)\,dt
                    \right\}. \quad}                                      \tag{251}
$$
This is a real linear program in $n-1$ free node values. For an interior node $t_j$ with mesh step d the transform of its tent is $d e^{-iu t_j}(\sin(du/2)/(du/2))^2$. All terms use raw first primes. The gamma term costs a bounded amount, and prime powers cost a tight error in the family, as proved below. This is a mathematical finite sum, potentially very large.

With (203) at $J=1$ **in the notation for the conductor index there**, and restricting to the stated local and parity event,
$$
 \begin{split}
 &\text{a matching cusp form exists}\\
 &\quad\Longleftrightarrow\quad
   \text{the nonnegative values }B_\psi(J)
     \text{ are tight along one sequence }Z,Y/Z\to\infty .
 \end{split}                                                               \tag{252}
$$
The right side uses the logarithmic measures in (221). If there is no match, for some $c_J>0$ and every threshold H the lower mass above H in (251) is at least $c_J$. If there is a match, tightness holds for every sequence. Thus a bounded mean of any one increasing unbounded nonnegative function of this finite prime statistic on one sequence would suffice. There is no such bound here. This is a class reduction in [row 04](../../../statements_only/statements_only/ArtinHolomorphy.lean#L31-L51), with the consequences for [row 10](../../../statements_only/statements_only/DedekindConjecture.lean#L8-L23) for the binary field given in §1.29.

**The sign and the integral assignment.** First count all unassigned copies in (250), a larger price denoted P. By integral bipartite matching and linear programming duality, P equals the maximum of
$$
         \sum_i u_i-\sum_j v_j,\qquad
       0\le u_i\le1,\quad v_j\ge0,\quad
                          u_i-v_j\le l_m|\gamma_i-\tau_j|.                 \tag{253}
$$
Here $\gamma_i$ lists pole copies in I and $\tau_j$ lists zero copies within $1/l_m$ of I. All more distant constraints can be satisfied with $v_j=0$. Indeed the primal assigns one unit to each pole, either at cost one to its own unused slot or to a zero with capacity one. The directed incidence matrix with capacity rows has integral optima by total unimodularity. The dual multiplier for the pole equality may be raised to zero if negative, since the costs and $v_j$ are nonnegative.

At an optimum put
$$
               f_0(t)=\max\big(0,\max_i(u_i-l_m|t-\gamma_i|)\big)
$$
with empty maximum giving zero. Then $f_0(\gamma_i)\ge u_i$, $f_0(\tau_j)\le v_j$, $0\le f_0\le1$ and $\operatorname{Lip}(f_0)\le l_m$. Its support is inside J for large m. Other poles in J can only add to the signed test. Writing $d_\psi(\gamma)=\operatorname{ord}_{1/2+i\gamma} L_\psi$ with both signs, we have
$$
                    -\sum_\gamma d_\psi(\gamma) f_0(\gamma)
                                        \ge P\ge\mathcal P_\psi(I).         \tag{254}
$$
This uses integer copies even when their locations agree. Interpolating $f_0$ on the mesh gives an allowed f with uniform error at most $l_m/R$. The sum of **absolute** orders on any fixed compact interval is $O_J(l_m)$ by the Brauer lists of bounded degree and exponent. Thus the loss in (254) is $O_J(1)$.

**The finite frequency cutoff.** For every allowed f let $g=f*K_R$, $K_R(t)=RK(Rt)$. It is nonnegative on the line, with $\widehat g(u)=\widehat f(u)\widehat K(u/R)$. On the line $|g-f|\le (l_m/R)\int |t|K(t)\,dt$. This costs $O_J(1)$ in the signed sum on the fixed one-unit enlargement of J. Outside it the Schwartz kernel gives $|g(t)|\ll_{A,J}R^{1-A}(1+|t|)^{-A}$ for every fixed A, harmless by the unit count. Hence the maximum for these g is at least $\mathcal P_\psi(I)-O_J(1)$. If the twist is entire, its signed sum with the minus sign is at most zero on every such g.

Apply the explicit formula with positive log frequency u paired with $\widehat g(u)$ as in §1.0. One can first apply it to the primitive Hecke lines and then combine by Brauer. All these tests are Schwartz with smooth compactly supported Fourier transform. The completion has no endpoint order, and its gamma terms after integration are $O_J(1)$ uniformly by $0\le f\le1$, fixed support and the Schwartz majorant for the tails. The conductor contributes $-\log(Nm^2)\widehat g(0)/(2\pi)$ to the **negative** signed sum. The two conjugate halves give $1/\pi$ times the real part of the log-derivative coefficient sum with positive raw traces. This fixes both the sign and the factor two in (251). The finitely many bad primes of the fixed input cost $O_J(1)$, and the fresh ramified primes have zero local coefficients. All powers of degree at least three cost $O_J(1)$ by absolute summation.

**The prime squares.** It suffices to bound in logarithmic second mean, uniformly over f, the sum
$$
            \sum_{p\le\exp(R/2)} c_p\psi(p)^2
                      \widehat f(2\log p)\widehat K(2\log p/R),
                        \qquad |c_p|\le 2\log p/p.                         \tag{255}
$$
Here $c_p$ uses the trace on the square, and its exact sign will not be needed. Write out $\widehat f$ and use $|f|\le1$ and Cauchy on J. This bounds the supremum squared by a fixed multiple of the integral over J of the squared absolute polynomial with $e^{-2it\log p}$ instead of $\widehat f(2\log p)$. At each fixed modulus m extend the nonnegative squared values to **all** characters. Orthogonality after dividing by $\varphi(m)$ leaves the congruence $p^2=q^2\bmod m$ on units. The part $p,q<\sqrt m$ is diagonal, costing $O(1)$ by $\sum_p(\log p)^2/p^2<\infty$. Separate the two ranges by the elementary squared triangle inequality before orthogonality. In the other range, for each p there are at most $2^{\omega(m)+1}$ admissible residue classes of q by the prime-power roots of unity of order dividing two, including the factor at two. On a dyadic interval of length V with $V\gg\sqrt m$ each such class has $O(1+V/m)$ integer representatives. Thus the sum over q per p costs
$$
        O\left(2^{\omega(m)+1}
               \left(\frac{\log m}{\sqrt m}+\frac{R^2}{m}\right)\right)
$$
by dyadic summation, using just integers. The sum of the weights over p costs $O(R^2)$ by the same trivial bound. The product tends to zero since $2^{\omega(m)}=m^{o(1)}$. This works at the moving R without sampling a maximum over the mesh coefficients. Multiplying by $\varphi(m)/m^2$ and averaging gives the asserted bounded second mean. No location premise was needed to remove the squares from the family test.

In summary the difference between (251) and the maximum of the negative signed sum on g has bounded second mean in the logarithmic measures. In the matching case the latter maximum is zero by nonnegativity and the zero test. In the absence of matching it exceeds every fixed threshold on a lower mass bounded below independently of that threshold, by (250) and (254). Discarding the bounded-second-mean error above one sufficiently large fixed level costs less than half that mass. This proves (252). The optimization is on the actual twist. The first-prime sum has not been replaced by a random model and its required upper tail remains open.

### 1.88 Explicit kernel and finite transport checks

For (251) a kernel with only a few derivatives is enough. One completely explicit choice of weight is
$$
          \widehat K(x)=\frac14\sum_{j=0}^{4}
                         (-1)^j\binom4j(2x+2-j)_+^3.                       \tag{256}
$$
It is the convolution of four uniform densities on $[-1/4,1/4]$ divided by its value at zero, by slicing the unit four-cube at fixed sum. Indeed the volume below a given sum is obtained by inclusion-exclusion on the four upper faces in the nonnegative simplex. Thus its inverse transform is a positive constant times $(\sin(t/4)/(t/4))^4$, nonnegative with integral one. The first absolute moment exists and the tail in the proof of (254) can take $A=4$. To justify the explicit formula directly from the smooth case, multiply K by the square of the transform of a smooth even probability density supported on $[-\epsilon,\epsilon]$, then normalize to integral one. The new kernel is Schwartz with smooth compactly supported Fourier transform. It is dominated by a fixed multiple of the original K for small $\epsilon$, and its transform converges uniformly to (256) with support inside $[-1-2\epsilon,1+2\epsilon]$. At each fixed m all the log sums thus range over a common finite set, and the unit zero bound and gamma majorant justify passage to the limit. Formula (252) holds for this choice too.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [transport script](scripts/transport_r10.py) and [receipt](transport_r10.json) check the following finite instances.

* Place signed orders in $\{-2,-1,0,1,2\}$ at six successive integer positions, retaining lists with both signs. With omission prices 2, 3 and 4 and distance price one per step, all 42,504 comparisons between the assignment of copies and the Lipschitz dual agree. The assignment uses recursive deletion of a matched pair, or payment for omission. The dual uses dynamic programming on adjacent integer values. Counting remaining locations instead of remaining copies strictly lowers 22,380 prices. Giving each positive copy unlimited use would strictly lower 21,269 of the ordinary assignment prices.
* For seven denominator lists, including repeats through length six, take nine polynomials A and six rational evaluation points as in the script. Long division in (243) gives 378 checks. Omitting P or changing its sign changes all 378. In 54,240 ordered exponent tests for (246)–(247), with one to four factors, $\beta_j\in\{1/4,1/2,3/4\}$ and $v_j/l\in\{0,1,2,3,6\}$, there are 44 equalities. Omitting the real-part charge violates the estimate 759 times.
* On six grids, 390 rational evaluations of (256) test symmetry, normalization at zero, support and the one-sided integral $3/8$ by exact cubic integration. For $1\le m\le128$ there are 5022 unit classes and 589 small diagonal comparisons in (255). At 16 moduli the bound $2^{\omega(m)}$ alone would fail.

These calculations do not sample the prime statistic on an actual growing twist family. In particular they do not prove its tightness. The geometric integration in (241), the two cancellations in (243) and (246), the location-dependent packet comparison and the reduction from the analytic orders to (251) all require paper review.

### 1.89 A polynomial cutoff and a matrix of logarithmic size

**PROVED-FULL [equivalence | unchecked | class].** One can shorten the prime range much further if one keeps the prime powers, the archimedean integral and polynomial precision. In the same situation as (250), fix a real centre a. Use any sufficiently large **fixed integer** B, put $l=\log m$, $n=\lceil B l\rceil$, and use
$$
 \begin{split}
       K_n(x)&=c_n(\sin x/x)^{2n},\qquad \int_{\mathbb R}K_n=1,\\
       W_n(x)&=(\mathbf1_{[-2,2]}*K_n)(x),\qquad z(x)=e^{ix/2},\\
       g_h(t)&=W_n(t-a) z(t-a)^h\qquad (|h|<n).
 \end{split}                                                               \tag{257}
$$
Compute a Hermitian Toeplitz matrix $T_\psi=(b_{k-j})_{0\le j,k<n}$. For $g=g_h$ use the transform convention in (251), the gamma product $H_\psi(s)=\Gamma_{\mathbb R}(s+e_\psi)^2$ with the parity of the twist, and set
$$
 \begin{split}
 b_h={}&\frac1{2\pi}\int_{\mathbb R}g(t)
         \left(\log(Nm^2)+2\Re\frac{H_\psi'}{H_\psi}(1/2+it)\right)dt\\
 &-\frac1{2\pi}\!\sum_{p^v\le m^{3B}}\!
 \frac{\log p}{p^{v/2}}\left(
       A_\psi(p,v)\widehat g(v\log p)+
       \overline{A_\psi(p,v)}\widehat g(-v\log p)\right),\\
 & A_\psi(p,v)=\operatorname{Tr}\big(\operatorname{Fr}_p^v
                         \mid(\rho_0\otimes\psi)^{I_p}\big).
 \end{split}                                                               \tag{258}
$$
Use large m. Here $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Both signs are required even for nonreal $g_h$. Here **every power in range is retained**, including the ramified factors. An error bounded in the sense of (255) would overwhelm the precision used below. Good powers follow from trace and determinant by the two-term recurrence. The real integral is independent of the varying character once parity and conductor are given.

Let $i_B(\psi)$ count the eigenvalues below $-m^{-B}$. With the same logarithmic measures and restrictions as in (221),
$$
 \begin{array}{ll}
 \text{matching form} &\Longrightarrow T_\psi\succeq0\quad\text{on every row},\\
 \text{no matching form} &\Longrightarrow
 \displaystyle\liminf_{Z,Y/Z\to\infty}
  \frac1{\log(Y/Z)}
  \sum_{\substack{Z\le m<Y\\(m,M)=1}}\frac1{m^2}
  \sum_{\psi\bmod m}^{*}\mathbf1_{(185)}\mathbf1_{i_B(\psi)\ge q}
       \ \ge c_a>0\qquad(q=1,2,\ldots).
 \end{array}                                                               \tag{259}
$$
The constant is independent of q. In particular **one sequence with tight negative index suffices**, even if the indices do not vanish. The statement holds for every sufficiently large fixed B, with the lower threshold for B independent of q. Equivalently one may ask for this tightness for arbitrarily large fixed B, thus avoiding a numerical choice of the constant. Entry errors at most $m^{-B-1}$ are allowed if the matrix is kept Hermitian. The required upper estimate is open. This gives another class criterion for the same literal Artin and Dedekind targets as (252). Its primes lie in a fixed power of the conductor. It does not require the prime sum to have a bounded error independently of m after discarding higher powers.

#### Counting and grouping the signed orders

Under location, (258) is exactly
$$
                   b_h=\sum_\gamma d_\psi(\gamma) g_h(\gamma).
                                                                            \tag{260}
$$
Apply the same explicit formula as for (251) with the sign for the **positive** order sum, by complex linearity. The Fourier support is in $[-2n-|h|/2,2n+|h|/2]$ by the interval transform of sinc and convolution. It lies inside $[-3B l,3B l]$ for large m. Approximation as in (256) at each fixed m justifies the use of finitely smooth transforms. There are no endpoints. Consequently a coefficient vector for $P(z)=\sum_{k<n}u_kz^k$ has quadratic form
$$
           \sum_\gamma d_\psi(\gamma)W_n(\gamma-a)
                         |P(z(\gamma-a))|^2 .
$$
Matching implies the first assertion of (259). We now establish a lower bound on the negative index under nonmatching.

For $|x-a|\le 6$ and $0<r\le1$ the absolute orders satisfy
$$
             \sum_{|\gamma-x|\le r}|d_\psi(\gamma)|
                      \ll l\left(r+\frac1{\log l}\right) .                   \tag{261}
$$
Here and below constants may depend on the fixed input and centre. For clarity, take every fixed Brauer line with its norm twist as in §1.48. For large m none is principal. Its ordinates are all real in the critical-line parametrization by the location hypothesis. In its explicit formula use the nonnegative test $(\sin(U(t-x))/(U(t-x)))^2$, $2U=\log l$. It is bounded below by a positive constant for $|t-x|\le1/U$. Its transform is supported in $[-2U,2U]$ with size at most $\pi/U$. The conductor and gamma terms cost $O(l/U)$, and the prime terms at most $O(\sqrt l\log l/U)$ even by summing over integers with the bounded degree. This use of the sinc square follows by the same smooth approximation, since the unit order bound sums against a quadratic tail. Cover by $O(1+rU)$ such intervals, enlarge the compact range slightly for their centres and sum with absolute Brauer coefficients. This proves (261). The global unit bound remains $O(l+\log(2+|t|))$.

Take the distinct nonzero signed orders with $|\gamma-a|\le3$, joining successive ordinates if their gap is at most $l^{-4}$. Each component has diameter $O(l^{-3})$ and the total number of copies is $O(l)$. Call a component negative when the **sum** of its orders is negative. If there is no matching form, for each fixed q at least q negative components intersect $I=(a-1/2,a+1/2)$ on a common positive lower mass in the sense of (259).

To check this last assertion, the case $q=1$ already follows from (250). If every component meeting I is nonnegative, assign all its pole copies to zero copies there, with total distance $O(l^{-2})$. For general q use exactly the support argument proving (250), with the following modification. On rows having fewer than q negative components meeting I, assign all poles in the nonnegative components meeting I as just described. Leave the negative components unchanged. The sum D in (242) is $O(l^{-2})$. Use the indicator of these rows in the joint law. Given q rational subintervals with **pairwise disjoint closures** compactly inside I, at least one misses all remaining poles for large m, since the remaining components meeting I have diameters tending uniformly to zero. The contours, assigned-zero avoidance and the two correction estimates in §1.86 apply on that subinterval. There is no need to bound the orders of the unassigned poles in the other subintervals. The minimum of the q capped readings therefore vanishes on the indicator event in the limit. The countable test argument gives at most $q-1$ support points inside I, hence none by (219). Use the same positive lower mass of readings in §1.74 for this **one** I independently of q. This proves the component assertion. It uses more than the numerical bound on the price in (250) when $q>1$.

### 1.90 Interpolating a component without a minimum gap

Let $z_j=z(\gamma_j-a)$ over the distinct ordinates just used, and $D(z)=\prod_{j=1}^s(z-z_j)$ with $s\ll l$. The map from $[-3,3]$ to the arc in (257) is bi-Lipschitz, by the elementary sine bound on angles of modulus at most $3/2$. For **any subset that is a union of components** there is a polynomial P of degree less than s taking value one on the selected nodes and zero at all the others, with
$$
                          \|P\|_{\mathrm{coeff},1}\le m^{C_0}.               \tag{262}
$$
The constant is independent of B, the subset and the internal node spacings. To see this, take the boundary of the union of disks of one common radius between $l^{-5}$ and $2l^{-5}$ about the selected nodes, avoiding tangencies and multiple intersections. Orient the entire boundary including holes. It encloses no unselected node, and every point w on it is at least $l^{-5}$ from **all** nodes. Its distance from a selected node is at most $2l^{-5}$. Use (261) about the corresponding ordinate and the bi-Lipschitz estimate. For $l^{-5}\le r\le1$ the number within r of w is $O(l(r+1/\log l))$, using the total count at the largest radii. Consequently
$$
      \log|D(w)|^{-1}
      \ \le\ \int_{l^{-5}}^1\#\{j:|z_j-w|\le r\}\frac{dr}{r}
      \ \ll\ l .
$$
A unit-interval count alone here would lose a factor $\log l$ in the exponent. Now set
$$
             P(z)=\frac1{2\pi i}\int_{\partial}
                    \frac{D(w)-D(z)}{(w-z)D(w)}\,dw .
$$
At each node this integrates $1/(w-z_j)$, as required. The divided difference polynomial in z has coefficient sum at most $s\,2^s(1+2l^{-5})^s$ since $\|D\|_{\mathrm{coeff},1}\le2^s$. The boundary length is at most $4\pi s l^{-5}$. These bounds prove (262) even with arbitrarily close distinct nodes. The empty selection uses the zero polynomial.

We have $0\le W_n\le1$ and, for some absolute $c>0$,
$$
 \begin{split}
   1-W_n(x)&\ll e^{-cn} \qquad (|x|\le1),\\
   W_n(x)&\ll e^{-cn}(1+|x|)^{-4} \qquad (|x|\ge3).
 \end{split}
$$
Indeed $c_n\ll\sqrt n$ by integrating on $[-n^{-1/2},n^{-1/2}]$, and $\sup_{|t|\ge1}|\sin(t)/t|<1$. Retain four factors for the remote integrable tail. Take B large enough that $s\le n$, $B>2C_0+2$ and $cB>2C_0+2$.

For q negative components meeting I use the q individual indicator polynomials $P_j$ from (262). All their selected nodes have $|\gamma-a|\le1$ for large m. They are linearly independent by evaluation. For $P=\sum_j v_j P_j$, the contribution to (260) in the quadratic form from the whole inner range $|\gamma-a|\le3$ is at most
$$
                  (-1+O(l e^{-cn}))\sum_j|v_j|^2 .
$$
This uses the **integer** negative mass of each component. The outer absolute contribution is at most $O(q l m^{2C_0}e^{-cn})\sum_j|v_j|^2$ by the unit bound. The squared coefficient norm is at most $q m^{2C_0}\sum_j|v_j|^2$. The Rayleigh quotient on this entire space is thus at most $-1/(2q m^{2C_0})<-2m^{-B}$ eventually, for each fixed q. The min-max principle proves (259). The asserted precision costs at most $n m^{-B-1}$ in operator norm and leaves both conclusions about the threshold intact. Exact positivity in the matching case refers to the exact matrix.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** In [the same script](scripts/transport_r10.py) and [receipt](transport_r10.json), use rational circle points $(1+ix)/(1-ix)$ with $x=0,1/r,2/r,1,1+1/r,2$ for $r=8,16,32,64,128,256$. Group the successive points in blocks of sizes 3, 2 and 1, taking each order in $\{-2,1\}$. Exact Lagrange polynomials on the six nodes and a separate Toeplitz quadratic-form calculation with weight one give 1152 equalities. The selected mass is negative in 672 cases, including 120 with nonnegative total mass. Transposing the moment array while keeping the same coefficients changes all 1152 readings. These are finite tests of (260) and the indicator step alone. They do not establish the growth bound in (262), the population of components, or any upper estimate on actual negative eigenvalues.

The remaining question in this version is whether the **actual arithmetic matrix** can have unbounded negative index at polynomial precision on a nonvanishing population. An unsigned bound on the norm of its prime part, with no corresponding comparison to the archimedean term, would lose the test. The new statement requires no recovery of the individual ordinates from the prime data.

### 1.91 A larger detectable eigenvalue on the same matrix

**PROVED-FULL [equivalence | unchecked | class].** In (259) one can count just the eigenvalues
$$
                  \lambda<-\exp\big(-B(\log\log m)^2\big)                     \tag{263}
$$
for all sufficiently large fixed B, with the same cutoff $m^{3B}$ in (258). For this assertion allow Hermitian entry errors at most $\exp(-2B(\log\log m)^2)$. The matching case gives no such negative eigenvalues even with those errors. The gain is from localizing the interpolating vector inside the **same** coefficient space. The earlier bound (262) applies to every twist, whereas this improvement uses a density-one set.

Put $L=(\log l)^2$ and $J=\lfloor l/L\rfloor$. Outside a set of vanishing logarithmic mass, every interval of length $6/J$ in the compact region at issue contains at most $C L$ absolute orders. Indeed in §1.48 the proof of (155) gives $O(\log l)$ zeros per grid cell of length $h\asymp(\log l)/l$ for every line, simultaneously. Cover by $O(1+(Jh)^{-1})$ cells and sum with the fixed absolute Brauer weights. The discarded proportion on each dyadic block tends uniformly to zero, and the same holds for its logarithmic average. Retain the q components from §1.89 on the other rows.

For each selected component choose a member $\gamma_*$ and let $y=t-\gamma_*$. Interpolate on **only** the nodes with $|y|\le3/J$, using $\exp(iJy/2)$ as the new variable. The chosen component lies wholly inside this window. Give its nodes value one and the other nodes value zero. Call the resulting polynomial P. It has degree below $C L$ and
$$
                             \|P\|_{\mathrm{coeff},1}\le e^{C_1 L}.
$$
Here are the details of the improved price. In the scaled arc an r-neighborhood of a node, $0<r\le1$, now holds at most $O(Lr+\log l)$ nodes by the same grid count in an interval of length $O(r/J)$. The selected nodes remain separated from the unselected ones by $\gg Jl^{-4}$. Use radii in $[l^{-5},2l^{-5}]$ as before. The integral bounding the log reciprocal of the denominator costs $O(L+(\log l)^2)=O(L)$. The degree and the boundary length in the proof of (262) now give the stated bound. The constants are independent of the choice of centre, B and q.

Use in the original variable the polynomial with values
$$
         P\big(e^{iJy/2}\big)
               \left(\frac1J\sum_{j=0}^{J-1}e^{ijy/2}\right)^{\lceil A L\rceil}
                                                                            \tag{264}
$$
for a sufficiently large fixed A. Recentring from a to $\gamma_*$ multiplies coefficients by unit phases. This is a polynomial in $z(t-a)$ of degree at most $(C+A+1)l$ and coefficient sum at most $e^{C_1 L}$. Within the selected component the last factor differs from one by $O(ALJ l^{-3})=O_A(l^{-2})$ using its diameter and the telescoping power identity. Thus the total error there in its squared modulus against the orders is $O_A(l^{-1})$. On the other local nodes the polynomial is zero.

For $3/J\le|y|\le 5$ the modulus of the normalized geometric sum is bounded by an absolute $\rho<1$ for all large J. Indeed for $3\le J|y|\le20$ use uniform convergence of its modulus to $|\sin(v/4)/(v/4)|$ at $v=Jy$. For $J|y|>20$ use $1/(J|\sin(y/4)|)\le2\pi/(J|y|)$. These ranges cover the rest of $|t-a|\le3$. Choose A so that the product in (264) there has modulus at most $e^{-3L}$. Outside $|t-a|\le3$ use just the coefficient bound and the original exponential tail of $W_n$.

For any fixed q these q vectors are independent for large m, by their evaluation matrix at the q chosen members, with diagonal one and off-diagonal entries of modulus at most $e^{-3L}$. In their Gram form for (260) the diagonal entries are at most $-1+o(1)$ and the off-diagonal entries are $o(1)$. Indeed, within the inner range, at any node at most one polynomial can have modulus greater than $e^{-3L}$, and that one has modulus at most one. The outer absolute cost per entry is $O(l e^{2C_1 L-cn})$. The squared coefficient norm for the combined vector is at most $q e^{2C_1 L}\sum_j |v_j|^2$. Take $B>\max(C+A+2,2C_1+2)$ and large enough for §1.90. Min-max gives q eigenvalues below $-2e^{-BL}$ eventually. The operator error $n e^{-2BL}$ is negligible. This proves (263). It reduces the precision demanded **after summing** the entries. It makes no assertion that truncating the underlying prime contributions to that same precision individually is sufficient.

**Equivalent rank formulation [equivalence | unchecked | class].** Write (258) as $T_\psi=H-P$ with H the complete archimedean and conductor term, P the full prime term, and $\epsilon=\exp(-B(\log\log m)^2)$. The count in (263) is exactly
$$
   \min\{\operatorname{rank} Z:\quad Z\succeq0,\quad
                                  P\preceq H+Z+\epsilon I\}.
$$
The lower bound follows by intersecting the kernel of Z with the offending spectral space. Equality uses the positive part of $P-H-\epsilon I$. This makes a direct connection to the two-error question at the start of the report. One needs an **upper** decomposition of the arithmetic excess with a small-rank correction, on the original labels. The sign of the residual error is one-sided. The matrix units are the original monomials of (257), so no bound on a rescaled or padded matrix transfers without the metric comparison. In particular, if $T_\psi=U^* S U$ and $S\succeq-Z'-\delta I$ with $Z'\succeq0$, it suffices to have tight rank of $Z'$ and $\delta\|U\|^2\le\epsilon$ on the chosen sequence. Indeed use $Z=U^*Z'U$. No integrality of this spectral correction follows just from the rank identity, and no such upper decomposition has been established in the open cases.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **Review priority for (257)–(264) [equivalence | unchecked | class].** Check the two signs of (258), the absolute Hecke count in (261), the use of disjoint closures for components, and the bound on the entire interpolation contour. Check that the power B in (259) is independent of q. Verify the finer grid count from (155), the localization in (264) and its use inside the same degree bound. The precision applies to matrix entries after all terms have been added.
* **Review priority for (240)–(256) [implication | unchecked | class].** Verify the two-variable averaging in (241), the principal parts in (243) including repeated assignments and the ordered telescoping correction. Check the sign and the two radial shifts in (246), the long end of (247) and the cancellation of the left correction with high multiplicities. For the fixed interval, verify the horizontal choice in (155) and the use of (166) only under location. For (251) check the factor $1/\pi$, the capacities in (253), the two $O(1)$ mesh costs, and the prime squares in second mean. No bound on the maximum of (251) in the required family is known here.
* **Review priority for (221) [theorem | unchecked | class].** Check the limiting strip in (223), the full-order zeros of both products, the loss on the small circle in (231), the exponent on both lines in (228), and the decay along the entire left tails in (235). Check the direct truncation before extending and the uniform first mean (237). Finally verify that the use of the cusp comparison after (239) starts from the masked identity and does not need (155) or (166). The unconditional conclusion counts multiplicities. It gives no finite height cap.
* **Review priority for (209) [implication | unchecked | class].** Check reduced versus unreduced fractions, both ends of (211), the change of integration at common length in (214), pattern density before (218) and the limiting order in (217). Then check the compact law, inclusion of the frequency support in the limiting pole set, absence of isolated support and the two finite subcovers in §1.74. The uniform lower mass is on the logarithmic scale. The preceding result (197) does not by itself imply it.
* **Review priority for (197) [implication | unchecked | class].** Check (199) after removing finitely many primes, the probability law tilted at a sampled frequency, the two different uses of first and second moments, and why poles of unbounded multiplicity are allowed in (205). Test the marginal conditional independence before introducing the wave, the primitive Gauss signs in (207), the uniform J tail at negative radial shifts and the scalar recovery in (208). Constants are allowed to depend on H.
* **Review priority for (185) [implication | unchecked | class].** Check the mask against (146) with imprimitive conductors, the doubled role of R in the volume and the new coordinates, both signs of the angular derivative, and the common-cover computation of (192). In (191) verify the uniformity in all other primes and the separate treatment of tempered and complementary local components. Check the order of limits and the one-sided distribution argument in (193)–(196). No lower bound uniform in the arcs is proved.
* **Review priority for (165) [implication | unchecked | class].** Test (167) first, then the double limit with the common Fourier probe in (170), summation over imprimitive conductors, the full normalization in (176), the two truncations before (182) and equality of both projected norms in (183). Check the switch to cusp period h and that a single eigenvector works at all good primes. The proof transfers Hecke through (184), which requires the full norm. Neither a weak limit alone nor an estimate on the real part of a local derivative gives the transfer.
* **Review priority for (142), (143) and (163) [implication | unchecked | class].** Check the primitive unit transform with $m$ and $M/m$ not coprime in (146), the weight of the tail in (149), the fixed-field estimate (150) and the sum over W in (153). Under location also check uniformity at zero in (155), the first-hit denominator in (158), the placement of $w_m$ in (159) and the limiting choices of K and H in (160). The prime proof uses a common short ratio interval, the product length in (164) and a change of variables before Parseval. No upper bound excluding the resulting populations has been proved.
* **Review priority for (124) and (137) [equivalence | unchecked | class].** Check the translated weight limit, the quotient by the fixed kernel, and the integration on a noncompact surface in (128). Check the subquotient argument for (129), the modulus $mN$ in (130), pullback of actual parabolics, the compact Hodge step, projection in each separate argument of (134), and the common eigenfunctional in (136). For (137) check finite index in the cost quotient, (138) for an arbitrary infinite-index subgroup and all ordered ratios in (139). No bounded eigenvalue as $J\to\infty$ is established in the open cases.
* **Review priority for (104) [implication | unchecked | class].** Check both the conductor and height dependence in (108)–(109) and the junction to the low piece. Verify the finite algebra in (111)–(112), the principal component (113), the three distinct row pairings (118), the signed Jacobi choice and the density gain in (122). Check the order of the choices in (123). The stronger location hypothesis is needed for the proof removing the base test.
* **Review priority for (79)–(101) [implication | unchecked | class].** Check the angular factor, both Cauchy radii and the simultaneous unit-bin convolution in (86). For (80) check (87)–(89) with both numerator and denominator factors, the shared cuts, length charges and independence of constants from K. For the converse check (90), word lengths in the cusp, weighted nonconcentration (98) and the spectral decomposition in all rotation types. Verify the finite cover in §1.28 before imposing the determinant character on the limit. Neither a power saving on a single selected input nor a fixed bounded-height test is the premise of the finite-list theorem.
* **Promotion gate for (43) [implication | unchecked | class].** A new proof is given, with no unproved auxiliary hypothesis intended. Independent review should first reproduce the multiplier (48)–(50), including the normalization of (1.3)–(1.4) in BFW, then the two inertia drops and absence of a punctual factor in (53), uniform descent across Frobenius cycles, and the exceptional ratio bound (59). Check that the full target coset is retained for dual cancellation, including the nonprincipal quadratic case. Finally reproduce the maximal-coset contradiction with the published predecessor constants. Numerical checks alone do not promote it.
* **Toward $.795$ [conjecture | unchecked | class].** With the current primitive large sieve the direct polynomial can have exponent at most $(1+a)/(2d)$ up to slack. At $.795$ and the limiting published a, the sixth-moment exponent *relative to r* would have to be below $3(1+a)(\beta-1/2)/d$, about $7.24$. Equation (45) gives about $9.91$. For the local approach remove the exact-compensation population via (38)–(39) with a signed lower bound on one cluster, uniform in the surrounding zero geometry. An individual coefficient lower bound without the neighboring principal parts does not suffice.
* **Signed orders [conjecture | unchecked | universal].** Under top-field ERH the missing theorem for the full files is a liminf below one for the negative part in (F), for every fixed character under test and every height cap. Equivalently exhibit the projected low-rank arithmetic witnesses specified after (G). Without ERH use (C). No such cost bound is established. At 41959 the first interval for T containing zero is now 36. Prove positivity at unbounded indices, or prove one negative eventual leading coefficient in the test of §1.3. A longer finite prefix alone does not settle the dichotomy.
* **Review priority for (63) [implication | unchecked | universal].** Check the private affine zero argument (72), its survival on every prefix, the cost (73) including the one-variable case and the reverse field degree. Verify the quadric use of transitivity and the comparison of the entire kernel after deletion of a prime. Then reproduce the powers of Q in (67), the 209 covering cells and the logarithmic terms of (64). A fixed-prime density statement alone cannot certify the composite criterion.
* **Moving divisors and prices [conjecture | unchecked | class].** In the strict regime control the sharpened square and cube events in §1.21, and the weighted repeat W in (23) with a fixed exponent margin. For uniform results include the excluded arguments as well. A bound for almost all **moduli** has a different denominator. The criterion (28a) now follows in density by §1.21. The all-start conclusions (25)–(26) retain their hypotheses. No reverse derivation of the archive tower-three estimate, no Row 39 endpoint constant, and no moving-level transfer of the 2730k metric is supplied.
* **Integral comparison [conjecture | unchecked | universal].** To use (30) for general archive closure one needs an actual tensor construction with the correct finite lattices, a bound on its heights at all embeddings and an archimedean diagonal in the same tensor. Hodge semistability of an unmarked object does not specify those data. It remains open here how to obtain them for the analytic signs or the effective exceptional sets.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** Use (38)–(39) on *packet residues*, grouping all principal parts within one connected cluster before applying the sparse reciprocal identities of (3a)–(3d). For a fixed Fourier mode (39) is small, but selecting just one residue destroys the estimate. Seek a contour weight that varies slowly across a whole cluster and separates adjacent clusters on the conductor side. The test is whether the seed still has a nonzero projection after the clustering.

**HUNCH [conjecture | unchecked | class].** In (F) retain all four first-prime windows as four separate legs until the final marked functional. Use a cut containing two disjoint windows on either side, and price the congruence lattice of each crossing by (30). This is attractive because a character and its conjugate can cancel a phase while losing the sign. In (E) the split reference retains it. The outstanding step is an arithmetic height bound for the resulting four-leg representative, with no use of the sign conclusion as input.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

The [Carbon hindsight guards](../../wave-20/ACTIVE_ERRATA.md#L177) on (124), (130) and (132) apply here. The input has scalar complex conjugation, hence a common gamma shift, even when a twist changes that shift to one. A genuinely odd doublet with opposite signs at infinity is excluded. Equation (130) uses the full modulus $mN$, and (132) uses every $g\in\mathrm{SL}_2(\mathbb Z)$ for cusp loops.

These are scoped corrections and barriers. The following proposed rows are ready for the [active register](../../wave-20/ACTIVE_ERRATA.md). The round's tracked-file boundary reserves that edit to the steward.

**R10-GAUSS** · Use the displayed Gaussian normalization and simple-zero threshold of Seat 6 §1.4. **REFUTED [counterexample | unchecked | class].** With the displayed normalized W, the factor on the prime sum is 2. At zero the main prime term cannot vanish since the square correction is $9/2$ and the order is integral. The two possible negative orders at a simple base zero have magnitudes 1 and 2. Conjugacy averaging gives $7\chi_{37}$, while the scalar identity with 420 survives. See §1.0.

**R10-MESH** · Obtain a better exponent for B rows from the specified moving theta samples, split jets, Euler multiplication and finitely many opposite-pole tests alone. **BARRIER [counterexample | unchecked | class].** The triangular common products of §1.2 realize $X^{\min(2,10d)-o(1)}$ rows with the stated right and reflected data. At a repeated trace-zero prime the factor $-p^{2\rho-2}$ defeats full reciprocity. These are not Artin examples.

**R10-MARK** · A lower real cost on the pair or a unit index after erasure suffices at height one on the original rectangle. **REFUTED [counterexample | unchecked | instance].** The pair price is $672/673$. The full price is one with 2112 compulsory marks. Every whole-index erasure keeps index one but raises the price. This is a fixed-level obstruction to unpriced pullback.

**Phase convention [counterexample | unchecked | finite_test].** In the Fourier expansion with column $\chi(u)$ the multiplier of a raw coefficient indexed by n is $\chi(n)\tau_-(\bar\chi)$. Conjugating only $\chi(n)$ fails on 400 of 486 checks at 83. One may consistently relabel the whole mode by its inverse, including u and the Gauss sum. This preserves coset sizes. It gives no license to invert just one factor in (3). This is a guard on using the inherited formulas, with no change to the escape argument.

**Other limits.** A single helper applied on both sides of (3) gives a multiplier bounded below in modulus. The saving in §1.13 has a different source. The arithmetic price LP is an upper relaxation and an optimizing support need not occur. At the centre the separate signed linear enclosures stop earlier than the square test. These facts concern the displayed estimates and do not preclude other methods.

## 5. DO-NOT-REDO & KILL CRITERIA

* If the proposed improvement depends only on the split and moving data listed in §1.2, test the triangular products before counting zeros.
* If a moment argument deletes a twist before completing the dual sum, charge the missing transform on the entire dual family. If it combines geometric labels without norm descent, use the nonsplit tests in §1.22.
* For (101) check the base saving first. For (104) in its place check location for all Dirichlet twists and the common exponent A. If applying the prime-only formula (102), take the prime limit at fixed height before increasing the height. A count bound under ERH does not follow from an absolute estimate on one residue.
* If a cluster is split into individual principal parts, require a bound on the separation cost before invoking (39). If a reciprocal argument uses repeated lifts at one helper as independent shifts, apply the parity test of R9.
* If a claimed density estimate counts moduli, first convert it to an argument count, keeping the multiplicity of short roots. If only single primes are counted, test the two distinct double hits in (28a).
* If a presentation lowers a frame price, pull it back to the original signed labels and charge height, support and saturation. If claiming the same price after a deletion, use (24). A quotient minimum needs its metric and its integral lift.
* If using a single-embedding error estimate in (30), provide the other-embedding bounds on the same algebraic representative. A small conjugate of a single entry is insufficient.

**Next attack.** Under the all-twist location input, bound the negative index in (259) on one sequence of long logarithmic blocks per doublet. Use the signed prime powers and the gamma metric on the same coefficients. Use the larger threshold (263) from the local interpolation proof. An alternative is to prove tightness of (251) on one fixed interval and one prescribed product per doublet. Keep the nonnegative tent and its negative conductor term together, then use both half-plane contributions before maximizing in the mesh variables. The power terms already cost a bounded second mean by (255). Without location, bound the frequency of large values of (220) along one sequence of long logarithmic blocks. The test can equivalently use tightness of the total order below (222). One may even pay for the signed transport in (240). Under location, establish tightness in (210) on just one sequence of long logarithmic conductor blocks. One fixed parity and a prescribed product of open arcs at finitely many primes suffice. For example, a finite upper bound along the sequence for the mean of the logarithm of one plus (102) would do. It also suffices to prove countability of the limiting pole sets almost surely on the selected rows for one subsequential law in §1.74. Choose all these data separately for each doublet. No rate or common pole is needed. Keep the order of the prime and conductor limits. A second approach is to bound a single eigenvalue in (125) by exploiting common Euler labels across words before summing over L. Alternatively, on a single block with $X^\epsilon$ primes from one class, test whether the disjoint prime windows rule out the populations in (137) by a bound on (102) after the fixed-height limit. A saving in the count of occupied intervals suffices even if individual residues are very large. For the ordinary quotient, test whether the signed four-window observable (E) admits an integral lift meeting (30) on one two-against-two cut at the exact simple-base negative cases $R_{37}=-1,-2$. The initial target is to rule out the smaller negative magnitude. The test must retain the factor 7 in the class average, all prime-square corrections and the pullback of the signed functional. It would bear directly on an unmodified archive file even with ERH available.

**EE Feedback** · The new instant pack took 0.89 seconds and surfaced the live L2 R11 and local Euler warnings.
The quoted filename and twist query still ranked tar-header facts above analytic leads. Boost exact theorem phrases within the named file family.

For each document seal replace **both** document digest strings below by 64 zeros before hashing the full UTF-8 document, including its final newline. The verifier digest is literal.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] For even determinant-one binary icosahedral doublets over Q with any fixed Dirichlet twist, a pole above beta_10 in (42) forces Laurent escape on both ends. The same proof gives the every-coset bound (44). For scalar-at-infinity doublets over Q, (79) on the finite list gives cuspidal automorphy. With top-field ERH, (80) suffices. Assuming location for all Dirichlet twists, (137) forces failure on some primitive twist at each prime outside O_rho,eps(X^eps) exceptions for every fixed eps>0 if there is no matching form. No saving on the base member is assumed there. Without location the Laurent version needs the base test. Independently, absence of a matching cusp form forces a positive proportion of primitive twists with poles up to (1/pi+delta) log log X by (142), and in each prescribed open interval with top-field ERH by (165), even fixing either parity and simultaneous open arcs for finitely many local phases by (185), and any fixed number of distinct poles on the same twist by (197). In (209) the positive lower mass on long logarithmic conductor intervals is uniform in the required count. Without location, (220)–(222) give the same uniform lower mass for arbitrarily large total pole order below (log log m)/(2*pi)-C for every fixed C, still prescribing parity and open local arcs. This extends to the signed pole-to-zero assignment (240). See (163) for almost every prime. [equivalence | unchecked | class] Under all-twist top-field ERH the finite first-prime test (251)–(252) characterizes matching. The cutoff at conductor m is exp((log m)^2). With all prime powers and the archimedean term, (259) reduces the cutoff to m^(3B) for sufficiently large fixed B and the dimension to ceil(B log m), allowing absolute entry errors m^(-B-1) for the index test. With (155), the same matrix permits entry errors exp(-2B(log log m)^2) in (263). [equivalence | unchecked | class] Finite rank in (124) on the original scalar doublet alone is equivalent to entirety of all twists, without location. [theorem | unchecked | class] For X <= r < 2X the c square-root window above X^(31/32) reduces to (X^1.007,X^7.153) outside O_eps(X^(1-1/2000+eps)) arguments. [theorem | unchecked | universal] Composite roots in (63) admit power savings through quartic squares and degree-eight cubes, and for the threshold (64) in all degrees. The adelic bound (30) tests every cut. [theorem | unchecked | instance] All 2112 labels are needed at height one and T_0 through T_35 are positive at 41959."
  open_assumptions: "Independent audit pending. The rank bound (125), signed-order estimates (F) and (103), tightness in (240), (252) or (259), escape at .795, strict uniform MEB and moving selector remain open. Uniform conclusions (25) and (26) use the trusted effective abc input. No whole-file closure."
  hunches: "Test the marked two-against-two cut of the split-reference prime windows. Retain whole opposite-pole clusters under reciprocal transport."
  refuted: "Seat 6 Gaussian normalization and simple-base threshold as printed. The listed finite Euler and moving tests alone do not save beyond the sharp power. Pair cost and single-erasure index do not certify a full height-one lift."
  do_not_redo: "If completing a dual moment keep all twists. If costing a quotient charge its pullback and saturation. If counting moving squares include joint hits and measure argument density."
  gate_c_delta: "0/6. Tier-1 Gate C 1/6 and 3/41. Tier-2 manuscript inputs earn no credit. Gate D 0/6 and 0/41."
  research_leverage: "HIGH — under location, matching is equivalent to a negative-index test on a logarithmic-size matrix with polynomial prime range. No separation premise. The bound on this index is open. A coset moment improves escape. Composite powers clear quartic repeats. Integral lifts use original labels."
  audit_needed: "Review (45) through the BFW local factors, Katz convolution and nonsplit descent, exceptional lattice (59) and the R8 contradiction. Check the triangular Euler products, determinant curves, tensor quotients, centre error budgets and integral lifts. Check (72) through (74), reverse field degree, adaptive primes and (64). Check the adaptive look at both signs of the Hecke factors in (89), the centre and cusp estimates, the finite cover and the character descent in (101). Test the conductor dependence in (109), the diamond identity (112), the odd cycle, the exceptional-set exponent and the stopping argument (123). Check the harmonic limit (127), finite Hecke factors (129), mN in (130), the Hodge step, extension elimination (134)–(136) and the nested divisors (140). Check the all-conductor Fourier decomposition, Poisson averaging, conductor mesh at zero, bilinear first moment, fixed-height filter and prime subcells in (144)–(164). Check (167) at long primes, the common probe in (170), the frame density and period (176), both tails in (182), and (184) on the opposite cusp. Verify the level index in (188), the determinant and local bound in (191)–(192), and one-sided decay and continuation in (193)–(196). Check the change of measure (200), point support and envelope (205), and the uniform tail and scalar pairing in (207)–(208). Verify the height interval in (211), weight (214), and the uniformity from compactness following (219). For (221), check (223), (226), the balance (228), circle (231), full left tail (235), truncated direct wave (236) and unconditional use of the cusp comparison after (239). Check the transport mean (241), ordered principal parts (243), fold and tails (246)–(249), heights in (250), explicit formula signs, duality, interpolation and prime squares in (251)–(256). Check the signs in (258), negative components, local density (261), contour interpolation (262) and the min-max margin in (259). Check scaled interpolation and the degree of (264) in (263)."
  next_attack: "For each scalar doublet under all-twist location, prove tightness of the negative index at threshold (263) on one sequence of long logarithmic blocks with one parity and product of local prescriptions. Keep the archimedean metric and all prime powers. Without location test signed transport (240)."
  deliverables_sha256:
    report: "attacks/persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md ca891218e427956f09b3ce5e0311fb822a305f514aa026696993d9cae2cd16d7"
    verifier: "attacks/persistent/astra63_phase2_unified_lab/scripts/verify_r10.py 07b3e9922d7c724cbdfeea86debcc3cf854c24ae1c27e8eb8df758ee21be9ca9"
    inbox: "wiki/inbox/20261213-064010_astra63-phase2-lab_round10_ab10.md ebec834a5219fcd8ed816ecd4464b50ff3f7fe12495529ac1c80e3b6f135486a"
```
