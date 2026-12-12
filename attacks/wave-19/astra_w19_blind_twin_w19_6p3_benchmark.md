# Blind benchmark for W19-6P3

| Part | Executive verdict |
|---|---|
| I · Artin orders | **PROVED, sharp for the inequalities.** At every base-zero multiplicity $m\ge1$, poles of every prescribed depth $k$ survive all genuine reducible self-square order tests on the two perfect groups, even with all projected monomial tests. The complete integer test is finite. The minimum compensating multiplicities are given below. The three projected self-square loci have explicit quadratic inequalities. |
| II · Frey congruences | **PROVED upper estimate, dyadic allocation OPEN.** Uniformly on the specified family, $\log m_f\ll N^{1/3}(\log(3N))^3$. Sturm and this height estimate bound the 2-adic length. A conductor-polynomial dyadic bound remains open. |
| III · Cartesian powers | **PROVED $6\le\max d_0(A_2)\le229$.** A smooth good elliptic factor preserves the exact six-copy onset. An absolutely simple ternary Jacobian has onset four. An absolutely simple dyadic example with wild group of order 32 has the attained upper bound 33. Eventual constancy follows from a common denominator and convergence. The general variety assertion and the existence of a surface exceeding six are **OPEN** here. |
| IV · Foundations | **PROVED register minima $21/28$.** All 41 members are indexed down to source lines. Seven clusters organize the surviving requirements. An absolute count of mathematically independent principles is **underdetermined** without an admissible principle language and a derivability relation. |

The [prompt](web_ui_prompts/prompt_w19_6p3.md) has SHA-256 `d6296455e3b63d9b0a8361c6e015c60e51e59d754dc9aca3eb3773a27432e813`. The *archive* *(private archive)* has 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Every regular member equals both its worktree counterpart and its Git blob at `d2579b5c4257efd7db9f7a1c1bf825001b493b5e`. The only additional workspace research input is the expressly named [Frontier 14 report](astra_w19_frontier14_cluster1_satellites_and_uf.md), SHA-256 `0273bedf2bd1e8f3a09e1ab410ee3109fe6a92c436d44393f17381011ef0b106`. Finite certificates run in ordinary Python/SymPy. The infinite implications below are mathematical proofs using the stated prior results.

## I. Which positivity test is being imposed?

Work at an interior point $s_0\ne1$, on the critical line for the witnesses. Let $n_i\in\mathbb Z$ be the order assigned to the $i$-th irreducible and $n_0=m=\operatorname{ord}_{s_0}\zeta_K$ in zero-based indexing. The coordinate orders are $1,3a,3b,4,5$, $1,\mathrm{sgn},4+,4-,5+,5-,6$, and $1,2a,2b,3a,3b,4o,4s,5,6s$, respectively. All characters are self-dual. Here $4o$ is the four-dimensional representation inflated from $A_5$. Character labels distinguish Galois conjugation of coefficients from complex conjugation of values. The literal Artin statement asks for an entire function for each **nontrivial irreducible** with the prescribed determinant Euler factors. The Dedekind file asks for both a quotient and a compositum identity, and ERH specifies the zeros of the pole-cleared Dedekind zeta. [Artin 27–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) · [Dedekind 10–22](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22) · [ERH 8–12](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12)

Write $T_{ijr}=\langle\chi_i\overline{\chi_j},\chi_r\rangle$, $D(n)_{ij}=\sum_r T_{ijr}n_r$. Then $D(n)=mI+D(0,n')$ and $Q_n(c)=c^tD(n)c$. The tests on reducibles are equivalent to copositivity on the real nonnegative orthant. A rational vector can be scaled to integral multiplicities and doubled to make it reducible. Continuity treats real multiplicities. Positive semidefiniteness would additionally test signed vectors.

### Exact integer solution for every fixed base order

The following is a finite, quantifier-free description in the unknown orders. For $G=A_5,2.A_5$, take respectively $h=5,9$. For every nonempty $S\subseteq\{0,\ldots,h-1\}$, put $D_S=D(n)[S,S]$, $d_S=\det D_S$, and $u_S=\operatorname{adj}(D_S)\mathbf1$. The full order set for the all-square hypothesis is

\[
 \boxed{\{(m,z):z\in\mathbb Z^{h-1},\quad
       \max_{i\in S}d_S(u_S)_i\ge0\quad\text{for each }S\ne\varnothing\}.}
\]

There are 31 or 511 such tests, with no search bound on $m,z$. For the joint hypotheses include $n\cdot I(H,\theta)\ge0$ for the 17 or 32 distinct raw induction columns. The stabilized reduced powers already belong to the nontrivial-Hecke cone. If all projected inductions are separately assumed regular, additionally impose $z\cdot PI(H,\theta)\ge0$. The exact fusion and induction arrays are emitted by `--group A5 --fusion` or `--group 2A5 --fusion` in the verifier. This specifies even the fibers with several simultaneous negative coordinates. The tables in Appendix I also specify the tensors directly over the real quadratic field.

**Proof.** A negative minimum on the unit simplex has a minimizer of smallest support $S$. On that face $D_Sx=\lambda\mathbf1$, with $\lambda=x^tD_Sx<0$. If $D_Sv=0$ for $v\ne0$, then $\lambda\sum v_i=0$. Moving along $v$ to the face boundary preserves the sum and the value, contradicting minimum support. Thus $D_S^{-1}\mathbf1=x/\lambda$ is strictly negative in every coordinate. Conversely, $y=-D_S^{-1}\mathbf1>0$ gives $y^tD_Sy=-\sum y_i<0$, and denominators can be cleared. Singular faces therefore need no strict test. The displayed polynomials work also when $d_S=0$.

There is a simple projection formula if $m\ge1$ is allowed to vary. The projected joint order set is exactly the integral dual of the nontrivial-Hecke cone $B$. Necessity comes from nontrivial inductions. For sufficiency fix $z\in B^*\cap\mathbb Z^{h-1}$, take $m$ large enough for diagonal dominance of $mI+D(0,z)$ with nonnegative diagonal, and increase it to pay for each of the finitely many trivial-character inductions. Each such raw column contains one trivial constituent. This even gives a positive semidefinite extension. Imposing the projected tests changes the projection to $M^*\cap\mathbb Z^{h-1}$.

### Sharp compensation at a prescribed zeta zero

Let the target order be $-k$, $k\ge1$. Costs count only positive orders of **other nontrivial** irreducibles at the same point, once with weight one and once weighted by representation dimension. The compulsory base zero is separate. The minima hold simultaneously, with all self-square, raw and projected monomial inequalities.

| Target | Variables | Minimum count | Minimum dimension-weighted count | An attaining order vector |
|---|---|---:|---:|---|
| $A_5,3a$ | $v=\max(0,\lceil k^2/m\rceil+k-m)$ | $k+\max(k,v)$ | $3k+4(k-v)_++5v$ | $(m,-k,k,(k-v)_+,v)$ |
| $2.A_5,2a$ | $r=\max(0,\lceil k^2/m\rceil-m)$ | $k+r$ | $4k+3r$ | $(m,-k,0,0,r,0,k,0,0)$ |

For $A_5$, actual Hecke columns give $n_{3b}\ge k$ and $n_4+n_5\ge k$. The binary face $(1,3a)$ has diagonal $m,m-k+n_5$ and off-diagonal $-k$, hence $n_5\ge\lceil k^2/m\rceil+k-m$. Minimizing both costs under these inequalities gives the stated lower bounds, even if other negative coordinates are allowed. To attain them, the nontrivial coordinates for $0\le v\le k$ interpolate the two rays $(-1,1,1,0),(-1,1,0,1)$ at total weight $k$. Both lie in $M^*$. For $v>k$ add positive fifth-coordinate order. All entries outside the one binary block are nonnegative by the fusion table on these two rays, with an additional nonnegative diagonal $mI$. The binary block is positive semidefinite by construction.

For $2.A_5$ an actual column gives $n_{4s}+n_{6s}\ge k$. In these labels $2a\otimes2a=1+3b$, so the binary face forces $n_{3b}\ge\lceil k^2/m\rceil-m$. The spin and inflated supports are disjoint. With the indicated vector the only negative entries are the two symmetric pairs indexed by $(1,2a)$ and $(2b,4o)$. Their diagonals are $m,m+r$ and $m,m+r$, respectively, in the displayed pair order. This follows also from $2b\otimes4o=2a+6s$ and $4o^2=1+3a+3b+4o+5$. Remove those two positive semidefinite blocks and the remainder is entrywise nonnegative. The initial ray $(0,-1,0,0,0,0,1,0,0)$ passes every projected induction, and the added orders preserve it. Exchanging the conjugate labels gives the partner formulas.

In particular $m=k=1$ permits $(1,-1,1,0,1)$ and $(1,-1,0,0,0,0,1,0,0)$. In the first example $D[3a,4]$ on those two indices has determinant $-2$, despite copositivity. For $m=0$, the binary form on $t\mathbf1+\rho$ is $2t n_\rho+n(\rho\bar\rho)$, which goes negative for large integral $t$ whenever $n_\rho<0$. Common line-character twists cancel out of a self-square. Even in a larger group the self-square of the line $\psi$ is $\mathbf1$, so a nonzero $L(s_0,\psi)$ leaves the diagonal cost $m$. A mixed term can involve $\rho\bar\psi$, whose order needs its own input. The two perfect groups have no internal nontrivial linear character.

**If the earlier formal symmetric-power tests are retained as well.** The compensation table above is for all genuine self-squares, raw/normalized monomials and stabilized tensors as requested. Adding *every raw irreducible* $\mathrm{Sym}^j$, $j\ge2$, is a different strengthening. Both triplet endpoint rays pass all these tests and every nested subgroup permutation difference. In the binary group $\mathrm{Sym}^7(2b)=2a+6s$ forces $n_{6s}\ge k$. With $m=k=1$, a lone compensating $6s$ zero fails: the multiplicity vector $c=(1,2,0,0,1,0,0,0,0)$ gives $Q=-2$. Extra order on $2b$ has no effect on this face. Thus cost below nine in positive nontrivial dimensions is impossible: it would permit only $6s$ and at most one extra doublet, with the target fixed. Two zeros of total dimension nine suffice, attained by $(1,-1,0,0,1,0,0,0,1)$. Its matrix dominates $(c_0-c_1)^2+(c_1-c_4)^2$ coefficientwise after these two squares are removed. For a single compensating zero of higher multiplicity entirely on $6s$, the same face still costs $-2$. Hence the minimum positive multiplicity is two under this stronger system. Arbitrary pole depth at any $m\ge1$ still survives: add a $6s$ order $k$ to the binary table's attaining vector. It dominates the symmetric-power and tower witness $(0,-k,0,0,0,0,0,0,k)$, and it only increases its original self-square matrix.

There is a finite decision for these optional constraints too. Append all rows $\operatorname{Ind}_H1-\operatorname{Ind}_J1$ for $H\subset J$. In dimension $b$ each symmetric multiplicity on a residue class modulo the group exponent $e$ is a polynomial of degree at most $b-1$: its generating function on a conjugacy class is $\prod_i(1-\lambda_i t)^{-1}$ with $\lambda_i^e=1$, and partial fractions give the assertion from degree zero. Recover its order polynomial by $b$ equally spaced samples starting at representatives $2,\ldots,e+1$. For a nonconstant polynomial with positive leading coefficient, its minimum over nonnegative integers occurs at zero or at one of the integers bracketing a nonnegative real critical point. A negative leading coefficient fails. Constant and zero cases are immediate. The verifier uses exact exterior-character recurrences, rational differences and real-root isolation. This prevents assigning a certificate for one compensated spin ray to a different one. [Pinned tower and symmetric-power scope](astra_w19_blind_four_chasm_benchmark.md#L106-L144)

**External abelian twists can all be tested at once.** Let $C$ be any finite abelian group. Extend a feasible vector by $n_{i,\nu}=0$ for every nontrivial character $\nu$ of $C$, and $n_{i,1}=n_i$. For $V=\bigoplus_\nu V_\nu\boxtimes\nu$ on $G\times C$ the new order is exactly $\sum_\nu Q_n(V_\nu)\ge0$. In particular every nontrivial line of $C$ has order zero. For any subgroup $H$ of the product, the $C$-invariant part of $\operatorname{Ind}_H^{G\times C}\theta$ vanishes if $\theta$ is nontrivial on $H\cap C$. Otherwise it is $\operatorname{Ind}_{\mathrm{pr}_G H}^{G}\bar\theta$, by realizing induction as equivariant functions and then taking functions constant on $C$-cosets. A nontrivial descending $\theta$ stays nontrivial. Thus the raw and projected Hecke tests also persist whenever imposed downstairs, as do the cone-certified tails. Every finite family of finite-order Hecke twists factors through an abelian group, and a perfect Galois group has no nontrivial common abelian quotient. The product model therefore tests the pertinent group structure. For an actual abelian base extension the zeta factorization also retains the base zero, since all additional nontrivial Hecke factors are entire. The construction prescribes formal orders only.

### The entire-Hecke cone and the obstruction

Put $I(H,\theta)=\operatorname{Ind}_H^G\theta$, $P(W)=W-\langle W,1\rangle1$. Let $B$ be the rational cone generated by nontrivial linear Hecke inductions, $M$ the cone generated by all $PI(H,\theta)$, and $U$ the raw cone of all $I(H,\theta)$. Every nonzero **unnormalized** self-square has a pole of order $\sum c_i^2$ at one, by Brauer induction and Hecke nonvanishing there. The unconditional entire assertion from $B$ concerns $L(V\bar V)/\zeta_K^{\sum c_i^2}$. A positive rational combination suffices since Artin functions are meromorphic and denominators can be cleared in their divisors. $PI(H,1)$ has function $\zeta_{E^H}/\zeta_K$. Thus global entirety on all $M$ would already prove the Dedekind quotient assertion. A point away from $s=1$ with $m=0$ does allow all these projected inequalities locally. [Definitions of the three cones](astra_w19_universal_analytic_tensor_stabilization.md#L14-L28)

For any $c\in\mathbb N^h$ set $x_r(c)=\sum_{ij}T_{ijr}c_ic_j$, $1\le r<h$. The **exact sets requested in the cone sense** are all $c$ with $\sum c_i\ge2$ for which $a\cdot x(c)\ge0$ for each row $a$ in the applicable Appendix I list. These are explicit homogeneous quadratic inequalities for arbitrary multiplicities, including cancellations between constituent products. The number of distinct nontrivial-induction columns, projected columns, $B$-facets and $M$-facets is $8,15,6,6$ on $A_5$, $24,41,13,9$ on $S_5$, and $20,30,12,12$ on $2.A_5$. Global arithmetic results for particular fields could protect additional functions. A cone computation classifies exactly the stated proof method.

**Anti-circularity theorem.** If $z\in B^*$, $m\ge0$, and $P(V\bar V)\in B$, then $Q_n(c)=m\sum c_i^2+z\cdot x(c)\ge0$. Every stabilized $F_d$ has its reduced vector in $B$ by the certified tail theorem, for every allowed $d$. Thus none of these tests removes any surviving raw monomial order witness. The same implication holds with $M,M^*$ when the projected orders are justified. A negative evaluation separates the **whole** tested vector from its protecting cone. If every constituent product in its expansion belonged after projection to that cone, positive linear combination would put the whole vector there. This proves the necessary missing-input claim at the level of products. Requiring a particular factor to be independently entire is stronger than proving a suitable inequality for a sum of factors. [Stabilized tails](astra_w19_universal_analytic_tensor_stabilization.md#L42-L72)

An inequivalent-constituent cross-term need not be responsible. With $n=(0,-1,1,1,0)$ on $A_5$, $n((3a)^2)=-1$. The reducible $V=2(3a)$ kills this raw and projected monomial witness with just the one tensor type. On the binary group, a spin order can only be detected through a tensor with opposite central parities, since equal parities multiply to even parity. This is a genuine mixed-input requirement in that particular case. All pole vectors in this section are formal local divisors. Realization by the Artin factors of a number field is open.

## II. The integral newspace and the size of the full degree

Let $a+b=c$ be a primitive positive triple in the prompt's semistable regime $32\mid abc$, $N=\operatorname{rad}(abc)$. Write $F$ for the Frey curve, $O$ for the optimal curve, $f$ for its rational newform and $r_n$ for the **Fourier** newspace idempotent denominator. The squarefree elliptic congruence theorem gives $m_f=r_f=u_F r_n$, where $u_F$ is the collective old/new index. Using the integral toric lattice in place of the Fourier lattice introduces the component and saturation corrections in the pinned comparison. The rational archive ABC inequality instead fixes the intercept at $\operatorname{tower}(3,12n+90)$. Plain Szpiro uses local minimal discriminant and tame conductor and has several conjuncts. [ABC 15–40](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40) · [Szpiro 39–63](../../statements_only/statements_only/SzpiroConjecture.lean#L39-L63) · [Szpiro 181–193](../../statements_only/statements_only/SzpiroConjecture.lean#L181-L193) · [Integral comparison](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L205-L227)

**The local length.** In the integral new Hecke order $\mathbb T$, let $I=\ker(\mathbb T\to\prod_{g\ne f}K_g)$ and let $\lambda_f$ be the rational eigensystem. Then $\lambda_f(I)=r_n\mathbb Z$. Thus its localization at 2 measures exactly how many powers of 2 are required to separate all other branches at once. Equivalently, let $C$ have columns the Hecke operators through the Sturm bound in an integral eigenvalue coordinate basis on the newspace, and $b$ the coordinate column of $e_f$. For the full-row-rank lattice, write $d(C)$ for the gcd of its maximal minors. The exact pointwise answer is
\[
 v_2(r_n)=v_2(d(C))-v_2(d([C\mid b])).
\]
Indeed adjoining $b$ changes the index by the order of its class in the cokernel. The same calculation on the full Hecke image gives $v_2(m_f)$. One must use a basis for the actual order's ambient integral coordinate lattice with $b$ integral, for example product integer bases for the coefficient fields. The Sturm generation theorem follows also by duality from the Sturm congruence criterion at each coefficient prime. [Sturm lattices and indices](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L171-L199)

Here is a conductor and dimension bound that keeps the residual support. Let
\[
 B=\left\lfloor\frac{N}{6}\prod_{p\mid N}(1+1/p)\right\rfloor,\quad w=\omega(N),
 \qquad D=\sum_{g\ne f}[K_g:\mathbb Q],
\]
where the sum includes only same-sign newform orbits sharing a maximal ideal above 2 with $f$. Then
\[
 v_2(r_n)\le w+\left\lfloor D\log_2(4\sqrt B)\right\rfloor,\qquad
 D\le\dim S_{2,s}^{\rm new}-1.
\]
The operator $\prod_{p\mid N}(1+s_p W_p)$ separates the sign $s$ at a cost dividing $2^w$. Within the sign, Sturm supplies a differing coefficient by $B$ for every other orbit. Hecke recurrences supply a differing prime $p\le B$, necessarily good since signs agree. The monic characteristic polynomial of $a_p(g)$ on $K_g$, evaluated on $T_p$, annihilates the orbit. At $f$ its value is a nonzero integer of magnitude at most $(4\sqrt B)^{[K_g:\mathbb Q]}$ by the weight-two Weil bound. A conjugate equal to the rational $a_p(f)$ would force equality of the original algebraic number. The other residual factors separate integrally over $\mathbb Z_2$ by decomposition of a finite complete order into local factors. Multiply these annihilators. For the full degree add $v_2(u_F)$, at most $5w+\sum_{p\mid N}v_2(v_p(\Delta_F))$ by the collective old-space annihilator. Another bound is $\log_2 u_F\le(8/3+\epsilon)\log_2N+O_\epsilon(1)$. Both quantities are also bounded above by the full-degree estimate below. [Sign and residual argument](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L162-L186) · [Oldspace bound](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L205-L218)

**Why these invariants leave a dyadic possibility.** Rational 2-torsion fixes the residual pseudorepresentation. Ordinary 2-descent embeds the 2-Selmer group into two copies of the squareclasses supported at $2N\infty$, of dimension at most $2(w+1)$ here. Even a cyclic group of order $2^t$ has the same mod-2 dimension for every $t\ge1$. Merel's bounded torsion, mod-2 multiplicity results, Eisenstein localization and Ribet level lowering address different invariants. None of their stated conclusions bounds the 2-adic length of the collective same-sign congruence ideal. Likewise a rank-one orthogonal projector on a primitive vector $v$ in a unit Gram lattice has denominator $\langle v,v\rangle$ if a coordinate is 1. In rank five this can equal $2^t$ for every $t$, since $2^t-1$ is a sum of four squares. Positivity and the lattice rank alone allow these values. The arithmetic cusp and Hecke conditions on an actual Brandt vector are additional. [Calegari–Emerton on odd modular degree](https://arxiv.org/abs/math/0503359) · [Agashe–Ribet–Stein on congruences](https://wstein.org/papers/ars-congruence/current.pdf) · [Brandt comparison and arithmetic limits](../wave-17/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge.md#L174-L188)

A model exhibits the distinction between pairwise and collective depth. On $G=(C_2)^d$ take the order $\mathbb Z[2g_1,\ldots,2g_d]$ inside $\mathbb Q[G]$. A basis is $2^{|J|}g_J$. The trivial projector has basis coefficients $2^{-d-|J|}$, giving denominator $4^d$. Any distinct pair of rational characters differs by four on some generator and agrees modulo four on the whole order. All bad signs may be fixed. The model realizes arbitrary purely dyadic collective depth with fixed pairwise depth. Its rank is $2^d$. It carries no conductor comparison that could disprove a polynomial bound for actual modular forms.

At fixed $w$, the certified localization of a hypothetical $c\ge N^{1+\delta}$ with $r_n^{\rm odd}=N^{o(1)}$ gives $v_2(r_n)\ge(2+\delta-o(1))\log_2 N$. As $B\ll_w N$, the separating-orbit estimate forces $D\ge4+2\delta-o(1)$, hence at least five eventually. A bound $2^{v_2(r_n)}\ll_\epsilon N^{2+\epsilon}$ would force polynomial odd Selmer growth in the stated localization theorem by taking $\epsilon<\delta$. An unspecified polynomial exponent $C$ only forces this conclusion when $C<2+\delta$. Neither uniform bound is derived here. The 468 triples give evidence of both allocations, including the entirely odd $1125$ at $N=2534$. [Odd adjoint-Selmer comparison and its local hypotheses](astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md#L200-L239)

### The exponent in the unconditional height argument

For the optimal semistable quotient, $c_f=1$ by the squarefree Manin-constant theorem. The additive Euler correction is empty. At a good prime $\Delta_O$ is a unit, and at a multiplicative prime $c_4(O)$ is a unit in a minimal frame. Thus $J=\gcd(|\Delta_O|,|c_4(O)|^3)=1$. The $E^{12}$ identity reads
\[
 H_{12}=-6\log A(O),\qquad
 m_f=\frac{N L(1,\operatorname{Sym}^2f)}{2\pi A(O)} .
\]
The archived height includes a separate inequality after taking an infimum or a greatest lower bound. [Height 196–230](../../statements_only/statements_only/HeightConjecture.lean#L196-L230) · [Height 279–307](../../statements_only/statements_only/HeightConjecture.lean#L279-L307) · [Bridge and normalization](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L259-L275) · [Česnavičius, Theorem 1.2](https://arxiv.org/abs/1703.02951)

For $x=\min(a,b)/c$ the period formula is $A(F)=16K(x)K(1-x)/c$, with **parameter** $x$. The integral $K(x)=\int_0^{\pi/2}(1-x\sin^2 t)^{-1/2}\,dt$ gives $A(F)\ge4\pi^2/c$. A shortest rational isogeny to $O$ has degree at most 8 in this full-2-torsion family and $A(O)/A(F)=t^2/\deg\psi\in[1/8,8]$ for the integral differential pullback $t$. Consequently $m_f\ll_\epsilon N^{1+\epsilon}c$. More precisely $A(O)\asymp (1+\log(c/\min(a,b)))/c$, and the polylogarithmic upper and reciprocal lower bounds for the symmetric square at one give
\[
 \log m_f=\log c+\log N-\log(1+\log(c/\min(a,b)))+O(\log\log(3N)).
\]
In particular no extra power of $c$ is introduced by the exponential of $H_{12}/6$. [Period shape, isogeny bound and analytic estimates](astra_w19_z5_high_quality_abc_congruence_anatomy.md#L230-L250) · [Hoffstein–Lockhart and appendix](https://doi.org/10.2307/2118543)

Stewart–Yu gives $\log c\ll R^{1/3}(\log(3R))^3$ with $R=\operatorname{rad}(abc)=N$. Hence
\[
 \boxed{\log m_f\ll N^{1/3}(\log(3N))^3,\qquad
 v_2(r_n)\le v_2(m_f)\le\log_2 m_f\ll N^{1/3}(\log(3N))^3.}
\]
The pure-power formulation gives every $\theta>1/3$ unconditionally, with infimum of supplied exponents $1/3$. The displayed estimate keeps the logarithmic loss at the endpoint. It bounds the *logarithm* of the modular degree. The scale of the right side divided by the target $(2+\epsilon)\log N$ grows as $N^{1/3}(\log N)^2$. This compares upper bounds and says nothing about growth of individual degrees at that rate. [Stewart–Yu, Theorem 1](https://doi.org/10.1215/S0012-7094-01-10815-6)

Pastén's Theorem 1.4 gives two further bounds for $\log c$. Put $U=\exp(C\sqrt{\log R\log\log R})$ for large $R$. They are $U/\eta$ if $a\le c^{1-\eta}$, and $qU$ for $q=\min(P(a),P(b),P(c))$ with $P(1)=1$. Add $O_\epsilon(\log N)$ to apply them to $\log m_f$ and take the minimum with Stewart–Yu. In general $\eta$ need not be bounded below, and pairwise coprimality only supplies the generic estimate $q^3\le R$ when all three entries exceed one. The factor $U$ eventually exceeds every fixed power of $\log R$. Baker-type bounds for a fixed support depend on its primes, and the support varies with $N$. For the ladder $a=1$ the estimate for $\log m_f$ is $N^{o(1)}$, still larger as an upper bound than $O(\log N)$. This establishes the best **uniform exponent furnished by the specified estimates**. An optimality theorem about all conceivable unconditional methods would require additional evidence. [Pastén, Theorem 1.4 and its comparison with Stewart–Yu](https://arxiv.org/pdf/2312.03566#page=2)

## III. Surface stabilization and the role of uniform discreteness

Use the unrounded fixed-field logarithmic threshold, with $v_K(\pi_K)=1$, and the invariant volume in each abelian example. $d_0$ is the least index from which every power has zero defect. The archive's scalar orders in a fixed ground field are integers, while ratios of a rational log determinant to the form are valued in the product function field. Rounding the latter threshold before testing equality can change the answer. [Logarithmic lattice and field infimum, Lang–Silverman 39–91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L39-L91) · [Smooth multipliers and the stable height](../../statements_only/statements_only/HeightConjecture.lean#L235-L305)

### Exact product and a simple wild control

Let $B$ have good reduction and $\eta$ generate its integral determinant. Then for the smooth projective $X$ and regular volume under consideration,
\[
 \alpha_K(X\times B,\omega\wedge\eta)=\alpha_K(X,\omega).
\]
The good integral chart supplies a zero-cost logarithmic cover. Wedging with any successful old cover gives the upper bound, allowing arbitrary positive slack when required. For the reverse bound extend each old valuation by the generic point of the good special fibre. Take unit Gauss coordinates from a separating transcendence basis of that fibre; the remaining extension at its generic point is residue-separable and étale locally. For a Gauss polynomial its projected logarithmic derivative in old directions is the sum of the coefficient logarithms weighted by its monomials divided by the polynomial. All these weights are integral. Quotients follow by subtraction. Under the étale extension the same bound follows by implicit differentiation with invertible Jacobian, or by using an étale integral basis over the henselized Gauss valuation ring. In the new directions the logarithmic coefficients are integral in the smooth determinant frame. Expanding any full determinant along those directions forces its old block to obey the original lower bound. For the explicit product it suffices to extend the sharp old divisors in the pinned elliptic calculation. Iteration handles $B^d$. [Neutral-component propagation](astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md#L187-L196) · [Good-factor specialization](astra_w19_weil_chatelet_torsors_and_open_endpoints.md#L18-L24)

Take $E_1:y^2=x^3-x$ and $B:y^2+y=x^3$ over $\mathbb Q_2$; the second discriminant is $-27$. For $A=E_1\times B$ this gives the actual surface profile

| $d$ | 1 | 2 | 3 | 4 | 5 | $d\ge6$ |
|---|---:|---:|---:|---:|---:|---:|
| $\alpha_K(A^d)$ | $7/8$ | $5/4$ | $27/16$ | $17/8$ | $41/16$ | $d/2$ |
| $\delta_d$ | $3/8$ | $1/4$ | $3/16$ | $1/8$ | $1/16$ | $0$ |

For $3\le d\le6$ the sharp elliptic divisor gives $2(5/8)+(d-2)7/16$ and the secant cover attains it. The good factor is neutral even at the fifth-copy divisor. Thus $d_0(A)=6$. In contrast the square $E_1^2$ tests the subsequence of even powers, giving onset three. Formal factorwise additivity for two wild factors would give incorrect thresholds. [Initial elliptic values](../wave-17/astra_w17_dimd_subadditivity_and_rlog_model.md#L7-L20) · [Sharp endpoint](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L87-L99)

A genuinely absolutely simple example is $J_3=\operatorname{Jac}(y^2=(1+x^2)(x^3+81x+243))$. Over $\mathbb Q_3$ the pinned inner and outer charts give $s=1$ and $\alpha_d=\max(d,7/6+(d-1)17/18)$. The first values are $7/6,19/9,55/18,4$, so $d_0=4$. Wild cubic ramification is present in the inner chart. Here is a certificate for simplicity, independent of the stabilization argument. At 11 the quintic has nonzero discriminant and the point counts over $\mathbb F_{11},\mathbb F_{121}$ are $13,145$, including infinity. The Frobenius polynomial $P=X^4+X^3+12X^2+11X+121$ is irreducible over $\mathbb Q$. For ratios of its roots the resultant of $P(X)$ and $P(TX)$ is
\[
 11^4(T-1)^4
 (121T^4+253T^3+364T^2+253T+121)
 (11T^4+10T^3-T^2+10T+11)^2 .
\]
The two primitive quartics are irreducible and nonmonic, hence have no root of unity. Every positive power of Frobenius therefore still has four distinct conjugates, and its rational characteristic polynomial is irreducible. Any geometric elliptic subvariety of the reduction would descend to a finite field extension and give a proper rational factor there. An abelian subvariety in characteristic zero would specialize, after finite extension at this good place, to a nontrivial factor up to isogeny (equivalently use specialization of rational endomorphisms). Absolute simplicity persists over algebraically closed extensions of characteristic zero. [Ternary chart upper and lower determinants](../wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md#L54-L64)

### An attained bound of 229 for all abelian surfaces

We use the pinned cyclic descent bound in its per-element form. Work after unramified and tame base extension, which preserve the threshold in the original units. At a valuation of the product write $H$ for the wild decomposition subgroup. In potential good reduction, let $b_\sigma$ be the separation depth on a factor, capped by the relative displacement of the constant uniformizer. If that factor can save at least $b_\sigma/F_\sigma$ on the differential determinant for each $\sigma\ne1$, the cyclic-layer comparison loses at most $\sum_{\sigma\ne1} b_\sigma$ once, evaluated on the factor minimizing $\max_\sigma b_\sigma/F_\sigma$. With a common coefficient-root extension of degree $P$, elimination discards at most $P-1$ factors. Thus $d\ge P-1+\sum_{\sigma\ne1}F_\sigma$ suffices in all ranks. The matching generic divisor gives equality. We retain this baseline proof, changing only the available one-factor savings and the count. [Relative Frobenius and cyclic descent](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L24-L78)

Take potential good reduction at 2 and write $A_0$ for the good geometric special surface. Define the two normal subgroups
\[
 H_j=\{\sigma\in H:\ \sigma|_{A_0[F^j]}=1\},\qquad j=1,2 .
\]
These are kernels of actions on finite group **schemes**. Equivalently $1-\sigma$ factors through relative $F^j$ on $A_0$, by the quotient property of finite flat isogenies. The unrefined saving factors are at most $1+2\,{\bf1}_{H_1}(\sigma)+4\,{\bf1}_{H_2}(\sigma)$ for nonidentity $\sigma$, with $P=4$. On the moving quotient of dimension $h>0$, factoring twice implies $\deg(1-\sigma)\ge4^h$. But $\deg(1-\sigma)$ there is the product of $|1-\zeta|$ over its $2h$ Tate eigenvalues, at most $4^h$, with equality only if all moving eigenvalues are $-1$. The passage of Frobenius kernels to the moving quotient is surjective fppf locally because the connected reduced fixed subgroup is smooth. Thus every nonidentity member of $H_2$ has order two. Commuting symplectic involutions over an odd auxiliary field have an orthogonal decomposition into nondegenerate simultaneous eigenspaces, each of even dimension. Faithfulness on four dimensions forces elementary abelian rank at most two, so $|H_2|\le4$. In the rank-two case the two plane characters are independent, hence the group contains the scalar $-I$.

An order-eight element has characteristic polynomial $\Phi_8$ on the four-dimensional Tate module. Indeed the finite action is faithful, and the characteristic polynomial of an endomorphism of an abelian variety has integer coefficients. Thus $1-\sigma$ is an isogeny of degree $\Phi_8(1)=2$, too small to kill $A_0[F]$ of length four. Hence $H_1$ contains no element of order eight.

Two improved savings use **both** directions of the surface. Use the depth-$b=b_\sigma>0$ characteristic-two comparison ring of the pinned argument. There the difference homomorphism $h=1-a$ sends the valued point to the specified translation. Two target parameters centered at that translation give two functions of value at least the cut. If, after a relative Frobenius step, the residual homomorphism has invertible differential on the special fibre, both pulled-back differentials form a frame. After the coefficient-root transfer at exponent $q$, their determinant is still a unit and **each** numerator has value at least the cut divided by $q$. Taking both logarithms adds the two savings. The argument uses a determinant with a unit minor; it does not assume a splitting of the deformed surface.

1. For $\sigma\in H_1$ with $\sigma^2=-I$, the characteristic polynomial is $(X^2+1)^2$, so $\deg(1-\sigma)=4$. Its special factor after one relative Frobenius is an isomorphism. If an entry of $dh$ has value $<b/2$, one row saves $>b/2$. Otherwise $h$ factors through Frobenius modulo the cut $b/2$. Both transferred parameters then save $b/4$, giving $F_\sigma\le2$.
2. Suppose the central $-I$ belongs to $H_2$. Its good special action is geometric negation by faithfulness of the Tate realization. Over the truncated comparison ring its linear action is still negation. Indeed two lifts of a group homomorphism across a square-zero thickening differ, at most, by a morphism to the vector group of the target tangent space with the ideal as coefficients. Properness makes it constant and the identity section kills the constant. Iterate through the nilpotent ideal in the truncated constant DVR. Hence $h=[2]=V F$ throughout the characteristic-two cut. The first Frobenius costs no depth. At the special fibre the remaining factor after $F^2$ is an isomorphism, by degree 16. If an entry of $dV$ has value $<b/2$, a single transferred row saves $>b/4$. Otherwise factor again at cut $b/2$ and save $b/8$ on each of two rows. This gives $F_{-I}\le4$. Arranging the comparison at a translated point changes neither derivative calculation. The common root extension still has degree four.

For the group count use a sufficiently large auxiliary prime $\ell\equiv3\bmod 8$. The pinned Sylow embedding realizes a containing group $W=(Q_8\times Q_8)\rtimes C_2$ in $\operatorname{Sp}_4(\mathbb F_\ell)$, the last involution swapping planes. Finite prime-to-$\ell$ reduction is faithful. If the image of $\sigma^2$ is scalar $-I$ in odd characteristic, its unique order-two lift is also $-I$, by the $\pm1$ eigenspace dimensions. This argument needs no common integral rank-four representation at residue characteristic 2. The orders in $W$ are $1,2,4,8$ with counts $1,11,68,48$. If $|H|=128$ and $|H_1|=64$, then $H_1=Q_8\times Q_8$. To see this, an index-two character restricts to the same sign character $\lambda$ on each base factor, and its value on a swap coset element is $\epsilon\lambda(ab)$. Such an element has order eight exactly when $ab$ has order four. A nontrivial $\lambda$ takes both signs on elements of order four. The only index-two kernel excluding them all outside the base is the base itself. Of its 64 members, precisely $6^2=36$ square to the scalar $-I$.

| Dyadic potentially good case | Sufficient $d$ |
|---|---:|
| $|H|\le64$ | $3+63+2(63)+4(3)=204$ |
| $|H|=128,\ |H_1|\le32$ | $3+127+2(31)+4(3)=204$ |
| $|H|=128,\ |H_1|=64,\ |H_2|\le2$ | $3+127+2(63)+4-36=224$ |
| $|H|=128,\ |H_1|=64,\ |H_2|=4$ | $3+127+2(63)+4(3)-36-3=229$ |

The subtractions pay one per full-rank order-four case and three for the improved central sign. In mixed or toric dyadic rank, the existing bound is $4\cdot16-1+7\cdot15=168$. At 3, 5 and larger primes the existing bounds are 58, 8 and 1, respectively. This proves the claimed 229 for every polarization, every finite $K/\mathbb Q_p$ and every $d\ge229$. It is a sufficient threshold. The new argument does not identify a surface with equality. [Mixed ranks, Sylow group and other primes](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L73-L78)

### A large-inertia simple surface over the actual ground field

Consider $J=\operatorname{Jac}(y^2=1+3x^4+x^5)$ over $\mathbb Q_2$. The discriminant of the quintic is $65333$. Its squarefree factor degrees at 7 and 71 are respectively $(5)$ and $(1,1,1,2)$. The arithmetic Galois group contains a 5-cycle and a transposition, hence is $S_5$: the conjugates of the transposition under that cycle give the edges of a connected graph on five vertices. Zarhin's hyperelliptic endomorphism theorem gives $\operatorname{End}_{\overline{\mathbb Q}}J=\mathbb Z$, also after algebraically closed base extension. Chrétien–Matignon, Theorem 3.1, applies with $p=2,\ q=4,\ c=3$, since $v(c)=0<2/5$ and $v(c^2-c)=1$. Over the strict unramified base with a tame fifth root of $-2$, the minimal good field has extraspecial wild group of order $p q^2=32$, with smooth special fibre $Y^2+Y=X^5$. The equation already descends to $\mathbb Q_2$. Tame extension preserves wild inertia, and special curve automorphisms act faithfully on the Jacobian by Torelli. This gives an actual wild order 32 on an absolutely simple surface. [Chrétien–Matignon, Theorems 1.1 and 3.1](https://arxiv.org/pdf/1110.1960) · [Zarhin, Hyperelliptic Jacobians without complex multiplication](https://doi.org/10.4310/MRL.2000.v7.n1.a11)

For this smooth special curve, the projective canonical coordinate is $X$. The only possible nonidentity wild element acting trivially on the differential space is the hyperelliptic involution. Equivalently the 16 translations $X\mapsto X+t$ have $t^{16}+t=0$ with simple roots, and a nonzero $t$ changes $X\,dX$. The involution acts by negation on $J$. The Cartier operator sends $X\,dX$ to $dX$, so the special Verschiebung has a unit differential entry. As in the central-sign proof, $[2]=VF$ on the **entire** characteristic-two cut. A transferred row now saves at least $b/2$ in one step, giving $F_\iota\le2$ with common extension degree 2. All 30 remaining nonidentity elements have $F=1$. Thus every $d\ge1+30+2=33$ attains the slope already over the ground field. The standard determinant also has an exact slope. For this monic quintic the binary sextic with its simple root at infinity has discriminant equal to the quintic discriminant. Thus $J_{10}=2^{-12}4^{10}\operatorname{disc}(f)=2^8\cdot65333$, and smooth potential reduction gives $s=v_2(J_{10})/10=4/5$. In particular $\alpha_d=4d/5$ for all $d\ge33$. The true last positive defect of this particular surface is unknown. [Smooth Igusa slope](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L85-L92) [Smooth-curve descent and the Cartier calculation](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L128-L134)

For comparison, the coarser dyadic bound $3+(h-1)+2(h-1)+12$ at wild order $h$ is $60,108,204$ for $h=16,32,64$. Total inertia orders 24 and 48 have respective dyadic wild parts 8 and 16, with bounds 36 and 60 in potential good reduction. A wild subgroup in residue characteristic 3 has order a power of 3; for surfaces it has order at most nine. These are group-theoretic screens, distinct from the two explicit simple Jacobians. Group order alone never supplies the positive-defect divisor needed to certify $d_0>6$.

### Finite versus asymptotic

Suppose that from some index $\alpha_d\in M^{-1}\mathbb Z$ with one fixed positive integer $M$, and that $\delta_d=\alpha_d-ds$ converges to a finite $c_\infty$. Then $\alpha_{d+1}-\alpha_d=s+o(1)$ belongs to that **same discrete lattice**. A convergent sequence in it is eventually constant. Its eventual value is $s$, so $\delta_{d+1}=\delta_d$ for all sufficiently large $d$ and $\delta_d=c_\infty$ there. This also proves $Ms\in\mathbb Z$ without assuming rationality of $s$ in advance. If the defect itself lies in a fixed lattice, a bounded eventually nonincreasing sequence in it has only finitely many strict drops. The pinned pooled inequality gives the requisite eventual monotonicity when a finite extension of degree $q$ supplies an all-rank stable cover and matching lower divisors, from $d\ge\max(1,q-1)$. [Pooled descent hypotheses](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L134-L151)

Individual rationality does not imply the common-denominator premise. For rational $s$, the abstract thresholds $\alpha_d=ds+1/d$ are subadditive, have $\delta_{d+1}\le\delta_d$, and have $c_\infty=0$ with strictly positive defects forever. Adding a nonnegative rational constant to every defect gives the same test at a positive limit. This is an exact countermodel to the **numerical implication**, not a geometric construction. Integer rounding of ground scalars does not bound the denominators of unrounded product thresholds. The elliptic fivefold gives $\lceil41/16\rceil=\lceil5/2\rceil$ with defect $1/16$. The ternary torsor $x^3+3y^3+9z^3=0$ satisfies $\alpha_d=7d/4+5/36$ for every $d\ge5$, an actual attained positive floor. A genus-two differential $(x+3)\,dx/(2y)$ on the ternary curve above already has $s=0$ and $\alpha_d=1/6$ for every $d\ge1$, by appending generic points of its neutral component. The diagonal Fermat K3 bounds $1/4\le c_\infty\le3/8$ do not exhibit infinite strict descent. A uniform-in-$d$ discreteness or finite-chart theorem for all smooth projective varieties, or an actual geometric nonattainment example, remains missing. [Torsor tail](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L190-L199) · [Constant curve profile](../wave-17/astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md#L175-L203) · [Diagonal quartic](astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md#L146-L186)

## IV. Primitives, generating rules and independence

The audit covers all 41 members and all 7,424 source lines. It records each named definition, abbreviation, structure, inductive and theorem with its lexical namespace and source lines, structure field spellings, all import names, and all recurring source identifiers. Strings and nested comments are excluded. Each member imports only Mathlib modules. There are 1,162 named declarations in this census, 189 terminal declaration names declared in multiple files, **zero** exact fully qualified declaration names shared across files, and 184 groups of equal whitespace-normalized declaration texts occurring in different files. The latter comparison includes the local declaration name and text, with the surrounding namespace and local context recorded separately. Two identical texts in distinct ambient variable contexts are a comparison prompt, not a type equality proof. The lexical indexes include 732 recurrent identifier components and 873 recurrent token spellings, including bound variables and library identifiers. Appendix II locates all 189 recurring declared names. The verifier's `--census` emits the complete source concordance, including all occurrence lines, the 184 text groups and a second grouping that masks the declared name to catch renamed copies. It also lists all 289 explicit field names, 18 constructors and 29 anonymous instances. This measures literal sharing without inferring semantic equivalence from spelling.

| Interface | What the archive actually shares |
|---|---|
| Top forms, log lattices and norms | Both abelian-height members declare `TopFormModel` and `archSqNorm` with the same fibre-summed squared complex density. `InLogLattice` occurs only in Lang–Silverman, at 53 and 72. Height uses ordinary regular differentials on smooth test rings, eventual smooth multipliers and the GLB/global upper bound `StableHeightWith`. The common density cannot supply that global inequality. [Lang–Silverman 17–58](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L58) · [Height 17–41](../../statements_only/statements_only/HeightConjecture.lean#L17-L41) · [Height 149–158](../../statements_only/statements_only/HeightConjecture.lean#L149-L158) · [Height 279–305](../../statements_only/statements_only/HeightConjecture.lean#L279-L305) |
| Duality, nodes and metric forms | `IsDualising` occurs in BMY at 108,137 and Sharp Mordell at 465,497. `nodeSum` occurs only at BMY 250,283, where the local node data enter a global budget. A shared local complete-intersection presentation supplies no global discriminant upper bound. [BMY 108–137](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L108-L137) · [BMY 245–286](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L245-L286) · [Sharp Mordell 465–497](../../statements_only/statements_only/SharpMordellConjecture.lean#L465-L497) |
| Uniformity and small models | Uniform Bombieri–Lang has separate hypersurface, exceptional-set and point-count conjuncts. `SmallModel` is declared and used in Effective Shafarevich. Its plane degree is $8g-8$ and its coefficient bound depends on the field, genus and conductor. Vojta specifies both degree regimes. An implication must construct the model and pay the pertinent budget. [Uniform Bombieri–Lang 86–100](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100) · [Effective Shafarevich 93–100](../../statements_only/statements_only/EffectiveShafarevich.lean#L93-L100) · [Vojta 375–386](../../statements_only/statements_only/VojtaConjecture.lean#L375-L386) |
| Period domains, optimality and equations | The two Shimura files have analogous Lie lattices, period points, arithmetic group actions, defect, special loci and optimal subvarieties. `OptimalHeights` occurs only in Heights, at 304,312,323. It includes quantified input and field/height data. The mixed model has a congruence index, equations and coefficient heights. [Incidence 297–311](../../statements_only/statements_only/ZilberPinkConjecture.lean#L297-L311) · [Heights 304–325](../../statements_only/statements_only/ZilberPinkHeights.lean#L304-L325) · [Mixed equations 383–393](../../statements_only/statements_only/ZilberPinkHeights.lean#L383-L393) |
| Class fields and analytic factors | The two versions of `UnramifiedOutsideWith` are both in ClassGroupsAndFields. The first assumes $d\le g$ and has a one-argument constant. The second ranges over independent $d,g$ and has a two-argument constant. ERH and Dedekind use `dedekindZeta`. Artin builds its local determinant from inertia invariants and Frobenius and uses `HasProd`. The connection to either zeta file uses an analytic theorem or representation identity. [Class fields 53–62](../../statements_only/statements_only/ClassGroupsAndFields.lean#L53-L62) · [Class fields 104–138](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L138) · [Artin 27–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) |
| Explicit constants and additive incidence | `tower` has identical two-clause base-2 recursion in eight files. Sixteen files use `ack`, with different rows, inputs and quantifiers. `SumProductWith` occurs only in Erdős–Szemerédi at 43,52. Its nonzero conditions on $A,C$, three independent sets, strict alternative, and separate many-fold statement are substantive. [Erdős–Szemerédi 29–61](../../statements_only/statements_only/ErdosSzemeredi.lean#L29-L61) · [ABC tower 28–40](../../statements_only/statements_only/AbcInequalityRationals.lean#L28-L40) |
| Galois images and CM torsion | The Galois action, field degrees, periods and height models supply domains on which to ask the questions. Serre demands full or special-linear residual image with explicit uniformity. Torsion counts points fixed over the CM compositum and rational torsion with a uniform cap. Counting points on a fixed finite extension alone pays neither requirement. [Serre 87–109](../../statements_only/statements_only/SerreUniformityQuestion.lean#L87-L109) · [Torsion 68–85](../../statements_only/statements_only/TorsionConjecture.lean#L68-L85) |

**Exact minimum inside the documented register.** A gate is an implication from a whole set of archive premises to a whole conclusion. Free mode permits computable constants with the registered dependencies, retaining variable exponents and quantifier order. Printed mode requires the literal budgets. The new free gates are Vojta to EffectiveFaltingsCosets and Vojta to EffectiveFaltings. Vojta supplies the off-coset height inequality and admissible exceptional sets; quotienting by the connected stabilizer and lifting representatives on bounded multisections is necessary to obtain bounded coset representatives. Printed jumps 4, 5 and 6 retain quantitative obligations. The archive places these bounds alongside cutout and Ackermann clauses. [Frontier 14, cosets and quotient descent](astra_w19_frontier14_cluster1_satellites_and_uf.md#L59-L96) · [Cosets 413–429](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L413-L429)

| Cluster | Free seeds | Printed additions for the displayed basis |
|---|---|---|
| 1 · Geometric heights | BogomolovMiyaokaYau, BombieriLangHeights, EffectiveMordellSharp, HeightConjecture, LangSilvermanConjecture, ShafarevichVarieties, SharpMordellConjecture, UniformBombieriLang, VojtaConjecture | BombieriLangConjecture, EffectiveFaltingsCosets, EffectiveMordell, EffectiveShafarevich, UniformMordellCountSharp |
| 2 · Approximation and values | AbcInequalityRelative, EffectiveSubspace, FourTermEquation, PolynomialValues | AbcInequalityRationals, EffectiveRoth |
| 3 · Analytic functions | ArtinHolomorphy, ExtendedRiemannHypothesis | none |
| 4 · Class fields | ClassGroupsAndFields | none |
| 5 · Shimura incidence | ZilberPinkConjecture, ZilberPinkHeights | none |
| 6 · Galois and torsion | SerreUniformityQuestion, TorsionConjecture | none |
| 7 · Additive expansion | ErdosSzemeredi | none |

Forward closure under the 48 free or 17 printed whole-file gates reaches all 41 members from these 21 or 28 seeds. Conversely, closing the complement of each required block misses that whole block. The blocks are disjoint. All free blocks are singletons. The one interchangeable printed block is {EffectiveMordell, MordellPlaneCurves}; all other printed blocks are singletons. Thus any generating set needs at least one seed per block. The verifier reconstructs both closures and every deletion certificate from the exact rule lists and matches their hashes to the authorized supplement. Removing just the new coset gate fails the gate-hash check. Gate minimality is relative to these implications. [Updated register and file-by-file projection](astra_w19_frontier14_cluster1_satellites_and_uf.md#L174-L223)

**Why there is no absolute number here.** Let $\Gamma$ be the 41 propositions in a chosen metatheory. If arbitrary new principles are admissible, $\bigwedge\Gamma$ is one sentence generating all of them; that operation supplies no proof of a single conjunct. Under a rule restricting initial principles to existing file vertices and deductions to the documented gates, the answer instead has the certified values 21 and 28. Even in a fixed formal theory with unrestricted proofs, a claim of independence requires nonderivability or suitable models. Distinct words, clusters, failure of proposed proofs and deletion in a finite register cannot establish it. No particular new independent geometric or automorphic principle is forced by the data.

**Falsifiable inter-cluster tests.** These are missing outputs for a proposed principle. A theorem delivering one with its hypotheses and constants would change the corresponding entry.

- **1 → 2.** Vojta supplies sector-type controls; `FewIfBelow` asks for all bounded-below binary polynomials and *distinct* integer-lattice values, with $O_f(N/\sqrt{\log N})$. Counting points in one coercive family leaves the unrestricted sublevel problem. For subspace approximation, the input must also deliver the local linear forms, exceptional hyperplanes and their degrees. [PolynomialValues 13–22](../../statements_only/statements_only/PolynomialValues.lean#L13-L22) · [Effective Subspace](../../statements_only/statements_only/EffectiveSubspace.lean#L13-L73)
- **1 → 6 and 7.** A common height bound would have to give a uniform CM-compositum torsion bound over all the stated varieties and degrees and rule out the required residual-image exceptions. For expansion, uniform genus-three point counts imply the asymmetric loss $N^{10/11}$ and balanced exponent $12/11$. Already $n=1$ in the printed three-set inequality demands exponent $3/2$ in the balanced case, with strictness and threshold, and unbounded $n$ tends to two. [Weak incidence bridge](astra_w19_blind_four_chasm_benchmark.md#L222-L251) · [Required three-set and many-fold budgets](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L54)
- **3 → 4.** Artin factorization supplies both Dedekind clauses, and ERH controls zero location. For the refined class-field requirement, give a count $\ll_{d,g} m^{1/(g+1)}$ for fields of each degree $d$ ramified on a prescribed support, with the printed constant where required. The quadratic 3-torsion exponent $1/3+\epsilon$ available on the indicated route exceeds $1/6$ at $g=5$. The trace-cubic encoding and the Weil restriction give fixed exponents. Passing to every $g$ needs a further estimate. [Class-field comparison](astra_w19_frontier14_cluster1_satellites_and_uf.md#L145-L172) · [Analytic implication](../wave-18/astra_w18_analytic_6file_and_nongeom_pillar_collapse.md#L11-L35)
- **1,3,4 → 5, and geometry → 3.** Produce a uniform arithmetic descent/height bound for optimal loci for *every* allowed pure input model, plus mixed structure, equations and the pure and mixed printed rows. A single selected period chart omits the any-model quantifier. Conversely, a geometric analytic proposal must give a signed order bound on the individual triplet or spin factor tested in Part I, or the required universal zero location. Positive spectra on already-certified inductions fail that concrete test at the listed order vectors. [Any-model and mixed endpoints](../../statements_only/statements_only/ZilberPinkHeights.lean#L304-L325) · [Shimura clauses](../../statements_only/statements_only/ZilberPinkConjecture.lean#L297-L311)

**Scope of the anti-forgetting register.** All ten rows of the pinned §3 constrain this synthesis. (1) The arbitrary rank-one carrier with scalar $1/\operatorname{rad}(abc)$ puts the desired estimate into the archimedean premise. (2) Lemma R rules out the specified rational/algebraic Wronskian. (3) The cubic norm can recover $|abc|$, so unrestricted conductor blindness fails; the bounded-oscillation truncation result has a narrower scope. (4) The five tested unenriched geometries fail their matching tests. (5) Quaternion inertia alone does not cause a $1/8$ excess. (6) Local numerical Frey invariants fail to predict $v_2(m_f)$; the graded algebra is a different input. (7) The finite-order vertical-growth example obstructs the stated Wall 3A route, with the ledger's qualification on its growth-order check. (8) In unrestricted characteristic $p$ the pure ring recovers a derivation up to scale, so the characteristic-blind H2 requirement matters. (9) The pinned type and isogeny examples refute confinement of wild excess to the named cell or filtered inertia. (10) Mixed wild factors can improve the determinant cost, which is why the good factor in the product proof was essential. The fixed-lattice $E^{12}$ identity additionally gives no uniform conductor bound by itself, and the certified single-moment H3 class has lower bound $10.70>2/\sqrt5$. No arrow above uses any of these excluded steps. [Strength ledger §3](../../STRENGTH_LEDGER.md#L39-L55) · [Fixed-height and single-moment scope](../../STRENGTH_LEDGER.md#L25-L37)

## Universal dual list

**List A · Open mathematical obligations**

1. Realize or exclude an actual coincident pole and zeta zero for the indicated nonmonomial factors. Prove any genuinely new mixed or diagonal order inequality with an independent arithmetic source.
2. Bound the same-sign dyadic projector length by $O(\log N)$, or sharply by $(2+\epsilon)\log_2N+O_\epsilon(1)$. Allocation to odd torsion adjoint Selmer groups and the all-triples Axiom D bound remain open.
3. Find the last positive defect of the order-32 simple Jacobian, determine the maximum in $[6,229]$, and prove common discreteness for general varieties or exhibit an actual nonattaining variety. The finite-versus-asymptotic question remains open beyond the stated hypotheses.
4. Supply the missing exponents, quantifiers and costs in the inter-cluster tests. A stronger proof register or a principled independence theorem would require new mathematical input.

**List B · Proved load-bearing claims**

1. The principal-face determinant formula is necessary and sufficient for every integral order vector. With $m\ge1$ the two compensation formulas are sharp for every pole depth, even with all projected induction inequalities.
2. Appendix I gives exact self-square loci for all multiplicities on three groups. Every test drawn from the protecting cone follows by duality; an isotypic reducible square can be an unproved pole killer.
3. The residual-degree Sturm bound controls the same-sign length. The $E^{12}$ bridge and Stewart–Yu bound $\log m_f$ uniformly by $N^{1/3}(\log(3N))^3$ up to an absolute factor, with the stated stronger Pastén subfamilies.
4. A good factor preserves the elliptic threshold. The explicit product attains $d_0=6$. The Frobenius polynomial certifies absolute simplicity of the ternary $d_0=4$ Jacobian. The explicit dyadic quintic gives wild order 32 and an attained tail by 33.
5. The two Frobenius-kernel subgroups, the full-rank order-four savings, and the scalar-sign saving give $d_0\le229$ for arbitrary abelian surfaces. Convergent defects with common-denominator thresholds attain their limit in finite dimension.
6. Every archive file is indexed. The disjoint lower blocks and forward closures prove both registered minima. Ambiguity of an unrestricted principle count follows by conjunction and restriction of the rule language.

## Gate C strength ledger

| Anchor | Proved arrow or obstruction | Universal endpoint |
|---|---|---|
| **ABC** | Stewart–Yu on $R=N$ implies the conductor-only Frey logarithmic estimate. A fixed-power violation forces the registered dyadic times odd growth. | The printed rational tower and all-$\epsilon$ qualitative ABC remain open. |
| **Axiom D** | The period identity transfers an upper bound on $\log c$ to $\log m_f$ with coefficient one on $\log c$. Small residual support and sign gluing have quantitative ceilings. | The full $m_f\ll_\epsilon N^{2+\epsilon}$, including the dyadic ladder, remains open. |
| **ERH** | Under monomial Weil positivity the prior off-line exclusion still applies. The examples classify possible signed atoms on the critical line. | No zero-location theorem for actual number fields is obtained. |
| **Artin** | At every prescribed base-zero multiplicity the enhanced positivity test admits poles. At $m=0$ unrestricted squares force nonnegative orders, while already-protected squares add no inequalities. | Genuine holomorphy of the even icosahedral pair and universal irreducible entirety remain open. |
| **Dedekind** | Artin implies the two Dedekind clauses through the registered factorizations. Projecting a trivial induction introduces a zeta quotient. | Using $M$ globally would require a quotient theorem. The quintic benchmark receives no new holomorphy proof. |
| **GEOM** | $6\le\max d_0(A_2)\le229$, with explicit simple tests. Common discreteness and convergence imply finite attainment. | The universal-variety dichotomy, sharp surface maximum and global height/period-domain comparison remain open. |

**Foundational leverage.** The new savings reduce a universal local surface bound, and the local order classification identifies exactly how much cancellation survives the proposed analytic positivity.

## Appendix I. Exact tables for evaluating every order and self-square

For a class $C$ of size $s_C$, let $t_C=\sum_i c_i\chi_i(C)$. The projected coordinates are $x_r=|G|^{-1}\sum_C s_C\chi_r(C)t_C^2$ for $r>0$. Also $T_{ijr}=|G|^{-1}\sum_Cs_C\chi_i(C)\chi_j(C)\chi_r(C)$. All characters here are real. In the tables, P and Q are the roots $(1+\sqrt5)/2,(1-\sqrt5)/2$ of $t^2-t-1$. An inward normal gives the inequality $a\cdot x\ge0$. Each displayed list is irredundant on the ambient projected character space. Pullback can of course create redundancies on the smaller self-square locus.

### A₅

| Class size | 1 | 20 | 15 | 12 | 12 |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 3a | 3 | 0 | -1 | P | Q |
| 3b | 3 | 0 | -1 | Q | P |
| 4 | 4 | 1 | 0 | -1 | -1 |
| 5 | 5 | -1 | 1 | 0 | 0 |

**B normals**

~~~text
-1 1 0 1
-1 1 1 0
1 -1 0 1
1 -1 1 0
1 1 -2 1
1 1 -1 0
~~~

**M normals**

~~~text
-1 1 0 1
-1 1 1 0
0 1 0 0
1 -1 0 1
1 -1 1 0
1 0 0 0
~~~

### S₅

| Class size | 1 | 10 | 20 | 15 | 30 | 20 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| sgn | 1 | -1 | 1 | 1 | -1 | -1 | 1 |
| 4+ | 4 | 2 | 1 | 0 | 0 | -1 | -1 |
| 4- | 4 | -2 | 1 | 0 | 0 | 1 | -1 |
| 5+ | 5 | 1 | -1 | 1 | -1 | 1 | 0 |
| 5- | 5 | -1 | -1 | 1 | 1 | -1 | 0 |
| 6 | 6 | 0 | 0 | -2 | 0 | 0 | 1 |

**B normals**

~~~text
0 -1 0 0 0 1
0 0 0 0 1 0
0 0 0 1 0 0
0 0 1 0 0 0
0 0 1 1 -1 0
0 1 0 0 0 0
1 -1 -1 0 1 1
1 -1 -1 1 0 1
1 -1 0 1 -1 1
1 0 -1 -1 1 1
1 0 -1 0 0 1
1 0 0 0 0 0
1 1 0 -1 1 0
~~~

**M normals**

~~~text
0 0 0 0 0 1
0 0 0 0 1 0
0 0 0 1 0 0
0 0 1 0 0 0
0 1 0 0 0 0
1 0 -1 0 0 1
1 0 0 0 0 0
1 1 -1 -1 1 1
1 1 0 -1 1 0
~~~

### SL₂(5)

| Class size | 1 | 30 | 20 | 12 | 12 | 20 | 12 | 12 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2a | 2 | 0 | 1 | -Q | Q | -1 | -P | P | -2 |
| 2b | 2 | 0 | 1 | -P | P | -1 | -Q | Q | -2 |
| 3a | 3 | -1 | 0 | P | P | 0 | Q | Q | 3 |
| 3b | 3 | -1 | 0 | Q | Q | 0 | P | P | 3 |
| 4o | 4 | 0 | 1 | -1 | -1 | 1 | -1 | -1 | 4 |
| 4s | 4 | 0 | -1 | -1 | 1 | 1 | -1 | 1 | -4 |
| 5 | 5 | 1 | -1 | 0 | 0 | -1 | 0 | 0 | 5 |
| 6s | 6 | 0 | 0 | 1 | -1 | 0 | 1 | -1 | -6 |

**B normals**

~~~text
-1 -1 0 0 0 0 0 1
-1 0 0 0 0 1 0 0
0 -1 0 0 0 1 0 0
0 0 -1 1 0 0 1 0
0 0 -1 1 1 0 0 0
0 0 0 0 0 -1 0 1
0 0 1 -1 0 0 1 0
0 0 1 -1 1 0 0 0
0 0 1 1 -2 0 1 0
0 0 1 1 -1 0 0 0
0 1 0 0 0 0 0 0
1 0 0 0 0 0 0 0
~~~

**M normals**

~~~text
-1 -1 0 0 0 0 0 1
-1 0 0 0 0 1 0 0
0 -1 0 0 0 1 0 0
0 0 -1 1 0 0 1 0
0 0 -1 1 1 0 0 0
0 0 0 0 0 -1 0 1
0 0 0 1 0 0 0 0
0 0 1 -1 0 0 1 0
0 0 1 -1 1 0 0 0
0 0 1 0 0 0 0 0
0 1 0 0 0 0 0 0
1 0 0 0 0 0 0 0
~~~

The arithmetic engine constructs the groups as permutations or determinant-one matrices over the five-element field. It enumerates subgroups up to conjugacy, their cyclic quotient kernels and every faithful linear character of each cyclic quotient. Frobenius reciprocity gives the induction columns. The engine works in a splitting field modulo 2521, and the independent quadratic-integer table verifies every fusion coefficient in characteristic zero. For induction, the multiplicities are nonnegative integers with dimension-weighted total at most 120, so the modular residues determine them uniquely. For each cone take independent columns as the first inequalities on its dual. Append each remaining inequality, retaining feasible rays and intersecting the cutting hyperplane with each edge having opposite-sign ends. Two current rays span an edge precisely when their common active facets contain no third extreme ray. Induction proves completeness of double description. At the end each inward normal has nonnegative pairings and active-column rank one below the dimension. A separate rational simplex calculation cross-checks all two-constituent membership tests. The full tables classify representations of arbitrary size.

## Appendix II. File and primitive index

IDs below are one-based alphabetical file numbers. An entry such as `04@34,48` identifies a file and exact source lines. Each file link opens at its whole statement. F and P mark the chosen free and printed basis representatives. A dot marks a generated file.

| ID | Archive file | Cluster | F | P | Named declarations |
|---:|---|---:|:---:|:---:|---:|
| 01 | [AbcInequalityFields](../../statements_only/statements_only/AbcInequalityFields.lean#L82) | 2 | · | · | 9 |
| 02 | [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L46) | 2 | · | R | 6 |
| 03 | [AbcInequalityRelative](../../statements_only/statements_only/AbcInequalityRelative.lean#L67) | 2 | R | R | 13 |
| 04 | [ArtinHolomorphy](../../statements_only/statements_only/ArtinHolomorphy.lean#L57) | 3 | R | R | 6 |
| 05 | [BogomolovMiyaokaYau](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L320) | 1 | R | R | 49 |
| 06 | [BombieriLangConjecture](../../statements_only/statements_only/BombieriLangConjecture.lean#L223) | 1 | · | R | 32 |
| 07 | [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean#L424) | 1 | R | R | 67 |
| 08 | [BombieriLangHypersurface](../../statements_only/statements_only/BombieriLangHypersurface.lean#L190) | 1 | · | · | 26 |
| 09 | [ClassGroupsAndFields](../../statements_only/statements_only/ClassGroupsAndFields.lean#L137) | 4 | R | R | 21 |
| 10 | [DedekindConjecture](../../statements_only/statements_only/DedekindConjecture.lean#L22) | 3 | · | · | 4 |
| 11 | [EffectiveFaltings](../../statements_only/statements_only/EffectiveFaltings.lean#L119) | 1 | · | · | 16 |
| 12 | [EffectiveFaltingsCosets](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L428) | 1 | · | R | 63 |
| 13 | [EffectiveMordell](../../statements_only/statements_only/EffectiveMordell.lean#L106) | 1 | · | R | 18 |
| 14 | [EffectiveMordellSharp](../../statements_only/statements_only/EffectiveMordellSharp.lean#L121) | 1 | R | R | 19 |
| 15 | [EffectiveRidout](../../statements_only/statements_only/EffectiveRidout.lean#L50) | 2 | · | · | 8 |
| 16 | [EffectiveRoth](../../statements_only/statements_only/EffectiveRoth.lean#L24) | 2 | · | R | 4 |
| 17 | [EffectiveShafarevich](../../statements_only/statements_only/EffectiveShafarevich.lean#L99) | 1 | · | R | 15 |
| 18 | [EffectiveSubspace](../../statements_only/statements_only/EffectiveSubspace.lean#L72) | 2 | R | R | 12 |
| 19 | [ErdosSzemeredi](../../statements_only/statements_only/ErdosSzemeredi.lean#L60) | 7 | R | R | 9 |
| 20 | [ExtendedRiemannHypothesis](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8) | 3 | R | R | 2 |
| 21 | [FourTermEquation](../../statements_only/statements_only/FourTermEquation.lean#L34) | 2 | R | R | 6 |
| 22 | [FueterPolyaConjecture](../../statements_only/statements_only/FueterPolyaConjecture.lean#L279) | 2 | · | · | 69 |
| 23 | [FueterPolyaExplicit](../../statements_only/statements_only/FueterPolyaExplicit.lean#L16) | 2 | · | · | 3 |
| 24 | [HeightConjecture](../../statements_only/statements_only/HeightConjecture.lean#L303) | 1 | R | R | 42 |
| 25 | [LangSilvermanConjecture](../../statements_only/statements_only/LangSilvermanConjecture.lean#L376) | 1 | R | R | 52 |
| 26 | [MordellPlaneCurves](../../statements_only/statements_only/MordellPlaneCurves.lean#L67) | 1 | · | · | 8 |
| 27 | [PolynomialValues](../../statements_only/statements_only/PolynomialValues.lean#L53) | 2 | R | R | 12 |
| 28 | [SerreUniformityQuestion](../../statements_only/statements_only/SerreUniformityQuestion.lean#L105) | 6 | R | R | 11 |
| 29 | [ShafarevichVarieties](../../statements_only/statements_only/ShafarevichVarieties.lean#L240) | 1 | R | R | 29 |
| 30 | [SharpMordellConjecture](../../statements_only/statements_only/SharpMordellConjecture.lean#L782) | 1 | R | R | 129 |
| 31 | [SkolemPositivity](../../statements_only/statements_only/SkolemPositivity.lean#L201) | 2 | · | · | 39 |
| 32 | [SkolemProblem](../../statements_only/statements_only/SkolemProblem.lean#L172) | 2 | · | · | 28 |
| 33 | [SzpiroConjecture](../../statements_only/statements_only/SzpiroConjecture.lean#L188) | 2 | · | · | 32 |
| 34 | [SzpiroConjectureSharp](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L249) | 2 | · | · | 39 |
| 35 | [TorsionConjecture](../../statements_only/statements_only/TorsionConjecture.lean#L85) | 6 | R | R | 15 |
| 36 | [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean#L99) | 1 | R | R | 13 |
| 37 | [UniformMordellCount](../../statements_only/statements_only/UniformMordellCount.lean#L70) | 1 | · | · | 13 |
| 38 | [UniformMordellCountSharp](../../statements_only/statements_only/UniformMordellCountSharp.lean#L113) | 1 | · | R | 19 |
| 39 | [VojtaConjecture](../../statements_only/statements_only/VojtaConjecture.lean#L384) | 1 | R | R | 54 |
| 40 | [ZilberPinkConjecture](../../statements_only/statements_only/ZilberPinkConjecture.lean#L310) | 5 | R | R | 71 |
| 41 | [ZilberPinkHeights](../../statements_only/statements_only/ZilberPinkHeights.lean#L392) | 5 | R | R | 79 |

### Named interface occurrences, including references

| Exact identifier component | Every matching file and line |
|---|---|
| `InLogLattice` | 25@53,72 |
| `TopFormModel` | 24@17,26,28,37,39,41,47,196,218,221,235,279,282,285,296 · 25@17,26,28,37,60,62,93,249,284,338,368 |
| `archSqNorm` | 24@30,35,199 · 25@30,35,91,252 |
| `IsDualising` | 05@108,137 · 30@465,497 |
| `nodeSum` | 05@250,283 |
| `StableHeightWith` | 24@291,304 |
| `OptimalHeights` | 41@304,312,323 |
| `UnramifiedOutsideWith` | 09@53,81,104,131 |
| `SumProductWith` | 19@43,52 |
| `UniformBombieriLang` | 36@7,104 |
| `SmallModel` | 17@93,100 |
| `tower` | 01@31,33,77 · 02@28,30,40 · 09@14,16,90,129 · 19@29,31,52,54 · 32@12,14,98,164 · 33@11,13,21,23 · 34@11,13,31 · 39@12,14,252,262 |
| `ack` | 06@218 · 07@331,333,335,337,372,374,376,416 · 08@184,187,188 · 11@117 · 12@414,421,422,425 · 17@100 · 21@23,24 · 24@304,305 · 25@353 · 30@72,668,669,670,671,674,677,678,749,750,767,768 · 35@43 · 36@88 · 37@19 · 38@47,108 · 40@269,306 · 41@250,383 |
| `dedekindZeta` | 10@13,20 · 20@11 |
| `HasProd` | 04@51 |
| `IsEulerFactor` | 04@34,48,49 |

### All recurring declaration names

The table uses the terminal name of each explicit top-level declaration. Every declaration site in every matching file is included. The machine concordance additionally includes structure fields, inductive constructors, all 29 anonymous instances, all shared qualified spellings, and every use site for the recurrent identifier components.

| Declaration name | All declaration sites |
|---|---|
| `AbelianVariety` | 11@18 · 12@18 · 24@59 · 25@105 · 35@17 |
| `AckermannBounds` | 12@420 · 30@766 |
| `AdditionLawsExist` | 11@107 · 12@311 |
| `AlgOfSize` | 06@19 · 07@19 · 08@19 · 12@73 · 39@28 |
| `Algebraic` | 11@14 · 12@14 · 35@13 |
| `AlgebraicNumbers` | 13@24 · 14@44 · 26@32 |
| `AllDegrees` | 03@64 · 14@118 |
| `Arithmetic` | 40@47,211 · 41@172 |
| `BigDivisorial` | 06@132 · 08@110 |
| `BinaryPolynomial` | 22@15 · 27@13 |
| `Bounded` | 06@13 · 07@13 · 08@13 · 12@67 · 39@22 |
| `Charts` | 11@38 · 12@38 |
| `Closed` | 12@143 · 36@19 · 40@62,120 · 41@58,97 |
| `Comp` | 40@258,299 · 41@219 |
| `Coordinates` | 11@53 · 12@53 |
| `Count` | 29@54 · 36@94 · 38@107 |
| `CutOutInWeight` | 12@424 · 36@66 · 40@260,295 |
| `Data` | 07@207 · 39@294 |
| `Datum` | 40@173 · 41@134 |
| `DegreeBelow` | 24@196 · 25@249 |
| `DivAt` | 33@39 · 34@47 |
| `Eventually` | 24@201 · 25@254 |
| `Exceptional` | 06@16 · 07@16 · 08@16 · 12@70 · 39@25 |
| `ForAllData` | 25@352 · 41@254 |
| `FracField` | 06@44 · 08@44 |
| `FrameMatrix` | 40@37,202 · 41@37,163 |
| `FromEquations` | 07@418 · 08@186 |
| `General` | 07@333,372 · 29@218 |
| `GeneralType` | 29@78 · 36@46 |
| `Genus` | 13@31 · 14@55 · 26@40 |
| `GoodReduction` | 29@31 · 30@52 |
| `Ground` | 11@16 · 12@16 · 25@300 · 35@15 |
| `HasCoefficientOrders` | 33@117 · 34@158 |
| `HasCuspAtOrigin` | 33@121 · 34@162 |
| `HasGoodReduction` | 17@75 · 30@276 |
| `HasGoodReductionAt` | 24@122 · 25@175 |
| `HasLargeHeight` | 13@35 · 14@64 · 26@45 |
| `HasStarOrders` | 33@128 · 34@169 |
| `HasTrdeg` | 06@85 · 07@48 · 08@74 |
| `HasValue` | 05@75 · 30@418 |
| `HeightAtMost` | 40@279 · 41@333 |
| `HeightLe` | 21@22 · 30@56 |
| `Homogeneous` | 11@67 · 12@107 |
| `IndependentRatios` | 06@91 · 07@54 · 08@80 |
| `Index` | 40@255,286 · 41@216,340 |
| `IntegralAt` | 33@42 · 34@50 |
| `IsAut` | 40@44,207 · 41@44,168 |
| `IsBaseChange` | 05@88 · 30@443 |
| `IsCompositum` | 24@130 · 25@183 |
| `IsDivisorial` | 06@87 · 07@50 · 08@76 |
| `IsDualising` | 05@108 · 30@465 |
| `IsForm` | 07@284 · 40@53,217 · 41@49,178 |
| `IsFrame` | 05@174 · 30@480 · 40@39,204 · 41@39,165 |
| `IsGeneralType` | 06@95 · 07@58 · 08@84 |
| `IsGloballyMinimal` | 33@31 · 34@39 |
| `IsGoodOutside` | 17@80 · 30@281,369 |
| `IsInertiaAt` | 24@116 · 25@169 |
| `IsLawOn` | 11@89 · 12@293 |
| `IsLinearRecurrence` | 31@16 · 32@47 |
| `IsLogGeneralType` | 06@201 · 07@265 |
| `IsLogOn` | 06@196 · 07@260 |
| `IsModel` | 05@146 · 38@28 |
| `IsModelAt` | 33@45 · 34@53 |
| `IsModelOf` | 33@148 · 34@189 |
| `IsNeron` | 24@181 · 25@234 |
| `IsNodal` | 05@111 · 30@468 |
| `IsPoint` | 06@52 · 08@52 |
| `IsRegularOn` | 06@79 · 07@42 · 08@68 |
| `IsSection` | 07@197 · 30@433 · 39@154 |
| `IsSimpleList` | 31@53 · 32@146 |
| `IsSmoothPlace` | 24@157 · 25@210 |
| `IsTateForm` | 33@135 · 34@176 |
| `IsUnitAt` | 30@475 · 39@129 |
| `KodairaSymbol` | 33@95 · 34@136 |
| `LieLattice` | 40@15 · 41@15 |
| `Local` | 05@240 · 29@180 |
| `Model` | 06@64 · 38@110 · 41@360 |
| `OffBoundary` | 06@193 · 07@257 |
| `OffCosetsWith` | 11@95 · 12@299 |
| `Optimal` | 40@85,132 · 41@81,109 |
| `OptimalWithin` | 40@297 · 41@344 |
| `OrbitEquivalent` | 40@231 · 41@192 |
| `OverField` | 33@175 · 34@237 |
| `OverRationals` | 33@182 · 34@242 |
| `Pair` | 07@68 · 30@332 |
| `Place` | 13@29 · 14@53 · 26@38 · 39@69 |
| `PluriForm` | 06@77 · 07@40 · 08@66 |
| `Point` | 11@33 · 12@33,152,174 · 30@272 · 35@27 · 37@58 · 38@86 · 39@118 |
| `ProjVariety` | 06@31 · 08@31 |
| `Pure` | 40@183 · 41@144 |
| `QuotOfSize` | 06@22 · 07@22 · 08@22 |
| `Regular` | 24@35 · 25@35 · 29@74 · 36@42 |
| `RegularOn` | 24@153 · 25@206 |
| `SatisfiesStarCondition` | 33@131 · 34@172 |
| `Size` | 07@193 · 39@232 |
| `Small` | 40@253,283 · 41@214,337 |
| `Smooth` | 14@22 · 29@155 |
| `SmoothCurve` | 05@25 · 13@72 · 17@52 · 30@251 · 37@37 · 38@65 |
| `SmoothModel` | 24@168 · 25@221 |
| `Special` | 07@335,374 · 14@115 · 40@78,237 · 41@74,198 |
| `Specialises` | 07@25 · 12@222 |
| `Statement` | 01@82 · 02@46 · 03@67 · 04@57 · 05@320 · 06@223 · 07@424 · 08@190 · 09@137 · 10@22 · 11@119 · 12@428 · 13@106 · 14@121 · 15@50 · 16@24 · 17@99 · 18@72 · 19@60 · 20@8 · 21@34 · 22@279 · 23@16 · 24@303 · 25@376 · 26@67 · 27@53 · 28@105 · 29@240 · 30@782 · 31@201 · 32@172 · 33@188 · 34@249 · 35@85 · 36@99 · 37@70 · 38@113 · 39@384 · 40@310 · 41@392 |
| `Subvariety` | 40@66,122 · 41@62,99 |
| `SzpiroFieldSharpWith` | 33@81 · 34@112 |
| `TopFormModel` | 24@17 · 25@17 |
| `UniformPoints` | 37@62 · 38@90 |
| `WithForms` | 07@415 · 08@184 |
| `absoluteLogHeight` | 01@17 · 03@14 · 13@15 · 14@14 · 17@15 · 26@18 · 34@23 · 38@15 |
| `adjointMatrix` | 40@22 · 41@22 |
| `archSqNorm` | 24@30 · 25@30 |
| `arithmeticAction` | 28@21 · 35@62 · 40@42 · 41@42 |
| `auxiliaryConstant` | 12@341 · 22@67 |
| `blockSize` | 12@367 · 22@93 |
| `bound` | 30@372 · 35@43 · 39@83 |
| `cast` | 40@168 · 41@129 |
| `chains` | 40@70,125 · 41@66,102 |
| `coeffHeight` | 11@78 · 12@270 |
| `comparisonConstant` | 12@328 · 22@54 |
| `comparisonConstantDiagonal` | 12@335 · 22@61 |
| `complexDimension` | 40@35,200 · 41@35,161 |
| `componentCount` | 33@105 · 34@146 |
| `condExp` | 33@52 · 34@60 |
| `conductor` | 30@619 · 33@157 · 34@198 |
| `conductorExponent` | 33@155 · 34@196 |
| `cone` | 07@287 · 41@228,358 |
| `constantC` | 12@345 · 22@71 |
| `constantH` | 12@347 · 22@73 |
| `constantM` | 12@343 · 22@69 |
| `constantSizeC` | 12@322 · 22@48 |
| `constantZero` | 12@355 · 22@81 |
| `constants` | 05@18 · 13@65 · 17@45 · 30@244 · 37@30 · 38@58 |
| `coord` | 06@46 · 08@46 |
| `count` | 07@202 · 21@14 |
| `cubicDisc` | 33@124 · 34@165 |
| `defect` | 40@82,130 · 41@78,107 |
| `derivativeConstant` | 12@349 · 22@75 |
| `dim` | 24@92 · 25@139 |
| `domain` | 40@75,234 · 41@71,195 |
| `evaluation` | 22@17 · 27@15 |
| `exponentialCharacter` | 40@155 · 41@116 |
| `field` | 05@40 · 13@85 · 17@67 · 30@264 · 37@50 · 38@78 |
| `formIn` | 24@43 · 25@64 |
| `forms` | 05@44 · 13@89 · 17@71 · 30@268 · 37@54 · 38@82 · 40@226 · 41@187 |
| `formsOn` | 05@15 · 13@62 · 17@42 · 30@241 · 37@27 · 38@55 |
| `functionField` | 06@49 · 08@49 · 24@97 · 25@144 |
| `galoisAct` | 24@112 · 25@165 |
| `genus` | 05@46 · 13@91 · 17@73 · 30@270 · 37@56 · 38@84 |
| `geometricPoints` | 24@110 · 25@163 |
| `gradedPart` | 40@170 · 41@131 |
| `height` | 25@327 · 38@38 · 39@182 |
| `hermitianDomain` | 40@33,198 · 41@33,159 |
| `hull` | 40@145 · 41@112 |
| `indeterminateValues` | 06@118 · 08@96 |
| `integerConstant` | 33@21 · 34@31 |
| `integerEvaluation` | 22@19 · 27@17 |
| `jacobianWith` | 05@105 · 30@462 |
| `jump` | 12@65 · 30@12 · 37@12 |
| `killingMatrix` | 40@25 · 41@25 |
| `krullDimension` | 40@73,128 · 41@69,105 |
| `listRecurrence` | 31@51 · 32@144 |
| `localRing` | 05@22 · 13@69 · 17@49 · 24@185 · 25@238 · 30@248 · 37@34 · 38@62 |
| `logMinDisc` | 33@57 · 34@65 |
| `logTameCond` | 33@61 · 34@69 |
| `logarithmicRadical` | 01@19 · 03@16 |
| `mass` | 05@83 · 30@426 |
| `minDiscOrd` | 33@48 · 34@56 |
| `multipliers` | 24@189 · 25@242 |
| `normFormConstant` | 12@363 · 22@89 |
| `oggValues` | 33@151 · 34@192 |
| `periodPoints` | 40@28,191 · 41@28,152 |
| `pluriforms` | 05@80 · 30@423 |
| `pluriformsOn` | 05@70 · 30@409 |
| `points` | 24@77 · 25@123 · 36@74 |
| `pointsMap` | 24@84 · 25@131 |
| `power` | 05@68 · 30@407 |
| `primitiveElementConstant` | 12@361 · 22@87 |
| `recurrenceCharPoly` | 31@19 · 32@50 |
| `recurrenceStep` | 31@49 · 32@142 |
| `sizeRoot` | 33@170 · 34@211 |
| `skolemPeriod` | 31@37 · 32@72 |
| `smoothMultipliers` | 24@160 · 25@213 |
| `spanOver` | 40@157 · 41@118 |
| `specMap` | 11@24 · 12@24 · 35@23 |
| `specOver` | 24@71 · 25@117 |
| `statement` | 01@87 · 02@49 · 03@70 · 04@60 · 05@329 · 06@226 · 07@426 · 08@192 · 09@140 · 10@24 · 11@122 · 12@431 · 13@121 · 14@124 · 15@53 · 16@27 · 17@102 · 18@75 · 19@63 · 20@14 · 21@37 · 22@282 · 23@19 · 24@310 · 25@379 · 26@70 · 27@56 · 28@111 · 29@243 · 30@785 · 31@213 · 32@181 · 33@193 · 34@253 · 35@88 · 36@102 · 37@73 · 38@116 · 39@388 · 40@313 · 41@395 |
| `torsionBound` | 31@22 · 32@57 |
| `tower` | 01@31 · 02@28 · 09@14 · 19@29 · 32@12 · 33@11 · 34@11 · 39@12 |
| `value` | 07@281 · 11@28 · 12@28,136 · 39@126 |
| `wedgeD` | 06@73 · 07@36 · 08@62 |

## Reproduction and verification scope

Run from the repository root.

~~~sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w19_blind_twin_w19_6p3_benchmark_check.py --selftest
~~~

Pass `--census` in place of `--selftest` for a JSON concordance. Use `--group 2A5 --orders 1 -1 0 0 0 0 1 0 0` for the sparse spin witness or `--group A5 --copies 0 2 0 0 0` for the diagonal-only example. The fixed-pin group arithmetic is reused. Cone dualization, principal-face tests, surface and profile arithmetic, simplicity tests, archive census and gate-closure calculations are implemented in the companion verifier. Its mutation controls distinguish the full orthant from binary faces, corrupt a character table and source interface, remove the coset gate, change the surface bound and catch a false rounded onset. The geometric descent, analytic estimates and cited theorems require the mathematical arguments above. These are ordinary exact checks without a proof-assistant build. [Verifier](../checks/astra_w19_blind_twin_w19_6p3_benchmark_check.py)

