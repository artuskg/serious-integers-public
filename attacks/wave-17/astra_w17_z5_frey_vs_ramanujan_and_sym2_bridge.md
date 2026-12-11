# Wave 17 · Frey congruences, modular degree and the period denominator

At level 171798, the **same degree-120 newform orbit** accounts for 41 on the first Frey line and for 5 and 7 on the second. The extra power of 2 on the second line comes from gluing within their common Atkin–Lehner eigenspace. At level 131070 a degree-82 orbit accounts for a pairwise projector denominator of 256. The denominator on the full new lattice is 1024. At level 58254 the partner for 59 has degree 39, and the 3-old partner can be identified as a rational newform of level 19418.

The period formula gives a second distinction. At squarefree level the exact identity is \(m_f A(E_{\rm opt})=N L(1,\mathrm{Sym}^2 f)/(2\pi)\). The remaining sharp estimate is a **modified Szpiro height bound**. Replacing the inverse period area by \(|\Delta_{\min}|^{1/6}\) loses an unbounded shape factor, even on the dyadic Frey ladder. There is also an unconditional arithmetic exclusion of the earlier exponential example at the scale of the full lower rank. The conjectural step is the improvement from a sublinear bound for \(\log m_f\) in that rank to the sharp bound \((2+\epsilon)\log N+O_\epsilon(1)\).

The mathematical inputs are the checkout at **a06a9be0360e1add5a69426d0478ea99a817ace0**, the 41 archive members checked in §6, and the explicitly identified published theorems. The classical calculation uses an integral Manin presentation. The Brandt calculation uses the Hurwitz order of discriminant two. Both are reconstructed in the [standalone verifier](../checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py).

## Gate C strength ledger

| Scope | Logical arrow | Result |
|---|---|---|
| Universal, normalized optimal elliptic quotients of \(J_0(N)\) | ZFC \(\Rightarrow\) \(m_f\mid r_f\), with equal valuations at every \(\ell\) such that \(\ell^2\nmid N\) | Squarefree level gives equality, including the prime 2. |
| Concrete degree and congruence benchmarks | ZFC \(\Rightarrow\) §§1–3 | Ten integral comparisons through 690, a strict ratio at 54, identified newform partners and a complete census of individually visible binary partners at the three large levels. |
| Generic lattice class of the previous construction | ZFC \(\Rightarrow\) §4 | Its total branch index exceeds \(3^n\), its 3-part is \(3^{v_3(n+1)}\), and its norm-one vector excludes an isometry to a cuspidal Brandt lattice with the standard pairing. |
| ANCHOR-AXD, semistable over \(\mathbb Q\) | Sharp degree bound \(\Longleftrightarrow\) qualitative modified Szpiro on semistable curves \(\Longleftrightarrow\) all-\(\epsilon\) qualitative rational abc | The Frey restriction alone suffices for the reverse arrow. This equivalence gives zero credit toward proving the sharp bound. |
| ANCHOR-ABC, ANCHOR-GEOM | Literal rational abc \(\Rightarrow\) the sharp degree benchmark and the explicit rational Szpiro clauses on the minimal Frey models; either archive rational Szpiro clause \(\Rightarrow\) the qualitative benchmark | The reverse quantitative implication to the prescribed tower, and the number-field and higher-dimensional statements, require further input. |

**Foundational Leverage.** The Néron differential gives both the integral Hecke projector a geometric degree and the archive’s complex integral a period area, making the missing conductor–height inequality explicit. [Ledger conventions](../../STRENGTH_LEDGER.md#L1-L23)

## 1. Three integral calculations on the same eigenform

Take \(H=H_1(X_0(N),\mathbb Z)\), the primitive rank-two \(f\)-lattice \(B\mathbb Z^2\subset H\), and the primitive quotient \(Q:H\to\mathbb Z^2\) cutting out the same rational isotypic component. We choose bases with \(QB=mI_2\). For an optimal elliptic quotient \(\pi:J_0(N)\to E\), this follows from connected kernel, the principal polarizations, and \(\pi\pi^\vee=[m]\). The map \(X_0(N)\to E\) has degree \(m\). The rational projector \(e=BQ/m\) has denominator \(m\) on \(H\). Let \(K\) be the common integral kernel of the two pushforwards to \(N/p\) for every \(p\mid N\). If \(QK\subset\mathbb Z^2\) has Smith factors \(u\mid v\), then
\[
 H/(K+\ker Q)\simeq\mathbb Z/u\oplus\mathbb Z/v,\qquad
 QK/m\mathbb Z^2\simeq\mathbb Z/(m/v)\oplus\mathbb Z/(m/u).
\]
Thus the denominator on new homology is \(h_H=m/u\). The scalar factorization by restriction is \(m=u\,h_H\); the exponent of the first group is \(v\). This distinction matters at 510 and 570.

For the full integral Fourier Hecke order \(\mathbb T\), write \(r_f=\min\{r>0:r e\in\mathbb T\}\); for its image on the rational newspace write \(r_n\) for the corresponding minimum. This is the usual elliptic congruence number for \(\Gamma_0(N)\), using the bad-prime operators as well. The Fourier coefficient pairing with \(\mathbb T\) identifies this order denominator with the congruence number against the full orthogonal complement. Integral homology gives \(h_H\mid r_n\) and \(m\mid r_f\). The scalar Fourier filtration is \(r_f=(r_f/r_n)r_n\).

On the discriminant-two Brandt side, let \(X\) be the degree-zero vertex divisors with diagonal pairing \(b=\mathrm{diag}(w_i)\), where \(w_i\) is a projective stabilizer order. Let \(K_B\) be the intersection of the two trace kernels at every **odd** level prime and let \(v_f\) be a primitive eigenvector. Put
\[
 U=b(v_f,v_f),\qquad b(v_f,X)=g\mathbb Z,\qquad b(v_f,K_B)=h\mathbb Z .
\]
The three factors, in table order, are \(c_{2,\rm opt}/g,\ h/g,\ U/h\). Here \(c_{2,\rm opt}\) is the order of the **geometric** component group of the optimal elliptic quotient at 2. In the optimal toric character comparison, write the pullback of the elliptic character generator as \(k v_f\). The primitive adjoint to the optimal quotient is \(x\mapsto b(v_f,x)/g\). Composing the two maps gives \(m=kU/g\). Compatibility with the monodromy pairing gives \(k b(v_f,x)=c_{2,\rm opt}\,b(v_f,x)/g\), so \(c_{2,\rm opt}=kg\). This derives the correction and specifies which integral maps it measures. [Conrad–Stein, Theorem 8.2](https://wstein.org/papers/compgrp/compgrp.pdf) · [Pinned monodromy comparison](../wave-04/webui_audit_w4_01_02_carbon.md#L76-L100)

For the ten small controls the classical symbols determine \(m\). Independently, the published optimal-model labels in table order are 30a1, 42a1, 66b1, 102b1, 114c1, 210e1, 330b1, 510e1, 570d1 and 690k1. Their optimality flags are inputs from the pinned model table. The checker verifies equality of the Frey and model coefficients through Sturm by the prime-power recursion, squarefree conductor by \(\gcd(c_4,\Delta)=1\), and each geometric order as \(v_2(\Delta_{\rm opt})\). These independent orders are \(4,8,4,8,20,16,8,16,28,8\), agreeing with \(mg^2/U\) in every row. On the large ladder the nine component orders are the pinned inputs; the Brandt norms, contents and degrees are computed. [Pinned optimal model table](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/opt_man/opt_man.00000-09999) · [Large component inputs](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L35-L44)

| \(N\) | Frey triple \((a,b,c)\) | \(m=r_f\) | Homology old Smith | Homology new Smith | Fourier old × new | Brandt comp × old × new |
|---:|---|---:|---|---|---|---|
| 30 | 3,125,128 | 2 | 2,2 | 1,1 | 2 × 1 | 2 × 1 × 1 |
| 42 | 1,63,64 | 4 | 4,4 | 1,1 | 4 × 1 | 2 × 2 × 1 |
| 66 | 1,32,33 | 4 | 2,2 | 2,2 | 2 × 2 | 2 × 1 × 2 |
| 102 | 17,64,81 | 16 | 8,8 | 2,2 | 8 × 2 | 8 × 2 × 1 |
| 114 | 1,512,513 | 60 | 30,30 | 2,2 | 30 × 2 | 10 × 3 × 2 |
| 210 | 1,2400,2401 | 128 | 64,64 | 2,2 | 64 × 2 | 16 × 4 × 2 |
| 330 | 9,55,64 | 32 | 16,16 | 2,2 | 16 × 2 | 8 × 2 × 2 |
| 510 | 1,255,256 | 128 | 32,64 | 2,4 | 32 × 4 | 16 × 4 × 2 |
| 570 | 243,1805,2048 | 2240 | 560,1120 | 2,4 | 560 × 4 | 28 × 40 × 2 |
| 690 | 1,575,576 | 384 | 32,32 | 12,12 | 32 × 12 | 8 × 4 × 12 |

At **510**, the two traces at 2 alone leave rank 70 and \(QK\) of type \((8,16)\). Imposing only the traces at \(3,5,17\) leaves rank 62 and type \((16,32)\). Imposing all of them leaves rank 18 and type \((32,64)\). On Brandt divisors \(U=8,\ g=1,\ h=4\). The entire rational newspace has dimension 9, and the Frey classical signs \((-+--)\) cut out dimension 1. The Fourier new factor 4 therefore comes from other signs. The rational Jacquet–Langlands identification here starts with the **2-new** spectrum and the classical newform has two Betti copies. At an odd level prime the Brandt reversal acts as \(W_p=-U_p\) on newforms; the ramified permutation at 2 acts as \(U_2=-W_2\). These integral maps have different images. The computed Smith factors measure the difference. For a separate local check the optimal minimal model in this class has coefficients \([1,-32,0,256,0]\), odd \(c_4\), and discriminant \(-2^{16}255\). Its geometric component order is 16. The full rank-one Brandt projector denominator is 8 and its new denominator is 2. Combining with the component order gives 128. Rational Jacquet–Langlands alone gives none of these integral equalities. [Optimal model and isogeny](../wave-02/brief1_frey_dyadic_astra.md#L64-L82)

**Squarefree theorem and strict control.** By Agashe–Ribet–Stein, Theorem 2.2, for a rational elliptic newform \(m_f\mid r_f\) and \(v_\ell(r_f)=v_\ell(m_f)\) if \(v_\ell(N)\le1\). Applying the theorem separately at every prime proves equality for all squarefree levels. This uses the elliptic \(\Gamma_0\) theorem. A blanket multiplicity-one assertion for all residual ideals at 2 would be unjustified. Independently, at \(N=54\) the optimal class represented by \([1,-1,1,1,-1]\) has \(m=2,\ r=6,\ r/m=3\). The integral eigensublattice and dual give Smith factors \((2,2)\). On a faithful cyclic Hecke evaluation all coefficients through the ordinary Sturm bound 18 give order denominator 6. The extra prime satisfies \(3^2\mid54\). This reproduces the example called 54B1 in the authors’ notation. [Agashe–Ribet–Stein, Theorem 2.2 and Table 1](https://wstein.org/papers/ars-congruence/current.pdf)

**Certificate arithmetic.** The checker uses Manin’s \(S\)- and order-three relations, takes the torsion-free quotient, and closes relative paths by a spanning tree of cusps. It certifies rank \(2g(X_0(N))\). Exact Hecke and Atkin–Lehner equations isolate the two primal and two dual directions. It saturates the trace kernel by dualizing the row lattice of an integral numerator for its rational chart. For \(r_n\), \(T\mapsto T\xi\) on the rational newspace is faithful once its image has the dimension of the newspace. The column Hermite form of the first such coefficient vectors supplies an integral combination for \(r_ne\). In all ten rows it attains the homology lower bound, by \(T_{32}\) at the latest. Rational computation in the faithful new Brandt module computes precisely the same generated new Hecke **order**, regardless of the choice of faithful lattice. For the full classical order, the verifier supplies an integer vector \((b_n)\) for every row and proves \(\sum b_nT_n=me_f\) directly. It applies all \(T_n\) through Sturm to a short absolute cycle \(\xi\); the evaluations have rank \(g(X_0(N))\) modulo 65521. Since the full rational Hecke algebra has dimension \(g\) by the Fourier pairing, evaluation at \(\xi\) is faithful. The exact vector equality \(\sum b_nT_n\xi=m e_f\xi\) proves the upper bound \(r_f\le m\), while the homology denominator proves the reverse. For example the separators at 30 and 42 are \(T_1-T_5\) and \(T_2+T_4-T_5\). The longest nonzero coefficient indices, in table order, are \(5,5,22,35,40,92,143,196,239,287\). These are direct computations of \(r_f\), independent of invoking the squarefree theorem. The integral-solution search used PARI; verifying these witnesses requires only SymPy. For the level-54 upper and lower calculation the Sturm bound gives the full order integrally by the coefficient pairing and Sturm reduction at each prime.

## 2. Individual partners and collective congruences

For a rational Hecke-stable subspace \(V\) containing \(f\), set \(d(V)=\operatorname{den}(e_f|_{K_B\cap V})\). Write \(d(f,g)\) for \(V=\mathbb Q f+V_g\), including the entire orbit \(V_g\). If \(t\) belongs to the integral Hecke algebra and vanishes on \(g\), its restriction to this pair is \(a_t(f)e_f\); hence \(d(f,g)\mid a_t(f)\). This proves an actual ring homomorphism from the coefficient order generated by the \(a_n(g)\) to \(\mathbb Z/d(f,g)\), with every \(a_n(g)\mapsto a_n(f)\). For each prime divisor, lying-over in \(\mathcal O_{K_g}\) gives a prime \(\mathfrak P\) above it and coefficientwise congruence modulo \(\mathfrak P\). The order map modulo a prime power is stronger than checking a few traces. Lifting that map to a specified power of a prime ideal in the maximal order is a separate assertion.

In this table \(S\) separates all the complex newforms in the indicated sign eigenspace. The large orbit is uniquely identified by its degree and the displayed classical signs, in increasing order of primes dividing \(N\). A rational partner is identified by its \(S\)-eigenvalue.

| \(N\), line | \(w_p\) | \(S\), value on \(f\) | Large orbit dimension | \(d(f,\mathrm{large})\) | \(d(f,\mathrm{rational})\) by value | \(d(\text{same signs})\) | \(d(\text{all new})\) |
|---|---|---|---:|---:|---|---:|---:|
| 32766 | \(-+++\) | \(T_7,\ 0\) | 54 | 24 | \(3\mapsto3\) | 72 | 1152 |
| 58254 | \(-+++-\) | \(T_5,\ -2\) | 39 | \(118=2\cdot59\) | empty | 118 | \(944=16\cdot59\) |
| 131070 | \(-+---\) | \(T_7,\ 0\) | 82 | 256 | \(2\mapsto1\) | 256 | 1024 |
| 171798, \(1507+32\) | \(+-+--\) | \(T_5+2T_7,\ -6\) | 120 | \(328=8\cdot41\) | \(0,4,10\mapsto2\) each | 328 | \(2624=64\cdot41\) |
| 171798, \(11+2592\) | \(+-+--\) | \(T_5+2T_7,\ 10\) | 120 | \(280=8\cdot35\) | \(-6,0,4\mapsto2\) each | \(560=16\cdot35\) | \(4480=128\cdot35\) |

At 32766 the rational \(T_7=3\) line and the degree-54 orbit each give a pair denominator divisible by 3. Together they give \(3^2\). At 58254 the level-19418 partner for the old factor 3 has dimension 1, signs \((-++-)\) at \(2,7,19,73\), and
\[
 (a_3,a_5,a_{11},a_{13},a_{17},a_{23})=(2,1,-5,0,5,6).
\]
The two traces to level 19418 give a connected bipartite graph on \(2\cdot992\) vertices. Integrating the high eigenfunctional \(\beta_i-\beta_0\) along edges modulo 3 gives a potential whose pairing with the primitive lower eigenvector is \(2\bmod3\) in the checker’s orientation. Good Hecke operators commute with both traces. A potential is unique up to constants, which pair to zero against degree-zero divisors. This proves the congruence for every good operator. At 3 the lowering eigenvalue is \(2\equiv-4\bmod3\), with \(-4=a_3(f)(3+1)\). In the 37-dimensional lower sign eigenspace, divide \(\chi_{T_5}\) by \(X-1\); the cofactor evaluates to \(2\bmod3\) at \(X=-2\), excluding every other lower constituent in that eigenspace.

The local level-lowering condition has a different role. At a multiplicative \(q\ne\ell\), an unramified extension splits the torus. On tame inertia the Tate-curve extension on \(E[\ell^e]\) has off-diagonal entry \(v_q(\Delta_{\min})\,t_\ell(\sigma)\) up to a unit; the unit part of the Tate parameter has compatible prime-to-\(q\) roots over the maximal unramified extension. Since the tame character surjects onto \(\mathbb Z_\ell(1)\), inertia is trivial exactly when \(\ell^e\mid v_q(\Delta_{\min})\). The nonsplit unramified twist leaves this test unchanged. It tests the local representation. The graph pairing above supplies the separate global congruence. In particular \(2^e\) in a geometric component order, by itself, does not calculate a branch quotient.

**First coefficients at the partner primes.** The entries below are exact integer representatives of \(a_q(g)\bmod\mathfrak P\). They come from point counts on \(f\) and the integral pair certificate. The listed \(q\)'s are good.

| \(N\) | Coefficient prime(s) | Good \(q\) | Representatives | Orbit |
|---|---|---|---|---:|
| 58254 | 59, 2 | 5,11,13,17,23 | \(-2,4,6,2,0\) | 39 |
| 131070 | 2 | 7,11,13,19,23 | \(0,-4,-2,-4,8\) | 82 |
| 171798, first | 41, 2 | 5,7,13,17,23 | \(2,-4,2,2,4\) | 120 |
| 171798, second | 5, 7, 2 | 5,7,13,17,23 | \(2,4,2,2,8\) | 120 |
| 32766 | 3 | 5,7,11,13,17 | \(-2,0,-4,-2,2\) | 54 and rational \(T_7=3\) |

At 171798 the four rational lines in order \(S=-6,0,4,10\) have exact \((a_5,a_7)\) equal to \((2,-4),(-4,2),(0,2),(2,4)\). These separate the rational alternatives at the asserted odd primes. For odd \(\ell\), distinct Atkin–Lehner signs at a bad prime are distinct modulo \(\mathfrak P\). Thus the stated 39- and 120-dimensional partners are unique **for full-Hecke congruences** at 59 and at 41, 5, 7, respectively. At 32766 the rational partner itself has first five coefficients \((-2,3,2,1,8)\).

**Irreducibility over \(\overline{\mathbb F}_\ell\).** An entry \((q,t,d)\) gives \(q\nmid N\ell,\ t=a_q(E)\) and the least nonnegative residue \(d=t^2-4q\bmod\ell\). Each \(d^{(\ell-1)/2}=-1\bmod\ell\). One such Frobenius excludes an invariant \(\mathbb F_\ell\)-line. A putative invariant geometric line must be one of the two complex-conjugation eigendirections. Their eigenvalues \(+1,-1\) are distinct and both lines are defined over \(\mathbb F_\ell\). This proves absolute irreducibility, hence non-Eisenstein.

| \(N\), line | \(\ell=5\) | \(\ell=7\) | \(\ell=41\) | \(\ell=59\) |
|---|---|---|---|---|
| 58254 | (11,4,2) | (5,−2,5) | (11,4,13) | (5,−2,43) |
| 131070 | (7,0,2) | (19,−4,3) | (7,0,13) | (7,0,31) |
| 171798, first | (7,−4,3) | (5,2,5) | (7,−4,29) | (5,2,43) |
| 171798, second | (7,4,3) | (5,2,5) | (7,4,29) | (5,2,43) |

Mazur’s rational prime-isogeny theorem also excludes 41 and 59 outright; its allowed list includes 5 and 7. Full rational 2-torsion gives the residual semisimplification \(1\oplus1\) at 2 on the entire isogeny class. [Mazur, *Rational isogenies of prime degree*](https://doi.org/10.1007/BF01390348)

### All individually visible binary partners

For different Atkin–Lehner signs, \(2e_f=1+w_p(f)W_p\) on \(V_f+V_g\) at any differing sign. Thus \(d(f,g)\) is either 1 or 2. It is 2 exactly when the primitive \(v_f\bmod2\) belongs to the reduction of \(K_B\cap V_g\). Indeed, clearing the two projections of an integral vector gives the common reduction, and a common reduction gives an integral half-sum. This criterion exhausts individual partners contributing to the rank-one Brandt denominator.

Encode the **classical** signs as an integer \(j=\sum_{w_{p_i}=-1}2^i\), with \(p_0=2\) and the other primes increasing. Each entry below is the dimension of the unique largest orbit in that sign eigenspace if it is individually visible; a dash denotes no such partner. Read each group of eight in increasing \(j\). The home eigenspaces are included, with their higher depths given above.

| Level | \(j=0,\ldots,7\) | \(j=8,\ldots,15\) | \(j=16,\ldots,23\) | \(j=24,\ldots,31\) |
|---|---|---|---|---|
| 58254 | —, —, —, —, —, —, —, — | —, —, —, —, —, —, —, — | —, 39, 40, —, —, —, —, — | 33, —, —, 33, 49, —, —, 48 |
| 131070 | —, 83, 95, 77, 79, 85, 80, 91 | 82, 88, 78, 90, 86, 87, 90, 76 | 87, 85, 75, 90, 88, 83, 90, 76 | 83, 77, 91, 78, 83, 82, 79, 96 |
| 171798, either | 119, 132, 121, 126, 125, 126, 124, 136 | 131, 120, 131, 130, 125, 129, 130, 115 | 127, 123, 133, 123, 127, 128, 131, 116 | 119, 135, 120, 118, 132, 120, 121, 142 |

The following smaller orbits complete the list. At 58254 there is also the rational \(a_5=-2\) line at \(j=27\). At 131070 there is the rational \(a_7=4\) line at \(j=27\). At 171798 the additional different-sign partners are the following, specified by the minimal polynomial of \(a_5\).

| Classical \(j\) | 0 | 16 | 19 | 21 | 24 |
|---|---|---|---|---|---|
| Polynomial | \(X^2-4X+2\) | \(X^2-2X-2\) | \(X+2\) | \(X^2-2X-2\) | \(X\) |

There are also the three other rational lines of the home sign \(j=26\) at 171798. For every binary partner the first five good coefficients are 0 modulo its witnessing prime, and every bad \(U_p\) is 1 there. The signed determinant computation specifies each orbit even where two fields have the same degree. For 171798 the two Frey vectors coincide modulo 2, which explains their identical different-sign census.

For any integral lattice \(K\) with these commuting involutions, the signed projector \(P_w=2^{-\omega(N)}\prod_{p\mid N}(1+w_p W_p)\) satisfies \(2^{\omega(N)}P_wK\subseteq K_w\) and \(e_fP_w=e_f\). Thus \(d(K_w)\mid d(K)\mid2^{\omega(N)}d(K_w)\). This proves equality of the odd parts and bounds the collective cost of changing signs without a period estimate.

The census measures a pairwise *integral lattice intersection*. Additional Hecke congruences invisible to this intersection are possible. More importantly, the individual denominators cannot allocate every power of 2. On the second 171798 line the least common multiple of all same-sign individual denominators is 280; the same-sign lattice gives 560. Across all signs the corresponding factors are \(8\) at 58254, \(4\) at 131070, and \(8\) on both 171798 lines. These are exact quotients of the full new denominator by its same-sign counterpart. The two 171798 lines have the same dyadic pair depth \(2^3\) with the large orbit; the extra same-sign factor distinguishes them. Multiplying all mod-2 partners would overcount drastically.

A second test starts with all five signs fixed and releases just one sign, retaining all orbits allowed by the other four. In increasing order of the released prime, the resulting **2-primary** projector denominators are \((4,4,4,4,4)\) at 58254, \((256,256,256,256,256)\) at 131070, \((8,16,8,8,16)\) on the first matched line and \((16,16,16,16,16)\) on the second. At 131070 and on the second matched line, every single release preserves the original denominator although releasing all five increases it. The extra powers require several signs together.

**How the orbit certificates work.** Vertices are Hurwitz-unit orbits on \(\prod_{p\mid N/2}\mathbb P^1(\mathbb F_p)\). Norm-\(q\) quaternion classes give \(T_q\), involutions reverse level structure, and forgetting coordinates gives the traces. Signed orbit coordinates and their trace equations define each rational newspace. Equivalently, its dimension is obtained by subtracting the constant line when present and one signed copy from each proper divisor, because an added prime interchanges its two degeneracy copies. On a cyclic vector in the trace kernel, the scalar Krylov recurrence has the full dimension modulo 65521. Its integer annihilating polynomial is verified on the vector. This proves the characteristic polynomial over \(\mathbb Q\). Monic exact division, finite-field factor degrees, and when needed exact rational factorization certify irreducibility. For example, the degree-39 factor is certified by the intersection of permissible factor degrees at 3 and 11; for degree 82 the primes are 5, 7, 13; for degree 120 they are 7, 11, 13. The checker reconstructs each irreducible polynomial and hashes its descending integer coefficients joined by commas. The degree-39, 82 and 120 SHA-256 digests respectively are **0d9935b664bb0a425585bd451789aae350dae0f826b5e7bedb61337df94ddd53**, **09f5adcb13d8c0880d9ef0b65c7a9ac7af647b53b730c98827ce7a5c7713a431**, and **09033241bbc1a230712290d886eaf7af27783c05c9816a127c583b814f0e2500**.

The small rational orbits are extracted by applying the complementary polynomial to the cyclic generator. Imposing their orthogonality on signed trace coordinates isolates the large orbit. For the binary census the same algorithm handles the additional low-degree factors. Primitive, fraction-free elimination with odd pivots gives bases over \(\mathbb Z_{(2)}\) and tests membership modulo 2. For the three large same-sign orbits the coefficient-field generator can be taken to be \(S\). If exact algebraic representatives of a good \(a_q\) are wanted, let \(C(X,t)=\det(X-S-tT_q)\) on that signed newspace. With \(\theta\) the root of its indicated irreducible factor at \(t=0\), \(a_q=-C_t(\theta,0)/C_X(\theta,0)\). Simplicity of \(S\) makes this an exact field expression. The pair-index argument supplies the common prime for all \(q\).

### Odd part, 2-part and size

Here \(D\) is the absolute minimal discriminant of the **displayed Frey model**, \(R=\operatorname{rad}(abc)\), \(s=\lfloor100\log D/\log N\rfloor\), and \(e=\lfloor100\log(m_{\rm odd})/\log N\rfloor\). The floors can be checked by integer powers, including \(e=0\) for odd part 1.

| \(k\) or triple | \(N\) | \(m^{(2)}\) | \(m_{\rm odd}\) | \(e\) | \(s\) |
|---|---:|---:|---:|---:|---:|
| 3 | 42 | 4 | 1 | 0 | 295 |
| 4 | 510 | 128 | 1 | 0 | 266 |
| 5 | 2046 | 512 | 3 | 14 | 290 |
| 6 | 2730 | 8192 | 1 | 0 | 350 |
| 7 | 32766 | 8192 | 45 | 36 | 320 |
| 8 | 131070 | 2097152 | 3 | 9 | 329 |
| 9 | 58254 | 8192 | 1239 | 64 | 404 |
| 1507,32,1539 | 171798 | 8192 | 41 | 30 | 254 |
| 11,2592,2603 | 171798 | 16384 | 35 | 29 | 254 |

The odd factors at 2046 and 131070 are component corrections. The 45 at 32766 is \(5_{\rm comp}9_{\rm new}\). The 1239 at 58254 is \(7_{\rm comp}3_{\rm old}59_{\rm new}\). The two matched curves have the same \(D=21516108994116\) and \(N\). Thus neither \(N\) nor the Szpiro ratio determines the odd degree. A finite sample gives no growth exponent or asymptotic bound for the odd part. The high-quality controls \(3+125=128,\ 1+512=513,\ 1+2400=2401,\ 243+1805=2048\) have respectively \(\lfloor100\log c/\log R\rfloor=142,131,145,120\) and odd parts \(1,15,1,35\). Here \(R=N\). The boundary control \(1+80=81\) has \(v_2(abc)=4,\ R=30,\ N=15,\ \lfloor100\log c/\log R\rfloor=129\). Its modular degree is 1 since \(X_0(15)\) has genus one. These are exact comparisons, without a regression model.

## 3. The normalized symmetric square and the period formula

Let \(f=\sum a_nq^n\), \(a_1=1\), and \(\|f\|^2=\int_{\Gamma_0(N)\backslash\mathbb H}|f(z)|^2\,dx\,dy\), with no index normalization. Set \(A(E)=\frac i2\int_{E(\mathbb C)}\omega\wedge\bar\omega\) for a minimal Néron differential. Choose \(c_f>0\) by \(\phi^*\omega=\pm c_f\,2\pi i f(z)\,dz\). Pullback and integration give
\[
                 m_f A(E_{\rm opt})=4\pi^2 c_f^2\|f\|^2.
\]
Thus \(c_f^2\) is in the **numerator** of the formula for \(m_f\). For the optimal semistable curve \(c_f=1\) by Česnavičius. If \(\Omega^\pm\) are taken from the real and anti-real sublattices, their product must be divided by the index of their sum in the full period lattice. The area definition fixes this possible factor of two. [Česnavičius, Theorem 1.2](https://arxiv.org/abs/1703.02951)

Use unitary normalization for \(L(s)=L(s,\mathrm{Sym}^2 f)\); \(s=1\) here corresponds to motivic \(s=2\) in weight two. Put \(\lambda_n=a_n/\sqrt n\). At \(p\nmid N\) write \(\alpha\beta=1,\ |\alpha|=|\beta|=1\) and \(X=p^{-s}\). The local \(L\)-factor is \([(1-\alpha^2X)(1-X)(1-\beta^2X)]^{-1}\). Summing \(\lambda_{p^j}^2X^j\) gives this factor times \(1+X\), by the geometric series and continuity at a repeated root. At \(p\parallel N\) the special representation has \(a_p=\pm1\), \(\lambda_{p^j}^2=p^{-j}\), and its symmetric-square inertia kernel gives \(L_p=(1-X/p)^{-1}\). The series equals \(L_p\) there. Thus
\[
 \sum_{n\ge1}\lambda_n^2n^{-s}
  =\frac{\zeta(s)L(s)}{\zeta(2s)}\prod_{p\mid N}(1+p^{-s})^{-1}.
\]
In the unfolded integral against the width-one Eisenstein series at infinity the gamma factor is \(\Gamma(s+1)/(4\pi)^{s+1}\). Its residue on the geometric side is \(3\|f\|^2/(\pi\mu)\), with \(\mu=N\prod_{p\mid N}(1+1/p)\). Taking the residue at 1 and using \(\zeta(2)=\pi^2/6\) yields
\[
 \boxed{\displaystyle \|f\|^2=\frac{N}{8\pi^3}L(1),\qquad
 m_f=\frac{c_f^2 N}{2\pi A(E_{\rm opt})}L(1).}
\]
Every squarefree bad-prime factor has canceled in this convention. With an imprimitive symmetric square the removed Euler factors must instead be restored. [Watkins, formula on p. 1 and Lemma 3.4](https://arxiv.org/pdf/math/0408126)

**Bounds at 1.** For fixed weight two and squarefree level the arithmetic conductor of the symmetric square is \(Q=N^2\). Each Steinberg prime contributes exponent 2, including 2. On \(\Re s=1+\delta\), Ramanujan at good primes and the displayed bad factors give \(|L(s)|\le\zeta(1+\delta)^3\). The symmetric-square continuation and functional equation give on \(\Re s=-\delta\) the bound \(C\delta^{-3} Q^{1/2+\delta}(1+|t|)^C\), uniformly for \(0<\delta\le1/4\), by Stirling and fixed archimedean type. Apply the three-lines theorem to \(e^{(s-1)^2}L(s)\). The weight of the left boundary at 1 is \(\delta/(1+2\delta)\). Taking \(\delta=\min(1/4,1/\log(3Q))\) proves unconditionally \(L(1)\ll(\log(3N))^3\). Watkins’ zero-free-region bound gives \(L(1)\ge0.033/\log Q\) for \(Q\ge142\); the finitely many smaller cases are absorbed by an absolute constant. No subconvexity hypothesis is needed.

Under GRH for this symmetric square, the usual explicit formula gives \(\sum_{n\le x}\Lambda_L(n)\ll\sqrt x\log^2(Qx)\), with the harmless prime-power endpoint term absorbed. Partial summation at \(X=(\log(3Q))^6\) bounds the tail of \(\log L(1)\) by \(O(1)\). Since \(|\Lambda_L(p^j)|\le3\log p\), the initial part is bounded in modulus by \(3\log\log X+O(1)\). In particular \(L(1)\ll(\log\log(3Q))^3\) under GRH. Neither logarithmic improvement changes the conductor exponent in the degree conjecture.

## 4. What fails in the generic example

The earlier construction fixes the **degeneracy prime** \(q=3\), uses path adjacency \(T\), and sets \(D_n=\det(4I-T)\). The recurrence \(D_0=1,D_1=4,D_n=4D_{n-1}-D_{n-2}\) gives \(D_n>3^n\) for \(n\ge1\). The index includes many coefficient primes. In fact
\[
                         v_3(D_n)=v_3(n+1).
\]
Put \(A=\left(\begin{smallmatrix}4&-1\\1&0\end{smallmatrix}\right)\), so \(D_n=(A^{n+1})_{21}\). Modulo 3, \(A=-I+J\) with \(J^2=0,\ J_{21}=1\). The lower-left entry is a unit when \(3\nmid n+1\). Also \(A^3=-I+3B\) with \(B_{21}=5\). For \(k=3^e u,\ 3\nmid u\), successive cubing and the binomial expansion give \((I-3B)^k\equiv I-3kB\bmod3^{e+2}\). This proves the formula. More generally, for odd \(p\) take the first positive \(r\) such that \(p\mid(A^r)_{21}=U_r\), which exists by invertibility over the finite field. The identity \(A^m=U_m A-U_{m-1}I\) shows these indices are exactly the multiples of \(r\), by the order of the projective class. The same binomial argument gives \(v_p(U_{rk})=v_p(U_r)+v_p(k)\). At 2, \(A^2=-I+4A\) gives \(v_2(U_m)=v_2(m)+1\) for even \(m\) and zero for odd \(m\). Every fixed primary part in this construction is \(O_p(n+1)\). [Original construction, §6](astra_w17_axiomd_oldnew_vs_newnew.md#L196-L221)

There are direct arithmetic obstructions to this particular lattice. Its integral gluing generator has norm 1. Every nonzero integral divisor of degree zero on an actual Brandt vertex set has at least two nonzero coordinates and norm \(\sum w_i x_i^2\ge2\). On the Betti side the constructed ambient group has odd rank \(2n+1\); the absolute homology of a modular curve has a unimodular alternating intersection pairing and even rank. These obstructions exclude these precise realizations. Changing the scale or doubling a construction can escape the respective test, so neither is a uniform exponent theorem.

There is also a quantitative exclusion for actual Frey curves. Stewart–Yu gives \(\log c\ll R^{1/3}(\log R)^3\). By §5, \(A(E_{\rm opt})^{-1}\ll c\), whence \(\log m_f\ll N^{1/3}(\log(3N))^3\) on the semistable Frey family. For the dyadic ladder \(a=1\), Pasten’s Theorem 1.4(1) gives the stronger \(\log m_f\ll\exp(C\sqrt{\log(3N)\log\log(3N)})\). These use proved Diophantine estimates. For a fixed removed odd prime, the full lower discriminant-two vertex rank is \(\gg_q N\) by the mass formula \(\sum1/w_i=\psi(N/(2q))/12\). Moreover \(g\ll\psi(N/2)\): set \(L=\mathrm{lcm}(w_i)\mid12\), \(\beta_i=w_iv_i\equiv t\bmod g\). Primitivity gives \(\gcd(g,t)\mid L\) and \(\sum (L/w_i)\beta_i=0\) gives \(g/\gcd(g,t)\mid\sum L/w_i\). Thus the full branch denominator \(U/g=m_fg/c_{2,\rm opt}\) also has logarithm \(o(n)\) along such actual full lower lattices of rank \(n\). This rules out \(3^n\) at that scale. A rank chosen as an arbitrary small subspace has no such conductor comparison. [Stewart–Yu bound and Pasten’s Theorem 1.4](https://arxiv.org/abs/2312.03566)

The integral side supplies a genuinely independent, weaker upper bound. For each other rational Hecke constituent choose a Hecke operator distinguishing it from \(f\). Evaluating its monic eigenvalue polynomial at that operator kills the constituent and gives a nonzero scalar on \(f\). Multiplying over constituents gives an integral multiple of \(e_f\). Sturm bounds supply separating coefficients and Ramanujan bounds their conjugates. Pasten’s quantitative version at \(D=1\) gives \(\log m_f\le(1/24+\epsilon)N\log N\) for sufficiently large \(N\). This argument uses Hecke orders directly. To reach Axiom D it would need a global bound essentially \(2\log N\) for the logarithm of the *least* such multiplier. The determinant and pairwise products are too coarse. [Pasten, Proposition 7.1 and Theorem 7.2](https://arxiv.org/pdf/1705.09251#page=34)

## 5. The quantitative bridge and the qualitative equivalence

Let \(W\) be globally minimal. Use full complex periods \(\Lambda=\omega_1(\mathbb Z+\tau\mathbb Z)\), with \(\tau=x+iy\) in the standard fundamental domain. With \(\Delta_{\rm mod}=q\prod_{n\ge1}(1-q^n)^{24}\) and \(q=e^{2\pi i\tau}\), uniformization gives
\[
 A=|\omega_1|^2y,\qquad
 A^{-1}=\frac{|\Delta_{\min}|^{1/6}}{(2\pi)^2y\,|\Delta_{\rm mod}(\tau)|^{1/6}}.
\]
The function \(y|\Delta_{\rm mod}|^{1/6}\) has a finite maximum and tends to zero at the cusp. Thus \(A^{-1}\gg|\Delta_{\min}|^{1/6}\); control in the opposite direction requires shape information. Put \(H(W)=\max(|c_4|^3,c_6^2,1728|\Delta_{\min}|)\). The classical identities for \(c_4,c_6\) in terms of \(E_4,E_6\) and \(\omega_1\), and \(E_4^3-E_6^2=1728\Delta_{\rm mod}\), show \(H(W)\asymp|\omega_1|^{-12}\). Indeed the maximum of the three normalized modular forms is bounded above and away from zero on the closed fundamental domain including the cusp. Since \(j=q^{-1}+744+O(q)\) there and \(|j|=|c_4|^3/|\Delta_{\min}|\le H\), one has \(1\ll y\ll\log(2H)\). Consequently
\[
 \frac{H^{1/6}}{\log(2H)}\ll A^{-1}\ll H^{1/6},\qquad
 h_F^{\rm archive}(W)=-\tfrac12\log A .
\]
The latter identity follows by changing variables to the \(x\)-coordinate of the degree-two map \(E\to\mathbb P^1\). Off its branch set \(\omega=dx/(2y_E+a_1x+a_3)\) and the square of its denominator is \(4x^3+b_2x^2+2b_4x+b_6\). Both sheets contribute, producing exactly the factor 2 in the archive integral. This fixes the additive convention for height. [Archive area and height](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L89-L95)

**Explicit failure of discriminant-only comparability.** For \(1+2^k=c\), \(k\ge5\), the minimal Frey discriminant is \((2^kc)^2/256\), while \(H\asymp c^6\). The ratio \(A^{-1}/|\Delta_{\min}|^{1/6}\gg c^{1/3}/\log(2c)\) is unbounded. This is an infinite family of genuine semistable Frey models. The discriminant bound alone in the elementary argument from \((abc)^2\ll N^{6+\epsilon}\) yields only \(c\ll_\epsilon N^{3/2+\epsilon}\), because \(ab\ge c-1\). The archive rational Szpiro predicate explicitly includes \(c_4,c_6\).

**Sharp equivalence.** In each all-\(\epsilon\) statement the implicit constant may depend on \(\epsilon\). At squarefree level, §3 gives
\[
  \frac{N}{A\log(3N)}\ll m_f\ll\frac{N\log^3(3N)}{A}.
\]
Hence \(m_f\ll_\epsilon N^{2+\epsilon}\) is equivalent to \(A^{-1}\ll_\epsilon N^{1+\epsilon}\), and thus to \(H\ll_\epsilon N^{6+\epsilon}\) for optimal semistable curves. To absorb the \(\log(2H)\) in the reverse direction first use \(H^{1/6}/\log(2H)\gg_\eta H^{1/6-\eta}\), then take arbitrarily small \(\eta\). Equivalently \(h_F\le(1/2+\epsilon)\log N+O_\epsilon(1)\). This version quantifies the exact exponent at issue; the weaker conjecture \(\log m_f\ll\log N\) leaves its coefficient unspecified.

The same area bound transports to every rational curve in the isogeny class. A minimal-degree rational isogeny between two isogenous elliptic curves has cyclic kernel, since a noncyclic kernel contains a full multiplication kernel. Mazur–Kenku bounds that cyclic degree \(d\le163\). If \(\psi^*\omega'=t\omega\), integrality for the isogeny and its dual gives \(t\in\mathbb Z,\ t\mid d\) up to sign; \(d A(E')=t^2 A(E)\). Both area ratios are therefore at most 163. All the inverse-area and all-\(\epsilon\) height conclusions transport with uniform constants. [Isogeny and height comparison](https://arxiv.org/pdf/1705.09251#page=15)

For \(a+b=c\), coprime and positive with \(16\mid abc\), choose signs so \(A_0+B_0=C_0,\ A_0\equiv-1\bmod4,\ 16\mid B_0\). The minimal coefficients are \([1,(B_0-A_0-1)/4,0,-A_0B_0/16,0]\). They give
\[
 D=(abc)^2/256,\quad c_4=c^2-ab,\quad
 H=c_4^3,\quad 3c^2/4\le c_4\le c^2,\quad
 N=\operatorname{rad}(D),\quad N\le R\le2N.
\]
At every divisor of \(D\), \(c_4\) is a unit, which proves minimality and multiplicative reduction there. Since \(D>0\), \(c_4^3=c_6^2+1728D\), proving the asserted maximum. In particular \(A^{-1}\asymp c/y\), with \(y\ll\log(2c)\). More explicitly \(A_{\min}\ge\pi/(2c)\): in the integral, pre-minimization equation the three roots have absolute value at most \(c\). On \(|x|\le c\), \(|4x(x-A_0)(x+B_0)|\le16c^3\), giving raw area at least \(\pi/(8c)\); the minimal differential is twice the raw one. This proves the bound with its constant.

It follows already that the sharp degree conjecture **restricted** to these Frey forms is equivalent to qualitative abc on \(16\mid abc\). Two elementary extensions make the scope precise.

1. Restricted qualitative abc implies full qualitative abc. Take the two odd members \(u\le v\) of an arbitrary primitive triple and discard the trivial equal case. They are coprime and \(v\ge c/2\). Apply the restricted inequality to
   \[
     u^4+(v^4-u^4)=v^4 .
   \]
   The even term is divisible by 16. One of \(v-u,v+u\) is the original even member, and the other is at most \(2c\), while \(v^2+u^2\le2c^2\). The new radical is at most \(4Rc^3\). Thus \(c^{1-3\delta}\ll_\delta R^{1+\delta}\) for \(0<\delta<1/3\). Letting \(\delta\) decrease proves every exponent \(1+\epsilon\). This gives a concrete congruence-restriction argument.
2. Full qualitative abc implies modified Szpiro for all semistable \(W/\mathbb Q\). Apply it to the primitive absolute-value relation obtained from \(c_4^3-c_6^2=1728\Delta\), sorting by size. The common divisor divides 1728: at \(p\mid\Delta\), \(c_4\) is a unit, and elsewhere the common valuation is at most \(v_p(1728)\). The radical is at most \(6N|c_4c_6|\), with \(|c_4c_6|\le H^{5/6}\). Hence \(H^{(1-5\delta)/6}\ll_\delta N^{1+\delta}\). The cases \(c_4c_6=0\) have bounded invariants by semistability and the same discriminant relation. Letting \(\delta\to0\) gives \(H\ll_\epsilon N^{6+\epsilon}\).

These proofs distinguish two assertions about circularity. The analytic identity makes a **sharp degree bound** equivalent to the required height bound. A future proof of a small integral Hecke separator could therefore prove abc without assuming it. Substituting a conjectural period lower bound into Shimura's formula would assume an equivalent statement. The known unconditional Hecke bound in §4 has a substantially larger exponent.

## 6. Literal archive declarations and their arrows

The verifier reads the \(346624\)-byte TAR in memory, checks SHA-256 **fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8**, and compares all 41 distinct regular-member paths and bytes with their Git blobs at the full pin and their working copies. The directory entry is additional. The four declarations below end in a statement theorem with a released proof placeholder. The following bindings are mathematical implications between their written predicates.

| Archive declaration | Literal content and implication established here |
|---|---|
| AbcInequalityRationals | For every natural \(n\), \(c\le K_n R^{1+1/(n+1)}\) for all primitive positive triples, \(K_n=\mathrm{tower}(3,12n+90)\). Choosing \(n\) for a given \(\epsilon\) proves qualitative abc, hence the semistable degree bound. The converse qualitative proof supplies no such \(K_n\). [Lines 15–18](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18) · [Lines 28–49](../../statements_only/statements_only/AbcInequalityRationals.lean#L28-L49) |
| SzpiroConjecture | The rational clause quantifies over every globally minimal integral \(W\) with nonzero discriminant, and bounds \(H(W)\le B^{12}\). With \(\delta=1/(n+6)\), \(K=K_{n+5}\), \(B=6[K(36N)^{1+\delta}]^{1/(2(1-5\delta))}\). The conductor exponent in \(B^{12}\) is \(6(1+\delta)/(1-5\delta)\to6\). The full Statement also requires a number-field discriminant estimate with \(7\,\mathrm{sharpConstant}(d,36m+40)+72\), and computability of that specified function. [Constants and field claim](../../statements_only/statements_only/SzpiroConjecture.lean#L76-L89) · [Rational and full statements](../../statements_only/statements_only/SzpiroConjecture.lean#L170-L193) |
| SzpiroConjectureSharp | Its rational conjunction also bounds \(-\tfrac12\log A\le\log B\) and, for every \(k\ge1\), the Tamagawa product by \((2k)^{2^k}B^{12/k}\). The field conjunction has distinct discriminant, \(j\)-height and generalized height bounds with the prescribed \(7\cdot2^{2^{(d+3)!^{160}(36m+42)^2}}+72\), where the factorial is taken before the 160th power. [Field predicates](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L101-L130) · [Exact constant and conjunction](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L235-L253) |
| HeightConjecture | The common test bound has slope \(g/2+1/(n+1)\) against normalized bad-prime and base-discriminant logarithms. StableHeightWith and StableNeronHeightWith use \(\mathrm{ack}\ 28\ (g+n+d+5)\) and quantify over number fields, abelian varieties, and models. There are also DegreeIsStable, SlopeSharp and AllVarietiesOccurInFamilies clauses. The elliptic area comparison here identifies only an archimedean elliptic term; it does not construct the general Néron-model multiplier or the existential sharpness families. [Quantifiers](../../statements_only/statements_only/HeightConjecture.lean#L216-L236) · [Conjunction](../../statements_only/statements_only/HeightConjecture.lean#L279-L310) |

**Conductor convention in the rational specialization.** The archive takes the infimum of natural \(f\)'s for which an integral local model of some listed type has \(f+\#\mathrm{components}=v_p(\Delta)+1\). For good reduction a minimal good model realizes \(f=0\). For multiplicative reduction a minimal \(I_d\) model realizes \(f=1\). To see that the archive cannot choose \(f=0\) there, observe that a minimal multiplicative model has unit \(c_4\); the cusp and starred coefficient conditions force \(p\mid c_4\). A nonminimal integral model has \(v_p(\Delta)\ge d+12\), excluding \(f=0\) for the fixed additive types with at most nine components. For \(I_m^*\), its coefficient orders imply \(v(b_2)\ge1,\ v(b_4)\ge\lfloor(m+5)/2\rfloor,\ v(b_6)\ge m+3,\ v(b_8)\ge m+4\), also for \(m=0\) under its separate orders. The discriminant polynomial gives \(v(\Delta)\ge m+6\). The component count is \(m+5\), hence \(f\ge2\). The nonminimal model cannot be good or of multiplicative Tate form with unit \(c_4\). This proves agreement with the squarefree conductor used above, including at 2 and 3. [Local type tests and conductor](../../statements_only/statements_only/SzpiroConjecture.lean#L105-L160)

**A constant-preserving forward specialization.** Assume the literal rational abc statement. For a semistable minimal Frey model the same \(n+5\) in that statement gives \(c\le K(2N)^{1+\delta}\le B^2\). Thus \(H=c_4^3\le c^6\le B^{12}\). The explicit disk estimate in §5 gives \(A^{-1}\le 2c/\pi\le B^2\), proving the literal sharp height clause on the same models. At a semistable bad prime the archive subgroup is the points reducing to the nonsingular locus, including the points reducing to infinity; its closure is itself. Its index is at most \(v_p(D)\). Hence the product is bounded by the divisor function of \(D\). For \(p\ge2^k\), \(e+1\le p^{e/k}\); for \(p<2^k\), writing \(e=kt+r\) gives \(e+1\le k(t+1)\le k\,p^{e/k}\). Multiplication yields \(\tau(D)\le (2k)^{2^k}D^{1/k}\le(2k)^{2^k}B^{12/k}\). This proves all three rational clauses with the **actual constants** on this Frey subfamily. Conversely either archive rational Szpiro clause supplies \(H\ll_\epsilon N^{6+\epsilon}\) there, hence the qualitative rational abc statement by §5. No argument here recovers its tower from an unspecified asymptotic constant. [Archive local index](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L232)

**Explicit reverse loss.** An archive rational Szpiro clause at index \(n\) gives \(c\le C_n R^E\) on the Frey family, where \(E=(n+7)/(n+1)\) and \(C_n=24\sqrt3\,36^E K_{n+5}^{(n+6)/(n+1)}\). This follows from \(3c^2/4\le c_4\le B^4\). In the fourth-power reduction \(c^4/16\le C_n(4Rc^3)^E\). For a target index \(m\), take \(n=24m+41\). Then \(E/(4-3E)=1+1/(m+1)\), with the explicit prefactor \((16\,4^E C_n)^{(n+1)/(n-17)}\). This derivation uses \(K_{24m+46}\) and gives no bound by the requested \(K_m\). The exponent loss and the constant loss can be inspected separately.

## List A · Technical uncertainties and open questions

1. Prove a uniform bound \(m_f\ll_\epsilon N^{2+\epsilon}\) on semistable Frey eigenlines. The exact period comparison and the finite lattice certificates leave this open. No non-circular lattice proof at that exponent is obtained here.
2. Bound the odd and 2-primary parts jointly in a growing family. The sample rejects determination by conductor and Szpiro ratio; it does not distinguish asymptotic power laws with constants or exceptions.
3. Determine the maximal-order prime-ideal depths and ramification for the nonrational partners. The proved order homomorphisms and pairwise branch indices leave room for additional congruences invisible to the individual Brandt intersections. Assigning a canonical independent prime power to every partner would require a different invariant; the pairwise least common multiple already fails.
4. A converse to the *specified* abc tower, the full number-field Szpiro statements and the higher-dimensional HeightConjecture conjunction remain outside the proved arrows.

## List B · High-impact claims for independent audit

1. All ten squarefree rows have the displayed two Smith groups, Hecke orders and Brandt correction. The full order at level 54 gives 6 against geometric degree 2. The semistable equality \(r_f=m_f\) follows at every prime from the elliptic \(\Gamma_0\) theorem.
2. The 39-, 82- and 120-dimensional orbits have pair indices \(118,\ 256,\ 328/280\) respectively, where the last two values are on the two different Frey lines. The 120-dimensional orbit supplies all three odd primes at the matched level. Every residual representation in the four-prime table is absolutely irreducible.
3. The 3-old partner at 19418 is rational, and the \(3^2\) at 32766 involves both a rational and a degree-54 newform. At 171798 the extra dyadic factor appears inside the common signed newspace. The all-sign table exhausts individual positive Brandt intersections.
4. For the path example \(v_3(D_n)=v_3(n+1)\); its norm-one gluing vector excludes the standard cuspidal Brandt realization. Proven height estimates exclude exponential growth in the full lower rank on the Frey family.
5. The exact area identity, the bad-prime cancellation, the unbounded Frey shape ratio, and the fourth-power restriction argument yield the qualitative equivalence in §5. The literal archive constants give the explicit forward specialization in §6; the sharper universal conjectures remain open.

Reproduce the main tables with the standalone verifier’s **--selftest** mode. Its **--stage census** mode verifies all 96 signs individually. Both run with offline SymPy and exact integer or rational arithmetic. [Verifier](../checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py)

### Verification receipt

The combined offline run with **--selftest --all-signs** exited 0 in **207.807 s**. Main certificates took **68.683 s**, the exhaustive sign census and single-sign releases **139.078 s**, and all ten mutation controls fired. The live wiki math validator exited 0 after publication. Its output was restricted to status under the authorized internal source-line-count exception. Arithmetic inputs and wiki tools matched the pin while the shared branch advanced during the run. The selected triple and optimal-model sources are explicit in §§1–2; the two sealed curves were excluded. The three artifacts remained untracked at handoff.
