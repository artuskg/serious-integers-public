# Wave 17 · Where the Frey modular degree sits in the Brandt lattice

## Executive summary

At level 131070 the modular degree is \(2^{21}\cdot3\). The old/new gluing visible to the Frey line contributes \(2^7\), the other newforms contribute \(2^{10}\) in the integral new lattice, and the component correction contributes \(2^4\cdot3\). At level 2730 the corresponding dyadic exponents are \(6,2,5\). Both mechanisms grow on these examples. At the two matched curves of level 171798 the old/new index is **32 for both**. The new-to-new indices are \(2^6\cdot41\) and \(2^7\cdot5\cdot7\), and both component corrections are 4. This accounts for the extra factor of two and every odd prime in the matched degrees.

The odd factor 3 at level 58254 is visible on the primitive lower newspace at level 19418. The factor 59 at 58254 and the factor \(3^2\) at 32766 survive inside the newspace. The factors 3 at 2046 and 131070, 5 at 32766, and 7 at 58254 enter through the component correction. At level 510 each individual proper lower divisor has gluing index 1, yet their sum has index 4. A product of individual Ribet factors cannot give this branch index.

The literal projection in the question satisfies \(P_{\rm new}v_f=v_f\) and has denominator 1 on that vector, including modulo the saturated old lattice. The nontrivial index below measures how the eigenline projector acts on **all integral vectors** before and after restriction to the newspace. The whole-newspace projector has a third, generally much larger, denominator. All nine rows were computed on the full integral character lattices at 2. Across the nine rows the code checks all 99 proper-divisor cases, all 99 nonempty subsets of maximal lower levels, and 3516 ordered degeneracy Gram blocks.

**Sources and custody.** Arithmetic inputs are pinned to `904c497ac844b3982910fa622b30a5dafd3f1121`, the Brandt infrastructure to `02e4a64ec062c0b3ddf32805e8c94a6e88021fcf`, and Wiki v19 to `7e43a11e90ebb9026911786c1a0a47339ca63f90`. All 41 regular Lean members match the archive, pinned blobs and working files byte for byte. The archive is 346624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The fixed external arithmetic inputs are the nine optimal geometric component orders in the previous certified comparison. The eigenvectors, trace maps, Gram blocks and integral indices are reconstructed. The run used neither the sealed H1 examples nor a W17-6P3 output. [Brandt comparison §4.1](astra_w17_wild_mason_and_frey_rival3p.md#L267-L292) · [Component assignments](../checks/webui_audit_w4_01_02_carbon_check.py#L1158-L1176) · [Verifier](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py)

## Gate C strength ledger

| Statement | Logical strength | Consequence for the target |
|---|---|---|
| Exact filtration, Gram bound, nine factorizations and individual lower-level witnesses | ZFC \(\Rightarrow\) stated lattice theorems and finite certificates | Identifies which integral factors require upper bounds. |
| Prime-degree Gram identities and the Ramanujan bound alone force polynomial branch gluing | Refuted for the integral lattice class in §6 | A fixed added prime and lower rank \(n\) admit visible gluing greater than \(3^n\). Arithmetic restrictions on actual Brandt lattices remain available. |
| `ANCHOR-AXD` | Full semistable \(m_f\ll_\epsilon N^{2+\epsilon}\) \(\Longleftrightarrow\) `ABC-QUAL-FREY` in the Wave 1 comparison on \(16\mid abc\) | Open. The equivalence uses the comparison inputs M1–M5. |
| `AXD-DYADIC` | `ANCHOR-AXD` \(\Rightarrow\) its dyadic restriction. B117 identifies this restriction with \((k-2)\mathcal U_2\ll_\epsilon N_k^{2+\epsilon}\). | The nine finite identities and the formal budget identity supply no uniform exponent. Controlling \(v_2(m_f)\) alone leaves the odd part of \(m_f\) uncontrolled. |
| `ABC-QUAL-FREY` and the archive | The prescribed archive abc inequality implies the qualitative inequality on this family. | The finite calculations supply neither the archive tower constant nor a common foundation for all 41 statements. |

**Foundational Leverage.** The same integral pairing measures the loss under degeneracy from lower conductor and the denominator on the Frey eigenline, locating both inside the modular-degree term of the semistable abc height comparison. [Strength ledger](../../STRENGTH_LEDGER.md#L15-L31) · [Wave 1, §5](../wave-01/front2_fable.md#L204-L221) · [B117](../wave-04/webui_audit_w4_01_02_carbon.md#L94-L100) · [Archive abc](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49)

## 1. Exact filtration for a primitive integral eigenline

Let \(V_M\) be the Hurwitz–Brandt vertices at odd squarefree \(M=N/2\), with projective stabilizer orders \(w_i\). Write \(L_M=\mathbb Z^{V_M}\), \(X=\ker(\sum:L_M\to\mathbb Z)\), and \(b(x,y)=\sum w_i x_i y_i\). For a collection of proper divisors take all degeneracy images from those levels and let \(O\) be the intersection of their rational span with \(X\). Put \(K=X\cap O^\perp\). With all proper divisors this is the integral new lattice. The two maximal-level traces at each \(q\mid M\) already define it, by composition of degeneracy maps.

For primitive \(v=v_f\in K\) define \(b_v(x)=b(v,x)\), \(U=b(v,v)\), \(b_v(X)=g\mathbb Z\), and \(b_v(K)=h\mathbb Z\), with positive generators. In particular \(g\mid h\mid U\). The rank-one projector is \(e_f(x)=b_v(x)v/U\). Primitivity holds in both lattices. Consequently

\[
 r_{\rm full}=U/g,\qquad r_{\rm new}=U/h,\qquad
 r_{\rm old/new}=h/g,\qquad
 0\longrightarrow h\mathbb Z/U\mathbb Z\longrightarrow
 g\mathbb Z/U\mathbb Z\longrightarrow g\mathbb Z/h\mathbb Z\longrightarrow0 .
\]

Indeed the first two denominators follow by evaluating the projector on an entire lattice. The old quotient is \(X/(K+(X\cap\ker b_v))\), and the new quotient is \(K/(\mathbb Zv+(K\cap\ker b_v))\). This gives both indices even when the raw sum of degeneracy images has a saturation defect. It also makes \(r_{\rm old/new}\) a quotient order of the whole gluing group \(X/(O+K)\).

In the discriminant-two optimal quotient comparison \(m_f=c_{2,\rm opt}U/g^2\). Thus \(U=g\,r_{\rm old/new}r_{\rm new}\) and \(m_f=(c_{2,\rm opt}/g)\,r_{\rm old/new}r_{\rm new}\). The factor \(c_{2,\rm opt}/g\) is integral in all nine rows. These formulas specify the integral realization. Classical integral homology has its own old/new filtration and total projector denominator \(m_f\). For instance the Brandt denominator at 510 is 8 while \(m_f=128\). [Optimal quotient and monodromy pairing](../wave-04/webui_audit_w4_01_02_carbon.md#L78-L99) · [Earlier classical homology filtration](../wave-02/brief1_frey_dyadic_astra.md#L12-L30)

## 2. The nine decompositions

Here \(o\) denotes \(1507+32=1539\) and \(r\) denotes \(11+2592=2603\). The rank is \({\rm rk}\,K\). Giving \(U,g,h,c_{2,\rm opt}\) permits direct reconstruction of every integer in the table.

| \(k\) or curve | \(N\) | vertices | rank | \(U\) | \(g\) | \(h\) | \(c_{2,\rm opt}\) | \(r_{\rm old/new}\) | \(r_{\rm new}\) | \(c_{2,\rm opt}/g\) | \(m_f\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 42 | 4 | 1 | 8 | 4 | 8 | 8 | 2 | 1 | 2 | 4 |
| 4 | 510 | 36 | 9 | 8 | 1 | 4 | 16 | 4 | 2 | 16 | 128 |
| 5 | 2046 | 128 | 49 | 256 | 2 | 32 | 24 | 16 | 8 | \(2^2\cdot3\) | 1536 |
| 6 | 2730 | 224 | 47 | 256 | 1 | 64 | 32 | 64 | 4 | 32 | 8192 |
| 7 | 32766 | 1880 | 881 | 36864 | 2 | 32 | 40 | 16 | \(2^7\cdot3^2\) | \(2^2\cdot5\) | 368640 |
| 8 | 131070 | 9288 | 2735 | 131072 | 1 | 128 | 48 | 128 | \(2^{10}\) | \(2^4\cdot3\) | 6291456 |
| 9 | 58254 | 3952 | 1295 | 181248 | 1 | 192 | 56 | \(2^6\cdot3\) | \(2^4\cdot59\) | \(2^3\cdot7\) | 10149888 |
| \(o\) | 171798 | 11040 | 4079 | 83968 | 1 | 32 | 4 | 32 | \(2^6\cdot41\) | 4 | 335872 |
| \(r\) | 171798 | 11040 | 4079 | 143360 | 1 | 32 | 4 | 32 | \(2^7\cdot5\cdot7\) | 4 | 573440 |

| \(k\) or curve | \(v_2(r_{\rm old/new})+v_2(r_{\rm new})+v_2(c/g)=v_2(m_f)\) | Odd old/new | Odd new-to-new | Odd component | Odd degree |
|---|---|---:|---:|---:|---:|
| 3 | \(1+0+1=2\) | 1 | 1 | 1 | 1 |
| 4 | \(2+1+4=7\) | 1 | 1 | 1 | 1 |
| 5 | \(4+3+2=9\) | 1 | 1 | 3 | 3 |
| 6 | \(6+2+5=13\) | 1 | 1 | 1 | 1 |
| 7 | \(4+7+2=13\) | 1 | \(3^2\) | 5 | 45 |
| 8 | \(7+10+4=21\) | 1 | 1 | 3 | 3 |
| 9 | \(6+4+3=13\) | 3 | 59 | 7 | 1239 |
| \(o\) | \(5+6+2=13\) | 1 | 41 | 1 | 41 |
| \(r\) | \(5+7+2=14\) | 1 | \(5\cdot7\) | 1 | 35 |

For \(k=6\) and \(k=7\) the same dyadic degree exponent 13 has different sources. The new-to-new indices at 131070 and at both matched curves contain more powers of two than the corresponding old/new indices. The matched curves have the same \(W_p\) signs at **every** bad prime, the same \(c,g,h\) and the same nonsplit \(I_2\) local data at 2. The change of new index accounts for the full degree ratio \(70/41\). The sample gives no monotonicity law in \(k\) or in the number of primes of \(M\). [Matched local data](astra_w17_wild_mason_and_frey_rival3p.md#L285-L292)

A prime dividing \(r_{\rm new}\) forces the residual Hecke character of \(f\) to occur on another characteristic-zero new constituent after reduction at a prime above it. In fact, if every other constituent had a different residual character, the factor for \(f\) in the finite Hecke algebra completed at \(\ell\) would be cut out by an integral idempotent, by the decomposition into its local factors. Multiplicity one on the rational eigenline identifies that idempotent with \(e_f\) on \(K\), contradicting its denominator. The exponent of the lattice quotient can accumulate across constituents. It does not assert one pairwise strong congruence of that exponent. In particular the residual Frey representation at 2 is reducible.

## 3. Which proper levels contribute

For a single \(D=M'\mid M\), let \(I(D)=[b_v(X):b_v(\ker A_D)]\), hence \(I(D)=h_D/g\). The matrix \(A_D\) consists of **all** \(2^{\omega(M/D)}\) oriented traces to level \(2D\). For a union of lower spaces stack the corresponding matrices. The following are all the single-divisor exceptions to \(I(D)=1\). The prime lists specify the complete divisor set in each row.

| \(k\) or curve | Primes of \(M\) in increasing order | All proper \(D\) with \(I(D)>1\), written \(D\mapsto I(D)\) | Index from all proper divisors |
|---|---|---|---:|
| 3 | 3, 7 | \(7\mapsto2\) | 2 |
| 4 | 3, 5, 17 | none | 4 |
| 5 | 3, 11, 31 | none | 16 |
| 6 | 3, 5, 7, 13 | \(455\mapsto2\) | 64 |
| 7 | 3, 43, 127 | none | 16 |
| 8 | 3, 5, 17, 257 | none | 128 |
| 9 | 3, 7, 19, 73 | \(9709\mapsto3\) | 192 |
| \(o\) | 3, 11, 19, 137 | \(28633\mapsto4\) | 32 |
| \(r\) | 3, 11, 19, 137 | \(28633\mapsto16\) | 32 |

The next table gives all intermediate unions of maximal lower levels. Number the primes in the preceding row from 1 in increasing order. A pair \(ij\) selects the **sum** of the old images from \(M/q_i\) and \(M/q_j\). For four primes the pair order is \(12,13,14,23,24,34\) and the triple order is \(123,124,134,234\). For three primes the pair order is \(12,13,23\). Singletons and the full union are above.

| \(k\) or curve | Pair indices | Triple indices for four primes |
|---|---|---|
| 4 | 4, 2, 2 | |
| 5 | 8, 4, 4 | |
| 6 | 8, 16, 8, 4, 4, 4 | 32, 32, 32, 16 |
| 7 | 8, 4, 4 | |
| 8 | 16, 8, 4, 8, 4, 4 | 64, 16, 16, 16 |
| 9 | 12, 24, 12, 4, 8, 4 | 48, 48, 48, 16 |
| \(o\) | 8, 16, 8, 2, 4, 2 | 16, 16, 16, 4 |
| \(r\) | 16, 16, 16, 2, 2, 4 | 16, 16, 16, 4 |

Already at 510 the two lower odd levels 85 and 51 give the full 4 together. At 131070 all four maximal lower spaces are required to reach 128. This gives a precise answer to individual-prime attribution even where an allocation of one factor to each divisor is impossible.

### Lower-level Hecke witnesses

Write \(\pi,\pi W_q\) for the two traces to \(D=M/q\). The full vertex set is the edge set of the bipartite graph with these two endpoints. On edge \(i\) put \(t_i=(w_iv_i-w_0v_0)/g\). Integrate the equation \(t_i=u_{\pi i}-z_{\pi W_q i}\) on a spanning tree. The gcd of its residuals on all edges is exactly \(I(D)\), since integral fundamental cycles generate the trace kernel. Connectivity is checked in each instance. Modulo \(I(D)>1\) the potential identity holds on every edge. The left potential has exact additive order \(I(D)\) modulo constants.

In the quotient by constants, applying \(W_q\) forces \(z=-s u\) for \(s=W_q(f)=-a_q(f)\), since kernels of the two-vertex potential map on a connected graph consist of common constants. Apply the weighted adjoint of the first degeneracy to the identity. The two Gram blocks give \((q+1)u+sT_q^t u=0\), hence \(T_q^t u=a_q(f)(q+1)u\). For a good prime \(\ell\) the traces commute with \(T_\ell\), and the same uniqueness gives \(T_\ell^t u=a_\ell(f)u\) modulo constants. The checker tests the lowering prime and five good primes directly. It applies when the omitted level prime and the coefficient prime are both 3.

| \(N\) | Lower level \(2D\) | Integral potential modulus | Lower \(T_3\) eigenvalue modulo that modulus | Order on the primitive new lattice at \(2D\) |
|---:|---:|---:|---:|---:|
| 42 | 14 | 2 | \(-4\) | 2 |
| 2730 | 910 | 2 | \(-4\) | 1 |
| 58254 | 19418 | 3 | \(-4\) | 3 |
| 171798 \(o\) | 57266 | 4 | \(+4\) | 1 |
| 171798 \(r\) | 57266 | 16 | \(+4\) | 4 |

In these five cases the potential vanishes on the degeneracy images of the primitive lattices of every **strictly smaller** divisor of \(D\). This was checked on every orientation via weighted transfer. Where the table gives order 1 on the primitive lattice at \(2D\) as well, the detected functional measures gluing among the lower constituents. For 19418 its order 3 on the primitive new lattice proves an actual lower-new residual eigensystem with \(a_3\equiv-4\pmod3\). Indeed the nonzero eigenfunctional defines a mod-3 character of the integral Hecke order on the primitive space. That finite torsion-free order embeds in a product of characteristic-zero coefficient fields, whose integer rings are integral over it, so a prime over the character lifts to one of those fields. For the order 16 witness at 57266 the primitive restriction has order 4. Lifting a particular characteristic-zero eigenform to the entire modulus 16 would require additional evidence.

### Local Euler tests on primitive lower spaces

For \(N\le2730\) the following entries are \(D\mapsto e\), the greatest integer such that a primitive vector in the lower new lattice modulo \(2^e\) can satisfy **all** equations \((T_q-a_q(f)(q+1))x=0\) for \(q\mid M/D\). Zero means absence of even a mod-2 solution. Only divisors of positive primitive rank are listed. The checker constructs a 2-integral basis for the saturated kernel, stacks these operators and computes the largest 2-adic Smith exponent. Every elementary divisor is resolved strictly below the working precision of 24 bits. These are exact local necessary tests for such eigenvectors. They impose no good-prime equations.

| \(N\) | \(D\mapsto e\) |
|---:|---|
| 42 | \(7\mapsto1\) |
| 510 | \(15\mapsto2,\ 17\mapsto1,\ 51\mapsto3,\ 85\mapsto3\) |
| 2046 | \(31\mapsto3,\ 33\mapsto6,\ 93\mapsto7,\ 341\mapsto7\) |
| 2730 | \(7\mapsto1,\ 13\mapsto0,\ 15\mapsto2,\ 21\mapsto3,\ 35\mapsto2,\ 39\mapsto2,\ 65\mapsto3,\ 91\mapsto2,\ 105\mapsto5,\ 195\mapsto5,\ 273\mapsto6,\ 455\mapsto5\) |

At level 42 the unique lower form of level 14 has \(a_3=-2\), giving \(4+a_3=2\). At 510 the unique lower form of level 30 has \(a_{17}=6\), giving \(18-a_{17}=12\), yet the Frey branch index for that divisor is 1. This explicit counterexample disproves sufficiency of the local Ribet factor even for a rational lower eigenform.

## 4. The degeneracy Gram theorem and the branch index

**Theorem.** For odd squarefree levels \(D\mid M\), put \(S=\{q:q\mid M/D\}\). The two maps for each \(q\) are defined on Hurwitz unit orbits of \(\prod_{p\mid M}\mathbb P^1(\mathbb F_p)\). The trace forgets the \(q\)-coordinate. The other trace first reverses the \(q\)-isogeny by \(W_q\). The upward degeneracies are their adjoints for \(b\). On a single lower Hecke eigenvector \(z\) of norm \(B=b(z,z)\), with real eigenvalues \(a_q\) under the chosen embedding, the Gram matrix of the \(2^{|S|}\) lifts is
\[
 B\bigotimes_{q\in S}\begin{pmatrix}q+1&a_q\\ a_q&q+1\end{pmatrix}.
\]
For \(t=|S|\ge1\), its determinant is \(B^{2^t}\prod_{q\in S}((q+1)^2-a_q^2)^{2^{t-1}}\). The sign eigenvalues of the normalized Gram matrix are \(\prod_{q\in S}(q+1-\epsilon_q a_q)\), \(\epsilon_q=\pm1\). For a coefficient field the conjugate blocks must be included when returning to the rational lattice.

**Proof.** For a forgetful map \(\pi\), the coefficient of \(e_i\) in \(\pi^\dagger e_j\) is \(w_j/w_i\) when \(\pi i=j\), and zero elsewhere. Stabilizers give this integral multiplicity and the orbit–stabilizer formula gives \(\pi\pi^\dagger=(q+1)I\). For \(\pi W_q\pi^\dagger\), the \(q+1\) lines in the fibre are the kernels of the norm-\(q\) Hurwitz classes modulo left units. Reversing their isogenies and forgetting the chosen line counts precisely the neighbours in \(T_q\), with stabilizer multiplicity. At distinct primes coordinate forgetting and isogeny reversal commute in the two possible orders. Thus the block for orientations \(I,J\subset S\) is \(\prod_{q\notin I\triangle J}(q+1)\prod_{q\in I\triangle J}T_q\), the products running over \(S\). Restrict to \(z\) and diagonalize the two-by-two blocks. The change from the two degeneracies to their sum and difference has determinant \(-2\), which explains the care required with signs at 2. In the numerical checks every such block for every proper \(D\) is tested on the full vertex module by its relative orientation. [Hurwitz and Brandt operators](../checks/webui_audit_w6_01_04_carbon_check.py#L674-L939) · [Tensor certificate](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L663-L695)

**Exact branch formula.** Stack the trace matrices \(A\) with columns indexed by the top vertices, and put \(\beta=(w_i v_i)_i\). One trace family already enforces degree zero on its kernel. Conversely, on \(X\), orthogonality to the upward image of lower degree-zero divisors forces a trace in the mass line \(\mathbb Q(1/w_j)_j\). It also has degree zero, hence vanishes. Thus \(K=\ker_{\mathbb Z}A\). For rank \(\rho=\operatorname{rk}_{\mathbb Q}A\), let \(\Delta_j\) denote the gcd of all \(j\)-minors, with \(\Delta_0=1\). Then
\[
 \boxed{\quad
 r_{\rm old/new}(f)=
 \frac{\Delta_{\rho+1}\!\begin{pmatrix} A\\ \beta\end{pmatrix}}
 {g\,\Delta_{\rho}(A)},\qquad
 r_{\rm new}(f)=\frac{U}{g\,r_{\rm old/new}(f)} .
 \quad}
\]
In Smith coordinates for \(A\), the nonzero \((\rho+1)\)-minors are its determinantal divisor times the entries of the transformed \(\beta\) on the free kernel. Unimodular row and column transformations preserve determinantal divisors. This proves the identity, including both odd and dyadic valuations. It exhibits the additional input beyond the old Gram determinant explicitly.

**Unconditional upper bound.** At one added prime let \(\delta=(\pi^\dagger,W_q\pi^\dagger)\) on \(X_{M/q}^2\), \(G_q=\delta^\dagger\delta\), and \(e_q=\exp\operatorname{coker}G_q\) on that lattice. Use 1 when its rank is zero. On the cuspidal space the local eigenvalues are nonzero by \(|a_q|\le2\sqrt q<q+1\). Thus \(e_q\) is the least integer clearing \(G_q^{-1}\), and \(P_q=1-\delta G_q^{-1}\delta^\dagger\) projects onto the \(q\)-new subspace. The squarefree rational oldform decomposition is the tensor product of the two degeneracy choices at each missing prime. On each primitive constituent \(P_q\) is identity if \(q\) belongs to its conductor and zero otherwise. Hence the \(P_q\) commute. Let \(P_K=\prod P_q\) and let \(E_M\) be its least denominator on \(X\). Then
\[
 r_{\rm old/new}(f)\mid E_M=\exp\big(X/(O+K)\big)
 \mid \prod_{q\mid M} e_q,\qquad
 e_q\mid\left|\det\big((q+1)^2I-T_q^2\mid X_{M/q}\big)\right|.
\]
Indeed \(dP_KX\subset X\) is equivalent to \(dX\subset O+K\), by splitting each vector into its two orthogonal projections. The quotient from §1 gives the first divisibility. Multiplying cleared local projectors gives the second. Each last determinant is at most \((q+1)^{2\operatorname{rk}X_{M/q}}\) by the eigenvalue bound. These conclusions use no residual irreducibility or level-raising sufficiency hypothesis.

The verifier also multiplies the actual rational projectors on \(X\) at the four required small levels. It checks integrality of the scaled inverse Gram, the joint idempotent identity, its trace, its action on \(v_f\), and its exact denominator by entry gcd. In the local columns the order of the primes is increasing.

| \(N\) | \(e_q\) for the lower two-copy Gram | Least denominators of \(P_q\) on \(X\) | \(E_M\) | \(r_{\rm old/new}(f)\) |
|---:|---|---|---:|---:|
| 42 | 6, 1 | 2, 1 | 2 | 2 |
| 510 | 20160, 480, 48 | 3360, 480, 24 | 1680 | 4 |
| 2046 | 2946937612523520, 100227778560, 960 | 1473468806261760, 50113889280, 960 | 178473909158455680 | 16 |
| 2730 | 807206400, 47174400, 1270080, 34560 | 807206400, 47174400, 1270080, 34560 | 1037836800 | 64 |

For 42 the nontrivial Gram determinant is \(6\cdot2=12\), its cokernel exponent is 6, and the branch sees 2. At 2046 even the exact exponent of the whole old/new gluing group exceeds \(N^2\) by a factor greater than \(4\cdot10^{10}\), while this branch sees 16. This is a finite obstruction to substituting the whole exponent for the branch with constant one. The constants and exponents in an asymptotic bound require separate analysis. [Exact full-matrix calculation](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L706-L772)

## 5. What remains of the Axiom D budget

For any one of these branches the exact remaining allowance for \(r_{\rm new}\) after old gluing and the component correction is \(C_\epsilon N^\epsilon\) times
\[
 B_f=\frac{N^2}{(c_{2,\rm opt}/g)r_{\rm old/new}}.
\]
The successive \(B_f\) for \(k=3,\ldots,9\) are \(441,\ 65025/16,\ 348843/16,\ 1863225/512,\ 268402689/80,\ 1431612075/512,\ 40399149/128\). Both matched curves have \(B_f=7378638201/32\). These rationals give the finite budget for all primes at once.

For the whole dyadic family, B117 gives \(g\mid8\) and \(c_{2,\rm opt}=2^{2+j}(k-2)\) with \(-3\le j\le1\). Hence \((k-2)/16\le c_{2,\rm opt}/g\le8(k-2)\). In particular the correction satisfies \(c_{2,\rm opt}/g<4\sqrt{N_k}\). To see this, Bang–Zsigmondy supplies two distinct primes of orders \(k\) and \(2k\) for 2, except when one exponent is 6. Then \(N_k\ge2(k+1)(2k+1)>4k^2\). For the exceptional \(k=3,6\), \(42>4\cdot3^2\) and \(2730>4\cdot6^2\). The exact asymptotic obligation is consequently
\[
 (k-2)\,r_{\rm old/new}(f_k)\,r_{\rm new}(f_k)\ll_\epsilon N_k^{2+\epsilon}.
\]
The analogous odd identity is \((m_f)_{\rm odd}=(k-2)_{\rm odd}(r_{\rm old/new})_{\rm odd}(r_{\rm new})_{\rm odd}\). Neither the determinant theorem nor the nine computations give a fixed uniform conductor exponent for the actual Frey old factor. The theorem in §6 isolates the missing arithmetic input. [Uniform component and content results](../wave-04/webui_audit_w4_01_02_carbon.md#L76-L100) · [Primitive-prime divisor argument](../wave-04/webui_audit_w4_01_02_carbon.md#L124-L126)

## 6. A formal obstruction to a polynomial bound from the Gram identities

**Theorem.** In positive-definite integral lattices with two integral degeneracies of degree 4, integral adjoints, an isometric involution exchanging the two images, and a symmetric lower operator satisfying the Ramanujan bound at \(q=3\), the branch-visible old/new index can exceed \(3^n\) for lower rank \(n\). The new-to-new index can simultaneously equal 1.

**Construction.** Let \(T\) be the adjacency matrix of the path on \(n\) vertices (successive off-diagonal entries 1). The inequality \(|x^tTx|\le2x^tx\) gives \(|a|\le2<2\sqrt3\). On the old group \(O=\mathbb Z^{2n}\) take the Gram matrix \(G=\left(\begin{smallmatrix}4I&T\\T&4I\end{smallmatrix}\right)\). The two coordinate inclusions from the Euclidean lower lattice have the stated Gram. Set \(H=4I-T\), \(D_0=1,\ D_1=4,\ D_n=4D_{n-1}-D_{n-2}\). Expansion of \(\det H\) gives \(D=D_n>3^n\). The vector \(z=(D_{n-1},\ldots,D_0)^t\) satisfies \(Hz=De_1\) and has final entry 1.

Thus \(\eta=(z,-z)/D\) represents a class of exact order \(D\) in \(O^\#/O\), with \(G\eta=(e_1,-e_1)\) and \(b(\eta,\eta)=2D_{n-1}/D\). Adjoin an orthogonal vector \(f\) of norm \(u=D(D-2D_{n-1})>0\), and let
\[
 \Lambda=O+\mathbb Z f+\mathbb Z(\eta+f/D).
\]
The last generator pairs integrally with \(O,f\) and has norm 1. Swapping the old copies and sending \(f\) to \(-f\) is an integral isometry. Both adjoints are integral since all pairings with the coordinate copies are integral. Looking at the \(f\)-coefficient and at the order of \(\eta\bmod O\) gives \(\Lambda\cap O_{\mathbb Q}=O\) and \(\Lambda\cap\mathbb Q f=\mathbb Z f\). Finally \(b(f,\Lambda)=(u/D)\mathbb Z\), while \(b(f,\mathbb Z f)=u\mathbb Z\). The indices are \(D\) and 1 as asserted. The verifier also checks the corner cofactor, Gram norm and exponential-order identities for \(1\le n\le32\).

This excludes polynomial control in the added prime and lower rank from those axioms alone, even with a one-dimensional newspace. The construction is an abstract integral realization. A conductor bound for actual Frey forms can use arithmetic properties of the Brandt module or of the Frey eigenfunctional absent from this class. [Construction check](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L775-L793)

## 7. Integer certificates and replay

**Frey eigenlines.** The code reconstructs the class-number-one Hurwitz vertices, their weights, the Atkin–Lehner permutations and norm-prime neighbours. Point counts on the specified minimal models give the sign character and five good traces. In the signed rational chambers the dimensions are \(2,3,13,7,133,289,109,339,339\). An explicit combination of the five Hecke differences has corank one modulo 1000003. Rational reconstruction gives a primitive integer vector, checked against each good and bad Hecke equation on every vertex. This proves uniqueness in the prescribed chamber and identifies the line via modularity and its conductor. The vector, its hash, norm, content and conductor are checkpointed. [Eigenline calculation](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L118-L187)

**Saturation at 2.** Each incidence family partitions the top vertices. Equal sums over a whole family and the commuting two-prime marginal squares give exact signed dependencies between trace rows. Independent reductions of these dependencies bound the rational rank from above. A mod-2 pivot minor permits eliminating redundant raw rows. The code also checks the rank predicted by oldform multiplicities \(2^{\omega(M/D)}\) after removing the single Eisenstein line. When a combination of retained rows is even, divide it coordinatewise by 2. Add the resulting integral row if it increases rank modulo 2. Every row so obtained belongs to the rational trace span. When the independent reductions reach the proved rational upper rank, their span is the entire saturated row module over \(\mathbb Z_{(2)}\), by its odd pivot minor. For the nine full filtrations the raw and saturated ranks are respectively
\[
 (3,3),\ (25,27),\ (78,79),\ (167,177),\ (998,999),\
 (6543,6553),\ (2647,2657),\ (6950,6961),\ (6950,6961).
\]
Using the saturated basis, successively reduce and halve \(\beta\) modulo that span. The quotient of the integral covector lattice by the saturated span is the dual of \(\ker_{\mathbb Z}A\), since the kernel is primitive and every functional on it extends. The first nondivisible residue therefore gives \(v_2(h)\). The vector \(v\in K\) bounds \(h\) by \(U\). All operations on packed bit planes are integer additions, exact divisions or elementary operations over a finite field. [Rank certificates and dyadic content](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L221-L397)

**Odd primes.** Only primes dividing \(U\) can occur in \(h\). At an odd prime, averaging the Atkin–Lehner character over the elementary 2-group preserves the localized lattice. Since \(b_v\) has that character, its image on \(K\) is its image on the signed summand. The checker sums coefficients with signs and orbit multiplicities, then performs fraction-free elimination on the trace rows with unit pivots at the chosen prime. The resulting triangular basis spans the rational row space and has a unit pivot minor, so it spans its localization after saturation. Reducing the functional against it computes the required truncated content. At \(N\le2730\) another elimination on the full, unsymmetrized lattice recovers \(h=8,4,32,64\) independently. [Odd-prime calculation](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L399-L484)

**Mutation tests.** The seven negative controls reject an unsaturated binary rank, a signed-only dyadic calculation, omission of the component correction, substitution of the literal vector projection, a changed eigenvector entry, a wrong second degeneracy, and a modified checkpoint payload. For example at 510 the signed calculation gives \(h=8\), while the full new lattice gives \(h=4\). [Self-tests](../checks/astra_w17_axiomd_oldnew_vs_newnew_check.py#L800-L838)

## List A · Technical uncertainties and scope

1. **Uniform Frey size.** A conductor-exponent bound for the branch pairings on the actual dyadic family is open. The sharp residual allowance in §5 still contains \(r_{\rm old/new}(f_k)\).
2. **Integral realization and strong lifts.** The reported split belongs to \(X(2,M)\). Classical homology and the integral Hecke order have different denominators. A weak eigenfunctional modulo a prime power does not identify an individual characteristic-zero eigenform congruent to that entire power.
3. **Input boundary.** The optimal geometric component assignments come from the pinned comparison. The finite tables establish a connection with the semistable height comparison. The common theory of all 41 archive statements remains open.

## List B · High-impact load-bearing claims

1. **Exact old/new and new-to-new indices at all nine eigenlines.** The level-131070 exponents are \(7+10+4\). At 171798 the old indices agree and the entire difference survives in the newspace.
2. **Exact odd-prime attribution and collective gluing.** The old factor 3 at 58254 survives on primitive level 19418. The factor 59 is new. At 510 all individual indices are 1 and the union gives 4.
3. **Sharp group bound and Gram obstruction.** The determinant-divisor formula computes the branch index, the joint projector exponent bounds it, and fixed-prime Gram lattices admit exponential visible gluing at new rank one.

## Verification and SHA-256 receipts

From the repository root, run

```sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_axiomd_oldnew_vs_newnew_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_axiomd_oldnew_vs_newnew_check.py --resume --selftest
uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math
```

The default external checkpoint is locked and atomically replaced after each completed stage. Resume verifies the script, live custody, runtime and every stored result hash. A specific stage can be requested with `--stage`. Each mathematical stage has its own 15-second real-time `SIGALRM`.

Python 3.14.6 and SymPy 1.14.0 passed all 60 stages. The fresh timed stages totalled 24,677,703,002 ns. The longest, `projectors-6`, took 5,378,461,875 ns. Resume reopened custody in 1,319,054,958 ns and reused all 59 other records. Both runs returned the same result digest.

Verifier SHA-256 `77a1abf9334c2e67406c76ab1b5fbbdd537dccd1b670381775aca57c984ee703`. Combined result SHA-256 `d789fc5708f5bb068fd5455e07ae2cdbc672f5e1ae2f9edced38923d07ef80f6`. Each result digest covers canonical JSON with sorted keys and excludes runtime. The combined digest covers the sorted map from stage names to result digests.

| Stage | Fresh time (ns) | SHA-256 of result |
|---|---:|---|
| `custody` | 717645334 | `7f3aa8071c0972009c723311856a0aa706325002a3ad9bbd1efc56ffcee0c222` |
| `obstruction` | 126916 | `13c2c9249190b51989067a98cf88d93da190a6a78aa4e9ffdd40f05779f39ff8` |
| `line-3` | 22769417 | `973333f9589a519e0239e65c1ed785d9ee508c5986321464d91a65a71b688c4d` |
| `split-3` | 208875 | `a2188b4ff1e7af6e55d38888add41c83b0eca7ac8969ac5a3c0355c6aa251941` |
| `divisors-3` | 261209 | `d2b877a0069df8a0274a57c92eed435e11bca01869da678f49ec562274921112` |
| `gram-3` | 119166 | `cbca4671746a9ae7b8c3c7953cc48832ab78c1de99da7fc43da7606d9a5005a9` |
| `projectors-3` | 1344875 | `7790b527d07d0c715469f9aa2d20c79555d360b2bdfe4ff07bee5653405d3113` |
| `euler-3` | 62500 | `2d41d153bd656a82b81cd29e9a62aebe720a9b072406a9ef0fcd44f26ed03873` |
| `line-4` | 1669834 | `e28e377dcc1b9962036f36b3a1f475afc76c4943e99238da84128f9cb29357f6` |
| `split-4` | 502583 | `9481213fbf25deb00260296c11996ce275037fa29a386d1f49ec08c92094ee76` |
| `divisors-4` | 415166 | `78112899a229a701b1ee47349105e0000a254b03233da202fd660300eac3a465` |
| `joins2-4` | 409792 | `80cc3c8505a03e307ec43d8bccccb533ce3f489efa84c157559ae2dd73a7d430` |
| `gram-4` | 467750 | `5cca8f5d0546217008e6f0c84a64823d1dce4c8e03141710d96ef419e80f7325` |
| `projectors-4` | 17894208 | `88fa7696f46c25e14091842cc970a6d49f070286a7e0de6ea424ab35cbc6fa4c` |
| `euler-4` | 343625 | `2005c96166027f3a5eebd503d813d68936cd7366219e198b8a20497283ff460c` |
| `line-5` | 3919334 | `26d7201c6c3071f0e0f59642dec93d9a81a616d2ba7205b8451b5a4be6f52c5a` |
| `split-5` | 1035458 | `df4f80f117a52a3d0ada85e934b5b3ba61e45b326d08d6b533cfd6a61ffe08bf` |
| `divisors-5` | 1117875 | `18055418749503cb41838c2137d4c9b350871e3d8363098eddad5de52bd1428a` |
| `joins2-5` | 970584 | `41c38ccb11bae1c8259617937451153b9c96819855354852b0228dea0cff5ace` |
| `gram-5` | 1189583 | `9cacbc5a30c41e8ac5b5c6e4e35e457c9e186290bcdd64ac0faa887d182f0538` |
| `projectors-5` | 653111458 | `216b6ebc58e0646bbeaba3ee4f5a461547b11645fcfa714258460f2c8a4baddc` |
| `euler-5` | 1424208 | `632432dc95f66fc34686a4d8cb3000fc4290aa3770f3bff9e1f47b504bab8076` |
| `line-6` | 6337708 | `62067528a31a8da8ca66fd84130e4e01766036930133dc2dc0e9990f16400495` |
| `split-6` | 7772708 | `fc8cece9e5e81d8b633df400cd4531583f31da4fc82da29b873ad426ab04f670` |
| `divisors-6` | 7368125 | `192e285e153a80a362c797f8a8e989400b85d3c46cd4c7a027e7c510530b101d` |
| `joins2-6` | 3696250 | `04a8621cde3077f25ef27ae1bf78daca9063a4672891eec10a7cc7e8c0f1d9a1` |
| `joins3-6` | 6309000 | `895c4966c76347f083b136845faff5828b19d82378c0df4068b96fd10bb2a7a8` |
| `gram-6` | 5191625 | `df9b48b127551ba40cec66d1742e93296182ed0547bedd82e9d86dc00ed4064f` |
| `projectors-6` | 5378461875 | `11035d5ffac10b1010696222e5b8c59abc461daaa4ac47d7e9c19f6f59c8efeb` |
| `euler-6` | 6529000 | `fc3717a7d9a5101f25bb15a34ace7706f20b1d5901cb80753b808b8106f0dde5` |
| `line-7` | 1181641042 | `186d3444e4963960fc7d2756daf9bc47e78ea3656bcce91dd8968cf56bfc07b5` |
| `split-7` | 17651875 | `75f6d27f67ddb0da62a7b9864cb3d3a37b98d1911d0f9e22970164ff2d33b8f4` |
| `divisors-7` | 23688334 | `961611631884a618f6d5535d26d27dac0c5aade80370e60eb35c5751512df315` |
| `joins2-7` | 16111209 | `4b69746fe2027d03b6625c6ccbc0286ba7acb2f0f9c8f5c7f81248991a7132e6` |
| `gram-7` | 12071417 | `0365fbd9979263147d3b5c1aa766e952f0c936f36104364d5f15e675e20e3e02` |
| `line-8` | 1759358625 | `8e1909b9a779c42867d4bcd1e48e4d06465a6c250d052c56dd9771d0ccb0cddd` |
| `split-8` | 1932883542 | `1b0b71e66b3daa2d545d3a7b21a6e978a9efe501c9573a0b90f39e3fb77f4fe3` |
| `divisors-8` | 459099542 | `3586d8e4fe98c2d53bcc7ef98434f46d361c379221858d80b6f5233c262fbbfc` |
| `joins2-8` | 338437708 | `bf95679680d313312638d66f91630a10f7ac5b4ab467804f71af863b6499192e` |
| `joins3-8` | 1636468834 | `0bd45c690bdd256e0bb6be5388e8ffa8e0d588ee1e3c9266a253ac521fd3bbf7` |
| `gram-8` | 145583208 | `4f3c7d7312988aaa44a76a267ba9744745420cdde8ff95a3f2b52e1e2b2ff963` |
| `line-9` | 158855208 | `59070ff153c1f9ea14eaf2aeccee96bdc2612e22100edec5fe30918891284981` |
| `split-9` | 172040292 | `78419e1a8efb6422c3eb01840b5ce08c548b7a8412cb850b960b476bc398e543` |
| `divisors-9` | 128171334 | `26e21f0e97119c4bb691109f39b7ff4b698d54a4918dce32a9987f9a3c1a5ebe` |
| `joins2-9` | 74767875 | `dcddae0c86b19690a5a4b24df3d379533c13e1b1caac2a2c53a5c01527151590` |
| `joins3-9` | 172405375 | `35a0041c18b6c81f41d2f64a0d6cb25d9edfe8448b6822b6f00c39aae35c54e7` |
| `gram-9` | 62295083 | `54ec6d8d120819da34473ac381c17e3af1d860d2779d0049e4ad10050f98d411` |
| `line-o` | 1239153291 | `239c43464684a86e9d4d13649f04c7310f4db27c64c117450d488080d48b7279` |
| `split-o` | 1258762916 | `12e62f0f31ecd607ef502a2bbbe4be7df670214813aa5b0a29c43c8e722a7759` |
| `divisors-o` | 519915458 | `f0e786882bc8244e756139d8b8742e165f03c605b3635aa0861869ca794c76c9` |
| `joins2-o` | 390659459 | `6daee03bd9a3df0f5a0ce89d0b847461488bee0425c6c7644f4b797dc1f3e783` |
| `joins3-o` | 1511108584 | `05e5d29fb3eb33be7f6567c281febeba03bd881b0263cf3a122d362326055cb3` |
| `gram-o` | 207877416 | `8e8102524a292da8f12032ad6e4528e94de0a5f89a5a859644b5719f20c585ea` |
| `line-r` | 995475583 | `616fb5c8487a98d0b54e259a6d2c955ad25ba4aa0d711c1b652ccf58f270cc8f` |
| `split-r` | 1054920750 | `ec064168eead64ad72bf8ab735f25aee01bfba93a6d20924d95ec861fbd1cdfa` |
| `divisors-r` | 541323959 | `9f468c0da32fd9ad441afcd238d85c4b910b139affd18d9676315a66fde61429` |
| `joins2-r` | 386501625 | `7afdccc6a5718b2dc334b499785aa2c81416f20e53ea63908e059db67ca9ee18` |
| `joins3-r` | 1243768834 | `05e5d29fb3eb33be7f6567c281febeba03bd881b0263cf3a122d362326055cb3` |
| `gram-r` | 187184750 | `8e8102524a292da8f12032ad6e4528e94de0a5f89a5a859644b5719f20c585ea` |
| `selftest` | 843833 | `19c9b632125a6bd88701877bd5c38bc20c4879556830167cf12b2e2a31c70bf5` |
