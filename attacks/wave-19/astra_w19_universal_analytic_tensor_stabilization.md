# Universal analytic stabilization of Artin tensor powers

**Theorem.** Let \(E/K\) be a finite Galois extension of number fields and \(V\) any finite-dimensional complex representation of its group. Write \(a_d=\dim(V^{\otimes d})^G\). For every sufficiently large \(d\), the finite-part \(L(s,V^{\otimes d})/\zeta_K(s)^{a_d}\) extends to an entire function on \(\mathbb C\). The proof uses induced **nontrivial** linear characters. It applies to reducible \(V\), arbitrary kernels and nonreal characters. If the projective image has order \(N>1\) and \(0<\gamma<1\), a sufficient threshold is
\[
 \max\!\left(1,\left\lceil\frac{\log(N^2-1)}{-\log\gamma}\right\rceil\right).
\]

Two proposed identifications fail. The abelian slice can be zero in the original group when \(V\) has a nonabelian kernel. Also, an induced trivial character with one global trivial copy removed gives a Dedekind quotient for a possibly nonnormal extension. In the literal projected full cone the four nontrivial \(A_5\) thresholds are **4,4,1,1**. In the full cone of entire Hecke factors they are **4,4,2,1**, as in the earlier certificate. The difference at power one is exactly the open quintic quotient.

The table in §5 gives all nine requested groups. In \(2.A_5\) the two faithful spin doublets have sharp full Hecke threshold **12**. Cyclic groups suffice on the odd slice. The integer monomial pole cutoffs for \(A_5,S_5,2.A_5,\mathrm{PSL}_2(7),A_6,Q_8,\mathrm{SL}_2(3)\) are **2,2,1,2,4,\(\infty\),1**. These are sharp for the order inequalities. No constructed order vector is asserted to occur as an Artin pole.

**Source and reproduction.** The source pin is `af53b537630003e403d2891ed2e14fd20ac4d220`. The 346,624-byte TAR has 41 regular members and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The verifier checks both target members against their individual hashes at the pin. Source line numbers below refer to that TAR. The shared checkout advanced during the work. The calculation uses the archive, explicit group models and exact arithmetic. *Archive* *(private archive)* · [Verifier](../checks/astra_w19_universal_analytic_tensor_stabilization_check.py) · [Earlier independent audit, claims 13–16](../wave-18/opus_audit_w18_6p1_and_6p2.md#L35-L45)

## 1. Which cone gives which analytic conclusion?

Let \(P u=u-\langle u,1\rangle1\), with inner product linear in the first argument. Use the real space with basis the nontrivial irreducible characters. Its class functions have \(f(g^{-1})=\overline{f(g)}\). Two complex-conjugate irreducibles give two independent real coordinates. A rational cone below means the rational points of its real polyhedral cone. Interior and duality use the realification. In dimension zero the point is interior.

For a subgroup family \(\mathscr F\) (cyclic, abelian, all), write \(I(H,\theta)=\operatorname{Ind}_H^G\theta\) for a **one-dimensional** character of \(H\), including the trivial character. Define
\[
 M_{\mathscr F}=\operatorname{cone}\{P I(H,\theta)\},\qquad
 B_{\mathscr F}=\operatorname{cone}\{I(H,\theta):\theta\ne1\},\qquad
 U_{\mathscr F}=\operatorname{cone}\{I(H,\theta)\}.
\]
The letter \(M\) denotes the question's \(\mathcal M_0\). The letter \(B\) denotes the entire-Hecke cone. \(U\) retains the trivial coordinate. All inclusions between subgroup families are by the stated generators. Reading \(\widehat H\) as *all* irreducibles for nonabelian \(H\) would make \(M_{\rm all}\) the whole orthant by taking \(H=G\).

For \(P I(H,1)\) the Artin function is \(\zeta_{E^H}/\zeta_K\). Treating every such generator as entire already gives the universal Quotient assertion by taking a normal closure. Conversely that assertion, together with Hecke's theorem, makes every projected generator entire. In \(A_5\), \(P I(A_4,1)=4\). This proves that the requested literal threshold 2 for this coordinate is false. It does not decide its global holomorphy. [Dedekind quotient, lines 10–13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13)

### Cyclic interior, including the stronger analytic version

Put \(R=\operatorname{reg}_G-1\). If \(w\) is dual to \(M_{\rm cyc}\), let \(f=\sum_{\chi\ne1} w_\chi\chi\). For \(C=\langle g\rangle\), reciprocity gives real Fourier coefficients \(b_\theta=\langle f|_C,\theta\rangle=\ell_w(P I(C,\theta))\ge0\). If \(\ell_w(R)=f(1)=0\), then \(\sum_\theta b_\theta=0\). Fourier inversion gives \(f(g)=0\) for every \(g\). Independence of characters gives \(w=0\). Finite-cone separation now puts \(R\) in the strict interior. This argument never equates \(w_\chi\) with \(w_{\bar\chi}\).

For \(B_{\rm cyc}\) only \(b_\theta\), \(\theta\ne1\), are known nonnegative. Nevertheless
\[
 f(1)-\operatorname{Re} f(x)=\sum_{\theta\ne1}b_\theta(1-\operatorname{Re}\theta(x))\ge0
\]
on each cyclic group. Since \(\sum_{x\in G}f(x)=0\), averaging gives \(f(1)\ge0\). If equality holds, all the real deficits vanish. Averaging on each \(C\) then makes \(\sum_{\theta\ne1} b_\theta=0\), and \(b_1=f(1)=0\). This proves strict interior in \(B_{\rm cyc}\) too. Quantitatively on \(C\), its sum of deficits is \(|C|\sum_{\theta\ne1}b_\theta\le |G| f(1)\). Using \(f(x)= f(1)+\sum_{\theta\ne1}b_\theta(\theta(x)-1)\) yields
\[
 |f(x)|\le(1+|G|) f(1)\quad(x\ne1)
\]
by taking \(C=\langle x\rangle\). This controls the imaginary part even when the Fourier coefficients of conjugate frequencies differ.

## 2. The scalar slice and a finite analytic bound

For \(n=\dim V>0\), choose a \(G\)-invariant unitary metric. Equality in the triangle inequality shows that \(|\chi(g)|=n\) exactly when \(g\) acts as a scalar. Set \(K_0=\ker V,\ F=G/K_0,\ C=Z(V)/K_0\). In \(F\), \(C\) is **central cyclic**, also for reducible \(V\). Its faithful scalar character has order \(t=|C|\). A reducible faithful representation can have nonscalar central elements, so use this scalar subgroup throughout. Write \(N=|F/C|\). Partition the irreducibles of \(F\) by their restriction to \(C\). For \(\lambda=\omega^d\) define
\[
 R_\lambda=P\operatorname{Ind}_C^F\lambda
    =\sum_{\substack{\pi|_C=(\dim\pi)\lambda\\\pi\ne1}}\dim\pi\,\pi .
\]
The correction is \(\mathbf1_{\lambda=1}\), equivalently \(t\mid d\). In the original group the order is \(|Z(V)/K_0|\), which can be smaller than \(|Z(V)|\).

**Faithful-image slice theorem.** \(R_\lambda\) is interior relative to the entire coordinate space of its slice, both for \(M_{\rm ab}(F)\) and \(B_{\rm ab}(F)\). For \(\lambda\ne1\), take \(A=\langle C,g\rangle\) for each \(g\in F\). This group is abelian. Characters of \(A\) extending \(\lambda\) exist and their inductions stay in the slice. If \(f=\sum w_\pi\pi\) is dual on the slice, all its restriction coefficients on these extensions are nonnegative. The others vanish by \(C\)-equivariance. Thus \(|f(g)|\le f(1)=\ell_w(R_\lambda)\) by inversion, and equality \(f(1)=0\) forces \(w=0\). For \(\lambda=1\), apply §1 in \(F/C\). The preimage of a cyclic subgroup is \(\langle C,g\rangle\), and inflation commutes with its induction. The argument gives \(|f(g)|\le(1+N)f(1)\) off \(C\). Empty slices cause no exception.

**Counterexamples in the original group.** In \(S_5\) take \(V=\mathrm{sgn}\). Then \(Z(V)=S_5\), \(t=2\). At residue 2 modulo 120 the proposed vector even has trivial coordinate one. At residue 1 it is the sign character. Any induced generator on that ray before projection has all its constituents in \(\{1,\mathrm{sgn}\}\), hence \(A_5\) acts trivially on it. Its subgroup must contain \(A_5\), since its coset permutation action is trivial on \(A_5\). No abelian subgroup qualifies. A nonlinear example is the standard doublet of \(S_3\) inflated to \(A_5\times S_3\). Here \(Z(V)=A_5\times1\). In the trivial scalar slice every eligible induction would have to contain this nonabelian kernel. The slice of the abelian cone is zero, whereas the inflated reduced regular character of \(S_3\) is nonzero. Finally \(V=1\oplus\mathrm{sgn}\) of \(S_5\) gives \(P(V^{\otimes d})=2^{d-1}\mathrm{sgn}\) for all \(d\ge1\), outside the original abelian and cyclic cones forever.

**Convergence with an explicit margin.** Put \(\gamma=\max_{g\notin Z(V)}|\chi(g)|/n\) when this set is nonempty. On the slice of \(\lambda=\omega^d\), a nonzero dual \(w\) as above satisfies
\[
 \left\langle P(\chi^d/n^d),f\right\rangle
 =\frac1{|F|}\left(|C| f(1)+
       \sum_{g\notin C}(\chi(g)/n)^d\overline{f(g)}\right).
\]
The inner product is real. The absolute error in parentheses is bounded by \((|F|-|C|)(1+N)\gamma^d f(1)\), with the factor \(1+N\) replaceable by 1 in a nontrivial slice. Therefore \((N^2-1)\gamma^d\le1\) suffices for membership in \(B_{\rm ab}(F)\). The bound in the opening theorem follows. Replacing \(N\) by \(|G|\) gives a bound solely in the requested parameters, with \(n\) already entering \(\gamma\). If \(\gamma=0\), use \(d_0=1\). If \(N=1\), \(V\) is \(n\) copies of a linear character and every power reduces to zero or copies of a nontrivial linear character. For the zero representation every positive power is zero.

**Inflation and entirety.** Lifting from \(F\) replaces \(A\) by its full preimage in \(G\); its inducing character remains linear and nontrivial. The corrected slice in the original full cone is interior in its full coordinate space, since its irreducibles all factor through the faithful image. This proves eventual membership in \(B_{\rm all}(G)\) for **every** genuine representation. All columns and the target have integer irreducible coordinates. A nonnegative real solution of their linear system has a nonnegative rational solution, for example on a linearly independent subfamily. Clear denominators to get \(bP\chi^d=\sum c_j I(H_j,\theta_j)\), \(b>0,\ c_j\ge0,\ \theta_j\ne1\).

Artin formalism is an equality of the full finite Euler products. At a finite place \(v\), decomposition-group orbits on \(G/H\) index the primes \(u\mid v\) of \(E^H\). On such an orbit take inertia invariants and cycle the resulting blocks by a Frobenius lift. The determinant is \(\det(1-T^{f(u/v)}\mathrm{Frob}_u\mid\theta^{I_u})\), by the block-cycle determinant identity. A nontrivial inertia action on the line gives the factor 1. Multiplication over the orbits proves induction at ramified places as well. Direct sums multiply determinants, and the trivial line gives the finite zeta factor with exponent \(a_d\). A prime above each finite place exists, and its decomposition group surjects onto the cyclic residue Galois group. Two lifts of arithmetic Frobenius differ by inertia and induce the same endomorphism on invariants. Conjugating the prime conjugates that endomorphism, preserving its determinant. This gives existence and independence of the archive’s allowed Euler factors at every finite place in lines 27–40. [Artin local factors](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L40)

On \(\operatorname{Re}s>1\) the \(b\)-th power of the quotient is the product of the Hecke functions \(L_{E^{H_j}}(s,\theta_j)^{c_j}\). Brauer induction gives a single-valued meromorphic continuation of the quotient. Abelian reciprocity identifies the nontrivial finite-order characters with nontrivial Hecke characters, whose finite-part \(L\)-functions are entire. Equality continues meromorphically. At **every** \(s_0\), \(b\operatorname{ord}_{s_0} L(s,P\chi^d)=\sum c_j\operatorname{ord}_{s_0}L(s,\theta_j)\ge0\). This gives an entire function without choosing a complex root. No untested Euler factor or archimedean gamma factor is removed.

**Cyclic sufficiency at the binary icosahedral group.** In \(\mathrm{SL}_2(\mathbb F_5)\) the only involution is \(-I\), by diagonalizability in characteristic 5 and determinant one. Its order is \(2^3\cdot3\cdot5\). Any abelian subgroup has cyclic Sylow subgroups and is cyclic. Thus the abelian proof already uses cyclic subgroups. Both doublets fail at \(d=11\) in the full projected cone, and all odd \(d\ge13\) are certified by nontrivial cyclic characters. For all parities the full Hecke threshold is 12, while the cyclic entire-Hecke threshold is 17. The literal cyclic threshold is 12. For a faithful representation with trivial scalar subgroup the cyclic proof of §1 applies directly.

## 3. Exact criterion if the inducing family must stay inside the given group

The following also classifies eventual **literal** cyclic or abelian membership for arbitrary reducible \(V\). It explains when passing to the image genuinely enlarges the available subgroup family. Take \(\mathscr F\) to be all cyclic or all abelian subgroups, \(Z=Z(V)\), \(t=|\omega(Z)|\), and
\[
 D=\{g\in G:\langle Z,g\rangle\in\mathscr F\},\qquad X=G\setminus D .
\]
When \(V=0\) the answer is yes. For scalar \(V=n\omega\) the answer is yes exactly if \(t=1\), or \(G\in\mathscr F\), or \(t=2\) and \(\ker\omega\in\mathscr F\). For nonscalar \(V\) the answer is no when \(Z\notin\mathscr F\), and yes when \(D=G\). In the remaining cases \(Z\in\mathscr F,\ X\ne\varnothing\). Then the exact conditions are

| Scalar image order | Necessary and sufficient condition |
|---|---|
| \(t=1\) | \(\chi\) is constant on \(X\). |
| \(t>2\) | \(\chi=0\) on \(X\). |
| \(t=2\) | \(\chi=0\) on \(X\), or \(\chi^2\) is a positive real constant on \(X\) and \(\chi|_X\) is in the real nonnegative cone of the restrictions \(\mu|_X\), where \(\mu\) is quadratic, \(\mu|_Z=\omega\), and \(\ker\mu\in\mathscr F\). |

**Proof.** Coordinates of all projected generators are nonnegative. A sum on a scalar slice can therefore use only generators on that slice. If \(Z\) acts trivially on a projected induction then it acts trivially before projection, which implies \(Z\le H\) by the action on coset lines. For \(t\mid d\) and \(Z\) proper the reduced power is nonzero by strict trace loss off \(Z\). This proves the exclusion when \(Z\notin\mathscr F\).

Fix \(\lambda=\omega^d\) and suppose \(Z\in\mathscr F\). The generators with \(Z\le H,\ \theta|_Z=\lambda\) span, before projection, exactly the Hermitian \(\lambda\)-equivariant class functions supported on \(D\). Here equivariance means \(f(xz)=\lambda(z)f(x)\); it selects precisely the irreducibles on which \(Z\) acts by \(\lambda\), also for normal noncentral \(Z\) since \(\lambda\) is invariant under conjugation. Support inclusion follows from the induction formula. For the reverse inclusion, orthogonality to all these inductions makes every allowed Fourier coefficient zero on \(\langle Z,g\rangle\) for \(g\in D\); the other coefficients vanish by equivariance. Thus the orthogonal complement vanishes on \(D\). After projection the span consists of functions vanishing on \(X\) for \(\lambda\ne1\), or constant on \(X\) in the trivial-orthogonal slice for \(\lambda=1\). In the latter case add a constant to obtain a representative supported on \(D\).

For each eligible \(H\), summing \(P I(H,\theta)\) over the extensions of \(\lambda\) gives \(P I(Z,\lambda)\). Averaging over \(H\) expresses this vector with every generator positive. It is interior in the span just identified. The normalized reduced powers tend along each residue to \((|Z|/|G|)P I(Z,\lambda)\).

The only additional projected generators possible on a nontrivial slice are quadratic lines \(\mu=P I(\ker\mu,1)\) with \(\mu|_Z=\lambda\) and \(\ker\mu\in\mathscr F\). Indeed, if the whole induction is scalar on \(Z\), its subgroup contains \(Z\). Otherwise the removed trivial summand must be present. The permutation character restricted to \(Z\) is \(1+m\lambda\) with \(m>0\). Reality forces \(\lambda\) quadratic. At an element with value \(-1\) the fixed point count \(1-m\ge0\) forces \(m=1\). This also proves the scalar-\(V\) criterion, since an induction acting by scalars on all of \(G\) has \(H=G\).

For \(t=1\), equality of all sufficiently high consecutive powers on \(X\) forces equality of the values themselves, including zeros. For \(t>2\), residue \(1\bmod t\) has no quadratic exception and forces vanishing. For \(t=2\), even powers force \(\chi^2\) constant on \(X\). If this constant is nonzero, the odd powers are real there by the quadratic generators. Reality of two successive odd powers makes \(\chi\) real there and its square positive. The odd restriction is then a positive multiple of \(\chi|_X\), proving necessity. For sufficiency, in the quadratic case subtract from each odd power the corresponding positive combination of quadratic lines, scaled by the appropriate power of that constant. Its size is \(O((n\gamma)^d)\) with a fixed multiplicative constant, since \(X\) avoids \(Z\). In every case the residual is in the identified span, and after normalization converges to its interior point. It belongs to the cone for all sufficiently large \(d\). Rational feasibility follows from integer coordinates as in §2.

## 4. Exact computation and how to audit a certificate

The verifier constructs \(A_5,S_5,A_6,S_3\) by permutations, the two binary groups by determinant-one matrices, and \(\mathrm{PSL}_2(7)\) by determinant-one matrices modulo sign. It uses the dicyclic presentation \(b^2=a^m,\ bab^{-1}=a^{-1},\ a^{2m}=1\) with \(m=2,3\) for \(Q_8,\mathrm{Dic}_3\). The latter is \(C_3\rtimes C_4\) with the inversion action. These two triadic examples have orders 12 and 6 respectively.

1. **Ordinary character data.** Count conjugacy class sums in the multiplication table. Use the reduction \(\mathbb Z[\zeta_e]\to\mathbb F_{2521}\), where \(e=\exp G\), mapping \(\zeta_e\) to a primitive \(e\)-th root. This is an exact splitting-field computation. The usual primitive central idempotents remain pairwise orthogonal and nonzero after reduction since their identity coefficients are \(\chi(1)^2/|G|\ne0\) in this field. Thus all ordinary central characters survive distinctly and exhaust the center. The checker diagonalizes one separating combination of the class sums, verifies every class product, and recovers degrees by Schur orthogonality with \(1\le\chi(1)\le\sqrt{|G|}\). Inverse classes supply complex conjugation. Fourier inversion on element powers gives the actual root-of-unity multiplicities. Tensor coefficients, restriction multiplicities and the exterior-power coefficients used here are uniquely lifted by their nonnegative dimension bounds, all below 2521. Subsequent large tensor and symmetric powers use ordinary integers.
2. **Every subgroup and linear character.** Extend each representative \(H\) by a single element, modulo \(N_G(H)\)-conjugation and multiplication by \(H\), and record all conjugates. Every subgroup is reached by a chain of generator extensions. Enumerate every normal \(J\lhd H\) with cyclic quotient, and every faithful frequency of that quotient. The check \(\#\mathrm{Hom}(H,\mathbb C^\times)=|H/H'|\) holds separately for each \(H\). Reciprocity computes each integer column, whose dimension is checked against \([G:H]\). In table order the subgroup counts are \(59,156,76,179,501,6,15,8,6\).
3. **Exact LP.** The fraction-free phase-I simplex uses Bland's pivot rule. For \(A x=v\) it returns \(D v=A c,\ D>0,\ c\in\mathbb Z_{\ge0}^{m}\), or an integral \(w\) with \(A^\top w\ge0,\ w^\top v<0\). Each emitted certificate is checked directly against the original matrix. The detailed output includes column dictionaries, subgroup generators, linear-character kernels and frequencies, and the element indexing needed to decode them.
4. **Every degree.** For each nonlinear row the verifier confirms that the actual scalar subgroup is central and \(\langle Z,g\rangle\) lies in a cyclic subgroup for every \(g\). For even \(k\), the unnormalized off-scalar moment is the integer
\[
 E_k=|G|\,\langle\chi^{k/2},\chi^{k/2}\rangle-|Z|\,n^k.
\]
The moment \(E_k/n^k=\sum_{g\notin Z}(|\chi(g)|/n)^k\) decreases with \(k\). Once \((1+|G|)E_k\le |Z|n^k\), the dual estimate in §2 proves membership in the cyclic entire-Hecke cone for **all** \(d\ge k\), and hence in the projected cones. For the raw cone simply retain the trivial coordinate and all Fourier coefficients on the slice are nonnegative, giving \(|f(g)|\le f(1)\). Every preceding exponent is individually certified. Linear rows are exactly periodic and the full period is checked. Thus an occasional success followed by a failure cannot give an erroneous threshold.

Reproduce with `uv run --offline --with sympy python3 -B attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py --selftest`. Add `--details` to emit the complete rational certificates. The option `--group A6` restricts output to one model. [Self-contained verifier](../checks/astra_w19_universal_analytic_tensor_stabilization_check.py)

## 5. All sharp tensor thresholds

A threshold is the least positive \(D\) for which **every** \(d\ge D\) succeeds. The trivial irrep has threshold 1 in all the systems in the tables and is omitted. Vectors follow the displayed irrep order. \(4+,4-,5+,5-\) in \(S_5\) have transposition traces \(2,-2,1,-1\). In \(2.A_5\), \(4o\) is inflated and \(4s,6s\) are spin. In \(A_6\), \(5a\) is the natural deleted permutation character. In \(\mathrm{SL}_2(3)\), \(2o\) is the self-dual determinant-one doublet and \(2a,2b\) its nonreal cubic twists. In \(\mathrm{Dic}_3\), \(2o\) is inflated from \(S_3\), \(2f\) is faithful, \(l_a,l_b\) are quartic, and \(s\) is quadratic. The letters \(a,b\) on equal-degree Galois partners fix the verifier's indexing.

| Group | Nontrivial irreps in order | \(M_{\rm all}\) | \(M_{\rm ab}\) | \(M_{\rm cyc}\) | \(B_{\rm all}\) |
|---|---|---|---|---|---|
| \(A_5\) | \(3a,3b,4,5\) | 4,4,1,1 | 4,4,2,2 | 4,4,2,2 | 4,4,2,1 |
| \(S_5\) | \(s,4+,4-,5+,5-,6\) | 1,1,2,2,1,1 | ∞,4,4,2,2,2 | ∞,4,4,2,2,3 | 1,4,2,2,2,1 |
| \(2.A_5\) | \(2a,2b,3a,3b,4o,4s,5,6s\) | 12,12,4,4,1,2,1,1 | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,2,1 | 12,12,4,4,2,2,1,1 |
| \(\mathrm{PSL}_2(7)\) | \(3a,3b,6,7,8\) | 4,4,1,1,1 | 6,6,2,2,2 | 6,6,3,2,2 | 6,6,2,1,1 |
| \(A_6\) | \(5a,5b,8a,8b,9,10\) | 1,1,3,3,1,1 | 4,4,3,3,2,2 | 4,4,3,3,2,3 | 5,5,3,3,2,3 |
| \(Q_8\) | \(l_a,l_b,l_c,2\) | 1,1,1,1 | 1,1,1,1 | 1,1,1,1 | 1,1,1,1 |
| \(\mathrm{SL}_2(3)\) | \(l_a,l_b,2o,2a,2b,3\) | 1,1,2,2,2,1 | ∞,∞,2,2,2,1 | ∞,∞,2,2,2,1 | 1,1,2,2,2,1 |
| \(\mathrm{Dic}_3\) | \(s,l_a,l_b,2o,2f\) | 1,1,1,1,1 | 1,∞,∞,1,1 | 1,∞,∞,1,1 | 1,1,1,1,1 |
| \(S_3\) | \(s,2\) | 1,1 | 1,1 | 1,1 | 1,1 |

The following companion table supplies the thresholds when only nontrivial characters may induce, and the historical comparison with ordinary, unprojected monomial membership. The last column tests \(\chi^d\in U_{\rm all}\).

| Group | \(B_{\rm ab}\) | \(B_{\rm cyc}\) | \(U_{\rm all}\), unreduced |
|---|---|---|---|
| \(A_5\) | 6,6,2,2 | 6,6,2,2 | 4,4,2,1 |
| \(S_5\) | ∞,5,5,2,2,3 | ∞,5,5,2,2,3 | 1,2,2,2,2,1 |
| \(2.A_5\) | 17,17,6,6,2,2,2,1 | 17,17,6,6,2,2,2,1 | 12,12,4,4,2,2,1,1 |
| \(\mathrm{PSL}_2(7)\) | 7,7,4,2,2 | 7,7,4,2,2 | 6,6,2,1,1 |
| \(A_6\) | 6,6,4,4,2,3 | 7,7,4,4,2,3 | 2,2,3,3,2,1 |
| \(Q_8\) | ∞,∞,∞,1 | ∞,∞,∞,1 | 1,1,1,1 |
| \(\mathrm{SL}_2(3)\) | ∞,∞,2,2,2,1 | ∞,∞,2,2,2,1 | 1,1,2,2,2,1 |
| \(\mathrm{Dic}_3\) | ∞,∞,∞,1,1 | ∞,∞,∞,1,1 | 1,1,1,1,1 |
| \(S_3\) | ∞,1 | ∞,1 | 1,1 |

**Boundary certificates in \(2.A_5\).** In the displayed eight coordinates the reduced power \(P((2a)^{\otimes11})\) has vector \((133,44,0,0,0,176,0,165)\). The integer dual \((-1,-1,1,-1,0,-1,1,2)\) pairs to \(-23\) and is nonnegative on all 30 distinct nonzero full projected columns. At \(d=12\) the target is \((0,0,165,309,209,0,341,0)\) with exact full Hecke decomposition
\[
 132(5)+\tfrac{353}{2}(3b+4o+5)+\tfrac{65}{2}(3a+4o+5)
       +\tfrac{265}{2}(3a+3b).
\]
Each parenthesized row is an induction of a nontrivial linear character. At \(d=13\) the cyclic certificate is \(32(2\,6s)+208(2b+4s+6s)+441(2a+4s+6s)+(2a+2b+4s+2\,6s)\). Here \(2a,2b\) denote the spin doublets. The maximal checked cutoff for the entire-Hecke tail is 36 for either doublet.

## 6. Pole orders and real-axis results

Let \(s_0\ne1\) and \(w_i=\operatorname{ord}_{s_0}L(s,\chi_i)\), including the trivial character. Every **raw** monomial column \(u\) satisfies \(w\cdot u\ge0\), even for \(\theta=1\), because its Dedekind zeta is regular at \(s_0\). The integer \(m=\operatorname{ord}_{s_0}\zeta_E=\sum_i\chi_i(1)w_i\) is \(f(1)\) for \(f=\sum w_i\chi_i\). The cyclic inequalities make every restriction of \(f\) a genuine character, so \(|f(g)|\le m\) and \(\sum_i w_i^2\le m^2\). Thus an exact search over the degree hyperplane in this integer ball decides every \(m\). The verifier prunes by the Cauchy–Schwarz bound on the remaining coordinates. It stops at the first integral dual with a negative component. For monomial groups the individual axes already impose nonnegativity. At \(s=1\) the trivial Artin factor has a pole; nontrivial irreducibles have order zero there by Brauer induction and Hecke nonvanishing at one.

| Group | Sharp \(m_{\max}\) in raw monomial inequalities | Integer witness at \(m_{\max}+1\), trivial coordinate first |
|---|---:|---|
| \(A_5\) | 2 | \((1,1,1,-1,0)\) |
| \(S_5\) | 2 | \((1,0,-1,0,0,0,1)\) |
| \(2.A_5\) | 1 | \((0,-1,0,0,0,0,1,0,0)\) |
| \(\mathrm{PSL}_2(7)\) | 2 | \((1,0,0,-1,0,1)\) |
| \(A_6\) | 4 | \((2,0,1,1,1,-2,0)\) |
| \(Q_8\) | ∞ | Every irrep is monomial. |
| \(\mathrm{SL}_2(3)\) | 1 | \((0,0,0,-1,1,1,0)\) |
| \(\mathrm{Dic}_3,\ S_3\) | ∞ | Every irrep is monomial. |

These are unconditional sufficient bounds on actual poles and exact cutoffs on inference from the inequalities. For instance the tetrahedral theorem excludes actual poles for all \(\mathrm{SL}_2(3)\) orders despite the degree-two integral witness.

**The real interval over \(\mathbb Q\).** For \(0<s<1\), \(\eta(s)>0\) by pairing its alternating series and \(1-2^{1-s}<0\), so \(\zeta_\mathbb Q(s)\ne0\). Thus \(w_1=0\), and conjugation gives \(w_\chi=w_{\bar\chi}\). A raw induction supported on \(\{1,\chi,\bar\chi\}\) with positive nontrivial part proves \(w_\chi\ge0\). Conversely, if there is no such column, assign \(-1\) to the conjugate orbit, \(0\) to the trivial coordinate and a common sufficiently large integer to the others. This satisfies every monomial inequality. The next table gives the **complete** non-monomial list isolated by these real-axis constraints, and the additional tetrahedral conclusion.

| Group | All non-monomial irreps | Real-interval certificate |
|---|---|---|
| \(A_5\) | \(3a,3b,4\) | \(4\), from \(1+4\) on five points. |
| \(S_5\) | \(4+,4-,5+,5-\) | \(4+\) and \(5-\), from the index-5 and index-6 coset actions with stabilizers of orders 24 and 20. |
| \(2.A_5\) | \(2a,2b,3a,3b,4o,4s\) | \(4o\), the inflated five-point quotient. |
| \(\mathrm{PSL}_2(7)\) | \(3a,3b,6\) | \(6\), from the index-7 action. |
| \(A_6\) | \(5a,5b,8a,8b,9\) | Both \(5\)'s and \(9\), from stabilizers of orders \(60,60,36\) respectively. |
| \(\mathrm{SL}_2(3)\) | \(2o,2a,2b\) | \(2a,2b\) from their sum induced from an order-6 subgroup. **All three** are entire by Langlands's tetrahedral theorem since their projective image is \(A_4\). |
| \(Q_8,\mathrm{Dic}_3,S_3\) | None | All irreps are monomial. |

A nontrivial Hecke induction in the complex-pair case has order equal to \(2w_\chi\). Each single real permutation certificate in the table is \(\zeta_{E^H}/\zeta_\mathbb Q\). The negative witnesses for other entries delimit the inference from this evidence. They do not establish singularities or an exhaustive arithmetic converse. The tetrahedral assertion uses the number-field Artin theorem, which includes even doublets. [Tunnell, opening paragraph and references to Langlands, *Bull. AMS* 5 (1981), 173–175](https://doi.org/10.1090/S0273-0979-1981-14936-3)

## 7. Pure, symmetric and mixed powers

All targets here are projected by \(P\). The following is an exact generator description:
\[
 M_{\rm all}+\operatorname{cone}\{P(\chi^{\otimes d}):\chi\in\operatorname{Irr}G,\ d\ge2\}
 = M_{\rm all}+\operatorname{cone}\{P(\chi^{\otimes d}):(\chi,d)\text{ in the middle column}\}.
\]

| Group | Necessary additional powers, one for each listed exponent and each listed irrep | Missing axes after pure powers |
|---|---|---|
| \(A_5\) | \(3a,3b\) at \(d=2\) | \(3a,3b\) |
| \(S_5\) | None | \(4-,5+\) |
| \(2.A_5\) | \(2a,2b\) at \(d=2,3,5\) | \(2a,2b,4s\) |
| \(\mathrm{PSL}_2(7)\) | \(3a,3b\) at \(d=2,3\) | \(3a,3b\) |
| \(A_6\) | \(8a,8b\) at \(d=2\) | \(8a,8b\) |
| \(\mathrm{SL}_2(3)\) | None | \(2o,2a,2b\) |
| \(Q_8,\mathrm{Dic}_3,S_3\) | None | None |

For each necessary additional ray the verifier produces a Farkas separator from all the other displayed generators and \(M_{\rm all}\). The finite membership certificates and the infinite tail prove equality. The \(2.A_5\) squares isolate the two inflated three-dimensional axes; the nontrivial projection removes their trivial summand. This formal adjunction supplies no independent analytic input for the newly isolated functions.

**Symmetric powers and arbitrary lengths.** Add all \(P\operatorname{Sym}^d\chi,\ d\ge2\) and all projected products of at least two irreducibles of dimensions at least two, allowing repetition and any length. In the last table every missing axis persists except \(4s\) of \(2.A_5\), which is \(\operatorname{Sym}^3(2a)\). For each surviving axis take the dual with entry \(-1\) there and \(+1\) everywhere else, except for the binary spin doublets, where \(+2\) everywhere else suffices. Each dual is verified on the entire infinite family. For the binary \(4s\) the \(-1,+1\) dual survives all tensor products before the symmetric cubes are added.

For the symmetric test, eigenvalues of any element are \(e\)-th roots of unity. The generating function \(\det(1-tg)^{-1}\) shows by partial fractions that each multiplicity on a residue modulo \(e\) is exactly polynomial of degree at most \(n-1\) in the residue index, from the first term. The verifier builds the exterior coefficients from the eigenvalue multiplicities and inverts the exterior polynomial in the integral character ring. On each residue it certifies the initial rows and the successive forward differences of a length-\(n\) window. Newton's binomial formula puts all later rows in their nonnegative span. These differences bound the family for the dual tests. Positive axis claims require a genuine generator or symmetric power.

For mixed tensors, \(U_{\rm cyc}\) is stable under multiplication by *every* representation. Restrict the latter to the inducing cyclic group and distribute the induction over the resulting linear characters. Enumerate nondecreasing words until they enter \(U_{\rm cyc}\); every continuation is covered. Termination also follows from the raw cyclic tail for each nonlinear row and the pigeonhole principle. The computation includes all products of a block of identical factors with a different block.

**Linear twists change the answer.** If nontrivial one-dimensional factors are allowed, every group with a nontrivial linear character \(\nu\) closes under mixed products. For nonlinear \(\pi\), both factors of \(\nu\otimes(\nu^{-1}\otimes\pi)=\pi\) are nontrivial irreducibles. Linear axes already come from \(H=G\). Thus \(S_5\) and \(\mathrm{SL}_2(3)\) are explicit **non-monomial** groups where the mixed augmented cone equals the orthant. In the perfect groups in the table the separating witnesses survive. If even a trivial factor is permitted, \(1\otimes\pi=\pi\) closes every group. None of these identities proves an unknown factor entire. Only the powers already certified in \(B_{\rm all}\) have the unconditional analytic input used in §2.

The detailed verifier also computes **exact** generator descriptions for the larger cones. It checks that every Newton difference belongs to the cone of the base and genuine symmetric samples, then removes redundant additions. In group order from §5 the numbers of necessary added generators are as follows.

| Additions to \(M_{\rm all}\) | \(A_5\) | \(S_5\) | \(2.A_5\) | \(\mathrm{PSL}_2(7)\) | \(A_6\) | \(Q_8\) | \(\mathrm{SL}_2(3)\) | \(\mathrm{Dic}_3\) | \(S_3\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Symmetric powers alone | 0 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 0 |
| Arbitrary nonlinear tensor words of length at least two | 2 | 0 | 8 | 4 | 3 | 0 | 0 | 0 | 0 |
| Both families | 2 | 0 | 7 | 4 | 3 | 0 | 0 | 0 | 0 |
| Both families allowing nontrivial linear factors in words | 2 | 2 | 7 | 4 | 3 | 0 | 3 | 0 | 0 |

**If the tensor powers are literally unprojected.** Embed \(M_{\rm all}\) in the full space and adjoin the raw \(\chi^{\otimes d}\); the trivial irrep supplies the trivial axis. The exact finite generator list is the middle column of the first table of §7 with each listed power taken raw, **plus** \(d=4\) for each binary spin doublet. Together with the base and trivial axis this is irredundant among the added nontrivial powers. The same additional raw powers work starting from \(U_{\rm all}\), which already contains the trivial axis. In the binary example a square is \(1+3a\) or \(1+3b\), so the raw square alone cannot isolate the inflated triplet. In the historical raw \(A_5\) cone both triplets and the four-dimensional axis remain separated even after all symmetric and nonlinear mixed powers. The verifier prints the generators, isolated axes and witnesses for both raw interpretations. The proof uses the same finite tail, with the trivial coordinate retained throughout the Newton and word calculations.

## 8. What the inertia comparison proves

In the faithful doublet the full entire-Hecke thresholds are **1 for \(Q_8\), 2 for \(\mathrm{SL}_2(3)\), 1 for \(\mathrm{Dic}_3\), and 1 for \(S_3\)**. The same four numbers hold for the literal full, abelian and cyclic cones, and also for the cyclic entire-Hecke cone. The faithful doublets of \(Q_8,\mathrm{Dic}_3,S_3\) are induced from faithful cyclic characters of orders \(4,6,3\) respectively. For \(2o\) of \(\mathrm{SL}_2(3)\), the raw cube is \(2(2o)+2a+2b\), the square is \(1+3\), and the degree-one dual in reduced coordinates is \((0,0,-1,1,1,0)\). The computation in §4 gives the certificates for all later powers. A rational sum of inductions means cone membership. An arbitrary large tensor power need not be a single irreducible monomial induction.

The optimal uniform geometric thresholds are 6 at 2, 4 at 3 and 1 at \(p\ge5\). Over \(\mathbb Q_2\), the sharp value 6 occurs exactly for quaternion **wild** inertia. The full inertia can include a tame cubic quotient. The geometric result concerns logarithmic top-differential cost of **Cartesian** powers. In particular \(Q_8\) already gives \(6\ne1\), and the two triadic group tests take 1 even though the geometric uniform bound at 3 is sharp at 4. At tame cyclic inertia all irreps are linear, consistent with the bound 1 there. The established geometric result for arbitrary abelian varieties includes mixed and wild reduction. [Dyadic equivalence](../wave-17/astra_w17_d0_dyadic_census_and_6p1_lista_closure.md#L5-L11) · [Sharp elliptic bounds](../wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md#L252-L261) · [All abelian varieties](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L119-L135)

There is an exact cohomological relation. Künneth includes the tensor product of the first cohomology of the factors in middle cohomology of the Cartesian power. But equality of these two thresholds, or their identification with eventual constancy of the normalized Swan conductor, is refuted. For a concrete lower numbering filtration \(G_0=G_1=Q_8,\ G_2=G_3=C_2,\ G_4=1\), take the faithful doublet. Its trace is \(2,-2,0\) on \(1,-1,\) and the six remaining elements. For odd \(d\), both invariant dimensions are zero. For even \(d\ge2\), the \(Q_8,C_2\) invariant dimensions are \(2^{d-2},2^d\) respectively. The Swan sum \(\sum_{j\ge1} [G_0:G_j]^{-1}\operatorname{codim}(V^{\otimes d})^{G_j}\) gives
\[
  \frac{\mathrm{Sw}(V^{\otimes d})}{2^d}
   =\begin{cases}3/2&d\ {\rm odd},\\3/4&d\ {\rm even}.\end{cases}
\]
The parity distinction persists at every power while the Hecke-cone threshold is one. The result rules out these specific identifications and leaves relationships involving additional geometric data open. [Realized dyadic filtration](../../wiki/pages/10-verified-building-blocks.md#L1818)

## 9. Literal archive implications and Gate C Strength Ledger

Archive Artin lines 42–51 quantify over irreducible, nontrivial representations with the stated Euler factors and ask for an entire function agreeing with the Euler product. The theorem here gives such entire products for the genuine representations \(P(V^{\otimes d})\) in the proved range. Under full Artin, decomposing these representations proves the high-power result for every \(d\ge1\). Our proof obtains the tail without assuming that anchor. Projecting away trivial summands commutes with computing its \(L\)-function by the ratio in §2. [Artin predicate and endpoint](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L60)

There are two direct applications to the Dedekind file. For \(X=G/H\), \(P\mathbb C[X]\) is a genuine representation with \(L=\zeta_{E^H}/\zeta_K\). More concretely, \(\mathbb C[X]^{\otimes d}=\mathbb C[X^d]\), so for large \(d\) the product of \(\zeta_{E^{G_x}}/\zeta_K\) over **all** orbits in \(X^d\), once per orbit representative \(x\), is entire. For a join–meet pair in a common finite Galois closure take its subgroups \(H,J\). The character
\[
 \Theta=I(H\cap J,1)+I(\langle H,J\rangle,1)-I(H,1)-I(J,1)
\]
is genuine and has zero trivial multiplicity. In each irreducible representation its coefficient is \(\dim V^{H\cap J}-\dim(V^H+V^J)\ge0\). Its Artin function is precisely the displayed compositum quotient, since intersection and generated subgroup correspond to field compositum and intersection. Hence \(P(\Theta^{\otimes d})\) has entire Artin function for all sufficiently large \(d\). This statement concerns tensor powers of the virtual permutation expression in the character ring; a pointwise power of its meromorphic \(L\)-function is a different operation. For a Galois quotient \(R=\operatorname{reg}-1\), §1 also recovers the first-power Aramata–Brauer theorem. [Quotient](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13) · [Compositum and conjunction](../../statements_only/statements_only/DedekindConjecture.lean#L15-L24)

| Canonical anchor | Logical arrow and benchmark outcome | Foundational leverage |
|---|---|---|
| ANCHOR-ABC | No implication to the tower bound or ABC-QUAL-FREY is obtained. | The character cone gives no height or discriminant-size estimate. |
| ANCHOR-AXD | No implication to AXD-DYADIC is obtained. | Neither a tensor multiplicity nor an inertia threshold bounds the odd or dyadic part of the modular degree. |
| ANCHOR-ERH | Narrow class obstruction. Even the full effective orthant permits positive orders at interior points off the critical line. ERH-F12-SIZE stays open. | The order inequalities control the sign needed for poles and supply no upper bound forcing zero-freeness or quantitative vertical growth. |
| ANCHOR-ARTIN | Unconditional \(\mathrm{ZFC}\Rightarrow\) all-group reduced high-power entirety and the real subcases in §6. Universal Artin implies all the power statements. ARTIN-A5-PAIR at degree one stays open. | Positive Fourier coefficients of induced linear characters turn a spectral gap in a finite group into a holomorphic Euler product. |
| ANCHOR-DED | Unconditional \(\mathrm{ZFC}\Rightarrow\) Galois Quotient, the tensorized Quotient and Compositum families above, and real DED-A5-RHO4 over \(\mathbb Q\). Universal degree-one Quotient and Compositum stay open. | The coset permutation module and the fixed-space sum convert both printed zeta identities to explicit characters. |
| ANCHOR-GEOM | Unconditional narrow obstruction to equality of the two thresholds and to normalized Swan stabilization. The six-anchor GEOM-INTERFACE assertion is untouched by this comparison. | The same quaternion representation computes the parity-sensitive Swan sum, while its monomial induction certifies all powers starting at one. |

This is a paper proof and an exact finite verifier. The results do not depend on a formal replay. [Canonical six-anchor register](../../STRENGTH_LEDGER.md#L13-L23)

## List B — High-impact load-bearing proved claims

1. The regular-minus-trivial character is strictly interior even using only nontrivial cyclic inducing characters. The real-deficit proof controls independent nonreal coordinates.
2. Every genuine finite-image representation, including every reducible representation, has eventual entire reduced tensor powers. The quantitative bound is \((N^2-1)\gamma^d\le1\), with the scalar and zero cases settled separately.
3. The faithful-image abelian slice is interior. The universal assertion about the original abelian slice is false. Section 3 gives a necessary and sufficient condition in the original group for each of the two restricted projected cones.
4. All nine character rings, all subgroup-linear inductions, seven threshold systems, and every finite and infinite exponent range in §5 have exact certificates. The spin doublets need power 12 in the full Hecke cone and only cyclic subgroups on the odd slice.
5. The raw integral pole cutoffs and the exhaustive real monomial implications in §6 follow from the character tables. The tetrahedral theorem independently proves entirety at tensor power one for all three doublets.
6. The cone descriptions in §7 cover unbounded symmetric degrees and arbitrary tensor word lengths. The \(S_5\) linear twist closes the formal mixed cone; a nontrivial exact dual survives the entire nonlinear family there and in each of the other four larger groups.
7. The quaternion calculation separates the geometric threshold 6, the analytic certificate threshold 1 and a normalized Swan sequence alternating forever.

## List A — Remaining open gaps

1. For the two archived universal statements the outstanding arithmetic question is cancellation at degree one, including the \(A_5\) three-dimensional pair and the nonnormal quintic quotient at complex zeta zeros. The false original-group interior assertion and the wrong projected \(A_5\) threshold are settled counterexamples.
2. For the non-monomial irreps not certified on the real interval in §6, the available inequalities allow negative orders. An arithmetic assertion that any of them actually has a real pole, or that the real-axis list is maximal among all possible analytic theorems, is unproved. Likewise the integer witnesses at \(m_{\max}+1\) certify optimality of the method only.
3. Finite conjugacy data cannot supply an independent entireness theorem for a newly adjoined small power or unknown twist. Pure powers leave axes unresolved in all five larger groups tested. A classification of pure-power closure for every non-monomial group is not established here. Existence of closure with nontrivial mixed factors is settled.
4. No ERH zero-free region or growth estimate, new all-exponent \(abc\) estimate, or quantitative modular-degree bound follows. A motivic identity using information beyond equality of the two thresholds or eventual normalized Swan remains open.
