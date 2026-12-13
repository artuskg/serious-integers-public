# Wave 20 · Six approaches to fourteen archive files

## 1. LOAD-BEARING PROVED

### 1.0 What is proved and what was tested

**Gate C stays 0/6. No new whole file closes among the 14 requested files**, either unconditionally or by adjoining the designated imports. The contribution consists of proofs on specified classes, reductions with unchanged constants, and obstructions to particular proofs. The denominator 41 describes the immutable archive. This lane adds zero to either whole-file tally across it and makes no assessment of progress on the other 27 files.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** At `600857999a4a71e24541f4d2329470cd9f03e065` all 41 files in *the archive* *(private archive)*, the extracted directory and the pinned tree agree. Archive SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 346624 bytes, tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. All 106 *frozen statement digests* *(pinned Tier-1 external import)* matched. Sources include `c540669`, `b005382`, `d7d189b`, `df33ec1` and [Batch E](astra63_w20_intake7_batch_e_p1_geometry.md) at `74f7edd`. Later comparisons cite their own sections. No build or formal certification. Throughout, **PROVED-FULL** applies to exactly the tagged mathematical assertion or implication. **Unchecked** flags a paper argument awaiting separate review, including when individual calculations were replayed. Only audited premises can be promoted downstream.

The six simultaneous assignments used these execution settings.

| Seat | Archive rows | Model | reasoningEffort | Main issue |
|---|---|---|---|---|
| S1 | 04, 10 | gpt-6.3-astra | max | Nonnegative orders in the compositum |
| S2 | 09 | gpt-6.3-astra | max | Embedded fields at printed exponents |
| S3 | 40, 41 | gpt-6.3-astra | max | Integral data, orbit height and equations |
| S4 | 06, 07, 08, 36 | gpt-6.3-astra | max | Uniform witnesses and exceptional sets |
| S5 | 17, 28, 29, 35 | gpt-6.3-astra | max | Good reduction, images and torsion |
| S6 | 19 | gpt-6.3-astra | max | Strict asymmetric expansion |

**Import key.** Each letter below in an implication carries the corresponding full *trusted external assumption* *(pinned Tier-1 external import)*. Classical theorems cited by name have their usual mathematical scope. No internal upstream proof is being assessed. Write $T_0(x)=x$, $T_{h+1}(x)=2^{T_h(x)}$.

* E = [trusted_external_import | openai/math@0a7d702b | 384.01 extended_riemann_hypothesis and HeckeArtin.exists_artinLFunction], *Dedekind interface* *(pinned Tier-1 external import)*. F = [trusted_external_import | openai/math@0a7d702b | LFunction_ne_zero_of_seven_eighths_lt_re]. E also supplies the needed quadratic zero-free strip by zeta factorization and the boundary theorem.
* A = [trusted_external_import | openai/math@0a7d702b | SharpHigherABC.sharp_higher_abc], A0 = [trusted_external_import | openai/math@0a7d702b | EffectiveABC.log_radical_bound]. V = [trusted_external_import | openai/math@0a7d702b | TruncatedVojta.truncated_height_inequality and Vojta Theorem 13.1]. EV and UV denote [trusted_external_import | openai/math@0a7d702b | EffectiveVojta and UnboundedVojta, stated interfaces]. See *the family note* *(pinned Tier-1 external import)*. A qualitative Mordell consequence only supplies finiteness unless a numerical version is specified.
* H = [trusted_external_import | openai/math@0a7d702b | Hodge Theorem H.1, paper], Z = [trusted_external_import | openai/math@0a7d702b | Effective-ZP §§2–4, Lemma 3.2 and optimal degree and listing results]. The *frozen Hodge note* *(pinned Tier-1 external import)* places H.1 under family **382**. Keep this distinct from the prompt's 383.03 shorthand. The *ZP interface* *(pinned Tier-1 external import)* has its own domain and constants.
* [trusted_external_import | google-deepmind/formal-papers@6fbdced1 | frozen arithmetic interfaces] and [trusted_external_import | google-research/symmetric-q-stability-lean@d891d0d7 | frozen stability interfaces] retain their assigned status. No new step needs a stronger conclusion from either.

### 1.1 S1 · Orders, solvable pairs and the odd-order obstruction

**PROVED-FULL [theorem | unchecked | class] · the positive induction range.** Work over the intersection of the two fields. In a common Galois closure take $G=\langle H,J\rangle$, $D=H\cap J$, $P_H=\mathbb C[G/H]$. The field product in [10:15–22](../../statements_only/statements_only/DedekindConjecture.lean#L15-L22) asks for
$$
             B(H,J)=P_D-P_H-P_J+1.
$$
It is an actual nontrivial-constituent representation. Pull both function spaces into $P_D$. Their intersection consists of the constants by generation. The resulting quotient has no invariants by exactness. For the other clause use $P_H-1$ over the smaller field. At a ramified prime the invariant basis of a permutation representation consists of inertia-orbit sums, and Frobenius cycles on these orbits have lengths the residue degrees. Their determinants therefore give exactly the local zeta ratios. For [04:27–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) the congruence in `IsFrobeniusAt` forces stabilization of the prime and fixes the inertia coset. Different primes are conjugate. Thus every allowed family has these same factors, the restricted map exists, and absolute convergence for real part above one gives the unordered inverse product by the ordinary prime-ideal norm bound. These identities license induction, inflation and direct sums with the literal witnesses.

Call a character positive here if it belongs to the nonnegative **rational** cone of induced linear characters. For a true character without trivial constituent this suffices. Clear denominators, use Hecke holomorphy and then divide orders of the meromorphic Artin function. No branch of a root need be chosen. The cone is closed under products by Mackey and under induction. The augmentation $P_H-1$ is positive in a solvable group by Uchida–van der Waall, or directly by a chain of maximal inclusions. A primitive solvable permutation image has a regular elementary abelian minimal normal subgroup (its orbits are blocks, and faithful transitive abelian actions are regular). Fourier lines of its nontrivial characters are permuted transitively within each dual orbit. Each orbit gives a representation induced from the stabilizer of a line. Induce the successive differences up the chain. In arbitrary groups a **subnormal** inclusion suffices by Aramata–Brauer on each normal quotient (the regular augmentation is a rational positive sum), and transitivity.

If $HJ=G$, then $P_HP_J=P_D$, so $B=(P_H-1)(P_J-1)$. In particular this works for all solvable linearly disjoint pairs over the intersection and for two Galois fields even with nonsolvable groups. For a recursive test **without** $HJ=G$, choose $H\le U\triangleleft G$ proper (the nested case is immediate), $I=J\cap U$, $V=\langle H,I\rangle$. In notation with ambient group indicated,
$$
 B_G(H,J)=B_G(U,J)-\operatorname{Ind}_U^G(P_V^U-1)
                  +\operatorname{Ind}_V^G B_V(H,I).
$$
The first term is the product case since $UJ=G$. Thus in a solvable group, if $V=U$ and the inner pair is settled the outer pair follows. More generally it suffices that the product term dominates the middle induction in the positive cone and the last term is positive. For example $V=U$ and $HI=U$ suffice in a solvable group (then $HJ=G$ as well). A genuinely recursive case is obtained from the order-24 exceptional pair below by adjoining a direct central cyclic factor to $G$ and $J$, keeping $H$ fixed and taking $U$ the original group. Here $V=U$, $HJ\ne G$ and the inside is settled analytically. A subnormal chain alone does not license discarding the **negative** term.

For solvable Galois closures [10:10–13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13) thus holds without any import. For group $\mathrm{SL}_2(\mathbb F_3)$ all irreducibles are linear, the monomial three, or the three twists of the tetrahedral two. The latter are covered over number fields by solvable projective degree-two automorphy (Langlands–Tunnell, including finite twists). This pays for the two untwisted copies in the 12 ordered exceptions of [Paid 2 §1.3](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L95-L101), and indeed for **every** pair there. The same proof gives both files on groups whose irreducibles are induced from lines or such two-dimensional representations. It does not use oddness at a real place as a hypothesis on the Artin function.

#### Reduction at the intersection and the primitive case

**[theorem | unchecked | universal]** In the following argument $C=H\cap J$, $F=K\cap M$, $\pi_H=P_H$, and $E/F$ locally denotes the splitting field. Assume all nested quotient inequalities. It suffices to test compositum pairs for which **both H and J cover their intersection** in the subgroup lattice.

Write $u(A)=\operatorname{ord}\zeta_{E^A}$, and $\delta(H,J)=u(H\cap J)+u(\langle H,J\rangle)-u(H)-u(J)$. If $C<U<H$, put $B=\langle U,J\rangle$. Then

$$
\delta(U,J)+\delta(H,B)
=\delta(H,J)+u(H\cap B)-u(U)\le\delta(H,J).
$$

Use lexicographic induction on $([G:C],[H:C]+[J:C])$. The first pair reduces the second coordinate. The second pair has larger intersection. Comparable pairs give equality.

Compare [the simultaneous analysis §1.3](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md). The sign here is why a test restricted to maximal subgroups of the join is insufficient.

**[theorem | unchecked | class]** For solvable $G$, the compositum clause holds whenever **one** of $K/F,M/F$ is primitive. The other field can be arbitrary inside the solvable closure.

The proof uses four steps.

1. Every solvable permutation augmentation is a nonnegative sum of monomial characters. For a maximal inclusion, quotient by its core. The resulting primitive solvable action has a regular elementary abelian normal subgroup $N$. Fourier decomposition of $\mathbb C[N]$ gives the augmentation by induction of the nonzero weight lines. General inclusions follow by induction in stages. This gives the Uchida–van der Waall quotient result.
2. Suppose $H$ is maximal. Put $A=\operatorname{core}_G H$, $X=\pi_C-\pi_J$, $Y=\pi_H-1$. Step 1 gives a monomial decomposition of $X$. Both its $A$-fixed and complementary parts are monomial sums. Indeed, for $\operatorname{Ind}_U^G\mu$, the fixed part is zero unless $\mu$ is trivial on $U\cap A$. Otherwise extend $\mu$ trivially over $A$ to $\tilde\mu$ on $AU$. The complement is induced from $\tilde\mu(\pi_U^{AU}-1)$.
3. Work in $G/A$. For each nonzero $N$-weight $\lambda$, its stabilizer $T$ acts on $Y_\lambda$ through one linear character $\nu$. The $\lambda$-part of $X^A$ is a monomial sum in $T$, by Mackey restriction and the same extension argument with $\lambda$ in place of the trivial weight.
4. Genuineness of $X-Y$ ensures an inducing summand containing $\nu$. By reciprocity it is $\operatorname{Ind}_U^T(\nu|_U)$. Subtracting $\nu$ leaves $\nu(\pi_U^T-1)$, again monomial. Induce back and sum the weight orbits.

The resulting monomial sum has no trivial constituent, so every inducing line is nontrivial. Hecke proves entirety.

**PROVED-FULL [counterexample | unchecked | class] · the enlarged cone still fails.** For odd primes $p,q$ with $q\mid p+1$, set $k=(p+1)/q$. Let $E$ be the exponent-$p$ Heisenberg group $(v,z)$ with multiplication $(v+v',z+z'+\det(v,v')/2)$ on $\mathbb F_p^2\times\mathbb F_p$. Let $H=C_q$ act via an order-$q$ norm-one scalar in $\mathbb F_{p^2}$, hence irreducibly and with determinant one. In $G=E\rtimes H$ take $J$ the conjugate by a noncentral element of $E$. Then $D=1$ and $\langle H,J\rangle=G$. Indeed the nonzero translation difference generates the plane under $H$, and commutators recover the centre. These are realizable subgroup configurations over number fields by Shafarevich's solvable inverse Galois theorem.

Fix a nontrivial central character. Its unique irreducible on $E$ has degree $p$ (induce an extension of the central character from a maximal abelian subgroup). It extends over $H$ by rescaling an intertwiner to have $q$th power one. The $q$ twists $V_i$ exhaust this central block. On $\operatorname{End}(V_0)$ the $p^2$ matrices of representatives for $E/Z$ form a basis by trace orthogonality. Each nonidentity complement element permutes these lines with just the scalar line fixed. Hence its squared absolute character is one. The multiplicities $f_i$ on $H$ have sum $p$ and $q\sum f_i^2=p^2+q-1$. Thus $\sum(f_i-k)^2=1$ and after labelling $f=(k-1,k,\ldots,k)$. In particular $B$ has multiplicities $v_i=p-2f_i$.

The integral functional $\lambda=(k-p,k,\ldots,k)$, zero on other blocks, is nonnegative on **all** induced lines, even on all inductions of degree at most two. In fact its restriction as a virtual character to every proper subgroup is genuine. Inside $E$ this follows from $\sum\lambda_i=1$. Otherwise the intersection with $E$ projects to an invariant subspace of the plane. A full image forces the whole group by commutators. Hence a proper subgroup surjecting onto $H$ lies in a conjugate of $ZH$ by Sylow conjugacy. On that product the multiplicities are $kp-p f_i$, all nonnegative. On $G$ itself irreducibles in the block have degree $p>2$. Nevertheless
$$
 \langle\lambda,B\rangle=k(q-2)p-p\big((q-2)k+1\big)=-p .
$$
This separates even if auxiliary finite extensions are allowed for these inductions. Taking invariants of a larger kernel on an induced module amounts to induction from the projected subgroup of the kernel-intersection invariants, still of dimension at most two (average on each kernel orbit of cosets). The functional obeys the solvable quotient inequalities too. At $p=5,q=3$ this is order 375, $v=(3,1,1)$ and $\lambda=(-3,2,2)$ of degree five. This is a virtual order pattern, **no assertion of an actual zero or pole**. In particular even positivity on every proper subgroup does not close all solvable composita by this method.

#### Quadratic descent under E

**[implication | unchecked | class]** The next argument uses analytic information beyond subgroup restrictions.

Additional classical inputs are cyclic automorphic base change and descent, strong multiplicity one, standard cuspidal functional equations, and Rankin–Selberg continuation with the simple pole for a unitary cuspidal representation against its dual.

Suppose $E/F$ is quadratic, $\rho$ is finite-image irreducible of odd dimension, and $\rho|_E$ is irreducible and cuspidally automorphic. Assume for every image element $g$ outside the index-two subgroup that

$$
\rho(g)^4\text{ is scalar},\qquad |\chi_\rho(g)|=1.
$$

**Under 384.01, $\rho$ is automorphic at almost all places and its Artin function is entire.**

**Step A. Local discreteness.** Descend the invariant cuspidal lift to $\Pi/F$. Its central character differs from $\det\rho$ by at most the quadratic character. Odd dimension permits correcting it by that twist.

At good inert places write $A,B$ for the Satake and Artin matrices. Then $A^2\sim B^2$, $\det A=\det B$. Normalize both by a common scalar so their eigenvalues are fourth roots of unity.

The numbers of real and imaginary eigenvalues agree separately. A trace of norm one determines their signed multiplicities up to one sign, which the determinant fixes. Every other possibility has squared norm at least five. The same dichotomy holds at odd powers, and even powers agree.

Consequently, for every good $v,k$,

$$
\Delta_{v,k}=|\operatorname{tr}A_v^k|^2-|\operatorname{tr}B_v^k|^2\ge0,
\qquad
|\operatorname{tr}A_v^k-\operatorname{tr}B_v^k|\le\Delta_{v,k}.
$$

**Step B. Critical-line frequency bound.** Omit a finite set $S$ consisting of complete rational-prime fibres and form

$$
R(s)=\frac{L^S(s,\Pi\times\widetilde\Pi)}
{L^S(s,\rho\otimes\bar\rho)}.
$$

Both poles at one are simple. By 384.01 the denominator has neither zero nor pole on $1/2<\sigma<1$. Therefore $R$ has no real pole to the right of $1/2$.

The logarithmic derivative $-R'/R$ has nonnegative Dirichlet coefficients $\Delta_{v,k}\log Nv$. If its real abscissa exceeded $1/2$, Landau's theorem would require a singularity there. A zero of $R$ would give a negative residue, impossible by positivity. Thus the abscissa is at most $1/2$. Here omission at finitely many places multiplies the Rankin–Selberg numerator by polynomials in inverse norms, nonzero at one by the local bounds for unitary generic components. The omitted finite-image factors are invertible for positive real part. The same reasoning works after a finite order twist since the endomorphism representation is unchanged.

Put $x=k\log Nv$ and $b_x=\sum_{k\log Nv=x}\Delta_{v,k}\log Nv\,e^{-x/2}$. Then

$$
\boxed{\sup_{j\ge1}\sum_{j\le x<j+1} b_x<\infty.}
$$

Here the transfer of E to the Brauer factors uses factorization of each finite abelian extension zeta into its finite-order Hecke factors. No interior pole can cancel a zero in that factorization.

For details, the Laplace transform of this positive measure is meromorphic near zero with at most a simple pole. Choose a nonnegative squared-sinc kernel majorizing a positive constant on $[-1,1]$, with Fourier support sufficiently close to zero. Convolution against its translate is uniformly bounded after Abel regularization. The regular part is bounded by the Fourier $L^1$ norm, while the principal part $r/s$ contributes at most $|r|\|\kappa\|_1$. Let the Abel parameter approach zero.

**Step C. Boundary rigidity.** The good-prime logarithm of $L(\Pi)/L(\rho)$ on the line has frequencies $x$ and coefficients

$$
a_x=\sum_{k\log Nv=x}
\frac{\operatorname{tr}A_v^k-\operatorname{tr}B_v^k}{k}e^{-x/2}.
$$

Steps A–B give $\sum_{j\le x<j+1}|a_x|\ll1/j$. Hence its series converges in $L^2$ uniformly on every translated unit interval. Indeed, testing against a smooth majorant of that interval bounds the squared norm of the tail by

$$
C\sum_{j\ge J}\left(\sum_{j\le x<j+1}|a_x|\right)^2\ll J^{-1}.
$$

This follows directly by grouping the rapidly decaying Fourier cross terms into unit bands.

Let $f(t)$ be the imaginary part of the boundary logarithm. Both completed functional equations give, for fixed $h$, away from the discrete divisor,

$$
e^{2i(f(t+h)-f(t))}
\prod_{p\in S_{\mathbb Q}} B_{p,h}(t\log p)
=e^{ich}+o(1),\qquad t\longrightarrow+\infty,
$$

where the omitted local phases have modulus one. Equal gamma degrees imply the gamma-ratio increment tends to one by Stirling. The line divisor causes no ambiguity after exponentiating twice.

Approximate $f$ by finite prime sums using the uniform local $L^2$ estimate. Kronecker independence of the $\log p$'s factors the long-time mean into circle means, each of modulus at most one. The displayed identity forces the limiting mean to have modulus one. Therefore every individual good-prime factor must have mean of modulus one.

For a good rational prime $p$, its continuous logarithmic phase $f_p$ thus has constant increments modulo $\pi$ for every $h$. Continuity and integration make each increment zero. Its Fourier series has zero mean, so $f_p=0$, and the one-sided frequency expansion gives $a_x=0$ for every frequency in that prime fibre.

Finally apply the same argument to quadratic Hecke twists. At any good odd rational prime, weak approximation prescribes independently the unramified signs at its places. This separates every odd-power local trace, and even powers already agree. Newton identities give the desired almost-everywhere equality.

Restoring the finite missing Artin factors is harmless on $\Re s>0$. Brauer and reflection handle the complementary region. This proves the lemma.

#### Application to solvable groups of order below 216

**[implication | unchecked | class]** Use the preceding lemma, Langlands–Tunnell and, for the order-160 case, the additional classical exterior-square transfer for $\mathrm{GL}_4$.

Reduce an irreducible by induction in stages to a faithful primitive irreducible of a solvable section $G$. Every abelian normal subgroup is scalar. Write $Z=Z(G)$ and take a minimal nontrivial normal $N/Z$. The commutator pairing is nondegenerate alternating, so

$$
|N/Z|=p^{2a},\qquad p\mid |Z|,\qquad
G/(NC_G(N))\hookrightarrow\operatorname{Sp}_{2a}(p)
$$

with irreducible action. The kernel assertion follows because a central automorphism of $N$ comes from its commutator pairing.

For $|G|<216$ the possibilities are as follows.

- $p=2,a=1$. If $C_G(N)=Z$, the quotient acting on $N/Z$ is $C_3$ or $S_3$. The faithful central type on $N$ has degree two, and its projective multiplicity space must be one-dimensional by primitivity. Restrict first to the normal $C_3$, whose eigenspaces would otherwise give an imprimitivity system. Langlands–Tunnell applies.
- A larger centralizer would supply a second commuting minimal symplectic section. The order bound forces two copies of $\mathbb F_2^2$, with common acting quotient of order at most six. The irreducible actions are equivalent. Their diagonal is an invariant totally isotropic subspace, producing a prohibited noncentral abelian normal subgroup.
- $p=3,a=1$. The faithful irreducible acting quotient in $\mathrm{SL}_2(3)$ of order at most seven must be $C_4$. This forces order 108 and $G=P\rtimes C_4$, where $P$ is the exponent-three Heisenberg group. The cube map on $P/Z$ vanishes by irreducibility. The faithful cubic representation of $P$ is induced from a line of a normal abelian subgroup of index three and is cuspidally automorphic by cyclic induction. Apply the quadratic lemma twice, first to $P\rtimes C_2$, then to $G$. At both steps the nonidentity rotation acts without fixed vectors on $P/Z$, and $\operatorname{End}(V)$ contains every weight of $P/Z$ exactly once. Thus the squared trace is one off the subgroup, with fourth power scalar. The central extension of the order-four action splits by coprimality.
- $p=2,a=2$. An irreducible action on four binary coordinates of order at most six requires $C_5$, giving order 160. Write $G=P\rtimes C_5$. The faithful degree-four representation $V$ of the extraspecial $P$ is monomial and automorphic by cyclic induction along a chain. Descend and normalize determinant one. The exterior square on $P$ consists of one trivial character and a five-element orbit of nontrivial characters, since $V\otimes V$ contains all 16 characters of $P/Z$ once. Exterior-square transfer, cyclic base change and strong multiplicity one force the exterior square of the descent to be the trivial line plus that orbit's automorphic induction. The remaining line is trivial by determinant. At a nonsplit place normalize the eigenvalues to fifth roots. The exterior-square spectrum has two ones and the four nontrivial fifth roots. The determinant-one reciprocal pairs must then be $\{\zeta^{\pm1},\zeta^{\pm2}\}$, exactly the Artin spectrum.
- Higher $a$ and $p\ge5$ violate the order bound or irreducibility of the acting quotient.

This also gives an unconditional infinite family using only the first case, namely solvable groups with $32\nmid |G|$ and $p^3\nmid |G|$ for every odd prime $p$.

The numerical cutoff $216$ is a proved range subject to the stated import and audit qualifications. No optimality claim is intended.

#### Cyclic cubic descent closes the order-375 example [implication | unchecked | class]

The same analytic argument also works for a cyclic **cubic** step, in dimension $d$ prime to three, if the restriction is irreducible cuspidally automorphic and every outside matrix has scalar cube and trace of modulus one. This reaches all the groups $E\rtimes C_3$ above, for every odd prime $p\equiv -1\bmod 3$.

Indeed, normalize the central character of the descent by a cubic twist, possible since $3\nmid d$. At an unramified inert place $A^3\sim B^3$ is scalar. After a common unit scaling the spectra consist of third roots of unity. For multiplicities $(a,b,c)$ the trace has squared norm
$$
  a^2+b^2+c^2-ab-bc-ca
   =d^2-3(ab+bc+ca)\equiv1\bmod 3.
$$
Norm squared one forces two equal entries and a third differing by one, by summing the three squared differences. The dimension fixes the sign of this difference, and the determinant fixes the exceptional root. Thus either the spectra agree or the squared norm is at least four. The discrepancy inequality in Step A follows since $1+\sqrt u\le u-1$ for $u\ge4$, also for the conjugate powers. Multiples of three agree automatically. The rest of Steps B and C applies verbatim to the untwisted **global** Euler product. Indeed vanishing of each grouped $a_x$ suffices for equality of the two incomplete functions. For matching at individual places repeat with order-three Hecke twists, prescribing unramified local cubic characters at the finitely many places over any one good rational prime by Grunwald's theorem for odd order. These prescriptions separate every power prime to three.

In the Heisenberg example a nontrivial central block has degree $p$ and restricts to a cuspidal induction from an index-$p$ maximal abelian subgroup, whose distinct conjugate lines ensure cuspidality. The endomorphism basis above gives trace modulus one on every nonidentity complement coset, and the cube is central because the rotation has no fixed vector. Representations trivial on the centre come from an abelian group by a cyclic extension and are monomial by the same Fourier argument. This proves Artin holomorphy and both Dedekind tests throughout these towers, including the formal negative example. For a general complement prime the displayed congruence and lower bound on the trace norm are unavailable.

**PROVED-FULL [equivalence | unchecked | class] · nonsolvable orders.** Under E, for the endpoint-free completion of any nontrivial-constituent module, the signed line measure
$$
 \nu=\sum_\gamma \operatorname{ord}_{1/2+i\gamma} A\,
        (1+\gamma^2)^{-1}\delta_{(1+i\gamma)/(1-i\gamma)}
$$
has finite variation by Brauer and genus one. Hecke edge nonvanishing and reflection take care of the endpoints and exterior. For each $N$ take masses against $N^{-2}|\sum_{j<N}(z/\eta)^j|^2$ at the $N$th roots $\eta$. The sum of the negative parts tends to $\nu^-(S^1)$, also dyadically, since the kernels sum to one and leak at most $4/(N\delta^2)$ beyond chord $\delta$. First separate finitely many atoms, then truncate the tail in variation. Thus zero limiting negative mass for each $B$, respectively each augmentation or each irreducible, is exact. The jets at $3/2$ in [D2](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L190-L220) supply the moments. No positivity is gained by taking a transform.

Specifically in $A_5$ use [R14 §§1.1–1.3](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L19-L67), with orders $(m,x,y,z,w)$ in degrees $(1,3,3,4,5)$, $p'=x+y$. In the seven inequalities $m,m+z,p',p'+z,w,x+z+w,y+z+w\ge0$, the exceptional compositum sign is $R=p'+4z+3w$. For $m=1$, $R<0$ forces $z=-1,w=0,p'=2,3$ with $x,y\ge1$ (if $w\ge1$, use $p'+z\ge0$). Equivalently the reduced rank $[m+z]+9[p'+z]+25[w]$ is 9 and top order $m+3p'+4z+5w$ is 3 or 6, where brackets test nonzero modulo 5. Indeed rank 9 forces $z\equiv-1,w\equiv0$, and size then forces exactly those values. The checker obtains ranks by actual row reduction on 60 permutations. For **both** row 10 clauses over all subfields one needs $z\ge0$ (quintic augmentation), sufficient because permutation multiplicities on the conjugate triplets agree. For row 04 the two individual triplet signs also matter. One may apply the signed test directly to the four, with no rank approximation or simple-base assumption. Off base zeros $m=0$ already forces $z\ge0$. At top order at most one the Heilbronn character, genuine on cyclic groups, has norm at most one, so is zero or a single positive irreducible by integrality. These observations leave the other orders unresolved.

#### Nonsolvable consequences

**$S_5$ — [equivalence | unchecked | class].** In an $S_5$ tower, the two Dedekind clauses together are equivalent to Artin holomorphy for the whole group.

Let $s$ be the sign, $U$ the standard four, $Y$ the five from the degree-six affine-normalizer action, and $W=\wedge^2 U$. The seven irreducibles are

$$
1,s,U,Us,Y,Ys,W.
$$

The quintic and sextic quotients give $U,Y$. Their composita with the discriminant quadratic field give $Us,Ys$, since neither stabilizer is contained in $A_5$. The sign is Hecke, and $W$ is induced from either faithful order-four line of $F_{20}/C_5$, inflated to $F_{20}$ (its induction has values $6,0,-2,0,0,0,1$ on $1,2,2^2,3,3\,2,4,5$). This proves the converse. For the other direction use [R6](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1168-L1217). Here the tower includes the base over which the displayed group is realized and the corresponding intermediate-field tests.

In $S_5\times C_2^r$ the same tests give $U,Y$ twisted by any quadratic line outside the $S_5$ factor, by composing the original fields with the corresponding quadratic field (also using the product with the sign). The twists of $W$ remain induced. Inside the associated $A_5$ subextension, induction of either triplet gives $W$, so $x=y$. At a simple base zero the R14 order-six failure is therefore impossible. Only the order-three packet survives.

**$2.A_5$ — [equivalence | unchecked | class].** Use the character notation of [R3:170–204](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L170). Write $p=x+y$, $z=n_4$, $w=n_5$, and $a,b,c,d$ for the spin orders in dimensions $2,2,4,6$. Put

$$
R=p+4z+3w,\quad Q=a+b+d,\quad
B=\operatorname{ord}\frac{\zeta_L}{\zeta_{L^Z}},\quad
v=\operatorname{ord}\frac{\zeta_{L^{C_5}}}{\zeta_{L^{C_{10}}}}.
$$

Tetrahedral induction gives $Q\ge0$. Character induction gives
$$
B=2Q+4(c+d),\qquad v=2d.
$$

**All compositum clauses in the tower are equivalent to**

$$
\boxed{R\ge0,\qquad R+B\ge2v.}
$$

All quotient and compositum clauses together are equivalent to $z\ge0,\ R+B\ge2v$.

Indeed when both subgroups contain the centre, projection is exact. When only the first contains it and $J$ avoids it, the extra term is induced from $JZ$ and equals the central sign times the permutation augmentation for $H\cap J$ in $J$. This is monomial since $J$ is solvable. Subgroups avoiding the unique involution have odd order, leaving $C_3,C_5$ as the only nontrivial possibilities. Proper joins lie in binary dihedral or binary tetrahedral groups, already covered by lines and Langlands–Tunnell. For full joins the three orders are

$$
D_{41}=p+3w+2Q,\quad
D_{73}=R+B-2v,\quad
D_{57}=(D_{41}+D_{73})/2.
$$

Thus the only additional sign uses two quadratic zeta ratios. Also $B\ge v$, by $a+c+d,b+c+d\ge0$. At $B=2$ the sole possible negative spin contribution has $(a,b,c,d)=(0,0,-1,1)$, and fails exactly when $R<2$. This is a sharp formal obstruction.

#### Isolating the simple-zero contribution under E

**[equivalence | unchecked | class]** There is a prime-side limit for the exact weighted contribution of the simple-base-zero rank-nine failures, requiring no individual root matching.

For each completed factor $A$ use the moments in [D2:192–215](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L192), including the endpoint-corrected completed base zeta. Write $D_{A,N}(\eta)$ for the same normalized transform evaluated at arbitrary unit $\eta$. Define

$$
T_{A,N}(\eta)=\frac{D_{A,N}(\eta)}{|1+\eta|^2/4+1/N}.
$$

Take the outer grid of size $M=N^3$ and its positive base-zeta weights $d_{F,M,j}$. For any bounded continuous function $\Phi$ of finitely many order coordinates,

$$
\lim_{N\to\infty}\sum_{j<M}d_{F,M,j}\,
 \Phi\big((T_{A,N}(\eta_{M,j}))_A\big)
=\sum_\gamma\frac{m_\gamma}{1+\gamma^2}\,
 \Phi\big((n_A(\gamma))_A\big).
$$

For a fixed base atom, the outer mass outside chord radius $N^{-5/4}$ is $O(N^{-1/2})$ by the D2 bound. On that arc the inner kernel varies by $O(N^{-1/4})$. Its central value converges to the signed weight by dominated convergence. Divide by the limiting positive $\lambda_\gamma$, then truncate the outer finite measure.

Put
$$
I_k(t)=\operatorname{sinc}^2(\pi(t-k)),\qquad
C_5(t)=\frac1{25}\left|\sum_{\ell=0}^4e^{2\pi i\ell t/5}\right|^2.
$$
At integers these select equality and divisibility. With $D=m+3p+4z+5w$, use

$$
\Phi=I_1(m)C_5(m+z)\bigl(1-C_5(p+z)\bigr)C_5(w)
       \bigl(2I_3(D)+I_6(D)\bigr).
$$

By [R14:54–67](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L54), the limit is exactly the weighted negative degree-37 mass contributed by simple base zeros. This respects the integral rank test by applying a continuous selector before taking the limit.

### 1.2 S2 · Ten counting and torsion clauses

**PROVED-FULL [equivalence | unchecked | universal].** Use [ClassGroupsAndFields.lean:30–68](../../statements_only/statements_only/ClassGroupsAndFields.lean#L30), [80–96](../../statements_only/statements_only/ClassGroupsAndFields.lean#L80) and [104–140](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104).

The actual names are `CountingFields.ClassGroupTorsionWith`, `CountingFields.MalleUpperWith`, and their counterparts in `Arithmetic.Variants.ExplicitInequalities.Torsion`. There is **no** bare `ClassGroupTorsion` or `MalleUpper` declaration. `Statement` conjoins `CountsFiveExponentials` and `countsSixExponentials`.

Put
$$
 \theta=(g+1)^{-1},\quad C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6),
 \qquad B(g)=T_6((g+2)^{27}).
$$

| Clause | Refined bound | Coarse domain and bound |
|---|---|---|
| `UnramifiedOutsideWith` | $C(d,g)m^\theta$ | $d\le g,\ B(g)m^\theta$ |
| `DiscriminantMultiplicityWith` | $C(d,g)D^\theta$ | $d\le g,\ B(g)D^\theta$ |
| `NearlyLinearWith` | $C(d,g)X^{1+\theta}$ | $d\le g,\ B(g)X^{1+\theta}$ |
| `MalleUpperWith` | $C(d,g)X^{1/a+\theta}$ | $d\le g,\ B(g)X^{1/a+\theta}$ |
| `ClassGroupTorsionWith` | $C((d+1)\ell,g)\lvert D_K\rvert^\theta$ | $d,\ell\le g,\ B(g)\lvert D_K\rvert^\theta$ |

The first four count **embedded** subfields, with finiteness separately required. Torsion counts every element killed by the positive integer $\ell$, including the identity. The refined $g$ is independent of $d,\ell$.

The inherited exact equivalence remains decisive. Refined support $U$ generates all ten clauses by fixed-discriminant inclusion, inertia codimension, summing $m\le X^{1/a}$, and counting embedded cyclic unramified extensions with weights $\varphi(h)$ for $h\mid\ell$. The torsion constant pays $\ell C(d\ell,g)$, and $7(g(g+1)+4)^4+6\log_2(g+1)\le(g+2)^{27}$ pays coarse conversion. [Exact proof, lines 176–190](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L176).

#### Sufficient ranges [implication | unchecked | class]

Here the rows can overlap. An unqualified estimate is unconditional on paper, and `all` means every refined $g$ and every eligible coarse $g$. These are sufficient ranges.

| Family | Support | Fixed discriminant | Nearly linear | Malle |
|---|---|---|---|---|
| $d=0,1,2$ | all | all | all | all |
| $d=3$ | $g\le1$ | $g\le2$ with F or E | all | all |
| $C_4,V_4,D_4$ | all | all | all | all |
| Primitive quartics together | $g=0$ | $g=0$ | **all** | $a=1$ all, $a=2$ through $g=2$, $a\ge3$ empty |
| $A_4$ alone | $g=0$ | $g\le1$ | all | **$a=2,\ g\le2$** |
| $C_5$ | all | all | all | all |
| $D_5$ | $g\le1$ | $g\le3$ unconditional, $g=4$ imported | all | **$a=2,\ g\le6$** |
| $F_{20}$ | $g=0$ imported | $g\le1$ imported | all | $a=2,\ g\le1$ |
| All quintics | open in general | $g=0$ | **all** | $a=1$ all, $a=2$ through $g=1$, $a\ge3$ all |
| Nilpotent normal closure, all $d$ | **all** | **all** | **all** | **all** |

Torsion additionally closes for $\ell=1$ in every degree, all quadratic $2$-powers, all $p$-powers over fields with $p$-group normal closure, **all $d,\ell$ through refined $g=1$** by the argument below, and $(d,\ell)=(3,2),(4,2)$ through refined $g=2$. Quadratic $\ell=3,g=2$ follows from the trusted analytic input.

Use [Batch A](astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md#L142-L155) for the $2^{90}\sqrt m$ cubic and corresponding prime-dependent dihedral support estimates, [Batch B](astra63_w20_intake4_batch_b_p0p1_arithmetic.md#L424-L428) for the $2^{56}X$ embedded cubic count, [Carbon 4](carbon_w20_ultrab_seat4_o_targets_bmy_classgroups_es.md#L43-L49) for imprimitive quartics and [Carbon 8](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L103-L113) for the index test. Indeed a prime $p\mid d$ supplies by Cauchy an order-$p$ permutation of index at most $d-d/p$. In degree five, the transitive groups $C_5,D_5,F_{20},A_5,S_5$ have least positive indices $4,2,2,2,1$ respectively. For $d=1$ there is no nonzero index. At $d=0$ the field counts are empty. The imported entries use only E or F as specified below.

**PROVED-FULL [theorem | unchecked | class].** The following seven estimates address the unconditional entries of this table.

#### 2.1 Explicit linear degree-four and degree-five counts

The classical inputs are Bhargava, *The density of discriminants of quartic rings and fields*, Theorem 6, Proposition 18 and the existence of cubic resolvents, and *The density of discriminants of quintic rings and fields*, Theorem 5, Lemma 10, Proposition 15 and the existence of sextic resolvents. Their asymptotic constants alone do not supply the printed bound for every $X$.

Here is a short quantitative replacement for the counting step.

Use respectively
$$
 \mathbb R^2\otimes\operatorname{Sym}^2\mathbb R^3,\qquad
 \mathbb R^4\otimes\bigwedge^2\mathbb R^5,
$$
with $(r,s,N)=(2,3,12),(4,5,40)$. The real group is $\mathrm{GL}_r\times\mathrm{SL}_s$. Normalize the scalar to $\lambda\le X^{1/N}$.

Small integral representatives of each signature can be chosen with every coefficient bounded by 5. For quartics take $xz-y^2,z^2+A y^2+B x^2$, with $t^4+A t^2+B=(t^2\pm1)(t^2\pm4)$. For quintics use the skew matrix with upper entries, in lexicographic order,
$$
 (w+Ay,-Bx,x,y,0,y,z,z,w,0).
$$
Its Pfaffians cut out the twisted cubic together with $t(t^2\pm1)(t^2\pm4)=0$. The five distinct points form a projective frame. The Pfaffians are independent, so a stabilizer fixing the frame also acts scalarly on the other factor. These are nondegenerate representatives of the three signatures. Their integral nonzero discriminants have magnitude at least one.

Reduce the rows of the two real group matrices by integral basis changes. Size-reduced LLL with parameter $3/4$ gives product of row lengths at most $2^{n^2}$ times covolume in dimensions $n\le5$. Sort row lengths increasingly, correcting determinant signs. Record the integer parts $x_i$ of their consecutive base-two logarithmic gaps. Write $a_i,b_j$ for cumulative gaps in the two factors and center each vector by its average.

In one gap box, every coefficient has bound
$$
 B_{ijk}=2^{60}X^{1/N}
 2^{a_i-\bar a+b_j-\bar b+b_k-\bar b}.
$$
This bound still holds after independently adding smaller rows to larger rows by unit lower triangular integral matrices having entries $0,\ldots,2^{a_i-a_j}-1$ and analogously in the second factor. Indeed each new row length is at most five times the original. The $2^{60}$ allowance covers reduction, dyadic rounding, both row changes and the bounded representative.

There are at least $2^{R\cdot x}$ distinct resulting integral tensors per orbit, because the stabilizer is finite and a nonidentity unipotent has infinite order. Here
$$
 R_4=(1,2,2),\qquad R_5=(3,4,3,4,6,6,4).
$$
The naive integral box count is bounded by
$$
 3^N 2^{60N}X\,2^{F},\qquad
 F=\sum_{ijk}(m-a_i-b_j-b_k)_+,
 \quad m=\bar a+2\bar b-\log_2(2^{60}X^{1/N}).
$$

Under the stated real-orbit and parametrization theorems this counts all orders needed, even if an orbit gives multiple reduced tensors. For primitive quartics the three maximal cells
$$
 a13,\ a22,\ b11
$$
must have nonnegative log cap. Otherwise a rational pencil member is singular or the conics have a rational common zero. For irreducible quintics Bhargava's Lemma 10 gives the seven maximal cells
$$
 a25,\ a34,\ b15,\ b24,\ c14,\ c23,\ d13.
$$
Here the letter denotes the first-factor index. For example a vanishing bound at $a25$ kills both initial rows of the first skew matrix, and at $a34$ leaves only the last column and its negative transpose. Either gives a rational rank-at-most-two combination. At $c23$ the first three matrices have zero leading three-square skew block. Requiring the two remaining columns above the diagonal block to be proportional gives three homogeneous equations in three combination variables at a variable projective ratio. Their determinant gives a point of degree at most three, including the identically zero case. This contradicts the degree-five field scheme. The other pencil tests follow the cited lemma.

**Finite polyhedral calculation.** If $m>0$, divide the gap vector by $m$. The resulting nonnegative vector satisfies $W_jx\ge1$ for those three or seven cell weights. The convex function $\sum(1-W_ix)_+$ is decreasing along the recession cone. Checking vertices therefore suffices. Exact rational enumeration gave
$$
 F\le\tfrac12 R_4\cdot x,\qquad
 F\le\tfrac45 R_5\cdot x.
$$
The vertex counts were 2 and 12. For $m\le0$ the loss vanishes.

Consequently, after dividing by the shear multiplicity and summing the geometric series in the gaps, the embedded-field count over all three signatures is at most
$$
 15\cdot3^{40}2^{2400}(1-2^{-1/5})^{-7}X
 <2^{2500}X.
$$
This handles primitive quartics and **every quintic**, independent of signature.

For imprimitive quartics, fix a quadratic subfield $E$ of discriminant magnitude $q$. A quadratic extension of given relative discriminant ideal has at most $16h_2(E)$ possibilities, by valuation parity away from 2, units and the $2$-class group. The number of ideals of norm $\le Y$ is at most $Y(3+\log q)$ by splitting $\sum\chi(n)\lfloor Y/n\rfloor$ at $q$ and using the period bound in the tail. Sum with $Y=X/q^2$, using $h_2(E)\le2^{\omega(q)}$ and at most two signs. The convergent series is readily below $2^{20}X$.

Thus a common **$2^{2600}X$** suffices for all quartic and quintic embedded fields. It gives every nearly-linear clause, every $a=1$ clause and every $a=2,g\le1$ clause in these two degrees.

#### 2.2 Cubic $2$-torsion with no epsilon loss

Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao, *Bounds on 2-torsion in class groups of number fields and integral points on elliptic curves*, Theorems 1.1, 1.4 and 1.5, give respectively the stronger asymptotic $0.2784\ldots+\epsilon$ in degrees three and four, $0.7784\ldots+\epsilon$ for $A_4$, and the balanced ideal representative used below. Their implicit constants require further work for the literal target.

For a cubic field put $H=D^{1/3}$. Every $2$-torsion class has a representative $I$ with $I^2=(\beta)$, $|\sigma\beta|\le H$ at all embeddings. The balanced representative follows by applying Minkowski to $I^{-1}$ with the inverse square-root weights of an initial generator. Replace $\beta$ by $-\beta$ if necessary, so its norm is a square. Distinct classes give distinct $\beta$.

Project the integer lattice perpendicular to 1. Its covolume is $\sqrt{D/3}$. For Gauss-reduced lengths $u\le v$, one has $uv\le\sqrt D$, $u\ge D^{1/6}/2$ by the discriminant of a primitive integer, hence $v\le2H$. There are at most $100D^{1/6}$ projected points in the required disk, by reduced-basis coordinates.

Over each projected point the norm is a monic cubic $P(t)$ on an integer interval of length at most $4H$. For every odd prime, including primes of bad polynomial reduction,
$$
 \nu_p=\#\{t\bmod p:P(t)\text{ square}\}
 \le p/2+\sqrt p+3/2.
$$
For a squarefree reduction use the elliptic curve bound. A repeated-root monic cubic is a square times a linear factor, or a cube, giving the same inequality directly.

Gallagher's larger sieve now gives $<e^{100}\sqrt H$ admissible integers per interval. Indeed
$$
 \sum_{3\le p\le z}\frac{\log p}{\nu_p}\ge2\log z-80
$$
by expanding $1/\nu_p$ from below, using the factorial estimate for $\sum\log p/p$ and bounding the convergent error series. Take $z=e^{100}\sqrt H$, with numerator bounded by $4z$.

Multiplying gives the explicit unconditional result
$$
 \boxed{h_2(K)\le 2^{200}D_K^{1/3}\quad(d=3).}
$$

#### 2.3 Transfer to primitive quartics with the local loss paid

For a primitive quartic $K$ and its cubic resolvent field $R$, let $M_i$ be the permutation module on the $i$ embeddings over $\mathbf F_2$. Set $E=\ker(M_4\to\mathbf F_2)$. The elementary $S_4$-module sequence is
$$
 0\longrightarrow\mathbf F_2\longrightarrow E
 \longrightarrow V\longrightarrow0,\qquad
 V\simeq\ker(M_3\to\mathbf F_2).
$$
The last identification uses the three partitions of four letters into pairs.

Shapiro identifies quadratic class characters with unramified classes in $H^1(\mathbf Q,M_4)$. Their augmentation is unramified over $\mathbf Q$, hence zero. Lift to $H^1(\mathbf Q,E)$.

At inertia with an odd orbit, an invariant vector of odd augmentation lets one adjust the coboundary witnessing local triviality to lie in $E$. Also a nonzero scalar character cannot be a coboundary in $M_4$ on such inertia, by summing over the odd orbit.

Put
$$
 B=\{2,3\}\cup\{p>3:p^2\mid D_K/D_R\}.
$$
Outside $B$, inertia has an odd orbit. The two nontrivial tame exceptions are double transpositions and 4-cycles, each costing two extra discriminant powers. The ratio is integral even at wild primes, since the difference of moved-point counts of the degree-four and degree-three actions is nonnegative for every element. Average over each ramification group and apply the conductor formula.

The image in $H^1(V)$ is therefore bounded by $2^{3+3|B|}h_2(R)$ via the cubic virtual-unit group. Each fibre costs at most $2^{1+|B|}$ rational square classes. Thus
$$
 h_2(K)\le2^{4+4|B|}h_2(R)
 \le 2^{500}D_K^{1/3}.
$$
For the last step use $16^{\omega(f)}\le16^{64} f^{2/3}$, where $f=\prod_{p>3,\ p\in B}p$ and $f^2\mid D_K/D_R$. This supplies the exact refined $g=2$ endpoint for every quartic, with the imprimitive case covered by §2.6.

#### 2.4 $A_4$ Malle at $g=2$ and quartic support at $g=0$

An $A_4$-quartic has $D_K=(rf)^2$ with cyclic cubic resolvent of conductor $r$. Its normal closure comes from a quadratic extension of that resolvent unramified outside $6f$. The Kummer bound including the four embedded conjugates is at most $2^{11}8^{\omega(f)}h_2(R)$.

The cyclic cubic fields of conductor at most $Y$ number at most $4Y$. Outside 3, each prime in the conductor is $1\bmod3$ and gives two characters. Their product count is bounded by the number of ideals of that norm in $\mathbf Q(\sqrt{-3})$. Summing its ideal coefficients gives at most $Y$ by the alternating period of the nontrivial character modulo 3. The conductor-9 option costs at most another factor three.

Hence
$$
 N_{A_4}(X)
 \le 2^{213} X^{5/6}\sum_{f\ge1}\frac{8^{\omega(f)}}{f^{5/3}}
 <2^{230}X^{5/6}.
$$
This reaches $1/2+1/3$ exactly. At fixed $D=(rf)^2$ all possible conductors divide $\sqrt D$, with at most $4\cdot 2^{\omega(r)}$ cubic choices per conductor. Summing the same Selmer bound over divisors costs at most $2^{214} D^{1/3}16^{\omega(D)}$ times a constant for 3, because outside 3 the conductor $r$ is squarefree. Split primes at $16^6$ to fit $D^{1/2}$. Together with the inherited $C_4,V_4$ bounds it closes **all quartic $a=2$ through $g=2$**. The $a\ge3$ set is empty by Cauchy's theorem as in [Seat 8, lines 103–113](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L103).

For full quartic support use [the cubic-resolvent lift count, lines 62–73](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L62). Stratify nonnormal cubic resolvents by their quadratic resolvent discriminant $q$, whose radical is $r\mid m$. With $\rho=\operatorname{rad}m$, one has $q\le4r$, $D_R\le6^9q(\rho/r)^2$ by tame inertia and the local different bound at 2 and 3. The count per $q$ is at most $27\cdot9^{\omega(m)}h_3(q)$. Use the existing unconditional $h_3(q)\le17\sqrt q$ and §2.2. Each such stratum therefore costs an absolute exponential in $\omega(m)$ times
$$
 q^{5/6}(\rho/r)^{2/3}\le4^{5/6}\rho^{5/6}.
$$
The cyclic resolvents obey the same envelope. Summing the strata and the imprimitive family gives the deliberately loose $2^{300}256^{\omega(m)}m^{5/6}$. Splitting at $256^6$ gives $U_4(m)\le2^{2^{55}}m$, inside $C(4,0)m$.

#### 2.5 Dihedral quintics — unconditional cumulative improvement

Write $t_5(q)=|\mathrm{Cl}(k)[5]|$ for quadratic fields of either signature. The estimate is
$$
 \boxed{\sum_{|D_k|\le Q}t_5(k)
       \le2^{85}Q^{5/4}(1+\log(2Q))^2.}
$$
The two signs can be treated together.

Work first in $Q\le |D_k|<2Q$. Set $L=\lfloor Q^{1/4}\rfloor$ and let $P$ count odd primes through $L$. For $Q\ge e^{100}$, $P\ge L/(5\log(2L))$. Summing the square of $\sum_{3\le p\le L}\chi_D(p)$ over **all** signed integers in the range gives at most $16QP$. Diagonal terms are trivial, and each off-diagonal character has period $pq$, mean zero and incomplete sum bounded by $pq$. At most $256Q/P$ discriminants fail the $P/4$ deviation test. Ramification removes at most $\log(2Q)/\log2<P/4$ primes. The remaining fields each supply $n\ge P/4$ split primes. The exceptional fields cost the trivial class-number bound times $256Q/P$.

For a good field take one prime ideal above each selected rational prime. Bin by class modulo $\mathrm{Cl}[5]$, and within each coset bin the generator logs in intervals of length one modulo the regulator, as in [the quadratic coset argument, lines 273–277](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L273). Cauchy gives
$$
 t_5(k)\le 32\sqrt Q(2+\log(2Q))(n+E_k)/n^2,
$$
where $E_k$ counts ordered off-diagonal collisions. This includes real regulators via $hR$.

A collision for distinct primes $p,q$ supplies a nonrational generator $(x+y\sqrt D)/2$ of $(I_p\overline I_q)^5$, satisfying
$$
 x^2-Dy^2=\pm4(pq)^5,\qquad
 |x|\le eB,\quad 0<|y|\le eB/\sqrt Q,\quad B=2(pq)^{5/2}.
$$
Allow both norm signs. Neither $p$ nor $q$ divides $y$, by the chosen one-sided prime ideal valuations. For each sign and $y$, $x$ belongs to at most $8\tau(|y|)$ classes modulo $y^2$. Its permitted interval has total length at most $O(Qy^2/B)$: near the positive square root use the difference of squares, and when $Qy^2$ is comparable to or exceeds $B^2$ use the full length bound. This also treats the negative norm sign, where necessarily $2Qy^2\ge B^2$.

Since $D$ is determined by $x,y,p,q$, the summed collisions for this ordered pair cost at most
$$
 2^{14}(B/\sqrt Q+\sqrt Q)(1+\log(2Q))
 \le2^{16}Q^{3/4}(1+\log(2Q)).
$$
Sum over $P^2$ pairs and substitute in the Cauchy bound. The diagonal and exceptional contributions cost $O(Q^{3/2}\log Q/P)$. Both terms meet the claimed exponent and logarithms. The small range and dyadic summation are covered by $2^{85}$.

Now use [the ramified dihedral conductor calculation, lines 126–139](astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md#L126). The quintic discriminant is $(q f^2 5^u)^2$. All five embedded conjugates and wild local choices are covered by $5^5 5^{\omega(f)}t_5(k)$. Summing first over $q\le\sqrt X/f^2$ gives
$$
 \boxed{N_{D_5}(X)\le 2^{110}X^{5/8}(1+\log(2X))^2.}
$$
The Euler factor costs at most $\zeta(5/2)^5$. Since $1/2+1/7-5/8=1/56$, absorbing the logs proves the printed Malle bound through **$g=6$**, including the first two eligible coarse indices $5,6$.

For fixed discriminants the same conductor formula with at most eight possible underlying quadratic radicands and the unconditional $t_5\le45\sqrt q$ gives exponent $1/4$. The existing imported $t_5\le e^{1.25\cdot10^{11}}q^{2/5}$ gives exponent $1/5$. Those are separate conclusions.

#### 2.6 All nilpotent normal closures

The maximal pro-$p$ quotient of the Galois group unramified outside $S$ has generator rank at most $|S|+1$. Indeed its Frattini quotient is controlled by order-$p$ characters, and the rational local unit count gives that rank. Taking the product over $p$ gives the same generator bound for the maximal pronilpotent quotient, because distinct finite Sylow factors have coprime orders.

An embedded degree-$d$ field is recovered from a labeled permutation action by taking the stabilizer of the first embedding. Consequently
$$
 U_d^{\rm nil}(m)\le(d!)^{\omega(m)+1}.
$$
The same prime splitting as [the abelian calculation, lines 89–95](../wave-18/astra_w18_analytic_6file_and_nongeom_pillar_collapse.md#L89), with $d!\le2^{d^2}$, pays all four printed counts.

If the normal closure of $K$ is a $p$-extension, every cyclic unramified $p$-power extension of $K$ still has $p$-group normal closure over $\mathbf Q$. Base-change to the normal closure and take the compositum of its conjugates to see this. The exact Hilbert-class-field argument therefore also proves every $p$-power torsion clause on this family.

#### 2.7 Unconditional all-degree refined $g=1$ torsion

There is an elementary way to retain the endpoint $D^{1/2}$ without importing ERH. It extends the weighted Euler-product idea in [Intake 4, lines 430–436](astra63_w20_intake4_batch_b_p0p1_arithmetic.md#L430).

Let $d,\ell\ge2$, $L=\log D$, $Y=D^{1/(4\ell(d-1))}$, $Z=Y^{1/(16d)}$, and $r_p$ count the degree-one primes over $p$. Set
$$
 P=\prod_{\substack{p\le Z\\p\nmid D}}(1+r_p/p).
$$
The associated reciprocal-norm measure is supported on ideals of squarefree rational norm, prime to $D$. Its expected log norm is at most $4d\log Z$, so at least half the mass lies below $Y$. In particular there are at least $P/2$ such ideals.

Write $\kappa=\operatorname{Res}_{s=1}\zeta_K(s)$. Monotonicity of the completed entire Dedekind xi function on the real ray $s\ge1$, from its paired zero product, gives
$$
 \kappa\le e^{5d}\zeta_K(1+1/L)/L
$$
for $L\ge1$. The higher prime powers and higher residue degrees cost $e^{O(d^2)}$, the tail beyond $Z$ costs at most $\exp(8dL/\log Z)$ by Chebyshev, and omitting the ramified factors costs at most $e^{O(d)}(1+\log L)^{3d}$. The last bound follows by splitting at $L$ and applying the reciprocal prime bound with exponent $1+1/\log L$. Thus $P\ge\kappa/\exp(2^{100d\ell})$ with ample slack.

Within a class coset modulo $\mathrm{Cl}[\ell]$, record generators of $(I/I_0)^\ell$ in the logarithmic unit torus after removing the norm direction. Pack into boxes of diameter one. The number of boxes is bounded by $\exp(2^{20d^2})R_K$. An elementary minimum separation is obtained by considering powers of a non-torsion unit with all conjugates of modulus at most 2 and counting the possible integral characteristic polynomials.

For the packing bound one can take a maximal separated set with distance $1/3$ in the sup norm on the log torus. Among $2^{10d^2}$ successive powers of a nontorsion unit, if all conjugates stay within modulus 2 then the number of possible characteristic polynomials times $d$ is too small. Thus the shortest log vector exceeds $2^{-12d^2}$ and disjoint small balls give the bound.

A collision produces $(I/J)^\ell=(\alpha)$ with absolute height satisfying $H(\alpha)^d\le e^dY^\ell$. For sufficiently large $D$, the discriminant-height inequality
$$
 D\le d^d H(\alpha)^{2d(d-1)}
$$
rules out a primitive $\alpha$. Descent to a proper subfield is impossible for $I\ne J$: a nonzero valuation difference occurs at just one degree-one prime of the relevant relative fibre, which would force total relative ramification. The norms were chosen prime to $D$.

The class-number formula now cancels both $\kappa$ and $R_K$. Below the large-$D$ threshold use Minkowski and the divisor estimate. A safe joint constant is
$$
 \boxed{|\mathrm{Cl}_K[\ell]|\le
 \exp(2^{3000(d\ell)^2})\sqrt D.}
$$
It is far below $C((d+1)\ell,1)$. This closes the entire refined $g=0,1$ torsion slice.

#### 2.8 Under E or F [implication | unchecked | class]

[F and the quadratic Euler product](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L256-L281) give $h_\ell\le e^{10^9\ell^3}q^{1/2-1/(2\ell)}$ for **odd** $\ell$. In particular $\ell=3$ meets $g=2$, as does cubic multiplicity by the conductor argument above with $p=3$. To see the role of **full E**, for $d,\ell\ge2$ put $\delta=1/(2\ell(d-1))$. On the normal closure $L$, $[L:\mathbb Q]\le d!$ and $\log D_L\le d!(\log D+\log(d!))$ by the local different and the support inclusion. For $x=2^{-10d}D^\delta$, Chebotarev under E supplies at least $x/(4d!\log x)$ completely split primes when $\log D\ge (10^5d!\ell)^6$. Indeed apply the explicit identity-class bound below with $4,H$ replaced by $[L:\mathbb Q],D_L$. Integrating over $[x/2,x]$ and bounding the error by $10\sqrt x\,d!(\log D+\log(d!)+\log x)$ suffices. Choose one prime per split prime and use the same torus packing. Distinct primes preclude subfield descent, and $d^d(e^dx^\ell)^{2(d-1)}<D$. With $hR\le e^{10d}\sqrt D(1+\log D)^d$ from the residue estimate and the elementary lower log-lattice bound this gives, including small $D$ by the ideal count,
$$
 t_\ell(K)\le \exp((10^5d!\ell)^{10})D^{1/2-\delta}(1+\log D)^{d+1}.
$$
This is the split-prime mechanism of Ellenberg–Venkatesh (2007). A strict power margin against $\theta$ absorbs the logarithms, by maximizing $(1+L)^{d+1}e^{-(\theta-1/2+\delta)L}$. At equality the log cost remains. In particular obtaining more split primes within the permitted radius cannot by itself produce arbitrary $g$. For a conditional endpoint beyond this estimate see the odd quadratic argument just cited.

#### 2.9 Relative Chebotarev under E [implication | unchecked | class]

Let $E$ be the cyclic quartic resolvent, $F$ its quadratic subfield, $\iota$ the involution, $f$ the conductor of the primitive quartic character and $H=D_E=f^2D_F$. Write $B=\ker(\mathrm{Cl}_E\to\mathrm{Cl}_F)$. An order-five character carrying a faithful $C_4$ action is anti-invariant for $\iota$, so its unramified choices cost at most $|B[5]|$.

Use Grenié–Molteni, *An explicit Chebotarev density theorem under GRH*, Corollary 1.2. For the identity class in $E/\mathbf Q$ its actual error bound is
$$
 \left|4\pi_{\rm split}(x)-\int_2^x\frac{du}{\log u}\right|
 \le\sqrt x\left[
 \left(\frac1{2\pi}+\frac3{\log x}\right)\log H+
 4\left(\frac{\log x}{8\pi}+\frac1{4\pi}+\frac6{\log x}\right)\right].
$$
At $x=2^{-10}H^{1/60}$, $\log H\ge10^5$, this supplies at least $x/(16\log x)$ split primes.

Map each selected prime ideal $P$ into $B$ by $P/\iota P$. In each coset modulo $B[5]$ choose generators and first separate their relative norms by at most four classes of units of $F$ modulo norms. Then pack the relative logarithm torus. In orthonormal coordinates its covolume is at most $2^{12}R_E/R_F$. The plus and minus unit lattices together contain twice the full lattice. Twice the invariant lattice lies in the embedded base lattice by the norm, and the two archimedean coordinate scalings cost at most $2^4$. The complex case has relative rank zero.

A collision gives an $\alpha$ with
$$
 (\alpha)=(P\,\iota Q/(\iota P\,Q))^5,\qquad
 H(\alpha)^4\le e^4x^{10}.
$$
It cannot lie in $F$ by valuations. The only proper subfields of $E$ are contained in $F$. But $H\le4^4 H(\alpha)^{24}$ contradicts the selected $x$.

Finally $|B|\le2h_E/h_F$ by class field theory (the norm image corresponds under reciprocity to the intersection of $E$ with the Hilbert class field of $F$, of relative degree at most two), and the class-number formula with the two conjugate quartic Dirichlet characters bounds $h_ER_E/(h_FR_F)\le100f(2+\log f)^2$. Including the small range gives
$$
 |B[5]|\le e^{10^9} f(2+\log f)^3H^{-1/60}.
$$

The quintic permutation conductor is $D_E N\mathfrak f$ by induction from the nontrivial $C_5$ character. The cyclic quartic choices cost at most $4^{s+1}$, the local fifth-order choices $5^{4s+8}$, where $s=\omega(m)$, and there are at most five embedded quintics per closure. This gives the following budgets.

* For support, $f\le16m,\ H\ge f^2$, leaving a saving of $1/30$ in $m$. Split the $2500^s$ factor at $2500^{60}$ and absorb the logarithms in the other $1/60$.
* For fixed discriminant, $H\le D,\ f\le\sqrt H$, leaving $1/60$ below $D^{1/2}$. Split at $2500^{120}$.

A common $2^{2^{1800}}$ fits both refined constants. This proves the stated **$F_{20}$ support $g=0$ and multiplicity $g=1$** conditional slices.

### 1.3 S3 · A mixed family in unbounded ambient dimension

**PROVED-FULL [theorem | unchecked | class] · all mixed clauses for corank at most two.** This extends [the simultaneous analysis §§1.10–1.10a](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md). Use one weight vector $H$ and $r\ge1$ commuting $T_i$ with $[H,T_i]=2T_i$, $w=H$, and **arbitrary** rational $u\subset\mathbb Q^r$. For every allowed basepoint, group, $N,s$, the qualitative dictionary below works in all ranks. The effective and integer bounds here cover $\operatorname{codim}u\le2$, even for noncoordinate $u$. The model and `Eqns` cover **all** $u$.

In [40:173–243](../../statements_only/statements_only/ZilberPinkConjecture.lean#L173-L243) and [41:134–200](../../statements_only/statements_only/ZilberPinkHeights.lean#L134-L200) the Killing matrix is $\operatorname{diag}(4r,0,\ldots,0)$. The central action forces $J=0$, satisfying the strict tests since the relevant orthogonal and degree-one parts vanish. The whole domain is $\mu=-H/2+z$ for $z\in\mathbb C^r$, with frames
$$
             B=\binom{2z^t}{I_r}g,\qquad g\in\mathrm{GL}_r(\mathbb C).
$$
The real automorphisms are $H\mapsto H+c$, fixing the $T_i$. They act on points by $z-c/2$, on transposed frames by $z+c/2$, and the transposed central action at $t$ shifts the frame by $-t$. An arithmetic group is a finite-index lattice $L\subset\mathbb Z^r$. Write $\mathbf e(x)=\exp(2\pi i x)$. The forms, restricted to frames, are exactly
$$
        a\det(g)^{-k}\mathbf e(-\chi_T\cdot z),\qquad \chi_T\cdot L\subset2\mathbb Z
$$
for a nonzero scalar $a$, and the zero form. The formula is holomorphic on the open lower-invertible block and bounded on each real orbit. Outside it extend arbitrarily. The index and weight identities force this formula. A sum with common restriction to $u$ is a nonvanishing mode times a Laurent polynomial on the torus with character lattice $L^\vee\cap u^\perp$ in the variable $2z$. Conversely every such Laurent equation is allowed with weight zero. Its quotient fibres are exactly translates by $L/2+u_\mathbb C$ by a lattice basis change. Thus closed sets, chains and orbit hulls are precisely the torus ones, dimension $r-\dim u$. A meeting Lie subspace containing $u$ cuts a rational affine subspace, and every such subspace with direction containing $u$ occurs by adjoining one vector with $H$-coordinate $-1/2$. Exponentiation gives exactly torsion cosets by Smith normal form. The least coset is determined by all characters constant at torsion values on the irreducible set (a saturated lattice by irreducibility).

In quotient dimension zero or one this proves well-definedness, optimal finiteness and atypical coverage directly. In dimension one a proper nonempty closed set is a finite union of points with those points as optima. The whole torus has only itself optimal since all defects are nonnegative. The only strict atypical possibility in dimension one is a special point input in the ambient curve. For [40:290–306](../../statements_only/statements_only/ZilberPinkConjecture.lean#L290-L306), choose primitive integer $a$ annihilating $u$, and $a\cdot L=m\mathbb Z$ with $m\le[\mathbb Z^r:L]\le s$. The coordinate is $Q=\mathbf e(2a\cdot z/m)$. Two modes differ by $2j a/m$, so the width of the exponents is at most $m\delta$ under `formsLe`. One nonzero equation bounds the number of points, and the original input itself witnesses each component. Every closed set has some finite allowance. This gives the stated $\operatorname{ack}(26,\delta+s+1)$ including $\delta=0$.

**Model and all rational Lie equations [theorem | unchecked | class].** For [41:356–388](../../statements_only/statements_only/ZilberPinkHeights.lean#L356-L388) take $\Lambda=N\mathbb Z^r$ and $\theta=(1,q_1,\ldots,q_r)$ with $q_i=\mathbf e(2z_i/N)$. The index is $N^r$, the entries meet congruence, the modes have $k=0$ and $\chi_T=0,-2e_i/N$. The model separates **before** quotienting by $u$. Its cone has all coordinates nonzero, auxiliary scalar zero, one product inequation, and homogeneous Laurent equations give `cl`. All fit $A(s)=\operatorname{ack}(26,s+1)$.

For `Eqns` there is no requirement that $U$ contain $u$. Clear the denominators of a bounded spanning subset separately, selecting a basis. Write $W=\omega+s+2$, $B=W^{r+2}$. The integral entries have size at most $B$. If no nonzero $H$-coordinate occurs the domain is empty. Otherwise write the first column as $(h,v)$, $h>0$, and eliminate the $H$-entries in the other columns by cross multiplication. The affine domain has $2z=-v/h+R_\mathbb C$, where $R$ has spanning columns bounded by $2B^2$. A character $b$ of the full model vanishes on $R$ exactly when the corresponding row equations hold. A generating set of this **saturated** integer annihilator has sup norm at most $r\cdot r!(2B^2)^r$. Indeed solve with a nonzero full-rank pivot minor and one free variable at a time set equal to its determinant. Include those integral solutions and every lattice point in their half-open real fundamental parallelepiped. The Cramer rows alone need not generate. The equations are $q^b=\eta^{-b\cdot v}$ with $\eta=\mathbf e(1/(Nh))$. Reduce the exponent modulo $Nh$, clear negative powers and homogenize. Smith form proves equality on the cone, including all $\Lambda$ translates. Use $T^{Nh}-1$ for the scalar. Degrees and coefficient bounds are below $2^{W^6}<A(\omega+s)$.

**All arithmetic overgroups at corank one [theorem | unchecked | class].** Now $m\mid N$, $Q=(q^a)^{N/m}$. The smallness of $u$ gives $\|a\|_\infty\le r!(s+1)^{r(r+1)}$ by clearing basis vectors and taking primitive cofactors. Suppose a proper nonempty closed input is cut at integer size $b$ with scalar $\eta$. Then $b\ge1$. Take a homogeneous component in the cone variables nonzero after evaluating $\eta$ and dehomogenizing. Scalar variation shows it vanishes on the input. Group exponents modulo $\mathbb Z a$. On a fibre $q^a=\alpha$ the distinct coset characters are independent. Thus any nonzero group of coefficients gives, after shifting, a polynomial in $\alpha$ of degree at most $2b$ over $\mathbb Q(\eta)$ vanishing at every input fibre. Hence at most $2b$ optimal points downstairs.

For precision, put $U=b+s+3$. Before specializing $\eta$, the selected polynomial has degree at most $b$ in the scalar and integer one-norm at most $b(b+1)^{r+2}$. Its resultant with the primitive minimal polynomial of $\eta$ is nonzero since nonzero at one conjugate as a polynomial means nonzero at all. The latter minimal polynomial has coefficient maximum $\le2^b(b+1)^2$ by Mahler measure. The determinant has size $\le2b$, degree $\le2b^2$ in $\alpha$ and one-norm $\le(2b)!(2^b(b+1)^{r+4})^{2b}$. Eliminate $\alpha$ against $T-\alpha^{N/m}$, determinant size $\le2b^2+s$. This gives a nonzero annihilator of $Q$ of degree and coefficient maximum below $2^{U^{10}}$ by determinant expansion. Use $Q$ itself as auxiliary scalar for the single homogenized equation $(q^a)^{N/m}=Q$. The latter size and the count lie under the same majorant, below $A(b+s)$. Empty and whole cases use the constant one and no equations respectively. At corank zero only these two occur. This proves every mixed conclusion claimed here with the original quantifier over overgroups.

#### The new corank-two case [theorem | unchecked | class]

Here $U=u$, $A=L$, $h=[\mathbb Z^r:L]$. Use the preceding description of the quotient, including its effective lattice.

For a weight-$\delta$ cut, multiply the difference frequencies by $h$ and use two coordinate projections injective on the rational span of the character lattice. This gives a finite isogenous covering torus on which, after clearing negative exponents, the equations have degree at most

$$
d=\max(1,4s\delta).
$$

For a proper closed input in a two-dimensional torus its optima are its irreducible components and, possibly, torsion points on the nonspecial curve components. Indeed a nonspecial curve has defect one, so a strict optimum in it must have defect zero.

Here is a uniform elementary bound valid for complex coefficients. Let $P$ be an irreducible degree-$e$ curve without a torsion-coset component, and let $a=\binom{e+2}{2}$. Evaluate its monomials at all torsion points and choose a maximal independent set of $l<a$ evaluation rows. Add one variable row and take a nonzero $(l+1)$-minor. It vanishes at every torsion point of $P$, with at most $a!$ signed root-of-unity terms at each such point.

Decompose a vanishing determinant into minimal subsums. At least one subsum uses two distinct variable monomials, since a pivot cofactor is nonzero. By Mann's theorem their ratio lies in the roots of unity of order dividing the product of primes up to $a!$, with the fixed coefficient ratio included. Thus all torsion points lie in at most

$$
(a!)^2(a!)!
$$

binomial curves of degree at most $e$. No such curve contains $P$. Bézout gives at most $e^2(a!)^2(a!)!$ points.

Consequently an allowance for the whole proper input is

$$
\boxed{B(d)=d^2\left(1+d^2(a!)^2(a!)!\right)},
\qquad a=\binom{d+2}{2}. \tag{3}
$$

This includes isolated components. For curve and isolated components use $Z=V$. For a torsion optimum use two independent integral normals to $U$ obtained by clearing rows and taking maximal minors. Entries bounded by $2^{(s+2)^6}$ suffice. The resulting two binomials cut a finite set of orbits, so the chosen point is a component. These bounds fit row 40, lines 305–306.

**Integer model and arbitrary overgroups.** Use $\Lambda=N\mathbb Z^r$ in the shear coordinates, with index $N^r$, and

$$
\theta=(1,q_1,\ldots,q_r),\qquad q_i=e^{4\pi i z_i/N}.
$$

All modes have weight zero. The cone is $\prod x_i\ne0$, and the auxiliary scalar is zero. It separates the full marked level even for $U\ne0$. The `Eqns` construction uses the full saturated integer normal lattice of the rational affine cut, with no condition $U\le U'$. The short-generator bound above applies.

For every overgroup $A\supseteq N\mathbb Z^r$, take

$$
K=\{a\in\mathbb Z^r:a\perp U,\ a\cdot A\subseteq N\mathbb Z\}.
$$

Split each marked input polynomial into its exponent classes modulo $K$, after taking its homogeneous cone pieces. The input is invariant under the kernel of the quotient torus map, so every piece vanishes separately. Divide by one monomial and project $K$ injectively to two coordinates. The resulting covering-torus equations have degree at most $4b$, and coefficients polynomial in the original scalar $\eta$ of degree and individual coefficient size at most $b$.

For every optimal orbit downstairs its full preimage can now be encoded.

* A curve preimage is cut by a normalized product $g$ of factors of one nonzero specialized polynomial $P$. Solve $gg'=P$ coefficientwise, fixing one coefficient of $g$ to one and imposing the primitive minimal polynomial of $\eta$ (its coefficients are bounded as in the corank-one argument). Unique factorization gives a finite normalized solution set.
* Isolated points are isolated roots of the input system.
* Torsion optima have at most $B(4b)$ conjugates over $\mathbb Q(\eta)$, by (3) on the covering torus. The order $v$ of each such point therefore satisfies $\varphi(v)\le bB(4b)$, and hence $v\le2b^2B(4b)^2$.

Apply the E3 isolation and single-primitive-element lemma at [lines 211–215](astra63_w20_intake7_batch_e_p1_geometry.md#L211). The number of lifts per point is bounded as well. The two independent short normals multiplied by $N$ lie in $K$, so their projected absolute determinant bounds the kernel size by $2^{4(s+2)^6}$. For a finite lift use all products of linear point equations, one factor from each point. Split these equations into exponent classes for the finite isogeny kernel as before. For a curve the normalized product is semi-invariant, so its exponent differences are already in the projected lattice. Cramer's rule recovers the original marked exponents, with multiplier at most $2^{(s+2)^6}$ times twice their projected bound. Clear negatives and homogenize.

A conservative common isolation parameter is

$$
E=T_5((b+s+20)^{10}).
$$

The number of scalar entries, their equations, the orders just bounded, and all exponent and product costs fit the E3 estimate $T_6((2E+10)^6)$. This is smaller than $\operatorname{ack}(26,b+s+1)$. It supplies one auxiliary scalar for each entire required cut, as row 41, lines 372–381 demand. Empty and whole inputs, and quotient dimensions zero and one, have the direct smaller constructions.

This extends the translation result through **all two-dimensional torus quotients**, independently of the ambient number of central coordinates. For atypical coverage use the maximal-subvariety test in the next paragraph.

**Import boundary [implication | unchecked | class].** For larger quotient dimension the same torus dictionary with the standard mixed Tate torus (vector group of type $(-1,-1)$ over a point) admits Z's degree theorem for a fixed projective immersion, so gives optimal finiteness, and hence atypical coverage by maximizing irreducibles of defect $<\dim S-\dim V$ inside $V$. Maximality implies optimality and being a component of the intersection with the least special. This yields the qualitative mixed clause on this whole class. Z's listing theorem needs an algebraic immersion and canonical input. Its growth is unpriced.

For general pure data see [pure level argument §§1.9–1.10](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md). At a finite cover preserving defects, passing **up** uses generic flatness on the image of each irreducible input. Over that open, going down lifts any larger irreducible through the optimum's generic point. Over its complement induct on dimension. Passing **down** uses components dominating the proposed optimum and finiteness. Thus the congruence-base route needs no congruence subgroup property. The Lie, flag, bounded-form and least-special identifications there are paper inputs to that argument. For a marked Veronese span of vector dimension $D$ on a component of dimension $s_0>0$, charge $D-1$ evaluations, one tag, and $s_0(D-1)+1$ repeated positions, hence $(s_0+1)(D-1)+2$ factors, as in [Seat 8 §1.4](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L95-L101). The count concerns factors only. [Batch E §§1.3b–e](astra63_w20_intake7_batch_e_p1_geometry.md#L184-L255) supplies the two pure model clauses on the standard split modular lattice and finite-orbit integer outputs conditional on a model in arbitrary dimension. It does not construct the latter model in general.

#### General mixed rational-domain reduction

**[theorem | unchecked | universal]**

Write $\mathfrak l=\mathfrak g_0\oplus V\oplus Z$ for the eigenspaces of $\operatorname{ad}w$. Row 40 lines 177–189 implies the positive part is two-step nilpotent, $Z$ is central in it, and

$$
B(w,w)=\dim V+4\dim Z.
$$

If the positive part vanishes, $w=0$ by the definiteness condition. Otherwise the orthogonal complement of $w$ in $\mathfrak g_0$ acts trivially on $Z$. The adjoint action of $J$ on $V$ is a half-rotation and has trace zero. In particular $B(J,w)=0$.

For the period point given in Row 40 lines 191–194,

$$
\mu=-iJ-w/2+v/2+i[J,v]+s+\tfrac i2[v,[J,v]].
$$

The conjugate Deligne direction is recovered **inside every rational Lie subalgebra containing $\mu$** by

$$
\nu=\bar\mu+[\mu,\bar\mu],\qquad
\mu+\bar\mu=-w+v+2\Re s.
$$

Indeed conjugate back by the real $\exp(v)$. The two grade-zero directions commute and both act by $-1$ on the central grade, giving $[\mu,\bar\mu]=s-\bar s$.

Let $\mathfrak h$ be a rational Lie subalgebra whose domain is nonempty. Its linear projection to grade zero contains $-w$. Solve the corresponding rational linear system to obtain

$$
-w+v_0+2s_0\in\mathfrak h_{\mathbb Q}.
$$

Conjugation by $\exp(-v_0)\exp(-s_0)$ makes $\mathfrak h$ contain $w$, hence makes it graded. It fixes $D.u$. For this graded subalgebra the displayed period formula yields exactly

$$
\mathcal D_{\mathfrak h}
=\mathcal D_{\mathfrak h_0}\times
(\mathfrak h_1)_{\mathbb R}\times
(\mathfrak h_2)_{\mathbb C}
$$

in the period parametrization. The pure intersection is the whole connected subdomain by the Cartan logarithm argument in the pure comparison, when invoked. This rules out an ambiguity from extra connected components of the rational intersection.

The mixed frame space is the annihilator of $F^0$, since it is the $-1$ eigenspace of the transpose. Its dimension equals

$$
\frac12\operatorname{rank}(\operatorname{ad}J|_{\mathfrak g_0})
+\frac12\dim V+\dim Z.
$$

Quotienting by $D.u_{\mathbb C}$ removes exactly $\dim_{\mathbb Q}D.u$. The transpose acts by the inverse transformation on the period parameter. Equality of all character restrictions on $D.u$ makes the zero condition invariant under the entire shift group, so `hull R W = W` follows for every closed set, including the empty set.

#### Smaller single algebraic receiver

**[implication | unchecked | class] under Z.**

Let $S$ be the connected canonical-model variety in the repeated-fibre lemma, $p=\dim S\ge2$, and $D=\dim\operatorname{span}\nu_d(S)$, with vector representatives. For $1\le q<p$ put

$$
J_q=\min\left\{D-1,\binom{d+q}{q}+(d-1)\binom{d+q-1}{q}\right\},
\qquad
t=\max_q (p-q)J_q.
$$

A single algebraic receiver suffices in

$$
\boxed{r=t+1+\left\lceil\frac{t+2}{p}\right\rceil}
$$

factors. One can take the minimum with the earlier $(p+1)(D-1)+2$.

**Proof.** For an irreducible positive-dimensional proper input $Y$ of degree $e\le d$, the evaluation span $P_Y$ has dimension $j<D$ by degree-$d$ separation. The bound

$$
j\le \binom{d+q}{q}+(e-1)\binom{d+q-1}{q}
$$

follows by repeated general hyperplane sections, using $h^0(\mathcal O_Y)=1$, the restriction exact sequence, and the degree-$e$ zero-dimensional last section.

On the independent-tuple open of $S^j$, map a tuple to its evaluation span in the Grassmannian. The fibre over $P_Y$ contains the independent-tuples open of $Y^j$, of dimension $qj$. The constructible locus of spans having fibre dimension at least $qj$ therefore has dimension at most $j(p-q)$. Take the finite union over $q,j$. It contains every needed parameter. Over it impose $\nu_d(x)\in P$.

A constructible variety of dimension at most $t$ in characteristic zero can be stratified into finitely many locally closed pieces isomorphic to locally closed subsets of $\mathbb A^{t+1}$. Apply a separating transcendence basis and primitive element on dense opens, then induct on the complements. Give each piece a distinct algebraic scalar tag in an extra coordinate. The resulting union is locally closed in $\mathbb A^{t+2}$.

Use Noether normalization on an affine open of $S^{\lceil(t+2)/p\rceil}$ and pull back this parameter set, padding unused affine coordinates by zero. The map is finite and surjective, so the dimension remains at most $t$. The universal family remains relatively closed. Include an isolated parameter for the whole-space case. Points have optimal degree sum one.

Apply Z, Lemma 3.2 with $t+1$ repetitions and take closure. This proves the claim. It retains the strict repetition margin.

The resulting factor counts are as follows.

| $p,d,D$ | Previous factors | New factors |
|---|---:|---:|
| $3,1,4$ | 14 | **7** |
| $3,2,15$ | 58 | **15** |

For the second row $J_1=5,J_2=9,t=10$. This is a budget comparison for $D=15$.

The earlier audited construction is at [lines 209–225](astra63_w20_hodge_h1_and_3exports_audit.md#L209) and [Seat 8, lines 96–97](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L96). This improvement concerns the number of factors only.

#### Pure `ModelHeights` implies the printed pure `EffectiveBound`

**[implication | unchecked | universal]**

Assume row 41, lines 310–312 on all required marked powers, the pure algebraic correspondence including the logarithmic extension and interior generation of forms, and the special-dimension drop and repeated-fibre argument of Z. These explicit premises isolate where the geometry enters. Then row 40, lines 268–269 follows, including its exact Ackermann row.

The supplied model on a power can differ from the Segre model of the original quotient. The next steps bound the cost of this change.

**A. A uniform weight-to-degree estimate.** Set

$$
A(x)=\operatorname{ack}(20,x+9),\quad
s_0=\max(s,3),\quad R=A(s_0),\quad
\Lambda=\Gamma\cap G(3),\quad X=\Lambda\backslash\mathcal D.
$$

Here $[\Gamma:\Lambda]\le3^{n^2}$. Use the row 41, lines 310–312 model $\theta$ of weight $k\le R$ on $X$. Write $p=\dim X$, and set

$$
B=R^R,\qquad C_R=B\big(B(B-1)+R\big).
$$

The projective closure of the marked image has degree at most $B$, by homogeneous decomposition of row 41, lines 287–288 and successive Bézout. The model gives an algebraic isomorphism on the interior. In one direction, bounded automorphic forms extend as logarithmic pluricanonical sections. In the other direction row 41, lines 281–283 expresses ratios of arbitrary sufficiently divisible cusp sections regularly in the supplied coordinates. Such sections separate local coordinates on the interior by Baily–Borel and Serre generation.

Here is a useful explicit bound on those logarithmic sections. On the normalization of the projective closure choose a general finite linear projection to $\mathbb P^p$ of actual degree $b_0\le B$. One additional linear coordinate is a primitive element. Its monic equation has discriminant of degree at most $b_0(b_0-1)$. Choose a homogeneous polynomial $b$ of degree at most $R$ vanishing on the boundary and nonzero generically, using the model inequations.

Divide a weight-$a$ section by the $a$-th power of the pulled-back affine volume form. The resulting rational function has pole order at most $a b_0$ at a ramification or boundary prime divisor. Indeed the ramification order is at most $b_0-1$, with at most one additional logarithmic pole. The hyperplane at infinity contributes a pole of the volume form, which only improves the estimate. Multiply by $(b\Delta)^{Ba}$, where $\Delta$ is the discriminant. The resulting section lies in $\mathcal O(C_Ra)$. Normality suffices for this divisorial argument.

For a finite collection of input components choose the projection, primitive element and padded boundary equation avoiding one smooth interior point on each. General linear sections through those specified points are reduced there and at the other points of their fibres. Thus the correction creates no component swallowing a genuine input component.

Consequently the sum of degrees of all irreducible components of a cut in weight $\delta$ is at most

$$
d=B\big(C_R\max(1,\delta)\big)^p. \tag{1}
$$

The same argument gives a change-of-model graph estimate. If the source satisfies a model budget $R'$, and the target coordinates are bounded automorphic forms of common weight $k$, then the Segre degree of the graph closure is at most

$$
G=B'(1+C_{R'}k)^{\dim X},\qquad B'=(R')^{R'}. \tag{2}
$$

Indeed the corrected target coordinates multiplied by the source coordinates give one rational linear system of that degree. Base loci can only decrease its moving intersection number.

**B. Use rank equations without closing a parameter chart.** For each irreducible component of the lift of $V$ to $X$, choose $j$ independent evaluation vectors spanning its degree-$d$ evaluation space. Here

$$
j< D\le\binom{R-1+d}{d}.
$$

Take $m=pj+1$, $\ell=j+m$. In $X^\ell$ impose the closed equations

$$
\operatorname{rank}\big(\nu_d(x_1),\ldots,\nu_d(x_\ell)\big)\le j.
$$

On the open where the first $j$ vectors are independent this is exactly the repeated family. Every minor can be padded to multidegree $(d,\ldots,d)$, using all choices of nonvanishing coordinate powers in omitted factors. Hence the closed rank locus is defined over the original model field by Segre equations of degree $d$. Extra lower-rank strata only increase the receiver's allowance.

The repeated-fibre proof uses only special-dimension drop, countable special avoidance, and the integer defect inequality. These persist on the marked arithmetic quotient by finite covers of the congruence quotient. For clarity, if every selected prefix slice misses a requested optimum as a component, choose that optimum and a very general point on it successively. For an optimal enlargement $T$ of the resulting product $P$, each slot then gains at least one unit of defect, by applying the drop inequality first to the new slot and then to the prefix. Summing gives

$$
\delta(T)-\delta(P)\ge m-\dim T_0\ge1,
$$

a contradiction. Degree of projective slices is bounded by the Segre degree. This is the strict inequality recorded at [lines 197–203](astra63_w20_hodge_h1_and_3exports_audit.md#L197).

**C. Apply `ModelHeights` on the power.** Use the integral direct sum lattice and $\Gamma_\ell=\Lambda^\ell$. Its index is at most

$$
(n\ell)!\,(s_0\,3^{n^2})^\ell.
$$

The permutation action on the rational simple ideals has at most $(n\ell)!$ images. The kernel preserves the labelled summands, and inside them the stated product index suffices. Set

$$
s_\ell=3+n\ell+s_0+(n\ell)!(s_0\,3^{n^2})^\ell.
$$

At $M=3$, intersecting $\Gamma_\ell$ with the principal congruence subgroup leaves $\Gamma_\ell$ unchanged. The supplied product model $\Theta$ has size $R_\ell=A(s_\ell)$.

The original Segre coordinates have common archive weight $k$, since a product of one section from each factor transforms by the determinant of the full cotangent frame. Apply (2) to the graph between $\Theta$ and the original Segre coordinates, with dimension $p\ell$.

**D. Bound the graph's field degree.** This is where preserving the actual model matters.

Both images are defined over a joint number field of degree at most $RR_\ell$. The marked product's automorphism group is finite. An automorphism lifts to its bounded symmetric universal cover. The connected normalizer centralizes the lattice and is trivial on the effective noncompact group by density. The discrete normalizer contains the lattice with finite index by covolume.

Bound the field of the graph by coding the reduced row echelon basis of all degree-$G$ equations vanishing on it in Segre space. The graph is separated by equations of this degree. Require that their projective zero set over either interior projects bijectively onto that interior and has no point over it with the other coordinate outside the other interior. Require the displayed rows to span all degree-$G$ forms vanishing on the interior pairs. These are first-order polynomial conditions. Properness over each interior follows from the projective condition, and finite birational maps to these smooth interiors are isomorphisms. Thus the normalized parameter set is finite.

For an explicit conservative bound, let $J+1=R_\ell R^\ell$, $M_0=\binom{J+G}{G}$, and

$$
u=2^{(M_0+G+R_\ell+R^\ell+20)^{10}},\qquad
Q_0=u,\quad Q_{i+1}=2^{Q_i^{20}}.
$$

The normalized graph formula has fewer than $u$ scalar variables and atomic conditions, of degrees below $u$. One-variable elimination fits the displayed recurrence. In each sign pattern combine inequations into $g$. For specialized univariate equality polynomials $f_i$ of degree at most $a$, existence is equivalent to $g^a\notin(f_i)$, also when all $f_i$ vanish identically. Extended gcd bounds the multiplier degrees by $a\deg g+La+a$ for $L$ input polynomials. Rank minors decide membership. Boolean expansion and these minors fit $2^{Q_i^{20}}$.

All field conjugates of the chosen normalized graph have the same final equality pattern. Each is isolated in its equality locus since inequalities are open and the constructible graph set is finite. Bézout gives

$$
D_\ell=RR_\ell Q_u^{u}
$$

as a field-degree ceiling. This argument requires no height bound on the change of coordinates.

**E. Return to the original weights.** Transport the rank receiver across the graph. Its degree sum is at most $d_\ell=G\max(1,d)^{p\ell}$ by the graph intersection and projection bounds. Its fixed field has degree at most $D_\ell$. Degree-$d_\ell$ separators descend over this field by the uniqueness of row reduction.

Apply row 41, lines 290–294 with $e=1$. Put

$$
L_\ell=D_\ell T_{(n\ell)^2+99}\big(d_\ell+1+A(R_\ell)\big).
$$

This gives at most $L_\ell$ optima, each a component of a cut of degree at most $L_\ell$. Intersect with the change-of-model graph again. The sum of their degrees in the original Segre model is at most

$$
L_\ell G\max(1,L_\ell)^{p\ell}.
$$

Multiply the maximum over the allowed $j$ by $d$ for the input components, and denote the result by $F$. Every downstairs optimum lifts to one of these marked optima, because dimension and least-special dimension are preserved by the finite quotient.

Separate each marked optimum with equations of degree at most $F$. Composing with $\theta$ and taking products over $\Lambda\backslash\Gamma$ costs weight at most $3^{n^2}kF$. For each exterior point choose a linear combination avoiding its finitely many translates. The resulting collection cuts the required orbit saturation exactly. Thus the component clause holds even with $Z=W$.

All displayed costs fit $A^{\circ 32}(\delta+s+4)$. Indeed the elementary expressions between the applications of $A$ are dominated by one further application each, and the variable-height elimination recurrence is dominated by $T_{2u+2}(u)$. Finally $A(y)\le a^{\circ2}(y)$ for $a(y)=\operatorname{ack}(20,y)$ and $y\ge3$. The row-21 recursion iterates $a$, and already

$$
A^{\circ32}(\delta+s+4)<\operatorname{ack}(22,\delta+s+1)
$$

for the positive-dimensional case $s\ge3$. The point case is direct. Noetherianity supplies existence of some finite input weight.

The reduction uses neither `AnyModelBounds` nor the integer-height outputs of `ModelHeights`. The input on powers remains open.

### 1.4 S4 · Removing the transcendental base in UniformBombieriLang

**PROVED-FULL [equivalence | unchecked | universal].** The entire [row 36:86–100](../../statements_only/statements_only/UniformBombieriLang.lean#L86-L100) is equivalent to just `Uniform` and `Lang` for $k=\overline{\mathbb Q}$, $t=\varnothing$, $[K:\mathbb Q]\le\sigma$, with **unchanged** $N,\sigma,B=\operatorname{ack}(23,\sigma+1)$. In their conclusions one can use every sample of at most $\binom{N+B}{N}$ and $\binom{N+B^2}{N}$ points respectively. One may even take the testing equations of $X$ over $K$. No bound on the displayed existential $e$ is assumed. This strengthens the finite-transcendence reduction [43a303a §4](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L66-L79).

**Step 1, the field predicate.** In characteristic zero the `GeneralType` predicate at [36:42–49](../../statements_only/statements_only/UniformBombieriLang.lean#L42-L49) on a finitely generated field over an algebraically closed field says exactly that a smooth projective model has big canonical bundle. For one direction use the determinant test in the DVR at each prime divisor to get regular top tensor powers with independent ratios. Conversely take independent ratios $z_i$ of pluricanonical sections to one denominator, with derivations dual to the $dz_i$, and express the denominator in this basis. At the centre of any indicated valuation on the proper smooth model, select regular functions whose differentials form a local basis. Their wedge trivializes the canonical bundle there, proving the single determinant test for each section. This includes dimension zero with the empty determinant. For an irreducible affine set over algebraically closed $k$, a field generated by a generic tuple is its function field. Thus $\exists e\,\mathrm{Dominates}(e,X)$ is exactly existence of a dominant rational map onto a **positive-dimensional** general type variety. A common denominator and zero padding give the required $e$ in the reverse direction. The generic-kernel condition excludes reducible and empty inputs, and a nontrivial intermediate field over an algebraically closed field has positive transcendence degree.

**Step 2, why the unbounded existential is constructible.** In any finite-type family of reduced affine sets in characteristic zero the locus of irreducible members admitting such a map is constructible, compatible with algebraically closed field extension. Here are details needed to avoid an unjustified specialization of an infinite conjunction.

* Stratify by geometric integrality after reducing the fibres, and on finitely many strata take smooth projective models with birational identifications. This follows by compactifying, resolving the generic fibre in characteristic zero, spreading the model and inverse maps and shrinking, then Noetherian induction. A finite extension to make geometric components or the chosen data defined is harmless by constructible image. Equivalently one uses the generically reduced flat stratification in characteristic zero and constructibility of geometric irreducibility. The same procedure applies to a constructible family of images by first taking fibrewise closures, which form such a family after stratification (spread the dense open of the generic closure and induct on the complement in the **base**).
* Use the uniform pluricanonical birationality theorem of Hacon–McKernan, Takayama and Tsuji. For each target dimension $p>0$ one integer $m_p$ suffices for all smooth projective general type targets in that dimension. General type itself is constructible in a bounded family by testing whether the complete $m_p$-canonical system of those models has image dimension $p$. Stratify for base change of sections and image dimension. Only existence of $m_p$ is used. The theorem over characteristic zero follows from the complex case by spreading finitely many data and invariance under algebraically closed extension.
* For each smooth projective source $Y$ in a stratum of dimension $d$, and $1\le p\le d$, put $E_p=(\Omega_Y^p)^{\otimes m_p}$. Pullback of $m_p$-canonical sections on a smooth projective target along a dominant rational map gives global sections of $E_p$. Properness gives definition at codimension one, local freeness and normality extend across codimension two, and separability gives generic injectivity. At the generic point the pulled sections all lie on **one line** in the vector bundle. Their ratios recover the function field of the target by birationality.
* After base change stratification $H^0(Y,E_p)$ is a vector bundle of finite rank on each base stratum. Parameterize tuples up to this rank, require nonzero first member and generic rank one by the pairwise exterior minors, and form the rational map given by the ratios. Its image closure is a bounded family by the preceding construction. Requiring image dimension $p$ and general type is constructible. Conversely such an image supplies a permitted field. Project the finitely many parameter spaces by Chevalley's theorem. This proves the assertion with no semicontinuity assumption about arbitrary quotients and no appeal to countable intersection over $k$.

**Step 3, sampling and specialization.** Equations of each fixed weight can be replaced by a basis of their span. Thus for a fixed finite list of marked points the two requested conclusions are constructible. In the second, range over $0,\ldots,B$ irreducible closed members, each presented by a bounded list of equations, and use Step 2 for the complement of the domination condition. In the first use Step 2 for its antecedent. Nonvanishing somewhere, containment and covering a list are constructible by elimination. Therefore a counterexample on a finite sample persists on a nonempty open of an integral parameter model of all the data over $\mathbb Q$.

Any such sample in $K$ belongs to $L=\mathbb Q(t_0)[\alpha]$ for a finite subset of the independent parameters, with $\alpha$ satisfying a monic equation of degree at most $\sigma$ over $\mathbb Q(t_0)$. Take one primitive generator of the finite extension over $\mathbb Q(t)$, retaining its equation and all sample expressions. All other coefficients, including those of $X$, can be spread in a larger integral algebra of finite type. Invert the finitely many denominators and shrink to the counterexample locus. Its projection contains an open of the $t_0$-space by dominance. Specialize $t_0$ to **rational** values in that open and take a geometric closed point above them. The sample now belongs to $\mathbb Q(\alpha')$ of degree at most $\sigma$, even if the monic polynomial factors. Distinctness constraints can be retained. This contradicts the asserted arithmetic test.

For a finite arithmetic sample let $X'$ be the zero locus of **all** degree-$\sigma$ equations through the sample. Their vector space descends to $K$ by row reduction. Since $X'\subset X$, a valid Lang cover there also works for the sample in $X$. If the Uniform conclusion fails on the sample, every such equation vanishes on $X$ since $B\ge\sigma$. Then $X'=X$ and its domination hypothesis is retained.

For arbitrary point sets select a basis of evaluations on the polynomials through degrees $B$ and $B^2$ respectively. A missed point outside a proposed union would yield a product of at most $B$ equations of degree at most $B$, vanishing on the sample and nonzero there. For the empty union use one. For `Count` any positive-dimensional irreducible member of a Lang cover would dominate its own generic field by the all-generic-points hypothesis, impossible. Thus the same $B$ bounds points. This completes both directions. In particular no transcendental-field penalty remains. It does **not** bound the necessary $\sigma$-uniform arithmetic samples.

**PROVED-FULL [implication | unchecked | universal] · the other three files.** Under V, [06:105–110,205–212](../../statements_only/statements_only/BombieriLangConjecture.lean#L205-L212) have the qualitative consequences in [Batch E §1.4](astra63_w20_intake7_batch_e_p1_geometry.md#L290-L300). On the smooth log model $K+D$ big, use that divisor twice, $\epsilon=1/2$, degree one. For integral points outside a fixed finite set the normalized truncated count is bounded. Remove the effective part of a big decomposition and apply Northcott. Lift on a dense open to the resolution, extending points over the good DVRs by properness. Nondensity implies finiteness off the intrinsic geometric exceptional set by applying it on a positive-dimensional component of any putative infinite closure meeting the good locus. Over a curve of parameters use the degree bound off the total exceptional locus from Vojta Theorem 13.1. For the residual valuation test compose the DVR with each residue-field valuation via inverse image. A minimal homogeneous coordinate first minimizes in the DVR and then among ties downstairs. This preserves the unit test without gluing a rational map across codimension two. In using the [Hodge audit §1.5](astra63_w20_hodge_h1_and_3exports_audit.md#L162-L177) for the passage through specializations, keep $\deg(c_0)>\max(aM+b_0,2M)$. Pulling an equation of bidegree $(a,b_0)$ along a degree-$M$ section costs at most $aM+b_0$ and a distinct pair of sections agrees in degree at most $2M$. The term $b_0$ cannot be dropped, as $t^{10}X_1-X_0$ on $[1:t]$ contains $\Phi_{11}$. This route does not assume every Brody hyperbolic variety is of general type.

For [07:412–416](../../statements_only/statements_only/BombieriLangHeights.lean#L412-L416), `LogFormsAreDivisorial` holds by a valuation argument alone. Contract the maximal ideal to the chart ring. Its local coefficients lie in the valuation ring. If any normalized boundary equation is a unit, `UnitOff` makes every indicated $u_i$ a unit. For a nonzero sum with $m>0$, among its nonzero terms select the log-Jacobian with largest valuation **absolute value**. Divide by its $m$th power. Every term is integral and the required unit condition holds. If $f=0$ or $m=0$, take an independent basis translated individually into valuation units (invert elements outside the ring first, then add one to nonunits). This also works with the empty basis.

**[implication | unchecked | universal] · pricing exactly one cut.** [08:173–190](../../statements_only/statements_only/BombieriLangHypersurface.lean#L173-L190) `SizedDataExist` follows by a transcendence subbasis among the chart ratios, a primitive ground generator and expression of the finitely many tensors in the wedge basis. Clear denominators and choose a common eventual size. For `GeneralOver` adjoin the primitive element as one more coordinate to the normalized chart with leading one. Specialization follows by homogenizing, and regularity transfers since the constant field extension is finite separable and a valuation trivial on the rationals is trivial there. The raw [07:317–319](../../statements_only/statements_only/BombieriLangHeights.lean#L317-L319) bound pays exactly the shift from $g+5$ to $g+6$ in [08:144–152](../../statements_only/statements_only/BombieriLangHypersurface.lean#L144-L152).

For the two `OneHypersurface` clauses, assume respectively [06:138–147](../../statements_only/statements_only/BombieriLangConjecture.lean#L138-L147) or this `GeneralOver` with their own functions $G$. Put $Q=G(g)$ and $J=(\lfloor\log_2D\rfloor+2)G(g+d)$, multiplying $J$ by $d$ **only for the normalized forms clause**. If $D d=0$ take one. Else multiply the chart factor and all nonzero integral exceptional equations of size $Q$, homogenized on the independent ratios. There are at most $2^{(Q+2)(Q+1)^g}$ equations. The degree and binary log of one-norm fit $2^{(Q+3)^{g+2}}$. For low points take one selected ratio (positive dimension is required) and multiply all its possible homogenized primitive minimal polynomials. By Mahler the mass is at most $2^{d+2J}$ per factor. For $L=d+2J$ the coefficient box has at most $2^{(d+1)(L+2)}$ tuples. Since $(d+1)(L+2)+\log_2 L+1\le20(d+1)^2(J+1)$, degree and log-mass fit the second printed summand. No factor vanishes generically. Thus precisely the two height inputs suffice for the entire file, as in [43a303a §5](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L80-L91). The implication has not paid either height input.

**[implication | unchecked | class].** For the next argument put $A_i(g)=\operatorname{ack}(i,g+5)$ and $\Delta_F=\log|\operatorname{disc}F|$. Use the pinned [TV, EV and UV interfaces](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L128), specifically `EffectiveVojta.lean:638–680,954–987,1013–1026,1048–1053` and `UnboundedVojta.lean:262–298`.

#### 4.1 Elementary slope from the supplied forms

On a smooth projective resolution put $L=K+D_{\rm red}$, $H=\pi^*\mathcal O(1)$, $\delta=H^n$. The proper case has $D=0$. The coordinate relations give
$$
\delta\le g^{M-n}\le Q_g=(g+1)^g.
$$
Indeed, after choosing the $n$ independent coordinates, the remaining $M-n$ equations isolate the generic point over their rational function field. Apply Bézout to the corresponding component.

The divisorial hypotheses give global sections of $m_0L$ with $n$ independent ratios. At a boundary DVR write each logarithmic argument as a uniformizer power times a unit. At most one logarithmic uniformizer survives each wedge. Off the boundary all arguments are units. Resolve the base ideal of the sections and write $m_0L=F+E$, with $F$ basepoint-free, $E\ge0$, $F^n\ge1$.

A general linear-section curve has normalization genus at most $(\delta-1)(\delta-2)/2$. A boundary equation nonzero at the generic point bounds the reduced boundary intersection by $g\delta$. Adjunction gives
$$
H^{n-1}F\le m_0\delta(\delta+g).
$$
Khovanskii–Teissier therefore gives
$$
HF^{n-1}\le\delta[m_0(\delta+g)]^{n-1}.
$$
This includes $n=1$, where the right side is $\delta$.

Set
$$
t=1+n\delta[m_0(\delta+g)]^{n-1},\qquad a=m_0t.
$$
Then $(tF)^n>n(tF)^{n-1}H$. Algebraic Morse inequalities imply $tF-H$ big, hence $aL-H$ big. Uniformly for the supplied-order inputs,
$$
a\le R_g=g\{1+gQ_g[g(Q_g+g)]^{g-1}\}
   \le 2^{(g+3)^4}<A_{17}(g),\quad g\ge1.
$$

This uses the actual separate bounds $M+r\le g,\ m_0+n+1\le g$ for `FormsBounded`, or $M+m_0\le g$ for `BigDivisorial`. No conversion of ordinary forms to logarithmic quotients is needed. `Level` charges no size for $f$, which causes no problem in this argument.

#### 4.2 Exact EV cancellation

Choose the big error line $A=aL-H$, $\epsilon=1/a$. Present $L=P-Q$ by generated bundles. Present $A$ by the positive list of all $a$-fold products of the $P$ generators and the negative list of all $a$-fold products of the $Q$ generators times the original hyperplane coordinates. The Segre identity gives **exactly**
$$
h_A=a h_L-h_H.
$$
Choose the counting model compatibly away from the finite set of primes where resolution or the marked equations fail to spread. The normalized cost of all remaining such primes is at most a fixed $c_0$ (include their full support). For the empty boundary take $c_0=0$. Use EV `prescribed_correct` with integer $C\le-c_0$. With $N$ now the normalized archive count, its conclusion implies
$$
h_L\le N+R_F+\frac{a h_L-h_H}{a},
\qquad
\boxed{h_H\le a(N+R_F)},\quad R_F=\Delta_F/d.
$$

EV evaluates at the minimal point field. On extension $F/E$, the loss in normalized truncated count is at most $R_F-R_E$, since the different exponent is at least $e_w-1$. Thus the displayed inequality survives passage to the requested field. Spread the resolution and boundary away from finitely many model primes. At every remaining place a boundary contact maps into the common vanishing of the primitive boundary equations, giving the count comparison. Equivalently the loss on passing fields at a base prime is bounded by $\sum_w(e_w-1)\log Nw/[F:\mathbb Q]$. For the empty boundary the count is zero.

Consequently, **for every fixed degree ceiling** EV on an effectively encoded resolution supplies a computable proper cut and the literal height coefficients for `BombieriLangWith`, `LangVojtaWith` and `Level`.

#### 4.3 One cut before all degrees

Apply UV with point field equal to base field, $b=1,u=1$, and the same height choice. Relative ramification vanishes. Off one proper cut,
$$
h_H\le aN+C_g(d+\Delta_F).
$$
There are only finitely many generic coordinate presentations at fixed $g$. Each bounded relation gives finitely many roots over $\mathbb Q(t)$, and a relation for the algebraic constant $\theta$ yields a nonzero bounded univariate relation by extracting coefficients in $t$. The boundary lists likewise have finitely many nonzero possibilities. Hence $C_g$ can be taken common.

For sufficiently large absolute field degree $d$ the printed additive term dominates this bound, also after multiplying by $d$ for raw heights. For the remaining finitely many degrees take the union of the EV cuts in §4.2. Project the resulting proper closed set onto the independent $t$ coordinates, take a nonzero equation of its closure and clear conjugates and denominators. This supplies a single integer exceptional relation before all fields.

**The remaining gap for those three clauses is the size of that relation.** Neither UV nor this finite-union argument proves $A_{17}(g)$ or $A_{19}(g)$ for its degree and log coefficient mass. This uses UV with the archived log count normalized and then returned to its original scale. The cutoff in $d$ is also nonnumerical.

For $n=0$, the coordinate polynomials and Mahler measure give $h\le Mg\log2$ directly. In positive dimension $m_0=0$ cannot give independent ratios of regular projective functions.

#### 4.4 A qualitative uniformity argument [implication | unchecked | universal]

Assume V including the geometric general-type criterion of Theorem 13.1, additivity over a general-type base, and Abramovich's fibre power theorem in characteristic zero. First work over $\mathbb Q$ with bounded rational presentations. On each irreducible parameter stratum whose generic fiber dominates a general-type variety, descend a generic quotient after a finite Galois extension by taking the image of all its conjugate maps. The image is general type. For two targets, project the image to the first. General fiber components map generically finitely into the second and meet its geometric good open from Theorem 13.1. They are general type. Apply additivity over a general-type base and iterate.

Abramovich's fibered-power theorem now gives a dominant map from a main fiber power to a fixed positive-dimensional general-type variety. All data descend to some fixed number field. V nondensity gives a proper cut on that power containing all tuples of rational fiber points. On a dense base open its fiber restriction is nonzero. Tensoring evaluation maps shows that some bounded-degree polynomial cuts all rational points of each fiber properly. Noetherian induction on the remaining base gives a uniform degree. This extends the [curve-family argument:230–235](../wave-17/astra_w17_41file_deep_reduction_web_part2.md#L230).

Recurse on components. Intersect a non-rational component with a distinct conjugate to retain its rational points. Cut a dominating rational component properly as above. Retain a non-dominating component. Dimension drops, and Bézout bounds component numbers and degrees. This gives a uniform `Lang` cover over $\mathbb Q$.

For a degree-$q$ field use restriction of scalars in $qN$ variables. Project the resulting geometric pieces onto the chosen factor and close their images. A dominating image would make the source dominate. Degrees stay bounded under linear projection. This proves `Lang` over bounded-degree fields, and Step 3 above extends it to arbitrary allowed $t$. Products of covering equations give `Uniform` with a squared bound, and `Count` follows.

The proof yields an unspecified common bound. It gives no comparison with row 23 and no unconditional recursive growth claim for the pluricanonical multiples.

#### 4.5 Hyperbolic reductions [implication | unchecked | universal]

**Compact analytic premise.** [B90](../../wiki/pages/10-verified-building-blocks.md#L593) proves the required compact marked zero-distance implication conditional on Qin–Tian Corollary 5.1. This is a separate preprint dependency. Under it, every positive-dimensional geometric subvariety meeting the allowed marked open is general type. V then gives `HyperbolicFinite` by taking a positive-dimensional component of the closure of an infinite set. Entire projective curves lift to the punctured cone since holomorphic line bundles on $\mathbb C$ are trivial.

**New direct `HyperbolicAlgorithm` route.** Expand the signed procedure lists, using zero at out-of-range indices. Split into homogeneous components by scalar invariance. Work over $\mathbb Q[u]/(w)$, evaluating every slot of $w$ at the same indeterminate as required by the archive. The zero vector, if admitted by the difference test, has zero height. On each integral projective component meeting the complement of $H$, resolve and search for $a$ with $aK-2H_{\rm emb}$ effective. Bigness guarantees termination under the compact analytic premise. Apply §4.2 with degree ceiling $d$ and prescribed constant zero for the empty boundary. Off the computed cut,
$$
\logHeight_F(y)\le a\Delta_F.
$$
Push down the cut, include the complement of the resolution isomorphism open, and recurse on smaller-dimensional components. Ground-integral components suffice even when geometrically reducible, since EV requires integrality. Bound the finitely many terminal algebraic coordinates directly. The maximum of all $a$'s and $d$ times an integer upper bound for the terminal absolute heights is a valid output. Irreducibility of $w$ transports the chosen complex root embedding to each target field. This is partial recursive on the promise. No comparison of EV's output size with an Ackermann row is needed.

**Logarithmic $+5$ accounting.** For both projective and logarithmic `Special` the [dimension descent](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L44-L64) starts with all bounded relations of the point. At each general-type stage specialize the returned exceptional equation to a lower-dimensional component, preserving the original relations. A zero-dimensional stage gives the height bound directly. In the projective hyperbolic case adjoin the bounded coefficient as a coordinate, giving the printed $+6$ shift under the compact analytic premise. The remaining analytic premise is that every positive-dimensional projective subvariety meeting the marked open of a logarithmically hyperbolic-modulo pair is log general type with the induced boundary. Compact B90 alone does not establish it.

Assuming that implication and log `General`, normalize a nonzero coordinate of $y$ to one and lift to $Z_{ji}=\theta^j y_i$, $0\le j\le g$. Impose the recursion equations, the bounded annihilator of $\theta$, and the original equations in $Z_{10},Z_{0i}$. For $e>0$ replace each boundary monomial by
$$
\theta^a y_{i_1}\cdots y_{i_e}
\longmapsto Z_{a,i_1}Z_{0,i_2}\cdots Z_{0,i_e}.
$$
It has ordinary degree $e$ and no greater coefficient mass. Integrality of $\theta$ preserves the finite-place maximum exactly, so the count is unchanged. For $e=0$ the nonempty cone has empty geometric boundary and the zero count suffices. On the geometric component through the marked embedding, the parameter is constant and the block lift is linear projectively.

Run [the row-19 descent:46–64](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L46) directly with $D_0=(g+2)^2,\ M'=(g+1)(M+1)-1$. For $s=0,d$, the bound is
$$
\operatorname{ack}(20,D_0+5+s+2(M'+1))
\le\operatorname{ack}(21,g+s+5).
$$
Thus the extra coordinates fit **both** printed log coefficients. The unrestricted separator $h$ is used only for noncontainment via specialization. This resolves the arithmetic block-lift expense conditional on log `General` and the analytic implication.

#### 4.6 Both simultaneous hypersurfaces [implication | unchecked | universal]

`SizedDataExist` follows by choosing the primitive element, chart, transcendence subbasis and wedge basis and clearing finitely many denominators. The exact conversions from the two requisite height clauses are [already established:82–91](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L82).

There is a further reduction independent of their printed exceptional sizes.

* For fixed $g$, UV gives a finite common proper cut and $h\le C_g(d+\log D)$ off it. This also works without supplied forms by choosing some $a$ with $aK-H$ big for each of the finitely many generic presentations. Multiply the primitive minimal polynomials of one selected ratio as in the preceding conversion. Their required log-mass budget is $O_g(d^2(\lfloor\log_2D\rfloor+2))$. For sufficiently large $d$, the second printed summand absorbs this and the fixed cut uniformly in $D$.
* For fixed $g,d$, use §4.4 to get a common degree bound for a proper polynomial on the points over each field. Here one uses the generic property on each geometric component of these fixed varieties, whose proper closed cuts therefore all drop dimension. Intersect with each geometric component and project to the independent $t$ coordinates. The resulting exceptional images have dimension $<n$ and bounded degree by Bézout. Include all conjugate fields and components, giving a Galois-stable set of selected tuples.
* Outside the fixed UV cut the tuples have height $O_{g,d}(1+\log D)$. For each field include all its embeddings, and use a product of the bounded-degree separators if needed. The degree-bounded evaluation matrix has a nonzero rational kernel by Galois invariance. Choose pivot columns and one free column. Cramer's rule bounds the primitive integer relation's log mass by $O_{g,d}(1+\log D)$. The matrix rank is bounded independently of the number of points.
* Minkowski successive minima give a primitive generator of house $O_d(\sqrt D)$, by a bounded integer combination avoiding the finitely many embedding coincidences. Counting its monic polynomials gives $O_d(D^{d(d+1)/4})$ possible fields. Multiply the relations, homogenize, and include the chart and UV cuts. Both degree and log mass are
$$
O_{g,d}\!\left((1+\log D)D^{d(d+1)/4}\right).
$$
The second printed summand exceeds $D^{20(d+1)^2}$ for $d,D\ge1$. Hence it eventually pays for the product. If either ceiling is zero, use $1$.

Under the stated qualitative inputs this leaves **only finitely many potentially failing $(d,D)$ boxes for each fixed $g$** for both simultaneous cuts. The argument gives no numerical location or verification of those boxes.

### 1.5 S5 · Good reduction, plane descent and residual images

**PROVED-FULL [implication | unchecked | class] · all ternary and quaternary cubics.** Under A both literal `Count` and `Szpiro` in [29:31–57](../../statements_only/statements_only/ShafarevichVarieties.lean#L31-L57) hold for $(n,d)=(3,3),(4,3)$ over **every** ground field, in addition to the binary result of [43a303a §9](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L261-L277). Here $n$ counts variables. Write $D=[K:\mathbb Q]$, $\Sigma=\sum_{S}\log Nv$, $T=1+\Sigma+\log|\Delta_K|$. A cost bounded by $(2D)^c T$ in log height is allowed, with $c$ computable in the format. Over an extension of bounded relative degree unramified off $S$ and bounded rational primes, the normalized log discriminant is at most $\log|\Delta_K|/D+\Sigma/D+O(1)$ by the different bound. Only **fixed** choices of A are used, so one integer majorizing the finite set of constants may be built into the existential computable function.

* For a smooth plane cubic use its Jacobian, good away from $S$ by relative $\mathrm{Pic}^0$. Put $z=j/1728$. At good primes away from 6, $z$ is integral, positive orders of $z$ are multiples of three and of $1-z$ multiples of two by the two invariants and unit discriminant. Unless $z=0,1$, apply A to $(z,1-z,-1)$ with both fields $K$, $\epsilon=1/10$, $u=b=1$ and three terms. The radical is at most $\Sigma/D+\log6+h(z)/3+(h(z)+\log2)/2$. The slope $11/12$ is strictly below one, giving admissible $h(j)$. A short Weierstrass model with coefficients $-3j/(j-1728),-2j/(j-1728)$, or standard constant models for the two exceptional values, is small. The two degree-three bundles become equivalent by translation over the algebraic closure since multiplication by three is surjective. Thus this is a small **projective** representative even for a cubic without a ground point.
* For a smooth cubic surface split its 27 lines in a Galois extension of relative degree $\le27!$. It is unramified outside $S$ by the local smooth presentations. In fact the projective relative scheme of lines has isolated unobstructed points on every geometric fibre ($H^0,H^1$ of the normal bundle $\mathcal O(-1)$ vanish), hence is finite étale. Mark six disjoint lines. The classical blow-up description of smooth cubic surfaces contracts them to six points of $\mathbb P^2$ with no three collinear and no six on a conic. The marking has this property at every good place. To see compatibility, extend the six lines over a splitting DVR and use constancy of intersections to keep them disjoint. The class $L$ of a plane line is represented by the transform of the line through the first two points plus those two exceptional curves. This seventh line extends too. On each fibre $3L=-K+\sum E_i$, by the configuration (or specialize this equality, since a vertical divisor is a multiple of the fibre). The Picard group of the geometric special fibre is torsion free. Thus the system is the blow-down there too, has three sections and no higher cohomology. Base change and evaluation give the relative plane map. The same linear system works over the splitting field.
* Normalize four points to the coordinate vertices and $(1,1,1)$ by the unique projective frame. The remaining two are $(x,y,1)$ and $(x',y',1)$. Every three-row minor for a choice of distinct points is a unit in local primitive coordinates at each good place. In particular all four parameters **and their differences from one** are units there. The normalized parameters are intrinsic to the ordered marking, so the independent local changes in `GoodReduction` do not affect this conclusion. Apply A over the line field with $\epsilon=u=b=1$. Each parameter has admissible height. Take the four-dimensional space of cubics through the six points by solving six linear equations in ten coefficients. Minors give a basis of admissible height. The anticanonical embedding is the original cubic surface. Substituting this basis into the twenty cubic monomials gives a one-dimensional relation kernel in degree nine on the plane. Maximal minors give its small cubic equation.

**Ground descent and the count.** For clarity the [ground splitting argument](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L261-L271) applies here as follows. A geometric projectivity to the small representative $B$ is isolated in projective matrix charts. The smooth cubic has finite projective stabilizer by the regular sequence of partials and Euler, which leave no infinitesimal linear syzygy modulo scalars. Bézout bounds the degree of the isomorphism field. Over good splitting DVRs an isomorphism between smooth presentations extends. For elementary divisors with extreme exponents $0,a$, comparing the unit monomial $X_i^2X_j$ at a minimum coordinate in the first form and a maximum coordinate in the second gives $2a\le c\le a$ for the common scaling exponent. Inertia differences therefore specialize to the identity. They are trivial after excluding primes up to the stabilizer bound by the congruence kernel in the adjoint representation. The bad primes of $B$ cost only admissible height by its discriminant. The normal field of matrices $M/K$ has bounded relative degree and admissible log discriminant. The original scalar choices in local good reduction need no global simultaneous bound.

For $P$ carrying the original divisor to $B$, the projectivities $P\sigma(P)^{-1}$ have small ratios by the isolated equations between $\sigma B$ and $B$ (fixed-format elimination or arithmetic Bézout). Trace matrix units times a small integral rational basis of $M$ under the twisted action. These span $P\mathrm{Mat}_n(K)P^{-1}$ and yield a small basis $A_i$. Clear the multiplication constants and include identity to form an order. In original coordinates let it act on $\mathcal O_K^n$ and take the resulting lattice. Use archimedean norms after applying $P$ at one chosen extension per place. The basis operators now have log norms of admissible cost. For a shortest vector $v$, some $n$ images give a $K$-basis since the algebra is full. Multiply by a small integral rational basis of $K$ for $nD$ independent lattice vectors of length $\le e^{H}\|v\|$ including the same bound after any one further basis action, with admissible $H$. Packing bounds covolume below by the ball of radius $\|v\|/2$. Hadamard and Cramer in a lattice basis give rational coordinates of admissible height for each action, hence ground matrices of admissible height. The intertwining line back to $A_i$ is determined by linear equations and has small ratios. Substituting and normalizing one nonzero coefficient gives the required ground representative. These bounds use only fixed-format operations and polynomial losses in $D$, including conversion to relative heights. Counting ground coefficients by minimal polynomials (mass at most $2^D\exp(Dh)$ for absolute height $h$) gives the literal exponential list after increasing $c$.

**PROVED-FULL [implication | unchecked | class] · three `General` outputs for curves with a genus-zero quotient.** Under A, in [29:218–228](../../statements_only/statements_only/ShafarevichVarieties.lean#L218-L228) restrict $n=1$ to curves admitting some geometric finite automorphism group with genus-zero quotient, including every hyperelliptic curve. No marked cover need descend to $K$. The genus $g\ge2$ is bounded computably by $N+d$ by Bézout and birational plane projection. For the rigid branch, `Generate` and `SameModel` give ample canonical bundle as in [43a303a §9](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L253-L260), so also $g\ge2$. A good contraction in the literal local test is flat by torsion freeness, with smooth fibres by the tangent test and constant fibre dimension, giving good curve reduction. In detail every component has dimension at least one by the dimension formula for the flat closure of the integral generic fibre, and every geometric projective tangent dimension is one. The degree and genus bounds also follow by projecting the nondegenerate smooth curve after base change.

The group order is $\le84(g-1)$ and the number of branch points is bounded by Riemann–Hurwitz. The action splits over bounded relative degree. At a good DVR automorphisms of the genus-$g$ curve extend uniquely after splitting by uniqueness of the smooth stable model, and specialize faithfully by unramifiedness of the isomorphism scheme ($H^0(T_C)=0$). Thus inertia fixes the automorphisms. Away also from primes dividing the group order the quotient is smooth, and branch marks remain disjoint after splitting. Indeed a point stabilizer injects into the tangent scalars and is cyclic. A tame generator is linearized by averaging a local parameter, and its unique fixed section lifts all the nonidentity powers' common fixed point. Two distinct ramified orbits cannot coalesce. The branch splitting field is consequently unramified there. Normalize three marks (at least three by Riemann–Hurwitz) to $0,1,\infty$. The same application of A gives admissible heights of **every** remaining mark.

Here is one way to keep the reconstruction computable, even when the covering group varies. For a degree-$l$ map of a smooth curve to the marked line the finite flat algebra splits as $\mathcal O\oplus\bigoplus_{i=2}^l\mathcal O(-a_i)$, $a_i>0$, $\sum a_i=g+l-1$ by connectedness and Euler characteristic. Enumerate these finite lists. In two standard charts write multiplication constants of degree at most $a_i+a_j-a_k$ with the usual transition, zero for a negative bound. Unitality, associativity, commutativity, smoothness and étaleness off the marks are finite polynomial tests by the multiplication table, Jacobian criterion and trace determinant. Smoothness and one global function ensure geometric integrality. Eliminate quantifiers over algebraically closed fields. For each nonempty fibre one can choose coordinates successively with bounded relative degree and admissible height. After projecting the remaining coordinates, each one-variable Boolean test either imposes a nonzero polynomial equality, giving a root of controlled height, or permits all but boundedly many integers. Branch on the actual nonzero coefficients and use the height bound for roots. Format bounds are recursive by finite elimination. There are at most $(l!)^b$ geometric covers of the punctured line with $b$ marks by monodromy. To ensure that **every** cover is reached, project away the isomorphism class of each prior table using invertible bundle matrices with entries of degrees $a_i-a'_j$ as appropriate. Repeat until empty, with the finite monodromy cap. This step prevents choosing only one small representative among several inequivalent covers.

On the affine chart take the base variable and a primitive linear combination of the algebra basis with small integer coefficients, avoiding the at most $l(l-1)/2$ equality hyperplanes on sheets. Its characteristic polynomial supplies the relation. Multiply its coefficient conjugates to get a nonzero ground relation. Adjoin a covering isomorphism over bounded relative degree by the finite sheet permutations, obtaining the demanded field generators over $L$. For the two lists, count the ordered normalized marks by minimal polynomials, then the boundedly many covers. Within each geometric type fix one good-outside-$S$ ground representative if any. Its twists are counted by the finite Galois sets of geometric isomorphisms with their right automorphism action. The sets have bounded size and inertia outside $S$ is trivial by the same specialization argument for isomorphisms between two good models. Splitting fields of bounded relative degree unramified outside $S$ have admissible log count by the different bound and Minkowski small primitive elements [43a303a:238–242](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L238-L242). On each splitting field the number of actions is bounded in the format, and equivariant torsor isomorphism gives a ground isomorphism by descent. Smooth projective curves are their own unique smooth birational models. This proves the two list bounds as well as the equation bound with one enlarged computable exponent. It leaves curves without such a quotient and higher dimensions untreated.

**PROVED-FULL [implication | unchecked | class] · row 17 with the printed degree.** For every geometric hyperelliptic curve of genus $g\ge2$ over $F$ whose branch points admit a normalization **all of whose marks are rational over $\mathbb Q$**, including arbitrary $F$-twists, rational explicit abc A0 suffices for [17:25–30,93–100](../../statements_only/statements_only/EffectiveShafarevich.lean#L93-L100). Write $d=[F:\mathbb Q]$, $b=g+d+5$, $C=1+\Sigma/d+\log|\Delta_F|$, and $H_0=T_4(10^8 b^2)C$. For each nontrivial normalized mark $\lambda$ every prime of its rational triple is 2 or under $S$ by the tame argument. Order the absolute terms of the primitive triple so the two smaller add to the largest. A0 with $\eta=1/3$ gives
$$
 h(\lambda)\le \max\{\mathrm{heightThreshold}(1/3),\tfrac32(\Sigma+\log2)\}\le H_0 .
$$
Use the odd equation $Y^2=f(X)$ with $f$ monic of degree $2g+1$ having these finite marks. It is good away from 2 and the collisions or poles, all charged at the ground places as above. Over a splitting field $M/F$ of the isomorphism torsor of the given curve with this one, of degree $\le(84(g-1))!$, inertia is trivial at other good places. A rational basis of integral elements of $M$ of small height is available by successive minima.

To make the very loose size comparison explicit put $R=T_2(100b^3)$. Then $[M:\mathbb Q]\le R$, $\log|\Delta_M|\le R^4 C$ by the different bound, and those basis heights are $\le R^6 C$ by Minkowski (covolume $\le\sqrt{|\Delta_M|}$ in the scaled Euclidean embedding, first minimum at least one). Take the $5g-5$ tricanonical sections
$$
 X^iY^j(dX/Y)^3,\qquad j=0,1,\quad 2i+(2g+1)j\le6g-6 .
$$
The unique pole orders and Riemann–Roch prove the basis assertion. A cocycle acts through a permutation of the marks by a fractional linear substitution and $Y\mapsto eY/(cX+d')^{g+1}$. The matrix ratios are obtained from two triples by the cross-ratio formula, and $e^2$ by comparing a nonzero coefficient of the transformed binary branch form. The differential is multiplied by the determinant times $(cX+d')^{g-1}/e$. In the displayed basis all negative powers cancel. Taking Galois traces of sections multiplied by the small integral basis spans the fixed space by semilinear descent. Choose a ground basis. Two of its small integral combinations $s_0,s_1$ can be made basepoint free (fix $s_0$ first and avoid its at most $6g-6$ zeros). The map $s_1/s_0$ has that degree. Choose $s_2/s_0$ separating the generic sheets, by avoiding the pair hyperplanes. A grid of side $(6g)^2+1$ suffices by the polynomial grid lemma. This gives a birational plane map of degree $6g-6$, since $3K$ is very ample.

Substitute the three sections into all homogeneous monomials of degree $6g-6$ and reduce using $Y^2=f(X)$. The kernel is one line. Its normalized minors descend to $F$ by uniqueness. Dehomogenize for the irreducible relation of degree $\le6g-6\le8g-8$. For an explicit overestimate, the fractional substitutions, coefficient comparisons and expansions above use at most $(100b)^{100b}$ summands and factors per entry, so heights $\le R^4 H_0$ before trace by the sum and product inequalities. Traces and the three linear combinations cost $\le R^{12}H_0$. Substitution products and reductions have fewer than $(100b)^{100b^2}$ terms per coefficient with at most $(100b)^3$ factors each. Determinants have order at most $(6g+1)^2$. Even charging each permutation separately and summing over all coefficients gives $\le R^{30}H_0<\operatorname{ack}(28,b)C$ (use $\operatorname{ack}(5,b)$ and $b\ge8$). This proves the ground-field **sum** of absolute log heights, with the normalization of row 17. For the separate fixed $X_0(23)$ example [E2:147–166](astra63_w20_intake7_batch_e_p1_geometry.md#L147-L166), the degree-six equation has sum $\log24640$ after every base change. Its character filters at 2 and 3 intersect in $\{0,1\}$ modulo 11. No arbitrary curve has been assigned these filters.

#### 5.1 EffectiveShafarevich — all twists of $X_0(23)$

[theorem | unchecked | class] **Unconditional.**

Write $d=[F:\mathbb Q]$, $\Delta=\log|D_F|$, $\Sigma=\sum_{v\in S}\log Nv$, $C=1+\Sigma/d+\Delta$. E2 supplies the equation
$$
u^2=f(t)=1-8t+2t^2+2t^3-11t^4+10t^5-7t^6.
$$
[Source, lines 147–170](astra63_w20_intake7_batch_e_p1_geometry.md#L147)

The extension to **every geometric twist** follows from an elementary automorphism certificate. The arithmetic certificate is
$$
\operatorname{disc}f=2^{12}23^6,\qquad
Z(f\bmod59)=\{2,7,9,15,34,44\}.
$$
For each root omit it and sum the squares of
$$
J(\lambda)=\frac{(\lambda^2-\lambda+1)^3}{\lambda^2(1-\lambda)^2}
$$
over the five four-subsets of the remaining roots, with $\lambda$ their cross ratio. In the displayed order the residues are
$$
38,\ 17,\ 40,\ 41,\ 43,\ 54.
$$
They are distinct. Any projective automorphism of the six points specializes in this good marked configuration, and hence must fix every root. Thus the geometric automorphism group is exactly the hyperelliptic involution group.

Every twist consequently has equation $u^2=\delta f(t)$. Let $L=F(\sqrt\delta)$. At a prime outside $S\cup\{v\mid 46\}$, good reduction of both curves makes the twist character unramified, by the Jacobian's prime-to-residue-characteristic Tate module. The different bound gives
$$
\log|D_L|\le 2\Delta+\Sigma+d\log184.
$$
Minkowski successive minima give an integral $\alpha\in L\setminus F$ with all conjugates bounded by $(2d)!\sqrt{|D_L|}$. Replace $\delta$ by $(\alpha-\tau\alpha)^2$, with $\tau$ the quadratic involution. The trivial twist takes $\delta=1$. Therefore
$$
h(\delta)\le2\log(2(2d)!)+2\Delta+\Sigma+d\log184.
$$
The exact coefficient **sum** is bounded by
$$
7h(\delta)+\log24640\le96d^2 C.
$$
The irreducible equation has total degree six, generates the original ground function field, and $96d^2<\operatorname{ack}(28,d+7)$.

This proves the entire [SmallModel requirement, lines 25–30 and 93–100](../../statements_only/statements_only/EffectiveShafarevich.lean#L93) on this twisting family, including nonsplit ground presentations.

#### 5.2 Prime-level modular curves and Fricke twists in every genus

[theorem | unchecked | class] **Unconditional extension.**

For every prime $p$ with $g(X_0(p))=g\ge2$, every ground-field base change and every quadratic Fricke twist, the following sufficient coefficient-sum bound works.
$$
\boxed{[100(g+d)]^8 C.}
$$

Here is a construction retaining the exact plane degree.

* Let $e_2,e_3$ be the elliptic-point counts. Use weight $2m=4$, except take $2m=6$ when $g=2$ and $e_2+e_3=0$. Modular forms vanishing to order at least $m$ at both cusps realize the complete system of
$$
B=mK+\sum_{e=2,3}\lfloor m(1-1/e)\rfloor E_e .
$$
Its degree $s$ satisfies $2g+1\le s\le8g-8$. In particular the elliptic corrections are essential.
* All the relevant cusp forms are new because the level-one weight-four and weight-six cusp spaces vanish. For each Fricke sign take the rational integral trace forms $\sum_f a_i(f)f$ over normalized eigenforms of that sign, for $i\le\lfloor2m(p+1)/12\rfloor$. Sturm injectivity and the real eigenform coefficient pairing show they span. Impose the first $m-1$ vanishing coefficients in each sign space. Fricke gives the other cusp automatically.
* Put $B_0=100(g+d)$. The genus formula gives $p\le12g+13$. Deligne's coefficient bound $|a_n(f)|\le n^4$ and minors of order at most three give an integral sign basis with coefficients through $ms+s^2$ bounded by $B_0^{40}$.
* For a Fricke twist, its splitting extension is quadratic and unramified outside $S$ and $p$, by faithful action on the Jacobian. The preceding Minkowski argument bounds the logarithmic size of an integral square root by $10B_0^2 C$. Multiply the negative-sign basis by this square root. These are ground sections on the twist.
* A general triple of sections has no relation in degree $s-1$ by generic birational projection. A corresponding nonzero multiplication minor is a polynomial of degree $(s-1)\binom{s+1}{2}$ in the triple's coefficients. The integer grid from zero through this degree therefore contains a working triple. Independence is detected by Fourier coefficients through $ms+s^2$, since a nonzero section of $B^s$ has at most $s^2$ zeros.
* Absence of a relation in degree $s-1$ forces the plane image degree to be $s$, hence there are no basepoints and the map is birational. In degree $s$ the relation kernel is one-dimensional. Its minors give coefficient ratios over $F$. There are at most $B_0^2$ columns, each entry bounded at every embedding by $(B_0^{46}\exp(10B_0^2C))^s$. Hadamard, normalization by one nonzero coefficient and summation give the displayed $B_0^8 C$.

This is below the printed Ackermann budget already at $g+d=3$. It provides the ground generators, irreducibility, total degree and sum-height clauses simultaneously. The general projection argument alone in the [later reduction, line 228](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L228) had left the quantitative height unpaid.

**Row 29 consequence.** For the $n=1$ general and rigid inputs whose smooth projective curves are in this modular family, all three [General clauses, lines 218–228](../../statements_only/statements_only/ShafarevichVarieties.lean#L218) hold unconditionally with
$$
G(a)=100+30a^2,\qquad a=N+q
$$
where $q$ is the defining degree. Indeed Bézout and plane projection bound the genus by $M=(a+1)^{2a}$. Take $L=K$ in the presentation clause. The relative coefficient height is at most $L_0=(200M)^8d^9(1+\Sigma+\Delta)$. There are at most $100M^2$ positions. Counting primitive minimal polynomials gives log count at most $1000M^2dL_0$, within the proposed exponent. Smooth projective curves with isomorphic function fields are isomorphic, paying both lists.

#### 5.3 Serre — an infinite simultaneous four-clause family

[theorem | unchecked | class] **Unconditional.**

Over $\mathbb Q$, take
$$
E:y^2=x^3+Ax+B
$$
with integral coefficients satisfying the compatible congruences below.
$$
5\mid A,\quad v_5(B)=1,\qquad
(A,B)\equiv(-3,2+q)\pmod{q^2}\quad(q=7,11),
\qquad(A,B)\equiv(2,4)\pmod{13}.
$$
There are infinitely many $j$'s. Both multiplicative discriminant valuations at 7 and 11 equal one, excluding CM.

At 5, adjoining a sixth root of 5 and scaling gives good reduction with $j=0$ in the residue field. The tame inertia action has order six and Frobenius conjugates it by the fifth power. For $\ell\ge7$ this exchanges the distinct inertia eigenlines, proving irreducibility. At 13 there are 17 points, giving $a_{13}=-3$ and discriminant $-43$. The polynomial is irreducible modulo $2,3,5$, settling the remaining primes.

For every $\ell$, choose $q\in\{7,11\}\setminus\{\ell\}$. Tate inertia supplies a transvection with unit parameter at every $\ell$-power level. An irreducible residual image moves its fixed line, so conjugation supplies the opposite elementary group. Consequently
$$
\rho_{\ell^\infty}(G_{\mathbb Q})=\mathrm{GL}_2(\mathbb Z_\ell)
$$
for every prime. Compare the earlier [single-curve argument, lines 442–450](astra63_w20_intake4_batch_b_p0p1_arithmetic.md#L442).

Over every degree-$d$ field, restriction preserves residual SL at $p>\max(d,3)$ by the action of order-$p$ transvections on the cosets. Quadratic twists preserve the perfect SL subgroup. This also covers **every geometrically isogenous elliptic curve** over the ground field. A primitive geometric isogeny is unique up to sign, and if its degree were divisible by $p$, its cyclic kernel would yield a stable line. Thus its $p$-torsion map is invertible.

The Weil pairing supplies full determinant when $p\nmid D_F$. The additive witness is any basis of geometric $p$-torsion, and the analytic non-CM test is the usual one by uniformization with $g_2=c_4/12,g_3=c_6/216$. This proves all four literal [Serre clauses, lines 47–109](../../statements_only/statements_only/SerreUniformityQuestion.lean#L47) on this family, with substantial room at every printed threshold.

#### 5.4 Torsion — linear extension degree and arbitrary isogenies

[theorem | unchecked | class] **Unconditional.**

The [field argument, lines 45–53](../wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L45) identifies $M=\mathbb Q^{\rm tr}(i)$, proves `CMFieldProperties` and injects rational torsion into the fixed-geometric group. Dimension zero is immediate.

For the family of §5.3 put $J=\rho(G_M)$. Complex conjugation $c$ is central on $M$. Every commutator with $c$ belongs to $J$.

**Odd levels simultaneously.** Restrict the commutator inputs to $G_{\mathbb Q(E[2])}$. Squaring each multiplicative inertia transvection retains a unit parameter at every odd prime and kills its mod-two action. Normality and irreducibility again give full odd local SL. In a $c$-eigenbasis commuting with $c$ doubles the elementary parameters. Goursat gives the full product of odd SL factors, since the three-factor is solvable and the larger factors have distinct simple projective quotients. The commutator subgroup constructed this way has pro-two projection at 2. The odd product has no two-group quotient. Thus $J$ contains the odd product independently. Here the three-factor has no quotient of order two since it is generated by pro-three elementary groups. Taking the closed subgroup generated by the chosen commutators suffices.

**At two.** Choose a primitive integral $+1$ eigenvector $v$ of $c$. Its symplectic transvection satisfies $[c,U_v(t)]=U_v(-2t)$. The full two-adic image gives the required lifts. Local normality under the full $\mathrm{SL}_2(\mathbb Z_2)$ supplies all primitive directions. The three directions $e,f,e+f$ span $\mathfrak{sl}_2(\mathbb F_2)$ in every successive congruence quotient. Closedness gives the entire principal level-two kernel. Therefore
$$
J\supseteq\Gamma_2(2)\times\prod_{\ell\text{ odd}}\mathrm{SL}_2(\mathbb Z_\ell).
$$
Its index in adelic SL is at most six.

For every extension $K/\mathbb Q$ of degree $d$, the image over $KM$ has index at most $6d$. This remains the same after changing to the Tate lattice of any $K$-isogenous elliptic curve. Indeed the image stabilizes both lattices, and conjugate maximal compact subgroups of adelic SL have equal Haar volume by the determinant-one adjoint action. A primitive point of order $N$ has SL orbit of size at least $N^2/\zeta(2)$. Taking exponents of finite torsion subgroups yields
$$
\boxed{\#E'(KM)_{\rm tors}\le\pi^2d}
$$
for every $K$-isogenous $E'$. Geometric isogenies cost at most one quadratic extension, giving $2\pi^2d<20d$.

**Higher dimension.** If $A/K$ is geometrically isogenous to a product of these elliptic curves, define all its endomorphisms over an extension of degree at most $3^{16g^4}$. Indeed the endomorphism lattice has rank at most $4g^2$ and reduction modulo three is faithful on finite integral matrix groups. Rational idempotents give a filtration by elliptic quotients over that extension. Multiplying torsion bounds along the filtration proves the exact [Torsion cap, lines 43, 68–86](../../statements_only/statements_only/TorsionConjecture.lean#L43) with the smaller bound
$$
(20\cdot3^{16g^4}d)^g.
$$

#### 5.5 General real-base finite-index improvement

[theorem | unchecked | class] Under exactly the principally polarized real-base hypotheses of [713ca43, lines 99–100](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L99), write $b=[K:K_0]$, $I=[\mathrm{Sp}:H]$, $H=\mathrm{Sp}\cap\rho(G_{K_0})$. A complementary bound is
$$
\boxed{\#A(KM)_{\rm tors}
 \le 2^{10g+1}\zeta(2g) I^5 b.}
$$
Take the minimum with $4^g\zeta(2g)^2 b^4 I^2$.

Proof. Choose an integral symplectic basis adapted to the saturated positive eigenspace of $c$, so $c(x,y)=(x+Sy,-y)$ for symmetric $S$. In coordinates $(X,Y)=(2x+Sy,y)$, conjugation is diagonal. The image lattice contains twice the standard lattice. Both symmetric shear groups $U(2A),L(2B)$ preserve it.

Intersect each with $H$, obtaining additive parameter sublattices of respective indices $i_+,i_-\le I$. Commutation with $c$ places $U(4A),L(4B)$ for those parameters in $\rho(G_{K_0M})$. The transformed point has order $m\ge N/2$.

At each prime orient the two coordinates so $X$ is primitive. At primes outside $2i_+i_-$ both shear directions are full and the primitive orbit is full. At a remaining prime $\ell^e\parallel m$, let $a_\ell,b_\ell$ bound the two additive image indices. Bound $a_\ell,b_\ell$ by the indices of the two symmetric parameter submodules at $\ell$, multiplied by the local cost of 4 on $g$ coordinates. Evaluation of symmetric matrices on a primitive vector surjects onto the full vector lattice. The orientations may switch prime by prime, so use only $\prod a_\ell b_\ell\le4^{2g}I^2$, and hence $\prod a_\ell^2 b_\ell\le4^{4g}I^4$. The lower shear gives at least $\ell^{eg}/a_\ell$ choices of $Y$. Their minimum content exponent $r$ satisfies $\ell^{rg}\le a_\ell$, and at least a fraction $1-1/\ell$ attain it. Each such $Y$ permits at least $\ell^{eg}/(a_\ell b_\ell)$ distinct upper shifts. The parameter modules decompose primewise by closedness and the Chinese remainder theorem. For the fraction assertion, reduce the coset of attainable $Y$ modulo the next content level. It either misses zero or has at least $\ell$ elements. At $r=e$ one takes the entire singleton. Finally
$$
\prod_{\ell\mid 2i_+i_-}(1-1/\ell)^{-1}\le2\sqrt{i_+i_-}\le2I.
$$
Multiplication gives orbit size at least $N^{2g}/(2^{10g+1}\zeta(2g)I^5)$. A $KM$-point has orbit over $K_0M$ of size at most $b$. Apply this to the exponent of each finite subgroup.

This argument keeps the real field of definition and finite integral index. The [live CM-base counterexample, line 98](ACTIVE_ERRATA.md#L98) remains applicable.

#### 5.6 All geometrically elliptic CM products at the printed torsion cap

[implication | unchecked | class] Under F or E. *Frozen statement register* *(pinned Tier-1 external import)*.

For an imaginary quadratic field of discriminant magnitude $q$, the strip and the classical imaginary quadratic class-number formula give
$$
h_k\ge q^{1/4}/10000.
$$
For completeness, put $\delta=(8+\log q)^{-1}$. The completed quadratic $L$-function logarithmic derivative on $[1,1+\delta]$ is at most twice its value at $1+\delta$, termwise over zeros using $1-\beta\ge1/8$. Euler products bound the latter by $\frac12\log q+1+2/\delta$. Removing the gamma factor and integrating costs at most five. Hence $L(1,\chi)\ge\delta/(2e^5)$, giving the asserted class-number bound.

Let $E/K$ have CM order $\mathcal O=\mathbb Z[\tau]$, conductor $f$ and discriminant magnitude $D=f^2q$. The ring class number formula gives
$$
d\ge h(\mathcal O)\ge h_k\varphi(f)/3
\ge D^{1/4}/(30000\sqrt2).
$$
Thus $D<(2^{16}d)^4$.

Now let $P\in E(KM)$ have order $N$. Classical CM reciprocity on marked isomorphism classes realizes the anti-ratios $u/\bar u$, $u\in\widehat{\mathcal O}^{\,*}$, through commutators with complex conjugation. These commutators fix $M$. The marked orbit has size at most $d$.

Locally the CM lattice is free of rank one over the quadratic order. For units $u=a+b\tau,v=c+e\tau$, equality of the two anti-ratio actions on the primary point implies
$$
(ae-bc)(\tau-\bar\tau)P=0.
$$
Multiplying once more by $\tau-\bar\tau$ shows $N\mid D(ae-bc)$. Put $N'=N/\gcd(N,D)$. The unit directions modulo $N'$, quotienting by scalar units, number at least $\varphi(N')$, including conductor primes. Indeed in the split, inert and ramified or nonmaximal cases at $p^k$ the respective counts of directions are $p^{k-1}(p-1),p^{k-1}(p+1),p^k$ by reduction and lifting. Locally a proper fractional ideal of a quadratic order is invertible, so these directions apply to every geometric CM lattice. The automorphism ambiguity costs at most six. Consequently
$$
\varphi(N')\le6d,\qquad N\le72d^2D,\qquad
\boxed{\#E(KM)_{\rm tors}\le2^{150}d^{12}.}
$$

The endomorphism-splitting and filtration argument of §5.4 now proves
$$
\boxed{\#A(KM)_{\rm tors}\le
  \bigl(2^{150}(3^{16g^4}d)^{12}\bigr)^g}
$$
for **every abelian variety geometrically isogenous to a product of CM elliptic curves**, allowing arbitrary orders, twists and isogeny degrees. This also covers mixtures with the non-CM family of §5.3. The logarithm base two of the fixed factor is below $512g^5$, safely absorbed by $\operatorname{ack}(6,g+9)$. Both literal cardinalities follow.

For arbitrary curves, the exact remaining tests of [b9a31e3 §1.9](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L315-L331) are still necessary. Put $T=T_3(20)$. They require SL for $p>Td^4$, over $\mathbb Q$ already for $p>T_2(161)$, and over quadratic fields for degree-two $j$ at unramified $T_2(1010008)(2+\lfloor\log_2|D_F|\rfloor)^{120}<p<16T$. For $d\ge3$ the coefficient $252500\cdot2^d+8$ already exceeds $2^{20}$ with enough margin for $d^4$ after two more exponentials. In the quadratic case rational $j$ is covered by twisting and index two. Thus every other image condition follows as above. Neither a Mordell finiteness result for a fixed level nor Hodge generality bounds these varying-level images.

#### 5.7 Every fixed hypersurface format and curve genus

[implication | unchecked | class] Under UV, with the classical log-general-type and Torelli results specified below. *Frozen statement register* *(pinned Tier-1 external import)*.

**New period-map construction.** For smooth forms of degree $q\ge3$ in $n\ge2$ variables, choose $r>n$, $r\ge5$, $r\equiv-1\bmod q$, with $r\ge2q-1$. Use the Fermat suspension
$$
Y_F:\ F(X)+U_1^q+\cdots+U_{r-n}^q=0.
$$
The primitive residue piece with $(j+1)q-r=1$ is the degree-one Jacobian-ring piece, tensored by the determinant character. It detects the whole stabilizer acting on $X$, since the auxiliary variables are fixed. The infinitesimal period map is injective on the original moduli tangent space: multiplication of $(R_F)_q$ by $U_1$ is injective in the suspended Jacobian ring.

A full level-three frame thus removes stabilizers, using torsion-freeness of the principal congruence kernel. Passing from the form stack to its projectivization quotients the frames by the freely acting central $\mu_q$. This retains the local scalar in [GoodReduction, lines 31–34](../../statements_only/statements_only/ShafarevichVarieties.lean#L31). The resulting finite étale atlas over the stack spreads away from a fixed finite set. On the forms stack the level cover is representable by an algebraic space, since a finite stabilizer acting trivially modulo three acts trivially integrally and hence trivially on this residue piece. In forming the projective quotient one retains a finite set of frames modulo the scalar stabilizer and works with the original framed family on charts. In particular any remaining projective stabilizer fixing a frame orbit would fix a frame after a scalar correction and is trivial. Quasi-projectivity follows from the finite map to the geometric invariant theory quotient of the smooth stable locus.

Every subvariety of the atlas carries a generically immersive variation on its smooth locus. Apply the classical Brunebarbe–Cadorel log-general-type theorem on a resolution proper over the subvariety, with boundary only above infinity. Apply relative truncated Vojta with $b=u=1$, equal base and point fields, $\eta=1/2$, and big line $K_X+D$. Use Kodaira's lemma on an open, then descend the dimension on the remaining proper closed subset. Properness of the resolution over the interior prevents artificial contact charges.

Trivialize the tautological projective bundle after a bounded extension if needed. More explicitly, on a finite affine stratification a degree-$n$ central simple algebra is presented by multiplication constants of height linear in the moduli height. Its splitting matrices and projective frame solve fixed-format polynomial equations. The coordinate-selection argument above bounds their heights and relative degree. This last auxiliary extension is only for the small geometric presentation, after the integral lift has been used. The integral level lift has bounded relative degree and is unramified away from the supplied and fixed bad sets. The local different bound therefore gives, in each **fixed** format, a geometric presentation of coefficient height
$$
C_{n,q}(d+\Delta+\Sigma).
$$
The ground descent argument in [43a303a, lines 261–275](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L261) now applies. Thus the [Szpiro and Count clauses, lines 49–57](../../statements_only/statements_only/ShafarevichVarieties.lean#L49) follow for every fixed format, and jointly over any finite list of formats.

For curves, use full Jacobian level three and Torelli instead. On each subvariety the period map is generically immersive by characteristic-zero separability and quasi-finiteness. The universal $4K$ bundle has finite affine trivializations. Changes of level act on it by fixed algebraic matrices. Over $L=F(J[3])$, trace the basis multiplied by a small integral rational basis of $L$ to obtain a ground basis. The height costs are linear in the moduli height and $\log|D_L|+[L:\mathbb Q]\log(2[L:\mathbb Q])$. The projection-minor argument of §5.2 gives
$$
\sum h(c_i)\le C_g\bigl(d\log(2d)+\Delta+\Sigma\bigr),\qquad
\deg G\le 8g-8.
$$
In particular, **at each fixed genus the exact printed EffectiveShafarevich bound holds for all sufficiently large field degrees**, with an unspecified genus-dependent starting degree.

### 1.6 S6 · Decoding sums of products on progressions

#### 6.1 Exact target and parameters

Write $t=n+1,\ m=2t,\ a=|A|,\ b=|B|,\ c=|C|$. Use

$$
N\ge T_9(10^9t^2+d),\qquad L=\log_2 N.
$$

The two alternatives are strictly $ |A+B|>abN^{-1/t}$ or $ |AC|>acN^{-1/t}$. Zero is allowed in $B$. See [ErdosSzemeredi.lean:29–54](../../statements_only/statements_only/ErdosSzemeredi.lean#L29).

By Plünnecke with base $B$ one has $|mA|\le b(|A+B|/b)^m$, and similarly with $C$ in the multiplicative group. Thus simultaneous failure implies

$$
|mA|\le a^m/N,\qquad |A^{(m)}|\le a^m/N. \tag{1}
$$

Use the auxiliary parameters

$$
K=\lceil L^{15/16}\rceil,\quad
Q=L^{5/8},\quad H=4m^2,\quad
D=2^{16K\log_2 L},\quad
G=\lceil 2^{L^{1/32}}\rceil.
$$

The literal tower gives, with considerable slack,

$$
\begin{split}
&m,d,\log_2L<L^{1/256},\quad (4m)^{32m}<L,\\
&m^2\log_2 D+2m<L/16,\\
&2mK\log_2(2H)<L/8,\\
&2K\log_2(4L^2(G+1))+5<L/(8m).
\end{split}\tag{2}
$$

These follow already by substituting the first line in the remaining three and using $L\ge T_8(10^9t^2+d)$.

**PROVED-FULL [implication | unchecked | universal] · the second conjunct costs no extra theorem.** Assume unrestricted `ThreeSets`. For `ManyTerms` set $t'=h^2t$, $X=|A|$, $N=X^{h-1}$ and let $c_*$ be its printed constant. If $N<T_9(10^9(t')^2+d)$ then $X^h\le N^2<c_*$ by the next tower input. Otherwise set $A'=A\setminus\{0\}$, $a'\ge X/2$. If the displayed ManyTerms inequality fails, both $|hA'|$ and $|(A')^{(h)}|$ are below $X^{h-1/t}/c_*$. Telescope successive ratios from length one to length $h$. In each operation at least one ratio is below
$$
 (2/c_*)^{1/(h-1)} X^{1-1/(t(h-1))}\le a'N^{-1/t'},
$$
since $c_*\ge2^h$ and $(h-1)^2\le h^2$. Use as $B,C$ the two independently chosen preceding sets. Both have size at most $N$ and $0\notin C$, contradicting ThreeSets for $A',B,C$. This reduction respects the different printed thresholds and the permission of zero in ManyTerms.

#### 6.2 New theorem — high-height progression products

**PROVED-FULL [theorem | unchecked | class]** Suppose $r\le L^{6/5}$, and $A$ contains a subset $S$ of size

$$
s\ge aN^{-1/(8m)}
$$

whose elements, up to one common affine transformation with nonzero slope, have presentations

$$
f_e(\lambda)=\prod_{i=0}^{r-1}(\lambda+i)^{e_i},
\qquad e\in\mathcal E\subseteq\mathbb Z_{\ge0}^{r}.
$$

Choose one presentation per element. Suppose the multiplicative Mahler measure of the primitive minimal polynomial of $\lambda$ satisfies

$$
M(\lambda)>2m\max_{e\in\mathcal E}\prod_{i=0}^{r-1}(1+i)^{e_i}. \tag{3}
$$

Then, for **every** permitted $B,C$,

$$
\boxed{|A+B|>abN^{-3/(4t)}.}
$$

In fact the proof gives $|mS|>s^mN^{-3/8}$. There is no fixed bound on the individual exponents in this theorem.

**Progression-prime corollary.** Take $p_i=P_0+i\Delta$ distinct primes with $\Delta>0$, $r\ge2$ and $A$ any subset of their squarefree-product cube. Assume $r\le L^{6/5}$ and $P_0>2m r!$. A largest Hamming layer retains at least $a/(r+1)$ elements. On that layer remove the common power of $\Delta$ and put $\lambda=P_0/\Delta$. Its reduced height is at least $P_0$ since $\gcd(P_0,\Delta)=1$, and (3) holds.

This covers the entire $N=2^r,\ P\ge\exp((\log N)^2)$ obstruction of [Carbon #8:79–86,122](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L79), with arbitrary $B$. The explicit polynomial collisions survive.

#### Proof

**Step A — lift only the required sums.** A difference of two $m$-sums of the $f_e(X)$ has coefficient $\ell^1$-norm at most the right side of (3). A nonzero such difference vanishing at $\lambda$ would be divisible over $\mathbb Z[X]$ by its primitive minimal polynomial. Multiplicativity of Mahler measure and $M(f)\le\|f\|_1$ contradict (3).

Consequently it suffices to count $m$-sums in $\mathbb Q(X)$. This step requires no lifting of the later $H$-moments.

**Step B — split a family of exponent vectors.** For any current finite family $V$ of size at most $N$, one of the following holds.

* A subfamily of size at least $|V|/D$ varies in at most $2K$ coordinates.
* There are $V_-,V_+$, each of size at least $|V|/D$, and $K$ coordinates $J$ such that
  $$
  \max_{e\in V_-}e_j<\min_{e\in V_+}e_j\quad(j\in J).
  $$

Indeed, if at least half the ordered pairs have Hamming distance below $2K$, fix a centre and pigeonhole their exceptional coordinate sets. Otherwise at least one quarter of the ordered pairs have at least $K$ strict increases. Pigeonhole $J$.

Rank the distinct values in each chosen coordinate, using at most $\lceil L\rceil$ binary digits. Pigeonhole the first differing digit in each coordinate. The resulting comparable pairs form disjoint-prefix rectangles, with disjoint left projections and disjoint right projections. If their total probability is $\eta$, one rectangle has both marginal probabilities at least $\eta/4$, since the rectangles with either marginal smaller contribute at most $\eta/2$. The losses are absorbed by $D$.

Apply the split repeatedly to the upper family, keeping one lower family at each step. Either a low-dimensional family occurs, or we obtain $S_1,\ldots,S_m$ of sizes at least $sD^{-m}$, with $S_\ell$ strictly below every later family on $K$ coordinates $J_\ell$.

**Step C — recover the first summand from its leading coefficients.** At $X=-j$, the leading data of $f_e$ are

$$
\left(e_j,\ \prod_{i\ne j}(i-j)^{e_i}\right). \tag{4}
$$

For $j\in J_\ell$, every later summand has strictly larger order. Thus the sum of $S_\ell$ and any selection of later summands reveals (4) for its $S_\ell$ element.

Here is the key quantitative rank lemma.

> For any $K$ distinct probes $J\subseteq[0,r-1]$, every fibre of (4) has affine dimension at most
> $$
> M_0=\frac{Q(Q^2+4\pi r)}K\le 2L^{15/16}
> $$
> in exponent space.

For primes $\sqrt r<q\le Q$, recording the $q$-valuation of the second component in (4), together with the first component, determines

$$
\sum_{i\equiv j\pmod q} e_i.
$$

Indeed $q^2>r$. The only unrecorded class sums are residue classes missed by $J$.

Let $u_q$ count these missed classes and $F(\theta)=\sum_{j\in J}e^{2\pi ij\theta}$. Orthogonality gives

$$
u_qK^2/q
 \le \sum_{b=1}^{q-1}|F(b/q)|^2.
$$

The distinct reduced fractions have separation at least $Q^{-2}$. Integrating over disjoint intervals of that length and bounding the total variation of $|F|^2$ by $2\|F\|_2\|F'\|_2$ gives

$$
\sum_{q}\sum_{b=1}^{q-1}|F(b/q)|^2
 \le (Q^2+4\pi r)K.
$$

Therefore $\sum_q u_q\le M_0$.

With all residue-class rows present, the matrix has rank $r$. A kernel vector $z$ would make $\sum_i z_iX^i$ vanish at every primitive $q$-th root, whereas $\sum_{\sqrt r<q\le Q}(q-1)>r$. For the numerical range here the elementary central-binomial-coefficient estimate $\pi(Q)\ge Q/(3\log Q)$ suffices. After discarding at most $\sqrt r$ smaller primes, even the sum of the first $\lfloor Q/(4\log Q)\rfloor$ positive integers exceeds $r$. Removing the missing rows lowers rank by at most their number. This proves the lemma.

**Step D — pay for the unrecovered coordinates.** On each fibre choose at most $\lceil M_0\rceil$ coordinate valuations that separate its exponent vectors. Write $Z_H$ for the sum of inverse path costs on a tree. Splitting into valuation shells, start at the highest one at no cost and charge each other child $2H-1$. For the first variation the incoming shell occurs only once at the smallest order, so the integral vanishes. Differentiating the squared $L^{2H}$ norm twice and applying Hölder bounds the increment by $(2H-1)$ times the incoming squared norm, as in D2. Inverse path costs as coefficients, Parseval and Cauchy then give both $|U+R|\ge Z_H(U)|R|^{1-1/H}$ and $|HU|\ge Z_H(U)^H$. In particular the Batch D weighted valuation-tree rule gives

$$
Z_H(U)\ge |U|(2H-1)^{-\lceil M_0\rceil}.
$$

The underlying first-variation argument also applies over the additive group of $\mathbb Q(X)$. See [Batch D:165–180](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L165).

For $R=S_{\ell+1}+\cdots+S_m$, distinct leading-data fibres have disjoint images after adding $R$. Consequently

$$
|S_\ell+R|\ge
\frac{|S_\ell||R|^{1-1/H}}{(2H-1)^{\lceil M_0\rceil}}.
$$

Iterating, using $|R|\le N^{m-\ell}$, yields

$$
|mS|\ge s^mD^{-m^2}
 (2H-1)^{-m\lceil M_0\rceil}N^{-m(m-1)/(2H)}
 >s^mN^{-3/8}.
$$

If Step B terminated in the low-dimensional case, applying the valuation-tree bound directly to that subfamily gives the stronger estimate with loss $D^{m^2}(2m-1)^{2mK}$.

Finally $s^m\ge a^mN^{-1/8}$, so $|mA|>a^mN^{-1/2}$. Base-reversed Plünnecke proves the claimed strict additive inequality. ∎

**[implication | unchecked | class] ManyTerms at its own threshold.** Put $a=|A|$ and $h\ge2$. If $a<T_9(10^9 h^2t^2+d)$ then $a^h\le T_9(10^9 h^4t^2+d+1)$ since the next tower input raises $T_8$ by a factor exceeding $h$. A nonempty sumset suffices. Otherwise run the preceding progression-product hypothesis with $N=a$, $t'=ht$, $m'=2ht$, retaining the subset allowance and Mahler inequality at those parameters. Even with zero in $A$, the additive proof gives $|m'A|>a^{m'-1/2}$. Since $|hA|^{2t}\ge |m'A|$, this yields $|hA|>a^{h-1/(4t)}$. Thus both printed conclusions hold on the respective families. The hypothesis on $S$ is required only in the large range.

#### 6.3 New unrestricted obstruction — concentration at many places or extreme precision at one place

**PROVED-FULL [implication | unchecked | universal]** Suppose both printed alternatives fail. Then all but fewer than

$$
aN^{-1/(16m)}
$$

elements of $A$ admit a partition into disjoint cells $U$, each satisfying

$$
|U|>\tfrac12 N^{3/(4m)},\qquad
Z_H(U)<2|U|N^{-1/(2m)}. \tag{5}
$$

Here $Z_H$ may be taken as the supremum of the Batch D tree scores, allowing adaptive translations and favourable subsets.

Each cell satisfies at least one of the following three conditions for all $x,y\in U$.

1. At **$K$ distinct finite places**, $v_{\mathfrak p}(x/y-1)\ge1$.
2. At **one finite place**, $v_{\mathfrak p}(x/y-1)\ge G$.
3. At **one embedding**, $|\sigma(x/y)-1|\le12m\,2^{-G}$.

Moreover, there is a nonempty $R\subseteq jA$, $1\le j<m$, possibly different for each cell, satisfying

$$
|U+R|<2|U||R|N^{-3/(4m)}. \tag{6}
$$

This is an actual mixed-sum deficit within each cell. In particular every singleton-leaf valuation tree there obeys

$$
\frac1{|U|}\sum_{x\in U}(2H-1)^{-d_x}
 <2N^{-1/(2m)}.
$$

Jensen forces mean charged depth greater than

$$
\frac{L/(2m)-1}{\log_2(2H-1)}.
$$

#### Proof

**A. Diffuse residual valuations force product entropy.**

For $X$ uniform on a large $S\subseteq A$, record the archimedean integer coordinates $\lfloor\log_2|\sigma(X)|\rfloor$ and all finite valuations. Each joint fibre has size at most $5^d$, by the unit-ratio packing argument of [Batch D:184–188](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L184).

Start a list $W$ with the archimedean coordinates. Add any finite coordinate with conditional entropy exceeding $\rho=(4m)^{-32m}$ bits given the list. At most $L/\rho\le L^2$ finite coordinates enter.

For the remaining vector $V$, independent copies satisfy

$$
\mathcal H(V_1+\cdots+V_m)
 \ge(1-1/(8m))m\mathcal H(V\mid W). \tag{7}
$$

To see this, expose remaining coordinates in order, conditioning on all individual histories. The expected conditional nonmodal probability of each next coordinate is at most $\rho$, since entropy dominates one minus the maximal mass and conditioning reduces average entropy. Write $\delta=\sqrt\rho$.

If all conditional nonmodal probabilities $p_i\le\delta$, translate the modes to zero. The event of exactly one nonzero term retains at least $1-m\delta$ of the value entropy. The binary occurrence entropy loses at most the fraction

$$
m\delta+\frac{\log_2(em)}{\log_2(1/\delta)}
$$

by comparing the entropy of the sum's nonzero indicator with $\sum_i h_2(p_i)$. Indeed its nonzero probability lies between $(1-\sum p_i)\sum p_i$ and $\sum p_i$.

If some $p_i>\delta$, convolution retains at least the largest individual entropy. The expected discarded entropy is bounded by $(m-1)\rho/\delta$ times the total, using independence of the histories of different copies and Markov's inequality. More explicitly, charge the entropy of input $i$ only on the event that some different input has a bad history. When exactly one is bad, retaining its entropy suffices. The combined loss is below $1/(8m)$. Chain rule gives (7).

**B. Product failure produces a large ordered split.**

For every $S\subseteq A$ with $s\ge aN^{-1/(8m)}$, (1) implies

$$
|S^{(m)}|\le s^mN^{-7/8}.
$$

Since the product determines the sum of its finite valuation vectors, (7) and packing imply

$$
\mathcal H(W)\ge 3L/(4m)-d\log_2 5.
$$

At each listed coordinate, compare the lower and upper $L^{-4}$-quantiles. If the gap is at least $G$, there are two large pieces separated by that gap. Reverse the order for an archimedean coordinate, so the first piece dominates in absolute value.

Otherwise, outside probability $O(L^{-2})$, every listed coordinate lies in an interval of length $G+1$. The archimedean entropy is at most $d\log_2(G+1)+O(1)$. Thus the listed finite vector has entropy at least $L/(2m)$.

A Hamming ball of radius $2K$ in this truncated box has logarithmic cardinality at most $2K\log_2(4L^2(G+1))$. By (2) and the entropy bound, two independent vectors differ in at least $2K$ places with probability at least $1/(4m)$. Indeed condition on the truncated box and on an independent centre, charge one bit for membership in that ball, its log size inside and $L$ outside. The discarded tails have probability $O(L^{-2})$ and entropy contribution $O(1)$. The directed dyadic-rectangle argument of §6.2 now gives two pieces of relative size at least $D^{-1}$ strictly ordered on $K$ finite coordinates.

**C. Iterate and recover compressed cells.**

Start with any $A'\subseteq A$ of size $a'\ge aN^{-1/(16m)}$. Repeat these splits $m-1$ times on the second piece. All intermediate sets remain large enough by (2). Write $S_\ell$ for the retained pieces, and $R_\ell=\sum_{i>\ell} S_i$.

At finite places partition $S_\ell$ by residues modulo the threshold valuations of the later piece. The resulting $U+R_\ell$ are disjoint across cells, with the claimed ratio congruences.

At an archimedean split let $M$ bound the modulus of the later piece. Partition the dominant piece into squares of side $4mM$, using four parity colours. Within each colour the images after adding $R_\ell$ are disjoint, and the ratio bound follows from the square diameter.

If at every split the sum of the cell-image sizes were at least $|S_\ell||R_\ell| N^{-3/(4m)}$, iteration would give

$$
|mA|\ge (a')^mD^{-m^2}4^{-m}
 N^{-3(m-1)/(4m)}>a^m/N,
$$

contradicting (1).

At a failing split, more than half the mass belongs to cells satisfying (6). Each such cell has the stated size, since $|U+R|\ge |R|$. The weighted tree inequality $|U+R|\ge Z_H(U)|R|^{1-1/H}$, together with $|R|\le N^m$, gives (5).

Remove a qualifying cell and repeat on the remainder until its size is below $aN^{-1/(16m)}$. ∎

#### 6.4 Interaction with the existing sufficient tests

The preceding obstruction applies alongside these exclusions on **every** subset of $A$ of size at least $aN^{-1/(8m)}$.

* Carbon's height test with projective height at most $(\log\log N)\log N/(20dt\log(4t))$ would give product loss exponent at most $9/(10t)+1/(16t)<1/t$. See [Carbon #8:60–71](carbon_w20_ultrab_seat8_kausz_bmy_es_bc_and_hodge_deductions.md#L60).
* The Batch C cover by at most $N^{1/(4t)}$ scaled shifts of intervals of length at most $N^2$ would give at most $7/(8t)+1/(16t)<1/t$. See [Batch C:210–218](astra63_w20_intake5_batch_c_p1_analysis_and_sums.md#L210).
* For either Batch D sunflower presentation write each element as a sum or product on a fixed $k$-subset of indexed atoms. Prohibit $r\ge3$ nonempty multisets of indices with disjoint supports, equal values, equal length $\le mk$ and multiplicities $\le m$. Then $R_m=m^{mk}(mk)!(r-1)^{mk}$ controls each ordered fibre by encoding multiplicities as successive slots and cancelling the common sunflower core. The mixed energy estimate of D2 with $R_m<N^{7/8}$ would suffice after paying the subset loss. See [Batch D:130–151](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L130). One may use the elementary factorial sunflower bound there, or the sharper [trusted_external_import | openai/math@0a7d702b | Sunflower fixed-base theorem] with its own hypotheses.

The progression-product theorem and the necessary condition use only the classical Fourier, valuation, entropy and Plünnecke estimates above.

### 1.7 Exact finite verification and limits

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [standard-library checker](../checks/astra63_w20_6subagent_closure_pusher_s1_s6_check.py) ran remotely on Python 3.12.3. Its first command used `--state stages --through 3`, its second used `--state stages`. The second read the three completed records, then computed S4–S6. The state directory is keyed by the literal program SHA-256. JSON receipts bind the stage, code digest, mathematical outputs, baseline count and rejected labels. They provide resumability in a trusted working directory, without authentication against malicious replacement. Run `--metadata-only --sources . --seals` followed by this report and the inbox path separately at repository root. In each Markdown file replace **both** 64-hex values for report and inbox by 64 ASCII zeros simultaneously before hashing. Use the literal checker digest in both records.

| Stage | Positive checks | Mutations rejected / attempted | Exact test and an example of the rejected change |
|---|---:|---:|---|
| S1 | 4,558 | 31 / 31 | 24 conjugate pairs in order 375, six separating functionals, 125 mod-5 ranks, signed Fejér cells, 4,119 quadratic and cubic spectra through dimension 17. Changing a determinant or shifting the negative coefficient fails. |
| S2 | 146 | 37 / 37 | 14 transitive groups, embedded character kernels, tame inertia in 24 permutations, the two and twelve vertices giving $1/2,4/5$, three Pfaffian examples. Raising the minimum index or negating a constant coefficient fails. |
| S3 | 33 | 21 / 21 | Level 12 and projection modulo 4 yield four fibres of 432. The shear sign, saturation, repeated-position margin and receiver counts 7 and 15 are tested. The exponent-nine alias is separated on a larger cyclic group. |
| S4 | 171 | 37 / 37 | Sample ranks $3,15,55,153$, the rational relation $(6,0,-5,0,1)$, six cyclotomic costs and slope budgets through 14. Removing the base cost or using equality in the strict Morse inequality fails. |
| S5 | 58 | 40 / 40 | Two Frobenius filters, genus 2–9 section counts, five binary levels, four plane cubics through a six-point frame, six different marks at 59 and 17 points over $\mathbb F_{13}$. Duplicating a mark or changing the small-prime trace fails. |
| S6 | 22,196 | 49 / 49 | Two prime progression identities, $141^2=19,881$ ternary ordered pairs, 946,176 distinct mixed sums, 20,664 five-probe sets, rank 11, prefix rectangles. Removing an exponent column or the strict order fails. |
| **Distinct stage totals** | **27,162** | **215 / 215** | Every mutant changes a mathematical datum. The predicate must first accept the original, and an exception aborts the run. |

The first three stages gave 4,737 positives, 89 kills, receipt `31a059f6fd9324cd91176f80ef8d739ec0db957f52ec413a9586e27ec3b20261`. Full receipt `931b6dcd584af210b004b207172a4d8a30e62caa7374e3deec512bc9641ea34f`. Earlier versions are separate attempts. The first exposed a survivor in S3. Corrected and progressively enlarged versions rejected 128, 153 and 164 mutations before the final expansion of the mathematical inputs in all six stages. Only the last version contributes to the totals. Small development calculations on groups, vertices and example residues preceded this run. All staged mutation suites ran on the designated remote machine.

In particular, on $p_i=2236133941+223092870i$, $0\le i<16$, the two equal pairs of index sets are
$$
 (\{0,5\},\{4,11\})\sim(\{1,2\},\{3,14\}),\qquad
 (\{0,4,5\},\{8,9,13\})\sim(\{1,2,6\},\{7,11,12\}).
$$
For example $p_0p_5+p_4p_{11}=p_1p_2+p_3p_{14}=22167799636599219962$. Each identity is a sum of two products on each side. In contrast let $X$ consist of the products of five of the last eleven primes and $Y$ of every squarefree product containing the first five. Every ordered element of $X\times Y$ has a different sum. Reducing at $p_j$ for $0\le j<5$ recovers $\prod_{i\in I}(i-j)$ after dividing by $\Delta^5$, since even twice the largest value is $720720<p_0$. Its valuations at $5,7,11,13$ give the rows of the rank-11 matrix. Subtract the recovered $X$-element. This example is below the tower threshold and does not meet the full-layer $2m\,16!$ condition. The checker tests it directly.

The finite tests do not prove analytic descent, the real orbit parametrizations, Chebotarev estimates, the Shimura correspondence, bigness and specialization, Galois descent, the general rank or entropy bounds, or any universal Lean statement.

### 1.8 Whole-file scorecard

**[implication | unchecked | class].** The entries below separate the strongest supported partial results. Every row still has an open universal obligation. “Unconditional” in a cell refers to the mathematics on the stated class. No cell is a new kernel-verified whole-file result. Named additional premises are kept separate from the frozen imports.

| Row and file | Unconditional paper result | Trusted-import-conditional paper result | Missing for the literal conjunction |
|---|---|---|---|
| 04 [ArtinHolomorphy](../../statements_only/statements_only/ArtinHolomorphy.lean) | Monomial and solvable projective degree-two inductions, §1.1 | E with cyclic descent and the stated transfers, solvable order below 216 and Heisenberg by $C_3$ | Other primitive factors, including the two individual icosahedral triplets |
| 10 [DedekindConjecture](../../statements_only/statements_only/DedekindConjecture.lean) | All solvable quotients, composita with one primitive input in solvable closure, linearly disjoint solvable pairs, every order-24 tetrahedral pair | E and the preceding analytic classes, exact signed test | All remaining solvable pairs and nonsolvable order signs |
| 09 [ClassGroupsAndFields](../../statements_only/statements_only/ClassGroupsAndFields.lean) | §1.2 table, including quartic and quintic cumulative bounds, torsion through $g=1$ | E or F for quadratic odd endpoints and cubic multiplicity, E for relative quintic support | Refined support for every $d,g$ |
| 40 [ZilberPinkConjecture](../../statements_only/statements_only/ZilberPinkConjecture.lean) | Mixed translations through quotient dimension two, §1.3 | Z plus pure correspondence for qualitative pure, Z for higher translation ranks, pure row 22 implication given the specified models | General effective pure models and mixed comparison with priced weights |
| 41 [ZilberPinkHeights](../../statements_only/statements_only/ZilberPinkHeights.lean) | Translation model and Lie equations for all ranks, integer optima through quotient dimension two | Retain the E3 split modular calculation with its CM estimates. H and Z provide only their stated interfaces | General pure existence, arbitrary-model transfer and general mixed integer data |
| 06 [BombieriLangConjecture](../../statements_only/statements_only/BombieriLangConjecture.lean) | Geometric slope and specialization guards, §1.4 | V for qualitative proper and generated log clauses. EV and UV for heights off unpriced cuts | Row-17 exceptional size, compact hyperbolicity input |
| 07 [BombieriLangHeights](../../statements_only/statements_only/BombieriLangHeights.lean) | Log forms divisorial, both Special implications from General | EV and UV for supplied-form slopes, algorithm additionally needs compact premise | Price the exceptions, both General clauses, compact and log analytic premises |
| 08 [BombieriLangHypersurface](../../statements_only/statements_only/BombieriLangHypersurface.lean) | Sized data and both precise one-cut implications | UV and geometric uniformity inputs reduce each fixed $g$ to finitely many exceptional boxes for the simultaneous cuts | Locations and verification of boxes, raw GeneralOver |
| 36 [UniformBombieriLang](../../statements_only/statements_only/UniformBombieriLang.lean) | Exact number-field samples and Lang implies Count | V and the stated fibre-power inputs yield an unspecified uniform bound | The actual row-23 allowance |
| 17 [EffectiveShafarevich](../../statements_only/statements_only/EffectiveShafarevich.lean) | Every twist of $X_0(23)$ and prime-level Fricke twists, §1.5 | A0 for rational normalized branch loci, UV for large field degrees at each fixed genus | All other genera and field degrees at row 28 |
| 29 [ShafarevichVarieties](../../statements_only/statements_only/ShafarevichVarieties.lean) | Modular curve list and relation cases | A for plane cubics, cubic surfaces and curves with rational geometric quotient, UV for fixed hypersurface formats | One computable exponent across formats, general varieties including minimal surfaces |
| 28 [SerreUniformityQuestion](../../statements_only/statements_only/SerreUniformityQuestion.lean) | All four image clauses in the congruence family and its geometric isogeny classes | No additional universal clause | The three residual ranges in §1.5 |
| 35 [TorsionConjecture](../../statements_only/statements_only/TorsionConjecture.lean) | Field clause, real finite-index estimates and products in §5.4 | F or E for arbitrary products of CM elliptic curves up to geometric isogeny | All remaining CM-fixed counts |
| 19 [ErdosSzemeredi](../../statements_only/statements_only/ErdosSzemeredi.lean) | Both printed tests for the high-height class, necessary cell structure for general failure, §1.6 | Optional sunflower improvement only | Unrestricted ThreeSets, which already implies ManyTerms |

**New closures, unconditional self-contained 0/14, trusted-import-conditional 0/14. Gate C delta 0/6.**

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 What still has to be proved

* **S1 [conjecture | unchecked | universal].** A proof for arbitrary solvable composita must give the sign on pairs covering their meet. The first missing step in extending the positive-density argument is a nonnegative discrepancy controlling traces at **every** power for a nonquadratic descent beyond the cubic case. For nonsolvable groups the $A_5$ quintic sign $z$ and the individual signs $x,y$ already remain. In §1.1 audit the boundary logarithm, twisting and group classification before relying on the analytic extension.
* **S2 [implication | unchecked | class].** At $g=3$ already the odd quadratic 3-torsion argument gives $1/3$ where $1/4$ is needed. The averaged $D_5$ calculation loses logarithms at $g=7$. At $g=3$ the $A_4$ cumulative result needs exponent $3/4$. Primitive $S_4$ multiplicity at $g=1$ needs a coupled resolvent bound, since the two displayed $1/3$ powers do not add to $1/2$. For the new explicit counting estimates audit the integral orbit map, Jacobian support restrictions, real place regulator bins and passage from a field to its conjugates. A moment estimate with a free constant alone cannot pay a printed uniform constant.
* **S3 [implication | unchecked | universal].** The pure effective reduction consumes the power models, graph descent and logarithmic extension. It does not construct those models. The [Hodge premises](astra63_w20_hodge_h1_and_3exports_audit.md#L56-L67) require the stated variation, packets and scales. Neither H nor Z gives the marked integer generators from an unspecified degree bound. The next two subsections separate geometry from numerical control.
* **S4 [implication | unchecked | universal].** Price the exceptional equations of §4.3 at row 17 or 19. For both General clauses, bigness without supplied forms still needs a priced order or an alternative bound. The hyperbolicity implications need their own marked general-type theorem and an explicit effective encoding for the search. The compact preprint premise of §4.5 is additional. For §4.4 audit the generic quotient with all conjugates, additivity and the version of the fibre-power theorem used. Even granting these, the degree need not fit $B$. For §4.6 a nonnumerical onset does not decide one of the residual boxes.
* **S5 [implication | unchecked | class].** In §5.7 one constant for a **fixed** format gives no computable function majorizing a sequence of such constants. Audit the suspended variation and extension over the good stack, the small splitting fields and the descent of a marked basis. A comparison for every genus, all minimal surfaces and the remaining higher-dimensional families is required. In row 35 the commutator argument needs uniform orbit growth beyond the stated factors. For row 28 it would suffice to eliminate the dual Cartan and Borel exceptions in the three precise ranges, also accounting for small exceptional projective images by local inertia.
* **S6 [conjecture | unchecked | universal].** Each compressed cell inherits a particular mixed deficit. Its own product size may be too large relative to its cardinality for a recursive use of (1). The missing lemma is to rule out a cover satisfying (5)–(6) under the **global** product deficit, or recover a low-cost tree on a sufficiently large union. The rank estimate works with many translated linear factors at high specialization height. It gives no unconditional replacement for that hypothesis.

### 2.2 General mixed form comparison via a finite torsion grid

**[implication | unchecked | class]**

The remaining geometric input to isolate is the following precise comparison.

On a sufficiently small split arithmetic cover, realize the unreduced mixed quotient as a split torus torsor $P\to A$ over a Kuga abelian scheme $A\to B$. The full character lattices must give algebraic rigidified symmetric line bundles $M_\chi$, and rational Betti torsion lifts must trivialize their evaluations algebraically after finite level change. The determinant frame line must be the pullback of the positive automorphic line $\mathcal L$ on $B$.

The Lie calculation supports this construction. The grade-zero trace form gives a Cartan-stable reductive algebra, the polarization functional can be chosen rational by openness, and its alternating form on $V$ is nondegenerate. Removing rational compact factors and taking the algebraic group generated by the Hodge tori and the unipotent radical is the natural Pink datum. The rational-domain reduction in §1.3 applies equally to each subdatum. The required imported conditions are at *Z, lines 717–771* *(pinned Tier-1 external import)*, including the centre-action requirements. The latter and the algebraic torsor identification need an explicit comparison theorem.

**New analytic ingredient.** For a symmetric ample line bundle of fixed polarization type in dimension $g$, there exist $L,C$ depending only on that type and $g$, such that

$$
\sup_{x\in A(\mathbb C)}\|f(x)\|
\le C\max_{a\in A[L]}\|f(a)\|.
$$

Here the metric has translation-invariant curvature.

Pass by a bounded-degree polarization isogeny to a principally polarized variety and pull back by twice the dual isogeny to eliminate the symmetric two-torsion ambiguity. The resulting line is $\Theta^m$ with fixed $m$. Choose Siegel-reduced $\tau$ with $Y=\Im\tau\ge c_g I$. In the standard theta basis,

$$
f(z)=\sum_{n\in\mathbb Z^g}c_{\bar n}
e^{\pi i n^t\tau n/m+2\pi i n^tz}.
$$

At $z=x+\tau y$ each term has normalized magnitude

$$
|c_{\bar n}|e^{-\pi(n+my)^tY(n+my)/m}.
$$

The Gaussian sum uniformly bounds the supremum by a constant times $\max|c_{\bar n}|$. Choose $L$ divisible by $m$ with

$$
\sum_{u\ne0}e^{-\pi c_g L^2\|u\|^2/m}<1/2.
$$

For a maximizing residue $r$, take $y=-r/m$ and average over the horizontal $L$-torsion grid against its $r$-character. The main term has magnitude $|c_r|$ and the tail is less than half of that. This proves the uniform evaluation statement.

Under the stated geometric comparison, bounded archive forms of positive index become algebraic because their finitely many torsion evaluations are bounded pure automorphic sections. Their evaluation morphism on the direct image bundle is fibrewise injective with a locally free cokernel. Conversely any algebraic section can be multiplied by a sufficiently high base cusp section, avoiding a specified interior point, to make all its finitely many torsion evaluations bounded. The grid estimate then gives the full real-orbit bound in row 40, line 224.

Arbitrary indices reduce to positive indices by multiplication by sufficiently positive auxiliary modes with no simultaneous base point. For an algebraic closed subset of $P/T_u$, use the affine torsor projection, take its ideal in a finite sum of character sheaves, and twist by an ample relative mode and a positive power of $\mathcal L$. All resulting indices have identical restriction on $D.u$. Finite avoidance followed by coset norms descends the cuts to the requested group.

This would give the full mixed Zariski closed-set correspondence, some finite weight for every closed input, and the unpriced mixed model construction. The missing algebraic comparison and the **numerical** costs are separate obligations.

### 2.3 Pure arbitrary-model transfer

Equation (2) and the finite normalized graph encoding yield a bounded field of definition for the isomorphism from any supplied row 41, lines 320–323 model to a chosen marked model. They also show why retaining the original $\theta$ is feasible.

What remains is transporting the integer eliminants and the least-special integral generators inside the *same* $A^{\circ12}(b+s)$ and $T_{n^2+99}(\delta+e+\kappa)$ budgets. Applying an existing bound after inflating $b$ spends extra iterations. The row-22 argument has sufficient slack for this. row 41, lines 320–323 does not automatically have that slack.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | class].** A further functorial representation may supply a different positive discrepancy at the first higher complement where ordinary trace norm decreases. The determinant and the ordinary tensor square together do not suffice in the spectral example below.
* **HALF-PROOF [conjecture | unchecked | class].** Replace the prime residue matrix of §6.2 with the entropy of exponent vectors conditioned on simultaneous leading residues. The entropy calculation of §6.3 controls how many coordinates are needed before conditioning. The unresolved issue is the entropy left on the fibres.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED [counterexample | unchecked | class].** Solvable quotients, positivity on proper subgroups and the two-dimensional inductions do not imply the compositum inequalities for formal order functions. Section 1.1 gives an odd-order family. Two further boundaries explain the reach of the analytic argument.

#### Order 108 and the maximal-pair test

Take $P=\mathbb F_3^2\times\mathbb F_3$ with multiplication
$$
(v,z)(w,u)=(v+w,z+u+2\det(v,w)).
$$
Let $t(x,y)=(-y,x)$ generate $C_4$ and let $G=P\rtimes\langle t\rangle$.

Fix a faithful central character and index the cubic extensions $V_i$ by the missing $C_4$-weight $i$. This indexing exists because all three nonidentity rotations have trace modulus one, so the restriction has three distinct weights.

The virtual character
$$
\Theta=-V_0+V_1+V_2
$$
is genuine on every proper subgroup. For subgroups projecting into $C_2$, $V_0,V_2$ coincide. Full-projection proper subgroups lie in conjugates of $Z(P)\times C_4$, where the weight multiplicities are $(2,0,0,1)$.

It passes all Hecke and two-dimensional tests. Every maximal subgroup contains $Z(P)$ by the Frattini argument inside $P$ or by projection to its irreducible plane, so the maximal-pair tests pass too. Nevertheless
$$
H=\langle t\rangle,\qquad
J=\langle(1,0,0),t^2\rangle
$$
have orders $4,6$, intersection $C_2$, and generate $G$. Their fixed multiplicities on $V_0,\ldots,V_3$ are

| Subgroup | Fixed multiplicities | $u$ |
|---|---|---:|
| $H$ | $0,1,1,1$ | 2 |
| $J$ | $0,1,0,1$ | 1 |
| $H\cap J$ | $1,2,1,2$ | 2 |
| $G$ | $0,0,0,0$ | 0 |

The compositum order is $-1$. The field degrees over the intersection are $27,18,54$, and the target degree is $10$. To verify the $J$ row, the translation-fixed space is one-dimensional. The involution acts there by $-1$ in $V_0$, since averaging its trace over the translation subgroup gives $-1$ (every such product is conjugate to the involution). Twisting multiplies this sign by $(-1)^i$.

This refutes the subgroup-only deduction. The analytic argument in the descent lemma of §1.1 supplies genuinely additional information.

#### Larger obstruction at order 8704

Take an extraspecial group $P$ of order $2^{1+8}$ with the irreducible $C_{17}$ action on $\mathbb F_{256}$ preserving $Q(x)=\operatorname{Tr}_{16/2}(x^{17})$. An explicit construction uses a bilinear form $c$ with diagonal $Q$, averaged over the odd-order complement, and multiplication $(x,a)(y,b)=(x+y,a+b+c(x,y))$.

In $G=P:C_{17}$, index its 17 faithful degree-16 extensions by the missing complement weight. Then

$$
\Theta=-15V_0+\sum_{i=1}^{16}V_i
$$

restricts genuinely to every proper subgroup, by the same argument as above. For distinct complements the formal join–meet order is $16-16-16=-16$.

Furthermore the normalized true complement spectrum consists of all nontrivial seventeenth roots, with trace $-1$. The alternative determinant-one spectrum comprising six pairs $\zeta^{\pm4}$ and two pairs $\zeta^{\pm5}$ has the same seventeenth powers and trace

$$
12\cos(8\pi/17)+4\cos(10\pi/17)
=16\sin^3(\pi/34)<1.
$$

Thus squared-trace positivity in the descent lemma of §1.1 fails for this descent. Both examples concern allowable formal orders or local spectra. Neither constructs a number field with an Artin pole.

**REFUTED [counterexample | unchecked | instance].** The direct sum of two allowed mixed translation data need not be a datum. For $[H_i,T_i]=2T_i$ take $w=H_1+H_2$. The grade-zero $x=H_1-H_2$ satisfies $B(x,w)=0$, while $[x,T_1]=2T_1$. This violates `cen` in [40:178](../../statements_only/statements_only/ZilberPinkConjecture.lean#L178) and [41:139](../../statements_only/statements_only/ZilberPinkHeights.lean#L139). A single common grading works in §1.3.

**REFUTED [counterexample | unchecked | finite_test].** Testing kernels on $\mu_{12}$ alone accepts both powers 3 and 9. A primitive ninth root distinguishes them in $\mu_{36}$. The first verifier caught this survivor. It now retains the alias as a positive control and uses $\mu_{\operatorname{lcm}(12,j)}$ for each altered exponent $j$. Separately the pivot rows $(-3,2,0),(-5,0,2)$ span only index two in the integer annihilator of $(2,3,5)$. The missing vector $(-4,1,1)$ is their half-sum. These failures concern the proposed finite test and lattice shortcut only.

**BARRIER [counterexample | unchecked | finite_test].** The two AP identities in §1.7 persist even when the summands are pairwise coprime. They rule out a Sidon inference from support. They coexist with the large injective mixed sum and do not disprove expansion. The $+b_0$ specialization guard in §1.4 remains necessary.

## 5. DO-NOT-REDO & KILL CRITERIA

1. If a solvable proof checks just maximal subgroups of the join, test the order-108 pair. If it uses inductions from lines and doublets, pair with $(-3,2,2)$ at order 375. If the sign is negative, seek additional analytic information. If a proposed general descent uses squared traces alone, test the order-17 complement.
2. If the constant is implicit, or the proof counts isomorphism classes and omits embeddings, stop the printed counting inference until both costs are paid. If a ramified degree-one prime can descend to a proper field, exclude it or pay the local multiplicity.
3. If the proposed mixed power fails `cen`, use a common grading or supply a new datum. If a normal lattice is generated by pivot rows only, saturate it before identifying a fibre. If a coordinate change spends extra Ackermann iterations, reprice it in the original model.
4. If a specialization compares $\deg(c_0)$ only with $aM$, include the base degree and the distinct-section test. If an EV cut is merely computable, do not infer a bound on its output size. A fixed-format constant requires an effective majorant before varying the format.
5. If a CM-fixed argument uses real conjugation on the coefficient field, check the real base first. If the shear orientation varies locally, use the joint index product in §5.5. A fixed modular level with finitely many points cannot settle varying-level surjectivity.
6. If a progression specialization lacks the Mahler inequality, the lift of equal sums needs another argument. If a cell is too small to inherit the global product deficit, do not iterate the normalized deficit inside it.

### Proposed ledger rows, pending review

These are proposed additions for [ACTIVE_ERRATA](ACTIVE_ERRATA.md). No ledger was edited. The source column names this report pending a landing identifier.

| Source | Claim | Verdict | Replacement or guard | Evidence |
|---|---|---|---|---|
| S1 | Maximal-pair tests and proper restrictions imply all solvable composita | REFUTED for formal orders | Test covers of the meet. At order 108 the pair gives $-1$, and at 375 the degree-five block gives $-5$ despite all line and doublet tests. | §§1.1, 4 |
| S1 | Scalar prime-power data and determinant force squared-trace dominance | REFUTED for local spectra | A $C_{17}$ alternative has smaller squared trace. Require a new discrepancy beyond the quadratic and cubic arguments. | §4 |
| S3 | Direct sums preserve mixed data | REFUTED | Two independent gradings fail `cen`. Verify the weight action on the centre. | §§1.3, 4 |
| S3 | One finite torsion grid or a pivot lattice suffices for exact fibres | REFUTED | Powers 3 and 9 agree on the kernel test at level 12. Enlarge the test and saturate the integral annihilator. | §§1.7, 4 |

### EE Feedback

1. The instant context surfaced the support and progression barriers and the solvable-quotient guard early enough to check the exact hypotheses.
2. The stale, budget-degraded results missed several recent cross-lane proofs. Rank recent D2, E3 and E4 sections with the active guards.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Solvable composita with either input primitive, linear quartic and quintic counts, all translation quotients through dimension two, prime-level Fricke twists and large-height progression products. [equivalence | unchecked | universal] Row 36 reduces to number-field samples at the same bound. [implication | unchecked | class] Under E and the stated classical transfers, solvable groups below 216 and Heisenberg by cyclic three. [theorem | unchecked | finite_test] 27162 positive tests and 215 of 215 rejected mutations."
  open_assumptions: "[trusted_external_import] openai/math@0a7d702b E, F, A, A0, V, EV, UV, H and Z as keyed in section 1.0, optional Sunflower only. Frozen Google pins are unchanged and supply no extra inference. Remaining order signs, support, Shimura models, exceptional and uniform sizes, compact and log analytic premises, effective variation in the format, residual images, general fixed torsion and unrestricted expansion are open."
  hunches: "A different functorial discrepancy for higher complements and a conditional entropy bound from joint leading residues."
  refuted: "Subgroup-only formal-order inference at 108 and 375, squared-trace dominance for a local order-17 spectrum, arbitrary mixed direct sums, and the single-grid or unsaturated-pivot test."
  do_not_redo: "Keep covers of the meet, saturation, the base degree, joint shear indices, the Mahler threshold and the global product deficit. Never promote unpriced constants."
  gate_c_delta: "0/6 unchanged. New whole files 0/14 unconditional and 0/14 trusted-import-conditional."
  research_leverage: "HIGH — a primitive input suffices for solvable composita and the high-height progression family admits asymmetric expansion despite collisions."
  audit_needed: "Cyclic descent and primitive classification, field orbit and collision counts, marked model transport, constructibility and geometric uniformity, period and torsion descent, large sieve rank and entropy estimates."
  next_attack: "Find a nonnegative local discrepancy on the extraspecial degree-16 descent or exhibit a new obstruction to it."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_6subagent_closure_pusher_s1_s6.md 8e90f6a111e0085051c13d081d00a78f3eb4428d5dccc1d8168a3e3a79ff3888"
    verifier: "attacks/checks/astra63_w20_6subagent_closure_pusher_s1_s6_check.py a5b502caf41f3133b0c64c0d57f710ea5707039d982f3921be68af0b4f972369"
    inbox: "wiki/inbox/20261213-051500_astra63-w20_6subagent-closure-pusher-s1-s6_a6c5.md a324bc70c675b2cfafb336ef6c026a9cf43a190c1bc5362972d7ab9d6b74d309"
```
