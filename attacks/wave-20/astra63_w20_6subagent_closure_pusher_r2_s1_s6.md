# Wave 20 · Round 2 · Six approaches to twelve archive files

## 1. LOAD-BEARING PROVED

### Scope and scorecard

**No new whole file closes.** At the *two-gate baseline* *(private archive)* from `4abe889`, Gate C allows the specified frozen results and has **1/6 paper anchors and 3/41 paper files** (20, 31, 27), with **0/6** kernel-replayed anchors at dispatch. The [subsequent ledger entry](../../STRENGTH_LEDGER.md#L5-L16) at `17f07df` records **1/6** kernel-replayed anchors (ERH) in Gate C. That replay belongs to a separate landing, with no change to either paper count. Gate D has **0/6 anchors and 0/41 files** without these imports. This round contributes **0/12** additional whole files in each column. The assertions below are paper mathematics. PROVED-FULL labels the precise restricted theorem or arrow stated there. Every new argument is **unchecked** and requires independent review before downstream promotion. No Lean build, kernel proof or change to the source archive is claimed.

All six parallel executions completed with the settings below. Rows refer to the [unaltered statement directory](../../statements_only/statements_only/). The rightmost column records the full-file increment at Gate D and Gate C, respectively.

| Seat | Rows | Executed model | reasoningEffort | Without frozen results | With explicit extra premises | D / C |
|---|---|---|---|---|---|---|
| S1-R2 | 04, 10 | gpt-6.3-astra | max | Fourth-degree local discrepancy, symplectic block inequality | E gives both Dedekind tests for solvable order below 648, and Artin there away from multiples of 320 | 0 / 0 |
| S2-R2 | 09 | gpt-6.3-astra | max | Cubic rank and quartic resolvent tests at $g=3$, quintic sieve | E gives the log-free $D_5$ endpoint $g=7$ and a cubic 3-torsion endpoint | 0 / 0 |
| S3-R2 | 40, 41 | gpt-6.3-astra | max | Torus directions, integer corank three, full centre on polarized graded pieces | E enters the nonisotypic surface proposal in §2. Z alone has no numerical comparison | 0 / 0 |
| S4-R2 | 06, 07, 08, 36 | gpt-6.3-astra | max | Smaller curve samples and explicit low-rank pencil separators | A0 gives pointwise curve heights for bounded rationalizations and both curve boxes at field degree one. The additional P48 premise extends them under (6) to all fields | 0 / 0 |
| S5-R2 | 28, 35 | gpt-6.3-astra | max | Exact rational torsion implication, linear degree bound on products, stable-height criterion | G gives the all-CM estimate. TV and E restrict exceptional primes. Smaller counts from the concurrent proposal pass the rational comparison if established | 0 / 0 |
| S6-R2 | 19 | gpt-6.3-astra | max | Almost all selections from coprime pools and a deterministic specialization test at the printed threshold | SH bounds simultaneous fibres and gives a qualitative logarithmic-ordering result | 0 / 0 |

**Foundational relevance.** The common question is how much global information survives projection to local measurements. The prime-side squared mass in S1 recovers an integer obstruction. The torus direction in S3 and the projective telescopes in S6 recover hidden parameters by elimination. S4 and S5 show precisely where a recovered object can still have too large a field or constant. These are specific arrows and counterexamples to reductions. They supply no implication between the six universal anchors.

#### Sources and assumption key

**EXACT-COMPUTED [theorem | unchecked | finite_test].** Starting pin `e706a4ef6c246db05be358d6f58e0370cbcc4f5f`. The [Round 1 proofs](astra63_w20_6subagent_closure_pusher_s1_s6.md) at `2e36c68` have raw SHA-256 `5f81a6535881dcf5eb1afa2bde37481465e0593a3eb3bfe01f0ac7b08b36e58d`. Further comparisons include `0751d37`, `43a303a`, `161fafd` and `ba5db2d`. The *archive* *(private archive)* has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Its 41 regular members agree byte for byte with their extracted copies, with reconstructed Git tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. All 106 *frozen file digests* *(pinned Tier-1 external import)* match. The check covers source identity only.

The following abbreviations always carry their full [trusted_external_import] attribution from *the frozen register* *(pinned Tier-1 external import)*. Each denotes only the cited interface. Classical inputs, earlier paper lemmas and explicit missing estimates are identified separately.

* **E, G** = [trusted_external_import | openai/math@0a7d702b | 384.01 extended_riemann_hypothesis, generalized_riemann_hypothesis], respectively *Dedekind and Dirichlet* *(pinned Tier-1 external import)*. Use classical boundary nonvanishing with E. Critical-line support alone gives no signed-order inequality.
* **A0, SH** = [trusted_external_import | openai/math@0a7d702b | EffectiveABC.log_radical_bound, OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc], respectively *the rational threshold* *(pinned Tier-1 external import)* and *the varying-field theorem* *(pinned Tier-1 external import)*. Only A0 gives the displayed explicit cutoff here.
* **TV, EV, UV** = [trusted_external_import | openai/math@0a7d702b | TruncatedVojta.height_bound_on_open, EffectiveVojta.Solvers.prescribed_correct, UnboundedVojta], with *TV.open* *(pinned Tier-1 external import)* used in S5. The geometric proposal in §2 also uses [trusted_external_import | openai/math@0a7d702b | 034 smooth good models and Vojta Theorem 13.1] at the [paper locators](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L128-L145).
* **H, Z** = [trusted_external_import | openai/math@0a7d702b | Hodge H.1, Effective-ZP §§2–4] at *family 382* *(pinned Tier-1 external import)* and *the fixed-immersion interface* *(pinned Tier-1 external import)*. Neither is used as a universal price for arbitrary models.
* [trusted_external_import | google-deepmind/formal-papers@6fbdced1 | frozen interfaces] and [trusted_external_import | google-research/symmetric-q-stability-lean@d891d0d7 | frozen interfaces] remain fixed. No new arrow requires an additional consequence of either source.

In each seat, numbered subclaims, equation numbers and references to earlier subclaims are local. $T_0(x)=x$ and $T_{j+1}(x)=2^{T_j(x)}$. Printed-constant comparisons use the archive's usual Ackermann recursion.

### S1-R2 · Holomorphy and compositum orders

#### 1.1 Exact targets and dependencies

The archived [Artin statement, lines 27–51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27) requires existence and independence of the inertia Euler factors followed by an entire function realizing the unordered product. The [Dedekind statement, lines 10–22](../../statements_only/statements_only/DedekindConjecture.lean#L10) requires both the nested quotient and the compositum identity.

In a common Galois closure over the intersection field, write
$$
G=\langle H,J\rangle,\quad D=H\cap J,\quad
B=P_D-P_H-P_J+1,\quad P_X=\mathbf C[G/X].
$$
The two permutation spaces in $P_D$ intersect in the constants. Thus $B$ is genuine without a trivial constituent. Inertia-orbit sums give the correct ramified determinants. The Frobenius congruence identifies the inertia coset, and conjugacy identifies different primes above the same prime. Absolute convergence above 1 gives the required unordered products. See [S1, lines 31–46](astra63_w20_6subagent_closure_pusher_s1_s6.md#L31) and the established [direct implication, lines 1168–1217](../../attacks/lean_direct/DirectArrow_Artin_Dedekind.lean#L1168).

Write **E** for `[trusted_external_import | 0a7d702b | 384.01 ERH.extended_riemann_hypothesis]`, with the exact continuation interface identified at [S1, line 24](astra63_w20_6subagent_closure_pusher_s1_s6.md#L24). E supplies the critical-line assertion for the abelian Hecke factors by abelian zeta factorization. Brauer induction then supplies line support for the signed interior divisors. No assertion about their signs is imported.

#### 1.2 A positive discrepancy for $2^{1+8}:C_{17}$

**PROVED-FULL [theorem | unchecked | class]**

Let $P$ be the extraspecial group in [S1 §4, lines 1771–1790](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1771). Let $V$ be its faithful degree-16 extension to $G=P:C_{17}$, normalized to determinant one.

Over the cyclic degree-17 subfield the representation is cuspidally automorphic by successive cyclic induction. Cyclic descent gives a cuspidal $\Pi$ over the ground field. The determinant normalization selects a unique descent since $16$ is invertible modulo 17. Duality consequently makes $\Pi$ self-dual.

At a good place let $A_v,B_v$ be the Satake and Artin matrices. At split places they agree. At inert places
$$
A_v^{17}\sim B_v^{17}=\epsilon_v I,\qquad
\det A_v=\det B_v=1,\qquad \epsilon_v\in\{1,-1\}.
$$
The true normalized spectrum is the sixteen nontrivial seventeenth roots. Indeed the endomorphism representation on $P$ has the 256 distinct weights of $P/Z$, and a nonidentity complement element fixes just the scalar weight. Hence the absolute trace is one on every nonidentity complement element. Character orthogonality on $C_{17}$ gives the missing-weight assertion, and the determinant fixes that weight.

Define
$$
\boxed{\Delta^{(4)}_{v,k}=
 \big(\operatorname{tr} A_v^{2k}-\operatorname{tr} B_v^{2k}\big)^2.}
$$

This is real and nonnegative. When $17\nmid k$, its value is
$$
(\operatorname{tr}A_v^{2k}+1)^2.
$$
If this vanishes, write the eigenvalue multiplicities of the normalized matrix as $m_i$. The polynomial
$$
1+\sum_{i=0}^{16}m_i X^{\,2ki\bmod17}
$$
vanishes at a primitive seventeenth root, has degree at most 16 and value 17 at 1. It equals $\Phi_{17}(X)$. Thus $A_v^k\sim B_v^k$. Multiples of 17 agree automatically.

The finite spectrum therefore supplies a uniform constant $C$ with
$$
|\operatorname{tr}A_v^k-\operatorname{tr}B_v^k|
 \le C\Delta^{(4)}_{v,k}.
$$

There is a rational comparison as well. Put $C=\sum_j\binom{m_j}{2}$. Orthogonality of the 17 characters, paired under conjugation, gives
$$
\sum_{a=1}^8 (|\mathrm{tr}\,A_v^a|^2-1)
=\tfrac12(17\sum_j m_j^2-16^2-16)=17 C.
$$
The permutation of the roots by any exponent prime to 17 leaves this value unchanged. Zero forces sixteen distinct roots. Without the determinant normalization any missing root would work. The test with six copies on each of $\pm4$ and two on each of $\pm5$ gives $C=32$ and value 544. This identity by itself would require powers up to eight in the prime series. The square using just the second power avoids that cost.

#### 1.3 Exactly one fourth-moment continuation would suffice

**PROVED-FULL [implication | unchecked | class]**

Put $q=Nv$ and omit finitely many complete rational-prime fibres. Define
$$
U(s)=\sum_{v,k\ge1}
\left(
|\operatorname{tr} A_v^{2k}|^2-
|\operatorname{tr} B_v^{2k}|^2
\right)\log q\,q^{-ks}.
$$

The additional hypothesis needed for this proof is the following.

> $U(s)$, initially defined for $\Re s>1$, admits continuation along the real interval $s>1/2$, holomorphic in a neighborhood of each point of that interval, and meromorphic near $1/2$ with at most a simple pole there.

Under E and this hypothesis the degree-16 descent is correct almost everywhere and the Artin function is entire.

**Proof.** Write
$$
V_2(s)=\sum_{v,k\ge1}
(\operatorname{tr}A_v^{2k}-\operatorname{tr}B_v^{2k})
\log q\,q^{-ks}.
$$
The identity
$$
\operatorname{tr}M^2=2\operatorname{tr}\operatorname{Sym}^2M-
(\operatorname{tr}M)^2
$$
expresses $V_2$ through the symmetric-square and self-Rankin logarithmic derivatives.

Here there is an important detail concerning $s=1$. For $\eta$ the order-17 extension character, the product of the seventeen twisted symmetric-square functions of $\Pi$ equals the symmetric-square function over the degree-17 field, by the good Euler factors. The latter is a finite-image Artin function for $P$, holomorphic and nonzero at 1 because the extraspecial representation is symplectic. Its symplectic type follows from the minus quadratic form, or from its Frobenius–Schur indicator.

Takeda, *On a certain metaplectic Eisenstein series and the twisted symmetric square L-function*, Theorem 7.1, gives holomorphy of the incomplete twisted factors except possible simple poles at 0 and 1, with the necessary pole condition $\eta^{16j}\omega_\Pi^2=1$. Only $j=0$ qualifies. The other factors occur in conjugate pairs at 1. A simple pole of the untwisted factor cannot be cancelled by a positive even zero order. Hence the untwisted factor is regular and nonzero at 1. Away from 1 on the real half-line above $1/2$, E and that same product exclude zeros.

Use the corresponding cyclic-product argument and standard Rankin–Selberg pole theorem for the self-Rankin factors. The two simple poles at 1 cancel in their ratio. Therefore $V_2$ has the required regularity above $1/2$, with at most a simple pole at $1/2$.

Since the squared Artin trace is compared only where the even Artin trace is $-1$,
$$
\sum_{v,k}\Delta^{(4)}_{v,k}\log q\,q^{-ks}
=U(s)+2V_2(s).
$$
Landau's theorem now forces convergence above $1/2$. The positive-measure argument of [S1, lines 112–164](astra63_w20_6subagent_closure_pusher_s1_s6.md#L112) gives bounded mass in each unit logarithmic interval after weighting by $q^{-k/2}$.

For completeness, the boundary logarithm of $L^S(\Pi)/L^S(V)$ has coefficients with absolute mass $O(1/j)$ in the $j$-th frequency interval. Its tails converge uniformly in translated local $L^2$ by the rapidly decaying Fourier transform of a smooth interval majorant. On the critical line the two functional equations identify the exponential of twice its phase increment, modulo the omitted local phases, with a constant plus $o(1)$ at large height. Stirling gives this because the gamma degrees agree. Approximation by finite prime sums and independence of logarithms of distinct rational primes factor the long mean into circle means. Modulus one forces every good-prime phase increment to be constant. Its mean is zero, so the one-sided Fourier coefficients vanish. Order-17 Hecke twists separate places and powers prime to 17 by Grunwald's theorem. The other powers already match. This proves the assertion. $\square$

The new analytic issue is specifically the **even-prime-power part of the self-Rankin logarithmic derivative, evaluated at half the original argument**. Meromorphic continuation of the full self-Rankin function does not supply that extraction.

#### 1.4 A surviving theorem without the fourth-moment hypothesis

**PROVED-FULL [implication | unchecked | class]**

Let $\mathcal B$ be the good inert places with
$$
|\operatorname{tr}A_v|<1.
$$
Under E the descent is correct if
$$
\boxed{\sum_{j\ge1}e^{-j}
\#\{v\in\mathcal B:e^j\le Nv<e^{j+1}\}^{\,2}<\infty.}
$$
In particular it suffices that
$$
\#\{v\in\mathcal B:Nv\le X\}
\ll \frac{\sqrt X}{(\log X)^{1/2+\epsilon}}.
$$

**Proof.** Use the original signed discrepancy $\Delta=|\operatorname{tr}A^k|^2-|\operatorname{tr}B^k|^2$. Its vanishing still forces equality. For the normalized eigenvalues the real trace must then be $1$ or $-1$, and $1$ is impossible since $16-1$ is not divisible by 17. The $-1$ case gives the cyclotomic argument above.

Let $P_j,N_j$ be the positive and negative absolute masses in the $j$-th frequency band with weight $\log q\,q^{-k/2}$. Prime powers $k\ge2$ contribute $O(1)$ per band by the prime-ideal Chebyshev bound. Thus the hypothesis gives
$$
\sum_j(N_j/j)^2<\infty.
$$
The negative series converges absolutely above $1/2$. Apply Landau to the positive series using the signed Rankin logarithmic derivative as in S1. A zero of its ratio at the real abscissa has negative logarithmic-derivative residue and cannot cause divergence to $+\infty$. The ratio has no real pole there by E.

Convolve the signed measure against a nonnegative translated fourth power of a sufficiently narrow-frequency sinc kernel. The meromorphic behavior near zero bounds this signed convolution uniformly after Abel regularization. Consequently
$$
P_j\ll1+\sum_l(1+|j-l|)^{-4}N_l .
$$
Weighted Young convolution gives $\sum(P_j/j)^2<\infty$. This is exactly what the local $L^2$ boundary argument needs.

There is also a useful algebraic specialization. If the normalized Satake traces have degree at most two over $\mathbf Q$, their multiplicities are constant on the two eight-element quadratic-residue orbits. The possible traces are
$$
-1,\quad -1\pm\sqrt{17},\quad
(15\pm\sqrt{17})/2,\quad16.
$$
Only the true spectrum has absolute trace at most one. Thus E and the degree-two trace-field hypothesis suffice. The next section shows why replacing two by four breaks this proof.

#### 1.5 Unconditional Dedekind theorem for the problematic symplectic four-dimensional groups

**PROVED-FULL [theorem | unchecked | class]**

This is the main new finite-group advance.

Suppose $N=ZP$, with $Z$ cyclic central of order prime to five, $P$ extraspecial of minus type and order 32, $P\cap Z=Z(P)$, and
$$
G/N=C_5:C_\ell,\qquad \ell=2\text{ or }4,
$$
acting faithfully on $P/Z(P)$, with $C_5$ irreducible. Then **both Dedekind clauses hold throughout this tower without E**.

Fix a faithful central character. The central type of $N$ is the unique degree-four extension of the extraspecial representation with that scalar action. Write $N_5/N=C_5$.

The extension over $N_5$ missing the trivial $C_5$-weight is invariant under $G$. Extend it through the cyclic quotient of order $\ell$. We obtain $\ell$ twists $V_i$ of dimension four and $(5-1)/\ell$ further representations $W_j$ of dimension $4\ell$, induced from the other $N_5$ extensions in their nontrivial twist orbits. This exhausts the block by Clifford theory.

All $N_5$ extensions are automorphic by Kimball Martin, *A Symplectic Case of Artin's Conjecture*, Theorem 1, arXiv:math/0301093. Their projective image is $2^4:C_5$, and the alternating form on the extraspecial representation is preserved up to scalar.

Write $\alpha_i,w_j$ for the orders belonging to $V_i,W_j$ at any interior point. Put $w_*=\sum_jw_j$. Then
$$
w_j\ge0,\qquad \sum_i\alpha_i\ge0,\qquad \alpha_i+w_*\ge0.
$$
The first two assertions follow from induction and restriction at $N_5$. For the third, restrict to the inverse image of a complement $C_\ell$ in $G/N$. This group is nilpotent, the $V_i$ restrict irreducibly and distinctly, and each $W_j$ restricts to their sum. Frobenius reciprocity proves the inequality.

For the multiplicities $m_i,m'_j$ of a compositum character, it therefore suffices to prove
$$
\boxed{\quad m'_j\ \ge\ \sum_i m_i-\ell\min_i m_i
\quad\text{for every }j.\quad} \tag{1}
$$
Indeed subtract $\min m_i$ copies of the nonnegative sum of the $\alpha_i$, then use $\alpha_i\ge-w_*$.

Here is the proof of (1). Write $f_i(X)=\dim V_i^X$, $h_j(X)=\dim W_j^X$.

* If the projection of $X$ avoids the order-five subgroup, then $h_j(X)=\sum_i f_i(X)$, by restriction of the induced degree-$\ell$ complement character.
* If the projection contains $C_5$ and $X\cap Z\ne1$, every fixed dimension in this faithful block is zero.
* Otherwise an $X$ projecting onto a group of order $5r$ has $X\cap N=1$. Its image in $N/Z$ would be an invariant subspace, and a full image would recover the central involution by commutators. Consequently $f_i(X)=0$ and $h_j(X)=\ell/r$. The latter follows by matching the $\ell$ nonzero rotation weights and taking orbits under the order-$r$ part.

Two small fixed-space facts are needed. A lift of order two of a complement reflection has trace zero on $V_i$. Its action on the four-dimensional binary space has a two-dimensional image of $r-1$. That space contains a nonsingular vector since the quadratic form has Witt index one. For a representative $[r,y]$ of such a vector, conjugation by the involution inverts the representative, hence multiplies its matrix by $-1$. This forces trace zero. An order-four lift projecting onto $C_4$ also has trace zero. Its square has trace zero by the preceding argument. Its four eigenvalues therefore contain two real and two imaginary fourth roots. A nonzero trace would have squared modulus at least four, whereas the endomorphism-weight calculation bounds it by the two fixed weights of the projected order-four element.

Now take $D=H\cap J$, with $H,J$ generating $G$.

If both projections avoid five, equality $m'_j=\sum m_i$ proves (1).

If just $H$ projects onto a group of order $5r$, the only nontrivial case is $H\cap Z=1$. Then
$$
m'_j=\sum_i m_i-\ell/r.
$$
It suffices that every $m_i=f_i(D)-f_i(J)$ be positive.

* For $D=1$, $f_i(D)=4$ and every nontrivial $J$ has $f_i(J)\le2$.
* For $D=C_2$, $f_i(D)=2$. A strictly larger $J$ has at most one fixed dimension. If $J\cap N$ has order at least four, average over that subgroup. If it has order two, adjoining $D$ gives a Klein four with all nonidentity traces zero. If it is trivial, the larger group is $C_4$.
* For $D=C_4$, $f_i(D)=1$. A larger $J$ avoiding $Z$ would have a nonzero fixed vector of the order-four action on the image of $J\cap N$. The unique nonzero fixed vector lifts to a matrix anticommuting with the order-four lift, since the trace on its endomorphism space is zero and precisely two weights are fixed. This contradicts injectivity of $J\cap N\to N/Z$.

If both projections contain five, a subgroup avoiding $Z$ projects injectively. The possible intersections then have equal fixed dimensions on all $V_i$, or have no such fixed dimensions. If both subgroups meet $Z$ nontrivially, their own fixed dimensions vanish and the intersection alone satisfies the required inequality. This completes (1).

For nonfaithful central characters, quotient by their central kernel. If the extraspecial commutator is killed, the remaining irreducibles are monomial by the ordinary abelian-normal-subgroup argument, since the complement is supersolvable. The other quotients retain the argument above. A proper join either projects away from five, is a central extension of a supersolvable complement, or contains the same extraspecial subgroup with a smaller complement. These cases are covered by the same proof, Martin's theorem or monomiality.

This proves the class theorem.

#### 1.6 The improved numerical range

**PROVED-FULL [implication | unchecked | class]**

For every solvable Galois group of order $<648$, E implies both literal Dedekind clauses. E also implies Artin holomorphy throughout this range if the order is not divisible by 320.

Here are the classification and reduction details, extending [S1, lines 166–202](astra63_w20_6subagent_closure_pusher_s1_s6.md#L166).

Reduce a primitive irreducible to its faithful image. All abelian normal subgroups are scalar. A minimal normal subgroup $N/Z$ is symplectic of order $p^{2a}$, with $p\mid |Z|$. The action modulo $NC_G(N)$ is faithful and irreducible.

1. **Two-dimensional binary plane.** A single plane has acting quotient $C_3$ or $S_3$. The central type has degree two and the projective multiplicity space has dimension one by primitivity. Apply Langlands–Tunnell.

   A further commuting minimal symplectic section in this size range must be another binary plane. Three planes would force a common order-three action, with an invariant totally isotropic diagonal. Two planes give a tensor of two projective two-dimensional actions, preserving a symmetric form up to scalar. Apply Ramakrishnan, *Modularity of Solvable Artin Representations of GO(4)-Type*, IMRN 2002. The relevant acting group is a subgroup of $S_3\times S_3$. Its central cyclic extensions are supersolvable, excluding a primitive multiplicity space of dimension greater than one.

2. **Ternary plane.** The acting quotient has order less than 24 and lies in $\mathrm{SL}_2(3)$. The irreducible possibilities are $C_4,Q_8$. Start from the central-type cubic representation on $N$, induced from an abelian subgroup of index three. Descend through
   $$
   1<C_2<C_4<Q_8
   $$
   as far as necessary. Every nonidentity action in $Q_8$ fixes no nonzero vector of the ternary plane. Thus every outside element at each step has scalar fourth power and trace of modulus one. The quadratic argument of S1 applies at each step, including the previously omitted order-216 case.

3. **Quinary plane.** The size bound forces $C_3$, giving the order-375 case. The cubic argument of S1 applies.

4. **Four binary coordinates.** For this paragraph the four-dimensional section is minimal and irreducible. The acting group has order at most 20 and no nontrivial normal 2-subgroup. If its order is divisible by five, its Sylow five is normal and the Singer normalizer gives $C_5,D_{10},C_5:C_4$. The first is Martin's theorem. The others are §1.5 above. The required extraspecial group is $P=[N,N_5]$. Indeed modulo $N'$ the action of order five has image of size 16 on the abelian group $N/N'$, with fixed group $Z/N'$. Thus $P$ has order 32 and central intersection $N'$. The quadratic form is minus type since an irreducible $C_5$ cannot permute the nine nonzero singular vectors of the plus form freely.

   Without five, the only remaining irreducible possibility is a group of order 18 with normal $C_3^2$ exchanging the two distinct binary planes. For the elementary exclusion, orders $6,12$ give either a normal 2-subgroup or no irreducible four-dimensional binary module. Order nine has no faithful irreducible four-dimensional binary module, and $\mathrm{GL}_4(2)$ has no element of order nine. The two inequivalent binary planes for $C_3^2$ are orthogonal and nondegenerate. Each carries an anisotropic quadratic form by its order-three symmetry. The corresponding extraspecial group is plus type, and its degree-four representation preserves a symmetric form up to scalar. Ramakrishnan applies.

5. **Larger symplectic sections.** For $2^{2a}$ with $a\ge3$, the acting group has order at most five and cannot act irreducibly in dimension six or higher over $\mathbf F_2$. For $p\ge7$, the required order already exceeds the bound. A commuting binary plane and ternary plane require at least $6\cdot36\cdot4>647$. A binary plane and a four-dimensional binary section require an acting quotient of order at most five acting irreducibly on both, which is impossible.

To justify exhaustion by commuting sections, if $C_G(N)>Z$, take in $C_G(N)/Z$ a minimal nonzero normal subgroup of $G/Z$. Its inverse image commutes with $N$ and meets it in $Z$. It has nondegenerate commutator pairing since a larger radical gives a nonscalar abelian normal subgroup. Repeat inside the common centralizer. An automorphism fixing the centre and trivial on all the symplectic quotients acts on their central product by an inner automorphism, by nondegeneracy of the pairings. This proves the acting-group size bounds with the product of section sizes. In the three-plane exception a subgroup of order at most five surjecting on an irreducible subgroup on each plane must be cyclic of order three. All its planes are isomorphic as symplectic modules, so the graph on two is isotropic and its inverse image is abelian normal. For the normal $C_3^2$ case take the commutator with its odd lift as in the order-five argument. The invariant squares on each plane are determined by the order-three rotation.

The nontrivial projective multiplicity spaces in the single-section cases are excluded because the acting quotients just listed are supersolvable. An irreducible projective representation lifts to a finite cyclic central extension, still supersolvable, and its monomial decomposition would give an imprimitivity system of the original representation.

There are two further bookkeeping steps for Dedekind.

* Different primitive quotient kernels give independent problematic blocks. In each block $W_j=V\otimes\eta_j$ has the same kernel as $V$, since an element acting scalarly on faithful $V$ is central, where $\eta_j$ is trivial. Under projection, the image of $D$ may be smaller than the intersection of the images of $H,J$. The additional permutation difference is monomial by solvable quotient positivity. Its projection to a fixed central character is again a monomial character or zero, by extending the inducing line over the center. Thus it contributes nonnegatively within each block.
* The only imprimitive induction from a problematic primitive image in this size range has index two, with subgroup of order 320 and ambient order 640. The two degree-four central twists of that subgroup are exchanged if the induction is irreducible. Conjugacy makes their Artin functions identical, and their product is entire by restriction to $N_5$. Each is therefore entire.

This proves the claimed bound. Without E the same proof gives both Dedekind clauses in this range whenever $108\nmid |G|$ and $375\nmid |G|$. For the Artin assertion also exclude $320\mid |G|$.

#### The exact missing analytic input for the icosahedral signs

#### 2.1 A prime-only integer-valued limit

**PROVED-FULL [equivalence | unchecked | universal]**

This strengthens the weighted first-mass limit at [R12, lines 300–341](astra63_w20_r12_online_artin_erh_and_green_tube.md#L300). The new limit is **unweighted, quadratic and integer-valued**, allowing a boundedness criterion for Booker.

For a genuine character without trivial constituent $\theta$, put
$$
\nu_\theta=\frac1{|G|}\sum_g\theta(g^2),\qquad
F_T(t)=\left(\frac{\sin(Tt/2)}{Tt/2}\right)^2,\qquad t_j=\frac{\pi j}{T}.
$$
Define solely from unramified prime ideals
$$
P_{\theta,T}(t)=
\frac2T\sum_{Nv\le e^T}'\frac{\log Nv}{\sqrt{Nv}}
\left(1-\frac{\log Nv}{T}\right)
\Re\big(\theta(g_v)(Nv)^{-it}\big)
+\frac{\nu_\theta}{2}F_T(t).
$$
Set
$$
\mathcal E_\theta(T)=\frac34
\sum_{|t_j|\le\sqrt T}\big(P_{\theta,T}(t_j)_+\big)^2.
$$

Then
$$
\boxed{\lim_{T\to\infty}\mathcal E_\theta(T)
=\sum_{\gamma}\big(-\operatorname{ord}_{1/2+i\gamma}
L(s,\theta)\big)_+^2\in\mathbf N\cup\{\infty\}.} \tag{2}
$$

**Proof.** The triangular explicit formula gives
$$
P_{\theta,T}(t)
=-\sum_\gamma m_\gamma F_T(t-\gamma)
+O_\theta(\log(2+|t|)/T)
$$
uniformly for $|t|\le\sqrt T$.

For the square term, a direct partial summation would cost $O((1+|t|)/T)$. Improve it by splitting the Chebotarev sum at $X=(2+|t|)^6$, bounding the first part trivially by $O(\log X/T)$, and using the $O_\theta(\sqrt x\log^2(2x))$ Chebotarev error on the remaining part. The main term is $\nu_\theta F_T(t)/2$. Higher powers and finite ramification cost $O_\theta(1/T)$. The gamma term follows from the digamma bound. Thus the error has sampled $\ell^2$-norm $O_\theta(T^{-1/4}\log T)$.

The doubled sampling rate is essential. Poisson summation gives
$$
\sum_{j\in\mathbf Z}F_T(t_j-\gamma)^2=\frac43
$$
independently of phase. Indeed the Fourier transform of the fourth power of sinc is supported on $[-2T,2T]$ and vanishes at both endpoints. Distinct fixed translates become orthogonal in sampled $\ell^2$ as $T\to\infty$.

For a finite set of negative atoms, keep disjoint fixed neighborhoods of those atoms. The contribution of the other atoms there is $O(T^{-2})$ after shrinking the neighborhoods, by discreteness and the finite inverse-square-weighted variation. Each retained negative atom contributes its order squared after the $3/4$ normalization. This proves the lower bound by exhaustion. If there are finitely many negative atoms, dropping all positive atoms gives the matching upper bound by asymptotic orthogonality. Infinitely many negative atoms give divergence by the finite-subset lower bounds. $\square$

The precise additional input for the requested signs is therefore
$$
\boxed{
\liminf_{T\to\infty}
\left(\mathcal E_4(T)+\mathcal E_{4'}(T)
+\mathcal E_{2+2'}(T)\right)<1 .
} \tag{3}
$$
For $A_5$ retain just the first term. It suffices to bound the liminf along any unbounded sequence of sampling parameters. The three central corrections use $\nu=1,-1,-2$, respectively. The input is entirely on the prime side and uses no ordinates or denominator matching.

Equation (3) is an exact arithmetic target. E supplies no bound establishing it.

#### 2.2 The stronger boundedness route over $\mathbf Q$

**PROVED-FULL [implication | unchecked | class]** For a binary icosahedral extension over $\mathbf Q$, the strictly weaker-looking estimate
$$
\boxed{\liminf_{T\to\infty}
\big(\mathcal E_2(T)+\mathcal E_{2'}(T)\big)<\infty}
\tag{4}
$$
already implies all the desired signs, including the two separate doublet signs.

By (2) both doublets have finitely many poles. Booker's 2003 Annals theorem and corollary give cuspidal automorphy of both. Gelbart–Jacquet gives their adjoints, Kim–Shahidi gives the symmetric cube $4'$, and Ramakrishnan's tensor product gives the ordinary four. The exceptional twist cases are impossible by the perfectness of the binary and projective groups and the different absolute traces on the order-five classes. The five and spin six are monomial.

The exact dependencies and finite-factor restoration are at [Laguerre–Booker, lines 20–32](astra63_w20_laguerre_booker_excess_and_ideal_class.md#L20).

For an $A_5$ extension over $\mathbf Q$ without a determinant-one binary lift, use Tate's projective lifting theorem and the two doublets with the same scalar character. Their adjoints and the tensor product with the dual of the other lift descend to the required ordinary characters. The same boundedness test applies to these two finite-image lifts.

The boundedness argument here is restricted to the rational base. The corrected Booker–Krishnamurthy Theorem 1.1 requires a common twisted clearing polynomial for all finite-place-unramified unitary twists, including archimedean character directions. The direct criterion (3) applies over arbitrary number fields.

#### 2.3 What the 240 spin pairs actually require

**PROVED-FULL [implication | unchecked | class]** Use $x,y,z,w$ for the orders of $3,3',4,5$ on the simple quotient and $a,b,c,d$ for $2,2',4',6$ on the faithful block. The four characters at [Seat B, lines 195–209](fable52_bedrock_w20_hostile_audit_openai_math_384_and_transcendence.md#L195) have orders, writing $p=x+y$, $a,b,c,d$ for the spin orders and $Q=a+b+d$,
$$
\begin{aligned}
D_{41}&=p+3w+2Q,\\
D_{45}&=p+z+3w+2Q,\\
D_{57}&=(D_{41}+D_{73})/2,\\
D_{73}&=p+4z+3w+2Q+4c.
\end{aligned}
$$

The tetrahedral induction at [R3, lines 193–204](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L193) proves $Q\ge0$. Thus the 30 and 60 degree-41 and degree-45 pairs are already paid for, using $p,p+z,w\ge0$. The 120 degree-57 pairs follow from the 30 degree-73 pairs.

In particular $z,c\ge0$ alone suffice for both Dedekind clauses when the tetrahedral input is available. The stronger requested sign $a+b\ge0$ remains separately tested by (3). The displayed sufficient test for Dedekind does not require it as an input. No assertion of logical independence is made.

**PROVED-FULL [equivalence | unchecked | class]** With the cited join and quotient census as a finite premise and the tetrahedral induction, the smaller exact Dedekind test inside a binary icosahedral tower is
$$
 z\ge0,\qquad D_{73}\ge0
$$
at all interior points. Necessity follows from the quintic quotient in the even field and one ordered pair of distinct five-subgroups. For sufficiency, apart from the four displayed characters the faithful projection of every test is nonnegative on all six spin rays. The even part has order $ip+jz+kw$ with nonnegative integer coefficients by the paired multiplicities. The four remaining tests follow from the displayed equations, using $p,w,Q\ge0$. Thus in the prime-side test (2) one may also take $\theta=4$ and the genuine degree-73 module and ask that the sum of their two energies have liminf below one. This reduction does not bound that liminf. The vector $(a,b,c,d)=(0,0,-1,1)$ with all even orders zero passes the six raw inequalities and the tetrahedral test but gives $D_{73}=-2$. Hence the last sign is still substantive for this method.

**Comparison with a concurrent derivation.** The [sparse sweep and binary character table](astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md#L29-L112) at `43d6a24` give a separate first-power pole-mass test and the degree-73 correction. Its faithful quaternionic sign must be retained when implementing the prime-square term for that character. The doubled sampling above instead measures a sum of squares. These recoveries do not prove vanishing of the recovered mass.

### S2-R2 · Class groups and counts of embedded fields

#### 1.1 Exact target and dependency boundary

Write $D_K=|\operatorname{disc}K|$, $t_\ell(K)=|\mathrm{Cl}(K)[\ell]|$, $h=g+1$, and $T_j$ for the archive tower. The two constants are
$$
 C(d,g)=T_5(2^{7(d+4)^4}h^6),\qquad B(g)=T_6((g+2)^{27}).
$$

The five refined multipliers are $C(d,g)$ for support, multiplicity, nearly-linear counts and Malle, and $C((d+1)\ell,g)$ for torsion. Their powers are respectively
$$
 m^{1/h},\quad D^{1/h},\quad X^{1+1/h},\quad
 X^{1/a+1/h},\quad D_K^{1/h}.
$$
The five coarse clauses use $B(g)$, with $d\le g$ and additionally $\ell\le g$ for torsion. The counts concern embedded fields and require finiteness.

See [the literal clauses and constants, lines 30–140](../../statements_only/statements_only/ClassGroupsAndFields.lean#L30) and [the inherited support equivalence, lines 176–190](../../attacks/wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L176). Refined support still generates all ten with the literal constants.

Write **E** for `[trusted_external_import | 384.01 @ 0a7d702b | dedekindZeta_criticalLine]`, including classical right-boundary nonvanishing. The exact interface is recorded in [the bridge, lines 61–75](carbon_w20_paid2_erh384_bridge_and_skolem_row32.md#L61). Its target is [ERH lines 8–12](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8). Only the statement is used.

#### 1.2 Cubic and quartic 2-torsion with explicit constants

**PROVED-FULL [theorem | unchecked | class]**

For cubic and quartic fields,
$$
 \boxed{t_2(K)\le \exp(2^{100300})D_K^{7/25}.}
$$

This makes a slightly relaxed version of the Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao exponent effective. Their [Theorems 1.1, 1.5 and §5](https://arxiv.org/pdf/1701.02458) establish the underlying architecture and the stronger asymptotic exponent $0.2784\ldots+\epsilon$. The argument below gives explicit packing constants for the integral-point step.

Start with the balanced representatives of [S2 lines 411–415](astra63_w20_6subagent_closure_pusher_s1_s6.md#L411). Put $H=D^{1/3}$. After projecting perpendicular to 1, there are at most $100D^{1/6}$ fibres. Choose a representative $\beta_0$ of house at most $H$ in each occupied fibre. The remaining representatives give integral points of
$$
 E_\eta:\quad y^2=N_{K/\mathbf Q}(x+\beta_0),\qquad |x|\le 2H .
$$
The scalar fibre contributes just the trivial class. Each nonscalar $\beta_0$ generates the cubic field. The model discriminant satisfies
$$
 1\le |\Delta|\le16(2H)^6=2^{10}D^2.
$$

**Rank.** The cubic permutation module over $\mathbf F_2$ splits as constants plus $E_\eta[2]$. Shapiro, the Kummer injection and good reduction away from $2\Delta$ give
$$
 2^r\le t_2(K)\,2^{3+3\omega(2\Delta)},\qquad r=\operatorname{rank}E_\eta(\mathbf Q).
$$
Indeed the virtual-unit group over $K$ with even valuations away from these primes has dimension at most $\dim\mathrm{Cl}_K[2]+3+3\omega(2\Delta)$.

**Local separation.** Partition the integral points into at most
$$
 2^{70}(1+\log D)^2\tau(|\Delta|)^4
$$
sets in each of which distinct $P,Q$ satisfy
$$
 \widehat h(P-Q)>\max(\widehat h(P),\widehat h(Q)).
 \tag{1}
$$

Here are the details of the partition.

* At a finite bad prime use a minimal model. Separate component-group classes, and for nonintegral minimal coordinates also separate the formal-group depth. The number of labels is at most $4(1+v_p\Delta)^2$ by the Kodaira component bounds and the integral minimalization transformation. For integral minimal coordinates local height is at most the identity-component baseline. The difference of points in one component is in the identity component. For positive formal depth the ultrametric inequality gives the corresponding bound since the two depths agree. Thus the local height of the difference dominates both local heights. Good primes require no partition.
* At infinity use complex uniformization $\mathbf C^\times/q^\mathbf Z$, $|q|\le e^{-\pi\sqrt3}$, $L=-\log|q|$. Choose the sign of each point so $w=e^{-bL+2\pi i u}$ has $0\le b\le1/2$. This does not change its integral $x$-coordinate. The local height is
  $$
  \lambda(w)=\frac L2 B_2(b)-\log|1-w|-
  \sum_{n\ge1}\log|(1-q^nw)(1-q^n/w)|.
  $$
  The absolute value of the last sum is below 1 uniformly on the fundamental annulus. Take bins of width $2^{-12}$ in $bL$ and $2^{-15}$ in the angular coordinate. Where $|1-w|<1/4$, subdivide instead by dyadic distance $s\le|1-w|<2s$ and grid squares of side $2^{-12}s$ in the $w$-plane. This gives $|1-w_{P-Q}|<2^{-8}\min(|1-w_P|,|1-w_Q|)$, taking the quotient in the orientation of modulus at most 1. The Bernoulli term of the difference loses less than 1 against either input because the $bL$-coordinates in one bin differ by less than $2^{-10}$. The gain in the logarithmic term exceeds the total possible loss. This proves strict separation at infinity.
* The number of archimedean bins is bounded as claimed. Indeed $|c_4|\le2^{10}H^2$ and $|\Delta|\ge1$ give $L\le100+6\log H$ from the $j$-expansion. The uniformization formula for $x$, with leading singular term $(2\pi i/\omega)^2w/(1-w)^2$, gives $|1-w|\ge 2^{-20}H^{-1/2}$ when the point is near 1. For this use $|(2\pi i/\omega)^2|=(|\Delta|/(|q|\prod|1-q^n|^{24}))^{1/6}>1/2$, the bounded tail of the expansion and the translation by the model's quadratic coefficient divided by 3.

Summing the local bounds proves (1). Consequently each bin is a spherical code of cosine at most $1/2$ in rank $r$, with at most one torsion point. No lower bound on the smallest positive canonical height is needed.

**Explicit spherical code.** For $r\ge3$, let $p_i$ be the orthonormal Gegenbauer polynomials for the spherical measure, with positive leading coefficients. Multiplication by $x$ has off-diagonal coefficients
$$
 a_i^2=\frac{(i+1)(i+r-2)}{(2i+r)(2i+r-2)}.
$$
Set $k=\lceil39r/500\rceil+100$. The top eigenvalue $\lambda$ of the degree-$k$ truncation is at least
$$
 2\min_{k-100\le i<k} a_i\cos(\pi/102)>0.501.
$$
This follows by restricting the Rayleigh quotient to the final 101 coordinates and using the sine eigenvector of a path.

For a unit positive Perron vector $v$ write $Q=\sum_{i=0}^k v_ip_i$. Then
$$
 (x-\tfrac12)Q^2=(\lambda-\tfrac12)Q^2+
 a_k v_k p_{k+1}Q .
$$
Both products are positive definite spherical kernels by the Schur product theorem. The constant coefficient is $\lambda-\tfrac12$. Delsarte's bound and Cauchy give the code size at most
$$
 1000\binom{r+k}{k}\le 2^{420+(101/250)r}.
$$
For the last inequality use $x=39/500$ in the binomial generating bound and the integer comparison
$$
 (539/500)^{500}(539/39)^{39}<2^{202}.
$$
Ranks zero through two are immediate.

Combining the rank, bins and projection bounds, with $M=t_2(K)$, yields
$$
 M\le 1+2^{510}D^{1/6}(1+\log D)^2
       \tau(2|\Delta|)^6 M^{101/250}.
$$
Use the explicit divisor estimate
$$
 \tau(n)\le\exp(2^{100100})n^{1/100000}.
$$
For $p\ge2^{100000}$ each local divisor factor is absorbed by the power. Below this cutoff bound the remaining local maximum by $(1-2^{-1/100000})^{-2}$. Also $(1+\log D)^2\le e^{100}D^{1/20000}$.

The resulting exponent is at most
$$
 \frac{1/6+0.00012+0.00005}{1-101/250}
 <\frac7{25}.
$$
This proves the cubic claim with room in the stated constant.

For primitive quartics [Round 1, S2 lines 435–458](astra63_w20_6subagent_closure_pusher_s1_s6.md#L435) gives
$$
 t_2(K)\le2^{12}16^{\omega(f)}t_2(R),\qquad f^2\mid D_K/D_R,
$$
where $R$ is the cubic resolvent and $f$ is the product of the exceptional tame primes. Since $16^{\omega(f)}\le16^{256}f^{14/25}$, the claimed quartic exponent follows. The imprimitive cases already have all the required $2$-power torsion bounds.

**New $g=3$ consequences.**

1. If the primitive quartic satisfies $D_R\le D_K^{7/8}$, use $16^{\omega(f)}\le16^{2^{400}}f^{1/100}$. The resulting exponent is
   $$
   \frac78\frac7{25}+\frac1{200}=\frac14 .
   $$
   Thus this family meets the literal $g=3$ refined bound. More generally any $\beta,\eta>0$ with $(7/25)\beta+\eta/2\le1/(g+1)$ gives the corresponding class $D_R\le D_K^\beta$, using the split at $16^{1/\eta}$ when the resulting constant fits.
2. For cubics the $g=3$ bound follows if all occupied nonscalar fibres satisfy $r_\eta\le(41/200)\log_2D$. Indeed $1/6+(101/250)(41/200)+0.00017<1/4$.
3. A cubic violating even the intermediate bound $M\le\exp(2^{100300})D^{1/4}$ must have at least $D^{0.148}$ occupied fibres of rank exceeding $0.205\log_2D$. The low-rank fibres contribute less than half the proposed threshold. Each remaining fibre contributes at most $\exp(2^{100200})D^{0.00017}M^{0.404}$. Divide the residual $M/2$ by this quantity. This last assertion counts projected fibres, which can include several twists with the same $j$.

#### 1.3 Log-free dihedral moment under E

**PROVED-FULL [implication | unchecked | class]**

For every odd integer $k\ge5$, put $\alpha=3/(2(k+1))$. For the sum over both quadratic signatures E gives
$$
 \boxed{\sum_{0<|D|\le Q\atop D\ {\rm fundamental}}t_k(D)
 \le \exp((10^7k)^{10})Q^{3/2-\alpha}.}
 \tag{2}
$$

The main change from [S2 lines 480–515](astra63_w20_6subagent_closure_pusher_s1_s6.md#L480) is to count all primitive ideals supported on split primes, with a cutoff depending on the residue of the quadratic zeta function. The cutoff variation is what eliminates the reciprocal $L$-value loss in the off-diagonal estimate.

Work in $Q\le |D|<2Q$, initially $\log Q\ge(10^6k)^8$. Write
$$
 L_D=L(1,\chi_D),\quad A_D=\prod_{p\mid D}(1+1/p),\quad
 W_D=\min(1,L_D/A_D^2),\quad \xi=1/(10000k).
$$
Group by $\lambda/2<W_D\le\lambda$, $\lambda=2^{-j}$, using
$$
 N=Q^\alpha\lambda^{1/4}
$$
throughout each group.

**Analytic estimates.** The zero-free Taylor argument in [the quadratic endpoint proof, lines 264–271](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L264) with its parameter set to $1000k$ gives
$$
 |L(\sigma+it,\chi_D)|^{\pm1}
 \le Q^\xi(1+|t|)^\xi,\qquad 15/16\le\sigma\le2.
$$
E supplies the required zero-free strip by quadratic zeta factorization. Splitting the ramified factors at $\log Q$ bounds $\prod_{p\mid D}(1-p^{-15/16})^{-1}\le Q^\xi$, hence $W_D\ge Q^{-3\xi}$.

Primitive ideals of norm prime to $D$ have Dirichlet series
$$
 \frac{\zeta(s)L(s,\chi_D)}{\zeta(2s)}
 \prod_{p\mid D}(1+p^{-s})^{-1}.
$$
The same cubic smoothing kernel and shift to $15/16$ give their number $M_D$ through $N$ at least $NL_D/(16A_D)$, with error at most $10^5Q^{2\xi}N^{15/16}$ against the smoothed main term. The stated threshold absorbs this error uniformly in the bins.

We also need actual bounded reciprocal moments. The shift for
$$
 P_D=\sum_{m\le Q^{1/4}}
  \frac{\mu(m)\chi_D(m)}m(1-m/Q^{1/4})^3
$$
gives $|P_D-L_D^{-1}|<1$, by moving the Mellin line to $-1/16$. Extend the sum of $|P_D|^2$ to all signed integers in the dyadic interval using Kronecker symbols. A nonsquare product $mn$ gives mean zero and period at most $8mn$. Square products have $m=n$ on the squarefree support. Thus
$$
 \sum_D L_D^{-2}\le 2^{10}Q.
$$
For every fixed $j$, expansion over divisors gives
$$
 \sum_D A_D^j\le4Q
 \prod_p\left(1+\frac{(1+1/p)^j-1}{p}\right).
$$
In particular $\sum_D A_DW_D^{-1/4}\le 2^{100}Q$ by Hölder.

**Coset collisions.** In the bound for the initial segment of the reciprocal, the off-diagonal period estimate costs at most $8\sum_{m,n\le Q^{1/4}}1\le8\sqrt Q$ per interval after division by $mn$. For the local weights use Hölder with $\sum L_D^{-2}$ and $\sum A_D^2$. The estimate $W_D\ge Q^{-3\xi}$ uses $A_D\le Q^\xi$ and $L_D\ge Q^{-\xi}$.

The class-number formula and the regulator bins from [the quadratic argument, lines 273–277](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L273) give
$$
 t_k(D)\le16\sqrt Q L_D\,\frac{M_D+E_D}{M_D^2},
 \tag{3}
$$
where $E_D$ counts ordered distinct pairs in a common coset and logarithmic bin. The diagonal summed over all bins costs at most $2^{110}Q^{3/2-\alpha}$ by the preceding moment estimate.

To see (3) explicitly, each coset gives at most $4R$ real bins for regulator $R$ or one imaginary bin. Cauchy on their occupancies and $hR=\sqrt{|D|}L_D/2$ in the real case give the displayed allowance. The imaginary case uses the root-of-unity factor at most six. Each same-bin generator has the two archimedean absolute values at most $e$ times its geometric mean.

For a collision remove the common ideal $G=(I,J)$. Put $r=NG$, $a=N(I/G)$, $b=N(J/G)$, $n=ab$. There are at most $\tau(r)$ choices for $G$. The quotient ideals are coprime and primitive. Their product after conjugating the second is again primitive, including when a rational prime divides both $a,b$ with opposite orientations.

A generator of its $k$-th power gives
$$
 x^2-Dy^2=\pm4n^k,\quad |x|\le eB,\quad
 0<|y|\le eB/\sqrt Q,\quad (y,n)=1,\quad B=2n^{k/2}.
$$
The valuation orientation rules out $y=0$. At every prime dividing $n$, divisibility of $y$ would make this generator scalar modulo that prime and force divisibility by both primes above it. For fixed $a,b,x,y$ and sign, the discriminant and the primitive ideal product are determined, and the specified norms recover the two quotient ideals.

The allowed $x$-intervals have combined length at most $2^8 Qy^2/B$, using the difference of squares when $Qy^2<B^2/4$ and the entire bounded interval otherwise. This includes the negative norm case.

**Averaged root estimate.** Put $Y=eB/\sqrt Q$. The number of roots modulo $y^2$ of $x^2\equiv\pm4n^k$ for the admissible $y$ is bounded by
$$
 8(1*\chi_{\pm4n})(y).
$$
At odd primes this follows from the two roots at split primes and no roots at inert primes. The factor 8 covers the dyadic part. The character here may be imprimitive. For nonsquare signed argument its sum through $Y$ is bounded by
$$
 8Y L(1,\chi_{\pm4n})+100(\sqrt{nY}+n),
$$
by splitting the hyperbola at $\sqrt{4nY}$ and using the character period. For positive square $n$ use $8Y(1+\log(2Y))$.

Uniformly for $U\ge1$,
$$
 \sum_{a,b\le U\atop \pm ab\ {\rm nonsquare}}
 L(1,\chi_{\pm4ab})\le 2^{30}U^2.
 \tag{4}
$$
To see this, truncate at $U^{3/2}$. Pólya–Vinogradov, including the imprimitive case by inclusion-exclusion, bounds the tail per pair by $O(U^{-1/2}\log(2U))$. In the initial sum, each odd nonsquare $m$ gives a signed square of $\sum_{a\le U}(a/m)$, bounded by $O(m\log^2(2m))$. After division by $m$ the total is $O(U^{3/2}\log^2(2U))=O(U^2)$. The square $m$ terms cost at most $2U^2$. Removing the positive square pairs from this truncated calculation costs $O(U\log^2(2U))$, since there are at most $U(1+\log U)$ such pairs. The constant displayed in (4) covers these estimates using the elementary $4\sqrt m(1+\log m)$ character-sum allowance.

For the interval-length contribution use the crude divisor estimate with $Q/B$, costing $O(\sqrt Q(1+\log Q))$ per pair. For the one-residue contribution use (4) and the preceding hyperbola estimate. Summing $a,b\le N/r$ and then $r$ with weight $\tau(r)$ gives
$$
 \sum_{D\text{ in bin}}E_D\le
 2^{100}N^2\left(
       \frac{N^k}{\sqrt Q}
       +Q^{(1+\alpha)/2}(1+\log Q)^4\right).
 \tag{5}
$$
For the error $\sqrt{nY}+n$, the bounds $n\le Q^{2\alpha}$ and $Y\le 2eQ^{1-\alpha}$ give the second power in (5), since $2\alpha\le(1+\alpha)/2$. For a square pair sum first at each $r$ with $U=N/r$, using at most $U(1+\log U)$ pairs and $Y\le 2eU^k/\sqrt Q$ there. Here $\sum\tau(r)/r^2<4$, $Y\le 2eQ^{1-\alpha}$, and the positive-square-pair contribution relative to the first term is at most a constant times $(1+\log Q)^4/N$. This is absorbed above the chosen threshold.

Substitute (5) in (3). The off-diagonal cost of the bin is at most
$$
 2^{120}\left[
 Q^{3/2-\alpha}\lambda^{k/4-1}
 +Q^{1+\alpha/2}\lambda^{-1}(1+\log Q)^4\right].
$$
The first term sums geometrically even for $k=5$. The second has power margin
$$
 \tfrac12-\tfrac32\alpha\ge\tfrac18
$$
and $\lambda\ge Q^{-3\xi}$. This absorbs the remaining logarithms and the reciprocal weight. Small $Q$ follows from the elementary class-number bound. Dyadic summation proves (2).

**Dihedral consequence.** For odd prime $p\ge5$, the conductor formula and embedded multiplicity in [the ramified count, lines 130–139](astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md#L130) give
$$
 D_K=(q f^2p^u)^{(p-1)/2}
$$
and cost at most $p^5p^{\omega(f)}t_p(q)/(p-1)$ per decomposition. Summing (2), the $p^u$-series and the convergent $f$-product gives
$$
 \boxed{N_{D_p}(X)\le
 \exp((10^8p)^{10})X^{3p/(p^2-1)}.}
$$
Since
$$
 \frac{3p}{p^2-1}-\frac2{p-1}=\frac{p-2}{p^2-1},
$$
this reaches $g\le7$ for $p=5$ and $g\le p+1$ for every $p\ge7$. These include genuine coarse-package indices. In particular $N_{D_5}(X)\le\exp((5\cdot10^8)^{10})X^{5/8}$ with **no logarithm**.

#### 1.5 $A_5$ quintics by a one-coordinate sieve

**PROVED-FULL [theorem | unchecked | class]**

The explicit estimate is
$$
 \boxed{N_{A_5}(X)\le\exp(2^{150}) X^{79/80}.}
 \tag{8}
$$

This applies to all square-discriminant quintics. It uses the real orbit and shear reduction of [S2 lines 342–401](astra63_w20_6subagent_closure_pusher_s1_s6.md#L342) and Bhargava, [*The density of discriminants of quintic rings and fields*, §2, Theorem 5, Lemma 10 and Proposition 15](https://arxiv.org/pdf/1005.5578).

Let $T=2^{60}X^{1/40}$, let $x$ be the seven nonnegative log gaps, and put $R=(3,4,3,4,6,6,4)\cdot x$. The smallest coefficient cap is
$$
 B=T2^{-L},\qquad
 L=(3/4,1/2,1/4,3/5,6/5,4/5,2/5)\cdot x .
$$
In particular $R\ge4L$. The previous loss bound is $F\le4R/5$. If $B<T^{1/4}$, then $R>3\log_2T$ and
$$
 2^{F-R}\le T^{-1/2}2^{-R/30}.
 \tag{9}
$$

For the remaining boxes all 40 caps are at least $B$. Use the smallest coordinate $t$ and denote the others by $v$.

The primitive normalized discriminant polynomial $P(t,v)$ is absolutely irreducible and depends on $t$. For clarity, its irreducibility follows directly from the connected group's relative-invariant action and its open orbit. Each irreducible factor is a relative invariant. The two scalar actions force factor degree divisible by both 4 and 5. A nontrivial factorization of degree 40 would therefore have two degree-20 factors with identical characters, hence proportional on the open orbit. This would make $P$ a scalar times a square, contradicted by the two discriminant signs of the real orbits. Variable dependence follows by the coordinate permutation symmetries.

An explicit height bound avoids dependence on a printed list of discriminant coefficients. Solve the degree-40 homogeneous infinitesimal-invariance equations for $\mathfrak{sl}_4\oplus\mathfrak{sl}_5$. Their solution space is one-dimensional by the relative-invariant argument. There are at most $\binom{79}{39}<2^{79}$ unknowns and entries bounded by $2^{10}$. Cofactor expansion gives a primitive integral generator with coefficient logarithms below $2^{100}$. The scalar relating this generator to the arithmetic discriminant fixes one rational square class.

Set
$$
 J(v)=\operatorname{lc}_t(P)\operatorname{Res}_t(P,P_t).
$$
It is nonzero, has degree below 4000 and coefficient logarithms below $2^{110}$. The exceptional $J(v)=0$ costs at most $4000/B$ of the base box by the polynomial grid bound.

For everything else, at primes outside $2J(v)$ the Weil bound for the squarefree univariate specialization gives at most $p/2+20\sqrt p+40$ allowed residues. Primes dividing the square-class representative require only roots modulo $p$ and can use the same upper bound. Gallagher's larger sieve, including both endpoints of the integer interval, gives at most
$$
 e^{10^5}\sqrt B
 \exp\left(2\sum_{p\mid 2J(v)}\frac{\log p}{p}\right)
 \tag{10}
$$
admissible $t$'s. Indeed choose the sieve limit equal to the displayed quantity, use the lower factorial estimate for $\sum\log p/p$, and subtract the convergent $p^{-3/2}\log p$ error and the missing-prime weight.

The exponential weight in (10) has bounded mean. In these boxes $L\le(3/4)\log_2T$ bounds each gap and all coordinates by $T^{40}$. Thus $\log|2J(v)|\le2^{120}\log B$. Primes exceeding $z=(\log B)/8$ contribute at most $2^{124}$ to the exponent. The product of primes up to $z$ is at most $B$ by Chebyshev. Reduce the 39-dimensional box modulo that product, costing at most $2^{39}$ in density. Apart from the content primes of $J$, each local zero density is at most $4000/p$. Chinese remaindering bounds the average of the truncated weight by
$$
 2^{39} e^{2^{112}}
 \prod_p\left(1+\frac{4000}{p}(e^{2\log p/p}-1)\right)
 <\exp(2^{130}).
$$
The content-prime factor follows from the height bound, and the product converges by $\sum_p(\log p)/p^2<\infty$.

Consequently these boxes gain $B^{-1/2}$ against the naive count. Since $R\ge4L$, after shear division their contribution has factor at most $T^{-1/2}2^{-7R/8}$. Combine with (9), sum the seven geometric series and multiply by the signature and embedding factors as in S2. This proves (8).

**Remaining numerical gap.** At $a=2,g=2$, the required exponent is $5/6$. The excess in (8) is $37/240$. This does not establish that slice.

#### 1.6 General torsion under E with ramification isolated

**PROVED-FULL [implication | unchecked | universal]**

For $d,\ell\ge2$, let
$$
 \delta=\frac1{2\ell(d-1)}.
$$
For $p\mid D_K$ let $r_p$ count degree-one primes over $p$. Let $s_p$ omit each such prime that is totally ramified over its contraction to some proper subfield $F\subset K$ with $[K:F]\mid\ell$. Then E gives
$$
 \boxed{t_\ell(K)\le
 e^{(10^6d!\ell)^{10}} D_K^{1/2-\delta}
 \prod_{p\mid D_K}\frac{1+r_p/p}{1+s_p/p}.}
 \tag{11}
$$
In particular the product is 1 for $(d,\ell)=1$. This removes the logarithmic loss in [S2 lines 564–570](astra63_w20_6subagent_closure_pusher_s1_s6.md#L564) in that range.

Here is the proof. Write $U=\log D$, $Y=2^{-10d}D^\delta$, $Z=Y^{1/(64d)}$, $\kappa=\operatorname{Res}_{s=1}\zeta_K(s)$. Use the residue inequality in [S2 lines 543–555](astra63_w20_6subagent_closure_pusher_s1_s6.md#L543), retaining its factor $U$. Bounding higher prime powers by $\exp(10d^2)$ and the tail by $\exp(8dU/\log Z)$ gives
$$
 \prod_{p\le Z}(1+s_p/p)
 \ge \frac{\kappa U}{\mathcal R}
     \exp(-20d^2-8dU/\log Z),
$$
where $s_p=r_p$ for unramified primes and $\mathcal R$ is the product in (11).

The reciprocal-norm measure has expected log norm at most $4d\log Z$. At least half its mass is on ideals of norm at most $\sqrt Y$. For each such ideal $I$, multiply by one fixed prime over each completely split rational prime in
$$
 [Y/(2NI),Y/NI].
$$
This prime exceeds $Z$, so the factorization into $I$ and the new prime is unique. The explicit Chebotarev inequality in [S2 lines 576–583](astra63_w20_6subagent_closure_pusher_s1_s6.md#L576), applied to the normal closure of degree at most $d!$, supplies at least $Y/(8d!NI\log Y)$ choices once $U\ge(10^5d!\ell)^6$. This cancels the logarithm and gives at least
$$
 \kappa Y\,\mathcal R^{-1}\exp(-(10^5d!\ell)^8)
$$
selected ideals.

Use the logarithmic unit-torus packing of S2. A same-bin collision has $(I/J)^\ell=(\gamma)$, with $H(\gamma)^d\le e^dY^\ell$. The discriminant-height inequality excludes a primitive $\gamma$. If $\gamma\in F\subsetneq K$, choose a prime where the valuations differ. Every prime above its contraction with nonzero valuation must have the same sign. The squarefree rational-norm construction allows only one on that side. Hence the relative fibre is a singleton, its residue degree is one, and its total ramification index $[K:F]$ divides $\ell$. This is exactly the omitted case.

The class-number formula cancels $\kappa$ and the regulator. The advertised coefficient covers the packing and the small-discriminant range.

The residual product in (11) is explicitly at most $(1+\log D/\log2)^d$ by comparison with the first $\omega(D)$ reciprocal prime factors. The improvement is strongest when no dangerous relative ramification occurs.

#### 1.7 A new refined $d=3,\ell=3,g=2$ slice

**PROVED-FULL [implication | unchecked | class]**

For a nonnormal cubic $K$, let $F$ be its quadratic resolvent of discriminant modulus $q$. Let $f$ be the product of tame rotation primes outside 6, so $qf^2\le D_K$. The cubic permutation module over $\mathbf F_3$ has a filtration with factors
$$
 \mathbf1,\quad\operatorname{sgn},\quad\mathbf1.
$$
Use the constant line inside the augmentation kernel, then the quotient.

Outside $S=\{2,3\}\cup\{p:p\mid f\}$ the finite inertia action on this module has order prime to 3. Its invariants functor is exact. Therefore in each short exact sequence of the filtration a locally trivial class that maps to zero lifts to a locally trivial class in the submodule. The obstruction would be the connecting image of an inertia invariant in the quotient, which vanishes by that exactness. This justifies multiplying the three relaxed unramified cohomology sizes without spending a factor at every transposition prime.

Shapiro bounds the initial ordinary class characters by the cohomology of the permutation module. Class field theory gives at most $3^{|S|+2}$ rational characters for each trivial factor. The sign factor is bounded by the order-three character group over $F$ unramified outside $S$, of size at most $3^{2|S|+6}t_3(F)$. Consequently
$$
 t_3(K)\le 3^{18+4\omega(f)}t_3(F).
$$
E and [the quadratic endpoint, lines 258–277](astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md#L258) give $t_3(F)\le e^{27\cdot10^9}q^{1/3}$. Split $3^{4\omega(f)}$ at $729$, absorbing $f^{2/3}$. Thus
$$
 \boxed{t_3(K)\le e^{3\cdot10^{10}}D_K^{1/3}.}
$$
Cyclic cubics already have the $3$-power result. This proves the refined $g=2$ endpoint for every cubic. The coarse $\ell=3$ package starts at $g=3$.

#### 1.8 Unbounded-degree field families

**PROVED-FULL [theorem | unchecked | class]**

Let $\mathcal F$ be an embedded degree-$e$ family satisfying
$$
 N_{\mathcal F}(Y)\le C_0Y^\nu(1+\log Y)^j.
$$
Count degree-$ep$ fields obtained by a cyclic degree-$p$ extension of a field in this family.

For fixed $F$ and prime $p$, set $m$ to be the product of rational primes under the relative ramification. The different gives $m^{p-1}\le X/D_F^p$. Restriction of order-$p$ characters to the local units bounds the multiplicity on this support by
$$
 t_p(F)p^{e(\omega(m)+3)}.
$$
This covers wild and infinite choices. Every cyclic extension has a unique embedded image over the fixed embedded base. Summing over embedded bases can overcount, which is harmless.

Use $p^{e\omega(m)}\le \tau_{p^e}(m)$, the elementary divisor sum, and Minkowski's $t_p(F)\le\sqrt{D_F}(1+\log D_F)^e$. Partial summation gives
$$
 N(X)\le 8C_0p^{3e}
 X^{\max(1/(p-1),(\nu+1/2)/p)}
 (1+\log X)^{j+p^e+e+2}.
 \tag{12}
$$
In particular if $\nu\le1/2+1/(p-1)$, this is the desired exponent $1/(p-1)$ with explicit logarithms. Every $a\le p-1$ then meets the printed Malle bound for all $g$.

Starting with **any degree through five**, whose linear bound is given in [S2 lines 340–405](astra63_w20_6subagent_closure_pusher_s1_s6.md#L340), one may append arbitrary quadratic and cyclic cubic layers. After a cyclic layer of odd prime degree one may append any cyclic prime layer. After a quadratic layer return to $p=2,3$. The corresponding exponent is $1/(p_{\rm last}-1)$. This includes nonsolvable bases and unbounded degree.

A deliberately loose common coefficient before absorbing logarithms is $2^{10^6(d+1)^4}$, with logarithmic exponent at most $2^{10d^2}$. The inequality
$$
 (1+\log X)^J\le(1+Jh)^J X^{1/h}
$$
puts these below $C(d,g)$ directly. Cases with a higher prescribed lower index than the final layer's $p-1$ require separate analysis.

#### 1.9 A precise missing lemma for cubic $g=3$

**PROVED-FULL [implication | unchecked | class]** The next assertion is the implication from (13) only. For the balanced representatives above, let $S_\eta$ be the set of class vectors in a projected fibre, considered inside $V=\mathrm{Cl}(K)[2]$. Let
$$
 b_\eta=\max_{v\in V}
 \#\{\{x,y,z\}\subset S_\eta:x+y+z=v,\ x,y,z\text{ distinct}\}.
$$
The sufficient new estimate is
$$
 \boxed{\sum_\eta b_\eta\le C_*D^{1/6}.}
 \tag{13}
$$
Indeed write $M=|V|$, $J\le100D^{1/6}$ for the fibre count and $n_\eta=|S_\eta|$. Then $\binom{n_\eta}3\le Mb_\eta$, so
$$
 M\le 2J+3J^{2/3}\left(M\sum b_\eta\right)^{1/3}.
$$
It follows that $M\le4J+15J(\sum b_\eta)^{1/2}$. Thus (13) gives the exact $D^{1/4}$ power.

This is an arithmetic question about simultaneous six-point square relations
$$
 \prod_{i=1}^6(\beta_0+t_i)\in K^{\times2}
$$
up to the finite unit square-class ambiguity. The combinatorial implication is unconditional. Equation (13) remains open. The unit ambiguity can be eliminated by refining each fibre into the at most eight unit square classes of the selected generators relative to a linear choice of virtual units.

**Dependency comparison.** After dispatch, [Closer 3 R2 §1.3](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L107-L203) at `d67ac96` gave a separate **unchecked** paper argument without E for $N_{D_5}(X)\le e^{10^{33}}X^{5/8}$. It uses a variable norm cutoff and a small exceptional set of discriminants. Our §1.3 retains E and gives a separate weighted moment proof. The two approaches reach the same printed $g=7$ boundary. We have neither assumed the concurrent proof in the derivation above nor counted the boundary twice.

### S3-R2 · Optimal subvarieties and marked models

#### 1.1 Exact targets and import boundary

Write $T_0(x)=x,\ T_{i+1}(x)=2^{T_i(x)}$, and

$$
 A(s)=\operatorname{ack}(20,s+9),\qquad
 \kappa=A(A(s)),\qquad
 C_n(\delta,e)=T_{n^2+99}(\delta+e+\kappa).
$$

The actual requirements are as follows.

- [Row 40, lines 217–243 and 290–306](../../statements_only/statements_only/ZilberPinkConjecture.lean#L217) require arbitrary complex cuts, including the equality of index restrictions on $u$, and both cardinality and component witnesses at $\operatorname{ack}(26,\delta+s+1)$.
- [Row 41, lines 228–255](../../statements_only/statements_only/ZilberPinkHeights.lean#L228) require counts and component equations over the **same** $K$ at $C_n(\delta,e)D^{1/e}$. The integral generators of the least special have allowance $(C_n(\delta,1)D)^\kappa$.
- [Row 41, lines 278–323](../../statements_only/statements_only/ZilberPinkHeights.lean#L278) retain $\theta$. The conclusion quantifies $\exists\xi$, with `ProjectiveModel` at size $A(s)$. The proposed surface calculation in §2 treats **every** such admissible $\xi$ given its stated additional geometric hypotheses. One may in particular retain $\zeta$. The integer outputs have allowance $A^{\circ12}(b+s)$.
- [Row 41, lines 360–388](../../statements_only/statements_only/ZilberPinkHeights.lean#L360) require a model separating before quotienting by $u$, equations even for rational Lie subalgebras omitting $u$, and the arithmetic bound for **all** overgroups containing the marked level.

This argument uses two frozen statements at their stated interfaces.

- **Z** `[trusted_external_import]`, pin `0a7d702b`, `EffectiveZilberPink.computable_degree_bound`, lines 995–1005, and `computable_optimal_listing`, lines 1007–1020. The former supplies a computable function at a fixed immersion and the latter requires the canonical model and algebraic immersion. See the [interface register, line 330](astra63_w20_41file_archive_closure_map_and_standalone.md#L330).
- **E** `[trusted_external_import]`, same pin, `ExtendedRiemannHypothesis.extended_riemann_hypothesis`, lines 101–112, for the split-prime estimate below. See the [interface register, line 332](astra63_w20_41file_archive_closure_map_and_standalone.md#L332).

No growth estimate for Z is assumed.

#### 1.2 Arbitrary torus dimension — an effective direction theorem

**PROVED-FULL [theorem | unchecked | class]**

Retain the translation datum and dictionary of [S3, lines 608–624](astra63_w20_6subagent_closure_pusher_s1_s6.md#L608). The following reduction works in unrestricted dimension and for arbitrary complex coefficients.

Let $V\subset\mathbf G_m^m$ be closed of equation degree at most $d$. For an irreducible $W\subset V$, write $xH$ for its smallest containing translate of a connected subtorus. Put

$$
 q=\dim W,\qquad k=\dim H,\qquad
 t=\operatorname{rank}_{\mathbf Z}
 \langle\text{coordinates of }\pi_H(x)\rangle
 \pmod{\mu_\infty}.
$$

The arithmetic special defect is exactly $k-q+t$.

**Claim.** Every direction $H$ arising from an optimal $W$ belongs to a finite set of rational directions whose cardinality and defining integer matrices admit a uniform elimination bound depending only on $m,d$. This includes noncoset and positive-dimensional optima.

Here is a proof that makes the rationality and uniformity explicit.

For $x\in V$ and a complex linear space $L\subset\mathbf C^m$, set

$$
 d_x(L)=\dim_x(V\cap x\exp L),
$$

using the local analytic germ. Consider pairs $(x,L)$ satisfying both tests

$$
\begin{split}
 L'\supsetneq L&\Longrightarrow
 \dim L'-d_x(L')>\dim L-d_x(L),\\
 L'\subsetneq L&\Longrightarrow d_x(L')<d_x(L).
\end{split}\tag{1}
$$

These tests have a purely algebraic implementation.

Indeed, partition $V$ into smooth locally closed strata on which the rank of the differential of the local logarithm followed by projection modulo $L$ is constant. Obtain the strata by taking irreducible components, smooth loci and maximal nonzero minors, and recursing on the exceptional sets. Local constant rank gives the fibre dimension on a stratum. Taking the closures of strata having fibre dimension at least $q$ gives precisely the locus $d_x(L)\ge q$. One inclusion uses upper semicontinuity of local analytic fibre dimension. For the other, an irreducible germ of the requisite dimension has an open piece in one of the finitely many strata.

All rank tests use the algebraic forms $dx_i/x_i$. The decomposition has bounded complexity. For an irreducible component of degree $b$, degree-$b$ equations suffice for set separation and for spanning the conormal at smooth points by projection from general centres avoiding the tangent direction in question. Thus in the recursion one can use, for example,

$$
 b_0=(m+d+10)^{m+3},\qquad
 b_{i+1}=(2mb_i+2)^{10(m+1)^2},\quad i<m+1.
$$

Bézout bounds the successive exceptional components. Component and incidence predicates can be expressed with reduced row echelon bases of bounded-degree vanishing spaces. Irreducibility is testable by the absence of a pair of bounded-degree separators whose product vanishes and neither factor does. Bézout bounds the degrees of the possible components in this test. This gives first-order formulas over the algebraically closed field, uniformly in $L,x$ and the input coefficients.

Now use **Ax's differential Schanuel theorem** in its local exponential form. For an irreducible analytic germ $T$ in a translate of $\exp L$, with Zariski closure $Y$ and smallest containing torus coset $xB$, it gives

$$
 \dim B-\dim Y
 \le\dim(L\cap\operatorname{Lie} B)-\dim T. \tag{2}
$$

The germ of a translated subgroup is taken at the identity in logarithmic coordinates, avoiding other branches of a possibly dense image. Take $T$ of dimension $d_x(L)$. The space $L+\operatorname{Lie}B$ has local intersection dimension at least $\dim Y$. Inequality (2) and the first test of (1) imply $\operatorname{Lie}B\subseteq L$. The second test then implies equality. **Every direction selected by (1) is rational.**

Conversely, take $x$ very general in an optimal $W$. Its containing coset $xH$ is fixed. Every component through $x$ of $V\cap xH'$, for every rational $H'\supseteq H$, contains $W$. This uses countability of rational subtori and the fact that the coset is fixed along $W$. Optimality implies $d_x(\operatorname{Lie}H)=q$. It also gives the first test against rational enlargements, since the rank of the image of $x$ can only decrease under an additional quotient.

For an arbitrary complex enlargement $L'$, apply (2) to an offending germ and enlarge instead to $H+B$. The dimension inequality is

$$
 \dim(H+B)-\dim Y
 \le \dim L'-d_x(L'),
$$

because $\operatorname{Lie}H\subseteq L'$. The same optimality argument excludes this enlargement. For the smaller-space test, a germ of dimension $q$ at a general smooth point of $W$ would contain the germ of $W$ itself. Applying (2) with smallest coset $xH$ excludes a proper smaller space.

Finally, quantify over **all** input coefficients of degree at most $d$ in (1), using a bounded list spanning their polynomial vector space. The projected set in the Grassmannian is constructible over $\mathbf Q$, and all its complex points are rational by the preceding proof. A positive-dimensional constructible set over $\mathbf C$ is uncountable. Hence the projected set is finite. Elimination and isolation bound its rational Plücker coordinates independently of any coefficient height.

For explicit bookkeeping, one conservative envelope for one such finite construction at input $a\ge10$ is

$$
 {\cal E}(a)=\operatorname{ack}(6,a+100).
$$

The displayed degree recursion, all Grassmann charts and coefficient-space formulas fit $T_{20}((a+100)^{100})$ when $a\ge m+d+10$. One-variable elimination by ideal membership and rank minors can use the recurrence $v\mapsto T_3((v+10)^{20})$, once per quantified variable. For the isolation and primitive-element step use [E3, lines 211–215](astra63_w20_intake7_batch_e_p1_geometry.md#L211). This is below the displayed row-six envelope. Its substantial slack permits saturation and conversion to monomial maps.

**Consequences.**

1. The **component-weight part of Row 40** holds for the entire translation family in arbitrary dimension. Lift to the full torus at level $h=[\mathbf Z^r:\Gamma]$. The equations have degree at most $2rh\delta$ after a monomial shift. An optimum lifts to components of the inverse image which are optimal, because under a torus quotient the defect of any irreducible is at least the defect of the closure of its image. Indeed a larger irreducible through a full lift having the same image would already be in that inverse image component. For a larger image the defect inequality and downstairs strict optimality apply. Each lifted optimum is a component of the intersection of the input with its bounded-direction coset.
2. For descent, use the entire inverse image of the downstairs coset, or the finite union of translated component cuts. Separate that invariant union by bounded-degree polynomials. Split their monomials into classes modulo the exact quotient character lattice, divide each class by a monomial, and return the resulting Laurent equations to weight-zero modes. Differences of frequencies annihilate $u$, as required in the archive. Use the full saturated lattice. The resulting weights fit ${\cal E}^{\circ8}((s+\delta+100)^4)<\operatorname{ack}(26,s+\delta+1)$.
3. The remaining count problem is genuinely a point problem. For each of the bounded directions, stratify $V$ into smooth locally closed pieces on which $\pi_H$ is smooth onto a smooth locally closed part of its image closure. Choose the stratum meeting a dense open of $W$. There the relative dimension is $q$. If $y=\pi_H(W)$ were not an optimal point in that image closure, lift a larger irreducible through $y$ by smoothness at the generic points of $W$. It has a component containing $W$ of dimension at least $q+\dim Y'$ and special dimension at most $k+\dim\langle Y'\rangle$. This contradicts optimality.
4. The last stratification uses ordinary algebraic differentials and the same bounded elimination. It works over algebraic coefficients, retaining a priced defining field and coefficient height by the isolation lemma.

This reduces arbitrary-rank toric `OptimalBound` to counts of optimal **points**. It separately provides the component witness without a quantitative point count.

#### 1.3 Arbitrary rank — maximal torsion cosets

**PROVED-FULL [theorem | unchecked | class]**

There is a direct extension of the corank-two torsion argument which supplies a uniform count for all maximal torsion cosets in any dimension.

Put

$$
 a=(d+1)^m,\qquad
 H=a(a!)^2(a!)!,\qquad
 L(m,d)=2^H\max(1,d)^m.
$$

Evaluate all degree-$\le d$ monomials at the torsion points of $V$, and choose a basis of evaluation rows with a nonsingular pivot minor. For a proper nonempty input its rank is below the number of monomials. The remaining pivot-augmented minors vanish at every torsion point of $V$, and their simultaneous vanishing implies membership in $V$.

Each minor has at most $a!$ signed torsion terms. At a torsion point partition the terms into minimal vanishing sums. Mann's theorem places the ratios within each sum in the roots of unity of order dividing the product of primes through $a!$. Keep the pivot-root factors in the ratios. This produces at most $H$ candidate binomial equations over all the minors.

Each torsion point belongs to the solution of some subset of these binomials on which every minor vanishes identically. Those solution sets are unions of torsion cosets contained in $V$. There are at most $2^H$ subsets and Bézout bounds the degree sum of each by $\max(1,d)^m$. The density of torsion in a torsion coset shows every maximal torsion coset is among the components obtained this way.

This proves the stated $L(m,d)$ bound on the degree sum. For a marked integer input with scalar of degree at most $b$, the orbit of any maximal torsion coset over that scalar field has size at most $L(m,d)$. In a saturated normal basis its constants generate a cyclotomic field of order $v$ satisfying

$$
 \varphi(v)\le bL(m,d),\qquad
 v\le2b^2L(m,d)^2.
$$

Saturation of the bounded binomial directions is elementary by Cramer minors and fundamental parallelepipeds. Thus the constants and individual coset equations have the required integer presentation, including after a finite union of marked lifts.

**In particular**, all Row 40 quantitative conclusions hold in arbitrary quotient dimension whenever every component of the input has defect at most one. This includes every hypersurface input, together with arbitrary reducible inputs satisfying that defect condition. Every strict optimum in such a component is a maximal torsion coset.

#### 1.4 Integer arithmetic — optimal rank-one points in every dimension

**PROVED-FULL [theorem | unchecked | class]**

This is the additional step needed for quotient dimension three.

Let $V\subset\mathbf G_m^m$ be given by integer equations of size $b$ with one algebraic auxiliary scalar of size $b$. Let $x$ be an optimal point of rank one. Write

$$
 x_i=\epsilon_i\alpha^{a_i},\qquad
 \gcd(a_i)=1,\qquad
 \alpha\in\mathbf Q(x),\quad
 \langle\epsilon_i\rangle=\mu_\ell.
$$

Choose $\alpha$ as a generator of the free quotient of the group generated by the $x_i$, lifted inside that group. Then
$\mathbf Q(x)=\mathbf Q(\mu_\ell,\alpha)$.

Set

$$
 D=[\mathbf Q(x):\mathbf Q],\quad
 t=D/\varphi(\ell),\quad
 H_x=\max_i h(x_i),\quad
 W_0=100+\lceil\log(2D)\rceil.
$$

##### Relative height estimate

A sufficient elementary estimate is

$$
 h(\alpha)\ge \frac1{tW_0^{10}}. \tag{3}
$$

Here are details to avoid requiring a nonexplicit Lehmer constant.

Take the $t$ conjugates over $\mathbf Q(\mu_\ell)$. At most $\log_2 t$ primes can cause two of them to coalesce after raising to the prime power. Indeed the equivalence relation of having quotient in $\mu_M$ has equal-sized classes by transitivity. Adding a new prime which causes a collision at that prime at least doubles the class size.

Choose $k=W_0^4$ distinct good primes in $[W_0^5,W_0^6]$ avoiding those primes and the divisors of $\ell$. The elementary prime bounds suffice, since $\ell\le2D^2$. Use multiplicity $T=W_0^2$ at the original conjugates and multiplicity one at each set of inverse-Frobenius-conjugated $p$-th powers. The sets for distinct $p$ are disjoint by the different positive heights.

The confluent Vandermonde determinant has size $M=t(T+k)$. At each chosen $p$ its normalized local absolute value gains the factor $p^{-tT}$. For clarity, take the homogeneous polynomial with roots the original conjugate projective points, divide locally by the maximum coefficient, and use the unramified Frobenius congruence of the cyclotomic coefficient field. Evaluating the reduced homogeneous polynomial at the inverse-Frobenius-transformed $p$-th powers vanishes modulo $p$. This proves the bound on the product of the projective differences even when a root is nonintegral.

The archimedean Hadamard bound using divided derivative rows gives

$$
 tT\sum_p\log p
 \le \frac{M+tT^2}{2}\log M+
 M t\left(T+\sum_p p\right)h(\alpha).
$$

Since $\log M\le2W_0$, the displayed choices give (3). In particular, using $\ell/\varphi(\ell)\le4W_0$,

$$
 \ell\max|a_i|\le4D W_0^{11}H_x. \tag{4}
$$

##### The optimality saving

The lattice
$\mathcal R=\{u\in\mathbf Z^m:x^u=1\}$
has rank $m-1$ and covolume $\ell\|a\|_2$ in its real span. This follows by taking the primitive kernel of $a$ and then its index-$\ell$ torsion kernel.

For $m\ge 3$ take the first $m-2$ independent short vectors. Minkowski's second theorem and monotonicity of the successive minima give

$$
 \prod_{i=1}^{m-2}\max(1,\|u_i\|_1)
 \le m^{3m}(\ell\|a\|_2)^{(m-2)/(m-1)}. \tag{5}
$$

The point $x$ is isolated in

$$
 V\cap\{X^{u_i}=1:1\le i\le m-2\}.
$$

A positive-dimensional irreducible through it in this intersection has special dimension at most two, and hence defect at most one. This contradicts strict optimality at the rank-one point. This is the saving of **one complete relation**.

##### The arithmetic elimination cost

Put $U=b+m+100$. Adjoin the auxiliary scalar as one further variable, take its annihilator and two generic combinations of the input equations besides the $m-2$ binomials. These isolate the pair consisting of the point and the scalar. Keep the generic coefficients indeterminate.

At an isolated point the local ring of the torus with the scalar variable is regular. After imposing the independent character equations and a squarefree scalar annihilator, two generic combinations form a system of parameters there. A mixed-degree determinant estimate gives

$$
 D(1+H_x)\le
 U^{100(m+1)}\prod_i\max(1,\|u_i\|_1). \tag{6}
$$

For the degree bookkeeping in (6), let $N=m+1$ be the number of variables, $e_i$ the degrees of the chosen $N$ equations and $l=\max e_i$. Raise equation $i$ to $\lfloor l/e_i\rfloor$. This contributes local multiplicity at least
$l^N/(2^N\prod e_i)$ at every conjugate of the isolated point. Homogenize, perturb by generic degree-$l$ polynomials, and **substitute the projected coordinate before taking the resultant**. There remain $N$ homogeneous variables, so the determinant at degree $N(l-1)+1$ has size at most $(Nl+1)^{N-1}$. Its log coefficient mass, including the powers, is at most $l^N U^{50(m+1)}$. Choose the lowest nonvanishing perturbation coefficient and then a nonzero coefficient of the generic parameters. Local persistence with multiplicity gives the multiplicity just stated at the projected coordinates of all conjugates. The Mahler measure inequality and degree bound give (6), after paying the three bounded-degree equations. Keeping an extra homogenized coordinate in this determinant would lose the needed factor $l$.

Combining (4)–(6) and absorbing $(101+\log(2D))^{11m}$ by a square root of $D(1+H_x)$ gives the intentionally loose bound

$$
 \boxed{D(1+H_x)\le U^{5000(m+1)^2}.} \tag{7}
$$

For $m=1$, a rank-one optimum must itself be an input component. Use ordinary isolation in dimensions at most two. For $m=2$ the list of binomials in (5) is empty.

Counting coefficient vectors of primitive minimal polynomials using (7) supplies, with $B=U^{5000(m+1)^2}$, at most $2^{(B+10)^4m}$ possible point tuples. The same argument bounds their coordinate annihilators. Collect the marked equations using the single-primitive-element construction of E3.

##### Consequences for the archive

Together with §1.2 this handles every optimal $W$ for which the point in its smallest-coset quotient has multiplicative rank at most one. The integer-height reduction proceeds through the projected strata there. A fibre component can be recovered by the bounded-degree vanishing-space test, with the projected point coordinates included among the isolated algebraic parameters.

For completeness, a component of an integer cut is itself accessible without a height theorem for ZP. A degree-$\Delta$ component of a bounded-degree input can be represented by the RREF of its degree-$\Delta$ vanishing space. Impose irreducibility, inclusion and maximality among the bounded-degree candidate sets. There are only finitely many solutions. Elimination and E3 give the individual component, and then any prescribed union of components, with one auxiliary scalar.

The count and integer equation costs in these operations fit

$$
 {\cal E}^{\circ20}((b+s+100)^6)
 <\operatorname{ack}(26,b+s+1).
$$

The first inequality uses the elimination envelope from §1.2 at each of the direction, stratum, projection, isolation, component and union steps. Row seven iterates row six, so the second inequality has large slack even after absorbing the initial polynomial.

Apply this on the full marked torus
$q_i=\exp(4\pi i z_i/N)$.
An overgroup of $N\mathbf Z^r$ acts through a finite kernel together with the torus from $u$. Every lifted component of an optimum is optimal in the full inverse image. Defect is preserved on the full lifts. Descend by selecting the union of the required marked components. This retains the original model and the quantifier over overgroups.

**New arithmetic scope.**

- Every quotient dimension, every integer input whose components have defect at most two. This includes all pure-codimension-at-most-two inputs in the torus.
- In particular **all** `HeightsAtMost` inputs for every translation quotient of dimension at most three. A proper input in dimension three has positive-dimensional components of defect at most two, and isolated components were handled separately.
- With [S3's existing model and `Eqns`](astra63_w20_6subagent_closure_pusher_s1_s6.md#L622), this extends the entire mixed `Models.Heights` conclusion on this family through **corank three**.

The arbitrary-complex-coefficient count in corank three remains open. Equation (7) uses arithmetic coefficients.

#### 1.5 A rational torus for the entire centre

**PROVED-FULL [theorem | unchecked | class]** Let $R$ be a connected reductive rational group, $D=Z(R)$ its full centre, possibly disconnected. Let $V$ be a rational representation with a nondegenerate alternating form $\psi$ of multiplier $\lambda$, and assume a real complex structure $I$ commuting with $D$ makes $\psi(-,I-)$ symmetric positive definite. For the vector group $V$, the $D$ action factors over $\mathbf Q$ through a mixed torus in the exact sense of *Z, lines 662–694* *(pinned Tier-1 external import)*. For a vector group $U$ acted on by $\lambda$, the split one-dimensional torus suffices. The assertion includes $V=0$ by using the trivial action.

Let $E\subset\operatorname{End}_{\mathbf Q}(V)$ be the rational algebra generated by the geometric image of $D$, formed by descent of its linear span. The centre is of multiplicative type. Diagonalization over $\overline{\mathbf Q}$ shows $E$ is commutative étale. The adjoint involution $*$ for $\psi$ preserves $E$ since on central elements it takes $z$ to $\lambda(z)z^{-1}$. Since $E$ commutes with $I$, the same involution is the adjoint for the positive metric. In particular $\mathrm{Tr}_V(xx^*)$ is strictly positive on nonzero real elements of $E_{\mathbf R}$. It follows directly on its real simple factors that $*$ interchanges no two primitive idempotents and acts by complex conjugation on each complex factor. An exchanged idempotent has zero length and a fixed imaginary unit would have negative square norm. Thus the field factors are totally real with trivial involution or CM with conjugation.

Write $V_i$ for a field summand. If the field $E_i$ is totally real, the trace pairing turns the self-adjoint action into a nondegenerate $E_i$-bilinear alternating form. Explicitly, define its value at $v,w$ by pairing against $a\in E_i$ to obtain $\psi(av,w)$. Hence $\dim_{E_i}V_i$ is even. Pair off a basis to extend scalar action to $E_i'=E_i(\sqrt{-1})$, using the rational block $(x,y)\mapsto(-y,x)$ for the imaginary unit. On a CM factor take $E_i'=E_i$. No compatibility between these extra rotations and the derived group is required by the vector-quotient predicate.

Set $E'=\prod E_i'$ and take
$$
 T=\{(t,l)\in\operatorname{Res}_{E'/\mathbf Q}\mathbf G_m\times\mathbf G_m:
 t\bar t=l\,1\}.
$$
Over the algebraic closure one chooses $l$ and one free coordinate per conjugate pair. This proves geometric connectedness. The split subtorus $x\mapsto(x,x^2)$ and the compact-real norm-one torus $\ker l$ multiply onto $T$ with intersection of order two. The action is ordinary scalar multiplication via the extended modules. The rational morphism $D\to T$ is $z\mapsto(\rho(z),\lambda(z))$, using the original algebra in $E'$. It works on all components simultaneously.

In the polarized two-step situation the central vector group and the abelianization are precisely the two targets of *throughU and throughV* *(pinned Tier-1 external import)*. The unipotent radical acts trivially on both. The construction transports across **every** presentation in the definition. In characteristic zero the surjective algebraic maps with specified kernel induce isomorphisms on the respective algebraic quotients, and the injective presentations identify their closed images. Transporting the two rational actions along these isomorphisms supplies the required regularity and Galois compatibility. Thus the finite component of the centre poses no further condition for these polarized actions. The existence, arithmetic comparison and pricing of the entire datum remain separate problems.

#### 1.6 Two split factors force polynomial isogeny uniformity

**PROVED-FULL [implication | unchecked | class]**

This gives a concrete obstruction to a proposal that only estimates degrees of optimum subvarieties.

Take the product of two split modular Lie lattices, the full arithmetic group, $M=3$, $n=s=6$. The level-three product of the [E3 coordinates, lines 200–205](astra63_w20_intake7_batch_e_p1_geometry.md#L200) has four Segre coordinates at weight six. Its missing divisor is cut by the product of the two four-cusp polynomials of bidegree $(4,4)$, hence a degree-four Segre equation. It is an admissible size-six model.

Let a pair of non-CM elliptic curves with invariants $j_1,j_2$ be linked by a cyclic isogeny of degree $N$. Put $d=[\mathbf Q(j_1,j_2):\mathbf Q]$. Their single full arithmetic orbit has at most $288$ marked lifts, including the possible interchange. All lifts are defined over a field of degree at most $288d$ by the two degree-twelve tetrahedral maps and the third roots of unity. Adjoin the permitted $\xi$ if necessary, costing at most $A(6)$. Products of linear equations for the lifts give a cut of degree at most $288$.

A single orbit is optimal in itself. Its least special is the isogeny graph. Since there is no CM, the rational Lie algebra of a marked graph realizing its least special must be the graph of $\operatorname{Ad}_g$ for a primitive integer matrix $g$ of determinant $N$, up to integral transformations and interchange. This follows from the Lie-projection argument and Goursat's lemma.

If there are integral generators of size $B$, select three independent ones and put their two projections into matrices $X,Y$. Then $\operatorname{Ad}_g=YX^{-1}$. Its denominator divides $|\det X|\le6B^3$. Smith reduction of the primitive $g$ gives $\operatorname{diag}(1,N)$. The adjoint matrix in the $H,E,F$ basis has exact denominator $N$. Therefore

$$
 N\le6B^3.
$$

All marked lifts over the two coordinates lie in one field after adjoining a single lift of each coordinate and the tetrahedral constants. The full scalar $ξ$ costs at most its nonzero integer annihilator degree. The literal `AnyModelBounds` clause therefore implies

$$
 \boxed{
 N\le6\left[
 288A(6)C_6(288,1)d
 \right]^{3A(A(6))}.
 }\tag{12}
$$

In particular, it implies **a height-independent polynomial bound for arbitrary cyclic isogeny degrees between non-CM elliptic curves in terms of the field degree of their two $j$-invariants**.

The [Row 28 prime-image clause, lines 101–109](../../statements_only/statements_only/SerreUniformityQuestion.lean#L101) concerns the prime threshold. Even granting it would require controlling the product of the prime powers in an arbitrary cyclic degree to obtain (12). A fixed-field-height isogeny theorem does not supply (12).

This is a necessary consequence of the positive assertion.

#### 1.7 Finite-index comparison for the graded action

**PROVED-FULL [theorem | unchecked | class]** In the [mixed grading](../../statements_only/statements_only/ZilberPinkConjecture.lean#L177-L207) suppose the positive part $\mathfrak n=V\oplus Z$ is nonzero. Use $w$ for the grading element, $B$ for the trace form and $A=\operatorname{ad}J$. Then $Z\ne0$ by polarization. The positive part is the radical of $B$. Indeed positive degrees have zero trace pairing against everything, $B(w,w)=\dim V+4\dim Z$, and on $\mathfrak h=w^\perp\cap\mathfrak l_0$ the form twisted by $1+2A^2$ is definite. Define $\operatorname{ad}x|_Z=2\ell(x)\operatorname{id}$. The central condition gives $B(w,x)=B(w,w)\ell(x)$ by decomposing $x$ along $w$, $\mathfrak h$ and the positive part. Thus every archive automorphism takes $w$ to $w+v+z$ with $v\in V,z\in Z$. Composing with an inner translation recovers a unique automorphism fixing $w$ because $\exp(\operatorname{ad}(v'+z'))w=w-v'-2z'$.

Take the rational algebraic envelope $R$ of the connected Hodge tori over the chosen pure component on the full graded representation,
$$
 h_J(a,b)=a^{\operatorname{ad}(w/2+iJ)}b^{\operatorname{ad}(w/2-iJ)} .
$$
The joint exponents are integral, the characters preserve the bracket, and the scalar on $Z$ is $\lambda=ab$. The diagonal character gives a rational split weight torus. The envelope is connected because the algebraic identity component is rational and already contains all generating tori. The line of $\psi(v,v')=\chi[v,v']$ is preserved with multiplier $\lambda$ for any rational polarizing functional $\chi$, available by openness. The complex structure on $V$ is $I=2A$. Thus the preceding full-centre lemma applies once reductivity is established.

Let $R_1=\ker\lambda$ and let $N$ be the rational normalizer of $R$ in the algebraic group of graded automorphisms fixing $w$ and each element of $Z$. It contains $R_1$. Every rational graded automorphism preserving the chosen component belongs to $N$, since it permutes the generating tori and preserves rational algebraic closure. Use the block positive metric given by $-B(-,(1+2A^2)-)$ on $\mathfrak h$, $\psi(-,I-)$ on $V$, and any positive metrics on the fixed blocks. Put $j=h_J(i,-i)$. It acts as $1+2A^2$ on $\mathfrak h$ and as $-I$ on $V$ in complex-structure notation. For every real $n\in N$ one has
$$
 jnj^{-1}=(n^*)^{-1},\qquad nn^*=[n,j]\in R_1(\mathbf R).
$$
Here $*$ denotes positive-metric adjoint. The first identity follows blockwise since $n$ preserves $B$ and $\psi$. The second uses normalization and the scalar on $Z$. In particular $R_1$ is stable under the positive adjoint. Its unipotent radical has adjoint-stable Lie algebra of nilpotents, which vanishes by taking symmetric and skew parts. This proves reductivity of $R_1$ and then of $R$ using the weight torus. Also the adjoint action of $j$ is Cartan on the multiplier kernel. Any rational compact adjoint factor would see the generating circles trivially since the Cartan involution on such a factor is the identity and the adjoint circle has only weights $0,\pm2$ on the unit circle. For this observation the Lie algebra of $R$ has to have only those circle weights. In the graded automorphism representation, the moving Lie directions generated infinitesimally by $J$ are inner. Indeed every derivation $L$ obeys $[L,\operatorname{ad}J]=\operatorname{ad}(LJ)$ and $LJ$ is in grade zero. There the eigenvalues of $A$ are $0,\pm i$. Any nonzero weight space is consequently inner, proving the weight assertion.

The rational quotient $N/R_1$ has compact image on real points of $N$. In fact $(nn^*)^{1/2}$ lies in $R_1(\mathbf R)$, since all real powers of a positive diagonalizable element in an algebraic subgroup belong to it. To see this, diagonalize the element and evaluate defining polynomials on its integer powers. Vandermonde independence of distinct positive exponential bases extends the vanishing to all real powers. Polar decomposition now represents the quotient image by the compact subgroup $N(\mathbf R)\cap O$.

For an integral automorphism the two coordinates of its translating factor have bounded denominators independent of that element. This follows from the fixed rational grade projections of its value on $w$, and the inner exponential stops at degree two. The graded factor and its inverse also have uniformly bounded denominators, using the integral inverse of the original element. The quotient is affine, and coordinates of the quotient morphism are restrictions of polynomials in the matrix and inverse determinant with fixed rational coefficients. Hence its rational image on all these graded factors is a bounded set with bounded denominators, necessarily finite. Projection to the graded factor is a homomorphism by uniqueness of the translation. Its projected image therefore lies in $R_1$ after passing to finite index.

Finally the translation group and $R_1$ intersect trivially, and both have faithful actions in this representation (the map from translations can be read on $w$). For the rational semidirect product the full integral stabilizer is commensurable with the product of an arithmetic translation lattice and an arithmetic subgroup of $R_1$. One direct proof takes a graded rational lattice commensurable with the given one and uses the polynomial multiplication law to clear the bracket denominators. In this lattice choose a finite-index translation lattice with integral exponentials stable under the integral graded group. For an integral product the graded diagonal blocks are integral and invertible. Dividing them out leaves an integral translation, belonging to a bounded-denominator lattice by evaluation on $w$. Changing commensurable lattices costs finite index by their finite intermediate lattices modulo a common multiple. Real identity components have finite index and preserve the chosen component. This proves arithmetic commensurability. It gives no bound for its index in terms of the archive parameters and does not yet compare the algebraic deck actions.

### S4-R2 · Uniform samples and curve heights

#### 1.1 Row 36 — smaller exact test on curves

**PROVED-FULL [equivalence | unchecked | class]** Classical, without frozen imports.

Use [UniformBombieriLang.lean:66–100](../../statements_only/statements_only/UniformBombieriLang.lean#L66). Keep $B=\operatorname{ack}(23,\sigma+1)$ and put $S=\max(1,\sigma^N)$.

For $\dim X\le1$, testing `Lang` on samples of at most

$$
\boxed{B+1+\binom S2}
$$

points suffices for **all three conclusions at the unchanged $B$**. This replaces the general $\binom{N+B^2}{N}$ test.

**Proof.** The sum of component degrees is at most $S$. An irreducible curve dominates a positive-dimensional general-type variety exactly when its smooth projective normalization has genus at least two. The forward implication follows from Riemann–Hurwitz, the reverse from the identity. Points cannot dominate.

Let $C_1,\ldots,C_r$ be the geometric components of genus at most one. Each is cut out in weight at most its degree, by linear projection and separation. Thus every permitted covering piece is either one of these curves or a singleton.

Partition the arithmetic points into

1. points belonging to no $C_i$,
2. points belonging to exactly one $C_i$,
3. points belonging to at least two $C_i$.

Keep all points of the first kind and one representative for each occupied exclusive class of the second kind. Each requires a distinct covering piece. If this already costs more than $B$, keep any $B+1$ representatives.

Otherwise keep those representatives and all points of the third kind. Bézout bounds the latter by

$$
\sum_{i<j}\deg C_i\deg C_j\le\binom S2.
$$

Any cover of this sample extends to the original set. Replace a singleton used for an exclusive representative by its entire $C_i$. No cardinality or weight increase occurs.

For `Uniform`, the antecedent forces $X$ to be irreducible and, in the present dimensions, a curve of genus at least two. Its allowed Lang pieces are points. Multiply one linear separator per point, avoiding identical vanishing on $X$. `Count` follows from the generic-point argument of [S4:951](astra63_w20_6subagent_closure_pusher_s1_s6.md#L951).

The test transfers to the permitted transcendental bases by the existing constructible specialization argument. The sample field degree stays at most $\sigma$.

In particular this closes the unrestricted cases $N\le1$ and $N=2,\sigma\le3$. In the latter case every curve component has normalization genus at most one, and the whole affine plane has no general-type quotient.

#### 1.2 Row 36 — a bounded field of definition for curve quotients

**PROVED-FULL [theorem | unchecked | class]** Classical.

Let $X/K$ be geometrically integral of degree $\delta$, and let $Y$ be a smooth projective resolution. Suppose $Y_{\bar K}$ has a connected-fibre fibration onto a curve of genus $h\ge2$. Put

$$
q=h^0(Y,\Omega_Y^1),\qquad R=\max(3,\delta^2).
$$

Then the fibration, including a model of its target, descends to some $L/K$ with

$$
\boxed{h\le q\le(\delta-1)(\delta-2)/2,\qquad [L:K]\le R^R.}
$$

Here $K$ has characteristic zero. One can first descend the finite geometric data to a finitely generated field and embed in $\mathbf C$, and use algebraically closed base change for the differential ranks. This removes an unpriced field extension from the curve-quotient approach.

**Proof.** The strict transform of a general complete linear-section curve on a projective closure of $X$ has genus at most the plane genus of degree $\delta$. Restriction of holomorphic one-forms is injective. Indeed for a nonzero one-form $\omega$ and the pullback $H$ of the projective hyperplane class,

$$
\int_Y i\omega\wedge\bar\omega\wedge H^{\dim Y-1}>0.
$$

One can use the pulled-back Fubini–Study form, positive on a dense open. The integral equals the corresponding integral on a general section curve.

On $V=H^0(Y,\Omega_Y^1)$, consider the locus

$$
\mathcal R=\{v:\operatorname{rank}(w\mapsto v\wedge w)\le q-2\}.
$$

It is cut out by minors of degree $q-1$. Castelnuovo–de Franchis identifies its nonzero points with the union of the pullback spaces of connected-fibre pencils of genus at least two.

Distinct such spaces intersect only at zero. A shared nonzero one-form makes the joint map have rank one, and connected fibres identify the two quotient fields. There are countably many possible spaces, since each is the $(1,0)$ part of a rational sub-Hodge structure of $H^1(Y,\mathbf Q)$. Over $\mathbf C$, an irreducible variety cannot be covered by countably many proper closed subvarieties. Each irreducible component of the rank locus must therefore be contained in one pencil space. Since each such space is contained in the rank locus and different spaces meet only at zero, these spaces are precisely the irreducible components of $\mathcal R$.

Bézout bounds their number by $\max(2,q)^q$. The Galois orbit of a chosen pencil has at most that size. Its stabilizer preserves the associated relatively algebraically closed function subfield. Galois descent of this subfield gives the claimed curve and map over $L$.

#### 1.3 Row 36 — a new explicit separator at the printed budget

**PROVED-FULL [theorem | unchecked | class]** Classical.

Continue §1.2, with $[K:\mathbf Q]\le\sigma$, and put

$$
D=\sigma R^R,\qquad
U=4(R+D)^2(5\cdot3^D R+6R).
$$

Assume $h\ge3$ and the differences of the images of the smooth arithmetic sample points generate rank at most $h-3$ in $J(C)(L)$. A sufficient condition is the same rank bound for their Albanese differences on $Y$.

There is a proper separator of degree

$$
\boxed{\delta+\delta^2U.}
$$

**Proof.** Apply Katz–Rabinoff–Zureick-Brown, *Uniform bounds for the number of rational points on curves of small Mordell-Weil rank*, Theorem 5.1 and Definition 4.3, to the image subgroup over a completion above 3. The explicit estimate and its elementary simplification are recorded in [the quantitative report:372–377](astra63_w20_6subagent_quant_threshold_smasher.md#L372). Their bound is at most $U$.

The rational map to the projective curve extends on the smooth locus of $X$, by the extension theorem for maps from smooth varieties to abelian varieties applied to the Abel–Jacobi embedding. A general complete intersection curve bounds the total degree of each reduced fibre meeting this locus by Riemann–Hurwitz, hence by $\delta^2$. Separate each resulting fibre by a polynomial of at most that degree.

For the singular locus, project the projective closure finitely and birationally to a hypersurface of degree at most $\delta$. The map is an isomorphism over the smooth locus of the image, by normality. A nonzero partial derivative of its defining equation therefore gives a proper singular-locus cut of degree at most $\delta-1$. The product proves the bound.

For a component not defined over $K$, take a degree-$\delta$ equation of a distinct conjugate which does not vanish identically on the component. It already kills its $K$-points.

**Consequence for `Lang`.** Let $S_0=\max(1,\sigma^N)$, and recursively use

$$
R_i=\max(3,S_i^2),\quad D_i=\sigma R_i^{R_i},\quad
U_i=4(R_i+D_i)^2(5\cdot3^{D_i}R_i+6R_i),
$$
$$
S_{i+1}=S_i(1+S_i+S_i^2U_i).
$$

If every dominating component encountered in descent either is not $K$-defined or has such a pencil and image-rank bound, this proves all three clauses. Retain non-dominating components and cut the others as above. Bézout gives the recurrence, and dimension drops within $N$ rounds.

Writing $T_j(x)$ for $j$ successive powers of two starting at $x$, the elementary estimates give

$$
S_{i+1}+\sigma+6\le T_4(S_i+\sigma+6),\qquad
S_N<T_{4N+3}(\sigma+5)< B.
$$

Both cardinality and equation weight are paid separately. In particular the family includes products of low-rank hyperbolic curves with affine-space factors in their product presentations.

On curves this leaves a particularly concrete obstruction. Any failing sample must, apart from at most $O(S^2)$ singular and conjugate-intersection points, require a $K$-defined component of genus two or one of genus $h\ge3$ whose sample differences have rank at least $h-2$.

#### 1.5 Rows 06–08 — pricing the curve exceptional sets

**PROVED-FULL [implication | unchecked | class] [trusted_external_import]**

This argument uses the rational `log_radical_bound` at `0a7d702b`, *EffectiveABC.lean:18–28,57–64* *(pinned Tier-1 external import)*. It does not require a numerical bound on the Vojta solver output.

Write $A_j(g)=\operatorname{ack}(j,g+5)$, $d=[F:\mathbf Q]$, $R_F=\log|\operatorname{disc}F|/d$, and $h=\mathrm{logHeight}/d$. Let $t$ denote the selected coordinate on a dimension-one input.

Define $U_v=2^{(v+20)^{20}}$. The following sufficient class includes every $t\in\mathbf Q$ and every $t$ such that $t^m\in\mathbf Q$ for some $m>0$.

> There is a nonconstant rational function $W\in\mathbf Q(T)$, represented by coprime homogeneous integral forms of degree and binary log-mass at most $U_{g+d}=2^{(g+d+20)^{20}}$, with $W(t)\in\mathbf P^1(\mathbf Q)$.

The rational-power assertion follows by taking the Galois closure of $\mathbf Q(t)$. All conjugate ratios are roots of unity in a field of degree at most $d!$. Their common exponent is at most $2(d!)^2$, using $\varphi(m)\ge\sqrt{m/2}$.

For this class the desired dimension-one height alternatives hold **without needing the exceptional alternative** in

* [06 `BombieriLangWith`:138–147](../../statements_only/statements_only/BombieriLangConjecture.lean#L138),
* [07 `LangVojtaWith`:135–164](../../statements_only/statements_only/BombieriLangHeights.lean#L135), [Level and General:311–319](../../statements_only/statements_only/BombieriLangHeights.lean#L311), [log General:354–357](../../statements_only/statements_only/BombieriLangHeights.lean#L354),
* [08 `GeneralOver`:143–152](../../statements_only/statements_only/BombieriLangHypersurface.lean#L143).

Here is the proof, including a quantitative construction of the auxiliary section.

##### A. The curve and the finite set of marks

Work with the smooth projective connected curve $C/\mathbf Q$ associated with the given coordinate field. Include the primitive constant among the coordinates where required. Write

$$
\ell=[\mathbf Q(C):\mathbf Q(t)]\le g^{g+2}.
$$

Let $D$ be the reduced inverse image of the archive boundary, empty in the proper case. The supplied divisorial or logarithmic sections imply positive log-canonical degree on every geometric component. At a boundary DVR write each logarithmic argument as a uniformizer power times a unit. Off the boundary it is a unit. Independent ratios give positive degree. This uses no ordinary-to-log quotient conversion.

Choose primitive irreducible factors $P_i(T,Y_i)$ of the supplied algebraic relations. Their binary log-masses are bounded by $g^2+4g+4$ by the multivariate Mahler factor estimate. The coefficients as polynomials in $Y_i$ have no common algebraic zero in $T$. Consequently, at **every** specialization,

$$
h(y)\le (g+2)\bigl(g h(t)+ (g+3)^2\bigr). \tag{1}
$$

This observation also handles specializations where a leading coefficient vanishes.

Multiply the other coordinates by the product of the leading coefficients and choose an integral primitive generator $z$ by a linear combination with coefficients at most $\ell^2$. Its minimal polynomial $P(T,Z)$ is monic in $Z$. Put $d_0=\max(1,\deg_T P)$.

Recover the individual coordinates as $V_i(t,z)/\Lambda(t)$ by solving the trace pairing in the power basis. The denominator can include the product of leading coefficients and $\operatorname{disc}_Z P$.

All these polynomials have degree and binary log-mass below $U_g$. The dependence on the number of equations is harmless. At most $g+2$ coordinate relations enter the primitive generator. The product of their leading coefficients has degree at most $g(g+2)$, and scaling makes each coordinate integral over $\mathbf Z[T]$. For a projective point first divide by the nonzero chart coordinate. In the affine specialization the leading coordinate remains one by its integral relation. One way to see this is to bound the scaled integral roots on $|T|=1$ by the monic root estimate, bound their pole orders at infinity by the coefficient degrees, and use the symmetric functions and the $\ell$-by-$\ell$ trace determinants. This costs polynomial expressions in $g,\ell$ in logarithmic size.

Take a Galois-stable set $\Sigma$ containing $0,1,\infty$, the zeros of $\Lambda$, the branch values of $t$, and $t(D)$. The latter are obtained from the resultant of $P$ and any generically nonvanishing boundary equation evaluated on the $V_i$. Put $s=|\Sigma|$. The same $U_g$ bounds these data, with ample slack.

Away from $\Sigma$, the specialized tuple lifts to the normalization over the original point field. At $\Sigma$ use (1) and the univariate coefficient bound directly. In particular this separate case includes points actually on the boundary. No use of a truncated count with infinite support is needed.

##### B. The missing unit of degree

Put $S=t^{-1}\Sigma$ on the geometric normalization. Riemann–Hurwitz gives

$$
|S\setminus D|
=\ell(s-2)-\deg(K_C+D)
\le\ell(s-2)-1. \tag{2}
$$

This strict saving is the essential point.

Let

$$
M=2\ell(\ell d_0+2),\qquad
b=M(s-2)-M/(2\ell).
$$

Using the monomials $t^a z^j$ with $0\le j<\ell$ and $0\le a\le b-jd_0$, seek a nonzero integral polynomial $G(t,z)$ whose associated section of $b\,t^*\infty$ vanishes to order at least $M$ on $S\setminus D$.

The dimension of the available space is

$$
\ell(b+1)-d_0\ell(\ell-1)/2
> M\bigl(\ell(s-2)-1\bigr).
$$

The conditions are Galois stable. To keep the size bound, take maximal minors of a full-rank subsystem over the common coefficient field of the jets and normalize each row of the reduced matrix by its pivot minor. Uniqueness of reduced echelon form gives rational entries. Setting one free coordinate to one, the others to zero, then clearing denominators supplies $G$.

For clarity, the required coefficient and bad-prime bounds can be obtained by the following finite jet construction. The expansion at infinity uses a different integral generator. The calculation below keeps that change in both the section and its norm.

* At a finite mark $\alpha$ use $T=\alpha+u^e$ on a branch of index $e$. At infinity use $1/T=u^e$ and replace $z$ by $T^{-d_0}z$.
* The transformed polynomial is monic. Its discriminant bounds the orders of pairwise differences and of the derivative at any root. Computing through $J=U_g^6$ coefficients suffices for these orders, the $M$-jet conditions, and the leading normalized projective coordinates.
* At coefficient $k$, substitute the earlier truncation plus $Xu^k$ into the polynomial and take its first nonzero coefficient as a polynomial in $X$. The actual coefficient is a root. Its degree is at most $\ell$, and its height is bounded by $U_g^{30}(1+h(\alpha)+\sum_{j<k}h(c_j))$. Beyond the derivative order the implicit-function recursion gives integral coefficients at primes where the leading derivative coefficient is a unit.
* Exclude the primes of the finite coefficient fields at which the selected leading terms, distinct-branch differences, denominators, or ramification indices fail to be units. The degree-height recurrence and determinant expansion bound both the sum of logarithms of the underlying rational primes and the log-mass of $G$ by $2^{U_g^{60}}$.

More precisely, the unscaled pole orders of the individual $V_i/\Lambda$ are bounded by the degrees of their norms plus the pole bound at infinity. For a vanishing coordinate one may omit that coordinate from the minimum. On a branch after the stated rescaling the derivative order is at most the substituted discriminant order. Once the initial expansion is known past twice this order, division by its leading coefficient determines all subsequent coefficients integrally outside the excluded set. The exclusion costs are additive over individual algebraic numbers by the product formula. Each one uses at most $J$ successive extensions of degree $\le\ell$ over the field of the mark. A product of the degrees of the fields of all the jets would be unnecessary. A determinant of order $r$ has height bounded by the sum of the heights of all its entries plus $\log(r!)$. These estimates, with $s,\ell,d_0\le U_g$ and $J=U_g^6$, fit the displayed envelope.

At a remaining finite place reducing to a mark, the branch parameter has positive **integral** valuation after unramified extension. Indeed inertia acts on $u$ by an $e$-th root of unity. After unramified extension all the initial coefficients and all $e$-th roots of unity are available. Distinct parameters differing by such a root give distinct expansions because $T,z$ generate the function field. The leading coefficients of differences are units, so fixing the specialized $z$ forces inertia to fix $u$. The branch index therefore divides the order of the base parameter.

A branch in $D$ gives an archive contact by the normalized leading projective coordinates. On every other branch the normalized section $G$ has valuation at least $M$. Normalization means multiplying by $T^{-b}$ at infinity and by one on a finite integral chart. For a term $T^a z^j$ this inserts the nonnegative remaining exponent $b-a-jd_0$ in the infinity parameter $1/T$. At all places the upper bound on $|G|_v/\max(1,|T|_v)^b$ follows by bounding $|z|_v/\max(1,|T|_v)^{d_0}$ from the monic equation. Summing the logarithms proves the asserted total cost.

Let $N_\Sigma(t)$ and $N_D(P)$ be the normalized truncated counts in $F$. The product formula and the monic root bound now give

$$
N_\Sigma(t)
\le N_D(P)+\left(s-2-\frac1{2\ell}\right)h(t)+C_g. \tag{3}
$$

Here $C_g$ is bounded by the preceding jet and determinant costs. If $G(P)=0$, use the nonzero resultant $\operatorname{Res}_Z(P,G)$ and (1) instead. Thus no uncontrolled exceptional point remains.

##### C. Explicit rational abc gives the opposite inequality

Start with $W$, and postcompose by a rational Belyi polynomial carrying the images of $\Sigma$ and all branch values of $W$ into $0,1,\infty$. The elementary decreasing-mark construction is given in [the degree-17 report:111–117](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L111).

Write $\beta$ for the resulting rational function and $m=\deg\beta$. Its three special fibres have $m+2$ distinct points, including $\Sigma$. The remaining $m+2-s$ points cost at most $(m+2-s)h(t)$ plus the coefficient height of their squarefree equation.

The rational number $\beta(t)$ satisfies

$$
h(\beta(t))\ge m h(t)-C_\beta
$$

by the homogeneous Sylvester identity. In transporting its rational radical to $F$, the missing local mass is at most $R_F$ by the different inequality.

Outside the primes dividing resultants or denominators of the reduced fibres, every hit reduces into one of the marked points or one of the other preimages. Over a rational prime the normalized sum of weights of primes above it is $\sum f_v\log p/d$. The deficit from $\log p$ is $\sum(e_v-1)f_v\log p/d$, bounded by the different contribution. Use the imported rational logarithmic radical theorem on a primitive triple obtained by changing signs and permuting its entries, with

$$
\eta=\frac1{4\ell m}.
$$

Below its explicit threshold absorb the height into the additive term. Above it the inequality gives

$$
\left(s-2-\frac1{4\ell}\right)h(t)
\le N_\Sigma(t)+R_F+C_{g,d}. \tag{4}
$$

If $\beta(t)$ is $0,1,\infty$, its defining equation directly bounds $h(t)$.

Subtract (3) from (4). The saving survives, giving

$$
\boxed{h(t)\le4\ell\bigl(N_D(P)+R_F+C_{g,d}+C_g\bigr).} \tag{5}
$$

By (1), the coefficient of the actual archive count is at most $4\ell g(g+2)$. In particular it is independent of the point field degree.

##### D. The printed budgets

For an explicit loose envelope, let $v=g+d$. The Belyi construction begins with at most $3U_v$ marks of height polynomial in $U_v$. The nonrational step strictly decreases their nonrational count. The rational step decreases the total number remaining. Each step sends a degree and log-height envelope $H$ to at most $2^{2^H}$ once initialized above the elementary preprocessing costs.

The radical threshold is

$$
2^{(2^{(2^{\lceil64000/\eta\rceil})^{50}})^3}.
$$

The jet bounds, resultants, Belyi composition and this threshold therefore fit the loose envelope $T_{32U_v}(U_v)$, including the polynomial factors in (1) and (5). The Ackermann successor identity gives

$$
T_{32U_v}(U_v)<\operatorname{ack}(5,v+5)<A_{17}(v).
$$

For example $\operatorname{ack}(5,v+4)\ge\operatorname{ack}(4,v+4)>64U_v$, leaving enough tower iterations for this comparison.

Thus (5) pays normalized row 17. For raw row 19 multiply by $d$. The normalized count becomes the raw count, and $d(1+R_F)=d+\log|\operatorname{disc}F|$ fits the additive row-19 allowance. The row-08 `GeneralOver` shift has further slack.

The argument never charges a different input size to the row-17 coefficient.

#### 1.6 Consequences for Special and the simultaneous cuts

**PROVED-FULL [implication | unchecked | class]**

In either `Special` clause of row 07, suppose the system of all $g$-bounded relations through $y$, on the chart $y_0=1$, has a rational irreducible component through $y$ of dimension at most one. Suppose all coordinate values satisfy the rationalization condition of §1.5, which in particular holds for rational tuples.

Use the component bound $C(g)=2^{(g+3)^4}$ from [Closer 1:48–64](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L48).

* A zero-dimensional component gives the direct height estimate.
* A positive-dimensional component failing the relevant ordinary or logarithmic general-type predicate supplies the required `Site`, retaining every initial relation.
* A curve satisfying the relevant general-type predicate gives the height answer by §1.5 at size $C(g)$, inside both printed row-21 allowances.

For row 08, both [OneHypersurface clauses:124–165](../../statements_only/statements_only/BombieriLangHypersurface.lean#L124) now follow on curves whenever all points in the box have the rationalization property. In particular **every $d=1$ box is covered**, uniformly in $g,D$.

Use the chart factor and the homogenized primitive minimal polynomials of the chosen ratio, with exactly the two mass budgets of [S4:957–959](astra63_w20_6subagent_closure_pusher_s1_s6.md#L957). The extra factor $d$ in the low-height exponent is used only in the normalized forms case. If either ceiling is zero, take one.

#### 1.7 A fixed tolerance on the three-marked line suffices for a geometric class over all fields

**PROVED-FULL [implication | unchecked | class].** Consider the following additional hypothesis, denoted by P48. For every number field $F$ of degree $d$ and $x\in F\setminus\{0,1\}$,
$$
 \frac{47}{48}h(x)\le N_{0,1,\infty}(x)+
 L_d(1+R_F),\qquad L_d=T_8(10^{40})(2d)^{1000}.
$$
This is the [fixed tolerance in (8)](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L337-L345), with the field quantifier from [the proposed proof](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L381-L400) at `d67ac96`. That proof uses additional [trusted_external_import | openai/math@0a7d702b | W, VJ and AC paper lemmas] at the linked locators. P48 itself remains a separate, unchecked mathematical premise in this report. The frozen comparator declarations leave the [constant unpriced](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L1454-L1457).

In §1.5 let $k=\deg(K_C+D)$, summed over geometric components. Take $W(T)=T$ and suppose that the auxiliary map $\beta$ of degree $m$ can be chosen within the §1.5D size envelope with
$$
                           \ell m<48k. \tag{6}
$$
Then P48 gives the pointwise conclusions of §1.5 for **every** $F$ and the simultaneous proper-curve cuts of §1.6 for **every** box, with the same printed budgets. Here it suffices that $\Sigma$ contains $0,1,\infty$, the branch values and $t(D)$. A zero of $\Lambda$ away from these marks gives a direct height bound for a point with that exact $t$-coordinate. For all other specializations it does not obstruct lifting the point in characteristic zero. The local jet argument is needed only at reductions into $\Sigma$. Denominators vanishing at a mark are already treated by the normalized leading coefficients of §1.5B.

Indeed put
$$
 M=96\ell(\ell d_0+2),\qquad b=M\left(s-2-\frac m{48}-\frac1{96\ell}\right).
$$
These are integers. Since $k\le\ell(s-2)$ and $48k-\ell m\ge1$, one has $m<48(s-2)$ and $b\ge M/(96\ell)=\ell d_0+2$. The dimension excess over the $M|S\setminus D|$ jet conditions is
$$
 M(k-\ell m/48-1/96)+\ell-d_0\ell(\ell-1)/2
 \ \ge\ M/96+\ell-d_0\ell(\ell-1)/2>0 .
$$
All jet orders and determinant sizes still fit §1.5B. Replacing the coefficient in (3) by $b/M$ and applying P48 to $\beta(t)$ now gives
$$
 (s-2-m/48)h(t)\le N_\Sigma(t)+L_d(1+R_F)+C_\beta',
$$
since the surplus fibres still cost $(m+2-s)h(t)$ plus their coefficient error. The count is already in $F$. Subtraction leaves $h(t)/(96\ell)$ on the left. The coefficient of the boundary count after (1) is at most $96\ell g(g+2)$, independent of $d$. The extra $L_d$ and the conversion to raw heights both fit the additive envelope of §1.5D. The exceptional resultant and the three exact fibres are handled as there.

For example, suppose $t$ itself branches only over $0,1,\infty$, the boundary maps there, and each point over the respective marks has index at least $2,3,7$. Take $\beta$ to be the identity. Riemann–Hurwitz gives $k/\ell\ge1-1/2-1/3-1/7=1/42>1/48$. In the proper case this includes compact full-level modular curves of level $N\ge7$ with selected coordinate $j/1728$ and the supplied archive data, by the respective indices $3,2,N$ at $0,1,\infty$ after interchanging the first two marks. The strict inequality in (6) is essential to this subtraction. No bound for arbitrary Belyi degrees follows from a fixed tolerance.

### S5-R2 · The rational count, fixed torsion and residual images

#### 1.1 Bridge B — the exact rank-zero specialization

**PROVED-FULL [implication | unchecked | universal]**

Write $D=[K:\mathbb Q]$, $a=\dim A$, $D\le d,\ a\le g$, and $C_g=\operatorname{ack}(6,g+9)$.

The [proposed Bridge B](fable52_w21_pro_fleet_replan_alpha_lock_launch_sheet.md#L98-L104) uses the following matching data.

- Both ground fields are intermediate fields of the same algebraic closure of $\mathbb Q$. Both use `finrank ℚ K`, without an additional normal-closure degree.
- The proper geometrically integral group scheme in Torsion is the same underlying object as Lang–Silverman's `toOver` with its group structure. In characteristic zero this is an abelian variety. The displayed Krull dimensions agree.
- The rational points agree after the `Additive` wrapper. Finite multiplicative order becomes finite additive order.

Compare [Torsion 13–31, 82–86](../../statements_only/statements_only/TorsionConjecture.lean#L13), [Lang–Silverman 105–149](../../statements_only/statements_only/LangSilvermanConjecture.lean#L105), [300–330](../../statements_only/statements_only/LangSilvermanConjecture.lean#L300).

Choose a projective embedding over $K$, with the standard coordinate charts and ratios satisfying `Embedding`. Existence follows from projectivity of abelian varieties. A symmetric very ample line can be obtained by tensoring a sufficiently ample line with its inverse-map pullback. No principal polarization, polarization-degree bound, extension of $K$, Néron model, regular top-form choice or `Below` witness is required.

Indeed, for **any** admissible embedding $c$ and torsion point $P$, the sequence $nP$ has finite range. Consequently $c.\mathrm{height}(nP)/n^2\to0$. This proves the literal `canon P = 0` without a height-comparison theorem.

Take $\Gamma=A(K)_{\rm tors}$. It is an additive subgroup of $\mathbb Z$-rank zero since every element is annihilated by a nonzero integer. The `HeightGap` counting clause at the natural numbers $r=T=0$ therefore reads

$$
\#A(K)_{\rm tors}
\le B\bigl(\lfloor\sqrt{B\cdot0}\rfloor+1\bigr)^0=B.
$$

This works directly with `encard`, without an antecedent requiring torsion finiteness. Dimension zero gives the singleton. Degree bound zero admits no number-field input.

**The constant comparison is a substantive restriction.** [Lang–Silverman 352–359](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352) supplies $B=(2D)^{\operatorname{ack}(32,a)}$. [Torsion 43](../../statements_only/statements_only/TorsionConjecture.lean#L43) requires $(C_gd)^{C_g}$.

Already $D=d=1,\ a=g\ge1$ defeats the numerical comparison, since

$$
\operatorname{ack}(32,g)
\ge\operatorname{ack}(6,g+26)
>\operatorname{ack}(5,C_g)>C_g\log_2 C_g.
$$

An independently established count with $B=(2D)^{b(a)}$, $b(a)\le C_g$, does meet the target. For example, the [all-CM count](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L9-L29) has exponent $2\,684\,354\,560a^{10}$ and fits. When invoking that result here, include G for the C10 bound as in §1.3. For every other class this implication takes the actual counting bound as input and retains each of its hypotheses. It suffices to compare $b(a)$ with $C_g$, since $2D\le C_gd$. In particular the same comparison works for a bound $b(a)\le 2^{1000(a+1)^{100}}$ by row-four growth. No further premise on generation is required.

#### 1.2 The fixed field and real-place exclusion

**PROVED-FULL [theorem | unchecked | class]**

Write $M=\mathbb Q^{\rm tr}(i)$. Fix complex conjugation $c$. The archive's `IsCM x` says exactly that $c\sigma x=\sigma cx$ for every $\sigma\in G_{\mathbb Q}$. The two coordinates $(x+cx)/2,(x-cx)/(2i)$ are then totally real. The converse follows by applying every embedding to these coordinates.

Roots of unity satisfy this commutation identity since all embeddings act by powering. On any totally real field every embedding is real, and on a CM field every embedding intertwines the intrinsic CM involution. This proves the field identification, `CMFieldProperties`, and by Galois descent

$$
\{P\text{ in the first count of TorsionCM}\}=A(KM)_{\rm tors}.
$$

The second count injects into the first. See [Torsion 59–86](../../statements_only/statements_only/TorsionConjecture.lean#L59) and [Frontier 13, 45–53](../../attacks/wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md#L45).

If $K$ admits a real embedding, choose $c\in G_K$. For odd $p$, in a $c$-eigenbasis the matrix of $c$ is $\operatorname{diag}(1,-1)$. Commutators with elementary unipotents give

$$
[c,U(t)]=U(-2t),\qquad [c,L(t)]=L(-2t).
$$

Both commutators fix $KM$. Thus residual SL implies that $G_{KM}$ contains SL and has no nonzero fixed vector. This holds at $p=5,7$, where the respective multipliers are $3,5$. It excludes the entire corresponding primary group by multiplication down to order $p$.

The same argument needs no determinant surjectivity. It applies at ramified primes in the SL clause.

#### 1.3 New all-CM estimate via the conjugation graph

**PROVED-FULL [implication | unchecked | class]**

Grant `[trusted_external_import] GRH.generalized_riemann_hypothesis`, comparator lines 81–84, for primitive imaginary quadratic characters. Use the explicit payment of C10 in [Closer 2 R2, 46–55](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L46).

For every $A/K$ all of whose geometric simple factors are CM, the bound is

$$
\boxed{\#A(KM)_{\rm tors}\le (2D)^{2^{25}g^7}.}
$$

This improves the exponent $2^{29}g^9$ in [Closer 2 R2 C1, 525–553](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L525). The proof bypasses anti-reflex rank and local unit computations.

**Proof.** Set $U=(2D)^{2^{24}g^7}$. Define the geometric endomorphisms over $F/K$ of degree at most $3^{4g^4}$, by the rank bound for the CM endomorphism lattice and reduction modulo three. Use the maximal-order sources

$$
X=\prod_i X_i^{m_i},\qquad
X_i(\mathbb C)=\mathbb C^{a_i}/\Phi_i(O_i)
$$

constructed over $F$ from the corner idempotents and maximal-order saturation in [ee7233d, 215–252, 260–264](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L215).

The discriminant estimate (15) can be used with its dimension parameter $a_i$ and numerical envelope

$$
2D_{*,i}=(2D)^{(g/a_i)^4}.
$$

Its degree hypothesis holds because $[F:\mathbb Q]\le(2D)^{8g^4}$. Consequently

$$
\prod_i\Delta_i^{m_i}
\le(2D)^{2^{24}g^4\sum_i m_i a_i^3}\le U.
$$

Use the original dimension-$g$ estimate for the heights. In this section (13) means $b(Y/k)=((14a)^{64a^2}d_0\max(1,h_{\rm st}(Y),\log d_0)^2)^{1024a^3}$ for $a=\dim Y$, $d_0=[k:\mathbf Q]$, in the normalization of Gaudron–Rémond, *Polarisations et isogénies*, Theorems 1.1 and 1.4. The Gaudron–Rémond isogeny bound (13) gives an $F$-isogeny $A\to X$ of degree at most $U^{1/16}$.

Put $L=Fc(F)$, $B=X\times X^c$. For every $n$, let $T=X(FM)[n]$ and

$$
\Gamma=\{(P,cP):P\in T\}\subset B[n].
$$

For $\sigma\in G_L$, $c\sigma=\sigma c$ on $FM$, by checking the two generating fields. Thus $\Gamma$ is $G_L$-stable even if $F$ is totally imaginary.

Let $q:B\to B/\Gamma$ be the quotient, choose a return isogeny $f:B/\Gamma\to B$ of degree $\le b(B/L)$, and put $w=fq$. Every integral central endomorphism $z$ of $B_{\overline{\mathbb Q}}$ commutes with $w$. Therefore

$$
\Gamma+\sum_z z\Gamma\subseteq\ker w,\qquad
\left|(\Gamma+\sum_z z\Gamma)/\Gamma\right|\le b(B/L).
$$

Here the conjugate lattice of $\Phi_i(O_i)$ is the same lattice because $O_i$ is conjugation invariant. In these complex coordinates a central scalar $\alpha\in O_i$ acts as $\alpha$ on both copies of the isotypic block, while $c\alpha=\bar\alpha c$. The projection $(P,Q)\mapsto Q-cP$ consequently gives

$$
\prod_i |I_iT_i|\le b(B/L),
\qquad
I_i=(\alpha-\bar\alpha:\alpha\in O_i),
$$

where $T_i=X_i(FM)[n]^{m_i}$. This is legitimate because the endomorphisms are defined over $F$, hence each $T_i$ is an $O_i$-module.

Locally the quadratic extension $O_i/O_i^+$ has a basis $1,\theta$ over the local base DVR, including in the split case. Its different is generated by $\theta-\bar\theta$. Thus $I_i$ is the relative different, of absolute norm $\Delta_i/\Delta_{i,+}^2\le\Delta_i$. Each single-copy finite torsion module is locally cyclic inside $O_i/nO_i$. Hence

$$
|T_i/I_iT_i|\le\Delta_i^{m_i}.
$$

Finally $[L:\mathbb Q]\le(2D)^{16g^4}$, $\dim B\le2g$, and $h_{\rm st}(B)\le2g\,2^{150g^2}\log_2(2D)^3$. Substitution into (13) gives

$$
\log_2 b(B/L)
\le8192(1280+16+304+6)g^7\log_2(2D)
<\tfrac78\log_2 U.
$$

Multiplying the initial isogeny degree, return degree and different contribution gives $U^{1/16+7/8+1}\le U^2$, uniformly in $n$. Every finite subgroup fits some $n$, proving the asserted bound. ∎

The numerical exponent is absorbed already by the fourth Ackermann row. This gives both literal counts with arbitrary orders, mixed kernels, twists, and multiplicities. It remains a class result.

The reverse isogeny used here is one of the two directions in [Gaudron–Rémond as quoted with (13)](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L215-L222). No scalar-composite hypothesis is needed.

#### 1.4 New arbitrary-dimensional bound with stable height

**PROVED-FULL [theorem | unchecked | universal]**

Let $a=\dim A\ge1,\ H=\max(1,h_{\rm st}(A))$, in the original stable normalization. The bound is

$$
\boxed{\#A(KM)_{\rm tors}\le (2DH)^{(32a)^{15}}.}
$$

This includes arbitrary endomorphism algebras and totally imaginary fields.

**Proof.** Take Zarhin's principally polarized $Z=(A\times A^\vee)^4$ and $B=Z\times Z^c$ over $L=Kc(K)$. Put $m=32a=\operatorname{rank}H_1(B,\mathbb Z)$, $R=(2DH)^{m^{10}}$. Let $S$ be the anti-complex-linear involution swapping the two conjugate coordinates. It is an isometry for the product metric.

For a finite subgroup $T=A(KM)[n]$ embedded in $Z$, the graph $\Gamma=\{(x,cx)\}$ is $G_L$-stable as above. Form $w=fq$ with $\deg f=r\le R$ using (13). The subgroup $\ker w/\Gamma$ has order $r$.

Let $\Lambda=H_1(B,\mathbb Z)$. Its principal-polarization covolume is one. On $B=Z\times Z^c$ the swapped involution is integral on periods, and the graph uses only the embedded copy of $T$. The matrix lemma gives minimum period length at least $R^{-1}$ at the chosen embedding. Minkowski supplies independent periods $\lambda_1,\ldots,\lambda_m$ of lengths $\le R^{2m}$. Let $s$ be their lattice index.

In $B^m$, take the smallest abelian subvariety $Y$ whose tangent contains $\Omega=(\lambda_i)$. Put $y=\dim Y\le m^2/2$. For every period tuple $u=(u_i)$ of $Y$ let $T_u$ denote the rational operator sending $\lambda_i\mapsto u_i$. Then

$$
sT_u\in\operatorname{End}_{\mathbb Z}\Lambda,\qquad T_uw=wT_u.
$$

For the second identity write each $w\lambda_j$ as a rational linear combination of the $\lambda_i$, and clear denominators. The resulting homomorphism $B^m\to B$ kills $\Omega$ on tangent spaces. Minimality of $Y$ forces the identical relation on every tuple in $Y$.

The following generous bounds suffice. $Y$ is defined over the field of definition of the endomorphisms of $B$, using rational idempotents, of absolute degree $\le R$. For $V=\deg Y$ in the product polarization, the complementary-subvariety addition isogeny, of degree at most $V^2$, Bost's lower bound and stable isogeny comparison give $h_{\rm st}(Y)\le R+\log V$, increasing the constant inside $R$ by the available slack. A doubled polarization, if necessary to obtain a ground line bundle, costs only the corresponding factor two in the norm.

Gaudron–Rémond's period theorem 1.3 applied to $Y,\Omega$ gives

$$
V^{1/y}\le R^{6m}(R+\log V).
$$

Indeed $\|\Omega\|^2\le R^{5m}$, and the coefficient $195y^{2y+9}$, field degree and logarithmic maximum fit the displayed allowance. With $x=V^{1/y}$, use $1+\log x\le2\sqrt x$ to obtain $V\le R^{7m^3}$. The saturated period lattice of $Y$ has minimum at least $R^{-1}$. Minkowski now supplies $2y$ independent period tuples $u_j$ of length $\le R^{8m^3}$. Cramer's rule gives $\|sT_{u_j}\|\le R^{9m^3}$.

For any integral operator $T'=sT_u$ so obtained, $T'\Gamma\subseteq\ker w$. Thus $r(1-S)T'$ kills $\Gamma$. Write $\eta(z)=(z,cz)$ and use the first projection $\pi_1$. The determinant polynomial

$$
\det\!\left(\pi_1(1-S)\sum_j t_j sT_{u_j}\eta\right)
$$

is nonzero. Indeed the real span of the tuples contains $J\Omega$, where $J$ is the complex structure. This specialization gives $2sJ_Z$, invertible because $SJ=-JS$.

The determinant has degree $m/2$. The integer grid $0,\ldots,m/2$ therefore gives a nonzero value. Multiplying the corresponding operator by $r$ gives an integral endomorphism of the underlying real period lattice of $Z$, of norm $\le R^{10m^3}$, killing $T$. Its kernel on the real torus has order its absolute determinant. Consequently

$$
|T|\le R^{5m^4}\le(2DH)^{m^{15}}.
$$

Again this is uniform in $n$. ∎

For the period minimum use the classical matrix lemma in the weak form $\mathrm{mean}_\sigma\,\rho_\sigma^{-2}\le 100(m+1)^2\max(1,h_{\rm st}(B),\log\deg B)$, so taking a single embedding costs at most its field degree. See [stable normalization and Bost 202–221](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L202).

The precise classical input is [Gaudron–Rémond, period theorem 1.3 and §6.10.2](https://arxiv.org/abs/1105.1230v1), in the case where the period generates the whole polarized variety. For dimension $y$ over degree $d_0$, use
$$
(\deg_L Y)^{1/y}\le195 y^{2y+9} d_0\|\Omega\|_L^2
\max(1,h_{\rm st}(Y),\log(d_0\|\Omega\|_L^2)).
$$
Here $Y$ means the minimal period subvariety with the restricted polarization. The period metric is the one from the Riemann form. Confirmation of this normalization and of the comparison to the matrix lemma remains a review priority.

**Printed consequence.** Every input satisfying

$$
(32a)^{15}\log(2DH)\le C_g\log(C_gd)
$$

satisfies both counts for those parameters. In particular this handles $H\le (2D)^{\lfloor C_g/(32g)^{15}\rfloor-1}$. The remaining unrestricted height range is genuine.

#### 1.5 Elliptic specialization and Serre from one additive order

**PROVED-FULL [theorem | unchecked | class]**

For non-CM $E/K$ put $J_E=1+h(j(E))+\log(2D)$. Classical period estimates give

$$
\boxed{\#E(KM)_{\rm tors}\le 2^{120}D^4J_E^2.}
$$

For a Borel or Cartan-normalizer exceptional prime, respectively,

$$
\boxed{\sqrt p\le2^{33}D J_E,\qquad p\le2^{33}D J_E.}
$$

They include ramified $p$.

Here is the common estimate. For $s=1,2$ pairwise geometrically nonisogenous non-CM elliptics over a field of degree $d'$, let $I$ be the index of the additive span of their simultaneous Galois matrices modulo $n$ inside the product matrix algebra. Set $a'=2s,\ T=1+\max h(j_i)$. Using the two-column period cover detailed below and retaining the linear field factor gives

$$
x=I^{1/a'}\le
195(a')^{2a'+9}6s\,d'
\max(1,4sT+s\log x,\log(12s(d')^2T)).
$$

For $s=1,2$ this is at most $C(T+\log d'+\log x)$, with $C=2^{26}d',2^{49}d'$, respectively. Applying $\log(x/C)\le x/(2C)$ yields

$$
x\le2C(T+\log d'+\log C).
$$

For the torsion assertion take $T_0=E(KM)[n]$.

* If $E$ and $E^c$ are geometrically nonisogenous, over $Kc(K)$ every simultaneous pair of matrices satisfies $V(cx)=cUx$ for $x\in T_0$. Restriction of a two-row matrix to $cT_0$ has exactly $|T_0|^2$ possible values by Smith form. Thus $I\ge |T_0|^2$.

* Otherwise define a primitive isogeny $\phi:E^c\to E$ over an extension of $Kc(K)$ of degree at most two. On homology $A=\phi c$ is an integral trace-zero matrix, primitive at every prime. The joint relation becomes $[A,U]T_0=0$. At each prime write $T_0$ in elementary-divisor coordinates of orders $p^b,p^a$, $b\ge a$, and $A=\left(\begin{smallmatrix}r&s\\t&-r\end{smallmatrix}\right)$. For $U=\left(\begin{smallmatrix}u&v\\w&z\end{smallmatrix}\right)$, the constraints on the entries $sw-tv,\ 2rv+s(z-u),\ t(u-z)-2rw$ have index at least $p^{a+b}$ when $s$ or $t$ is a unit, and at least $p^{a+b}/4$ when $r$ is a unit, with the loss confined to 2. Hence $I\ge|T_0|/4$.

The two estimates with $d'\le2D^2$ prove the claimed bound. To see the field dependence, take two period columns per curve. The inverse image of the additive order modulo $n$ contains $n$ times the period lattice and gives an isogenous cover of index $I$ since the order is stable under simultaneous left multiplication. The identity column tuple is a period generating the cover by non-CM and pairwise nonisogeny. In reduced bases of ratios $\tau_i$ put $Y_0=2d'T$, $y_i=\Im\tau_i$. Polarize the two copies by the ceilings of $Y_0 y_i,Y_0/y_i$. Then $\|\Omega\|^2\le6sY_0$, the degree is at least $IY_0^{2s}$ and stable height at most $4sT+\frac12\log I$. Substituting in the preceding period theorem gives the asserted starting inequality.

For Serre, a stable line puts the additive span in a three-dimensional algebra modulo $p$, giving $I\ge p$. A Cartan normalizer becomes a Cartan over degree at most two, giving $I\ge p^2$. Use the one-curve estimate. Dickson and Etropolski remove the other projective exceptions in the printed ranges.

#### 1.6 A single eightfold count for elliptic torsion and Serre

**PROVED-FULL [implication | unchecked | class]**

Let $U_8(B)$ bound the number of principally polarized eightfolds with symplectic full level 97 over any **one** field of degree at most $B$ containing the chosen root of unity. It is enough to bound the indicated isogeny classes. Qualitative finiteness of a uniform count uses the additional weak Bombieri–Lang input as in [Closer 2 R2 U1, 367–373](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L367). The inequalities below are independent of that existence argument.

For non-CM elliptics the bound is

$$
\boxed{\#E(KM)_{\rm tors}\le 2^{64}\sqrt{U_8(97^{16}D^2)}.}
$$

For every exceptional prime $p>97,\ p>15D+1$, writing $G=|\mathrm{GL}_2(\mathbb F_{97})|$,

$$
\boxed{\begin{array}{ll}
p^8\le4U_8(2GD)&\text{Borel or split normalizer},\\
p^{16}\le2U_8(2GD)&\text{nonsplit normalizer}.
\end{array}}
$$

These improve the powers of the moduli count in [U4, 430–442](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L430).

**Cyclic isogeny construction.** Let $C\subset E[t]$ be a stable cyclic subgroup of order $t$, generated by $w$. For a primitive totally isotropic rank-two summand $W\subset(\mathbb Z/t)^8$ of the dot form use the self-dual lattice

$$
\Lambda_W=\Lambda_0+t^{-1}\widetilde W\otimes w,\qquad
\Lambda_0=\{x\in\Lambda^8:\langle x,W\otimes w\rangle=0\bmod t\}.
$$

Here $w$ also denotes an integral lift. Isotropy makes the lattice stable under changing the Galois lift of $w$. The index of $\Lambda_0$ and the enlargement index are both $t^2$. The product polarization is principal on this lattice.

There are at least $t^9/2^8$ choices. Interpret the formula locally with integral totally isotropic lifts in each completion, and take the intersection lattice. The two defining indices and the symplectic form verify self-duality. Locally changing the lift of $w$ by $t$ times any vector adds a vector in $\Lambda_0$ by isotropy. Locally split off two integral hyperbolic pairs and use graphs with lower blocks $A,B$, where $A$ has size $4\times2$ and $B+B^t=-A^tHA$ for the complementary form $H$. There are eight free entries of $A$ and one free skew entry of $B$. At two require $A$ even. Two hyperbolic pairs exist integrally there by taking a quaternion multiplication matrix $Q$ of norm $-1$, using coordinates $1,1,2,\sqrt{-7}$, and the first two columns of $(I;Q)$. Dual vectors can be taken initially as $e_1+e_3,e_2+e_3$ and corrected by those two isotropic vectors to have zero Gram matrix.

The geometric Hom lattice from $E$ is

$$
H_W=\{b\in\mathbb Z^8:b\cdot W=0\bmod t\}.
$$

A denominator would force an entire two-dimensional Tate direction into $W\otimes w$, which is impossible. The discriminant module is split hyperbolic of rank four over $\mathbb Z/t$ by the integral isotropic lifts. It has at most $8t^3$ maximal isotropic subgroups. Locally, projection onto the first two coordinates gives a subgroup of type $p^a,p^b$, $0\le a\le b\le e$. There are at most $(1+1/p)p^{b-a}$ such subgroups. Its annihilator determines the vertical kernel. A skew pairing on the projected subgroup determines the remaining lift, with at most $p^a$ choices and a factor four at two from the diagonal. To spell out the slack, for odd $p$ the count is at most $(1+1/p)\sum_{b=0}^e(b+1)p^b\le p^{3e}$. At two this same estimate with the extra factor four is at most $8\cdot 2^{3e}$ (at $e=1$ use $6(1+4)=30<64$). The Chinese remainder theorem gives the stated bound.

Consequently each isometry class arises from at most $8t^3\,2^8\,8!$ choices of $W$, using the possible integral unimodular overlattices and signed permutations. Full 97-level exists over the same field $K(E[97],(E/C)[97])$ for all choices. Indeed the two hyperbolic pairs at 97 give two copies of the enlarged elliptic lattice, two copies of its dual, and four unchanged copies. This covers $97\mid t$ as well. Therefore

$$
t^6\le 2^{19}8!\,U_8(97^8D).
$$

**Full torsion construction.** Suppose $E[a]\subset E(KM)$. Over $Kc(K)$ use the anti-isometry $c:E[a]\to E^c[a]$. In $E^4\times(E^c)^4$, every graph of $U c$, $U\in O_4(\mathbb Z/a)$, is a stable maximal isotropic subgroup. The quotient is principally polarized with pullback $a$ times the product. At odd primes the orthogonal group contains at least $p^{6e}$ elements modulo $p^e$, by its split order and smooth lifting. At two the Cayley transform on even skew matrices gives at least $2^{6(e-2)}$. Thus there are at least $a^6/2^{12}$ graphs.

An isomorphism between two quotients is a rational Hodge isometry $q$ of the product with $2q$ integral. To see the denominator assertion, test each source elliptic coordinate. For nonisogenous conjugates it is immediate. Otherwise a possible denominator gives a relation modulo $a$ between a scalar column and a column multiplying a primitive isogeny followed by conjugation. The latter matrix is trace zero and primitive. Taking traces and then using primitivity kills the denominators after multiplication by two. Each of the 64 integral Hom coordinates of $2q$ consequently has at most five values, since a primitive nonzero elliptic homomorphism has operator norm at least one.

All quotients have full 97-level over the same extension of degree at most $97^{16}D^2$. When $97\mid a$, the local block matrix $I\oplus U$ carries the identity-graph lattice to the chosen one and commutes with Galois. It suffices to split the 97-torsion of the single two-dimensional identity-graph quotient. Hence

$$
a^6\le2^{12}5^{64}U_8(97^{16}D^2).
$$

Now any finite $G_K$-stable subgroup $T\subset E(KM)$ of type $(a,b)$, $a\mid b$, contains $E[a]$ and has a stable cyclic image $aT$ of order $t=b/a$. Combining the two estimates with $|T|=a^2t$ proves the boxed torsion bound.

**Serre amplification.** At a prime $p>97$, the cyclic construction has $p^9$ choices, and its split discriminant space has exactly $2(p+1)$ maximal isotropic planes. Transport the same level marking from the source at 97. Two isometries with the same unimodular overlattice then differ by a signed permutation congruent to the identity modulo 97, hence coincide. This proves the first inequality.

For nonsplit Cartan, over degree at most two identify $E[p]$ with $\mathbb F_{p^2}$ with scalar action. In the eightfold use a hyperbolic basis of the rational dot form. Maximal hermitian isotropic graphs have matrices

$$
A=S+\sqrt{\delta}\,T,\qquad S^t=-S,\quad T^t=T,
$$

where $S,T$ are rational $4\times4$ matrices over $\mathbb F_p$, and $\delta$ is a nonsquare. Invertibility of $T$ excludes every nonzero rational vector in the graph. There are at least $p^{16}-4p^{15}$ choices by the determinant polynomial bound. As in U4 the Hom lattice is exactly $\mathbb Z^8$, so marked isomorphisms are trivial signed permutations. This proves the second inequality.

#### 1.7 Nonsplit Cartan under the frozen height and zero statements

**PROVED-FULL [implication | unchecked | class]**

Use `[trusted_external_import] Vojta.height_bound_on_open`, comparator lines 381–392, with its actual exceptional-union and slope definitions at 314–373. See [the import register, line 49](fable52_w21_pro_fleet_replan_alpha_lock_launch_sheet.md#L49).

**The exceptional locus is empty on the compact curve.** For $X=X_{\rm ns}^+(p)$, take empty boundary and $H=j^*O(1)$. Its degree is $\mu=p(p-1)/2$. The sole positive-dimensional geometric subvariety is $X$ itself. For $p>97$,

$$
\operatorname{slopeThreshold}=\frac{2g_X-2}{\mu}>\frac18.
$$

Indeed the number of cusps is $(p-1)/2$, the order-three elliptic count is at most one, and the order-two count at most $(p+3)/2$. For the last assertion an involution can fix one conjugate pair pointwise and swap pairs satisfying $x^p=\gamma x$, with at most $p+1$ solutions before dividing by two. Substitute into the modular genus formula.

Thus every degree-$\le D$ point satisfies

$$
h(j)\le8\bigl(\log|\Delta_K|/D+C_{p,D}\bigr)
$$

when defined over $K$, by discriminant transitivity from the minimal point field. The constant depends on level.

**Fixed-curve alternative.** Apply the same frozen statement to $\mathbb P^1$ with boundary $0,1,\infty$, slope $23/24<1$, at $z=j/1728$. Define

$$
W=\frac1D\sum_{v\nmid6}
\left(
\mathbf1_{v(j)>0}(1-v(j)/3)_+
+\mathbf1_{v(j-1728)>0}(1-v(j-1728)/2)_+
\right)\log Nv .
$$

At a finite pole away from $p$, nonsplit containment forces $p\mid v(j)$ by Tate inertia. A pole above $p$ is impossible for $p>2D+1$, since the cyclotomic inertia ratio has split order at least $(p-1)/D>2$. The truncated counting inequality, charging 2 and 3 separately, gives

$$
(1/8-1/p)h(z)
\le \log|\Delta_K|/D+W+C_D+\log6+\tfrac12\log2.
$$

Passing from the minimal $z$-field to $K$ is valid because each lost truncated hit under ramification is paid by the relative different. In particular

$$
\boxed{h(j)\le10\left(\log|\Delta_K|/D+W+C_D+12\right).}
$$

Here $C_D$ is independent of $p$. This removes the changing moduli constant and isolates exactly the low-order contacts at 0 and 1728. For $p\equiv1\bmod3$, the first contact sum away from $6p$ vanishes: inertia of projective order three would be split, impossible in the nonsplit normalizer.

**Effective Chebotarev.** The required frozen hypothesis for general number fields is `[trusted_external_import] ERH.extended_riemann_hypothesis`, comparator lines 104–112. Dirichlet GRH alone does not supply it. The register distinguishes the two at [lines 36 and 571](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L571).

Suppose the normalizer quotient character $\chi$ is nontrivial. Use the model $E_j:y^2=x^3+3ux+2u$, $u=j/(1728-j)$, since scalar twists preserve the projective condition. Its bad-prime logarithmic sum is at most $D(3h(j)+10)$.

Let $R_2$ be the $\mathbb Z_2$-span of the matrices of $\rho_2\oplus\chi\rho_2$. Its rank is at most eight. The difference of the two traces is nonzero on this algebra by the open image theorem and nontriviality of $\chi$. Divide by the highest common power of two and reduce modulo $2R_2$. This yields a conjugacy class in a quotient of order at most 256 on which $\chi=-1$ and the trace of $\rho_2$ is nonzero.

Put $H_0=1+\log|\Delta_K|+D(3h(j)+20+\log p)$, $A_0=256H_0$. The quotient extension has logarithmic discriminant at most $A_0$ by the local different inequality. Grenié–Molteni, Corollary 1.2, at $x=(1024A_0\log(2A_0))^2$ gives a good prime outside $2p$ with the designated class. For $p>D$, $\log x\le8\log(2A_0)$ and the extension-degree times $\log x$ is at most $16A_0$. The normalized Chebotarev error is below $17A_0\sqrt x$, while the integral main term exceeds $64A_0\sqrt x$, leaving room for the excluded primes. Compare the [explicit error formula, 576–583](astra63_w20_6subagent_closure_pusher_s1_s6.md#L576).

At this prime the trace is nonzero and divisible by $p$, giving

$$
p\le2^{19}H_0\log(512H_0).
$$

The character is automatically nontrivial over a real-place field. For a totally imaginary base with image already inside the Cartan, the trace-twist argument has no such character. The period-order estimate in §1.5 still applies.

In particular the fixed-curve argument and the period-order estimate give the following necessary inequality for every remaining nonsplit failure.

$$
\boxed{p\le 2^{38}D\left(12+\log(2D)+\log|\Delta_K|/D+W+C_D\right).}
$$

This is a genuine restriction on the low-contact regime, including varying levels.

#### 1.8 S5 family sharpening

**PROVED-FULL [theorem | unchecked | class]**

Retain the exact congruence family and image argument of [S5 1186–1239](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1186). Its index-six estimate gives the stronger bounds

$$
\#E'(KM)_{\rm tors}\le4D
$$

for $K$-isogenous curves and $8D$ for geometric isogenies.

Indeed use the orbit of an **ordered tuple of every element** of a finite subgroup. At an odd prime its full local SL orbit has size at least the subgroup cardinality. For a proper subgroup of exponent $p^e$ the primitive vector orbit suffices, and for the entire plane use the full matrix group. At two, for every nonzero subgroup the same ratio is at least $3/2$, from the primitive orbit in the proper case and $|\mathrm{SL}_2(\mathbb Z/2^e)|$ in the full case. The index bound $6D$ therefore gives $4D$ when the dyadic part is nontrivial. With odd torsion alone use the full odd projection and its index $D$. A quadratic extension defines the primitive geometric isogeny.

This strengthens the corresponding product filtration to $(8\cdot3^{16g^4}d)^g$. The four Serre clauses on this family retain the original proof.

#### 1.9 Linear degree dependence survives mixed isogeny kernels for distinct factors

**PROVED-FULL [theorem | unchecked | class]** For any $u\ge1$ choose rational curves $E_i$ as follows. Retain the Round 1 conditions $5\mid A_i$, $v_5(B_i)=1$ and $(A_i,B_i)=(2,4)\bmod13$. Give each curve its own three primes $q_i,q_i',q_i''$ larger than 13, all $3u$ primes distinct. At each of its three primes $q$ impose $(A_i,B_i)=(-3,2+q)\bmod q^2$. All other curves must have good reduction there. Require $4A_i^3+27B_i^2>0$. These requirements are compatible by the Chinese remainder theorem and variation in the real region, and yield infinitely many choices of the invariants. A private multiplicative prime excludes both CM and geometric isogeny to another factor by potential good reduction.

For every abelian variety $X/K$ isogenous over $K$ to $\prod_{i=1}^u E_i$ one has
$$
\boxed{\#X(KM)_{\rm tors}\le 1152^u [K:\mathbf Q].}
$$
For a geometric isogeny one may replace $1152$ by $2304$. The degree exponent is one even for an arbitrary lattice joining the factors. All four Serre conclusions on the individual geometric isogeny classes follow as in Round 1.

**Local images.** At five the potentially good model obtained by adjoining a sixth root of five has tame inertia of order six. For $\ell\ge7$ Frobenius interchanges the two distinct eigenlines by fifth powering. For $\ell=2,3,5$ use the Frobenius polynomial $X^2+3X+13$ at 13, irreducible in each residue field. Thus residual irreducibility holds at every prime. At a private multiplicative prime the minimal discriminant valuation is one. For a fixed $\ell$ choose a private prime different from $\ell$. Conjugates of its full Tate transvection give both elementary subgroups on a basis whose determinant is a unit. The local image contains $\mathrm{SL}_2(\mathbf Z_\ell)$.

**Isolating one block and one prime.** In the simultaneous adelic image choose a tame inertia lift at a private $q_i\ne\ell$ with a specified $\ell$-component of the tame parameter and all other prime-to-$q_i$ components zero. Off $q_i$ the only nonidentity block is then $(i,\ell)$. Any action at $q_i$ is left unrestricted. Its closed normal closure projects onto local SL at $(i,\ell)$ for a unit parameter, by the preceding argument. Choose two distinct private primes away from $\ell$, which the three-prime prescription always permits. Use the second to form a second such subgroup. Commutators between the two subgroups have no unwanted projection, since the exceptional supports are disjoint.

Complex conjugation $c$ is central on $M$. Commute the first subgroup with $c$ and take its closed normal closure. Its elements fix $M$. At odd $\ell$ its projection still contains SL by the eigenbasis calculation. Commuting it with the second subgroup therefore gives an isolated SL for $\ell\ge5$, by perfectness. At three it contains the level-three kernel. Indeed commutators of a lift $g$ against the depth-$k$ principal subgroup, $k\ge1$, induce $\operatorname{Ad}(g)-1$ on $\mathfrak{sl}_2(\mathbf F_3)$ at that depth. These images span, since conjugation by $\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ supplies the diagonal and conjugation of a diagonal by the two elementary matrices supplies both root lines. Successive approximation gives the whole kernel.

At two the discriminant sign makes $c$ a transposition on residual torsion. Hence the first commutator subgroup projects onto a subgroup containing a three-cycle $g$. The isolated commutators against each depth $k\ge1$ give the plane $\operatorname{im}(\operatorname{Ad}g-1)$. For $g=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ this plane has basis $E+F,I+E$ in the usual elementary basis over $\mathbf F_2$. Their bracket supplies $I$, outside the plane. Bracketing a depth-$k$ element with a depth-one element gives this additional direction at depth $k+1$. Thus the isolated subgroup contains the full level-four kernel. Combining all the independent blocks and using closedness gives an index at most
$$
 (|\mathrm{SL}_2(\mathbf Z/4)|\,|\mathrm{SL}_2(\mathbf F_3)|)^u=(48\cdot24)^u
$$
in the product of the adelic SL groups. The image over $KM$ has index at most $1152^u[K:\mathbf Q]$ there since $M$ contains every root of unity.

**Lattice argument.** Use the isogeny to identify the rational Tate modules with the direct sum of the rational planes. For any finite subgroup of $X(KM)$, its inverse image is an overlattice $L'\supset L$ of the integral adelic lattice with $G_{KM}$ acting trivially on $L'/L$. Intersect both lattices with the successive sums of the first $j$ planes and project those intersections onto plane $j$. The resulting inclusions $L_j\subset L'_j$ have index product $[L':L]$ by exactness. Each action fixes $L'_j/L_j$ pointwise.

Within the SL stabilizer of $L_j$ the index of the pointwise stabilizer is at least $[L'_j:L_j]$ by the ordered-tuple argument of §1.8. Every lattice stabilizer in the local SL has the same Haar volume by conjugacy in GL and determinant one of the adjoint action on the Lie algebra. Thus the volume of the simultaneous image is at most $[L':L]^{-1}$ when the standard compact product has volume one. Comparison proves the bound. Finally each geometric Hom from $E_i$ to $X$ is free of rank one, so a field extension of degree at most $2^u$ kills all its signs and defines the isogeny. This proves the geometric version.

#### 1.10 Two transfers with explicit prices

**PROVED-FULL [implication | unchecked | class].** Use the actual smaller constants at `d67ac96` as hypotheses, with all the assumptions in the linked results retained. For $a=\dim A\ge1$ put $u=(2D)^{T_9(10^{40})a^7}$ and $q=16a$ as in [the determinant setup](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L289-L296).

* For an actual product of non-CM elliptic curves the proposed [count (P3)](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L337-L349) is $u^{10^7q^4}$ under the three-mark hypothesis on the indicated representatives.
* For a geometric power up to isogeny of a non-CM elliptic curve or a simple quaternionic surface of the specified discriminant six type, the [torsion size estimate](astra63_w20_closer3_r2_ls_g1_and_41row_matrix.md#L583-L614) is $u^{10^9q^6}$ with the moduli-field, reduction and descent inputs of that argument. Here one can use the size bound directly.

Both give the literal **rational** torsion clause by §1.1. Indeed
$$
 T_9(10^{40})10^9 16^6 a^{13}< C_g,\qquad 1\le a\le g.
$$
For the comparison, $\operatorname{ack}(5,g+8)>2g+40$ by the successor recursion, so $C_g>\operatorname{ack}(4,2g+40)=T_{2g+43}(1)-3$. Already $T_{14}(1)>T_9(10^{40})$ since $T_5(1)>10^{40}$. The next two exponentiations absorb $10^9 16^6$ with slack, and each further pair more than multiplies by $2^{13}$, which bounds the ratio $(1+1/g)^{13}$. Thus the smaller proposed prices pass even though the default Lang–Silverman constant fails. This transfer gives no bound on the degree of the field of a point in $A(KM)$.

For the nonsplit case of §1.7, assume P48 from S4 instead of using the unspecified constant of TV. For $p>\max(97,2D+1)$ and $z=j/1728$, the same contact calculation yields
$$
 (7/48-1/p)h(z)
 \le W+L_D(1+\log|\Delta_K|/D)+\log 6+\tfrac12\log 2 .
$$
Here $7/48=47/48-1/3-1/2$ and $L_D=T_8(10^{40})(2D)^{1000}$. Applying §1.5 with $h(j)\le h(z)+\log1728$ gives
$$
 p\le 2^{37}D\left(12+\log(2D)+W+L_D(1+\log|\Delta_K|/D)\right).
$$
Indeed the reciprocal of the left coefficient is below eight. This is independent of the modular level except for the point being tested. Its size and the remaining contact sum still prevent the printed Serre conclusion. The argument is an implication from P48, separate from the TV and E estimates.

### S6-R2 · Strict sum growth and leading residues

#### 1.1 Unconditional expansion from arbitrary coprime reservoirs

**PROVED-FULL [theorem | unchecked | class]**

Keep the exact [ThreeSets hypotheses and strict inequalities](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L52). Write $a=|A|$, $b=|B|$ and $t=n+1,\ m=2t,\ L=\log_2N$. Let $r\le16L$, $g=\log_2r$, $1\le Q\le\lfloor g\rfloor$. Select an $r$-subset uniformly from any fixed pool of $M\ge r^2$ pairwise coprime integers greater than one. Sort the selected elements as $q_1<\cdots<q_r$.

Except for a proportion at most $2^{-r}$ of selections, **every nonempty subfamily** of

$$
\left\{\prod_{i=1}^r q_i^{e_i}:0\le e_i\le Q\right\}
$$

and every common affine image with nonzero multiplier of such a subfamily satisfies the strict additive alternative at the printed threshold. The sharper inequality below concerns the nontrivial size range $a=|A|\ge N^{1/t}$. Below that range $|A+B|\ge |B|$ suffices for every selection.

**Proof.** Put

$$
\ell=\left\lceil\frac{4r\log_2(2Q+2)}{g}\right\rceil.
$$

Call a selection bad if a nonzero exponent difference vector $c_i\in[-Q,Q]$ supported strictly before $\ell$ selected probes has

$$
\prod_{c_i>0}q_i^{c_i}
\equiv
\prod_{c_i<0}q_i^{-c_i}
\pmod{\prod_{j\in J}q_j}.
$$

Expose the generator choices on the support first, using a random labelled sample before sorting. Its two products have nonzero difference of absolute value at most $q_{\max}^{Qr}$. At most $Qr$ larger pool elements can divide that difference, by pairwise coprimality. Conditional on those exposed choices the probability of the required divisibilities at $\ell$ designated positions is at most

$$
\left(\frac{Qr}{M-r}\right)^\ell.
$$

There are at most $(2Q+2)^r$ choices of the exponent-difference or probe label at each position. Consequently the bad proportion is at most

$$
(2Q+2)^r(2Q/r)^\ell\le2^{-r}
$$

whenever $\log_2(2Q)\le g/2$. The nontrivial size range at the printed tower implies this with considerable slack.

Thus every $\ell$ later probes distinguish **all** earlier exponent vectors by simultaneous residues.

For extraction, let

$$
D=\sum_{i<m\ell}\binom ri\binom{Q+1}{2}^{i},
\qquad
p=\lceil\log_2(4rD)\rceil.
$$

Read the exponent vectors of $A$ from the right, stopping each branch at its first suffix class of size $\le a2^{-p}$. At each depth at most $(Q+1)2^p$ classes stop. Discard stopped classes smaller than $a/[2(Q+1)r2^p]$. At least half the mass remains, so at one depth more than $D$ distinct suffixes remain.

The elementary multivalued Sauer bound gives $m\ell$ suffix positions with two fixed distinct exponent choices per position, realizing every binary selection. Its recurrence follows by grouping prefixes according to the available last-coordinate values, charging each extra copy of a prefix to a pair of those values. A family shattered on $s$ earlier coordinates in one such intersection would shatter $s+1$ coordinates in the original family.

Partition the shattered positions into $m$ blocks of length $\ell$. Choose one full suffix per summand, using the lower exponent on its own block and the higher exponent on all other blocks. Retain the corresponding families $A_i$.

An equality of ordered sums now recovers the $i$-th prefix by dividing by the common minimum probe powers and reducing modulo its probe product. All other summands vanish there. The remaining fixed suffix is invertible after removing those powers. The simultaneous separation property proves injectivity.

Writing $p_*=p+\log_2(2(Q+1)r)$, we have

$$
|mA|\ge a^m2^{-mp_*}.
$$

Here the nontrivial range implies $r\ge\sqrt L$, since $a\le(Q+1)^r$. For the above parameter range,

$$
\log_2D\le40mr\frac{(\log_2g)^2}{g},
\quad
mp_*\le640m^2L\frac{(\log_2g)^2}{g}+m(3g+6)<L/2.
$$

The last inequality follows already from $g\ge\frac12\log_2L$ and $L\ge T_8(10^9t^2+d)$. The binomial estimate uses $m\ell\le5mr\log_2(2Q+2)/g$ and $\sum_{i\le s}\binom ri b^i\le(er b/s)^s$ in the increasing range.

Hence $|mA|>a^mN^{-1/2}$. Base-$B$ Plünnecke gives

$$
\boxed{|A+B|>abN^{-3/(4t)}}.
$$

This proof has no height assumption and no import. The reservoir can consist of the first $r^2$ primes, arbitrarily large primes, or arbitrary pairwise coprime composites.

The binary suffix extraction precedent is [Closer 3:23–54](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L23). The new ingredients are the arbitrary-pool counting argument and multivalued extension.

#### 1.2 A field-uniform bound for simultaneous leading-residue fibres

**PROVED-FULL [implication | unchecked | universal]** under **[trusted_external_import | 0a7d702b | OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc]**, *SharpHigherABC.lean:9–63* *(pinned Tier-1 external import)*, *manifest:321–324* *(pinned Tier-1 external import)*.

Use natural logs in the height argument. Let $U\subset F^\times$, $f=[F:\mathbb Q]\le d$, and write

$$
V(U)=\sum_{\mathfrak p}
   \frac{\log N\mathfrak p}{f}
   (\max_Uv_{\mathfrak p}-\min_Uv_{\mathfrak p})
+\frac1f\sum_\sigma
   (\max_U\log|\sigma x|-\min_U\log|\sigma x|).
$$

Every ratio in $U/U$ has height at most $V=V(U)$, and the radical $R$ of all varying finite places is at most $V$.

Suppose all ratios satisfy $v_{\mathfrak p}(x/y-1)\ge g_{\mathfrak p}\ge1$ on selected finite places. Also allow pairwise archimedean closeness. Set

$$
G=\sum_{\mathfrak p\text{ selected}}g_{\mathfrak p}
      \frac{\log N\mathfrak p}{f}
+\frac1f\sum_\sigma
 \log^+\frac1{\max_{x,y\in U}|\sigma(x/y)-1|}.
$$

**Claim.** For $0<\eta\le1$, $G\ge\eta V$ implies
$$
|U|\le Y(d,\eta)
$$
for an explicit expression in one instance of the import's degree and constant. This is uniform over the field, prime support and individual valuation exponents.

**Step A — align the local signs.** Set

$$
s=\lceil32/\eta\rceil,\quad b_0=\lceil96/\eta\rceil,
\quad B_0=sb_0+1.
$$

Take independent uniform $u_0,u_i,u_i'\in U$ and integers $c_i$ independently uniform in $[1,b_0]$. Put

$$
w=\prod_{i=1}^s(u_i/u_i')^{c_i},\qquad z(x)=wx/u_0.
$$

At a place $v$, write $\delta=\log|x/u_0|_v$, $\Delta_i=\log|u_i/u_i'|_v$, with the usual normalized weights. For independent uniform $x$, the event that $|\delta|$ strictly exceeds all $|\Delta_i|$ has probability at most $1/(s+1)$. Otherwise, if $\delta\ne0$, fix an index with $|\Delta_i|\ge|\delta|$. At most three choices of $c_i$ give $|\log|w|_v|\le|\delta|$.

The contribution to sign disagreement between $z(x)$ and $w$ is bounded by the local width times the indicator of these events. Summing and averaging gives expected disagreement at most $\eta V/16$. Fix the anchors and coefficients and retain at least half of $U$ with disagreement at most $\eta V/4$ per element.

For any $k$ retained choices $z_i$ this gives

$$
h\left(\prod_i z_i\right)
\ge\sum_i h(z_i)-k\eta V/4,\qquad h(z_i)\le B_0V.
$$

This alignment step handles unrestricted exponents.

**Step B — construct the tuple and escape the exceptional polynomial.** Let $p_0=1,\ p_i=\prod_{j\le i}z_j$, and use

$$
\mathbf a=(1,p_0(z_1-1),p_1(z_2-1),\ldots,
                  p_{k-1}(z_k-1),-p_k).
$$

It sums to zero. The first $k+1$ entries in the chart $a_0=1$ recover all $z_i$ by partial sums. The map is birational on the open where these partial sums are nonzero.

Take $c_d=16(d+1)^4$,

$$
k=\lceil16(1+c_d)/\eta\rceil,\qquad
\epsilon=\eta/(8B_0).
$$

Use the imported theorem with dimension $k+1$, ratio-degree cap $d$, base $\mathbb Q$, extension $K=\mathbb Q(U/U)$, and $u=1$. Write $D_P=\deg P$ and $C_+=\max(C,0)$.

The pullback of $P$ is nonzero by birationality and has degree at most $D_P$ in each $z_i$. Multiply it by every nonempty subset sum of the first $k+1$ entries. Each is a nonzero polynomial since these entries are free coordinates on the chart. This adds at most $2^{k+1}-1$ to each individual degree. A Cartesian grid larger than the resulting individual degree avoids the entire product. This gives nonzero entries, no proper vanishing subsum, and genuine avoidance of the imported cut.

**Step C — charge every prime and the field.** The finite congruences hold for every $z_i$. The factors $z_i-1$ therefore share all selected prime powers. Their radical contribution can be charged to $\sum h(z_i-1)$, saving at least $(k-1)G_{\rm fin}$ by counting the selected primes once. At infinity the elementary estimate $(1+\alpha)^{B_0}-1\le2B_0\alpha$ for $\alpha\le1/B_0$ gives the corresponding saving, with an additive $k\log(2B_0)$ allowance. Thus

$$
\operatorname{rad}(\mathbf a)
\le R+\sum_i h(z_i)+k\log(4B_0)-(k-1)G.
$$

The import's base cost is exactly one. Its relative charge is at most $D_K=\log|\Delta_K|/[K:\mathbb Q]$. For completeness, choose at most $d$ generating ratios of height at most $V$, and a primitive linear combination with integer coefficients in $[1,d^2]$, avoiding the fewer than $d^2$ embedding-coincidence hyperplanes. The resulting generator has height at most $d(V+2\log d)+\log d$. Multiplication by the leading coefficient of its primitive minimal polynomial gives an integral generator of height at most $d+1$ times that bound. Bounding its polynomial discriminant by the product of conjugate differences gives $D_K\le c_d(V+1)$. Measured in the ratio field the radical of the varying support is still at most $V$, since every varying valuation has width at least one there. The weighted widths are invariant under extension. For a selected subset of primes upstairs, replace depths downstairs by the actual minima of the ratio differences over the fibre. Their normalized total is at least the stated lower bound upstairs by $\sum ef=[F:K]$. This avoids assuming invariance of a truncated radical under extension.

Divide the SH inequality by $1+\epsilon$ and use $(1+\epsilon)^{-1}\ge1-\epsilon$. The tuple height dominates $h(p_k)$, and the loss from $\epsilon\sum_i h(z_i)$ is at most $k\eta V/8$. Substitution gives

$$
(k-1)\eta V
 \le(1+c_d)V+c_d+
       k(1/4+1/8)\eta V+k\log(4B_0)+C_+ .
$$

In particular

$$
V\le V_*=\frac2\eta
 \left(\log(4B_0)+\frac{c_d+C_+}{k}\right).
$$

Counting primitive minimal polynomials by coefficient size now proves the claim with

$$
Y(d,\eta)=
\max\left\{2(D_P+2^{k+1}+1),\
d^2\left(2\lceil2^de^{dV_*}\rceil+1\right)^{d+1}\right\}.
$$

The first term covers a grid too small for Step B.

**Entropy consequence.** For any simultaneous leading-residue partition whose fibres satisfy $G(U)\ge\eta V(U)$,

$$
\mathcal H(X\mid\text{simultaneous leading data})\le\log_2Y(d,\eta).
$$

The same statement holds after conditioning on any additional tags that preserve those inequalities.

#### 1.3 Strict expansion with $O(\log N)$ valuation orderings

**PROVED-FULL [implication | unchecked | class]** under the same imported statement.

Two finite places belong to one ordering class if their valuations give exactly the same weak ordering, including ties, on $A$. Ignore constant places. Suppose the number of classes is at most $CL$, with $C\ge1$ fixed.

Then, for sufficiently large $N$ depending only on $C,d,t$ and $a\ge N^{1/t}$,

$$
\boxed{|A+B|>abN^{-3/(4t)}}.
$$

This includes arbitrary products on $C\log_2N$ pairwise coprime generators, unrestricted exponents and arbitrary subfamilies. A generator may itself have arbitrarily many prime factors. The result also covers aligned valuation patterns without a specified generator presentation.

Here is the quantitative conditioning argument.

Set $H=4m^2,\ \zeta=1/(256m^2)$. Choose $0<\lambda<1/4$ satisfying
$$
2\lambda\log_2(eC/(2\lambda))\le\zeta,\qquad
2\lambda\log_2(2H-1)\le\zeta.
$$
Write $\ell=\lfloor\lambda L\rfloor$, $\theta=\lambda/(16C)$, $\kappa=\theta\lambda/(4C)$.

We may assume $a\ge N^{1/t}$ for the strengthened conclusion, using the original strict additive inequality for smaller $a$. On a current subset $S$, choose an upper $\theta$-quantile $u_{\mathfrak p}$ for every valuation. The corresponding upper-tail event is identical throughout an ordering class. For $x\in S$ put
$$
D(x)=\sum_{\mathfrak p}
       (u_{\mathfrak p}-v_{\mathfrak p}(x))_+
                         \frac{\log N\mathfrak p}{f}.
$$

All but probability $1/8$ of the points exceed their upper quantile in at most $\ell$ classes, by Markov. For a retained $x$ and an independent $y$, the expected weight of the gaps at classes with $v(x)<u\le v(y)$ is at least $\theta D(x)$. With probability at least $\theta/2$ the captured weight is at least $\theta D(x)/2$. The $\ell$ heaviest captured classes therefore contribute at least $\kappa D(x)$.

Pigeonhole their index set $J$. The number of possibilities is at most $N^\zeta$, using the binomial bound above. The conditions define the following Cartesian rectangle.

* $S_-$ has at most $\ell$ upper-tail exceptions per point, lies below the thresholds on $J$, and its captured weight $g(x)$ satisfies $D(x)\le g(x)/\kappa$.
* $S_+$ lies above or at those thresholds on $J$.

Both pieces have size at least $|S|N^{-2\zeta}$ once $N^\zeta\ge4/\theta$. The case $D(x)=0$ uses the empty $J$.

Repeat on $S_+$ to obtain $m$ summand families. At each stage the sum with any later summands reveals the earlier summand modulo the threshold ideals on $J$. In any resulting fibre the gap weight $g$ is fixed, and all ratios are congruent to one to total depth at least $g$.

For each point additionally mark classes whose individual gap weight exceeds $g/(\kappa\ell)$. There are at most $\ell$ of them. Pigeonholing the union with the upper-tail exceptions costs at most $N^\zeta$ inside the fibre.

Use the valuation tree from [Batch D:165–188](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L165) on these at most $2\ell$ marked classes, one representative place each, and on the archimedean bands. On every remaining leaf $U$,

$$
 V(U)\le \frac{2C}{\kappa\lambda}g+d\log(2H).
$$

Indeed the marked classes now have zero width, including every place sharing their ordering. Each unmarked class contributes at most $g/(\kappa\ell)$, since every valuation lies at or below its threshold and the total deficit of that class is bounded pointwise. For multiple places in one class the maximum deficit occurs at the same minimal member.

Take
$$
\eta=(1+2C/(\kappa\lambda))^{-1}.
$$
For $g\ge d\log(2H)$, §1.2 bounds the leaf cardinality by $Y(d,\eta)$. For smaller $g$, ordinary minimal-polynomial counting bounds it by
$$
Y_0=d^2(2\lceil2^d\exp(d^2\log(2H)/\eta)\rceil+1)^{d+1}.
$$

**Exact outstanding numerical gate.** Besides the elementary size inequalities just used, require
$$
 \max\{Y(d,\eta),Y_0,[2(2H-1)]^d,4/\theta\}\le N^\zeta.
 \tag{A}
$$

Take the maximum tree score over subsets, allowing one representative on each final leaf. The tree score of each original residue fibre is then at least its size times $N^{-4\zeta}$, paying for the marked-set selection, finite tree, archimedean tree and leaf cardinality. For clarity about the iteration, if $R$ is the sum of the later families then distinct present residue fibres have disjoint images after adding $R$, since all later summands vanish at the present thresholds. Within each fibre the [mixed estimate](astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md#L165-L188) gives its tree score times $|R|^{1-1/H}$. Sum first over present fibres and only then descend to the next family. There is no assumption that a representation of a sum determines all its later residues simultaneously. The bounds $|R|\le N^{m-i}$ and the $m$ successive retention factors yield
$$
 |mA|\ge a^m N^{-2m^2\zeta-4m\zeta-m(m-1)/(2H)}
 >a^mN^{-1/2}.
$$
This also works when $J$ is empty. Plünnecke completes the proof.

The printed tower absorbs all elementary terms for fixed $C$ once its elementary size comparisons hold. The imported $D_P,C_+$ in (A) have no supplied numerical bounds. Consequently the unconditional tower claim applies to §1.1, and the assertion in this subsection has the additional explicit gate (A).

#### 1.4 Unrestricted structural consequence after simultaneous conditioning

**PROVED-FULL [implication | unchecked | universal]**

Use the necessary cells in [S6:1497–1605](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1497). Under simultaneous failure almost all of $A$ is partitioned into cells $U$ with
$$
 Z_H(U)<2|U|N^{-1/(2m)}.
$$

On any such cell choose **arbitrary** $q$ additional valuation coordinates, and all archimedean bands. Write $T$ for the resulting tags and $X$ for uniform sampling from $U$.

The tree score is at least the number of nonempty tag fibres divided by
$(2H-1)^q[2(2H-1)]^d$. Therefore
$$
\mathcal H(X\mid T)>
  \frac{L}{2m}-1-q\log_2(2H-1)-d\log_2(2(2H-1)).
$$

In particular for $q\le L/(16m\log_2(2H-1))$, the printed tower gives residual entropy greater than $3L/(8m)$.

Under §1.2 the mass of tag fibres $W$ satisfying $G(W)\ge\eta V(W)$ is at most
$$
 2Y(d,\eta)(2H-1)^q[2(2H-1)]^dN^{-1/(2m)}.
$$

Thus any surviving failure must retain substantial conditional entropy **and** have shared precision small compared with its residual logarithmic spread on almost all leaves, whenever that displayed bound is small. This is uniform over the additional coordinate selection.

#### 1.5 Primitive zero-sum tuples consisting entirely of subset products

**PROVED-FULL [implication | unchecked | class]** under the same imported statement.

This construction avoids introducing new primes from factors $z_i-1$.

Let $S_1,\ldots,S_m\subset A$, and suppose some places give uniform separation between $S_1$ and $S_m$ of normalized total gap $g>0$. Let $K$ be the ratio field of $\bigcup S_i$ and $R$ the normalized radical of its varying places measured in $K$. Require one fixed orientation of separation at each selected place across all pairs, reversing the local sign where needed. For $s\ne0$ put

$$
Y_s=\{(x_1,\ldots,x_m)\in\prod S_i:\ \sum x_j=s\}.
$$

Take $k$ pairs of independent representations $x^{(i)},y^{(i)}\in Y_s$. Define
$$
z_i=y_m^{(i)}/x_1^{(i)},\qquad
(t_{ij})_j=(x_2^{(i)},\ldots,x_m^{(i)},-y_1^{(i)},\ldots,-y_{m-1}^{(i)})/x_1^{(i)}.
$$
Then $\sum_jt_{ij}=z_i-1$. The tuple
$$
 (1,\{p_{i-1}t_{ij}\}_{i,j},-p_k),\qquad
 p_i=\prod_{\nu\le i}z_\nu
$$
sums to zero. Clearing $\prod_i x_1^{(i)}$ makes every entry a signed product of exactly $k$ original summands, one from each block. These are literal subset products of indexed occurrences, with repetitions across blocks allowed.

Its height is at least $kg$, since the endpoint ratio is $p_k$, and its radical is at most $R$.

Use the import in dimension $n_*=1+k(2m-2)$, with cap $d$, base $\mathbb Q$, extension $K$, $u=1$. Let its polynomial degree and positive-part constant be $D_*,C_*$.

**Exceptional-fibre theorem.** If
$$
 kg>(1+\epsilon)(R+D_K)+C_*,
 \tag{B}
$$
then every $Y_s,\ s\ne0$, lies in a proper hypersurface of its sum hyperplane of degree at most $D_*+2^{n_*}-1$.

**Proof.** The map from the $2k$ independent sum-hyperplane factors to the chart of zero-sum tuples is dominant. Partial sums recover the $p_i$, then division recovers $t_{ij}$, and $x_1^{(i)}$ is recovered from
$$
x_1^{(i)}=s/(1+\sum_{j=2}^m x_j^{(i)}/x_1^{(i)}).
$$
The remaining coordinates follow by multiplication. The imported polynomial and all nonempty subset sums of the initial $n_*$ entries thus pull back to a nonzero product. After the common denominator is cleared, its degree in each representation block is at most $D_*+2^{n_*}-1$.

If $Y_s$ were contained in no proper hypersurface of that degree, successive evaluation in each of the $2k$ independent blocks would preserve a nonzero evaluation somewhere. That produces a primitive tuple avoiding the cut. Its height and radical contradict (B).

For $s=0,\ m\ge3$, use $z_i=-x_m^{(i)}/x_1^{(i)}$, with only $x_2,\ldots,x_{m-1}$ as intermediate terms. The same argument works projectively with dimension $1+k(m-2)$ and its own imported witnesses.

For $m=2$ the nonzero-sum fibre is a line, so the bound is immediately a cardinality bound. Higher-dimensional fibres require an additional argument.

#### 1.6 A deterministic class with arbitrary overlapping supports

**PROVED-FULL [theorem | unchecked | class]** There is a second way to enforce nondegeneracy at the literal tower, by testing rational functions before specialization. Let $f_i=P_i/Q_i\in\mathbf Q(T)^\times$ be a finite family with pairwise nonconstant quotients, written with nonzero integral numerator and denominator. Let $h\ge2$, $E\ge4(2h)^4$ an integer, and choose $\alpha$ in the input number field, away from their zeros and poles, with absolute logarithmic height
$$
 h_{\rm abs}(\alpha)>
 \log(2h)+E\sum_i\log\max(\|P_i\|_1,\|Q_i\|_1).
$$
Every subfamily of the $f_i(\alpha)^E$ has distinct $h$-term sums up to permutation, repetitions allowed. Both shared irreducible factors and arbitrarily high multiplicities in the functions are allowed. In particular choose arbitrary distinct subset products of distinct linear factors over $\mathbf Q$, with a common arbitrarily complicated factor if desired.

Suppose first there were a minimal constant-linear dependence on $r\le2h$ of the function powers over $\mathbf C$. Divide the underlying functions by the first and write the ratios as $u_i$, with $u_1=1$. Let $H$ be the maximum of their degrees as maps to the projective line. It is positive. At most $2(r-1)H$ places occur among their zeros and poles. Apply $D^j$, $D=T\,d/dT$, for $0\le j\le r-2$ to the relation. The characteristic-zero Wronskian criterion gives rank $r-1$. Divide column $i$ by $u_i^E$. A normalized entry in row $j$ has poles of order at most $j$ on that support and nowhere else, since $D$ is a regular vector field even at infinity. The cofactor tuple is proportional to $(c_i u_i^E)_i$ for the original nonzero constants $c_i$.

The projective height over the function field is therefore at least $EH$ by the first and a largest coordinate. The poles of all minors have a common upper divisor of degree at most
$$
 2(r-1)H\sum_{j=0}^{r-2}j=(r-1)^2(r-2)H.
$$
This contradicts the chosen exponent. For $r=2$ the same conclusion is immediate. Now cancel repeated terms in an alleged numerical equality. Clearing the denominators of the remaining distinct functions produces a nonzero integral polynomial of one-norm at most $2h\prod_i\max(\|P_i\|_1,\|Q_i\|_1)^E$. Mahler measure bounds the absolute height of any algebraic root by the logarithm of that mass, contradicting the specialization condition.

For [ThreeSets](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L52) use $h=2(n+1)$, so $h!<N^{1/2}$. The bound $|hA|\ge a^h/h!$ gives the same strict additive conclusion as §1.1 by Plünnecke. For [ManyTerms](../../statements_only/statements_only/ErdosSzemeredi.lean#L48-L54) take the actual $h$ in its definition. The printed constant exceeds $h!$. Common nonconstant affine changes and subfamilies preserve distinct equal-length multisets. This proof is unconditional. The height condition excludes an uncontrolled specialization, and varying the exponent with $h$ does not prove the unrestricted archive conjunction.

### Verification and evidentiary scope

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The [resumable Python verifier](../checks/astra63_w20_6subagent_closure_pusher_r2_s1_s6_check.py) ran at raw SHA-256 `336357d1dc57b7a59b35416f038100bebc2c76e3ef67071bfbb5eb65f7e7b542`. The first three stages made 136,046 positive checks and rejected 154 mutations with receipt `22d7425a35ff7bcd46c5cd9406c858fe2509d4114a80597ada4a04c8f1b332c9`. The continuation validated and reused S1–S3, then finished S4–S6. The final receipt for all six stages is `bc6b434b95a6603e27cdb478cd886a71261b1b536dba83c71cbc5d31f7724172`. Counts below include each positive baseline once. Every mutated datum had to return false to the same predicate as the accepted baseline. Exceptions and surviving mutations fail the run.

| Stage and verifier lines | Positive checks | Rejected / tried | Exact exercises and limits |
|---|---:|---:|---|
| S1, 97–172 | 52,902 | 47 / 47 | All 12,870 reciprocal spectra, one zero, half-trace 544 on the named multiset, rational cosine intervals, six spin rays and 3 surviving the tetrahedral inequality. The 240 ordered pairs come from the cited census. No automorphic continuation test |
| S2, 193–254 | 56,281 | 56 / 56 | 39,106 lifted-root comparisons, exponent and cutoff margins through prime 43, packing and sieve exponents. No new number-field enumeration, contour shift or lattice-volume certification |
| S3, 270–315 | 26,863 | 51 / 51 | Exact torsion solutions to $1+x+y+z=0$ for seven grids of orders 4 to 32, diagonal quotient fibres and common multipliers for two rotation blocks. No general Ax or Hecke calculation |
| S4, 318–365 | 1,243 | 47 / 47 | Twenty Hilbert evaluation ranks, omitted cover pieces, conjugate intersections, jet margins and the extra rational contact. No Puiseux or Vojta solver certification |
| S5, 387–453 | 5,672 | 35 / 35 | Frobenius traces $-3,-2,0,1$, inertia valuations, tangent and bracket spans at 2, 3, 5, 7, 11, the 1,152 index, primitive vectors and a conjugation determinant. No general period or height computation |
| S6, 473–540 | 35,965 | 51 / 51 | 21 divided jet determinants, powers with 136, 816 and 3,876 distinct multisets, joint alias, telescope, small-pool divisors and 512 separated sums. No unrestricted entropy or numerical SH estimate |
| Total | **178,926** | **287 / 287** | **Zero survivors** |

The verifier is standard-library Python 3.10 or newer. On the designated compute worker run the following from the directory holding the checker, setting `state` to a durable output directory. The same command resumes validated stage receipts. Changed checker bytes use a fresh digest directory.

```sh
checker=astra63_w20_6subagent_closure_pusher_r2_s1_s6_check.py
state=stages
python3 -B "$checker" --state "$state" --through 3
python3 -B "$checker" --state "$state"
```

For a lightweight metadata replay at the repository root, run

```sh
python3 -B attacks/checks/astra63_w20_6subagent_closure_pusher_r2_s1_s6_check.py --metadata-only --sources . --seals attacks/wave-20/astra63_w20_6subagent_closure_pusher_r2_s1_s6.md wiki/inbox/20261213-062000_astra63-w20_6subagent-closure-pusher-r2_a6c6.md
```

The checker has its raw digest. For each Markdown digest replace only the two 64-hex digest values on its indented `report` and `inbox` lines with 64 ASCII zeroes, retaining the checker hash, names, paths, quotes and final LF. Both records carry the same three ordered results. Finite outcomes support the indicated arithmetic and logical checks only. The subsequent comparisons with concurrent results, including S4 §1.7 and S5 §1.10, are paper arguments outside the finite tests.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### S1-R2 · Continuation and sign obligations

**CONDITIONAL [conjecture | unchecked | class].** For the degree-16 descent it remains to prove the continuation of the even-power series $U$ in S1 §1.3 or the exceptional-place estimate in §1.4. A result for the complete self-Rankin series leaves the extraction open. For $A_5$ and its double cover the exact prime-side test is S1 (3). The weaker boundedness route (4) needs the stated doublet lifts over the rational base. Over a general number field one must separately supply the common twisted clearing polynomial to use the cited converse theorem. The smallest test for the outstanding solvable Artin orders below 648 is positivity of each central four-dimensional twist in the 320 and 640 cases.

### S2-R2 · The candidate all-quartic estimate

**SKETCH [implication | unchecked | class].** The target below needs the precise local lattice covering and area estimates in (7) with the displayed constants. The numerical version of that step and the reduced-box normalization have not been established independently here. The count after those hypotheses illustrates exactly what they would buy. The source is a separate preprint and carries no Rule 9 status.

#### 1.4 All quartic Malle clauses with an explicit coefficient

A recently available input is Wang–Xiao, [*The density of discriminants of $A_4$-quartic fields*, v2](https://arxiv.org/pdf/2610.26510v2), Theorems 1.1 and 1.5. Their error and average constants are unspecified. Only their algebraic lattice results in §§7–8 are needed here. The following pricing avoids their sharp Selberg-sieve summation.

Write $h=g+1$. The proposed bound is
$$
 \sum_{\substack{R\ {\rm cyclic\ cubic}\\D_R\le Y^2}}t_2(R)
 \le \exp(2^{32h+32})Y^{1+1/(2h)}.
 \tag{6}
$$
The argument uses maximal $A_4$-quartic rings with maximal cubic resolvent. Each nontrivial unramified class character of the cyclic cubic gives an $A_4$ extension, with three conjugate characters per quartic isomorphism class and identical discriminant. The corresponding quartic is totally real.

Use the paper's (7.4)–(7.11), Bhargava's parametrization, and the Eisenstein Hessian condition. With $\lambda\le Y^{1/6}$, let $B_i$ be dyadic lower endpoints of $\lambda l_i^2$ for size-reduced Gram–Schmidt lengths $l_i$ of the ternary factor. Then $B_1\le4B_2,\ B_2\le4B_3,\ B_1B_2B_3\le Y^{1/2}$. The compact Hessian stabilizer and size reduction allow $2^{12}\sqrt{B_iB_j}$ for each coefficient.

Put $M=B_1B_2$. With $u=(A^{\rm top},B^{\rm top})$, let $q_i,T_u,m_u,C_u,c(u)$ be exactly (7.9), (7.14), (7.17) and §8.1 of Wang–Xiao. Choose the cyclic rotation with the most negative top determinant. The formulas give
$$
 -q_0\ge 2^{-8}M,\quad |q_i|\le2^{31}M,\quad
 0<|m_u|\le2^{68}M^2.
$$

The necessary quantitative version of (8.15) is
$$
 N_u\le2^{500}c(u)\tau(|m_u|) B_3/\sqrt M.
 \tag{7}
$$
The proposed derivation of the constants is as follows.

* Proposition 8.3, Proposition 8.6 and Lemma 8.7 cover the admissible four-vectors by at most $\tau(|m_u|)$ lattices $\Lambda$ containing the shear lattice. Each has index at least $|m_u|/(6^{16}c(u))$, and $6^6\Lambda$ is admissible. At 2 and 3 use $v_p(c)\le4$ and the enlargement $p^{-4}\Gamma$ from (8.7), losing at most 16 index powers at each prime. At tame content primes the exact index is $p$ and $v_p(m_u)=2$.
* The projected lattice has covolume $d(\Lambda)t_\Lambda/|q_0|$ with fibre multiplicity $t_\Lambda\le c(u)$, by Lemma 7.7 and the minors of the shear matrix. The primitive cubic implies divisibility at most $6^6$ in that projected lattice, by Lemma 7.8.
* The projected rectangle has area at most $2^{320}|m_u|B_3/M^{3/2}$. For $|m_u|\ge2^{-200}M^2$ this follows from the unrestricted projection rectangle of area at most $2^{120}B_3\sqrt M$. Otherwise (7.17) and $q_0+q_2\le0$ give $\det C_u\ge2^{-68}M^3$. The transformed $b_{33}^\ast$ is at most $2^{140}B_3$ in magnitude by (7.18), so the definite ellipse from (7.16) gives the smaller area.
* For a planar lattice, points spanning a plane in a centered parallelogram are bounded by a constant times area divided by covolume, by triangulating their convex hull. A single line contributes at most $2\cdot6^6$ allowed nonzero multiples. Multiplying by $t_\Lambda$ proves (7).

For the content sum use the exact tame characterization in Lemma 8.7. The tame part $n$ is squarefree. There are at most $\tau(n)$ possible roots $\omega$ of $\omega^2+\omega+1=0\bmod n$. All three pairs of coefficients lie in the same index-$n$ Eisenstein lattice $b\equiv \omega a\bmod n$. Every nonzero vector has Euclidean length at least $\sqrt{n/3}$. The first pair is nonzero by quartic irreducibility, giving $n\le2^{26}B_1^2$. Packing the three pairs therefore gives
$$
 \sum_{u}c(u)\le 2^{200}M^3
$$
using $\sum_n\tau(n)/n^2<4$, including the $2^43^4$ allowance.

Use
$$
 \tau(|m_u|)\le\exp(2^{8h+10})|m_u|^{1/(8h)}.
$$
Thus the contribution of the box is bounded by a priced multiple of $B_3M^{5/2}M^{1/(4h)}$. Here $M\le16Y^{1/3}$, $B_3M^{5/2}\le 2^6Y$, and all $B_i\ge2^{-16}$ in a nonempty box. The number of boxes is bounded by $2^{40}(1+\log Y)^4$. After absorption at $Y^{1/(3h)}$ the power is $1/(12h)+1/(3h)<1/(2h)$. This would prove (6) conditional on the local and box estimates above.

Now use the elementary Kummer lift count of [S2 lines 462–472](astra63_w20_6subagent_closure_pusher_s1_s6.md#L462). For discriminant $(rf)^2$, conductor $r$ of the cubic and all four embeddings, it costs at most $2^{11}8^{\omega(f)}t_2(R)$. Summing (6) over $f$ costs at most $\zeta(1+1/(2h))^8\le(1+2h)^8$. Hence
$$
 \boxed{N_{A_4}(X)\le
 \exp(2^{32h+34})X^{1/2+1/(4h)}.}
$$
The coefficient is below $C(4,g)$ for every $g$. Together with the existing imprimitive, linear and index-empty results, this would give **the complete refined and coarse degree-four Malle slices for every $g$**, subject to review of the cited local geometry and its pricing.

This would also give an explicit power-saving exceptional-set bound for cyclic-cubic $g=3$ torsion. For example $h=8$ in (6) gives at most $\exp(2^{289})X^{9/32}$ cyclic cubics in $X\le D_R<2X$ with $t_2(R)>D_R^{1/4}$, after an innocuous enlargement of the constant.

#### Remaining target gaps

* Cubic and primitive quartic 2-torsion still need $7/25\to1/4$ globally.
* The new $A_4$ argument depends on the local lattice statements of the recent preprint, plus the explicit reduction constants above.
* For $A_5$, the one-coordinate sieve misses $g=2$. A genuinely higher-dimensional saving or a different counting representation is required.
* For arbitrary $d,\ell$, (11) still gives power $1/2-1/(2\ell(d-1))$, far above $1/(g+1)$ in high precision.
* The full ten-clause conjunction continues to require the unresolved general support bound or an independent replacement for each remaining clause.

### S3-R2 · General mixed data and arbitrary markings

**SKETCH [implication | unchecked | class].** Adopt the graded group constructed in S3 §§1.5 and 1.7. Those two lemmas treat full central actions and arithmetic commensurability on the polarized pieces. The program below still requires the algebraic identification of the mixed torsor with the prescribed level actions, including torsion translations with their central phases. No general mixed comparison or numerical claim follows without it.

Form $P=R\ltimes N$ with $N$ the two-step group on $V\oplus Z$, and $U=Z$. The Hodge homomorphisms at the other points are the translates by $\exp(v)\exp(s)$. The proposed adjoint Hodge weights yield the required grades, and the filtration is opposed on each weight quotient. This is the direct match with Z's `Types`, `Weights`, `MHS`, `Good`, lines 717–747, and `Datum`, lines 752–771.

For a rational Lie subalgebra meeting the period domain, use the recovery and rational conjugation already proved in [S3, lines 699–750](astra63_w20_6subagent_closure_pusher_s1_s6.md#L699). The conjugated subalgebra is graded and contains $w$. Its Hodge homomorphisms preserve its $V'$ and $Z'$ blocks. Generating their rational group inside $R$ and adjoining the corresponding unipotent subgroup gives the candidate subdatum. The Cartan logarithm proves that the pure intersection is connected. The grade-one and grade-two intersections are precisely their real and complex linear factors.

Conversely, in the ambient graded automorphism group take the inverse image of the subdatum Lie algebra under the ambient adjoint representation, with the kernel $u$ restored after central quotient. The derivative of the first Hodge character supplies $-\operatorname{ad}\mu$. The other character is recovered by the conjugate-and-bracket formula. The graded intersection argument then identifies the full connected domain. This avoids silently discarding central coordinates or complex translations.

##### Algebraic character bundles

On a split level write the group law

$$
 (v,z)(v',z')=
 (v+v',z+z'+[v,v']/2).
$$

Choose lattices $L_V,L_Z$ with $[L_V,L_V]\subset2L_Z$. For a character $\chi\in L_Z^\vee$, the character section, in the real Betti trivialization, has automorphy

$$
 \phi(v+\ell)=\exp(\pi i\chi[\ell,v])\phi(v).
$$

The alternating form $E_\chi=\chi[-,-]$ is integral and even. In particular the associated symmetric bundle can be constructed algebraically as the rigidified Poincaré pullback along the homomorphism with Riemann form $E_\chi/2$. Its analytic Appell–Humbert multiplier is the one above. The rigidification eliminates the possible base pullback ambiguity by the see-saw principle. Symmetry and the even lattice eliminate the semicharacter ambiguity.

For a torsion section of order $l$, the rigidified theorem of the square gives the canonical trivialization of the $l^2$-th power of the evaluation. A finite étale roots-of-unity cover gives a trivialization of the evaluation itself. The rigidified invariant metrics make it an isometry. Comparison with the Betti trivialization has constant modulus and is holomorphic, hence constant on each connected component.

The determinant frame line is the base canonical automorphy line times the determinant of the Hodge bundle of $V$, with the constant central determinant. Indeed the mixed frame is the annihilator of $F^0$. Its vertical tangent quotient is $V_\mathbf C/V^+\oplus Z_\mathbf C$. The polarization identifies the first dual with $V^+$. The canonical factor is positive on every noncompact simple factor, and the extra Hodge determinant has nonnegative weight.

Combined with the [uniform torsion-grid estimate, lines 1686–1718](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1686), these constructions give the following implication under the algebraic Kuga and torus-torsor identification on the arithmetic levels.

- Positive-index archive sections are algebraic by the finite family of torsion evaluations with injective joint map. The cokernel is locally free by constant rank.
- For algebraic sections, poles at the boundary of those evaluations can be cleared by one sufficiently high base cusp multiplier avoiding any specified finite set of interior points.
- General indices follow by multiplication with sufficiently positive auxiliary indices. Choose them from a rational polarization cone, with sign adjusted to the cotangent convention.
- For $P/T_u$, take finitely many character summands of the ideal under the affine torsor projection. Twist all by the same sufficiently positive relative index and base weight. Their differences annihilate $u$. Finite coset products descend the cuts.
- On such a cover the full Zariski dictionary, existence of some finite weight for each closed set, and the unpriced model construction follow. Z then gives optimal finiteness after the finite-cover argument of [the prior pure comparison, lines 405–410](astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md#L405).

The classical ingredients here are Pink's mixed Shimura torus-extension construction, algebraicity of the Kuga Hodge homomorphisms, the rigidified Poincaré bundle, Baily–Borel and the Appell–Humbert theorem. The comparison is still unpriced.

**SKETCH [implication | unchecked | class]** on the nonisotypic surface. The numerical target below is contingent on four checks. First prove the product Hecke rigidity step with the stated degree threshold, including the simultaneous moves of a relative commensurator block. Next verify the compact CM reciprocity and orbit constants. Finally verify that the first-order graph certificate specifies a normal extension and that the given coordinates yield the required marked cut with a bounded auxiliary parameter. The argument is included in this bucket pending these checks. It is a proposed route to the universal quantifier on supplied models in this class.

#### 1.6 Direct arbitrary-model test on a nonisotypic Shimura surface

Consider the rationally nonisomorphic Lie factors

$$
 \mathfrak l_{\mathbf Z}=
 \mathfrak{sl}_2(\mathbf Z)\oplus\mathcal O^0,
 \qquad
 B_6=(-1,3)_{\mathbf Q},
$$

where $i^2=-1,\ j^2=3,\ k=ij$, and
$\mathcal O=\mathbf Z[1,i,j,(1+i+j+k)/2]$ is the discriminant-six maximal order. Its trace-zero lattice has basis $i,j,k$ and brackets $2k,-6i,2j$ cyclically. The corresponding base is

$$
 Y=Y(1)\times X_6^*,
$$

where the second factor is the Atkin–Lehner quotient with signature $(2,4,6)$. For the coordinate and the order convention see [Baba–Granath, Prop. 3.6](https://doi.org/10.4153/CJM-2008-033-7) and [Chen, §2.3](https://arxiv.org/abs/2511.07814v1).

The full sheet-preserving integral group is the product of the two triangle groups. For the compact factor, a conjugation preserving the trace-zero lattice preserves the order. Indeed for elements $(a+bi+cj+dk)/2$ of integral norm, the parity condition is $a^2+b^2-3c^2-3d^2=0\bmod4$, forcing all four entries even or all four odd. The normalizer characterization follows. The two factors cannot be interchanged.

The Lie subalgebra test is particularly useful here. A factor projection containing the relevant $J$ is a line or the full simple Lie algebra by the rotation on its complementary real plane. If both projections are full, Goursat's lemma gives either their product or a graph of a rational Lie isomorphism. The latter is impossible because exactly one quaternion algebra is split. Thus every special is a product of whole factors and CM points, with the chosen arithmetic marking. There are no diagonal isogeny curves.

Accordingly, on a proper closed input the strict optima on curve components are exactly the pairs of CM points on components of defect one. The other optima are components of the input. This observation reduces the arithmetic and geometric count to an explicit André–Oort problem for the two different triangle groups.

##### A. A Hecke intersection argument with arbitrary complex coefficients

The following is a proposed quantitative proof using E. The surface extension depends on this step.

Use products of $m$ copies of the two base triangle curves, compactifying the modular factors by their cusps. Degree means Segre degree. Let $X$ be irreducible of degree $b$. For a good prime $p>b+3$ consider the coordinatewise cyclic $p^2$-Hecke correspondence $T$. A degree-$p^2$ cyclic Hecke correspondence has degree $p(p+1)$ over either factor.

Suppose a component of $T(X)$ equals $\sigma X$, where $\sigma$ has finite orbit on $X$. Pick $d=\dim X$ independent coordinate functions giving a generically finite projection, of degree at most $b$. The monodromy of the product of the $d$ Hecke covers on the independent coordinates is transitive after this pullback. To see this, the norm-one groups surject onto the local $\mathrm{SL}_2(\mathbf Z/p^2)$ groups by strong approximation. These products have no subgroup of index less than $p$ acting nontrivially on cosets, because the elementary unipotents have $p$-power order and generate. The image of the fundamental group of the generic finite projection has index at most $b$, after deleting the branch locus. Hence all choices of neighbours on the independent coordinates occur on the dominating correspondence.

On a local inverse branch of the projection write the remaining coordinates as holomorphic functions $f_i(z_1,\ldots,z_d)$ in upper-half-plane coordinates. Consider

$$
 R_{ij}=|\partial_j f_i|\,\frac{\Im z_j}{\Im f_i}.
$$

These ratios are preserved on the correspondence because the local actions are hyperbolic isometries. Iterate until the conjugate variety returns to $X$. The independent-coordinate Hecke path endpoints are dense. For the compact factor this follows from strong approximation away from $p$ for the norm-one quaternion group. For the split factor it follows from $\mathrm{SL}_2(\mathbf Z[1/p])$. Even-distance paths suffice and backtracking supplies common path lengths.

For a general starting point, avoid the countably many branch and critical inverse images along these paths. Over a regular open the independent-coordinate projection is finite. The fixed value of each $R_{ij}$ therefore occurs above a dense set of base points, hence above every point of a smaller regular open by closedness in that finite cover. The finitely many real-analytic inverse branches and Baire's theorem give a branch on which the value is constant. Analytic continuation gives the same assertion for the irreducible variety.

If positive, the constant is one by hyperbolic curvature in the $j$-th variable. Applying $\partial_k\bar\partial_k\log R_{ij}=0$ for $k\ne j$ forces $\partial_k f_i=0$. Thus the dependent coordinate is constant or a single Möbius transform of one independent coordinate. Algebraicity gives commensurability of the two lattices by continuation of the branches. No such transform joins the compact and noncompact factors. This proves the weakly special conclusion in the required correspondence test.

In particular, a nonvertical, nonhorizontal curve in $Y$ cannot share a component with its Hecke-transformed conjugate. Bézout in the four displayed projective coordinates bounds its intersection by $2b^2(p(p+1))^2$.

##### B. Bounding the moving part of a maximal special

Let $S$ be maximal special inside a possibly complex-coefficient $X$. Fix the constant coordinates of $S$ and work on its moving coordinates. Denote the degree of the moving part by $L$.

Each block of $S$ is given by commensurator translates $g_i z$ of one independent variable. At any good prime at which the $g_i$ carry the standard local vertex to itself, choose an element of the rational norm-one group of local distance two at $p$, integral elsewhere and sufficiently close to one at the other bad primes of the $g_i$. Strong approximation off the real place supplies it. Simultaneous conjugation by the $g_i$ gives a Hecke move inside the block. This is why the correspondence of degree $p^2$ is convenient.

The product of primes excluded by a single relative commensurator has size at most its projection degree, up to 2 and 3. Locally an excursion of distance $a$ has stabilizer index $p^{a-1}(p+1)$, and strong approximation gives the product of these indices. Consequently the number of excluded primes is at most $2+m^2\log_2(2L)$.

Starting with the sliced input, choose such a good $p$ above its degree. If the current variety is not weakly special, intersect it with its inverse Hecke image and keep a component containing $S$. The dimension falls by A. When the result is weakly special it has no constant coordinate on the moving portion. Maximality gives exactly $S$.

For a conservative calculation put

$$
 a_m=(10^5(m+1))^{m+10},\qquad
 R_m(B)=[2^{m+80}(B+100)a_m]^{20a_m}.
$$

The degree recurrence

$$
 b'\le(2m)!\,b^2(4p^2)^{2m},\qquad
 p\le [2^{m+20}(b+100+\log(2L))]^{20}
$$

through at most $m$ drops gives $L\le R_m(b)$ by absorbing the power of $\log(2L)$. The prime choice here needs only elementary prime estimates.

There are finitely many shapes of this bounded degree. For example, each pairwise commensurator graph corresponds to two subgroups of index at most $L$ in triangle groups with at most three generators. Enumerating their permutation actions, and then the finite normalizer quotients of these subgroups, gives the crude common shape count

$$
 P_m(L)=
 m^m(2L)^m\big((L!)^{20}(100L)^3\big)^{m^2}.
$$

The possible irreducible components of the simultaneous pairwise graphs are covered by this estimate. The graphs are algebraic over $\overline{\mathbf Q}$ by the rational Hecke interpretation. Their field orbits are bounded by the same finite shape count.

##### C. Bounding the isolated CM parameters

Suppose the input is defined over a number field of degree $E_0$. For each moving shape $S_0$, the parameters $c$ such that $S_0\times\{c\}\subset X$ form an algebraic set. Substitute into degree-$b$ separating equations for $X$ and require their coefficients on $S_0$ to vanish. Its degree is at most $m!\max(1,b)^m$ and its field degree is at most $E_0P_m(L)$.

The desired $c$ is a CM tuple outside every positive-dimensional special of this parameter set. Let $t$ be its largest order discriminant. At a prime splitting all its quadratic fields and avoiding the conductors, a common Frobenius squared takes the tuple into its coordinatewise $p^2$-Hecke image. This is the usual CM reciprocity for the modular curve and the quaternionic Shimura curve. The images on the compact factor lose at most the fourfold Atkin–Lehner quotient in the orbit estimate.

The compositum of the quadratic fields has degree at most $2^m$ and log discriminant at most $2^m m\log(2t)$. Under E the [Grenié–Molteni estimate recorded at lines 576–583](astra63_w20_6subagent_closure_pusher_s1_s6.md#L576) supplies the above prime bound with $\log(2t)$ replacing $\log(2L)$. Use the component through $c$ of the intersection with the transformed conjugate. Its field degree costs at most the square of the preceding field degree times the new degree bound. The dimension must drop by A, since a positive-dimensional weakly special containing the CM tuple would be special.

After at most $m$ steps the tuple is isolated. Its field degree is bounded by the same recurrence with both degree and field size entering $B$. Conversely the [imaginary-quadratic estimate $q^{1/4}\le8000h_K$](astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md#L9), the ring-class formula and the factor four give

$$
 t^{1/4}\le136000[\mathbf Q(c):\mathbf Q].
$$

The same logarithm absorption gives $t\le R_m(B)$, with $B$ enlarged by the parameter field and degree bounds. Counting representatives of discriminant at most $t$ is polynomial in $t$ for each fixed axis. The compact reduction is given in D below.

In total a conservative bound for the sum of degrees of the maximal special subvarieties of any algebraic input of degree $b$ defined over field degree $E_0$ is

$$
 \mathcal U(m,b,E_0)=T_{12}((m+b+E_0+100)^{20}). \tag{8}
$$

This deliberately overestimates both recurrences and the factorial shape enumeration.

**Removing the coefficient field for complex curves.** For a nonaxis curve $C$ of degree $\le b$ in $Y$, take the $(b,b)$ evaluation space of dimension $D_0=(b+1)^2$. Choose $j<D_0$ CM points spanning its CM evaluation rows. In $Y^{j+1}$ impose that the evaluation matrix has rank at most $j$. This closed receiver is defined over $\mathbf Q$ and has degree at most $(2D_0)!\max(1,b)^{2D_0}$ in the Segre coordinates.

Every further CM pair gives a CM tuple on this receiver. It lies in a maximal special. On fixing the chosen prefix, the fibre of such a special on the last pair is a finite union of special points or positive-dimensional specials. The rank condition forces that fibre inside the original curve, since the prefix is independent and its annihilator contains all the equations of $C$ of bidegree $(b,b)$. A positive-dimensional special contradicts the nonaxis condition. A zero-dimensional fibre costs at most the degree of the special.

Subject to the preceding tests this gives a uniform bound for the CM pairs on the original arbitrary complex curve, for example

$$
 \boxed{\mathcal V(b)=T_{16}((b+100)^{100})}. \tag{9}
$$

Only **one** additional evaluation slot is needed here. It uses the product description of specials rather than the full repeated-defect argument.

##### D. Lie generators with the actual marking

For the compact factor the norm on the trace-zero basis is
$x^2-3y^2-3z^2$. The rotations represented by

$$
 a=1+i,\qquad b=(3+3i+j+k)/2
$$

have orders four and six projectively, with $ab=3i+k$ of order two projectively. Their norms are two and three. They generate the orientation-preserving triangle group for the discriminant-six normalizer by its signature and area.

The centres are represented on the positive hyperboloid by $i,(3i+j+k)/\sqrt3,(3i+k)/\sqrt6$. The distance from the first vertex to either other one has hyperbolic cosine at most $\sqrt3$. A triangle and its reflection in an edge incident to the first vertex give a fundamental domain of this same radius bound. A CM embedding of order discriminant $-d$ supplies the integral trace-zero vector $\sqrt{-d}$ in the order. After reduction its coefficients therefore have maximum at most $2\sqrt d$.

For the modular factor use the [reduced binary quadratic generator at E3, line 245](astra63_w20_intake7_batch_e_p1_geometry.md#L245) of size at most $d$. Move the resulting product to the required $\Gamma$-orbit using the connected coset graph of the full product group. An index-$\le s$ subgroup needs at most $s$ generator steps, each with conjugation matrix entries bounded by $100$ in these bases.

Thus an actual integral generating set for the least-special Lie algebra has maximum entry at most

$$
 2\cdot600^{s+1}\max(1,d_1,d_2). \tag{10}
$$

Use full coordinate bases in the unrestricted factors. For an arbitrary irreducible $W$ in this product, its least special restricts precisely the coordinates which are constant CM points. This deals equally with CM fibres and isolated points lying on no smaller subvariety.

##### E. Retaining arbitrary $\theta$ and arbitrary admissible $\xi$

Write $X=\Lambda\backslash\mathcal D$ for
$\Lambda=\Gamma\cap G(M)$ and $I=[\Delta_1\times\Delta_2:\Lambda]\le sM^{36}\le s^{37}$. The condition $3\mid M$ makes the marked group torsion-free. There is a finite map $\pi:X\to Y$.

Take any supplied model of size $R\le A(s)$ and weight $k\le R$. For the following proposal require the model to give an algebraic isomorphism on the interior, and use the following route to justify it. Bounded automorphic forms are algebraic by compactification, and `ProjectiveModel.form` gives local regular inverse coordinates from sufficiently divisible interior-generating cusp sections.

There is a concrete graph bound

$$
 G=2I(k+1)^2. \tag{11}
$$

To see this, pass to a product of normal factor kernels of indices $I_1,I_2\le I!$. On the compactified product the supplied coordinates have bidegrees bounded by $kI_1,kI_2$ in the log canonical factors. The two triangle maps have degrees $I_1,I_2$. The Segre graph linear system consequently has top self-intersection at most $2(k+1)^2I_1I_2$. Divide by the generic covering degree $I_1I_2/I$.

The graph field and its integer coefficient cost can both be bounded. Code the RREF of all degree-$G$ equations of the projective graph closure. Require that over $X$ it projects bijectively with no boundary partners, that over $Y$ it is finite of degree $I$ with no exterior partners, and that it has $I$ distinct points over the complement of the branch divisors of the two triangle maps. Require consistency of the RREF with the interior graph. These are first-order conditions.

They leave only finitely many possibilities. There are finitely many degree-$I$ unramified covers of the fixed punctured product by Riemann existence and finite generation. Normalization extends the cover over the branch divisors. On a fixed $X$ the remaining freedom is $\operatorname{Aut}(X)$, which is finite. The universal cover is the bidisk, and a factor exchange would interchange compact and noncompact lattices. Each normalizer projection is discrete. The hyperbolic area lower bound $\pi/21$ for an oriented lattice gives $|\operatorname{Aut}(X)|\le100I$.

Consequently the graph field degree and all its normalized coefficients have the common safe cost

$$
 J_R={\cal E}\!\left(T_{20}((R+100)^{100})\right).
$$

This can use the supplied model parameter's annihilator with the graph isolation. When $R\le A(s)$, $J_R<\kappa$.

Now suppose $K,\delta,D,e$ are exactly as in `ModelBound`, with $K$ containing any admissible $\xi$. The **same** marked image is defined over $K$ by its model equations. An input lift has image under $\pi$ of degree sum at most

$$
 B=G\max(1,\delta)^2.
$$

There are at most $B+B\mathcal V(B)$ optima downstairs, up to the factor $I$ for marking. For components of $V$, use $Z=V$ in the requested `Comp`.

For a remaining CM optimum, first work over $K$ enlarged by the graph field. CM pairs on the nonaxis curve components form a Galois-stable finite set in these coordinates. Its size is bounded by the preceding count times the covering degree. Taking the conjugates of this finite set back to $K$ costs at most $J_R$. Saturate by the full finite $\operatorname{Aut}(X)$, which is stable under conjugation because $X$ is defined over $K$. This finite union is $\Gamma$-invariant and defined over $K$. Degree separation, with descent of vanishing spaces by row reduction, cuts it over $K$. Each desired orbit is a component.

The same orbit bound gives for every constant CM coordinate of a component or optimum

$$
 [\mathbf Q(c):\mathbf Q]\le
 D J_R I^2\bigl(B+B\mathcal V(B)+1\bigr).
$$

Here finite degree over a purely transcendental field preserves the absolute degree of an algebraic number, which explains the single factor $D$. The ring-class estimate and (10) therefore give a bound with **$D$-exponent four** for the least-special generators. In particular, with $n=6$,

$$
 \begin{split}
 100J_R I^3(B+B\mathcal V(B)+1)
 &<T_{135}(\delta+e+\kappa)D^{1/e},\\
 2\cdot600^{s+1}
 \big[136000D J_R I^2(B+B\mathcal V(B)+1)\big]^4
 &<(T_{135}(\delta+1+\kappa)D)^\kappa .
 \end{split}
$$

These inequalities leave more than one hundred tower levels beyond the nonconstant-degree estimates. No inflation of the argument of an existing `ModelBound` is used.

For the integer clause, components of the input are handled by the isolation argument in §1.4. For a CM pair the preceding argument bounds its discriminants with $D$ replaced by the degree of the composite of the model and input scalar fields.

There is also a direct way to bound the **height** of the compact CM coordinate. A CM centre of discriminant $-d$ is fixed by the rational quaternion $10d+\sqrt{-d}$. Its norm is $100d^2+d$, and the rotation angle excludes the stabilizer orders $2,4,6$. Its nonidentity correspondence has bidegrees bounded by $(100d^2+d)^{18}$, using the index of the integral principal subgroup modulo the square of the norm.

A bounded-degree triangle correspondence has a finite normalized algebraic description. Its local branches $y=f(x)$ satisfy the equality of projective connections

$$
 S(f)(x)+Q_2(f(x))f'(x)^2=Q_1(x),
$$

where $S$ is the Schwarzian and, for triangle orders $a,b,c$,

$$
 Q(x)=
 \frac{1-a^{-2}}{2x^2}
 +\frac{1-b^{-2}}{2(x-1)^2}
 +\frac{-1+a^{-2}+b^{-2}-c^{-2}}{2x(x-1)}.
$$

This formula follows from the three principal parts of the Schwarzian of the inverse triangle map. For an irreducible bivariate equation, differentiate implicitly three times and clear denominators to express the identity polynomially modulo the equation. Conversely a local solution is a Möbius identification of the two uniformizations. Algebraicity makes their monodromy groups commensurable, so the candidate correspondences of bounded degree are finite by the same subgroup enumeration as in B. Requiring a nonidentity correspondence and taking its intersection with the diagonal isolates the CM coordinate. The exceptional triangle values $0,1,\infty$ are already small.

Apply bounded elimination and E3, first to these normalized equations and then to the finite inverse images under the actual graph (11). This recovers all marked coordinate ratios, using zero for a zero denominator as in Lean. One primitive scalar for the finitely many marked points of each orbit, and products of their linear point equations, give the individual integer cut.

The graph, degree, discriminant, Schwarzian, fibre and final primitive-element operations fit $A^{\circ 8}(b+s)$, hence the printed $A^{\circ12}(b+s)$.

**Conclusion of this argument.** Subject to the preceding input and finite graph checks, the actual `AnyModelBounds` conclusion holds on the split–discriminant-six product, for all its arithmetic markings, retaining every supplied $\theta$ and every admissible $\xi$. This direct two-factor argument would also give the arbitrary-complex weight-count bound on this surface by (9), applied to images of the bounded-weight input cuts. The quantitative use of E belongs only to Gate C.

#### General mixed obligations

1. **Deck transformations.** On a split cover the rational translations and grading-preserving automorphisms should act algebraically by the rigidified bundle identifications in the character-bundle proposal. In particular, a scaled Betti lift of a torsion translation has to retain its central multiplier. This is needed before using finite descent for an arbitrary noncongruence group.
2. **Numerical estimates.** Neither the torsion-grid norm comparison nor Z's computable degree function prices the construction of the base model, the mixed torsor line bundles, the model coordinates or a bound on the resulting optima at row 26.

The [original open obligation, lines 1676–1726](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1676) is therefore substantially narrowed on the geometric side. The universal mixed qualitative clause remains open.

#### 2.2 Arbitrary torus dimension

The unresolved arithmetic case after §1.2 is an optimal point of multiplicative rank $t\ge2$ on a bounded arithmetic image stratum.

The rank-one argument uses the exact relation lattice and a one-relation saving. At rank $t$, even a suitable multivariate Lehmer bound would generally give a relation covolume involving a product of $t$ heights. The arithmetic isolation step controls one height. Substituting the maximum height for all of them gives an exponent

$$
 t\left(1-\frac1{m-t}\right),
$$

which is at least one throughout much of the required range. The proof in §1.4 cannot be extended by that substitution.

For arbitrary complex coefficients the isolated optimal point count at rank one is also open. The arithmetic rank-one proof and the complex torsion determinant do not imply it.

#### 2.3 Full arbitrary-model transfer

The nonisotypic surface removes diagonal isogenies. Repeated isomorphic simple factors introduce a distinct arithmetic requirement. There is a precise necessary implication in §4 below.

For the new surface, independent review should first examine the product Hecke monodromy in §1.6A, the simultaneous $p^2$-move of a moving block in B, the use of quaternionic reciprocity on the Atkin–Lehner quotient in C, and the bounded Schwarzian correspondence encoding in E. These geometric inputs require review.

### S4-R2 · From finite samples to an arithmetic residual

**SKETCH [implication | unchecked | universal].** The open checks here are effective construction of the negative certificates over entire parameter strata and effective spreading of the terminal quotient. The finite-sample theorem in §1 has no such dependency. In the following proposal all outputs involving recursive growth remain unpriced.

#### 1.4 Row 36 — effective geometric classification and an exact residual test

[trusted_external_import] EV, Vojta 13.1 and the indicated good-model result are used only with their individual hypotheses.

The previous S4 construction uses an unspecified dimension-dependent pluricanonical degree. It can instead use finite positive and negative certificates for domination.

The additional named premises are the smooth-good-model corollary at the frozen 034 paper pin, [statement locator:142](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L142), the geometric exceptional-locus theorem Vojta 13.1, and classical MRC fibrations, BDPP and addition over a general-type base.

For a geometric smooth projective model $Y$, iterate as follows.

* If $Y$ is uniruled, pass to its maximal rationally connected quotient.
* Otherwise use a good model of $Y$, and pass to its Iitaka base when its Kodaira dimension is smaller than $\dim Y$.
* Stop at a point or a positive-dimensional general-type model.

Every dominant rational map of $Y$ to a general-type variety factors through each step. For rationally connected fibres this follows from the absence of rational curves through the geometric good open. For an Iitaka fibre $F$ of Kodaira dimension zero, a positive-dimensional image meeting that open would be of general type. Resolve the map from $F$. A nonzero pluricanonical section restricts nontrivially to its generic fibre, whose Kodaira dimension is therefore nonnegative. Addition over a general-type base contradicts $\kappa(F)=0$.

Hence the final quotient is positive-dimensional exactly when `Dominates` holds.

These are searchable certificates. A negative certificate consists of a tower ending at a point, with geometrically connected generic fibres certified as rationally connected by a dominant two-point evaluation family, or of Kodaira dimension zero by the good-model exceptional-divisor certificate with trivial semiample part. Positive certificates use rational maps, smooth models and a generically finite pluricanonical system. The algebraic searches for good-model certificates are described in [Closer 1:244–250](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L244). Spreading and Noetherian induction make the classification effective on bounded algebraic families.

There are two consequences.

**A. Exact residual test at the original $B$.** For fixed $N,\sigma$, construct the constructible counterexample locus using the existing sample dimensions, or §1.1 on curves. Encode the arithmetic field by a monic polynomial of degree $q\le\sigma$, its chosen root $\alpha$, and rational polynomials in $\alpha$ for all sample coordinates and defining coefficients.

Irreducibility of the encoding polynomial need not be tested. Existentially eliminate $\alpha$ over the algebraic closure. A rational parameter point with any witnessing root supplies a field of degree at most $q$. Conversely every original number-field failure has such a presentation.

This gives a constructible locus over $\mathbf Q$ whose rational points are exactly potential failures. Resolve its components, treating overlaps and exceptional closed subsets separately.

On any component admitting a positive-dimensional general-type quotient over a finite constant extension $L$, obtain a fixed smooth projective general-type target $Z/L$. Its $L$-points admit a computable proper cut. Indeed choose $aK_Z-2H$ effective for a very ample $H$, use the big error bundle $aK_Z-H$, the exact Segre presentation and tolerance $1/a$, degree one and empty boundary. Prescribe an integer $C<-\log|\operatorname{disc}L|$. Off the solver cut, the inequality implies

$$
h_H(P)\le a(R_L+C)<0.
$$

This is impossible. Here the imported solver is precisely *EffectiveVojta.lean:954–987,1013–1053* *(pinned Tier-1 external import)*, `Solvers.prescribed_correct` at `0a7d702b`. The required height identity uses *its presentation definition:638–680* *(pinned Tier-1 external import)*.

Pull back this cut, include indeterminacy, and recurse. Intersect non-rational components with conjugates where necessary. Dimensions strictly drop.

The resulting **finite list of open varieties admitting towers to a point as above** has a rational point on some member iff the original $(N,\sigma,B)$ test fails. This is an exact reduction without increasing $B$. It does not decide rational-point existence on those remaining varieties.

**B. A recursive uniform bound.** In the qualitative fibre-power proof of [S4:1026–1036](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1026), the terminal quotient above is canonical as a subfield, because all general-type quotients factor through it. This gives Galois descent over a parameter stratum. Apply Abramovich's high fibre-power theorem, search for the resulting dominant map to a fixed general-type target, and use the degree-one prescribed cut just proved.

On a dense parameter open, its pulled-back equation is generically nonzero on each fibre power. If the degree-filtered evaluations of rational fibre points span the full dual space, their tensor products span the corresponding tensor power, contradicting this equation. Recurse on the parameter complement, then on geometric components, as in S4. Restriction of scalars handles bounded-degree fields.

This would yield a **recursive format bound** under the named imports and classical theorems. Its comparison with the printed row 23 remains open.

#### S4-R2 · Missing numerical input on curves

The §1.5 argument isolates a smaller sufficient arithmetic input for **every dimension-one case**, including arbitrary fields.

It suffices to prove on the three-marked line

$$
(1-\eta)h(z)\le N_{0,1,\infty}(z)+R_F+C(d,\eta)
$$

at the rational tolerances $\eta=1/(4\ell m)$ occurring above, with $C(d,\eta)$ below the available tower envelope. Use $W(T)=T$ in the construction, now evaluating $\beta(t)$ in $F$. No further geometry or unknown exceptional equation is required for the curve proof.

The new §1.7 uses only P48 when $\ell m<48\deg(K_C+D)$. For that class one must still justify P48, including its explicit constant. Outside that range, the fixed tolerance can use up the whole saving from Riemann–Hurwitz. The frozen varying-base theorem gives a subpower error with unspecified constants, as *UnboundedVojta.lean:262–298* *(pinned Tier-1 external import)* shows. Its statement does not supply this numerical comparison.

| File | Exact remaining obstruction |
|---|---|
| 06 | General ordinary-form row-17 arithmetic pricing and the compact analytic premise for unrestricted `HyperbolicFinite`. |
| 07 | Unrestricted field and higher-dimensional row-17/19 estimates, plus the marked logarithmic analytic implication. The full search promise retains the compact analytic dependency from S4. |
| 08 | Pointwise estimates outside the priced curve class. `SizedDataExist` is already available independently. |
| 36 | Rational points on the residual varieties of §1.4, or a numerical comparison of the recursive uniform bound with row 23. |

Hodge H.1 at the frozen 382 paper pin is an arithmetic transport statement. Its [recorded quantifiers:56–58](astra63_w20_hodge_h1_and_3exports_audit.md#L56) do not provide degrees or coefficient heights for the necessary exceptional equations. That numerical premise remains open.

**Exact link to SH.** On $(z,1-z,-1)$ use SH at $n=2$, where $P=1$, with base $\mathbf Q$, extension $F$, $b=d$, $u=1$ and $\epsilon=\eta/(1-\eta)$. The radical equals the three-marked truncated count, the relative charge is at most $R_F$, and the projective height dominates $h(z)$. This supplies the required form with additive constant $(1-\eta)\max(C,0)$. The missing input is a numerical upper bound for that particular $C$. The points $0,1,\infty$ are handled separately. In a specialization through H keep $\deg(c_0)>\max(aM+b_0,2M)$ as in [Round 1](astra63_w20_6subagent_closure_pusher_s1_s6.md#L953). Neither H nor a prescribed cut from EV supplies this price.

### S5-R2 · Remaining image and fixed-torsion obligations

**CONDITIONAL [implication | unchecked | class].** The exact remaining Serre tests are the three in [the residual register, 315–327](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L315). With $T_2(x)=2^{2^x}$, $T_3(x)=2^{T_2(x)}$, the three tests require SL in the following cases.

1. Every non-CM curve at $p>T_3(20)D^4$, including $p\mid\Delta_K$.
2. Every rational non-CM curve at $p>T_2(161)$.
3. Genuine quadratic $j$, unramified $p$, in
   $$
   T_2(1010008)(2+\lfloor\log_2|\Delta_K|\rfloor)^{120}<p<16T_3(20).
   $$

The analytic exclusion uses the indicated $g_2=c_4/12,\ g_3=c_6/216$. Any torsion basis supplies the additive injection and range. Weil pairing supplies the determinant, surjective at unramified $p$ by cyclotomic total ramification. This matches [Serre 25–35, 47–57, 67–77, 87–109](../../statements_only/statements_only/SerreUniformityQuestion.lean#L25).

A sufficient single estimate from §1.6 is $U_8(2GD)\le R(D)^8/4$, where $R(1)=T_2(161)$, $R(2)=3^{120}T_2(1010008)$, and $R(D)=T_3(20)D^4$ thereafter. For the nonsplit family alone $R(D)^{16}/2$ suffices. The frozen statements do not supply those prices.

For Torsion the simple-factor reduction [Closer 2 R2, 86–90](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L86) leaves geometrically simple non-CM varieties. The new height estimate removes a large explicit portion of this class. The unbounded-height portion remains.

### S6-R2 · Two missing estimates

**CONDITIONAL [conjecture | unchecked | universal].** Two unresolved steps survive.

* **Exact constants.** The frozen theorem chooses $P$ after dimension, tolerance and ratio-degree cap, then $C$ after $u$. Neither the polynomial degree nor $C$ has a numerical bound in its statement. No comparison of (A) with $T_9$ is established.
* **Unbounded valuation-order complexity.** The new quantile splitting proof pays for selecting exceptional classes. If the number of distinct valuation orderings greatly exceeds $L$, the binomial selection cost need not fit. The product deficit has yet to be converted into a suitable low-complexity cover, or into a corresponding weighted selection bound.

The earlier reduction from unrestricted `ThreeSets` to `ManyTerms` remains available at its own printed threshold, [S6:1367–1371](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1367).

## 3. HUNCHES & UNEXPLORED BRIDGES

### S1-R2 · Degree-16 continuation

**HUNCH [conjecture | unchecked | class].** The best remaining degree-16 analytic target is the continuation of $U$ in §1.3. One possible approach is quadratic-twist averaging of the self-Rankin logarithmic derivative at $s/2$. In the absolute convergence region, averaging independent local signs removes odd powers and retains precisely the desired even powers. Continuing that average through the original convergence boundary requires uniform analytic control absent from the termwise continuation. This is a hunch only.

For the nonsolvable case the new distinction is between vanishing of weighted negative mass and boundedness of the unweighted squared negative mass. The latter invokes Booker's finite-pole theorem over $\mathbf Q$. No arithmetic upper bound for (3) or (4) has been established.

### S2-R2 · Cubic fibres and the quintic sieve

**HUNCH [conjecture | unchecked | class].** The most interesting structural connection is between (13) and the high-rank obstruction in §1.2. A failure of $g=3$ demands many high-rank elliptic fibres over the **same** permutation module $E[2]$, each with many integral representatives. The six-point products give a way to seek joint restrictions on these fibres using their shared virtual-unit group. Ordinary sphere packing treats the fibres independently.

A second candidate is to exploit simultaneous codimension-two local degeneration of the quintic Pfaffian model at every tame prime dividing an $A_5$ discriminant. The remaining $37/240$ gap suggests that the relevant counting information must involve a large product of such primes, extending beyond individual coefficient-box side lengths.

### S3-R2 · A model on the two different factors

**HUNCH [conjecture | unchecked | class].** A useful next step is to prove `ModelHeights` existence on the same nonisotypic surface through bounded Belyi data, independently of the supplied-model argument.

Choose normal factor cores of the two projections with indices at most $I!$. On the two compactified curves of degrees $I_i$ over their triangle lines, Riemann–Hurwitz gives

$$
 2g_1-2+c_1=I_1/6,\qquad
 2g_2-2=I_2/12 .
$$

Consequently the degree-$I_i$ pullbacks of $\mathcal O(1)$ are very ample and realized by weight twelve, using the cusp-vanishing adjustment on the first factor. The product over the two cores has a finite deck quotient giving the specified marked group. Invariant sections of power $2|H|+1$ separate the quotient orbits and tangent directions by interpolation and finite products.

The curves with the specified three branch profiles have finitely many isomorphism types by Riemann existence. Embed by the complete pullback systems, recording the first two sections defining the triangle map. The remaining basis changes form algebraic orbits. A generic linear slice of their dimension isolates a representative of each required orbit. The degree of the bad slice locus can be bounded by the same finite elimination, permitting a bounded integer choice of slice. This offers a direct route to the coefficient budget $A(s)$.

The unfinished detail is the uniform first-order parameterization of the deck-linearized systems and the extraction of their invariant homogeneous coordinate equations with the exact marked subgroup. It is separate from the supplied-model proposal.

### S4-R2 · Higher-dimensional projections

**HUNCH [conjecture | unchecked | class].** The most promising extension of §1.5 is to construct several curve projections whose combined heights control the original tuple and whose marked fibres all map into the supplied boundary. This works directly on Segre products of the priced curve pairs. General fibrations require an additional comparison of vertical divisors and specialization heights.

### S5-R2 · Isogeny classes with level

**HUNCH [conjecture | unchecked | class].** The most promising common input is a **degree-polynomial count restricted to the constructed isogeny classes** on $\mathcal A_8(97)$. The graphs and isotropic summands force many distinct marked points over one field. The same estimate would address totally imaginary elliptic torsion and the three residual Serre ranges. No polynomial upper count is proved here.

### S6-R2 · Conditional product entropy

**HUNCH [conjecture | unchecked | class].** The most promising remaining step is to combine the unconditional rare-coordinate convolution entropy bound in [S6:1541–1577](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1541) with the quantile split above. It would suffice to find a large subset with a small number of effective ordering classes after paying for genuinely diffuse coordinates through product entropy.

A useful refinement is that for a vector $V$ consisting of coordinates of small **unconditional** marginal entropy, the convolution argument applies directly with $W$ empty. Hence the multiplicative deficit forces substantial entropy conditional on $V$. The obstruction is the collection of many individually informative, highly dependent coordinates whose conditional residual entropy is small.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### S1-R2 · Tensor-degree obstruction

**[counterexample | unchecked | class] No linear discrepancy assembled from degree-at-most-three tensor operations can solve the degree-16 problem when its coefficients are insensitive to the central sign.**

This includes the standard character, Rankin square, symmetric and exterior square, Adams square, all three tensor-cubic Schur functors and their duals. Normalize a reciprocal seventeenth-root spectrum and put
$$
t=\operatorname{tr}A,\qquad u=\operatorname{tr}A^2.
$$
Averaging the proposed nonnegative discrepancy at $g,zg$, with candidates $A,-A$, kills its odd-degree part. The remaining discrepancy must be
$$
\alpha(t^2-1)+\beta(u+1).
$$

The following obstruction even uses traces in the quartic subfield. Let $r_i=\sum_{a\in\{\pm i,\pm4i\}}\zeta_{17}^a$, with the four orbits indexed by $1,2,3,6$.

Use spectra with multiplicities two on each of the orbits $2,3$, then one on orbit 1 and three on orbit 2, then all sixteen eigenvalues equal to 1.

For the first, $t=2(r_2+r_3)$, $u=2(r_1+r_6)$. For the second, $t=r_1+3r_2$, $u=r_2+3r_1$.

Elementary cosine Taylor bounds give
$$
2.04<r_1<2.06,\quad -.50<r_2<-.48,\quad
.33<r_3<.36,\quad -2.92<r_6<-2.89.
$$
Hence the first two spectra both have $t^2-1<0$, while $u+1<-.66$ and $u+1>5.62$, respectively. They rule out $\alpha>0$. For $\alpha<0$, the all-ones spectrum demands $\beta\ge15|\alpha|$, whereas the first spectrum demands $\beta<2|\alpha|$. Finally $\alpha=0$ forces $\beta=0$.

The averaged discrepancy is identically zero. Since both original discrepancies were required nonnegative, both must vanish. This excludes the whole stated repair class. The fourth-degree discrepancy in §1.2 escapes it.

These are compatible local spectra. No automorphic realization is asserted.

### S2-R2 · Exponent and ramification losses

**BARRIER [counterexample | unchecked | class].** The items below concern the named inferences only.

* The original prime-only dihedral collision proof retains logarithms at $g=7$. Replacing the prime set with primitive ideals while using a common fixed cutoff still leaves $A_D^2/L_D$ in the off-diagonal inequality. The varying cutoff and reciprocal moment in S2 §1.3 address precisely that loss.
* Allowing all ramified degree-one primes in the general EV argument fails when the relative total ramification index divides $\ell$. The valuation calculation in §1.6 isolates the obstruction.
* The spherical calculation alone cannot reach cubic $g=3$ with the present height gap. The fixed-point inequality requires a code exponent at most $1/3$ in the idealized zero-loss case. The classical asymptotic packing exponent is approximately $0.4014$.
* A bound for finite-order Hecke $L$-functions does not provide the corresponding zero theorem for arbitrary elliptic-curve $L$-functions. No such rank deduction was used.

These are method limitations. None refutes the archive statements.

### S3-R2 · Three invalid shortcuts

**BARRIER [counterexample | unchecked | class].** The items below concern the named inferences only.

- The assertion for literally unrestricted $\xi$ is false because `ProjectiveModel.alg` itself excludes transcendental parameters. Every admissible $\xi$ is the meaningful strengthening.
- Z's mere computability gives no comparison with a particular Ackermann row. A computable majorant may grow faster than any fixed row.
- A graph with bounded field degree does not itself preserve the integer budget. Substituting an inflated input into $A^{\circ12}$ can exceed the original cap. The surface proposal seeks to construct the individual arithmetic coordinates by bounded elimination before spending the large output allowance.

The existing direct-sum `cen` and finite-grid alias warnings remain active at [ACTIVE_ERRATA, line 149](ACTIVE_ERRATA.md#L149).

### S4-R2 · A missing contact and two price failures

**BARRIER [counterexample | unchecked | class].** The items below concern the named inferences only.

1. **Rational powers with a missing contact.** For $t=6\zeta_3$, $t^3=216$, and $5\mid216-1$. But $N_{\mathbf Q(\zeta_3)/\mathbf Q}(1-t)=43$. Thus one cannot assume a prime over every rational contact meets the specific branch $t=1$. The extra-preimage term in (4) repairs this loss.

2. **Fixed-tuple ordinary-to-log conversion.** The factor $(\prod t_i)^m$ can require the full extra numerator degree $mn$, including after denominator changes. The [later counterexamples:486–505](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L486) survive. The present curve argument bypasses this conversion.

3. **Computability versus the printed bound.** Even granting the proposed recursive construction in S4 §1.4 leaves a size comparison. They give no upper bound on the running time, output degree or coefficient mass of the solver sufficient to claim row 23.

### S5-R2 · Bridge B and the field condition

**BARRIER [counterexample | unchecked | class].** The items below concern the named inferences only.

- The literal Lang–Silverman constant does not numerically imply the printed torsion constant. The rank-zero specialization itself is valid.
- A non-CM elliptic curve over an arbitrary CM base can have full SL image and its entire odd prime-power level over $M$. The [recorded construction, 285–292](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L285) and [erratum 98](ACTIVE_ERRATA.md#L98) retain the growing field degree. They do not refute the archive.
- The compact nonsplit curve has empty geometric exceptional locus here. Its unresolved quantity is the additive height constant. A positive slope alone gives no moving-level exclusion.
- Controlling only the largest prime divisor leaves both the primary exponents and the simultaneous product unpaid.

### S6-R2 · Radicals and exceptional cuts

**BARRIER [counterexample | unchecked | class].** The items below concern the named inferences only.

* **Direct radical charging on squarefree cubes is insufficient.** After removing a common divisor, a positive squarefree-product tuple has maximum coordinate at most the product of its varying primes. The direct height inequality with coefficient $1+\epsilon$ is automatically satisfied. The primitive example $1+6=2+5$ illustrates this. The telescopes amplify height through repeated use of the same primes.
* **Primitivity does not certify cut avoidance.** For dimension $n\ge3$, any valid imported polynomial may be multiplied by an arbitrary nonzero homogeneous factor. The primitive tuple $(1,6,-2,-5)$ lies on $6X_0-X_1=0$. The dominance and grid arguments above are essential.
* **The exceptional-fibre theorem alone does not count high-dimensional fibres.** A degree-one proper subspace of an $m$-variable sum hyperplane already has dimension $m-2$. Additional structure is needed to turn its degree into a subpower cardinality bound.

These are scoped obstructions. None refutes `ThreeSets`.

## 5. DO-NOT-REDO & KILL CRITERIA

Use the following tests before extending an argument.

1. **S1.** If the continuation only controls all powers together, stop before applying Landau to the even subsequence. If the central sign is averaged and the tensor degree is at most three, use the two-period obstruction in §4. A binary Dedekind claim still needs the 73-dimensional test.
2. **S2.** If the dihedral main term has a positive log power at $p=5,g=7$, the endpoint is unpaid. If a quartic box estimate loses a factor of the projected shear index, do not sum (7). If testing the cubic triple sums, a single collision excludes injectivity but leaves the aggregate bound (13) open.
3. **S3.** If a new bridge treats only the neutral centre, check the actual vector quotient with the étale-algebra construction first. If the map changes the supplied coordinates, omits an allowed overgroup or relies on a model-dependent multiple of the printed input, stop. If the height substitution has exponent at least one, the isolation argument cannot absorb it.
4. **S4.** If a branch at infinity has no integral normalized expansion, stop the jet argument. If a good prime hits a surplus preimage, include it in the height budget. Keep the distinction between raw and normalized counts. If a fibre argument returns a recursive degree without a comparison to row 23, retain only the unpriced conclusion.
5. **S5.** If the count constant exceeds $(C_gd)^{C_g}$, keep the rational inference at the actual constant. If no complex conjugation fixes the ground field, use the graph over the compositum or a separate argument. If a varying-level estimate retains $C_{p,D}$, it cannot by itself yield the required uniform range.
6. **S6.** If the selected residue data do not pay for the remaining spread or the number of class choices exceeds the loss allowance, keep the conditional entropy inequality only. If either SH parameter is unpriced, retain (A) explicitly. Disjoint summation proceeds one family at a time.

### Proposed ACTIVE_ERRATA.md rows

These rows are ready for the coordinator. The tracked [errata ledger](ACTIVE_ERRATA.md) is unchanged. The audit column identifies the proof or obstruction to check, with status unchecked throughout.

| Source | Claim or inference | Verdict | Replacement or guard | Evidence |
|---|---|---|---|---|
| Round 2 S1 | A centrally sign-insensitive linear test in tensor degrees at most three separates the order-17 spectra | **REFUTED** | The quartic period vectors force both even coefficients to vanish. The positive square of the second trace needs extra continuation. Tetrahedral induction leaves the degree-73 join sign. | §4 S1 |
| Round 2 S2 | The existing packing exponent gives all cubic 2-torsion at $g=3$, and all ramified linear primes can be used | **BARRIER** | The fixed point requires an exponent at most one third before losses. Exclude singleton relative fibres with ramification index dividing the torsion exponent. | §4 S2 |
| Round 2 S3 | Any auxiliary scalar is admissible and a computable fixed-model degree gives the printed bound | **QUALIFY** | Require the polynomial annihilator for the same coordinates, price the arithmetic equations, and retain the least-special Lie generators. Two split factors force the isogeny bound (12). | §4 S3 |
| Round 2 S4 | Rationalizing $t$ sends every contact back to the same marked branch | **REFUTED** | At $6\zeta_3$ the rational cube meets one modulo 5 while the norm of the original difference is 43. Charge all surplus preimages. Preserve the $+b_0$ term in specialization. | §4 S4 |
| Round 2 S5 | The stated Lang–Silverman count by itself proves the printed torsion inequality | **REFUTED** | Rank and height zero give the rational count at its actual constant. Already $D=d=1$ violates the proposed comparison. Supply a smaller constant and separately control fixed torsion. Keep the real-place hypothesis for the residual commutator shortcut. | §4 S5 |
| Round 2 S6 | Primitive squarefree product tuples automatically force sharp higher abc growth or avoid the cut | **REFUTED** | The radical covers the maximum and $(1,6,-2,-5)$ can lie on an allowed additional hyperplane. Use a dominant telescope, prove avoidance and price the polynomial and height constant. | §4 S6 |

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Fourth-degree discrepancy at order 17, cubic and quartic 2-torsion subclasses at g=3, mixed integer translation quotients through dimension three, full central actions on polarized pieces, unchanged curve sample bound, simultaneous torsion on products, and almost all coprime selections at the printed threshold. [implication | unchecked | class] E gives solvable Dedekind below 648 and dihedral quintic Malle through g=7. A0 pays curve boxes of degree one. With the separate P48 hypothesis, the two curve boxes hold over all fields for Belyi degree below 48 times the log-canonical degree. SH gives a uniform conditional residue bound. [theorem | unchecked | finite_test] 178926 positive checks and 287 of 287 mutations rejected."
  open_assumptions: "[trusted_external_import] openai/math@0a7d702b E, G, A0, SH, TV, EV, UV, H, Z and the paper inputs as identified in the report. Open are even-power continuation and prime signs, unrestricted support and rank estimates, local quartic prices, arbitrary marked models and higher-rank counts, the additional P48 estimate and smaller count hypotheses, numerical exceptions and uniformity, unrestricted images and fixed torsion, effective SH constants and unrestricted ordering selection."
  hunches: "Twist averaging, cubic six-point products, finite Belyi data for the nonisotypic surface, joint marked projections, a count in specified eightfold isogeny classes and conditional product entropy."
  refuted: "Tensor degrees at most three with central averaging, the bare cubic packing endpoint, unrestricted scalar transfer, a single rationalized contact branch, the full Lang–Silverman constant comparison, and primitive tuple avoidance without a grid. The limitations concern the methods."
  do_not_redo: "If only the complete Rankin series is controlled, stop before even extraction. Retain the conductor weight, model, branch, ground field and aggregate entropy costs. Never infer a printed height budget from existence alone."
  gate_c_delta: "Zero additional anchors or files. Gate C remains 1/6 paper and 3/41 files, with a separate ERH kernel replay at 17f07df. Gate D remains 0/6 and 0/41. New whole files 0/12 at either gate."
  research_leverage: "HIGH — the positive local discrepancy, arithmetic torus extension and simultaneous residue estimate isolate new analytic or arithmetic obligations with explicit tests."
  audit_needed: "Primitive and central blocks, analytic continuation and prime sampling, weighted moment and packing, Ax and jet multiplicities, rational torus and marked graph, curve branch costs, period and moduli constants, quantile extraction and SH charge."
  next_attack: "Establish regularity of the even-power Rankin difference U near the real half-line above one half, with at most a simple pole at one half."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_6subagent_closure_pusher_r2_s1_s6.md 5c8341473b7e9fe90aef6640c14a2e86e87e0e53ca82e1422a0e6720cb0d4336"
    verifier: "attacks/checks/astra63_w20_6subagent_closure_pusher_r2_s1_s6_check.py 336357d1dc57b7a59b35416f038100bebc2c76e3ef67071bfbb5eb65f7e7b542"
    inbox: "wiki/inbox/20261213-062000_astra63-w20_6subagent-closure-pusher-r2_a6c6.md b1cf4a9a901b4b38b943bbc974cc65b57ee2a2615db8ce25912788e35a62bec0"
```
