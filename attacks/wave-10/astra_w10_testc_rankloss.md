# Wave 10 · Test C after rank loss

**A three-prime CM evaluation has strict Test C margin $\log(1105/294)>0$ in degree three. It forces rank two. The surviving determinant has sharp margin zero.** More generally, if $K$ is the evaluation kernel and $L_c$ a finite-index source carrier, charging the full source index gives the sharper ceiling $-\log[K:K\cap L_c]$. The conclusion holds for every finite-rank integral linear evaluation into a discrete lattice, with its induced archimedean metric. The three-prime example supplies no improvement in either of November's two lift-cost inequalities. Research pin `1799bf84789901a6f9e4a1bbb54ec3ccda32ffb2`. [Prior full-rank test](astra_w10_core_isdisc_formsle_km.md#L61-L69) · *Original strict criterion* *(private archive)*

## The image determinant and the exact defect

Let $F:L=\mathbb Z^N\to\mathbb Q^t$ be the evaluation map. Choose $q>0$ with $f=qF$ integral in a target lattice $\Lambda$. Put $K=\ker f$, $I=f(L)$, $S=\operatorname{span}_{\mathbb R}I$, $P=\Lambda\cap S$, $r=\dim S$ and $d=[P:I]$. The subgroup $K$ is saturated because the target is torsion-free. Thus $L/K\simeq I$ has rank $r$, $\operatorname{rk}K=N-r$, and $P$ is the saturation of $I$ in $\Lambda$. The Lean construction takes the real span and restricts both lattices to it, even for $r=0$. [Support, kernel and quotient](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L19-L80)

In integral bases, take the nonzero Smith factors $s_1\mid\cdots\mid s_r$ of $f$. Then
\[
  P/I\simeq\bigoplus_{j=1}^r\mathbb Z/s_j,\qquad
  d=\prod_{j=1}^r s_j=\gcd\{|\det f_{A,B}|:|A|=|B|=r\},\qquad
  v_p(d)=\sum_{j=1}^r v_p(s_j).
\]
Indeed, unimodular row and column operations preserve the ideal of minors by multilinearity and invertibility. On the Smith diagonal the formula follows by inspection. All higher minors vanish. The empty minor is $1$, so the zero map has $d=1$. At fixed positive $r$ and fixed $N-r$, the diagonal with surviving entries $1,\dots,1,h$ realizes every $d=h\ge1$. Rank loss alone therefore determines no finite divisibility bonus. Lean proves the finite cyclic quotient and its product on the support. The verifier independently computes the gcd of all maximal minors and the ordered Smith factors. [Smith quotient](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L54-L78) · [Minor and basis certificates](../checks/astra_w10_testc_rankloss_check.py#L76-L106)

Equip $S$ with the metric induced from the ambient archimedean space. Write $V_0=\operatorname{covol}_S(P)$ and $V=\operatorname{covol}_S(F(L))$. Fundamental-domain volumes give
\[
   \operatorname{covol}_S(I)=dV_0,\qquad V=dV_0/q^r .
\]
This identity also follows by taking a basis of $P$ and the Gram determinant after integer basis change. Replacing the metric multiplies both supported covolumes by the same factor. If $D\mid d$ is the forced divisor of the cleared determinant, $D>0$, $H=\log V+h$ and $C=\log(q^r)+c$ with $h,c\ge0$, the exact margin is
\[
  \log D+\log V_0-H-C=-\log(d/D)-h-c .
\]
Equality is attained at every image by taking the whole supported index and the measured costs. For the least determinant-line clearing, write $d/q^r=n/m$ in lowest terms. Then $V=(n/m)V_0$, $C=\log m+c$, and a forced $D_*\mid n$ gives $-\log(n/D_*)-h-c$. This version charges just the denominator that survives cancellation. [Covolume, defect and equality](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L83-L133) · [Reduced rational coefficient](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L168-L185)

There is also an exact Euclidean check which keeps the volume of the kernel visible. In standard integral coordinates let $B_P,B_K$ be integral bases of the primitive support and kernel. For integral $A=f$, write the Smith factorization as $A=B_P\,\operatorname{diag}(s_j)\,R$. Here $R$ consists of the first $r$ rows of a unimodular inverse and $B_K$ of the complementary columns of the unimodular matrix. Complementary minors of these two blocks agree up to sign. Each maximal minor of $A$ factors into $d$ times the corresponding minors of $B_P$ and $R$. Summing squares and applying Cauchy–Binet twice gives
\[
 \sum_{|J|=|T|=r}\det(A_{J,T})^2
 =d^2\det(B_P^\mathsf{T}B_P)\det(B_K^\mathsf{T}B_K).
\]
Thus the product of nonzero singular values includes a source-kernel covolume. The image covolume alone is $d\sqrt{\det(B_P^\mathsf{T}B_P)}$. The computation checks this identity separately from the positive-metric image calculation. [Exact coarea check](../checks/astra_w10_testc_rankloss_check.py#L76-L106)

## Where the carrying cost goes

For a finite-index $L_c\subset L$ define
\[
 a=[L:L_c],\quad b=[K:K\cap L_c],\quad c=[I:f(L_c)].
\]
The surjection $L/L_c\to I/f(L_c)$ has kernel $(K+L_c)/L_c\simeq K/(K\cap L_c)$. Hence $a=bc$ and the carried image index in $P$ is $d_c=dc$. Prime by prime, $v_p(d_c)-v_p(d)=v_p(a)-v_p(b)$. Relative to the original rational image height $\log V+h$, charging $\log(q^r)+\log a+e$ gives, for $D\mid d_c$,
\[
 \boxed{\log D+\log V_0-H-C=-\log b-\log(d_c/D)-h-e.}
\]
Here $h,e\ge0$. Charging just the image carrier replaces $a$ by $c$ and removes the kernel deficit. Equivalently, measuring the carried image volume directly already includes $c$. These are two ways to account for the same image change. The squared-Gram convention in `grh-compact` doubles the logarithms of volumes and carrying indices. [Kernel and image index proof](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L136-L166) · [Compact `IndexLe`](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L531-L549)

A strict margin can certify a smaller rank at a *proposed* exterior degree $k$. Suppose independent local conditions give $D\mid\det A_{J,T}$ for every cleared $k$-minor, and an archimedean estimate gives $|\det A_{J,T}|<D$ for every such minor. All vanish, so $\operatorname{rank}_{\mathbb Q} A<k$. To see the converse used here, rank at least $k$ supplies $k$ independent rows and then $k$ independent columns of that row submatrix. The resulting square determinant is nonzero. After rank loss the determinant line must be recomputed at the surviving degree. This is the precise distinction between forcing a dependence and claiming a positive margin on that line. Local conditions at different primes have to apply to the same proposed minor for their coprime factors to multiply. [Kernel-checked rank criterion](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L189-L246)

## The elliptic graph and a finite strict test

For $E:y^2=x^3-2x$ the automorphism $[i](x,y)=(-x,iy)$ acts by $i$ on the invariant differential. The complex period lattice is consequently a torsion-free rank-one $\mathbb Z[i]$-module. Since $\mathbb Z[i]$ is principal, that lattice is homothetic to $\mathbb Z[i]$ and its multiplier ring is $\mathbb Z[i]$. Squaring $a+bi$ to get $-2$ would give $2ab=0$ and $a^2-b^2=-2$, which have no integer solution. The characteristic-zero degree-two endomorphism used here is $[1+i]$. Writing $Q=P+[i]P$, the chord law gives
\[
 x_Q=-i\,\frac{x^2-2}{2x},\qquad y_Q=-(1+i)y\,\frac{x^2+2}{4x^2}.
\]
The section $2ixx_Q$ has rational values $x^2-2$ on this graph. The determinant is over $\mathbb Q$ on these evaluations. The computation uses no absolute trace. [CM equation and evaluations](../checks/astra_w10_testc_rankloss_check.py#L109-L160)

At $P=(-1,1),(2,2),(9/4,-21/8)$ evaluate $1,x^2,2ixx_Q$. Clearing just the third row by $16$ gives
\[
 A(a,b,c)=\begin{pmatrix}1&1&a\\1&4&b\\16&81&c\end{pmatrix},
 \qquad (a,b,c)=(-1,2,49).
\]
The following two bounds can be established independently, without using the rational identity for the last column to set the determinant to zero.

- At each of $5,13,17$, choose $i^2=-1$ in the prime field and compute $Q$ by elliptic addition there. The column relation is $(2,-1,1)$ at all three primes. Equivalently, the last column is congruent to $(-1,2,49)$ for each prime. Thus $1105=5\cdot13\cdot17$ divides the same cleared determinant.
- Its first two columns give the cofactors $(17,-65,3)$. With only $|a|\le1$, $|b|\le2$, $|c|\le49$, this gives $|\det A|\le17+130+147=294$. Each pair of the three primes has product at most $221$.

For the proposed rank three, $G=\log 1105$, $V_0=1$, $C=\log16$ and $H=\log(294/16)$. The strict margin is $\log(1105/294)=1.3240208466\ldots$. The integral matrix has a nonzero two-minor and the gcd of the cofactors is $1$. Its surviving Smith factors are $(1,1)$, and its primitive and image squared covolumes are both $17^2+65^2+3^2=4523$. In the original rational target metric the primitive squared covolume is $6818$, the image squared covolume is $6818/16^2$, and the reduced line coefficient is $1/16$. With the actual denominator $16$ the surviving margin is exactly zero. Lean proves singularity for *every* integral last column with the stated local residues and size envelopes. [Three-prime Lean certificate](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L259-L288) · [Independent modular additions and both metrics](../checks/astra_w10_testc_rankloss_check.py#L109-L135)

A four-row test adds $P=(338,-6214)$ and the section $(x^3-x)(x^5-x)$. This last column vanishes modulo both $3$ and $5$ by Fermat, with every evaluation denominator a unit there. In the positive metric $B=1_4+vv^\mathsf T$, $v=(1,-1,2,1)^\mathsf T$ and $1_4$ the identity matrix, entrywise clearing uses $q=65536$. On the CM graph the three Smith factors of $qF$ are $(1,65536,50135040)$ and the reduced line coefficient is $765/65536$. The independent $D=15$ gives margin $\log(15/765)=-\log51$. Replacing $Q$ by $[i]Q$ at the second row restores rank four. Its reduced coefficient becomes $45352695627467672095457325/16384$, while the two-prime divisibility still holds. [Matched graph and off-graph matrices](../checks/astra_w10_testc_rankloss_check.py#L137-L163)

### A literal square root of minus two in characteristic seven

Over $\mathbb F_{49}=\mathbb F_7(i)$ define
\[
 R(x)=3\left(x+\frac4{x-3}\right),\qquad W(x)=1-\frac4{(x-3)^2},
 \qquad \alpha(x,y)=(R(x),-iy W(x)).
\]
Writing $h=x^3-2x$ and $x_2=(x^2+2)^2/(4h)$, direct rational identities give
\[
 R^3-2R=-hW^2,\qquad R(R(x))=x_2,\qquad
 -W(x)W(R(x))=1-\frac{(3x^2-2)(x-x_2)}{2h}.
\]
The last expression is $y([-2]P)/y(P)$. The map extends between the smooth projective curves, sends the point at infinity to infinity and is therefore an endomorphism. Since $R$ has degree two with coprime numerator and denominator, comparing degrees under $x:E\to\mathbb P^1$ gives $\deg\alpha=2$. The identities prove $\alpha^2=[-2]$, including the sign on $y$. Lean proves all three cleared identities over every commutative ring of characteristic seven. [Polynomial certificate](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L301-L316) · [Rational-function verification](../checks/astra_w10_testc_rankloss_check.py#L165-L179)

For $x\in\mathbb F_7\setminus\{3\}$ there are ten affine $\mathbb F_{49}$ points above these six abscissae. Take the least representatives of $1,x(x-3),(x-3)R(x)$ as three columns. The relation $(-12,-3,1)$ holds modulo seven. The resulting integer matrix has Smith factors $(1,1,14)$, so the known factor $7$ gives margin $-\log2$ with $V_0^2=14$ and $V^2=2744$. Choosing the third column as exactly $12$ times the first plus $3$ times the second gives the same residues, rank two, Smith factors $(1,1)$ and $V^2=V_0^2=105$. Identical local graph data thus admit both rational ranks. [Finite points and both integral lifts](../checks/astra_w10_testc_rankloss_check.py#L180-L208)

## The single different under a rank-deficient jet map

For $\mathcal O=\mathbb Z[\sqrt7]$ in its basis $1,\sqrt7$, the trace matrix is $T=\operatorname{diag}(2,14)$. The trace-dual basis is $1/2,\sqrt7/14$ and its Gram matrix is $T^{-1}$. Thus the base inclusion $\mathcal O\hookrightarrow\mathcal O^\vee$ has index $28$ with $v_7=1$. Adding the redundant generator $1+\sqrt7$ gives Smith factors $(2,14)$ for a map from three generators. On a primitive line generated by $a+b\sqrt7$, the first determinantal divisor is $\gcd(2a,14b)=2\gcd(a,7)$, using $\gcd(a,b)=1$ and absolute values. It is $14$ when $7\mid a$ and $2$ otherwise. Twenty primitive lines were checked with two redundant generators apiece. [General gcd identity](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L290-L299) · [Exact line metrics](../checks/astra_w10_testc_rankloss_check.py#L211-L230)

In the variable $s$ set $t=s^3$. Use the sections $(s,s^3,t)$ and jet orders $0,1$. The last two columns coincide after pullback. The nonzero two-minors before and after changing derivation are $2s^3$ and $2s/3$ respectively. Differentiate first and then specialize at $s=\sqrt7$. The two determinants become $14\sqrt7$ and $2\sqrt7/3$. Apply the trace pairing **once to this determinant line**, by sending its three minors times $\mathcal O$ into $\mathcal O^\vee$. The rational matrix has six source coordinates and rank two.

| Derivation | Clearing $q$ | Nonzero Smith factors after clearing | Reduced determinant coefficient | Actual image covolume squared |
|---|---:|---|---:|---:|
| $D_s$ | 1 | $(196,196)$ | $38416$ | $52706752$ |
| $D_t$ | 3 | $(28,28)$ | $784/9$ | $21952/81$ |

Here $V_0^2=1/28$ in both cases. The unsquared volume ratio is $38416/(784/9)=441=N(3s^2)$ at specialization. In $784=28\,|N(2\sqrt7)|$ one factor of seven comes from the base different and one from the actual section norm. This accounts for both valuations. The rank loss and parameter change supply zero additional margin. [Jet, norm and single trace pairing](../checks/astra_w10_testc_rankloss_check.py#L231-L253)

## Moving orders, twists and the square-root budget

In $\mathbb Q(\sqrt2)^3$, evaluate $1,T,\ldots,T^5$ at $x_u=u+q\sqrt2$ with $q=p^m$. Use the ordinary trace Gram matrix $\operatorname{diag}(2,4)$ on each component. Allow offsets $(0,1,2),(0,1,1),(0,0,0)$ and let $k$ be their number of distinct values. The real support has rank $2k$. Repetition embeds the distinct coordinates diagonally and this diagonal is primitive. For distinct $u$, the monic quadratics $(T-u)^2-2q^2$ are pairwise coprime over $\mathbb Q$. Their product is monic of degree $2k$, so the first $2k$ powers already span the image over $\mathbb Z$. In the block Newton basis the diagonal determinants contribute $q$ per distinct offset. The pairwise resultant is $(u-v)^2((u-v)^2-8q^2)$, a $p$-adic unit when $p>2$ and the offsets are distinct modulo $p$. Hence $v_p(d)=km$. Changing the irrational basis direction to $q\sqrt2$ scales the primitive covolume by $q^k$ and removes exactly $km\log p$. Duplicate coordinates contribute their induced metric multiplicity on both sides. [Previous full-rank computation](astra_w10_core_isdisc_formsle_km.md#L63-L69) · [All twelve computed cases](../checks/astra_w10_testc_rankloss_check.py#L256-L319)

| $p=7,m=1$ offsets | Rank | Integral index $d$ | Moving-basis index | $V_0^2$ before and after |
|---|---:|---:|---:|---|
| $(0,1,2)$ | 6 | $81384060016$ | $237271312$ | $512,\ 60236288$ |
| $(0,1,1)$ | 4 | $19159$ | $391$ | $256,\ 614656$ |
| $(0,0,0)$ | 2 | $7$ | $1$ | $72,\ 3528$ |

For the two coordinate twists with denominator $q$, the integral source carriers are $\operatorname{diag}(q,1)$ and $\operatorname{diag}(1,q)$. Their common carrier is $q\,1_2$. Integrality forces the respective coordinate divisibilities, proving minimality of indices $q,q,q^2$. Thus the twist-dependent and common losses really are $\log q$ and $2\log q$. For the dependent evaluation $f(u,v)=(0,q(u+v))$, each individual carrier has $(a,b,c)=(q,q,1)$ and the common one has $(q^2,q,q)$. In all three cases the fully source-charged exponentiated margin at maximum supported divisibility is $1/q$. The verifier computes $b$ from the actual kernel lattice of the composite, independently of the quotient of image indices. [W9 separation and compact quantifiers](../wave-09/webui_audit_w9_part1_carbon.md#L79-L90) · [Carrier computation](../checks/astra_w10_testc_rankloss_check.py#L269-L317)

At November pin `72fead102f663d5c7a407964a13dc0cf9d977207`, $m\in[\sqrt x,2\sqrt x]$ is a field of the admissible data. Its two substantive comparisons, B1 at finite places and B4 at infinity, each have the shape $C_i m^2\le x\log^2 b_{\rm lev}$. Keeping the main multiplicity $m$, a replacement of the per-lift factor $m$ by an effective rank $r_i$ would require bounds of shape $C_i m r_i\le x\log^2 b_{\rm lev}$ at **both** comparisons, together with the original dimension coverage. This conditional algebra describes the required saving. The computed carrying index changes neither of these two per-lift estimates. In the normalized unit-coefficient model, for $x=s^2$,
\[
 \frac1m+\frac{m}{s^2}-\frac2s=\frac{(m-s)^2}{m s^2}.
\]
At $x=4,m=5>2\sqrt x$ the excess is $9/20$. The parameter choice tests the normalized budget beyond the stated endpoint. A theorem extending November admissibility or improving the asymptotic exponent remains open. [B1 and B4](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L132-L248) · [Published budget analysis](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L316-L339) · [Lean identity](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L318-L324)

## Scope and verification

The obstruction applies whenever the proposed gain divides the index on one surviving rational determinant line, the primitive volume and archimedean bound use the same metric there, and all clearings and carriers are charged. For a product of local targets this requires a common global integral realization of the minor being counted. A correspondence can prove the prior rank was excessive, as the three primes do here. A polynomial, Witt or other finite linearized evaluation satisfying these hypotheses has the same supported ceiling. A mechanism outside these hypotheses would need its own comparison theorem.

The archive's `logJacobian` is a determinant of specified logarithmic derivations. `FormsLe` imposes a valuative condition and a mass bound at every relevant place. `wedgeIndex` and `wedgeNorm` enter `detDegree` with their specified sign, and `Frames` requires local linear independence. The Lean companion uses the literal `Frames` to prove the selected infinite-place determinant nonzero. The present Euclidean calculations neither identify the BMY norm with a Gram norm nor establish an archive height endpoint. [Logarithmic Jacobian](../../statements_only/statements_only/BombieriLangHeights.lean#L96-L105) · [Valuations and mass](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105) · [Determinant degree](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L187) · [Frames](../../statements_only/statements_only/EffectiveSubspace.lean#L34-L40) · [Compiled archive consequence](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean#L248-L257)

Lean `4.34.1` compiled the companion in **26.447 s**, with **0 errors and 0 warnings**. Named `leanchecker -v` replay exited 0 in **4.170 s**. The serialized declaration audit exited 0 in **6.901 s** over **42 declarations**, including **38 theorem constants**. All 21 public named theorems have axiom prints. The only candidate axioms were `propext`, `Classical.choice` and `Quot.sound`. Counts for `sorryAx`, custom axioms and transitive archive `.statement` references were all zero. One imported positive control, `EffectiveSubspace.statement`, contained `sorryAx` as expected. The source sets `maxHeartbeats 800000`. The mathematical identifications of the two elliptic endomorphisms use the stated curve arguments. The kernel checks the characteristic-seven polynomial identities and the parametric three-prime singularity certificate. The coarea identity and Newton-basis family argument above have mathematical proofs and exact computational checks. [Lean companion](../lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean)

SymPy 1.14.0 on Python 3.12 passed all three stages in **0.824 s** with default FLINT and **0.667 s** with `SYMPY_GROUND_TYPES=python`, including offline launcher and interpreter startup. Both produced the same results digest. A temporary-directory run saved the CM stage, resumed the remaining two, and reused all three on a second resume. A changed checkpoint failed its integrity check. One 15-second alarm covers the SymPy import and all three stages. [Verifier and checkpoint protocol](../checks/astra_w10_testc_rankloss_check.py#L322-L371)

| SHA-256 object | Digest |
|---|---|
| Lean source | `ffb4366090ba0f1d56ae455bd649c73d456d301232d1900ffc809291ad444f2f` |
| Replayed Lean object | `796680441d490c961823020d989cae369ba93e883d8fa89e3dd4f1214e4936e3` |
| Python source | `33ce9f2d6fc391e2b4764a9159fa936a0d00a53896eb8da3b06ee3f7cb9a8deb` |
| Canonical three-stage results, either backend | `ba5a37bf3fe48e03cd533e06880c59bd0103ec25eec6fef005358e939642ea66` |

The wiki validation view uses the pinned tree plus the four new files. Three pre-existing link targets and three Wave 5 math fixtures match the SHA-256 values in the pinned audits and checker. The isolated view keeps concurrent drafts outside the validator's input.

Reproduction from the research checkout uses the following commands.

~~~sh
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean --timeout 180
uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w10_testc_rankloss_check.py
SYMPY_GROUND_TYPES=python uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w10_testc_rankloss_check.py
uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math
~~~

### Replayed numerical specialization

A separate consumer of the compiled companion certifies the actual integer rank, the two unimodular Smith changes, the Gram determinant, the integral kernel and the strict logarithmic margin in one unconditional theorem. Compilation, named kernel replay and axiom audit all exited 0. Its one stored theorem uses only standard axioms and has zero archive placeholder dependencies. The imported positive control passed. The source and replayed object SHA-256 digests are `74a5114c71d3c201528fcdfe4880aae4e768ccdcdd473adbb05c5bb590b2e136` and `bc5257227417cc9ba6ffe0ae404edac397ddf2f0e410fe79cb08cfbc80f71ab9`.

~~~lean
import Wave10_CoreEngine_TestC_RankLoss_Analysis

set_option autoImplicit false
set_option maxHeartbeats 800000

open Wave10RankLoss

namespace CMWitness

/-- The actual three-prime matrix, its Smith changes, metric and strict attempted margin. -/
theorem numeric :
    let A := cmTest (-1) 2 49
    let B : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 1, 4; 16, 81]
    A.rank = 2 ∧ (B.transpose * B).det = 4523 ∧
    (∃ U V : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * A * V = !![1,0,0; 0,1,0; 0,0,0]) ∧
    (∃ z ≠ 0, A.mulVec z = 0) ∧
    Real.log (294/16 : ℝ) + Real.log 16 < Real.log 1105 + Real.log 1 := by
  let A := cmTest (-1) 2 49
  let B : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 1, 4; 16, 81]
  let C : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -2; 0, 1, 1]
  have hBC : A = B*C := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, C, cmTest, Matrix.mul_apply, Fin.sum_univ_succ]
  have hr : A.rank ≤ 2 := hBC ▸ (Matrix.rank_mul_le_right B C).trans C.rank_le_height
  let f : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hs : (A.submatrix f f).det ≠ 0 := by norm_num [A, f, cmTest, Matrix.det_fin_two, Matrix.submatrix]
  have hl := A.rank_submatrix_le f f
  rw [Matrix.rank_of_det_ne_zero hs, Fintype.card_fin] at hl
  refine ⟨Nat.le_antisymm hr hl, ?_, ?_, ?_, ?_⟩
  · norm_num [B, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose]
  · refine ⟨!![24,-87,4; -6,22,-1; 17,-65,3], !![1,0,2; 0,1,-1; 0,0,1], ?_, ?_, ?_⟩
    · norm_num [Matrix.det_fin_three]
    · norm_num [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A, cmTest, Matrix.mul_apply, Fin.sum_univ_succ]
  · exact (cm_three_prime_forcing (-1) 2 49 (by decide) (by decide) (by decide)
      (by intro p _; norm_num)).2.2
  · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    linarith [Real.log_lt_log (show (0 : ℝ) < 294 by norm_num) (show (294 : ℝ) < 1105 by norm_num)]

end CMWitness
#print axioms CMWitness.numeric
~~~
