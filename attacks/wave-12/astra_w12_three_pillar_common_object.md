# Can one marked arithmetic object carry both Frobenius legs and a Stepanov estimate?

**Verdict.** Two explicit constructions give scores **$(2,1,1)$** and **$(2,1,2)$**. The second has two commuting modifications, an integral detector for the two five-cycle classes, and a field-extension formula for marked evaluation. Its proposed Stepanov mechanism has a sharp quadratic carrying cost. No candidate in this experiment proves the square-root estimate.

**PROVED.** A primitive Frobenius label cannot be both distinguished and a Cartesian scalar under every finite extension. Keeping all Frobenius powers resolves the transport problem. For an integral auxiliary polynomial required to vanish to precision $p^m$ on every lift of $d$ distinct labelled residues, the full $dm$-jet lattice then has exact colength $d\binom{m+1}{2}$. On a surviving saturated rank $r=dh+j$, $0\le j<d$, the optimal lower bound is $d\binom{h+1}{2}+j(h+1)$. Both bounds are attained. In particular a positive fraction of the jets at a five-cycle prime still costs quadratically after arbitrary integral changes of frame.

**Scope.** These are obstructions to specified mathematical axioms. The archive does not require its Stepanov section to vanish on every lift of a residue, or the native logarithmic lattice to be a Cartesian unit ball. A common object with another vanishing mechanism remains **OPEN**. The square-root contribution of higher prime powers can in fact be bounded unconditionally. Degree-one primes are the unresolved part.

## What the experiment must recover

The input is `4d637a7a334951047fc71f1fca952eb4ed94f4d6` plus the synthesis in its immediate successor `0542c1887ec4a74b54991255230857f1ab32dc09`. The synthesis compares the two Fable reports at `64bf3cf529f851332348c0a636e65dfe0f968fed` and `3ce5ef6a769585d9a9f01deaf8519921361bf98f`. The announcement assigns “also via stepanov” to the second analytic proof and calls the absolute shtuka proposal plausible. *Announcement* *(private archive)* · [Pinned synthesis and scoring rule](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L178-L208) · [Fable on the disc hypothesis](../wave-11/fable_w11_full_hindsight_rereview.md#L215-L239) · [Fable on Frobenius descent](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L44-L74)

The score is ordered as Diophantine, analytic, geometric. On the synthesis scale 1 denotes a specified local model or test, 2 an exact substantive benchmark, and 3 the full pillar. A full pass there requires $(3,3,3)$ and compatibility. Neither construction reaches even the requested $(2+,2+,2+)$ with a square-root Stepanov calculation.

| Object | Score | Deciding calculation |
|---|---|---|
| Pure disc radii, previous baseline | $(2,0,0)$ | Marked height benchmarks |
| Marked jets plus a proposed labelled comparison, previous baseline | $(2,1,1)$ | Comparison problem specified |
| One native Frobenius residue as the centre of a modification, `S` | **$(2,1,1)$** | Decodes signed traces. The native centres at both 5 and 7 move after one quadratic extension. |
| Fixed residue supports with evaluation at every Frobenius power, `B` | **$(2,1,2)$** | A rational lattice with two modifications pulls back under every finite extension. Exact signed jet divisibilities exhaust their carrying indices. |

## Two constructions over the integers

Use the arithmetic base consisting, over a number field $F$, of $\operatorname{Spec}\mathcal O_F$, its completions and its archimedean embeddings with conjugation. The generic identifications are over the *same* $F$. Its scalar equalizer inside $F$ is $F\cap\prod_{v<\infty}\mathcal O_v=\mathcal O_F$, by factorization of fractional ideals. Over $\mathbb Q$ this recovers $\mathbb Z$.

A space here is a pointed smooth proper geometrically integral curve $(C,x,\Delta)/F$ with $x$ rational and disjoint from the reduced marked divisor, an arithmetic label representation, and the auxiliary affine line with coordinate $T$. Use the pole spaces $H^0(C,\mathcal O(kx))$, their multiplication and their maps to principal parts at $x$, together with the fibre $\Psi_x=x^*\Omega^1_{C/F}$ and its tensor powers. On any chosen integral chart take the jets of sections regular in that chart. Keep the finite logarithmic form lattice and the archimedean $L^{2/m}$ unit-mass sets as separate inputs. Operators below act coefficientwise on the polynomial variable of these same jets. In particular the subcalculation on $\Psi_x[T]$ has rank one in the curve direction. The label is part of the space. A curve by itself need not supply a quintic representation.

Morphisms include isomorphisms of marked curves and charts with isomorphisms of the label representations, and scalar extension followed by these isomorphisms. Valued charts are transported with their tangent, and embeddings repeat at the infinite places. Over $K/F$ the underlying curve is the fibre product, polynomial modules tensor with $\mathcal O_K$ where defined, and Galois representations restrict. At an unramified label a residue-degree $f$ changes $\phi$ to $\phi^f$ up to conjugacy. Powers compose in towers. At bad primes one retains the decomposition action with inertia. The two modifications tested below are at primes of good or unramified label data. All extensions of their base, including ramified extensions above those primes, are allowed. For example $u\mapsto1-u$ carries $(\infty,0,5,54)$ to $(\infty,1,-4,-53)$, sends the centred tangent coordinate to $-t$, and fixes the auxiliary $T$. This is an integral isomorphism of the two marked spaces.

**Marked norm.** A chosen disc chart has $t=\mu_v z+O(z^2)$ at the origin. Pullback gives $\|a(dt)^k\|_v=|a\mu_v^k|_v$ there. The tangent norm is dual. This is the capacitary normalization on a parameterized round disc in the sense used by Bost and Chambert-Loir. For a general marked Laurent algebra the admissible charts must also preserve order and scaled leading coefficient for *every* element and satisfy the archive's monic coefficient window, with the corresponding marked-value clauses. The construction retains these charts. Identifying their optimum with an independently defined analytic capacity would require another theorem. `HeightLe` and the positive-genus branch of `Pair.DiscLe` require simultaneous witnesses over one number field. Finite absolute values in the archive are norm-normalized. In the local comparisons $v_w(\pi_w)=1$, and the convention $v(2)=1$ is stated wherever used. [Disc window](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L60) · [Marked and divisor discs](../../statements_only/statements_only/SharpMordellConjecture.lean#L144-L190) · [Logarithmic and mass tests](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L105)

The labels are integers in characteristic zero. For an elliptic curve at a good prime, set $b_v(n)=\operatorname{tr}(\phi_v^n\mid H^1)$, in the convention with characteristic polynomial $X^2-a_vX+Nv$. For the oriented quintic take $b_v(n)=\varepsilon(\phi_v^n)$, with values $+1,-1$ on the two five-cycle classes and 0 elsewhere. The integral matrix formula below computes this function. Restriction gives exactly $b_w(n)=b_v(fn)$. Thus on a polynomial-valued cotangent section $s$ the common evaluation is $s(x,b_v(n))$. Its pullback can be tested on a specified power. The archimedean curve metric acts on each evaluation in its own right.

**`S`, one centre.** At $v\mid p$ put $I_v=(p,T-b_v(1))$. At level $m$ modify the polynomial jet module by $I_v^m$. Define the modification to be the inclusion into the original module, with the identity as generic trivialization. Two distinct rational prime supports are comaximal. The proposed auxiliary sections lie in the kernel of the map to the two quotients by these powers. At a given base their Taylor coefficients give genuine Stepanov-type congruences. Recomputing a single primitive centre after extension can change even its reduction. The geometric square for `S` then fails.

**`B`, all required residues with the powers retained.** Use the absolute divisor of $p$ and a monic polynomial $D_p(T)$ over $\mathbb Z$. For elliptic labels take $T^p-T$, containing every prime-field residue of the integer traces. For the quintic at odd $p$ take $T^3-T$, with centres $-1,0,1$. At 2 use $T^2-T$ for the two residue classes and keep the full integral sign in the representation. Put $I_p=(p,D_p)$ and modify by $I_p^m$. Keep the entire family $(s(x,b_v(n)))_{n\ge1}$ with the index map $n\mapsto fn$. This permits recomputing a native label upstairs without choosing or transporting an ordering of local Frobenius elements. The supports are defined over $\mathbb Z$ in this construction and can exceed the minimal power-orbit support of a particular curve.

For both constructions, on a polynomial module $M$ in the marked fibre, the proposed derived comparison is the two-term complex
$$
 [\,M\longrightarrow M/I_p^mM\ \oplus\ M/I_q^mM\,]
$$
in degrees 0 and 1. On $M=R[T]$ or a free marked coefficient module over it, CRT makes $H^1=0$ and $H^0=I_p^m I_q^m M$. On a degree-truncated source one takes the kernel and cokernel of the actual restricted map. A quasi-isomorphic free resolution has the same cohomology and determinant line. An offset from some additional nonzero cohomology group would require an estimate of that group. Flat scalar extension commutes with both. The maps in the two orders agree as inclusions into the same rational module. For `B`, $p\mathcal O_{K,w}=(\pi_w^{e(w/p)})$, so the pulled-back ideal is $(\pi_w^{e(w/p)},D_p)$ up to a unit. This distinguishes a modification at the absolute prime divisor from a reset to a reduced special fibre. At infinity the rational identification acts on the same section with the chosen metric. Retraction to curve data and division by a rational frame obey the product formula. The section itself can have different evaluated norms at different powers.

**Contact with the proposed toolkit.** Completion of the marked charts and their normed coefficient spaces can be expressed using analytic rings and condensed modules. Solid, liquid or gaseous coefficient categories alone select neither the archive's monic window nor its capacitary norm. The two-term complex uses ordinary integral modules and flat base change. A local prismatic $F$-crystal can supply good-prime Frobenius data, and a modification of a vector bundle on a Fargues–Fontaine curve supplies a local geometric comparison. Legs on a Fargues–Fontaine curve at a fixed residue characteristic do not by themselves identify the rational sections at 5 and 7 or their archimedean metric. Here that identification is the explicit common polynomial module. This proves an arithmetic two-leg benchmark for `B`. A global Frobenius comparison of absolute shtukas in the sense of the announcement is **OPEN**. [Literature contact and its stated scope](../wave-11/fable_w11_core_hybrid_shtukas_and_t1.md#L195-L220) · [Geometric benchmark](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L204-L208)

## A sharp compatibility obstruction for integral marked jets

**Theorem 1 (primitive label).** Suppose the primitive label is realized by a scalar in a fixed fibre, pullback into any unramified extension is injective, and the native scalar upstairs depends only on the restricted Frobenius datum in that frame. If two Frobenii have the same $f$-th power in that datum, equality of their images and injectivity force equality of the downstairs scalars. Apply this to $g,g^2$ in a cyclic group of order five with $f=5$. Distinguishing $5A$ and $5B$ contradicts these axioms in any algebraic or analytic category realizing them. Already $f=2$ swaps the signs on a single actual prime. Retaining the full Weil action with the power-indexed readout realizes the correct functoriality. A frame with extra ancestral descent data also lies outside the primitive-scalar axiom.

**Theorem 2 (exact cost).** Let $R$ be a complete DVR of mixed characteristic with uniformizer $\pi$ and finite residue field. Let $b_1,\ldots,b_d\in R$ have distinct residues, let $D(T)=\prod_i(T-b_i)$ and let $m\ge1$. Require $P\in R[T]$ to satisfy
$$
 P(b_i+\pi u)\in\pi^mR'\qquad
 \text{for every }i,\ \text{every finite unramified }R'/R,\ \text{and every }u\in R'.
$$
This is a vanishing requirement for all integral lifts inside each indicated residue disc. It implies precisely
$$
 P\in\bigcap_i(\pi,T-b_i)^m=(\pi,D)^m .
$$
In the basis $1,(T-b_i),(T-b_i)^2,\ldots$, testing one disc forces the $j$-th Hasse coefficient into $\pi^{m-j}R$ for $0\le j<m$. Indeed substitute $T=b_i+\pi U$. If a coefficient has valuation less than $m$, divide by the smallest coefficient valuation. A nonzero residual polynomial cannot vanish on the algebraic closure of the residue field. A nonroot lives in a finite residue extension and lifts to an allowed $u$. Conversely the displayed coefficient ideals give the vanishing by substitution. For a power series integral at the centre the same argument sees only finitely many terms below $m$. For all centres, the maximal ideals are comaximal and their product is $(\pi,D)$ by reduction modulo $\pi$. Their powers therefore have the stated intersection.

On polynomials of degree $<dm$, the monic polynomials $T^iD^j$, $0\le i<d$, $0\le j<m$, form a unitriangular integral basis ordered by degree. Polynomial division makes $R[T]$ free on $1,\ldots,T^{d-1}$ over $R[D]$. In this basis the carrier has exponents $m-j$, each with multiplicity $d$. Equivalently, integral Hermite interpolation in the $d$ length-$m$ jets has determinant $\prod_{i<k}(b_k-b_i)^{m^2}$, a unit. The full colength is $d\,m(m+1)/2$. A different monic lift of the same residual $D$ gives the same ideal. For a pulled-back absolute prime with ramification $e$, apply the same argument at radius $\pi^e$ and threshold $\pi^{em}$. Each weight is multiplied by $e$.

**Surviving rank.** Let $W$ be any saturated rank-$r$ submodule of the $dm$-dimensional integral jet lattice $L$, and let $C$ denote the carrier just computed. Choose an integral basis of $W$ with a unit $r$-row minor. On the corresponding rows, a basis of $W\cap C$ has determinant divisible by the product of their row weights. Thus $\operatorname{length}(W/(W\cap C))$ is at least the sum of the $r$ smallest exponents. For $r=dh+j$ this is $d h(h+1)/2+j(h+1)$. Choosing the lightest coordinate directions gives equality. The same minimum bounds a saturated rank-$r$ quotient of $L$ by taking minors of the projection of $C$. In particular $d=3,m=4$ costs 30 on all twelve jets and at least 5 on any four surviving directions. For fixed $d$ and $r$ proportional to $m$, the lower bound is quadratic. A section in the kernel of the jet map or a bounded number of directions has a different budget.

There is a sharper statement for a *specified* signed output. At odd $p$ take the difference of the two $m$-jets at $+1,-1$, one component at each Hasse order. CRT makes the ambient difference map surjective over $R$. Prescribing the desired positive branch and zero at the other branches gives the carrier image exactly as $\bigoplus_{j<m}\pi^{m-j}R$. Hence all $m$ signed derivatives alone cost $\binom{m+1}{2}$. A signed matrix coefficient can escape the normalized positive-kernel contrast ceiling and still pay this exact integral cost. In particular at $m=\lceil\sqrt X\rceil$ the signed outputs at 5 and 7 already cost at least $(X+\sqrt X)\log(35)/2$. This rules out an $o(X)$ carrying budget for that choice. It gives no general restriction on how another method chooses $m$ or balances a separate gain.

**Why field extension matters to the proof.** The polynomial $P(T)=T^2-2T$ satisfies $P(2u)=4(u^2-u)\in8\mathbb Z_2$ for every $u\in\mathbb Z_2$. In the unramified quadratic extension take a lift of $\bar u^2+\bar u+1=0$. Then $u^2-u$ is a unit. This excludes a genuine false positive from testing just the ground residue field. On the other hand, a single prescribed horizontal lift permits $(T-b)^m$ at unit leading coefficient. The cost in Theorem 2 measures the full integral jet image. This horizontal section illustrates why an individual polynomial can be inexpensive.

The residue extensions used in this argument also occur inside finite extensions of number fields. Lift a monic irreducible separable polynomial of the desired residue degree to $\mathcal O_F[T]$ and adjoin a root. Locally it defines the corresponding unramified extension. A prescribed residue point lifts to an algebraic integer, and testing modulo the finite precision suffices.

**Effect on the Stepanov argument.** For `S` a label is decoded before imposing one triangular carrier. For `B` every descended carrier satisfying the stated axiom contains in its *support* at least all distinct residues of $b_v(n)$, since a residue extension of degree $n$ is available, and further unramified degrees can preserve a periodic residual label while making the residue field arbitrarily large. Equivalently its module of allowed sections lies inside the corresponding intersection of ideals. At a five-cycle prime the three necessary residues are $0,\pm1$ for odd $p$. An elementary determinant cannot turn this paid index into extra vanishing on its surviving rank. For an integral map with image $I$, kernel $N$ and source carrier $C$, the identity $[L:C]=[I:f(C)]\,[N:N\cap C]$ is exact. In the verifier $f(x,y,z)=(x+z,y+z)$ and $C=\operatorname{diag}(5,7,35)\mathbb Z^3$. The three indices are $1225,35,35$, so full source accounting gives $-\log35$ on the surviving determinant for the carried index alone. Charging the image alone gives zero. The cheap section $D^m$ has zero jets at every one of the $d$ centres. A separate global vanishing or archimedean shortness estimate could supply new information. The proposed complexes supply none. [Original Test C factorization](../wave-10/astra_w10_testc_rankloss.md#L35-L51) · [November's two lattice formulations](../wave-08/november_grh_sqrt_barrier_and_compact_fable.md#L487-L569)

## The four testbeds

### The four-pointed line

**PROVED.** Write $(x;\Delta)=(\infty;0,a,c)$, $b=c-a$, and assume the three finite marks are distinct. In the coordinate $u$, set $t=1/u$ at $\infty$, $d_v=\max(|a|_v,|b|_v,|c|_v)$ and choose a difference $\lambda_v$ attaining it. The chart $u=\lambda_v/z$ avoids all the finite marks for $|z|<1$ and has $\|dt\|_v=1/d_v$. The coordinate-generators with a pole at $\infty$ are exactly the affine changes of $u$. Their root-difference vectors scale by a single scalar, which cancels by the product formula. This evaluates the polynomial branch of `Pair.DiscLe`. Its second branch applies only in positive genus. For primitive rational integers its exact least $h$ is $\log\max(|a|,|b|,|c|)$. Integral normalization of three disjoint sections shows that bad primes are precisely those dividing $abc$. `DiscMordell` at complexity $s\ge3$ would give $\log H\le(1+1/(s+1))\log\operatorname{rad}|abc|+G(s)$, hence slope $1+\varepsilon$ upon choosing $s$. Neither candidate proves that inequality. [Polynomial condition](../../statements_only/statements_only/SharpMordellConjecture.lean#L342-L353) · [Both branches and conductor bound](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L655)

For $(a,b,c)=(5,49,54)$ both objects give $H=54$, radical $210$, and $d_5=d_7=1$, $d_\infty=54$. The absolute height stays $\log54$ over $K=\mathbb Q(\sqrt3)$. In the native conductor, 2 and 3 ramify and 5 and 7 are inert. Thus $\exp(2\,\mathrm{cond}_K)=12\cdot2\cdot3\cdot25\cdot49=88200$. This uses the discriminant of the base where the conductor is being evaluated exactly once. The verifier also checks affine invariance for 570 primitive signed triples. [Conductor](../../statements_only/statements_only/SharpMordellConjecture.lean#L616-L626)

### The wild dyadic cotangent line on $E_0$

**PROVED, using the pinned rational lattice theorem.** Put $\omega=dx/(2y)$ on $y^2=x^3-2x$. Over $\mathbb Q_2$, the sharp condition on $c\omega^m$ is $v_2(c)\ge\lceil5m/4\rceil$. It uses a valuation testing *all rational logarithmic derivatives*. Over a field of good reduction, set $e=v_w(2)$ in integer uniformizer units. The condition is $v_w(c)\ge 3me/4$. An explicit good field contains $\alpha^4=2$, a root $3(r^2-2)^2=16$, and $s,t$ with $s^2=3r$, $t^2=r^3-2r$, $2st=3r^2-2$. The last choice follows by squaring. For $u=\alpha^3$, the translated cubic has $a_1=2s/u$, $a_3=2t/u^3$ up to simultaneous signs and other coefficients zero. In the normalization $v(2)=1$ the valuations of $r,s,t,u$ are $1/2,1/4,5/4,3/4$. The new coefficients have valuations $1/2,0$ and discriminant $2^9/u^{12}=1$. The smooth generator is $u\omega$. Its $m$-th power gives the good-field threshold. The corresponding finite disc scale is $\nu=u^{-1}$ with $|\nu|^4|2|^3=1$. At infinity the prior certificate gives $6751/2500\le\sup|\mu|^4\le165/32$ in the normalized chart. [Rational scalar iff](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L4007-L4023) · [Finite chart](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L1872-L1987) · [Archimedean certificate](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L9-L39) · [Good-field lattice](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L146-L164)

**Sharp obstruction to a single Cartesian unit ball.** At $m=4$, $8\omega^4$ fails downstairs and passes over every good field. More generally, extension of the rational integral lattice has colength $e\lceil5m/4\rceil-3me/4$ inside the native good lattice. For $4\mid m$ it is exactly $em/2$. Even a common *approximate* normalized threshold at those weights has maximum error at least $m/4$ on these two fields, by the triangle inequality. The midpoint $m$ attains the bound. This rules out exact recovery of both native form lattices by pullback of one norm, and even a uniform $o(m)$ error. Both candidates retain the natural inclusion and the native lattice. The forms readout and the disc predicate use different tests in the archive. The all-extension supremum and the fieldwise endpoint in the archive have distinct quantifiers. [Rational endpoint](../lean_direct/Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow.lean#L5066-L5105) · [Archive extension and forms clauses](../../statements_only/statements_only/SharpMordellConjecture.lean#L88-L108)

On this same curve the good legs at 5 and 7 have traces $-4,0$. Direct counts over $\mathbb F_{25},\mathbb F_{49}$ give $6,-14$ and agree with $a_p^2-2p$. Thus the dyadic enlargement of the native forms lattice and the power change on the good prime legs can both be seen on `E_0`. For `11a1` the independent quadratic counts give $-9,-10$.

### Ordinary primes of `11a1`

**COMPUTED.** On $y^2+y=x^3-x^2-10x-20$, point counts and the level-11 eta product agree at all 24 good primes through 100. Exactly 21 are ordinary. An independent calculation from the marked invariant differential recovers *every* signed ordinary trace. With $t=-x/y$, $w=-1/y$, write $w=t^3-t^2w+(1-10t)w^2-20w^3$ and $\omega=dt/(1+t^2-2(1-10t)w+60w^2)=\sum c_nt^{n-1}dt$. The Cartier congruence $c_p\equiv a_p\bmod p$ and Hasse's interval select one integer at every ordinary $p\ge13$ in the sample. At $p=3,5,7$ use also $c_{p^2}-a_pc_p+p\equiv0\bmod p^2$. The pairs $(c_p,c_{p^2})\bmod p^2$ are $(8,7),(6,1),(5,32)$ and select $-1,1,-2$. This derives the labels on the same marked germ. The exceptional cases require order $p^2$ in this decoder. The separate unit-root decoder $\alpha+p/\alpha\bmod p^2$ works on the same sample. Storage of the residue is two base-$p$ digits, a cost $O(\log p)$ in bits independent of the vanishing order $m$. *Signed decoder and its hypotheses* *(private archive)*

For both candidates the normalized Newton height is one at every ordinary prime, while the signed labels vary. The trace at residue degree $f$ is $a_{p^f}=\alpha^f+\beta^f$ (here the subscript denotes the point-count trace over $\mathbb F_{p^f}$). Its reduction is $a_p^f\bmod p$. Thus the minimal simultaneous residual support over powers has $d_p=\operatorname{ord}_{\mathbb F_p^\times}(a_p)$ centres. The following table gives every ordinary prime through 100. At the other good primes $2,19,29$ the reduction is supersingular.

| $p$ | 3 | 5 | 7 | 13 | 17 | 23 | 31 | 37 | 41 | 43 | 47 | 53 | 59 | 61 | 67 | 71 | 73 | 79 | 83 | 89 | 97 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $a_p$ | −1 | 1 | −2 | 4 | −2 | −1 | 7 | 3 | −8 | −6 | 8 | −6 | 5 | 12 | −7 | −3 | 4 | −10 | −6 | 15 | −7 |
| $d_p$ | 2 | 1 | 6 | 6 | 8 | 2 | 15 | 18 | 20 | 6 | 23 | 13 | 29 | 15 | 33 | 70 | 9 | 26 | 41 | 88 | 96 |

The minimal supports total 527, and the full prime-field alphabets of `B` total 999. In uniformizer units the minimal local lengths sum to $527\binom{m+1}{2}$. The logarithmic determinant cost is $\binom{m+1}{2}\sum d_p\log p$. For `S` at 7 the primitive residue changes from $-2\bmod7$ to $-10\bmod7$ over $\mathbb Q(\sqrt3)$. Bounded-precision sign *recovery* therefore succeeds and uniform low-cost high-order vanishing fails. The control remains the all-large-$X$ lower bound $\sum_{p\le X,\,p\ne11} a_p\log p\ge-C_\varepsilon X^{1+\varepsilon}$ for the unnormalized weight-two form. [Analytic normalization](../wave-11/astra_w11_inspect_fable_post2am_and_synthesis.md#L204-L208)

### The totally real quintic of discriminant $41959^2$

**PROVED and COMPUTED.** Let $h(T)=T^5-T^4-18T^3-15T^2+13T+3$. Its five real roots are separated by $-4,-2,-1,0,1,6$. The square discriminant puts the group in $A_5$, irreducibility modulo 2 gives a 5-cycle, and the factorization $(3,1,1)$ at 3 gives a 3-cycle. No proper subgroup of $A_5$ has order divisible by 15 (orders 15 and 30 are excluded by Sylow and simplicity). Fix the orientation of the roots by the positive square root $41959$ of the discriminant. At $5,7,11$ the Vandermonde of the ordered Frobenius orbit in $\mathbb F_p[T]/h$, divided by $41959$, yields $-,+,-$. For the powers $1,2,3,4,5$ the signs are $(s,-s,-s,s,0)$. At 2 the lift $T\mapsto T^2+2T+2\bmod4$ gives Vandermonde $1=-41959\bmod4$. [Orientation in the original test](../wave-10/fable_meet_the_integers_core_definition.md#L140-L155)

There is a global integral matrix realization. In $V=\ker(\mathbb Z^5\to\mathbb Z)$ use $e_i-e_5$ for $1\le i\le4$. On $\wedge^2V$ let $W$ be the wedge pairing in the oriented volume frame and $S=\wedge^2(I+\mathbf1\mathbf1^{\mathsf T})$ the Euclidean Gram matrix. Put $J=WS$. In this frame $W^{-1}=W$, $J^2=5I$, and $J$ commutes with the even permutation action $M(g)$. One can see the square by diagonalizing the positive form over $\mathbb R$. The two complementary two-fold products multiply to $\det(I+\mathbf1\mathbf1^{\mathsf T})=5$. After calibrating the ascending root frame, the signed observable is
$$
 \varepsilon(g)=-\tfrac15\operatorname{tr}(JM(g)).
$$
The finite verifier checks this identity on all 60 elements, including trace zero off the five-cycles. It computes rational dimension **18** for the span of the coherent unaveraged matrices. The two five-cycle class sums span dimension **2**. The integral pairing and the signed trace introduce a fixed denominator of 5 in the displayed formula, and the trace is always divisible by 5. No prime-by-prime choice of an oriented basis affects the scalar. The dimension 18 describes the action in the common root frame. At each prime the Frobenius representative is determined only up to conjugacy. To combine unaveraged matrices from different primes one must also transport the frames. Realizing 18 independent global evaluations on prime data would require that additional comparison.

The signed observable has contrast 2 and value zero at the identity. A *normalized central positive-type* kernel still has contrast at most $\sqrt5/3$ because only the two dimension-three characters distinguish the classes, and their nonnegative weights cost three times their sum at the identity. Retaining $J$ and the unaveraged action genuinely separates the labels beyond their class-average rank, while supplying no such positive kernel. In the finite-field tensor control the disjoint inverse-closed added spectra have $4m$ elements of each sign. Their self-pairing adds $8m$ to the genuine self pole order 2 and their mixed pairing adds a zero of order $8m$ to the genuine order 0. Nonintersection with the genuine spectrum follows since $5/11$ is not a rational algebraic integer. The verifier checks the added multiplicities for $1\le m\le32$. Detecting these counterfeits requires the full spectral test beyond the scalar $\varepsilon$. Neither a finite-group trace nor this separate finite-field test proves Artin holomorphy. [Positive kernel and averaging hypotheses](../wave-11/astra_w11_full_hindsight_rereview.md#L112-L118) · *Tensor control* *(private archive)* · [Inertia, determinant and entire function](../../statements_only/statements_only/ArtinHolomorphy.lean#L26-L54)

The two three-dimensional Euler polynomials are $(1-z)(1-(\chi-1)z+z^2)$ with $\chi=(1\pm\sqrt5)/2$ on a five-cycle. Squaring exchanges them, and their product is the integral determinant on $\wedge^2 V$. There is a bad-prime check as well. At $41959$ the defining polynomial has two simple rational roots and one triple rational root modulo the prime. Its order is maximal because a nontrivial index would force field discriminant one, impossible by Minkowski. Tame inertia therefore has cycle type $(3,1,1)$. Since $41959\equiv1\bmod3$, Frobenius centralizes inertia, whose centralizer in $A_5$ has order 3. Hence the decomposition group equals inertia and each three-dimensional block has one invariant line with Euler polynomial $1-z$. The verifier checks the factor degrees, the centralizer and the two-dimensional fixed space on the integral representation over $\mathbb Q$. This calculates the local factors in the archive's inertia convention.

## One rational section through both legs and infinity

Take the above four-pointed line, its quintic label, $m=3$ and $D=T^3-T$. In the common rank-nine basis $T^iD^j$ ($0\le i,j<3$), `B` scales a column by $5^{3-j}$ at the first leg and $7^{3-j}$ at the second. The maps commute. The common integral index is $35^{18}$. After restriction of scalars from $\mathbb Q(\sqrt3)$ it is $35^{36}$. The matrix of evaluation of all three Hasse jets at each of $-1,0,1$ tensors with the same identity matrix. In $\mathbb Q(\sqrt5)$ the prime 5 ramifies. Multiplication by $\sqrt5$ in the integral basis $1,(1+\sqrt5)/2$ squares to $5I$. Thus the local length at 5 becomes $36$ in uniformizer units. The archimedean metric is the transported metric on the original cotangent line.

Write $E$ for the nine-by-nine Hermite evaluation matrix. Its determinant has absolute value $2^9=512$. Endow the nine evaluated coefficients with the Euclidean sum of their cotangent norms. The unmodified archimedean covolume is $512/54^9$, and the modified one is $35^{18}\cdot512/54^9$. The extra finite index is paid exactly at infinity on this full-rank lattice. Here the Euclidean structure is a choice of auxiliary jet metric. The marked fibre still has its specified radius and the archive's global pluriform mass is a separate functional.

On that very line use $s=35^3(6+T)\,dt$. Its coefficients belong to the two-leg carrier. At 5 and 7 choose diameter-one charts. The primitive labels are respectively $-1,+1$, and both evaluations have valuation 4. Over $\mathbb Q(\sqrt3)$ both places have residue degree two. The native labels become $+1,-1$ and both valuations are 3. This is exactly the result of evaluating the downstairs **second** powers. At either real embedding complex conjugation acts trivially on the totally real splitting field, so the tag is 0 and the cotangent norm is $6\cdot35^3/54=42875/9$. This calculates the marked *fibre* evaluation. The section is not asserted to be a global unit-mass pluriform. For `S` the supporting ideals change because $T+1$ and $T-1$ have distinct reductions at both places. For `B` the ideal, its interpolation map, and the whole power-indexed evaluation all commute with extension. The primitive scalar comparison fails for the reason of Theorem 1.

| Testbed | `S` | `B` |
|---|---|---|
| Four points | Exact diameter and conductor with the quintic sign on the marked fibre | Exact diameter, two-leg index and infinite-place norm |
| $E_0$ | The native forms unit ball fails reflection even on the rational scalar 8 in weight 4 | Includes the strict rational-to-good lattice inclusion and the stable disc scale, with the discrepancy measured by the graded colength |
| `11a1` | All 21 ordinary signs decoded. The centre at 7 fails quadratic pullback. | Power transport holds. At 97 the orbit has 96 points whose jet costs add. |
| $41959^2$ | Signed trace separates the classes. A singleton moves at 5 and 7. | The integral six-dimensional representation survives restriction, including the power rule. The signed $m$-jet image costs $\binom{m+1}{2}$ per leg. |

## The analytic and Diophantine endpoints

**PROVED (the part already at square-root scale).** For $n=[K:\mathbb Q]$ let $\theta_K^{(1)}(X)$ sum $\log p$ over degree-one prime ideals of norm $p\le X$, each once. In $\psi_K(X)$ group all other terms by $p^j$, $j=f_w k\ge2$. Their weight at fixed $p^j$ is $\sum_{w\mid p,\ f_w\mid j} f_w\log p\le n\log p$, including ramification. Chebyshev's elementary estimate $\theta(y)\ll y$ gives
$$
 0\le \psi_K(X)-\theta_K^{(1)}(X)
 \le n\sum_{2\le j\le\log_2 X}\theta(X^{1/j})\ll n\sqrt X.
$$
Indeed the tail $j\ge3$ costs $O(X^{1/3}\log X)=O(\sqrt X)$. The same absolute bound holds with bounded signed tags of modulus at most one. For weight two the corresponding absolute bound is $O(nX)$ by $|\alpha^j+\beta^j|\le2\sqrt{p^j}$. A change in primitive five-cycle labels at inert primes therefore demonstrates a genuine local descent failure while affecting only a trivially bounded higher-degree term upstairs. Exact prime-ideal decompositions for $\mathbb Q(\sqrt3)$ at $X=100,1000,10000$ check the grouping. This estimate uses no Stepanov section. The desired all-$X$ bound for $\psi_K(X)-X$ is equivalent, at the requested exponent, to the one for $\theta_K^{(1)}(X)-X$. Neither candidate bounds this degree-one discrepancy. The archive asks for an entire completion of $(s-1)\zeta_K(s)$ with every zero in $\Re s>0$ on $\Re s=1/2$, for every number field. [Archive ERH statement](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14)

**OPEN.** In positive genus `WeilOfDiscs` and `DiscsOfWeil` compare with *presentations* in both directions. `IsPsiHeight` asks for one such presentation, whereas `DiscIsPsi` puts the infimum of `Pair.DiscLe` within bounded distance of **every** suitable Weil family via `IsHeightOfPsi`. The chartwise norm, the exact four-point calculation and the pinned positive-genus benchmarks justify score 2. A global lower disc-product bound with slope $1+\varepsilon$, the presented comparison in full generality and its effective constants remain open for the candidates. For BMY put $d=g-1>0$. The real envelope of $2d(1-u)+3su^2$ on $0<u\le1$ is $3s$ for $3s\le d$ and $2d-d^2/(3s)$ otherwise. At $(g,s)=(2,1/2)$ the optimizer $u=2/3$ gives $4/3$, with best integral reciprocal degree giving $11/8$. This checks the exact $\rho_g(s)$ readout. Deriving its global determinant/volume inequality from either candidate is open. [Psi quantifiers](../../statements_only/statements_only/SharpMordellConjecture.lean#L604-L628) · [Weil comparisons](../../statements_only/statements_only/SharpMordellConjecture.lean#L638-L656) · [Every family and disc infimum](../../statements_only/statements_only/SharpMordellConjecture.lean#L696-L731) · [BMY local definitions](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L254) · [Global BMY bounds](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L294)

### Three falsifiable predictions for a proof behind the archive

1. At `SharpMordellConjecture.IsIntegralForm`, any common construction recovering both exact fieldwise lattices must expose a field-dependent enlargement or a non-isometric comparison. On $8\omega^4$ the two acceptance decisions are opposite. A Cartesian unit-ball derivation accepting the same scalars at both fields would contradict this witness.
2. At `ArtinLSeries.IsEulerFactor`, a native primitive icosahedral factor after the indicated quadratic extension must use the exchanged five-cycle tag at both 5 and 7. In degree five the restriction is trivial on the order-five element. A proof using a field-invariant primitive scalar for both factors would fail these specified local determinants. An independent model may instead retain descent data or all powers.
3. If a Stepanov proof of `ExtendedRiemannHypothesis.Statement` uses these full labelled residue tubes, inspect its signed $m$-jet comparison at 5 or 7. Its image pays at least $\binom{m+1}{2}\log p$ per prime. To obtain a subquadratic budget it must relax the lift quantifier, use fewer jets, use a different integral comparison, or exhibit an independent offsetting estimate. An integral carrier with every stipulated signed jet and strictly smaller index would directly contradict Theorem 2.

## Lean certificate

The following complete source formalizes reflection of equality under a common extension, its specialization to the two order-five labels, and the impossibility of reflecting the two stated dyadic thresholds. The geometric identification of the thresholds, the jet-ideal theorem and the analytic estimate above are paper arguments. The module has no archive assumptions hidden in imports.

```lean
import Init

namespace ThreePillar

theorem powerFibre {G A B : Type} (power : G → Nat → G)
    (label : G → A) (pull : Nat → A → B) (native : Nat → G → B)
    (reflects : ∀ n a b, pull n a = pull n b → a = b)
    (compat : ∀ n g, pull n (label g) = native n (power g n))
    {g h : G} {n : Nat} (same : power g n = power h n) : label g = label h :=
  reflects n _ _ ((compat n g).trans ((congrArg (native n) same).trans (compat n h).symm))

def orientation (j : Nat) : Int :=
  match j % 5 with
  | 1 | 4 => 1
  | 2 | 3 => -1
  | _ => 0

theorem noPrimitiveScalar {B : Type} (pull : Nat → Int → B) (native : Nat → Nat → B)
    (reflects : ∀ n a b, pull n a = pull n b → a = b)
    (compat : ∀ n g, pull n (orientation g) = native n ((g*n) % 5)) : False :=
  (by decide : orientation 1 ≠ orientation 2)
    (powerFibre (fun g n => (g*n) % 5) orientation pull native reflects compat
      (g := 1) (h := 2) (n := 5) rfl)

theorem noDyadicReflection (base good : Nat → Prop)
    (down : ∀ j, base j ↔ 5 ≤ j) (up : ∀ j, good j ↔ 3 ≤ j) :
    ¬ (∀ j, good j → base j) :=
  fun reflect => (by decide : ¬ 5 ≤ 3) ((down 3).mp (reflect 3 ((up 3).mpr (Nat.le_refl 3))))

end ThreePillar
```

**COMPUTED.** The extracted source compiled with Lean 4.34.1 through `lean_4341_toolkit.py` in 2.024 s, with zero warnings and zero errors. `leanchecker -v ThreePillarCompatibility` exited 0 in 4.372 s. The toolkit audited five stored declarations, including three theorems, with zero placeholder dependencies and zero nonstandard axioms. Separate `#print axioms` checks on the definition and all three named theorems each returned “does not depend on any axioms”. The toolkit classifies the module as `[lean-helper]`. The report contains its full source above. *Toolkit* *(private archive)*

## Verification and SHA-256 receipts

The standalone verifier uses exact integers, finite-field arithmetic, rational numbers, symbolic determinants and Smith normal forms. Its six stages are `marked`, `elliptic`, `artin`, `jets`, `legs` and `powers`. A whole-process `signal.alarm(15)` starts before the SymPy import. The default checkpoint is temporary. An explicit checkpoint is written by atomic replacement and bound to the verifier digest, SymPy version and actual ground type. [Verifier](../checks/astra_w12_three_pillar_object_check.py)

```sh
v=attacks/checks/astra_w12_three_pillar_object_check.py
SYMPY_GROUND_TYPES=flint uv run --offline --python 3.12 --with sympy --with python-flint python3 -B "$v"
SYMPY_GROUND_TYPES=python uv run --offline --python 3.12 --with sympy --with python-flint python3 -B "$v"
```

| SymPy 1.14.0 ground type | Full calculation | Wall time including launcher | Partial checkpoint resumed | All six stages reused |
|---|---:|---:|---:|---:|
| FLINT, python-flint 0.9.0 | 0.6555 s | 0.78 s | 0.4159 s | 0.2191 s |
| Python | 0.6333 s | 0.74 s | 0.3826 s | 0.1582 s |

Both fresh invocations exited 0. From an empty working directory each backend also wrote `--stage jets --checkpoint state.json`, resumed with `--checkpoint state.json --resume`, then reused the complete checkpoint. Both rejected a corruption and a checkpoint from the other backend. The canonical result hash covers the sorted compact JSON first line, excluding its newline. Timings and metadata are outside that hash.

| Input or output | SHA-256 |
|---|---|
| `SharpMordellConjecture.lean` | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `BogomolovMiyaokaYau.lean` | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| `ArtinHolomorphy.lean` | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| `ExtendedRiemannHypothesis.lean` | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| Wave 11 Astra synthesis | `ab7dc483ec3c239ddf9fb5226478597c64545408d9b438aff67da57f8e9d57d9` |
| Wave 11 Fable hindsight | `10349d6b009363d85c1f73b22659c95fd43b7dfa300c39eebb11d32b65e06860` |
| Wave 11 Fable hybrid | `6897b442ea42d3e64ac71e2807bc64e12fb8fa606e98b5cdee705410db58d797` |
| Module 77 source for the dyadic rational theorem | `6df8f7e1466d3b122ac98e3caeabacf2ef3922604ba77fe539244f7ae8d62df7` |
| Wave 10 Test C report | `a8403a9e49790842c6041d68be5414721c7353a5ddfc42a23c3904fccab4f627` |
| `lean_4341_toolkit.py` | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Lean source block as UTF-8 with final LF | `a5f5a8fa9f42409b724c79f137779657e7ed3f7bf8f53f0f0d90c36422044ee4` |
| Kernel-replayed `ThreePillarCompatibility.olean` | `2bb2d4bc2b5b854778bb57e26d62288019253dda96eaeff87b459bef021f3601` |
| Standalone verifier | `05cbd084e12cd61d9195a8723d3f460e1e6cdae985b68053d6b508a090a82984` |
| Canonical six-stage result, both backends | `4b285e2c006ca6bc0ed6a507c5a9b4b54016dd451dc887604d9f847d275a074a` |

**REFUTED.** One native centre cannot retain primitive five-cycle orientation as a Cartesian scalar. The exact rational and stable dyadic lattices cannot be tensor powers of a single pullback-reflecting unit ball. Field-uniform vanishing on the full signed jets cannot have subquadratic carrying cost. These three conclusions have explicit witnesses or attained bounds.

**OPEN.** A field-natural construction could keep the Weil descent action, a separate native form lattice and an auxiliary vanishing law weaker than uniform residue-disc vanishing. A new signed estimate for the degree-one prime sum, or a general obstruction covering those alternatives, would decide the remaining unification question.
