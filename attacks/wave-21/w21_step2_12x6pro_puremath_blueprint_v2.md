# Wave 21 · Step 2 · Twelve questions on the arithmetic of the integers · v2

**North Star.** Die Entdeckung der gemeinsamen zugrunde liegenden Theorie der Integer. Across the 41 statements, can passage between two integral structures preserve a specified primitive relation, the signs of its local contributions and a bound uniform in rank? Each problem below gives a test with a quantitative failure criterion. A common mechanism is a conjecture.

### LOAD-BEARING PROVED

[theorem | independent_audit | class] Three starting facts fix the scale of the questions. On a polarized abelian variety of dimension $g$, if the cyclic closure of $P$ escapes a proper set with total component degree $D$, some $mP$ escapes with $1\le m\le(D+1)^g$. For a neat Siegel quotient in characteristic zero the resolved log pair over each positive-dimensional interior subvariety satisfies $g(K+B)-2\lambda\succeq0$ in the pseudoeffective order. For every $A_5$ extension of $\mathbb Q$ the two ordinary Artin factors in D19 have no pole on the real open strip interval or on the central segment $|t|\le1/4$. Each assertion has its own hypotheses. None supplies a height comparison, an effective exceptional degree or a faithful binary sign for free.

### CONDITIONAL / PARTIAL / NUMERIC

[implication | unchecked | class] The new relative calculation for systems of direct sums of rank-one and rank-two rows is an intermediate paper result with a rank-two premise. D13 starts beyond it. D23 starts with the disputed geometric inequalities, then separates arithmetic transfer. For D19, D23 and D24 the new support, surface and isogeny refinements are paper proposals to check before relying on them. In D19 the finite support tests distinguish formal packets. The missing premise is arithmetic positivity on the indicated vectors.

### HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | universal] A marked integral relation may be easier to transport than an entire space with an effective basis. Test this by comparing the losses of the single mark in D14, D17 and D22. Arithmetic positivity may require marking a representation or an embedding as well.

### FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | independent_audit | class] The coefficient-one lower bound uniform in the number of summands fails at $h=|A|$ even on prime cubes. The actual multiplier depends on $h$. Ground places without a nodal model pay $2g-2$, including the potentially good genus-two examples. Abelianity over the source field is automatic for a rational cyclic kernel. A linear sweep admitting a virtual triplet difference cannot prove general holomorphy.

### DO-NOT-REDO & KILL CRITERIA

Use the stated oracle in each question only. An implication must list its exact hypotheses. For a failure give a witness, the inequality it kills and a surviving weaker target. For a success include every change of field, metric, degree and coefficient. In particular, an unpriced effective constant does not meet a printed bound. A finite group calculation does not prove the required arithmetic positivity.

Throughout, $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$. Write $a_0(n)=n+1$, $a_{j+1}(0)=a_j(1)$, $a_{j+1}(n+1)=a_j(a_{j+1}(n))$. Heights are absolute logarithmic unless marked relative, $\delta_F=\log|\operatorname{disc} F|/[F:\mathbb Q]$, $Nv$ is ideal norm and logarithms are natural unless marked. The row numbers follow alphabetical order. Artin and Dedekind are 04 and 10, relative abc is 03.

## Twelve problems

Start with D23 Seat 1, D13 and its D22 test instance. D23 Seat 2 depends on Seat 1 for the weighted curve comparison. The Hodge comparison has a separate premise. D14 is an independent transport problem. In each case the target beyond the stated inputs is open unless a proof is supplied.

### W21-D13 · The first connected rank-three circuit at the printed price

**Oracle granted.** Row 18 in rank two over every number field, with the full family of parameters below. No higher-rank conclusion or effective bound on transient exceptions is granted.

Let $K$ have degree $d$, $r\ge2$, $n\ge0$, and let $L_1,\ldots,L_R$ be rows of length $r$ over $K$. At every infinite place and every $v$ in a finite set $S$ choose an ordered basis $L_{vi}$ from these rows. Use sup norms on vectors, ordinary real or complex modulus with weight $d_v=1,2$ and $|\pi_v|_v=(Nv)^{-1}$ with weight one at finite places. Set
\[
 h(x)=d^{-1}\sum_v d_v\log\|x\|_v,\quad H=\max_j h(1,L_j),\quad
 \Lambda=1+H+\log|\operatorname{disc}K|+\sum_{v\in S}\log Nv,
\]
\[
 B=2^{(16(r+R+1))^{3r+70}(d+1)^7(n+1)^6
           (1+\lfloor\log_2((d+1)(n+1))\rfloor)^7}.
\]
For $0\ne x\in K^r$ with $h(x)>B\Lambda$ and
\[
 \prod_{v\mid\infty\ {\rm or}\ v\in S}\prod_i
 (|L_{vi}x|_v/\|x\|_v)^{d_v}
 \le \exp(-(r+1/(n+1))d h(x)),
\]
produce $0\ne y\in K^r$ with $yx=0$ and $h(y)\le 4^r(r+1)^2(1+H)$.

**T1 baseline.** First check the following relative reduction only where the proposed argument needs it. In a direct sum of blocks of dimensions $q\le2$ use a fixed matrix $C$ of original basis rows per block, $z=Cx$, and write the selected forms as $lC$. Put $t=n+1$, $b$ equal to the number of rank-two blocks, $P_z$ equal to the corresponding selected product with $z$ in place of $x$, and $G_z=-\log P_z/d-qh(z)$. Cramer's rule gives $h(1,l)\le3H+\log2$. The product formula gives $\sum G_z\ge h(x)/t-2rH$. A rank-one block of $m$ rows contributes at most $2mH$, a rank-two block at most $(m-2)h(z)+m(3H+2\log2)$. Thus some rank-two block gains $3h(x)/(4bt)$, or the hypothesis fails. For $r\ge3$, $B>64rRt\,B(2,m,d,2bt-1)$. Apply the oracle at $t'=2bt$ and lift the normal by $C$, at cost at most $144(1+3H+\log2)+2H+\log2$. A nonzero row vanishing on $x$ already suffices. Ignore any identically zero rows while keeping the original $R$ in $B$. This covers a rank-two circuit plus coloops, including rescaling and a common coordinate change.

**First attack.** Use $X,Y,Z,X+Y+Z$ in rank three. Every three of these four rows are independent. Then allow a single larger minimal dependence and arbitrary frames. Test a determinant or Witt construction with slot $j$ of degree $p^j$ and energy $jp^j$. Exhibit the auxiliary space, vanishings, arithmetic coefficient losses before choosing $p$ and the actual linear extraction. On a fixed proper subspace prepay the height of the *whole* restricted matrix, including finite denominators and all cross terms. For a rational $k$-plane with multiplicative Plücker height $P$, a safe D08 loss on a weighted maximum is $\Gamma=(k+1)(k!\binom rk A^kP)^{\binom Rk}$ for joint coefficient height $A$ with $\log A\le RH$. Charge $Q\ge\Gamma^{2/\delta}$ to halve a gain $\delta$. Prove any required conversion back to the selected product. Finding this subspace early enough with a cheap equation is a separate problem.

**Kill.** Take coprime $a,b>e^{1024}$, $x=(a,b,ab)$, $c'=a+b+ab$. Use the coordinate basis at infinity and on $ab$, replacing $X$ by the sum at primes of $c'$. The product is $1/((ab)^3c')$ and $n=1$ works. Reduction modulo $a,b$ excludes an integral primitive normal of log height $\le1024$. The claim must therefore force $ab\le(e\,\operatorname{rad}(ab c'))^{B(3,4,1,1)}$. The old split test with $X+Y$ has $c=a+b$ and already contains the polynomial abc consequence B46. Do not interchange the radicals. Stop an extraction if $n$, the field discriminant, the prime sum or $h(x)$ survives in the normal price. A count of subspaces, or control only after an unknown last exception, is insufficient.

### W21-D14 · A ternary relation from a marked ideal power

**No oracle.** Use the three input marks and their sum. Independently test the integral transport step at its own entrance height.

For $u\ge 2^{64}$ a power of two, put $s=8$, $E=u^8$, $A=u^{12}$, $L=u^{2^{26}}$, and let $R\ge L$ be a power of two. Put $c=R^{-10}$, $B=R^{10^9}$, $J=2^{B^5}$, $X=J^{20} B$, $H>2^{X^3}$. For integral $a_i\ne0$ in a number field $K$ of degree $d\le u$ impose $\log\max_\sigma(1,|\sigma a_i|)\le H$, $\log|\operatorname{disc} K|\le e^{-401X}H$. Use $F=X_1+X_2+X_3$ in three variables. Suppose $F(a)\ne0$. For integral ideals write $\ell(I)=d^{-1}\log N I$, $\ell(z)=\ell((z))$ and $\gcd(I,J)=I+J$. Require
\[
 I_i^E\mid(a_i),\quad E\ell(I_i)\ge\ell(a_i)-u^{-6}H,\qquad
 I_*^E\mid(F(a)),\quad H/(4u)\le E\ell(I_*)\le H,
\]
and $\ell(\gcd(I_i^E,I_j^E))\le u^{-50}H$ for distinct marks, including $*$. Does there exist a nonzero homogeneous polynomial of positive degree at most $L$ with coefficients in $\mathcal O_K$ vanishing at $a$ with log coefficient house $\le4cH$?

**Scale.** There are $\binom{L+2}2$ monomials and one value equation. At the largest allowed height, ordinary Siegel comparison costs about $LH/(\binom{L+2}2-1)\sim 2H/L$ before its field errors. Gain at least order $L^9$ when $R=L$, more when $R>L$. Identify where each $I_i^E\mid(a_i)$ and $I_*^E\mid(F(a))$ enters the gain. A proof from determinant size alone must explain that saving.

Construct a scalar polynomial in length-eight Witt variables with slot weights $p^j$ and energies $jp^j$, degree per variable in $[(1-u^{-4})A p^7,A p^7]$ and minimum marked degree $u^{-2}A p^7$ in every root coordinate of $F$. Derive the characteristic-zero relation via elimination, Taylor pairing, simultaneous reduction at the places above $p$ and an integral lift of the specified target. Fix all labels and helper coordinates before the auxiliary prime, or bound their choice uniformly. As calibration, for coprime $1\le a<b$, $k\ge6$, $2|t|\le ab^{k-1}$ the rational labelled-word sup norm has secondary cost at most $\lceil(b-1)/(2k)\rceil$ in addition to the maximum of the two least absolute endpoint residues for $t$. Test $\alpha=2(1+\sqrt2)^N,\ \beta=3$ in $\mathbb Z[\sqrt2]$ where balancing one real place costs the other. This tests the lift only. Exhibit the third entry and all four ideal inequalities before calling it an admissible example. For a signed replacement of a labelled word, follow its primitive evaluation through the telescoping kernel. Equal normalized approximants cannot supply two independent conditions.

**Kill.** If the proof uses ideal divisibility as a small generator, copies integral labels as scalars in arbitrary residue fields, chooses a rank after the collision, ignores the other archimedean embeddings or divides a marked lift by a nonunit, reject the step. Tensoring one functional gives an upper bound only. The displayed entrance cost already exceeds the general D13 budget. Quantify compression before claiming transfer.

If unit losses defeat the stated hypotheses, test the repair replacing $\ell(a_i)$ by the normalized archimedean positive part and prove the dependence on $d$.

### W21-D15 · Diagonal septics and the proposed tail in exponent nine and above

**Oracle granted.** Only the named V/W interfaces [trusted_external_import, openai/math@0a7d702b] for the obstruction, thresholds, elimination, Taylor pairing and energy. The small moving relation and the estimate on its components are to be audited. Give two separate verdicts.

Let $F$ be a number field of degree $d$, $N\ge7$, $N\ne8$, $c_i\in F^\times$, $x_i\in F$, $\sum_{i=0}^3 c_i x_i^N=0$, and no sum of two distinct terms zero. Write $h_F=d h$ for projective relative height and $S=\{v:\operatorname{ord}_v c_i\ne0\text{ for some }i\}$. Prove
\[
 N h_F(x)\le h_F((c_i^{-1})_i)+a_{13}(28)\sum_{v\in S}\log Nv+
 a_{13}(d+29)(1+\log|\operatorname{disc}F|).
\]

**Septic premise, test T10.** Over $\overline{\mathbb Q}$ every integral curve of geometric genus at most one on a diagonal septic lies in the pair-sum locus. Prove this, find an exception, or label it as an extra assumption for the septic conclusion. Explain necessity by descent to one number field and unbounded heights on the normalization after a finite extension. In genus one obtain a nontorsion point, for instance via infinitely many points of bounded degree from a pencil and Northcott on the Jacobian. A single zero coordinate is permitted. The coordinate section requires separate treatment.

For a curve of degree $e$ on the quotient plane $\sum w_i=0$, $w_i=c_i x_i^N$, let $n_Q$ be the order of the subgroup of $\mathbb Q/\mathbb Z$ generated by the local orders of coordinate ratios divided by $N$ on its normalization. Put $\Delta_N=2g-2+\sum_Q(1-1/n_Q)$. Check $2g'-2=h\Delta_N$ and $\deg\mathcal O(1)'=he/N$ on each connected normalized lift of degree $h$. For seven the candidates with $\Delta_7\le0$ have $(g,\#\text{ active branches})=(0,0),(0,2),(1,0)$. Include elliptic twists and simultaneous zeros at crossings. Classify them or bound the first remaining degree. A finite reduction requires a proved bound on $e$.

**Tail audit.** For $N\ge9$ test the nonline Wronskian estimate
\[
 4he(1-2/N)\le 3he+6g'-6,\qquad \Delta_N\ge e(1-8/N)/3\ge e/27 .
\]
Check that three independent powers may be changed at each point and that the same divisor is being counted. Treat lines separately. Audit the arithmetic bridge from $R_P\le d^{-1}\sum_S\log Nv+4H'/N$, $H'=h((w_i)_i)$, to a second equation of field-independent bounded degree $L$ and height $\le4R^{-10}H'$ with free auxiliary scale $R\ge L$. Check the extension of degree $\le L$ for a factor, the index and different at singular branches, all tower costs and the absorption of the moving height. The desired intermediate bound is $H'\le200L d^{-1}\sum_S\log Nv+10\mathcal T(1+\log|\operatorname{disc} F|)$ with $200L<a_{13}(28)$ and $10d\mathcal T<a_{13}(d+29)$. Track explicitly what is used for seven with a zero coordinate. No assertion at eight.

**Kill.** If the extra equation is a multiple of the input, if a positive-dimensional component is silently removed as a line, if new unramified primes are charged to $S$, or if an $O(h_F(c))$ replaces the displayed inverse-vector term, stop. Test nearly perfect powers $t^7+2$ and nonzero pair sums after every projection. Divisibility at high powers is not automatic at seven. A linear-only exceptional divisor cannot be assumed for four summands. On $\sum z_i=0$ the four permutations of $z_j^3+27\prod_{i\ne j}z_i=0$ and the three pair lines already cost degree 15 in the small-error sharp higher abc test. This calibrates that test only. Prove any transfer to powers.

### W21-D16 · Descent of a plane equation with a priced coefficient sum

**Oracle granted.** The exact Row 18 and Row 05 inequalities may be assumed as conditional premises. In a separate statement grant a numerical moduli bound $h_{\rm mod}\le M(1+d^{-1}\sum_S\log Nv+\log|\operatorname{disc} F|)$. Specify the embedding defining $h_{\rm mod}$. No descent, choice of coordinates, cut degree or bound on the twist is granted.

For every smooth projective geometrically integral $C/F$ of genus $g\ge2$ over a number field of degree $d$, with good reduction outside a finite set $S$, produce $z_1,z_2\in F(C)$ generating this field over $F$ and an irreducible $G\in F[X,Y]$ vanishing on them such that
\[
 \deg G\le8g-8,\qquad
 \sum_{m\in\operatorname{supp}G}h(G_m)\le
 a_{28}(g+d+5)\left(1+d^{-1}\sum_{v\in S}\log Nv+\log|\operatorname{disc}F|\right).
\]
First treat genus two without assuming a rational branch point. Mark the six-point discriminant and the descent conic. Obtain low-height coordinates by applying a charged determinant to the unit and collision relations on branch differences. In genus two the bicanonical map still factors through the hyperelliptic quotient. Start with the very ample $3K$ of degree $6g-6$ and compare canonical or bicanonical projections where birational. Explain how to choose a birational projection over $F$ with a bounded denominator ideal and a nonvanishing minor. Separate the cost of obtaining moduli height from the cost of descent and writing the equation. Return an explicit coefficient of $M$ and the largest permissible $M$ in each case.

**Kill.** If the result only constructs a model after extension, assumes a rational point on a conic, uses a map of degree greater than one onto the plane image, or bounds one projective maximum without buying a scale and all coefficients, that reduction fails. Account for twists even at bounded moduli. A count of isomorphism classes alone gives no height.

**Transfer test from D04 and D07.** In a fixed three-dimensional torus, $Y=1+X^n$ with $Z$ free has degree $n$, exactly $2n+1$ optimal subvarieties and $2n$ maximal atypical lines, although defined over $\mathbb Q$. Its mixed character width costs at least $n$. A pure bound in field degree does not have these quantifiers. Track the transcendence basis, finite degree above it, polynomial cut degree and coordinate change separately. Charge the minors of the marked lattice map, its index, affine translate, level and denominator ideal. Under a finite map count *all* distinct boundary preimages and price the height of the boundary equations, even if the branch values have been normalized to three points. For a degree-$d'$ Belyi map on a degree-$D$ plane model $F=0$, presented in degree $e$ with joint height $h_\beta$, put $Q=e h(F)+D(h_\beta+\log2)+\log((D+e)!)+e\log(D+1)+D\log(e+1)+\log2$. A finite reduced target cut $E$ away from the three marks gives the plane-image sum bound $2Q(d'-2g+2+d'\deg E)+2d'D h_\Sigma(E)$ including the marks. Check the dependence on $h_\beta$ and the cost of reaching this presentation before invoking the bound.

### W21-D17 · Relative abc with the exact discriminant coefficient

**Oracle granted.** Rational abc in the form $c\le T_3(12j+90)\operatorname{rad}(abc)^{1+1/(j+1)}$ for every $j\ge0$ and coprime positive $a+b=c$. No number-field abc or free discriminant comparison. Put $d=[F:\mathbb Q]$.

For $x\ne0,1$ in $F$, put $R_F(x)=d^{-1}\sum_{v:\ v(x)\ne0\ {\rm or}\ v(1-x)\ne0}\log Nv$ with additive valuations. For $F/k$ of relative degree $r$, $n\ge0$, $b=[k:\mathbb Q]$, $z=((r+3)!)^{160}(n+2)^2$, prove
\[
 h(x)\le(1+1/(n+1))(R_F(x)+\delta_F)+T_2(z)(\delta_k+(1+\log b)^{2^z}).
\]
As a weaker route toward the other two clauses seek $h(x)\le A R_F(x)+B\delta_F+C(1+\log d)^E$ with respectively
\[
 (A,B,C,E)=(2+1/(n+1),2+1/(n+1),2^{(4096(n+1))^{864}},2^{60}),
\quad (1+1/(n+1),2^{2^{13}(n+2)},T_2(2^{16}(n+2)),2^{2^{13}(n+2)}).
\]

**T12 first.** Isolate $B$ in a proof by a finite map of degree $m$. Follow the rational image, fields of definition, relative different, boundary radical and height multiplier in both directions. Work out $m=2$ and arbitrary $m>1$. Either keep $B=1+1/(n+1)$, or prove a lower bound on $B$ for a precisely specified class of transfers using sharp examples. Multiplication by $m$ is a hypothesis to test. A map evaluated over $F$ need not take rational values. Reconcile $h(f(x))=m h(x)+O_f(1)$ with the radical of the entire inverse divisor, cancellations and ramification. For a degree-$m$ Belyi map from a curve of genus $g$ the reduced count is $m-2g+2$, so absorbing an error on that count needs $\epsilon(m-2g+2)<2g-2$ in the direct genus $>1$ argument.

**D07 and D09 controls.** Track $D-D_{\rm red}$ separately from field ramification. For prime $N\ge5$ congruent to 2 modulo 3 and $s\ge1$, with $A=2\cdot3^s$ and $f=X^N-(A-2)X+A$ a root has excess $(s-1)\log3/N$ at 3 even when 3 is unramified. In the auxiliary radical-saving version of rational abc, a proposed payment on $X^N+B X^k+A$ uses $\operatorname{rad}|\Delta|\le\sqrt{|\Delta|D_{\mathbb Q(x)}}$ for the polynomial discriminant $\Delta$ and root $x$. With $N-k\ge5$, $\gcd(N,k)=1$, $\gcd(A,B)\le2$ and irreducibility, the resulting height budget above its threshold is $\delta_{\mathbb Q(x)}+6\log N+2$. Any use here must reprice the threshold under this question's oracle. Move beyond this calculation by allowing a third moving coefficient or large common coefficient ideal. A retained direct multiplier $3^{2^{(k')^3}}$ has integer budget $k'\le2^{4n+30}-1$ under the D09 normalization. Do not infer necessity of three largest prime powers or a prescribed final bin from that budget. The affine transports of actual signed deletions give identical normalized approximants. Also $1/(1-1/(n+3))=1+1/(n+2)$.

**Independent specialization.** Instead of paying for every high-power divisor separately, impose simultaneous jet conditions on $c_4^3-c_6^2=1728\Delta$. Quantify the denominator ideals of the marked tensors at 2, 3 and additive primes. For any elliptic curve over $F$ test the direct target
\[
 d^{-1}\left(\sum_v \operatorname{ord}_v\Delta_{\min}\log Nv+
 \sum_{\sigma:F\to\mathbb C}\log^+|\sigma j|\right)
 \le(6+1/(m+1))(\delta_F+d^{-1}\sum_v f_v\log Nv)
       +7T_2(((d+3)!)^{160}(36m+42)^2)+72,
\]
where finite $f_v=0,1,2$ at good, multiplicative, additive places. Prove the implied minimal-discriminant and $j$ bounds. Also compare the ordinary minimal-discriminant intercept $7T_{100(d+1)}(d+36m+40)+72$ and establish its computability. For globally minimal integral models over $\mathbb Q$ put $\epsilon=1/(n+6)$, $K=T_3(12(n+5)+90)$, $N$ the actual conductor and $B_0=6(K(36N)^{1+\epsilon})^{1/(2(1-5\epsilon))}$. Test $\max(|c_4|^3,c_6^2,1728|\Delta|)\le B_0^{12}$ for the minimal invariants, $-\tfrac12\log\operatorname{area}\le\log B_0$ with area $2\int_{\mathbb C}|4x^3+b_2 x^2+2b_4x+b_6|^{-1}\,dx$, and $\prod c_p\le(2k)^{2^k}B_0^{12/k}$ for $k\ge1$ using actual local indices $c_p$. Separate any implication relying on rational abc from a proof of that premise.

**Kill.** A power $d^u$ for each $u>0$ need not be polylogarithmic. A free coefficient on $\delta_F$ cannot be repaired by choosing $u$ from $d$ alone. Distinguish $e-1$ from the different in wild towers. Reject a reindexed last bin that has no net saving after summing its full fibre, or an extra exponentiation when passing from a log height to a multiplicative bound.

### W21-D18 · A single-point gap at the quaternionic orbit minimum

**No oracle for the gap.** Work first at fixed moduli and fixed rational $\eta=1/100$ above a priced height. Retain the entire point field.

Start with a principally polarized geometrically simple surface $A/k$ on the compact discriminant-six quaternionic Shimura curve, with a maximal order action and potentially good reduction everywhere. Assume all endomorphisms are defined over $k$. Pass to good reduction and level structure at explicitly bounded cost. Let $F=k(Q)$, $r=[F:k]>1$, $Q$ nontorsion, $Q_i$ its conjugates. Put $G=\delta^{\rm good}(F/k)$, the norm logarithm of the relative different at good primes divided by $[F:\mathbb Q]$. Write $h=\widehat h_\Theta$ and $H=\max(1,h_F^{\rm st}(A))$ for stable Faltings height in a stated normalization.

Use $i^2=-1,\ j^2=3,\ ij=-ji$, involution $x^*=(3i+j)^{-1}\bar x(3i+j)$ and the order basis $(1,i,(1+i+j+ij)/2,(-1+i+j-ij)/2)$. The **only deliverable** is a numerical $C$ fitting $a_{32}(2)$ after field transfer, such that for $0<\eta\le1$
\[
 G/(r-1)-\log2\ge\eta H\quad\Longrightarrow\quad
 m:=\min_{0\ne b\in\mathcal O}h(bQ)\ \ge\ H\bigl(\eta/(2[F:\mathbb Q])\bigr)^C.
\]
A unit and its inverse preserve the point field and collision hypothesis. For a minimizing nonunit prove preservation or control the loss in $k(bQ)$, including the possibility of a rational image. Do not replace the orbit minimum by an arbitrary representative. The ordinary rational rank-one problem lies outside the assumption $r>1$. Once a point gap is known on an isotypic variety, every nontorsion point generates under endomorphisms and the Hermite bound for the lattice minimum pays the regulator clause. No regulator problem is assigned.

Prove a good-prime collision estimate by the different and the formal group, including wild primes. Test the proposed identity
\[
 h(R)+\tfrac12 h_F^{\rm st}(A)+\tfrac12\log(4\pi)
 =(R\cdot\bar\Theta)_{\rm fin}-\sum_\sigma w_\sigma\log\|\theta(R)\|_\sigma
\]
for a symmetric odd theta through zero avoiding $R$, normalized $L^2$ norm $2^{-1/2}$ and normalized archimedean weights. Correct the constant as needed. Against positive mass of order $a(a-1)\eta H$ seek total negative error $\le C_0a\log(2a)(H+1)$ on multiples of a difference or weighted translates. Pay for torsion differences and for multiples on the divisor. Reprice small heights and varying $\eta$.

**D01 and D10 boundary.** A fixed proper exceptional set may contain entire fibres and an arbitrarily long prescribed finite prefix. With degree $D$ in one abelian fibre, a noncontained orbit escapes by $(D+1)^2$ on a surface, losing $(D+1)^4$ in the height. A dense orbit has such an escape on a proper fibre cut. The fixed-power grid argument already gives qualitative comparison on the compact curve using the bounded point field and charging ramification by its different. It gives no numerical uniform degree. Bound the exceptional slices and vertical heights if using this route.

**Kill.** The units $2\pm j$ have product one and their images sum to $4Q$. An orbit invariant cannot always equal $36h(Q)^4$. On the resolved theta surface distinguish bigness threshold $1/2$ from self-intersection zero at $1/4$. Discard an argument valid unchanged on torsion multisections, one using only reduction of moduli or one with error depending on the varying multisection.

### W21-D19 · Signed divisors beyond permutation characters

**Oracle granted.** Brauer continuation, the functional equation, inertia-fixed local factors and Dedekind ERH [trusted_external_import, openai/math@0a7d702b] for support on the critical line. No positivity of a virtual order pairing is granted.

**First arithmetic test.** For $A_5$ use the orders $(m,x,y,z,w)$ on $(1,3,3',4,5)$ and $R=x+y+4z+3w$. With $P_H$ the permutation character on $G/H$, $\Psi=P_{C_2}+2P_{A_4}-3\mathbf1$ has degree 37. For this character the optimal denominator exponent is three for permutation sums, two for linear inductions. Thus $R\ge-2m$, and $z\ge-m$ by $4=P_{A_4}-1$. At $41959$, meaning the splitting field of $X^5-X^4-18X^3-15X^2+13X+3$, ordinary central pole exclusion is settled. The 25 ordinary join–meet tests also have a separate positive result under ERH. Work at ordinates where the base zeta function vanishes, or on the remaining **faithful** problem.

In $2.A_5=\mathrm{SL}_2(\mathbb F_5)$ use faithful orders $(a,b,c,d)$ in degrees $(2,2',4,6)$. The lift of the 37 is blind to these. The degree-73 defect from two distinct order-five groups tests $R+2a+2b+4c+2d$ with indicator $-1$. The central sign in question is $b=(b+c+d)-(c+d)$, still undetermined by the two packets $(1,\pm1,0,1)$. Supply an arithmetic inequality excluding the negative packet. For an order character $\Theta$ write $K(g,h)=\Theta(g^{-1}h)$. Take $I,-\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right),-\left(\begin{smallmatrix}1&0\\4&1\end{smallmatrix}\right)$, conjugating by $\mathrm{diag}(2,1)$ if needed so the first doublet has trace $(1-\sqrt5)/2$ at the nonidentity elements. In the spin part the all-ones values are $12-6\sqrt5$ and $30$. Opposite weights on the three central negatives isolate this test at four times the value. Derive its sign from arithmetic, or identify a precise failed step.

For the ordinary four, the vector $1_{g(1)=1}-1_{g(2)=2}$ has support 18 and quadratic value $270z$. Smaller supports through 17 can all pass on formal monomial-positive packets with $z<0$. The four-point value $-24$ in D01 detects a particular packet only. A proof for $z$ suffices for both ordinary Dedekind clauses with the linear inductions. Artin needs individual triplets as well.

**Signed alternative.** For a fixed finite Galois extension over a number field and a nontrivial irreducible character $\chi$, use inertia-fixed local factors. Write $L=\sum A(n)n^{-s}$, $1/L=\sum B(n)n^{-s}$ in absolute convergence. Put
\[
 b_j(n)=\frac{(-1)^j}{j!}\sum_{de=n}A(d)B(e)\log^j d,\quad
 W_j(y,t)=\sum_n b_j(n)n^{-1/2}e^{it(y-\log n)}(1-|y-\log n|)_+ .
\]
At signed order $z$ (in this paragraph for the chosen $L$), the fourth response is $\binom z4$, equal at $-1$ and $4$. Orientation begins at $j=1$. At $j=5$ the response vanishes at orders zero through four, with values $-1,0$ at $-1,4$. Use the established Abel calibration for fixed $\gamma\in\mathbb R$, nearest integer $t$,
\[
 \lim_{\sigma\downarrow0}\sigma^5\int_0^\infty
 W_5(y,t)e^{-(\sigma+i\gamma)y}\,dy
 =\operatorname{sinc}^2((\gamma-t)/2)\binom{z_\gamma}{5}.
\]
Preserve the Abel limit when changing windows. The target is an arithmetic lower bound for the real part strictly above $-9/10$ for all $\gamma$ obtained without a zero list. The nearest response factor exceeds $9/10$. It is also enough to prove the following sparse alternative independently. Put $u_n=\log\log n$, $t_n=u_n\sin u_n$, $v=\log N\mathfrak p$, $\nu=|G|^{-1}\sum_g\chi(g^2)$, $\operatorname{sinc} x=\sin x/x$ extended at zero. For $U=2\pi j\to\infty$ use $|u_n-U|\le\pi/4$ and one fixed residue modulo $\lfloor2\pi e^U/U\rfloor$. Prove
\[
 \liminf_j\max_n\left[
 \frac2n\sum_{\mathfrak p\ {\rm unram.},\,v\le n}
 (1-v/n)v e^{-v/2}\Re(\chi({\rm Fr}_{\mathfrak p})e^{-it_nv})
 +\frac{\nu}{2}\operatorname{sinc}^2(nt_n/2)\right]<4/\pi^2.
\]

**Kill.** Distinguish the strict mixed-difference hierarchy on cyclic groups. Monotonicity plus the pair law control only the first two orders. On $k\ge3$ primes the profile $\binom{s}{k-1}-\binom{s}{k}$ in the number $s$ of those primes dividing the index passes through order $k-1$ and fails at $k$. An honest cycle character never by itself supplies a module of orders. The virtual difference $\theta=\chi_3-\chi_{3'}$ has degree and indicator zero, values $\pm\sqrt5$ on the two classes of order five, equal gamma and conductor data on the two sides and actual poles in its quotient. The linear bracket cannot supply the missing irreducibility input. Identify a nonlinear or representation-specific step which fails for $\theta$. It is invisible to rational characters and fails proper-restriction positivity. Test also $\zeta/L(\chi_5)$ for the quadratic character of conductor five, with nonnegative coefficients and a pole at $6<t<7$. The cycle module realizes the compositum coefficient identity only. Inert quintic primes have coefficient $-1$. Variable support or rank requires fresh estimates. If the argument accepts $(5,3,3,-3,1)$ from induced linear inequalities or takes $R\ge0$ to imply $z\ge0$ on $(1,1,0,-1,1)$, reject it. Also test positive order four, negative order one and reversed square correction. A finite zero list, averages missing one full sweep, unsigned fourth energy or subgroup orders invariant under $x\leftrightarrow y$ do not establish the directed sign.

### W21-D20 · Cubic two-torsion at the printed constant, merged with PAIR

**Oracle granted.** For the grid argument only, the prescribed effective Vojta cut EV0 [trusted_external_import, openai/math@0a7d702b]. It returns a computable cut with no given degree bound. An alternative prime-count argument may assume Dedekind ERH separately.

**Primary problem T11.** With $D_R=|\operatorname{disc}R|$, $t_\ell(R)=|\mathrm{Cl}(R)[\ell]|$ and $C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6)$, prove
\[
 t_2(R)\le C(8,3)D_R^{1/4}
\]
for **every cubic field**. Audit and extend the following proposed $1/6$ argument. PAIR's other exponent $1/4$ concerns quadratic three-torsion.

1. Balance $J^2=(\alpha)$ to have all $|\sigma\alpha|\le4D_R^{1/3}$, then project the integer lattice orthogonally off $1$ to obtain $\le10^4 D_R^{1/6}$ possibilities. Remove the scalar case. In each remaining fibre put $\alpha=\beta+t$, $b_i=\sigma_i\beta$, $c=b_1-b_2$, $u^2=(b_1-b_3)/c$. Check the points $X=(t+b_1)/c$, $Y^2=X(X-1)(X-u^2)$ over one field of degree $\le24$ and support dividing $M=2|\prod_{i<j}(b_i-b_j)^2|\le2\cdot8^6D_R^2$, including the index square.
2. The D11 primitive-height inequality already gives $h(X)\ge(\log D_R-6\log6)/30$ except possibly at $3t=-\mathrm{Tr}\beta$, using discriminant $\ge D_R^2$ in the sextic closure. Check the resolved 512-fold product with full bad fibres and all origins as boundary. Its proposed log class is $(512+2)F_\infty+\sum O_i$. Audit the generating lists for twice and thrice the line and the inequality off a proper cut
\[
 (3/8)\sum h(X_i)-512\log3\le 2\log M+\log(24!).
\]
The leading slope is $6.4>4$. The proof must charge the common discriminant and support once. A diagonal can be entirely exceptional.
3. Restrict to the entire Cartesian grid. Specialize successively away from the cut and reapply the inequality on the finitely many omitted smooth fibres with the height shift for $u$. If $b_2$ bounds all relevant slice degrees, the proposed bound is $e^{1000}(1+b_2)D_R^{1/6}$. Prove $e^{1000}(1+b_2)\le C(8,3)$ or bridge the explicit small range another way. Proving free effectivity is a separate partial result.

**Consequence.** For an $S_4$ quartic $K$ with cubic resolvent $R$, use the S2 comparison
\[
 t_2(K)\le2^{12}16^{\omega(f)}t_2(R),\qquad f=\prod_{p>3,\ p^2\mid D_K/D_R}p,\qquad f^2\mid D_K/D_R.
\]
Since $16^{\omega(f)}\le16^{256}\sqrt f$, the single cubic target pays the entire quartic budget via $2^{1036}C(8,3)\le C(10,3)$, including $D_R>D_K^{7/8}$.

**Kill.** The direct split-prime method only gives $\beta_{\rm EV}(d,\ell)=1/2-1/(2\ell(d-1))$ at its injection scale, giving $3/8$ for cubic two-torsion. Its collision version needs $M_0$ primes and a proved bound for cross-patch ratios at height $\le e^d Y^\ell$ with $Y$ beyond that scale. A feedback limit around $0.2785$ or $1/4+o(1)$ misses the endpoint. The discriminant $-143$ tests cutoff constant one.

**Separate extension after the cubic test.** For $A_5$ quintics seek $\#\{K:D_K\le X\}\le C(5,2)X^{5/6}$, counting embedded fields. Compare the $79/80$ benchmark using a joint two-prime discrepancy estimate, including suborders. For the support version price wild powers and the entire fibre $\operatorname{rad}D_K\mid m$ before claiming $C(d,g)m^{1/(g+1)}$. The transpositions of $S_4$ preclude an index-two shortcut.

### W21-D21 · Complete prime progressions beyond the current rank range

**No oracle.** Use the exponent $1.10$ as the starting benchmark only.

Let $[F:\mathbb Q]\le d$, $t=n+1$, $A,B,C\subset F$ finite nonempty, $0\notin A,C$, $a=|A|, b=|B|, c=|C|$ with all three sizes at most $N\ge T_9(10^9 t^2+d)$. Put $L=\log_2 N$. Prove
\[
 |A+B|>ab N^{-1/t}\quad\text{or}\quad |AC|>ac N^{-1/t}
\]
when $A$ is contained in an invertible affine image of the squarefree product cube of the distinct primes $P+i\Delta$, $0\le i<r$, $\Delta>0$, $r\le L^{6/5}$. No lower bound on $P$ or $\Delta$ is permitted. First isolate the loss beyond $L^{1.10}$. Pass to one weight and evaluate $\prod_{i\in I}(X+i)$ at $P/\Delta$. A long initial block of coefficients of every short balanced relation should vanish. Improve the rank of the derivative system modulo many primes, controlling residue-class coincidences simultaneously on the selected layer, or construct a family proving the needed rank lemma false. Price the loss for taking the layer and arbitrary sparse subsets.

For $h\ge2$ seek also $a^{h-1/t}\le T_9(10^9h^4t^2+d+1)\max(|hA|,|A^{(h)}|)$ with $A^{(h)}$ the $h$-fold product, now allowing zero, and rank measured using $\log_2\max(2,a)$. Explain how the next step would remove the progression hypothesis.

**Budget from D12.** For a full cube of size $U=2^r$ one has
\[
 E_+=2U^2-U+U\sum_{S\subseteq P}2^{-|S|}R_S,
\]
where $P$ here denotes the primes and $R_S$ counts ordered primitive nondegenerate squarefree additive quadruples of exact joint support $S$. The normalized height is already at most the radical without a relation. Price common lifts. For a selected subset of size $M$ with $E_k\le L_k M^k$, Hölder gives $|A+B|\ge L_k^{-1/k}M b^{1-1/k}$. Ensure $L_k<(M/a)^k N^{k/t}/b$ for strictness, or explain the endpoint saving. For balanced full sizes this asks for $k>t$. For a union of widely separated progression fibres, sumsets between pieces may be disjoint even when a moment inside one piece is large. Bound overlap directly if pruning is too expensive.

**Kill.** For $p_i=P+i\Delta$ test the exact identity $p_0p_5+p_4p_{11}=p_1p_2+p_3p_{14}$, for example on the sixteen primes starting at $2236133941$ with step $223092870$. At $h=U\ge16$, both sum and product counts are bounded by $\binom{2U-1}{U}\le4^U$. This defeats the coefficient-one claim at $t=1$ and leaves the displayed multiplier untouched. It is a multiplier for every $h\ge2$, with no lower cutoff on $a$. If one prime is assumed to separate all other products, test $2\equiv5\bmod3$. Count repeated and missing offsets in a claimed progression. If the proof requires almost every cube, independent random generators, an unproved height cutoff or a non-strict conclusion in the first display, it misses the target. Any argument transferring unchanged to unbounded finite constant fields must fail. For example in $\mathbb F_q(t)$ take $A=C=\mathbb F_q^\times$, $B=\mathbb F_q$, $N=q$ and $n=1$.

### W21-D22 · Try to break the order-eleven sign claim before extending it

**Oracle granted.** For the proposed sign proof only, use the V/W obstruction, thresholds, elimination, Taylor pairing and energy statements [trusted_external_import, openai/math@0a7d702b]. No bilinear separation, connected rank-four normal or general zero bound is granted.

**First audit, Row 32 conjunct 7.** For a separable characteristic polynomial of order $k$ with nonzero constant coefficient and data bounded by $H$, set $J=T_7(k!+H+490)$. Prove that eventual nonnegativity implies nonnegativity for every $m\ge J$ and that nonnegativity through $J$ inclusive implies nonnegativity everywhere. First attack the proposed conclusion for all $k\le11$. On each residue with nine active dominant classes and a tail, test stability under Galois conjugation after cancellation, unimodularity of the phases at all embeddings and the classification of the minimum in ranks one through four. In rank two check the Newton polygon argument forcing a repeated nonbinomial factor onto a full Laurent $3\times3$ grid and then into a bilinear square. Include the one-variable factors, singular points, torsion twists, exact hits and negative-return times. For a concrete test set $a=39+52i,\ b=25+60i,\ R_0=4225$, $x=(a/65)^n,\ y=(b/65)^n,\ u=xy,\ v=x/y$. Study
\[
 (2\Re(a^n)+4\Re(b^n))^2-q^n
 =R_0^n|1+2u+2v+uv|^2-q^n,\quad 1<q<R_0,\ q\in\mathbb Z.
\]
Bound all approaches below $(q/R_0)^{n/2}$ to the zero graph $v=-(1+2u)/(2+u)$, then vary coefficients and phases with the input. Treat an actually negative leading minimum by a separate return-time bound.

**Rank-four test T2 for D13.** In $\mathbb Q(i)$ take the coordinate forms and $X_1+X_2+2X_3+2X_4$ on $(a^n,\bar a^n,b^n,\bar b^n)$, with the complex place and primes above $5,13$. Produce $n_0(q)$ giving $|2\Re(a^n)+4\Re(b^n)|\ge q^{n/2}$ thereafter. For $q=1$ the sum is even, equals 6 at zero and reduces to $3^n\bmod5$ at $i=2$ for $n\ge1$. The real test begins at two. The four coordinates form a rank-four linear problem with multiplicative phase rank two.

**Proposed separation to attack.** Set $B_*=k!+H+490$. For independent phases $X,Y$ modulo torsion, unimodular at every embedding, take $[K:\mathbb Q]\le B_*^2$, $\max h\le2B_*^{10}$, $\log|\mathrm{disc} K|\le B_*^{20}$ and an invertible integral bilinear polynomial of log house $\le B_*^{20}$. At one specified embedding the claim is $|F(X^n,Y^n)|>e^{-\epsilon n}$ for $n\ge T_6(B_*)$, $2^{-B_*^6}\le\epsilon\le1$. For the example take $X=ab/4225$, $Y=a/b$ with exponent determinant $-2$, and $F=1+2X+2Y+XY$ of determinant $-3$. Audit the single-embedding saving and two successive small equations. At a prime with valuation pair $(A,B)\ne0$, $g=\gcd(A,B)$, $Ar+Bs=g$, use $Z=X^rY^s$, $W=X^{-B/g}Y^{A/g}$. The constant $Z$-face must be nonzero at $W^n$ yet divisible by the prime to order $ng$. Price the second marked lift on that single prime, all denominators and the change of height scale. If separation survives, identify the first obstruction at order twelve.

**Separate ungranted problem, conjunct 6.** For an integral recurrence $u_{m+N}=\sum_{i=0}^{N-1}c_i u_{m+i}$ with $|c_i|,|u_i|\le M$ on its input, including repeated and zero roots, put
\[
 f=N!,\quad p=((2f)^{f+1})!,\quad
 R=N^2(M+1)^p(2p)^N f(N^N(M+1)^N)^N,
\]
\[
 T=(N+1)(f+1)2^{2^{T_4(2N+f+440)}}
 [1+p(M+1)+NR+(N+1)(f+1)2f^3(M+2)]+R+1,\qquad
 B=(N+1)p(T+1)+N+p .
\]
Prove equivalent vanishing at $m,m'>B$ with $m\equiv m'\pmod p$, taking the order-zero sequence identically zero. Start with the first polynomial-weighted exponential sum on a residue class where the constant-coefficient argument fails. Give an actual bound on all exceptional zeros.

**Kill.** The nine-root sequence $2(\Re(a^n)-\Re(b^n))^2$ has a zero curve and is always nonnegative. Subtracting one adds the root $+1$ with coefficient $-1$. A shifted isolated dip may be paid for by $H$. A zero-curve argument only on the full independent phase torus, a tail-free picture, or qualitative finiteness cannot settle the shrinking case. Do not insert a simple-root assumption into conjunct 6 or reverse the strict and inclusive endpoints. A fixed-period argument without an input-height guard fails. A proof using a small normal must show what it does after the first proper subspace, including all transient exceptions.

### W21-D23 · Bridge A in two parts

**Seat 1 · No oracle for (4)–(8).** Audit the geometric inequality on one compatible flattened model. Work in characteristic zero with a stable genus-$g$ family, $L=2g-2$, smooth coarse base and a simple normal crossings divisor $\sum D_i$ containing branch and boundary support. Write $r_i$ for effective transverse inertia, $m_{ij}$ for node thicknesses on the stack chart, $s_i=\sum_j1/m_{ij}$, and $d_i=\alpha(D_i)$ for a movable class $\alpha$. Over a smooth branch take $s_i=0$. For rational $0<a_i\le1$ use an adapted cover of index $e$ and base cotangent $B$ generated in the normal direction by $w^q d\log w$, $q=ea_i/r_i$. Let $b$ be its positive Harder–Narasimhan degree sum. Evaluate products by pushing to the base, normalizing by cover degree and pairing with $\alpha$.

At $xy=w^M$, $M=em_{ij}/r_i$, use $x=u^M,y=v^M,w=uv$ on the smooth quotient chart. Check the lattice $V$ with generators $u^q d\log u,v^q d\log v$ and the transverse base forms, relative quotient $(u^q,v^q)\omega$ and defect $q^2/(eM)=a_i^2/(r_i m_{ij})$. Put $J=c_1(\omega)$, $k=\alpha(\pi_*J^2)$ on the original family, and $W=V\oplus\mathcal O$ with the tautological nilpotent Higgs field. On the generic fibre use the relative Higgs filtration, graded terms $W_j$, ranks $R_j$, degrees $d'_j$, $t_j=d'_j/(LR_j)$ and $C_j=c_1(W_j)$. The proposed chain is
\[
 \begin{aligned}
 k&\le Lb+3P,\qquad P=\sum_i s_i a_i^2d_i/r_i, &&(4)\\
 J^2&=k,\qquad 2\operatorname{ch}_2(W)=k-2P, &&(5)\\
 2\operatorname{ch}_2(W_j)&\le C_j^2/R_j, &&(6)\\
 C_j^2/R_j&\le2t_j(C_jJ)-R_jt_j^2 k, &&(7)\\
 (\sum_{j\le h} C_j)J&\le k+Lb\qquad\text{for every prefix }h. &&(8)
 \end{aligned}
\]
Check extension of the absolute Higgs field, saturation, equality of the total Chern character after flattening and extension of the flag, generic semistability on the test surfaces, and all divisors above divisors of the original base. Justify the move from surface inequalities to the movable pairing and the exterior-power bound on multisections in (8). Does the argument for $R_1=2$ really give a line $M_1\to\Omega^1$ with $M_1^2\le0$? Test separately
\[
 k-2P\le\min(0,4tu-4t^2 k)+2s(k+Lb-u)-k\sum_{j\ge2} R_jt_j^2
\]
at its maximum $u=tk$, where $t=t_1$, $s=t_2$ or zero and $u=M_1J$. Do not infer the rank-two case just by Abel summation. Check the limit $a_i\downarrow0$.

**Equality test T3.** On a smooth compact fibred ball quotient with a nodal fibration over a curve of genus $b_0\ge2$, all thicknesses one and $a_i=r_i=1$, put $\Delta$ equal to the number of nodes. Then $K^2=k+2L(2b_0-2)$ and $c_2=L(2b_0-2)+\Delta$. The equality $K^2=3c_2$ forces $k=L(2b_0-2)+3\Delta$. Recover equality in (4) and follow each possible strict loss back through the proof. Give a verdict even if only a conditional equality test is available.

**Seat 2 · Oracle granted.** Assume the ample truncated comparison below. For the weighted curve argument grant (4) only after Seat 1 verifies it, or state an explicit conditional verdict. No numerical intercept, identification of metrics or field descent is granted.

Let $X$ be smooth projective over a number field with reduced normal crossings boundary $D$ and $H$ big semiample with augmented base locus $\mathbf B_+(H)\subset D$. For every positive-dimensional subvariety meeting the open part consider a log resolution $(V,D_V)$ and the supremum of $s$ with $K_V+D_V-sH|_V$ pseudoeffective. Ignore subvarieties inside the specified exceptional union of the boundary and non-log-general-type subvarieties. Suppose the infimum of the remaining thresholds is $b>0$. Assume for ample lines the inequality $c h_H(P)\le\delta_{k(P)}+N_D^{(1)}(P)+C$ for $0<c<b$, bounded degree and points outside that union, using continuous positive metrics and truncated counting once per prime. For $H$ as above try an ample $A$, an integer $k$ with $kH-A$ generated off $D$, then $mH+A$ and slope $<b/(m+k)$. Quantify every constant and the field of definition. On a neat toroidal level the sharp all-dimensional lower threshold $2/g$ is already supplied by D03. Use $K_V+D_V-(2/g)\lambda\succeq0$, with the reduced inverse boundary. The product $E^3\times F$ excludes a proposed $3/4$ on this surface at $g=4$. A separate surface calculation gives $2/(g-1)$ for dimensions at least two. The target for dimension $g$, degree $d$, good reduction outside $S$ is
\[
 h_{\rm st}\le (g/2+1/(n+1))\bigl(\delta_F+d^{-1}\sum_{v\in S}\log Nv\bigr)+a_{28}(g+n+d+5).
\]
Separate the stable and Néron versions. A qualitative transfer is only the first test.

For curves of genus $g\ge2$ set $\kappa$ equal to the arithmetic determinant degree of bicanonical differentials minus that of canonical differentials on a stable model, divided by the relative extension degree, with the $L^1$ norm on quadratic differentials and the usual area norm on one-forms. Let $\delta$ be the similarly divided node sum weighted by thickness and log norm. Set $D_F=\log|\operatorname{disc}F|$, $\nu_v$ the infimum of the node count over **ground** nodal models ($+\infty$ if none), $s=\sum_i1/m_i$ for node thicknesses and
\[
 \rho_g(s)=\begin{cases}3s&3s\le g-1,\\ 2g-2-(g-1)^2/(3s)&3s>g-1,\end{cases}
 \qquad \tau_v=\inf(\{2g-2\}\cup\{\rho_g(s)\text{ on such models}\}).
\]
Produce a computable $C(g,d,n)$ for $[F:\mathbb Q]\le d$, $\epsilon\ge1/(n+1)$ satisfying
\[
 \kappa\le(2g-2+\epsilon)D_F+\sum_{\nu_v\ne0}(\tau_v+\epsilon)\log Nv+C,\quad
 \delta\le(4g+2+\epsilon)D_F+
 \sum_{\nu_v\ne0}((2g+1)\tau_v/(g-1)+\epsilon)\log Nv+C .
\]
First obtain explicit collar estimates in a plumbing basis including simultaneous necks. Absorb the resulting $\log\log(1/|t|)$ loss with an explicit small multiple of a controlled height. On every exceptional stratum recover the thickness weight by a finite subdivision with truncation error budget, or give a realizable obstruction. Account for vertical primes, stabilizers and ramified descent.

**Kill.** Test all five obstructions. A flat exceptional slope $12/13$ already exceeds the single-node weight $3/4$ at thickness four. The collar metric has unbounded ratio to a continuous one. Genus three coarse branching changes the log class to $4\lambda_1+2\delta_1$. The Hodge line contracts positive-dimensional toroidal boundary fibres. An existential constant has no numerical price. Also test genus-two contact vectors $(1,5),(5,1)$ on a crossing and a four-square curve with bicanonical slope $9/4$. Reject summing separate node weights and charging zero after a potentially good extension.

**Ground check from D02.** For $p\ge37$ prime, the genus-two family $y^2=(x^2-p)((x-p)^2-4p)((x-4p)^2-16p)$ has normalized level-three cost $\frac12\log p$ and no ground nodal model. Thus $\nu_p=\infty,\ \tau_p=2$, which pays this loss. The geometric cover in Seat 1 does not require a level lift of the arithmetic point. A forced arithmetic level-three lift at a single nonseparating ground node of thickness five can cost $4/3>3/5$ in the $\kappa$ estimate. Keep wild different exponents, simultaneous contacts and effective vertical terms in the descent. For two simple nodes in genus two the aggregate weight is $11/6$.

### W21-D24 · Bridge B for real kernel characters and Weil restriction

**Oracle granted.** Use the all-CM benchmark below as a separate premise. No uniform isogeny bound, residual image bound or control in growing dimension is granted.

Write $M=\mathbb Q^{\rm tr}(i)$ with $\mathbb Q^{\rm tr}$ the totally real algebraic numbers. For every $K$ of degree $D\le d$ and $A/K$ of dimension $h\le g$, the two targets are
\[
 \#A(KM)_{\rm tors},\ \#A(K)_{\rm tors}\ \le(A_g d)^{A_g},
 \qquad A_g=a_6(g+9).
\]
For the second a strengthened rank-zero count $(2D)^{2684354560h^{10}}$ suffices in positive dimension. Independently, a benchmark for all geometric factors CM is $(2d)^{2^{24}g^7\,68g((2g)!)^3}$. Treat that result as a separate input and reduce to geometrically simple non-CM varieties with explicit descent cost.

**Real-place problem T8.** Let $E/K$ be non-CM, $T=E[n]\!(KM)$, $I_K(E)$ the supremal degree of cyclic $K$-isogenies between members of its $K$-isogeny class. The abelian kernel-field formulation asks for a bound on cyclic isogenies with pointwise kernel field abelian over $K$, first with a real place. Since $\operatorname{Aut}(\mathbb Z/m)$ is abelian this is automatic. State exactly what stronger hypothesis on the characters is used, e.g. triviality on $G_{KM}$, and work first on the actual pair below. Over a totally real field any odd prime-power cyclic kernel can be made totally real by a quadratic twist matching the real signs. A proof must survive this converse.

Use the improved starting comparison $|T|\le4I_K(E)$ at a real place. Odd primary parts split into the two lines of the central involution $c$. At two, write its integral matrix as $\left(\begin{smallmatrix}1&a\\0&-1\end{smallmatrix}\right)$. For $a$ even use the two images $(1\pm c)T_2$, disjoint after diagonalizing, with loss at most four. For $a$ odd use $\ker(1\mp c)$ on $T_2$, cyclic with intersection at most two and product of sizes at least $|T_2|$. Combine primary parts as $H_\pm$. On $E/(H_+\cap H_-)$ the dual of one quotient followed by the other has cyclic degree $|H_+||H_-|/|H_+\cap H_-|^2$. This gives $652$ over $\mathbb Q$ using the classical degree classification. Prove a bound $\le(A_1d)^{A_1}/4$ for the degrees arising in this construction, or a direct bound on $T$. Include the full primary depth. At odd primes irreducibility already annihilates fixed torsion at a real place, including at three. The reducible images remain.

**Fields without a real place.** Put $J=K\cap M$. For $J$ totally real, conjugation on $M$ lifts to $\gamma\in G_K$ with determinant $-1$ and central involution on $T$. At exact primary exponent $p^a$, Cayley–Hamilton forces trace zero modulo $p^a$. The proposed upper bound for $|T|$ is $16I_K(E)$, allowing all of $E[4]$ in the low exponent case. At $2^a$, $a\ge3$, scalar reduction permits diagonalizing $(\gamma-I)/2$ by its distinct roots modulo two. Price this variant with factor 16.

For CM $J$ use $J^+$ and $B=\operatorname{Res}_{K/J^+} E$. Over $M$ there are two blocks indexed by the embeddings of $J$ over $J^+$. Conjugation exchanges them. On the first block the two maps $1\pm c$ give injective stable isotropic copies of $T$, including at two. Prove an explicit bound on these particular subgroups polynomial in the original degree, or give a sharp obstruction. A bound exponential in $\dim B=[K:J^+]$ is insufficient. Test the graph field formed from $\mathbb Q(E_0[5])$ for $E_0:y^2=x^3-x+1$ and a disjoint totally real $S_{24}$ extension, using the action of $\mathrm{GL}_2(5)$ on nonzero vectors. It has degree $24!$, $[K:J^+]=240$, full mod-five image and full fixed five-torsion. Extend a successful bound to higher simple factors only with a priced replacement for cyclicity.

Keep the residual-image objectives separate. For every non-CM elliptic curve the degree-$D$ target asks for $\mathrm{SL}_2(\mathbb F_p)$ containment for $p>T_3(20)D^4$, and full image there if $p\nmid\operatorname{disc} K$. The separate rational target is full image for $p>T_2(161)$.

**Kill.** At $D=d=1$, $a_{32}(g)>A_g\log_2 A_g$. The default height count cannot be substituted numerically. A bound over each finite subfield of $KM$ growing with that subfield's degree does not pass to the union. A real conjugation may act as the identity on $E[2]$. Test $y^2=x^3-4x+1$. The CM condition on elements of $M$ is different from complex multiplication of $A$.

### Order of work and verdicts

D23 Seat 1 tests whether a geometric calculation is compatible on one model. D13 tests the first connected frame and D22 tests a concrete sequence with four terms. The next arithmetic priorities are D19 for the faithful sign, D20 for the numerical cut and D18 for the point-field loss. A counterexample should name the exact quantifier it defeats. The twelve questions change no theorem status.

### Completion record

The body digest covers all bytes through the newline before the blank line introducing this heading.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] Noncontained cyclic orbits in dimension g escape a proper degree D cut by (D+1)^g. The two ordinary A5 factors have no central pole over the rationals. The neat Siegel threshold is at least 2/g for all resolved interior images."
  open_assumptions: "The questions grant only the indicated oracles. The first geometric test is compatibility of (4) through (8) on one model. The first connected normal, faithful sign and uniform cyclic-isogeny estimate remain open."
  hunches: "A specified integral relation may survive comparison at lower cost than an entire basis."
  refuted: "[counterexample | independent_audit | class] Degree alone does not price a marked model. Uniform coefficient one fails for unbounded summand count. The potentially good genus-two place pays two on the ground."
  do_not_redo: "If a sign argument also accepts the virtual triplet difference, stop. If the only new kernel constraint is abelianity over the source, it is automatic."
  gate_c_delta: "0/6 and 0/41 added. Gate C remains 1/6 kernel and 5/41 paper. Gate D remains 0/6 and 0/41."
  research_leverage: "MEDIUM — The questions isolate quantitative tests beyond the verified reductions."
  audit_needed: "Check the relative block reduction, the new support tests, the cubic slice degree, the bilinear relation and the intersection-field comparisons under their stated premises."
  next_attack: "D23 Seat 1 on the compatibility of the filtered bundles after flattening, calibrated by equality for fibred ball quotients."
  deliverables_sha256:
    mathematical_body: "5cb98823b09e14ffad630015b3ffa5f0da3f29ec7a090b79246fc20550785ca7"
```
