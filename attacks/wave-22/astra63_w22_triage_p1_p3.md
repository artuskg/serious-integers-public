# Wave 22 · First-pass hostile replay of W22-P1 through W22-P3

**Scope.** Paper review of the claims actually submitted. Web 6 Pro and Astra count as one lineage. Every surviving deduction is `unchecked`. No independent audit is credited.
**Limit.** The general box price, W2-MIN, and arithmetic saturation all remain open. No kernel run, no external declaration admitted, Gate C and D each +0 anchors and +0 files.

| Run and content SHA-256 prefix | Verdict | Exact scope to refer |
|---|---|---|
| W22-P1 `e2a72db6331ec787` and supplement `1347b7b914f5093e` | **SURVIVES-FOR-CROSS-FAMILY-AUDIT** | Both natural $S_d$ families and the restricted lower bound for $d>1$. Reject the proposed universal primitive-trace hypothesis. Even bounded relative degree fails on a different family. |
| W22-P2 `ffb795ecdd7ca320` | **SURVIVES-FOR-CROSS-FAMILY-AUDIT** | The formal separation, the three-point test and the virtual pole under the stated analytic inputs. No actual pole of a genuine doublet follows. |
| W22-P3 `645ec2f90ab07689` | **SURVIVES-FOR-CROSS-FAMILY-AUDIT** | Only the conditional implication for scalar $+I$, determinant one, $e=j=0$, $M=N$, $w=1$. No construction of the initial fit. The literal odd reflected-shape match fails. |

Line ranges below refer to the pinned material for each run. Archive rows 39, 04 and 10 matched `5d791fa4` byte for byte. The live errata at lines 265, 275–281 and 340 control character choice, field pricing, parity and prior results. Lines 248, 250, 306, 310 and 351 distinguish the prior fit obstructions and other scalar tests. In particular the five-inequality cone, central-odd list and benchmark conductor-one controls overlap earlier work. Their repetition earns no extra family or novelty credit.

## 1. LOAD-BEARING PROVED

PROVED-FULL means a paper deduction within the displayed hypotheses, `exec: false`. EXACT-COMPUTED means finite evidence, `exec: true`. The benchmark arithmetic and exact root-sum cards depend on small finite calculations. The displayed polynomials, matrices and finite sums specify the replays. The asymptotic proofs are independent of the examples.

### W22-P1 · Price, group and span

**T0–T1 [theorem | unchecked | universal]** (response 504–617, supplement 96–166). Write $d=[J:\mathbb Q]$, $D=[K:\mathbb Q]$, $N=\prod n_i$, $C_{\mathrm{box}}=\log^5(2N)+\sum n_i h(\alpha_i)$, $\delta_J=d^{-1}\log|\Delta_J|$. Fix $r\ge1$. Spanning forces $N\ge D\ge d$ and determines $K$ from the tuple. Under any nonnegative cost ceiling $T$ we have $N\le e^{T^{1/5}}/2$. The primitive integer polynomial of a degree-$u$ generator has coefficients bounded by $2^u\exp(uT)$ by the height formula. This makes the sublevel finite. A power basis supplies a finite ceiling. Hence the infimum is attained. Height zero for a nonzero generator forces repetition among its powers by the same finiteness argument. All such generators together generate one cyclotomic field. Zero height sum requires only containment in such a field. Equality $\mathcal B_r(J)=\log^5(2d)$ forces $N=D=d$, hence $J$ itself cyclotomic, and conversely.

For any integral primitive $\theta$, put $g(z)=\log\max_{w+w^{-1}=z}|w|$ and $\mathscr E=\sum_\sigma g(\sigma\theta)$. For either reciprocal root $\beta$, $K=\mathbb Q(\beta)\supseteq J$, $D=d$ or $2d$. Its minimal polynomial divides the monic integral product $\prod_\sigma(Z^2-\sigma(\theta)Z+1)$. The log sum outside the unit circle gives $D h(\beta)\le\mathscr E$, including the repeated-root endpoints $\theta=\pm2$. Thus $\mathcal B_1(J)\le\log^5(4d)+\mathscr E$. The implication I1 is valid. Its universal hypothesis fails below.

**T2 and T4 [theorem | unchecked | class]** (response 105–437, supplement 167–371 and 416–475). Take $P_0=1,P_1=T,P_n=TP_{n-1}-P_{n-2}$ and $f=P_d-aP_{d-1}$. The two allowed ranges are
\[
 d=2^k-1,\quad k\ge3,\quad a=2(2d+1)m,\quad m\ge1\text{ odd},
 \qquad\text{or}\qquad
 d=4^j-1,\quad j\ge2,\quad a=2.
\]
Repeated odd-index doubling $P_{2n+1}=TP_n^2-2P_nP_{n-1}$ gives $f\equiv T^d\bmod2$ and $v_2(f(0))=1$. This proves irreducibility even over every finite unramified extension at two. The path matrix with first diagonal entry increased from zero to $a$ has polynomial $f$. Rank-one interlacing from $2\cos(h\pi/(d+1))$ and $f(2)=d+1-ad<0$ give one root $\theta>2$ and $d-1$ in $(-2,2)$. The first coordinate and eigenvalue determine any eigenvector, so all roots are simple.

The following single multiplicity argument also checks both endpoints. Consecutive $P_n$ have no common root by descent. Differentiation gives
\[
 (T^2-4)f'=d(T-2a)f+L P_{d-1},\qquad L=a(2d+1)T-2da^2-2d-2 .
\]
At **any** multiple root $x$ modulo an odd prime, $L(x)=0$. If $L'\ne0$, a second differentiation of the original polynomial via this identity gives $(x^2-4)f''(x)=L'P_{d-1}(x)\ne0$. This excludes $x=\pm2$ and forces a unique double root if there is one. In T2, $L'=0$ entails $p\mid a$ and $L=-2(d+1)\ne0$. In T4 it entails $p\mid2d+1$, so $L=3\ne0$ since $3\mid d$. There is no hidden division by six at three.

Odd inertia preserves reductions and therefore moves at most two roots. This needs no maximal order assumption. At two inertia is transitive by the unramified irreducibility argument. Wild inertia has equal orbit sizes dividing odd $d$ and powers of two, so acts trivially. Killing **all conjugates** of odd inertia leaves a totally real normal field tame only at two. Its root discriminant is $2^{1-1/e}<2$. In degree $n\ge2$ the real lattice bound gives $(n^n/n!)^{2/n}\ge2$ (use $n!\le((n+1)/2)^n$ for $n\ge3$). Thus the quotient is trivial. Transitivity makes the graph of the generating transpositions connected, giving $S_d$ even for composite $d$.

For $J=\mathbb Q(\theta)$, another real embedding makes $\theta^2-4$ negative. Thus $[K:J]=2$. The reciprocal polynomial
\[
 Z^df(Z+Z^{-1})=(Z^{2d+2}-aZ^{2d+1}+aZ-1)/(Z^2-1)
\]
takes values $d+1-ad$ and $1$ at $1$ and $a$. Only the larger root $\beta\in(1,a)$ is outside the unit circle. Counting both complex embeddings gives $2d h(\beta)=\log\beta$. All $2d$ powers starting at exponent zero are required for this one-slot basis. The squared determinant of the embedding matrix is bounded by $(2d)^{2d}\beta^{2(2d-1)}$. Divisibility by the field discriminant and the tower formula give
\[
 \log^5(2d)\le\mathcal B_r(J)\le\log^5(4d)+\log\beta,\qquad
 \delta_J\le\log(2d)+(2-1/d)\log\beta.
\]
For T4 this yields $\log\beta<\log2$ and $\delta_J<\log(8d)$. For T2 **restrict the uniform estimate to $m\le d$**. With $\lambda=\log(2d)>2$, both then have $\log\beta<3\lambda$, $C_{\mathrm{box}}\le[(4/3)^5+3/16]\lambda^5<5\lambda^5$, $\delta_J\le7\lambda$, and $(1+\log d)(1+\delta_J)\le45\lambda^2/4<2\lambda^5$. Hence $W\le7\lambda^5$ and $\mathcal B_r=\lambda^5+O(\lambda^4)$ uniformly after padding.

**T3 [theorem | unchecked | class]** (response 438–503, supplement 372–415). Keep $d>1$ as in the supplement. For $b\ne0,\pm1$ totally real, $|x(x^2-1)|/\max(1,|x|)^4\le2/(3\sqrt3)$ on the real line by inversion and a cubic maximum. At finite places the ratio is at most one. The product formula yields $h(b)\ge c_0=\tfrac14\log(3\sqrt3/2)$ even with denominators. Removing rational and side-one slots preserves the span. In a totally real $K$ a remaining side has size at least $d^{1/r}$, giving $C_{\mathrm{box}}\ge\log^5(2d)+c_0d^{1/r}$. For each fixed $r$ the gap persists after normalization by $1+\delta_J$. The quadratic $K$ has signature $(2,d-1)$.

**Controls [theorem | unchecked | finite_test].** At $\zeta_5$, the side-four basis over $\mathbb Q$ encodes the trace field of discriminant five and gives $W=(1+\log2)(1+\tfrac12\log5)+\log^5 8$. Its trace already costs only $\log^5 4+\log((1+\sqrt5)/2)$ in the box. Side three and duplicate sides $(2,2)$ both have rank three. At $d=N=1$, $\alpha=1$, $W=1+\log^5 2$. For $X^p-4X-2$, $p\ge5$ prime, the constant term and reduction at two give degree $p$, and $ph\le p\log6/(p-1)$. Exactly three real roots give a single transposition only at $p=5$.

Exact reduction by the recurrence and the polynomial remainder algorithm gave $\gcd(f,f')=T+64\bmod103$ at $(d,a)=(15,2)$ and $T+9\bmod13$ at $(7,30)$. At $(15,2)$ the endpoint values are $-14,-46$ and $L=3\bmod31$. Outside T4, $(7,2)$ gives $f=(T-2)(T^2+T-1)^3\bmod3$. The odd-exponent proof really does lose this prime.

### W22-P1 · A further obstruction from complete splitting at two

**Local bound [theorem | unchecked | class].** This is a replay deduction. Suppose $2$ splits completely in $J$ and $[K:J]\le b$ with $b\ge1$ integral. Every local degree over two is at most $b$. Choose a residue degree $f$ whose places carry total normalized weight at least $1/b$. Set
\[
 t=\lceil\log_2 b\rceil+b,\quad n=2^t(2^f-1),\quad s=b(b+1),\quad H=n+2s.
\]
For every $\alpha\in K^\times$ either $\alpha^n=1$ or $h(\alpha)\ge\log2/(bH)$. Indeed use $F(X)=X^s(X^n-1)$. At a selected place normalize $v(2)=1$. For a unit, $v(\alpha^{2^f-1}-1)\ge1/b$. Squaring increases the lower bound $u$ to $\min(2u,u+1)$, hence after $t$ squarings it is at least $b+1$. For a nonunit, $|v(\alpha)|\ge1/b$, and the two margins of $s$ in the degree budget handle either sign. Thus
\[
 |F(\alpha)|_v\le2^{-(b+1)}\max(1,|\alpha|_v)^H .
\]
At other finite places use factor one, at infinity factor two. For $F(\alpha)\ne0$ the product formula gives $0\le Hh(\alpha)+[1-(b+1)/b]\log2$.

The **same $n$** works for all slots. Products from the $\alpha_i^n=1$ slots take at most $n$ values. If $T=\sum n_i h(\alpha_i)$, the remaining sides are at most $bHT/\log2$, whence
\[
 d\le D\le n\max(1,bHT/\log2)^r,\qquad n\le2b4^b,\quad H\le6b4^b.
\]
For fixed $r$ and polylogarithmic $T$, this forces $b\ge(1/(2r+2)-o(1))\log_2 d$ by taking logs (if $b>\log_2d$ it is immediate). The obstruction leaves unbounded relative degree available. For $b=2$ we have $n\le24,H\le36$. When $d>24$ a reciprocal generator cannot satisfy $\beta^n=1$ because $[\mathbb Q(\beta):\mathbb Q]\ge d>n$. Thus every integral primitive trace has $\mathscr E\ge D h(\beta)\ge d\log2/72$.

**Real witness [theorem | unchecked | class].** For $k\ge1$ choose distinct odd primes $p_0,\ldots,p_k$ in one residue class modulo eight, all at most $X=4^{4k+2}$. Indeed every integer through $X$ is a square times a squarefree divisor of the product of primes through $X$, giving $X\le\sqrt X\,2^{\pi(X)}$. Discard the prime two and use the four odd residue classes. Put $b_i=p_0p_i$, $1\le i\le k$, $J=\mathbb Q(\sqrt{b_i}:1\le i\le k)$. Independent squareclasses give $d=2^k$. Each $b_i\equiv1\bmod8$ is a square over $\mathbb Q_2$ by lifting odd roots, so two splits completely. The squarefree monomial basis of the generated **order** has diagonal trace matrix with entries $d\prod_{i\in S}b_i$. Thus $\delta_J\le\log d+\frac12\sum_i\log b_i=O(k^2)$.

Yet $J\subseteq\mathbb Q(\zeta_{\prod p_i})$. For the quadratic character $\chi_p$, $G_p=\sum_{a\bmod p}\chi_p(a)\zeta_p^a$ has $\bar G_p=\chi_p(-1)G_p$ and $|G_p|^2=p$ by character orthogonality. Thus $(G_{p_0}G_{p_i})^2=p_0p_i$ by the matching signs. A cyclotomic power basis gives $\mathcal B_1=O(k^{10})$ since $\log\prod p_i=O(k^2)$. At $k=5$, $(17,41,73,89,97,113)$ gives degree 32. The radicands $(697,1241,1513,1649,1921)$ have roots $(363,795,813,537,961)$ modulo $4096$. This separates the failed bounded-degree strategy from the original arbitrary-overfield problem.

### W22-P2 · Arithmetic, cone and genuine scope of the pole

**Benchmark [theorem | unchecked | instance]** (46–385). For $g=X^5-X^4-11X^3+X^2+12X-4$, write $\theta$ for a root and $4b=2+3\theta+3\theta^2+\theta^3+\theta^4$. EXACT-COMPUTED by multiplication modulo $g$ and traces of multiplication matrices. The power basis trace determinant is $49\,674\,304$. Replacing $\theta^4$ by $b$ gives
\[
 \begin{pmatrix}5&1&23&31&87\\1&23&31&235&240\\23&31&235&561&1062\\31&235&561&2843&3448\\87&240&1062&3448&5363\end{pmatrix},
 \qquad\det=3\,104\,644=1762^2 .
\]
Closure follows from $\theta b=2b+3\theta^3-\theta^2-4\theta$ and $b^2=75b+24\theta^3-74\theta^2-99\theta-21$. The polynomial of $b$ in descending coefficients is $(1,-87,1103,-3394,3742,-1366)$. Modulo two it is $T^3(T^2+T+1)$, with constant valuation one. At 881, $g=(X-192)^3(X^2-306X+347)$ modulo 881, $g(192)/881\equiv257$ and $624^{440}\equiv-1$. In each case coprime lifting gives an unramified quadratic and a uniformizer cubic after translation. Distinct valuations modulo three of the cubic basis terms force integral coefficients for integral elements. This proves local maximality at every possible index prime and hence index four, with tame inertia $C_3$ at both places. Inertia orbits on the degree $6,10,12$ sets give discriminant exponents $4,6,8$.

The values at $-3,-2,-1,1/2,1,4$ are $-58,16,-6,27/32,-2,124$. No root modulo five and just $12,13$ modulo 17 give orders five and three in $A_5$. Order 15 would force a normal subgroup of order five with normalizer of size ten, and order 30 an impossible index-two quotient. Thus the group is $A_5$.

* **Satisfying.** The roots modulo 1109 are $230,368,752,962,1016$ and modulo 2437 are $439,617,809,1255,1755$. With the supplied signs the triples $(\varepsilon,H_6,H_{10})$ are $(1,6,10)$ and $(-1,-6,-10)$. Root lists alone leave both central signs undecided. The sign laws require common unramified primes.
* **Excluded.** $X^5-X^4+2X^2-2X+2$ is positive on $[0,\infty)$ and has one negative root by one sign variation after negating $X$. Its projective involution has no involutive lift because the only nonidentity involution of $\mathrm{SL}_2(\mathbb F_5)$ is central.
* **Boundary.** $10-6=4$, $12-10=2$. At a selected element of order ten, exponents $\pm1$ give $\phi=(1+\sqrt5)/2$, $\pm3$ give $1-\phi$. Exponent five induces $2\chi_6$. The raw degree-twelve trace still requires the decic subtraction.

**Finite normalization [implication | unchecked | class].** Given a binary lift over $\mathbb Q$ with odd projective inertia, every projected inertia group is trivial or cyclic of order three or five. The central parity on its inverse image restricts to a decomposition-invariant quadratic character on inertia. Extend it locally by taking a lift of the procyclic residue generator and setting its value to one. Local reciprocity gives characters of the unit groups. Multiplying the finitely many nontrivial unit characters gives a rational quadratic twist, allowing the trivial twist. Uniqueness follows since a nontrivial quadratic field must ramify at a finite prime. This does not select an sign at infinity by fiat.

**Proper restrictions [equivalence | unchecked | class]** (386–498). For fixed twist and point, let $(x,y,z,w)$ be the finite orders in the basis $(\chi_2,\chi_2',\chi_{4g},\chi_6)$ of the central-odd sector. Put $a=x+y+w$, $d'=z+w$. The five orders $(A,B,D,C_1,C_3)$ equal
\[
 (a,w,d',x+d',y+d').
\]
For example $(1,1,1,0)$ gives $(2,0,1,2,2)$ with positive pair order and the required central parities. Nonnegativity of the five orders is exactly genuineness of all proper restrictions of the integral virtual character $\Theta$. The maximal preimages suffice since a subgroup surjecting properly onto $A_5$ would split the cover. For the preimages of $A_4,D_5,S_3$ respectively, the multiplicities are
\[
 (a,d',d'),\quad (x+d',y+d',w,w),\quad (a+d',d',d').
\]
These follow by symmetric-power weights $\pm1,\pm3,\pm5$ on cyclic rotation subgroups and the three order-three twists of the tetrahedral doublet. The linear characters on the dicyclic groups are faithful **on the center or cyclic abelianization**. They kill the odd rotation subgroup. Adjoining an abelian twist field gives a direct product by perfectness. For a subgroup projecting onto the whole binary group, commutators contain its full nonabelian factor, so linear characters see no central-odd constituent. This last statement concerns induced linear tests.

If $x+y<0$, then $d'\ge1$ and $\Theta(1)=2a+4d'\ge4$. Equality forces $a=0,d'=1,x,y\ge-1$ and $w=-(x+y)$, giving exactly $(-1,0,0,1),(0,-1,0,1),(-1,-1,-1,2)$. The first gives $(0,1,1,0,1)$ in five-order coordinates. The last gives $(0,2,1,0,0)$. For pair masking, $(-1,1,1,0)$ gives $(0,0,1,0,2)$. All are formal. None specifies an analytic zero.

**Kernel test [implication | unchecked | class]** (958–1038). Modulo five, $u=(4,4,0,4)$ and $v=(4,0,1,4)$ in row order give $u^{-1}v=(2,4,4,1)$. Conjugation by $(0,1,4,0)$ and $(4,2,2,0)$ sends $u$ to $v$ and $u^{-1}v$ respectively. Choose the order-ten class giving trace $\phi$, exchanging labels if needed. For the symmetric minimum the kernel on $1,u,v$ has diagonal four and off-diagonal $-4$, hence eigenvalues $-4,8,8$. Every two-point test passes by cyclic restriction. The all-ones direction divided by six is
\[
 \phi^2\operatorname{ord} C_1+(2-\phi)\operatorname{ord} C_3-\operatorname{ord} B .
\]
At the twisted center with $x,y,z$ odd and $w$ even, if $d'=1$, a negative pair forces $x=y=-1$, so both numerator orders vanish and $w\ge2$. Either version of the displayed inequality would exclude this. Its positivity on actual orders is open.

**Virtual pole [implication | unchecked | class]** (499–816). Assume the stated meromorphic induction, local factors and functional equations, and finite-order entire completions of the nontrivial inducing characters (AF). For a binary extension with odd finite inertia, $U=\chi_6-\chi_2-\chi_2'$ equals $g\mapsto\chi_2(g^{15})$ on every class. Indeed, up to central sign the trace rows for $\chi_2,\chi_2',\chi_{4g},\chi_6$ are
\[
 (2,0,1,\phi,1-\phi),\ (2,0,1,1-\phi,\phi),\
 (4,0,-1,1,1),\ (6,0,0,-1,-1).
\]
Testing all powers gives the quadratic determinant at unramified primes. For nontrivial odd inertia the normalizer restriction is the sum of the two inverse linear characters killing inertia, even for wild odd inertia. Thus each local plane is unramified with determinant one and trace $0,\pm2$. The untwisted completion has gamma factor $\Gamma_{\mathbb R}(s+e_0)^2$ and sign $(-1)^{e_0}$ from the infinite place. The coefficient bound is $|a_n|\le\tau(n)\le n$. Conductor is one. A primitive twist of conductor $f$ has conductor $f^2$, gamma shift $e_0+e_\psi\bmod2$ and sign $(-1)^{e_0}W(\psi)^2$, as the two unramified multipliers cancel. Here $(-1)^{e_0}$ is the scalar at infinity.

For completeness, $L(U)=BD^2/(C_1C_3)=B^2/A$. If finite $L(U)$ were entire, each possible gamma pole would reflect to a regular point. The entire completion would have finite order as a quotient of finite-order entire products. Translate the denominator off zero, use the circle mean of its log modulus to bound the positive log mean of its reciprocal, and bound the maximum of the entire quotient at radius $r$ by the positive log mean at $2r$ on the log scale with factor three. The symmetric regularizer $\exp(\epsilon(s-1/2)^{2m})$ with odd $m$ and $2m$ above that order then justifies reflection of the inversion contour. The boundary gamma decay permits $\epsilon\downarrow0$.

For $T_e(t)=4t^e\sum n^e a_n K_0(2\pi nt)$, the transform is $\Gamma_{\mathbb R}(s+e)^2L(s,U)$. Reflection would give $T_0(1/2)=2T_0(2)$ or $T_1(1)=0$ according to the scalar. The integral for $K_0$ gives $K_0(x)\le e^{-x}\sqrt{\pi/(2x)}$ and, on subintervals of lengths $1/2,1/4$, $K_0(\pi)>1/128$, $K_0(2\pi)>1/8192$. Summing geometric tails with $e^{-\pi}<1/20$ gives strict lower margins
\[
 4(1/128-39/7220-320000/159999^2)>1/125,\qquad
 4(1/8192-1/20000)=369/1280000>0.
\]
For the odd tail use $\sum_{n\ge2}n^2/400^n<1/20000$. Both identities fail. The resulting finite pole means $\operatorname{ord}A>2\operatorname{ord}B$ somewhere, the opposite direction from a pair failure when $B$ is entire.

**Classification [theorem | unchecked | class].** Central-odd characters vanish on the thirty elements of order four. For a virtual doublet bounded in modulus by two, orthogonality gives $x^2+y^2+z^2+w^2\le3$. Solving $x+y+2z+3w=1$ leaves $\chi_2,\chi_2',\chi_{4g}-\chi_2,\chi_{4g}-\chi_2',\chi_6-\chi_{4g},U$, respectively the power traces of exponents $1,7,3,21,5,15$. The benchmark conductors in this order are $1762^2,1762^2,1,1,1762^2,1$. The selected $u$-trace and conductor isolate $\chi_2$ in this list. The supplied $2\chi_{4g}-\chi_6$ already has absolute trace three at five. For $U$, the two-point trace identity fails on $u,v$ since $4\ne-4$ from orders six and ten of $uv,uv^{-1}$. Local quadratic factors do not give a global doublet. In particular $U$ has squared character norm three, so it cannot serve as a control satisfying the unit prime second mean of W22-P3.

### W22-P3 · What survives before the arithmetic fit

**Controls and exact shapes [theorem | unchecked | class]** (17–307). In the scalar model, $s=\Im z$ has means $\int s=0,\int s^2=1/2$. The constant term of $(2-2s)(5/4-s)$ is $7/2$, also $c$ for $B=J=1+iz/2$. With $B=iJ$ and inner product linear first, $c=7i/2$ despite unchanged energies and modulus. Reversing the original mask gives $3/2$. At $m=3$, $\tau(\psi)=i\sqrt3$ and $(-3)\bar\psi(-1)=+3$. At $m=1$ only even parity occurs and the sum is one. With $M=N=1$ the density is $c_1(2\pi)^{2j}\|f\|_2^2/2$.

Fix the genuine finite-image input with determinant one and scalar $+I$, even primitive twists, $M=N,w=1,e=j=0$. Take $\widehat K(\xi)=\exp[-1/(1-64\xi^2)]$ for $|\xi|<1/8$ and zero elsewhere. A nonidentity unitary determinant-one matrix in dimension two has no fixed vector. Thus the bad local factors are one. At good primes the roots are conjugates, so all $a_n$ are real. With the supplied quadratic mean asymptotic this gives $d(1)=c_N\|f\|_2^2/2>0$, since $\widehat K(0)=e^{-1}$ and $\widehat q(0)=\Gamma_{\mathbb R}(1/2)^2/4$.

On $|\theta-\pi/2|\le\epsilon<\pi/4$ let $q(u)=e^{u/2}K_0(2\pi e^u)$ and $Q_\theta(u)=q(u+\log\sin\theta)\cos(2\pi e^u\cos\theta)$. The dual arguments are $\pi-\theta$ and $\log n-\log(Nm^2)-v$. The cosine is even. Expanding it inside the radial transform is absolutely justified by $|\cos\theta|<\sin\theta$. The moment of $K_0(ar)$ is $2^{s-2}a^{-s}\Gamma(s/2)^2$. Thus both shapes equal $Q_\theta$ with factor
\[
 A_\theta(s)=\tfrac14(\sin\theta)^{1/2-s}
 \sum_{k\ge0}\frac{(s/2)_k^2(-\cot^2\theta)^k}{(1/2)_k k!}.
\]
The series is entire in $s$ and the transformation with multiplier $(1+\cot^2\theta)^{1/2-s}$ gives $A_\theta(s)=A_\theta(1-s)$. Radial rotation through signed $\varphi$, $0<\varphi<\pi/2-\epsilon$, leaves decay at least $2\pi\cos(\epsilon+\varphi)$ in radius, and gives $e^{-\varphi|\Im s|}$ for the whole transform. Fixed shape derivatives retain the left bound $(1+|u|)e^{u/2}$ and right decay $\exp(-c e^u)$ after reducing $c$.

Horizontal projection in $x$ averages the two translated exponentials. Each sign contributes half and $z_{-n}=z_n$. Thus, with $f_\theta(x)=\int K(v)Q_\theta(x+v)\,dv$,
\[
 P_{d,t}=\sum_{dn\le e^{2t}}\frac{a_{dn}z_n}{\sqrt{dn}}f_\theta(\log(dn)-t),\qquad
 g_\theta(\xi)=\frac{\widehat K(-\xi)}{2\pi}\Gamma_{\mathbb R}(1/2-i\xi)^2 A_\theta(1/2-i\xi).
\]
The inverse kernel for $f_\theta$ is $e^{ix\xi}$. These probes have common support $[-1/8,1/8]$ in frequency and bounded smooth seminorms. This checks the sign of the filter and the absence of any residual half.

**Phase law [theorem | unchecked | class]** (308–436). Let $\varphi^*=\mathrm{id}\ast\mu\ast\mu$ count primitive characters. The counting constant for $(m,M)=1$ is $c_M^*=\prod_{p\mid M}(1-1/p)\prod_{p\nmid M}(1-p^{-2})^2$, since the convolution gives a summatory main term $c_M^* x^2/2$ with error $O_M(x\log^2(2x))$. Excluding a further $p$ divides the main term by $F_p=(1-p^{-1})(1+p^{-1})^2$. The deletion probabilities are
\[
 r_p=0\ (p\mid M),\qquad r_p=1-1/F_p=\frac{p^2-p-1}{(p-1)(p+1)^2}\ (p\nmid M).
\]
For allowed $2,3,5$ these are $1/9,5/32,19/144$. Successive exclusions give independence. For distinct fixed positive labels $A,B$ prime to $m$, primitive parity projection retains only divisors of $A-B$ or $A+B$, giving $O_{A,B}(1/X)$ on a dyad with mass $X^{-2}$ per row. This persists under fixed deletion patterns. Surviving phases are independent uniform circles. Partial summation with the original $m^{-2}/(A_M L)$ gives total mass $\tfrac12\prod_{p\nmid M}(1-p^{-2})$ for $w=1$ and one parity. Against independent deletion probability $1/p$, density ratios are $pr_p<1$ at zero and $(1-p^{-2})^{-2}$ on a surviving good circle, with finitely many extra factors $(1-1/p)^{-1}$ at $p\mid M$. The product converges. This controls the phase marginal only.

**Probe transfer [implication | unchecked | class]** (437–569). Assume (31) and the unbiased uniform-product assertion (32). For fixed integer $d\ge1$, $|T_0-A|=O(1)$ and $P_A$ as in (33), shell summation bounds the squared coefficients by $e C_a\sup_y\sum_k\sup_{[k-y,k+1-y]}|f|^2$. At $Y=e^{2A}$ the omitted smooth terms have $dn>e^{2A}$ and vanish in phase second norm faster than any fixed inverse power of $A$. At $p^h\Vert d$ write $x=z_p p^{-1/2+iv}$ and $b_k=a_{p^k}$. Replace the local series $L_p$ by $(b_h-\det_p b_{h-1}x)L_p$ with missing roots set to zero and insert $d^{-1/2+iv}$ globally. If this prime is deleted the local series becomes **$b_h$**, even when $b_h=0$. This uses finite polynomial modifications of the original product without dividing by a modified numerator. At good primes the square term is $(a_p^2-\chi(p))z_p^2p^{-1+2iv}$, equal to $-3z_p^2/p$ for identity trace at $v=\pi/(2\log p)$.

For $Q$ beyond the prime divisors of $d$, deletion beyond $Q$ costs $O(\sum_{p>Q}p^{-2})$ in squared norm. One $1/p$ comes from deletion, the other from $\sum_{k\ge1}(k+1)^2p^{-k}\le32/p$ and the shell bound. Take $A\to\infty$ before $Q\to\infty$. With $M_0=\sum_{z_p=0}1/p$, $\mathbb E_{\mathsf H}e^{cM_0}=\prod_p(1+(e^{c/p}-1)/p)<\infty$. Orthogonality conditional on deletions gives bounded second norm of $e^{cM_0}|P_A|$ for each fixed $c\ge0$. Truncating $M_0$ gives vanishing first norm. Smooth-family uniformity follows by finite approximation in a derivative norm controlling the shell sum. Phase domination transfers both statements.

**Marked envelope [implication | unchecked | class]** (570–719). Assume a single terminal array with $\mathbb E_X\|T\|_0\to0$, the local contour condition for all interior filters with the same terminal correction, joint tightness and at most $H$ marks. For $U=D-E$ suppose $\sup_{v\le0}\mathbb E|U(v)|^2\le C_U$ and polynomial first growth. On compact $v$, the $k>0$ sum with weights $1/(kS)$ is bounded by the stated polynomial plus one-sided weight at $r-v$. For $r-v=-q<0$, split at $q,3q$ and sum the central translates using $1/k\ll1/(1+q)$ there. Outside that range use summability of $1/(kS)$ through $7L$ and polynomial decay. All translated norms on the compact are bounded by $C_R\|T\|_0$. Thus the terminal term disappears locally in first mean.

For fixed radius first pass bounded continuous tests of the marks supported strictly inside the separation event. Then let the radius grow. Polynomial first growth supplies almost sure temperedness and integrable filter tails. A countable dense set of tests on rational subintervals removes dependence of the null set on the gap. With the sign convention $e^{-i\omega v}\mapsto\widehat K(\omega)e^{i\omega t}$, $V(t)=\int K(v)U(v-t)\,dv$ has spectrum supported at finitely many marks and is a sum of polynomial times exponential terms. Its expected absolute value is bounded for $t\ge0$ by splitting at $v=t$. A positive top degree $a$ gives a sample mean of $|V|^2$ on $[T,2T]$ of order $T^{2a}$ by distinct frequencies, with supremum of $|V|$ of order at most $T^a$. The resulting divergent first mean contradicts the expectation bound by the lower-limit inequality.

After merging collisions, order the remaining frequencies measurably and pad missing amplitudes by zero. Extract each amplitude by averaging $e^{-i\omega_j t}V(t)$ over $[T,2T]$. For $T\ge R$ truncation to $|v|\le R$ has second norm at most $\sqrt{C_U}\|K\|_1$, with first-norm error $o_R(1)$ uniformly there. Take $T=R\to\infty$ and an almost surely converging subsequence. Each amplitude has the same second-norm bound. Therefore $\mathbb E\sup_t|V(t)|^2\le H^2 C_U\|K\|_1^2$, without any lower bound on mark separation. Adding back $E$ costs the envelope $\|K\|_1\sup_v|E(v)|$ under (6a). Truncate this fixed joint envelope in second norm and use the preceding first- and second-norm probe bounds. This gives (53) uniformly in translation without phase–wave independence.

**Finite root sums [theorem | unchecked | finite_test]** (1016–1074). For the printed $\varepsilon_\psi$, summing $\psi(NAuv)\overline{\psi(B)}$ with parity projection forces $NAuv\equiv\pm B\bmod c$ for $c\mid m$. The prime kernel takes $B/(NA)$ with the given orientation of $G_{m,\kappa}(A,B)$. For a formal $m=7$, even parity, $N=1,A=2,B=1$, unit prefactors, $2mG$ in the basis $1,\zeta_7,\ldots,\zeta_7^5$ is $(10,0,12,18,18,12)$. Reversing to $NA/B$ gives $(-8,0,-18,-6,-6,-18)$. Reproduce by summing $2(3{\bf1}_{uv=\pm4}-1)\zeta_7^{u+v}$ over units, then substituting $\pm2$ for $\pm4$. The conjugated root convention cannot be imported unchanged.

For shared factors $m=J=k=3$, $R=1,D'=2$, the unit sum modulo nine is $3(\zeta_3-\zeta_3^2)=3i\sqrt3$. In general inclusion-exclusion forces $d\mid(J,k)$ because $(D',J)=1$. The involution $(r,l)\mapsto(J/l,J/r)$ preserves $r/l$ and sends $rl$ to $J^2/(rl)$. Using $a_n=\chi(n)\bar a_n$ on good indices restores the conjugate factor, also when a primitive value vanishes. The two root sums cancel the parity minus. For $q'=mJ$ the coefficient normalization is $q'^{-2}m/\varphi(q')=m^{-2}J^{-3}q'/\varphi(q')$.

### Exact archive implication

**[implication | unchecked | universal]** (W22-P2 817–863). Under universal row 04 and permutation-factor compatibility, the augmentation of $\mathrm{Ind}_H^G1$ in a normal closure over the base gives the entire factor in row 10's quotient. In a common normal closure the compositum and intersection correspond to $H\cap J$ and $\langle H,J\rangle$. For every irreducible $V$ the multiplicity in the difference of the four permutation modules is
\[
 \dim V^{H\cap J}-\dim(V^H+V^J)\ge0
\]
since $V^H\cap V^J=V^{\langle H,J\rangle}$. Trivial multiplicity is zero. Products of the resulting entire factors give the two required identities on $\Re s>1$, including ramified factors by inertia orbits. This paper arrow needs the universal antecedent, existence and identification of the local factors and compatibility with `HasProd`. Neither a fixed pair nor a finite-level eigenvector supplies it.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### W22-P1 · Transfer to row 39

**[implication | unchecked | class]** (response 618–663, supplement 505–538). Substituting one slot $D=n=2d$ into the proposed interfaces gives $L=2s-1$, $j_L=L$, $M_1=2dL-1$ and
\[
 A_*=2+(L+1)\log(2dL)+(L-1/(2d))\log\beta .
\]
The bounded ranges in §1 give $O_s(\log d)$ and a conditional transport price $O_{s,b,L_0}(q[U+\log^5(2d)])$, preserving the slope on $U$. The polynomial degree is still $s(2dL-1)$. A common splitting field for simultaneous reductions is chosen **after** the finite list, without charging its discriminant. A rational exceptional system must work **before** the fields. The certificate alone supplies neither that system nor the rank, determinant, repetition, incompatibility and geometry arguments. Row 39 still requires both explicit bounds with the specified functions and moduli, and both qualitative quantifier orders, including one exceptional set and exponent across unbounded degrees.

### W22-P2 · The twisted center and missing sign of an order

**[implication | unchecked | instance]** (340–385, 781–816, 866–957). Supply binary-lift existence and AF. At $2,881$ the residue action inverts inertia of order three. Writing $R$ for the doublet, $U_0$ for the unramified $i,-i$ plane, symmetric weights give $(R,R,R+U_0,2R+U_0)$. Hence conductor exponents $(2,2,2,4)$ at each prime and inverse factors $(1,1,1+p^{-2s},1+p^{-2s})$. The characters over the auxiliary fields kill finite inertia. Identifying the quartic with an ordinary class character still requires scalar $+I$ because it is nontrivial on the central involution.

With that scalar, for the even quadratic twist at 881, conductor exponents stay $(2,2,2,4)$ at two and become $(2,2,4,6)$ at 881 by tensoring before invariants. The unramified quadratic induction has uniformizer value $-1$ on the inducing line. For a nontrivial residue character $\eta$ trivial on base units, summing by trace fibers gives $p\eta(v)$ at a nonzero trace-zero $v$. The cubic value is one, also in characteristic two. At 881 the added quadratic contributes $(-1)^{441}=-1$ there. The twisted $U_0$ contributes sign $+1$ and the twist is trivial at two. This yields signs $(-,-,-,+)$, so central orders are odd, odd, odd, even, **including poles**. Off center, to recover finite orders add gamma pole multiplicities to completed orders and subtract any extra orders of omitted inverse factors from incomplete orders.

This replay does not certify the split-prime principal generators or scalar at infinity. Interpreting the cone as necessary conditions uses the supplied entireness of the tetrahedral numerator and of the nontrivial inducing functions. No floating-point zero enters the argument. Independent nonvanishing of the twisted $B(1/2)$ would settle the pair at that point if $A$ is entire. The three-point criterion needs actual positivity and $\operatorname{ord}D=1$. For an odd single order the correct central threshold is $\operatorname{ord}C_i\ge\operatorname{ord}D+1$. The parity-compatible tuple $(-1,1,1,2)$ gives $C_1$ order two and $D$ order three. This is the live erratum at line 340.

### W22-P3 · Conditional saturation, with the limit passage explicit

**C7 [implication | unchecked | class]** (720–917). Keep the coefficient second means, sieve, prime second mean and unbiased model (32), plus the stated fit transport, contour, arithmetic comparison with cofactor tail and additive scalar implications. For the contour take center zero and $I_0=[-1/4,1/4]$. With $L=\log X$, $l=\log m$, $S=\log L$, set
\[
 Y=S,\quad G=S^{3/2},\quad \delta=1/2,\quad\gamma=3/4,\quad
 R_0=S^{1/50},\quad U=L e^{-R_0}.
\]
Then $R_0(G/Y^2)^{1/4}=S^{-21/200}$, $\sqrt L\le U=o(L)$. The **missing arithmetic input** is one fit per good row with fixed $H,\alpha>0$ outside dyadic mass $O(e^{-\alpha S})$. Its real atomic measure has variation $\le Hl$, integral weights inside $(-1/2,1/2)$ and at most $H$ distinct negative positions there. Both the maximum residual through $|s|\le\lfloor4l-G\rfloor$ in (62) and the distance from one of the root-adjusted exponential in (63) must be $\le H/\log l$ for that same measure. An unsigned moment cannot supply either requirement.

On this hypothesis the terminal bound at $P=1,b=0$ is $O(S^{-1/8})+o(S^{-1/8})+O(S^{-1/20}+S^{-2/25})=o(1)$. Retain the same arrays for all translations and filters. On $[2^B,2^{2B})$, $B$ integral, the conductor measure is the sum of dyads weighted by $X^{-2}(X/m)^2$, divided by $A_M B\log2$. At fixed angle, radial compact, probe height and labels, the sieve on coefficient shells $n\asymp W$ gives second norm $O_I(1+e^{-s/2}/X+e^{s/2})$ for $D_\psi(s,\theta)$, using smooth dependence on $m/X$ on the dual side. A discarded mass $\beta_X$ costs $O(\sqrt{\beta_X})$ after capping. Before capping use the dyadic fourth moment of $m/\varphi(m)$ from the nonnegative divisor expansion in (29)–(30) and boundedness of the fixed polynomial to get $O(\beta_X^{1/4})$. No estimate with $t=t(X)$ is used.

**Mixture detail.** At each fixed angle the joint retained dyad laws are tight with bounded mass. Along a converging conductor subsequence, extract a weak limit of the empirical probability measures on these dyad laws. It is supported on cluster laws since the smallest dyad tends to infinity. Testing against bounded continuous functions identifies the log law as their barycenter times $1/(A_M\log2)$. The fixed-angle extension can use a further subsequence because its phase and $D$ marginal is already fixed. The uniform moment bounds in (6a) pass by averaging. For a fixed filter, the separated contour identity holds almost surely in every cluster law by §1, hence in the mixture. This avoids exchanging a mark indicator with a weak limit or selecting one favorable dyad. A common conductor law on angular compacts is still required as in the supplied comparison.

For fixed $(J,d,r,l)$ the multiplier has modulus at most one and $W_J\le (J/\varphi(J))e^{2M_0}$. Apply the envelope proof at translation $t-\log(rl)$ to get (57) and hence the signed capped limit. Cap **all** of $W_J\overline{P_{d,t}}$ at $t^{20}$ before extending $|v|\le A/2$. The fourth moment $O((1+t)^{16})$ costs $O((1+t)^8/t^{20})$ on the short interval by the second norm of the wave. For each fixed angle the full tail is $o(1)$ for $A\le t\le2A$ by polynomial first growth and filter decay of order greater than that growth exponent plus 22. Dominate the original short expectation in angle by the uniform second norms. Keep $d\le e^{2t}$ in the cofactor tail. In particular the error $J^{-3+\eta}\min(J,e^{4A})J e^{-A/4}$ is summable with total $O_\eta(e^{(4\eta-1/4)A})$ for $0<\eta<1/16$. Use the supplied **limsup** $O_{\epsilon,I}(J_0^{-1/2+\epsilon})$ only after $A\to\infty$, then send $J_0\to\infty$, then shrink the angular interval. Thus conditionally $d(1)-c(1)=0$. A finite-level vector with the specified good eigenvalues also needs the supplied projection argument. No classification, bad-factor identification or universal archive transfer follows here.

**Signed correlation [implication | unchecked | class]** (918–1015). For a real band-limited test, expanding $|H_\psi|^2$ gives the frequency $\omega=r\log p+\log h-\log k$, with factor $e^{-ia\omega}\widehat f(\omega)a(p,r)\log p\,b_h\bar b_k\psi(p^rh)\bar\psi(k)/(p^{r/2}\sqrt{hk})$ in (66). Use $X^{-2}$ per primitive row with the stated weights. At $r=2$ the good trace is $a_p^2-2\chi(p)$. For $S^{-9/10}\le\mathfrak d\le1$, $u=c_*\mathfrak d S$, $h,k\le K\le\exp((2-e^{-4u})L+80G)$, the support requires $|\omega|\le R/\mathfrak d$, hence $p^r\le K e^{R/\mathfrak d}$. With $\mathcal G_m=\log(Nm^2)+4\Re\Gamma_{\mathbb R}'/\Gamma_{\mathbb R}(1/2+it)$, the signed sum enters as $-2\Re\mathfrak P_X$. The proposed saving requires a lower bound by half the weighted $\mathcal G_m$ integral minus $O(L/u)$ times the weighted short square integral and $O_P(L^{2/3})$, uniformly in scale and real shift for each fixed nonnegative phase mask. This is still missing. Compact spatial tests also require a frequency tail estimate. Even that mean does not construct the fit.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **W22-P1 [conjecture | unchecked | class].** Fixed $a=2$ at odd $k\ge3$ retains the height geometry. A different argument at three is needed for the uniform $S_d$ assertion. For the general price, allow relative degree to grow on split fields.
* **W22-P2 [conjecture | unchecked | class].** Seek an independent construction proving the three-point order inequality at a simple decic zero. The original representation's positivity acts on a different kernel. The earlier same-level $U_5$ discrepancy is recorded in the live errata, with no new interval calculation here.
* **W22-P3 [conjecture | unchecked | class].** At $G\asymp Y^2$, (56) no longer tends to zero. The proposed tilted-probe route needs (64), including a uniform large-tilt tail such as (65). Compact-angle convergence alone does not control the weighted supremum.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**W22-P1 [implication | refuted | universal].** The response's bare T3 quantifier fails at $J=K=\mathbb Q$, where the claimed positive extra $c_0$ is absent. The supplement states $d>1$. Extending T3 to arbitrary $K$ fails on T4. Separately, **I1's antecedent** $\exists B,C\ \forall J\ \exists\theta$ integral primitive with $\mathscr E\le C\log^B(2d)(1+\delta_J)$ fails even on the real split family in §1, since $d=2^k$, $\delta_J=O(k^2)$ and $\mathscr E\ge d\log2/72$ for $k\ge5$.

An independent obstruction works already for $J=\mathbb Q(\zeta_{2^k})$, $k\ge2$, $d=2^{k-1}$. The polynomial $X^d+1$ gives $\delta_J\le\log d$ and the root itself attains the box floor. For any primitive integral $\theta$, complex conjugation $c$ commutes with every embedding, and $\theta-c\theta$ is a nonzero algebraic integer. Thus $\prod_\sigma|\sigma(\theta-c\theta)|\ge1$. Writing $z=w+w^{-1}$ with $|w|=e^{g(z)}$ gives $2|\Im z|\le4\sinh g(z)$. The increasing convex function $u\mapsto\operatorname{arsinh}(e^u/4)$ applied to the log moduli gives $\mathscr E\ge d\operatorname{arsinh}(1/4)$. This kills the primitive-trace search in the stated universal form.

**W22-P2 [implication | refuted | class].** Proper restrictions, central parities, $z\ge0$ and even both proposed three-point inequalities together fail to imply pair positivity. Take $(-1,-1,1,2)$, with orders $(0,2,3,2,2)$ and pair order $-2$. In fact **every kernel on at most five group points passes**. Its diagonal is 12 and its noncentral values from the trace table are $0,\pm2,\pm3$. Identify points differing by the center after changing row and column signs. On at most five distinct projective points the absolute off-diagonal row sum is at most $4\cdot3=12$, hence the kernel is positive semidefinite. Repeating signed rows preserves this. This strengthens the formal barrier only. It supplies no analytic realization. The virtual pole refutes sufficiency of unitary local factors and coherent meromorphic twists under AF, with conductor one. It leaves genuine arithmetic cancellation open.

**W22-P3 [implication | refuted | instance].** At odd twisted parity and $\theta=\pi/2$, differentiating the direct sine gives $-2\pi i e^u q(u)$ and the reciprocal angle gives its negative. The respective factors with $\Gamma_{\mathbb R}(s+1)^2$ are $-\pi i/2,+\pi i/2$. They cannot satisfy $A_-(s)=A_+(1-s)$ with the printed common multiplier. Reconcile the root convention before reusing that branch. A single mark $\omega$ with $\widehat K(\omega)\ne0$, with $U(v)=e^{-i\omega v}$ and $T=0$ gives a nondecaying filtered wave. Dropping past second moments allows $v e^{-i\omega v}$ and linear growth at $\widehat K(\omega)\ne0$.

An excluded arithmetic test keeps $m=5$, the quadratic character, $k=R=1$ and $D'=2$, but sets $J=6$. The true sum over units modulo 30 is $+\sqrt5$ while using only $d\mid(J,k)$ gives $-\sqrt5$. The missing $d=2$ divides $kD'$ and adds $2\sqrt5$ via $\mu(3)\psi(3)=1$. Here $(D',J)>1$ violates the prescribed support and coprimality. This is a guard test, outside the asserted identity.

## 5. DO-NOT-REDO & KILL CRITERIA

| Test | W22-P1 | W22-P2 | W22-P3 |
|---|---|---|---|
| A | If rank is below $D$, reject the box. | If the projective involution or order-ten trace is incompatible, reject the lift or numerator. | If the odd boundary leaves $-3$ or only a modulus is matched, reject saturation. |
| B | If the proof bounds relative degree on the split family, apply the local bound before proceeding. | If a prime is ramified, tensor first and restore its factor. | If witnesses vary with translation or filter, reject the envelope argument. |
| C | If slot count, shape or slope on $U$ grows, reject uniform pricing. | If the method uses only local unitary traces, test $U$ and the second-mean hypothesis. | If the cap moves past the radial extension or height grows with conductor, demand a uniform estimate. |
| D | If $m$ is unbounded, retain $\log a$ in T2. | If only pair positivity is known, test $(-1,1,1,0)$ before claiming single positivity. | If phase independence is inferred from energy, test $B=iJ$. |
| E | If the exceptional set follows the fields, reject row 39 transfer. | If the antecedent covers just one group, reject the universal arrow's application. | If only a finite-level vector is produced, keep rows 04 and 10 open. |

**Cross-family audit order.** These are proposed reviews. None has been run for this batch.

1. **Carbon first on W22-P1.** Reconstruct the split-place height bound for nonunits and the common torsion exponent, then the $4^b$ dependence, real witness and both all-prime group arguments. **Fable** should try to break the integral-trace lower bounds and the distinction between bounded degree and unrestricted price.
2. **Fable first on W22-P3.** Check the even and odd reflected factors, same-array contour passage, measurable extraction at collisions, mixture and cap order. **Carbon** should test the modulus-seven orientation, deletion density and the small exponent needed in the exponential tail.
3. **Carbon first on W22-P2.** Check the maximal restriction argument, signed row compression and the five-point obstruction. **Fable** should check the odd-inertia extension, both scalar cases of the pole proof and the 881 local constants. Reuse earlier benchmark evidence with its errata. The open analytic target is a positivity input outside these finite tests.

### Claim cards

The cards are working-tree candidates for coordinator pinning. Refuted cards describe the failed assertion. All proof references resolve to this report.

```claim-json
{"id": "CLM-W22-P1-001", "rev": 1, "rows": [39], "bin": 1, "wall": "W1", "title": "T0 and T1 · Degree floor and reciprocal lift", "three_axis": "[theorem | unchecked | universal]", "status": "qualified", "exec": false, "hypotheses_tex": "Number field $J$, fixed $r\\ge1$, genuine box span.", "statement_tex": "The minimum exists and equals $\\log^5(2d)$ exactly for cyclotomic $J$. For any integral primitive trace, $D h(\\beta)\\le\\mathscr E$ and $\\mathcal B_1\\le\\log^5(4d)+\\mathscr E$.", "open_gap_tex": "No bound on the universal trace sum follows.", "constants_exact": [], "scope_counterexample": "$\\mathbb Q(\\sqrt5)$ has a zero-height overfield certificate but misses the degree floor.", "next_target": "Separate minimum price from zero generator height.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-002", "rev": 1, "rows": [39], "bin": 1, "wall": "W1", "title": "T2 and T4 · Natural symmetric fields", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$P_0=1,P_1=T,P_i=TP_{i-1}-P_{i-2}$. Take $d=2^k-1,k\\ge3,a=2(2d+1)m$ with odd $m\\ge1$, or $d=4^j-1,j\\ge2,a=2$.", "statement_tex": "$P_d-aP_{d-1}$ gives a totally real natural $S_d$ field and a quadratic lift with $1<\\beta<a$, $2d h(\\beta)=\\log\\beta$, $\\delta_J\\le\\log(2d)+(2-1/d)\\log\\beta$, $\\mathcal B_r\\le\\log^5(4d)+\\log\\beta$ for all $r\\ge1$.", "open_gap_tex": "The uniform $W\\le7\\log^5(2d)$ here uses $m\\le d$ or $a=2$.", "constants_exact": [], "scope_counterexample": "At d=7 and a=2 the reduction modulo three has triple roots.", "next_target": "Audit the tame quotient and the all-prime argument.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-003", "rev": 1, "rows": [39], "bin": 1, "wall": "W1", "title": "T3 · Cost in totally real overfields", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$d>1$ and the encoding field is totally real.", "statement_tex": "$C_{\\mathrm{box}}\\ge\\log^5(2d)+\\tfrac14\\log(3\\sqrt3/2)d^{1/r}$.", "open_gap_tex": "The separation as degrees grow fixes r first.", "constants_exact": [], "scope_counterexample": "The reciprocal encoding field has complex embeddings.", "next_target": "Check product formula weights for denominators.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-004", "rev": 1, "rows": [39], "bin": 4, "wall": "W1", "title": "T3 without the degree guard", "three_axis": "[implication | refuted | universal]", "status": "refuted", "exec": false, "hypotheses_tex": "Allow also degree one.", "statement_tex": "Every totally real certificate incurs the positive surcharge of T3.", "open_gap_tex": "False only as an unguarded assertion here.", "constants_exact": [], "scope_counterexample": "At d=N=1 the unit generator has height zero.", "next_target": "Retain d greater than one.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-005", "rev": 1, "rows": [39], "bin": 4, "wall": "W1", "title": "T3 with unrestricted encoding field", "three_axis": "[implication | refuted | class]", "status": "refuted", "exec": false, "hypotheses_tex": "Totally real natural symmetric base of unbounded degree and fixed slot count.", "statement_tex": "Every finite overfield costs at least $c_r d^{1/r}$ for some fixed $c_r>0$.", "open_gap_tex": "The height gap applies only when the encoding field is totally real.", "constants_exact": [], "scope_counterexample": "$d=4^j-1,a=2$ has a quadratic box cheaper than $\\log^5(4d)+\\log2$.", "next_target": "Check span after extension.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": "", "kills": [{"target": "Totally real surcharge in arbitrary overfields", "instance": "$d=4^j-1,a=2$ has a quadratic box cheaper than $\\log^5(4d)+\\log2$.", "keeps": "Totally real base, natural symmetric group, fixed slots", "drops": "Total reality of the encoding field"}]}
```

```claim-json
{"id": "CLM-W22-P1-006", "rev": 1, "rows": [39], "bin": 1, "wall": "W1", "title": "Complete splitting forces relative degree growth", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$2$ splits completely in $J$, $[K:J]\\le b$, $T=\\sum n_i h(\\alpha_i)$.", "statement_tex": "$d\\le n\\max(1,bHT/\\log2)^r$ for common $n\\le2b4^b,H\\le6b4^b$. Fixed $r$ and polylogarithmic $T$ force $b\\ge(1/(2r+2)-o(1))\\log_2 d$.", "open_gap_tex": "Larger overfields remain available.", "constants_exact": [], "scope_counterexample": "At b=2 one can take n at most 24 and H at most 36.", "next_target": "Try nonunits at the heavy residue degree and mixtures of torsion slots.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-007", "rev": 1, "rows": [39], "bin": 1, "wall": "W1", "title": "Split multiquadratic family at low discriminant", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$k+1$ distinct odd primes in one class modulo eight up to $4^{4k+2}$, $J=\\mathbb Q(\\sqrt{p_0p_i}:1\\le i\\le k)$.", "statement_tex": "$d=2^k$, two splits completely, $\\delta_J=O(k^2)$, $\\mathcal B_1=O(k^{10})$, but every primitive integral trace costs $\\mathscr E\\ge d\\log2/72$ for $k\\ge5$.", "open_gap_tex": "The cyclotomic certificate permits large relative degree.", "constants_exact": [], "scope_counterexample": "Use 17,41,73,89,97,113 for k=5.", "next_target": "Check squareclass independence and the trace matrix of the order.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P1-008", "rev": 1, "rows": [39], "bin": 4, "wall": "W1", "title": "I1 · Failed primitive-trace antecedent", "three_axis": "[conjecture | refuted | universal]", "status": "refuted", "exec": false, "hypotheses_tex": "Absolute constants chosen before all fields.", "statement_tex": "Every $J$ has a primitive integral $\\theta$ with $\\mathscr E(\\theta)\\le C\\log^B(2d)(1+\\delta_J)$.", "open_gap_tex": "The implication from this assertion to cheap boxes survives.", "constants_exact": [], "scope_counterexample": "The real split family forces linear cost. Independently $\\mathbb Q(\\zeta_{2^k})$ forces $\\mathscr E\\ge d\\operatorname{arsinh}(1/4)$.", "next_target": "Permit growing relative degree.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": "", "kills": [{"target": "Universal integral reciprocal trace estimate", "instance": "The real split family forces linear cost. Independently $\\mathbb Q(\\zeta_{2^k})$ forces $\\mathscr E\\ge d\\operatorname{arsinh}(1/4)$.", "keeps": "Integral primitive trace, logarithmically controlled root discriminant", "drops": "Polylogarithmic conjugate sum"}]}
```

```claim-json
{"id": "CLM-W22-P1-009", "rev": 1, "rows": [39], "bin": 2, "wall": "W1", "title": "I2 · Fixed one-slot transport substitution", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Assume the supplied jet and transport interfaces for the bounded ranges of T2 or T4, $r=1,L=2s-1$.", "statement_tex": "$A_*=2+(L+1)\\log(2dL)+(L-1/(2d))\\log\\beta$, with row cost $O_{s,b,L_0}(q[U+\\log^5(2d)])$.", "open_gap_tex": "No common exceptional system or archive bound follows.", "constants_exact": [], "scope_counterexample": "The interpolation degree still grows with d.", "next_target": "Keep the slope on U uniform.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-001", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Benchmark arithmetic from the trace form", "three_axis": "[theorem | unchecked | instance]", "status": "qualified", "exec": true, "hypotheses_tex": "$g=X^5-X^4-11X^3+X^2+12X-4$.", "statement_tex": "The quintic is totally real with group $A_5$, index four, field discriminant $1762^2$ and tame inertia of order three precisely at two and 881.", "open_gap_tex": "Split roots do not fix the central signs.", "constants_exact": [], "scope_counterexample": "The replacement basis determinant is 3104644. The excluded signature is (1,2).", "next_target": "Audit the local maximality argument and sign data separately.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-002", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Odd inertia normalization", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "A binary lift over the rationals exists and projective finite inertia has odd order.", "statement_tex": "Exactly one quadratic normalization, allowing the trivial twist, has odd inertia everywhere finite.", "open_gap_tex": "The scalar at infinity remains separate.", "constants_exact": [], "scope_counterexample": "Ramified projective inertia of order three can lift to order six.", "next_target": "Check invariant parity extension and the global unit characters.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-003", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "All proper restrictions in the central-odd sector", "three_axis": "[equivalence | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Integral coordinates $(x,y,z,w)$ in the faithful sector basis of section 1.", "statement_tex": "Every proper restriction is genuine iff $w,z+w,x+z+w,y+z+w,x+y+w\\ge0$. The least degree with $x+y<0$ is four and the three minimizers are listed in section 1.", "open_gap_tex": "Formal positivity only.", "constants_exact": [], "scope_counterexample": "The symmetric minimizer is (-1,-1,-1,2).", "next_target": "Check the maximal preimages and induced linear tests.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-004", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Failure of pair positivity from small kernels", "three_axis": "[implication | refuted | class]", "status": "refuted", "exec": false, "hypotheses_tex": "All proper restrictions genuine, central parities, nonnegative quartic order and all positive semidefinite tests of size at most five.", "statement_tex": "These conditions force $x+y\\ge0$.", "open_gap_tex": "No analytic realization is asserted.", "constants_exact": [], "scope_counterexample": "(-1,-1,1,2) has degree 12, off-center magnitude at most three and pair order -2.", "next_target": "Seek an analytic constraint beyond these kernels.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": "", "kills": [{"target": "Small-kernel positivity forces W2-MIN", "instance": "(-1,-1,1,2) has degree 12, off-center magnitude at most three and pair order -2.", "keeps": "Proper restrictions, parities, quartic positivity, kernels through size five", "drops": "Pair positivity"}]}
```

```claim-json
{"id": "CLM-W22-P2-005", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Pair-to-single shortcut", "three_axis": "[implication | refuted | class]", "status": "refuted", "exec": false, "hypotheses_tex": "Pair order nonnegative with the full proper cone and central parities.", "statement_tex": "Both doublet orders are nonnegative.", "open_gap_tex": "Failure is at the level of order constraints.", "constants_exact": [], "scope_counterexample": "(-1,1,1,0) gives pair zero and first order -1.", "next_target": "Test each numerator against the actual decic order.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-006", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Three-point test at a simple decic zero", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Five-order cone, $x,y,z$ odd, $w$ even, $\\operatorname{ord}D=1$.", "statement_tex": "Either order-ten inequality $\\phi^2\\operatorname{ord}C_1+(2-\\phi)\\operatorname{ord}C_3\\ge\\operatorname{ord}B$ or its interchange implies nonnegative pair order.", "open_gap_tex": "The inequality itself is open on actual orders.", "constants_exact": [], "scope_counterexample": "At the symmetric minimum the left side is zero and the right side is two.", "next_target": "Construct independent analytic positivity.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-007", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Virtual conductor-one pole for either scalar", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Odd finite inertia in a binary icosahedral extension and the analytic input AF.", "statement_tex": "$U=\\chi_6-\\chi_2-\\chi_2'$ has unitary quadratic local factors, twist conductors $f^2$, and $L(U)=B^2/A$ has a finite pole.", "open_gap_tex": "This detects excess numerator vanishing in the original pair.", "constants_exact": [], "scope_counterexample": "The even and odd transform margins exceed 1/125 and zero respectively.", "next_target": "Audit gamma-pole reflection and signed root conventions.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-008", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Central-odd unitary list", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Central-odd virtual character of $\\mathrm{SL}_2(\\mathbb F_5)$, degree two, pointwise modulus at most two.", "statement_tex": "Exactly the six power traces of $\\chi_2$ at exponents $1,7,3,21,5,15$ occur.", "open_gap_tex": "Character identification does not imply analytic cancellation.", "constants_exact": [], "scope_counterexample": "The exponent-five control shares the benchmark conductor but takes trace -2 at u.", "next_target": "Retain the central-odd restriction.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-009", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Twisted parity pattern", "three_axis": "[implication | unchecked | instance]", "status": "qualified", "exec": false, "hypotheses_tex": "Benchmark normalized lift, scalar +I, AF and quadratic twist at 881.", "statement_tex": "Conductor exponents at 881 are $(2,2,4,6)$ and signs are $(-,-,-,+)$ in the central-odd basis.", "open_gap_tex": "A negative odd order is possible formally.", "constants_exact": [], "scope_counterexample": "(-1,1,1,2) defeats the double-zero shortcut.", "next_target": "Establish independent central nonvanishing or order comparison.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-010", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Universal row 04 implies row 10", "three_axis": "[implication | unchecked | universal]", "status": "qualified", "exec": false, "hypotheses_tex": "Universal row 04 plus identification of permutation local factors with the zeta products.", "statement_tex": "The augmentation module and the nonnegative join-meet multiplicities give both entire factors in row 10.", "open_gap_tex": "No universal antecedent or kernel proof.", "constants_exact": [], "scope_counterexample": "One binary extension does not quantify over all base fields.", "next_target": "Keep the full local-factor and product obligations.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P2-011", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Local unitarity shortcut", "three_axis": "[implication | refuted | class]", "status": "refuted", "exec": false, "hypotheses_tex": "Unitary quadratic factors and coherent meromorphic twist equations with the correct twist conductors.", "statement_tex": "These conditions alone imply entireness.", "open_gap_tex": "This failure under AF leaves level-specific and genuine trace criteria open.", "constants_exact": [], "scope_counterexample": "The odd-inertia conductor-one control has a finite pole.", "next_target": "Require arithmetic information beyond local unitarity.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-001", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Even angular matching and finite probe", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Determinant one, scalar $+I$, $e=j=0$, $M=N$, even primitive twists, $|\\theta-\\pi/2|<\\pi/4$.", "statement_tex": "Both shapes are $Q_\\theta$ with $A_\\theta(s)=A_\\theta(1-s)$ and the exact direct probe has kernel $\\widehat K(-\\xi)\\Gamma_{\\mathbb R}(1/2-i\\xi)^2 A_\\theta(1/2-i\\xi)/(2\\pi)$.", "open_gap_tex": "Density positivity uses the second mean.", "constants_exact": [], "scope_counterexample": "At the center $A_\\theta=1/4$.", "next_target": "Check both reflected arguments before angular averaging.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-002", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "One-parity log-conductor phase law", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Unit mask and primitive conductors coprime to $M$, both lower endpoint and logarithmic width tending to infinity.", "statement_tex": "Mass $\\tfrac12\\prod_{p\\nmid M}(1-p^{-2})$, independent deletions of probability $(p^2-p-1)/((p-1)(p+1)^2)$ outside $M$, zero deletion inside $M$, with independent uniform surviving circles.", "open_gap_tex": "This only determines the phase marginal.", "constants_exact": [], "scope_counterexample": "Allowed two has deletion probability 1/9.", "next_target": "Check parity projection and retained dyad weights.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-003", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Unbiased probe transfer", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Coefficient second bound (31), bounded local roots, unbiased model (32), fixed $d,c\\ge0$ with $d$ a positive integer, common compact smooth family and $T_0=A+O(1)$.", "statement_tex": "$e^{cM_0}|P_A|$ tends to zero in first norm and stays bounded in second norm for the dominated phase laws.", "open_gap_tex": "The model assertion is supplied.", "constants_exact": [], "scope_counterexample": "Deleting a prime dividing d replaces the shifted series by its constant term.", "next_target": "Keep the cutoff through phase orthogonality.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-004", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Moving marked envelope", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Same terminal array, $\\mathbb E_X\\|T\\|_0\\to0$, separated contour tests, joint tightness, at most $H$ marks, past second moment $C_U$ and polynomial first growth.", "statement_tex": "$\\mathbb E\\sup_t|\\int K(v)U(v-t)\\,dv|^2\\le H^2 C_U\\|K\\|_1^2$.", "open_gap_tex": "No decay in translation of the wave alone is inferred.", "constants_exact": [], "scope_counterexample": "Coincident frequencies are merged before extracting amplitudes.", "next_target": "Audit conditional events and the truncated extractors.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-005", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Subquadratic fit implies signed saturation", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Even specialization of section 1, fixed-budget fits (62) and (63) at $G=S^{3/2},Y=S$ outside $O(e^{-\\alpha S})$ mass, terminal transport, contour, stated moments, sieve, unbiased model, cofactor and additive comparisons.", "statement_tex": "Along $[2^B,2^{2B})$ then the height and angular limits, $d(1)-c(1)=0$.", "open_gap_tex": "No initial fit or unconditional saturation is supplied.", "constants_exact": [], "scope_counterexample": "At G comparable to the square of Y the bound need not vanish.", "next_target": "Audit the limiting mixtures and the weight before radial extension.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-006", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Odd reflected-shape match", "three_axis": "[implication | refuted | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "Odd twisted parity at the central angle with the printed root multiplier.", "statement_tex": "The two angular factors satisfy $A_-(s)=A_+(1-s)$.", "open_gap_tex": "This does not affect the even branch.", "constants_exact": [], "scope_counterexample": "The factors are $-\\pi i/2$ and $+\\pi i/2$.", "next_target": "Reconcile the contour and root conventions.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": "", "kills": [{"target": "Printed odd reflection", "instance": "The factors are $-\\pi i/2$ and $+\\pi i/2$.", "keeps": "Central angle, derivative, common multiplier", "drops": "Reflected-factor equality"}]}
```

```claim-json
{"id": "CLM-W22-P3-007", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Unsigned saturation shortcut", "three_axis": "[implication | refuted | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "Identical marginal energies and equality of absolute correlation with density.", "statement_tex": "These imply $\\Re c=d$.", "open_gap_tex": "This is a scalar model, without arithmetic origin.", "constants_exact": [], "scope_counterexample": "$B=iJ$ gives $c=7i/2$ and $d=7/2$.", "next_target": "Keep the root phase and signed real part.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-008", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Marked-wave decay or first-moment replacement", "three_axis": "[implication | refuted | class]", "status": "refuted", "exec": false, "hypotheses_tex": "A separated contour pairing vanishes and the terminal array is zero.", "statement_tex": "A separated pairing with vanishing terminal term forces translation decay. Even a uniform bound is incorrectly inferred if only polynomial first growth is retained.", "open_gap_tex": "The stronger past second moment is used for the envelope.", "constants_exact": [], "scope_counterexample": "$e^{-i\\omega v}$ does not decay after a filter nonzero at the mark. Multiplication by $v$ permits linear growth without the past bound.", "next_target": "Pair a bounded amplitude with the vanishing probe.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-009", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Root orientation and common factors", "three_axis": "[theorem | unchecked | finite_test]", "status": "qualified", "exec": true, "hypotheses_tex": "Use the printed root multiplier and even projection at modulus seven, and the primitive quadratic at modulus three.", "statement_tex": "The inverse ratio and direct ratio give distinct scaled sums at seven. The allowed common factor at modulus nine gives $3i\\sqrt3$.", "open_gap_tex": "These are finite character identities only.", "constants_exact": [], "scope_counterexample": "Allowing a prime common to the denominator and J at modulus 30 reverses the tested sign.", "next_target": "Keep support restrictions distinct from coprimality of m and J.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P3-010", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Signed mixed-prime normalization", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Supplied explicit formula on real band-limited tests and the predictor lengths in section 2.", "statement_tex": "The prime contribution is $-2\\Re\\mathfrak P_X$ with frequency $r\\log p+\\log h-\\log k$ and support $p^r\\le K e^{R/\\mathfrak d}$.", "open_gap_tex": "Saving 1/u, spatial tail transfer and the fit are unproved.", "constants_exact": [], "scope_counterexample": "The square trace differs from the reciprocal coefficient by minus the determinant at a good prime.", "next_target": "Estimate the signed sum with its root convention.", "proof_path": "attacks/wave-22/astra63_w22_triage_p1_p3.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

### Completion record v2

The embedded report digest hashes the UTF-8 file including its final line feed with only the digest in the report field replaced by 64 zeros. The handback supplies the literal byte digest.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Both symmetric field families survive. At fixed slot count and growing base degree, polylogarithmic height contribution forces at least logarithmic relative degree on fields where two splits completely. [implication | unchecked | class] The virtual conductor-one pole follows under AF for either scalar. A vanishing terminal norm gives a uniform marked envelope."
  open_assumptions: "Unrestricted box price, genuine order positivity, independent sign identification, initial joint arc and phase fits, transport, contour, unbiased model and analytic comparisons. No archive statement is closed."
  hunches: "Odd-exponent inertia at three, order positivity outside small kernels and uniform large-tilt control remain unresolved."
  refuted: "Universal primitive-trace hypothesis even on totally real fields, unguarded T3, proper positivity plus small kernels as a pair criterion, pair-to-single inference, unitarity-only entireness, unaltered odd reflection and phase-blind saturation."
  do_not_redo: "Reject insufficient span, bounded-degree universal lifts, analytic interpretations of formal orders, parity switches, moving witness arrays and cap or angular limit exchanges without uniform estimates."
  gate_c_delta: "0/6 anchors and 0/41 whole files. Gate D also 0/6 and 0/41 delta. No kernel or external-import credit."
  research_leverage: "HIGH — the split-place obstruction excludes all bounded relative degrees while leaving an explicit cheap larger field. Small noncommuting kernels still allow a negative pair."
  audit_needed: "Carbon on the split-place proof, inertia, cone and kernel obstruction. Fable on scalar signs, reflected shapes, the joint laws and the cap. Both reviews remain pending."
  next_attack: "Determine how small the relative degree can be for polylogarithmic fixed-slot boxes on the explicit split multiquadratic family."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22_triage_p1_p3.md 4ba630db7ae8bb92f2f9f7f7450b9cb92b5cf73405c46eea585a2208d34ac8be"
```
