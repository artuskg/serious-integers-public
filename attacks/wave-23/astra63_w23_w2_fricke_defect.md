# A Fricke defect test for the two genuine doublets at $6/5$

**Scope.** Base `c33e9cbcc4132ecb7ec5b0832fc2074eddb43992`. Conventional mathematics, `exec: false`. Every new assertion below is part of one paper argument, one lineage `[unchecked]`. The hypotheses are explicit in §1. No new assertion is admitted for downstream use. Gate C and Gate D each change by 0/6 anchors and 0/41 files.

**Result.** Under those hypotheses, for either orientation $q_a=1$ exactly when all of its coefficients occur in one positive-Fricke even spherical cuspidal new system of conductor $Q^2$ and eigenvalue $1/4$. I obtain
$$
 |F_a(6/(5Q))-F_a(5/(6Q))|\le 100\sqrt{1-q_a}
$$
and a finite bound with an exponentially small remainder. A certified discrepancy would give a strict quantitative upper bound on $q_a$. Neither genuine discrepancy is evaluated here. There is no conclusion about $s_a$ or any signed window.

## 1. LOAD-BEARING PROVED

### Inputs and exact scope of the admitted implications

All paths in this paragraph are under `attacks/` at the base above. Write T for `wave-23/astra63_w23_w2_dilated_sign.md`, A for `private-archive` and G/P for `wave-21/fable52_w21_foundational_epoch3_r3.md`. The admission boundary is `wave-20/ACTIVE_ERRATA.md:483` and A:43–66,78–109. T:12,18–21,27–30 specify objects. Of T:39–66 I use only the following scoped inputs. T:145–163,187–201,246–255 supply no premise. In particular the weak vector in the dilated pairing is a different object from the scalar $F_a(y)$ here. Neither that pairing nor its weak-vector theorem is needed. No use of (J), (R), U1, the window limit or the proposed attainment criterion.

**Stipulations, G/P:35–36,38,47–49 and T:39.** Let $K$ be the splitting field of
$g=X^5-X^4-11X^3+X^2+12X-4$ over $\mathbb Q$, with group $A_5$ and discriminant of the polynomial $7048^2$. Use the stipulated totally real binary lift $\widetilde K$ of group $\mathrm{SL}_2(\mathbb F_5)$, unramified over $K$ at finite places, unramified over $\mathbb Q$ outside $2,881$, with tame inertia of order three there. Use the sextic $K_6=K^{D_5}$ ($|D_5|=10$) and the ordinary unramified quartic character of G/P:48–49 for coefficient certification in §2. These field hypotheses are granted here, with no recertification.

Fix $Q=1762=2\cdot881$, $N=Q^2$, $t=6/(5Q)$, $t'=5/(6Q)$. Take **one** faithful determinant-one irreducible complex doublet of the lift. At $p\nmid Q$ let $a_p$ be its arithmetic Frobenius trace. Extend multiplicatively with $a_1=1$ and
$$
 \sum_{k\ge0} a_{p^k}Z^k=
 \begin{cases}(1-a_p Z+Z^2)^{-1}&p\nmid Q,\\1&p=2\text{ or }881.\end{cases}
$$
Indeed nonidentity inertia has reciprocal primitive cubic eigenvalues, so no fixed vector and tame conductor exponent two at each place. The two doublets exchange the two order-five trace values. All arguments are applied once with column A of §2 and once with column B, with their own $a,c_a,q_a$ and possible comparison system.

**[implication | independent_audit | instance]** The following are the restrictions actually used of the paper implications in T:41–44,48–66 and A:47–52. Keep the G/P hypotheses above and the standard background of A:96–103 throughout. This includes fixed-field Chebotarev with prime number theorem error, the fixed-field Hecke zero-free region and explicit formula, Wiener–Ikehara, cuspidal discreteness with Eisenstein complement, newform theory, strong multiplicity one and local unitarity. No assertion here that a new system with the desired coefficients exists.

* For either such genuine array the class identity at good primes is $a_p=T_{12}(p)-T_{10}(p)$ in T:41, with the compatible faithful character of $C_{10}$ or its cube. Its square mean $c_a=\lim_{X\to\infty}X^{-1}\sum_{n\le X}a_n^2$ exists in $(0,\infty)$. Here $T_{12}$ is induction from the preimage $C_{10}$ of a Sylow five group and $T_{10}$ is induction from $\mathrm{Dic}_3$ of either faithful character of its quartic quotient. Only the prime identity and square mean are used.
* For a normalized trivial-central-character cuspidal new system over $\mathbb Q$ of exact conductor $N$, the square-mean conclusion of T:48–53 gives $0<c_b<\infty$ with the same definition. Use T:52's standard unitary normalization $b_1=1$, real multiplicative Hecke coefficients and the same good recurrence with $b_p$ in place of $a_p$. At **both** $2$ and $881$ the new conductor exponent is two, hence the local series is $1$. In particular deletion at $M=N$ leaves both full means unchanged.
* For precisely this $a,b$ and $M=N$ (containing every ramified prime of either), put $v_p=(a_{p^i}p^{-i/2})_{i\ge0}$, $w_p=(b_{p^i}p^{-i/2})_{i\ge0}$, $A_p=\|v_p\|^2$, $W_p=\|w_p\|^2$, $r_p=\langle v_p,w_p\rangle/\sqrt{A_pW_p}$. These are real square-summable local vectors. By (D) the translates by $-T$ of $\mu=\sum_{(n,Q)=1}(a_nb_n/n)\delta_{\log n}$ tend vaguely as $T\to\infty$ to $d\,dv$. With
$$
                 \text{(B)}\qquad \sum_{p\nmid Q}(a_p-b_p)^2/p<\infty,
$$
$d=\sqrt{c_a c_b}\prod_{p\nmid Q}r_p>0$ on a pass and $d=0$ on failure.
* For this fixed genuine $a$, at most one such new system passes (B). This uses T:18–21,66 only within exact level $N$, a subfamily of $L_\pi\mid N D_Y^2$ with $D_Y=\prod_{p\le Y,\,p\nmid Q}p$, $Y\ge2$. Different vectors or old copies are never counted as different systems.

### The equivalence

**[equivalence | unchecked | instance]** Let $\mathcal E_N^+$ consist of the above cuspidal new systems of exact level $N$ with even spherical vector, Laplace eigenvalue $1/4$ and **left** Fricke eigenvalue $+1$, counted once each. It is finite by cuspidal discreteness and finite multiplicity at this fixed level and weight. Define, exactly as in T:27–30,
$$
 q_a=\sum_{\pi\in\mathcal E_N^+}
 \frac{\left(\lim_{u\downarrow0}u\sum_{(n,Q)=1}a_nb_n n^{-1-u}\right)^2}{c_a c_b}.
$$
Then $0\le q_a\le1$, and for each of the two choices of $a$,
$$
 q_a=1\quad\Longleftrightarrow\quad
 \exists\pi\in\mathcal E_N^+\ \ \forall n\ge1,\ b_n=a_n .
$$

Indeed $|\mu|$ has bounded mass on unit intervals by the two square means and Cauchy–Schwarz. Integrating (D) tested on a smooth unit-mass bump supported in $[-1,1]$ over shifts $0$ to $T$ therefore gives $\mu([0,T])=dT+o(T)$, with only bounded endpoint error. The Abel expression is $u^2\int_0^\infty e^{-uT}\mu([0,T])\,dT\to d$, by absolute convergence for $u>0$. Empty space gives an empty sum, and a nonempty space with no pass also gives $q_a=0$. Otherwise uniqueness gives exactly one contributing $b$ and
$$
                  q_a=\prod_{p\nmid Q} r_p^2>0 .
$$
Each factor is in $[0,1]$. A product of one forces equality in every local Cauchy–Schwarz inequality. Coordinate zero equals $1$ in both unnormalized vectors, so even a scalar or sign ambiguity disappears. This identifies every prime power. Multiplicativity and the two trivial factors give the full system. Conversely a full match passes (B) and has residue $c_a=c_b$ with all other residues zero. No step identifies a generic pass with a match. In fact the two orientations cannot share a pass, since at primes of projective order five their squared difference is $5$ and these primes have positive Chebotarev density, hence divergent reciprocal sum. Two passes for one $b$ would give a finite mutual sum by the triangle inequality.

### The quantitative assertion and proof

**[implication | unchecked | instance]** Under the same hypotheses let $\delta=1-q_a$, $\beta=2\pi t'=5\pi/5286$, $\rho=353/354$, and put
$$
 F_a(y)=\sqrt y\sum_{n\ge1}a_n K_0(2\pi ny),\qquad
 h_n=\sqrt{nt}K_0(2\pi nt)-\sqrt{nt'}K_0(2\pi nt'),\qquad
 \Delta_a=F_a(t)-F_a(t').
$$
From here on $M$ is a cutoff, independent of the deletion modulus in (D). For every integer $M\ge1$ write $I_M=\{1\le n\le M:(n,Q)=1\}$, $\mathcal A_M=\prod_{p\in I_M,\ p\ {\rm prime}}A_p$ and
$$
 L_M=\frac{\rho^{M+1}\sqrt{M+1}}{1-\rho}
       \left(1+\frac{\rho}{2(M+1)(1-\rho)}\right),\qquad
 C_M=\sqrt{\mathcal A_M}\left(\sum_{n\in I_M,\ n>1}h_n^2+
                   (|h_1|+L_M/2)^2\right)^{1/2}+\frac{L_M}{\sqrt2}.
$$
Then
$$
 \boxed{\displaystyle |\Delta_a|\le \min(100,C_M)\sqrt{1-q_a}.} \tag{1}
$$
For a finite expression use $A_p=(1+z)/((1-z)((1+z)^2-za_p^2))$, $z=1/p$. Indeed for $u_i=a_{p^i}$ the recurrence gives $\sum_{i\ge0}u_{i+1}u_i z^i=a_p A_p/(1+z)$, and squaring the recurrence with $u_{-1}=0$ gives the formula. An upper bound independent of trace data follows below.

**Fricke normalization.** For $q_a>0$ use the unique passing member of $\mathcal E_N^+$. In weight zero its even cusp expansion, up to a single nonzero scalar, is
$$
 f(u+iy)=\sqrt y\sum_{n\ge1} b_n K_0(2\pi ny)\cos(2\pi nu).
$$
The Fourier ODE at $1/4$ has decaying solution $\sqrt y K_0(2\pi |n|y)$ and cuspidality removes the constant term. In T:52's normalization the $n^{-1/2}$ cancels the $\sqrt n$ in the profile, and equality of the two frequency signs permits a factor $1/2$ on each. The scalar is fixed using the nonzero first coefficient. Left $S A_N$ acts by $z\mapsto-1/(Nz)$ without a weight multiplier. Hence $f(it)=f(it')$ since $tt'=1/N$. An odd vector vanishes on this axis, and negative Fricke would give a sum test instead. For $q_a=0$ put $b_n^*=0$ as auxiliary numbers only. Otherwise put $b_n^*=b_n$. In either case
$$
                 \Delta_a=\sum_{(n,Q)=1}(a_n-b_n^*)h_n/\sqrt n .
$$

**Prime powers and finite sets.** At a good prime the reciprocal Satake roots $\alpha,\alpha^{-1}$ of the comparison have modulus strictly below $\sqrt p$ by generic local unitarity. For the genuine array they have modulus one by finite image. For either coefficient $u_{p^k}$,
$$
 \frac{|u_{p^k}|}{p^{k/2}}
 \le p^{-k/2}\sum_{j=0}^k|\alpha|^{k-2j}
 \le \sum_{j=0}^k p^{-j}.
$$
Indeed the recurrence expands the coefficient as $\sum_{j=0}^k\alpha^{k-2j}$. Pair opposite exponents to maximize at $|\alpha|=\sqrt p$ or $1/\sqrt p$. This includes repeated roots. Thus $|u_n|/\sqrt n\le \sigma_{-1}(n)=\sum_{d\mid n}d^{-1}$, and for genuine data also $|a_n|\le\tau(n)$, the divisor count. No uniform saving from the unitary boundary is used.

For a finite set $S$ of good primes let $A_S=\prod_{p\in S}A_p$, $W_S=\prod_{p\in S}W_p$. Form $U$ as the tensor product of the unit vectors $v_p/\sqrt{A_p}$. When $q_a>0$, form $V$ likewise from $w_p/\sqrt{W_p}$ for the unique pass. Index coordinates by integers supported on $S$, including $1$. For the pass,
$$
 U_n=\frac{a_n}{\sqrt{nA_S}},\quad V_n=\frac{b_n}{\sqrt{nW_S}},\qquad
 \|U-\langle U,V\rangle V\|^2=1-\prod_{p\in S}r_p^2\le\delta.
$$
For each supported $n>1$, $e_n-(b_n/\sqrt n)e_1$ is orthogonal to $V$. Pairing gives
$$
 \frac{|a_n-b_n|}{\sqrt n}\le
 \sqrt{A_S(1+b_n^2/n)}\,\sqrt\delta.                                      \tag{2}
$$
In particular $S=\{p\}$ works for **all** $n=p^k$, $k\ge1$, with no factor $\sqrt{W_p}$. The argument never divides by a possibly small normalized comparison coordinate. For $p=2$ or $881$ the actual local vectors are both $(1,0,\ldots)$.

On good primes set $H(3)=8/5$ and $H(p)=(1-1/p)^{-3}$ for $p\ge5$. Put $H(n)=\prod_{p\mid n}H(p)$ for $(n,Q)=1$, with $H(1)=1$. We have
$$
              \sqrt{A_p}/(1-1/p)\le H(p)\le\sqrt p.
$$
At $3$ the factor degrees $(1,2,2)$ in G/P:35 give a projective involution, hence $a_3=0$, $A_3=9/8$ and the left side is $9/(4\sqrt2)$. Else $A_p\le\sum_{i\ge0}(i+1)^2z^i=(1+z)/(1-z)^3\le(1-z)^{-4}$, and $H(5)<2$. Take $S$ to be the prime support of $n$ in (2) and use $\sqrt{1+\sigma_{-1}(n)^2}\le\sqrt2\prod_{p\in S}(1-1/p)^{-1}$. This gives
$$
 \frac{|a_n-b_n^*|}{\sqrt n}\le \sqrt{2\delta}\,H(n),\qquad
 \frac{|b_n^*|}{\sqrt n}\le H(n)\le\sqrt n .                              \tag{3}
$$
At $n=1$ the difference is zero for a pass. When $q_a=0$, (3) follows directly from $\sigma_{-1}(n)\le H(n)$ and includes the first term.

**Cutoff and tails.** The integral $K_0(z)=\int_0^\infty e^{-z\cosh v}dv$ and $\cosh v\ge1+v^2/2$ give $0<K_0(z)\le\sqrt{\pi/(2z)}e^{-z}$ for $z>0$. Both terms in $h_n$ are positive, so $|h_n|\le e^{-\beta n}/2<\rho^n/2$ since $\beta>1/353$. These bounds also give absolute convergence at every fixed positive height. The tangent bound $\sqrt{M+1+j}\le\sqrt{M+1}+j/(2\sqrt{M+1})$ gives $\sum_{n>M}\sqrt n\,\rho^n\le L_M\to0$. Thus the comparison tail costs at most $L_M/2$ and the difference tail at most $\sqrt{\delta/2}\,L_M$.

For the initial segment take $S$ to be all good primes through $M$. In the passing case pair $U$ with the single vector
$$
       \sum_{n\in I_M,\ n>1}h_n e_n
       -\left(\sum_{n\in I_M,\ n>1}b_n h_n/\sqrt n\right)e_1 .
$$
It annihilates $V$. Its $e_1$ coefficient has modulus at most $|h_1|+L_M/2$ by the **full** vanishing comparison defect. Multiplying the pairing by $\sqrt{\mathcal A_M}$ recovers exactly the truncated difference. In the no-pass case pair $U$ directly with $\sum_{n\in I_M}h_n e_n$ and use $\delta=1$. This proves the $C_M$ bound, including $M=1$ with an empty tensor. One may replace $A_p$ by the preceding majorants. No limit of the growing finite product is required.

**A uniform constant using the dilation.** Write $k(z)=\sqrt{z/(2\pi)}K_0(z)$ and $\lambda=t/t'=36/25$. Substituting $u=z(\cosh v-1)$ shows that
$$
 e^z k(z)=\frac1{\sqrt{2\pi}}\int_0^\infty\frac{e^{-u}\,du}{\sqrt{u(2+u/z)}}
$$
is increasing. The original integral also gives $K_0(\lambda z)\le e^{-(\lambda-1)z}K_0(z)$. Thus $k(\lambda z)/k(z)$ lies between $e^{-11z/25}$ and $(6/5)e^{-11z/25}$. The relative increase is at most $1/5$, the relative decrease at most $1-e^{-11z/25}\le(1+z)/5$. For the last inequality the tangent lower bound for the exponential at $(25/11)\log(11/5)$ is $(5/11)(1+\log(11/5))-z/5\ge(4-z)/5$, since $\log(11/5)>2(3/8+(3/8)^3/3)>19/25$. Consequently
$$
                  |h_n|\le (1+\beta n)e^{-\beta n}/10.                   \tag{4}
$$
For $s>0$,
$$
 \sum_{m\ge1,\ m\ {\rm odd}}(1+sm)e^{-sm}
 =\frac{\sinh s+s\cosh s}{2\sinh^2s}\le\frac1s.
$$
Indeed in $\cosh(2s)-1-s\sinh s-s^2\cosh s$ the coefficient of $s^{2j}/(2j)!$ is $4^j-(2j)^2\ge0$ for $j\ge1$. Expand $H(n)=\sum_{d\mid n}g_0(d)$ with $g_0$ supported on good squarefree integers and $g_0(d)=\prod_{p\mid d}(H(p)-1)\ge0$. Allow all odd multiples of each such $d$ in the resulting upper sum. Equations (3)–(4) give
$$
 |\Delta_a|\le\frac{\sqrt{2\delta}}{10\beta}
     \prod_{p\nmid Q}\left(1+\frac{H(p)-1}{p}\right).
$$
The factors at $3,5,7$ are at most $6/5,6/5,38/35$, respectively. For $p\ge11$ the positive series for $(1-z)^{-3}$ gives $p(H(p)-1)\le11((11/10)^3-1)<4$. The remaining product is at most $\exp(4\sum_{j\ge11,\ j\ {\rm odd}}j^{-2})<e^{1/5}<5/4$, by telescoping $1/(j^2-1)$ and the geometric series. The total is below $2$. Since $353\sqrt2/5<100$, this finishes (1). In particular the bound vanishes at equality and has a uniform square-root modulus near equality, with no assertion that a near pass exists.

### Tests of the hypotheses and the boundary

**[implication | unchecked | finite_test]** At $3$ take the actual $a_3=0$ and a local comparison trace $b_3=u$ with $|u|\le1$. Here $a_{3^{2j}}=(-1)^j$, $a_{3^{2j+1}}=0$. Taking the even part of $(1-uZ+Z^2)^{-1}$ at $Z=i/3$ gives the mixed numerator $(8/9)/((8/9)^2+u^2/9)$. Using the square factors above,
$$
 r_3^2=\frac{1-3u^2/16}{(1+9u^2/64)^2}.
$$
At $u=0$ the full local match has nonzero ninth coefficient $-1$. At $u=1$ the ninth coefficient is $0$ and $r_3^2=3328/5329$, excluding equality for that candidate. As $u\to0$, $1-r_3^2\sim15u^2/32$ while the prime error is $|u|$. The square root is necessary for this **local** control. These are local tests, with no postulate of an automorphic realization. At the self-dual height $1/Q$ the difference vanishes for every array. The choice $6/5$ avoids that identity.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### A finite exclusion certificate, specified but unevaluated

**[implication | unchecked | finite_test]** The certificate below tests only $\Delta_a\ne0$. Here is how to generate and authenticate both columns under the same G/P input, with no presumed table of signs. Use any positive integer cutoff $M$. A concrete precision and cutoff follow below.

**Projective and central data.** For each good $p\le M$ require a verified list of the five distinct roots of $g$ in a finite field of characteristic $p$, including field arithmetic (an irreducible defining polynomial suffices). Order them so $\prod_{i<j}(r_i-r_j)=+7048\bmod p$. Such orders form one parity class since the discriminant is $7048^2$ and $p\nmid 2\cdot881$. This agrees up to $A_5$ with reduction of a single global ordering, because the signed product is a rational integer there. Compute the permutation by $r_i\mapsto r_i^p$ and its order $m$. For $m=5$ identify its $A_5$ class, by even conjugacy, relative to $c=(12345)$ and $c^2$. The inverse of $c$ is even-conjugate to $c$, whereas squaring on a five-cycle permutes the four nonzero residues by a four-cycle. Fix A by requiring trace $u_+=(-1+\sqrt5)/2$ on the order-five lift of $c$, B by $u_-=(-1-\sqrt5)/2$ there. This names the two columns up to one global interchange.

For odd $m$, write the lifted Frobenius $\sigma$ as $e_p$ times the lift of odd order, so $\sigma^m=e_p\in\{1,-1\}$ in the center. At $m=2$ every lift squares to $-1$ since the only nonidentity involution of $\mathrm{SL}_2(\mathbb F_5)$ is $-I$ (diagonalize). Thus the two columns are
$$
\begin{array}{c|cc}
 &a_p^{\rm A}&a_p^{\rm B}\\ \hline
 m=1&2e_p&2e_p\\
 m=2&0&0\\
 m=3&-e_p&-e_p\\
 m=5,\ [c]&e_pu_+&e_pu_-\\
 m=5,\ [c^2]&e_pu_-&e_pu_+
\end{array}
$$
These are the eigenvalue sums of reciprocal roots of unity, with $u_+^2-2=u_-$. In particular the projective permutation alone does not supply the sign.

**An ideal witness for each required sign.** By G/P:36,48–49 use $K_6=\mathbb Q(\eta)$ with
$$
 \eta^6+33\eta^5+301\eta^4-33\eta^3-10332\eta^2-38178\eta-39042=0 .
$$
Its stipulated cyclic quartic extension is $\widetilde K^{C_5}/K_6$, where $C_5$ is the order-five subgroup above the rotations in $D_5$. The faithful character $\psi$ of the ordinary class group $C_4$ gives its Frobenius values up to inversion. In the quotient of the preimage of $D_5$ by $C_5$ the central $-1$ maps to the unique involution, of character $-1$.

For each odd $m$ select a prime $\mathfrak P$ of $K_6$ over $p$ of degree $f=1,3,1$ for $m=1,3,5$ respectively. These degrees follow from the action on the six Sylow five subgroups. An order-three element fixes none, an order-five element fixes just its own subgroup, and an involution fixes two by counting the $6\cdot5$ incidences with $15$ involutions. The Frobenius at $\mathfrak P$ is represented up to conjugacy into the preimage of $D_5$ by $\sigma^f$. For $m=1,3$ this is central, and for $m=5$ its odd part is killed by the quotient. Hence $\psi(\mathfrak P)=e_p$ for all these choices. This derivation is needed beyond the split-prime formula in G/P:49.

Fix a degree-one prime $\mathfrak P_0$ over $3$, possible by G/P:35 and the involution count. Its Frobenius has square $-1$ in the quartic quotient, so $\psi(\mathfrak P_0)^2=-1$. Supply $j\in\{0,1\}$ and $\gamma\in\mathcal O_{K_6}$ with
$$
                 (\gamma)=\mathfrak P\,\mathfrak P_0^{\,2j}.
$$
Then $e_p=(-1)^j$. Faithfulness on $C_4$ ensures exactly one choice works, with a generator obtainable even by exhaustive search in a basis. No choice between $\psi$ and $\psi^{-1}$ is necessary.

For exact verification supply an integral basis with multiplication table. Check full rank in the displayed field, unit and product closure, then maximality, for example by excluding integral $v/\ell$ for every nonzero residue vector $v$ modulo each prime $\ell$ whose square divides the order discriminant. An overorder of index divisible by $\ell$ would produce such a vector. Test integrality by the characteristic polynomial of multiplication. Check each prime by an explicit surjective residue field map with the displayed kernel and degree, then compare ideal lattices for the generator equality. This also works at primes dividing the index of the polynomial order. Set all multiples of $2$ or $881$ to zero and generate every remaining coefficient through $M$ in $\mathbb Q(\sqrt5)$ by $a_{p^k}=a_p a_{p^{k-1}}-a_{p^{k-2}}$ for $k\ge2$ and multiplicativity.

**Genuine sign witness.** There is a short paper check at $23$. Substitution gives norms $74=2\cdot37$ and $-1702=-2\cdot37\cdot23$ for $\eta+2,\eta+5$. The degree-one primes in these two ideals above each of $2,37$ are distinct because the elements differ by $3$. At $2$ every inertia orbit on the six letters has length three, so these two primes exhaust the degree and their product cubed is $(2)$. Their character product is $1$. At $37$ two fixed letters force the projective identity or an involution. In the first case both character values equal the same central sign. In the second the other two primes have degree two and both have character $-1$ by the square of lifted Frobenius. Since $(37)$ is principal, the two degree-one values again multiply to $1$. Principality of $(\eta+2)(\eta+5)$ now gives character $+1$ at the degree-one prime over $23$. This excludes order two, and order three has no fixed letter. To exclude complete splitting, reduction by $X^5=4+11X-X^2+11X^3+X^4\bmod (23,g)$ gives
$$
 X^{23}\equiv -8+6X+3X^2+11X^3-6X^4\ne X .
$$
Thus $m=5$, $e_{23}=+1$ and the two traces are $u_+,u_-$ in the order fixed by the permutation test. Their simultaneous negatives would fail the principal-ideal check. This is a nontrivial satisfier of the sign rule without assuming a spectral match.

**Intervals and decision.** For a specific certificate use $M=65536$. Separately for each column, supply rational outward intervals of width at most $2^{-288}$ for every $a_n h_n/\sqrt n$ through $M$, including $n=1$. Add with exact rational endpoints to produce $J_a$ of width at most $2^{-272}$. Here is one rigorous way to meet this precision.

* Enclose $\sqrt5$ and the positive height roots by bisection. Enclose $\pi$ by the alternating arctangent series in $16\arctan(1/5)-4\arctan(1/239)$. For $z=2\pi ny$ at $y=t,t'$ use the cosh integral above. Beyond $v=14$ its tail lies in $[0,e^{-z\cosh14}/(z\sinh14)]$ by convexity. Both $z\sinh14$ and $z\cosh14$ exceed $500$ since $z>1/353$ and $e>5/2$, so this costs less than $2^{-500}$.
* Integrate on the fourteen unit intervals by Taylor expansion about each midpoint $c$ through degree $320$. On the complex disk of radius one about $c$, $\Re\cosh v=\cosh(\Re v)\cos(\Im v)>0$, so $|e^{-z\cosh v}|\le1$. Cauchy's estimate bounds every Taylor coefficient in modulus by one. The omitted integral costs at most $14\cdot 2^{-320}$ by summing the geometric tail on $|v-c|\le1/2$.
* Use $f_0=e^{-z\cosh c}$ and $(j+1)f_{j+1}=-z\sum_{r=0}^j s_r f_{j-r}$, with $s_r=\sinh(c)/r!$ for even $r$, $\cosh(c)/r!$ for odd $r$. Sum $f_{2i}/((2i+1)2^{2i})$ for $0\le i\le160$ on each panel. Enclose exponentials at rational endpoints by halving to $|x|\le1/2$, using the Taylor series with degree-$k$ error $2|x|^{k+1}/(k+1)!$, then squaring back with outward rounding. Refine arithmetic and series precision until the **final term** width test holds, including the two analytic errors and coefficient multiplication. This is feasible in principle since $|a_n|\sqrt y\le2\sqrt n\le512$ here and the fixed analytic errors leave slack. This prescription asserts no executed arithmetic.

For the genuine difference the omitted terms cost at most
$$
 \sum_{n>M}|a_n h_n|/\sqrt n\le B_M:=\frac{\rho^{M+1}}{1-\rho}
 <354e^{-65537/354}<2^{-255}\qquad (M=65536).
$$
Here $\tau(n)\le2\sqrt n$, $65537/354>185$, $\log2<7/10$ and $354<2^9$. This bound already covers **both heights** by positivity of the two kernels. Accept an exclusion in column $a$ exactly when
$$
       d_a^{\rm cert}:=\operatorname{dist}(0,J_a)-B_M>0.
$$
Then $q_a\le 1-(d_a^{\rm cert}/100)^2<1$ under §1. Any certified positive upper bound on $\min(100,C_M)$ may replace $100$. Equivalently require $J_a+[-B_M,B_M]$ to miss zero. Contact at an endpoint fails. The rule works for arbitrary $M$ using the formula for $B_M$ and any valid enclosures. Increasing $M$ and decreasing total interval width to zero will eventually detect any nonzero defect.

**Remaining input.** Neither column has been evaluated for strict separation. Within the stipulated field data, the actual arithmetic to supply is the oriented Frobenius class at each good prime through the cutoff and the sign $(-1)^j$ at each prime of odd projective order, or equivalent exact witnesses. Both columns use the same signs. One still needs a strictly separating interval after the tail charge. Even perfect arithmetic may leave the exact defect zero. There is no assertion that a separating cutoff exists. The paper implication and the coefficient recipe await a distinct-lineage check.

**Specification boundary.** In `statements_only/statements_only/ArtinHolomorphy.lean:27–40` the factor is a determinant polynomial on inertia invariants with Frobenius defined by the residue-power congruence. The reciprocal series above use that convention over $\mathbb Q$ for these two representations. Lines 42–51,57–60 require existence of Euler factors and, for **every** admissible family, an everywhere complex differentiable function with the stated `HasProd` on $\Re s>1$, universally over the eligible fields and representations. No Lean identification of these fields, ideals, representations, local endomorphisms or products was proved. Neither this fixed test nor its exclusion would settle that specification. No Lean build or Tier-2 credit.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

No new material erratum against the admitted implications. The local $u=1$ example excludes only that local match. Overlap with zero is inconclusive even after rounding and tails are certified. A single equality on the imaginary axis supplies no converse here. The sign of the window and $s_a$ remain outside the argument.

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a genuine column has positive certified distance after the tail charge THEN exclude $q_a=1$ for that column alone and report its gap. IF the enlarged interval contains zero THEN leave equality unresolved.
* IF a proposed sign contradicts the ideal certificate or the five-cycle labels use inconsistent parity THEN reject that input before testing. Never take a difference of the two induced coefficient sequences at higher powers.
* IF the stipulated field data fail or the signed (D) or uniqueness hypotheses are withdrawn THEN reopen the affected implication. Never infer a signed-window conclusion from this ray test.

Self-digest convention uses UTF-8 with final LF and only the 64 hexadecimal digits of the report digest replaced by zeros.

```yaml
completion_record:
  proved: "[equivalence | unchecked | instance] Under the stipulated G/P data and the scoped audited implications in section 1, for each genuine column q_a=1 exactly for full occurrence in the positive even spherical newspace at conductor 1762 squared and eigenvalue 1/4. [implication | unchecked | instance] For every integer M >= 1, the absolute 6/5 defect is bounded by min(100,C_M) times sqrt(1-q_a). Paper only, exec: false."
  open_assumptions: "No genuine strict interval or spectral occurrence established for either orientation. The certificate requires authenticated central signs and oriented prime labels through the cutoff, and a discrepancy exceeding interval and tail costs. All new reasoning awaits independent review."
  hunches: "none"
  refuted: "none"
  do_not_redo: "If an enlarged interval excludes zero, exclude equality only in that column. If it contains zero, make no decision. No signed-window inference."
  gate_c_delta: "Gate C 0/6 anchors and 0/41 files. Gate D 0/6 anchors and 0/41 files."
  research_leverage: "MEDIUM — a direct equality criterion and an explicit quantitative exclusion test with controlled prime powers and tails."
  audit_needed: "Distinct-lineage check of the signed mixed-mean scope, tensor projection, dilation constant, quartic sign witnesses and interval bounds."
  next_attack: "Test whether one authenticated genuine column at 6/5 has positive distance from zero after the explicit tail charge."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w2_fricke_defect.md 82caef324d8db1825631121beb580d28a047eadb973576fed08e368784856b98"
    verifier: "none"
    inbox: "none"
```
