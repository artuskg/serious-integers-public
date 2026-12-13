# Wave 20 · Stage B · 5.6 Pro Pathfinder triage S01–S12

**Five promotions, two qualified hunches, five early discards. Gate C: 0/6.** Prioritize S04's mixed-kernel bound and S02's exact denominator law. S04 also supplies actual adverse rational phases. Each verdict applies to the indicated fragment. No full route to a universal anchor survived this pass.

The comparison baseline is `7efd5b857201920bea363b1d218e09be281ae8ed`, including the [errata](ACTIVE_ERRATA.md#L1-L81), [strength ledger](../../STRENGTH_LEDGER.md#L1-L12) and [v2 schema](../../tools/LANE_COMPLETION_SCHEMA.md). The concurrent wiki pass at `2c65ebc` retained 0/6 and left the cited mathematical inputs unchanged. Three native Astra 6.3 max readers split S01–04, S05–08 and S09–12. The twelve prompt receipts, both copies of every answer and six attached files matched their recorded byte counts and SHA-256 values. Line numbers below refer to the indicated answer unless marked as code. The review is selective. No Lean or Mathlib verification was attempted.

| Scout | Verdict | Deciding fragment and answer lines | Reply SHA-256 |
|---|---|---|---|
| S01 | SCOUT-DISCARDED | Different starting parameter and an invented exact pairing, L5–49, 88–125, 279–297 | `cb7be05e4ef8886f6af6e957a3e5e1724dd8ae055b729a10c58df364791809ba` |
| S02 | CHERRY-PICKED (PROMOTE) | Binary carries give the minimal common denominator, L122–209. The Padé test buys no excess. | `bef3fd33233beded92cdcfbe90da457878858d1e5ab6c66dee624692f74eb02f` |
| S03 | SCOUT-DISCARDED | Four places do not certify one retained cell, L9–75, 99–165 | `668c0d0a96642e2e6609c2b366c60c43d62bb39ff9ebcd3bfff24ee6c9093f20` |
| S04 | CHERRY-PICKED (PROMOTE) | Mixed-kernel idea with a shorter proof here, L76–156. Synchronized phases at exponents 3 and 5, L273–403. | `97da876955ae40c65e3f17a50225928bab56b3cc11a94cec0fc8e68be04638d1` |
| S05 | CHERRY-PICKED (PROMOTE) | Full cubic lattice with zero angle and growing quotient minimum, L61–260 | `914cc1cf2cca5db88d13bbc48e9a2b249d2239a2ca952ec13d8f2f95f9f82d66` |
| S06 | CHERRY-PICKED (PROMOTE) | Corrected depth-two reciprocity and local same-branch obstruction, L7–132, 174–212 | `f0d3a7a95cf6ab545dd7e7ae6976811f64c8add5193f0d895f9099ec1d0c99f6` |
| S07 | QUALIFIED-HUNCH | Smith spectrum distinguishes based matrices. Moving lift and real weights absent, L32–41, 84–202, 355–367. | `5b334dec989df5cf8120d844abea9e3bb209668dee5029cccd08ae689ae87163` |
| S08 | SCOUT-DISCARDED | Useful synthetic regression only. Both benchmark matrices absent, L214–241, 304–328. | `9eb9987e145a02b8a6bc9021b3db5b226c02c47cd03dc5aedf5bd3a2adde0cab` |
| S09 | QUALIFIED-HUNCH | Signed helper has a conditional threshold. Probe shifts can lose mass inside the window, L234–321. | `ecddab0022071221eaad399149303fb30e06e2ad7e624897c18a85c7a41f47ee` |
| S10 | SCOUT-DISCARDED | Known one-row optimum. The functional equation model lacks common Euler data, L40–58, 75–242. | `a8b01fb2666a1a7d2cf70ec4c92f793507e1382f40cfd8420c50cec76c8e098c` |
| S11 | CHERRY-PICKED (PROMOTE) | Square-supported counterfeit with a pole at $3/4$ passes weak local tests, L187–303, 658–682 | `f9b310ea90378f0630537643cd73301e3eab4d80e8a7021960db7892703327c2` |
| S12 | SCOUT-DISCARDED | Strict determinant test admits a pre-existing zero pairing on the diagonal decoy, L169–228, 318–372 | `0c52ab61d16580635d8cadaa1814755e3522be58499c75124d3c506efd2a166b` |

## 1. LOAD-BEARING PROVED

Here `independent_audit` means a paper derivation checked against the scout or an independent exact finite check. `unchecked` marks an original extension awaiting another reader. Only the audited statements in their indicated scope are available as premises. [Verifier V](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py) binds each finite test. The proofs supply the quantifiers beyond those tests.

### 1.1 S04 · A bound for the mixed kernel independent of the isogeny degree

**PROVED-FULL [implication | unchecked | class].** This is a triage strengthening of the scout's commutator argument. Let $E/\mathbb Q$ have adelic image of finite index $I$ in $\mathrm{GL}_2(\widehat{\mathbb Z})$, let $[K:\mathbb Q]=d$, and let $B/K$ be **$K$-isogenous** to $E^m$, $m\ge1$. For any finite Galois-stable $T\subset B(\bar K)$ on which $G_K$ acts through an abelian group,
$$
                  |T|\le (dI)^{4m}.
$$
In particular take $T=B\cap C$ for embedded blocks with finite intersection when the CM block $C$ has its CM action defined over $K$. The CM hypothesis used here is that a commutative semisimple algebra of dimension $2\dim C$ acts over $K$ with rank-one rational Tate modules over that algebra locally. Its centralizer is commutative, so the Galois action on torsion is abelian.

**Proof.** The image of $G_K$ has index at most $dI$ in the full adelic group. Among the first $dI+1$ powers starting at zero of each of the upper and lower elementary unipotents with entry one, two occupy the same coset. Thus the image contains $U(a)$ and $L(b)$ with $1\le a,b\le dI$. Choose lifts $\sigma,\tau$ in $G_K$. The difference $D=\sigma\tau-\tau\sigma$ kills $T$. On each rational Tate module of $B$ the chosen isogeny conjugates $D$ to $m$ copies of
$$
 U(a)L(b)-L(b)U(a)=\mathrm{diag}(ab,-ab).
$$
On the actual integral Tate lattice $D$ is integral as a difference of actions. Its determinant has absolute $\ell$-adic value $|ab|_\ell^{2m}$. Smith form gives kernel size $\ell^{2m v_\ell(ab)}$ on $V_\ell B/T_\ell B=B[\ell^\infty]$. Multiplying gives $|T|\le(ab)^{2m}$. Also $D^2=(ab)^2 I_{2m}$ kills $T$. No integral diagonalization or choice of a common exponent for all fields is required.

[V L190–209](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L190-L209) checks the polynomial identity and the lattice with columns $(1,1),(0,3)$ at $a=b=3$. The difference there is $\left(\begin{smallmatrix}9&0\\-6&-9\end{smallmatrix}\right)$. Its kernel modulo 27 has 81 elements, some surviving multiplication by 9. This tests the **difference kernel**, without claiming every element generates a Galois-stable abelian submodule. The height theorem stays in §2.

### 1.2 S04 · Simultaneous worst phases on nontorsion rational points

**PROVED-FULL [counterexample | independent_audit | class].** For both $p=3,5$, infinitely many coprime positive pairs $M,N$ on $E:y^2=x(x+M^p)(x+N^p)$ admit a nontorsion rational $Q$ with component phase $1/2$ at **every odd prime dividing $MN$**. The number of these primes is unbounded. In both families $Q=[p]P$, with integer $t\ge2$.

* For $p=3$ take $N=t^2$, $M=2t^3+2t^2+2t+1$, $Z=(t+1)(t^2+1)(2t^2+2t+1)$, $P=(MN,MNZ)$. The two factors $M^2+N$ and $N^2+M$ are $(t^2+1)(2t^2+2t+1)^2$ and $(t^2+1)(t+1)^2$. Their product is $Z^2$. Also $M\equiv1\bmod t$.
* For $p=5$ put $u=2t^2-2t+1$, $v=2t$, $M=u^2-v^2$, $N=2uv$. The pair $u,v$ is coprime of opposite parity with $u>v$, giving $\gcd(M,N)=1$. Since $M+N=(2t^2-1)^2$ and $M^2+N^2=(u^2+v^2)^2$, put $C=(M+N)(M^2+N^2)=Z^2$ with $Z=(2t^2-1)(u^2+v^2)$. Then $T=CN+M^4=CM+N^4$. At $P=(CMN,ZMNT)$ the last two cubic factors are $MT,NT$, proving the equation.

At an odd prime $q\mid MN$ write $A$ for the divisible member, $B$ for the other and $h=v_q(A)$. The unit $B$ is a square modulo $q$ by the first construction or by $C\equiv B^3\bmod q$ in the second. Here $c_4=16(A^{2p}-A^pB^p+B^{2p})$ is a unit and $v_q(\Delta)=2ph$, so reduction is split multiplicative of type $I_{2ph}$. In the node chart write $w=y/\sqrt{x+B^p}$ using the unit square root. The factors $2x+A^p\pm2w$ multiply to $A^{2p}$ and their sum has valuation $h$ since $v_q(x(P))=h$. The two orders are $h,(2p-1)h$. Resolving $UV=\text{unit}\cdot q^{2ph}$ labels the component by $v_q(U)$ up to orientation, hence phase $\pm1/(2p)$ for $P$ and $1/2$ for $Q$. The raw Bernoulli value is $-1/12$.

There is an odd prime dividing $M>1$. By Mazur's rational torsion classification, full rational 2-torsion allows no point of order divisible by 10, and a torsion point mapping to order 6 would have order 6. In the latter case $P$ lies on the real identity component ($x>0$), so $3P=(0,0)$. Writing $a=MN$, translation by $(0,0)$ gives $x(2P)=a^3/a=a^2$. Duplication gives instead $a^2(a-1)^2/(4Z^2)<a^2/4$ as $Z^2>a^2$. This proves nontorsion. Take $t$ divisible by any chosen finite set of odd primes to include them all in $N$.

[V L178–245](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L178-L245) proves both point identities symbolically and checks the exact group law at $2\le t\le33$, with 85 and 177 odd prime incidences respectively. This obstructs a favorable phase for a single point. Doubling $Q$ gives phase zero, and the restricted A14 and $p\ge7$ problems remain outside this example.

### 1.3 S02 · Exact dyadic denominator of the cusp quotient

**PROVED-FULL [theorem | independent_audit | class].** Use the [actual period definition, L164](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L164). Three initial coefficients would not specify a germ. With $b_n=\binom{2n}{n}^2$ write
$$
 X(z)=\sum_{n\ge0} b_n(-z/16)^n,\qquad
 Y(z)=\sum_{n\ge0} b_n\frac{2n+1}{2(n+1)}(-z/16)^n,\qquad G=Y/X=\sum g_n z^n.
$$
For every $n\ge0$ the reduced denominator of $g_n$, also the least common denominator through $n$, is
$$
   2^{e_n},\qquad e_n=4n+4-\lfloor\log_2(n+1)\rfloor-3s_2(n+1)
$$
where $s_2$ is binary digit sum. The dyadic radius is $1/16$, with convergence on its boundary.

**Proof completing L165–171.** Put $2G(-16x)=\sum_{m\ge1}A_m x^{m-1}$. The $A_m$ are integers by unit series division since $b_n/(n+1)$ is integral by the Catalan identity. Coefficient ratios give $2(1+z)X'=Y-X$ and $2z(1+z)Y'=X-(2+z)Y$. Hence $2z(1+z)G'=1-2G-zG^2$ and
$$
 A_1=1,\qquad m A_m=16(m-2)A_{m-1}+4\sum_{j=1}^{m-1} A_j A_{m-j}\quad(m\ge2).
$$
Write $L(m)=\lfloor\log_2 m\rfloor$, $s=s_2$ and $f(m)=L(m)+3s(m)-3$. We prove $v_2(A_m)=f(m)$. Check $A_1=1,A_2=2$. For $m>2$ let $k=v_2(m)$. Combine the two endpoints and the linear term into $8(2m-3)A_{m-1}$, of the same valuation as the endpoint pair alone. By induction the valuation of any paired term $j<m-j$, minus $f(m)+k$, is
$$
 L(j)+L(m-j)-L(m)-k+3C,\qquad C=s(j)+s(m-j)-s(m).
$$
Here $C$ counts carries. If $C>0$, then $L(m-j)\ge L(m)-1$ and $L(j)+C\ge k$. Indeed if $v_2(j)<k$ the carries persist from that bit through bit $k-1$. Thus the difference is at least $2C-1>0$. With no carry, the larger summand has the leading bit and the smaller has no bit below $k$. Equality requires $j=2^k$, possible uniquely when $m$ is not a power of two. For even $m$ the unpaired middle term has excess $L(m)-k+3s(m)-3$, zero exactly at powers of two. The unique minimum survives addition.

Now $e_n=4n+1-f(n+1)$. Binary increment raises $f$ by at most three, including at powers of two. Thus $e_0=1$ and the exponents strictly increase. Since $f(m)=O(\log m)$ the radius follows. For $v_2(z)=4$ each term has valuation $f(n+1)-1\to\infty$, without linear gain.

[V L139–177](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L139-L177) divides the periods for 512 terms ($e_{511}=2036$), checks the recurrence, and solves the normalized diagonal Padé systems of orders 3 and 4. It recovers $P_3Q_4-P_4Q_3=1225z^7/2^{26}$. At $z=c/16$ this is $1225c^7/2^{54}$, at $16/c$ it is $4900/c^7$. For odd $r\ge3$, $c=r^{16}+16$ is prime to $2,5,7$ by reduction. The first determinant contributes exactly $7\log c$ at primes of $c$, irrespective of their multiplicities at fixed product. No radical saving follows from this determinant.

### 1.4 S05 · Full cubic lattice, zero principal angle

**PROVED-FULL [counterexample | independent_audit | class].** Let $\theta$ solve $x^3-4x^2-3x+1=0$. Neither sign of 1 is a root. The discriminant $697=17\cdot41$ is positive squarefree, so the power basis gives the full totally real ring of integers. In all three embeddings the Euclidean product is $\mathrm{Tr}(xy)$. Let $P(x)=\mathrm{Tr}(x)1/3$ and $Q_m=m^{-2}P+m(I-P)$ for integer $m\ge2$. This positive map has determinant one and
$$
 \eta=\frac{3\mathrm{tr}(Q_m^2)}{\mathrm{tr}(Q_m)^2}-1
     =\frac{2(m^3-1)^2}{(1+2m^3)^2}<\frac12.
$$
The bilinear form of $3m^2Q_m$ is integral, namely $3m^3\mathrm{Tr}(xy)+(1-m^3)\mathrm{Tr}(x)\mathrm{Tr}(y)$. On the doubled lattice $\Lambda+i\Lambda$ it gives the positive Hermitian form with this real Gram matrix and integral imaginary part. The primitive rational line $\mathbb Z1$ makes angle zero with the weak eigenspace and has squared generator length $3/m^2$ after normalization.

The traces of powers 0 through 4 are $3,4,22,97,450$. For $\pi=I-P$ and $c=a+4b$,
$$
 3\|\pi(a\theta+b\theta^2)\|^2
 =50a^2+406ab+866b^2=50c^2+6cb+42b^2\ge47c^2+39b^2.
$$
If $c\ne0$ the value exceeds 42. Otherwise its nonzero minimum is 42. The projected quotient therefore has squared minimum $14m$ in the $Q_m$ metric. This is a counterexample with a chosen rational weak line, compatible with the [diagonal torus result](ACTIVE_ERRATA.md#L51) because $Q_m$ mixes embeddings. [V L246–268](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L246-L268) reconstructs traces and the reduced Gram matrix.

### 1.5 S06 · Reciprocal cusp and the same-branch obstruction

**PROVED-FULL [theorem | independent_audit | class].** Take weight-two holomorphic cusp forms at prime level $N$ with Fricke eigenvalues $w_i=\pm1$. Write $\omega_i=2\pi i f_i(z)\,dz$, $F_i(x)=\int_\infty^x\omega_i$ and $J_{ij}(x)=\int_\infty^x F_i\omega_j$. For $x=u/q$, $q>1$, require $\gcd(q,Nu)=1$, and set $x'=k/q$ with $k\equiv-(Nu)^{-1}\bmod q$. For the path from 0 via infinity put $c_i=F_i(0)$, $L_i=F_i-c_i$ and $K_{ij}=J_{ij}-J_{ij}(0)-c_i L_j$. Then
$$
 K_{ij}(x)=w_iw_j K_{ji}(x')+c_jL_i(x)-c_iL_j(x).
$$
Indeed $\sigma=\left(\begin{smallmatrix}(1+Nku)/q&u\\Nk&q\end{smallmatrix}\right)\in\Gamma_0(N)$ and $W_N\sigma^{-1}$ sends $x+iy$ to $x'+i/(Nq^2y)$. Reversing the transformed path gives $F_i(x)=-w_i F_i(x')$, $J_{ij}(x)=w_iw_j J_{ji}(x')$. At 0 use $W_N$ itself. Thus $w_i c_i=-c_i$ and $J_{ij}(0)=w_iw_jJ_{ji}(0)$. Substitution proves the formula. Splitting at finite $y$ gives the replay's mixed term $-w_j F_i(x+iy)F_j(x'+i/(Nq^2y))$ by concatenation.

Shuffle gives $K_{ij}+K_{ji}=L_iL_j$. Genus one at level 11 leaves only $K_{ff}=L_f^2/2$. At level 37 take two independent holomorphic differentials. Their wedge on the curve vanishes, so the words are homotopy invariant. Concatenation changes $K_{ij}-K_{ji}$ by $2\det(L(\alpha),L(\beta))$ between $\alpha\beta$ and $\beta\alpha$ for based loops. Some such determinant is nonzero since a holomorphic differential with zero periods has a global primitive on a compact curve and vanishes. This proves a nonlinear class on loops. Integral group-ring representatives and their truncated logarithms (factor $1/2$) say nothing about rational denominators of complex periods.

**PROVED-FULL [counterexample | independent_audit | class].** At $p\nmid N$ the local cusp parameter branches have logarithmic scales $p$ and $p$ copies of $1/p$. Their first sum is $p+1$, their sum of squares $p^2+1/p$. On the repeated logarithmic letter, applying $(p+1-D_p)/p$ with both slots on the same branch leaves
$$
                    -\frac{(p-1)^2(p+1)}{p^2}\ne0 .
$$
That rules out this extension on the repeated tangent. The antisymmetric projection and the global primitive correspondence require separate tests. [V L269–294](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L269-L294) covers all sign pairs and $p=2,3,5$.

### 1.6 S11 · Local Euler data with a global pole

**PROVED-FULL [counterexample | independent_audit | class].** Set $a_{r^2}=(-1)^{\Omega(r)}r$ for $r\ge1$ with prime factors counted with multiplicity, and $a_n=0$ elsewhere. This is coprime multiplicative. Each generating factor is $1/(1+pX^2)$, giving trace zero, determinant $+p$, the Hecke recurrence and roots of modulus $\sqrt p$ for the Frobenius polynomial. The series $f=\sum a_nq^n=q(1+O(q))$ has integral Laurent inverse. One can assign scalar actions $T_n=a_n$ and the independent frame $I_2$. Nonetheless, initially for $\Re s>1$,
$$
 L(s)=\prod_p(1+p^{1-2s})^{-1}=\frac{\zeta(4s-2)}{\zeta(2s-1)}.
$$
At $3/4$ the numerator has a simple pole and $\zeta(1/2)<0$ by the positive alternating eta series. Nor can a continuous characteristic-zero rank-two $\ell$-adic representation unramified outside finitely many primes have these good traces. Chebotarev in finite quotients and continuity force trace zero at the identity, where it is 2. [V L373–397](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L373-L397) multiplies by $\zeta(2s-1)$ through 4096, recovering $r^2$ exactly at $r^4$ and zero elsewhere. These conclusions concern weak formal screens. See §4 for the actual ring-lift test.

### 1.7 S07 · A valid narrower matrix result

**PROVED-FULL [theorem | independent_audit | class].** For the scout's based matrices with block sum, tensor product and restrictions $A_F=P A_G Q$ by integral contractions (weighted sup norm on targets and $\ell^1$ on sources), let $a_i$ be the ordered nonzero Smith-factor valuations at a prime $p$. For every $q>0$, $\zeta_{p,q}=\sum_i p^{-q a_i}$ is normalized, additive and multiplicative by Smith decomposition over $\mathbb Z_p$ and pairwise addition of tensor exponents. For monotonicity pad with $+\infty$. Cauchy–Binet gives a sum of the first $k$ valuations for $F$ at least as large as for $G$. Thus $\sum_i(t-a_i)_+=\max_{k\ge0}(kt-\sum_{i\le k}a_i)$ is no larger for $F$. Integrate against $c^2e^{-ct}\,dt$ on $[0,\infty)$ for $c=q\log p$. Each term integrates to $e^{-ca_i}$. This repairs the convexity step for $q<1$.

With unit weights the rows $(2,2),(2,4)$ versus $(3,4),(2,4)$ give maximum entry 4, determinant 4 and identical support, yet exponents $(1,1)$ versus $(0,2)$ at 2. The gap is $(1-2^{-q})^2$. Appending $2I$ blocks preserves it. [V L295–317](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L295-L317) checks sizes 2–4 and their tensor products. This restricted result underlies the hunch in §3.

### 1.8 Exact replay record and mutation outcomes

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Final AWS run, Python 3.12.3, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0. The final checker exited 0 in 40.872 seconds. The initial run passed 26 controls. The revised run added two kernel tests. The counts below are for the revised run alone. Execute `python3 -B attacks/checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py` with the private collection present, or supply `--inputs DIR` as described in [V L1–61](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L1-L61). Only the six matching receipt files are needed. All three original scripts ran unchanged.

| Scout | Script SHA-256 | Reference stdout SHA-256 | Observed comparison |
|---|---|---|---|
| S06 | `421dc96f559fa560305cc784549f470b8c30a5cb8ca45522d7a20c57f2b1cf7e` | `9593fa8434519f3e412bd192e888705d1fc83c8181a68b2b3669464220d21e4e` | Byte match this run. Numerical interpretation in §2. |
| S08 | `cfb014154d053a927fe3b32dd7e9fcac7210dcbfd59be843fc4d16eafecafb3a` | `669c970a24a6dd323d97693907908793e7a61ec0e537c8d32be25a7bc6534373` | `--full`, all discrete fields match. Raw stdout `57f5aaa11c035398265d5083f22c51ac33f3fbe0374458660efa1547cb03fff1`. Timings excluded and LP hints tested within $10^{-8}$. |
| S12 | `6f5fc94479460d0e6b22e2606fbf89d6dff715fb48b5448ee88d03322ee759cb` | `fd82a94f799b5a230ff68ff33807d4e1b61c9868154f53be3f3b09ecf89ca718` | Byte match. Both pins were published with the answer. S06 and S08 use collection digests. |

* S08 recovered cap 2 and cap 3 for each synthetic rank 60, 90 and 120. The 79-variable 2D and 3D examples have minimum coordinate margins 242025 and 242702 over $15^{51}$ prefixes. The 33 and 1518 facet directions reach slacks $-117001,-9622492$ at cap 7 and zero at cap 8. In fact each column pairs to 1 with $(-1,1)$ or $(-1,-1,1)$, so $632>7\cdot79$ alone suffices. The 96-column projected halves have 85449 and 79181 sums with a hit. In the separate gap example $6x+9y+20z=7$, $(7/6,0,0)$ works over the reals and $(0,3,-1)$ works integrally. [V L318–345](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L318-L345) enumerates all 125 cap-2 triples and finds none. It also runs small Smith and Chvátal–Gomory checks separately. The attachment merely prints the split proof and diagonal index at code L466, 509–514.
* S12 reproduces six point counts over $\mathbb F_5$, companion blocks and 18 compatible degree-three jets modulo $5,25,125$. For the three Frey inputs the model discriminants $16(AB(A+B))^2$ are $82944,88510464,7627034435501297664$. At the origin $x=-y^2/(AB)+O(y^4)$, yielding second coefficients $78,13,99\bmod125$. [V L398–430](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L398-L430) checks these independently. Model radicals are insufficient for conductor equality. Several decoy values at code L198–215 are literals.

**28/28 positive controls accepted and 28/28 planted mutations rejected, zero survivors.** [V L42–48](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L42-L48) applies the same predicate to both inputs. A crash is a failure. These controls test the stated predicates, not the completeness of a research program.

| V function | Change tested | Rejections |
|---|---|---|
| `contacts` | wrong pole start, four labels at a single place | 2/2 |
| `period` | carry multiplier 2, previous coefficient index, reversed determinant | 3/3 |
| `mixing` and `phases` | kernel size 9, exponent 9 for the difference kernel, perturbed ordinates in each family, multiplier 4, use 4 as a multiple of 3 | 6/6 |
| `cubic` | cross term 202, squared quotient minimum 13 | 2/2 |
| `chen` | missing basepoint, opposite inverse, bad denominator, squared tangent lift | 4/4 |
| `smith` | substitute equal-determinant matrix with different Smith factors | 1/1 |
| `boxes` | cap 3 to 2, target 6 to 7 at cap 2, fractional input to strict witness test | 3/3 |
| `analytic` | zero commutator loss, full coset occupancy, raw simple coefficient under a double pole | 3/3 |
| `square_packet` | reverse $a_4$ and $a_{16}$ individually | 2/2 |
| `jets` | omit product convolution, allow non-strict determinant comparison | 2/2 |

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **S04 A · SKETCH [implication | unchecked | class].** To apply §1.1 to a geometric decomposition, bound the degree of a common field defining the CM action, both blocks and a rational isogeny to the fixed power. The finite action on $\mathrm{End}(A\times E)$ in L33–55 is a candidate. Supply an effective bound for the fixed adelic index and check the polarization and height transport over this field. First promotion test for the broader conclusion is an explicit descent with all field and model costs, even for one mixed pair. L5, 236–254 handle a dense point and stable height. The stronger simultaneous height assertions remain unaudited. Compare [the mixed-product question](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L477) and [the field-cost condition](../coach_reviews/review_03_gpt_20261212.md#L678).
* **S06 · NUMERIC [theorem | unchecked | finite_test].** At $u/q=1/13$, level 37, $k=7$, the replay gives $K_{ab}\simeq-0.314529682999+3.113121987394i$. The largest of eleven displayed residuals was $2.984\cdot10^{-14}$. [V L65–76](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L65-L76) compares all printed fields and enforces residuals below $10^{-10}$. The code uses the split itself, so this is a consistency test. Certified endpoint values would require interval control of truncation and roundoff including $q=39,40$, beyond code L179–185's $q\le31$. A global transfer additionally needs a projector tested on the antisymmetric cuspidal component and the actual Eisenstein and nodal decoys.
* **S07 · PARTIAL [implication | unchecked | class].** The scalar used in §1.7 is a function of the integer matrix. A bridge requires a map from actual marked lifts preserving allowed restrictions, sums, tensors and the original minimized height. First establish it on a pair with equal real lift price and unequal Smith values. The maximum entry in L34–37 is the norm of a specified map. It does not perform the minimization.
* **S09 · CONDITIONAL [implication | independent_audit | class].** With $d=1-\beta$, failure population $X^{1+a-o(1)}$, helper size $X^\lambda$, mixed-mean cost $\kappa d$ and lift cost $\theta$, **if** the proposed upper bound $X^{10d+\lambda(\kappa d+\theta-2\beta)+o(1)}$ holds, exponent comparison gives
$$
 \beta>\frac{9-a+\lambda(\kappa+\theta)}{10+\lambda(\kappa+2)}.
$$
For $(\kappa,\theta,\lambda)=(2,1,1)$ and the supplied $a=0.6770248941436581$, this is $0.8087839361\ldots$. [V L346–372](../checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py#L346-L372) checks the equality algebra. On the polar branch $\mathrm{ord}a_{\rm polar}=-k$ and nonvanishing of the six-dimensional helper forces $\mathrm{ord}b\ge k$ by entireness of its product with $a_{\rm polar}b$. Thus $\mathrm{ord}(V/U)\ge2k$. This supplies no quantitative lower bound for a moving probe. First demonstrate a shift-compatible lower bound for the actual probes. A sum over events then needs a signed mixed mean with the claimed conductor loss. No escape threshold moves.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **S07 · QUALIFIED-HUNCH [conjecture | unchecked | class].** Preserve the Smith spectrum alongside the real metric and multiplication tensor. At present D1 records a scalar divisibility depth, D2 has value 2 on the identity at every weight pair $(\epsilon,\epsilon^{-1})$, D3 has rank one for every sign row, and D4 and D5 proxies lose algebra type. The map $[1]\mapsto[1\ 1]$ is allowed by column copying, so raw support cardinality fails monotonicity.
* **S09 · QUALIFIED-HUNCH [conjecture | unchecked | class].** Try signed residues of $V/U=b/a_{\rm polar}$ with the same moving probes on an entire shift orbit. The next obstruction is the probe Gram matrix in §4. Simply adding translates can cost the very gain being sought.
* **S06 · HUNCH [conjecture | unchecked | class].** A centered two-letter correspondence could preserve the determinant on level-37 loops while killing the repeated tangent. Measure those two actions before estimating heights.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### Five three-line discard cards

**S01 · SCOUT-DISCARDED** [implication | refuted | class] — Infer bounded integral descent on $H^\perp/H$ from the Gaussian off-diagonal residue (L5–49, 218–297).<br>
**Barrier.** A congruence was turned into an exact matrix. In two hyperbolic planes killing one or both isotropic generators leaves a plane or zero. The prompt also mixes two starts. The [actual poles](../coach_reviews/review_03_gpt_20261212.md#L118-L138) give final contact 6 and zero rounding gain.<br>
**Revisit.** Exhibit a lift on the actual filtered quotient for both orientations, including the $2\log R$ denominator cost and a global saturation calculation.

**S03 · SCOUT-DISCARDED** [implication | refuted | instance] — Certify four separated runs in one retained cell at 17 and identify the SC3 determinant with $I_m(L_2)$ (L9–75, 99–165, 215).<br>
**Barrier.** Four different primes above 17 give a permutation, one vanishing label each. No common *scaled diameter and residue test* *(private archive)* was exhibited. Relative discriminants differ by twice the index length only after fixing the two orders.<br>
**Revisit.** Supply the joint retained labels, widths and gains in one cell, or compare explicit order bases at 2 and 3 and the two metrics at infinity.

**S08 · SCOUT-DISCARDED** [implication | unchecked | class] — Use correlated projections and integer splits to decide level 330 cap 7 or restricted 53130 cap 2 (L90–107, 216–241, 306–323).<br>
**Barrier.** Only synthetic cuts ran. Every projected facet lifts to a scalar multiplier. The planted cases collapse to $632>553$, and an unsaturated search can remove valid points. The [existing benchmark bounds](ACTIVE_ERRATA.md#L53) are unchanged by this replay.<br>
**Revisit.** Give a witness verified on every original row, a strict rational separator, or an exhaustive integer split in the actual saturated coordinates with response normalization fixed.

**S10 · SCOUT-DISCARDED** [implication | refuted | class] — Gain cancellation from signed prime-power means or unweighted $p^kr^2$ polar mass (L75–216).<br>
**Barrier.** [R11 L15–38, 67–90](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L15-L90) already gives the constant mean and one-row minimum $|C_p|^2q^{2-4\beta}$. With $p,k$ fixed and asymptotically nonzero local factor, the corresponding $r^{4-8\beta}$ series over good primes converges above $5/8$. Free scalar functional equations do not supply common twists.<br>
**Revisit.** Prove joint arithmetic constraints on the full Laurent coefficients and a weighted analytic upper bound below the compulsory multi-numerator mass.

**S12 · SCOUT-DISCARDED** [implication | refuted | instance] — Use a slope penalty in the determinant test to exclude diagonal decoys and force a new arithmetic relation (L169–228, 325–344, 360–372).<br>
**Barrier.** Exterior Cauchy already forces vanishing for $M_{\rm loc}>B_\infty$. The extra factor $\mathsf A^{r/2}\ge1$ raises the requirement. With $G=\mathrm{diag}(4,1/4)$, $S=e_1$, $\Lambda=e_2^T$, one has $B_\infty=4,\mathsf A=4$ and $25>8$, yet $\Lambda S$ was zero to begin with.<br>
**Revisit.** Construct a cofinal family with a conductor-derived strict margin and show that its rank loss yields an independently specified nontrivial relation.

### Proposed errata for the coordinating ledger

These are proposals only. Each row identifies the correction and its scope. The tracked ledger was left untouched.

| Source | Claim or shortcut | Verdict | Replacement or test | Evidence |
|---|---|---|---|---|
| S01 L88–125 | Apply $c=r^{16}+16$ unchanged to the depth-three witnesses | GUARD | For $B=R^{16}$ take $c=R^{32}+16$. At $(R,p)=(13,3),(47,5),(675,7),(3675,13)$, $v_p(1-32/c)$ changes from $(1,1,0,0)$ to $(3,3,3,3)$ when the start is corrected. | V L124–138, [pole convention](../coach_reviews/review_03_gpt_20261212.md#L118-L136) |
| S02 L26–44, 59–90 | Unconditional summed unit equality and a single branch $N=r^{16}-16$ | ERRATUM | Retain $v_p(U)$ at exceptional primes, e.g. $U=5,a=5,b=1$. [Branch $N$](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L150) is one of $r^8\pm4$. Their product has both supports. At $r=7$ the 3-orders are 3 and 0. | V L135–136 |
| S03 L215 | Four separate signatures refute a same-cell bound | UNSUPPORTED | The signatures are singletons at different places. The occupancy question survives. | V L131–134, *width test* *(private archive)* |
| S04 L136–144, 583 | $\deg\psi\le\Omega$ makes $\Omega\Lambda$ an annihilator, or the half-phase defeats every fixed multiple | ERRATUM | Use $(\deg\psi)\Lambda$ before bounding size, or §1.1. An order-3 element survives $4\cdot2$. Doubling a half-phase gives zero. | V L190–244 |
| S06 L24–28 | $\gcd(u,qN)=1$ suffices | ERRATUM | Require $\gcd(q,Nu)=1$. With $N=q=11,u=1$ the inverse fails. The attachment already tests the correct condition. | S06 code L107–109, V L285–286 |
| S07 L178, 434 | Convexity of $x^q$ for $0<q<1$ and equivalence of $[p]$ and $[1]$ on localization | GUARD | Use §1.7. Division by $p$ can break Smith monotonicity, but the reverse restriction still violates the real norm bound $p>1$. | S07 L94–107, V L295–317 |
| S08 code L99–107, 244–259 | Unguarded use as a general verifier | GUARD | The helper converts $3/2$ to 1 on $M=b=[1]$, cap 1. For generator $(1,0)$, target $(2,0)$ and cap 1, perpendicular slack is zero outside the segment. Validate integrality and reduce rank first, as L107 of the answer requires. | V L318–345 |
| S09 L103, 267–280, 407, 437 | No deterministic gain for $N\ge D$ and leakage only at window edges | REFUTED | At $q=23,r=11,D=2,N=4$ each occupied sign coset has one hit. A signed probe on a full orbit gives $-43/48<5/12$ with no boundary. | V L346–361, proof below |
| S10 L40–58, 242 | Treat a single raw coefficient or a unit value as preserving the whole principal part | GUARD | Use the [negative additive sign and full germ](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L15-L31). For $t=s-\rho$, $q^{2t}t^{-2}$ contributes $2\log q$ at $t^{-1}$. A multiplier equal to 1 at the pole only guarantees the leading term. | V L361–370 |
| S11 L243–254, 417–423 | A formal Laurent inverse suffices for the stronger ring test | GUARD | $\mathbb C[f,f^{-1}]$ contains nonconstant regular $f$, and the principal part $q^{-1}$ pairs with $a_1=1$. Both conditions of the [ring-lift definition](../coach_reviews/review_02_fable_20261212.md#L122) fail for this proposed ring. | §1.6, V L373–397 |
| S12 L76–97, 325–344 | Same-degree multiplicativity, a complete decoy pass and two unrelated Eisenstein decoys | ERRATUM | Products use degree $n+n'$ with compatible trivializations. The diagonal example passes the sign test. A zero divisor tests one choice of multiplication. For $z=1-\prod(1-q^d)$ use $qz'/(1-z)=\sum\sigma_1(n)q^n$. | [Log derivative](carbon_w20_seat2_origin_of_sign_metric_coupling_and_rigidity.md#L99), V L398–430 |

**S09 checks [counterexample | independent_audit | instance].** On a length-three cyclic orbit write $P_j=\langle (1,-1/8,-1/8),S^j(1,2,2)\rangle$. Then $P_0=1/2$, $P_{\pm1}=13/8$. In the abstract split-helper polynomial take $\ell=3$, $3^\beta=2$ real. The tested expression $P_0(4P_0-P_1-\tfrac43P_{-1})=-43/48$ falls below $(4-1-\tfrac43)P_0^2=5/12$. This refutes an inference from full-vector unitarity for arbitrary projections. It makes no assertion that these are actual theta weights or that 3 splits in any specified field.

For one coset of a subgroup of size $D$ modulo prime $q$, let $M$ be the number of hits in $[1,N]$. The $M^2$ ordered products lie in one product coset, hence occupy at most $D(1+\lfloor N^2/q\rfloor)$ integers, each with multiplicity at most $\max_{j\le N^2}\tau(j)$. For $N\le\sqrt q$, $M\le D^{1/2}q^{o(1)}$ by the divisor bound, useful even for $N\ge D$ when $D$ has polynomial size. Orthogonality gives the optimal one-coset quadratic constant $rM_{\max}$ by concentrating aligned coefficients in a fullest bin. For the sign subgroup above it is 11 instead of 22. This short-range correction gives no saving at the proposed long detector length.

**S12 checks [counterexample | independent_audit | instance].** Realize the card on $\mathbb P^1_{\mathbb Z}$ with $\mathcal O(1)$, basis $(1,t)$, normalized circular measure at $|t|=1/4$ and a scaled Fubini–Study metric giving squared norm 4 to the first basis vector on that circle. Orthogonality gives the stated Gram matrix and shortest squared length $1/4$. The primitive arc at zero and linear coefficient functional give $[t]1=0$ modulo every power of 5. Both maps have rank one. The determinant implication itself is valid for positive definite $G$, with the strict sign essential by $S=\mathrm{diag}(1,5)$, $\Lambda=G=I$, $M_{\rm loc}=5$. An arbitrary probability measure can give a singular Gram form, so require nondegeneracy before inverting it.

## 5. DO-NOT-REDO & KILL CRITERIA

* IF residue data do not specify a filtered quotient or one common retained cell THEN stop before comparing global indices or counting runs.
* IF the determinant payment is just a monomial in the known gap THEN stop the radical claim. A new test must distinguish squarefull excess.
* IF mixed descent only gives a geometric isogeny THEN establish the field of definition before using §1.1. IF the family changes the fixed elliptic curve THEN reprice its adelic index.
* IF the weak line is selected by the test itself THEN do not infer transversality of an external lattice. IF weights or multiplication are forgotten THEN stop the five-decoy claim.
* IF the repeated logarithmic letter survives THEN retire that same-branch lift. IF a proposed Laurent ring contains a nonconstant regular series THEN reject that ring.
* IF a projected feasible point has no lift in the original lattice THEN stop at projected feasibility. IF the mass bound allows the known one-row optimum THEN seek joint numerator constraints.
* IF the proposed loss ignores interior shifts THEN test the signed three-cycle first. IF vanishing can be built into the jet pairing THEN require a nonvacuity witness before counting it.

**Seal convention.** For both Markdown files replace only the report and inbox digest slots in the final record by 64 zeros before hashing each UTF-8 file. The verifier digest is literal. The handback supplies all three ordinary file hashes.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] Exact dyadic denominators at every index of the specified cusp ratio and corrected prime-level depth-two Fricke reversal. [counterexample | independent_audit | class] Adverse phases at exponents 3 and 5 for every integer t >= 2, cubic alignment for every m >= 2 and the square-supported pole. [implication | unchecked | class] Abelian-action torsion in a K-isogenous power of dimension m has size at most (dI)^(4m) under section 1.1."
  open_assumptions: "Effective common-field and height transport, certified period numerics, genuine saturated benchmark inputs and a signed shift-compatible mean remain open."
  hunches: "S07 retain real metric and multiplication alongside Smith data. S09 try whole shift orbits. S06 test a centered two-letter correspondence."
  refuted: "Arbitrary projected shifts need more than endpoint leakage. The diagonal decoy passes the determinant test. Same-branch Hecke averaging leaves the repeated logarithmic letter."
  do_not_redo: "IF only one Gauss row, four separate places, an unlifted projection or a known zero pairing is supplied THEN stop the corresponding global claim."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — exact denominator law, scoped counterexamples and a mixed-kernel bound awaiting independent review."
  audit_needed: "Independently check the S04 adelic difference argument in section 1.1 before reuse and the descent assumptions in section 2."
  next_attack: "Apply the mixed-kernel estimate to a prescribed elliptic power and one CM block over an explicitly bounded common field, tracking the model costs."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_56pro_scouts_s01_s12_cherrypick_triage.md 38641e2a57954d6266e51ffd7f7a4c61de1619f4af772b0009e25e1532b6f47c"
    verifier: "attacks/checks/astra63_w20_56pro_scouts_s01_s12_triage_check.py 0c720814290196f9376d7fc36b3d8a2349069760e51477c517cbad64fbb0c983"
    inbox: "wiki/inbox/20261213-015928_astra63-w20_56pro-scouts-s01-s12-triage_ebc8.md 0badd38db3ae2e3816442c2ee093500b9dbdc27377ca1ec52a0bdf9cbb07dd1d"
```
