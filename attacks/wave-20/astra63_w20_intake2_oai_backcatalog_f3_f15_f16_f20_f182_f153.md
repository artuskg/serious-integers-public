# Wave 20 · Intake 2 · Which back-catalog arguments reach the archive?

**Decision on 13 December 2026.** No additional whole file follows from the six transfers. All 41 statements remain in the inventory. **Gate C stays 0/6.** The best direct progress on row 27 is a power saving for a class of coercive polynomials and an extension of the sieve to algebraic shifts. The sharpest finite obstruction is on the Artin side. Every three-point test can pass while the degree-37 order is negative. Two explicit four-point forms suffice if their sign can be proved arithmetically.

[Carbon's queue and KC-SYMQ-1](carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md#L46-L58) · [archive map, §P and §S](astra63_w20_41file_archive_closure_map_and_standalone.md) · [replay and complete blob register](../checks/astra63_w20_intake2_oai_backcatalog_check.py#L24-L154)

## 1. LOAD-BEARING PROVED

### 1.0 Evidence and reproducibility [theorem | independent_audit | finite_test]

**EXACT-COMPUTED.** Six parallel assignments completed. The executed model and recorded effort option for each were as follows. The last columns count passing assertions including positive controls, then rejected mutations. Each mutant had to fail the same predicate its control passed. All 74 mutations were rejected.

| Seat | Scope | Executed model | reasoningEffort | Verifier function | Checks | Rejected |
|---|---|---|---|---|---:|---:|
| 1 | F15 | `gpt-6.3-astra` | `max` | `quartic` | 146 | 13/13 |
| 2 | F3 | `gpt-6.3-astra` | `max` | `siegel` | 71 | 12/12 |
| 3 | F16 | `gpt-6.3-astra` | `max` | `heights` | 512 | 11/11 |
| 4 | F20 | `gpt-6.3-astra` | `max` | `powerfree` | 75 | 12/12 |
| 5 | F182 | `gpt-6.3-astra` | `max` | `folding` and `a5` | 2,000 | 16/16 |
| 6 | F382, F153, F32 guard | `gpt-6.3-astra` | `max` | `logs` | 330 | 10/10 |

* Public [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) commit `0a7d702ba75db81ba09de7600adeefcd637588c1` has tree `af2469e86b22f8630945633eb306d60c2b5c0575`. A bare shallow fetch in the assigned fresh AWS directory supplied the objects. The checker hashes the commit, 91 trees and 3,330 distinct file paths including the 112 explicit pins and both complete F3 solution directories. `PUBLIC` gives full Git SHA-1s for every short public citation below. Names and line numbers refer to that exact revision. Comparator templates contain `sorry`. Their JSON files name separate solution modules. The checks are on bytes, declarations, formulas and examples. No Lean kernel replay, no `.lake` build, no execution of upstream programs.
* Local comparison uses `b3ee1a5dca0e0d38dbe7b5efe60a4c5149b4b740`, the six `NOTES` pins, and the *original tar* *(private archive)* SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Its 41 regular members total 314,896 bytes. Reconstructed tree `8c3d5478ea29beb686fda26c93088e09b2f1e045` matches the commit and all working copies byte for byte. Comparisons use this snapshot even as the shared branch advances.
* For AWS replay put the verifier and `statements_only.tar` alongside `math.git`. Run `python3 -B astra63_w20_intake2_oai_backcatalog_check.py --state checks --fresh --verbose`. Use `--fetch` on a new public mirror. Omit `--fresh` to resume. Every run revalidates sources, and a receipt is reusable only for the same script hash and the expected result digest. The fresh execution and six-suite resume both passed, 3,134 checks and 74 rejections. Locally use `--project . --project-only --records REPORT INBOX` from the repository root, with those two relative paths. Both Markdown digests zero the report and inbox slots together, preserving the verifier's literal digest. The checker also prints the three ordinary file hashes.

**Scope.** Independent audit below covers the stated deductions from named premises. It does not confer acceptance on a whole imported manuscript. Longer proposals lacking that review are isolated in §2.

### 1.1 F15 · denominator and discriminant [theorem | independent_audit | class]

`CONTENTS.md` 411–438, `lean/docs/015.md` 7–15 and `DukePrimeDegree/MainUnconditional.lean` 58–95 separate three settings. Lean covers totally real prime degree at least five, including lattice types. The October 5 quartic paper treats complete, volume-weighted, all-sign packets of invertible ideal classes of arbitrary orders in primitive totally real fields. The sextic theorem uses maximal orders. The requested estimate is **quartic Lemma 7.2 (7.3), p. 48**, `additive.tex` 80–155 (`db026e4b`). Proposition 3.1 and Lemma 3.2 concern ordinary vectors and local mass.

Let $D=|\operatorname{disc}K|$, $q=[\mathcal O_K:\mathcal O]$, $X=q\sqrt D$. The cubic resolvent $F$ acts by scalars on the three opposite-pair planes of $\bigwedge^2 K$. Write $R=R_F$ for its integers and $C=C_F$ for the stabilizer order of $\bigwedge^2\mathcal O$ (`exterior.tex` 56–83, 805–919, `9de89337`). For each integral denominator ideal $\mathfrak h_p$ in the paper's set $S$ define
$$
 H_p=[R_p:\mathfrak h_p],\quad M_p=C_p\cap\mathfrak h_p,\quad
 p^{g_p}=[\mathfrak h_p:M_p],\qquad H=\prod H_p,\quad G_0=\prod p^{g_p},\quad I=[R:C].
$$
Since $S$ includes every prime of the index, the two factorizations of $[R_p:M_p]$ give
$$
 \frac I{G_0}=\prod_p[R_p:C_p+\mathfrak h_p]=
 \frac H{\prod_p[C_p:M_p]},\qquad
 \boxed{G_0\le I\le G_0H^{2/3}\le HG_0}.
$$
Indeed $C_p$ contains the scalars. Their image modulo the ideal has size $p^{k_p}$ with $k_p=\max_{\mathfrak p\mid p}\lceil h_{\mathfrak p}/e_{\mathfrak p}\rceil$ for ideal exponents $h_{\mathfrak p}$. Thus $v_p(H_p)=\sum f_{\mathfrak p}h_{\mathfrak p}\le3k_p$. This proves the strengthened bound without a large-$X$ hypothesis, also for étale cubic orders. $G_0$ varies with the shell. It is neither the quartic index $q$ nor a fixed conductor.

**Scale proof.** In the integral basis of $\mathcal O$ let $c$ be the gcd of the determinants $[1,x,y,xy]$ for $x,y\in\mathcal O$. It is positive by taking a generator and its square. In split coordinates put $\phi(x)=(x_1x_2+x_3x_4,x_1x_3+x_2x_4,x_1x_4+x_2x_3)$. Then
$$
 \det(1,\phi(x),\phi(y))=-\det(1,x,y,xy),\qquad
 c^3\mid q,\qquad \sqrt{\operatorname{disc}C}=X/(ce),\quad e\in\{1,2,4\}.
$$
The checker expands both sides as integer polynomials, including all 24 signed monomials. To prove the divisibility, use a basis $1,e_1,e_2,e_3$ and work modulo $c$ on the nonscalar coordinates of multiplication. Testing distinct $e_i,e_j$ puts the product in their span. Testing $e_i+e_k,e_j$ makes its $i$ coefficient depend only on $j$. Subtract that scalar from $e_j$ for each $j$, killing all mixed products modulo scalars. Tests $e_i+e_j,e_i$ for both choices of $j$ leave each square in its own direction. The test $e_i+e_j,e_i+e_k$ kills that coordinate too. These changes preserve determinants. Write $e_ie_j=a_{ij}+c\sum b_{ijk}e_k$. In $(e_ie_j)e_k=e_i(e_je_k)$ compare the $k$ coefficient for $k\ne i$ modulo $c^2$, obtaining $c^2\mid a_{ij}$. Hence $\mathcal O'=\mathbb Z+\sum\mathbb Z e_i/c$ is an order of index $q/c^3$ in the maximal order. Its determinant gcd is one by scaling the last three columns by $c,c,c^2$ and the lattice by $c^3$.

The lattice $L'=\mathbb Z+\langle\phi(y):y\in\mathcal O'\rangle_\mathbb Z$ has covolume $X/c^3$ by the determinant identity and the gcd of the minors modulo the primitive scalar line. Set $L_0=\mathbb Z+cL'$. The action of $\phi(y)$ on $\bigwedge^2\mathcal O'$ is $\bigwedge^2 m_y$ plus its adjoint for the unimodular wedge pairing. The inclusions $c^2\bigwedge^2\mathcal O'\subset\bigwedge^2\mathcal O\subset c\bigwedge^2\mathcal O'$ give $L_0\subset C$. Conversely for $a\in C$, the integral pairing of $\rho(a)(1\wedge cy)$ with $1\wedge cy$ gives $\pm2\det(1,a,\phi(cy))/X\in\mathbb Z$ by the signed product map. Since $\phi(cy)=c^2\phi(y)$ this is the determinant pairing of $2a,c\phi(y)$ divided by $X/c$. That pairing is unimodular on $L_0/\mathbb Z$. The scalar discrepancy is rational and integral, so $2C\subset L_0$. The quotient has at most two binary generators. This proves the displayed scale with the dyadic loss retained.

**Sharp example.** $x^4-4x^2+x+1$ changes sign successively at $-3,-2,0,1,2$. Neither it nor its resolvent $y^3+4y^2-4y-17$ has a rational root. The resolvent excludes a quadratic splitting. Both discriminants equal $1957=19\cdot103$ and are squarefree. The orders generated by these roots are maximal. For $\mathbb Z+7\mathcal O_K$ the determinant content is seven by scaling, so $q=343$ and $I=49$ by the scale and integrality of $I$. The index and the inclusion $L_0\subset C$ give $C=\mathbb Z+7R$. Taking $\mathfrak h_7=7R_7$ and the other ideals integral units gives $G_0=1,H=343$, attaining $2/3$.

**Effective part [implication | independent_audit | class].** For the real box avoiding trace zero let $B=\max(1,\sup_\Omega|z_1z_2z_3|)$, $A=|m|\prod_{p\le p_0}p$, with $m\ne0$ and the fixed bad-prime cutoff of `exterior.tex` 244–246. Given these data the following suffices for the **finite expansion** $H\le X^{371}$.
$$
 H\le B\,30^{12}A^3 X^9,\qquad X_0=\max\{1,(B\,30^{12}A^3)^{1/362}\}.
$$
In `local-fourier.tex` 247–301, 504–536 (`247d4d39`), take $N=g_p+4\iota_p$ with $\iota_p=1_{p\le5}$ whenever $g_p>0$ or $p\le5$. For $t\in p^N\mathfrak h_p^{-1}$ and the shifted inverse $\beta\in p^{-\iota_p}\mathfrak h_p$, translation preserves the shell and $1+t\beta$ is a square by Hensel, including $1+8R_2$. The inverse changes by $-t\beta^2/(1+t\beta)\in p^{N-2\iota_p}\mathfrak h_p\subset2C_p$, since $p^{g_p}$ kills $\mathfrak h_p/M_p$. Thus phase, norm and inverse integral are unchanged. The annihilator is $p^{-N}\mathfrak h_p\mathfrak d_p^{-1}$. Keep the original boundary estimate at other primes. Taking the nonzero field norm in `additive.tex` 157–223 costs $\prod p^{3N}\le30^{12}G_0^3$ and $T_\partial\le(ADq)^3\le A^3 X^6$. Finally $D_FG_0^3\le D_F I^3\le X^3$ by the scale. The printed argument uses $4(g_p+1)$, $G_0^{24}$ and $28+24\cdot14+6=370$ before absorption. The new threshold still requires a supplied $p_0$ and box bound. It gives no modulus for the full equidistribution limit.

### 1.2 A different row 09 reduction [equivalence | independent_audit | class]

For even $m>0$ set $S=\{p:p\mid m\}$ and sum over **embedded** cubic fields $F$ unramified outside $S$, of any signature. Write $t_p$ for the number of primes above $p$, $h_{2,S}=|\mathrm{Cl}(\mathcal O_{F,S})[2]|$, $T(m)=\sum_F|\mathrm{Cl}(F)[2]|$. If $P_4(m)$ counts primitive embedded quartics with that support, then
$$
 P_4(m)=\frac43\sum_F\left(2^{r_1+r_2-1+\sum_{p\in S}(t_p-1)}h_{2,S}-1\right),\qquad
 \frac43 T(m)\le P_4(m)\le\frac{16}3\,4^{|S|}T(m).
$$
This argument uses Kummer theory independently of equidistribution. The even-sign module $V\subset\mathbb F_2^3$ has $V\rtimes S_3=S_4$ acting affinely on four points. For a fixed labeled cubic action with image $R=C_3$ or $S_3$, lifts modulo translations are $H^1(G_\mathbb Q,V)$. Split the permutation module into scalars and $V$. Shapiro and Kummer identify the allowed lifts with the norm kernel on virtual $S$-units modulo squares. At odd unramified places the local condition is even valuation. Halving the outside divisor gives quotient $\mathrm{Cl}(\mathcal O_{F,S})[2]$ over the $S$-units modulo squares. Norm splits on rational classes, removing $1+|S|$ dimensions from the unit contribution $r_1+r_2+\sum t_p$. This gives the displayed summand before removal of zero.

Averaging over the normal $C_3$ and $V^{C_3}=0$ give $H^1(R,V)=0$. Each nonzero class therefore contains all translations in its image by irreducibility, giving $A_4$ or $S_4$. The remaining centralizer in $S_3$ is trivial for nonnormal cubics and acts freely in triples on nonzero lifts for cyclic cubics, by restriction to the kernel of the cubic action. There are respectively three or one embedded cubic conjugates. Each quartic supplies four distinct embedded conjugates by self-normalizing stabilizers. This gives $4/3$ in both cases. Localizing loses at most $\sum(t_p-1)$ dimensions modulo two, since $(p)$ gives a relation with at least one odd coefficient by the odd field degree. This proves the inequalities, using $r_1+r_2-1\ge1$.

For imprimitive quartics choose a quadratic subfield in at most $2^{1+s}$ ways with $s=\omega(2m)$. The same virtual-unit count over it costs at most $2^{2+2s}|\mathrm{Cl}(k)[2]|\le2^{2+3s}$ by quadratic genus theory. So $U_4(m)\le8\cdot16^s+(16/3)4^sT(2m)$ for all $m$. The subpower question at free constants is exactly that for $T$ on even arguments. For the [actual constants](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L140), if $T(n)\le A(t)n^{1/(t+1)}$, $t=2g+1$, it suffices that $2(8+16A(t)/3)\,16^{16^{2(g+1)}}\le C(4,g)$, by splitting primes at $16^{2(g+1)}$. This is a target for a missing torsion estimate. For example $\mathbb Q(\zeta_7)^+$ has class number one by Minkowski, 2 inert and 7 totally ramified. At $S=\{2,7\}$ its three nonzero lifts yield four embedded fields. Counting them as nonnormal cubics would give twelve.

### 1.3 F3 · two independent extractions [implication | independent_audit | class]

**Exact quantifiers.** `lean/ComparatorChallenges/SiegelZeros.lean` 8–26 (`8bab3f83`) asks for one $c>0$ for all primitive nonprincipal real characters of conductor $q\ge3$ and real zeros $0<\beta<1$. It lists two endpoints, the second packaging the hypotheses as a conjunction. `003.md` 10–25 says both parities and gives no number. `QuasiRiemannHypothesis.lean` 5–7 is the zeta statement. **DirichletSevenEighths** 8–12 and `DirichletL/Nonvanishing.lean` 17–31 (`46c67f40`) exclude all zeros with real part strictly greater than $7/8$, all positive moduli and characters, except the principal pole. Thus the latter assertion implies
$$
 (1-\beta)\log q\ \ge\ (\log q)/8\ \ge\ (\log3)/8.
$$
Equality at $7/8$ is allowed. The Hecke solution (`4fb158e2` 13–41) is for finite-order characters over $\mathbb Q(\sqrt{-3})$.

**Dependency audit [theorem | independent_audit | instance].** The September 30 proof (`268c4e32` 106–318, 463–519, 6715–6775, 16436–16463) compares reflected completed cubic-theta sums to Poisson expansions. A principal-row Mellin signal detects the reciprocal of a finite-Euler-factor-deleted Hecke function. A common exponent saving continues the target reciprocals left of the putative supremum. The two stages use $s-2/3$ then $s-11/16$, giving $11/12$ then $7/8$. The latter needs prime compensation, unequal scales and extra moments, assembled at `FinalAssemblyUnconditional.lean` 15–44. Individual starting thresholds may vary, the exponent saving cannot. Norm pullback factors into $\chi,\chi\chi_{-3}$ away from $3q$. Deleted factors are nonzero in positive real part. The exceptional pole at one needs the separate $L(1,\chi_{-3})=\pi/(3\sqrt3)$ treatment.

The October 1 proof (`7e41c77c` 181–244, 252–430, 451–719) instead uses a biquadratic interpolation determinant. In the Lean tree `Main.lean` (`8d91d7cb`) imports `Conclusions/Theorem` and `Characters/DirichletRealZeroBoundProof`. The isolated Bézout and geometric boundary modules (`e4c66c85` 346–365, `1e0167a3` 18–46) and the invariant-jet, greedy and uniform bounds (`0eb0d8c8` 471–510, `b0f1a858` 19–161, `c1b737e9` 30–89) implement the geometry and estimate chain. `UnconditionalPrimeBias` 13–67 retains the adverse real zero. The TeX spanning argument uses a nearest supporting face, affine coordinates and three univariate Lagrange factors. The Lean multiplicity machinery reaches a similar output by different intermediate steps.

The static OAI import closures have 2,924 Dirichlet, 2,925 Hecke and 306 Siegel modules. The last is disjoint from the first two. The checker scanned all 3,232 files in the two directories for line-leading proof shortcuts and for `Guo` or `2610.30476`. The two dated papers also have no such citation. Both arguments predate [Guo v1](https://arxiv.org/abs/2610.30476), 21 October, whose PDF SHA-256 is `f3058ae2a77e5c8e277cf90ed0faf8f745b8b638442b3439dfbf230e93e47a7e` per the separate seat check. [Local `3b65a17` §1.2](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53) (blob `6278c8af`) expressly adapts Guo's largest inert prime, quadratic Frobenius graph and ordinary derivatives. The pinned F3 routes are independent of that adaptation in the examined sources. This is a source-dependency finding, with no claim about every external library or the full Guo appendix.

**Direct finite constants.** Assuming the October paper's interpolation lemma and the classical completed logarithmic derivative identity, even the determinant route alone gives $c=1/2304$. Write $L=\log q$, $\delta=(1-\beta)L$, $d$ the squarefree radicand. For $d\ne2$ take $a=\sqrt d,b=\sqrt2$, $\sigma,\tau$ flipping $a,b$ respectively. The four coordinates in the kernel vector $(ab,b,-a,-1)$ are rationally independent. On $[0,N)^4\cap\mathbb Z^4$ evaluate monomials in $\theta=n_1+n_2a+n_3b+n_4ab,\sigma\theta,\sigma\tau\theta$. Choose
$$
 H=2^{30},\quad N=q^{192},\quad U=q^{256}=N^{4/3},\quad M=N^4=U^3.
$$
The side bounds $32U(H^{2/3},H^{-1/3},H^{-1/3})$ are all at least $32N$. After floors and the $3(N-1)$ interpolation cost the product exceeds $4096N^4>(4N-3)^4$. Select the first $M$ independent rows in increasing weight $\alpha_1+H(\alpha_2+\alpha_3)$. All selected weights are $\le96H^{2/3}U$. For each first coordinate at most $Q=97^2H^{-2/3}U^2$ rows occur and $M\ge2Q$. Summing the cheapest possible first coordinates gives $S_1\ge M^2/(4Q)>27MU$. The remaining exponent sum satisfies $S_2/S_1\le192\cdot37636/H<.007$.

At each $H<p\le U$ with $\chi(p)=-1$, Frobenius on $\mathbb Z[a,b]/p$ sends $\theta$ to $g\theta$ for $g=\sigma$ or $\sigma\tau$ according to $(2/p)$. Replace $\theta^{pk+r}$ by $\theta^r(\theta^p-g\theta)^k$. Every other row in the expansion drops weight by a positive multiple of $p-H$. The greedy triangular transformation preserves the **same** determinant over the field. Its new integral entries give divisibility by $p^{\sum\lfloor\alpha_1/p\rfloor}$ before taking norm. All four embeddings cost $\le8N\sqrt q$ per degree. With $\vartheta(U)\le3U$, Hadamard and the floors give inert mass
$$
 I_-=\sum_{\substack{H<p\le U\\ \chi(p)=-1}}\frac{\log p}{p}
 \le (1+S_2/S_1)(192.5L+\log8)
    +\frac{3MU+(M/2)\log M}{S_1}<196L .
$$
Indeed the fraction is $<1/6$, $\log3>13/12$ and $\log2<.7$. The central-binomial dyadic bound gives $\vartheta(t)\le4t\log2$. Comparing $\log(t!)$ to its prime factorization gives $\log t-5\le\sum_{p\le t}\log p/p\le\log t+3$ for integral $t\ge2$ (floor loss $\le\vartheta(t)$, higher powers $\le t\sum_{n\ge2}\log n/[n(n-1)]<4t$). Removing the ramified cost at most $L$ leaves split mass $S_+>59L-8-30\log2>32L$.

At $s=1+2/\log U$ the gamma term after subtracting $\tfrac12\log\pi$ is negative for both parities. The unimodal integral-plus-maximum bound on $\sum\log n/n^s$ divided by $\zeta(s)\ge1/(s-1)$ gives $-\zeta'/\zeta\le1/(s-1)+1$. Drop all other nonnegative zero terms and use the nonnegative Euler sum. Then
$$
 (64/e^2)L<2e^{-2} S_+\le L/2+1+16384\delta L .
$$
For $\delta\le1/2304$ this would imply $64/e^2<155/18$, impossible by the rational series bound on $e$ in `siegel`. For $d=2$ the conductor-eight blocks have signs $+,-,-,+$ on odd residues. Strict convexity of $x^{-\beta}$ makes each block positive. No unpriced finite range remains. This extraction bypasses the paper's limiting sequence. Its awkward exceptional field cannot silently be inserted in the four-dimensional basis.

### 1.4 F16 · two geometric estimates [implication | independent_audit | class]

`CONTENTS.md` 445–481 lists four papers. The prime-argument title in the request is treated in §1.6 under F182. For abelian Zilber–Pink use `The-Abelian-Zilber-Pink-Conjecture`, especially `03-tangent` 410–515, `06-arithmetic` 20–208 and 211–405 (`5e3f826e`). Let $Z=Z_0\times Q$ have positive-dimensional fixed low factor, block dimensions $d_\ell$, $d=\dim Z$, $r=\dim\mathcal A+1$, $X=Z^r$, $u=rd$. Scale the blocks of the map by $b_0=M$, $b_\ell\sim M/\sqrt{H_\ell}$. For outputs $y_a$ use $(y_a)_a$ and $(y_{a+1}-y_a)_{a<r}$. Pull back the product canonical bundle by these maps to $\bar D_1,\bar D_2$. In the paper's bounded-degree, converging-map setup the probabilities on $Z_0^r$ are
$$
 \mu_{j,v}=\frac{\pi_* c_1(\bar D_j)_v^u}{D_j^u\cdot X}.
$$
Both top degrees must be positive. Removing block scales cancels $\big(\prod b_\ell^{2d_\ell}\big)^r$ separately in numerator and denominator. At a smooth low diagonal with positive separate density, a common nonzero low tangent with zero high parts is killed by every difference. The integrated difference density vanishes there. Continuity supplies a neighborhood test. The diagonal itself need carry no mass. In the check with tangents $(1,x),(1,y)$ the two determinants are $(1+x^2)(1+y^2)$ and $(x-y)^2$. On $\{0,1\}^2$ the normalizers are 9 and 2.

**Finite version.** Given smooth compatible $0\le f_v\le1$ put $F_j=\sum\lambda_v\mu_{j,v}(f_v)$ and $G=F_1-F_2>0$ with normalized place weights. Set $\eta=G/4$ and use the source's nef decompositions $U_j=\pm\mathcal O(f)-(\pm F_j-\eta)\mathbf1=U_{j,+}-U_{j,-}$ with opposite signs. Suppose for both $j$ and $1\le l\le u$ the mixed numbers
$$
 \frac{\bar D_j^{u-l}(M^2U_{j,+})^l(M^2 U_{j,-})\cdot X}{M^2(D_j^u\cdot X)}
 \le\Lambda,\qquad \Lambda\ge1 .
$$
Then the essential minimum of the single-output bundle satisfies
$$
 e_1(Z,\bar E)/M^2\ \ge\ G^2/[16u\Lambda(5r-4)] .
$$
Indeed arithmetic Siu with the positive and negative parts leaves a positive volume if $\eta>\Lambda((1+t)^u-1)$. Take rational $t$ approaching $G/(8u\Lambda)$ from below and use $(1+t)^u-1<2ut$. Outside two proper sets the perturbed heights are nonnegative. Adding cancels the tests, giving $h_{D_1}+h_{D_2}\ge tM^2G/2$. A dense product of points within $\epsilon$ of the essential minimum costs at most $(r+4(r-1))(e_1+\epsilon)$ by the parallelogram law. Pass to the limits. The finite determinant and variation controls test the normalization and sign of this calculation. They supply no uniform lower bound on $G$.

**A complementary local result [theorem | independent_audit | class].** In the spirit of `The-E-times-CM-Component`, `paper.tex` 387–431 and 454–496 (`9796371b`), take complementary embedded $K$-subvarieties $E,Y$ in $A$, $\dim E=1$, $\dim Y=k$, $D=[K:\mathbb Q]$. If $v(j_E)<0$ and $Y$ has potentially good reduction there, the actual intersection $H=E\cap Y$ satisfies
$$
 \exp H\le |H|\le [4D\,4^{4k^2}(2Nv)^{2k}]^2 .
$$
Pass to split Tate reduction in degree at most two. The finite inertia image on $Y$ injects modulo 3 away from 3 and modulo 4 at 3 since those congruence kernels are torsion free. Kill it in a totally ramified extension of degree $\le4^{4k^2}$ by taking the subgroup generated topologically by a Frobenius lift modulo the inertia kernel. Its projection to $\widehat{\mathbb Z}$ is an isomorphism. Good reduction follows by Néron–Ogg–Shafarevich. Thus $e_L\le2D4^{4k^2}$ and $q_L\le(Nv)^2$. For $n=\exp H$, the Tate sequence gives $H\cap\mu_n=\mu_a$ and constant quotient of order $b$, $ab=|H|$. On $Y'=Y/\mu_a$ there is a rational point of order $b$, and on its dual one of order $a$ by dual isogeny. Both have good reduction. Each order is $\le2e_L(1+\sqrt{q_L})^{2k}$ by Weil and the formal group. For the latter, prime-to-residue-characteristic torsion injects on reduction and $s([p]x)\ge\min(e_L+s(x),ps(x))$ for minimum coordinate valuation $s$. Terms of degree below $p$ are divisible by $p$ by the vanishing differential modulo $p$. Above $e_L/(p-1)$ the linear term dominates. The least $p^j>e_L/(p-1)$ is at most $2e_L$ and kills the torsion in the kernel. Multiply the two order bounds. This controls also noncyclic intersections and the residue characteristic.

### 1.5 F20 · count levels on a graph [implication | independent_audit | class]

The archive [`PolynomialValues.lean` 13–56](../../statements_only/statements_only/PolynomialValues.lean#L13-L56) requires an upper bound $CN/\sqrt{\log N}$ for **every finite subset of the signed rational image** in $[-N,N]$ under a lower bound on the lattice. The other two assertions concern bijections to the naturals on arbitrary angular sectors of $\mathbb Z^2$ and on $0\le y\le\alpha x$ in $\mathbb N^2$, with rational slope required in the latter. F20's actual comparator is `PowerFreeValues.lean` 12–42 (`515e91fe`). `PowerFree/Main.lean` 123–149 proves a source-level `allDegrees` statement about positive **inputs** $n\le X$ of a fixed integer polynomial irreducible over $\mathbb Q$, $d\ge4$, $k=d-2$, $\rho_f(p^k)<p^k$ at every prime. The Euler product is positive and the asymptotic is $c_fX+o_f(X)$. Zero fails the power-free condition. The paper handles 4–8 directly and cites higher-degree work. The implementation has separate medium and high degree tail bounds. Neither the sign of the output nor distinctness of values is an input count.

**Determinant audit.** In `Squarefree-values-of-quartics`, `05-determinant-cuts` 19–50, 86–142, 188–229, 283–362 (`3ec872c9`), the large-prime factorization produces $a_i^kb_i=N_0-\theta_i L_0$. The bicone Hilbert series is $(1-z^kw)^{d-2}/((1-z)^d(1-w)^d)$. Take $d-2$ backward differences of step $(k,1)$ on $\binom{A+d-1}{d-1}\binom{B+d-1}{d-1}$ to obtain leading term
$$
 R(A,B)=\frac1{d!}\sum_{j=1}^{d-1}\binom dj\binom{d-2}{j-1} k^{j-1}A^{d-j}B^j .
$$
An additional nonzero divisor of bidegree $(l,s)$ differentiates the leading term by $l\partial_A+s\partial_B$. For an equation of degree $e$ the pure-cut evaluation rank is bounded **above** by $\binom{q+r}r-\binom{q-e+r}r$. The adaptive argument records nested evaluation kernels. A deleted prime is uniform given the remaining set before conditioning on stability of that record. `AdaptiveRanks` 288–296 and `03-affine-counting` 169–485 use the averaging step to pay for changes. The verifier recovers the Hilbert leading term and Euler identity in 15 cells, and checks the quartic width $24809/10^5$ and failure one unit lower in the chosen cell. Arbitrary binary polynomials need not furnish this bicone.

**Graph implication.** Import only the weighted affine theorem `03-affine-counting.tex` 37–66 (`8e82febc`) and the rational-function estimate `09-curves.tex` 10–53 (`ee6c54ce`). Let $F\in\mathbb Q[x,y]$ be bounded below on $\mathbb Z^2$. For fixed positive rational $a,b$, set $D=\max(1,\max_{F_{ij}\ne0}(ai+bj))$, $\sigma=\sqrt{ab/D}$. The number of distinct levels $|F|\le X$ with a representative $|x|\ll X^a,|y|\ll X^b$ is
$$
 \ll_{F,a,b,\epsilon}X^{\sigma+\max(\sigma,1/2)+\epsilon}.
$$
Clear denominators and choose **one** point per level on $t=F(x,y)$ in weights $(a,b,1)$. Standard monomials exclude multiples of a weighted leading monomial of $t-F$. Its complement is a union of fixed-width slabs. Counting on the two-dimensional slices and subtracting overlaps gives $H(T)=DT^2/(2ab)+O(T)$. This argument avoids differencing an error as large as the main term.

For a bounded-degree irreducible rational curve meeting the chosen points, constant $t$ costs one. In function-field degree at least two over $\mathbb C(t)$ one coordinate $w$ lies outside $\mathbb C(t)$, so $t^i,wt^i$ give rank $\ge2T-O(1)$. In degree one both coordinates descend to rational functions over $\mathbb Q$, of bounded degree by projection. For a nonpolynomial coordinate of numerator and denominator degrees $u,v$, interpolate from $u+v+1$ integral pairs if available. The signed minors have polynomial height. The denominator at each counted input divides a nonzero resultant of polynomial height, so there are $O_\epsilon(X^\epsilon)$ choices uniformly in the moving coefficients. Exclude the boundedly many exceptional points of the parametrization. If both coordinates are polynomials and integral at one $t_0$, they are integral at every $t_0+M\mathbb Z$ for some fixed denominator multiple $M$, contradicting the lower bound. These are precisely the affine theorem alternatives with $\delta_2=\sigma,\delta_1=1/2$. Summing the successive maxima proves the estimate.

**Height supply for coercive polynomials.** Assume $F(z)\to+\infty$ for real $\|z\|\to\infty$ and $d>2$. If the leading form has no real projective root, $O(X^{2/d})$ follows by counting inputs. Otherwise let $r$ be its largest real root multiplicity. For $0<r<d$ the graph implication gives
$$
 \#(F(\mathbb Z^2)\cap[-X,X])\ll_{F,\epsilon} X^{(1+\sqrt{r/d})/2+\epsilon}.
$$
Indeed use finitely many rational linear charts with $|x|\asymp\|z\|$ and nonzero $y^d$ coefficient. On either sign of $x$ choose a nearest Puiseux root $u$ of $F(x,Y)$ to the real $y$. Beyond a fixed radius there are no real roots by coercivity. A nonreal leading slope gives distances $\gg |x|$ to every root. Otherwise truncate $u$ immediately before its first nonreal term to a real Laurent-Puiseux prefix $\phi$. Since $|u-\phi|\ll|\Im u|\le |y-u|$, every $|\phi-u_j|\ll|y-u_j|$. Thus $|F(x,\phi)|\ll|F(x,y)|$. Write $x=\pm w^q$ with the minimal denominator of this prefix. Cyclic continuation produces $q$ distinct prefixes, each with at least two distinct continuations from $u,\bar u$, all with the same real leading slope. Hence $2q\le r$. The real Laurent polynomial $F(\pm w^q,\phi(w))$ tends to $+\infty$ at both real ends. Its highest exponent is even and at least two. Consequently $F(x,y)\gg|x|^{4/r}$. Take $a=b=r/4$. The saving absorbs $\sqrt{\log X}$ and bounded small levels into one $C$. The endpoint $r=d$ is discussed in §4.

**Algebraic shifts [theorem | independent_audit | class].** [§P 70–83](astra63_w20_41file_archive_closure_map_and_standalone.md#L70-L83) extends to any finite Galois-stable set $E$ of algebraic shifts of a nonconstant $F$. After clearing denominators use a finite Galois group $G$ simultaneously splitting the levels and their absolutely irreducible factors. Define
$$
 g(\gamma)=\#\{\alpha\in E:\gamma\alpha=\alpha,\ \gamma\text{ fixes no multiplicity-one absolute factor of }F-\alpha\},
 \quad\kappa=|G|^{-1}\sum_{\gamma\in G}g(\gamma).
$$
Then the full signed image up to $X$ has size $\ll X(\log X)^{-\kappa}$. Indeed outside finitely many primes the fixed shifts are in $\mathbb Z_p$ at the chosen place, with distinct residues. On normalized factors the valuations coincide along Frobenius cycles, so a bad fixed shift forbids valuation one. This excludes $g_p(p-1)$ distinct classes modulo $p^2$, $g_p=g(\mathrm{Frob}_p)$. One must count all shifts even when their prime events agree. The original test $F=(x^2+y^2)^3-2(x^2+y^2)$ at $\pm2$ has the same cubic derangement event twice, giving $2/3$.

For completeness $\omega(p)=g_p(p-1)/p^2$. CRT costs $O(e^2\omega(e))$ per squarefree modulus index $e$. Chebotarev and partial summation give $\sum_{p\le z}\omega(p)\log p=\kappa\log z+O(1)$ and reciprocal sieve product $\asymp(\log z)^\kappa$. Restrict its expansion to primes $\le z^{1/(4+4\kappa)}$. The product-weight expectation of $\log e$ is at most $(\log z)/3$ eventually, so at least half survives $e\le z$. The Selberg upper-bound remainder is $\ll\sum_{e\le z^2}3^{\omega_{\rm ar}(e)}e^2\omega(e)\ll z^{4+o(1)}$ where $\omega_{\rm ar}$ counts distinct prime divisors. Take $z=X^{1/10}$. Each orbit contributes the bad proportion in a single stabilizer by double counting.

**Strict extension.** Use $F=x^2+(1-xy)^2+2(y^2+1)$, $U=x^2+2$. The discriminant in $y$ is $-4(U^2-tU+2)$ at level $t$. For $t^2\ne8$ there is a simple root in $x$ and $\gcd(U,2x)=1$, so each rational fibre is geometrically integral. Yet for $\alpha=\pm\sqrt2$,
$$
 U(F-2\alpha)=(Uy-x)^2+(U-\alpha)^2 .
$$
After cancelling $U$ the two linear-in-$y$ factors over $\mathbb Q(\sqrt2,i)$ are interchanged by the element fixing $\sqrt2$ and negating $i$. The two shifts on one of four elements give $\kappa=1/2$. The checker exhausts all pairs modulo $p^2$ at nine primes. The missing counts at $7,23,31$ are $12,44,62$, respectively, and zero at the other six. At 31 the two central lifts $232,729$ are missing as well because $x^2=\alpha-2$ has no residue solution. This distinguishes a guaranteed omission from exact description of the complement.

### 1.6 F182 · a positive nonproduct law and its exact cost [theorem | independent_audit | class]

`CONTENTS.md` 4220–4238 assigns `A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments` to F182. The paper assumes a prime-intersective integer polynomial of degree at least two with positive leading coefficient. Its prime step uses a fixed Dirichlet strip. The finite folding proof is separate. `lean/docs/182.md` 3–15 and `SquareDifference/Main` 83–91 cover square differences. `WordReflection` 32–112, 183–203, 454–476 and `TupleReflection` 204–270 give the formal context. In `tuples.tex` 35–85 and `lifts.tex` 56–211 (`6ae68dd4`, `d02bcfce`) each reflected cut matrix is PSD. Tensor products preserve PSD. Cut Cauchy–Schwarz bounds the square of a mixed average by its two folds. Adjacent symbol comparisons sort permutation words to one vertex. This yields signed chessboard Hölder. The manuscript's support and conditional mixing of residue tuples need extra arguments.

**An explicit transfer.** For odd $p$, $q=p^k,k\ge2$, let $G=U_q$, $n=|G|$, $H=\ker(G\to U_{q/p})$ of size $p$. On $V=\{0,1\}^d$, $d=2,3$, $|V|=2m$, take Haar labels and put $D=\prod_v z_v^{(-1)^{|v|}}$. The density
$$
 K(D)=1+p1_{D=1}-1_{D\in H}=1+\frac pn\sum_{\chi\bmod q}^{*}\chi(D)
$$
is $p,0,1$ on the identity, the other elements of $H$, and the complement. Every proper marginal is product Haar. Across each cut $D=D_+(x)/D_+(y)$, so this is the constant Gram matrix plus a positive sum of character Gram matrices. Folding each slot coordinate to zero collapses the cube. With $\widehat f(\chi)=\mathbb E f(x)\chi(x)$, conjugate odd slots. Fourier expansion and Hölder give
$$
 |\Lambda((f_v))|\le\prod_v Z(f_v)^{1/(2m)},\qquad
 Z(f)=|\mathbb Ef|^{2m}+\frac pn\sum_\chi^*|\widehat f(\chi)|^{2m}.
$$
Here $\Lambda$ is the density-weighted average of that alternating product. On the primitive subspace, conditional expectation onto all other slots has norm exactly $p/n$ by orthogonality of the remaining character products. Undoing the primitive weight costs $n/p$. The gain cancels. In a prime-level coset $\chi_0 A$ of size $r$ use $r1_{A^\perp}$ with modulation. For $S\subset\chi_0A$, $|S|=s>0$, $f=\sum_{\chi\in S}\chi$, alignment on $A^\perp$ and the sup bound give $s^m/r\le\|f\|_{2m}^{2m}/\|f\|_2^{2m}\le s^{m-1}$. Full cosets attain both.

**Sharp concentration.** For any nonzero complex $f$ with $E_H f=0$, and $m=2,4$,
$$
 \frac{\|f\|_{2m}^{2m}}{\|f\|_2^{2m}}\le
 n^{m-1}\frac{(p-1)^m+(p-1)^{1-m}}{p^m}.
$$
On a fibre normalize $\sum|x_i|^2=1$. Convexity on squared real and imaginary parts reduces to real vectors of unit norm and zero sum. Maximize the eighth sum, or the fourth plus a positive multiple of the eighth. For three distinct entries vary their elementary symmetric function $e_3$ locally at fixed $e_1,e_2$. The fourth sum is affine and the eighth has second derivative $8(3e_1^2-2e_2)>0$ by Newton identities. A maximum therefore has two values. For multiplicities $j,p-j$ the objective for each moment is
$p^{-m}((p-j)^m/j^{m-1}+j^m/(p-j)^{m-1})$. Convexity of the perspectives puts the maximum at $j=1$ or $p-1$. Let the perturbation decrease to zero and concentrate squared mass in one fibre. A projected delta attains equality. In the R11 Gauss transform after removing $q^{2\rho-1}$, equal $b_\chi=1$ give $e(-u/q)$ while $b_\chi=\overline{\tau_-(\bar\chi)}/\sqrt q$ give $\sqrt q(I-E_H)\delta_1$. Both have unit normalized squared norm. Their eighth moments are $1,43$ at 9 and $1,1161$ at 27.

**KC-SYMQ-1.** The complete-refresh Dirichlet form $\operatorname{Var}/\operatorname{Ent}(f^2)$ has the witness $(M-1,1,\ldots,1)$ with ratio $(1-2/M)/\log(M-1)$ tending to zero. The two-point limit in this convention is $1/2$. The nearest-neighbor cycle uses a different form. At $\rho=1/\sqrt7$ test $1+t(M1_0-1)$ for $t>0$ small. The $2\to8$ defect $\|T_\rho f\|_8^8-\|f\|_2^8$ has zero quadratic term and cubic coefficient $56\rho^3(M-1)(M-2)>0$ for every $M>2$. The primitive projector has entries $-1/p$ off diagonal in each fibre and reverses the comparison $\delta_1\le1_H$ at 1, even though it is PSD. The $p$-Sylow is cyclic of order $p^{k-1}$, hence indecomposable. The folds above act on slots, so all three obstructions survive without precluding this law. For a four-fold dissociated frequency set the eighth ratio is at most $4!$ by counting equal sums up to permutation. Exponents $1+p5^j$ for $0\le j<J$, $4\cdot5^{J-1}<n/p$, are primitive and satisfy this by base-five uniqueness. A compulsory $M^3$ loss for every structured support would be too strong.

**R11 consequence [implication | independent_audit | class].** Assume [R11 (1)–(4)](astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md#L15-L71), in particular reciprocal principal parts and $B=C\ne0$ on $2^r$ subset products. With $h=n-n/p=n^2/q$, active support $s$, $\mathcal E=q^{4\beta-2}\sum_\chi^*|b_\chi|^2$, put $P_\chi=\prod_i(1+\chi(U_i))$. If exponent vectors in $[0,m]^r$ give distinct products modulo $q/p$, primitive orthogonality yields
$$
 h^{-1}\sum_\chi^*|P_\chi|^{2m}=\binom{2m}m^r,\qquad
 \boxed{(\mathcal E/|C|^2)^m(s/h)^{m-1}\ge(4^m/\binom{2m}m)^r}.
$$
Expand each coordinate and use $\sum_j\binom mj^2=\binom{2m}m$. Sum the rows and apply Cauchy–Schwarz with Gauss norm $\sqrt q$, obtaining $4^r|C|^2\le\mathcal E\,h^{-1}\sum_{\rm active}|P_\chi|^2$. Hölder proves the bound. Keep Bessel's $\mathcal E\ge2^r|C|^2$ as well. At $m=2$ the improvement is strict for $s/h<(2/3)^r$.

For $D=1155$, $U_d=\Phi_{4d}(p)=\Phi_d(-p^2)$ over the 15 divisors $d>1$ of $D$, $k=4622$, both $p=17,28168922897$ work through $m=4$. A collision gives $\prod_{e\mid D}(1-(-p^2)^e)^{b_e}$ with $b_e=\sum_{e\mid d}c_d\mu(d/e)$, $c_1=0,|c_d|\le4$. This transform is triangular. For the first nonzero $b_e$, $|b_e|\le60<p^2$. The valuation of the product minus one is $2e+v_p(b_e)\le2311<4621$ by odd-prime lifting and strict separation from the later terms. Thus the fourth and eighth means are $6^{15}$ and $70^{15}$. The test checks all possible first coefficients, which avoids enumerating $5^{15}$ products.

### 1.7 The degree-37 obstruction and 41959 [equivalence | independent_audit | class]

In [R12](astra63_w20_r12_online_artin_erh_and_green_tube.md#L15-L69) put $\Theta=(m,x,y,z,w)$ on $1,3,3',4,5$ of $A_5$, $P=x+y$, $R=P+4z+3w$. Write the class values as $D,B,C,A,A'$ at orders $1,2,3,5_a,5_b$. Form $K_{ij}=\Theta(g_i^{-1}g_j)$ on each list in one-line permutation notation
$$
 L_2=(12345,13254,24531,25413),\qquad
 L_3=(12345,12453,23514,24531).
$$
Put $a=(7,5,-7,-5), b=(5,7,-7,-5)$ and $Q_i=(a^tK_i a+b^tK_i b)/8$. Direct class enumeration in `a5` gives
$$
 Q_2=37D+35B-36(A+A'),\quad Q_3=37D+35C-36(A+A'),\quad
 \boxed{420R=3Q_2+4Q_3}.
$$
Indeed the target character has values $(37,1,1,-3,-3)$ and class sizes $(1,15,20,12,12)$. Positivity of the two four-point matrices suffices. The indicated scalar combination has exactly the desired sign.

**Minimality [counterexample | independent_audit | finite_test].** $\Theta=(3,2,2,-2,1)$ passes the seven Hecke inequalities $m,m+z,P,P+z,w,x+z+w,y+z+w\ge0$. Its values $(12,0,0,7,7)$ pass all pointwise class-square tests. The 34,220 distinct triples have determinants in $\{1728,1140,552,650\}$ with positive smaller minors. Yet $Q_2=Q_3=-60$ and $R=-1$. In fact under the seven inequalities and nonnegative class values,
$5R+7m=8(P+2z+2w)+3B+4C\ge0$ with equality at $(5,3,3,-4,1)$. These are formal order systems. They give neither an Artin pole example nor the missing arithmetic positivity theorem.

**41959 and SC-20 [implication | independent_audit | class].** R11 119–164 allows a moving $g=5$ system with off-line quartets and 149 retained equalities. Under R12's line premise the nonnegative spline square gives $M_G\succeq g\mathbf1\mathbf1^t$. Inserting R12's supplied quotient $<2.21392$ forces odd positive $g=1$. We did not repeat its ball calculation. R12 103–120 still has both doublet signs at 152 measurements. A quartet $\pm2\log(6/5)\pm2\pi i$ gives the real cosine test with off-diagonal $-61/60$ and determinant $-121/3600$ after unit normalization. Thus one cannot presume the line PSD input. For [SC-20](ACTIVE_ERRATA.md#L80) the orders $+1,-1,-1$ at ordinates $0,\pm\pi$ with weights $3,1,1$ give the bounded positive function $3-2\cos\pi x$ but the translation Gram matrix at $0,1$ has diagonal 1 and off-diagonal 5, determinant $-24$. Absolute mass minus signed mass is four. Folding independent unit labels supplies no sign for this spectral measure.

### 1.8 F382 and F153 · what is effective [implication | independent_audit | class]

**Measure.** `lean/ComparatorChallenges/PadicLogarithms.lean` 9–24, 38–61 (`45ad35ba`) uses the normalized logarithm zero at $p$ and zero, agreeing with the series near one. Fix $p$, a finite tuple of nonzero algebraic inputs in $\mathbb C_p$ with rationally independent logs $L$, and $k\ge2$. For every nonzero integral polynomial $A$ of total degree $\le k$ and coefficient sup norm $\le H$, the solution chain gives, for some $D>0$ and $H\ge2$,
$$
 A(L)\ne0,\qquad |A(L)|_p\ge H^{-D}.
$$
The nonvanishing uses independence. `LocalLaw` 13–24 starts on a small disk with multiplicative independence. `Consequences/Reduction` 39–70 rescales by integral powers and powers of $p$. `Theorems` 247–262 and `Consequences/Measure` 53–118 (`8ba2a9f3`) transfer finite type to the fixed logs. `AlgebraicIndependence` 30–37 exports the result. The advertised bound $-\log_2|A(L)|_p\le2^{(\log_2 H)^C}$ actually uses **$C=1$** at `Measure.lean` 114. Given an upper bound on $D$, take $H_0=\max(16,\lceil D^2\rceil)$ since $\log_2 H\le\sqrt H$ there. The checker also tests a looser integer cutoff $2^{2b+2}$ for $b\ge\max(1,D)$.

For specified finite $H,k$ enumerate the polynomials and refine the evaluations to finite valuations. Under the independence theorem this terminates. It does not compute the uniform $D$. The source's `Trial` 173–204, `Proof` 49–114 and the companion `Leopoldt-and-Gross-Kuzmin` 1690–1753, 4944–4945 use eventual bounds. The latter expressly identifies an ineffective threshold. Even the parameter list must include $p,k$. At fixed $a=2$ and odd primes, $v_p(\log_p2)\ge1$ by Fermat. At $p=3,a=4,A=X^k$ the valuation is $k$ at coefficient height one.

**A fully explicit recurrence family [theorem | independent_audit | class].** F153 is the Bernoulli convolution paper in `CONTENTS.md` 3648–3657. For the actual monic polynomial
$$
 p(X)=X^{31}-2X^{30}+\sum_{j=0}^9(X^{3j+1}-X^{3j})
$$
and any nonzero integral initial state of maximum absolute value $\le H$, $H\ge1$, the sequence has constant nonzero sign from
$$
 \boxed{N(H)=6\left\lceil(1058+31\lceil\log_2H\rceil)/5\right\rceil}
$$
onward. The forward coefficient list is ten copies of $(1,-1,0)$ followed by $2$. Reverse it for `recStep` in [row 32](../../statements_only/statements_only/SkolemProblem.lean#L20-L37).

**Certificate and proof.** `logs` reads the 16 exact centers in `build/certificate.tex` 16–96 (`8630d057`), adds conjugates, and verifies all 31 Gaussian-integer Horner evaluations and 465 pairwise distances. With $\delta=10^{-35},|c|<2$, it checks $\|p'(c)\|_\infty>1$, $2\|p(c)\|_1<\delta\|p'(c)\|_\infty$, pairwise distances $>1/100$ and $\sum |p_j|3^j=1061131219257037$. The nonlinear Taylor tail is at most $\delta^2$ times that last number. Rouché against the linear term gives one root per disk. The second derivative on radius $2.001$ is $<4\cdot10^{13}$, giving $|p'(\lambda)|>1/2$ at the roots. There is one real $\beta>1.8392$, a pair of squared modulus between 1 and $1.0002094$, and 28 roots inside $.994$.

A proper monic integral factor missing $\beta$ would have constant term of modulus one. Its root product is below one with only contracting roots, above one with only the weak pair and below one with that pair plus any contracting root. Hence $p$ is irreducible. By Vandermonde inversion the coefficient of $\lambda^n$ is
$$
 c_\lambda=N_\lambda/p'(\lambda),\qquad N_\lambda=\sum_{j=0}^{30}u_j[X^j]\,p(X)/(X-\lambda)
$$
where coefficient extraction acts on the entire quotient. The $N_\lambda$ are conjugate algebraic integers, all nonzero by transitivity and the nonzero state. Each has modulus at most $H\prod_{\eta\ne\lambda}(1+|\eta|)<2^{32}H=:A$ since $3(2.001)^2 2^{28}<2^{32}$. Norm gives $|N_\beta|\ge A^{-30}$, and $|p'(\beta)|<4^{30}$. Thus $|c_\beta|\ge2^{-60}A^{-30}$ and $|c_\lambda|\le2A$. The tail relative to the dominant term is below $2^{66}A^{31}(5/9)^n$. Since $(9/5)^6>32$ the displayed cutoff works. At $H=1$ it is 1,272. For $H\ge2$ both printed budgets dominate even $6(1059+31H)$ directly from lines 94–100 and 164–170. For the zero state use the whole progression. A finite prefix determines zeros and sign for this polynomial.

For a general integer polynomial, squarefree decomposition followed by enumeration of disjoint rational disks satisfying $\|g(c)\|_1+\delta^2\sum |g_j|(B+1)^j<\delta\|g'(c)\|_\infty$ for $|c|\le B,\delta<1$ terminates by simplicity. Restore multiplicities and test equal moduli and torsion ratios algebraically. Root isolation supplies none of the lower bounds for the sums of phases needed in §2.6.

### 1.9 Row 09 · endpoint consequences of the full Dirichlet strip [implication | independent_audit | class]

Assume the Dirichlet $7/8$ assertion of §1.3 and the classical quadratic class number formula. For **every** quadratic field of discriminant modulus $q$ and every positive odd $\ell$ one obtains
$$
 |\mathrm{Cl}_K[\ell]|\le e^{10^9\ell^3} q^{1/2-1/(2\ell)} .
$$
The proof below keeps the endpoint exponent, using primitive ideals to cancel $L(1,\chi)$ and intervals of length one to cancel the real regulator. This is a paper implication. The checker tests a parity obstruction. The contour shift is a paper argument.

**Analytic estimate.** Put $\epsilon=1/(128\ell)$, $A=10^6\ell^2$, $J=\lceil162+18\log\ell\rceil$ and let $\chi$ be the fundamental character. On the open disk of radius $9/8$ about $2+it$ the Euler branch of $\log L$ exists. Partial summation using the period bound $q$ gives $|L(z,\chi)|\le q|z|/\Re z\le4q(1+|t|)$ there. Since $|L(2+it)|\ge1/\zeta(2)>1/2$, Carathéodory on increasing disk radii bounds Taylor coefficients for $j\ge1$ by $2\log(8q(1+|t|))(8/9)^j$. At radius $17/16$ the tail after $J$ costs at most $36e^{-J/18}\log(8q(1+|t|))\le\epsilon\log(8q(1+|t|))$. At radius $J/(J+1)$ the sum of absolute Taylor terms is at most $\log\zeta(1+1/(J+1))\le\log(J+2)$ by the Euler series. Hence the initial terms at $17/16$ cost at most $e(17/16)^J\log(J+2)<A$, using $(17/16)^{163}<20000$, $(17/16)^{18\log\ell}\le\ell^{9/8}$ and $\log(J+2)\le6\sqrt\ell$. Thus for $15/16\le\sigma\le2$,
$$
 |L(\sigma+it,\chi)|^{\pm1}\le e^A(8q(1+|t|))^\epsilon .
$$

Primitive integral ideals, those having no rational integer divisor greater than one, have series $\zeta(s)L(s,\chi)/\zeta(2s)$ by unique extraction of the integer content. Mellin inversion of $(1-n/X)_+^3$ uses $6/(s(s+1)(s+2)(s+3))$. Shift from 2 to $15/16$, crossing only the pole at one. At the new line $|\zeta(s)|\le18(1+|t|)$ by integrating the fractional part, $|1/\zeta(2s)|<3$ and the kernel costs at most $96(1+|t|)^{-4}$. The same growth bounds away from the pole kill the horizontals. Integrating $(1+|t|)^{-3+\epsilon}$ gives an error at most $10^4e^A(8q)^\epsilon X^{15/16}$ around $XL(1,\chi)/(4\zeta(2))$. Set $X=(\sqrt q/8)^{1/\ell}$. For $\log q\ge256\ell A$ the error divided by $XL(1,\chi)$ is at most
$10^4e^{2A}8^{2\epsilon+1/(16\ell)} q^{-1/(64\ell)}<1/16$.
Since $\zeta(2)<2$, at least $XL(1,\chi)/16$ primitive ideals have norm $\le X$.

**Coset argument.** In one coset modulo $\mathrm{Cl}_K[\ell]$, fix $I_0$ and choose $(I\bar I_0)^\ell=(\alpha_I)$. In the real case put $\tfrac12\log|\alpha_I/\bar\alpha_I|$ in $[0,R)$ by units and subdivide into unit intervals. For two in one interval,
$\gamma=\alpha_I\bar\alpha_J/(NI_0)^\ell$
generates $(I\bar J)^\ell$, is integral and has both conjugates at most $eX^\ell$ in modulus. In the imaginary case the modulus is at most $X^\ell$ without subdivision. Thus $|\gamma-\bar\gamma|\le2eX^\ell<\sqrt q$, forcing $\gamma\in\mathbb Z$. At a split prime this identifies the two signed valuation differences and primitivity recovers both exponents. At a ramified prime the sum of the two exponents times $\ell$ must be even. Each exponent is 0 or 1, so oddness forces equality. Inert exponents are zero by primitivity. Hence $I=J$. This parity step would fail for the ramified prime above 2 in $\mathbb Q(\sqrt{-5})$ at $\ell=2$.

There are at most $1+R\le4R$ ideals per coset in the real case ($R\ge\log((1+\sqrt5)/2)$ by the quadratic unit equation), one in the imaginary case. Using $hR=\sqrt q L(1,\chi)/2$ or $h=w\sqrt q L(1,\chi)/(2\pi)$ gives $|\mathrm{Cl}_K[\ell]|\le32\sqrt q/X$. Below the threshold period summation gives $|L(1,\chi)|\le\log q+2$, hence $h\le3\sqrt q(\log q+2)$. The excess logarithm $\log(3(\log q+2))+(\log q)/(2\ell)$ is $<10^9\ell^3$ there. This proves the bound in both signatures.

**Embedded cubic corollary [implication | independent_audit | class].** Assuming also standard class field theory, for every positive absolute discriminant $D$ the number of embedded cubic fields is at most $e^{4\cdot10^{10}}D^{1/3}$. For nonnormal cubics the quadratic resolvent has modulus $q$ with $D/q$ a square by the discriminant square class and the fundamental discriminant congruence. Outside 6, tame inertia of type transposition has discriminant exponent one, rotation has exponent two. Thus there are at most 12 candidate $q$ with sign (two signs, three possibilities at 2, two at 3). For $R_0$ the product of rotation primes outside $6q$ we have $qR_0^2\le D$. The cyclic cubic extension over the resolvent is unramified outside $6R_0$ since tame reflection inertia intersects $A_3$ trivially. Restrict order-three idèle characters to local units there. The kernel factors through the ordinary class group as real signs have order two. For $p\ne3$ there are at most two dimensions per rational prime from residue fields. Above 3 the principal units have total free $\mathbb Z_3$-rank two and at most two cyclic torsion factors. Therefore there are at most $|\mathrm{Cl}_K[3]|3^{4\omega(6R_0)}$ choices. Allow three embedded conjugates. Use $3^{4\omega(R_0)}\le3^{4\cdot729}R_0^{2/3}$ by separating $p<729$. Cyclic cubics over $\mathbb Q$ cost at most $3^{1+\omega(D)}\le3^{28}D^{1/3}$ by the same local character argument. The displayed constant covers the sum.

Thus [five-exponential counts](../../statements_only/statements_only/ClassGroupsAndFields.lean#L104-L140) at $g=2$ include the quadratic $\ell=3$ torsion endpoint and cubic discriminant multiplicity, also the nearly-linear cubic count by summing over $D\le X$. The tower argument in line 129 alone exceeds $4\cdot10^{10}$ at these indices, with five exponentiations available. This conclusion uses the full fixed strip. The logarithmic exceptional-zero gap alone gives no such contour shift.

### 1.10 A restricted second route [implication | independent_audit | class]

**Full mixed-tuple p-adic Schanuel.** Import `PadicSchanuel.lean` 26–36 (`83c1f431`), `PadicSchanuel/Theorem` 233–254 (`6d3cdf6e`), `main.tex` 431–452, 502–516 (`b6de6d34`). Let $\gamma_1,\ldots,\gamma_r$ be algebraic and multiplicatively independent modulo torsion. For a finite list of Laurent polynomials $F_i(T,Y)$ over $\overline{\mathbb Q}$ with no common nonunit factor, all simultaneous zeros $F_i(n,\gamma^n)=0$, $n\ge0$, are computable under this premise. The case $r=0$ is ordinary polynomial arithmetic. Choose a completely split good odd prime and finitely many progressions $a+qT$ taking the powered bases into the exponential disk. Scale $Y_i$ by $\gamma_i^a$. These substitutions preserve coprimality. The $L_i=\log_p(\gamma_i^q)$ are rationally independent and hence algebraically independent under the premise.

For irrational $t\in\mathbb Z_p$, write $y_i=\exp_p(tL_i)$. If $(L,tL)$ has rank $2r$, Schanuel minus the $r$ logarithms gives $\operatorname{trdeg}(t,y)\ge r$. Otherwise $t=(a\cdot L)/(b\cdot L)$ with nonproportional rational forms. Two such ratios force proportional pairs by unique factorization in the independent $L_i$. Thus rank is $2r-1$, $t$ transcendental and the $L_i$ cost at most $r-1$ over $t$. Again the transcendence degree is at least $r$. The common zero set has dimension at most $r-1$, excluding such a $t$.

For rational $t=a/b$ in lowest terms, $p\nmid b$ and the principal $b$-th roots can be identified algebraically. Enumerate verified rational zeros with isolating balls and balls excluding common zeros by one nonvanishing equation. At a verified zero the Taylor coefficients are algebraic polynomials in the $L_i$, so independence detects their vanishing. Here are the termination details. Clear denominators locally. Each nonzero interpolant is a sum of $P_\alpha(T)\exp_p(T\alpha\cdot L)$ with distinct exponents after collecting equal monomials. They are distinct by rational independence. Applying the product of the operators $(\partial_T-\alpha\cdot L)^{1+\deg P_\alpha}$ over all but a chosen term annihilates the others and retains a nonzero polynomial times that exponential, since each nonzero constant plus differentiation acts invertibly on bounded-degree polynomials. Thus a first nonvanishing Taylor coefficient exists.

Around any rational point of $\mathbb Z_p$, after this clearing, the polynomial Taylor coefficients are integral and the exponential at the center is a unit. If the maximal polynomial degree is $b_0$, the coefficient at order $j>b_0$ has valuation at least $(j-b_0)/2$ since $v_p(\alpha\cdot L)\ge1$ and $v_p(i!)\le i/(p-1)$. Thus one can isolate a verified zero by a ball on which its first nonzero term strictly dominates all higher terms off the center. One can also certify a ball by strict dominance of a nonzero constant term in one equation. Every point where at least one equation is nonzero lies in such a ball with rational center by continuity and the uniform coefficient bounds. Dovetail these two searches and test coverage by refinement to a common residue depth. Compactness ensures a finite cover. The only common zeros belong to the finite list of verified centers. Retain nonnegative integer times and undo the progressions. This uses a stronger premise than `logarithmMeasure` and supplies no primitive-recursive estimate.

For a class with one common root modulus and a squarefree Laurent expression $F$ real and eventually nonnegative on the full phase torus for real time, a late zero annihilates $F,\partial_T F,Y_i\partial_{Y_i}F$ by minimality. Their gcd is one. Real quantifier elimination gives a stability threshold for the assumed torus inequality. Hence beyond that threshold and the computed simultaneous zeros the class is strictly positive, and the full class equals its dominant part up to positive scaling. A single irreducible equation with no such derivative constraints, and smaller-modulus tails near a phase zero, remain outside this argument.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 F15 beyond the exact index [implication | unchecked | class]

The order estimate in §1.1 costs neither a large-discriminant assumption nor local invertibility for the lattice identity. The packet theorem uses invertible ideal classes. A modulus for Proposition 7.1's relative error requires the remaining Fourier, sieve and real-test constants as well as a numerical $p_0$. The compactness proof of weak convergence still needs an effective dynamical theorem. The sextic `arithmetic.tex` (`614bf395`) and `entropy.tex` (`c9eceb9f` 266–284, 446–456) do not provide the quartic resolvent lemma.

**Possible extension to invertible sextic orders.** Write $d$ for the norm of the ordinary ideal's part above $q$, $P(\ell)$ for its local shell weight and $Z_q$ for the product of unit normalization losses. The dimension-six version of the ordinary-vector moment would give $q\sum_\ell P(\ell)d^{-1+1/12}\le Z_q\prod_{p\mid q}(1+6p^{-1/2})=\exp(O(\sqrt{\log(3X)}))$. In the tube time range where this is $\exp(o(t))$, split at $Y=e^{12t/13}$. For $d\le Y$ count trace products in $\mathcal O^\vee$ (covolume $\sqrt6/X$ on a primitive trace slice), then ideals away from $q$ dividing $(qz)\mathfrak D_K$. For $d>Y$ drop the dual constraint. If uniform slice and ordinary unfolding bounds give $e^{-t}Y\exp(o(t))$ and $Y^{-1/12}\exp(o(t))$, each saves $1/13$ before losses. First promotion test is the moving-order trace-slice covering radius $O(X^{-1/15})$ and its uniform compatibility with the shell unfolding. Entropy and full activity need a subsequent audit. No claim for noninvertible types.

**Row 25.** A CM field has a proper totally real subfield in these degrees. A dihedral quartic has partition orbit sizes $1,2$ and a reducible cubic algebra. Cyclic or dihedral sextic CM fields also fail the packet hypotheses. Only the scalar-lattice reasoning survives this change. A separate CM candidate is to clear the symmetric reflex norm by $b_E=\prod p^{\lfloor v_p(\Delta_E)/2\rfloor}$ using one embedding per conjugate pair. Split trace-dual coordinates have losses $d_\mathfrak p/e_\mathfrak p$ from the different. Summing on one reflex support costs half the discriminant valuation before rational descent. The first check is that the polarized **integral** image contains $b_E\mathcal O_K$ in the actual model, including polarization factors at 2 and 3. No CM height assertion here depends on this proposal.

On the non-CM side take a fixed primitive totally real field, a nonrational unit $\beta$ and $j=\beta/(\prod_{i=1}^N p_i)^N$ with $2^i<p_i<2^{i+1}$. Nonintegrality excludes CM. Archimedean positive parts eventually vanish, pole height is $H=N\sum\log p_i$, largest rational-prime share $\le2H/N$ and support height $H/N$. A fixed fraction at a single pole is unavailable. A new lower bound on canonical heights for diffuse poles or an independent factor theorem is needed.

### 2.2 F3 and the archive [implication | unchecked | class]

The six-exponential count in [row 09](../../statements_only/statements_only/ClassGroupsAndFields.lean#L53-L82) requires $d,\ell\le g$ where applicable. At $g=2$ that excludes the two new indices in §1.9. At $g=5$ it already asks for exponent $1/6$. A fixed exponent in degree two or three cannot yield arbitrary $g$ or the full supported-field and Malle assertions. The next missing arithmetic input in §1.2 is subpower control on the cubic 2-torsion **sum** including the number of cubic fields.

For [Artin](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) the monomial case uses Hecke induction with actual inertia factors. The Dirichlet and Eisenstein strips give control for the indicated abelian factors, including subfields of extensions abelian over $\mathbb Q(\sqrt{-3})$ by factoring the top zeta and using index-two induction. A general irreducible numerator may have signed orders. For [ERH](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12), reflection gives at best $1/8\le\Re\rho\le7/8$ for those families. The full pole-cleared zeta for every number field and equality to $1/2$ require separate input. A strip on these factors gives no improvement of the distinct $0.8322975\ldots$ escape estimate.

### 2.3 F16 against rows 24, 25 and 41 [implication | unchecked | class]

**The ZP proof chain.** `01-introduction` 34–97, 200–253 disclaims uniform effective counts. `02-sequences` 120–201, 259–335 separates scales and yields a complementary real projector. `04-high` 28–113 uses Newton expansion and real quantifier elimination on a positive rational box. `05-minimal` 24–54, 105–225 obtains bounded-height equations from independent evaluation rows and minors, then uses descent and Northcott. `06-arithmetic` supplies the positive intersection from §1.4. `07-index` 13–60, 274–300 uses weights $1/(n_i b_{i\ell}^2)$. `08-cut` 52–99, 121–281 projects by a norm and bounds persistent components including conjugates. `09-finiteness` 11–76 passes from universal non-density to finite optimal subvarieties using Barroero–Dill. The lower gap and mixed upper bounds in §1.4, as well as the choices of scales and finite lists in these steps, require quantitative estimates for promotion.

The three $\mathcal A_2$ papers give more specialized estimates. In the elliptic-square case (`91d01e96` 62–99 and introduction `4d6f0dfd`) $h(t)\ll d^u$ and the geometric order discriminant $\Delta\ll(dh)^v$ would give orbit exponent $1/((u+1)v)$ after bounded lift degree. The quaternionic paper (`6da99c9b` 547–579, `859e9bb0` 186–304) uses full indefinite division endomorphisms, polynomial heights on a fixed curve, definable counting and a monodromy contradiction. The elliptic-times-CM paper (`9796371b` 174–189, 613–626, 847–1022) has $D_{\rm CM}\ll d^4$, gluing index $\ll d^{21}$ and complexity $\ll d^{42}$ with curve-dependent constants. These do not give prescribed uniform model coefficients.

**[HeightConjecture](../../statements_only/statements_only/HeightConjecture.lean#L217-L308).** Write $X=(\log|\Delta_K|+\sum_{v\in S}\log Nv)/D$. The target is a stable top-form upper bound $(g/2+1/(n+1))X+\operatorname{ack}(28,g+n+D+5)$, an exact GLB, eventual model comparisons, degree stability, sharpness and occurrence in families. A positive normalized intersection on a subvariety goes in the other direction. In §1.4's mixed setting one conditional use is $h_{\rm st}(A)\le h_{\rm st}(E)+h_{\rm st}(Y)+\tfrac12\log|H|$. With $l\ge4D$ distinct poles choose one with $\log Nv\le DX/l$. The pole cost $2kDX/l$ is then $\le kX/2$. The missing inputs are the elliptic slope, a numerical CM bound and the top-form comparisons. Start with the elliptic slope on this restricted locus.

**[LangSilvermanConjecture](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L379).** If $E$ is the sole non-CM elliptic block and $Y$ is CM, the good-reduction premise of §1.4 holds potentially. For one pole $Nv\le(2D)^{2^{20}g^6}$ the graph order is at most $U=(2D)^{2^{24}g^7}$ by $4+16k^2+4k(1+2^{20}g^6)<2^{24}g^7$, $k=g-1$. Factoring multiplication by $\exp H$ through addition gives a reverse isogeny of degree $\le U^{2g}$. Orthogonality of nonisogenous blocks splits the canonical height with cost $(\exp H)^2$. This removes a kernel-size hypothesis on this subclass. One still needs the factor height theorems for restricted embeddings, descent of generating sets, original-field model and regulator bounds and the literal floor-square-root counting estimate within $(2D)^{\operatorname{ack}(32,g)}$. The first test is the elliptic lower bound with diffuse poles. Simple non-CM factors in higher dimension do not have this splitting.

**[ZilberPinkHeights](../../statements_only/statements_only/ZilberPinkHeights.lean#L204-L395).** Here is a possible quantitative step, under the source's persistence and slicing hypotheses. Let $c_\ell=\operatorname{codim}J_\ell$, $c=\sum c_\ell$, $q$ the number of distinct conjugates, $D_\ell$ the multidegrees. Suppose $c$ generic restored equations isolate each sliced product and all have weighted order $\ge\epsilon$ with weights $1/D_\ell$. For their local ideal $I$, every element of $I^m$ has weight $\ge m\epsilon$. Counting monomials below this weight yields length at least $(m\epsilon)^c\prod D_\ell^{c_\ell}/c!+o(m^c)$. The graded generators give length at most $\binom{m+c-1}c\ell(R/I)$. Bézout cancels the multidegrees, giving the candidate
$$
 q\prod_\ell\deg J_\ell\le\frac{c!}{\prod_\ell c_\ell!}\epsilon^{-c}.
$$
Verify the common generic slice simultaneously at every conjugate before promoting it. To control ratios one also needs small integral equations. For isolated points with common degree $D$, coefficient norm $\le e^{BD}$ and order $\ge\epsilon D$ a possible determinant method takes $N$ generic perturbed combinations and a linear form $L$ in $\mathbb P^N$. At degree $N(D-1)+1$ assign monomials divisible by $X_0$ to $L$. Only $\binom{ND}{N-1}$ rows use expensive degree-$D$ equations. This saves the extra factor $D$ in the naive exponent. The first missing check is specialization of the corresponding evaluation factors with full local multiplicity in the lowest perturbation coefficient. A degree bound by itself never bounds the needed coefficients. The archive also requires pure model existence, bounds in arbitrary models, Lie and field comparisons, the $D^{1/e}$ count and the mixed model equations and heights at the actual `ack 20` iterates and `ack 26` budget. The abelian finiteness argument alone does not supply them.

### 2.4 F20 remaining gaps and neighboring rows [implication | unchecked | class]

* **Row 27.** The combined criteria are $\kappa\ge1/2$ or representatives with $4ab<D$ in §1.5. For generic geometrically integral fibre, geometric reducibility occurs at finitely many finite levels by the closed reducible locus of fixed-degree homogeneous forms. Outside finitely many primes a Frobenius-fixed multiplicity-one component has a smooth residue point away from the other components by bounded-degree point estimates. Hensel lifts every value in that residue class. A bad root has at most one lift class left modulo $p^2$. This suggests a complete first-order local defect $g_p/p+O_F(p^{-2})$. Verify specialization of the exceptional pencil at all large primes before using it as a converse. Even the everywhere geometrically integral example $y^2+x^6+x+1$ has zero sieve dimension over every algebraic shift. A square of a monic cubic would have all lower coefficients forced to zero by degrees five through three and could not have the linear term. Coercivity handles that example. General lattice-bounded, real-noncoercive polynomials and pure leading powers need a further argument.
* **Sectors.** A translated lattice grid of side $d+1$ fits inside any positive aperture. Finite differences give rational coefficients and global integer-valuedness. Lattice lower boundedness outside the sector is unavailable. On a polynomial section of coordinate degree at least two and coordinate weight $\le1$, $w^i,tw^i$ remain independent and yield rank $\ge2T-O(1)$. Affine lines can occur only in leading zero directions. If no direction has directional degree $\le1$ identically, the intercept equations leave finitely many such lines. An infinite lattice ray in the sector on which the polynomial is affine either repeats or fills a progression, which collides with outputs of the same lattice residue class far in the interior. Thus bounded linear representatives and the directional hypothesis exclude $d\ge5$. The first gap is controlling escaping representatives, including boundary rays and the omitted directions. For a rank-one quadratic leading part $\lambda(ux+vy)^2$, $\lambda,u,v\in\mathbb Q$, $\lambda>0$, $u,u+\alpha v>0$, the leading area is $\alpha/[2\lambda u(u+\alpha v)]$ times the level. Counting with $O(\sqrt N)$ boundary error forces $\alpha(1-2\lambda uv)=2\lambda u^2$, hence a rational slope. This still needs degree and rank reduction.
* **[Row 22](../../statements_only/statements_only/FueterPolyaConjecture.lean#L15-L40).** Any positive shift dimension excludes surjectivity on natural or signed integers even after clearing denominators. Full `FewIfBelow` would imply `NotOntoNat`. In the graph argument injectivity on $\mathbb Z^2$ also excludes polynomial sections integral at one point, since an entire lattice residue class would have to lie on one curve. The quadrant requires degree reduction and quadratic classification. Unrestricted `NoIntPairing`, `NoRatPairing` and the printed large odd-power injectivity bound require other inputs.
* **[Row 19](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L63).** A separate restricted approach only needs **one** multiplicative factor $S$ scalable to nonzero points of logarithmic height $\le\log N$ inside the given field. Put $L=\log N,W=\log L$. Record valuations at norms $>\sqrt L$. Their total absolute size is $\le K=4dL/W$. Each fibre has size $\le M=(20dL)^{d(\sqrt L+1)}$ by counting small valuations, unit-width archimedean log boxes and packing unit ratios of modulus $\le e$ (distinct integral differences have a conjugate of modulus $\ge1$). A random choice of signs retains at least $2^{-K}|S|$ in one orthant. No large valuation cancels there. Each ordered $h$-fold product has at most $h^{hK}M^h$ representations by distributing valuations. With arbitrary other nonzero factor $V$, Plünnecke would give
$$
 |SV|\ge |S||V|/((2h)^K M |V|^{1/h}).
$$
Take $h=2(n+1)$ in `ThreeSets`. The printed $T_9(10^9(n+1)^2+d)$ gives $W\ge100dh(n+1)$ so $K\log(2h)+\log M<L/(2(n+1))$. For `ManyTerms` take $N=|A|$, the given $h$ and $b=10^9h^4(n+1)^2+d$. Above $T_9(b)$ the required cost is $h(K\log(2h)+\log M)<L/(n+1)$, allowing $2^h$ to restore zero. Below it use $2^h T_9(b)^h\le T_9(b+1)$. The first review is the uniform fibre-count and packing constants. Arbitrary sets supply no such one-sided height bound. F20's large-prime cuts alone give no substitute.

### 2.5 What remains after folding [implication | unchecked | class]

For R11 try to prove simultaneously $\mathcal E/|C|^2\le q^{\lambda+o(1)}$ and $s\le q^{\theta+o(1)}$ with $m\lambda<(m-1)(1-\theta)$ on the selected depths with injective boxes. This would contradict §1.6 when $p$ is fixed. Unweighted Fourier Hölder alone gives neither bound. For the [Dedekind](../../statements_only/statements_only/DedekindConjecture.lean) degree-37 test, the first missing lemma is $3Q_2+4Q_3\ge0$ at each actual relevant ordinate. Even proving that inequality only treats one quotient. Entire Artin functions require all irreducible orders and control at all points.

### 2.6 A second Skolem route and its precise limit [implication | unchecked | class]

The [§S route](astra63_w20_41file_archive_closure_map_and_standalone.md#L104-L170) uses effective Vojta, a toric modification, two truncated inequalities and an infinite-place proximity bound. The log measure in §1.8 controls polynomials in fixed logs. Interpolation at an unknown time $t$ produces $\exp_p(tL_i)$ as well. Proximity there gives neither integer membership nor a last integer zero. Even a computable $D$ would still leave those obligations and a change of place.

The implication in §1.10 supplies a restricted alternative. Its transversality argument needs simultaneous coprime equations. Without the smooth minimum condition it gives no late-zero test for an individual hypersurface. For arbitrary phases and repeated roots the missing estimate is as follows.

[Row 31](../../statements_only/statements_only/SkolemPositivity.lean#L110-L213) requires computable **strict** $u_{Pm+r}D_m>0$ on every nonempty class, retaining entire polynomial coefficients, followed by the stated decisions and dichotomies. One needs an effective archimedean lower bound beating $C(1+m)^k(\rho'/\rho)^m$ after normalization, including exclusion of late zeros. [Row 32](../../statements_only/statements_only/SkolemProblem.lean#L84-L181) has seven conjuncts. In addition to computability the zero, periodicity and sign claims must fit `skolemExplicit` and `signsExplicit` including transient, first representatives and a bounded negative witness. No threshold for that generality has been extracted.

## 3. HUNCHES & UNEXPLORED BRIDGES

**[conjecture | unchecked | class]** The hardest coercive endpoint in §1.5 has a Puiseux prefix with $2q=d$ and highest exponent two after substitution. It exhausts the leading cluster in conjugate pairs. Try to recover an integral shear or a bounded-denominator approximate square from the product over the prefixes. The test is whether the residual level becomes a norm represented by a binary quadratic form, or admits strict graph weights. The example below forces allowance for a logarithmic endpoint. This is a heuristic for a subclass. It gives no criterion for real-noncoercive branches.

**[conjecture | unchecked | class]** For the four-point test look for a place-by-place estimate on the *combined* quantity $3Q_2+4Q_3$ after smoothing the divisor. The scalar identity makes this the least positivity required here. No Euler-product inequality producing it is known from this intake.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**[counterexample | independent_audit | class]** For $k\ge2$, $F_k=(x-y^k)^2+y^2$ is real coercive of degree $d=2k$ with pure leading power. Its image equals the sums of two squares by the integral shear. In every representation of $2\cdot3^{2m}$, reduction modulo three forces both square roots divisible by three, repeatedly. Hence $|y|=3^m$, $|x-y^k|=3^m$, $|x|\ge3^{mk}-3^m$. Balanced representative weight $a<d/4$ is impossible. Landau–Ramanujan rules out a uniform power saving on this class while giving exactly the requested logarithmic order.

**[counterexample | independent_audit | class]** Ambient height cannot be recovered from the two restricted curvatures alone. Fix a genus-two curve in its Jacobian and use $C\times\{0\}\subset J(C)\times E_j$ with product polarization. Vary rational $j\to\infty$. The separate and difference restrictions are unchanged, with nonparallel generic tangents giving positive difference degree, while stable ambient heights are unbounded by the elliptic height comparison. Likewise the degree-one point $[1:n]$ has unbounded coordinate height. Any integral polynomial vanishing at $n>0$ has a nonzero coefficient divisible by $n$ after removal of powers of the variable. These examples leave the support-dependent and input-height-dependent archive inequalities intact.

**[counterexample | independent_audit | instance]** Over $\mathbb Q\times\mathbb Q(\sqrt2)$ the element $(1,0)$ has trace one, norm zero and belongs to $\mathbb Z\times p^a\mathcal O_{\mathbb Q(\sqrt2)}$ for every $a$. The field-norm step in §1.1 cannot carry through this resolvent. In the split local sextic order $\mathbb Z_p+p\mathbb Z_p^6$, simultaneous positive valuations have probability $1/p$ under additive Haar by the shared residue. Independent coordinates would predict $p^{-6}$.

**[counterexample | independent_audit | class]** For $u_n=4^n-4^t$, $v_3(u_{t+3^j})=j+1$ by lifting the exponent. Each value is nonzero. Extrapolating smallness to equality at a large integer is invalid even with a known isolated zero. The checker tests $1\le j\le9$ by modular powers.

**Withdrawal [theorem | independent_audit | instance].** The October 6, 2026 notice at [`Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md) lines 4–19, README blob `b008f01e02d141030153610398c37b7b5a31c261`, replacement PDF `77ef6a3741f2257db7fe853f96a9af7f0f654f9d`, names the former manuscript revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. The proof assigned $+1$ to each reverse trace. Opposite source orientations of the standard cusp branches give **$-1$**. Starting at $I(f_1)=-m$, $m>0$,
$$
 I_{\rm new}=I(f_1)-m=-2m\ne0 .
$$
Eliashberg–Murphy cancellation requires zero signed count. The dependent oriented surgery and embedded brane construction lose that premise. `history.md` 101–111 groups the notices under October 7, including Kuga–Satake and K3 products (`f5c9294c`, `7d0be5e0`). This checks the notices, without reconstructing the superseded manuscript. The mathematical statement's truth is left open. Current `CONTENTS.md` 755–806 and `lean/docs/032.md` 1–21 cover rational Hodge classes on CM abelian varieties. Do not mark all of F32 withdrawn.

### Proposed rows for `ACTIVE_ERRATA.md`

These are proposals only. The operator reserved tracked files. Each row concerns a specific inference or attribution. The degree-37 and SC-20 witnesses concern constraint systems, without asserting a genuine Euler product realizing them.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `7e9fa24` §2.1 | Quartic and sextic Prop. 3.1 / Lemma 3.2 give the same profile | ERRATUM | Quartic Lemma 7.2 (7.3) only. Scalar image gives exponent 2/3. The profile cutoff is distinct from the convergence rate. | Intake 2 §1.1 |
| F15 transfer | Field norm controls reducible resolvents and sextic valuations decouple | REFUTED | Trace-one zero divisor and shared-residue probability $1/p$ defeat the respective steps. | Intake 2 §§2.1, 4 |
| `7e9fa24` §2.1 | F3 lacks an explicit usable gap | QUALIFIED | Dirichlet strip gives $\log(3)/8$. Finite determinant deduction gives $1/2304$ for both parities under §1.3 premises. | Intake 2 §1.3 |
| F16 transfer | Subvariety curvature or geometric degree alone bounds the ambient height or model coefficients | REFUTED | Vary the unused elliptic factor or the degree-one point $[1:n]$. Supply ambient and input-height comparisons. | Intake 2 §§1.4, 4 |
| F20 transfer | Power-free inputs give all binary levels, or strict graph weights cover pure leading powers | BARRIER | Use the graph theorem with representatives. Integral shears of two squares attain the logarithmic endpoint. | Intake 2 §§1.5, 4 |
| Intake 2 local sieve | Exactly the valuation-one classes are missing | REFUTED | At 31 also lose 232 and 729 modulo 961. First-order dimension is unchanged. | Intake 2 §1.5 |
| `7e9fa24` §§1.2, 4 | Cyclic eighth ratios 245.43 and 15707.8 | ERRATUM | For $4(m-1)<1032$ count $\sum_{j=0}^3(-1)^j\binom8j\binom{4m+3-jm}7/m^4$. At 8 and 32 the ratios are $126583/512$ and $514947511/32768$. The leading $151/315$ stands. | Intake 2 `folding` |
| `7e9fa24` KC-SYMQ-1 | A universal cubic loss for all supports or no PSD fold with primitive modes | QUALIFIED | Complete-refresh Boolean noise fails for every size above two. Slot Gram folding works, with exact recovery loss $n/p$ and support-dependent concentration. | Intake 2 §1.6 |
| R12 extension | Three-point PSD plus class squares implies regularity of degree 37 | REFUTED | $(3,2,2,-2,1)$ passes 34,220 triples with order $-1$. Require the weighted four-point sign. | Intake 2 §1.7 |
| SC-20 extension | Positive bounded transform or off-axis quartet supplies a PSD kernel | REFUTED | Gram determinants $-24$ and $-121/3600$. Retain the line premise at 41959. | Intake 2 §1.7 |
| `7e9fa24` 93,119 | `PadicLogarithms.lean` 508 or 511 and both constants unpriced | ERRATUM | Comparator 54–60, `Measure` 114 chooses $C=1$. Price the finite-type exponent, $p,k$, the time variable and the infinite place. | Intake 2 §§1.8, 2.6 |
| F382 transfer | Small p-adic residual implies exact integer zero | REFUTED | $4^{t+3^j}-4^t$ has valuation $j+1$ and is nonzero. | Intake 2 §4 |
| `adc7f124` | Reverse cusp stabilization supplies $+1$ | REFUTED | October 6 notice gives $-1$ and $I_{\rm new}=-2m$. Retire the dependent proof only. | Intake 2 §4 |

## 5. DO-NOT-REDO & KILL CRITERIA

1. **IF** a denominator estimate uses the field norm on a decomposed resolvent **THEN** stop at the zero divisor. **IF** only a shell cutoff is explicit **THEN** retain the dynamical threshold.
2. **IF** an argument uses zeta alone for nonprincipal twists **THEN** require the Dirichlet theorem. **IF** it loses a logarithm at $g=2$ **THEN** do not charge a fixed constant for it.
3. **IF** a curvature perturbation lacks a positive second degree, weighted gap or mixed-intersection cost **THEN** withhold numerical promotion. **IF** a model estimate controls only degree **THEN** test $[1:n]$.
4. **IF** $4ab\ge D$ **THEN** stop claiming a graph power saving. **IF** $\kappa<1/2$ **THEN** require another saving for `FewIfBelow`. Check the angular domains separately.
5. **IF** a primitive argument uses pointwise monotonicity **THEN** test the projected delta. **IF** it uses unrestricted Boolean noise **THEN** test the refresh cubic term. **IF** only three-point or absolute-growth data support an Artin sign **THEN** apply §1.7 before any new computation.
6. **IF** a Skolem proof supplies only a root isolator, a finite-height search or p-adic smallness **THEN** require a last-index and strict-sign estimate for each nonempty progression. **IF** the October 6 eightfold cancellation appears **THEN** reject it until a new construction proves the zero signed count.

**Next attack.** Classify the coercive $r=d$, $2q=d$ Puiseux prefixes under integral shears. Start by proving or disproving that the quadratic-growth obstruction in §4 is forced after passing to finitely many congruence classes. Success would address a concrete uncovered part of row 27. Gate C stays 0/6.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] Every cubic order shell has G0 <= I <= G0 H^(2/3). [implication | independent_audit | class] The Dirichlet strip gives log(3)/8 for both signs and the odd quadratic torsion endpoint. The weighted graph theorem gives a power saving for every coercive rational binary polynomial of degree above two with non-pure leading form. [theorem | independent_audit | finite_test] AWS rejected 74/74 mutations."
  open_assumptions: "Imported papers and solution modules lack a kernel replay here. General torsion sums, effective global packet and height constants, all lattice images and angular sectors, arithmetic signs, uniform p-adic thresholds and general phase lower bounds remain open."
  hunches: "Classify quadratic growth along maximal Puiseux clusters under integral shears. Seek the weighted four-point sign directly."
  refuted: "Three-point PSD sufficiency for the degree-37 sign, unconditional Boolean noise transfer, strict graph savings for all pure powers, curvature-only ambient height bounds and reverse cusp cancellation. Proposed errata in report section 4."
  do_not_redo: "IF only three-point positivity is available THEN use the negative-order witness. IF only a p-adic residual is available THEN require integer isolation. IF the reverse trace is charged +1 THEN stop."
  gate_c_delta: "0/6 unchanged. No new complete file among the 41."
  research_leverage: "HIGH — Four-point classification of a signed-order obstruction and a graph reduction covering new row 27 classes."
  audit_needed: "Review imported analytic and affine estimates, the moving-order sextic extension, high-index specialization and the archive comparisons of sections 2.1 to 2.6 before promotion."
  next_attack: "Classify the pure-power coercive endpoint with 2q=d under integral shears and finite congruence splitting."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md f767976339979eaa5550ecd1950a223e6bbbcc5230b352c124adb61708d38b1a"
    verifier: "attacks/checks/astra63_w20_intake2_oai_backcatalog_check.py 9005f9cc93adacf67a47fa161d1cc8681c794690ce06fbcd7b9f09889193a99c"
    inbox: "wiki/inbox/20261213-025119_astra63-w20_intake2-oai-backcatalog_9b2e.md cc97470e5ca394ade8919518901604baa4b2d786505249528017afa695189595"
```
