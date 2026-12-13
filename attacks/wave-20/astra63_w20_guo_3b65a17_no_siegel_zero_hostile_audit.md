# Hostile audit of the Wave 20 quadratic Frobenius minor

**VERIFIED_AIRTIGHT at paper level.** [R4 §1.2, lines 19–53](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L19-L53) at `3b65a17` needs **no repair**. For every fundamental discriminant $\Delta=-q<0$, it proves $L(1,\chi_\Delta)\ge 1/(1000\log q)$, with no exceptional conductor. The same estimate holds for $\Delta=+q>1$. The crux is a bound on **weighted inert mass**. Even at $q=3$, the printed determinant ceiling has more than $1.53056$ absolute slack against the lower bound that a mass of $120\log q$ would force. A direct contradiction from a small value of $L$ would give mass **above** $151.1\log q$.

**Scope.** This discharges the mathematical input in [Opus C10](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L29-L30) and confirms [Carbon Run 5 T2-C01](carbon_w20_crossfamily_audit_e18da90_3b65a17_31842f1.md#L78). A separate short argument below gives the actual logarithmic zero-free disk. That distinction matters to readers interpreting “no Siegel zero.” This review covers the input and its interfaces. It does not certify the rest of the all-CM argument, a formalization, a universal height theorem or ERH. **Gate C remains 0/6. Research leverage HIGH.**

## 1. LOAD-BEARING PROVED

### 1.1 Source pins and exact claim

**PROVED-FULL [theorem | independent_audit | class].** Write $q=|\Delta|\ge3$, $\Delta$ fundamental, $\chi(n)=(\Delta/n)$ the primitive quadratic Kronecker character, $\ell=\log q$ and $d$ the signed squarefree radicand. Thus $\Delta=d$ if $d\equiv1\bmod4$, and $\Delta=4d$ otherwise. Under this convention $|d|\le q$ and $\ell$ is always the natural log of the **conductor**. For every negative $\Delta$,

$$
\ell L(1,\chi) \ge \frac{2/5-20/3^{11}}{176} > 0.002272085792 > \frac1{1000},
\qquad q^{1/4}\le8000h_K .
$$

The intermediate lower bound even exceeds $1/441$. Only the second assertion uses the analytic class number formula. Lines 23–49 of R4 require no class number formula. The sign-independent proof below marks the one place requiring a different archimedean argument.

| Evidence | Immutable reference and SHA-256 |
|---|---|
| R4 | `3b65a17ace92950eb8626250f84bcb5715a64950`, whole report `9d3176a0a40da75eeaf8965233acb162c25a932619a22720e0ddc51d3c2cdcfe`. Lines 19–53 including final LF `d03688fde6ab0abc239be09a1bf8a66c294be1632ef8084416d893599fde5257` |
| Opus | `fe1ff447614f79f4ad6b2b264a4e11115b76734d`, [C10, review request and scope](opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md#L53-L67), whole report `728adfadcc3f441e58f8713dad8ed3b516f69ffd75508ed64a0da3ddef801d19` |
| Carbon | `0b4bcdea0f15b89a86e1114f2de8ee9dbdc1fd77`, [detailed replay](carbon_w20_crossfamily_audit_e18da90_3b65a17_31842f1.md#L155-L157), whole report `9853a87eae69eff3b0e4ffe26c788e3c2e36a343b5b951e56bdb678b24d11591` |
| Guo | Victor Zhenyu Guo, [*An explicit elementary proof of no Landau–Siegel zeros*, v1](https://arxiv.org/pdf/2610.30476v1), PDF `f3058ae2a77e5c8e277cf90ed0faf8f745b8b638442b3439dfbf230e93e47a7e`, matching R4 line 21 |

**Attribution check [theorem | independent_audit | instance].** Guo pp. 2–3 states a **real-zero gap** $(1-\beta)\ell>1/100$ for both signs and credits Kerr, Green and van Dijk for parts of the method. Proposition 3.1 on p. 5 bounds all inert mass up to $x$ by $(11/20)\log x+(29/60)\ell+6$. Pages 6–9 use coefficient counting, a quadratic remainder norm, $s_0=\lfloor p_0/30\rfloor$, Lemma 3.3 and (3.8)–(3.10). Pages 13–15 use the single-large-prime injection, with a logarithmic weight. R4 uses a rectangular matrix, $64$, $24$, $200$ and a positive sum at $1$. Its $1/1000$ is **derived locally**. No theorem of that PDF, no other announced breakthrough and no presumed behavior of exceptional zeros enters the proof below. The PDF check concerns attribution and the relevant mechanism, not an audit of all its independent constants.

### 1.2 Lines 23–27. The prime estimates with both errors charged

**PROVED-FULL [theorem | independent_audit | universal].** Let $\theta(t)=\sum_{p\le t}\log p$ and $P(t)=\sum_{p\le t}(\log p)/p$. For integral $a\ge1$ the product of the primes in $(a,2a]$ divides $\binom{2a}{a}\le4^a$. Sum over powers of two up to the least $2^k\ge t$. Thus $\theta(t)\le(2^{k+1}-2)\log2<4t\log2<3t$ for real $t\ge2$. For integral $t\ge2$,
$$
tP(t)-\theta(t)\le \log(t!)\le tP(t)+t\sum_{n\ge2}\frac{\log n}{n(n-1)}.
$$
The right error is the entire higher-prime-power cost. The series is at most $\frac12\log2+\int_2^\infty 2\log x\,dx/x^2=1+\frac32\log2<4$ by monotonicity and $1/(n(n-1))\le2/n^2$. Compare with $t\log t-t\le\log(t!)\le t\log t$ to obtain $\log t-5\le P(t)\le\log t+3$. In particular for the **integer** endpoints $Y=q^{24}$ and $X=q^{200}$ the difference is at least $176\ell-8$. No prime number theorem or equidistribution estimate has entered.

### 1.3 Lines 29–31. Rank, including every exceptional-looking case

**PROVED-FULL [theorem | independent_audit | class].** Put $I=\sum_{Y<p\le X,\ \chi(p)=-1}(\log p)/p$. If this set is empty, $I=0$ and skip to §1.7. Otherwise take its largest member $M$. Then $M>Y\ge3^{24}=282429536481$, $M\le X$. In particular all interval primes are odd, unramified and prime to the index (at most two) of $R=\mathbf Z[\sqrt d]$ in $\mathcal O_K$. The potentially exceptional conductors $3,4$ and the first real conductor $5$ are already covered. There is no transition to a different asymptotic proof.

Set $S=\lfloor M/64\rfloor$, $m=\lceil\sqrt M\rceil$, $n=MS$. We have $M/128\le S<M$, $m-1<\sqrt M$, $2m<M$, $2m(m-1)>m^2\ge M$. The grid uses $0\le u<m$, $1\le v<m$. At $z=u+v\sqrt d$, $w=u-v\sqrt d$ take both coordinates of the following element of $R$ for each $0\le j<S$, $0\le r<M$, $0\le s<S$,
$$
(\partial_Z^j (Z^r W^s))(z,w)=
\begin{cases}
r(r-1)\cdots(r-j+1)z^{r-j}w^s&j\le r,\\
0&j>r.
\end{cases}
$$
The empty product is one. There are $2m(m-1)S$ rows, $n$ columns. The column-kernel test takes coefficients in $\mathbf F_M$. Since $(d/M)=-1$, the quotient $R/MR$ is the field $\mathbf F_{M^2}$ with basis $1,\tau$, $\tau^2=d$ and $\tau^M=-\tau$. The following argument takes place in this field.

1. A nonzero kernel polynomial $f$ gives a **nonzero formal polynomial** $g(T)=f(T,T^M)$, since the $r+Ms$ are exactly $0,\ldots,n-1$. There is no reduction of exponents as polynomial functions.
2. Both zero coordinates give zero evaluation at $u+v\tau$. Frobenius gives the conjugate evaluation, including the corresponding swap of $z,w$. All $2m(m-1)$ points are distinct by basis uniqueness and the two disjoint signed ranges of $v$ modulo $M$. The restriction $v\ne0$ eliminates all Frobenius-fixed points from this grid.
3. The formal derivative of $T^M$ is identically zero in characteristic $M$. Induction gives $g^{(j)}(T)=(\partial_Z^j f)(T,T^M)$. The coefficients of the expansion at each point through degree $S-1$ vanish because $j!$ is invertible **at $M$**. Thus each point is a root of order at least $S$, exceeding the available degree in total. This is univariate interpolation. The graph $W-Z^M=0$ also has $W$-partial one, so even a geometric smoothness concern introduces no exception.

Hence rank $n$ modulo $M$. Fix $n$ rows giving an integral determinant $D_0\not\equiv0\bmod M$ **once**, before touching any other prime. Rank over $\mathbf Q$ alone would suffice for a nonzero minor. This proof gives the stronger unit condition. In particular later divisibility at $M$ itself must cost zero, which it does.

### 1.4 Lines 31–35. Archimedean determinant

**PROVED-FULL [theorem | independent_audit | class].** For $d<0$, $|a+b\sqrt d|^2=a^2+|d|b^2$ bounds each squared coordinate. For **either** sign the coefficient norm $\|a+b\sqrt d\|=|a|+\sqrt{|d|}|b|$ dominates both coordinates and is submultiplicative by direct multiplication. Hence both $z,w$ have norm at most $(m-1)(1+\sqrt{|d|})<2\sqrt{Mq}=:B$. This second norm avoids all cancellation between the two real embeddings.

For $j\le r$, the falling factorial is at most $M^j$, **already including** the $j!$ in $j!\binom rj$. Since $B\ge1$, every entry is bounded by $M^S B^{r+s}$. Hadamard applied to columns, on the fixed rows and **before** any substitutions, gives
$$
|D_0|\le n^{n/2}M^{Sn}B^{n(M+S-2)/2}.
$$
Here $\sum_{r,s}(r+s)=n(M+S-2)/2$. Thus $T=2\log|D_0|/(nM)$ is bounded by
$$
\frac{\log n}{M}+\frac{2S}{M}\log M+
\left(1+\frac{S-2}{M}\right)\log B
\ \le\ \frac{2\log n}{M}+\frac{2S}{M}\log M+(1+S/M)\log B.
$$
Even Leibniz with $n!\le n^n$ gives the looser printed version. No additional row-count, determinant-squared, complex-conjugation, Cauchy-radius or $\pi$ factor occurs. The off-diagonal binomials will never be charged here. With $y_0=3^{24}$, $\log n\le2\log M$, $\log M\le200\ell$,
$$
T/\ell\le \frac{800}{y_0}+\frac{400}{64}+
\frac{65}{64}\left(\frac{201}{2}+\frac{\log2}{\log3}\right)
<108.961101<108.97<112 .
$$
Carbon's short `108.96` is rounded. The detailed `108.97` is a valid strict upper bound. Even a literal $108.96$ ceiling on the determinant itself follows by using $M^{S-1}$ and, for the imaginary sign, $|z|,|w|<\sqrt{M(1+q)}$ in place of $B$.

### 1.5 Lines 35–39. Integral triangularity and the dangerous derivative

**PROVED-FULL [theorem | independent_audit | class].** For each inert prime in the interval set $k=k_{rs}=\min(\lfloor r/p\rfloor,S-1-s)$. The replacement expands as
$$
Z^{r-pk}W^s(Z^p-W)^k
=\sum_{i=0}^k(-1)^i\binom ki Z^{r-pi}W^{s+i}.
$$
Both exponents are nonnegative and stay in the rectangle. The leading coefficient is one. Every other summand strictly decreases $r$. In any order increasing in $r$ the transition is $I+U$ for a strictly triangular **integer** matrix $U$. Its determinant is $1$, and even its inverse is a finite integral geometric sum. Evaluation and taking coordinates are linear. Hence the same selected square matrix is right-multiplied by this unimodular matrix. No inverse factorial, division by a class-group order, or prime-dependent reselection of rows occurs.

Write $F=Z^p-W$. For every grid pair, $F(z,w)\in pR$ since $(u+v\sqrt d)^p\equiv u-v\sqrt d\bmod pR$ by Euler's criterion. This holds even if $p\mid v$, $p\mid u$, or the grid has collisions modulo $p$. For $1\le a\le p$ the derivative is $p(p-1)\cdots(p-a+1)z^{p-a}$, and for $a>p$ it vanishes. In particular the $p$-th ordinary derivative is $p!$, divisible by $p$. Every term of the ordinary Leibniz expansion differentiates **each of the $k$ copies** some number of times, possibly zero. Each contributes one factor of $p$, and the multinomial coefficients are integral. The prefactor $Z^{r-pk}W^s$ only has to be integral. R4's “each factor” at line 39 refers to the $k$ graph factors. The prefactor alone need not be divisible by $p$.

Thus for *every* derivative order the value lies in $p^kR$, equivalently both integer coordinates are multiples of $p^k$. This is stronger than reduction at a single prime of a split algebra. We used the explicit free order $R$, for which the congruence is coefficientwise. No assumption of principality or any statement about norms in a nonmaximal order is needed. The potentially large common row factors $j!$ remain inside the determinant. Neither an extra lower-bound credit for them nor a cancellation of them is legitimate without separate accounting.

In particular
$$
v_p(D_0)\ge E_p=\sum_{r,s}k_{rs}
=\sum_{i=1}^{\min(S-1,\lfloor(M-1)/p\rfloor)}(M-pi)(S-i).
$$
The second form counts the cells with $k_{rs}\ge i$ and independently tests the implementation. It gives $E_M=0$. The matrices for different primes need not commute. Their equal determinant implies $\prod_p p^{E_p}\mid D_0$ by coprimality of the prime powers.

### 1.6 Lines 39–43. Exact accumulation and the small-conductor minimum

**PROVED-FULL [theorem | independent_audit | class].** Set $b=\lfloor M/Y\rfloor$. Then $b/S\le128/Y<1/100$. For $s=0,\ldots,S-1-b$, the width allows all $\lfloor r/p\rfloor$ factors because $p>Y$. Thus, in this order,
$$
E_p\ \ge\ (S-b)\sum_{r=0}^{M-1}\left\lfloor\frac rp\right\rfloor
\ \ge\ .99S\sum_{r=0}^{M-1}\left\lfloor\frac rp\right\rfloor
\ \ge\ .99S\left(\frac{M(M-1)}{2p}-M\right).
$$
The middle step uses a nonnegative integer. Using the potentially negative rightmost bracket before replacing $S-b$ by $.99S$ would leave a sign gap. The source explicitly avoids it. Multiply by $\log p$, sum and divide by $nM/2$. The full floor charge is $2\sum_{\rm inert}\log p/M\le2\theta(M)/M\le6$. Taking the **largest** inert prime is what makes the upper endpoint here $M$ instead of $X$.
$$
T\ge .99\big((1-1/M) I-6\big).
$$
If $I\ge120\ell$ then
$$
T/\ell\ge .99\big(120(1-1/y_0)-6/\log3\big)>113.39317899>112.
$$
The excess of this lower bound for $T$ over $112\ell$ is at least $(.99\cdot120(1-1/y_0)-112)\log3-5.94>1.53056356$. This is the comparison **after** the additive error. Comparing only $118.8$ with $112$ would be insufficient. All replacements are monotone in the required directions uniformly in $q,M$. Thus $I<120\ell$, also in the empty branch. There is no need to locate any particular inert prime near $X$.

The [rational endpoint certificate](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L318-L375) uses $\log z=2\sum_{i\ge0}w^{2i+1}/(2i+1)$, $w=(z-1)/(z+1)$ at $2,3$, truncating before $i=32$ with upper tail $2w^{65}/(65(1-w^2))$. The decimal inequalities above are outward weakenings. There is no numerical continuity assumption between tested conductors.

### 1.7 Lines 45–49. Split primes, the hyperbola and both directions of the contradiction

**PROVED-FULL [theorem | independent_audit | class].** No prime above $Y$ divides the conductor. Write $J=\sum_{Y<p\le X,\ \chi(p)=1}\log p/p$. Then
$$
J=P(X)-P(Y)-I>56\ell-8\ge(56-8/\log3)\ell>48.71808\ell>40\ell.
$$
For $a=1*\chi$, $a(p^j)=1+\chi(p)+\cdots+\chi(p)^j$ equals $j+1$, the even-exponent indicator, or $1$ according as $p$ splits, is inert or ramifies. Multiplicativity gives $a\ge0$. With $H(t)=\sum_{n\le t}a(n)/n$,
$$
H(X)-H(Y)\ge 2\sum_{\rm split}\frac1p\ge 2J/\log X\ge 2/5.
$$
This controls a weighted sum. No claim about the proportion of primes in an individual dyadic interval follows.

For real $t\ge Y$ let $b=\lfloor\sqrt t\rfloor$ and $A(t)=\sum_{n\le t}a(n)$. Partition by the character index $j$ to get the exact formula
$$
A(t)=\sum_{j\le b}\chi(j)\lfloor t/j\rfloor+
\sum_{i\le b}\sum_{b<j\le t/i}\chi(j).
$$
Indeed $j>b$ forces $i\le b$. There is no duplicate middle square. The character is nonprincipal with zero period sum. A sum over **any** interval is bounded by $q$, even by $q/2$ after deleting full periods and taking the shorter of a remaining cyclic interval and its complement. Summation by parts starting at $b+1$ bounds the tail of $\sum\chi(j)/j$ by $q/(2(b+1))$. Consequently for $L=L(1,\chi)$,
$$
|E(t)|:=|A(t)-tL|\le b+\frac{qt}{2(b+1)}+\frac{qb}{2}
\le (1+1/q)q\sqrt t\le\tfrac43 q\sqrt t .
$$
This justifies even Carbon's $1.54$ ceiling. The looser estimates $b+tq/b+qb\le(1+2q+q)\sqrt t$ already suffice for the source's $5q\sqrt t$. Reusing the latter throughout, for $V\ge Y$,
$$
H(V)-H(Y)=L\log(V/Y)+E(V)/V-E(Y)/Y+\int_Y^V E(t)t^{-2}\,dt.
$$
The main boundary terms cancel. The total absolute error is at most $5q(V^{-1/2}+Y^{-1/2})+10q(Y^{-1/2}-V^{-1/2})\le20q/\sqrt Y$. Thus
$$
176\ell L\ge .4-20q^{-11}\ge .4-20/177147>.176 .
$$
This proves the first display of §1.1 without assuming positivity of $L$ in advance.

**Reverse stress test [implication | independent_audit | class].** If $\ell L\le .001$, the same formula gives $H(X)-H(Y)\le .176+20/3^{11}$. Then $J/\ell\le100(.176+20/3^{11})$ and
$$
I/\ell\ge176-8/\log3-100(.176+20/3^{11})>151.10 .
$$
So the direction of the feared bias is exactly the helpful one. The argument uses no unproved statement that an exceptional zero makes “almost all” primes inert.

### 1.8 Lines 49–53. Units, the downstream budget and the real sign

**PROVED-FULL [theorem | independent_audit | class].** For the imaginary sign the analytic class number formula is $h_K=w_K\sqrt q L/(2\pi)$, with $w_K=6,4,2$ at $\Delta=-3,-4$ and otherwise, respectively. Thus $h_K\ge\sqrt q/(1000\pi\ell)$. The maximum of $(\log x)/x^{1/4}$ for $x\ge1$ is $4/e<2$, hence $q^{1/4}\le2000\pi h_K<8000h_K$. With the [§1.1 input](astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md#L15-L17) $h_K\le U=(2D)^{10g^4}$ and $D,g\ge1$, $8000^4=4096000000000000<2^{52}<2^{60}\le U^6$. It follows that $q\le U^{10}$. This last implication uses both $h_K\le U$ and $U\ge1024$.

**Positive fundamental discriminants [theorem | unchecked | class].** The coefficient norm in §1.4 proves the entire $L$ estimate for $\Delta=+q>1$. Neither the rank nor divisibility nor the positive convolution sees the infinite unit group. For the ordinary class number and regulator $R_K=\log\varepsilon$ of a generator of the free unit group with $\varepsilon>1$ in one embedding, the residue formula is $L=2h_K R_K/\sqrt q$. Thus $h_KR_K\ge\sqrt q/(2000\ell)$ and $q^{1/4}\le4000h_KR_K$. Dropping $R_K$ is unjustified. No real-class-number-only discriminant bound has been proved by this argument.

**Dependency map [implication | independent_audit | class].** The imported estimate is explicit in [`ee7233d` line 29](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L29) and used at [lines 96–124](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L96-L124). At that interface $W\ge\log q$, $W\ge1$, $\eta=2^{-18}W^{-3}$. On $[1-\eta,1]$ the first $q$ terms of the differentiated character series cost at most $e\ell^2$ by $\sum_{2\le n\le q}1/n\le\ell$ and $q^\eta\le e$. The weight $(\log t)t^{-s}$ decreases for $t\ge q$ since $(1-2^{-18})\log3>1$, so the remaining cost is at most $e\ell$ by periodicity. Therefore $6W^2\eta<.001/W\le .001/\ell$ as required. In [`8180339` line 177](astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md#L173-L179) the input pays for elliptic blocks. Its [dihedral argument at line 83](astra63_w20_d4_nonnormal_quartic_cm_lang_silverman.md#L83) treats the repeated factor separately. The dependency does not attach to every standalone subcase.

The consumer pins are `ee7233d2e38b550875afe57cdcbbe71b63f2588e` and `8180339a0838adf39f1f4f0cd73e1e39b82d3fad`. The *archive* *(private archive)* hashes to `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Its [Lang–Silverman](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) and [ERH](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) members match the linked mirrors byte-for-byte (SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1` and `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f`). No archive proof placeholder is used.

### 1.9 An actual zero-free disk for both quadratic signs

**PROVED-FULL [theorem | unchecked | class].** For every nonprincipal primitive quadratic character of conductor $q$,
$$
L(s,\chi)\ne0\qquad (|1-s|\le 1/(501\ell)).
$$
Here and in the extensions, `unchecked` marks a paper argument supplied in this report awaiting an independent reader. The target input above has separate `independent_audit` status.

The mean-value argument in the all-CM application only needs a radius of order $W^{-3}$. The estimate $L(1)\gg1/\ell$ paired with a crude $O(\ell^2)$ derivative does **not** by that calculation alone give radius $\gg1/\ell$. Keep the split primes and use the following unweighted version of the injection behind Guo (5.4).

If $n\le Y<p\le X$ and $p$ splits, $a(np)=2a(n)$ and $Y<np\le XY$. All pairs have distinct products since a second distinct prime $p'>Y$ in such a representation would have to divide $n$. From §1.7,
$$
.4 H(Y)\le H(Y)\sum_{\rm split}2/p
\le H(XY)-H(Y)\le 200\ell L+20q^{-11}.
$$
Thus $H(Y)\le500\ell L+50q^{-11}$. For $\Re s>1$ partial summation of the tail gives
$$
\zeta(s)L(s,\chi)=\sum_{n\le Y}a(n)n^{-s}+
\frac{LY^{1-s}}{s-1}-E(Y)Y^{-s}
+s\int_Y^\infty E(t)t^{-s-1}\,dt .
$$
The last integral converges locally uniformly for $\sigma=\Re s>1/2$ by §1.7, giving the meromorphic identity there by continuation. In the proposed disk a putative zero has $s\ne1$ by the value bound and $\sigma\le1$ by the Euler product. The pole of $\zeta$ is absent at this point. Multiply by $Y^{s-1}$ and use $|(Y/n)^{s-1}|\le1$ for $n\le Y$. Then
$$
\frac{L}{|s-1|}\le H(Y)+5qY^{-1/2}\left(1+\frac{|s|}{\sigma-1/2}\right)
\le 500\ell L+70q^{-11}<501\ell L.
$$
Indeed $|s|\le1+1/501$, $\sigma\ge1-1/501$ and $70/3^{11}<.001$. This is a contradiction. It works for complex zeros in the disk and shows exactly how to give the “no Siegel zero” description its usual logarithmic meaning. For real $\beta$ it also makes the bias quantitative. If $\delta=1-\beta\le1/(501\ell)$ then $H(Y)\ge L/\delta-20q^{-11}$ while the split-prime injection gives the incompatible upper bound. There is no need to exchange a zero limit with a limit over primes.

### 1.10 Nonreal primitive characters. A different analytic finish

**PROVED-FULL [theorem | unchecked | class].** For a nonreal primitive Dirichlet character of conductor $q$ one has
$$
L(s,\chi)\ne0\quad (|s-1|\le1/(48\ell)),\qquad
|L(1,\chi)|>1/(392\ell).
$$
Thus **every nonprincipal primitive Dirichlet character** has the weaker common constants $501$ for the disk and $1000$ for the absolute value. The conductor-one principal function has a pole. The real nonprincipal primitive characters are exactly the quadratic ones. This section uses classical completed Dirichlet functions and positive trigonometric polynomials, independently of the quadratic minor.

For clarity, put $\gamma_R(t)=(\log\Gamma_{\mathbf R})'(t)$, $\Gamma_{\mathbf R}(t)=\pi^{-t/2}\Gamma(t/2)$. For a nonprincipal primitive $\psi$ of conductor $f$ and parity $a$ use the classical order-one entire continuation and functional equation of $f^{s/2}\Gamma_{\mathbf R}(s+a)L(s,\psi)$. Hadamard factorization gives, for real $t>1$,
$$
P_\psi(t):=\sum_\rho\Re\frac1{t-\rho}
=\tfrac12\log f+\gamma_R(t+a)+\Re L'/L(t,\psi)\ge0 .
$$
The real sum converges absolutely by the order-one zero count and bounded real parts. The real additive constant vanishes by reflection $\rho\mapsto1-\bar\rho$ and the functional equation for the modulus on the real axis (subtract any central zero before taking the central limit). This works without assuming that the character equals its conjugate. For $\zeta$ include the two factors $s(s-1)$, giving $-\zeta'/\zeta(t)\le1/(t-1)+1/t+\gamma_R(t)$. On $1<t\le1.1$ this is at most $1/(t-1)$. Indeed $\gamma_R(t)\le\frac12(\psi_0(3/4)-\log\pi)<-1$, where $\psi_0$ is the digamma and $\psi_0(3/4)=-\gamma+\pi/2-3\log2$. Also $-2<\gamma_R(t+a)<0$ throughout $1\le t\le1.1$ by monotonicity and the values at $1/2,3/2$ of $\psi_0$.

The character $\chi^2$ modulo $q$ is nonprincipal but may be imprimitive. Its primitive part of conductor $f\mid q$ gives a real log derivative at least $-\frac12\log f$. Removing the additional Euler factors costs at most $\sum_{p\mid q,\ p\nmid f}\log p/(p-1)\le\log(q/f)$. Hence $\Re L'/L(t,\chi^2)\ge-\ell$. For all prime powers, $3+4\Re z+\Re(z^2)\ge0$ for $z=\chi(p^m)$, including $z=0$. Logarithmic differentiation of the Euler products therefore gives
$$
4\Re L'/L(t,\chi)\le -3\zeta'/\zeta(t)-\Re L'/L(t,\chi^2),
\qquad P_\chi(1+u)\le 3/(4u)+3\ell/4 .
$$
At $u=1/(10\ell)$ the upper bound is $33\ell/4$. For any zero with $|1-\rho|\le r\le u$, $\Re(1+u-\rho)^{-1}\ge1/(u+r)$. Cross multiplication reduces this to $(u-r)(r-\Re(1-\rho))\ge0$ after bounding $|1-\rho|^2\le r^2$. At $r=1/(48\ell)$ this one summand would exceed the total since $(1/10+1/48)33/4<1$.

Finally let $b=1+r$. For $1\le t\le b$ compare summands to those at $b$. The numerator $t-\Re\rho$ increases towards $b$, $|t-\rho|\ge|1-\rho|\ge r$, and $|b-\rho|\le|t-\rho|+b-t$. Hence $P_\chi(t)\le (1+(b-t)/r)^2 P_\chi(b)$. Its integral is at most $(7/3)r(147\ell/4)$. Removing the gamma factor gives
$$
\log\frac{|L(b,\chi)|}{|L(1,\chi)|}
\le r\big((7/3)147\ell/4+2\big)<2 .
$$
The Euler product implies $|L(b,\chi)|\ge1/\zeta(b)\ge1/(1+48\ell)>1/(49\ell)$. Use $e^2<8$. All comparisons used here are local near $1$.

### 1.11 What the graph itself gives beyond quadratic fields

**PROVED-FULL [theorem | unchecked | class].** There is a direct norm version for **any conjugacy class**. Let $K/\mathbf Q$ be finite Galois of degree $t$, $C$ a conjugacy class, $c\in C$, and choose $t$ rationally independent algebraic integers $b_i$ of house at most $H\ge1$ (house is the maximum absolute value over embeddings). Set $B=(tH)^3$, $J_0=2+\lceil\log x\rceil$, $Y_0=100J_0^2$, $x\ge2$. For arithmetic Frobenius at unramified rational primes,
$$
\sum_{\substack{p\le x\\ \mathrm{Frob}_p=C}}\frac{\log p}{p}
\le \frac{|C|}{t}\log x+|C|(3\log B+7)+\log Y_0+10 .
$$
The point is the leading coefficient and the precise loss of local divisibility. No assertion of novelty or error term in short intervals is intended.

Take $M$ largest in this class above $Y_0$ and at most $x$, or use $P(Y_0)\le\log Y_0+3$ if none. Choose $\mathfrak P\mid M$ of Frobenius $c$ and residue degree $f$. We need **$M$ distinct residues** with representatives of house at most $B M^{1/t}$.

* If $M^{(f-1)/t}>tH$, take combinations of the $b_i$ with coefficients $0,\ldots,\lceil M^{1/t}\rceil-1$. The nonzero difference of two such combinations has absolute norm less than $(tH)^t M<M^f$, excluding a collision modulo $\mathfrak P$.
* Otherwise pigeonhole combinations with coefficients $0,\ldots,\lfloor M^{f/t}\rfloor$ to get a nonzero $y\in\mathfrak P$ of house $\le tH M^{f/t}$. Any lift of any residue can be reduced by the lattice spanned over $\mathbf Z$ by $yb_i$ by rounding its rational coordinates in this basis. The resulting house is at most $t^2 H^2 M^{f/t}\le B M^{1/t}$. This includes $f=1$. The index of the original lattice never has to be inverted.

With $S=\lfloor M/J_0\rfloor$, $N=MS$, evaluate the same rectangle at $(z,cz)$, where $cz$ denotes the automorphism applied to the chosen lift. Use one algebraic row per point and derivative, giving a square determinant $D\in\mathcal O_K$. Modulo $\mathfrak P$, $cz=z^M$. The previous rank proof works over its residue field with just $M$ points, since $MS>\deg g$. For each other unramified prime in the class the same column change gives valuation at least $E_p$ at **each** prime ideal with Frobenius exactly $c$. There are $t/(f|C|)$ of them by conjugation and the decomposition-group order $f=\operatorname{ord}(c)$. Their residue degrees restore a factor $f$ on taking the absolute norm. This pays $tE_p/|C|$ rational powers of $p$, without requiring a prime generator.

Write $I_0$ for the mass above $Y_0$ and $T_0=2\log|\operatorname{Norm}D|/(tNM)$. The same strip has fraction at least $\alpha=1-2J_0/Y_0$. The two determinant estimates are
$$
\frac{\alpha}{|C|}\big((1-1/M)I_0-6\big)\le T_0
\le\frac{\log N}{M}+\frac{2S}{M}\log M+
(1+S/M)(\log B+(\log M)/t)\le\frac{\log x}{t}+2\log B+4 .
$$
Here $\log N/M<1$, $J_0\ge3$ and $\log M\le J_0$. Use $1/(\alpha(1-1/M))\le1+1/J_0$, $6/(1-1/M)\le7$ and $P(Y_0)\le\log Y_0+3$ to obtain the stated result. Ramified primes were never included.

For a primitive character of order $t>1$ take the fixed field of its kernel in $\mathbf Q(\zeta_q)$. Each specified character value on units is **one** class, including nongenerators. We may take $H=q$ by selecting independent traces of powers of $\zeta_q$ to the fixed field, since trace is onto over $\mathbf Q$. Thus the graph gives a leading $1/t$ for each value. The [order-four test](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L517-L555) also tests orders two and one inside this quotient. A single graph cannot simply aggregate all nonidentity elements. And $1*\chi$ is generally complex, so this class bound does not supply §1.7's positivity. Section 1.10 gives the value theorem by a separate route.

### 1.12 Artin and Dedekind consequences at 1

**PROVED-FULL [theorem | unchecked | class].** Let $N/\mathbf Q$ be finite Galois with group $G$ and $W=\max(1,\log|\Delta_N|)$. In $|1-s|\le1/(501W)$ every Artin function of a complex representation of $G$, or of a subgroup over its fixed field, is nonzero and holomorphic away from $1$. At $1$ its pole order is its trivial multiplicity, with a nonzero regularized value. This includes the Dedekind zetas of all intermediate fields. For an arbitrary finite extension use its normal closure. The scale uses the **normal closure** and can be much weaker than one based on the individual Artin conductor.

Here is the argument independently of §1.11, following the [virtual-character step of `ee7233d`](astra63_w20_sextic_and_abelian_cm_lang_silverman.md#L109-L124) without the CM parity restriction. We use classical Dedekind continuation and functional equation, Brauer meromorphic continuation, Artin induction formalism and abelian Artin–Hecke reciprocity. At $b=1+1/(16W)$ the completed Dedekind log derivative gives
$$
\sum_\rho\Re\frac1{b-\rho}\le1/b+1/(b-1)+\tfrac12\log|\Delta_N|<18W.
$$
As in §1.10, the gamma derivatives are negative (a complex place contributes both real gamma factors), and the Euler log derivative is nonpositive. A zero in the stated disk contributes at least $W/(1/16+1/501)>15W$ by the same one-summand inequality. There is at most one, counted with multiplicity.

At any point $z\ne1$ in the disk, form the virtual character $\Theta=\sum_{\psi\in\operatorname{Irr}G}\operatorname{ord}_z L(s,\psi)\,\psi$. Its restriction to each cyclic subgroup is genuine, since each multiplicity there is the order of an abelian Artin function, holomorphic away from $1$. Thus $|\Theta(g)|\le\Theta(1)=\operatorname{ord}_z\zeta_N$ for all $g$. A zero or pole of any function under consideration implies $\Theta\ne0$ by induction and Frobenius reciprocity. Its dimension must then be one, $z$ must be real by conjugation, and $\langle\Theta,\Theta\rangle\le1$ forces a single irreducible with positive sign and degree one. It is real by conjugation of orders. The trivial character is excluded by $\zeta(s)<0$ for real $0<s<1$ (alternating series). A nontrivial real linear character cuts out a quadratic field with $\log q\le W$ by the discriminant tower. Section 1.9 excludes its zero. At $1$ the assertion follows separately by Brauer induction from simple Dedekind poles and the nonzero values of nontrivial abelian factors, the latter also following by comparing residues in the abelian factorization. No global Artin holomorphy is assumed.

### 1.13 Exact replay and failure probes

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** [Verifier](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L1-L670). Standard-library mode `python3 -B attacks/checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py --selftest` runs both historical matrices, rational inequalities, scaled arithmetic tests and controls. On the authorized AWS host I ran the full mode with Python 3.12.3, PARI/GP 2.15.4, python-flint 0.9.0, FLINT 3.6.0 and 160-bit Arb. With these dependencies available run

```sh
python3 -B attacks/checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py --full --selftest --checkpoint matrices
```

The optional checkpoint directory stores one integrity-checked record per matrix keyed by the computational routines and FLINT versions. The full run reused the completed matrix records from the same implementation. Output was 40 JSON lines, exit 0, empty stderr, stdout SHA-256 `5aa7ee5c9c22e9820dc0a5cda09945c64ae6ee7fc4cb3bdf11dbffb67cd6bee3`. No tracked file or Lean build was needed.

* [Construction, determinant and valuation](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L87-L289) covered **29 matrices**, 17 distinct negative and seven distinct positive discriminants, 4,345 columns and 1,831,680 integer entries. Every rank was full. FLINT rank and transposed row reduction select the rows, with historical pivot conventions for the two smallest examples and an additional fraction-free integer determinant check there. The largest determinant has 252,714 bits. PARI checked fundamental discriminants, symbols and class numbers, with separate counts of reduced positive forms for every imaginary case. In the reduced-form count $b\ge0$ stands for both signs except on the boundary $b=0$, $b=a$ or $a=c$. Fundamental discriminants ensure primitivity.
* Each odd prime through $M$ gives a record $[\chi(p),v_p(D_0),E_p,\text{failing columns}]$ with exact integer valuations. Across **193 inert**, **134 split** and **14 ramified** prime/matrix pairs, all 13,852 nontrivial inert columns passed on **all rows**. There were 10,510 failing split columns. Each split prime tested had at least one failure. The valuation at 2 is also recorded, outside the interval argument. For the historical matrices the code recomputed every transformed determinant. Every case checks $D_0^2\le H_2=\prod_j\sum_i d_{ij}^2$ and the squared column envelope as integer inequalities. The exact squared Hadamard ratio is $D_0^2/H_2$. The output binds $|D_0|$ and $H_2$ by SHA-256 of minimal unsigned big-endian bytes and encloses the logs and log ratio with Arb. The table rounds those enclosures.
* [Uniform and sampled budgets](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L318-L402) checked 547 values of $q$ through $10^{100}$, six integer surrogates per $q$, including $Y+1$ and $X$. The rational worst-case proof covers the whole interval and beyond. The samples are **not** primality or fundamental-discriminant assertions. [PARI and true-scale entries](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L405-L455) additionally certified two inert primes each inside the actual intervals for $-3,-4,5,-23$. For example $p=282429536483$, $M=20052497090489$ for $-3$. At $r=5p+9,s=4$ the code checked 96 ordinary derivative evaluations in total by expansion modulo $p^6$ with $k=5$. These $M$ need not be maximal.
* [Positive sums](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L458-L514) checked all prime envelopes at integers $2$ through $40000$, 18 characters, 197 hyperbola cuts against independent digamma balls, and 4,690 distinct-pair injection checks on scaled intervals. [Cyclotomic tests](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L517-L555) gave ranks $51,69,87,93$ and masses $23,57,20,49$ for arithmetic Frobenius exponents $2,3,4,1$ on $\zeta_5$. Each mismatched graph failed. These use the simple lifts $u+\zeta_5$, testing the algebra separately from the small-house lemma.

| $\Delta$ | $h$ | $(M,S)$ | rank | $\log\lvert D_0\rvert$ | $\log\sqrt{H_2}$ | log ratio | inert $p:v_p/E_p$ | split $p:v_p/E_p$ (no asserted bound) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $-4$ | 1 | 11,3 | 33 | 149.901 | 263.372 | .569162 | 3:22/21 | 5:9/13 |
| $-4$ | 1 | 19,3 | 57 | 646.836 | 1001.586 | .645812 | 11:16/16 | 5:66/37 |
| $-3$ | 1 | 17,6 | 102 | 1506.772 | 2276.460 | .661893 | 5:95/94 | 7:24/62 |
| $-8$ | 1 | 23,4 | 92 | 1545.925 | 2288.829 | .675422 | 5:88/88 | 3:292/108 |
| $-23$ | 3 | 19,7 | 133 | 3297.310 | 4807.469 | .685872 | 5:145/145 | 3:327/231 |
| $-163$ | 1 | 59,4 | 236 | 26006.368 | 32509.002 | .799974 | 3:1037/324 | 41:206/54 |
| $-10007$ | 77 | 29,6 | 174 | 13378.767 | 17758.651 | .753366 | 5:260/260 | 3:783/330 |
| $-1000003$ | 105 | 23,5 | 115 | 9114.696 | 12194.250 | .747459 | 3:209/170 | 13:0/40 |
| $-10000019$ | 1275 | 31,4 | 124 | 15419.543 | 19516.032 | .790096 | 7:116/116 | 3:652/156 |
| $-100000007$ | 7253 | 29,4 | 116 | 15032.452 | 19134.427 | .785623 | 5:125/124 | 3:614/144 |
| $-1000000007$ | 26629 | 23,5 | 115 | 12941.592 | 17160.925 | .754131 | 5:130/130 | 3:334/170 |
| $5$ | 1 | 23,5 | 115 | 2388.983 | 3644.232 | .655552 | 3:209/170 | 11:0/51 |
| $8$ | 1 | 131,2 | 262 | 35906.902 | 55337.906 | .648866 | 3:2201/128 | 7:2652/124 |
| $-11$ | 1 | 193,3 | 579 | 175167.648 | 213837.776 | .819161 | 17:511/511 | 157:0/72 |

**Historical comparison.** The [R4 Gaussian test](../checks/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_check.py#L324-L359) costs $3^{21}7^8$. Actual orders for the chosen minor are $22,8$. The [Opus test](../checks/opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman_check.py#L546-L580) has $\log_{10}|D_0|\approx280.9175114776$ to displayed precision and $v_3,v_7,v_{11}=79,30,16$ against $45,29,16$. At 5 the determinant exceeds the hypothetical budget despite 28 failing columns. At 13 it has order 6 against 12, with 12 failing columns. “Failure at split primes” describes the column claim. The determinant inequality can hold accidentally.

**Adversarial outcomes.** [49 of 49](../checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py#L558-L629) rejected for their designated reasons. The 16 parameter and endpoint controls include $q=3$ omitted, $Y=q^5$, $S=\lfloor M/32\rfloor$, overclaiming the strip, a floor-free ceiling, reduced split weight, $1/440$ from the coarse $0.4$ alone and a too-small $U$. Ten input controls cover nonfundamental discriminants and split, ramified or composite auxiliary choices. Eleven basis controls include a $p$ denominator, scaling the diagonal, out-of-box exponents, omitted binomials and an extra power of $p$. Twelve further controls cover derivatives, conjugation, split substitution, rank, archimedean height, a zero minor and wrong floors. A budget rejection means this **certificate** no longer suffices. It need not be a disproof of the corresponding mathematical estimate.

**Scale limit.** Even at $q=3$, if $M$ exists then $n>3^{24}\lfloor3^{24}/64\rfloor=1246350672930505236867$. No full-size matrix or enumeration of all primes through $q^{200}$ is claimed. Four of the 29 matrices use the exact $S=\lfloor M/64\rfloor$ rule, still at scaled $M$. The general assertions rest on the proof.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Open obligation [implication | unchecked | universal].** The [printed ERH assertion](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) asks for every number field and every zero in $\Re s>0$ of an entire extension of $(s-1)\zeta_F(s)$ to have real part $1/2$. The disk in §1.12 leaves nearly all of the critical strip. The first missing implication would exclude arbitrary-height zeros in $\Re s>1/2$ outside that disk, uniformly over fields. Even at height zero the present mass bound does not cover the whole interval $(1/2,1)$. The error integral in §1.9 loses a factor $1/(\sigma-1/2)$ and the magnitude bound loses phase. At critical-line height the cyclic restriction of the virtual character in §1.12 need not have dimension zero or one. To control individual Artin poles there one would need, for example, nonnegative multiplicities of **every** irreducible in that virtual character at all such points. Neither a weighted Frobenius mass nor the disk argument supplies that. No global Artin or Dedekind quotient holomorphy is claimed.

**Comparator check [theorem | independent_audit | instance].** At `openai/math` `0a7d702ba75db81ba09de7600adeefcd637588c1` the [comparator declarations, lines 8–26](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SiegelZeros.lean#L8-L26) contain statement placeholders. Its [configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SiegelZeros.json) points to a [separate solution module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SiegelZeros/Main.lean#L1-L21). The actual [conclusion, lines 11–19](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean#L11-L19) invokes local isolated Bézout and [the second export, lines 17–24](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SiegelZeros/Characters/DirichletRealZeroBoundProof.lean#L17-L24) invokes a bound theorem. Both conclusions quantify $\exists c>0$ for primitive real nonprincipal characters. They do not print a numerical witness or the desired value bound. Existential syntax by itself does not establish ineffectivity. I inspected these interfaces only, without compiling or relying on their internals. A kernel claim would need the dependency and axiom checks. No such claim is made.

**Verification boundary.** Sections 1.8 (real extension) and 1.9–1.12 are supplied paper deductions. Independent review of their proofs is the smallest remaining promotion step for those additions. The finite runs establish the listed calculations only. They never assume an actual exceptional zero or produce a numerical counterexample to an $L$-function conjecture. The entire remaining CM geometry lies outside this audit.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The extensions above are stated with proofs or with explicit missing implications.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**No refutation of R4 §1.2.** The following counterexamples delimit tempting changes to the proof.

1. **[counterexample | independent_audit | finite_test]** Divided derivatives lose the local factor. $\partial_Z^{[p]}(Z^p-W)=1$ whereas $\partial_Z^p(Z^p-W)=p!$. The transformed column with $r=p,s=0,k=1$ already fails whenever $S>p$. For instance $M=11,S=5,p=3$ over $\mathbf Z[i]$. Nor can one replace the falling factorial by $r^j$.
2. **[counterexample | independent_audit | finite_test]** At split $p=5$ in $\mathbf Z[i]$, $i^5-(-i)=2i\notin5R$. For $M=13,S=3,\Delta=-4$ rank is nevertheless $39$. Conversely at split $M=11,S=1,\Delta=-40$, $\sqrt{-10}$ reduces to the two signs of $1$, so the possible residues $u\pm v$ are just $-3,\ldots,6$ and rank is $10<11$. Split rank need neither fail nor supply the required inert congruence. In targeting class-number examples the checker also caught the split choices $43,47$ at $-163$ and $23$ at $10009$. They are retained as controls.
3. **[counterexample | independent_audit | instance]** A single real embedding fails to bound coordinates, e.g. $0<3-2\sqrt2<1$. Use the coefficient norm in §1.4. For a nonreal character modulo 5 with $\chi(2)=i$, $a(2)=1+i$ and $\zeta_5^2\ne\zeta_5^3$ modulo a prime over 3. A graph for exponent 2 cannot count exponent 3 by the same congruence.
4. **[counterexample | unchecked | class]** A bound derived solely from the prime values, nonnegative multiplicative convolution coefficients, harmonic injection and the $5q\sqrt t$ summatory envelope cannot force ERH. To see the missing information set $q=3$ and replace $\zeta(s)L(s,\chi_{-3})$ by
$$
\zeta(s)L(s,\chi_{-3})(1+b\,4^{-s}),\qquad b=2\ \text{or}\ 3 .
$$
The coefficients become $a(n)+b\,\mathbf1_{4\mid n}a(n/4)$, still multiplicative and nonnegative, identical at every prime and at all odd prime powers. The summatory main constant becomes $(1+b/4)L$, and the §1.7 error is at most $(4/3)(1+b/2)q\sqrt t<5q\sqrt t$ for $t\ge4$. The same large-prime injection and unchanged inert-mass estimate apply. The added zeros have $\sigma=\log b/\log4$ and imaginary parts $(2k+1)\pi/\log4$. This gives on-line zeros for $b=2$ and off-line zeros for $b=3$. It changes the Euler factor at 2 and lacks the required global functional equation. It refutes only the proposed inference from these data, never ERH or a theorem about genuine characters.

**Proposed [ACTIVE_ERRATA](ACTIVE_ERRATA.md) rows.** These are guardrails on uses and extensions. The tracked ledger was left untouched.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `3b65a17` §1.2, `8180339` L177, `ee7233d` L29/L124 | C10 extraordinary import | **VERIFIED_AIRTIGHT / GUARD** | For all negative fundamental discriminants $-q$, $\ell L(1)\ge1/1000$ unconditionally at paper level. Keep the R4 citation. Carbon's short 108.96 is rounded, 108.97 is safe. Use ordinary derivatives and a fixed minor. The explicit disk requires the additional injection or a separate zero theorem. | `astra63_guo` §§1.1–1.9, 1.13 |
| `3b65a17` extensions | Divided jets, undifferentiated pooling of Frobenius classes, one real embedding, inference to ERH | **REFUTED shortcuts only** | The real formula controls $hR$. Charge prime ideals by class and use separate nonreal positivity. The disk at 1 gives no critical-line pole control. A changed factor at 2 preserves the prime and coarse error data while adding off-line zeros. | `astra63_guo` §§1.10–1.12, 4 |

## 5. DO-NOT-REDO & KILL CRITERIA

* **IF** derivatives are divided or rows are normalized, **THEN** require a new valuation proof at $j=p$ before summing any prime powers.
* **IF** the minor is reselected for each prime, **THEN** reject the product bound until a common integer or ideal is exhibited.
* **IF** the argument charges only $118.8$ against $112$, **THEN** restore $1-1/M$ and the full $5.94$ additive loss. The comparison in §1.6 settles it.
* **IF** a real-field deduction discards $R_K$, **THEN** require an independent regulator upper bound of the needed strength.
* **IF** a conjugacy-class determinant takes one local valuation, **THEN** account for the number and residue degrees of the contributing ideals before taking norms.
* **IF** a proposed ERH upgrade uses only the retained data of §4(4), **THEN** the modified Euler factor kills that inference. Test a genuine new constraint distinguishing it first.

**Digest convention.** The verifier hash below is literal. In each Markdown file replace only the two 64-hex values on the `report` and `inbox` lines under `deliverables_sha256` by 64 ASCII zeros before hashing UTF-8 with LF. Both records contain both normalized hashes. Literal final hashes are returned separately.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] VERIFIED_AIRTIGHT at paper level for R4 3b65a17 section 1.2. Every negative fundamental discriminant -q has log(q) L(1,chi) > 0.002272085792 and q^(1/4) <= 8000 h. [theorem | unchecked | class] Both signs have the same L bound and a zero-free disk of radius 1/(501 log q). Every nonprincipal primitive Dirichlet character has the common absolute-value bound 1/(1000 log q). Sections 1.11 and 1.12 give separate Frobenius-class and normal-closure disk bounds."
  open_assumptions: "None in the audited R4 value bound. New extensions await separate review. The remaining CM geometry, arbitrary-height critical-line claims, general Artin holomorphy and ERH are outside the result. The 29 exact matrices are scaled and 96 interval entries use actual primes."
  hunches: "none"
  refuted: "Shortcuts only. Divided derivatives lose p at order p. Split graphs, a single real embedding and pooling different Frobenius elements fail. Prime data plus the coarse positive-sum estimate alone admit modified Euler factors with off-line zeros. Proposed guards in section 4."
  do_not_redo: "IF a proof normalizes rows THEN recompute valuations at j=p. IF the minor changes with p THEN reject the product. IF a claimed ERH inference accepts the changed factor at 2 THEN it lacks a necessary constraint."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — discharges Opus C10 and separates the CM value input from a logarithmic zero-free disk."
  audit_needed: "Independent reader for sections 1.8 real sign and 1.9 through 1.12, especially the small representatives and conjugacy-class norm count."
  next_attack: "Check the class-specific norm argument on a noncentral conjugacy class with several primes over the same rational prime."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md 2d47317bbde42acb275dc6527e8584b6b5ccd9355e7cbd642910ae6ada689b1b"
    verifier: "attacks/checks/astra63_w20_guo_3b65a17_no_siegel_audit_check.py a14efdfefb6c4cd68451039cf3e516303ec980ee5309b04b21b6264b641e0699"
    inbox: "wiki/inbox/20261213-023336_astra63-w20_guo-3b65a17-no-siegel-audit_c7db.md 4b2e33c31f431d58af5e43a2b66ee8a4e5688a5f056c4679e99dc69fd9c9c936"
```
