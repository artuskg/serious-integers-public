# Counting by radical without a height cut; the Eisenstein packet; one elliptic point

Wave 20 · Lane 2 · 12 December 2026 · paper arguments and integer certificates, not kernel replay. **List B** below means derived or checked in the stated scope, including *implications* whose hypotheses are displayed; **List A** means not proved. No priority claim. The all-height counting argument and especially the iterated correspondence in §2.4 warrant independent mathematical review.

**Results.** Count ordered positive primitive triples. I obtain **$N(X)=X^{2/3+o(1)}$ without a height restriction**. The new counting step is cyclic: retain a modulus from one leg, recover an unrecorded prime on the next by multiplying subsets and taking roots, then average the three encoding costs. This uses only a subpower bound for $\log c$, not polynomial height or abc. I give a separate derivation of the needed weak height input below, crediting the recent Zhang–Pastén interpolation method. For the moving tail $c\ge X^{1+\eta}$ this gives an upper bound, **not** an exact exponent. The all-height certificate through 5,000 has 2,699 ordered triples, including 74 in that tail at $\eta=1/10$.

**Assuming** the archive BMY bound, $13/2$ already follows over $\mathbb Q$. A different degree-12 change of parameter gives the packet coefficients $105/17$ on conductor and $108/17$ on log root discriminant, with arbitrarily small slack at bounded degree. It also gives $h(x)\le(1+o(1))T+(2+o(1))\log\operatorname{rd}K+O(1)$ in the slope sense specified below. **The main conditional result is stronger:** factor through a quadratic lift on the input and a quartic map on the output, then iterate. At step $n\ge1$ the common pre-slack slope for **unrestricted** abc, including the field different, is $9\cdot2^n/(9\cdot2^n-1)$. Thus literal BMY implies **every $1+\eta$ slope at bounded degree** and generalized Szpiro at $6+\eta$, at free constants. This escapes the rational-substitution floor; it does not give the prescribed tower intercepts. See §2.4 for the full induction. The ground twelfth power removes the elliptic stable-height infimum but not the bad-prime budget or the canonical-height problem. A separate local averaging argument proves a polynomial singleton estimate on an explicit class, including bounded $j$-height, bounded number of split multiplicative places and a family with both $j$-height and split-place count unbounded.

**Custody.** *Archive* *(private archive)* 346,624 bytes, 41 regular files, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Archive line citations use `statements_only/<name>.lean` *inside this tar*; corresponding links below are byte-matched mirrors. The three named revision/path pairs were checked against the following file blob IDs, not inferred from current branch identity:

| Revision | Baseline and relevant lines | File blob |
|---|---|---|
| `84a18fd9fb6fa178dc2b89a552e7bc765afb228c` | [M2, 79–92](fable_w20_strategic_deliberation.md#L79-L92) | `0b5e40fbd5933ef2a571b0ff528ce9ef1512562e` |
| `0d94629e85b393e7431e94fbc30f856ea9bf2246` | [Ground height, 11–50 and 71–89](../wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md#L11-L89) | `94196964efa0113e1f7323f27aac3d6be3d10bd9` |
| `9e966fe6d35728efbdbe1f07b2d92709b70ebce7` | [Singleton reduction, 105–144](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L105-L144) | `029ba05e7d69738428677d112d08a5f448345c8c` |

[Strength ledger](../../STRENGTH_LEDGER.md#L1-L35) SHA-256 `36420b3d24bcfd028ea50267e024f90ef37bdf5857520259879ae7983a60eb3b`; [Twin A index, 23–25](../persistent/twin_a_astra63_cleanroom/MINING_INDEX.md#L23-L25) `abe585eccd7bd379acbe46897a7aa7563091b17f3ea91d221ca55d6384b88b63`. [Verifier](astra63_w20_radical_census_rf_and_e12_langsilverman_check.py).

## 1. List B — radical order

### 1.1 What is being counted

Write $R=\operatorname{rad}(abc)$, $a,b\ge1$, $a+b=c$, $(a,b)=1$. Hence all three are pairwise coprime. $N(X,H)$ includes both endpoints $H\le c\le2H$; $N_{\le\theta}$ means $c\le X^\theta$; impose $R\le X$ throughout. [AbcInequalityRationals:15–18,28–30,40,46–47](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47) instead asks for **each** $n$ a pointwise slope $1+1/(n+1)$ with multiplicative constant `tower 3 (12*n+90)`. Counting does not prove that. In particular $c>R$, $c\ge R^{1+\eta}$ and $c\ge X^{1+\eta}$ are three different filters.

For $L=\log X$ a support has $k\ll L/\log L$ primes by $k!\le X$. If $\log c\le Y$, two of the legs have joint radical $\le X^{2/3}$ and their **product** is $\le e^{2Y}$. There are $\le2^{\omega(n)}$ coprime factorizations of a product $n$. For $t>0$ Rankin's trick gives

$$
 \sum_{n\le e^{2Y},\,\operatorname{rad}n\le X^{2/3}}2^{\omega(n)}
 \le X^{2/3} e^{2tY}\prod_p\left(1+\frac{2}{p(p^t-1)}\right)
 \le X^{2/3}\exp(2tY+C/t).
$$

Indeed $\sum_p1/(p\log p)<\infty$ by the elementary Chebyshev estimate; even the weaker sum over all integers up to $X$ gives $O(\log L)$. There are only three leg choices. Thus $Y=o(L^2)$ suffices with $t=1/\sqrt{1+Y}$. This proves Lemma S without any uniformity issue when a radical is tiny. For every $c\le(4X)^{1/3}$, $abc\le c^3/4\le X$; summing $\varphi(c)$, $c\ge2$, gives $3(4X)^{2/3}/\pi^2+O(X^{1/3}\log X)$ by Möbius inversion. The cumulative exponent is therefore exactly

$$
 \alpha(\theta)=\min(2\theta,2/3)\qquad (\theta>0\text{ fixed}),
$$

in particular **constant $2/3$** from 1 onwards. This does not assert an exponent for each dyadic slice. This formula for fixed cutoffs is literature-independent. The same conclusion for *unrestricted* $c$ requires another argument.

### 1.2 The all-height theorem: why the two-leg count can survive a huge exponent box

**Claim (cyclic recovery).** If every triple with $R\le X$ has $\log c\le X^{o(1)}$ uniformly, then $N(X)\le X^{2/3+o(1)}$. The hypothesis is an unconditional height estimate, much weaker than a power bound on $c$ itself. See §1.3 for its proof and provenance. All other steps of this claim are elementary.

Work in a dyadic **logarithmic** window $U\le\log c<2U$ with $U\ge L^{3/2}$; lower windows were just covered, and there are $X^{o(1)}$ windows. Fix $0<\delta<1/10$, set $\sigma=\delta/100$, and number the three positive legs $x_i$ cyclically. Put $r_i=\log\operatorname{rad}x_i/L$, $r=\sum r_i\le1$. Call a prime big if $\log p\ge\delta L$. On each leg designate one big $p_i$ with $v_{p_i}(x_i)\log p_i\ge\sigma U$ if one exists. Put $d_i=\log p_i/L$ if designated, 0 otherwise. These real numbers are for the proof, **not** extra fields in the encoding.

**One observation from leg $i$.** We can retain either a divisor $M\mid x_i$ with $\log M\ge\sigma U$, $\log\operatorname{rad} M\le(d_i+2\delta)L$, or the information $x_i<e^{U/2}$, at zero support cost. In the latter case we need not retain $x_i$ itself. If designated take the designated prime power. Otherwise, unless the small-leg alternative holds, the other big primes contribute at most $\sigma U/\delta$ in log height. Group the remaining primes greedily into blocks of log radical between $\delta L$ and $2\delta L$ except possibly the last. There are at most $1+1/\delta$ blocks and one has log mass at least $2\sigma U$. For a block of $k$ primes quantize each log mass $e_p\log p$ **down** to a multiple of $\sigma U/k$ and take the ceiling of that multiple divided by $\log p$ for the retained exponent. This stays $\le e_p$ and loses at most $\sigma U$ in total. Given the primes, the tick vector has sum at most $2k/\sigma$, hence $\exp(O_\delta(k))=X^{o(1)}$ choices by stars and bars. Zero ticks may be dropped or their primes simply included in the cost. One designated exponent also has $O(U)=X^{o(1)}$ choices.

**Encoding.** In addition to this observation, record the prime supports of legs $j=i+1$ and $l=i+2$ **except** the designated prime of $j$, if present. Record its exponent $e$ but not that prime. The product of all recorded primes has log divided by $L$ at most

$$
 r-r_i+d_i-d_{i+1}+2\delta . \tag{1}
$$

The cyclic sum without $2\delta$ is $2r$. Use the cheapest direction. Thus at most $X^{2/3+2\delta}$ integers are needed for that product. Labeling the primes by role, the direction, flags, exponents as above and the window cost only $X^{o(1)}$ more. In particular the omitted prime is not supplied by the decoder, and we do **not** condition on the rest of the first leg's support.

**Decoding with fixed support.** The ratio $y=x_j/x_l$ determines both terms in lowest terms, thus the whole triple. All candidates in a code have either $y\equiv\pm1\pmod M$ with **fixed sign** (the position of $c$ determines it), or $|\log y|\le2e^{-U/2}$ in the small-leg case. The numerator and denominator are units modulo $M$. With the omitted prime fixed, or none omitted, write the signed prime exponent vector with coordinates multiplied by $\log p$. It lies in the $\ell^1$ ball of radius $4U$. Distinct vectors have distance at least $\sigma U/2$: otherwise the quotient of the two ratios has multiplicative height below $e^{\sigma U/2}$ and is $1\bmod M$, impossible by subtracting numerator and denominator. In the real case a positive rational of log height $h$ other than 1 has $|\log y|\ge e^{-h}$, also impossible for the quotient. Volume packing therefore costs at most $(1+16/\sigma)^{O(L/\log L)}=X^{o(1)}$. No S-unit theorem with coefficients varying in the unknown leg is being invoked.

**Decoding the omitted prime.** This is the part that a direct count of exponent vectors misses. Choose one representative for each of the $B$ possible distinct omitted primes $p$. They all have

$$
 y_p=p^e\prod_{q\in S}q^{z_{pq}},\qquad p\notin S,\qquad
 \sigma U/L\le e\le 2U/\log2,
$$

where $S$ is the fixed recorded support of the two legs, and exponents on $S$ are signed. Take $n=\lfloor\sigma^2 U/(100L)\rfloor$, which tends to infinity. If $B<n$ we are done. For each $n$-subset $I$ store $(\sum_{p\in I}z_{pq}\bmod e)_{q\in S}$. For two subsets with the same label,

$$
 \frac{\prod_{p\in I}y_p}{\prod_{p\in J}y_p}=Z_{IJ}^{\,e},\qquad
 Z_{IJ}\in\mathbb Q_{>0},\qquad h(Z_{IJ})\le4nU/e\le\sigma U/25. \tag{2}
$$

Equality $Z_{IJ}=1$ forces $I=J$ by the valuations at the omitted primes. In the real case $|\log Z_{IJ}|\le4ne^{-U/2}/e$ already forces equality. Otherwise, within one label fix $J_0$ and refine by the residue of $Z_{I J_0}$ modulo $M$. These are units and **$e$-th roots of unity**, not necessarily 1. Each odd prime power gives at most $e$ roots by cyclicity, and a power of 2 at most $2e$. Equal refined labels give $Z_{IJ}\equiv1\bmod M$ by positivity and multiplicativity of rational roots. Equation (2) forces equality. Consequently

$$
 (B/n)^n\le {B\choose n}\le e^{|S|}(2e)^{\omega(M)},\qquad
 \log B\le\log n+O_\delta\!\left(\frac{L^2\log(2U)}{U\log L}\right)=o(L).
$$

Here $e$ in the combinatorial bound is the **integer exponent**. The last estimate uses $\log U=o(L)$ for the first term, and monotonicity of $\log(2U)/U$ for $U\ge L^{3/2}$ for the second. Applying fixed-support packing to each possible prime now bounds each fibre by $X^{o(1)}$. This proves (1)'s claimed upper exponent by taking $X\to\infty$ first and then $\delta\downarrow0$. Large exponents cost a single subpower choice, not that choice to the power $\omega(R)$.

One quantitative version uses the **stronger** external bound in §1.3: take $\delta=1/\log L$ directly. The logarithms of labeling, tick counts and packing cost are $O((L/\log L)\log\log L)$, the two recorded single exponents and $\log n$ cost $O(L/\log L)$, and the second term in the subset bound is $O(\sqrt L(\log L)^2)$ with the explicit $\sigma^{-2}$. The Rankin loss in the short range used here is $O(L^{3/4})$. Thus

$$N(X)\le X^{2/3}\exp\!\left(O\!\left(\frac{L\log\log L}{\log L}\right)\right).$$

### 1.3 Height input and an independent weak-height derivation

**Source boundary.** H. Pastén, *A bound related to the abc conjecture*, arXiv:2612.02284v1, Theorem 1.1 (December 2026 preprint), gives the stronger $\log\log c\ll\log R/\log\log R$. That single theorem suffices for §1.2. This is not an inference from Stewart–Yu: $\log c\ll R^{1/3}(\log R)^3$ would still price the one exponent polynomially. Likewise the Evertse estimate in [M2:84](fable_w20_strategic_deliberation.md#L84) costs $O(49^{\omega(R)})$ per support, summing to $O(X(1+\log X)^{48})$ by domination by the 49-fold divisor function. It does not select the supports. Neither of those older inputs proves (1).

Here is an alternative check requiring only **fixed** interpolation dimension. It uses Pastén's algebraic interpolation device (Lemmas 2.1 and 3.1; credit also to Zhang for the underlying approach), with continuous phases, a measure bound and Bessel's inequality in place of an exponent-product or an initial Baker bound. I give the details so the dependence on a recent preprint is inspectable. The counting argument above does not occur in the cited height theorem.

Fix $0<\gamma<1$ and suppose $h=\log c\ge\exp(\gamma L)$. Fix an integer $m>10^4/\gamma$ **before** sending $L$ to infinity. Put $A=h/(4L)$, $Q=\prod_{p\mid c}p^{\lfloor v_p(c)/A\rfloor}$. Then $3L\le\log Q\le4L$. For every prime $A/2<q<A$, $z=-a/b\ne1$ satisfies $z\equiv1\pmod{Q^q}$. Write $e_p=v_p(z)$ on primes of $ab$.

For $0\le t\le1/4$ put $f(t)=\prod p^{\lfloor t e_p\rfloor}$, using the signed exponents even on the denominator. Group the fractional parts of $te_p$ into boxes of side $1/m$. For each $t$ consider all $1\le u\le Q e^{-\gamma L/4}$ coprime to $Q$. There are $Q\exp(-\gamma L/4-o(L))$ or more: inclusion-exclusion costs at most $2^{\omega(Q)}$ and $\varphi(Q)/Q\ge2^{-\omega(Q)}$. Distinct $u$ give distinct $uf(t)\bmod Q$. Integrating this count, some fixed box and residue occur on a measurable set $J$ of length $\mu\ge\exp(-\gamma L/4-o(L))$, since $m^{\omega(ab)}=e^{o(L)}$. Choose $t_0\in J$. For $t\in J$ put $w=f(t)/f(t_0)$; we have $u(t)w\equiv u(t_0)\bmod Q$ and

$$
 |v_p(w)-(t-t_0)e_p|\le 1/m .
$$

For some prime $A/2<q<A$, $q(J-t_0)$ modulo one hits every arc of radius $1/(3m)$ about $i/m$, $0\le i<m$. Indeed for each of these finitely many arcs use a continuous nonnegative bump supported inside it and uniformly approximate by a trigonometric polynomial with error below a quarter of its positive mean. Missing an arc forces some fixed-range nonzero Fourier coefficient of $1_J$ at frequency $kq$ to be $\gg_m\mu$ in absolute value. Bessel gives $O_m(1/\mu)$ exceptional $q$; Chebyshev's dyadic prime bound gives $\gg A/\log A$ candidates, which is larger. Thus choose $t_i\in J$ and integers $v_i\equiv i\pmod m$ with $|t_i-t_0-v_i/(mq)|\le1/(3mq)$, $|v_i|\le mq/2$. For $i=0$ keep the original $t_0$ and take $v_0=0$. Denote the corresponding $w$ by $w_i$.

For clarity the interpolation calculation is as follows. Set $D=(m+1)q$, $K=D+q$. Use integer pairs $(x,y)$ with $y\in\mathbb Z_{\ge0}^m$, $|y|=\sum y_i\le K$ and $0\le mqx+v\cdot y<K$; call this strip $V$. Include its unit $x$-translate to obtain $S'$. Write $h_*$ for the log maximum after clearing common denominators and content from $(z^x w^y)_{S'}$. Uniformly on $S'$, $|x+v\cdot y/(mq)|\le3$. Each prime's exponent has absolute value at most $(3+K/(3mq))|e_p|+K/m$. Bounding the range by twice this and using $\sum |e_p|\log p\le2h$, one gets $h_*/D\le 200L/m$.

For auditability, the fixed-dimensional interpolation step (Pastén, §§2–3) can be checked as follows. For injectivity on $V$ with weights $(q,1,\ldots,1)$ below $D$, suppose a nonzero rational polynomial vanishes. Normalize its values on the unbounded cone ($K\to\infty$) to primitive integers. Pair $s^jT^y$ modulo $q$ with the value at $((j-v\cdot y)/(mq),y)$, zero for nonintegral input. For nonnegative $a_i\equiv v_i\bmod mq$,

$$ I=(s^m-1,s^{a_i}T_i-1)=(T_0-1,sT_i-T_{i-1})\quad(i\bmod m). $$

Both presentations set $T_i=s^{-i}$ and $s^m=1$. The pairing kills $I^K$ by differences: in characteristic $q$, $(s^m-1)^q$ gives one $x$-step, other generators unit $y_i$-steps with integral translation in $x$; rounding the first multiplicity down to a multiple of $q$ wastes $<q$. Each full $x$-difference lowers weight by $q$ and each combined difference by at least 1; integrality of the input is unchanged by these steps. Modulo $I^K$ the $T_i$ times fewer than $K$ second-presentation generators span by successive reduction (the $T_i$ span modulo $I$). They have $s$-degree $<K$ and total $T$-degree $\le K$, hence are supported on the tested strip or nonintegral inputs. The functional would vanish, contradicting primitivity. This normalization is possible since the values have bounded denominators and the cone is Zariski dense (for every nonnegative $y$, it contains all large $x$).

Set $n=x+\lceil K/2\rceil$, $b$ the primitive coordinates, $u_i=u(t_i),u_*=u(t_0)$, $T=\log Q-\gamma L/4$. Use integer rows

$$
 {n\choose r}{y\choose\nu}\ (qr+|\nu|<D),\qquad
 b_{xy}{y\choose\beta}u_*^{K-|y|}\prod_i u_i^{y_i-\beta_i}\ (|\beta|<D/2)
$$

(zero unless $y\ge\beta$ in the second block). Here $n\ge0$ since $|v_i|\le mq/2$. Independence follows by subtracting $z$ times a relation from its $x$-shift on $V$: the second block cancels, and translation minus $z$ is invertible on the first polynomial space since $z\ne 1$. Apply strip injectivity again after dividing by $b_{xy}u_*^{K-|y|}\prod_i u_i^{y_i}$. At primes of $Q$ the common scalar clearing the coordinates is a unit since all original coordinates are units. Up to a row unit, expand $z^n\prod_i(w_i u_i/u_*)^{y_i-\beta_i}$ about units 1 on the support $y\ge\beta$. Low weights eliminate by first rows; residual divisibility is $Q^{D-|\beta|}$ since $\binom{y}{\beta}\binom{y-\beta}{\nu-\beta}=\binom{\nu}{\beta}\binom{y}{\nu}$. Comparing a nonzero maximal minor with row log bounds $O_m(D)$ and $h_*+(K-|\beta|)T+O_m(D)$ respectively (both counts $\asymp_m D^m$) gives

$$
 (\log Q-T)/2\le h_*/D+T/(m+1)+O_m(1).
$$

The left side is $\gamma L/8$, the right at most $204L/m+O_m(1)$, impossible. This proves the weak input uniformly, even with $X$ only an upper bound for $R$. No unproved pointwise abc exponent has been used.

**Optional uniformity check.** Even without the stronger external bound, the same loss as in §1.2 suffices. Put $G=L\log\log L/\log L$, assume $\log h\ge100G$, take $m=\lfloor(\log L)/10\rfloor$ and replace $\gamma L/4$ everywhere by $20G$. Since $\omega(R)\le(1+o(1))L/\log L$, the measure is at least $\exp(-23G)$. Use the Fejér kernel of order $J_1=\lceil20m^2\rceil$ centered on a missed arc: outside the arc it is at most $9m^2/(4J_1)$ by $|\sin(\pi t)|\ge2\|t\|$, while its mean is 1. Thus a coefficient at some $kq$, $1\le k<J_1$, is $\gg\mu/J_1$; Bessel and a union bound cost $O(J_1^3/\mu)$ exceptional primes. The row-count ratio (first to second) is $O((m+1)2^m)$ by stars and bars, since $D\gg m^2$ and $r\le m$. Binomial row losses are $O(D)$ uniformly since $n=O(K)$, and the log of the minor size is $O(m\log(2D))=O(D)$. Thus the right side in the last comparison is $O(L/m+(m+1)2^m)=o(G)$ versus $10G$. This gives $\log U=O(G)$, which only changes the single-exponent costs in §1.2 to $O(G)$ each.

### 1.4 A dyadic estimate and a lower bound with a leading constant

Here is a separate, height-sensitive calculation. It uses neither the preceding interpolation nor the all-height theorem. For $H\ge2$ and every $0<s<1$,

$$
 N(X,H)\ll_{s,\epsilon}\min\{H^2,\ X^s H^{2-3s}+H^{1+\epsilon}\}. \tag{3}
$$

Put $x_i=D_i t_i$ where $D_i$ is the product of the **full powers** at primes of exponent at least 2. It is squarefull, and the squarefree $t_i$ are coprime to all $D_j$. Write $D=\prod D_i$, $F=D/\operatorname{rad}D$. For the smaller summand of order $A\le H$ we need $F\gg AH^2/X$. With the $D_i$ fixed, the lattice of the first two actual legs is cut out by $D_1\mid a,D_2\mid b,D_3\mid a+b$ and has index $D$ by coprimality. A box of sides $O(A),O(H)$ has $O(1+AH/D)$ primitive points: scale to a fixed disk; if collinear at most two primitive points on a line through zero, otherwise use the two successive minima and their product comparable to the scaled determinant (or triangulate with the origin, each nondegenerate triangle having area at least half that determinant). The volume terms sum to $\ll_s AH(X/(AH^2))^s$, since

$$
 \sum_{D_i\text{ pairwise coprime squarefull}}F^s/D
 =\prod_p\left(1+3\sum_{k\ge2}p^{-k+(k-1)s}\right)<\infty .
$$

The sum on dyadic $A$ is geometric. The **ones** need another argument. Here is a direct primitive-conic proof of the needed bound, in the spirit of Kane's lattice/conic split (arXiv:1104.2635, §§2–3), without importing his individual-radical hypotheses or a conic counting theorem.

Write $x_i=s_i u_i^2$ with $s_i$ squarefree and $S=s_1s_2s_3$. If $S>H$, then $u_1u_2u_3\le\sqrt{8}H$. There are $O_\epsilon(H^{1+\epsilon})$ such tuples including the choices $D_i=u_i^2 g_i$, $g_i\mid u_i$, by the divisor bound. Apply the preceding lattice estimate for these $D_i$, dropping the restriction on $S$ in its volume bound. If $S\le H$, instead fix the $s_i$. For each prime dividing $s_i$, the two other $u$'s are units there, and their ratio is one of at most two roots of a fixed quadratic. After choosing those residues in at most $2^{\omega(S)}$ ways, every three solution vectors have determinant divisible by $S$: modulo each prime they lie in the same plane. Scale the coordinates by $\sqrt{s_i}$. The scaled vectors are $\sqrt c(\cos\phi,\sin\phi,1)$. Three distinct primitive solutions have different angles (a single positive ray has at most one primitive vector), and the determinant is nonzero since a line meets a circle at most twice. Its absolute value is at least $S^{3/2}$. On an arc of length $\ell$ it is at most $4(2H)^{3/2}(\ell/2)^3$ by the three half-angle sine factors. Thus arcs of length $\tfrac12\sqrt{S/H}$ contain at most two. Summing $O(2^{\omega(S)}\sqrt{H/S})$ per factorization over $S\le H$ costs $O_\epsilon(H^{1+\epsilon})$, proving (3).

**Cross-check with a weaker bound.** Without the arc argument, write $D_i=p_i^2 m_i$ where $p_i$ now denotes the product of primes of exponent *exactly* 2 and $m_i$ is cubefull. Dyadically let the three products of the $p_i,m_i,t_i$ have sizes $P,M,T$. Then $P^2MT\ll H^3$. There are $\ll H^\epsilon P M^{1/3}$ choices of the $D_i$ in these boxes, by the divisor bound and $m=u^3 v^4 w^5$ with $v,w$ squarefree. Alternatively fix all $m_i,t_i$ and the smallest $p_i$; there are $\ll H^\epsilon T M^{1/3}P^{1/3}$ choices. The two remaining squares satisfy a binary quadratic equation with nonzero right side and coefficients of polynomial size in $H$. This costs $H^{o(1)}$: multiply by one coefficient and take a norm in a quadratic field. The principal integral ideal divides the integer norm ideal, giving divisor-many choices. Generators differ by a unit with both archimedean sizes polynomially bounded above and below (the norm is a nonzero integer); in a real quadratic field the fundamental unit is uniformly bounded away from 1, and in an imaginary one there are at most six units. In the split case simply factor over the integers. This proof uses the maximal order, not unique factorization of elements. Take the smaller error estimate (the second bounds the whole box); the weighted geometric mean with weights $5/8,3/8$ is $(P^2MT)^{3/8}M^{-1/24}\ll H^{9/8}$. Absorb all dyadic factors in $H^\epsilon$. This independently gives the weaker error $H^{9/8+\epsilon}$.

For fixed $H=X^t$, $0<t<1$, elementary lower exponents are $2t$ for $t\le1/3$ and $1-t$ for $1/3\le t<1$. To see this choose $2^i,3^j$ each within a fixed factor above $\max(1,\sqrt{48H^3/X})$, with $i,j\ge1$. Take $a=2^i u,b=3^j v$ in $[H/2,H]$ with $3\nmid u,2\nmid v,(u,v)=1$. There is a positive constant density in these two growing boxes by ordinary Möbius inversion; $R\le 6abc/(2^i3^j)\le X$. For $t<1/3$ all pairs eventually qualify. Together with (3) this proves the **exact dyadic exponent** through $t=1/2$, including the shared endpoint (through $8/17$ even with the weaker error). It is not a proof of Mazur's proposed order in the entire remaining interval.

There is also a useful asymptotic sharpening of the elementary lower bound. Define

$$
 C_*=\tfrac12\mathrm B(1/3,1/3)
 \prod_p\left[(1-1/p)(1-2/p)+3(1-1/p)^2
             \sum_{k\ge1}p^{-k+2(k-1)/3}\right]. \tag{4}
$$

Then $\liminf N(X)/X^{2/3}\ge C_*$, and in fact $N_{\le\theta}(X)\sim C_*X^{2/3}$ for $1/3<\theta<2/3$ by (3) alone. Proof: scale the two legs by $X^{1/3}$. The positive region $xy(x+y)\le F$ has area $F^{2/3}\mathrm B(1/3,1/3)/2$ by $r=x+y$, $u=x/r$. At $p$ the probability of no hit is $(1-1/p)(1-2/p)$; exactly one specified leg of exact order $k\ge1$ with the others units has probability $(1-1/p)^2 p^{-k}$. The omitted event is a nonprimitive pair. The mean of $F^{2/3}$ with this primitive indicator gives (4); the factors are $1+O(p^{-4/3})$. To justify the limit, first restrict $c\le B X^{1/3}$ for fixed $B$. Keep only primes up to a fixed cutoff $Y$ and finite valuations up to $k_0$. Ordinary periodic lattice densities on this bounded Jordan region give the finite expectation. Lost valuations at fixed primes have upper density $O(\sum_{p\le Y}p^{-k_0})$. A larger prime changing the condition must divide both legs or have square dividing one of the three. In a box of side $Z=O_B(X^{1/3})$ their total cost is $O(Z^2\sum_{p>Y}p^{-2}+Z^{3/2})$ by counting multiples (for the sum there are at most $Z$ representations). Thus the compact limit exists. Let $B$ increase; monotone convergence on the primitive event and convergence of the product give (4). The upper tail of (3) with $s=3/4$ costs $O(B^{-1/4}X^{2/3})+o(X^{2/3})$ up to $X^\theta$ for the stated $\theta$.

**Separately, using literature.** Bernert–Browning–Lichtman–Teräväinen (BBLT), *Bounds on the exceptional set in the abc conjecture*, arXiv:2410.12234v2, Theorems 1.2–1.3, supersedes the $33/50$ reference in the memo. For fixed $t>1/2$, taking $\lambda$ just above $1/t$ gives dyadic upper exponent $(23+3t)/40$ in **$X$**, and additionally $3t/5$ when $t>1$. Use the minimum with $2/3$ and (3). In particular the asymptotic (4) extends to every fixed $1/3<\theta<11/9$: start above $t=1/2$ but below $2/3$ and cover the remaining compact interval by finitely many small overlapping exponent windows, using the lower endpoint for $\lambda$ and upper endpoint for height. This argument does not presume uniformity as $\lambda$ varies. For $1+\eta\le t\le t_0$ the tail up to $X^{t_0}$ also has bound $X^{3t_0/5+o(1)}$ by a single $1/(1+\eta)<\lambda<1$.

**Uncut high-quality tail.** Unconditionally $N_{\ge1+\eta}(X)\le X^{2/3+o(1)}$ by §1.2. The displayed height-ordered improvements cannot be summed to infinity at a saving; a sharp exponent for this tail is **open here**. Qualitative abc actually makes this count *eventually zero*, using $\eta/2$ and the moving cutoff. Even boundedness of this moving count by itself is not the assertion that there are finitely many triples of individual quality $\ge1+\eta$. No claim that $C_*$ is the full unrestricted asymptotic constant.

Pure squares in all three legs come from primitive Pythagorean **squares**, not from putting the three side lengths into an additive equation. For $u,v\asymp Y$ the squared parametrization guarantees $R\ll Y^6$ and gives order $Y^2$, hence a guaranteed $X^{1/3}$ subfamily. With two $k$th-power legs $u^k,v^k$ and their sum, the naive guarantee is $R\le 2Y^{k+2}$ giving $X^{2/(k+2)}$. These are lower constructions, not upper bounds on their rare low-radical values. Arbitrary squarefree parts or smoothness cannot push the **power** above $2/3$ by §1.2. Thus M2 holds for every fixed $0<\delta<1/3$ (eventually with coefficient one); even $\delta=1/3$ with coefficient one fails. In fact $C_*\ge(6/\pi^2)\cdot 3\cdot2^{-1/3}>1$, by dropping the excess weights and integrating over the two half-intervals in the beta integral. No pointwise Axiom D follows. In particular, the M2 test requiring a power saving for supports that carry a tall solution passes: their number is at most the total count. The proof still needs weak *pointwise* height control; it does not satisfy the stronger methodological wish of using no such input at all.

### 1.5 Finite all-height certificate

Unlike a height scan, this part uses an **effective** external starting bound. Von Känel–Matschke, *Solving S-unit, Mordell, Thue, Thue–Mahler and generalized Ramanujan–Nagell equations via Shimura–Taniyama conjecture*, arXiv:1605.06079, Proposition 10.2, pp. 96–97: apply it to the rational units $a/c,b/c$ with exact support of product $R$. Then $\log c\le R((5/2)\log R+9)$, so each exponent is $\le64R$ here. This citation, not the empirical largest hit, closes the top of the search. Every support is even and squarefree; exact support $\{2\}$ gives only $(1,1,2)$.

For $p$ on one leg, the ratio of the others is $\pm1\bmod p^{m+1}$ if $v_p\ge m+1$. For each other prime $q$ take the integer residue

$$
 A_q=(q^{d_p p^m}-1)/p^{m+1}\pmod{p^m},\qquad d_2=2,\quad d_p=p-1\ (p>2).
$$

Compute the power modulo $p^{2m+1}$ before dividing. The quotient exists by Fermat and lifting. Raising the signed congruence to $d_p p^m$ removes the sign and lifts it to $p^{2m+1}$ by the binomial theorem. Cross terms vanish, including for inverse units; the signed exponent vector of the other two legs belongs to $\ker(A\bmod p^m)$. It is nonzero except for the isolated support already handled. For a proposed row basis $B$ the checker requires integer entries, the congruences, index $|\det B|=p^m/\gcd(p^m,A_1,\ldots)$, and **strictly** $b\max_j\sum_i|(B^{-1})_{ij}|<1$ for the current uniform exponent cap $b$. Then the integer coordinates of a vector in that box must all vanish. Thus $v_p\le m$. Iterate synchronously while the maximum decreases. Lattice reduction only suggests bases; in particular an implementation assertion on a large quotient is handled by separate rational reduction with the same postconditions.

Partition each support into three unordered, possibly empty parts. Enumerate powers on two parts, and test both sum and absolute difference against the exact third support and caps. Sort and deduplicate, count both orders except at equality. There were 1,015 supports (1, 366, 491, 151, 6 by cardinality), 11,282 successful lattice certificates and 547,716 tested pairs in the recorded run; final maximal caps by cardinality 1 through 5 were 1, 12, 23, 29, 30. Counts of intermediate certificates need not be invariant under a different valid reduced basis.

| $X$ | $N(X)$ | $c\le X$ | $c>R$ | $c^{10}\ge X^{11}$ |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 0 |
| 10 | 9 | 9 | 2 | 0 |
| 30 | 35 | 29 | 8 | 4 |
| 50 | 53 | 45 | 14 | 6 |
| 100 | 83 | 77 | 18 | 4 |
| 250 | 215 | 193 | 46 | 12 |
| 500 | 381 | 347 | 68 | 16 |
| 1000 | 707 | 673 | 96 | 24 |
| 2000 | 1149 | 1079 | 150 | 26 |
| 3000 | 1745 | 1641 | 218 | 42 |
| 4000 | 2191 | 2083 | 250 | 54 |
| 5000 | 2699 | 2563 | 296 | 74 |

Largest $c$: $121+255879=256000$, $R=4290$. The 1,350 sorted unordered `R,a,b,c` lines, comma-separated ASCII with one LF each, have SHA-256 `1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14`. `--all-x --eta 1/10` emits every integer cutoff 1–5000; `--triples` emits the underlying data. A second direct coprime triangle **only through height 5000** and refactorization of all hits check the enumeration from below. Neither those tests nor a fitted finite slope proves the asymptotic.

## 2. List B — the packet and exactly what follows from it

### 2.1 Local and real audit

Compare [Twin A B5](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L77-L89), [residual as actually stated](../persistent/twin_a_astra63_cleanroom/FINAL_REPORT.md#L117-L120), [notebook 159–171](../persistent/twin_a_astra63_cleanroom/LAB_NOTEBOOK.md#L159-L171), [frey.py](../persistent/twin_a_astra63_cleanroom/scripts/frey.py#L7-L63), [anchors.py](../persistent/twin_a_astra63_cleanroom/scripts/anchors.py#L27-L38) and [collision.py](../persistent/twin_a_astra63_cleanroom/scripts/collision.py#L10-L30). Put

$$
 b=v(u-v)(u-2v),\quad c_0=u(u-3v)(2u-3v),\quad Q=u^2-3uv+3v^2,
 \qquad(U,V,W)=(27b^2,c_0^2,4Q^3).
$$

Exclude all zero legs. For $\beta=\sqrt{-3}$, $((2u-3v+\beta v)/2)^3=(c_0+3\beta b)/2$; taking norms gives $U+V=W$. The real inequality $\max(u^2,v^2)/8\le Q\le7\max(u^2,v^2)$ follows from completing squares separately in the two variables. The three legs have degree six, but are not in general primitive.

Over $\mathbb Q$ take $(u,v)=1$. Away from 6 the six linear factors have disjoint projective reductions (cross determinants supported at 2 and 3), and evaluating $Q$ at each zero yields a unit. At 2, $Q$ is odd and $b,c_0$ both even, so the common 2-part is exactly 4. After dividing by 4 the new sum is odd; the even summand has even valuation $\ge2$. At 3, if $3\nmid u$, $V,Q$ are units. Otherwise $v,b$ are units, $v_3(Q)=1$ and $3^4\mid c_0$: after removing a 3 from each linear factor one remaining factor vanishes mod 3. Thus $g=\gcd(U,V)=4\cdot27^{[3\mid u]}$. Set $(a,d,w)=(U,V,W)/g$; $w$ is a cube coprime to 6. In particular $v_3(ad)$ is **odd**, not even (subtract $2v_3(g)$ from $3+2v_3(bc_0)$).

For $E:y^2=x(x^2+A x+B)$ with $A=d-a$, $B=-ad$, substitution gives

$$
 (x,y)\mapsto (x+A+B/x,y(1-B/x^2)),\qquad
 E^*: y^2=x(x^2-2Ax+w^2).
$$

The map extends on the smooth projective curves, has degree two by the abscissae, and sends exactly $O,(0,0)$ to $O$. The discriminants are $16a^2d^2w^2$ and $-256adw^4$; $c_4^*=16(a^2-14ad+d^2)$. Thus **$W$ occurs to power four and $Q$ to power twelve**, not fourth power of the quadratic. Outside 6 each hit gives multiplicative reduction with pole order $2k$ for a linear factor of order $k$, $12k$ for the quadratic. At 3 the normalized model is multiplicative with odd order; at 2, $v_2(c_4^*)=4$ so at most one discriminant scaling of 12 occurs. No assertion of semistability at 2. Dividing by $g$ can introduce a quadratic twist; $j$ is unchanged and differences in bad-prime support are confined to 2,3.

Over a number field $K$ of degree $D$ use **unnormalized** forms in locally primitive coordinates (weights 6 and 12 permit a Weierstrass scaling). The unit checks still apply away from 6. Elsewhere, homogeneous Bézout identities on the two charts bound simultaneous valuations of $c_4^*$ and $\Delta^*$ by $O(v(6))$, thus bounding minimalization loss but **not** bounding all discriminant orders. The verifier finds the affine resultant of $U^2-14UV+V^2$ and $UVW^4$ to have absolute value $2^{232}3^{216}$ and checks infinity separately. Consequently $x=u/v\mapsto j^*$ has degree 36 with coprime homogeneous coordinates. Write $H=h(x)$, $D_K=(\log|\operatorname{disc}K|)/D$, $N=\operatorname{logTameCond}(E^*)$, $z_0=U/W$. Then

$$
 h(j^*)=36H+O(1),\quad h(z_0)=6H+O(1),\quad
 N=\operatorname{logRad}(z_0)+O(1).
$$

Here normalized finite weights are $\log N\mathfrak p/D$, and $\operatorname{logRad}$ counts hits of $0,1,\infty$. Compare [SzpiroConjecture:39–63,81–85](../../statements_only/statements_only/SzpiroConjecture.lean#L39-L85), [SzpiroConjectureSharp:101–128,236–250](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L101-L128), [AbcInequalityRelative:25–28,43–57](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L57). These are not blanket field statements with the archive's prescribed constants.

Let $A_5,L_1,Q_2$ be the finite **untruncated**, locally primitive log orders of $vu(u-v)(u-2v)(u-3v)$, $2u-3v$, $Q$. They are $\le5H+O(1),H+O(1),2H+O(1)$ by the product formula. For totally real $K$, $Q_2=2H+O(1)$ by definiteness at every embedding. Write $T$ for the weight, off 6, of odd-order hits of the five fixed linear marks. Then

$$
 N\le(A_5+T)/2+L_1+Q_2+O(1),\qquad
 \operatorname{logMinDisc}(E^*)=2A_5+2L_1+12Q_2+O(1).
$$

For $4\le s<72/11$ the coefficients $2-s/2,2-s$ are nonpositive, whereas $12-s>0$. Hence over totally real fields

$$
 \operatorname{logMinDisc}(E^*)-sN\ge (36-11s/2)H-sT/2-O_s(1). \tag{5}
$$

With $h(j^*)$ on the left this holds over **all** fields. The unquotiented discriminant gives coefficients $4-s/2,4-s,6-s$: shrinking a fixed linear factor can now lose height. For $u=1,v\to\infty$ one gets mass $32H+O(1)$ against the upper budget $5H+T/2+O(1)$, losing the balanced margin at $13/2$ in that comparison. This is a real improvement **for the discriminant-only transfer**. Over complex places, approximation to a root of $Q$ destroys the lower estimate on $Q_2$ (take $x$ a root of $mQ(x,1)+1=0$; $H=(\log m)/2+O(1)$ and locally primitive quadratic orders vanish). The $j$-map does not need this estimate.

### 2.2 Rational inputs versus bounded-degree fields

1. **R-F as posed** is $h(j^*)\le(13/2)(N+D_K)+C_D$, or the totally real discriminant version for (5). At $s=13/2$ the margin is $1/4$. Thus $H\le13T+26D_K+4C_D+O(1)$. On $y^2=x(x-1)(x-2)(x-3)(x-a_0)$, integral $a_0$, a nonbranch point can have an odd fixed hit away from 6 only at a collision with $a_0$. Indeed a denominator hit contributes even order in the homogenized six factors, and the other four fixed marks are disjoint. Hence $T\le4h(a_0)+O(1)$. The resulting conclusion is a **point height**. There is no assertion that the original three-point radical controls all five parities.
2. **Restricted abc.** The $j$ version is equivalent up to additive constants to slope $13/12$ for $z_0$ on this image. Its margin is $6-(13/12)(11/2)=1/24$. Using **only rational** packet inputs gives at least the following weaker bound for arbitrary rational triples: take $x=1+a/c$; three marks pull back to $c,a,-b$ and the other five degrees cost at most $5\log c+O(1)$. The exceptional $2a=c$ gives only $(1,1,2)$. Thus $(36-5s)\log c\le s\log R+O(1)$, i.e. **$13/7$** at $s=13/2$, not $13/12$. This is a sufficient unrestricted exponent by this transfer, not an optimality assertion. With only the discriminant version the same substitution loses up to $2H$ at one real linear cusp (the other five are bounded away simultaneously after normalization); the crude exponent is then $13/3$. Do not replace a discriminant upper bound with a $j$ upper bound without a cusp calculation.
3. **Rational BMY.** [Frontier 5:49–84](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L49-L84) proves an implication, **not an unconditional Szpiro theorem**. The generalized height dominates both $h(j)$ and log minimal discriminant. Assuming literal BMY, the gaps to $13/2$ are $1/22$ at $71/11$ and $3/22$ at $70/11$; choose smaller positive slack. The second applies for the actual condition *away from 2 and 3*. Also $13/12-35/33=1/44>0$, so even the old rational abc consequence suffices via $z_0$. Neither quoted rational result alone includes varying fields. Simply carrying the base different through the old cubic abc change would cost $6(12/11)=72/11>13/2$ on $D_K$.

4. **The field version of R-F is not merely a sparse rational test.** For the $j$-height clause at all bounded degrees it is equivalent to ordinary bounded-degree abc **at the one slope $13/12$**, with a change in degree and free constants. Indeed put $Z$ as in §2.3. Directly $z_0=-(Z^3-1)^2/(4Z^3)$. To realize any $z\in K\setminus\{0,1\}$, adjoin $\sqrt{-3}$ and a solution $Z$ of that equation with $z_0=z$; then invert the fractional linear map to get $x$. This costs degree at most $12D$ absolutely. Outside 6 constants are unramified, the quadratic discriminant for $Z^3$ is $16z(z-1)$, and the cubic root of a unit is unramified. Thus away from the three input cusps there is no relative ramification. At a hit, a local branch of tame index $e$ costs $1/e$ in the normalized radical upstairs and $1-1/e$ in the relative different, averaged with local-degree weights, exactly one downstairs. At 2,3 the relative cost is bounded by degree. Hence $N+D_{K'}=\operatorname{logRad}_K(z)+D_K+O_D(1)$ for this lift $K'$, and $h(j^*)=6h(z)+O(1)$. The forward arrow follows, and applying ordinary abc to $z_0$ gives the converse. This uses the $j$ clause, not a silent identification with the totally real alternative.

At the fixed prime $p=5$ take $u=5^k,v=1$. Then the quotient has type $I_{2k}$ with $c_4$ a unit, so the invariant-differential drop is exactly zero for arbitrarily large contact. The 2-isogeny has no new odd conductor support relative to its source. There is no bound here on a newspace congruence factor or on $v_2(r_{\rm new})$ for the **original** Frey curves. Thus the two specific local/congruence obstructions survive. The leverage below instead uses the location of the eight cusps and a different archive determinant.

### 2.3 New conditional field and parity bounds: use all eight marks

Here is a direct transfer rather than extrapolating a rational theorem to fields. Assume [BogomolovMiyaokaYau:242–251,280–288,313–327](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L242-L327), specifically the third bound, together with the genus-two determinant calculation [Wave 17, lines 58–102](../wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md#L58-L102). Its family $Y^2=(X^3-1)(X^3-\lambda)$ has normalized determinant $(5/3)h(\lambda)+O_D(\log(2+h(\lambda)))$. Recall why: after $s^6=\lambda$, the rational frame of the quotient of the two determinants has divisor $-[0]+11[\infty]$, and the collar term is logarithmic in log proximity. The cited metric comparison is for bounded absolute degree, not a requirement that $s$ be rational.

Over $K(i,\sqrt{-3})$ use

$$
 Z=\frac{2u-3v+\sqrt{-3}\,v}{2u-3v-\sqrt{-3}\,v},\qquad
 t=\frac{Z^3-i}{Z^3+i},\qquad \lambda=1-t^4 .
$$

The six linear rays go to $\mu_6$ and the two roots of $Q$ to $0,\infty$ in $Z$: the numerator and denominator before taking the ratio have product $4Q$ and difference of sixth powers $192\sqrt{-3}\,bc_0$. Now

$$
 \lambda=\frac{8iZ^3(Z^6-1)}{(Z^3+i)^4}.
$$

Hence at the zero cusp the six linear rays have index 1 and the two quadratic rays index 3. The only extra marks are three over 1 and three over infinity, each of index 4. The identity and separability give precisely this table also modulo every prime away from 6. The finitely many exceptional parameter values can be absorbed into a constant by bounded height. The map has degree 12.

Apply the archive over $F=K(i,\sqrt{-3},\lambda^{1/6})$, of degree $\le24D$, allowing a separate stable-model extension. Divide the inequality by $[F:\mathbb Q]$. The base discriminant contributes $(2+\epsilon)D_K$ by transitivity. The constant extension is unramified outside 6; at 2 and 3 the normalized relative different and the capped node costs are $O_D(1)$ by bounded absolute degree. Outside 6 a hit of order $k$ has the following cost, before arbitrarily small slack:

$$
 S(k)=\rho(3/(2k)),\qquad
 W(k)=2(1-1/e)+\rho(6/(ek))/e,\quad e=6/\gcd(6,k).
$$

Here $\rho(s)=3s$ for $3s\le1$, and $2-1/(3s)$ otherwise. The letter $W(k)$ is a weight, not the cube leg. Over 1 there are three nodes of thickness $2k$ and no ramification, hence $S$; over zero or infinity Kummer ramification has index $e$, the one node has thickness $ek/6$, and the normalized different supplies the first term of $W$. Both costs do not increase on replacing $k$ by a positive multiple, since then $e$ divides the old index and the thickness is a multiple of the old one. Every extra geometric mark has finite truncated height $\le H+O(1)$ after a fixed constant extension splitting it (unramified off 6); one can equivalently use the two degree-three divisors. Thus the extra charge is at most $3(S(4)+W(4))H+O(1)=26H/3+O(1)$. The remaining coefficient is $20-26/3=34/3$.

Write $R_1,R_Q$ for the truncated support weights of the six linear and two quadratic marks off 6. Then

$$
 \tfrac{34}3 H\le\tfrac{35}{18}R_1+\tfrac{11}6R_Q+2D_K
       +O(\epsilon)(H+D_K)+O_D(\log(2+H))+O_{D,\epsilon}(1). \tag{6}
$$

Here $W(1)=35/18,W(2)=17/9,W(3)=11/6,W(4)=16/9,S(4)=10/9$. In particular, for **each** $\xi>0$, using $R_1+R_Q=N+O(1)$,

$$
 h(j^*)\le(105/17+\xi)N+(108/17+\xi)D_K+O_{D,\xi}(1).
$$

The same bound holds for generalized height on this packet: minimal discriminant minus finite pole mass is zero outside 6 and bounded in normalized sum at 2,3 by the common-valuation bound. Both coefficients are strictly below $13/2$. This proves the full degree-controlled R-F implication from BMY. Dividing by six gives the restricted abc pair $35/34,18/17$ before slack.

Even better for the **parity receiver**, a fixed linear hit of order $k$ costs at most $(17/18)k+[k\text{ odd}]$: for even use $W(2)$, for odd $W(1)$. The five thus cost $\le85H/18+T+O(1)$; the sixth and the quadratic cost at most $(35/18+2\cdot11/6)H+O(1)$. These sum to $(31/3)H+T+O(1)$. The margin is **one**. Consequently

$$
 H\le(1+\xi)T+(2+\xi)D_K+O_{D,\xi}(1).
$$

Finally protect only three linear rays for an ordinary rational triple. Subtracting the other three linear and both quadratic charges leaves $34/3-3(35/18)-2(11/6)=11/6$. The resulting unrestricted slope is exactly **$35/33$** before slack. This **rational substitution** does not beat the [three-mark method floor](../wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md#L33-L43). The next step changes the input map itself.

### 2.4 Main conditional transfer: iterate the quadratic–quartic correspondence

**Claim.** Assuming literal BMY, for every $d$ and $\eta>0$ there is $C(d,\eta)$ such that for every $K$ of degree at most $d$ and $z\in K\setminus\{0,1\}$,

$$
 h(z)\le (1+\eta)\big(\operatorname{logRad}_K(z)+D_K\big)+C(d,\eta).
 \tag{C}
$$

This is [AbcInequalityFields:17–21,45–47](../../statements_only/statements_only/AbcInequalityFields.lean#L17-L47) at **free** intercept, not lines 57–58 or 68. In particular it gives all qualitative rational slopes, on every prime support. It is a deduction from the same genus-two BMY comparison as §2.3, not from R-F alone. The key is to retain three small pieces of contact information, even on *unrestricted* inputs, at each stage. Replacing them by a single slope after one application does not prove the claim.

**Induction invariant.** Let $\ell_v=\log Nv/[K:\mathbb Q]$ and $k_v$ be the positive order of a hit of $0,1,\infty$ (respectively $v(z),v(z-1),-v(z)$). Write $g(k)=\gcd(k,4)$, and sum only over hits off 6. A state $(C;u,v,w)$ denotes the inequality

$$
 C h(z)\le 2D_K+\sum_{P\in\{0,1,\infty\}}\ \sum_{\mathfrak p\to P}
   (2-a_P g(k_{\mathfrak p}))\ell_{\mathfrak p}
   +\delta(h(z)+D_K)+O_{d,\delta,\mathrm{state}}(1),\qquad (a_0,a_1,a_\infty)=(u,v,w).
 \tag{I}
$$

Each state holds at **every fixed degree bound** and with **every** $\delta>0$. We may first extend constants by $i,\sqrt{-3}$: outside 6 the sums and hit orders are unchanged and $D_K$ changes by $O_d(1)$. The initial state is

$$
 (C_0;u_0,v_0,w_0)=(5/3;1/18,2/9,1/18).
$$

Indeed use the family of §2.3 with $\lambda=z$ itself. Its $W(k),S(k),W(k)$ are bounded by these charges: check $k=1,2,4$ and use monotonicity on multiples of $g(k)$. The initial metric error is sublinear, and the extra epsilon-prime cost is controlled by the three truncated heights, at most $3h(z)+O(1)$. This establishes (I) uniformly in the field, including its discriminant term.

**One step.** The intermediate coordinate in the packet is $r=Z^3$. Forget $Z$ and use the correspondence directly:

$$
 z=A(r)=-\frac{(r-1)^2}{4r},\quad 1-z=\frac{(r+1)^2}{4r},\qquad
 y=B(r)=1-\left(\frac{r-i}{r+i}\right)^4=\frac{8ir(r^2-1)}{(r+i)^4}.
$$

Choose either solution of $r^2+(4z-2)r+1=0$, let $L=K(r)$, and apply the **old** state to $y$ over $L$. The omitted input $z=1/2$ has bounded height; all other admissible inputs yield $y\notin\{0,1,\infty\}$. We have $h(r)=h(z)/2+O(1)$ and $h(y)=2h(z)+O(1)$. At each prime off 6 the four points $1,-1,0,\infty$ are simple zeroes of $B$, the two points $i,-i$ have index 4 over $1,\infty$, and there are no other preimages of those values. All six are distinct. The discriminant $16z(z-1)$ gives relative ramification only over $0,1$: a pole of $z$ has even discriminant order. These facts give the entire local calculation:

| Hit of $z$ | Relative $e$ | Hit of $y$ and order | Cost including relative different, per downstairs prime weight |
|---|---|---|---|
| $0$ or $1$, order $k$ | $2/\gcd(2,k)$ | $0$, order $ek/2$ | $2(1-1/e)+(2-u g(ek/2))/e$ |
| $\infty$, order $k$ | $1$ | $0$, order $k$ | $2-u g(k)$ |
| $1/2$ | $1$ | $1$ or $\infty$, order divisible by 4 | charge the two extra points separately below |
| Other | $1$ | none | $0$ |

For the first row the displayed charge is at most $2-(u/2)g(k)$: if $k$ is odd this is equality, and if it is even use $g(k/2)\ge g(k)/2$. These costs are valid even if the quadratic splits or is trivial. More explicitly a branch with indices $e,f$ has weight $ef/[L:K]$ times the displayed cost; summing branch weights gives one. The formula for the different follows from $D_L=D_K+\log N_{K/\mathbb Q}\mathfrak d_{L/K}/[L:\mathbb Q]$ and tame exponent $e-1$ (here $\mathfrak d$ denotes the relative discriminant). At 2,3 the normalized relative term is $O_d(1)$. In particular $D_L\le D_K+2h(z)+O_d(1)$, so the old slack can be chosen sufficiently small for any requested new slack.

For the third row, $z-1/2=-(r^2+1)/(4r)$. The two absolute truncated heights of $r$ at $i,-i$ are each at most $h(r)+O(1)$ by the product formula. Thus the **entire** extra cost is at most

$$
 ((2-4v)+(2-4w))h(r)+O(1)=(2-2v-2w)h(z)+O(1).
$$

There is no assumption about a half share of primes splitting to a particular branch. This yields a valid new state

$$
 \boxed{\quad (C;u,v,w)\longmapsto (2C-2+2v+2w;\ u/2,u/2,u).\quad} \tag{T}
$$

**Closing the induction.** The invariant $C=2-u-v-w$ holds initially and is preserved. After $n\ge1$ steps put $q=9\cdot 2^n$. We obtain

$$
 C_n=2-2/q,\qquad (u_n,v_n,w_n)=\frac1{2q}(1,1,2).
$$

At $n=1$ this gives $C_1=17/9$, with $6 C_1=34/3$ as in (6). The worst radical slope is $71/68$, or **$53/51<35/33$** by averaging the three cyclic orders of $0,1,\infty$ (use $z,1/(1-z),(z-1)/z$). In general the averaged radical slope is $(3q-1)/(3q-3)$ and the different slope is $q/(q-1)$. Even without averaging, bounding each charge by 2 gives the common slope $q/(q-1)$ before slack. Choose $n$ first so $1/(q-1)<\eta$, then take $\delta$ sufficiently small in (I). This proves (C). The BMY degree cap can be taken as $24\cdot2^n d$ (constants once, a quadratic at each step, a sixth root once, with the stable-model extension separate). Constants need not be uniform in $n$; there is **no** passage to the limit at a fixed intercept. `ComputableBounds` supplies no comparison of its additive constant to the archive's specific towers.

**Why this does not contradict the earlier floor.** The earlier obstruction counts preimages of a *rational function of the original input*; here the source projection already has degree two in the first step. The discriminant is paid explicitly, but a protected simple hit on the lifted line costs only half the old loss downstairs when the quadratic ramifies. The fourth orders on the extra two points let the leading coefficient move with that same saving. This is also not a uniform saving on the old joint cusp expression ruled out in [Wave 18:205–231](../wave-18/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp.md#L205-L231). It addresses the different all-input question at [line 256](../wave-18/astra_w18_rank4_vojta_subspace_septic_and_bmy_joint_cusp.md#L256).

For the census this means **conditionally on BMY** that every moving tail of §1.4 eventually vanishes. Taking any one fixed $1<\theta<11/9$ in that section gives $N(X)\sim C_*X^{2/3}$ under BMY and the cited height-ordered theorem. Neither consequence is used in the unconditional counting proof.

### 2.5 Consequence for general elliptic curves, still conditional

In fact (C) gives generalized Szpiro with **$6+\eta$** at bounded degree and free constants. Write $H_j=h(j)$, $N=\operatorname{logTameCond}$, and $B=\sum b_p\ell_p$ with $b_p=v_p(\Delta_{\min})-\max(0,-v_p(j))$. Thus $H_j+B$ is exactly the [naive height:101–103,125–128](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L101-L128). For $j\ne0,1728$ put $z=j/1728$. Then

$$6\operatorname{logRad}_K(z)+B\le 5H_j+6N+O_d(1).$$

Indeed at a zero of $z$ of order $k$ reserve $2k$, and at a zero of $1-z$ of order $k$ reserve $3k$; these cost $5H_j+O(1)$ altogether. At good primes off 6 the respective orders are divisible by 3 and 2, hence cover the radical. At multiplicative poles $b_p=0$. At additive poles $b_p=6$ by short minimality and $2v_p(c_6)=3v_p(c_4)$. At integral $j$ in additive reduction $b_p=v_p(\Delta_{\min})\le10$ by short minimality. A zero of $z$ has $b_p+k$ divisible by 3, so $6+b_p-2k\le12$; at a zero of $1-z$, $b_p+k$ is even and $6+b_p-3k\le12$. The remaining additive primes need at most 10. At 2 and 3, $b_p=O(v_p(6))$ by the integral short-model scaling test (if $b_p>36v_p(6)$ divide $c_4,c_6$ by fourth and sixth powers of a uniformizer and use coefficients $-c_4/48,-c_6/864$). The same minimality bounds treat the constant $j=0,1728$ cases directly. Apply (C) with small $\delta>0$ to obtain $(1-5\delta)(H_j+B)\le6(1+\delta)(N+D_K)+O_{d,\delta}(1)$, as required. This strengthens the conditional slopes, not the intercepts or the other conjuncts of the Szpiro files.

## 3. List B — the elliptic singleton, with all the other clauses retained

### 3.1 Substitution and the model issue

Use $K=L$, $d=[K:\mathbb Q]$, an elliptic curve $E/K$, a ratio-chart embedding $c$ and $P\in E(K)$. Write $B_1=(2d)^{\operatorname{ack}(32,1)}$, $H_P=B_1\,c.\mathrm{canon}(P)$, and $S_E=\sum_{w\text{ bad}}\log Nw$ **without dividing by $d$**. The inertia definition is the good reduction criterion for elliptic curves. A singleton generates iff $P$ is nontorsion: the identity endomorphism already gives a dense orbit then; for torsion the entire endomorphism orbit and any fixed division hull are finite. The ratio functions glue to a morphism into projective space: compatibility on field-valued points gives the transition equations on reduced overlaps; the self coordinate is 1. The separating condition makes it nonconstant. Pullback of the hyperplane bundle has degree $b\ge1$, and $c.\mathrm{canon}(P)=b\widehat h(P)$ for the absolute canonical height attached to $[O]$; the degree-zero part grows at most linearly on multiples by the height pairing. This uses the field-degree normalization of [LangSilvermanConjecture:306–333](../../statements_only/statements_only/LangSilvermanConjecture.lean#L306-L333), compare [AbcInequalityFields:17](../../statements_only/statements_only/AbcInequalityFields.lean#L17).

For a regular top form model $m$ write $\omega$ for its differential. In dimension one, finite positive complex squared mass forces a nonzero **holomorphic** differential: a pole of order at least one has divergent integral even on a punctured disk, and outside finitely many points the coordinate-integral definition counts the sheets by change of variables. On an elliptic curve this is an invariant differential. Such models exist by taking an affine chart with a separating coordinate and removing the coefficient's poles. Form the ordered exterior product $\Omega_{12}$ on $E^{12}$; the points, embedding, dimension in $B_1$, and bad places remain those of **$E$**, not of the power.

Set $n_w=\operatorname{ord}_w\Delta_\omega-\max(0,-\operatorname{ord}_w j)$, with zero pole contribution at $j=0$. By [the ground calculation:24–50,71–87](../wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md#L24-L87), the fixed scalar cost is $n_w\log Nw$ at twelve, including negative $n_w$, and the squared mass is the twelfth power. In the archive sign convention

$$
 F_{12}=-\sum_w n_w\log Nw-6\sum_{s:K\to\mathbb C}\log\operatorname{archSqNorm}(m,s)
 =h^{\rm fix}_K(E^{12})=12\operatorname{relFaltingsHeight}(m).
$$

The absolute stable value is $F=F_{12}/(12d)$. At six the fixed height would be lower than six times the relative value by $\frac12\sum_{n_w\,\mathrm{odd}}\log Nw$. This substitution uses [LangSilvermanConjecture:17–35,46–58,68–91](../../statements_only/statements_only/LangSilvermanConjecture.lean#L17-L91); there is no free switch to a tensor-power argument in `InLogLattice`.

**Literal elliptic substitution.** For every $K,E,c$ as above and every nontorsion $P$ require

* $1\le H_P$ and $S_E\le H_P$;
* for **every** regular $m$, `Eventually` the smooth-multiplier `DegreeBelow` with bound $H_P$, and **$F_{12}\le12d H_P$**;
* for every archive smooth model that is semistable in its stated sense **or** proper, its ground multiplier `DegreeBelow` with bound $H_P$.

See [LangSilvermanConjecture:169–188](../../statements_only/statements_only/LangSilvermanConjecture.lean#L169-L188), [206–258](../../statements_only/statements_only/LangSilvermanConjecture.lean#L206-L258), [270–286](../../statements_only/statements_only/LangSilvermanConjecture.lean#L270-L286) and [335–379](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L379). In particular changing line 340 alone deletes **neither** line 339 **nor** lines 341–342. `Eventually` quantifies over composita, not just an unspecified completion. `Over` asks for different ground ideals.

**Elliptic model comparison.** In fact the elliptic singleton is equivalent, at the very same budget, to

$$
 \boxed{\qquad \max\{1,S_E,F_{12}/(12d)\}\le B_1\,c.\mathrm{canon}(P).\qquad} \tag{7}
$$

The reverse implication needs the following geometry; it is not supplied by rounding the norm.

* The smooth-place multiplier ideal is the Néron invariant differential ideal. A smooth essentially finite type valuation ring spreads out on a smooth chart; on its generic fibre the rational map to $E$ extends by the Weil extension property, then to the chart by the Néron property. For the converse take the generic DVR of the Néron identity component over each finite prime. This is the [ground comparison, lines 120–132](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L120-L132). A global semistability extension and semistable base change identify all subsequent normalized degrees with $F$ (archimedean embeddings repeat with extension degree). Geometric integrality and the independence and generation clauses of `IsCompositum` give the usual scalar-extended function field. Thus the existential fractional ideals in `Eventually` exist, and the budget holds.
* Here is a check for **arbitrary** ground models in the third bullet, not just the Néron model named in `Over`. Let $Y$ be one, $\mathcal N$ the Néron model, $f:Y\to\mathcal N$ its generic identification extended by smoothness. Work over a finite-place DVR, after strict henselization if desired. The smooth quasi-compact separated model has finitely many vertical components, each a curve by smoothness and density of the generic fibre. A component dominating a Néron component gives **equal generic DVRs** since one dominates the other in the same function field. Then local regularity there detects precisely the Néron order; the converse inclusion on every chart follows by pullback. For a proper $Y$, $f$ is proper, its image closed and dense, hence surjective. In particular the special identity component is proper (a surjective image of a proper scheme is universally closed here), so reduction is good, and a dominant component exists.
* In the archive semistable alternative $Y$ is surjective. For each positive integer $n$ the specified lift $f_n$ of $[n]$ takes a vertical component dominantly to one of the finitely many components by local quasi-finiteness. We have $f f_n=[n]f$ by separatedness. No vertical component can be contracted by $f$: if one were mapped to a closed point, kill that point by $n_0$ in the special fibre over the algebraic closure of a finite field. At its generic DVR the image under $[n_0]f$ lies in the formal kernel. Each subsequent $[p]$ increases the order of the identity parameter by at least one ($[p]T=pT+O(T^2)$). For $n=n_0p^k$ the pullback of a fixed rational parameter regular near the identity, vanishing on the identity section and nonzero generically, then has order at least $k+1$. But it is the pullback under $f_n$ of that parameter composed with $f$ on a target component contracted to the identity. Its order is one of finitely many finite orders, because $f_n$ is dominant there and the ground uniformizer has order one on both sides. Contradiction. In case of additive reduction, multiplication by the component-group exponent times $p$ would contract **every** component after composing with $f$, also impossible. Thus reduction is semistable and the detected Néron degree again equals $F$.

These arguments treat degree one on an elliptic curve; no claim that the component argument proves the higher-dimensional analogue. In this dimension (7) is the remaining scalar inequality. In particular the term $S_E$ is real: varying quadratic twists of a fixed curve can keep $F$ fixed and have arbitrarily many new bad primes.

### 3.2 A noncircular sufficient condition from one point's components

Here is an unconditional test on the **point** rather than another volume comparison. It does not invoke a Szpiro estimate or a Lang-type lower bound as a black box. Background inputs are the canonical local-height decomposition, Tate's local formula and the three elementary local averaging estimates in C. Petsche, *Small rational points on elliptic curves over number fields*, arXiv:math/0508160, Lemmas 3–5. I use the archimedean partition and the lower bounds for differences there, not its global theorem. These inputs are separate from $E^{12}$; bounded-place cases of Lang have classical antecedents.

Write $D_v=\operatorname{ord}_v(\Delta_{\min})\log Nv/d$ at finite primes; $J_\infty=d^{-1}\sum_s\log^+|s(j)|$. Let $\mathcal S$ be **split multiplicative** primes, and $m_v(P)$ the order of the image of $P$ in the component group there. Define

$$
 W_0=1+J_\infty+\sum_{v\mathrm{\ finite}}D_v,\qquad
 D_0(P)=\frac{1+J_\infty}{d}+\frac1{16}\sum_{v\notin\mathcal S,\,v\mathrm{\ finite}}D_v
 +\sum_{v\in\mathcal S}\frac{D_v}{m_v(P)^2}+\max_{v\in\mathcal S} D_v
$$

with empty maximum zero. **Claim:** if $R_0\ge1$ is an integer and $W_0\le R_0 D_0(P)$, then

$$
 \widehat h(P)\ge W_0/(2^{94}R_0^5),\qquad
 \max(1,S_E,F)\le 2^{95} d R_0^5\ c.\mathrm{canon}(P). \tag{8}
$$

To see the second comparison, $S_E\le d W_0$ and $h(j)\le W_0-1$. For the invariant area convention of §3.1, uniformization by $\mathbb Z+\tau\mathbb Z$ gives

$$
 12F=\frac1d\sum_v\max(0,-v(j))\log Nv
 -\frac1d\sum_s\log\left((2\pi)^{12}(\operatorname{Im}\tau_s)^6
                  |q_s\prod_{n\ge1}(1-q_s^n)^{24}|\right),
$$

where the first sum is finite-place only, $q_s=e^{2\pi i\tau_s}$. Indeed the displayed modular discriminant with $(2\pi)^{12}$ is the discriminant in $dz$; scaling $dz$ to the rational form cancels the lattice area scaling in $F_{12}$ by the product formula. In a reduced domain $y\ge\sqrt3/2$, the logarithm of the product alone has absolute value $<1$ by the geometric series. If $y\le2$, $2\pi y<13$; otherwise $|E_4-1|\le240\sum n^4|q|^n<1/2$, so $j=E_4^3/(q\prod(1-q^n)^{24})$ gives $2\pi y\le\log^+|j|+4$. Thus $12F\le h(j)+20$ suffices, giving $F\le2W_0$.

For the first inequality take $n=2^{28}R_0^2$, start with $6912n=24^2\cdot12n$ distinct multiples of $P$. At an infinite place maximizing $\log^+|j|$, keep a common box of the 24-by-24 local partition. At a split place of largest $D_v$, if present, keep a common twelfth of the Tate valuation circle. Intersect by pigeonhole and take exactly $n$ points $P_i$. Average ordered differences $i\ne j$ with denominator $n^2$; their global height average is $\le(6912n)^2\widehat h(P)$.

* At the selected archimedean place the partition gives local height at least $\max(1,\log^+|j|)/288$ on each difference, thus after weighting and omitting diagonals at least $(1+J_\infty)/(1152d)$. All other infinite places together lose at most $((\log n)/2+16/5+J_\infty/12)/n$ by the archimedean pair bound, using the local-degree weights.
* At a nonsplit multiplicative or additive place the component order over the local field is at most four. The finite-place estimate gives at least $(1/16-1/n)D_v/12$; at good places use nonnegativity. At a split Tate place the intersection term is nonnegative, and the remaining kernel is $D_v B_2(r_i-r_j)/2$, $B_2(t)=\{t\}^2-\{t\}+1/6$. In its absolutely convergent Fourier expansion $B_2(t)=\pi^{-2}\sum_{k\ge1}\cos(2\pi kt)/k^2$ every double sum is nonnegative. Frequencies divisible by $m_v(P)$ all give full mass. Removing the diagonal leaves $(m_v(P)^{-2}-1/n)D_v/12$. This uses the point's order, not necessarily the full Tamagawa number.
* At the chosen split place, $B_2\ge13/144$ on the difference arc, giving at least $13D_v/576$ even after discarding the diagonal. This pays for **both** its $D_v/m_v(P)^2$ term and its maximum term with coefficient $1/1152$.

Hence the average is at least $D_0(P)/1152-W_0(\log n+4)/n\ge D_0(P)/2304$, since $\log n+4\le\sqrt n$ here. This proves (8). No local positivity assertion about a single split point is valid in general: $B_2(1/2)=-1/12$.

**Consequences.** Equation (7) follows whenever $2^{95}d R_0^5\le B_1$; in particular $R_0\le32d$ fits the printed budget by a vast margin. If $|\mathcal S|\le k$, take $R_0=d+16+k$. If $h(j)\le J$, take $R_0=\lceil d(1+J)\rceil+16$, since $\sum_{\mathcal S}D_v\le h(j)$. Thus fixed bounds give computable free constants, not automatically the identical printed constant for every conceivable numerical cutoff. A positive fraction of the discriminant on bounded **point** component orders works even if the total number of split places and their fibre lengths are both unbounded. The free-constant conclusion is uniform on classes with $R_0$ bounded by a fixed polynomial in $d$, and the exact printed comparison is displayed in (8).

**A varying test with an actual point.** For positive integers $5\mid n$ set $a=4n^2+2$ and

$$
 E_n:Y^2=X(X-4)(X-a),\qquad P_n=(2,4n).
$$

Its double has abscissa $a+1/(4n^2)$, of negative 5-adic valuation at good reduction 5. Hence $2P_n$ is nonzero in the torsion-free formal kernel over $\mathbb Q_5$ (formal logarithm on $5\mathbb Z_5$). All primes $p>5$ dividing $2n^2-1$ give split multiplicative poles: the nodal reduction at $X=4$ has tangent slopes $\pm2$. Arbitrarily many can be prescribed at once: infinitely many primes divide these values, by testing multiples of any putative finite list, and the individual congruences combine with $5\mid n$ by CRT. Yet $\Delta=256a^2(a-4)^2$, and $j=256(1-t+t^2)^3/(t^2(1-t)^2)$ for $t=a/4\ge2$ gives $j\ge32t^2$. Thus $\sum D_v\le\log|\Delta|\le16\log2+4\log t\le 2\log j+6\log2$. For $d=1$ even $R_0=8$ suffices. This proves the printed elliptic singleton on this family for **all** nontorsion points and all archive embeddings, not only the marked section.

**A conditional check joining §§2 and 3.** Write $M=\sum_{v\in\mathcal S}\log Nv/d$ and $D_{\rm ns}=\sum_{v\notin\mathcal S,\, v\text{ finite}}D_v$. Then $N\le M+2D_{\rm ns}$ and $M^2\le W_0 D_0(P)$ by Cauchy–Schwarz, since $m_v(P)\le\operatorname{ord}_v\Delta_{\min}$. Thus if $N\ge W_0/A$ for $A\ge1$, then either $D_{\rm ns}\ge W_0/(4A)$ or $M\ge W_0/(2A)$, giving $W_0/D_0(P)\le64A^2$. Under BMY, §2.5 gives $W_0=1+H_j+B\le7(N+D_K)+O_d(1)$. On any fixed field this bounds $W_0/D_0(P)$ (use $D_0(P)\ge1/d$ for bounded $W_0$), hence gives the full elliptic singleton with a **field-dependent free constant**. This is not the printed uniform polynomial. No part of (8) assumes this conditional argument.

**What still costs height.** If no degree-polynomial constant suffices for the elliptic singleton, (8) forces examples where **split multiplicative mass dominates**, no one split place carries even an inverse-polynomial fraction, and the mass on point components of any polynomially bounded order is negligible at the corresponding scale. More precisely, on a sequence with $W_0/D_0(P)>(2d)^j$ as $j\to\infty$, the fractions for the largest place and for all orders $\le M$ are bounded by $(2d)^{-j}$ and $M^2(2d)^{-j}$ respectively; the other finite and archimedean fractions are at most $16(2d)^{-j}$ and $d(2d)^{-j}$. This is a necessary obstruction, not a construction of such a sequence. What is missing is a joint estimate on the local positions of **one global point and its multiples**, including intersection terms, in precisely that diffuse regime. The ground product does not supply it. The separate torsion hypotheses and higher-dimensional isotypic grid in the [free-register reduction](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L109-L144) are not proofs of (7) and are not needed for (8).

## 4. Gate C, evidence limits and replay

**List B — derived.** Unconditional here means a mathematical argument without conjectural premises, not a claim of formal certification or of independence of prior mathematics. The cyclic count, the short and dyadic bounds with their stated ranges, the finite census with its effective starting theorem, the isogeny and cusp identities, elliptic model comparison, and the local criterion (8) are in this register. **Only the arrows** from archive BMY to (6), (C), the resulting slopes and parity bound are in List B, not the BMY hypothesis or an unconditional Szpiro theorem. The ground twelfth-power comparison uses the cited Wave 19 proof. Neither its substitution nor the equivalence of the two restricted slopes is itself a reduction in difficulty.

**List A — not proved.** No sharp order of the moving uncut high tail, no matching unrestricted upper constant in (4), no exact dyadic law beyond the indicated range, no **unconditional** all-epsilon pointwise abc, no prescribed tower comparison, no unconditional R-F or BMY, no new congruence-index bound, no global singleton estimate in the diffuse split regime, no general higher-dimensional `LangSilverman`, `OverGround` or `HeightGap`. The new hand arguments merit review, especially (2), the interpolation variant, the quadratic induction (T) and the ground-model quantifier in (7).

**Foundational Leverage.** The same distinction between a prime's presence, its order and its residue data explains why powers can be compressed in the census, why contact changes the BMY charge without changing tame support, and why the order of a point on a Tate component adds information absent from the ground differential norm.

[Six-anchor register](../../STRENGTH_LEDGER.md#L12-L21). Here “no arrow” means none supplied in this lane, not a nonimplication theorem.

| Anchor and benchmark | Logical status and scope |
|---|---|
| `ANCHOR-ABC` / `ABC-QUAL-FREY` | ZFC ⇒ the total counting exponent, not a pointwise estimate. Archive BMY ⇒ (6) ⇒ R-F. R-F for $j$ across bounded degrees ⇔ ordinary $13/12$ at free constants by lifting. **BMY ⇒ (T) iterated ⇒ (C) ⇒ `ABC-QUAL-FREY`**, not the prescribed intercept. ZFC alone does not yield that conclusion in this report. |
| `ANCHOR-AXD` / `AXD-DYADIC` | ZFC ⇒ arbitrarily large multiplicative contact with zero differential drop in §2.2. No direct degree or new congruence estimate. Any qualitative degree consequence via the ledger’s separate abc equivalence remains conditional on BMY here. |
| `ANCHOR-ERH` / `ERH-F12-SIZE` | No arrow; the elliptic Cartesian power here has no connection to the named spectral benchmark. |
| `ANCHOR-ARTIN` / `ARTIN-A5-PAIR` | No arrow; no assertion of holomorphy or growth. |
| `ANCHOR-DED` / `DED-A5-RHO4` | No arrow; no assertion about the zeta quotient. |
| `ANCHOR-GEOM` / `GEOM-INTERFACE` | ZFC ⇒ elliptic ground formula and model comparison ⇒ singleton ⇔ (7) in dimension one. ZFC ⇒ (8) ⇒ (7) in its budget range. No period-domain comparison or universal closure. |

**Replay from the repository root:**

```sh
uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_radical_census_rf_and_e12_langsilverman_check.py --selftest
```

**Computed coverage.** The final standalone `--selftest` exited 0 using Python with SymPy 1.14.0; the offline command above is the local replay interface. It checked the archive seal and selected lines; 21,952 integer cost patterns, CRT and signed-subset samples, two small strip ranks; the symbolic cube, isogeny, resultants and substitution; 11,218 primitive packet samples; rational slope calculations, 526 projective residues of the correspondence, 40 state recursions and additive residual tests; rounding for $-60\le n_w\le60$, 502 nonempty Bernoulli grids, constants and the marked section; the exhaustive kernel certificates and the two comparisons in §1.5. It rejected 30 mutations, including a proper sublattice, boundary equality, dropping differences, conflating two quality filters, sign and root-count errors, wrong cusp and field charges, six instead of twelve and a false local positivity step. This checks algebra, finite data and failure modes, **not** uniform asymptotics, the cited theorems, stable models, interpolation in arbitrary dimension or the analytic height comparison. No proof assistant was run. Inbox frontmatter and relative links are checked in isolation; whole-wiki math validation is delegated to the coordinator and not claimed here.
