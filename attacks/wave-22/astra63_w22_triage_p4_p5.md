# Wave 22 · First-pass replay of W22-P4 and W22-P5

**Scope.** Web 6 Pro and Astra count as one lineage. Every new result here is `unchecked`. Only the named pre-existing checkpoints carry their recorded audits. Gate C and D each gain zero anchors and zero whole files. No kernel execution. Research leverage is **HIGH** for the extension to arbitrary frames.

| Submission | Verdict | Decisive evidence | Remaining gap |
|---|---|---|---|
| W22-P4 | **PARTIAL-SALVAGE** | Exact local saturation, redundant ordinate test, sharper weight correction and a reproducible denominator calculation. | The avoidance construction drops shortness. The submission supplies neither a global surplus nor a new obstruction exploiting the short root. The certified frontier already excludes points of height $\le H/8192$ for sufficiently large $H$ under the stated import and phase assumptions. |
| W22-P5 | **SURVIVES-FOR-CROSS-FAMILY-AUDIT** | The rational circuit bound meets the literal strict entry and normal cap. The conic implication retains its explicit antecedents. | The common model is missing. The arithmetic proof leaves larger place sets open. |

**Provenance.** SHA-256 prefixes for W22-P4 are `5565d9daf21e` (response), `9eb6cd82144d` (note), `22b242cab93c` (ZIP). W22-P5 is `f329f9723d66`. The four inputs were read-only. The embedded task matches the W22-P4 draft text. The literal Row 25 source is present there. The W22-P5 draft contains the literal Rows 02, 05, 18 and frozen solver. Row 39 was checked separately. Source comparisons use Lean 4.34.1 only. The frontier pins below match their registered proof blobs and the live errata at `8a0dd898`.

**Reading key.** P4 and P5 labels refer to the corresponding submissions. R4 and R5 mark additions made in this review. `exec: false` applies to all paper arguments, including hand-checkable examples. Only the explicitly marked finite replay depends on execution. No claim of a second audit follows from the replay.

## 1. LOAD-BEARING PROVED

### P4 · Exact inputs, ordinate and denominator

**P4 C0–C2. PROVED-FULL [theorem | unchecked | class] · exec: false.** In (121) set $b=1727$, $k=\mathbb Q(\beta)$, $I^2=-b$, $s=I\beta$, $K=k(I)$, $a=(1+b\beta^2)/1728$, $H=p\sum_i\log q_i$. The relation for $\beta$ gives $\beta=(b(1728V-1)-s^2)/(1728bU)$, so $K=\mathbb Q(s)$. Since $k$ is real quadratic and $bD_\beta$ is nonsquare, $b$ is nonsquare in $k$ (square a general $r+t\sqrt{D_\beta}$). Thus $i=\sqrt{-1}\notin K$. For every $g\in k^\times$, both signs of $Ig$ have nonsquare norm $bg^2$. Neither is a square in $K$, so $Ig$ cannot be a square in $K(i)$ either, by comparing the $i$ coefficient. For $y^2=Ig$ the maps $(I,i,y)\mapsto(-I,i,iy),(I,-i,y)$ generate the dihedral group of order eight over $k$. In particular $y\notin K$.

Use $g=(2\beta-3z-bz^3)/1728$ for $z\in k$. The model $Y^2=X^3+3bX+2b^2\beta$ has $X=-bz$, $Y^2=b^2(1728g)$. Its ordinate may require a quadratic extension. The twist factor from the original ordinate has square $-1728bI$. At $g=0$ the point is 2-torsion. Taking $D=b$ instead makes $i\in k(I)$ and degree eight impossible. These controls isolate both guards.

Write $\mathfrak d(x)=\prod_{\mathfrak l}\mathfrak l^{\max(0,-v_{\mathfrak l}(x))}$ for the denominator ideal of nonzero $x$. For every $x\in k$,
\[
 D(x)=N\mathfrak d(x)=\operatorname{lcm}(\operatorname{den}\operatorname{Tr}x,\operatorname{den}Nx).
\]
With $v_\ell(\ell)=1$ order the conjugate valuations $u\le v$. For $u<0\le v$ the trace detects $u$. For $v<0$ the norm detects $u+v$. Otherwise both are integral. Counting embeddings with local multiplicity gives the asserted ideal exponent, including ramification. Use $D(0)=1$. For $X_j=X([j]P)$ on the integral model with $P$ nontorsion and $X_1\in k$, $R_m=D(X_m)/D(X_1)$ is integral. At a negative valuation the monic degree-$m^2$ numerator has valuation $m^2v(X_1)$ and the denominator has valuation at least $(m^2-1)v(X_1)$. This formula and the same finite input already occur in CP-W3-001 (`496b61a1`, still one lineage).

**Control for the other routes.** At $x=2$, $x^6-1=63$, the odd-support price is $\log7/2$, the quadratic discriminant is 28 and $t=4225/256$. On $Y^2=X^3-1$, doubling $(4,3\sqrt7)$ gives $(8/7,13\sqrt7/49)$. The parameter $-8\sqrt7/13$ has depth $1>2/6$ over 7. Thus the nonzero double is in the torsion-free formal range. Its multiples disprove deleting the odd-depth cost with field and curve fixed. At $x=1$ the price is zero and $t=1$ lies outside the simple-source chart. The disk exponent $8/e-2$ is zero at $e=4$ and $-2/5$ at $e=5$.

### P4 · What the prescribed places pay

**P4 C3–C5, C9. PROVED-FULL [theorem | unchecked | class] · exec: false.** For $p>5$ prime, $m\in\{2,3,5\}$ and phases $\pm i/p$ at the designated poles put $N=2p$, $d_i=2\min(i,p-i)$. In $u^3-3u+2s$ translate the positive node by $u=1+x,s=1+y$. Then $v(x)=d_i$, $v(y)=N$. In the local multiplicative parameter the two initial orders are $N\theta,N(1-\theta)$, distinct off the half-phase. The centering shift has order at least $N$ (the short-model center is a sign modulo the discriminant). Equivalently near the node the equation is $Y^2=x^2(3+x)+2y$, so the two branches $Y\pm x\sqrt{3+x}$ have product $2y$ and smaller order $v(x)$ off the tie. The negative node gives the same orders. All changes to $X$ are by units here.

The expansions of $\psi_2^2,\psi_3$ start from $4(3x^2+x^3+2y)$ and $12x^3+3x^4+24y+24xy$. For $\psi_5=32F^2Q-\psi_3^3$, using the polynomials below at $(A,B)=(-3,2s)$, the edge vertices $(10,0),(5,1),(0,3)$ have coefficients $144,41472,-13824$. The remaining monomials have exponent pairs $(11,0),(12,0)$, $(i,1)$ for $6\le i\le9$, $(i,2)$ for $3\le i\le6$, $(i,3)$ for $1\le i\le3$ and $(0,4)$. They are higher at positive slopes away from the breaks. Thus for $d=d_i$ the squared orders are
\[
 2d,\quad 2\min(3d,N),\quad 2\min(10d,5d+N,3N).
\]
These equal $2p[m^2t(i/p)-t(\{mi/p\})]$ for $t(x)=x(1-x)$ by splitting at $1/3,1/5,2/5$. The prime condition excludes each tie. At a pole $s^2-1=-1728a$ gives order $2p$ for the difference from its residue sign. Since $p\nmid mi$, both abscissae are integral at the same bad place. Its residual is exactly zero.

For $B_2(x)=\{x\}^2-\{x\}+1/6$, $W_m=(p/2)\sum_i B_2(mi/p)\log q_i$, set $\Delta_i=B_2(mi/p)-B_2(i/p)$. Permutation and reflection give $\sum\Delta_i=\sum i\Delta_i=0$. After subtracting $(p^2+i+1/2)\log2$, the residual log weights are below $\log2/2$ in modulus. Since $|\Delta_i|\le1/4$ and $H>p^2(p-1)(p+1/2)\log2$,
\[
 |W_m-W_1|/(m^2-1)\le p(p-1)\log2/48 < H/(48p^2).
\]
In (86) the squared division polynomial has $d=n=m^2-1$. Substitution of the orders gives $2(W_m-W_1)/(Hn)$, zero on the uniform grid and below $1/(24p^2)$ in modulus on the actual weights.

For primitive $G$ with $n=\deg_uG>0$, each specialization $G(\pm1,u)$ is nonzero, so $0\le T_\pm/n\le r$ for $0\le r\le1/2$. The oscillation of $\overline T/n+B_2(r)$ is at most $1/2$. The paired log weights in base two equal $p(2p+1)+e_i$, $0<e_i<2$. The mean absolute deviation of $e_i$ is at most one by the variance bound. Normalizing gives total variation at most $1/(2p(2p+1))$ and perturbation at most $1/(4p(2p+1))$. This leaves the uniform supremum in (87) open here.

For (88), $|s|_v\le A_v^3$ at finite places and $|s|_v\le42A_v^3$ at infinity. Translating by signs costs no finite coefficient norm. Each sign has absolute weight $1/4$ above a designated split prime, including after extending the coefficient field by summing the local degrees. Each gains $2p\,T_\pm\log q_i$ before weighting. The total gain is $H\int\overline T\,d\nu$. Using $\sum w_v\log A_v=(H+J_j)/6$, the coefficient cost $h_1$ and the excess $nE(P)$, the product formula for a **nonzero** value gives
\[
 \frac{H}{n}\int\overline T\,d\nu\le\frac d{6n}(H+J_j)+E(P)+\frac{h_1(G)}n+\frac d{3n}\log42 .
\]

**P4 C6. PROVED-FULL [theorem | unchecked | class] · exec: false.** At fixed (121), $p>5$, take $B_0=157\prod_{\ell\le19,\ \ell\ {\rm prime}}\ell$. For $X_1=N_0/B_0^6$ require $N_0\in\mathcal O_k$ a unit over $B_0$ and $v(X_1+b\beta)=d_i$ at each pole. At any finite list of remaining good places avoid the roots of $\psi_2^2\psi_3\psi_5$, degree 19 with leading coefficient 60. Each residue field has size greater than 19. Congruences modulo distinct prime powers, taking one extra digit for exact orders, give infinitely many such $N_0$. Either ordinate gives an actual point. Over $B_0$ formal depth $3v(B_0)>v(\ell)/(\ell-1)$ gives the increment $2v(m)$ in the abscissa denominator, hence norm factor $m^4$ and nontorsion. Thus $R_m/m^4$ simultaneously avoids any fixed finite rational cutoff, including the good conjugates if selected. No height or lattice bound is preserved.

### P4 · Exact replay and a separating prime

**P4 C0-A, C3 boundary, C7. EXACT-COMPUTED [theorem | unchecked | finite_test] · exec: true.** The ZIP passed CRC, flat regular-file and manifest checks. The enclosed note matches the separate note byte for byte. The only script (`27929b9b0273`) takes the six pairs below. It does not read the supplied JSON (`15ba95af35a8`). A local time guard interrupted the first attempt before output. A fresh isolated worker run of the unchanged script with assertions enabled, Python 3.12.3 and SymPy 1.14.0 reproduced **every JSON field except `elapsed_seconds`**, including all decimal digits of all three ratios. The fresh JSON hashes to `e286f8622427e99b6efe69f1aa129a2cda00b25f1f331bc00875925597aeb046`. Dropping time and keys ending in `_approx` recursively and encoding sorted compact JSON gives `3e17ee03e3c95348d5d92ddf7d0d166c6a875d2bde6c12239c2280ab8cce6707` on both sides. No log or digest decides a mathematical inequality.

At $p=7$ the pairs are $(33555611,114),(47457961,132),(67114675,126),(94909013,12),(134218987,24),(189814571,12)$. Use $q_i=x_i^2+by_i^2$, take $X$ to be the negative real part and $U$ the absolute $I$ coefficient of $\prod(x_i+Iy_i)^{14}$, $V=(X+1)/b$ and $X_1=-b(\beta+\prod q_i^{d_i}/49)$. Each prime certificate factors $q-1$ completely, proves its factors recursively down to 2 and exhibits an element of order $q-1$ modulo every prime divisor of $q$ by modular powering and gcd. The windows, $X^2+bU^2=(\prod q_i)^{14}$, trace gcd and both nonsquare tests pass. The depth above 7 is one in absolute units. $D(X_1)=2401$. The squared orders for $i=1,2,3$ are $(4,12,40),(8,24,68),(12,28,84)$ and reverse for $i=4,5,6$. The script lifts simple roots and checks nonzero residues before reading orders. All opposite orders and all designated $v(X_m)$ are zero here.

| $m$ | Bits in $R_m$ | $(v_2,v_3,v_{11},v_{157},v_7)(R_m)$ | Raw (2) divided by $R_m$ | SHA-256 prefix of plain decimal digits |
|---|---:|---|---|---|
| 2 | 7911 | $(7,0,1,0,0)$ | $1727^4$ | `c0b1e70cb4e3` |
| 3 | 21119 | $(0,6,0,0,0)$ | $1727^8$ | `76019f45021d` |
| 5 | 63348 | $(0,0,0,0,0)$ | $1727^{24}$ | `b7e75a20f77c` |

The supplied tangent/secant and division routes share a quadratic arithmetic class. To check that common dependency separately, work integrally modulo $\beta^2-1728U\beta+1728V-1$ with $z=49X_1$, $A=49^2(3b),B=49^3(2b^2\beta)$. Double by $z_2=((z^2-A)^2-8Bz)/(4(z^3+Az+B))$. For $(i,j)=(2,1),(3,2)$ compute
\[
 z_{i+j}=\frac{2((z_i+z_j)(z_i z_j+A)+2B)}{(z_i-z_j)^2}-z,\qquad z_1=z.
\]
This follows by adding the two opposite secant formulas since $i-j=1$. Carry numerator and denominator pairs $(U',V')$ without inversion. The trace and norm for $X_m$ are $\operatorname{Tr}(U'\overline{V'})/(49NV')$ and $NU'/(49^2NV')$. Reduced denominators recover exactly $2401R_m$ in each case. The $m=2$ value alone falsifies dropping the small-prime cancellations.

**Adversarial plug-ins.** Re-expansion of the original cubic and division recurrence gives the following strict increases for the unsquared polynomials. These are local tests on smooth cubics outside the prime phase restriction.

| Residue prime | $(x,y)$ | Polynomial | Minimum to observed order |
|---|---|---|---|
| 7 | $x=49,\ y=-x^3(4+x)/(8(1+x))+7^7$ | $\psi_3$ | $6\to7$ |
| 7 | $x=49,\ y=-x^5/288$ | $\psi_5$ | $20\to22$ |
| 13 | $(13^4,4\cdot13^{10})$ | $\psi_5$ | $30\to31$ |

The script asserts only a strict increase at the middle edge. Direct substitution gives 22. It also checks the discriminant $2^{51}3^{15}$, derivative $-6912-4032\sqrt3$ and $t=-25/2$ of the unscaled special sextic, without explicitly evaluating the section. At $x_0=2+\sqrt3$ direct expansion gives $(5-3\sqrt3)R_+(x_0)=A_0(x_0)=-832-480\sqrt3=-(5+3\sqrt3)R_-(x_0)$. Hence the value is zero and the two marked points coincide on a smooth fibre.

**R4a. PROVED-FULL [counterexample | unchecked | instance] · exec: false.** The good conjugate really can contribute. Keep that same $p=7$ field and pole data. At $q=1125979052027413$ take $\beta\equiv725562446648575610654538622198\bmod q^2$. Substitution gives zero in the quadratic equation and $a\not\equiv0\bmod q$. For $r=654913944448360$ and $F(X)=X^3+3bX+2b^2\beta$,
\[
 F(r)\equiv84100305550381q\pmod{q^2},\qquad F'(r)\equiv388923508271711\pmod q .
\]
Replace only this good residue prescription in C6 by $X_1\equiv r\bmod\overline{\mathfrak q}_1^2$. The duplication numerator is $F'(r)^2-8rF(r)$, a unit. Thus $v_{\overline{\mathfrak q}_1}(\mathfrak d_2)=1$ while the designated prime still pays zero. This changes the point and preserves the phases, with no shortness guarantee.

### R4b · What the certified frontier implies for the same point

**PROVED-FULL [implication | unchecked | class] · exec: false.** This review argument is independent of the proposed error 8. Assume (121), prime $p\ge512$, $X_1\in k$, the prescribed phases and $\delta_k=\tfrac12\log|\operatorname{disc}k|\ge H/12$. Then
\[
                 \max_{m=2,3,5}\log R_m>3H/4096 .
\]
This is a sufficient discriminant condition. The import used below to obtain it uniformly is separate.

First $\operatorname{Tr}a\equiv-X(2+1728X)\bmod q_i$ is a unit. Indeed $q_i\mid X$ would force $q_i\mid U$ by the norm equation, impossible because the prime element $x_i+y_iI$ and its conjugate generate distinct primes over $q_i$ and no other factor contributes there. Thus $(a)$ has order $2p$ at just one degree-one prime per split $q_i$. The estimate uses the field discriminant. In particular $D_\beta=|\operatorname{disc}k|\,[\mathcal O_k:\mathbb Z[\beta]]^2$.

Nontorsion follows even if only the phases and the abscissa were checked. A torsion order must be divisible by $p$ by the phase map. An order-$p$ multiple still has every multiple's abscissa in $k$. Reduction above 5 is good and injective on $p$-torsion since multiplication by $p$ is invertible in the formal kernel. The nonzero points modulo sign would give $(p-1)/2$ distinct finite abscissae in a residue field of size at most 25, impossible. Now CP-W3-014 (2) gives $\widehat h>H/8192$.

For clarity, the local estimates in CP-W3-014 (3) have the following two-sided form for $j=1,2,3,5$. Set $Y_\sigma=\max(1,|\sigma\beta|^{1/3})$ and $z_{\sigma,j}=\sigma X_j/Y_\sigma$. Then
\[
 2j^2\widehat h=\tfrac12\log D(X_j)+\tfrac12\sum_{\sigma}\log^+|z_{\sigma,j}|+2W_j+\epsilon_j,\qquad |\epsilon_j|\le70 .
\]
Indeed the nonzero phases leave only $2W_j$ at poles. At other finite places the good coordinate $x$ has $X=\pm I(12x+b_2)/\sqrt{c_4}$ for integral $b_2$ and unit $c_4$. Thus $0\le\log^+|x|_v-\log^+|X|_v\le-\log|12I|_v$, costing at most $\log(12\sqrt b)<7$ in total. At infinity the scaled coefficients are $A=3b/Y_\sigma^2,\ B=2b^2\sigma\beta/Y_\sigma^3$, bounded by $2^{13},2^{23}$. The absolute discriminant lies in $[1,2^{56}]$. The homogeneous duplication pair on a unit vector has maximum between $2^{-220}$ and $2^{31}$ by the degree-four resultant $\Delta^2$ and the order-eight adjugate as in 014. The two-sided error in twice the local height is at most $(220/3+56/6)\log2<60$ from the duplication sum and discriminant correction. Averaging over the two embeddings gives the displayed slack.

**Choosing one multiplier at both embeddings.** On the scaled curve write $F=z^3+Az+B$, $G=3z^4+6Az^2+12Bz-A^2$,
\[
 Q=z^6+5Az^4+20Bz^3-5A^2z^2-4ABz-8B^2-A^3,\qquad J=32F^2Q-G^3 .
\]
For $m=2,3,5$ the respective multiplication denominators $D_m$ are $4F,G^2,J^2$. The numerators are $(z^2-A)^2-8Bz,\ zG^2-8FQ,\ zJ^2-8FGQ(J-4Q^2)$. These follow by duplication and addition, or the division recurrence. The sums of coefficient moduli of $F,G,Q,J$ are below $2^{24},2^{28},2^{50},2^{104}$ by substitution, so each numerator and denominator has sum below $2^{256}$.

For any pair the denominator resultant is an integer polynomial in $A,B$ with absolute value at least one **at these scaled coefficients**. To see this, their leading coefficients are fixed nonzero integers. A common root on a smooth complex cubic would give a finite point killed by two coprime multipliers. Hence every nonconstant irreducible factor of the resultant cuts out the singular curve $4A^3+27B^2=0$ (an irreducible plane curve). It is therefore a constant times a power of this primitive polynomial, with nonzero integer constant by primitivity. Here $4A^3+27B^2\ge1$ directly, using the $A$ term if $|\sigma\beta|\le1$ and the $B$ term otherwise.

Let $R=\max(1,|z_{\sigma,1}|)$. At $(z_{\sigma,1}/R,1/R)$ homogenize each denominator to its own degree $m^2-1$. For each pair the resultant matrix of size $l\le32$ sends the degree-$(l-1)$ monomial vector of maximum one to monomial multiples of the two forms. The adjugate gives a maximum of the two forms at least $1/(l!\,2^{256(l-1)})>2^{-8192}$. Thus each embedding loses at most one multiplier. A common remaining $m$ has $|z_{\sigma,m}|\le2^{8448}R$ at both embeddings since the numerator has degree $m^2$.

Subtract the $j=1$ identity at this $m$. With $Z=\max_m\log R_m/(4(m^2-1))$ the preceding weight estimate gives
\[
 Z\ \ge\ \widehat h-\frac H{48p^2}-\frac{8448\log2+140}{6}
 \ >\ \widehat h-\frac H{48p^2}-1024\ >\ H/16384 .
\]
The last step uses $H>p^4/3>2^{25}$. Now $\max\log R_m\ge12Z$. This argument uses the same point throughout and proves only the required direction with slack.

**Frontier accounting.** The pre-existing two-family status is confined here to CP-TF-001 (`6c66b290`), CP-W3-013–015 (`e0c03776`), 016 (`c84d03c9`), 021 (`0773336e`), 022 (`ac30440c`). The registered errata entries are 347, 315–317, 320, 337 and 342 respectively. The new R4b deduction still needs a separate audit.

* Under `[trusted_external_import | openai/math@0a7d702b | SharpHigherABC]`, `Unbounded.sharp_higher_abc` with $n=2$, degree cap 2, $u=1$, base $\mathbb Q$, extension $k$ and tuple $(1,b\beta^2,-1728a)$ forces $P=1$ for the exceptional polynomial. The height is $H+\log1728$, the base cost is one and the radical norm is at most $(6b)^2(\prod q_i)|N\beta|$. The charge is at most $\delta_k$, with possible strict inequality at 2. CP-TF-001 therefore gives $\delta_k/H\ge1/(1+\epsilon)-1/2-1/(2p)-B_\epsilon/H$. At $\epsilon=1/13$ and $H\ge4B_{1/13}$ this is at least $3/28>1/12$. Thus R4b applies to **any** such root for sufficiently large $H$. No effective threshold is claimed. Without this import the discriminant condition remains explicit.
* CP-W3-022 gives $h\ge2^{-16}\rho^5H$ for arbitrary abscissa degree $e=[k(X_1):k]$, $\rho=\min(1,\delta_k/(eH))$, $\rho H\ge3840$, for nontorsion points. If $H\ge28B_{1/13}$ under the same import, the finite slope is at least $9/28>2/7$. Adding $H\ge13440e$ suffices for $h\ge H/(2^{11}7^5e^5)$. This phase-free height result does not extend the quadratic trace formula.
* CP-W3-013 and 015 give two odd nodes of thickness $p$ at each chosen pole and the dyadic separating node of thickness $v(2)$ on the degree-at-most-eight sextic after the specified stable extensions, with thicknesses scaled on further extension. The degree-two lattice uses $x\omega^2/2$. In 016 the normalized node sum is $H+\log2$ and the determinant slope is $2/3$, requiring discriminant slope $1/3$. On the different quadratic-base sextic in 021 they are $3H+12\log2$, $5/6$ and $5/12$. The uniform liminf $1/2$ from CP-TF-001 clears both restricted tests. The finite $5/14$ alone does not clear $5/12$. Neither restricted implication prices a computable intercept for all curves.

### P5 · Literal circuit bound and strict entry

**P5 P1–P3. PROVED-FULL [theorem | unchecked | class] · exec: false.** Row 18 lines 20–40, 50–51 and 61–68 take $h$ to be the log of a projective product divided by $d=[K:\mathbb Q]$. Only the **forms** have a prefixed 1. For $K=\mathbb Q$ use a primitive integral $x$, $H=\|x\|_\infty$, $h=\log H$, $N=n+1$, and $H_0=\mathrm{listHeight}(L)$. Weak entrance is $\mathrm{LHS}\le H^{-r-1/N}$, with a separate **strict** height threshold. The normal cap is $4^r(r+1)^2(1+H_0)$.

For a nonzero integer tuple of length $k\ge2$ summing to zero with no proper nonempty zero subsum, put $u=\min v_p(b_i)$ and $P=\prod |b_i|p^{-v_p(b_i)}$. Then $\max|b_i|\le2^{k-2}p^uP$. The pair case is immediate. Merge two entries of minimum valuation (there must be two modulo $p$ after division). Their sum $c$ is nonzero for $k>2$ and the shorter tuple is still nondegenerate. For the new minimum $u'$, $p^{u'}|c|p^{-v_p(c)}\le|c|\le2p^u|b_1b_2|p^{-2u}$. Induction controls all unmerged entries and $p^uP$ controls the merged ones individually. For $k\ge3$ the tuple of positive summands $1,1,2,\ldots,2^{k-3}$ and negative total $-2^{k-2}$ attains the constant at 2, starting with $(1,1,-2)$.

For $R=r+1$ and every $r$ rows independent, write $L_i=A_i/q_i$ with $(q_i,A_i)$ primitive, positive $q_i$, all entries bounded in modulus by $e^{H_0}$. Signed maximal minors $c_i$ give $\sum c_i A_i=0$, $0<|c_i|\le r!e^{rH_0}$. The partial sums over proper nonempty subsets are nonzero normals, at most $2^r-1$ up to complement, of height at most $\log((r+1)r!)+(r+1)H_0$. Outside their kernels apply the tuple lemma to $b_i=c_i A_i x$. Put $D_L=\prod |c_iq_i|$, $M=\max |b_i|$. Each infinite frame omits one row, giving at least $\prod |b_i|/(M H^r D_L)$. At $p$, omitting any one row gives at least $p^u\prod |b_i|_p$ since $|c_iq_i|_p\le1$ and $\|x\|_p=1$. This proves
\[
 h\le N\log(2^{r-1}D_L)
\]
under weak entrance for $T=\{p\}$. For $T=\varnothing$ drop $2^{r-1}$ directly. The upper bound is below $N(r+1)^3(1+H_0)$ by $\log(r!)\le r(r-1)$. The printed exponent of 2 in `singleBound` is $[32(r+1)]^{3r+70}2^7N^6(\lfloor\log_2 N\rfloor+2)^7$ here. Thus strict entry forces one of the listed normals with room in the cap.

**Exact controls.** In the coordinate circuit append $S=\sum x_i$. If every value is nonzero, one unit can be omitted at every finite prime, and a largest value at infinity. This gives $\mathrm{LHS}_{\min}=P_{\rm out}/(M H^r)$ where $P_{\rm out}$ is the part of $|S\prod x_i|$ outside $T$ and $M=\max(H,|S|)$.

* Write $SB(n)=\mathrm{singleBound}(3,4,1,n)$. At $m=3SB(0)$, $x=(1,-1,2^m)$, use $X,Y,Z$ at infinity and $X,Z,S$ at 2. Both factors are $2^{-2m}$. Weak entrance is equality, $2\log2>1$ gives strict entry and $(1,1,0)$ works. Removing 2 leaves minimum $2^{-2m}>2^{-4m}$, failing weak entrance.
* At $(2,-4,1)$, $T=\{2\}$, $n=0$ the factors $1/32,1/8$ give $4^{-4}$. The small-height branch is sharp. In $2a-4b+c=0$ with digits $0,\pm1$, first $b=0$ then $a=c=0$. Strict entry fails.
* The submitted $(5,-3,2^m)$ with $3X+5Y+Z$ only tests height zero. To force actual dependence on coefficients take positive coprime odd $a<b$, forms $X,Y,Z,aX+bY+Z$, $x=(b,-a,2^m)$, $T=\{2\}$, $n=1$. For arbitrarily large $m$ the same frames give $ab\,2^{-4m}\le2^{-7m/2}$ and strict entry. For $2^m>b(a+b)$ a normal of norm below $b$ would have last coordinate zero, then be a multiple of $(a,b,0)$. The minimum height is exactly $\log b$.

### R5a · Two places suffice for arbitrary frames

**PROVED-FULL [theorem | unchecked | class] · exec: false.** This answers H1 with the following explicit convention. Include individual selected rows and allow the same row in two frames as two labels. Let $K$ be any number field, $r\ge2$, arbitrary $R,n,L$, and assume `Frames`. If the number of infinite places plus $|T|$ is at most two, the **literal Row 18 conclusion** holds. In particular over $\mathbb Q$ this removes both the list-size and general-position restrictions for one finite prime.

Write $S$ for those places and $a_v$ for infinite multiplicity or 1 at finite places. Use the unpowered absolute values of the source and
\[
 t_v(L)=|Lx|_v/\|x\|_v,\quad M_{jv}=\max(1,\|L_j\|_v),\quad
 J=\log(r^2 r!)+(r+1)H_0 .
\]
For each row, $\prod_v M_{jv}^{a_v}\le e^{dH_0}$ over **all** places. The exceptional family consists of the selected rows and the sums on one side of each minimal dependence between the two labelled frames, with coefficients given by minors as below. Taking the finite union over frame choices makes the list depend only on $L$. A vanishing selected row value already gives a normal.

Suppose $S=\{v,w\}$. Sort each frame independently by increasing $t$, writing values $t_{v,i}$ and $t_{w,i}$, $1\le i\le r$. For each $i$ take the first $i$ rows at $v$ and the first $r+1-i$ at $w$. Among these $r+1$ rows choose a minimal dependence $I$ of size $s+1$. It must use both frames. Choose $s$ columns of full rank. Signed $s$-minors $c_j$ give a relation on all columns because the chosen columns span the column space. Every $c_j$ is nonzero by minimality. Hence
\[
 y=\sum_{j\in I_v}c_jL_j=-\sum_{j\in I_w}c_j L_j\ne0
\]
by independence within either frame. This remains true for proportional copies across frames.

Put $C_u=(r^2r!)^{[u\mid\infty]}\prod_{j\in I} M_{ju}$. Each minor costs at most $(s!)^{[u\mid\infty]}\prod_{k\in I\setminus\{j\}}M_{ku}$. Summing the terms gives $\|y\|_u\le C_u$ everywhere, so $h(y)\le J$. At $v$ evaluate the first expression, at $w$ the second. Then
\[
 t_v(y)\le C_v t_{v,i},\qquad t_w(y)\le C_w t_{w,r+1-i},\qquad
 t_u(y)\le C_u\quad(u\notin S).
\]
At the other places use the bound on the row coefficients and the local dot product. The factor $r^2$ allows both sums at infinity. Outside the exceptional family $yx\ne0$, so the product formula gives
\[
 e^{-dh(x)}=\prod_u t_u(y)^{a_u}
       \le e^{dJ}\,t_{v,i}^{a_v}t_{w,r+1-i}^{a_w}.
\]
Multiplying over $i$ uses each local evaluation **exactly once**, even with ties. For one place use each row itself and the same product formula. In both cases
\[
 \mathrm{LHS}\ge e^{-dr(h(x)+J)},\qquad
 \text{weak entrance}\ \Longrightarrow\ h(x)\le NrJ .
\]
Here $J\le(r+1)^2(1+H_0)$, and $\mathrm{singleBound}(r,R,d,n)\ge Nr(r+1)^2$ directly from its exponent. The discriminant and finite log costs are nonnegative. Thus strict entry forces a normal at or below the printed cap. Over $\mathbb Q$ this gives H1 with $C_r=r(r+1)^2$. If “partial circuit” excludes shared singleton rows, retain the stated convention. With two identical independent bases their unlabelled union has no circuit, yet a zero evaluation is possible.

**Stress test with disjoint rational frames.** Take
\[
 (X/2,Y/3,Z/5),\qquad ((3X+5Y+Z)/2,(6X+10Y+Z)/5,(X+Y)/7).
\]
Their cleared determinants are $1,-2$. At $(5,-3,2^m)$ and $T=\{2\}$ with $m=8\cdot\mathrm{singleBound}(3,6,1,0)$, $H_0=\log10$. The factors are $1/(2H^2)$ and $1/H^2$. Both entries hold by $8\log2>1+\log20$. The middle prefixes give $(3,5,0)$ up to scalar. For a point **outside** the cuts for this frame pair, $(1,11,121)$ gives $\mathrm{LHS}=1/79860$. Indeed the two-row spans from each side intersect in lines with primitive representatives $(3,5,0),(0,2,1),(0,4,1),(2,0,-1),(4,0,-1)$ or a selected row. All evaluate nontrivially. The ordered products before dividing by $H$ are $1,11/3,121/20$.

### P5 · Conic and exact cutoff

**P5 P4–P5. PROVED-FULL [implication | unchecked | class] · exec: false.** Let $A,B$ be coprime positive integers, $C=A+B$, $x=(A^2,AB,BC)$ and $H=\max(A^2,BC)$. Reduction modulo $A$ and $B$ gives all integral normals $(Bu,-Au-Cv,Av)$. If both parameters are nonzero use the outer coordinates, otherwise inspect the middle one too. The minimum primitive norm is $\max(A,B)$, attained at $(B,-A,0)$. Thus $h(y)\ge(h-\log2)/2$, above the cap 1024 at strict entry. Since $S=C^2$, write
\[
 E=\log(A_0^3 B_0^2 C_0^3),\quad P=A_0 B_0 C_0,\quad
 Q_T=A_0 C_0(P/\operatorname{rad} P)^2,\quad \Delta=\log Q_T ,
\]
where subscript zero denotes the part outside $T$. Then $\mathrm{LHS}_{\min}=e^E/(C^2H^3)$ and entrance for some frames means $E\le2\log C-h/N$. At $(1,2,3)$ and $T=\{2,3\}$ the factors $1/18,1/4,1/27$ multiply to $1/1944$, $E=0$, and strict entry fails. At $T=\{3\}$ instead, $Q_T=1$, $E=2\log2$ and entrance holds precisely for $N\ge3$.

Assume only the Row 02 statements `NaturalInequalityAt` for indices $0\le m\le43$ with exponent $1+1/(m+1)$ and $K_m=\operatorname{tower}_3(12m+90)$. Put $k_m=\log K_m$, $\Sigma=\sum_{p\in T}\log p$, $R_T=\sum_{p\in T,\ p\mid ABC}\log p$ and $\beta=2\log C-h\in(0,\log4)$. Substitute $\log\operatorname{rad}(ABC)=R_T+(E-\Delta)/2$ and entrance in that premise. Collecting terms yields
\[
 (m-n+1)h+(m+2)N\Delta
 \le N(2(m+1)k_m+2(m+2)R_T+\beta). \tag{33}
\]
For $m=n$ this implies $h\le2N^2(k_n+2)+4N^2\Sigma$. Here $SB(n)=2^{e(n)}$ with $e(n)=2^{560}N^6(\lfloor\log_2 N\rfloor+2)^7$. The sufficient comparison $2^{12n+90}+2+\lceil2\log_2N\rceil\le e(n)$ switches exactly at 43/44. Indeed $e(43)>2^{611}>2^{606}+13$ while $e(44)<2^{617}<2^{618}+13$, and $e(n+1)/e(n)\le2^6(3/2)^7=2187/2<2^{12}$. For earlier indices the additive term is at most 13. Thus $n\le43$ is covered. When $E=0$ use $h\le2k_0+4\Sigma$ for every $n$.

**R5b. PROVED-FULL [implication | unchecked | class] · exec: false.** For $n\ge44$, $m=43$, the submitted $Q_T^{45}\ge H$ gives coefficient 45 on $h$ after moving the $\Delta$ term. It suffices to retain coefficient **one**. The weaker hypothesis
\[
                         Q_T^{45N}\ge H^{N-44}
\]
already yields $h\le N(88k_{43}+90\Sigma+\log4)$ since $44-n+N-44=1$. Put $Q=2^{2^{606}}$. This bound is below $90NQ(1+\Sigma)$. Now $SB(43)>4096Q>90\cdot44 Q$ and $SB(n)/N$ is nondecreasing, proving the printed exclusion. No abc premise is discharged by this calculation.

For $(A,B,C)=(1,5,6)$, $T=\{2,5\}$, $Q_T=3$, $H=30$, entrance switches from false to true between $N=11,12$ by $4^{11}<30\cdot3^{11}$ and $4^{12}>30\cdot3^{12}$. At $(1,4,5)$, $T=\{5\}$, $Q_T=4$ comes solely from the repeated factor of $B$, with entrance at $N=8$. To separate R5b at $N=45$, take $A=1,B=2^{37},C=B+1$ and all support except 3. Then $C\equiv3\bmod9$, $Q_T=3$, $E=3\log3$, $3^{45}<H<3^{2025}$ and $(C^2/27)^{45}>H$. This keeps weak entrance and loses strict entry. It proves a strict enlargement of the sufficient test.

### P5 · The surviving geometric statements

**G1–G2. PROVED-FULL [theorem | unchecked | class] · exec: false.** Use **integer** $T\ge1$ for the retained rays. In one coordinate cone insert the prescribed rays by star subdivision. In a maximal-determinant nonregular simplicial cone take a nonzero lattice point of the half-open fundamental parallelepiped and make its ray primitive. On the smallest containing face all its coefficients are in $(0,1)$. In every adjacent cone the new determinants are the old ones times one of these coefficients. The pair (maximal determinant, number attaining it) decreases lexicographically and no old ray disappears. A residual crossing cannot have its primitive contact on a retained ray. Thus $|h|_1\ge T+1$ and at most $\dim X$ charges of size $L\ell_v$ cost at most $L\dim X\, |h|_1\ell_v/(T+1)$. Integral monomial coordinates in the selected regular cone have nonnegative valuation. This is a chart-local statement. At $T=2$ the ray $(1,1)$ resolves that contact and $(1,2)$ attains the bound in the fan with just that insertion.

On the generic curve require $J$ to be a **line** of degree $dL>0$, $0\to\mathcal O^a\to V\to J\to0$, $W=V\oplus\mathcal O e$, a nonzero map $J\to\mathcal O e\otimes\Omega^1$ inducing the field on $V$ and killing $e$, and a supplied saturated invariant flag of strictly decreasing quotient slopes. Its first slope is positive. The first term cannot lie in the trivial kernel by the determinant minor bound. Since the line map is generically injective, invariance and saturation put $\mathcal O e$ inside that term, which splits off this summand and has rank at least two. The quotient is generically generated by the remaining trivial summands. Hence the last quotient has nonnegative degree if there is one. Decreasing slopes and degree additivity give nonnegativity and $\sum R_jt_j=1$ for slopes divided by $dL$. As each prefix contains $\mathcal O e$, it is invariant under any absolute field with image in $\mathcal O e\otimes E$. No self-intersection bound follows.

At $g=2$, $s=1/3$ both branches of `rho` in Row 05 line 245 give 1 and the minimizer is 1. For $(r_i,e,a_i,m_{ij})=(2,4,1,3)$, $(q,M)=(2,6)$, the monomials with both exponents below $q$ give length four and $q^2/(eM)=1/6$. In $xy=b_0$ the singular quotient is $R/(b_0)$ of length $v(b_0)$ over the ground DVR. These computations do not identify the infimum over all models in `tau`.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**P4.** The error-eight comparison in CP-W3-001 is an earlier one-lineage candidate (errata 285). C8 would follow from it by the weight estimate. Neither the ZIP nor R4b verifies two-sided error eight. R4b uses the discriminant hypothesis and avoids needing extraction. An unconditional replacement must supply enough discriminant or a direct denominator argument for the same root. The stronger slope-one sketch in CP-TF-001 is outside the certified part.

* Route A still needs the actual marked descent with zero raw support, residue-field equality, nonzero 3-vector, nontorsion point and priced nonsimple exceptions. Given those, (52), and degree, height, discriminant and exceptional constants $c_d,c_h,c_\delta,H_0$, one has $1+h(t)\le151(1+h_{\rm st}(B)^+)$ and $\delta_K\le\delta_F+c_\delta+140$. Thus the proposed maximum of $151c_h(141+c_\delta)(M_0c_d)^{1000}$ and $(1+H_0)/2^{1000}$ is bookkeeping. No such numerical correspondence is produced.
* Route B correctly preserves every full division fibre up to rational translation under $P\mapsto P+[M]R$, $M=\operatorname{lcm}(1,\ldots,T)$. For norm $m$ translate by $[M/m]\bar\alpha R$. At $T=2$ half-integral coordinates of norm $\pm2$ are impossible modulo 8 after clearing 2. Integral coordinates have even total sum, so $\alpha/(1+i)$ on the right belongs to the order and is a unit. Conjugation by $1+i$ normalizes the order, giving the norm-two compression. This does not preserve (56) under unbounded translation, nor prove the original field's different estimate. CP-W3-006 is provisional.
* Row 25 lines 221–245, 327–341 and 352–379 require the original smooth quasi-compact models, differential tests, unnormalized support, all embeddings and all three predicates including generating sublevels, regulator with half pairing and subgroup counts. No origin-height slice discharges that conjunction.

**P5 and the literal interfaces.** Rows 02, 05, 18, 25, 39 match `5d791fa4`. Row 39 (`85338fc1fa56`) and the frozen solver (`f3c3a370e897`, manifest match, `0a7d702b`) impose different obligations. Neither submission invokes the solver.

* Row 39 lines 182–186, 252–262, 312–359 and 384–386 require `Data`, proper cuts for every index, and existence of moduli for arbitrary eligible local representatives. The numerical inequalities apply to **every** supplied admissible modulus. Truncation uses the minimum with local log norm away from $S$, then relative and base degree normalization. With $G=\mathrm{fiveExponentials}$, $T=\mathrm{threeFold}$, $j=\lfloor1/\epsilon\rfloor$, the cut uses $\max(G(g),B)$. Bounded degree uses $B=T(g+r[k:\mathbb Q],j)$ and additive log-root discriminant. Unbounded degree uses $B=T(g,j)$ and $2^B(B+\mathrm{weilTerm})\log(2[F:\mathbb Q])^B(1+\mathrm{logRoot}(F))$. The qualitative conjunction also needs one cut and exponent before $S$ and the representatives for all field degrees. None is an antecedent supplied to P5.
* Solver lines 936–938 and 954–1054 require an encoded problem with patch, presentation and contact data, relative degree cap and positive rational tolerance. `coverage` is existential. `solve_correct` supplies a partial recursive cut and positive integer on valid encodings. `prescribed_correct` accepts an integer intercept in positive dimension. `Problem.Correct` gives a unique lift off the cut and boundary, with truncated finite hits divided by absolute degree and the discriminant in the field of definition. There is no printed bound for the equation or normal, no uniform unbounded-degree cut and no conversion here to arbitrary local representatives. P5 legitimately spends none of these declarations.
* Row 05 lines 280–288 and 313–327 require all four inequalities after relative-degree division, one total computable intercept and six further conjuncts. G1–G2 leave (5)–(8) on one model, the rank-two square, (9)–(10), specialization with inertia, effective atlas and metric estimates, computability and identities open. No compatible global witness is supplied in P5.
* Under the stated finite abc hypotheses a remaining positive-conic simultaneous entry needs $n\ge44,\ |T|\ge2,\ E>0,\ Q_T^{45N}<H^{N-44}$ and both original entrance tests. No existence follows. The full Row 18 still includes three or more places and arbitrary frames.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** P4 suggests separating the actual short root by its coefficient restrictions if the imported discriminant estimate is unavailable. C6 supplies no such restriction. For P5, R5a resolves the two-frame idea with labelled rows. A further-place bound would need a height-dependent loss compatible with the strict threshold. The fixed-prime obstruction below rules out constant loss in that approach.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**P4. REFUTED [counterexample | unchecked | class].** The dihedral test cannot filter nonzero admissible ordinates. The raw expression at $6b$ fails already by $1727^4$ at $m=2$. The three local boundary substitutions refute extension to tied slopes. Discarding a whole rational prime loses R4a's good-conjugate denominator. C6 defeats forced growth below a fixed cutoff only after dropping shortness. The $p=7$ input cannot witness $p\ge512$ or the claimed short-root extraction.

**P5. REFUTED [counterexample | unchecked | instance].** For $x=(-9,7,1)$, $T=\{3,7\}$ the signed tuple $(-9,7,1,1)$ is nondegenerate but $M=9>4P_{\rm out}=4$. Minimum product is $9^{-4}$ at $n=0$. The normal $(1,1,2)$ works and strict entry fails. This kills the unchanged multi-prime tuple estimate. In (33) choosing $m=n-1$ gives zero coefficient on $h$, useless at $\Delta=0$. Off the conic the strict-entry point with $X+Y=0$ disproves transporting high-normal exclusion.

**R5c. REFUTED [counterexample | unchecked | class] · exec: false.** Even a fixed pair of finite primes rules out every positive constant in a three-place extension of (40). Take $r=2$, $X,Y,X+Y$, $T=\{2,3\}$ and $x=(2^a,-3^b)$ for positive integers $a,b$. Then $H=\max(2^a,3^b)$ and
\[
 H^2\mathrm{LHS}_{\min}=|2^a-3^b|/H=1-\exp(-|a\log2-b\log3|).
\]
The difference is prime to 6. The ratio of logs is irrational by unique factorization. Partitioning the fractional parts of its first $M+1$ multiples into $M$ equal intervals gives nonzero differences tending to zero. These points avoid every fixed finite set of rational hyperplanes eventually, since their primitive normal has norm $H$. For an exact plug-in use
\[
 a=936021361635908802301548714003935992446832785637,\quad
 b=590563727034563984957508038059757509394880543411 .
\]
Then $670940<2^{180}(a\log2-b\log3)<670941$. To reproduce, for $t=2,3$ use $u=(t-1)/(t+1)$ and sum $2\sum_{j=0}^{209}u^{2j+1}/(2j+1)$ with positive tail at most $2u^{421}/(421(1-u^2))$. Thus the product after scaling is below $2^{-160}<e^{-108}$. No simultaneous entrance claim is made. This refutes the constant-product route alone.

**Geometry guards [counterexample | unchecked | class].** At the unsubdivided crossing $xy^5,x^5y$, the two old reciprocal sums $6/5$ give total deficit $5/9$ versus 1 at $(1,1)$, a gap $4/9$. Twisting a pulled-back rank-$r$ bundle by $-NE_0$ on a point blow-up changes $2\operatorname{ch}_2$ by $-rN^2$ by orthogonality and $E_0^2=-1$. Additivity in the original exact sequence has no mixed term, since $\operatorname{ch}_2(V)=\operatorname{ch}_2(\pi^*B)+J^2/2-[Z]$. Two literal qualifications matter for the local statements.

* For **real** $T=3/2$ the regular quadrant already contains every required ray but $(1,1)$ remains a crossing of weight $2<T+1$. Use integer $T$ or $\lfloor T\rfloor+1$ in G1. The weaker charge with denominator $T$ survives.
* If the line condition implicit in G2 is dropped, on a genus-two curve take $J=\Omega^{\otimes2}\oplus\Omega$, $V=\mathcal O\oplus J$, and map only the $\Omega$ summand to $e\otimes\Omega$ by identity. The saturated invariant flag $\Omega^{\otimes2}\subset W$ has quotient slopes $4,2/3$, yet its first term omits $e$. This does not affect the intended relative-line situation.

**Proposed errata entry for the coordinator.** W22-P4/P5 · one lineage · preserve opposite good primes and small-prime cancellation, require the actual discriminant or the named import for R4b, restrict R5a to at most two total places, exclude constant loss already at $\{\infty,2,3\}$, retain the abc premises, integer fan cutoff and relative line. No tracked errata were edited.

## 5. DO-NOT-REDO & KILL CRITERIA

* **A.** If the field test sees only $D_4$ or the forced pole powers, discard that gain. If a competing construction drops the actual point, phase or shortness, restrict its conclusion accordingly.
* **B.** If the proof uses $\operatorname{disc}(\mathbb Z[\beta])$ as the field discriminant without its index, or replaces the marked field by a division field without pricing the relative different, stop that inference.
* **C.** If a frame argument uses a third place with constant loss, apply R5c first. If a repeated row is treated as an independent extra direction, restore the two labels and the singleton cut.
* **D.** If an abc index above 43, a free cut-height bound or a computable geometric intercept is used, require the additional premise and price it. Do not infer strict entry from equality at the weak threshold.
* **E.** If flattening changes the bundle, require its signed correction. If even one source conjunct is unresolved, withhold whole-file credit.

### Cross-family audit order

1. **Carbon, first priority.** Challenge R5a for two different frames, duplicate rows, tied order statistics, complex multiplicities, nonprincipal denominators and the literal cap. Check R5c against fixed $T$. Then test P5 P1–P3 and R5b at $n=43,44$.
2. **Fable, first priority.** Challenge R4b independently of CP-W3-001. Check the good-coordinate error, denominator resultant and common multiplier, the phase-to-nontorsion step, and the exact transition from CP-TF-001 to 014. Then reconstruct R4a and C7 from the integer pairs and check the G1–G2 guards. Neither referral is credited as performed.

### Claim records for the coordinator

Each block is one object. Positive papers and computations remain qualified in register bin 2 until distinct-family review. The scoped negatives use bin 4. No registered record has changed.

```claim-json
{"id": "CLM-W22-P4-001", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C1 · Dihedral ordinate test", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$k=\\mathbb Q(\\sqrt D)$ real quadratic, $b=1727$, $bD$ nonsquare, $I^2=-b$, $g\\in k^\\times$, $y^2=Ig$.", "statement_tex": "$y\\notin k(I)$ and $k(I,i,y)/k$ is dihedral of order eight.", "open_gap_tex": "No height information.", "constants_exact": [], "scope_counterexample": "At $g=0$ the ordinate is zero.", "next_target": "Check both signs of the norm obstruction.", "requires": [], "kills": [{"target": "Dihedral closure filters nonzero ordinates", "instance": "Every qualifying nonzero g", "keeps": "Both quadratic nonsquare guards", "drops": "No height or shortness restriction is needed"}], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-002", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C2 · True denominator", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Quadratic field, rational trace and norm of $x$.", "statement_tex": "$N\\mathfrak d(x)=\\operatorname{lcm}(\\operatorname{den}\\operatorname{Tr}x,\\operatorname{den}Nx)$. Integral-model multiplication gives integral ratios for nontorsion points with abscissa in the field.", "open_gap_tex": "No higher-degree trace-only formula asserted.", "constants_exact": [], "scope_counterexample": "A mixed-sign pair of valuations requires the trace.", "next_target": "Retain primes dividing $6b$.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-003", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C3–C5 · Forced orders and weight cancellation", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "(121), prime $p>5$, phases $\\pm i/p$, $m=2,3,5$.", "statement_tex": "The designated pole consumes exactly $2p(m^2t(i/p)-t(\\{mi/p\\}))$ in the squared division value, $t(x)=x(1-x)$. Its denominator increment is zero. $|W_m-W_1|/(m^2-1)<H/(48p^2)$.", "open_gap_tex": "No automatic global surplus.", "constants_exact": ["48p^2"], "scope_counterexample": "Slope $1/5$ permits order 22 instead of 20.", "next_target": "Keep the good conjugate separate.", "requires": [], "kills": [], "aliases": [["weight", "W_m"]], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-004", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C9 · Paired weights", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Window primes of (121), primitive $G$ of positive abscissa degree.", "statement_tex": "$|\\mathcal M_G(\\nu)-\\mathcal M_G(\\nu_p)|\\le1/(4p(2p+1))$. For nonvanishing evaluation the degree term of (88) is $d(H+J_j)/(6n)$.", "open_gap_tex": "Uniform supremum (87) remains separate.", "constants_exact": [], "scope_counterexample": "A pure base factor breaks primitivity.", "next_target": "Use an actual residual value.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-005", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C6 · Finite support obstruction", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Fixed (121), prime $p>5$, arbitrary finite rational cutoff.", "statement_tex": "Infinitely many actual nontorsion points with $X_1\\in k$ and prescribed phases satisfy $R_m=m^4 R'_m$ with all prime factors of $R'_m$ above the cutoff simultaneously for $m=2,3,5$.", "open_gap_tex": "The points need not be short.", "constants_exact": [], "scope_counterexample": "The small-prime factor is forced by the chosen formal depth.", "next_target": "Test the short lattice constraint.", "requires": ["CLM-W22-P4-001", "CLM-W22-P4-003"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-006", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "C7 · Full exact reproduction", "three_axis": "[theorem | unchecked | finite_test]", "status": "qualified", "exec": true, "hypotheses_tex": "The six $p=7$ pairs and $X_1$ in the replay section, ZIP prefix 22b242cab93c.", "statement_tex": "$D(X_1)=2401$, true ratio bit lengths $(7911,21119,63348)$, and raw-to-true multipliers $1727^4,1727^8,1727^{24}$ in order $2,3,5$.", "open_gap_tex": "Finite arithmetic only.", "constants_exact": [], "scope_counterexample": "Below the extraction range.", "next_target": "Rebuild by differential addition.", "requires": ["CLM-W22-P4-002"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-007", "rev": 1, "rows": [25], "bin": 4, "wall": "W3", "title": "R4a · Good conjugate contributes", "three_axis": "[counterexample | unchecked | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "$p=7$ replay field with the R4a good-prime congruence.", "statement_tex": "At $q=1125979052027413$ the conjugate adds one to $v_q(R_2)$ while the designated bad prime adds zero.", "open_gap_tex": "A changed point outside the shortness condition.", "constants_exact": [], "scope_counterexample": "The original replay has zero at the opposite prime.", "next_target": "Audit the lifted root and the duplication numerator.", "requires": ["CLM-W22-P4-005", "CLM-W22-P4-006"], "kills": [{"target": "Discard the entire rational pole prime", "instance": "R4a simple root at the good conjugate", "keeps": "Field, prescribed phases and addition law", "drops": "Equality with the original replay point and any shortness bound"}], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-008", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "R4b · Residual at the discriminant threshold", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "(121), prime $p\\ge512$, $X_1\\in k$, prescribed phases and $\\delta_k\\ge H/12$.", "statement_tex": "$\\max_{m=2,3,5}\\log R_m>3H/4096$. The common multiplier argument gives $Z>\\widehat h-H/(48p^2)-1024$.", "open_gap_tex": "No proof of two-sided error eight or import-free removal of the discriminant threshold.", "constants_exact": ["3H/4096", "1024"], "scope_counterexample": "At $p=7$ the reduction count does not exclude torsion by itself.", "next_target": "Review both archimedean scales and the pair resultant.", "requires": ["CLM-CP-W3-014", "CLM-W22-P4-002", "CLM-W22-P4-003"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-009", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "R4b · Conditional removal of the discriminant test", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "(121), prime $p\\ge512$, prescribed phases, $X_1\\in k$, $H\\ge4B_{1/13}$ from CP-TF-001.", "statement_tex": "Under the frozen SharpHigherABC premise, $\\delta_k/H\\ge3/28$ and $\\max_m\\log R_m>3H/4096$ for $m=2,3,5$.", "open_gap_tex": "The intercept is ineffective.", "constants_exact": [], "scope_counterexample": "Polynomial discriminant alone cannot replace the field discriminant.", "next_target": "Keep the import and intercept explicit.", "requires": ["CLM-CP-TF-001", "CLM-W22-P4-008"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-010", "rev": 1, "rows": [25], "bin": 4, "wall": "W3", "title": "C3, C7 · Failed extensions", "three_axis": "[counterexample | unchecked | finite_test]", "status": "refuted", "exec": true, "hypotheses_tex": "The local substitutions and the specified finite control.", "statement_tex": "At slopes $1/3,1/5,2/5$ the orders rise from $(6,20,30)$ to $(7,22,31)$. Raw (2) also differs from $R_2$ by $1727^4$ at the control.", "open_gap_tex": "No failure at admitted slopes or away from $6b$.", "constants_exact": [], "scope_counterexample": "The ties drop the prime phase guard.", "next_target": "Separate small primes and breakpoints.", "requires": ["CLM-W22-P4-006"], "kills": [{"target": "Unrestricted unique-minimum equality", "instance": "Local inputs in the boundary table", "keeps": "Smooth cubic with actual multiplication", "drops": "Non-tied slope condition"}], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P4-011", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "B1 · Truncated division fibres", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Rational action of the stated order, full fibres, $M=\\operatorname{lcm}(1,\\ldots,T)$, $P,R\\in A(K)$.", "statement_tex": "$L_T(\\{0,P+[M]R\\})=L_T(\\{0,P\\})$ by translation through the conjugate endomorphism.", "open_gap_tex": "No base-field different estimate follows.", "constants_exact": [], "scope_counterexample": "Unbounded multiples escape the small-ratio family.", "next_target": "Retain the horizontal family and the marked field.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-001", "rev": 1, "rows": [18], "bin": 2, "wall": "W1", "title": "P1 · Sharp single-prime product", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$k\\ge2$ nonzero integers $b_i$ summing to zero with no proper nonempty zero subsum. Prime $p$, $u=\\min v_p(b_i)$.", "statement_tex": "$\\max|b_i|\\le2^{k-2}p^u\\prod_i(|b_i|p^{-v_p(b_i)})$. Sharp at 2.", "open_gap_tex": "One finite prime.", "constants_exact": [], "scope_counterexample": "The tuple $(1,1,-2)$ attains equality.", "next_target": "Check the shortened tuple after merging.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-002", "rev": 1, "rows": [18], "bin": 2, "wall": "W1", "title": "P2–P3 · Exact circuit entrance", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$K=\\mathbb Q$, $R=r+1$, $r\\ge2$, every $r$ rows independent, $|T|\\le1$, any $n$ and admissible frames.", "statement_tex": "Outside at most $2^r-1$ partial-sum hyperplanes weak entrance forces $h\\le(n+1)\\log(2^{r-1}D_L)$. Strict entry forces a normal under the printed cap.", "open_gap_tex": "The explicit circuit count uses a single minimal dependence.", "constants_exact": [], "scope_counterexample": "$(2,-4,1)$ reaches the height branch with no height-zero normal.", "next_target": "Check denominator scaling at the omitted rows.", "requires": ["CLM-W22-P5-001"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-003", "rev": 1, "rows": [18], "bin": 2, "wall": "W1", "title": "R5a · Arbitrary frames at two places", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Any number field of degree $d$, $r\\ge2$, all $R,n$, Frames, at most two places including all infinite places. $J=\\log(r^2r!)+(r+1)H_0$.", "statement_tex": "Outside selected rows and labelled partial-circuit cuts, $\\mathrm{LHS}\\ge e^{-dr(h+J)}$. Weak entrance gives $h\\le(n+1)rJ$. Strict entry forces $h(y)\\le J$ for a nonzero normal.", "open_gap_tex": "Three total places invalidate constant loss.", "constants_exact": [], "scope_counterexample": "Identical bases require singleton cuts.", "next_target": "Audit sorting, the global product and complex multiplicities.", "requires": [], "kills": [], "aliases": [["mechanism", "H1"]], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-004", "rev": 1, "rows": [18], "bin": 2, "wall": "W1", "title": "P4 · Exact positive-conic normal", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Positive coprime $A,B$, $C=A+B$, $x=(A^2,AB,BC)$.", "statement_tex": "Minimum log normal height is $\\log\\max(A,B)$ and $\\Delta=\\log Q_T$ with $Q_T=A_0C_0(P/\\operatorname{rad}P)^2$, $P=A_0B_0C_0$.", "open_gap_tex": "High-normal exclusion needs this conic.", "constants_exact": [], "scope_counterexample": "The off-conic strict example has a height-zero normal.", "next_target": "Bound the simultaneous entrance region.", "requires": [], "kills": [], "aliases": [["integer", "Q_T"]], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-005", "rev": 1, "rows": [2, 18], "bin": 2, "wall": "W1", "title": "P5 and R5b · Conic exclusion with finite premises", "three_axis": "[implication | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "The coordinate conic and weak entrance. Row 02 indices $0\\le m\\le43$ assumed. $N=n+1$.", "statement_tex": "$h\\le SB(n)(1+\\Sigma)$ if $n\\le43$, $E=0$, or $n\\ge44$ and $Q_T^{45N}\\ge H^{N-44}$. This includes $Q_T^{45}\\ge H$.", "open_gap_tex": "The premises and the complementary region are open.", "constants_exact": ["45N", "N-44"], "scope_counterexample": "$A=1,B=2^{37}$ with support except 3 separates the sufficient tests.", "next_target": "Attack small outside defect at several primes.", "requires": ["CLM-W22-P5-004"], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-006", "rev": 1, "rows": [5], "bin": 2, "wall": "O", "title": "G1–G2 · Local geometry only", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "Integral contact in a regular subdivision retaining the short rays, integer $T\\ge1$. Separately the given saturated decreasing flag with positive relative line.", "statement_tex": "Residual crossings have weight at least $T+1$. The first term contains the distinguished summand and has rank at least two, with all graded slopes nonnegative.", "open_gap_tex": "Common model and signed surface inequalities missing.", "constants_exact": [], "scope_counterexample": "Integer cutoff and relative line matter.", "next_target": "Test the rank-two square on the same model.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-007", "rev": 1, "rows": [18], "bin": 4, "wall": "W1", "title": "F1 · Two-prime tuple failure", "three_axis": "[counterexample | unchecked | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "$x=(-9,7,1)$, coordinate circuit, $T=\\{3,7\\}$.", "statement_tex": "$M=9>4P_{\\rm out}=4$ although weak entrance is equality at $n=0$.", "open_gap_tex": "Strict entry fails.", "constants_exact": [], "scope_counterexample": "The normal $(1,1,2)$ is permitted.", "next_target": "Do not extend the tuple constant unchanged.", "requires": [], "kills": [{"target": "Same product constant for several primes", "instance": "(-9,7,1,1)", "keeps": "Nondegenerate zero sum", "drops": "Single-prime restriction"}], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-008", "rev": 1, "rows": [18], "bin": 4, "wall": "W1", "title": "R5c · No uniform three-place product constant", "three_axis": "[counterexample | unchecked | class]", "status": "refuted", "exec": false, "hypotheses_tex": "$K=\\mathbb Q$, coordinate circuit in rank two, $T=\\{2,3\\}$, $x=(2^a,-3^b)$.", "statement_tex": "$H^2\\mathrm{LHS}_{\\min}=1-\\exp(-|a\\log2-b\\log3|)$ tends to zero along a sequence avoiding every fixed finite normal list.", "open_gap_tex": "No simultaneous entry counterexample.", "constants_exact": [], "scope_counterexample": "A fixed pair of primes suffices.", "next_target": "Any extension must price a loss depending on height.", "requires": [], "kills": [{"target": "Positive constant in the three-place product bound", "instance": "Powers of 2 and 3 with close logs", "keeps": "Fixed forms and fixed finite primes", "drops": "Two-place hypothesis, no simultaneous entrance required"}], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-009", "rev": 1, "rows": [5], "bin": 4, "wall": "O", "title": "Geometry · Unsubdivided charges and bundle replacement", "three_axis": "[counterexample | unchecked | class]", "status": "refuted", "exec": false, "hypotheses_tex": "Node monomials $xy^5,x^5y$ at contact $(1,1)$ and $g=2$. Separately a rank-$r$ pullback on a point blow-up.", "statement_tex": "The unapportioned deficit is $4/9$. Twisting by $-NE_0$ changes $2\\operatorname{ch}_2$ by $-rN^2$.", "open_gap_tex": "These do not refute the proposed common-model strategy.", "constants_exact": [], "scope_counterexample": "The ray $(1,1)$ repairs this one contact.", "next_target": "Track each vertical correction.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

```claim-json
{"id": "CLM-W22-P5-010", "rev": 1, "rows": [5], "bin": 4, "wall": "O", "title": "Geometry · Scope guards for G1 and G2", "three_axis": "[counterexample | unchecked | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "Relax integer $T$ in G1 or the relative line in G2.", "statement_tex": "$T=3/2$ admits residual weight $2<T+1$. For $J=\\Omega^{\\otimes2}\\oplus\\Omega$ the first term can omit $e$.", "open_gap_tex": "The intended relative-line and integer versions survive.", "constants_exact": [], "scope_counterexample": "The flag slopes are $4,2/3$.", "next_target": "Keep the line and integer hypotheses.", "requires": [], "kills": [], "aliases": [], "proof_path": "attacks/wave-22/astra63_w22_triage_p4_p5.md", "proof_commit": "working tree, coordinator pin pending", "proof_span": null, "audit_path": "", "audit_families": [], "supersedes": [], "errata_ref": ""}
```

### Completion record v2

The report field uses the digest of these UTF-8 bytes with the report digest alone replaced by 64 zeros, including final LF. The handback gives the literal file SHA-256. The verifier is the submitted script, identified by digest only.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Row 18 holds for every list and all permitted frames with at most two total places. [implication | unchecked | class] For (121), prime p at least 512, prescribed phases, quadratic-base abscissa and field discriminant slope at least 1/12, max log R exceeds 3H/4096. The conic test expands under the stated finite abc premises. [theorem | unchecked | finite_test] W22-P4 full exact replay matched."
  open_assumptions: "The imported discriminant estimate has an ineffective intercept. The two-sided error eight, general descent, multiple-place entrance, unconditional conic exclusion and common geometric model remain outside this review result."
  hunches: "Use actual short-root coefficients for an import-free denominator bound. At a third place seek a loss depending on height."
  refuted: "Whole-prime deletion, breakpoint saturation, raw small-prime equality, the unchanged two-prime tuple estimate and every constant-loss three-place product estimate. Keep integer fan cutoff and relative line. Unsubdivided deficit addition and twist invariance fail."
  do_not_redo: "If the proof uses only dihedral closure or forced powers, discard the gain. If a third place is charged at constant loss, apply R5c. Never promote a cut without the printed bounds."
  gate_c_delta: "0/6 anchors and 0/41 files. Gate D also unchanged. No kernel run."
  research_leverage: "HIGH — arbitrary frames at two places, a fixed three-place obstruction and a same-point residual bound with an explicit discriminant hypothesis."
  audit_needed: "Carbon on R5a and R5c, then R5b and the circuit. Fable on R4b, then R4a, the exact replay and G1–G2."
  next_attack: "Challenge R5a with overlapping labelled frames and two complex places using the literal local multiplicities."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22_triage_p4_p5.md b895f030bb40c20a9e6eea562ef2f4e58e392398305cc380d1f395492a562990"
    verifier: "W22-P4 27929b9b02736d859c239cc2cefa6ba6296ba0b5495ad9df69da1e61381fe16d"
    inbox: "none"
```
