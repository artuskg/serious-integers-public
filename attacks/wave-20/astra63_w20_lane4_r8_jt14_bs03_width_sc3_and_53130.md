# A cross-ratio obstruction for pole jets and a degree gap for SC3

**Lane 4 · Round 8 · 13 December 2026 · Gate C 0/6 · Research leverage HIGH**

At the odd pole the trace form descends with a fixed integral matrix. A full integral realization with bounded archimedean norm fails. More importantly, allowing arbitrary linear combinations of the two pole directions with coefficients from the previous quadratic field still fails the small-height test. The obstruction comes from the **last** half-mark. The same argument works after interchanging the test parameter with its complement.

At degree eight the SC3 determinant has too much degree to identify with the normalized SI ideal. The uniform gap is at least $\frac58\log c-O(1)$. At level 330 joint projection separates a prefix invisible to every integer direction in that projection. At 53,130 the new lower bound is 130,837 nonzero base entries. The full cap problems remain open.

## 1. LOAD-BEARING PROVED

List B. Paper proofs and exact arithmetic, without Lean certification. I used the five-bin intake at `ee7233d`, *JT-14* *(private archive)*, *BS-03/04* *(private archive)*, *WIDTH* *(private archive)*, [R2](astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md#L11-L80), [Fable](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L148-L187) and [R7](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L15-L83). The additional [Coach 3 B2](../coach_reviews/review_03_gpt_20261212.md#L116-L148) arrived during the investigation. V denotes the [standalone replay](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py). New arguments are marked unchecked pending a separate reader. Exact-computed labels cover only the tests described.

### 1.1 Descent on odd support

**PROVED-FULL [theorem | independent_audit | class].** Here $R\ge3$ is odd, $B=R^{16}$, $N=B-4\epsilon$, $D=B+4\epsilon$, $\epsilon=\pm1$, $c=B^2+16$, $\delta=ND/c$, $q=D/N$. Put
$$
 \rho^2=q^4-1,\quad u_2=(q^4+2\rho)/(2-q^4),\quad
 \omega^2=(1-u_2^4)/q^4,\quad
 u_3=(u_2^2+q^2\omega)/(u_2^2-q^2\omega),\quad t^4=z_3=1-u_3^4.
$$
Write $K_2=\mathbb Q(\rho)$, $K_3=K_2(\omega)$ and $L=K_3(t)$. At an odd $p^k\parallel D$ the preceding algebra is étale after this normalization. Indeed $\rho^2\equiv-1$, $u_2^2\equiv-1$, $\omega^2=-8u_2^2\rho/(2-q^4)^2\equiv2\rho\bmod p^k$. Also
$$
 \xi=z_3/q^2=-8u_2^2\omega/(u_2^2-q^2\omega)^4\equiv8\omega,\qquad
 q/\delta=c/N^2\equiv1/2.
$$
In each preceding DVR $V$, with $s=t^2/q$, define $A=V[s]$, $C=A+At$. The even trace block is $\operatorname{diag}(4,4\xi)$. The odd block on $t,st$ has vanishing diagonal and exchange coefficient $g=4\xi q$. The equalities follow by summing the fourth-root conjugates. In particular $g\equiv16\delta\omega\bmod p^{2k}$. The sign of $D-B$ never enters this last constant.

Put $a=\lfloor k/2\rfloor$, $j=k-2a$. The normalization is $O=A+A(t/p^a)$ by the étale or Eisenstein test over each factor of $A$. The following are lengths per preceding DVR. Each full absolute length is **four times** this table, counting residue degrees and all factors of $K_3$.

| Quantity | Length | At $k=3$ |
|---|---:|---:|
| $C/V[t]$ | $2k$ | 6 |
| $O/C$ | $2a$ | 2 |
| $V[t]^\vee/V[t]$ | $6k$ | 18 |
| $M=C^\vee/C$ | $2k$ | 6 |
| $O^\vee/O$ | $2j$ | 2 |

Indeed the two basis denominators are $q$ and the next two are $p^a$. The initial power discriminant has valuation $3v(z_3)$. In $M\simeq(V/p^k)^2$, $H=O/C=p^{k-a}M$ and $H^\perp=p^aM$ by the inverse exchange pairing. Their quotient is the last row. The ordinary four points are distinct at this prime. It is the **added half-mark** that gives the size-one module of length $k$. Two copies enter the odd block.

**Coach B2 cross-check.** For $x=Rt$, $y=\delta/(4Rt)$ the relative pairing is exactly $\delta$ with zero diagonals. The column factors $R,\delta q/(4Rz_3)$ have valuation zero here. At $p\mid R$ the normalized orders of $x,y$ are $2v_pR,-2v_pR$ by successive halving of $v(1-u_1^4)=16v_pR$. Thus $y$ alone needs $2\log R$ at these places. The orders at infinity of $t,x,y$ are respectively $\asymp R^{-1},\asymp1,\asymp1$ in modulus by the same equations expanded at $q=1$. For the four root-of-unity columns B2's minor has modulus $4|xy|$, and odd contact differences are units after removing each scalar. With $z=32/c$ the product formula then gives B2's width lower bound. These checks verify the claimed support and metric scope.

**PROVED-FULL [theorem | unchecked | class].** One can remove the local Gaussian labels entirely. On a single $\omega$ sign the absolute trace of multiplication in the Gaussian basis is
$$
 B(a+bi)=2\begin{pmatrix}a&-b\\-b&-a\end{pmatrix}.
$$
For $16(\pm1\pm i)$ its determinant is $-2048$ and Smith factors are $32,64$. At a split prime this is a sum of two rational factors, at an inert prime one degree-two factor. The integral calculation takes both. In the full basis $1,\rho,\omega,\rho\omega$, multiplication followed by trace against $g/\delta$ has matrix
$$
                 -128 J_4\pmod {p^k},
$$
where $J_4$ reverses four coordinates. Indeed the trace picks four times the constant coefficient and $\omega^2\equiv2\rho,\rho^2\equiv-1$. The only contributing products of distinct basis types are $1\cdot\rho\omega$ and $\rho\cdot\omega$. This is an absolute trace computation, without taking conjugation invariants.

Use representatives $(t,st)/\delta$ with these four coefficients in each slot. Their linking form has the last matrix divided by $\delta$ in the cross block, modulo integral values. The **same integral map** $(v,w)\mapsto(v,-128J_4w)$ from that presentation to the ordinary exchange presentation with coefficient $1/\delta$ is an isometry of the finite pairings at every odd pole. Its Euclidean coefficient norm is 128. It preserves both filtration steps, inducing the map on $H^\perp/H$. The inverted matrix only uses powers of two. This concerns the direct sum on pole support for both orientations. It neither selects one split component nor identifies just two rational cyclic factors with all eight.

**BARRIER [counterexample | refuted | class].** A stronger requirement would send the free generators to globally integral elements with the prescribed trace Gram locally before reduction and uniformly bounded conjugate norms. Even a nonzero relative trace entry $b$ divisible at all these places lies in $D\mathcal O_{K_3}$, so $\max_\sigma|\sigma b|\ge D$. For column sup norms $U,V$ this gives $4UV\ge D$. The same argument uses 16 for the absolute trace. For B2's exact pairing global integrality already fails since $\delta$ is not integral. Rational clearing factors $m,n$ must satisfy $c\mid mn$. Even asking only for the nonzero residual pairing at simple contacts cannot bound such lifts uniformly. Infinitely many odd primes occur on each polynomial by Schur's theorem, and simple roots at them can be lifted to valuation exactly one while retaining odd $R$. This excludes bounded integral Gram lifts in the stated metric. It does not exclude maps of quotients or lifts with charged fractional ideals.

### 1.2 The dyadic index and the actual four residues

**PROVED-FULL [theorem | unchecked | class].** At two the Gaussian residue decomposition above is invalid. Here $q$ is a unit. The normalized orders of $z_1,z_2,z_3$ are $5,11/2,23/4$ by [R2 (2)](astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md#L23-L34). The four successive quadratic steps through $K_2,K_3,K_3(t^2),L$ are totally ramified, each obtained by taking a square root of an odd-order radicand after scaling. Its relative different is $2e+1$ for current absolute index $e$, by the Eisenstein derivative. Thus the absolute exponents at $K_3,L$ are 11 and 79. In particular the degrees used above are 4 and 16. The relative different is 35. Over $\mathcal O_{K_3}$ the order $C$ here is exactly the power order. Its relative discriminant exponent is $8\cdot4+3\cdot23=101$. The basis corrections $\lfloor23i/4\rfloor$ for $i=1,2,3$ sum to **33**. The absolute trace defect goes from 145 to 79. In $C$ the four coefficient ideals have quotient lengths $19,42,42,42$ by the even and odd trace blocks including the base different.

After adjoining $i$, every vertical quadratic $E(i)/E$ in this staircase stays totally ramified with different exponent two. To see this, start over $\mathbb Q_2$. The next horizontal quadratic has an odd-order radicand, hence differs from $-1$ and retains exponent $2e+1$ on twisting by $-1$. All three quadratic subextensions are ramified, so the biquadratic extension is totally ramified. The conductor-discriminant formula gives $2(2e+1)+2$, and transitivity leaves two above the next horizontal field. Consequently $K_3(i),L(i)$ have absolute exponents $24,160$, and the relative exponent is $64$. Over the normalized base the power order has index exponent $(8\cdot8+3\cdot46-64)/2=69$. Extending the original $C$ by $\mathbb Z_2[i]$ instead gives $(2\cdot145+32-160)/2=81$. Even the product $\mathcal O_L[i]$ still misses **15**. These are absolute index exponents, since all residue degrees are one.

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** [V poles](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L49-L161) computes in the unsplit rank-four algebra modulo $p^{2k}$. Each column below is the odd start $R$ giving exactly that $k$.

| Pole | $p$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $B-4$ | 3 | 7 | 5 | 13 | 67 |
| $B-4$ | 7 | 3 | 87 | 675 | 11 |
| $B+4$ | 5 | 7 | 3 | 47 | 297 |
| $B+4$ | 13 | 7 | 43 | 3675 | 475 |

An inert prime on $B+4$ is impossible since $-4$ would be a square. For BS-03 write $h=v_{K_3}(1-u_3^4)-4\min(0,v_{K_3}(u_3))$. After the base different and denominator terms the odd exponent is $\lceil m(3h/4-1+\gcd(4,h)/4)\rceil$. Its deficit from $m$ times the first exponent is $\lfloor m/2\rfloor$ at $h=3\bmod4$ alone. At a pole $h=2k$, hence zero deficit even for $k=3$.

One actual line gives the full test. Take $R=6493$, $D=B-4$. At $43,353,3,17$ respectively one has $h=4,1,6,3$. Indeed $43\parallel R$, $353\parallel c$, $3^3\parallel D$, $17^3\parallel c$. At a simple or triple $c$ contact the two old steps halve the normalized order twice and force preceding index four. At 43 both old steps are unramified. At two the relative exponent inside the ceiling is $3\cdot23/4-35/4=17/2$, or $3\cdot46/4-64/4=37/2$ over $K_3(i)$. Both give the half-power defect. Including the base different gives respectively $\lceil-5m/2\rceil$ and $\lceil-11m/2\rceil$. Thus the effect of integral descent versus powering survives at two and at the triple $c$ contact on this very line.

### 1.3 Beyond conjugate rows, a cross-ratio bound

**PROVED-FULL [theorem | unchecked | class].** Write
$$
 F=|2N^4-D^4|,\qquad G_*=\left|F^4-128N^4(D^4-N^4)D^8\right|.
$$
For **every** row $\lambda_i=A_i x+B_i y\ne0$ with $A_i,B_i\in K_2$ and coefficient rank two, the absolute projective height satisfies
$$
 h_{\rm pr}(\lambda)\ \ge\ \tfrac14\log G_*-\tfrac12\log2 .
 \tag{1}
$$
Use the maximum at all places for this projective height. At either $z=32/c$ or $z=\delta$, and any real labels in an interval of length $w$, the WIDTH height therefore satisfies
$$
 \boxed{\ \mathcal H(\lambda)\ge\tfrac14\log G_*-\tfrac12\log2-(w+\alpha)\log c.\ }
 \tag{2}
$$
In particular it is positive at the original IR44 lifts, $w\le1/4,\ 0<\alpha\le1$. No real or complex embedding may change the row.

**Proof.** Set $\rho_0=x/y=4R^2t^2/\delta$. Its four values over $K_2$ are $a,-a,b,-b$ with $b^2/a^2=-u_3^{-4}$, since replacing $\omega$ by $-\omega$ inverts $u_3$. They are distinct by the dyadic degrees. Take two columns with nonzero coefficient determinant. Their ratio is a Möbius transform over $K_2$ of $\rho_0$. Consequently the cross-ratio
$$
                     \chi=\frac{4ab}{(a+b)^2}
$$
is a quotient of products of two differences of these four ratios. For example use $(a-(-a))(b-(-b))/((a-(-b))(b-(-a)))$. In homogeneous coordinates the four column pairs each occur once upstairs and downstairs. Local determinant bounds give $h(\chi)\le4 h_{\rm pr}(\lambda)+2\log2$.

For $p^k\parallel G_*$, exactly one place of $K_2$ above $p$ meets $1-2z_2=0$, to order $k$. For clarity, $z_2$ satisfies $Z^2-SZ+S=0$, $S=-64z_1(1-z_1)/(1-2z_1)^4$, and $\mathrm N(1-2z_2)=1+2S=G_*/F^4$ up to sign. The supports of $G_*$ and $2NDcRF$ are disjoint by substitution. Also $3\nmid G_*$ by reducing fourth powers. The root $1/2$ is simple, with derivative $3/2$. The reciprocal equation for $u_3$ gives orders $k,-k$ on the two continuations. Thus $v(a/b)=\pm2k$ at every prolongation of the marked place, in units with $v(p)=1$. There is no cancellation in $a+b$, and $v(\chi)=2k$. This place has weight $1/2$ over the rational prime. The positive finite orders alone give $h(1/\chi)\ge\log G_*$. This proves (1).

A common translation of labels cancels by the product formula, so use $0\le\theta_i\le w$. Both parameters are real between zero and one. At infinity the norm after transformation is at least $e^{-\alpha J}$ times the largest unscaled coordinate. Finite zero places do not decrease the height. Poles cost at most $wH$, where $H=\log c$. At a contact the finite minimum is at most $\min_i v(\lambda_i)+\alpha k_v$, by the ultrametric inequality. For $z=32/c$, $A=\log(c-32)$, and for $z=\delta$, $A=5\log2+\log(c/32)=H$. This proves (2). Finally $G_*>c^8/2$ for $B\ge3^{16}$. For example both $N/\sqrt c,D/\sqrt c$ differ from one by at most $5/B$, their fourth powers by at most $21/B$, and substitution in $G_*/c^8$ bounds its difference from one by $6000/B$.

The conclusion also holds over any enlarged coefficient field over which the four displayed values remain conjugate. If the coefficients have rank one, the row after projective scaling comes from the coefficient field itself. The test therefore **forces descent of a small row** in this family. It does not require bounded coefficients or an estimate of a small-vector constant.

**Extension [theorem | unchecked | class].** Even over $K_3$, take any invertible pair of coefficient rows $(A_i,B_i),(A_j,B_j)$ assembled as $M$, write $\iota$ for the involution over $K_2$, and put $U=M(\iota M)^{-1}$. Then
$$
 \mathcal H(\lambda)\ge \tfrac14\log G_*-\tfrac12h_{\rm pr}(U)-\log2-(w+\alpha)H .
$$
Indeed the four projective values are now $M(\pm a)$ and $(\iota M)(\pm b)$. Applying $U$ to only the last two increases each height by at most the projective height of its four entries plus $\log2$, by the triangle inequality at infinity and the maximum bound elsewhere. The previous cross-ratio proof applies to the four aligned values. Thus a negative-height row at $w\le1/4$ requires $h_{\rm pr}(U)>\frac32 H-\frac52\log2$ for **every** invertible column pair. This comparison charges only the projective change under the involution.

### 1.4 Two different global jet rows and actual retained cells

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** For a triangular pair of first differences in the mark take
$$
       (x,x+\delta y,x),\qquad (y,y,y+\delta x).
$$
They are independent, are not obtained from one another by conjugation and have augmented minor $\delta^3/4$. These are global fractional rows. Their finite prices are part of the test. Take $\theta=(0,1/10,1/5)$, $\alpha=1/4,\beta=1/20$. For $z=32/c$ set $L_0=2\log R+\frac34\log F+\frac14\log G_*$. The **negative** finite sums in WIDTH are
$$
\begin{aligned}
 L_0+(\tfrac{55}{16}+\tfrac12)\log2+(\tfrac{33}{16}-\tfrac1{10})H
                  -\tfrac34\log D-\tfrac12\log N,\\
 L_0+(\tfrac{55}{16}+1)\log2+\tfrac{17}{16}H
                  -\tfrac34\log D-\log N .
\end{aligned}
$$
Here is a check of all supports. Use absolute orders with $v(p)=1$, dividing the displayed odd orders by the indicated multiplicity. At $D$ the pair has orders $(1/2,1/2)$ and at $N$ they are $(1/4,3/4)$. At $c$ they are $(1/16,-17/16)$ and $\delta$ has order $-1$. At two they are $(23/16,-55/16)$, with $\delta$ a unit. At $R$ they are $(2,-2)$. At $F$ the two branches have $v(t)=1/2,1$, using the zero and pole of $u_2$ respectively. At $G_*$ one quarter have $v(t)=-1$, the remainder zero. At both later marks $x,y$ have opposite orders. All other places give zero by the unit equations. Taking minima with the unchanged columns and the differences proves the formulas, including the full $4\log R$ combined charge at primes dividing $R$.

For $z=\delta$ keep $L_0$ and the $H$ terms. Replace the two dyadic coefficients by $55/16,55/16-5/4$ and the subtracted $(\log D,\log N)$ coefficients by $(3/10,1/20),(3/10,11/20)$ respectively. Here only two is in $S_1$. At infinity [V arch](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L388-L456) evaluates all 16 embeddings by complex balls, including the same two rows at every embedding. The following are rounded to 0.001. The two orientations agree at this precision.

| $R$ | $z$ | $\mathcal H_1$ | $\mathcal H_2$ | Mean log gains for the two fixed labels | Upper bound on their average |
|---:|---|---:|---:|---|---:|
| 13 | $32/c$ | 421.632 | 327.589 | 0, 0 | 0 |
| 13 | $\delta$ | 438.917 | 347.039 | 4.131, 0.204 | 15.821 |
| 47 | $32/c$ | 631.377 | 490.038 | 0, 0 | 0 |
| 47 | $\delta$ | 658.943 | 519.770 | 4.131, 0.204 | 24.097 |

For two equally weighted unit directions $v,w$ the frame statistic is $\eta=3(1+|\langle v,w\rangle|^2)/2-1$. We average the BS-15 bound $\alpha J(1+\sqrt{2\eta})/3$ **after** forming this statistic at each embedding. V also checks the BS-11 swapping control over $\mathbb Q(\sqrt2)$. The two rows pass BS-12's necessary bound $-H/5-\frac12\log(3(1+4/75))$ by a wide margin. Neither can be an IR44 small row by (2).

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** A separate test uses the actual [IR44 §4 construction](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/1d7774d6b55f09e513425d81ee9520fd460ae668/research/independent/46-number-fields.md#L123-L195) over $\mathbb Q$. Use $z=\delta$, the same $R=13,47$, $d=7$, $\alpha=.36,\beta=.06$, $M=2$, $e^u=2$, $G=G_0+.1$ with $G_0=K_0+\frac12\log7+\log3$ of IR44. The entire original grid is $0,.06,.12$. All exponents of $ND,c$ are at most three by factorization. Nearest exponents are zero and **one box retains everything**. Thus $I_j=\mathbb Z$, $\mu=-.12H$, $\mathfrak q=(2)$, $\nu=\log2$, $C=\exp(\mu+\nu-G)$. At every label both 1 and 2 satisfy (6), since $2z^{-.12}<Ce^{\alpha J}$. For each value the three scaled entries have diameter $<C/2$. One may choose the interval grid with no cut inside either cluster since the sum of their lengths is $<C/2$ (indeed at most $3(z^{-.12}-1)$). Their residues distinguish the two classes.

| $R$ | $G$ | $G-\log2-.12H$ | $\nu+\alpha J-G-.12H$ |
|---:|---:|---:|---:|
| 13 | 16.319 | 5.777 | 2.825 |
| 47 | 19.492 | 4.014 | 9.523 |

BS-13/16 forces equality across each run and allows that total width. In fact all three-entry classes have constant rows. Hence even two distinct actual classes here produce rank one on the common grid. Inside one class, a second distinct coefficient at a fixed label is impossible by the norm comparison in IR44. These are cells prior to the counting argument. The grid is shorter than $d$ and the large-volume premise of IR44.3 fails since $W'/M\ge H/2$. There is no claim of a seven-entry cell. In the original orientation $z=32/c$, $J=0$ and $\nu$ comes only from the triple prime, so even the pair-equality ceiling is negative at these parameters.

### 1.5 SC3 and the normalized SI ideal

**PROVED-FULL [counterexample | refuted | class].** Now reset $B=r^8$, $c=r^{16}+16$, $z=16/c$, $r\ge3$ odd, $N,D$ the two orders of $B-4,B+4$. The division level in [Brox SC3](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/fe8ccba0b7e10c4f5be416b6db304716e6a09548/research/independent/second-construction/central.md) is fixed at **8**. Denote by $S$ the degree of (11), and by $T$ the degree per power and absolute embedding of the SI fractional ideal with its weights. The conclusion is
$$
                  S-T\ \ge\ \tfrac58\log c-O(1).
 \tag{3}
$$
Thus [Hunch 3](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L375-L386) fails even in degree. [Lemma K](fable52_bedrock_w20_combined_brox_pr21_rain1_dexter_construction.md#L228-L254) concerns the **sum over characters** of local order corrections. It remains true.

For SI the comparison is with $T=D_{L_2}-h(u_2)$, equivalently minus the attained per-power log minimum for $4\mid m$. This is a metrized ideal over the field, without the extra negative half-discriminant of the full restricted Euclidean lattice. The latter convention would decrease $T$. By R2 and Fable's formula (5),
$$
 T=\tfrac{31}8\log2+\sum_{p^k\parallel c}W_8(k)\log p
   +\tfrac12\log\operatorname{sf}(N)-h(u_2),\qquad W_8(k)=1-\gcd(8,k)/8.
$$
The finite height part is $\frac12\log|2N^4-D^4|$. At infinity there is no addition if $N>D$. If $N<D$ the **total** height is
$\frac12\log(D^4+2N^2\sqrt{D^4-N^4})$, by the reciprocal roots. Thus $h(u_2)=\log c+O(1)$, with no contribution of $B$ to the odd different.

By SC3.4, $S\ge \log\operatorname{rad}(c)-(\log c)/8-O(1)$. This weaker version also follows directly from the tame formula below by summing just over $c$, discarding the other nonnegative finite contributions, and retaining the constant metric penalty. Since $\log\operatorname{rad}(c)\ge\sum W_8(k)\log p$ and $\frac12\log N\le\frac14\log c+O(1)$, (3) follows. No squarefree-value conjecture enters. Three numbers by themselves would not test an unspecified big-O constant.

**PROVED-FULL [theorem | unchecked | class].** Here are the local conventions used for the direct calculation. Write $F_0=\mathbb Q[X]/(X^3-4z(z-1))$, $P=(X,2z-1)$ on $Y^2=X^3+1$. Average over **all** factors. Write $B'$ for the 64-point division algebra $[8]Q=P$ over $F_0$, $f=X(P)\psi_8(Q)^3$, $A'=B'[w]/(w^8-f)$. For a prime $\lambda$ in $B'$ set
$$
 s_\lambda=v_\lambda(f)/8,\qquad
 j_\lambda=\left\lfloor s_\lambda+\min_{\Lambda\mid\lambda}
                    d_{\Lambda/\lambda}/e_{\Lambda/\lambda}\right\rfloor .
$$
The integral condition on a coefficient of $w$ in the trace dual over $F_0$ is $v_\lambda(b)\ge-d_{\lambda/F_0}-j_\lambda$, by transitivity and intersection. Thus
$$
 S=D_{F_0}+\tfrac12\Delta(B'/F_0)-\tfrac12\log8+
       \frac1{192}\sum_\lambda(j_\lambda-s_\lambda)\log N\lambda .
 \tag{4}
$$
Indeed the permutation lattice contributes $-\Delta/2$, enlargement by the preceding different contributes $+\Delta$, and the archimedean multiplier is $\sqrt8\,|f|^{1/8}$. The product formula gives the subtracted $s_\lambda$. The norm of the trivial line is divided out as in SC3 (11). This formula specifies the index locally even though the two constructions have different base algebras.

For $p\nmid6$ with boundary multiplicity $h>0$ let $e=3/\gcd(3,h)$ and $k=h/\gcd(3,h)$. Division is unramified. The divisor $[8]^*(O+T_3+(-T_3))-192 O$, $T_3=(0,1)$, gives $v_\lambda(f)\equiv k\bmod8$. The last Kummer extension is tame, so the local coefficient of $\log p$ in (4) is
$$
       1-1/e+(\lceil k/8\rceil-k/8)/e .
$$
This is at least $1-h/8$, as used in (3). At the three test inputs $c$ is squarefree, with weight $23/24$ there and $2/3$ at $r=5,7$ for the $r$-contact. The point of the first SI half-mark is the Legendre CM value $z=1/2$ with $j=1728$. Here the elliptic base has $j=0$ and the map is $z=(Y+1)/2$ with three branch values $0,1,\infty$. At $z=1/2$ the point has $Y=0$ and is off that boundary. No fourth-mark charge may be transferred by identifying the two $j$ values.

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Local audit of (4) on $r=3,5,7$. The [DVR replay](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L164-L345) uses successive monic equations. The $Y$ map under doubling is
$$
        Y\longmapsto (Y^4+18Y^2-27)/(8Y^3).
$$
Given the next point, $X$ is uniquely recovered since doubling multiplies it by $(Y^2-9)/(4Y^2)$, and none of the points maps to $X=0$ or $O$.

* At **2**, $X(P)/4$ is an unramified cube root of $-r^{16}/c^2$. The other choices differ by eighth powers in the unramified extension. Write $Y(4Q)=1+4a,\ Y(2Q)=-1-2b,\ Y(Q)=1+2d$. Substitution gives
$$
 a(a+1)^3-(1+4a)^3/c=0,\qquad
 P_{2a}(b)=P_b(d)=0,\qquad P_u(X)=X(X+2)^3+u(1+2X)^3 .
$$
The first reduction is the irreducible fifth cyclotomic polynomial modulo two. The next polynomials are successively Eisenstein. At their roots the derivative is $2(X-1)^2(X+2)^2/(1+2X)$. Hence $e(B')=16$ and the normalized relative different is $3/2+9/8=21/8$. The sign of $\psi_8$ is fixed by the positive leading coefficient at $-X/Y$. Explicitly,
$$
             f=-X(P)(2Y(Q))^{48}(2Y(2Q))^{12}(2Y(4Q))^3.
$$
Its rational order is 65, so $s_\lambda=130$. Replace $f$ by $f/d^{1040}$ to test the remaining extension. For each of the three square roots, starting at absolute indices $16,32,64$, lift $h$ in the residue field until the valuation of the unit minus $h^2$ is odd. The attained odd orders are **27,27,27** on all three inputs. Each is below twice the current index, so it cannot be raised by a square adjustment. Writing the new generator as $(\sqrt U-h)/\pi^{13}$ gives an Eisenstein quadratic of different exponent $2e-26$. The exponents are $6,38,102$, giving $4\cdot6+2\cdot38+102=202$. Thus $j_\lambda=155$ and the **net** dyadic coefficient is $21/16+25/16-3/2=11/8$ including the metric penalty.

  V works modulo $2^{48}$ in nested power bases. For an Eisenstein generator division by its uniformizer solves for the last coefficient by dividing the constant term by the preceding uniformizer times a unit. It loses at most one current valuation digit. The initial unit calculation uses 16 such divisions at index 16 before taking powers. For each quadratic the residue tests and defining coefficients use at most 27 current divisions on the same input, taking fresh canonical residue lifts at each even step. Even charging $1+27/16+27/32+27/64$ absolute digits leaves over 40, while the final checks need only ten. The computation verifies the substituted square after every extension.

* At **3** the model $X=\pi^2 x-1,Y=\pi^3 y,\ \pi^4=3$ has good reduction. Its equation reduces to $y^2=x^3+x$. Division by eight is étale there. For $r=5,7$ the original cubic unit is $-1\bmod9$, hence a cube by the unit logarithm. The factors have indices $1,2$ and $D_{F_0,3}=1/3$ in units of $\log3$. The starting $Y$ is divisible by three. Each doubling preimage has order $3/4$ by the Newton polygon, and the same holds at subsequent steps. Thus the absolute index is exactly four, the average normalized relative different is $(3/4+2\cdot1/4)/3=5/12$, $v_3(f)=189/4$, $s_\lambda=189/8$, and the last contribution is $3/32$. Total $1/3+5/24+3/32=61/96$. The denominators here are the absolute ramification indices. On the cubic factor of index two the relative exponent one contributes $1/4$, weighted by its degree two.

  At $r=3$, $X(P)/3^5$ satisfies an Eisenstein cubic of different exponent five. The starting $Y$ is a unit. Each unit has one unit preimage and three of order one. After the first positive order all subsequent orders are $3/4$. Consequently the three weighted orders in $\psi_8$ sum to zero on one path and 16 on the other 63. Since $v_3(X(P))=16/3$, all $s_\lambda$ are integers and there is no last contribution. For the relative different, inertia over this cubic acts through the tame cyclic group of order four on the division torsor. The **linear** action is the good-model order-four automorphism, with square inversion, since adjoining the good parameter still has tame index four over the cubic. The affine action has a fixed point since $P$ is in the residue disk of the rational order-three point $(0,1)$ and multiplication by eight is invertible on the kernel of reduction there. More explicitly $P-(0,1)$ reduces to the identity on the good model because $v_3(X(P))=16/3$ and the two points have the same unit $Y$ residue with $v_3(Y(P)-1)=16$. The unique formal division is inertia invariant. Translating to this fixed point gives two points fixed by the generator (kernel of degree two), four fixed by the square and 60 of orbit size four. The relative normalized different is $(2/2+60\cdot3/4)/(3\cdot64)=46/192$, including the cubic base index three. The total is $5/3+23/192=343/192$.

The following numbers are rounded to 0.001 from the exact expressions. The column $h_\infty$ shows the archimedean part of the SI height.

| $r$ | $N$ | $S$ | $T$ | $h_\infty(u_2)$ | $S-T$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 6557 | 19.761 | 4.816 | 0.070 | 14.945 |
| 3 | 6565 | 19.761 | 4.880 | 0 | 14.881 |
| 5 | 390621 | 27.402 | 5.896 | 0.009 | 21.506 |
| 5 | 390629 | 27.402 | 5.905 | 0 | 21.497 |
| 7 | 5764797 | 32.786 | 5.477 | 0.002 | 27.309 |
| 7 | 5764805 | 32.786 | 6.578 | 0 | 26.208 |

On the SI side the dyadic charge is $31/8$ and the 3-charge is $1/2$ just for $N=390621,5764797$, including $3^3$ at the latter. The squarefree kernel removes the factor nine there. No common integral index between rank-64 and rank-eight objects has been assumed.

### 1.6 The saturated 330 projection really is stronger

**EXACT-COMPUTED [counterexample | refuted | instance].** On [R7's saturated height-two basis](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L53-L83), consider a putative cap-seven lift. [V pair330](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L481-L590) embeds the system, LP row, old solution and new basis. It verifies rank 65, kernel membership and 79 unit Smith factors. For the 80 nonzero prices in descending absolute order, use the R7 defects $d_i=7-\operatorname{sgn}(M_i)x_i$, weights $w_i=5992185623806478627|M_i|/560$ and budget $311204631133139195$. The following prefix of length 42 passes all **1,284** scalar tests at lengths 35 through 42 inclusive. With positions counted from **one**, put ones at
$$
                    15,16,17,30,36
$$
and zeros elsewhere in the prefix. Its budget left is $L=26896460507935005$.

For clarity let $C$ be the signed active columns of the saturated basis and $d^0$ the defect of the supplied solution. For a rational dual vector $v$ with $Cv$ integral, shift by a multiple of $w$ to make its least tail ratio $v_i/w_i$ zero. This retains integrality of $Cv$. A lift would give a point in
$$
 (X,Y)+\mathbb Z^2 \ \cap\ P,\qquad
 P=\operatorname{conv}_{i>42}\frac{L}{w_i}(v_i,v'_i),
$$
where $X=\{v\cdot d^0-\sum_{i\le42}v_i d_i\}$, likewise $Y$. Indeed the convex weights are $w_i d_i/L$. The notation means the intersection of the translated lattice with $P$. V takes the second and thirteenth shortened vectors in its deterministic order before pair additions. All proposed vectors pass exact checks against $C$. Reduction only supplies proposals.

Here $X=0$, $.01786<Y<.01787$, $1<\max P_x<2$, $Y<\max P_y<1$. The only candidate points are $(0,Y)$ and $(1,Y)$. The first fails $\min_P(x+y)>Y$ by more than $.0081$. The second fails $\max_P(22x+23y)<22+23Y$ by more than $.00058$. Hence no integral extension exists.

**Even every integer combination of the two axes separately passes.** For $a,b\in\mathbb Z$ the scalar condition is that $aX+bY+\mathbb Z$ meet the projected interval. Width at least one suffices. For width less than one choose two displacement vectors from a fixed vertex maximizing the absolute determinant among such pairs. Their dot products with $(a,b)$ have magnitude less than one. Inverting this two-by-two matrix bounds both coordinates by two in the replay. All 24 nonzero remaining directions pass exact interval intersection. Different scalar tests can use inconsistent integer lifts. The conclusion concerns the integer span of these two axes, with no assertion about every dual vector in their rational plane.

### 1.7 The 53,130 tail, a rational separation and an interior witness

**EXACT-COMPUTED [theorem | independent_audit | instance].** Use [R7's exact selection and sign space](astra63_w20_lane4_r7_r29_noncm_ls_and_laurent_53130.md#L15-L41). There are 9,216 head and 190,137 tail indices, with base response $m=394813440$ before the orbit factor four. **Every cap-two solution, even real, uses at least 130,837 nonzero base entries**, hence at least 121,621 in the tail.

I used a projection of the 3,447 sequences, retaining all 199,353 columns. [V selected and projection](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L612-L740) uses 159 rational elliptic packets with conductors dividing 53,130. The full list of models is embedded. At a native 2 or 3 require eigenvalue $1$ or $-1$ respectively. At a raising prime 2 or 3 the filtered old pair gives a nonzero multiple on coprime bases. Include every shift by a divisor of the remaining raising level prime to six. These are genuine complement rows by elliptic modularity and the oldspace calculation, except the single target. The selected matrix $X$ has 377 competitors and the target last. Its Gram rank is 378. Its row-major signed little-endian 32-bit hash is `6704bc4702e8b79afd513405161db965e191be3ceb459f944ec6f7fedbd12e0d`.

**Comparison with all R7 coordinates.** I inverted R7's 3,448-square augmented head minor modulo 524287. The matrix converting to $X$ passed multiplication on *every* head index. It has 1,299,236 nonzeros in the non-target columns and uses every one of the 3,447 coordinates. The target column is exactly the last unit column. Its centered signed 32-bit little-endian hash is `cbe8a2e37f6c217f7b13c0823be80e6ad1ccd1552938be4cd39505b2089005d5`. This comparison checks conventions. It cannot increase the dimension of the projection. The characteristic-zero reason for the tail equations is the modular form argument above.

**Rational certificate.** Let $z_i$ be the 377 integers `SPARSE` in V. For
$$
       b=10^7 X_{\rm target}-\sum z_i X_i
$$
the top 130,836 absolute entries sum, after doubling, to $3948119981554662<10^7m$. Including one more gives $3948137129236036>10^7m$. The upper bound for $b\cdot u$ proves the stated support exclusion. Using only the target would give 130,733. An actual magnitude-greedy integral test fills the largest entries at two, then spends the remaining 1422 by decreasing magnitude with the indicated sign. It attains $m$ with 130,735 entries and fails **321** of 377 complement equations. This test includes the original tail and tie convention.

**Unrestricted-support LP in this projection.** Set the head to zero. Of 378 rows exactly 37 vanish on the tail. The remaining matrix $F$ has rank **337**, including the target. V proves a rational solution of norm $<1.861$. It uses a numerical proposal only to obtain integers $Y$ at scale $T=2^{18}$ with $\|Y\|_\infty<1.86T$. Form $r=Tm e_{\rm last}-FY$. For the independent Gram indices $J$ solve $(FF^t)_{J,J}v=r_J$ over $\mathbb Q$. Verify $(FF^t)_{:,J}v=r$ on *all* rows and $0\le r_J^tv<T^2/10^8$. Thus
$$
              (Y+F_J^tv)/T
$$
is exactly feasible and the correction has Euclidean norm below $10^{-4}$. Integer Gram products fit exactly since $199353\cdot14080^2<2^{53}$. The integer residual and price products are also separately bounded before evaluation. This rules out **every unrestricted cap-two rational LP separator in this projected row span**, including on the full selection. A full-system separator must use more information.

### 1.8 Replay and scope

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** On AWS I replayed *local.py* *(private archive)* and *width.py* *(private archive)* from the pinned intake. The first returned 45 base cases, 36 wrong-index and 18 first-order rejections, eight pole pairings and eight rejected doubles. The second returned 5,376 dual checks with 2,386 cofactor-sign and 3,504 missing-correction failures, 31,320 nonzero minors, 2,560 lifts with 1,093 unscaled failures, and 40 conjugate pairs.

For V use `python3 -B attacks/checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py --selftest`. Optional `--cache DIR` saves or reuses the Fourier arrays. Optional `--r7 DIR` adds the historical head comparison from `A2.npz` and `data.b64`. My run included both. The 159 arrays were computed for this round by PARI `ellan`, with conductors checked and the assembled matrix hash enforced. The V run used Python 3.12.3, python-flint 0.9.0, NumPy 2.5.5 and fpylll 0.6.4. The latter version matters for reproducing the order of proposals. V exited zero, **80/80** planted failures rejected. The controls include doubled odd traces and unadjusted local lengths, early descent, a tame dyadic substitution, missing the cubic two-cycle or the base ramification divisor, erasing the $R$ cost, switching label winners, both incorrect polygon lifts, a false support cutoff and treating an approximate LP solution as exact. Counts include distinct inputs to the same mutation class. The 77-control checkpoint before integrating the independent polynomial checks had receipt hash `0cfffe34429e26ae9ea7a457c0e9e0e7c4810557a8abc1ef2c05cfebcd7a825a`.

**Independent local discriminant check [theorem | independent_audit | finite_test].** A separate PARI check on AWS confirmed the base normalization in (4). At 3, use $A/B$ from `ellxn(ellinit([0,1]),8)`. The polynomial $c^2A^3+64r^{16}B^3$ has degree 192 and represents $B'$ over $\mathbb Q$. The sign of $Y$ is recovered from $Y(P)$ and the doubling formula. I used `factorpadic` at precision 240 and checked the product of the lifted monic factors against the polynomial divided by $c^2$ modulo $3^{240}$. Summing the 3-orders from `nfdisc([factor,[3]])` gave **366,144,144** for $r=3,5,7$. The degrees are $3,3,6,12,24,48,48,48$ for the first input and six copies of 32 for each other input. These numbers equal $192(D_{F_0,3}+\Delta_3)$ in units of $\log3$. Precision suffices because the absolute order of the derivative at each root is at most $1+2(16/3)+6\cdot16+3+v_3(8)<111$. This follows by differentiating $X([8]Q)$ via the invariant differential, using $B=\psi_8^2$ and $v_3(Y(P))\le3$. Hensel gives distinct, equivariantly matched roots. At 2 iterate $(A,B)\mapsto(-A(A+2B)^3,B(B+2A)^3)$ three times starting at $(x,1)$. Lift $cA+16B$ after making it monic modulo $2^{32}$. All roots have derivative order $45/8$ by the three steps above, sufficient by the same argument. Polynomial and normalized discriminant orders are **360 and 168** in degree 64 for all three inputs, giving $168/64=21/8$. Both checks now run in [V direct_discriminants](../checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py#L1004-L1036), with three further controls rejecting use of 360 instead of 168. They supersede a preliminary unnormalized relative count at 3. The earlier direct large-polynomial computation was stopped once the factorized check succeeded.

## 2. CONDITIONAL / PARTIAL / NUMERIC

List A. The mixed-row argument leaves coefficients that can distinguish the two $u_3$ continuations at large projective cost. To promote it, one needs an integral restriction on those coefficients or a replacement for the four-point invariant. No new global small section is constructed. The IR44 test uses the retained grid and pair conditions without invoking its arithmetic surface inequality. The SC3 comparison eliminates one proposed identification and leaves the independent lower height inequality open.

At 53,130 I did not compute all 3,447 sequences separately through the tail. The rational projected certificate needs another 3,070 independent competitor directions for a full test unless fewer already separate. The sparse exclusion applies to the full system, but neither a full cap-two lift nor an unrestricted full-system separator is certified. At 330 one saturated prefix is excluded. A cover of all prefixes or a witness remains necessary for seven versus eight.

## 3. HUNCHES & UNEXPLORED BRIDGES

The large change of basis required over $K_3$ may be detectable directly in the first elementary divisor at $G_*$. A useful test is to impose a prescribed integral jet lattice, then minimize the projective cost of the involution among all its admissible bases. Without a lattice condition there is no reason for that cost to be small.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for `ACTIVE_ERRATA.md`, left for the coordinator. All scopes refer to this report.

| Candidate | Verdict and witness | Surviving scope |
|---|---|---|
| JT-14 fixed integral lift with bounded archimedean norm | REFUTED for integral trace-Gram lifts, $4UV\ge D$ in §1.1 | The integral matrix on finite subquotients works |
| Use half-mark depth three as terminal BS-03 depth three | REFUTED, the terminal order is six. At $R=6493$ the actual order-three loss occurs at 17 in §1.2 | Keep the wild ceiling separately |
| Repair B2 by arbitrary mixed jets over $K_2$ | REFUTED for coefficient rank two on either original IR44 parameter by (1)–(2) | Rank one descends, later-field coefficients remain open |
| Fable Hunch 3 at division level eight | REFUTED by (3) and the six exact degree comparisons in §1.5 | Lemma K survives as a normalization identity |
| Test two shortened 330 coordinates by all their integer linear combinations separately | REFUTED as a substitute for joint projection at the prefix in §1.6 | No verdict on other prefixes |
| An unrestricted cap-two LP separator in the tested 377-dimensional span | REFUTED by the exact interior witness in §1.7 | Extra independent rows can still matter |

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proposed jet row has rank two over the previous quadratic field and original width at most $1/4$, reject its negative-height claim by (2). If it has rank one, descend the projective row before testing.
* If a proposed SC3 repair retains (11), the SI metric and bounded index at fixed division level eight, reject it by (3). A new height twist needs its own comparison.
* If a 330 prefix projects to a polygon without a compatible translate, stop that branch even if all scalar directions pass. Do not prune its siblings on that evidence.
* If a 53,130 candidate has fewer than 130,837 nonzero bases, reject it. If an LP dual lies entirely in the tested span, the interior witness kills it. Do not repeat the ideal or projected LP test.

In the following record only the report and inbox digest slots are zeroed simultaneously when hashing either Markdown file. The verifier digest is literal.

```yaml
completion_record:
  proved: "[theorem | unchecked | class] The absolute odd pole pairing descends on both orientations. Rank-two mixed jets over the preceding quadratic field pay at least log(G)/4 minus log(2)/2 in projective height. The SC3 degree gap at level eight grows at least as 5 log(c)/8 minus a constant. [theorem | independent_audit | instance] One saturated 330 prefix needs joint projection. Cap two at 53130 requires at least 130837 nonzero bases."
  open_assumptions: "Large involution height, a full 53130 cap-two witness or separator and the remaining saturated 330 prefixes are open. The 377 competitors give only a projection."
  hunches: "The prescribed jet lattice may constrain the projective change under the last quadratic involution through its elementary divisors."
  refuted: "Bounded integral trace-Gram lifts, negative mixed rows over the prior field, the bounded-index SC3 identification, scalar completeness on the tested plane and unrestricted LP separation in the tested 377-dimensional span fail in the scopes of Section 4."
  do_not_redo: "Reject rank-two previous-field jets at original width at most one quarter. Discard the uncorrected SC3 identification. Reject 53130 candidates below 130837 nonzero bases and retire the 377-row LP test."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — excludes a whole class of mixed rows, resolves the determinant comparison and proves a joint exclusion missed by every integer direction of a projected plane."
  audit_needed: "Check the involution alignment, normalization of the absolute trace block, local eighth-root differents and the distinction between the projected and full response systems."
  next_attack: "At the last half-mark, minimize the height of M times the inverse conjugate matrix among invertible pairs admitted by the prescribed integral jet lattice, then compare with the threshold in Section 1.3."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130.md 37735fd28a6b6ad5d37388b196ab38fc689d886db5c54a9a16b148b41a6299be"
    verifier: "attacks/checks/astra63_w20_lane4_r8_jt14_bs03_width_sc3_and_53130_check.py c001f1d4226f507f9c01a00a956681319cc97e6b457d5e56cd5e5e3cc9f46249"
    inbox: "wiki/inbox/20261213-012500_astra63-w20_lane4-r8-jt14-width-sc3_a84c.md b411f4b843308c1371debeb5b5561a4839ceb154d06ba559250c32cab50beb2b"
```
