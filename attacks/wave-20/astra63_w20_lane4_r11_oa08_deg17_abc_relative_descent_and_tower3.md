# Lane 4 · R11 · The 17-point quotient, relative abc descent and the tower-three gap

**Gate C: 0/6. Research leverage HIGH.** The 17-point construction works, with a fixed divisor saving of $136902082560$ and an exact normalized cost of $\ln255$ in the estimate below. It trades $1/16$ for $1/384$. It does not convert the imported cutoff to the SI multiplier. The main archive reduction replaces *all* possible relative bases of a given point by subfields of its own field, even for wild ramification and nonnormal bases.

Scope is the three original abc files. The [checker](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py) pins the tar and comparator interfaces. Here [trusted_external_import] means assumed under the operator's policy at `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`. A comparator declaration with `sorry` is a specification. No kernel replay or internal upstream re-audit is claimed. New paper results await independent review. The earlier [single-target analysis](astra63_w20_lane4_r10_abc_tower3_single_target_and_n_primitives_audit.md) stays separate.

## 1. LOAD-BEARING PROVED

### 1.1 The support before taking a quotient

[theorem | independent_audit | class] For each odd integer $r\ge5$ put $t=r^4$, $C=t-1$, and take

| $j$ | $F_j$ | $B_j$ | $D_j$ |
|---|---|---|---|
| 0 | $2t-1$ | $-16tC$ | $1-4tC$ |
| 1 | $t-2$ | $16t^2C$ | $t^2+4C$ |

With $A_j=-F_j^4$, $G_j=-(A_j+8B_j)$, $T_{j,k}=A_j+kB_j$, use
\[
 P=(t^8-256)C F_0\prod_{j=0}^1D_jG_jT_{j,2}T_{j,-4},
 \qquad J(r)=rP(r^4).
\]
This is the *OA-08 support* *(private archive)* in the [earlier allocation](astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md#L91-L115). Indeed $A-B=-D^2$, $(A-B)^2(A+8B)+27AB^2=(A+2B)^3$ and $(A-B)(A+8B)^2-27A^2B=(A-4B)^3$ by expansion. Each $F$ is odd and coprime to $tC$, while $t=0,1\bmod3$ gives $3\mid B$, $3\nmid A$. This checks primitiveness, including 2 and 3.

For $\Delta(m)=\ln|m|-\ln\operatorname{rad}|m|$, the sum of the allocated losses is at most $\Delta(J)$ by superadditivity. In particular take the plus side as an upper bound on the split minimum, leaving $(t-2)(t+2)$ from $r^8-4$ available. Count $F_1=t-2$ once, inside $t^8-256$. The objective here is the stronger $\Delta(J)<(17/16)\ln r$ outside an effective finite set.

The degrees of $P,tP,J$ are $38,39,153$. Reduction of $tP$ modulo 13 preserves degree and is squarefree. Pulling back by the fourth power branches only at zero and infinity. Thus the reduced projective divisors in $r$ and $t$ have respectively **154 and 40** points. Their counts at the specified integers coincide, since $\operatorname{rad}(tP)=\operatorname{rad}(J)$.

### 1.2 The 17 marks, including the missing branch

[theorem | independent_audit | class] Put
\[
 K=t^2-t+1,\quad U=K^3,\quad V=t^2(t-1)^2,\quad
 M=(t+1)(t-2)(2t-1),\quad z=q(t)=U/V.
\]
The substitutions $1-t$ and $1/t$ preserve $q$, generate the six permutations of $0,1,\infty$, and exhaust the generic fiber by degree. Since $4U-27V=M^2$, the ramification indices above $0,\infty,27/4$ are respectively $3,2,2$ at every point. These contribute $4+3+3=10$, the entire Riemann–Hurwitz budget. In particular **add 0** even though no original mark requires it.

Define the following primitive finite factors in the displayed order. The right column divides the degree-homogenized factor evaluated at $(U,V)$. Write $T_k=T_{0,k}T_{1,k}$.

| Factor of $B(z)$ | Divisor upstairs |
|---|---|
| $4z-125$ | $D_0D_1$ |
| $36z-343$ | $t+2$ |
| $73984z^4-822272z^3+4976160z^2-9640064z+13997521$ | $t^4+16$ |
| $16z^2-288856z-1685159$ | $T_8$ |
| $16z^2-52504z+389017$ | $T_{-4}$ |
| $16z^2-23224z-12167$ | $T_2$ |
| $400z^2+1256z+2197$ | $t^2+4$ |

Let $B$ be the product, $Z=z(4z-27)B$ and include infinity. The seven divisibilities are integer polynomial divisions with zero remainder. Each target factor is irreducible by §1.4, so each of its roots is attained. The other original marks are accounted for by $0,1,\infty$ upstairs and the roots of $M$. This proves the degree **17** assertion for the quotient with its branch values.

Write $S=(t-1)K M B^{\rm hom}(U,V)$, $E=S/P$. Direct polynomial certificates give
\[
 V Z^{\rm hom}(U,V)=(tS)K^2M\,t(t-1),\qquad E\in\mathbb Z[t],\qquad
 \deg S=90,\quad\deg E=52.
\]
Both $Z$ and $tS$ are squarefree modulo 31 with degrees preserved. The reduced pullback counts **92** points in $t$ and **362** in $r$, including infinity. A degree-17 divisor downstairs therefore entails many additional contacts upstairs. For every integer $t$ in question, $\gcd(U,V)=1$. With the integral primitive model and no primes removed the truncated count at $z$ is exactly $\ln\operatorname{rad}|tS|$. The identity handles 2, 3 and coincident reductions without a good-reduction assumption.

### 1.3 Exact credit, metric and cutoff

[theorem | unchecked | class] The largest common integer divisor of
\[
 \frac{|E(r^4)|}{\prod_{p\mid E(r^4),\ p\nmid J(r)}p}
 \quad (r\ge5\text{ odd})
\]
is $g=2^{29}\cdot3\cdot5\cdot17=136902082560$. All coefficients of $E(1+16X)$ vanish modulo $2^{29}$ and the constant has valuation 29. Odd fourth powers are $1\bmod16$ and $J$ is even. Modulo each of $3,5,17$ checking all residues gives both $E(r^4)=0$ and $J(r)=0$. Conversely the gcd of the unadjusted $E(r^4)$ already equals $g$ on the seven odd starts from 5 through 17. This proves maximality for this common integer credit.

The leading coefficients of $S,P$ are $L=34910031052800=255g$ and $-32768$. Every coefficient of the following four polynomials after $t\mapsto t+256$ is positive, including the constant (discard zero leading terms after cancellation):
\[
 S,\qquad LK^{45}-S,\qquad -P,\qquad 32768K^{19}+P.
\]
This exact expansion proves the required norm estimates since $t\ge625$. Thus
\[
 \Delta(J)\le\ln r+\ln S-\ln\operatorname{rad}|tS|-\ln g
 <\ln r+15h(z)-\ln\operatorname{rad}|tS|+\ln255,\quad h(z)=3\ln K.
\]
Here $U>V$ and $23\ln r\le h(z)\le24\ln r$ since $K/t^2\ge255/256$.

[implication | unchecked | class] [trusted_external_import] Apply V Theorem A, lines 253–275 of the pinned Vojta preprint, or *prescribed_correct* *(pinned Tier-1 external import)*, over $\mathbb Q$ with degree cap one. On the smooth projective line take the indicated reduced divisor of degree $d$, ample $\mathcal O(1)$, log canonical $\mathcal O(d-2)$, monomial generators, integral support model, no excluded primes. Then $(d-2-\eta)h\le N^{(1)}+C_0$ off a computable proper cut, for any prescribed integer $C_0$. The monomials give exact multiples of the max height.

| Parameter | $d$ | Upper bound for $\Delta(J)$ outside cut | $\eta$ | $C_0$ sufficient |
|---|---:|---|---:|---:|
| $r$ | 154 | $(1+\eta)\ln r+\ln32768+C_0$ | $1/16$ | $-11$ |
| $t$ | 40 | $(1+4\eta)\ln r+\ln32768+C_0$ | $1/64$ | $-11$ |
| $z$ | 17 | $(1+24\eta)\ln r+\ln255+C_0$ | $1/384$ | $-6$ |

For the first two rows use $K\le t^2$ in the bound for $-P$. This already improves the original $-60$ on the old presentation. For the last row $e^5<255<e^6$, so $-5$ fails the displayed constant comparison. These are sufficient choices for this proof. They do not order the unknown exceptional sets.

If an integer affine cut equation is supplied, strip powers of its variable and let $B_0$ be the absolute constant coefficient. At a rational exceptional point $z$ the numerator $U$ divides $B_0$, hence $r\le(8B_0)^{1/24}$. No bound on $B_0$ in terms of divisor degree alone follows. Even changing a generating pair by the integral determinant-one matrix with rows $(m,m-1),(1,1)$ changes the height at a positive fixed argument by $\ln m+O(1)$.

### 1.4 An obstruction to one more quotient

[theorem | unchecked | class] **No rational quadratic postmap reduces 17** if its two branch values must also be retained. The finite certificate is the [33-line enumeration](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L241-L304).

A separable rational degree-two function gives a quadratic extension with rational deck involution, represented by $\left(\begin{smallmatrix}A&B\\C&-A\end{smallmatrix}\right)$ with $A^2+BC\ne0$. If $p$ two-cycles and $f$ fixed points are contained in our set, the new count is $17+2-(p+f)$. A rational involution preserves the exact field of each point. The five rational marks are $\infty,0,27/4,125/4,343/36$. Quadratic discriminants have distinct squareclasses $2,3,6,-1$. The quartic is the product up to leading coefficient over the conjugates of
\[
 (3212+1425\sqrt2+3855i+1263i\sqrt2)/1156.
\]
The norm expansion is checked exactly and all four conjugates differ. This proves irreducibility and prevents cross-field pairings.

* For rational $(a:b),(c:d)$ including repetitions the condition is $A(ad+bc)+Bbd-Cac=0$. There are 15 lines in projective parameter space.
* For $az^2+bz+c$ a swap gives $-bA+aB-cC=0$. Fixing both gives the two simultaneous equations $aB+cC=2aA+bC=0$. These add 12 lines.
* A quartic fixed point would require four fixed points. A quartic pair forces the entire equivariant pairing by one of three nonidentity elements of the Klein group. For the chosen root $u$ and its partner $v$, expand $A(u+v)+B-Cuv=0$ in their common fixed quadratic field. This gives two rational lines per pairing.

All 33 lines differ. Away from pairwise intersections the score is at most one. The 408 distinct intersections give 5 singular matrices and respectively 54, 221, 128 nonsingular matrices of scores 0, 1, 2. Only complete two-equation conditions earn two points. This proves the claim and attains 17. It says nothing about maps of higher degree or changing the contact rule.

### 1.5 An explicit alternative if no cut equation is available

[implication | unchecked | class] [trusted_external_import] The *rational log radical theorem* *(pinned Tier-1 external import)* also yields a terminating recipe for OA-08 with no prescribed-cut solver. The cost explains why degree reduction alone gives no tower shortcut.

Take a rational Belyi polynomial $f=A/b$ carrying all 17 marks and all critical values into $0,1,\infty$, with $b>0$ integral and $A$ integral. To construct it, start with the finite marks and at each step include all current finite critical values. Compose with the monic polynomial whose roots are all the nonrational points in that finite Galois-stable set. Their images are zero, rational points stay rational and the derivative creates at most one fewer nonrational value than the previous nonrational count. Once rational, normalize the finite extremes to 0 and 1. For an interior value $a/(a+b')$ use $X^a(1-X)^{b'}$ divided by its value there. The extremes merge and every new critical value already occurs. Iterate to leave at most two finite marks. Infinity stays marked.

For $D=\deg f$, Riemann–Hurwitz gives $D+2$ distinct points above the three values, hence $D\ge15$. Write the product of the distinct primitive factors of $A(A-b)$ as $\pm ZW$, $\deg W=D-15$, and let $c$ be the content of $A(A-b)$. At $y=f(z)\ne0,1,\infty$ the rational count satisfies
\[
 N_y\le N_z+(D-15)h(z)+\ln|bc|+\ln\|W\|_1,\qquad h(y)\ge D h(z)-B_f .
\]
The first inequality takes numerator and denominator before cancellation, counting the denominator of $z$ once. For the second, express an integer multiple of each of $X^{2D-1},Y^{2D-1}$ in the ideal generated by $A^{\rm hom},bY^D$ using the nonsingular Sylvester matrix. With common multiplier $q_0$ and maximum of the two sums of coefficient norms $L_0$, archimedean loss is at most $\ln(L_0/|q_0|)$ and the primitive-coordinate gcd divides $q_0$. One can take $B_f=\ln\max(1,L_0)$.

For a rational point $a/c'$ in lowest terms, sorting $|a|,|a-c'|,c'$ for $c'>0$ gives a primitive positive triple with the same radical and log maximum at least its height. Use $\tau=1/(768D)$, $j=\lceil64000/\tau\rceil$, $\mathcal U_j=2^{2^{3\cdot2^{50j}}}$, the imported log-height threshold. For
\[
 \ln r>\max\left\{\frac{\mathcal U_j+B_f}{23D},
 32(\ln255+B_f+\ln|bc|+\ln\|W\|_1)\right\}
\]
we have $N_z>(15-1/768)h(z)-B_f-\ln|bc|-\ln\|W\|_1$. Section 1.3 gives the desired strict bound. Also exclude roots of $A(A-b)$ by the same integer numerator test as for the cut. The recipe has degree cost $24D$ along the original parameter, even though the intermediate input has just 17 marks.

### 1.6 Exact archive interfaces

[theorem | independent_audit | universal] Write $T_0(x)=x$, $T_{h+1}(x)=2^{T_h(x)}$, $N=n+2$, $\alpha=N/(N-1)$, $d_F=[F:\mathbb Q]$, $\lambda_F=1+\ln d_F$, $\delta_F=\ln|\operatorname{disc}F|/d_F$. Set
\[
 E_{r,n}=2^{((r+3)!)^{160}N^2},\quad C_{r,n}=2^{E_{r,n}},\quad
 B_n=2^{8192N},\quad I_n=T_2(65536N),\quad J_n=2^{(4096(n+1))^{864}} .
\]
Here $h=h(x)$ is the absolute logarithmic height and $R_F=R_F(x)$ counts primes where $x$ or $x-1$ has nonzero order, with weight $\ln\mathrm N v/d_F$. The valuation test is multiplicative, so unit value is 1. A proof index in the inner finite-support sum contributes once, even for a pole meeting both tests. Infinity is one of the three projective marks. The discriminant term is outside the sum.

| File and clause | Exact right side for $h$ (for Q use $H=\ln c$, $R=\ln\operatorname{rad}(abc)$) |
|---|---|
| [Rationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47) | $\alpha R+(\ln2)T_2(12n+90)$ |
| [Fields F1](../../statements_only/statements_only/AbcInequalityFields.lean#L45-L59) | $\alpha(R_F+\delta_F)+T_3(((d_F+3)!)^{80(d_F+1)}N^{d_F+1})$ |
| [Fields F2](../../statements_only/statements_only/AbcInequalityFields.lean#L64-L70) | $\alpha(R_F+\delta_F)+C_{d_F,n}$ |
| [Fields F3](../../statements_only/statements_only/AbcInequalityFields.lean#L72-L85) | $\alpha R_F+I_n(\delta_F+\lambda_F^{B_n})$ |
| [Relative R](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L38) | $\alpha(R_F+\delta_F)+C_{r,n}(\delta_k+\lambda_k^{E_{r,n}})$, $r=[F:k]$ |
| [Relative S2](../../statements_only/statements_only/AbcInequalityRelative.lean#L43-L55) | $(1+\alpha)(R_F+\delta_F)+J_n\lambda_F^{2^{60}}$ |
| [Relative S1](../../statements_only/statements_only/AbcInequalityRelative.lean#L56-L68) | $\alpha R_F+B_n\delta_F+I_n\lambda_F^{B_n}$ |

All indices $n\ge0$ occur. Empty degree-zero cases impose nothing. Relative R at $k=\mathbb Q$ gives F2, which implies F1 since $d_F\ge1$. S1 gives F3 and gives R for $r=1$ by coefficient comparison. These implications use the exact constants.

[theorem | unchecked | universal] If $L\subset F$ contains $x$, $h$ is unchanged and $R+\delta$ cannot decrease. For $w\mid v$, write $e,f$ for its local indices, $d_w$ for its different exponent, $u=0,1$ for contact downstairs. The numerator of the increment at $w$, in units of $\ln\mathrm N v$, is
\[
 f(u+d_w-eu)=f\{d_w-(e-1)+(1-u)(e-1)\}\ge0.
\]
Divide by $d_F$ and sum. This includes wild excess. Also $\delta$ alone is monotone. Thus $aR+b\delta$ ascends for $b\ge a\ge0$. For F1–F3 and S1–S2 the smallest ambient field $L=\mathbb Q(x)$ is the hardest one.

[implication | unchecked | universal] [trusted_external_import] In *sharp_higher_abc* *(pinned Tier-1 external import)* take upstream dimension 2, cap $r$, $\epsilon=1/(n+1)$, tuple $(x,1-x,-1)$ over $F/k$. The exceptional polynomial equals 1. The ratio field is $k(x)$, tuple height dominates $h(x)$, and its radical is exactly $R_F$. The charge has $e-1$ in place of $d_w$ and is at most $\delta_F-\delta_k$. Consequently for each fixed $u>0$ there exists $C(r,n,u)$ giving
\[
 h(x)\le\alpha(R_F+\delta_F-\delta_k)+C(r,n,u)d_k^u(1+\delta_k).
\]
The *varying-base Vojta comparison* *(pinned Tier-1 external import)* [trusted_external_import] uses the same cost. The displayed conclusion supplies qualitative sharp slope with no exceptional points. Its constant and degree dependence matter in §4.

### 1.7 Relative descent to intrinsic subfields

[equivalence | unchecked | universal] **For each fixed $n$, all instances of Relative R are equivalent to the tests $F=L=\mathbb Q(x)$, $k\subseteq L$ at the actual indices $[L:k]$.** For a fixed point this leaves finitely many bases. No normality or linear disjointness assumption is needed.

Here is the nontrivial direction. Embed all fields in one algebraic closure. Given arbitrary $k\subset F$ as above let $s=[k(x):k]\le r$. In the normal closure of $L$ let $G$ act on the conjugates $\Omega$ of $x$. Take the set $S$ of roots of the minimal polynomial over $k$, and the distinct translates $gS$ as edges. The field $K_0$ fixed by the setwise edge stabilizer is generated by the coefficients of this polynomial, hence contained in $k$. Restrictions of automorphisms fixing $k$ are transitive on $S$. Thus the edge stabilizer is transitive on its vertices and the action on incident vertex-edge pairs is transitive.

Identify vertices having identical sets of incident edges. These classes are blocks of equal size $c$, dividing $s$. The reduced edges contain $z=s/c$ blocks each, still have transitive flags, and are pairwise distinct. Let $B$ be the field fixed by the setwise stabilizer of the block of $x$. This stabilizer contains the point stabilizer and acts transitively on the block, since any group element sending $x$ into that block stabilizes it. Thus $B\subseteq L$, $[L:B]=c$. Counting flags gives $d_B\le z d_{K_0}$. We need the analogous bound
\[
 \delta_B\le z\delta_{K_0}.
\]

For distinct blocks $v,w$, let $q$ be the orbit size of $w$ under the stabilizer of $v$. Each edge containing $v$ contains the same number $l$ of elements of this orbit by flag transitivity. We have $l\le z-1$ and $l<q$, since otherwise every edge through $v$ contains $w$, forcing identical incidences by equal degrees. Hence the proportion of edges through $v$ also containing $w$ is $l/q\le (z-1)/z$. For any $g$ moving $v$, at least $1/z$ of its incident edges omit $gv$ and must move. Counting moved flags by their two endpoints gives
\[
 \frac{\#\text{moved blocks}}{\#\text{blocks}}
 \ \le\ z\frac{\#\text{moved edges}}{\#\text{edges}}.
\]
At each rational prime restrict both permutation representations to the same decomposition group in the normal closure. The average moved proportion over each lower ramification group $G_i$ equals the codimension of invariant vectors divided by dimension, by Burnside's lemma. Multiply by $|G_i|/|G_0|$ and sum over $i\ge0$. The conductor-discriminant formula for permutation representations gives the normalized discriminant exponents of $B$ and $K_0$ respectively. Multiplication by $\ln p$ and summation proves the claim, including wild inertia.

Apply the intrinsic test to $L/B$. The term $R_L+\delta_L$ ascends by §1.6. If $c=r$, then $z=1$, the block system equals the edge system, and $B=K_0\subseteq k$. Otherwise $c<r$, and
\[
 \delta_B\le z\delta_k,\qquad \lambda_B\le(1+\ln z)\lambda_k,\qquad
 C_{c,n} z^{E_{c,n}}\le C_{r,n}.
\]
Indeed $E_{r,n}/E_{c,n}\ge1+\log_2 z$ already from the last factorial step, since $z\le r$. Also $1+\ln z\le z\le z^{E_{c,n}}$. This absorbs both costs simultaneously. Necessity follows by specializing the given fields. This proves the equivalence.

[theorem | unchecked | instance] The distinction from intersection is real. For $x^4-2x-2$, take one root $x$ and let $k$ be generated by its sum with a second root. The six distinct pair sums satisfy $X^6+8X^2-4$. The group is $S_4$ and the point and pair stabilizers generate $S_4$ while their intersection has index two in the pair stabilizer. Thus $[k(x):k]=2$ but $[L:L\cap k]=4$. The two discriminants are $-2480$ and $1537600$. Their dyadic exponents per degree are $4/4=6/6$. The [PARI test](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L367-L378) also checks the pair-sum resultant and a second example.

### 1.8 The quotient as an actual archive transfer

[theorem | unchecked | class] For arbitrary $x\ne0,1$ put $w=x$ or $w=4q(x)/27$, let $a=1$ or $6$ respectively, and put $y=w^m$, $e=am$, $m\ge1$. Whenever $y\ne0,1$,
\[
 e h(x)-10m\le h(y)\le e h(x)+5m,\qquad
 R_F(y)\le R_F(x)+(e-1)h(x)+7m.
\]
For the second map the homogeneous pair is $[4(X^2-XY+Y^2)^3:27X^2Y^2(X-Y)^2]$. At a finite prime use primitive coordinates. The two unscaled forms never vanish together, so the common loss is bounded by the order of 108. At an infinite place normalize $\max(|X|,|Y|)=1$. The larger absolute value of the pair lies between $1/128$ and 108. Indeed for $|x|>2$ use $|1-1/x+1/x^2|\ge1/4$. Otherwise $|Y|\ge1/2$ and either $|x(x-1)|\ge1/2$ or $|x^2-x+1|\ge1/2$. The height estimates follow from $\ln(128\cdot108)<10$, and the exact power height.

Outside 2 and 3 the new contacts beyond $0,1,\infty$ lie on $K M=0$ by $4U-27V=M^2$. For a homogeneous integral form of degree $l$ with nonzero evaluation, the sum of finite zero orders in local primitive coordinates, with normalized log weights, is at most $l h(x)+\ln\|f\|_1$ by the product formula. Charge $\ln6$ for 2 and 3 and use $\|K\|_1=3,\ \|M\|_1\le18$. Powering adds only zeros of the homogeneous geometric sum of degree $m-1$, costing at most $(m-1)h(w)+\ln m$. This gives $7m$ since $\ln324+5(m-1)+\ln m\le7m$. If $w=0$ or $y=1$ the height inequality alone gives $h(x)\le10m/e$, negligible for every printed constant.

Take $N'=eN$, $n'=N'-2$ and $\alpha'=N'/(N'-1)$. If $h(y)\le\alpha'(R_F(y)+\delta_F)+C'$ for $C'\ge0$, then
\[
 \left((1-1/N')e-(e-1)\right)h(x)
 \le R_F(x)+\delta_F+C'+17m.
\]
The coefficient is exactly $1-1/N$. In particular $h(x)\le\alpha(R_F(x)+\delta_F)+2(C'+18m)$. This is a degree trade, with the full contact cost included.

[implication | unchecked | class] [trusted_external_import] **F1 holds at every printed $n$ and every ambient field if either $x$ or $4q(x)/27$ has a positive power in $\mathbb Q$.** This includes nonrational radicals and points with rational anharmonic invariant. Let $b=[\mathbb Q(x):\mathbb Q]$. For $w\ne0$, if $w^j$ is rational then $w^b/\mathrm N_{L/\mathbb Q}(w)$ is a root of unity in $L$. Its order $f$ satisfies $\varphi(f)\le b$, $f\le2\varphi(f)^2$ by the prime factor formula. Thus $m=bf\le2b^3$ suffices.

For rational $y$ use *log_radical_bound* *(pinned Tier-1 external import)* with $\tau=1/N'$ if $N'\ge3$, and $64000/128001<1/2$ otherwise. Sort the triple as in §1.5. Above the threshold the pure slope suffices, and below it the log height is smaller than the threshold. Ascend from $\mathbb Q$ using §1.6. We may therefore take
\[
 C'=\mathcal U_j<T_3(50j+2),\qquad j=\max(128001,64000eN).
\]
Now $e\le12b^3$ and $50j+4<((b+3)!)^{80(b+1)}N^{b+1}$ for $b\ge1,N\ge2$ (already $(b+3)^{80(b+1)}>50\cdot64000\cdot12 b^3+4$). This absorbs $2(C'+18m)$ even at the intrinsic degree, proving F1 in the stated class.

[implication | unchecked | class] A minimum-degree failure over **all** $n$ of F1 or F2 cannot have $[\mathbb Q(y):\mathbb Q]<b$ for one of these maps with $m\le2b^4$. For R use minimum relative degree $r$, same base $k$ and $[k(y):k]<r$, $m\le2r^4$. In each case use the lower-degree test at $n'$, then §1.6 and the transfer above. For degree $d\ge2$ dropping to $d'<d$,
\[
 (12d^4)^2<(d+3)^{160},\qquad
 ((d'+3)!)^{160}(eN)^2 < ((d+3)!)^{160}N^2 .
\]
The margin in the integer exponent more than absorbs $2(C'+18m)$ and, for R, $\lambda_k\ge1$ and the smaller exponent on it. For F1, $e^{d'+1}<(d+3)^{80(d'+1)}$ pays the same cost in its tower argument. This argument requires strict degree drop and a change of index. It does not infer F2 for rational points from F1. In particular, in a minimum absolute degree failure, distinct embeddings of the point field cannot take the same choice of nonzero $w$ to values with root-of-unity ratio. The ratio belongs to the compositum of the two conjugate fields of degree at most $b^2$ over $\mathbb Q$, so its order is at most $2b^4$. Powering by that order would identify the two embeddings on $y$ and force a strict degree drop. This last extension uses the displayed factorial inequality directly, beyond the cubic sample bounds of the checker.

### 1.9 A finite test at fixed intrinsic degree, including all relative presentations

[implication | unchecked | class] [trusted_external_import] Fix $b\ge1,n\ge0$. Use the *Vojta prescribed solver* *(pinned Tier-1 external import)* for the three marked points on the line, $\eta=1/N$, prescribed constant 0 and degree cap $b$. Outside the finite cut it gives $h(x)\le\alpha(R_L+\delta_L)$. This suffices simultaneously for all six field clauses across every ambient presentation, and for positive rational triples via $x=a/c$ whose height is $\ln c$ and radical is exact.

Factor an affine cut equation over $\mathbb Q$, discard 0 and 1, keep the desired degrees and use one conjugate per factor. Check the intrinsic field and its finitely many subfields (for example via subgroups in the normal closure). Sections 1.6–1.7 prove sufficiency. For the rational row use positive triples and integer powers. For the field rows $h$ is a rational multiple of the log of a positive algebraic number by Mahler measure, and radicals and discriminants are sums of rational multiples of logs of integers. Each difference of right and left sides is a polynomial over $\mathbb Q$ in real logs of positive algebraic numbers, with **strictly positive constant term** from the intercept even when $(1+\ln d)^E$ is expanded.

[trusted_external_import] By *Schanuel* *(pinned Tier-1 external import)*, a maximal rationally independent subfamily of these logs is algebraically independent since its exponentials are algebraic. Linear substitution preserves the nonzero constant term. Therefore interval refinement decides the sign, without a prior separation bound or even computing the basis. This is a finite decision procedure per $(b,n)$ under the imports. It is neither an execution of the cut solver nor a proof that all answers are positive.

### 1.10 An unconditional common range for the six field inequalities

[theorem | unchecked | class] For $L=\mathbb Q(x)$, $b=d_L$ put $W=b(2+R_L+\delta_L)$. **All six field and relative inequalities hold with their printed constants, at every presentation of this $x$, if**
\[
 W\le2^{10348}(n+1)^{863}.
\]
This range uses classical published unit bounds, independently of the comparator imports. The source is [Győry, Theorems A, C and 2 and Lemma 1](https://arxiv.org/abs/1901.11289), TeX SHA-256 `ad968dc8c94a8cfa68af0531171fd1e2fcd1c0b7225a5340dd3514edc7601fa0`. Theorem C quotes Le Fourn, Theorem 1.4.

Use the equation $x+(1-x)=1$ in $L$ and $S$ consisting of the infinite places and the primes counted by $R_L$. Write $s=|S|\le b+bR_L/\ln2\le2W$ and $P'_S$ for the third largest prime-ideal norm, or 1 for fewer than three finite primes. Coefficient height in the unit bound is 1. With $\ln^* u=\max(1,\ln u)$ the bound is
\[
 h(x)<(16bs)^{2(s+3)}P'_S(1+\ln^*\operatorname{Reg}_S/\ln^*P'_S)\operatorname{Reg}_S .
\]
For no finite primes use Theorem A with $P_S=1$.

For completeness, $h_{\rm cl}\operatorname{Reg}_L\le2^{b+2}b^2|\operatorname{disc}L|$. Indeed the completed Dedekind function multiplied by $s(s-1)$ is entire of order one and even about $1/2$. Pairing its Hadamard factors around $1/2$ cancels the linear exponential by evenness. A central zero contributes an even power. Each paired modulus increases from 1 to 2 since both zeros lie in the closed critical strip. Comparing these two values gives
$\operatorname{Res}_{s=1}\zeta_L(s)\le2\sqrt{|\operatorname{disc}L|}\,\zeta(2)^b$
as the ratios of the real and complex gamma factors are at most one. Use the analytic class number formula, $\zeta(2)<2$ and $|\mu(L)|\le2b^2$ as in §1.8. This gives the claimed coarse constant.

Lemma 1 now bounds the regulator by
\[
 T=2^{b+2}b^2|\operatorname{disc}L|
    \prod_{\mathfrak p\in S_{\rm fin}}\max(1,\ln\mathrm N\mathfrak p),\qquad \ln T\le4W
\]
using $\ln^+\ln t\le\ln t$ for $t\ge2$. Also $\ln P'_S\le bR_L/3$. For $h(x)>0$,
\[
 \ln h(x) < 2(2W+3)\ln(32W^2)+W/3+\ln(1+4W)+4W
 <32W\ln(16W)
\]
for $W\ge2$. Height zero is immediate. Put $v=n+1$. At the stated upper limit, use $\ln v\le v$ and $32(10352\ln2+863)<2^{20}\ln2$ to obtain
$\ln h(x)<(\ln2)2^{10368}v^{864}=\ln J_n$.
Finally $J_n\le I_n\le C_{1,n}$ by $864(12+n)<65536N<24^{160}N^2$. Every intercept in the six clauses is at least $J_n$, including for arbitrary $k$. No use of an unbounded-degree import was needed.

### 1.11 Rational row, an unconditional small-radical region

[theorem | unchecked | class] For the primitive positive triples of the archive put $H=\ln c$, $R=\ln\operatorname{rad}(abc)$, $x_0=12n+90$. The exact SI inequality holds whenever
\[
 R\ \le\ 3(1-2^{-15})\,2^{x_0}\ln2.
\]

Use Győry Theorem 2, equation (2.6), with $\Gamma$ generated by the $m\ge1$ primes of $abc$, $x=a/c$, $1-x=b/c$. These are generators modulo torsion, the minimal set of places has $s=m+1$, degree 1, coefficient height 1, and $\theta=\prod_{p\mid abc}\ln p$. With $P_3$ the third largest such prime or 1 and $c_6=2(m+1)\ln^*m(16e)^{3m+5}$, dropping the denominator $\ln^*P_3$ gives
\[
 H < 16c_6 sP_3\theta \max(\ln(c_6 sP_3),\ln^*\theta).
\]
Here $H$ is already a logarithmic height. To see the size explicitly write $y=\ln p$, so $\sum y=R$, $m\le2R$. In the log of this bound:

* $3\ln(16e)<11.4$. Charge each prime $11.4+\ln y$. Apart from these charges, $\ln(16c_6s\theta)$ costs at most $26+3\ln(2+R)$ by $m\le2R$.
* The largest three pay $\ln P_3$ out of one third of their total $y$, and cost at most $3(11.4+\ln(1+R))$ extra. For each remaining $y\ge46$, $11.4+\ln y<y/3$ by the endpoint and derivative. The smaller primes together cost less than $16e^{46}<2^{71}$, bounding their number by all integers up to $e^{46}$.
* The log of the last maximum is at most $\ln(100(1+R))$ by $m\le2R$ and $\ln\theta\le R$.

Hence $\ln H<R/3+2^{72}+7\ln(2+R)$. At the displayed limit use $\ln(2+R)<x_0+2$ and $2^{72}+7(x_0+2)+1<2^{x_0-15}\ln2$ (true at 90 and preserved under increment). This yields $\ln H<2^{x_0}\ln2-1<\ln((\ln2)T_2(x_0))$. Thus the multiplier alone covers the region.

### 1.12 What remains even using every imported rational tolerance

[implication | unchecked | class] [trusted_external_import] Apply *log_radical_bound* *(pinned Tier-1 external import)* at **all** admissible tolerances. For a possible failure let $\beta=1-R/H>1/N$. The exact scalar restriction imposed by this family is
\[
 H<\mathcal U_{j(\beta)},\qquad
 j(\beta)=\max(128001,\lceil64000/\beta\rceil).
\]
Indeed exactly the $\tau\le\beta$ in $(0,1/2)$ can exclude that pair, and the smallest attainable threshold is as displayed, including the open endpoint. For $n\ge1$ put $M_0=64000N$. In the last bin $j=M_0$ one has $\beta<64000/(M_0-1)$. The supremum of $H-\alpha R$ in that bin is
\[
 \frac{\mathcal U_{M_0}}{(M_0-1)(N-1)}
\]
since $(N\beta-1)/(N-1)$ is the coefficient of $H$. Both endpoints can be approached by real scalar pairs from within. Earlier bins give at most $\mathcal U_{M_0-1}$, strictly smaller since the consecutive ratio exceeds $M_0^2$ by the formula for $\mathcal U$. For $n=0$ the supremum is $\mathcal U_{128001}$ as $\beta\to1$. These suprema are **larger** than $(\ln2)T_2(12n+90)$ for every $n$. For instance $50M_0>12n+90$ and division by $M_0^2$ still leaves more than one full extra exponential at that argument. This is a sharp scalar obstruction, not a family of integer counterexamples.

There are two exact reductions of the remaining arithmetic search.

1. For each $n$ only
\[
 3(1-2^{-15})2^{12n+90}\ln2<R,\qquad
 \alpha R+(\ln2)T_2(12n+90)<H<\mathcal U_{\max(128001,64000N)}
\]
can fail. For a fixed triple only the first index $n$ with
$R\le(n+1)(n+2)(\ln2)(T_2(12n+102)-T_2(12n+90))$
need be tested. Subtract consecutive right sides. The crossing thresholds increase strictly and diverge, so this index minimizes the right side, including ties.
2. [trusted_external_import] By *optimal_multiplier and primrec_optimum* *(pinned Tier-1 external import)* with $p=1,q=n+1$, the index test is equivalently the integer comparison $v_1\le v_2 T_3(12n+90)^{n+1}$ for the supplied rational power of the optimum. Existence of the primitive recursive function gives no uniform sign for that comparison.

The $S_3$ map in §1.8 changes $N$ to $6N$ before powering. Even the exact support credit on the much narrower OA-08 family cannot lower this scalar threshold. For Fields and Relative it helps when it lowers the field degree, which changes a factorial. The division of labor between the two effects is essential.

### 1.13 Exact replay and mutation outcomes

[theorem | unchecked | finite_test] The [standalone verifier](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py) passed on the designated AWS worker. The source-bound run used `--selftest --si-root SI --imports SI/trusted_imports --math-root PUBLIC --gp --checkpoint receipts` with the two named roots supplied, then the same arguments with `--resume`. The imports argument can instead name the identical staged manifest tree. The two stdout files compared byte for byte, both SHA-256 `9e7eb459a3b6f3886fa137e63763a4e13adf724bf456461f1c4eb7b96e341084`. Receipts bind options, source digests and checker bytes. The offline core needs only Python 3.10+.

| Suite | Assertions | Planted failures rejected | Coverage |
|---|---:|---:|---|
| [Custody](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L1-L89) | 21 | 0 | original 41-file archive, three members, manifest, five comparator declarations, 383 documentation, public V blob |
| [Quotient](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L92-L240) | 831 | 12 | exact polynomials, reductions, credits, 150 starts, wrong branch, repeated factor, dyadic overcredit and reused tolerances rejected |
| [Involutions](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L241-L304) | 29 | 6 | norm, projective lines, score histogram, singular matrices and false 16 rejected |
| [Actions](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L305-L366) | 128300 | 6 | 41074 permutation tests, including twin classes, wild and residue-degree controls |
| [Field examples](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L367-L378) | 2 | 0 | PARI field discriminants, Galois orders and resultants |
| [Heights](../checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py#L379-L469) | 62167 | 16 | rational log enclosures, comparisons for 1501 indices and 1024 degrees, affine sorting and small points, exponent and normalization mutations |
| **Total** | **191350** | **40/40** | All clean baselines accepted, every perturbed predicate failed. |

The counts include control assertions. The finite group samples and scalar tests check implementations and edge cases. General descent, heights and interval termination use the paper proofs above. Neither a cut polynomial nor a tower-sized optimum was evaluated.


### 1.14 Verdict register

Verdicts concern the listed claim with the indicated scope. A verified implication retains its hypotheses. Independent review remains appropriate for the new proofs.

| Claim | Verdict | Deciding evidence |
|---|---|---|
| OA-08 admits the $154\to40\to17$ sequence | VERIFIED | §§1.1–1.2, reduced divisors including the new branch |
| Exact common credit $g$ and $C_0=-6$ sufficient at 17 | VERIFIED | §1.3, with prescribed V [trusted_external_import] for the cut |
| One more rational quadratic quotient retaining branch values lowers 17 | REFUTED | §1.4, maximum score two |
| Smaller divisor necessarily gives a smaller numeric cut | QUALIFIED | §§1.3–1.5, cut and presentation costs uncontrolled |
| Weighted radical plus discriminant ascends, including wild primes | VERIFIED | §1.6, exact increment |
| Arbitrary relative bases reduce to intrinsic subfields | VERIFIED | §1.7, equal-incidence blocks and conductor comparison |
| One can always take the intersection with the intrinsic field | REFUTED | §1.7, pair-sum example |
| Rational-power and rational-invariant class meets exact F1 | VERIFIED | §1.8 [trusted_external_import] |
| Each intrinsic degree and index admits a finite joint decision test | VERIFIED | §1.9 [trusted_external_import], including the log comparison input |
| Six-clause common range and rational small-radical region | VERIFIED | §§1.10–1.11, classical unit theorems |
| Scalar optimization of the imported log-radical thresholds gives SI | REFUTED | §1.12, real scalar pairs only |
| All three unmodified statements follow with printed constants | QUALIFIED | Missing uniform arithmetic inequalities in §2 |

**7 VERIFIED, 2 QUALIFIED, 3 REFUTED.** The source replay is counted separately.

## 2. CONDITIONAL / PARTIAL / NUMERIC

* **Rationals.** The exact interval and adjacent-index test of §1.12 are the outstanding universal comparison. Promotion requires ruling out primitive triples in that interval at their minimizing index, or proving the uniform integer bound on the optimum. The supplied degree-17 result controls one polynomial family with an unknown cut, with no reduction from arbitrary triples.
* **Fields.** F1 still needs the non-descending cases of §1.8 beyond §1.10. F2 at degree one already asks for an additive $T_2(24^{160}N^2)$, with only two exponential layers. F3 still needs a uniform polylogarithmic degree dependence with the printed coefficients. The *sharp higher abc bound* *(pinned Tier-1 external import)* [trusted_external_import] has a free constant at every fixed positive $u$. No uniform modulus as $u\downarrow0$ was supplied by that interface.
* **Relative.** By §1.7 it suffices to prove the intrinsic tests. If S1 is proved, a remaining failure of R on $L/k$ must satisfy $r\ge2$ and
\[
 (B_n-\alpha)\delta_L >
 C_{r,n}(\delta_k+\lambda_k^{E_{r,n}})-I_n\lambda_L^{B_n}.
\]
This follows by subtracting the two right sides. Neither S1 nor S2 has been established for every degree. A bound for the signs on all cuts in §1.9, uniform in $(b,n)$, would answer these tests. Existence of the cuts alone does not do so.

## 3. HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | class] For relative degree two, test whether conjugates with large torsion ratio can be handled by the norm of $1-x$ rather than powering $x$. For $k=\mathbb Q(\zeta+\zeta^{-1})$, $x=a\zeta$ with rational $a>1$ and $\zeta$ of odd prime order, the ratio has unbounded order while the relative degree stays two. The norm $1-a(\zeta+\zeta^{-1})+a^2$ retains both contacts. The missing step is a sufficiently sharp lower bound for its truncated count with the printed base cost.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for [ACTIVE_ERRATA](ACTIVE_ERRATA.md) only. All refer to the named mechanisms, with the indicated scope.

| Proposed ID | Tag | Failed inference and exact reason |
|---|---|---|
| `L4-R11-OA08-ETA` | [counterexample | refuted | class] | Reuse $1/16$ or $1/64$ after quotient. The coefficient becomes $1+24\eta$, greater than $17/16$ in both cases. Omitting the 0 branch loses the full ramification accounting. |
| `L4-R11-OA08-QUAD` | [counterexample | refuted | class] | A rational degree-two postmap saving another mark while keeping both branch values would require score at least 3. All 408 intersections score at most 2 or are singular. |
| `L4-R11-REL-INTER` | [counterexample | refuted | instance] | $L\cap k$ need not preserve the relative degree. The $S_4$ pair field of §1.7 gives 4 in place of 2. Keeping indistinguishable vertices separate also fails for a nontrivial permutation internal to one block. |
| `L4-R11-U-COST` | [counterexample | refuted | class] | For every $u>0$, $\exp\sqrt{\ln d}\le e^{1/(4u)}d^u$ by completing the square, yet it exceeds each fixed power of $1+\ln d$ eventually. The free constants cannot simply be optimized to polylogs. |
| `L4-R11-ABC-SCALAR` | [counterexample | refuted | class] | Even the supremum using all scalar thresholds exceeds SI, by §1.12. These are scalar witnesses only. No integer violation is known here. |

## 5. DO-NOT-REDO & KILL CRITERIA

* If a quotient changes the source height by degree $e$, reject an unchanged tolerance unless an independent contact saving offsets the factor $e$. Do not restart the 33-line search with the same branch rule.
* If two equal-incidence vertices can be exchanged invisibly on all edges, collapse their block before testing conductors. Reject a descent that substitutes field intersection without controlling the index.
* If an all-fields estimate leaves an unspecified constant for each $u>0$, require a quantitative modulus before attempting to pay a fixed power of $\lambda_k$.
* For any proposed rational improvement using only the same scalar exclusions, test the last bin first. If it survives, the proposal needs an arithmetic restriction. For a candidate integer triple test only the minimizing index and its §1.12 interval.

**Next attack.** At that index, separate the three largest prime powers of $abc$ in the Győry bound before charging the remaining support. Seek an arithmetic exclusion that depends on their valuations as well as $R$ and $H$. Reject a proposed uniform estimate if it still permits the last-bin scalar pairs with those local data.

The two Markdown seals use the same record, with both Markdown digest positions changed to 64 zeroes before hashing each file. The checker digest is literal.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] OA-08 has 17 quotient marks. [equivalence | unchecked | universal] RelativeForm reduces to intrinsic subfields. [theorem | unchecked | class] The exact credit is 136902082560, quadratic postmaps cannot lower 17 and classical unit bounds give the ranges in Sections 1.10-11. [implication | unchecked | class] [trusted_external_import] F1 holds for rational powers of the point or its invariant. Fixed intrinsic degree and index admit a finite joint decision."
  open_assumptions: "The three universal printed abc statements remain open. Prescribed cuts, rational scalar bounds, sharp higher abc and Schanuel are trusted imports. No numerical cut, uniform optimizer bound or Lean replay."
  hunches: "Use the norm of 1-x for quadratic conjugates with unbounded torsion ratio over varying real cyclotomic bases."
  refuted: "Unchanged quotient tolerances, a further quadratic saving with branch values retained, intersection-only descent, automatic polylogs from free positive exponents and scalar threshold optimization alone fail in the stated scopes."
  do_not_redo: "If the degree changes, reprice tolerance. Collapse identical incidences before conductors. If the last scalar bin survives, demand new arithmetic input."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — reduces every relative presentation to finitely many intrinsic bases and determines what the 17-point quotient buys."
  audit_needed: "Review the quotient credit, involution scores, wild conductor descent, degree transfer, unit constants and last-bin optimization."
  next_attack: "At the minimizing rational index separate the three largest prime powers and test a valuation-sensitive exclusion against the surviving last bin."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md f032d26bdc05093d8179d2a82fb812ebe8bf8bf10145fd4bb3197ca6e92b812a"
    verifier: "attacks/checks/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_check.py dbb55de5dd76f39d658396f4c795c13f62603036694b1ac5ca59f3c91696335f"
    inbox: "wiki/inbox/20261213-035113_astra63-w20_lane4-r11-oa08-abc-descent_b321.md 4859d77b04d68add2c3efe4143114aefb30fec5de431e51f7976b4a6194e685d"
```
