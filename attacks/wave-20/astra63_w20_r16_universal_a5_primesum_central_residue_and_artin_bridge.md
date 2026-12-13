# Sparse prime sums, a compensated pole at 41959 and the sign of an Artin order

Wave 20 · Lane 2 · Round 16 · Mathematical pin `ba5db2d` · [Verifier](../checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py) · [Active errata](ACTIVE_ERRATA.md)

**What changed.** One prime sum per selected bandwidth recovers the entire weighted negative mass. The sampling density in a sweep can fall to order $\log\log n/\log n$ for each character. This gives a sharp offset-independent sampling constant and an explicit one-sided arithmetic target. For an ordinary $A_5$ tower the degree-37 row suffices for the compositum tests. It misses the nested and oriented tests.

**The proposed residue floor fails for the retained measurements.** A regular model and a compensated model match the same 26 arithmetic kernel totals exactly. At $y=10^{-4}$ the latter has high response and positive uncompleted residue between $1.8319\cdot10^{-7}$ and $1.8338\cdot10^{-7}$. The infimum in this model class is zero. A separate argument with the actual prime explicit formula shows why arbitrary finite lists of the specified smooth measurements and even jets after removal of the nearest pair can leave this ambiguity. The models do not satisfy the full Euler identities.

**No new archive closure.** The dispatch baseline at `ba5db2d` was Gate C 1/6 anchors and 3/41 files on paper, 0/6 anchors kernel-compiled. The [ledger](../../STRENGTH_LEDGER.md#L16-L35) at `17f07df` separately records the ERH kernel result, bringing that last tally to 1/6. Gate D stays at 0/6 and 0/41. This lane adds 0/6 at each gate. Both requested universal holomorphy statements and the actual doublet signs remain open.

## 1. LOAD-BEARING PROVED

**List B.** PROVED-FULL below means a paper argument, with its hypotheses. EXACT-COMPUTED means a finite enclosure or discrete verification. The new deductions await independent review. Imported line support is separated in §2.

### 1.1 What the two archive statements require [equivalence | unchecked | universal]

Use the unchanged [Artin file](../../statements_only/statements_only/ArtinHolomorphy.lean#L24-L55) and [Dedekind file](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24). The latter is named `DedekindConjecture.lean` at the pin. There is no `DedekindZetaHolomorphy.lean` there. I use the dispatch labels 03 and 10. The strength ledger labels Artin as 04, so the filenames determine the targets.

For Artin use every nontrivial finite-dimensional complex irreducible of the finite Galois group over the specified number field. Lying over and a lift of residue Frobenius give the local determinant at every finite prime. Conversely the congruence in the file implies that the lift preserves the prime by maximality. Its coset modulo inertia acts uniquely on inertia invariants. Changing the prime conjugates this action. The determinant therefore agrees for all polynomial arguments and for **every** allowed choice, also at ramification. Absolute convergence on $\Re s>1$ gives the required unordered product there.

For nested fields take a Galois closure over the smaller field. Use $\pi_H-1$ with $\pi_H=\operatorname{Ind}_H^G1$. For the compositum take a common Galois closure over $\mathbb Q$ and use
$$
 B(H,J)=\pi_{H\cap J}+\pi_{\langle H,J\rangle}-\pi_H-\pi_J.
$$
These are genuine characters with no trivial summand. In the second case divide the function space on $G/(H\cap J)$ by the sum of the two lifted spaces. Their intersection consists of functions invariant on the right by the generated subgroup. This includes nested and equal fields. Artin induction of local factors gives both identities including inertia.

In both problems Brauer continuation is unique. Trivial pole exponents at 1 cancel, the rest of the one-line uses Hecke nonvanishing, and reflection with reciprocal gamma factors gives regularity on and left of the other edge. Under line support in the open strip, either file is therefore equivalent to nonnegative orders everywhere on the line for **its own** indicated family. At removable points use the holomorphic representative. This makes no assertion about evaluating a raw Dirichlet series outside its initial half-plane.

### 1.2 Sparse recovery of the full negative mass [equivalence | unchecked | universal]

**PROVED-FULL.** Fix one such character $\chi$ with line support. Let $m_\gamma$ be its signed order at $1/2+i\gamma$, with coincident orders added. Brauer gives $\sum |m_\gamma|/(1+\gamma^2)<\infty$. With $u_n=\log\log n$, $t_n=u_n\sin u_n$, $v=\log N\mathfrak p$ and $\operatorname{sinc}x=\sin(x)/x$ by continuity, put
$$
 A_n=\frac2n\sum_{\substack{\mathfrak p\ \mathrm{unramified}\\v\le n}}
  (1-v/n)v e^{-v/2}\Re(\chi(\mathrm{Fr}_{\mathfrak p})e^{-it_nv})
    +\frac{\nu_\chi}{2}\operatorname{sinc}^2(nt_n/2),\qquad
 \nu_\chi=\frac1{|G|}\sum_g\chi(g^2).
$$
The sum is over prime ideals of the base. For $U=2\pi j$ tending to infinity use the increasing sweep $|u_n-U|\le\pi/4$. Fix the number $h$ of characters being scheduled. Set
$$
 D_U=h\left\lfloor\frac{2\pi e^U}{hU}\right\rfloor,\qquad
 \mathcal S_{U,i}=\{n\text{ in that sweep}: n\equiv i\bmod D_U\},\quad 0\le i<h.
$$
This is a thinning of residue $i\bmod h$. Any fixed offset in that residue in each sweep works, even when selected anew. Then
$$
 \boxed{\lim_{j\to\infty}\ \sum_{n\in\mathcal S_{U,i}}
   \frac{(A_n-n^{-1/2})_+}{1+t_n^2}
   =\sum_{\gamma}\frac{(-m_\gamma)_+}{1+\gamma^2}.}                 \tag{1}
$$
In particular a **single arithmetic principle** is necessary and sufficient on each family. For each fixed member,
$$
 \boxed{\liminf_{j\to\infty}\max_{n\in\mathcal S_{U,i}} A_n
                         <4/\pi^2.}                              \tag{2}
$$
One can use the limsup in (2) as well. On the full periodic subsequence $n\equiv i\bmod h$ the corresponding strict threshold is 1. An upper estimate on even a subsequence of complete sweeps suffices. There is no uniformity requirement across fields.

**Explicit formula and sign.** The [Round 15 moving test](astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md#L69-L102) gives
$$
 A_n=-\sum_\gamma m_\gamma\,k(n(t_n-\gamma))+O_\chi((1+U)/n),
 \qquad k(r)=\operatorname{sinc}^2(r/2).                          \tag{3}
$$
For clarity, take the Fourier kernel $n^{-1}(1-|v|/n)_+$ and translate by $t_n$. The dual gives the conjugate prime terms. Trivial poles cancel. The gamma contribution is $O_\chi((1+\log(2+|t_n|))/n)$ and ramification and powers at least three cost $O_\chi(1/n)$. By the fixed-field prime ideal theorem with class weights $\chi(g^2)$, partial summation costs $O_\chi((1+|t_n|)/n)$ in the square sum. Its main term is $(2\nu_\chi/n)\int_0^{n/2}(1-2v/n)\cos(2t_nv)\,dv$. This is exactly the **plus** correction in $A_n$. All first-prime phases are evaluated at the rounded index. No absolute-value interchange inside that sum is being used.

**Proof of (1).** Write $N_*=\exp(\exp(U-\pi/4))$. The error in (3) is eventually absorbed by $n^{-1/2}$. For fixed $\gamma$ use $r(x)=x(t(x)-\gamma)$, where $t$ is the continuous drift. On $|t(x)-\gamma|\le e^{-2U}$,
$$
 r'(x)=t(x)-\gamma+(\sin u+u\cos u)e^{-u}\asymp Ue^{-U}.
$$
Consequently consecutive sampled $r$ there are separated by absolute positive constants and are a bounded distance apart. For fixed $\gamma$ the interval eventually lies inside the sweep, its $r$ endpoints tend to opposite infinities, and the spacing on bounded $r$-sets tends to $2\pi$ since $u=U+O_\gamma(1/U)$. Along any subsequence extract a limiting offset. The kernel sum on this near interval tends to
$$
       \sum_{k'\in\mathbb Z}\operatorname{sinc}^2(\pi(k'+\alpha))=1
$$
for every offset $\alpha$, by Parseval on the unit interval. The tails beyond $|r|>M$ are uniformly $O(1/M)$ by spacing and inverse-square decay. The near contribution with weight is bounded by $C/(1+\gamma^2)$ even for a moving $\gamma$ at the edge.

For the far contribution use $1+\gamma^2\le2(1+t_n^2)(1+|t_n-\gamma|^2)$. Even summing over **all** indices in the sweep, the weighted far contribution of one unit is at most $C(1+e^{4U})/(N_*(1+\gamma^2))$. This goes to zero after summing against absolute orders. The upper bound in (1) follows by keeping only negative atoms and dominated convergence. For the lower bound, keep finitely many distinct negative atoms and bounded $r$-intervals at each. They are eventually disjoint. Other atoms there contribute $o(1)$ by discreteness on compacts and summability outside, and only boundedly many samples are used per interval. Truncation first in $r$, then in the chosen finite set, proves equality. The subtraction in (1) prevents accumulation of the archimedean error across the long sweep.

With no negative atom, (3) gives $\max A_n\le o(1)$. A negative atom of depth $d$ gives on every late sweep a nearest $|r|\le\pi+o(1)$ and hence maximum at least $4d/\pi^2-o(1)$. With fixed spacing $h$ in the bandwidth, the nearest $|r|$ is $o(1)$. This proves (2) and the full periodic statement, including at the centre. The constants are sharp for the single-atom, arbitrary-offset calculations. For hop $c$ in $r$, the periodization $(c/2\pi)\sum_k k_0(c(k+\alpha))$, $k_0(r)=\operatorname{sinc}^2(r/2)$, has Fourier coefficients $(1-2\pi |l|/c)_+$. The largest hop with exact phase-independent mass is $2\pi$. At hop $4\pi$ a half offset misses every lobe at the sample sites. This is a sampling statement, with no claim that any one arithmetic ordinate has that offset forever.

### 1.3 Which prime rows must be controlled [theorem | unchecked | class]

Use the [ordinary rows and pair census](astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md#L23-L68) in any $A_5$ extension over a number field. Write $(m,x,y,z,w)$ for orders in degrees $(1,3,3',4,5)$ and $p=x+y$. The monomial inequalities are $m,m+z,p,p+z,w,x+z+w,y+z+w\ge0$.

* For **all 3,481 ordered composita** within the tower the answer is yes for the degree-37 row alone. Put $R=p+4z+3w$. The other exceptional rows have orders $(R+2(p+z))/3$ and $R+p$, and $R$ itself occurs. Thus (1) for this row measures the full outstanding obstruction to simultaneous nonnegativity. The four-point weights give $420R=3Q_2+4Q_3$.
* For **both** Dedekind clauses use $z$ alone. Necessity comes from the quintic augmentation. All permutation differences in the target contain the two triplets equally, so $p,z,w\ge0$ suffice. The cone point $(1,1,0,-1,1)$ has $R=0$ and $z=-1$.
* For **Artin** use $h=3$ and residues $0,1,2$ for the four, first three and conjugate three. The five is monomial. The packets $(0,-1,1,0,1)$ and $(0,0,0,0,1)$ pass every displayed inequality and have the same pairing with every rational character. Only the first has a triplet pole. The four ordinary nontrivial indicators are $+1$, hence that of degree 37 is 9.

**An exact cost of ignoring phases.** In class order $1,2,3,5_a,5_b$ the degree-37 first-prime trace is $(37,1,1,-3,-3)$. It is $1+36[1]-4[\operatorname{ord}=5]$. For independent additive errors of modulus $\le\delta_n$ in the complex phases, the sharp worst-case error in $A_n$ is
$$
 \frac{2\delta_n}{n}\sum (1-v/n)v e^{-v/2}|\chi(\mathrm{Fr}_{\mathfrak p})|
 \sim 8\,\mathbb E_G|\chi|\,\delta_n e^{n/2}/n^2.                  \tag{4}
$$
Align each disk error with its coefficient. Partial summation with the fixed-field prime theorem gives the asymptotic by integrating $(1-v/n)e^{v/2}$ up to $n$. For degree 37 the mean is $12/5$ by class sizes $1,15,20,12,12$. Thus this absolute error method requires $\delta_n=o(n^2e^{-n/2})$ for vanishing error. Dyadic disk radii $2^{-b}$ cost $b-n/(2\log 2)+2\log_2 n\to+\infty$. This is **not** a lower bound on the precision of a common correlated drift. Formula (3) retains the common phase and is stable at the full periodic rounding scale.

### 1.4 The binary and solvable tests [theorem | unchecked | class]

The [four-character obstruction](fable52_bedrock_w20_hostile_audit_openai_math_384_and_transcendence.md#L195-L209) at `0751d37` and [S1's refinement](astra63_w20_6subagent_closure_pusher_s1_s6.md#L236-L258) use different positive rows. In $2.A_5$ write $(a,b,c,d)$ for the spin orders in dimensions $2,2',4,6$. I use the [entire columns](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L191-L223) in additive divisor notation
$$
 H=d,\quad G=c+d,\quad U=G+a,\quad V=G+b,\quad Q=d+a+b .
$$
Here $G$ denotes a column, distinct from a Galois group in §1.1. The extra $Q$ uses the solvable tetrahedral theorem. The 5,776 ordered pairs give 53 characters. The four rows negative on a faithful monomial ray have the following spin coefficients and counts.

|Degree|Pairs|Ordinary order|Spin coefficients|Indicator|
|---:|---:|---|---|---:|
|41|30|$p+3w$|$(2,2,0,2)$|−1|
|45|60|$p+z+3w$|$(2,2,0,2)$|0|
|57|120|$p+2z+3w$|$(2,2,2,2)$|−1|
|73|30|$R$|$(2,2,4,2)$|−1|

The ordinary rows are real orthogonal, and the faithful rows quaternionic by the alternating form on the defining doublet, its conjugate and odd symmetric powers. In particular the degree-73 **square correction reverses sign** relative to the degree-37 test. On the four monomial rays $c-a,c-b,d-c,d-a-b$ written here as virtual characters, $Q$ pairs to $-1,-1,1,-1$ respectively. After adding $Q\ge0$, the first two rows have orders $p+3w+2Q$ and $p+z+3w+2Q$, both nonnegative. The third is the average of first and fourth.

**Sharp remaining comparison.** Set $B=2a+2b+4c+6d$, the central quadratic zeta ratio order. Then
$$
 B=2Q+4G=2(U+V+d),\qquad D_{73}=R+B-4d=R-B+4(U+V).             \tag{5}
$$
At fixed ordinary packet and fixed even $B\ge0$, the exact set on this enlarged cone is
$$
              D_{73}\in\{R-B,R-B+4,\ldots,R+B\}.
$$
Indeed $0\le d\le B/2$ and $(a,b,c,d)=(B/2-d,0,-d,d)$ realizes every choice even at fixed $G=0,\ Q=B/2$. Thus $U+V\ge\lceil(B-R)/4\rceil$ is the precise additional integer comparison. The first obstruction is already $B=2,R=0$. A bound for the ordinary row alone cannot prove this. With S1's subgroup reduction, all composita in this tower require exactly $R,D_{73}\ge0$, and both Dedekind clauses require exactly $z,D_{73}\ge0$. For the other cases of the reduction, projecting subgroups containing the centre gives the ordinary tower. With just one containing it, the extra difference is induced from a signed permutation augmentation of an odd subgroup, hence monomial. Two nontrivial subgroups avoiding the centre have orders 3 or 5. Proper joins use the binary dihedral and tetrahedral restrictions, while full joins give the displayed rows. For nested quotients the extra central sign part when the smaller subgroup avoids the centre and the larger contains it is induced from the central extension of the smaller subgroup. Both odd subgroups in an inclusion reduce to equality or the trivial subgroup. The latter difference is induced from the augmentation of a cyclic group. These facts agree with the prior quotient census.

**Solvable checks.** The finite examples in [S1 §§1.1 and 4](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1737-L1773) separate positivity of restrictions from the compositum inequality. The checker constructs the Heisenberg products $(v,z)(w,u)=(v+w,z+u+\det(v,w)/2)$ and tests every nonzero plane vector in the following pairs.

* At order 108 use rotation $(x,y)\mapsto(-y,x)$ and $H=C_4$, $J$ generated by a translation and the involution. On the four extensions labelled by missing weight the fixed vectors for $H,J,H\cap J$ have multiplicities $(0,1,1,1),(0,1,0,1),(1,2,1,2)$. The full group has none. The functional $(-1,1,1,0)$ gives $2-2-1=-1$. It restricts genuinely on the preimage of the order-two subgroup as the first and third extensions agree there. On a full-projection proper subgroup the weight vector is $(2,0,0,1)$.
* At 375 use $(x,y)\mapsto(-y,x-y)$ and two translation-conjugate order-three complements. The corresponding rows are $(1,2,2),(1,2,2),(5,5,5)$. The functional $(-3,2,2)$ gives $-5$ and the complement weights are $(5,0,0)$. On the normal Heisenberg group its coefficient sum is one. In both examples irreducibility on the plane puts the remaining full-projection proper subgroups inside conjugates of the centre times the complement.

These are formal signs. The [quadratic and cubic analytic descent](astra63_w20_6subagent_closure_pusher_s1_s6.md#L86-L206) uses separate automorphic inputs, including cyclic descent and Rankin–Selberg. The formal failures do not contradict such a repair or give poles of actual solvable extensions.

### 1.5 Why finite smooth measurements miss signed multiplicities [theorem | unchecked | class]

**PROVED-FULL. A joint rank lemma from the prime terms.** Let $\chi_1,\dots,\chi_s$ be distinct nontrivial real-valued irreducibles in one finite Galois extension of $\mathbb Q$, with all strip orders on the line. Use the actual signed packet $m(t)=(m_i(t))$ for $t>0$ and its reflection. Take a finite list of real even vector functions $f_l(t)$, smooth on $t>0$. Each component derivative is a finite sum of rational functions times $e^{i\alpha t}$ at fixed real frequencies. Removable singularities are allowed. Assume the vector derivatives are linearly independent as functions over $\mathbb R$. **For every cutoff** $T_0$ the matrix with columns
$$
                       (2 f_l'(t)\cdot m(t))_l,\qquad t>T_0,       \tag{6}
$$
has full row rank. The same statement holds for an equivalent independent basis of a given row span. No simplicity, independence of zeros or independence of splitting is necessary.

Suppose a nonzero combination of rows vanishes. By reflection it vanishes on the negative tail too. Clear denominators and combine like frequencies to get
$$
   \sum_{\alpha,i} e^{i\alpha t}P_{\alpha i}(t)m_i(t)=0
$$
on both tails. Some coefficient vector $c=(c_i)$ at a frequency $\alpha_0$ in maximal polynomial degree $l$ is nonzero. Choose a conjugacy class with $\sum c_i\chi_i\ne0$. Choose a large unramified rational prime $p$ in that class by Chebotarev. All $\xi_\alpha=\log p+\alpha-\alpha_0$ are positive, and only $\xi_{\alpha_0}$ is the log of a prime power. Indeed $p e^{\alpha-\alpha_0}$ cannot be an integer for an irrational multiplier. For a fixed nonintegral rational multiplier its denominator eventually fails to divide $p$, and for a fixed integer greater than one the product eventually has two different prime divisors. This also avoids the possible bad prime powers.

Multiply by $\varphi(t/T)e^{i(\log p-\alpha_0)t}/T^{l+1}$ and sum over the ordinates, where $\varphi$ is Schwartz with smooth compactly supported Fourier transform and $\int u^l\varphi(u)\,du\ne0$. For example multiply a nonnegative even bandlimited Schwartz function of nonzero integral by $u^l$. The finitely many omitted ordinates contribute $o(1)$, and lower powers are $O(\log T/T)$ by Brauer counting. For $h(u)=u^l\varphi(u)$ the fixed-frequency explicit formula gives
$$
 \frac1T\sum_t m_i(t)h(t/T)e^{i\xi_\alpha t}\longrightarrow
 -[\alpha=\alpha_0]\frac{\log p}{2\pi\sqrt p}\chi_i(\mathrm{Fr}_p)\int h .
$$
Here the sum is over both signs. The Fourier support shrinks to $\xi_\alpha$ so only that one prime survives. The conductor term vanishes and integration by parts against the fixed nonzero frequency costs $O((1+\log T)/T)$ for the archimedean terms, using the logarithmic digamma bound and derivative $O(1/(1+|t|))$. Trivial residues cancel by the character assumption. The nonzero limit contradicts the relation. This proves (6). The ground field $\mathbb Q$ matters to this proof. Over a general base distinct ideals of the same norm can give cancellations.

**Local consequence.** Move a whole packet at a chosen positive ordinate and its negative to a new reflected pair. Select an invertible minor in (6) above any protected finite range. The real inverse function theorem absorbs every sufficiently small change in the finite observations by moving just these packets. Functions need only be summed on the changed atoms for a difference assertion. Thus polynomial power moments of the finite changes are allowed even when the two absolute sums would diverge. If derivative rows are dependent, first discard them, and require that the proposed change respect the corresponding constants. In particular changes with zero net count per column respect constant rows. The positions can be kept separate and within their original disjoint neighbourhoods. Mixed signs at the same ordinate move together.

**Deflated jets at 41959.** Suppose the actual regular central case $(a,b,c,d)=(1,1,0,1)$ holds with line support. No regularity of all the other ordinates is needed. Keep the entire ordinary spectrum fixed. Start with the spin columns, replace $b_0=1$ by $-1$ and add $b=+1$ at $\pm y$. At zero $(H,G,U,V,Q)=(1,1,2,0,1)$ and the new pair is genuine. All five inequalities still hold, also on the moved outer packets. The spin and ordinary positive libraries are separate, so splitting a coincidence with an ordinary atom is harmless. Parity, order-one growth, leading density and reflection are preserved.

For any fixed finite list as above **regular at zero**, the initial observation changes by $2(f_{l,b}(y)-f_{l,b}(0))=O(y^2)$. One can additionally keep all of the following, at any fixed finite orders:

1. Real-axis values and log derivatives of the completed factors at positive displacements, including their normalization at $3/2$. The rows use $\log(x^2+t^2)$ and its $x$ derivatives. Derivatives in $t$ are rational.
2. The Taylor coefficients at zero of each **deflated** analytic factor. With $z=s-1/2$ the local factor for $b$ changes from $z$ to $(z^2+y^2)/z$. Strip off precisely these factors in the two models. The remaining log jets use $\log t^2$ and $t^{-2k}$ on the outer pairs. They have no initial change. Their derivatives have distinct principal powers at zero in each component, so no dependence with the regular rows is introduced.
3. Any fixed number of even power sums of the changes, by adjoining $t^{2k}$ rows. They force the ratios to be $1+O(z^{-2k-2})$ at infinity when the first $k$ powers are matched.

To implement this, multiply the original completed functions by the finite rational factors $(z^2+t_{\rm new}^2)/(z^2+t_{\rm old}^2)$ to the indicated signed powers, including $(z^2+y^2)/z^2$ for the central edit. The logarithms used above are ordinary logarithms of ratios positive on the positive real axis. Apply (6) to an independent basis of all rows. This works for all sufficiently small $y>0$, with an allowed range depending on the observations. The leading scalar at zero of the deflated quotient can therefore be held exactly fixed. The edited uncompleted $b$ residue then equals $y^2$ times the old first derivative at the centre. The same conclusion holds for the oriented twelve relative to the ten, since their quotient is $b$. In particular a finite upper and lower estimate for a **deflated** coefficient alone cannot force a uniform positive bound for the residue.

The high response in this regular starting case follows from $V_0=2$ and [the ten gap and mass](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L269-L313). For example the outer ten cost in $R_{.01}$ is below $.01$ using the $\operatorname{sinc}^2(9t)$ mass through $.26$ and the $1.5$ Poisson bound beyond, as priced in §1.6 below. That response can itself be included as a regular row. The argument uses the original Euler formula to obtain rank, then constructs **formal analytic spectra**. Moving finitely many atoms cannot preserve the complete Euler formula. Indeed a nonconstant rational ratio tending to one differs from one by a power at positive infinity, whereas two absolutely convergent normalized Dirichlet series there have ratio $1+O(2^{-\sigma})$. This distinction remains after matching arbitrarily many, but finitely many, powers.

### 1.6 A numerical existence certificate without assuming the regular case [counterexample | unchecked | instance]

**EXACT-COMPUTED.** The two models in this section exist without knowing the actual central signs. Take the 13 scales
$$
 20x\in\{2,3,4,5,6,7,8,10,12,14,16,18,20\},\quad
 F_x(t)=\frac{x^2(1-\cos(18t)/\cosh(18x))}{x^2+t^2}.
$$
Use the arithmetic explicit-formula totals for $G$ and $b$, hence also $V=G+b$, from [the residue price](astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md#L196-L250). The claim is for **any** values in the 26 independent balls `HIGH` with radius $10^{-61}$ in the [verifier](../checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py). The measured totals belong to those balls. In both models the positive ordinates and their reflections have integer multiplicity. $G$ has a central unit, $b$ has either a central unit or a central pole and a pair at $\pm y$. Each outer $b$ pair contributes additional positive multiplicity, allowing coincidences with $G$. Thus $V$ is positive and has the entire $G$ noncentral spectrum as a submeasure. Write
$$
 R_x(t)=\frac{4x^4}{(x^2+t^2)(4x^2+t^2)},\quad
 A_V(x)=\sum_V R_x-\sum_G R_x,\quad
 I_Y=\sum_{Y,\mathrm{outer}}\tfrac12\log(1+t^{-2}).
$$
In $I_Y$ omit the central atom and the marked tiny pair, counting both signs of each other pair.

|Model|Central orders $(G,V,b)$|$y$|$A_V(.01)$|$I_V-I_G$|
|---|---|---:|---:|---:|
|Regular|$(1,2,1)$|absent|$(1.00002,1.00003)$|$(6.462900,6.462901)$|
|Compensated|$(1,0,-1)$|$.0001$|$(.99977,.99978)$|$(6.462900,6.462901)$|

One can also take **every $0<y\le10^{-34}$** in the regular box with the central sign changed. Both signs have $.138<G_{\rm first}<.140$ and the extra outer $b$ heights exceed $.243$. The coarse controls are
$$
 19.7414<I_G<19.7415,\quad 26.204<I_V<26.205,\quad
 \sum_G\operatorname{sinc}^2(9t)<2.532,\quad
 \sum_V\operatorname{sinc}^2(9t)<3.882 .
$$
The sums of $1.5/(2.25+t^2)$ are in $(22,33)$ for $G$ and below 50 for $V$. For the regular starting branch of §1.5 the weaker actual gap $.101$ suffices, since the outer cost is at most
$$
 1.532\,R_{.01}(.101)/\operatorname{sinc}^2(2.34)
 +4\cdot10^{-8}(2.25+.26^2)50/(1.5\cdot.26^4)<.01 .
$$
The first interval uses monotonicity up to $.26$, and the second uses the bounded Poisson sum.

**Price of the residue.** Let
$$
 L_0=\log L(3/2,b)+\log(41959/\pi)+2\log(\Gamma(5/4)/\Gamma(3/4)).
$$
The raw Euler input gives $9.37085<L_0<9.37185$ with absolute tail $4/\sqrt{\lfloor e^{18}\rfloor}$. The model has this normalization by choosing the positive scalar at displacement one. Put $z=s-1/2$. Its completed $b$ is a constant times $(z^2+y^2)/z$ times $\prod_{t>0,\mathrm{outer}}(1+z^2/t^2)$, or replace the rational factor by $z$ in the regular case. By the two gamma shifts one and conductor $41959^2$, the **uncompleted** residue is
$$
 r=\frac{y^2}{1+y^2}\exp(L_0+I_G-I_V),\qquad
                  18.319\,y^2<r<18.338\,y^2 .                    \tag{7}
$$
The upper bound is below $.0000293$ by more than a factor of 150 at $.0001$. Letting $y$ decrease gives infimum zero. This is an extremal sequence. The residue is strictly positive on every pole model and zero is not attained there.

**Explicit outer atoms and tails.** The arrays `ROOTS` give decimal proposals for 567 positive $G$ pairs and 178 positive $b$ pairs in each of two models. They were obtained by starting with [the Round 12 seed coordinates](../checks/astra63_w20_r12_online_artin_erh_and_green_tube_check.py#L1033) and solving new equations at higher precision. Only the displayed decimal centres in the new verifier are needed. Add one unit pair at
$$
 t=h(k+\alpha),\quad h=\pi/9,\quad k=0,1,\ldots,\quad \alpha=m+1/4
$$
for each $m\in\{130,131,132,133,134\}$ on $G$ and $m\in\{139,261\}$ on $b$. Coincidences add as integers. Here $\cos(18t)=0$. For one progression the $F_x$ sum, the outer log sum and the squared-sinc sum are respectively
$$
 2(x/h)\Im\psi(\alpha+ix/h),\quad
 2\log\Gamma(\alpha)-2\Re\log\Gamma(\alpha+i/h),\quad
 \psi'(\alpha)/(81h^2).
$$
These follow from partial fractions and the gamma product. The $R_{.01}$ tail is at most $4\cdot10^{-8}/45^2$ times the sum of $t^{-2}$ on both signs. These tails alone already define convergent order-one products.

One may impose the main term at infinity as well. Above $T=10^{72}$ replace the progressions by unit pairs at the inverse half-integer quantiles of the density
$$
 r_{D,f}(t)=\big((D/2)\log(t/(2\pi))+f\log41959\big)/\pi ,
 \qquad (D,f)=(10,3),(2,1)
$$
starting at $T$. This gives the stated degree and conductor terms in the asymptotic counts, with an unspecified additive constant. For each of these kernel, response, Poisson and logarithmic sums the tail replacement costs below $10^{-60}$. Indeed each individual weight is at most $4/t^2$ there, the progression count per unit interval is at most 20 on the positive ray, and the replacement count per unit interval is below $10\log(t+2)$ by the quantile rule. Sum on both signs or integrate from $T-2$. The reserve suffices before the inverse test. **No uniform finite-height count remainder, or agreement with the full higher-bandwidth data, is inferred from this optional replacement.**

Choose $H$ inside $G$ with central unit and the four fixed positive entries $.27981644,.40669760,.51884976,.87935736$ and no other positive entries through $.93$. These are coarse model choices. In the asymptotic tail use increments of the floor of the cumulative $(6,2)$ density between consecutive $G$ quantiles, at most one by the density comparison. Put $c=G-H$, and give $a$ a central unit and arbitrary nonnegative outer pairs with its $(2,1)$ density. Thus $U,V,H,G,Q$ are nonnegative everywhere, with central vectors $(a,b,c,d)=(1,\pm1,0,1)$. The construction prices the stated $G,V$ data, **not** every distinct $a,H,Q$ observation.

**Interval existence argument.** For the ten move the first 100 entries except entries 2 through 5. For the doublet move the first 100. All others stay fixed. With $S$ the vector of the 13 finite pair sums, put $J=S'$ at these centres and $B_*=J^t(JJ^t)^{-1}$. The [Arb replay](../checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py#L325-L408) encloses the inverse, bounding $\|B_*\|_\infty$ respectively by $9.65\cdot10^{12},6.77\cdot10^{15},6.05\cdot10^{15}$. The maximum input defect is below $10^{-59}$. Each $F_x$ has nonnegative Fourier transform on $[-18,18]$ and $F_x(0)\le1$, so $|F_x''|\le324$. For coordinate radius $r_*=10^{-32}$, the Taylor remainder per equation for the pairs is at most $32400r_*^2$. Even a further $2\cdot10^{-60}$ of tail and micro-pair perturbation leaves
$$
      10^{16}(10^{-59}+2\cdot10^{-60}+32400r_*^2)<r_*/10 .
$$
Thus $v\mapsto B_*(\mathrm{defect}-\mathrm{remainder}(v))$ maps the closed box into itself. Brouwer and $JB_*=I$ give the **exact** equations. The pair perturbation for $y\le10^{-34}$ is at most $324y^2$ per equation by evenness. All the stated response and log bounds tolerate the full boxes. For that tiny family use the regular comparison with error at most $3\cdot10^4 y^2$ in the $R_{.01}$ response by its rational expression.

### 1.7 Arithmetic replay and mutation coverage [theorem | unchecked | finite_test]

**Input.** The [41959 orientation and bad prime](astra63_w20_r3_moving_angle_barrier_lt_brauer_and_41959_central.md#L172-L191) and the [packed prime ledger](../checks/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit_check.py#L313-L346) are inherited. Its two signed little-endian 64-bit columns have 4,998,470 rows, including the bad prime, SHA-256 `67518ebff1384089e4e9a2d9d3d99a8470cf72e77cdb3f29617091842a53e15f` on data bytes. Up to $\lfloor e^{18}\rfloor$ there are 3,877,185 good first primes and 3,878,366 prime powers including ramification. The absolute labels $0,1,2,3,4$ correspond to a binary trace up to sign $0,1,2,\phi,1-\phi$ with $\phi=(1+\sqrt5)/2$. For spin retain the signs and conjugate $\phi$ for $b$. Generate power traces by the determinant-one recurrence. At the ramified prime the traces are $4(-1)^k$ and 0 for $G,b$.

**Prime samples.** For $3\le n\le18$ take $n\bmod3$ as in §1.3 and also evaluate $R$. Selected enclosures are given with absolute radius $10^{-9}$. These are full periodic samples, well before the asymptotic sweeps.

|$n$|Scheduled row|$A_n$|$A_n(R)$|
|---:|---|---:|---:|
|3|4|.102440241|2.642431159|
|4|3|.412412616|2.612083916|
|5|$3'$|.922896651|2.540145375|
|6|4|.138479053|1.954138505|
|10|3|−.193752743|−2.379385736|
|15|4|−.312849919|−1.310856276|
|17|$3'$|.389506545|−1.373594687|
|18|4|−.322645059|−1.738732331|

All 16 scheduled values are below .923, but **four** finite degree-37 values exceed one. Finite overshoot does not witness a pole. In each nonempty log cell of width $1/64$ let $a$ be the average of its first and last integers. Then $|p/a-1|\le1/128$. The verifier sums integer moments of $2p-2a$ up to degree 13 by label. Differentiate $(p/a)^s a^s$ once and twice at $s=-1/2-it_n$. With $|s|<2$, Cauchy at radius one bounds the omitted weight per prime by $2\binom{16}2\cdot22|a^s|128^{-14}$ before the common normalizer. Apply Cauchy to the local powers of $\log(p/a)$, leaving the combined coefficient $(\log a)(1-\log a/n)$, the first derivative multiplier $1-2\log a/n$ and second derivative multiplier $-1/n$. Their cost is at most $n/4+1+2/n<7$, below the stated allowance.

**Spin measurements.** The transform at $0\le v\le18$ is $k(e^{-xv}-q e^{xv})$ with $q=e^{-36x},\ k=x/(2(1+q))$. Double the ray for the prime contribution with negative sign. At degree $D$ and conductor exponent $f'$ add
$$
 (f'\log41959+D(\psi(.75)-\log\pi))k(1-q)+2D\,\mathcal A,\quad
 \mathcal A=\frac k2[\psi((1.5+x)/2)-\psi(.75)-q(\psi((1.5-x)/2)-\psi(.75))]
 +k\sum_{l\ge0}e^{-18(r_l+x)}
       \left(\frac1{r_l+x}-\frac1{r_l-x}\right)
$$
with $r_l=1.5+2l$. This last sum corrects extension of the digamma integral beyond 18. Its sign follows by adding back the continued transform times $e^{-1.5v}/(1-e^{-2v})$ on that ray. The terms from $l=5$ on cost below $10^{-85}$ before $2D$.

The [integer moment pass](../checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py#L37-L107) now uses 34 coefficients and scale $2^{236}$. For $n_0=p^k$ form scaled powers of $128(n_0/a-1)$ by successive floors. Since this has modulus at most one, the error after multiplying a trace coordinate and dividing by the exponent $k$ is at most $10l+1$ scale units at degree $l$. The raw log derivative costs at most $20\cdot20\binom{36}2/128^{34}$ per power for the omitted terms before multiplying by $a^s$, using Cauchy at radius one, $|s|\le1.5$, and the geometric tail. This includes the local trace bound. The normalization uses the same cells without the log derivative. In particular the $x=.1$ totals for $G,b$ begin $2.159592147479199749906995749367$ and $1.093991151491300848222685120383$.

**Replay.** Python 3.12.3, python-flint 0.9.0 at 480 bits and NumPy 2.5.5 for the optional raw input. There are no project imports.

~~~sh
python3 -B attacks/checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py \
  --selftest --ledger "$LEDGER" --checkpoint "$NEW_DIR"
~~~

Use `--resume` on that directory after interruption. The two integer arrays are bound by SHA-256 `0f97ac66aed0011c2bebe26708126ffcc0fe550cd43b3e574eb9cbb6f0c1c28f` and `c9d2bb2fd3e873369c9e2b5a4642f1cd128ad82d0ec80065eadedb02d6dbaafd`. The fresh build and the resumed replay used these same tables. With only `--selftest`, the script uses embedded balls and does not regenerate arithmetic input.

**Worker outcomes.** Full replay passed **306/306** planted controls, the short replay **214/214**, both exit 0. The base checks include 6,316 ordinary packets, 1,741 spin packets, 32 solvable configurations and 17 sampling offsets. The 214 controls are 36 false ordinary transfer tests, 18 binary positivity claims, 32 false proper-restriction transfers, 30 sampling errors, 78 changed kernel totals, 12 changed coordinates and 8 residue, sign and gap controls. Full replay adds 26 arithmetic changes, 64 omitted or reversed square terms and two conductor mistakes. The code certifies finite inequalities. It does not check the analytic rank lemma, Chebotarev, the imported line premise or the general subgroup classifications.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**List A.** The deductions in this section specify what is available on the trusted track and the smallest missing arithmetic inputs. No trust is transferred to a new paper argument merely by citing a frozen premise.

### 2.1 Imports and the remaining arithmetic estimate [implication | unchecked | universal]

Apply *Rule 9* *(private archive)* with `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`. The following are interface uses only.

* `[trusted_external_import]` 384.01, *OAI.NumberTheory.ERH.extended_riemann_hypothesis* *(pinned Tier-1 external import)*, supplies strip line support for the field zetas. Use the classical simple residue at one on the pole-cleared side, with nonvanishing on the rest of that boundary.
* `[trusted_external_import]` *OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction* *(pinned Tier-1 external import)*, with the omitted set empty and *RegularOffCriticalLine* *(pinned Tier-1 external import)*, gives the Artin continuation and off-line regularity and nonvanishing. Use §1.1 for every allowed local choice.
* `[trusted_external_import]` 011.02 Theorem 1.1 on ordinary prime predecessors has the [separate pin and population calculation](astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md#L278-L280). Its PD(1) law gives population sizes. The law does not contain a Frobenius weight or an additive log phase. Even for a fixed $1/2<a<b<1$ and rational primes with largest predecessor factor in $(X^a,X^b]$, it gives an asymptotic proportion $\log(b/a)$ on $(X/2,X]$. On the dyad $X=e^{n-1}$ in the degree-37 sum, omitting this class of primes and bounding the remainder there absolutely costs at least a positive constant times $e^{n/2}/n^2$ by $|\chi_{37}|\ge1$. This needs no conjecture on splitting. It does not rule out a correlated treatment of that population.
* `[trusted_external_import]` 382 Adelic A.1(1–3) enters 384.01 as recorded at [the common dependency](fable52_bedrock_w20_hostile_audit_openai_math_384_and_transcendence.md#L59-L73). The [V and W interfaces](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L92-L131) at the same pin are `[trusted_external_import]` when considering a transfer. They are not extra hypotheses for the proof of (1). The two frozen Google collections at `6fbdced1` and `d891d0d7` retain their `[trusted_external_import]` status. No new premise from those collections is needed.

**What is left for rows 03 and 10.** Under the first two inputs, (1) and (2) are exact sign tests for the indicated archive families. Equivalently, for each fixed row prove that on arbitrarily late whole sweeps the first-prime sum including its square term is at most $4/\pi^2-\epsilon_\chi$ at every selected bandwidth, for some $\epsilon_\chi>0$. A field-dependent gap is enough. The universal Artin version implies the two Dedekind versions by the genuine characters in §1.1. The ordinary and binary cone reductions in §§1.3–1.4 specify the smaller tests in those towers. For 41959, the [Round 15 finite clearance](astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md#L288-L311) still applies. In (1) for degree 37 that prior weighted bound is less than .025602 including the separate index 64. It falls short of zero.

### 2.2 A stronger formal obstruction at actual spectral data [implication | unchecked | class]

The full arithmetic hypothesis includes the Euler identity on a half-plane. The following tests deliberately retain a weaker list. Suppose an actual extension over $\mathbb Q$ in the indicated class has regular Artin factors on the line, with the trusted support. Allow the exact base zeta spectrum, the local cone, reflection, degree and conductor main counts and **any preassigned finite list** of smooth kernels as in (6) regular at zero and decaying at infinity. Also allow finitely many values and jets at positive real displacements. Then these retained data alone can still admit formal negative orders.

* **Ordinary.** At an arbitrarily high base zero $\gamma$ of order $m\ge1$ and its reflection, move all old nontrivial coincidences there to a nearby free height. Leave the trivial packet fixed. Insert $(0,1,1,-1,0)$ at the base pair. The new packet with the trivial order passes every ordinary inequality and has $R=-2$. To keep the net count of each factor unchanged, remove a genuine unit pair of each three and add one unit pair of the four, all at heights $\gamma+O(1)$ away from the mark. Such removable pairs exist for the threes by the degree-positive Riemann–von Mangoldt main term and $O_\chi(\log T)$ remainder on the regular branch. Take intervals of sufficiently large constant length, disjoint from the edit and previously selected control heights. All changes on the decaying observations tend to zero. For log values, counts cancel and the log differences are $O(1/\gamma)$ at each fixed displacement. Moving the original coincidences can cost arbitrarily little by continuity even for a large packet. Apply the single-character version of (6) to preselected independent positive unit atoms in each factor to restore the data exactly. Take independent row bases per factor and preserve each individual observation, which also preserves any linear combinations. Net counts make any constant dependencies harmless. The cone remains valid because the compensators move genuine units. If needed choose the control pairs one column at a time, using distinct heights above the cutoff.
* **Binary.** Keep the ordinary spectrum fixed. Take one high positive unit pair of the spin six away from the control sites. Transfer it to a free nearby height as $d-c$ and put a positive $c$ pair at another nearby free height. Choose the first site away from all ordinary atoms. Each new packet passes the five entire-factor inequalities. At the first site $B=2$ and $D_{73}=-2$. The initial displacement can be arbitrarily small. Restore the finite data as before. Here one may even preserve finitely many powers at infinity because all three sites can approach the original fixed site.
* **Central.** For the actual 41959 branch with the two regular units, §1.5 uses whole spin packets and needs only central regularity in that configuration. In particular the conditional deformation can preserve the 26 exact observations, the older splines and translated Poisson rows, the high response, real-axis jets, and finite deflated jets simultaneously. This is an existence implication with no effective radius. Section 1.6 is a separate unconditional construction in the stated measurement class with explicit $y$.

Thus a fixed finite separation argument of this type can fail even when fed data of a regular arithmetic example. This statement does not require any change to the genuine prime tables. It concerns what follows from a **finite selection** of their explicit-formula consequences. It neither preserves the complete prime formula nor produces a negative arithmetic order. Requiring equality against every test on a frequency interval would already detect a nonzero finite edit, since its Fourier transform is an exponential polynomial and cannot vanish on an open interval.

### 2.3 What a transfer from local arithmetic would have to price [implication | unchecked | class]

The [two-site Adelic comparison](astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md#L346-L357) uses the rank, positive archimedean singular values and local Smith sizes. On the unshifted convolution matrix, [the two ordinary packets](astra63_w20_r14_41959_first_zero_4pt_and_folding_escape.md#L30-L56) $(5,3,3,\pm3,1)$ have the same data at all places and give $R=21,-3$. The equality of singular values follows by changing the sign of the entire four-dimensional isotypic block, and the cited integer calculation gives identical Smith factors. Thus **that two-site invariant** cannot supply (2). This is a limitation of the proposed input map. General tensors with a marking can contain more information.

[Closer 2 §1.3](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L92-L171) uses high powers dividing several designated integer marks, small pairwise overlaps, a separate nonlinear mark and a lower bound for the weighted common divisor after differentiation. For the naive tuple of distinct rational primes used directly as nonzero marks $a_i$, $g_i^E\mid a_i$ with $E>1$ forces $g_i=1$. At $H=\max\log|a_i|$ the required $E\log g_i\ge\log|a_i|-u^{-6}H$ fails at the largest mark. Taking powers can supply this one inequality, but neither the independent high-power nonlinear mark nor any implication for the signed complex sum follows from doing so. Applying an integer construction only to marks determined by the finite data in §2.2 leaves those marks unchanged under its edits. It cannot distinguish the two sign answers without an additional arithmetic relation to the spectrum. In particular the finite characteristic jets used there are different input from analytic jets at $3/2$.

**Open verification gate.** A successful transfer must give an upper bound in (2), or an equivalent signed positivity, using the common Euler phases across increasing scales. It must include the correct sign of the square term. Formula (4) prices one independent rounding route. No implication of logical independence from ERH, Adelic A.1 or V/W is asserted. No construction here proves (2) for every ordinary four, let alone every irreducible. For the actual 41959 residue, the missing datum is a lower bound coupling the nearby location to the leading scalar, or a direct test that distinguishes the signed central order at arbitrarily small scales. The high response itself is still unmeasured.

## 3. HUNCHES & UNEXPLORED BRIDGES

* **HUNCH [conjecture | unchecked | class].** In the degree-37 case try the signed combination of the split-prime, order-five and unmarked rational prime sums with coefficients $36,-4,1$ before rounding. A useful estimate could hold on a subsequence of complete sweeps even if proofs uniform over all log frequencies are unavailable. The integer threshold makes a saving of fixed absolute size sufficient.
* **HUNCH [conjecture | unchecked | instance].** Compare the high real-axis Euler decay with a deformation that moves infinitely many pairs. A finite edit fails by rationality. For an infinite edit one needs a uniqueness or positivity theorem on the signed displacement measure with the actual local coefficients. Large positive real displacements test arithmetic information that a finite deflated jet omits.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

Proposed rows for [the register](ACTIVE_ERRATA.md). This report leaves tracked files untouched.

|ID|Verdict and scope|Replacement|
|---|---|---|
|L2-R16-MICRO|REFUTED for the 26 measurements. The high response, sign constraints and residue-price data do not force $.0000293$.|Use (7) and the explicit compensated box. Finite deflated jets can also survive the conditional deformation in §1.5.|
|L2-R16-FINITE|BARRIER. Fixed finite smooth observations plus the subgroup cone, even with the genuine base spectrum, do not imply all target signs under the regular starting hypotheses of §2.2.|Demand a relation using the actual Euler product beyond the preserved rows.|
|L2-R16-SPIN|REFUTED on the enlarged cone. The ordinary row and total quadratic order alone do not control the degree-73 sign.|At $R=0,B=2$ take $d-c$ or a positive doublet. Equation (5) gives the exact range.|
|L2-R16-HOP|REFUTED for arbitrary offsets. Exact single-atom mass at every larger uniform hop fails.|The first nonconstant Fourier coefficient of the periodization is then positive. At $4\pi$ an offset can annihilate the entire sample.|

**Development checks.** Direct use of the old rounded kernel totals was ill-conditioned. The larger right-inverse norm exceeds $6\cdot10^{15}$. Recomputing the prime and archimedean terms before fitting the boxes was essential. The development test of the $d-c$ ray initially expected zero in the first two binary rows. Their correct orders are both $+2$. The checker now evaluates all four entries. Mutation counts were aggregated separately for short and full runs.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a proof bounds each predecessor or Frobenius population by its unsigned size, compare the loss to (4) on a single dyad before using it for the sign.
* If an argument sees only the ordinary degree-37 row, limit its conclusion to the ordinary composita. For the cover require (5). For Artin preserve orientation.
* If a residue argument only bounds the product after removing the tiny pair above and below by positive constants, put the factor $y^2$ back before drawing a conclusion.
* If a proposed sign detector factors through a fixed finite list covered by (6), apply the corresponding edit before seeking sharper precision on those same inputs.
* No new Lean declaration, kernel tally, file closure or anchor closure is claimed. In the record below, the two document digests simultaneously zero the report and inbox digest slots while retaining the literal verifier digest.

**EE Feedback** — The instant query surfaced the Round 15 rank and microscopic guards and Closer 2's V/W interface.
The pack took 36.3 seconds with a budget overrun and no live snapshot. The S1 and binary group sources required direct lookup.

```yaml
completion_record:
  proved: "[equivalence | unchecked | universal] For fixed nontrivial-constituent Artin characters with line support, the sparse sweep in (1) recovers the weighted negative mass. [counterexample | unchecked | instance] Two integral spectra fit all 26 indicated 41959 totals, with residue infimum zero on the compensated branch."
  open_assumptions: "[trusted_external_import] 384.01 and HeckeArtin supply line support. The universal signed prime estimate, full Euler compatibility of any compensated spectrum and the actual central signs are open."
  hunches: "Estimate the signed split and order-five prime sums jointly on complete sweeps."
  refuted: "The residue floor from the 26 measurements, and a universal binary sign test using only the ordinary and total quadratic orders on the enlarged cone."
  do_not_redo: "Restore the tiny pair factor before using a deflated estimate. Reject fixed smooth tests invariant under the finite packet edit."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — exact sparse mass recovery and a finite-data obstruction preserving deflated jets."
  audit_needed: "Check the sparse tail estimates, joint prime-frequency rank proof, arithmetic moments and inverse boxes."
  next_attack: "Bound the signed degree-37 prime combination in (2) on arbitrarily late complete sweeps."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md 268af9034b9c2d72a144446626e21ca1d0f76e5d0c452b590c236440b24d93b8"
    verifier: "attacks/checks/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge_check.py 7449de23027274931203e7bc858e184d56f4429b19a38a24b0998f9ed9f7edb0"
    inbox: "wiki/inbox/20261213-061600_astra63-w20_r16-universal-a5-artin_a516.md 4fa9d0f95a260275cb52dd785eb55ee9920ac7ec0e3b22274f2a3aae92dedc6c"
```
