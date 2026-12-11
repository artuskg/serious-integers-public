# The logarithmic lattice of every minimal elliptic curve over the dyadic field

**Theorem.** Let $K=\mathbf Q_2$, let $E/K$ carry its minimal Weierstrass differential, and mark the origin $O$ with pole allowance $mO$ in degree $m$. Tables 1 and 2 give $\alpha_2,b_2,b_3$ on every minimal additive equation, including equations with nonrational $2$-adic coefficients. Each row has an all-rank rational cover and a determining divisorial valuation. A normal proper model with a single vertical prime realizes the pointed logarithmic ring in every degree. The semistable profile is $(0,0,0)$.

The complete spectrum of $\alpha_2-(\alpha_{\rm st}+\mathrm{Sw}_2/12)$ is
$$
     \boxed{\{-1/3,-1/4,-1/6,-1/12,0,1/24,1/12,1/8\}}.
$$
The positive values occur on eight coefficient classes. On each of these, **every maximizing divisor** requires a quadratic augmentation on the rational Weierstrass abscissa. Four further classes require that augmentation and have zero excess. The potentially multiplicative additive families have excess $-1/6$ and $-1/3$.

The solver terminates on every nonsingular minimal input. The command-line input is exact rational data. Its Python interface also accepts five compatible residue oracles, each implementing `mod2(bits)`. An output certificate contains the finite input precision, change of variables, witnesses, pole inequalities, lower initial equations, multiplicity and vertical coefficient. A second command replays it. [Solver and replay](../checks/astra_w17_complete_dyadic_p2_check.py#L747)

## Gate C strength ledger

| Result | Logical arrow against the archive anchors | Foundational leverage |
|---|---|---|
| Tables 1 and 2 | Unconditional `ZFC =>` the complete fixed-field dyadic genus-one local benchmark for `OBL-Z1-LATTICE` | A coefficient cylinder fixes the logarithmic differential threshold and both principal-part weights. |
| All-rank upper certificate and graded lower basis | Unconditional `ZFC =>` a one-prime $D_{\log}$ in all degrees | The same divisorial filtration tests scalar tensors, marked poles and the full section algebra in the genus-one `GEOM-INTERFACE`. |
| Nonlinear-key test | Strictly positive excess `=>` necessary augmentation at every maximizer on this abscissa. The converse is refuted on four nonempty classes. | The residual double cover explains why identical Tate and conductor data can carry different logarithmic lattices. |
| All rational primes | This theorem plus the pinned odd-prime and semistable theorems `=>` the fixed-field scalar classification for minimal elliptic curves over every $\mathbf Q_p$. | Local differential normalization and Swan data put the wild correction on a common scale. |

The archive connection is to the rank-one logarithmic predicate and its pointed lattice. Global height inequalities and the extension-infimum have additional quantifiers. [Canonical Gate C ledger](../../STRENGTH_LEDGER.md) · [Odd-prime theorem](astra_w17_p3_wild_and_basechange_towers.md#L56) · [Semistable reduction and normalization](astra_w17_universal_cartesian_stable_slope.md#L48)

## 1. The full tables

Write $\nu=v_2(\Delta_{\min})$, $f=f_2$, $s=\alpha_{\rm st}=\min(\nu,3v_2(c_4))/12$, with $v_2(0)=+\infty$. For an additive fibre use $\mathrm{Sw}=f-2$. The stable formula follows by passing to a semistable equation, whose discriminant order is $0$ in the potentially good case and $-v(j)$ in the potentially multiplicative case. Ogg's formula is $f=\nu+1-\#\text{components}$. All component counts are geometric.

**Table 1.** Every row below is potentially good. The symbol $h$ denotes the weight of the monic quadratic key $H$ in §3. A dash selects the abscissa itself as the Gauss coordinate. In both tables $u=b_2, v=b_3$, and $(e,a_V)$ means $D_{\log}=\bar O-a_V\mathcal V$ with $\operatorname{ord}_{\mathcal V}(2)=e$.

| Kodaira | $\nu,f,\mathrm{Sw}$ | Coefficient class | $\alpha_2$ | $(u,v)$ | $h$ | $(e,a_V)$ | Excess |
|---|---|---|---:|---|---:|---|---:|
| II | 4,4,2 | II-m1 | 1/2 | $(1/2,1/2)$ | — | $(2,1)$ | 0 |
| II | 6,6,4 | II-p2 | 5/6 | $(2/3,1/2)$ | — | $(6,5)$ | 0 |
| II | 6,6,4 | II-qL | 7/8 | $(1/2,3/4)$ | 13/8 | $(8,7)$ | 1/24 |
| II | 7,7,5 | II-qH | 1 | $(1/2,3/4)$ | 7/4 | $(4,4)$ | 0 |
| III | 4,3,1 | III-m1 | 1/2 | $(1/2,1)$ | 3/2 | $(2,1)$ | 1/12 |
| III | 6,5,3 | III-l1 | 7/8 | $(1/2,5/4)$ | 17/8 | $(8,7)$ | 1/8 |
| III | 8,7,5 | III-m2 | 9/8 | $(1/2,5/4)$ | 19/8 | $(8,9)$ | 1/24 |
| III | 9,8,6 | III-deep | 5/4 | $(1/2,5/4)$ | 5/2 | $(4,5)$ | 0 |
| IV | 4,2,0 | IV | 1/3 | $(2/3,1)$ | — | $(3,1)$ | 0 |
| $I_0^*$ | 8,4,2 | I0-m2 | 5/6 | $(7/6,3/2)$ | — | $(6,5)$ | 0 |
| $I_0^*$ | 9,5,3 | I0-l1 | 1 | $(5/4,3/2)$ | — | $(4,4)$ | 0 |
| $I_0^*$ | 10,6,4 | I0-deep | 7/6 | $(4/3,3/2)$ | — | $(6,7)$ | 0 |
| $I_1^*$ | 8,3,1 | I1 | 3/4 | $(5/4,7/4)$ | — | $(4,3)$ | 0 |
| $I_2^*$ | 12,6,4 | I2-m3 | 11/8 | $(3/2,9/4)$ | 29/8 | $(8,11)$ | 1/24 |
| $I_2^*$ | 13,7,5 | I2-deep | 3/2 | $(3/2,9/4)$ | 15/4 | $(4,6)$ | 0 |
| $I_3^*$ | 12,5,3 | I3 | 5/4 | $(7/4,9/4)$ | — | $(4,5)$ | 0 |
| $\mathrm{IV}^*$ | 8,2,0 | IV* | 2/3 | $(4/3,2)$ | — | $(3,2)$ | 0 |
| $\mathrm{III}^*$ | 10,3,1 | IIIs-l1 | 1 | $(3/2,5/2)$ | 7/2 | $(2,2)$ | 1/12 |
| $\mathrm{III}^*$ | 12,5,3 | IIIs-m3 | 11/8 | $(3/2,11/4)$ | 33/8 | $(8,11)$ | 1/8 |
| $\mathrm{III}^*$ | 14,7,5 | IIIs-l2 | 13/8 | $(3/2,11/4)$ | 35/8 | $(8,13)$ | 1/24 |
| $\mathrm{III}^*$ | 15,8,6 | IIIs-deep | 7/4 | $(3/2,11/4)$ | 9/2 | $(4,7)$ | 0 |
| $\mathrm{II}^*$ | 11,3,1 | IIs-l1 | 1 | $(7/4,5/2)$ | — | $(4,4)$ | 0 |
| $\mathrm{II}^*$ | 12,4,2 | IIs-m3 | 7/6 | $(11/6,5/2)$ | — | $(6,7)$ | 0 |
| $\mathrm{II}^*$ | 14,6,4 | IIs-deep | 3/2 | $(2,5/2)$ | — | $(2,3)$ | 0 |

**Table 2.** The two remaining coefficient classes have linear keys. The index $j$ denotes the Kodaira symbol $I_j^*$. It is distinct from the elliptic $j$-invariant.

| Index and terminal coefficient | $\nu,f,\mathrm{Sw}$ | $\alpha_2,u,v$ | $(e,a_V)$ | Excess throughout the range |
|---|---|---|---|---|
| $j\ge2,\ v_2(l)=1$, star-l1 | $j+8,4,2$ | $1,3/2,2$ | $(2,2)$ | $0$ at 2, $-1/12$ at 3, $-1/6$ for $j\ge4$ |
| $j\ge4,\ v_2(l)\ge2$, star-deep | $j+10,6,4$ | $3/2,2,5/2$ | $(2,3)$ | $0,-1/12,-1/6,-1/4$ at $j=4,5,6,7$, then $-1/3$ for $j\ge8$ |

In Table 2 the first family has $v_2(c_4)=4$ and is potentially good through index 4. The second has $v_2(c_4)=6$ and is potentially good through index 8. Equality $v_2(j(E))=0$ belongs to the potentially good side. Thus potential multiplicativity begins at indices 5 and 9, respectively. Table 2 supplies the additional $I_2^*$ and $I_3^*$ rows with $\nu=10,11$. The full discriminant sets for II, III, III* and II* are respectively $\{4,6,7\},\{4,6,8,9\},\{10,12,14,15\},\{11,12,14\}$. In particular the $+1/12$ locus in III* is exactly $\nu=10$.

## 2. Exhaustion from Tate's algorithm

Work in a translated integral equation
$$
 z^2+(l d+m)z=d^3+n d^2+p d+q.
$$
Orders below are dyadic. An odd original $a_1$ gives unit $c_4$. With $a_1$ even, odd $a_3$ gives good reduction. In the additive case, translate the singular abscissa $r=a_4\bmod2$ and ordinate $t=r(1+a_2+a_4)+a_6\bmod2$, then shear by the parity of the new quadratic coefficient. All five coefficients are even. Tate's first three tests now read $v(q)=1$ for II, then $v(p)=1$ for III, then $v(m)=1$ for IV. Indeed, once $4\mid q$, the III test on $b_8\bmod8$ is precisely $p^2\bmod8$. At the IV step $b_6=m^2+4q$.

Otherwise $4\mid m,p,q$. Translate the ordinate by $2((q/4)\bmod2)$ to make $8\mid q$. The residual cubic is $X^3+(n/2)X^2+(p/4)X+q/8$. Translate the abscissa by twice the root of its derivative over $\mathbf F_2$, namely $2((p/4)\bmod2)$. Now $8\mid p$. If $q/8$ is odd the residual cubic is squarefree and gives $I_0^*$. Otherwise $v(n)=1$ is the double-root branch, and $4\mid n$ is the triple-root branch. On the triple branch $v(m)=2$ gives IV*. Otherwise an ordinate shift by $4((q/16)\bmod2)$ makes $32\mid q$. Now $v(p)=3$ gives III*, $v(q)=5$ gives II* when $16\mid p$, and the remaining model scales down by 2. These are the standard terminal tests of Tate's algorithm. [Tate reduction in the verifier](../checks/astra_w17_complete_dyadic_p2_check.py#L53)

On the double branch $v(n)=1$. The following are the **terminal** thresholds, with lower bounds on all entries not required to be exact.

| Terminal index | $v(m)$ | $v(p)$ | $v(q)$ |
|---|---:|---:|---:|
| $2k+1,\ k\ge0$ | $=k+2$ | $\ge k+3$ | $\ge2k+4$ |
| $2k+2,\ k\ge0$ | $\ge k+3$ | $=k+3$ | $\ge2k+5$ |

If the odd step continues, set $t=2^{k+2}((q/2^{2k+4})\bmod2)$. The term $t^2$ removes the lowest remaining bit of $q$, with $mt$ more divisible. If the even step continues, set $r=2^{k+2}((q/2^{2k+5})\bmod2)$. Now $nr^2$ removes the bit, with $pr,r^3$ more divisible. The new $m,p,q$ meet the next row's lower bounds. This starts at $k=0$. Increasing divisibility of all three coefficients forces increasing divisibility of the discriminant, so a nonsingular equation exits. More explicitly the bounds already give $v(\Delta)\ge 2k+1$ or $2k+2$ at the respective step. Translating a terminal model back preserves its Tate classification. Each row contains independent unit and nonunit coefficient balls and is nonempty.

For II, III, III* and II*, apply an abscissa shift $r\equiv-n/3\pmod {64}$ to make $64\mid n$. The shift is divisible by 2 on the first two classes and by 4 on the starred classes. Substitution in all five coefficients preserves the terminal conditions. For clarity the following are the **only secondary choices** required after that shift or the double-root loop. A shear $s$ and shift $t$ mean old $z=\text{new }z+s d+t$.

| Terminal conditions in the current chart | Change | Selector for Table 1 or 2 |
|---|---|---|
| II | For $4\mid m, v(p)=1$ shear by 1. | $v(m)=1$ selects m1. For $4\mid m$, the unshifted $4\mid p$ case selects p2. On the sheared branch $v(l)=1$ selects qL, otherwise qH. |
| III | For $4\mid m$, shift by $2((q/4)\bmod2)$. | First $v(m)=1$, then $v(l)=1$, then $v(m)=2$, then deep, using the final frame. |
| IV, IV* | Use the terminal frame. | The Tate symbol selects the row. |
| $I_0^*$ | Use the translated critical abscissa above. | First $v(m)=2$, then $v(l)=1$, then deep. |
| $I_1^*,I_2^*,I_3^*,I_{\ge4}^*$ | At $I_2^*$ only, if $4\mid l$, shift the ordinate by 4. | Index 1 has its own row. For index at least 2 use star-l1 if $v(l)=1$. Otherwise index 2 splits by $v(m)=3$ after the shift, index 3 has its own row, and index at least 4 selects star-deep. |
| III* | For $4\mid l$, shear by $2((q/32)\bmod2)$. | First $v(l)=1$, then $v(m)=3$, then $v(l)=2$, then deep, in the final frame. |
| II* | Use the depressed frame. | First $v(l)=1$, then $v(m)=3$, then deep. |

The program partitions these terminal equations by just the selector bits. Each of its 69 boxes carries five **independent formal tails**. The public solver's Tate routine runs on those polynomials. A branch may read a residue only when every nonconstant coefficient vanishes at its modulus. Comparing the complete output polynomials then proves membership in exactly one of the 26 proof classes. Each class occurs. Counting free bits gives **6,242,659,802,808,320 normalized chart presentations modulo 4096**, summed over the bounded terminal charts through index 9. The count concerns coordinate presentations. A single curve can admit many presentations. The parity induction handles arbitrarily long double-root chains, where no fixed modulus could determine every possible index. [Symbolic selector scan](../checks/astra_w17_complete_dyadic_p2_check.py#L675)

For the bounded discriminants the verifier expands $\Delta,c_4$ by the binomial theorem on each coefficient ball. If a constant coefficient has order strictly below every variable coefficient, it fixes the order on the whole ball. A remainder condition $v(q-np/9)\ge j_0$ is encoded by $q=np+2^{j_0}W$, since $v((1-1/9)np)\ge j_0$ in those rows. Computing $c_4$ modulo $2^{\lceil\nu/3\rceil}$ already determines $12s$. The 38 resulting discriminant boxes give every displayed pair $(\nu,12s)$ through index 9. [Discriminant arithmetic](../checks/astra_w17_complete_dyadic_p2_check.py#L496)

For every index at least 4 put $b_2=l^2+4n, b_4=lm+2p, b_6=m^2+4q$ in the **usual Weierstrass invariant notation** in this paragraph. Then $v(b_2)=2$ or 3 according as $v(l)=1$ or $v(l)\ge2$. On the odd terminal branch $n m^2$ uniquely leads $b_8$, giving order $2k+5$. On the even branch $-p^2$ uniquely leads, giving order $2k+6$. In $\Delta=-b_2^2 b_8-8b_4^3-27b_6^2+9b_2b_4b_6$ the first term uniquely leads. Indeed on the odd branch $v(b_6)=2k+4, v(b_4)\ge k+\min(v(l)+2,4)$ and $k\ge2$. On the even branch $v(b_6)\ge2k+6, v(b_4)\ge k+4$ and $k\ge1$. The same bounds give $v(c_4)=2v(b_2)$. This proves the two formulas of Table 2 for the entire tail. [Unbounded affine comparisons](../checks/astra_w17_complete_dyadic_p2_check.py#L554)

## 3. Finite upper certificates in every ordered value group

Let $D$ be given by $df=(Df)\omega_{\min}$. For any extension valuation $w$ of the dyadic place, express comparisons in the divisible hull of its group, with the constant 1 in an affine expression standing for $w(2)>0$. Let $R$ be the minimum of the rates $w(Dg/g)$ for the functions in the finite cover. For degree $m$ and coefficient $f$, the log predicate asks for a witness with $m\,w(Dg/g)\le w(f)$. A finite sum in the valuation ideal is governed by a summand of least value. This is the fixed-field, one-dimensional predicate used in the pinned logarithmic-lattice calculation. [Logarithmic ideal and pole tests](astra_w17_maclane_alpha2_solver.md#L23)

In the Tate frame use the following rational functions.
$$
\begin{aligned}
 U&=Dd=2z+ld+m,& V&=Dz=3d^2+2nd+p-lz,\\
 H&=d^2+(2nd+p)/3,& DH&=2(d+n/3)U,\\
 DU&=lU+2V,& DV&=(6d+2n)U-lV .
\end{aligned}
$$
The cover is $\{d,z,U,V\}$, augmented by $H$ on the 12 quadratic classes. In particular $U,V$ denote functions on the curve. The vertical prime will be denoted by $\mathcal V$. For $\xi=DU/U,\ \eta=DV/V$ the identity
$$
              l^2+4n+12d=\xi\eta+l(\xi-\eta)                                    \tag{1}
$$
bounds the rate even where the original two derivatives cancel. If both rates exceed $r$, the left side has value strictly greater than $\min(2r,v(l)+r)$. A lower bound for $v(l)$ suffices in this test. In the quadratic classes there is a second expression for the cubic side,
$$
 d^3+nd^2+pd+q=(d+n/3)H+K d+J,\qquad
 K=2(3p-n^2)/9,\quad J=q-np/9 .                                                 \tag{2}
$$
The secondary shears and shifts are chosen so that (2) retains the cancellation in the constant term. Using only the five coefficient orders and discarding $J$ would lose that information.

The critical orders in (2) can be read directly from the final coefficients. In the following list $k=v_2(p)$, and an inequality permits a zero coefficient.

| Quadratic classes | $k$ | $v_2(n)$ | $v_2(K)$ | $v_2(J)$ |
|---|---:|---:|---:|---:|
| II-qL, II-qH | 1 | 0 | 1 | $\ge2$ |
| III-m1 | 1 | $\ge6$ | 2 | $\ge2$ |
| Other III | 1 | $\ge6$ | 2 | $\ge3$ |
| I2-m3, I2-deep | 3 | 1 | 3 | $\ge5$ |
| IIIs-l1 | 3 | $\ge6$ | 4 | $\ge5$ |
| Other III* | 3 | $\ge2$ | 4 | $\ge6$ |

For instance, on the last branch with $v_2(q)=5$, the shear by 2 gives $v_2(n)=2$ and preserves $v_2(p)=3$. The two terms in $9q-np$ then have the same nonzero initial coefficient in $\mathbf F_2$, proving $v_2(J)\ge6$. Without that shear, a square constant in the first graded extension would hide the second extension. [All coefficient orders](../checks/astra_w17_complete_dyadic_p2_check.py#L151)

Here is the finite all-rank proof. Put $a=w(d), b=w(z), c=w(H)$. The simultaneous assertions checked on each row with table values $(\alpha,u,v,h)$ are
$$
 R\le\alpha,\quad 2R-w(d)\le 2\alpha-u,\quad
 3R-w(z)\le 3\alpha-v,\quad 4R-w(H)\le4\alpha-h .                              \tag{3}
$$
Use the last inequality on quadratic rows. Test a violation by setting $r$ to the corresponding one of $\alpha,\ \alpha+(a-u)/2,\ \alpha+(b-v)/3,\ \alpha+(c-h)/4$ and assuming $R>r$.

* In a polynomial identity of value zero as a field element, each exact term must have another term of value at most its own. It suffices to use the other terms' lower bounds. In a bound $w(P)>t$, an exact term must exceed $t$ or some other term must have lower bound at most its value. These are disjunctions of rational affine half-planes. A coefficient of order at least $k$ may vanish, so it supplies only a lower bound. Equalities at an endpoint are retained.
* Apply these rules to the curve equation, $U,V$, the product formula for $DH$, (1), and the curve equation with (2) substituted. For (1) the two thresholds are alternatives because its bound is their minimum. On linear rows only $a,b$ vary. On quadratic rows write $k=v_2(p)=2u$, which is odd, and note $1+v_2(n)>u$. The three faces are $(a<u,c=2a)$, $(a>u,c=2u)$ and $(a=u,c\ge2u)$. This leaves two variables on each face. The valuations of actual functions satisfy every applicable disjunction.
* For every conjunction obtained by choosing a half-plane from each disjunction, eliminate $b$ by pairing its lower and upper bounds. Positive integer combinations retain strictness when either contributing bound is strict. In the remaining variable compare the endpoints, including their strictness bits. Every conjunction is infeasible for each objective in (3). This is **186** verified face/objective exclusions. The same elimination is valid in any divisible ordered group. In particular there is no restriction on relative rank or on cofinality of $w(2)$.

The half-planes are generated from the displayed identities and the exact/lower coefficient orders. The short Fourier–Motzkin routine uses rational and integer arithmetic. Its infeasibility result is sufficient even where the half-planes overestimate the true set of valuations. [Exact half-plane feasibility](../checks/astra_w17_complete_dyadic_p2_check.py#L235) · [All generated objectives and faces](../checks/astra_w17_complete_dyadic_p2_check.py#L309)

For example consider **the entire $I_2^*$ class at $\nu=12$**. After the ordinate shift its coefficient orders are $(\ge2,1,3,3,4)$ with $v(K)=3,\ v(J)\ge5$. The critical abscissa value is $3/2$. At $w(H)=29/8$ the term $Kd$ in (2) has value $9/2$, strictly below the other terms, hence $b=9/4$. The term $m$ leads $U$ at value 3, $3H$ leads $V$ at $29/8$, and $n/3$ leads $d+n/3$ at 1. Thus the three logarithmic gains of $d,z,H$ are $3/2,11/8,11/8$. Equation (3) certifies the four global bounds $11/8,5/4,15/8,15/8$ respectively. This gives positive excess on a starred double-root branch and illustrates the need to control the key's own pole cost.

## 4. A lower divisor that tests every rational function

On a linear row give $T=d$ the Gauss weight $u$. Its graded fraction field is $\mathbf F_2(P,X)$ with independent $P=\operatorname{in}(2)$ and $X=\operatorname{in}(d)$, regardless of the rational denominator of $u$. On a quadratic row instead give $T=H$ Gauss weight $h>k=v_2(p)$ and use $X=\operatorname{in}(H)$. The relation defining $H$ forces $w(d)=k/2$. Its first initial equation is $\operatorname{in}(d)^2=P^k$. Odd $k$ makes this polynomial irreducible over $\mathbf F_2(P,X)$. The graded fraction field after the first step is $\mathbf F_2(S,X)$ with $P=S^2$ and $\operatorname{in}(d)=S^k$.

In either case keep the terms of weight $v$ in $ld+m$ and weight $2v$ in the right side of the equation. For the quadratic case use (2). These give polynomials $L_0,F_0$ in the two independent initial variables. The second initial polynomial is
$$
                           Z^2+L_0Z+F_0 .                                          \tag{4}
$$
On every row the term weights are at least the indicated thresholds and (4) is irreducible, even after allowing every optional leading coefficient at a lower-bound equality. There are only three forms of this check. A single nonsquare monomial has nontrivial parity in at least one exponent. A nonzero linear coefficient occurs in the two tame rows, with an odd cubic pole in $X$ after division by its square. It also occurs on III-m1 and IIIs-l1, with a simple pole in $X$ after division by its square. An Artin–Schreier difference has even order at any pole.

For an independent mechanical test, any rational root of (4) is integral over the UFD $\mathbf F_2[P,X]$ (or $\mathbf F_2[S,X]$), hence polynomial. Its degree in each variable is bounded by the larger of the degree of $L_0$ and half the degree of $F_0$ in that variable. The map $Z\mapsto Z^2+L_0Z$ is linear over $\mathbf F_2$ on this finite monomial space. Binary elimination rejects $F_0$ in every case. For the $I_2^*$ example above, (4) is $Z^2+S^9$. [Initial polynomials and exact factor test](../checks/astra_w17_complete_dyadic_p2_check.py#L368)

For any prolongation, the quadratic equation forces the stated ordinate weight. A smaller value leaves $z^2$ uniquely least and a larger one leaves the nonzero initial right side uniquely least. Initial irreducibility gives a valuation basis $1,z$ over $K(d)$ on the linear rows, and $1,d,z,dz$ over $K(H)$ on the quadratic rows. Indeed canceling a sum of terms of equal least weight would give a linear dependence of these initials. The field degrees are 2 and 4 since the Weierstrass double cover has degree two and $H$ is monic quadratic in $d$. Thus these bases exhaust the field degrees. Their minimum rule determines the value of every rational function and proves uniqueness of the prolongation.

On that valuation the generator gains for $d,z$ are bounded below by
$$
\begin{aligned}
 L_d-u,\qquad L_d&=\min(1+v,v_2(l)+u,v_2(m)),\\
 L_z-v,\qquad L_z&=\min(2u,1+v_2(n)+u,v_2(p),v_2(l)+v)
\end{aligned}
$$
on linear rows. On quadratic rows use $L_z=\min(h,v_2(l)+v)$ and add $1+\min(u,v_2(n))+L_d-h$ for $H$. All of these bounds are at least $\alpha$. Gauss differentiation gives $w(A'(T))\ge w(A(T))-w(T)$ for rational $A$. Applying Leibniz in the valuation basis, then the quotient rule, proves $w(Dg/g)\ge\alpha$ for **every** nonzero rational $g$ (zero derivative has infinite value). Equation (3) attains the reverse bound. The residue has transcendence degree one, so the restriction is divisorial. [Generator gains and multiplicities](../checks/astra_w17_complete_dyadic_p2_check.py#L413)

## 5. The normal model, the entire ring and the quadratic criterion

Write the Gauss weight of $T$ in lowest terms as $A/B$. Normalize $\mathbf P^1_{\mathbf Z_2}$ with coordinate $T^B/2^A$ in $K(E)$. Excellence gives a finite normalization and hence a proper normal model. The special-fibre generic valuation on the base has a unique extension to $K(T)$: the value group index $B$ already accounts for the entire degree, and this extension is Gauss on $T$. The unique extension just proved gives exactly one vertical prime $\mathcal V$. Its multiplicity is the least common denominator of $u,v$ and the Gauss weight of $T$, by the minimum rule for the spanning basis. The tests verify $a_V=e\alpha\in\mathbf Z$.

The ring of functions regular off $O$ has the monomial basis $T^k d^i z^j$ for $k\ge0,\ j=0,1$, taking $i=0$ in the linear case and $i=0,1$ in the quadratic case. This follows by monic division. The pole orders of $1,d,z,dz$ on a quadratic row are $0,2,3,5$, distinct modulo 4. The two linear basis elements have distinct orders modulo 2. Consequently a pole budget cuts out precisely the monomials of pole order at most $m$. The lower valuation is the minimum of their individual coefficient weights, including ties. A monomial of lower weight $b$ has integral coefficient factor $2^{\lceil m\alpha-b\rceil}$. Adding lower pole terms cannot improve the weights $u,v$ of monic principal parts, by that same independence.

For sufficiency at an arbitrary valuation, add the generator inequalities (3) for the factors and fill any unused pole budget with $R\le\alpha$. Every one of these scaled basis monomials then has value at least $mR$. The same is true for a sum, and some witness in the finite cover attains $R$. Necessity follows at $\mathcal V$. Trivializing by the minimal differential therefore identifies the lattices in every degree, including degree zero.
$$
 R_{\log}=\bigoplus_{m\ge0}H^0\!\left(\mathcal X,
        \mathcal O_{\mathcal X}\!\left(m(\bar O-e\alpha\mathcal V)\right)\right)\omega_{\min}^{m}.
$$
Here $\mathcal O(mD)$ is the divisorial sheaf of a Weil divisor. Other maximizing valuations can impose redundant inequalities.

At good or multiplicative reduction use the original minimal Weierstrass model. Its geometrically integral special cubic gives one generic DVR with uniformizer 2. The integral derivation preserves this DVR and kills 2. The ordinary pole basis $d^iz^j$, $j=0,1$, remains independent on reduction. At integral smooth centres one of $U,V$ is a unit, so $d$ or $z$ gives rate at most zero. At a node the matrix of $DU,DV$ is invertible there, since its determinant is the negative of the tangent discriminant. At infinity the parameter $-d/z$ has unit derivative and accounts for the entire pole budget. This proves both inequalities on the semistable row and $D_{\log}=\bar O$. [Semistable pole proof](astra_w17_wild_mason_and_frey_rival3p.md#L141) · [Node and infinity calculation](astra_w17_universal_cartesian_stable_slope.md#L64)

**Which maximizers need the quadratic?** On each of the 12 quadratic rows repeat the scalar feasibility test with $R\ge\alpha$, using non-strict derivative thresholds. The three excluded faces are $a<u$, $a>u$, and $a=u,\ c=2u$. All **36** exclusions hold. Every maximizing divisorial valuation therefore has $w(d)=k/2$ and $w(H)>k$. In the Gauss valuation on $d$, an indeterminate of weight $k/2$, the two least terms in $H$ cannot cancel. Translating by any element of $K$ cannot produce the exceptional weight either. A centre of smaller value is too far away and a centre of larger value leaves the same Gauss disc. A centre of value $k/2$ is impossible in $K$. This proves genuine necessity on the Weierstrass abscissa, even when a different determining divisor is chosen. On each linear row the model already provides a linear determining valuation.

Comparing Tables 1 and 2 proves the stated spectrum and classifies both directions of the proposed criterion. The four zero-excess nonlinear classes are II-qH, III-deep, I2-deep and IIIs-deep. In particular, the original unsealed table itself already gave two counterexamples to sufficiency in its rows 2 and 4. All negative classes admit linear determining valuations. [Original sixteen tables](astra_w17_maclane_alpha2_solver.md#L114)

## 6. Termination, replay and scientific scope

For exact rationals the solver first rejects a singular equation. For a compatible residue oracle, start with eight bits and double the precision until $\nu+8$ bits are available with detected finite discriminant order $\nu$. Polynomial congruence makes this order final. At every binary Tate step the selector is known at this precision. The two double-loop denominators have exponents $2k+4$ or $2k+5$, at most the current index plus 3. The depression needs six bits. The final finite masks, including $K,J$, need at most six further low bits. Translating by the recorded integers preserves congruences. Once the terminal frame is known, the proof checks depend on its class alone. Every nonsingular input has finite $\nu$, and the loop has the finite bound proved in §2. Arbitrary precision and finite-tape input are reconciled by the residue interface. Determining whether a completely unrestricted oracle represents an exactly singular equation is a different decision problem.

~~~sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_complete_dyadic_p2_check.py --selftest --cylinders
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_complete_dyadic_p2_check.py a1 a2 a3 a4 a6
uv run --offline --with sympy python3 -B attacks/checks/astra_w17_complete_dyadic_p2_check.py --verify-certificate certificate.json
~~~

The first command verifies the universal classes, including changes that remove the quadratic witness, raise or lower the slope, alter a pole weight, split an initial quadratic, or falsify the vertical coefficient. Interface controls include an odd-denominator translation, an opaque nonrational oracle, both semistable types, and translated double-root chains through index 400. The second command takes five coefficient values in the indicated order. Replay can also read its JSON directly from standard input with the file argument `-`.

## List B — High-impact load-bearing claims

1. The Tate terminal covers, the binary recursion for every star index and the formal selector boxes exhaust all minimal additive equations over $\mathbf Z_2$. Every class in the tables is realized.
2. The rational derivative matrix (1), the quadratic remainder (2) and exact half-plane elimination prove all four pole and scalar inequalities wherever applicable, including ties in arbitrary ordered groups.
3. The two initial quadratic steps, Gauss differentiation and the explicit valuation bases prove the matching lower bound for every rational witness. Normalization then yields the same one-prime section ring in every degree.
4. The eight-element signed spectrum is exact. Positive excess forces a genuine quadratic key at every maximizer on the Weierstrass abscissa. Four nonlinear classes have zero excess.
5. The coefficient-only implementation terminates on the promised domain. All 16 published unsealed rows agree in Kodaira type, discriminant order, conductor, Swan conductor, scalar slope, both pole weights, multiplicity and vertical coefficient.

## List A — Technical uncertainties and remaining open cases

* **Remaining dyadic cylinders: none.** The finite masks and the two affine tail formulas include all minimal additive curves. The source theorem is a paper proof with a finite executable certificate. Independent kernel replay of this new theorem is pending.
* The classification determines a sufficient one-prime model on each row. A catalogue of every redundant maximizing valuation is outside the theorem.
* The sealed evaluation remains pending. A general strength-ledger read exposed the holdout identities during this run. Neither curve was supplied to the solver, evaluated, used as a fixture, or scored. The class proof and scans operate on formal coefficient cylinders. The solver can be fixed by the digest below for a fresh independent blind scoring run.

## Verification receipts

The research pin is `7f5ff3cf0b8e8aed4f1418116b0a9c2639bf4206`. The 346,624-byte archive matched SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and contains 41 regular members totaling 314,896 bytes. The concurrent checkout advanced during the calculation. A path-limited Git comparison confirmed the archive, cited predecessor research, predecessor solver and wiki tools matched the research pin. All new results here are arithmetic or paper proofs.

| Executed operation | Result | Time |
|---|---|---:|
| Full verifier with `--selftest` | Exit 0, including 14 mutation/negative controls and 11 interface controls | 4.48 s wall |
| Symbolic Tate input and selector scan | 24 entry checks and 69 symbolic selector boxes | 17,505,875 + 196,477,416 ns |
| All-rank and lower-divisor tests | 186 upper exclusions, 36 additional strict-maximizer exclusions, 26 Gauss towers | 3,389,366,500 ns |
| Discriminant scan and tail | 38 bounded discriminant boxes, 28 strict affine tail comparisons | 47,993,750 + 24,917 ns |
| Unsealed benchmark comparison | 16/16 matched all nine published fields | 791,790,083 ns |

The verifier is **36,358 bytes, 929 lines**, SHA-256 `bf1a7c18d6a9492e5eb099c76c445a8b415f655f606926f8e5b063554d71510e`. The deterministic certificate-data digest is `4e7fee4d8178e51d3f29fdcd5a5ce8378eb974ef8dc9f9f1c2a96e152c664138`. The executable is self-contained apart from Python, SymPy and the sealed input archive. [Verifier](../checks/astra_w17_complete_dyadic_p2_check.py)
