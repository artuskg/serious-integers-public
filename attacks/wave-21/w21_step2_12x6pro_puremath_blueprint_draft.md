# Wave 21 · Step 2 · Twelve questions on the arithmetic of the integers

## 2. Pure mathematics portfolio · W21-D13 through W21-D24

**Objective.** Die Entdeckung der gemeinsamen zugrunde liegenden Theorie der Integer. Work backwards from the exact conclusions. Can a comparison between two integral structures retain a specified primitive vector, its signed local contributions and an explicit global loss as the rank grows? Test the question independently in heights, signs and counting. A result on a restricted class must say exactly what varies. The numbering below uses alphabetical archive order. The earlier analytic shorthand “03/10” means Artin and Dedekind, here **04/10**. The literal **03** has its own relative abc question.

**Allocation.** Twelve proposed 6 Pro problems. In the existing cyclic order, A takes D13, D16, D19, D22, B takes D14, D17, D20, D23, C takes D15, D18, D21, D24. Each would then have four earlier and four new 6 Pro problems plus four 5.6-Pro scouts, or 12/12. The design spreads the four independent experiments on heights and the three counting or sign problems. It requires no answers from concurrent slots. First priority is D13. Use D14 as a separate transport experiment even if D13 fails at its smaller cutoff. Even if the two polynomial bijection applications are independently settled, an effective small normal would still feed the chains for 15, 18 and 32.

### LOAD-BEARING PROVED

[theorem | independent_audit | class]. Calibrate on three elementary identities. For an integral relation on the labelled words of $(a,b)^{\otimes k}$, $k\ge1$, with value $1$, the two end coefficients are $a^{-k}\bmod b$ and $b^{-k}\bmod a$ for coprime positive $a,b$. For a meromorphic function of integral order $z$ the value after removable extension of $(s-s_0)^j L^{(j)}/(j!L)$ at $s_0$ is $\binom zj$, by factoring out the vanishing power. For a torsion group, rank zero and radius zero make $B(\lfloor\sqrt{BT}\rfloor+1)^r=B$. These elementary facts fix the data that can be lost in transport.

### HUNCHES & UNEXPLORED BRIDGES

[conjecture | unchecked | universal]. An arithmetic intersection pairing with integral primitive classes, functorial transfer and effective adjunction might explain why so many losses arise when rank varies. Treat rank-uniform effectivity as a testable diagnosis. A signature or a positive quadratic form alone does not supply a signed order, a primitive representative, or a uniform constant.

### FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | independent_audit | class]. A field-independent sum-product axiom on all global fields fails already on constants in $\mathbb F_q(t)$. Take $A=C=\mathbb F_q^\times$, $B=\mathbb F_q$, $N=q$ and $n=1$. Both outputs have size at most $q$ and both required lower thresholds exceed $q$ for large $q$. The all-constants example also defeats the many-fold bound with a constant independent of $q$. This rules out the indicated uniform transfer only.

### CONDITIONAL / PARTIAL / NUMERIC

All twelve questions are open research tasks [conjecture | unchecked | class]. A proposed prior reduction is a lemma to justify or state as an assumption. Each question names its first promotion test.

### DO-NOT-REDO & KILL CRITERIA

Each question specifies one or more tests. A counterexample to a proposed intermediate estimate retires only that estimate. Give a quantified theorem with proof, a concrete obstruction with the weakest surviving variant, or the exact unpaid inequality. Separate finite examples, external theorems and new proofs.

Throughout $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$. Write $a_0(n)=n+1$, $a_{j+1}(0)=a_j(1)$, $a_{j+1}(n+1)=a_j(a_{j+1}(n))$. Heights are absolute logarithmic unless marked relative. Write $\delta_F=\log|\operatorname{disc}F|/[F:\mathbb Q]$, $N v$ for ideal norm, and use natural logarithms except where a base is shown.

### W21-D13 · The first nonsplit circuit at the small-normal price

**18 EffectiveSubspace → 15, 22, 23, 32.** Test a direct integral determinant construction at the most connected single input. A relation of small height is the object to retain.

**Question.** Let $K$ have degree $d$, $r\ge2$, $n\ge0$, and let $L_1,\ldots,L_R$ be rows of length $r$ over $K$. At every infinite place and every $v$ in a finite set $S$ choose an ordered basis $L_{vi}$ from these rows. Use sup norms on vectors, ordinary real or complex modulus with weight $d_v=1,2$ and $|\pi_v|_v=(Nv)^{-1}$ with weight one at finite places. Set
\[
 h(x)=d^{-1}\sum_v d_v\log\|x\|_v,\quad H=\max_j h(1,L_j),\quad
 \Lambda=1+H+\log|\operatorname{disc}K|+\sum_{v\in S}\log Nv,
\]
\[
 B=2^{(16(r+R+1))^{3r+70}(d+1)^7(n+1)^6
           (1+\lfloor\log_2((d+1)(n+1))\rfloor)^7}.
\]
For $0\ne x\in K^r$ with $h(x)>B\Lambda$ and
\[
 \prod_{v\mid\infty\ {\rm or}\ v\in S}\prod_i
 (|L_{vi}x|_v/\|x\|_v)^{d_v}
 \le \exp(-(r+1/(n+1))d h(x)),
\]
produce $0\ne y\in K^r$ with $yx=0$ and $h(y)\le 4^r(r+1)^2(1+H)$. First attack $r=3$ when all local bases come from $X,Y,X+Y,Z$ up to one common invertible change of variables and row scalings, with each of the first three lines occurring first somewhere. Then allow one arbitrary minimal linear dependence in a spanning list and aim for general frames. On a chosen circuit, use truncated Witt coordinates (slot $j$ costs degree $p^j$ and energy $jp^j$) or an equally explicit determinant. Exhibit input, auxiliary space, vanishing conditions, coefficient loss before selecting a prime, and the final linear extraction. Price every projected leaf separately. If a construction loses a bounded multiple of $\Lambda$, specify it and the slack in $B$.

**Kill.** If any coefficient of $\log|\operatorname{disc}K|$, $\sum\log Nv$, $n$ or $h(x)$ remains in the normal bound, stop that extraction. A cell containing only a high vector, a subspace count or a bound on the entrance height alone cannot certify the normal. Check that a claimed nonsplit flag actually occurs on a nonzero $K$-point. The three first lines above cannot be in one basis. Require signed local sums and cleared denominators.

**Difference from D08.** D08 sought a general flag reduction. This asks for a priced determinant on a concrete minimal dependence, with no common eigenbasis or free estimate for exceptional planes.

### W21-D14 · Transport of one marked relation through number-field Witt coordinates

**18, 21, 17, 33, 34.** Supply the arithmetic transport step for D13, D15–D17 and identify exactly which budgets it meets. This is also a test of whether taking tensor powers preserves the marked integral source.

**Question.** For $m\in\{2,3\}$, $u\ge 2^{64}$ a power of two, put $s=8$, $E=u^8$, $A=u^{12}$, $L=u^{2^{26}}$, and let $R\ge L$ be a power of two. Put $c=R^{-10}$, $B=R^{10^9}$, $J=2^{B^5}$, $X=J^{20} B$, $H>2^{X^3}$. For integral $a_i\ne0$ in a number field $K$ of degree $d\le u$ impose $\log\max_\sigma(1,|\sigma a_i|)\le H$, $\log|\operatorname{disc} K|\le e^{-401X}H$. Use $F=X_1+X_2+X_3$ in three variables, or a primitive separable integral binary form of degree $1$ to $u$, nonzero at $(1,0)$, of log coefficient house at most $e^{-401X}H$. Suppose $F(a)\ne0$. For integral ideals write $\ell(I)=d^{-1}\log N I$, $\ell(z)=\ell((z))$ and $\gcd(I,J)=I+J$. Require
\[
 I_i^E\mid(a_i),\quad E\ell(I_i)\ge\ell(a_i)-u^{-6}H,\qquad
 I_*^E\mid(F(a)),\quad H/(4u)\le E\ell(I_*)\le H,
\]
and $\ell(\gcd(I_i^E,I_j^E))\le u^{-50}H$ for distinct marks, including $*$, also $\ell(\gcd((a_2),I_*^E))\le u^{-50}H$ in the binary case. Does there exist a nonzero homogeneous polynomial of positive degree at most $L$ with coefficients in $\mathcal O_K$ vanishing at $a$ with log coefficient house $\le4cH$? Test unit-heavy examples first. If this fails, replace $\ell(a_i)$ by the normalized archimedean positive part and prove the repaired statement with explicit dependence on $d$.

Construct a scalar polynomial in length-eight Witt variables using the degree and energy of D13, degree per variable in $[(1-u^{-4})A p^7,A p^7]$ and minimum marked degree $u^{-2}A p^7$ in every root coordinate of $F$. Derive the characteristic-zero relation via elimination, Taylor pairing, simultaneous reduction at the places above $p$ and an integral lift of the specified target. Fix all labels and helper coordinates before the auxiliary prime, or bound their choice uniformly. As calibration, for coprime $1\le a<b$, $k\ge6$, $2|t|\le ab^{k-1}$ the rational labelled-word sup norm has secondary cost at most $\lceil(b-1)/(2k)\rceil$ in addition to the maximum of the two least absolute endpoint residues for $t$. Test $\alpha=2(1+\sqrt2)^N,\ \beta=3$ in $\mathbb Z[\sqrt2]$ where balancing one real place costs the other.

**Kill.** If the proof uses ideal divisibility as a small generator, copies integral labels as scalars in arbitrary residue fields, chooses a rank after the collision, ignores the other archimedean embeddings or divides a marked lift by a nonunit, reject the step. Tensoring one functional gives an upper bound only. The displayed entrance cost already exceeds the general D13 budget. Quantify compression before claiming transfer.

**Difference from D07–D09.** The new problem is the simultaneous ideal and unit version of a one-target obstruction, with a falsifiable house bound and a local-to-global rank test. It is independent of a curve reduction or a last rational bin.

### W21-D15 · A second relation on a diagonal surface

**21 FourTermEquation.** Test whether a low-cost relation can reduce dimension without losing the coefficient of the input height.

**Question.** Let $F$ be a number field of degree $d$, $N\ge7$, $N\ne8$, $c_i\in F^\times$, $x_i\in F$, $\sum_{i=0}^3 c_i x_i^N=0$, and no sum of two distinct terms zero. Write $h_F=d h$ for projective relative height and $S=\{v:\operatorname{ord}_v c_i\ne0\text{ for some }i\}$. Prove
\[
 N h_F(x)\le h_F((c_i^{-1})_i)+a_{13}(28)\sum_{v\in S}\log Nv+
 a_{13}(d+29)(1+\log|\operatorname{disc}F|).
\]
Begin at $N=7$. Construct a second equation outside the diagonal ideal for a hypothetical violation by imposing three coordinate jet conditions and a fourth condition on their sum, then bound the common curves and all exceptional points. Give the required dimensions and the paid descent of each component. If only large $N$ works, isolate the minimum exponent allowed by the volume calculation. A single zero coordinate is permitted and requires a separate reduction. State explicitly how exponents below $u^8$ enter if using D14.

**Kill.** If the extra equation is a multiple of the input, if a positive-dimensional component is silently removed as a line, if new unramified primes are charged to $S$, or if an $O(h_F(c))$ replaces the displayed inverse-vector term, stop. Test nearly perfect powers $t^7+2$ and nonzero pair sums after every projection. Divisibility at high powers is not automatic at seven.

**Difference from D07/D08.** Here the first unpaid object is an independent equation on the actual four-term surface, with a separate low-exponent volume test. Neither a binary curve nor a plane-count result supplies it.

### W21-D16 · From moduli contacts to a plane equation over the ground field

**17 EffectiveShafarevich, with 18 and 05 as inputs to test.** Retain a field of definition and bound the sum of the individual coefficient heights. Test the passage from geometric existence to arithmetic output.

**Question.** For every smooth projective geometrically integral $C/F$ of genus $g\ge2$ over a number field of degree $d$, with good reduction outside a finite set $S$, produce $z_1,z_2\in F(C)$ generating this field over $F$ and an irreducible $G\in F[X,Y]$ vanishing on them such that
\[
 \deg G\le8g-8,\qquad
 \sum_{m\in\operatorname{supp}G}h(G_m)\le
 a_{28}(g+d+5)\left(1+d^{-1}\sum_{v\in S}\log Nv+\log|\operatorname{disc}F|\right).
\]
First treat genus two without assuming a rational branch point. Mark the six-point discriminant and the descent conic. Obtain low-height coordinates by applying a charged determinant to the unit and collision relations on branch differences. Then treat canonical or bicanonical models in higher genus. Explain how to choose a birational projection over $F$ with a bounded denominator ideal and a nonvanishing minor. Separate the cost of obtaining moduli height from the cost of descent and writing the equation. Even under an assumed moduli estimate, return an explicit coefficient multiplying it and the largest permissible input estimate.

**Kill.** If the result only constructs a model after extension, assumes a rational point on a conic, uses a map of degree greater than one onto the plane image, or bounds one projective maximum without buying a scale and all coefficients, that reduction fails. Account for twists even at bounded moduli. A count of isomorphism classes alone gives no height.

**Difference from D04/D07.** The output is a pair generating the original function field. No model-invariance statement or curve inequality by itself certifies that output.

### W21-D17 · Keep the discriminant coefficient when jet marks descend

**03 AbcInequalityRelative, 01/02, 33/34 Szpiro.** Separate degree, different, radical and coefficient price. Test the same marked calculation on the discriminant identity.

**Question.** For $x\ne0,1$ in $F$, put $R_F(x)=d^{-1}\sum_{v:\ v(x)\ne0\ {\rm or}\ v(1-x)\ne0}\log Nv$ with additive valuations. For $F/k$ of relative degree $r$, $n\ge0$, $b=[k:\mathbb Q]$, $z=((r+3)!)^{160}(n+2)^2$, prove
\[
 h(x)\le(1+1/(n+1))(R_F(x)+\delta_F)+T_2(z)(\delta_k+(1+\log b)^{2^z}).
\]
As a weaker route toward the other two clauses seek $h(x)\le A R_F(x)+B\delta_F+C(1+\log d)^E$ with respectively
\[
 (A,B,C,E)=(2+1/(n+1),2+1/(n+1),2^{(4096(n+1))^{864}},2^{60}),
\quad (1+1/(n+1),2^{2^{13}(n+2)},T_2(2^{16}(n+2)),2^{2^{13}(n+2)}).
\]
Instead of paying for every high-power divisor separately, impose simultaneous jet conditions on $c_4^3-c_6^2=1728\Delta$. Quantify the denominator ideals of the marked tensors at 2, 3 and additive primes. For any elliptic curve over $F$ test the direct target
\[
 d^{-1}\left(\sum_v \operatorname{ord}_v\Delta_{\min}\log Nv+
 \sum_{\sigma:F\to\mathbb C}\log^+|\sigma j|\right)
 \le(6+1/(m+1))(\delta_F+d^{-1}\sum_v f_v\log Nv)
       +7T_2(((d+3)!)^{160}(36m+42)^2)+72,
\]
where finite $f_v=0,1,2$ at good, multiplicative, additive places. Prove the implied minimal-discriminant and $j$ bounds. Also compare the ordinary minimal-discriminant intercept $7T_{100(d+1)}(d+36m+40)+72$ and establish its computability. For globally minimal integral models over $\mathbb Q$ put $\epsilon=1/(n+6)$, $K=T_3(12(n+5)+90)$, $N$ the actual conductor and $B_0=6(K(36N)^{1+\epsilon})^{1/(2(1-5\epsilon))}$. Test $\max(|c_4|^3,c_6^2,1728|\Delta|)\le B_0^{12}$ for the minimal invariants, $-\tfrac12\log\operatorname{area}\le\log B_0$ with area $2\int_{\mathbb C}|4x^3+b_2 x^2+2b_4x+b_6|^{-1}\,dx$, and $\prod c_p\le(2k)^{2^k}B_0^{12/k}$ for $k\ge1$ using actual local indices $c_p$. Separate any implication relying on rational abc from a proof of that premise.

**Kill.** A power $d^u$ for each $u>0$ need not be polylogarithmic. A free coefficient on $\delta_F$ cannot be repaired by choosing $u$ from $d$ alone. Distinguish $e-1$ from the different in wild towers. Reject a reindexed last bin that has no net saving after summing its full fibre, or an extra exponentiation when passing from a log height to a multiplicative bound.

**Difference from D09.** This asks for relative-degree transport with a fixed discriminant coefficient and the local three-invariant specialization. The objective includes a second independent route directly to the Szpiro inequalities.

### W21-D18 · BP-4. Group-law collisions on the compact quaternionic surface family

**25 LangSilverman, $g\ge2$, first simple $g=2$ on $X^6(5)$.** Buy a uniform gap for an actual point. This tests the integral lattice in a family where positive generic slopes coexist with moving multisections.

**Question.** Start with a principally polarized geometrically simple surface $A/k$ on the compact discriminant-six quaternionic Shimura curve, with maximal order action and potentially good reduction everywhere. Pass to good reduction and level structure at explicitly bounded cost. Let $F=k(Q)$, $r=[F:k]>1$, $Q$ nontorsion, $Q_i$ its conjugates. Put $G=\delta^{\rm good}(F/k)$, the norm logarithm of the relative different at good primes divided by $[F:\mathbb Q]$. Write $h=\widehat h_\Theta$ and $H=\max(1,h_F^{\rm st}(A))$ for stable Faltings height in a stated normalization.

First verify these elliptic comparison lemmas, including the archimedean constant, for an elliptic curve over $k$. (DS-C) The good intersection of the differences $Q_i-Q_1$ with zero summed over $i>1$ is at least $G$. (DS-RD) With $G/(r-1)-\log2\ge\eta h(j)$, $0<\eta\le1$, $h(j)\ge44+6\log(1/\eta)$, one obtains $h(Q)\ge\eta^3 h(j)/11$. (DS-RM) At multiplicative primes inertia differences have Tate phase zero. With $H_{\rm ram}$ the normalized pole mass of $j$ at multiplicative primes ramifying in $\bigcap_{N\ge1} k(NQ)$ the candidate bound is, for each integer $a\ge2$,
\[
 h(Q)\ge\frac{3}{2a(a+1)}
 \left(\frac{H_{\rm ram}}{6r(r-1)}
       -\frac{h(j)/12+(\log a)/2+16/5}{a-1}\right).
\]
Verify DS-C on the surface by the different and formal-group filtration. Check, on an explicit genus-two Jacobian and then in families, the proposed identity
\[
 h(R)+\tfrac12 h_F^{\rm st}(A)+\tfrac12\log(4\pi)
 =(R\cdot\bar\Theta)_{\rm fin}-\sum_{\sigma}w_\sigma\log\|\theta(R)\|_\sigma
\]
for a symmetric odd theta through zero avoiding $R$, normalized $L^2$ norm $2^{-1/2}$. Correct the constant if necessary. Select a nontorsion conjugate difference and account for all torsion differences. With $G/(r-1)-\log2\ge\eta H$, seek
\[
 h(Q)\ \ge\ H\,(\eta/(2[F:\mathbb Q]))^{C}
\]
with a numerical $C$ fitting $a_{32}(2)$ after transfer. First target rational $\eta=1/100$ and $H$ above an explicit cutoff. The full Row 25 count for a rank-at-most-$s$ subgroup and integral radius $T\ge0$ uses $B_0(\lfloor\sqrt{B_0 T}\rfloor+1)^s$ with $B_0=(2[F:\mathbb Q])^{a_{32}(2)}$. Separate a height-gap argument from any torsion input needed for this count. Find an energy estimate on multiples of a difference, or weighted translates, whose total negative remainder is at most $C_0 a\log(2a)(H+1)$ against positive collision mass of order $a(a-1)\eta H$. Explain how to handle a multiple on the divisor, and how to reprice $\eta$ and low heights. A bound only above $H/2$ is a distinct partial result. Separate the case where the moduli change and the residue identification has no lift.

For $i^2=-1,\ j^2=3,\ ij=-ji$, involution $x^*=(3i+j)^{-1}\bar x(3i+j)$ and order basis $e=(1,i,(1+i+j+ij)/2,(-1+i+j-ij)/2)$, apply the bound to a height-minimizing unit translate. Justify preservation of the collision hypothesis. With $m=\min_{0\ne b\in\mathcal O}h(bQ)$ and $R=\det(\langle e_iQ,e_jQ\rangle)$ for diagonal $2h$, use or reprove $9m^4\le R\le36m^4$. Divide by $16$ for the regulator with diagonal $h$. Give the loss for arbitrary polarizations and distinguish this test from all higher-dimensional cases.

**Kill.** The units $2\pm j$ preserve $R$ while their images sum to $4Q$. Discard $36h(Q)^4$ as a universal equality. On the resolved theta surface the bigness threshold is $1/2$, while $1/4$ is a zero of self-intersection. Verify this distinction and do not use ambient bigness against torsion multisections. A fixed-curve square-root error is not uniform in the curve. Reject bounds valid unchanged for torsion differences or using only reduction of moduli.

**Difference from D10.** The experiment uses the different of the point field with fixed moduli, a group-law energy and the determinant of an actual unit-minimized orbit. It neither repeats the elliptic twist construction nor assumes a generic specialization slope.

### W21-D19 · Signed higher Euler derivatives and moving prime sweeps

**04 ArtinHolomorphy and 10 DedekindConjecture (analytic 03/10).** Detect the direction of a divisor on the critical line without excluding high positive multiplicities.

**Question.** For a fixed finite Galois extension over a number field and a nontrivial irreducible character $\chi$, use inertia-fixed local factors. Write $L=\sum A(n)n^{-s}$, $1/L=\sum B(n)n^{-s}$ in absolute convergence. Grant Brauer continuation, the functional equation and support of nontrivial orders on $\Re s=1/2$ under Dedekind ERH. Put
\[
 b_j(n)=\frac{(-1)^j}{j!}\sum_{de=n}A(d)B(e)\log^j d,\quad
 W_j(y,t)=\sum_n b_j(n)n^{-1/2}e^{it(y-\log n)}(1-|y-\log n|)_+ .
\]
At signed order $z$, the fourth response is $\binom z4$, equal at $-1$ and $4$. Investigate the **oriented** response from $j=5$ or the mixed fourth and fifth windows. Prove first the Abel calibration for fixed $\gamma\in\mathbb R$, nearest integer $t$,
\[
 \lim_{\sigma\downarrow0}\sigma^5\int_0^\infty
 W_5(y,t)e^{-(\sigma+i\gamma)y}\,dy
 =\operatorname{sinc}^2((\gamma-t)/2)\binom{z_\gamma}{5}.
\]
State exactly how continuation or contour estimates justify convergence of the integral. The target is an arithmetic lower bound for the real part strictly above $-9/10$ for all $\gamma$ obtained without a zero list. The nearest response factor exceeds $9/10$. It is also enough to prove the following sparse alternative independently. Put $u_n=\log\log n$, $t_n=u_n\sin u_n$, $v=\log N\mathfrak p$, $\nu=|G|^{-1}\sum_g\chi(g^2)$, $\operatorname{sinc} x=\sin x/x$ extended at zero. For $U=2\pi j\to\infty$ use $|u_n-U|\le\pi/4$ and one fixed residue modulo $\lfloor2\pi e^U/U\rfloor$. Prove
\[
 \liminf_j\max_n\left[
 \frac2n\sum_{\mathfrak p\ {\rm unram.},\,v\le n}
 (1-v/n)v e^{-v/2}\Re(\chi({\rm Fr}_{\mathfrak p})e^{-it_nv})
 +\frac{\nu}{2}\operatorname{sinc}^2(nt_n/2)\right]<4/\pi^2.
\]
Test the quintic augmentation in $A_5$ first. For orders $(m,x,y,z,w)$ in dimensions $(1,3,3',4,5)$, the compositum test is $R=x+y+4z+3w$, nested quotients also need $z$, and Artin needs the individual triplets. In $2.A_5$ with spin orders $(a,b,c,d)$ of dimensions $(2,2',4,6)$ include $R+2a+2b+4c+2d$ with indicator $-1$. Distinguish the universal target from these test families.

**Kill.** If the argument accepts $(5,3,3,-3,1)$ from induced linear inequalities or takes $R\ge0$ to imply $z\ge0$ on $(1,1,0,-1,1)$, reject it. Also test positive order four, negative order one and reversed square correction. A finite zero list, averages missing one full sweep, unsigned fourth energy or subgroup orders invariant under $x\leftrightarrow y$ do not establish the directed sign.

**Difference from D05/D06.** This seeks an arithmetic bound coupling a signed higher derivative to a moving test for every fixed field. It goes beyond a module postulate or one conductor.

### W21-D20 · Joint resolvent and prime conditions in counting fields

**09 ClassGroupsAndFields.** Test whether simultaneous local restrictions save an exponent uniformly in class rank. Count fields as embedded subfields of one algebraic closure, including the embedding factor.

**Question.** Write $C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6)$, $D_K=|\operatorname{disc} K|$. Grant Dedekind ERH only if clearly marked. For an $S_4$ quartic $K$ with cubic resolvent field $R$, take the residual range $D_R>D_K^{7/8}$. Prove $|\mathrm{Cl}(K)[2]|\le C(10,3)D_K^{1/4}$. Test the same exponent for cubic fields with $C(8,3)$. A possible starting inequality to justify is
\[
 |\mathrm{Cl}(K)[2]|\le 2^{12}16^{\omega(f)}|\mathrm{Cl}(R)[2]|,\qquad f^2\mid D_K/D_R
\]
for the exceptional tame part $f$. Seek a joint estimate on the allowed quadratic characters and the resolvent lattice that saves the difference from $7/25$ in the hard range. For quintics with group $A_5$ prove $N(X)\le C(5,2) X^{5/6}$ for $X\ge1$ (minimum permutation index two). Start from an exponent $79/80$ benchmark, impose paired cycle types at different primes with a uniform error on the integral counting region, and account for suborders. As a second output seek $\#\{K:[K:\mathbb Q]=d,\ \operatorname{rad} D_K\mid m\}\le C(d,g)m^{1/(g+1)}$ on these classes, $m>0$, counting the whole support fibre.

**Kill.** Do not apply the index-two test to $S_4$ with transpositions. A fixed-discriminant bound cannot be summed over support at unit cost without pricing wild powers and the number of discriminants. If an independence claim uses only marginal densities, require an actual two-prime discrepancy bound. If an ideal stays in a proper subfield, discard its primitive-generator saving.

**Difference from D11.** The two deliverables concern the complementary large-resolvent range and a simultaneous local sieve beyond the single-prime exponent. A repeat of the individual small split-prime count would leave both tests unpaid.

### W21-D21 · A larger rank range for complete arithmetic progressions of primes

**19 ErdosSzemeredi.** Test whether a determinant retains enough rank after truncation when multiplicative generators outnumber the logarithm of the set size.

**Question.** Let $[F:\mathbb Q]\le d$, $t=n+1$, $A,B,C\subset F$ finite nonempty, $0\notin A,C$, $a=|A|, b=|B|, c=|C|$ with all three sizes at most $N\ge T_9(10^9 t^2+d)$. Put $L=\log_2 N$. Prove
\[
 |A+B|>ab N^{-1/t}\quad\text{or}\quad |AC|>ac N^{-1/t}
\]
when $A$ is contained in an invertible affine image of the squarefree product cube of the distinct primes $P+i\Delta$, $0\le i<r$, $\Delta>0$, $r\le L^{6/5}$. No lower bound on $P$ or $\Delta$ is permitted. First isolate the loss beyond $L^{1.10}$. Pass to one weight and evaluate $\prod_{i\in I}(X+i)$ at $P/\Delta$. A long initial block of coefficients of every short balanced relation should vanish. Improve the rank of the derivative system modulo many primes, controlling residue-class coincidences simultaneously on the selected layer, or construct a family proving the needed rank lemma false. Price the loss for taking the layer and arbitrary sparse subsets.

For $h\ge2$ seek also $a^{h-1/t}\le T_9(10^9h^4t^2+d+1)\max(|hA|,|A^{(h)}|)$ with $A^{(h)}$ the $h$-fold product, now allowing zero, and rank measured using $\log_2\max(2,a)$. Explain how the next step would remove the progression hypothesis.

**Kill.** If one prime is assumed to separate all other products, test $2\equiv5\bmod3$. Count repeated and missing offsets in a claimed progression. If the proof requires almost every cube, independent random generators, an unproved height cutoff or a non-strict conclusion in the first display, it misses the target. Any argument transferring unchanged to unbounded finite constant fields must fail.

**Difference from D12.** The specific experiment is an increase in the worst-case rank exponent by polynomial truncation and derivative rank. It does not use a height restriction from an abc hypothesis or a typical-cube estimate.

### W21-D22 · Effective zero progressions and a shrinking target on a torus

**32 SkolemProblem, conjuncts 6 and 7.** Separate exact zeros, recurrence transients and signed approximation to a positive-dimensional zero locus.

**Question.** For an integral recurrence $u_{m+N}=\sum_{i=0}^{N-1}c_i u_{m+i}$ with $|c_i|,|u_i|\le M$ on its input, including repeated and zero roots, put
\[
 f=N!,\quad p=((2f)^{f+1})!,\quad
 R=N^2(M+1)^p(2p)^N f(N^N(M+1)^N)^N,
\]
\[
 T=(N+1)(f+1)2^{2^{T_4(2N+f+440)}}
 [1+p(M+1)+NR+(N+1)(f+1)2f^3(M+2)]+R+1,\qquad
 B=(N+1)p(T+1)+N+p .
\]
Prove equivalent vanishing at $m,m'>B$ with $m\equiv m'\pmod p$, taking the order-zero sequence identically zero. Start with the first polynomial-weighted exponential sum on a residue class where the constant-coefficient argument fails. Give an actual bound on all exceptional zeros.

For a separable characteristic polynomial of order $k$ with nonzero constant coefficient and data bounded by $H$, set $J=T_7(k!+H+490)$. Prove that eventual nonnegativity implies nonnegativity for every $m\ge J$ and that nonnegativity through $J$ inclusive implies nonnegativity everywhere. Start with $k=10$ and nine leading roots. For a concrete test set $a=39+52i,\ b=25+60i,\ R_0=4225$, $x=(a/65)^n,\ y=(b/65)^n,\ u=xy,\ v=x/y$. Study
\[
 (2\Re(a^n)+4\Re(b^n))^2-q^n
 =R_0^n|1+2u+2v+uv|^2-q^n,\quad 1<q<R_0,\ q\in\mathbb Z.
\]
Bound all approaches below $(q/R_0)^{n/2}$ to the zero graph $v=-(1+2u)/(2+u)$, then vary coefficients and phases with the input. Treat an actually negative leading minimum by a separate return-time bound.

**Kill.** The nine-root sequence $2(\Re(a^n)-\Re(b^n))^2$ has a zero curve and is always nonnegative. Subtracting one adds the root $+1$ with coefficient $-1$. A shifted isolated dip may be paid for by $H$. A zero-curve argument only on the full independent phase torus, a tail-free picture, or qualitative finiteness cannot settle the shrinking case. Do not insert a simple-root assumption into conjunct 6 or reverse the strict and inclusive endpoints.

**Difference from D08/D09.** The target is a polynomial-weight zero bound and a moving distance to an explicit rational graph. This tests what survives after a small-normal theorem, with a different endpoint in each application.

### W21-D23 · Bridge A. Semiample height comparison and the boundary metric

**05 BogomolovMiyaokaYau and 24 HeightConjecture.** A sharp adjunction coefficient must survive exceptional subvarieties, degeneration and a change of metrics.

**Question.** Let $X$ be smooth projective over a number field with reduced normal crossings boundary $D$ and $H$ big semiample with augmented base locus $\mathbf B_+(H)\subset D$. For every positive-dimensional subvariety meeting the open part consider a log resolution $(V,D_V)$ and the supremum of $s$ with $K_V+D_V-sH|_V$ pseudoeffective. Ignore subvarieties inside the specified exceptional union of the boundary and non-log-general-type subvarieties. Suppose the infimum of the remaining thresholds is $b>0$. Assume for ample lines the inequality $c h_H(P)\le\delta_{k(P)}+N_D^{(1)}(P)+C$ for $0<c<b$, bounded degree and points outside that union, using continuous positive metrics and truncated counting once per prime. For $H$ as above try an ample $A$, an integer $k$ with $kH-A$ generated off $D$, then $mH+A$ and slope $<b/(m+k)$. Quantify every constant and the field of definition. Apply to the Hodge determinant on a toroidal level compactification. The target for dimension $g$, degree $d$, good reduction outside $S$ is
\[
 h_{\rm st}\le (g/2+1/(n+1))\bigl(\delta_F+d^{-1}\sum_{v\in S}\log Nv\bigr)+a_{28}(g+n+d+5).
\]
Separate the stable and Néron versions. A qualitative transfer is only the first test.

For curves of genus $g\ge2$ set $\kappa$ equal to the arithmetic determinant degree of bicanonical differentials minus that of canonical differentials on a stable model, divided by the relative extension degree, with the $L^1$ norm on quadratic differentials and the usual area norm on one-forms. Let $\delta$ be the similarly divided node sum weighted by thickness and log norm. Set $D_F=\log|\operatorname{disc}F|$, $\nu_v$ the infimum of the node count over **ground** nodal models ($+\infty$ if none), $s=\sum_i1/m_i$ for node thicknesses and
\[
 \rho_g(s)=\begin{cases}3s&3s\le g-1,\\ 2g-2-(g-1)^2/(3s)&3s>g-1,\end{cases}
 \qquad \tau_v=\inf(\{2g-2\}\cup\{\rho_g(s)\text{ on such models}\}).
\]
Produce a computable $C(g,d,n)$ for $[F:\mathbb Q]\le d$, $\epsilon\ge1/(n+1)$ satisfying
\[
 \kappa\le(2g-2+\epsilon)D_F+\sum_{\nu_v\ne0}(\tau_v+\epsilon)\log Nv+C,\quad
 \delta\le(4g+2+\epsilon)D_F+
 \sum_{\nu_v\ne0}((2g+1)\tau_v/(g-1)+\epsilon)\log Nv+C .
\]
First obtain explicit collar estimates in a plumbing basis including simultaneous necks. Absorb the resulting $\log\log(1/|t|)$ loss with an explicit small multiple of a controlled height. On every exceptional stratum recover the thickness weight by a finite subdivision with truncation error budget, or give a realizable obstruction. Account for vertical primes, stabilizers and ramified descent.

**Kill.** Test all five obstructions. A flat exceptional slope $12/13$ already exceeds the single-node weight $3/4$ at thickness four. The collar metric has unbounded ratio to a continuous one. Genus three coarse branching changes the log class to $4\lambda_1+2\delta_1$. The Hodge line contracts positive-dimensional toroidal boundary fibres. An existential constant has no numerical price. Also test genus-two contact vectors $(1,5),(5,1)$ on a crossing and a four-square curve with bicanonical slope $9/4$. Reject summing separate node weights and charging zero after a potentially good extension.

**Difference from D02/D03.** The task starts at the mismatch between the available ample comparison and the needed semiample one, and between continuous metrics and the exact determinant. A pseudoeffective class calculation without this passage would leave both questions open.

### W21-D24 · Bridge B. Real projections, cyclic isogenies and fixed torsion

**35 TorsionConjecture, 25 HeightGap, with 28 Serre as a separate test.** Keep the base fixed while passing from a rank-zero count to a Galois-fixed subgroup. Deal first with the non-CM factors.

**Question.** Write $M=\mathbb Q^{\rm tr}(i)$ with $\mathbb Q^{\rm tr}$ the totally real algebraic numbers. For every $K$ of degree $D\le d$ and $A/K$ of dimension $h\le g$, the two targets are
\[
 \#A(KM)_{\rm tors},\ \#A(K)_{\rm tors}\ \le(A_g d)^{A_g},
 \qquad A_g=a_6(g+9).
\]
For the second a strengthened rank-zero count $(2D)^{2684354560h^{10}}$ suffices in positive dimension. Independently, a benchmark for all geometric factors CM is $(2d)^{2^{24}g^7\,68g((2g)!)^3}$. Treat that result as a separate input and reduce to geometrically simple non-CM varieties with explicit descent cost.

Start with a non-CM elliptic curve $E/K$, one real place and $T=E[n](KM)$. A real conjugation $c$ acts centrally on $T$. Verify that $H_\pm=(1\pm c)T$ are stable cyclic subgroups. Divide by $C=H_+\cap H_-$, and compose the dual of the quotient by $H_+/C$ with the quotient by $H_-/C$ on $E/C$. Check cyclicity prime by prime and the loss at 2. Prove or improve the resulting bound $|T|\le8 I_K(E)$ where $I_K(E)$ is the supremum of degrees of cyclic $K$-isogenies in the $K$-isogeny class. Then prove a uniform bound on the degrees **arising in this construction** within $(A_1d)^{A_1}/8$, without assuming general uniform boundedness of isogenies. Use the additional fact that the two characters come from the centre condition on the compositum, and test the first split and nonsplit residual exceptions.

For $K$ without a real place do not choose $c\in G_K$. On the normal closure track the images of $T$ on every conjugate of $E$ and compare their inertia characters via the subgroup fixing $KM$. Find an explicit annihilator on the resulting orbit module or an obstruction to this strategy. Extend the successful part to higher-dimensional simple factors, explaining what replaces cyclicity. Price the full primary depths, including 2. Keep the residual-image objectives separate. For every non-CM elliptic curve the degree-$D$ target asks for $\mathrm{SL}_2(\mathbb F_p)$ containment for $p>T_3(20)D^4$, and full image there if $p\nmid\operatorname{disc} K$. The separate rational target is full image for $p>T_2(161)$.

**Kill.** At $D=d=1$, $a_{32}(g)>A_g\log_2 A_g$. The default height count cannot be substituted numerically. A bound over each finite subfield of $KM$ growing with that subfield's degree does not pass to the union. A real conjugation may act as the identity on $E[2]$. Test $y^2=x^3-4x+1$. The CM condition on elements of $M$ is different from complex multiplication of $A$.

**Difference from D10.** The new target is an explicit bound on the degree of the cyclic isogeny between the two quotient curves with the common 2-primary subgroup removed, and an orbit construction when there is no real place. It takes the constant obstruction and the all-CM bound as starting data.

### Portfolio decision

Prioritize an estimate surviving its smallest hostile instance. A D13 proof ready to use must give the normal, D18 must pay the actual point-field and energy losses, D19 must detect a negative order while allowing a large positive one, and D23–D24 must preserve the printed constants and domains. Compare successes by which quantified conclusion they imply. The portfolio itself changes no theorem status.

### Completion record

The mathematical body digest covers the first 292 lines including the final newline.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] For coprime positive entries and every positive tensor degree, fixing evaluation at one fixes both endpoint residue classes. The signed derivative and rank-zero identities give independent calibrations."
  open_assumptions: "Twelve proposed problems. The first unresolved step is the nonsplit normal with both printed budgets. Number-field jet transport, surface energy, global signs and fixed torsion each have independent tests."
  hunches: "An integral comparison preserving a primitive class and its price uniformly in rank might connect the questions."
  refuted: "[counterexample | independent_audit | class] A field-independent sum-product transfer over all global fields fails on finite constant fields of growing size."
  do_not_redo: "Reject arguments that drop the marked vector, use an unsigned divisor, lose the ground field or spend a larger intercept."
  gate_c_delta: "0/6. No closure claim from proposed questions."
  research_leverage: "MEDIUM — The portfolio isolates a minimal nonsplit circuit, point-field energy and a signed arithmetic test."
  audit_needed: "Check each target and loss against the original quantifiers, especially D13, D18, D19 and D24."
  next_attack: "D13 on three dependent first lines in rank three."
  deliverables_sha256:
    mathematical_body: "99df4cea66779911ece14ea0b5f70334b7d0e7a9ba224e610d01595083a92d35"
```
