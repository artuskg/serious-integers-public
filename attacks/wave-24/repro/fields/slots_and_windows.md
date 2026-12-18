# Collective equations, short windows and sparse labels

## I. Fifteen slots

## Statement

For a reduced rational z=A/H strictly between zero and one set B=H−A. Use fifteen ordered slots in five successive triples. A triple may repeat a letter but cannot be constant. Write W for the list of three pair minors AᵢHⱼ−AⱼHᵢ each multiplied by Aₖ and by Hₖ at the remaining slot. Adjoin the six AᵢBⱼHₖ for distinct indices to get P. Set h equal to log of maximum absolute entry divided by positive gcd, with the division inside the log. Put
$$
 S=(359/360)\sum_i\log H_i+\sum_{\rm blocks}(h(P)-h(W))-\log\operatorname{rad}\prod_i A_i B_i H_i.
$$
Every gain is nonnegative by inclusion and the radical charges each prime just once. A bad set is finite and has S>−320 for every legal test, hence also on every subset. Write b for the supremum of the sizes, G for all legal rows on all bad sets, and d for the least maximum individual degree of a nonzero rational polynomial vanishing on a specified set, allowing infinity.

Let F be the squarefree product on pairs. Write I(S) for the rational vanishing ideal of S. For clarity its factors use swaps and independent complements, parametrized by (uᵃ,uᵇ) for coprime positive a,b and (uᵃ,(u/(2−u))ᵇ) for positive a,b with b even, in both cases a+b≤346. Put G°=G∩{F≠0}. We use the assumed rational exclusion bound of R=621706 choices per earlier letter including equality, so 14R=8703884. The corresponding premise is b≤d(G°)+14R.

**Theorem.** There is an explicit reduced product J of irreducible equations, each involving all fifteen variables, with the following properties. Put G∗=G°∩{J≠0}. Write N for the number of factors specified below, D=N·12¹⁴ and P₀=N·2¹⁰·12⁴. Let M be the maximum of P₀ and the ten phase charges E₁ through E₁₀ defined below. Then
$$
 I(G^\circ)=J I(G^*),\quad
 d(G^\circ)\ge D+d(G^*),\quad
 b\le d(G^*)+14R+M .
$$
The series comparison below gives M=P₀. The separate finite evaluation gives D>10¹⁰⁵ and 14R+P₀<10⁹⁸. The obstruction persists at arbitrarily large heights on grids of exactly fifteen elements, even after finitely many further nonzero polynomial exclusions on proper subsets of the slots. The upper estimate is for G∗ without further exclusions.

## Equations

Use six polynomials in this order
$$
 C=(1-T,1+T,1+T+T^2,1-T+T^2,1+T^2,1-T^2+T^4).
$$
Their product is 1−T¹². They are squarefree, pairwise coprime, and have constant 1. For an integral vector k of length six let f=∏ Cⱼ^{kⱼ}, a rational function. Write u,v for the degrees of its numerator and denominator as given by positive and negative parts respectively. Thus u+v is the weighted absolute sum with weights (1,1,2,2,2,4). Require e=f′(0)=−k₁+k₂+k₃−k₄>0.

For 0≤l≤95 let c_l count ordered lists of seven such vectors with Σu=l and Σv=191−l. Take two lists of the same l, independently and in order. Use their functions for i=1 through 14 and signs σᵢ=1 for the first seven and −1 for the last seven. Choose Lᵢ(X)=X or 1−X independently. In coordinates X₁,…,X₁₄,Y use the image closure of
$$
 L_i(X_i)=T_i^{-12},\qquad Y=\prod_{i=1}^{14} f_i(T_i)^{\sigma_i}.       \tag{1}
$$
The parameters Tᵢ are independent. Thus the combined numerator and denominator both have total degree 191. The number of equations will be
$$
 N=2^{14}\sum_{l=0}^{95} c_l^2 .
$$

### Distinctness, fields and degrees

Over the complex rational function field of the Xᵢ the field of the Tᵢ has degree 12¹⁴. Indeed the independent substitutions by twelfth roots give this many automorphisms, and the successive equations give the upper bound. Two products in the orbit of Y can agree only if their one-variable factors are proportional, by independence. Evaluation at 0 gives constant 1, then the nonzero derivative forces identical roots. The monic product of Y minus all these branches is therefore the minimal polynomial, with coefficients rational over ℚ in the Xᵢ by symmetry or successive norms. Its denominators can be chosen to have zeros only at Xᵢ=0,1, since the only poles come from the base inversions and twelfth roots of unity. Explicitly each denominator factor C divides 1−T¹², whose substitution is (L−1)/L, and taking products over all branches leaves a Laurent expression in the Lᵢ with those denominators. Clearing and taking primitive part cannot introduce another zero in the leading coefficient. Thus at **every** interior prefix the roots are exactly the indicated products, with collisions allowed.

By Gauss's lemma the primitive equation is absolutely irreducible and generates the kernel by division over the function field and primitivity. The quotient has fraction field equal to the parameter field over ℂ and ℚ by full orbit degree.

If two equations coincide, their Y roots coincide over an algebraic closure. They must use the same Lᵢ. At a zero of Lᵢ the root Tᵢ undergoes a full cyclic permutation under local continuation, changing the product by the derivative test. With the other choice all branches there are unramified meromorphic functions, since the radicand is a unit. Equivalently the first expansions use nonintegral powers of Lᵢ and the other expansions only integral powers, keeping the remaining variables generic. For the same Lᵢ, proportionality again reduces equality to individual functions at a rotation. The derivative ratio is positive real and a twelfth root of unity, hence one. Coprimality of the six factors recovers k. This proves the formula for N.

The degree in Y is 12¹⁴. The degree in Xᵢ is 12¹³ max(uᵢ,vᵢ). Indeed over the independent coordinates (Y,Xⱼ for j≠i), the other thirteen radicals have degree 12¹³. Then Tᵢ has degree max(uᵢ,vᵢ) since its rational function must take a transcendental value over the other parameters. The equation numerator minus indeterminate times denominator is primitive and irreducible by coprimality and linearity in that indeterminate. The field equality above proves the degree claim. All variables occur. By symmetry of the two lists and their internal permutations, the degrees of J in the first fourteen slots are equal, each at least N·12¹³·191/14>D. Thus the smallest individual degree is D.

### A simultaneous monomial

There is a stronger obstruction than the degree in any one slot. Write dᵢ for the individual degrees of J, including d₁₅=D. Its coefficient at the monomial with **all** these exponents at once is nonzero. For each primitive equation the leading coefficient in Y divides a product of powers of Xᵢ and 1−Xᵢ by denominator clearing. For a single Xᵢ tending to infinity with the others generic, every root in Y stays bounded, since Tᵢ tends to zero and fᵢ(0)=1. Thus no other coefficient has greater degree in that Xᵢ than the leading coefficient. The latter factors into one-variable factors, so it attains all its highest exponents simultaneously. Multiply this conclusion across equations.

Consequently every nonzero annihilator on G° contains a monomial with every exponent at least D. Use any monomial order and multiply leading monomials. In particular sums of polynomials each missing some slot cannot work, even at unlimited degree and after the further proper-subset exclusions specified in the theorem.

## Genuine rows

In this paragraph use binary logarithms, which preserve positivity. Set δ=10⁻⁷. For arbitrarily large integers m choose fourteen distinct exponents pᵢ independently from disjoint intervals of positive length proportional to m. For the first seven use the top thousandth of [m,(1+δ)m], for the last seven its bottom thousandth. Take Tᵢ=±2^{pᵢ}. The sign of the product near infinity can be made positive. Some uᵢ+vᵢ is odd in the first list since their sum is 191, and changing that parameter's sign changes the leading sign. Make this choice once. The log magnitude of Y is at most
$$
 -(191-2l)\delta m +382\delta m/1000+o(1)<0,
$$
by the leading powers and unit absolute leading coefficients. Thus all coordinates lie in the open interval.

Write Y=A/H in lowest terms. We have
$$
 12(1+\delta)m<\log_2 H\le191(1+\delta)m+O(1).
$$
For the lower bound the raw denominator has log at least 191m−O(1). Within each variable, distinct C's have bounded common divisors by a Bézout identity over ℚ cleared to a nonzero integer. Across variables every pair of values has gcd dividing
$2^{12\gcd(p_i,p_j)}-1$, since the C's divide 1−T¹². Thus it costs at most 12δm bits per numerator-denominator factor pair, counted with multiplicity. The total possible loss is ≤191²·12δm+O(1), by summing minimum valuations over all pairs. This proves the lower bound without a squarefreeness assumption.

All C values are odd and congruent to 1 modulo 2^m, including for negative T. The raw numerator and denominator have the same sign. Removing the odd gcd therefore gives $2^m\mid H-A$. Outside 2 every prime of AH is already covered by the product of the fourteen integers $(2^{12p_i}-1)$. This is the common saving. The other letters have heights hᵢ=12pᵢ in bits and are distinct from each other and from Y by the bounds.

For **every** test containing Y the log radical is at most
$$
 1+\sum_{i=1}^{14} h_i +\log_2 H-m .
$$
This bound covers even the contacts supplied by omitted letters. The sum of slot heights is at least Σhᵢ+log₂ H−168δm. Each omitted letter costs at most 12(1+δ)m, each extra copy contributes at least 12m, and there are at most fourteen omissions. Hence the score in bits is at least
$$
 \left[1-359(1+\delta)/360-(359/360)168\delta\right]m-O(1)>0 .
$$
Without Y there are at most fourteen different letters, so one repeat pays at least 12m. Contact is at most 1 plus the sum of the distinct heights. The error from 1/360 of the full height is at most 180(1+δ)m/360. This again gives positive score. No placement of the blocks or of the repetitions is being assumed.

These parameter boxes are Zariski dense collectively, by clearing denominators and interpolating in each Tᵢ with as many choices as the fixed degrees require. Multiplying any tested polynomial by F and any finite collection of proper-subset exclusions does not obscure density on (1), since none is divisible by its irreducible equation. Indeed the kernel calculation shows their substituted product is nonzero. This also permits avoiding all letters in any finite earlier grids, and gives disjoint fifteen-point witnesses successively.

Thus each equation divides every member of I(G°). Unique factorization forces their product once, since the equations are pairwise nonassociate. A multiple JQ vanishes on G° precisely when Q vanishes on G∗. This proves the ideal identity and degree obstruction, including the case of no nonzero polynomial.

## Avoiding the equations at lower cost

For a prefix of interior real points let tᵢ=Lᵢ(Xᵢ)^{-1/12}>1 be the positive branch. For a twelfth root ζ set
$$
 r_i(\zeta,t)= f_i(\zeta t)/f_i(\bar\zeta t).
$$
There are no poles or zeros for t>1. A product giving a real Y must have product of these phases, with exponents σᵢ, equal to one. Two phases identical as rational functions of t can occur for at most two ζ for a given phase, by the derivative eᵢ(ζ−conj ζ) at zero and the circle at fixed imaginary part. A ratio of phases that is constant is 1 by evaluation at zero.

When picking the **first ten** slots, keep the following property for every possible initial list of the family. Equality of two products of phases on the prefix implies equality of the corresponding phase functions separately at every index, as rational functions. Initially this is vacuous. For index j, if the new ratio is constant use the previous property. Otherwise an unwanted equality forces a nonconstant rational function of tⱼ to take a prescribed value. Its numerator and denominator have degrees ≤2(uⱼ+vⱼ)≤382, so even 764 choices of Xⱼ are enough to charge this constraint. The positive branch on either orientation is injective. There are at most 133 choices per preceding ratio (one diagonal and 132 ordered unequal pairs) and 132 for the new ratio.

Let g₀=1. For 1≤i<7 let gᵢ count oriented i-lists of total weight at most 191−(7−i), with positive derivatives. Put g₇=2⁷Σc_l. Thus a union bound on the exclusions at slot j≤10 is
$$
 E_j=764\cdot132\cdot133^{j-1}g_{\min(j,7)}g_{\max(0,j-7)} .
$$
Ignore the matching condition between lists in this bound. Each phase charge is at most M by definition. Choose slots 11–14 without further phase conditions. For each equation fix the last four rotations. Any two choices of the first ten that give a real product have equal phase products and hence identical individual phase functions. There are at most 2¹⁰ such choices. Thus all J exclusions cost at most P₀ values of Y. No assumption that each rational product has rational radicals enters this argument.

At every slot also exclude all F neighbours of earlier entries, at most 14R altogether per step. For a bad set of size >d(G∗)+14R+M there would be more than d(G∗) choices at every step of this prefix tree. Every leaf is legal, injective and in G∗. Backwards univariate interpolation from the last variable, coefficient by coefficient, contradicts the existence of the nonzero polynomial of that cap. This proves the claimed upper reduction over all heights. Straight interpolation using the degree in Y alone for J would charge D there.

### Analytic comparison of the ten phase charges

Take nonzero integer six-vectors k with derivative −k₁+k₂+k₃−k₄>0. Let u,v be the weighted sums of the positive and negative parts (both nonnegative magnitudes), with weights (1,1,2,2,2,4). Weight is u+v. Let c_l count ordered lists of seven vectors with total u=l, total v=191−l, 0≤l≤95. Set S=Σ c_l, P₀=2²⁴·12⁴Σ c_l². Set g₀=1, g₇=128S. For 1≤i<7 let gᵢ count ordered i-lists with total weight ≤184+i, including two independent orientation choices per entry. Define
Eⱼ=764·132·133^(j−1) g_min(j,7) g_max(0,j−7), 1≤j≤10.
We prove Eⱼ<P₀ for all ten j.

Write A_d=(1+x^d)/(1−x^d), A=A₂, B=A₄. The one-vector series by weight before orientation is
F=AB/2 · (A₁² A²−AB−2Σ_{n≥1}(n+A)(n+B)x^(3n)).
Indeed two signed integers of difference n≥0 have series x^n(n+A) by separating the n+1 shortest choices and two tails. Combine opposite differences at weights 1 and 2 to subtract zero derivative, halve by sign and include the last two free entries. Swapping the first two and the next two entries and negating all six interchanges u,v preserving positive derivative. Thus S=[x^191]F⁷/2. Multiplying 3F−2x²/(1−x)⁶ by ∏(1−x^d) for d=1,1,3,4,6,6 gives ascending coefficients
0,6,1,10,13,1,9,3,7,1,25,25,48,57,52,58,46,34,15,18,0,3
by summing powers 0,1,2 of n geometrically. The reciprocal multiplier is coefficientwise nonnegative, hence S≥(2/3)⁷ binom(218,41)/2.

Dropping the subtracted terms gives F≤H/(1−x)⁴ coefficientwise with H=(1+x²)²(1+Σ_{k≥1}2k x^(2k))/2. Coefficients of H/(1−x) in degrees 2k,2k+1 are 1/2,5/2 for k=0,1 and 2k²−2k+3 thereafter, ≤binom(2k+2,2). Thus H/(1−x)≤(1−x)^(−3). Apply this successively, retaining a factor 1/(1−x) each time, to obtain gᵢ≤2ⁱ binom(184+7i,6i) for i<7. Cauchy gives P₀≥2²⁴·12⁴ S²/96. Substituting the bounds (cancel one S when j≥7) gives Eⱼ/P₀<10^(−36) through j=6 and <.93 thereafter. The comparison requires no exact counts of the c_l.

### Finite arithmetic

Use a formal variable t for the derivative and x,y for u,v. For each (weight w, derivative coefficient s) the signed exponent series is
$$
 \frac{1-x^w y^w}{(1-x^w t^s)(1-y^w t^{-s})}.
$$
Multiply for the first four factors, sum the strictly positive t coefficients, then multiply the two series for s=0. Raise to powers 1 through 7 to obtain g and c as specified. Total weight above 191 may always be dropped. The symmetry u↔v follows by replacing f(T) with 1/f(−T), preserving the derivative and permuting the six factors up to inversion. Exact integer evaluation gives
$$
 \sum c_l=77118780976455062286211540501522096662089481,\qquad
 N=2574086057413563274666704726426545151013532027467275135388740848608688187140552829176299520.
$$
In particular D>10¹⁰⁵ also follows from Cauchy using just the first sum. For the separate finite avoidance comparison max Eⱼ<1.34·10⁹⁶ and 5.46·10⁹⁷<P₀<5.47·10⁹⁷. The counting algorithm uses only integer coefficients, with no modular rank inference.

## II. Window price

Set T₀(x)=x, Tᵢ₊₁(x)=2^Tᵢ(x), c(d,g)=T₅(2^(7(d+4)^4)(g+1)^6), C₂=c(8,3), C₅=c(15,2). For D the absolute discriminant, take the following selection statements as premises only. For each field, one set Z of distinct points of reduced denominator ≤H₀ as specified below satisfies the ordinary bounds, quadratic h₅=1+2|Z|, respectively ordinary cubic h₂≤2+3|Z|. The radical R outside 6D of ABH for each such point satisfies R/H≤4 respectively R/H≤9/4. A relative bin at fineness K means spread ≤min(z)(1−max(z))/K. Each nonconstant triple there has gain ≥log K by normalizing maxima by the height product (the P maximum is at least max(z)(1−min(z))) and gcd divisibility. Thus each fifteen-slot score is at least 5 log K−log(6D)−Σ log(R/H)−Σ(log H)/360. Split heights ≤H₀ into lower-half relative bins with endpoints (1+1/(2K))^i/H₀, i≥0, and reflect onto the other half, allocating 1/2 once.

Put n₀=2²⁰. For any integer n≥n₀ set X=2ⁿ. Consider only finite **bad** rational sets as in the fifteen-slot test, with the following simultaneous restrictions.

* All reduced denominators are in [X,2X), with maximum minus minimum at most (n+1)X^{119/120}.
* All points lie on the same side of 1/2. With extremes m,M require
$$
 M-m\le 2^{21}X^{-3/40}m(1-M).
$$

Let W be the supremum of these cardinalities over all n and placements. It satisfies W≤b. Define dᵂ as the collective individual degree of the injective fifteen-rows in this restricted population.

**Theorem.** W≤dᵂ+14. Either W≤c(8,3), or sufficiently dᵂ≤c(8,3)−14, pays both specified ordinary torsion bounds. No numerical upper bound on W is asserted. In particular this theorem gives neither an upper bound on b from W nor an inference of a small dᵂ from a small W.

## The cover and its price

Use κ=53/240 and H₀=4D^{5/2} for quadratic fifth torsion, κ=9/40 and H₀=36D³ for cubic second torsion. The small denominators H<2^{n₀} cost at most L₀=2^{2n₀} distinct values by the sum of H−1. For the rest put K=2^{-20}D^κ. If this range is nonempty then D³≥2^{n₀}/36 and K≥1. For any relevant n,
$$
 X^{3/40}\le36^{3/40}D^{9/40}<2^{21}K
$$
in the cubic case. In the quadratic case use X≤4D^{5/2} and 3/16≤53/240 instead. Thus the relative bins of fineness K meet the stated relative spread. They remain bad because the score lower bounds before the fineness substitution become
$$
 -100\log2-(30+1/12)\log2-\log6,\qquad
 -100\log2-\log6-15\log(9/4)-(\log36)/24,
$$
respectively. Both exceed −320, using all contacts outside the single common factor 6D. This uses the given five triples with repetitions, even in the small subcells.

For the height band [X,2X) make ⌈X^{1/120}/(n+1)⌉ equal half-open pieces, and intersect each with the relative bins for heights ≤2X. The latter already split at 1/2. Each intersection has at most W values. Since n+1≤2^{n/120} here, the ceiling costs at most twice its argument. For instance the inequality holds at n₀ and the right side grows by a larger ratio thereafter. The relative bin count is at most
$$
 2+2(2K+1)n\log 2\le8K(n+1).
$$
Consequently the total number of intersections over all relevant n is at most
$$
 16K\sum_{2^n\le H_0}2^{n/120}
 \le 2880 K H_0^{1/120}
 \le (5760/2^{20})D^\nu < D^\nu/128,
$$
where ν=29/120 for the quadratic case and ν=1/4 for the cubic case. Here sum only nonnegative n, 1/(1−2^{-1/120})<180, and 36^{1/120}<2. For the geometric inequality use (180/179)^{120}<2. The estimates hold with zero intersections when the large range is empty.

Thus for quadratic fields with ρ=1/3 the count is at most
$$
 1+2L_0+(W/64)D^\nu \ \le\ (1+2L_0+W/64)D^\rho .
$$
For cubic fields instead use 2+3L₀+(3W/128)D^ν. Since C₅>C₂>16L₀, W≤C₂ gives h₅≤C₅D^(1/3), h₂≤C₂D^(1/4).
An injective row can be chosen sequentially from a bad window of size >dᵂ+14 with >dᵂ choices per slot, so backwards interpolation proves W≤dᵂ+14.

## III. Sparse labels

Reset the symbols in this section. Use natural logs, T₀(x)=x, Tᵢ₊₁(x)=2^Tᵢ(x), R(q)=T₃(12q+64), C(q)=½ log R(q), M=2^R(360), C=C(360). W1 is the hypothesis
\[
 \log\operatorname{rad}(ab(a+b))\ge (1-1/q)\log(a+b)-C(q)
\]
for every positive coprime pair and every integral q≥2. Write r(x)=log rad |x| for x≠0, and use 1 as the radical of a unit. All scalar applications below use this hypothesis on the specified reduced outputs, with no exceptions.

Let N=M², |I|=M, I⊂[1,N] integral. Put L₀=lcm(1,…,N), X=L₀U, K≥N integral, B=KX+1, Aⱼ=B+jX, Hⱼ=2B+jX, Tⱼ=Hⱼ/2, h=log B. Here U is a positive integer with all prime divisors >N. The bounds below include U=1. Only statements explicitly about squarefree U require squarefreeness. Put ℒ=mean log Hⱼ. Then h≤ℒ≤h+log 3. We have h>N/2. In fact each binomial coefficient in row N−1 divides L₀ by Legendre's formula, since at each prime power its contribution is 0 or 1 and none occur above N. The largest coefficient is at least 2^(N−1)/N.

Use the W, P and gains of I on zⱼ=Aⱼ/Hⱼ, with J now the expected log radical of all fifteen ABH products on a uniform ordered injection, G the mean gain on distinct ordered triples. For each of the square and progression-free sets below the claim under W1 is J>21h, thus J≥(359/24)ℒ+5V−C for both V=log U and V=G.

All B,Aⱼ,Tⱼ are odd units at every prime of X (at 2 use 4|X). They are units at every p≤N. Within either varying row different entries are coprime by elimination, and B is coprime to both rows. For the T row use the step X/2 coprime to B. In particular gcd(Hᵢ,Hⱼ)=2 for i≠j. At a prime the gcd of P has valuation zero unless all minors vanish modulo that prime. In the latter case the three points have one common projective reduction by using any unit coordinate as a chart. Off 0,1,∞ every added product is a unit. On those three classes a single column A,B,H vanishes, and the minimum valuation of its three entries occurs in an added product and is a lower bound for every minor valuation. Thus gcd P is the product of the three column gcds, here 2B. This argument covers higher powers, 2 and 3.

For i<j<k put e=gcd(j−i,k−i). The minors have absolute values BX times the corresponding differences. Hence the gcd of W is BXe. The ratio of normalized maxima is Aₖ/((k−i)X), giving
\[
 g=\log\frac{A_k e}{2(k-i)},\qquad
 \log U\le g,\qquad h-\log(2N)\le g<h.
\tag{1}
\]
In particular the full signed slope here is bounded by 479/24 times h up to (359/24)log 3. Replacing G by log U can lose almost all of h.

Write y=meanⱼ [r(Aⱼ)+r(Tⱼ)]. Every remaining duplicate prime belongs to exactly one cross pair Aᵢ,Tⱼ at distinct labels. It is >N, divides 2i−j if nonzero, and at j=2i the entries coincide. Thus with
\[
 D_*={210\over M(M-1)}\sum_{i\ne j}r(\gcd(A_i,T_j))
 \le 210\log(2N)+{210(h+\log 3)\over M-1}
\]
we have the exact direct test
\[
 J=r(B)+log 2+15y−D_* .                                            (2)
\]
Indeed each ordered cross pair appears with probability 210/(M(M−1)), and at most M pairs have j=2i.
## 1. One block, with its exact direct comparison

For distinct labels j₁,…,jₙ, n≥3, take any distinct integral marks wᵢ related by jᵢ=a+bwᵢ, a,b rational and b≠0. The integer marks jᵢ themselves always work. Put
\[
 V_i=\prod_{k\ne i}(w_i-w_k),\quad L=\operatorname{lcm}_i |V_i|,
 \quad e_i=L/V_i,\quad d=\sum_{e_i>0}e_i .
\]
Comparison of the coefficient of degree n−1 in the Lagrange formula gives Σeᵢjᵢ^l=0 for 0≤l≤n−2, and L b^(n−1) at l=n−1. These are equalities of rationals with integral left sides, proved by clearing Vᵢ and the common denominators of a,b. Only the original integral labels are evaluated. In particular no prime dividing an affine step is inverted in a congruence.

For each of t=X,X/2 let Fᵢ=B+jᵢt. Let P and Q be the products with exponents eᵢ>0 and −eᵢ>0, respectively. Each has degree d, and gcd(P,Q)=1 by the exact within-row coprimality. As polynomials in B,t,
\[
 P-Q=t^{n-1}W,\qquad \|W\|_1\le2(1+N)^d,\qquad \deg W=d-n+1.
\]
Indeed at B=1 use the formal log of the products, whose coefficients are the signed moments up to the alternating factor 1/l. The coefficient at order n−1 is nonzero, so d≥n−1. There is no exceptional positive evaluation. The log difference is a nonzero multiple of the divided difference of order n−1 of log(B+xt) at the jᵢ, since the denominators in the j chart are b^(n−1)Vᵢ. Subtract the interpolation polynomial and apply Rolle's theorem n−1 times. The divided difference is the (n−1)st derivative at an intermediate point divided by (n−1)!, nonzero for t>0.

Now max(P,Q)≥B^d, 0<t≤B and the unmarked radical has cost at most
\[
 r(t)+\log |W(B,t)|\le (d-n+2)h+\log 2+d\log(1+N).
\]
This charges t once and the entire residual polynomial at full degree. Sorting P,Q,|P−Q| gives the reduced W1 call, whence for any integral q≥2
\[
 \sum_i r(F_i)\ge (n-2-d/q)h-C(q)-\log2-d\log(1+N).                 \tag{4}
\]
There is one call per row of each used block. No additional W1 intercept is charged to the ambient sample.
## 2. A height-independent class

Set Y=2^(2^64), q₀=Y^2048. Suppose ≥3M/4 labels are in disjoint 32-element blocks, each with marks in [0,Y²]. Then both prices hold. In fact L divides the product of all 496 absolute pair differences, so d≤32Y^992. We have d/q₀<10⁻⁶. For the tower check log₂(12q₀+64)<2^76, so 12q₀+64<T₂(4383). Consequently log₂ C(q₀)<T₃(4383) and C(q₀)<√M, since log₂ M=T₃(4384). Also d<M^(1/4) and log(1+N)<M^(1/4). Thus (4) gives ≥29.999h in each row per block, including all coefficient and intercept losses since h>N/2. By (2),
\[
 J\ge 30(3/4)(29.999/32)h-D_*>21h.
\]
Here and below D_*/h<10⁻⁷ by its explicit bound and M>2¹⁰⁰. Comparison with (1) pays even 5G with room before C.

### Squares with no height threshold

Take I={i² : 1≤i≤M}. Group the primes in (P₀,Y], P₀=2²⁴, into bins
\[
 (P₀(101/100)^l,P₀(101/100)^{l+1}],\quad l=0,1,\ldots
\]
truncating the last bin. In each bin form groups of 32 in increasing order, setting aside fewer than 32 leftover primes. Order the complete groups once and for all. For each group S and integer v≥1 prime to every prime in this and all earlier groups, use the block {(vp)² : p∈S} whenever v max S≤M. Its affine marks are p². The first group meeting vp identifies S, its unique prime identifies p, and division recovers v. Thus this is one disjoint packing.

Here is a direct coverage bound for the indices i. The fraction missing every prime in (P₀,Y] is at most
\[
 \prod_{P₀<p\le Y}(1-1/p)+Y^Y/M\le P₀/\log Y+Y^Y/M.
\]
Count complete periods modulo the product of these primes, then one remainder. The finite Euler product through Y, inverted, contains the harmonic sum through Y, and the inverted product through P₀ is ≤P₀ by including all integers ≥2 up to P₀. Also Y log₂ Y<½log₂ M. Loss to leftover primes is ≤32·101/P₀ by the geometric series. Indices divisible by two primes in one group, including a repeated prime, cost at most 32Σ_{l>P₀} l⁻²≤32/P₀, using the smallest prime of each pair first. Finally i≤100M/101 guarantees that replacing its unique first-group prime by any member of that group stays in range. The total loss is at most
\[
 P₀/\log Y+M^{-1/2}+32\cdot102/P₀+1/101+1/M<1/50 .
\]
This proves the claim for all K and U, including K=N,U=1. The construction uses no long arithmetic progression of squares.

### A progression-free endpoint

Write m₀=log₂ M. Use all 1+Σ_{l=0}^{m₀−1} ε_l4^l with ε_l∈{0,1}. These are M distinct integers at most 1+(N−1)/3. A three-term progression would give equality of digits after cancelling the translation, since addition and doubling have no carries. The digits would coincide throughout. Fixing all but the bottom five digits gives disjoint 32-blocks with marks from 0 to 341. This covers every label and proves both prices, including for the doubled labels 1,2.

The [coefficient calculation](count_slots.py) uses packed integers with a no-carry bound. Compare its [full output](count_slots.expected.txt). For the earlier pair factors see [the grid argument](grid_price.md).

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The conditional degree obstruction, maximum bound with M=P₀, short-window reduction and both sparse subclasses have independent paper checks.

### CONDITIONAL inputs

Use the stated per-letter exclusion, point selections and W1 in their respective sections. The series bound gives M=P₀ without the table. The large decimal bounds use the finite evaluation.

### UNEXPLORED BRIDGE

Bound the window supremum from above or control prime-power excess on arbitrary label sets.

### NEGATIVE REGISTER

The degree lower bound yields no such lower bound on the size of a bad set.

### DO-NOT-REDO

Keep the denominator range and both field selections explicit.

```yaml
completion_record:
  version: 2
  proved: "The conditional degree obstruction, maximum bound with M=P₀, short-window reduction and both sparse subclasses have independent paper checks."
  open_assumptions: "Use the stated per-letter exclusion, point selections and W1 in their respective sections. The series bound gives M=P₀ without the table. The large decimal bounds use the finite evaluation."
  hunches: "Bound the window supremum from above or control prime-power excess on arbitrary label sets."
  refuted: "The degree lower bound yields no such lower bound on the size of a bad set."
  do_not_redo: "Keep the denominator range and both field selections explicit."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the window supremum from above or control prime-power excess on arbitrary label sets."
  audit_needed: "The independent readings cover the specified statements. Check further conclusions separately."
  next_attack: "Bound the window supremum from above or control prime-power excess on arbitrary label sets."
  deliverables_sha256: {"count_slots.py": "9a7d1ab01ca0b01c4dcab294efc0b50cc4671df1ba364cfd4639eb8119a4d87d", "count_slots.expected.txt": "dd165dff651c1414678ab45389dc7b59a3bbda9621f9c97c6477afa2d15aef6c"}
```

</details>
