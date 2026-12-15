# Row 25 · Separating primes, an obstruction to averaging, and numerical prices

**Scope.** Base `519e085614c0e728bd1a360860ed3ba0fe4126b1`. The local factor two holds. An infinite geometrically simple family violates even $A\le(5/4)(U+\delta_K)+O_{[K:\mathbb Q]}(1)$. It has a direct numerical price. More generally the rational comparator prices every simple specialization at a rational parameter of the bounded split hyperelliptic families in §1.6, including their geometric isogeny classes, and the separate classes in §1.5. These bounds apply **inside as well as outside** any proposed exceptional set.
**Limit.** No universal numerical price for all principally polarized simple surfaces. The counterexample allows a larger discriminant coefficient. Nothing here requires a verdict on (P), (D), (C) or the model comparison. Gate C delta 0/6 and 0/41. Gate D delta 0/6 and 0/41. All new claims are unchecked. The numbered arguments are one paper derivation, with external hypotheses specified below.

## 1. LOAD-BEARING PROVED

### 1.1 The actual fields and the price to be paid

**PROVED-FULL [implication | unchecked | class], exec: false.** Use [the statement, 335–377](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L377) and [CP036, 8–36 and 97–104](../persistent/astra63_programm_a_wall3/CP-W3-036.md#L8-L36). For every ambient abelian variety of dimension $g>0$ over $F$ put $D=[F:\mathbb Q]$, $k=F(A_{\rm amb}[15])$, $d=[k:\mathbb Q]\le15^{4g^2}D$ by counting matrices. Take an actual geometrically simple representative $B\subset A_{{\rm amb},k}$ of dimension $\beta$, any $k$-polarization, ordered full level three and a primitive cube root. Write
\[
 M=M(B)\subset k,\quad f=[M:\mathbb Q],\quad \delta=\delta_M,\quad
 \delta_E=[E:\mathbb Q]^{-1}\log|\operatorname{disc} E|,\quad
 S=S_k(B),\quad W=1+S+\delta,\quad H(B)=1+\max(0,h_{\rm st}(B)).
\]
Here $S_E$ weights each bad finite prime by $\log Nv/[E:\mathbb Q]$ and $h_{\rm st}$ is the original stable product-area height. All Weil heights are absolute log sup heights. We price $H(B)$ itself. The printed $(2D)^{\operatorname{ack}(32,g)}$ is used in the generator, sublevel, regulator and height-gap/count tests. A price comparison alone proves none of those tests. Compare [the previous finite-record strategy, 103–158 and 201–205](astra63_w23_w3_projected_counting_p_and_price5.md#L103-L158).

The field of moduli works as a field of definition. The automorphism group preserving the polarization is finite by Rosati positivity and has trivial kernel on level three. Indeed an endomorphism killing level three factors through multiplication by three, and a finite subgroup congruent to the identity modulo three on a free integral lattice is trivial by binomial expansion (or apply this on the 3-adic Tate module). The unique marked isomorphisms satisfy the cocycle and give effective projective descent, using the functorial ample line obtained by pulling the Poincaré bundle back along the polarization graph. This recovers the given $B$ over $k$. By the full-level semistability criterion and Néron–Ogg–Shafarevich, off 3 bad reduction over $M$ persists in every extension (a nontrivial unipotent stays nontrivial on an open subgroup). Hence
\[
 s=S_M(B\text{ off }3)\le(d/f)S.
\]
In any extension of $M$ the normalized support above these primes is at most $s$, since $\sum f_{w/v}\le [E:M]$. For a contact defined over $E_0\subset E$, the loss in normalized support on extension is at most $\delta_E-\delta_{E_0}$, by summing $(e_{w/v}-1)f_{w/v}$ and using the different. Also $\delta_{ME}\le\delta_M+\delta_E$ by base change of differents. Locally take an integral generator over the rational completion. Its minimal polynomial after base change divides the original integral polynomial and the relative different divides the derivative of that factor. Sum by transitivity.

For $\beta=2$ with a geometric principal polarization on $B$, even if the given marking uses another polarization, that principal map descends to $M$. Both 3-torsion modules are trivial by the level and duality. Galois thus acts trivially modulo three on the finite-rank Hom lattice by the same factorization, hence trivially. Geometric simplicity excludes a product. Use the classical principally polarized surface classification and strong Torelli in genus two (the sign is the hyperelliptic involution) to descend the curve. The field
\[
       K=M(B[2]),\qquad n=[K:\mathbb Q]\le720f,\qquad
       \delta_K\le \delta+s+\log6+\log720                                      \tag{1}
\]
splits its six branches. Indeed the 15 pairs give the distinct nonzero 2-torsion classes, so the branch permutation action is faithful on them. The quotient conic splits at a branch. The Galois extension is unramified at good places away from 2. The relative different exponent is at most $e-1+e v_M(e)$ locally by an Eisenstein derivative after unramified extension. The wild excess costs at most $\log[K:M]$ since every $e$ divides $[K:M]$. In particular there is no charge for good separating reduction away from 2 in (1), and no use of $\delta_k$.

**Explicit height input [implication | unchecked | class], exec: false.** Put $q=10^6(g+1)^4$, $P=2^q$. If $J/E$ is a hyperelliptic Jacobian of genus $\beta\le g$ with normalized branch coordinates $0,1,\infty,z_1,\ldots,z_{2\beta-1}$ and $B\sim_{\overline{\mathbb Q}}J$, use
\[
 H(J)\le P(1+\textstyle\sum h(z_i)),\qquad
 H(B)\le P^2(1+\log(d[E:\mathbb Q])+\textstyle\sum h(z_i)).                 \tag{2}
\]
Here and below the following classical comparison inputs are explicit hypotheses, with no independent primary-text or kernel verification in this report. For determinants of homogeneous branch lifts let $F_I$ be the product over pairs within either half of a partition into two sets of size $\beta+1$. Use Thomae (eighth powers of nonzero theta nulls proportional to $F_I^2$, the remaining entries zero), and Pazuki, *Theta height and Faltings height*, v2, Def. 2.6 and Cor. 1.3(1), at level two in the form
\[
 |h_{\rm st}-2h_\Theta|\le12\cdot 2^{2\beta}\log(2^{2\beta})\log(3+h_\Theta)+(\beta/2)\log\pi .
\]
See [the level and normalization, 8–29](../persistent/astra63_programm_a_wall3/CP-W3-119.md#L8-L29). Thus $h_\Theta\le h([F_I])/4+\beta\log2$ by Euclidean versus max norm on $2^{2\beta}$ entries. Each lift occurs to degree $\beta$ and each archimedean bracket costs at most $\log2$ extra, so $h([F_I])\le\beta\sum h(z_i)+\beta(\beta+1)\log2$. This gives the first bound, also $H(B)\le P(1+A)$ by averaging for the actual genus-two Jacobian below. For the second use Gaudron–Rémond Thm 1.4 and stable Faltings isogeny comparison *as stated at W20:72–76* *(private archive)* over $kE$, source $J$, extension $\overline{\mathbb Q}$. With $b=d[E:\mathbb Q]$ the added cost is at most
\[
 512\beta^3(64\beta^2\log(14\beta)+\log b+2\log\max(1,\log b,H(J))).
\]
This fits (2) by $\log^+ x\le x$ for positive $x$. No input isogeny degree occurs.

### 1.2 Odd edges and the exact local saving

**PROVED-FULL [theorem | unchecked | class], exec: false.** Work over a discretely valued field with split branch points, residue characteristic different from 2, and the stable marked rational tree. Its lengths are in integer valuation units. The following local test also applies over a complex parameter disk. Call an edge even if either side has an even number of labels.

* An even edge forces positive toric rank after stable reduction. Across an odd edge of length $r$ the double cover has one ramified node, with smoothing length $r/2$ in the original units. When all edges are odd, the Jacobian is potentially good. The two inertia signs on positive-genus components adjacent across that edge differ for odd $r$.
* In particular for a good Jacobian in genus two the marked tree is smooth or has just one $3|3$ edge of **even** length. In the latter case the two components upstairs are elliptic. Conversely for a pure $3|3$ split of even length the remaining twist sign matters for good reduction over the chosen field.

Here are details of the reduction inputs. Use stable reduction, the description of the connected special Picard variety by normalization (torus rank the first Betti number of the dual graph), and specialization of $H^1$ for compact type. For the double-cover calculation one can work strictly henselian and make an even ramified extension. At a separating annulus put one disk at zero, the other at infinity. The equation up to a constant and a unit square there is $y^2=x^j$ for the number $j$ of enclosed roots, by extracting squares of the factors $1-a/x$ and $1-x/b$ on the open annulus. Equivalently use the two node parameters with product $\pi^r$ up to a unit. Even parity gives two edges, odd parity takes square roots of both parameters with product a square root of the smoothing parameter. On each side of an even cut the covering is connected through the branched leaves. Indeed a component with branch is connected upstairs, and an unbranched split component connects its two copies via a path to a branch. The two edges therefore form a cycle even after contracting unstable vertices. With only odd cuts every vertex sees a branch at every flag, hence at least four, by parity and stability. The upstairs graph is a tree.

To see the signs, use an integral coordinate centered on one side and rescale by $\pi^r$ across the edge. The vertical orders of the square classes in the two component equations differ modulo two by $jr$ (the enclosed linear factors scale, the outside factors retain their order). Changing homogeneous lifts or the denominator of the coordinate change adds even orders after the common twist is fixed. Dividing out the vertical powers uses square roots on components of odd order. Tame inertia acts by the corresponding hyperelliptic signs on their $H^1$. This also gives the sign test over the original field by good reduction and the Tate criterion. For six labels two stable trivalent-or-higher vertices with all flags branched already require six labels. More vertices would require at least eight.

A useful extension of the necessity is for a geometrically simple $J$ isogenous over the algebraic closure to $B$, over a common local field where $B$ is good. Nonpotential good reduction is impossible by isogeny invariance on rational Tate modules. If inertia acts with both signs on $J$, choose a geometric isogeny $a:B\to J$. On that module $\sigma(a)a^{-1}$ acts as inertia on $J$ since $B$ is good. It belongs to the division algebra $\operatorname{End}^0 J$. An element with an eigenvalue $1$ must equal $1$ since otherwise its difference from $1$ is invertible. Thus opposite signs are impossible. This argument does not require $a$ to descend.

**PROVED-FULL [theorem | unchecked | class], exec: false.** For each of the 20 triples $T$ choose any order and take $y_{T,i}$ for the three remaining labels as in the question. Use $A=\operatorname{mean}_T\sum_i h(y_{T,i})$, $U=\operatorname{mean}_T R_K(\{y_{T,i}\}_i)$, with $R$ the normalized finite union of $0,1,\infty$ contacts. The order of $T$ affects a height by at most $\log2$ and leaves contacts unchanged. A quartet has contact precisely when its induced tree has an interior edge. Its order is the length of that edge, by taking the valuation of the ratio of the two bracket products, contracting bivalent vertices. More explicitly the three pair-product orders have equal minima and their range is the contact order.

At a pure $3|3$ split only the two bases comprising a side miss. Each mixed base has two choices completing a $2|2$ quartet, both with the same order $r$. Thus for the normalized support $S_{\rm sep}$ of good separating primes of $B/K$ off 6, the raw order sum there per prime is $36r\ge72$. For one coordinate the sums of positive orders of $y,1-y$ and pole orders of $y$ cost at most $2h(y)+h(1-y)\le3h(y)+\log2$. Consequently
\[
 3A+3\log2\ge(72/20)S_{\rm sep},\qquad
 U_{\rm sep}=(18/20)S_{\rm sep}\le\tfrac34(A+\log2),\qquad
 U\le U_{\rm sep}+s+\log6.                                               \tag{3}
\]
Indeed good reduction over $M$ persists, and all remaining hits off 6 lie over its bad primes. If $A\le5U/4+E_*$, (3) leaves exactly
\[
                 A\le 20(s+\log6)+15\log2+16 E_* .                         \tag{4}
\]

**Boundary [theorem | unchecked | instance], exec: false.** For the monic sextic with roots $0,5^r,2\cdot5^r,1,2,3$ at 5 the outer reduction after removing the square is $y^2=x(x-1)(x-2)(x-3)$, and the inner chart $x=5^r X$ contributes $5^{3r}$ times a cubic with distinct roots $0,1,2$ times a unit reducing to $-6$. Thus $r=1$ gives 36, opposite signs and only potential good reduction, becoming good after adjoining $\sqrt5$. The raw sum then doubles in the new units. At $r=2$ the sum is 72, both signs are positive and the Jacobian is good already, with curve node thickness one. A ramified quadratic twist at $r=2$ changes both signs and destroys good reduction without changing any quartet. At a lone two-point collision the even edge excludes the prime from $S_{\rm sep}$.

### 1.3 A simple dependent family where even the discriminant at coefficient 5/4 fails

**PROVED-FULL [counterexample | unchecked | class], exec: false.** For every $j\ge0$ set
\[
 t=2^{1+11j},\quad w=(1+t)/(1-t),\quad z=-tw,\quad
 J_t=\operatorname{Jac}\big(Y^2=X(X-1)(X-t)(X-w)(X-z)\big).
\]
Take $F=\mathbb Q$, $A_{\rm amb}=B=J_t$, the canonical polarization and any of the prescribed markings. In (1) take $K=M(B[2])\subseteq\mathbb Q(J_t[3])$. The inclusion follows by base change to the full 3-torsion field, where the marked descent is identified with the original curve with its six rational labels. It does not require identifying the marked field with the torsion field.

**Geometric simplicity.** At 23 we have $2^{11}=1$ in the residue field and the reduced finite roots are $0,1,2,6,20$. Here is a small hand certificate for the Frobenius computation. For the product polynomial $G$, $\sum_x\chi(G(x))=4$ over $\mathbb F_{23}$. In $\mathbb F_{23}(\sqrt5)$ the sums on the rows $x+y\sqrt5$ for $y=0,\ldots,11$ are
\[
                  18,-1,-5,3,3,-5,-1,-1,11,7,3,-1 .
\]
To reproduce each row add the quadratic characters modulo 23 of $\prod_{a\in\{0,1,2,6,20\}}((x-a)^2-5y^2)$ for $0\le x<23$, using residues $1,2,3,4,6,8,9,12,13,16,18$ and value zero at zero. Reflect the nonzero rows, giving 44. By the finite-field curve zeta formula the characteristic polynomial is $X^4+4X^3+30X^2+92X+529$. For a root $\pi$, $\pi+23/\pi=-2\pm2\sqrt5$. Over $\mathbb Q(\sqrt5)$ the quadratic discriminant is $-68\mp8\sqrt5$, totally negative, of norm $4304=16\cdot269$, whose square root is outside the real quadratic field. Thus the quartic is irreducible and the root field is nonnormal (the two discriminants have different square classes). Its only quadratic subfield is real, since two quadratic subfields would make it biquadratic. No positive power of $\pi$ is real, since then its square at that power is the corresponding power of 23, whereas the polynomial has a 23-adic unit root by its reduction. Thus every power still has degree four. An elliptic factor over any finite extension would give a quadratic factor there. Specialization of an abelian subvariety at good reduction, equivalently injectivity on geometric rational endomorphisms, proves geometric simplicity in characteristic zero.

**The height and the union.** Write $h=h(t)$. As a function of $t$, each of the 15 quartets has a well-defined degree $m_I$ for any anharmonic choice. At $0,\infty,1,-1$ there is one triple edge and one pair edge, each of length one. The pair is nested in the triple at $\infty,-1$ and disjoint at $0,1$. At the two roots of $t^2+1$ the pairs are $(t,w),(1,z)$. This follows by substitution, using $w-t=(1+t^2)/(1-t)$, $z-1=-(1+t^2)/(1-t)$ and $z-w=-(t+1)w$. In particular at infinity $z-t=2t/(t-1)$ gives order two in the inverse chart. These are all collisions. A pair edge contributes to six quartets and a triple edge to nine. The degree of the pullback of the three marks is $3m_I$ even for a constant quartet avoiding them. Hence
\[
 3\sum_I m_I=4(9+6)+2(6+6)=84,\qquad
                    |A-(28/5)h|\le 1000 .                               \tag{5}
\]
Indeed each quartet occurs four times. In the homogeneous lifts of degrees $0,0,0,1,1,2$ the two bracket products have degree at most four and coefficient sums at most 256. After removing a primitive common factor, coefficient logs are at most 20 by the elementary factor bound (Mahler measure at most the coefficient sum, a degree-$m$ factor costs at most $2^m$ times its measure, including powers at infinity). The upper height error is at most $20+\log5$. For degree $m>0$ the adjugate of the Sylvester matrix gives lower error $(2m-1)20+\log((2m)!)$ by expressing its determinant times each pure power of degree $2m-1$ in the two forms. The determinant cancels by the product formula. The constant case is immediate.

Outside $2,3$ and primes dividing $t^4-1$, the original equation is smooth with distinct branches. Put $L_3=\mathbb Q(J_t[3])$, of degree at most $3^{16}$. It is unramified outside this same support. For every prime, the normalized support of **all** primes of $K$ above it plus the tame part of the different equals $\log p$ by $\sum ef=[K:\mathbb Q]$. The wild excess summed over primes is at most $\log[L_3:\mathbb Q]$ since all indices divide that degree. Consequently
\[
        U+\delta_K\le4h+\log6+16\log3,\qquad
 A-\tfrac54(U+\delta_K)\ge\tfrac35 h-1100.                               \tag{6}
\]
All field degrees here, including $d\le15^{16}$, stay bounded. Thus no additive function of the degrees, even with an extra $\epsilon A$ on the right for $0\le\epsilon<3/28$, saves this version. All charts are algebraically dependent with uniformly small relations. For example every chart coordinate is a quotient of degree at most four as above. The monomials of total degree at most 20 in any two, cleared by both denominators to power 20, give 231 polynomials of degree at most 160. A nontrivial rational relation follows by minors, uniformly in $j$. No asymptotic pointwise avoidance can be inferred from changing the base.

### 1.4 One priced scalar with no exceptional cut

**PROVED-FULL [implication | unchecked | class], exec: false.** The sole abc assumption in §§1.4–1.7 is [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.ABC.Effective.log_radical_bound], *RA:21–28,59–64* *(pinned Tier-1 external import)*, at the *manifest pin* *(pinned Tier-1 external import)*. For $0<\eta<1/2$ set
\[
 T(\eta)=2^{\,2^{\,3\cdot2^{50\lceil64000/\eta\rceil}}},\qquad T=T(1/32).
\]
For a nonzero signed integer triple of sum zero, divide by the common gcd, change sign and permute. RA for the resulting coprime positive sum gives $(1-\eta)$ times its original projective height at most the log radical of the primitive product plus $T(\eta)$, also below threshold.

For $u\notin\{0,1,\infty\}$ of degree $a$, take the primitive homogeneous minimal polynomial $p$ and its three values $p_i$ at $0,1,\infty$. Write $h_3=h([p_i])$. The following explicit test will be denoted $N_\eta(u)$. Require nonzero integers $l_i$ with
\[
 \sum_i l_i p_i=0,\qquad
 (1-\eta)(a h(u)-h_3)+3\log\max_i |l_i|\le\eta a h(u)+(2a)^{100}.
\]
It holds on every rational $u$, and whenever $u^a$ is rational, since the primitive polynomial then has just two terms and the middle evaluation is the sum of the other two. It gives
\[
             (1-2\eta)h(u)\le R_{\mathbb Q(u)}(u)+T(\eta)+(2a)^{100}.      \tag{7}
\]
Indeed every prime of $\prod p_i$ supplies a place contacting a mark by factoring into locally primitive linear factors and using multiplicativity of the Gauss norm. Its log therefore costs at most its contribution to $a R_{\mathbb Q(u)}$. Divide the evaluation and multiplier triples separately by their contents. The gcd $c$ of the three resulting products divides the lcm of the reduced multipliers by choosing a unit evaluation at each prime. New primes from those multipliers absent from the original evaluations are coprime to $c$ by primitivity of the multipliers. Their product times $c$ thus divides that lcm. The primitive height is at least $h_3-\log c$. Apply RA as above, paying at most $3\log\max|l_i|$ for the combined loss. This rederives the transfer behind *W20:4632–4672* *(private archive)* with the slack used here. The test is substantive. For a root of $X^2-NX+1$ with integer $N>\exp(4^{102})$ the evaluations are $1,2-N,1$, any such relation costs $\max|l_i|\ge(N-2)/2$, and $2h(u)\in[\log(N-1),\log N]$. Thus $N_{1/32}$ fails.

**Why (6) does not break a high threshold [implication | unchecked | class], exec: false.** On its sequence RA actually forces a large $\delta_K$. For $h=\log t$ the total excess of orders over the radical of $t^4-1$ is at most $h/8+\log2+T$, by RA at $1/32$ for $1+(t^4-1)=t^4$. Thus the primes of order exactly one in $t^2+1$ weigh at least $(7/4)h-2(\log2+T)$, as repeated powers cost at most twice the excess. They are off 6. At each, the original curve has two independent nonseparating nodes of thickness two. Indeed the special normalization is connected (two remaining simple branches), and completing the square at each colliding pair gives the square of its difference as smoothing parameter up to a unit.

Use here the classical tame Picard–Lefschetz formula for split nodal curves, after unramified base change to split the nodes. On 3-torsion an inertia generator acts by the product of the two commuting transvections with coefficients 2 on independent vanishing cycles (two loops on one vertex), hence has order three. Over $K$ the original and marked curves differ by a twist acting trivially on 2-torsion, since both have all branch labels. Such an automorphism fixes the six labels by faithfulness on pairs, hence is at most the hyperelliptic sign by Torelli. Thus the original 3-torsion representation over $K$ is scalar up to sign because the marked one is trivial. Every index over such a prime is divisible by three. It follows that
\[
           \delta_K\ge (7/6)h-(4/3)(\log2+T).
\]
This diagnostic uses the stated local monodromy formula in addition to RA. Neither (6) nor the price proof needs this lower estimate.

### 1.5 Direct prices, including the violating locus

**PROVED-FULL [implication | unchecked | class], exec: false.** Under the stated comparison inputs and RA, each of the following actual representatives satisfies
\[
                H(B)\le P^{100} T (2d)^{1000} W .                         \tag{8}
\]
There is no restriction on the ambient degree, on multiplicities, or on the degree of the marking polarization.

1. Let $\beta=2$, $B\sim_{\overline{\mathbb Q}}J_t$ of §1.3 for **any** algebraic parameter with distinct labels, $u=t^4$ of degree $a\le720d$ passing $N_{1/32}$. At a place over $p>3$ of $\mathbb Q(u)$ contacting a mark, extend to $t$ and then a common field with $k$. The parameter meets one of $0,\infty,\pm1,\pm i$. The collisions in §1.3 persist with lengths multiplied by the contact order in the parameter, since all the relevant leading differences are units off 2. There is always a pair edge. The Jacobian is bad over every extension at this place, forcing at least one bad prime of $B/k$ over $p$. Even counting all places over $p$ costs at most $\log p$. Thus $R_{\mathbb Q(u)}(u)\le dS+\log6$. Now $4h(t)=h(u)$, $h(w)\le h(t)+\log2$, $h(z)\le 2h(t)+\log2$, and $[\mathbb Q(t):\mathbb Q]\le4a$. Apply (7) and (2), using $(1440d)^{100}\le P(2d)^{100}$. This pays for the whole counterexample, even with the $\delta$ term omitted.

   For every $a\ge1$ choose a positive integer $r\equiv2\bmod4$, $r\equiv2^{4a}\bmod23$, and $t^{4a}=r$. Eisenstein gives degrees $4a,a$ for $t,u$. A place with $t\equiv2\bmod23$ exists by lying over the corresponding ideal in $\mathbb Z[t]$, even if 23 divides $a$. The same good simple reduction proves simplicity. Take $F=\mathbb Q(t)$ and ambient $J_t$ for actual records of unbounded parameter degree.

2. Let $\beta=2$ with geometric principal polarization as in (1). In some branch coordinates write the labels $\infty,0,1,b,x,y$ with $h(x)\ge h(y)$ and
\[
                     h(b)\le h(x)/64+(2d)^{100}W .
\]
Require $N_{1/32}$ on $x,x/b,(x-1)/(b-1),(1-b)x/(x-b)$ only. These degrees are automatically $\le720d$. There is no test on $y$. For a geometric isogeny variant it suffices that **all** the labels are rational and $B\sim J$ for this configuration. In that case do the computation over $M$ with the rational $J$ and the division-algebra argument of §1.2, replacing $\delta_K$ by $\delta$.

   These four functions correspond to the choices of three out of the four fixed labels. Each height is at least $h(x)-2h(b)-\log 4$ by the inverse fractional linear maps. Outside primes over 6, bad primes and the contacts of $b$ (cost $\le3h(b)+\log2$), a hit at a good prime forces $x,y$ to approach the **same** fixed label. Indeed the four fixed labels stay distinct, so a $3|3$ edge must put both moving points with one fixed label. Exactly three of the four functions hit. The local order of the normalized bracket of $x,y$ is at least two, since the four fixed labels already give a smooth central chart. Its total positive finite weight is $\le h(x)+h(y)+\log2$ by the product formula. Average (7) and allow $\delta_K$ for support loss, obtaining
\[
 \tfrac{15}{16}(h(x)-2h(b)-\log4)
 \le \tfrac38(h(x)+h(y)+\log2)+3h(b)+\log2+s+\log6+\delta_K+T+(1440d)^{100}.
\]
   The coefficient left on $h(x)$ is at least $3/16-5/64>1/10$. With (1) this gives $h(x)\le 100P T(2d)^{100}W$, hence (8) by (2). In particular the two moving points can vary independently on the rational four-fixed-label slice. For a concrete instance take $t=2$ in §1.3, $b=-3,x=6,y=2$. A collision $x=y$ is excluded, and the bound still works at equality of the two heights.

3. For $\beta=1$, take the actual elliptic $B$ with $j=0,1728$ or $N_{1/32}(u)$ at $u=j/1728$. This includes every rational $j$. Set aside the two constant cases. At good places of $M$ off 6 a unit-discriminant equation gives $u=c_4^3/(1728\Delta)$ and $u-1=c_6^2/(1728\Delta)$. Thus finite zero contacts there cost at most $h(u)/3$, one contacts at most $(h(u)+\log2)/2$, and there are no poles there. Since $u\in M$, (7) gives
\[
 (15/16-5/6)h(u)\le s+\delta+\log6+\log2+T+(2f)^{100}.
\]
   To pass to (2), a Legendre parameter $\lambda$ solves $256(1-\lambda+\lambda^2)^3-j\lambda^2(1-\lambda)^2=0$ with $h(\lambda)\le h(j)+20$ by the root bound. This proves (8) also in the two constant cases. For $g=1$ use §1.7's weaker comparison.

### 1.6 A price on whole rational families, allowing separating degenerations

**PROVED-FULL [implication | unchecked | class], exec: false.** Under the comparison inputs and RA, let $1\le\beta\le g$. Take any $2\beta+2$ labelled rational functions on $\mathbb P^1_{\mathbb Q}$, generically distinct, including $0,1,\infty$, given by coprime pairs of integral homogeneous forms of matching degree $\le q$ and log coefficient maximum $\le q$. Constant maps are allowed. For **every** rational parameter $t$ with distinct specializations and **every** actual $B$ geometrically isogenous to the resulting hyperelliptic $J_t$, one has
\[
 H(B)\le F_2(X)(2d)^{1000}W,\qquad X=q^{20},\qquad
 F_0(v)=2^{(2v)^{100}},\quad F_{j+1}(v)=F_j^{\circ v}(v).                  \tag{9}
\]
This uses the numerical convention *W20:1759–1764* *(private archive)*. The weaker printed comparison suffices for this constant. The proof also covers $E=\mathbb Q(t)$ of degree $e\le720d$ if $\delta_E\le P(2d)^{100}W$ and the single Belyi value below passes the specified test when outside the marks. For example if $t$ is recovered by a rational inverse over $\mathbb Q$ from actual normalized genus-two labels in (1), the degree and different conditions follow automatically. The test on the value still matters.

**Weighted bad parameters.** If all maps are constant use (2) directly. Otherwise at the finitely many complex collisions compute the marked tree over the parameter disk. Let $\mathcal N$ be the parameters having an even edge, $\mathcal O$ those without even edges but with some odd edge of odd integer length. Both sets are Galois stable. Write $b=|\mathcal N|, c=|\mathcal O|$. Then
\[
                                b+c/2>2.                                 \tag{10}
\]
For precision the classical complex inputs are the period map and Torelli for smooth curves, and extension of the Jacobian as an abelian scheme at stable compact-type fibres. By §1.2 the period map at all collisions outside $\mathcal N$ has a limit after finite base change in Siegel space, and the projective monodromy is trivial except possibly for an involution at $\mathcal O$. In fact adjacent signs agree at every even-length odd edge. Even a common negative sign acts trivially on the period domain. On the punctured base one can use the equation with the labelled linear factors, allowing an additional common sign at poles of the equation. Any single-valued period lift extends across these compact-type punctures by descent from the finite disk cover.

If $b+c/2\le2$ and $c=0$, the sphere with $b$ punctures has universal cover the sphere or plane. For $c=1,2$ take a double cover branched at those points, adding one other branch value for $c=1$. This is a sphere with at most two punctures above $\mathcal N$. For $c=3,4$ one has $b=0$, and adding a fourth branch value if needed gives an elliptic curve. In all cases the universal cover after filling the compact-type points admits a holomorphic lift of the period map, since the local projective monodromies there have been killed. The bounded realization of Siegel space makes the lift constant. Torelli (the elliptic invariant for $\beta=1$) and the finitely many orderings of the branch configuration then force all normalized maps constant. This proves (10). The boundary $b=2,c=0$ is thereby excluded. The family in §1.3 has $b=6,c=0$. A pure odd split of length two has weight zero in (10).

**Specialization with exact orders.** Put $\mathcal D=\mathcal N\cup\mathcal O$ and use primitive squarefree homogeneous equations for these two sets over $\mathbb Q$ (equation 1 for an empty set). Off rational primes of total log weight $\le X$, a contact of $t$ with either set of order $l$ in $E$ multiplies the tree lengths at the corresponding root by $l$. To verify this, multiply all nonzero pair brackets as forms on the parameter line. Discard primes over 6, primes of the individual map resultants, the content and the leading finite coefficient after stripping infinity, and primes of the discriminant of the squarefree finite product, including its leading coefficient. Constant pairs can be primitive. Off these primes roots are separated in the unramified closure, the given lifts remain primitive at a primitive input and each bracket order is its root multiplicity times $l$. The bracket orders on quartets determine the tree and lengths, since an interior edge can be isolated with two leaves chosen in distinct directions at each end. The product has degree $\le q^4$ and log coefficient sum $\le q^4$ by expansion. Its primitive factors have log coefficient maximum $\le 3q^4$ by the factor bound of §1.3. The resultant determinants have size at most $2q^4$ with entries of log size $\le4q^4$, and fewer than $q^4$ such tests suffice. This fits $X$, also for a root at infinity.

Each contact with $\mathcal N$ forces a bad prime of $B/k$ over the rational prime by §1.2. Charge all rational primes under bad places at most $dS$, just once. For $\mathcal O$ with odd $l$ at any remaining place $v$ of $E$, $B/M$ is good above that rational prime off 6. Every extension of $v$ to $ME$ must have even ramification index, by the opposite-sign obstruction for the simple isogeny class. Hence its normalized weight downstairs costs at most twice the relative different contribution. The sum costs $\le2(\delta_{ME}-\delta_E)\le2\delta$. For even $l$ charge half the order. The sum of all orders against the primitive equation of $\mathcal O$ is at most $c h(t)+X$ by the product formula with locally normalized inputs. Thus, including the exclusions,
\[
                    R_E(t;\mathcal D)\le dS+2\delta+c h(t)/2+2X.          \tag{11}
\]
The notation on the left counts the finite union for the reduced equation. In particular an odd edge that becomes separating at a good prime has incurred **no bad-prime charge for that reason**.

**Sharper subcase.** If $\mathcal N$ contains three rational points, take the fractional linear map $\psi$ normalizing them to $0,1,\infty$. For all $e\le720d$ and $N_{1/32}(\psi(t))$ one gets (8) directly without a $\delta_E$ hypothesis. Indeed the three primitive pairs have heights at most $X$ by the factor estimate. The bracket formula and the adjugate inverse cost $\le10X$ in height, and the primes of the three pair determinants cost $\le10X$. Hence $h(t)\le h(\psi(t))+10X$ and $R_E(\psi(t))\le dS+11X$, since off the exclusions every contact specializes an even edge. Apply (7) over $\mathbb Q(\psi(t))=E$ and then (2), with $qX<P$. This includes all rational parameters.

For example the labels $\infty,0,1,2,t,-2t$ have $\mathcal N=\{1,2,-1/2,-1\}$ and $\mathcal O=\{0,\infty\}$. Integers $t\equiv-3\bmod23$ give the good simple witness of §1.3. At 5 the monic quintic at $t=825$ has a pure triple of length two with unit outer twist and good Jacobian, whereas $t=250$ has length three and opposite signs. Both are in the same priced class. The one-half treatment in (11) distinguishes the two valuations, and the three-rational-point argument can avoid both of them.

**Rational scalar construction and cost.** There is a polynomial $\phi\in\mathbb Q[Z]$ of degree $m\ge1$ with all branch values in $\{0,1,\infty\}$ carrying $\mathcal D$ into those marks. The following construction fixes the size, including the cost of auxiliary roots. Start with $\mathcal D\cup\{\infty\}$. While there are $a'>0$ nonrational values, apply the monic polynomial with exactly these roots and keep the images of the current set and all branch values. At most $a'-1$ nonrational values remain, since only finite critical values can supply them. For rational finite values, send the extremes to 0 and 1 by an affine map. If there is an interior value $a/(a+b')$ in lowest terms, follow by
\[
             Z\longmapsto (a+b')^{a+b'} Z^a(1-Z)^{b'}/(a^a b'^{\,b'}).
\]
Its branch values are among the three marks and it reduces the finite cardinality by at least one. Continue to at most two finite values and normalize them. This also works with any order of interior choices. All earlier branch values are carried along.

Here are explicit overestimates. Track list length, maximum absolute log height of values, degree and joint affine log coefficient height of the composed polynomial, initially $\le X$ by the factor bound. One round from a common bound $v\ge X$ fits $F_0(v)$. Indeed a monic product of at most $v$ roots has coefficient height at most $v^2+v\log2$ by local multiplication. The affine normalization costs at most $10v$ in height per coefficient and the interior rational has height at most $10v$, so $a+b'\le e^{10v}$. Either step polynomial has degree and coefficient height $\le e^{50v}$ by binomial expansion. For a polynomial of degree $l$ and affine coefficient height $h_0$, a finite critical point has height at most $h_0+2\log(2l+2)$ by the root bound for the derivative. Evaluation costs $\le l h(Z)+h_0+\log(l+1)$. Composition with the old polynomial costs at most $h_0+l(v+\log(v+1))+\log(l+1)$ in affine coefficient height by the same local sum bound. All these sizes and the new list length fit even $e^{500v}$. The first phase takes at most $X$ rounds. With $V=F_1(X)$ the rational phase needs at most $V$ further rounds, including final normalization. Thus $m$ and coefficient height are $\le V'=F_1(V)$.

Use the scalar test $N_\eta(u)$ with $u=\phi(t)$ and $\eta=1/(8m)$. For $t=\infty$ or $u$ a mark use the elementary root bound directly, $h(t)\le 10(V'+1)$ for finite $t$. Otherwise let $Z_*=F_1(V')$. The reduced preimage has degree $m+2$ by Riemann–Hurwitz. Write $\phi$ as a primitive homogeneous pair, including the denominator proportional to the $m$th power of the infinity coordinate. The product of numerator, denominator and difference has degree $3m$ and log coefficient sum $\le10(V'+1)$. A prime hitting a mark divides the normalized value of some factor or the content. Outside $\mathcal D$ the reduced remaining factors cost at most $(m+2-b-c)h(t)+Z_*/10$ including the content, by the same primitive factor and product-formula bounds. A reduced equation of $\mathcal D$ is exactly a product of the corresponding primitive rational factors up to sign. The Sylvester bound of §1.3 gives $h(u)\ge m h(t)-Z_*/10$. Also $T(\eta)<Z_*/10$ by its displayed three exponentials. Apply (7), charging at most $\delta_E$ for lifting its radical to $E$, then use (11). This yields
\[
 (b+c/2-2-1/4)h(t)\le dS+2\delta+\delta_E+(2e)^{100}+Z_* .                 \tag{12}
\]
The coefficient is at least $1/4$. Each evaluated branch has height $\le q h(t)+q+\log(q+1)$, also valid at infinity. Substituting in (2) proves (9), since $P^{10}Z_*<F_1^{\circ4}(X)<F_2(X)$. All zero-dimensional omissions of this scalar construction were paid by the root bound. No height of a Vojta cut is used.

### 1.7 Paying the printed integer

**PROVED-FULL [implication | unchecked | universal], exec: false.** Write $A_j(v)=\operatorname{ack}(j,v)$ with $A_0(v)=v+1$, $A_{j+1}(0)=A_j(1)$ and $A_{j+1}(v+1)=A_j(A_{j+1}(v))$. For $g\ge2$, $P^{100}T\le2^{A_4(g+2)}$. Indeed $A_3(v)=2^{v+3}-3$, $A_4(2)=2^{65536}-3$ and $A_4(4)=2^{2^{2^{65536}}}-3$, which dominates $100q+\log_2 T$ at $g=2$ with slack greater than a factor two. Each increment thereafter more than doubles the sum's required growth, since $q$ increases by at most a factor four and $A_4$ increases by more than eightfold. Thus (8) meets (5) itself.

More generally suppose **each** actual representative has $H(B)\le F_4(X)(2d)^{1000}W$. This includes a mixture of (8) and (9). Put $R_i=\max(1,S_i,\delta_i/(16d))$ and $L=\max(1,\max H(B_i)/R_i)$. Since $W_i/R_i\le2+16d\le(2d)^6$, we have $L\le F_4(X)(2d)^{1006}$. For $v\ge10^6$, $F_0(v)\le A_4(v)$ by the displayed recursion. If $F_j(v)\le A_{4+j}((j+1)v)$ for $j<4$, it is bounded by two iterations of $A_{4+j}$ at $v$. Iterating $v$ times and using $A_{5+j}(v)\ge v$ gives $F_{j+1}(v)\le A_{5+j}(3v)$ (for $j=0$ one iteration suffices and gives $A_5(2v)$). Thus $F_4(X)\le A_8(5X)\le A_9(g)$ since $A_9(g-1)\ge A_8(g)>5X$ (start at 1 and each increment beats $2^{80}$). Taking logs to base $2D$ gives
\[
 \log_{2D}\big((2DL)^{2^{28}(g+1)^5}\big)
 \le 2^{28}(g+1)^5(1+A_9(g)+1006(1+16g^2))
 < A_9(g)^2 < A_{10}(g)\le A_{32}(g).
\]
Here $15^{4g^2}<2^{16g^2}$ and already $5X>2^{32}(g+1)^5(1+1006(1+16g^2))$. This is solely the requested numerical comparison. It does not assume any disposition of projected counting.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 What the simultaneous estimate would buy

**CONDITIONAL-PREPRINT [implication | unchecked | class], exec: false.** The unverified arithmetic input is precisely *W20:1779–1800* *(private archive)*, (87), restricted to $r=1,3$ and marks $0,1,\infty$. With $u_0\ge x_0\ge10^6$, $r\le x_0$, coordinates of height $\le x_0 H_0$ over a field of degree $n$, require $H_0\ge F_2(x_0+u_0)(2n)^{1000}(1+\delta_K)$ and no nonzero polynomial over the field of total degree $\le F_2(x_0)$ and affine coefficient height $\le H_0/u_0$ vanishing on the tuple. The conclusion used is $\sum h(y_i)\le R_K(\{y_i\})+H_0/x_0$. This has zero gate credit. The finite grouping at *1828–1852* *(private archive)* saves $\sum_i v_i-1$ per prime before rounding, because a common multiplicity consumes one support unit. But *1892–1914* *(private archive)* still needs a nonzero derivative multiplier at the tuple and the paper transport estimates. The smallest arithmetic gate here is the stated restricted (87), including the varying-degree polynomial loss and simultaneous nonvanishing. Its W/VJ/AC derivation is unverified. Neither the algebraic logarithmic Jacobian (94) at *1921–1936* *(private archive)* nor the record argument at *3435–3476* *(private archive)* supplies this gate independently, as explicit at *6369–6374* *(private archive)*.

For the actual surface of (1), take $x_0=X$, $b_0=F_2(X)$ and $u_0=b_0^5$. It suffices that one base tuple avoid degree $6b_0$ at affine coefficient height $2A/u_0$. Set $H_0=A$. If it is below threshold the bound follows directly. Otherwise every height is $\le20A$. Pull back any forbidden relation in another chart by the birational change of bases. Each new coordinate is a ratio of two bracket products of degree at most two and coefficient sum at most four. Clearing three denominators to power $b_0$ gives a nonzero polynomial of degree at most $6b_0$ and affine coefficient height $\le A/u_0+3b_0\log4+3\log(b_0+1)\le2A/u_0$. Thus (87) would give $A\le U+A/X$, so $A\le5(s+\log6+1)$ by (3). In both ranges
\[
                H(B)\le F_4(X)(2d)^{1000}W .
\]
Indeed $F_2(X+u_0)\le F_2^{\circ3}(X)\le F_3(X)$, $n\le720f$, $1+\delta_K\le 12(d/f)W$ and $f^{1000}(d/f)\le d^{1000}$. The threshold was paid even in the small-height range.

**Nonvacuity of this avoidance class [theorem | unchecked | class], exec: false.** Put $l=6b_0$. Take exponents $e_1=2$, $e_2$ the first integer $>2l$ congruent to 5 modulo 22, $e_3$ the first integer $>l(e_1+e_2)$ congruent to 18 modulo 22. With $m\ge5$, $m\equiv5\bmod23$, take branches $0,1,\infty,m^{e_i}$ for $i=1,2,3$. They specialize to the same simple witness at 23. All monomials of degree at most $l$ have distinct exponents in $m$ by construction. Substitution thus gives a nonzero univariate polynomial with the same affine coefficient height. A root has height at most that coefficient height plus $\log2$ by the local root bound. But each cross ratio has height at most $4e_3\log m+2\log2$ by bracket products, so $2A/u_0<(\log m)/4$. This proves avoidance over $K$ itself. It asserts no lower bound on $A/(1+\delta_K)$, which the two-range test does not require. At the other extreme §1.3 fails avoidance in every chart for large $j$.

**Dependent cases under only the scalar part [implication | unchecked | class], exec: false, CONDITIONAL-PREPRINT.** With $H_0=h(u)$ in one variable, the same root bound makes the exclusion automatic above threshold. Thus for every $u\in K\setminus\{0,1\}$ and $x_0\ge10^6$ the unverified scalar part alone would give
\[
 (1-1/x_0)h(u)\le R_K(u)+F_2(2x_0)(2n)^{1000}(1+\delta_K).
\]
Use $x_0=X$ on the four functions in §1.5(2) over (1) to remove all four rational tests. In §1.6 take $E$ as the field, $e\le720f$, $\delta_E\le P(d/f)W$, and $x_0=(V')^2>8m$. This removes the Belyi-value test in (12), since $F_2(2x_0)\le F_2^{\circ2}(X)$ and the power of $f$ absorbs $d/f$ as above. Both fit §1.7. These are restricted implications. The missing gate for these extensions is the one-variable statement with the indicated degree and slack, even without any simultaneous hypothesis.

### 2.2 Limits of the numerical conclusion and checks

**OPEN [conjecture | unchecked | class].** For arbitrary actual principally polarized simple surfaces an adequate remaining input is
\[
 A\le \tfrac54 U+F_2(X)(2n)^{1000}(1+\delta_K)
\]
on configurations outside the priced classes, with the same $K$ as (1). Equations (1)–(4) and §1.7 would pay for it. The degree dependence in this display is essential to the scope of the open question. Neither (6) nor the simultaneous estimate proves or disproves this input. Low-degree relations with large moving coefficients, general dependent surfaces, and parameters without the scalar test remain uncovered. For nonprincipally polarizable varieties the isogeny cases explicitly stated above are the only extensions here. There is no blanket result for all elliptic representatives or for nonhyperelliptic higher dimensions.

**Verifier limits [theorem | unchecked | finite_test], exec: false for the proofs.** Local integer cross-products reproduce 18 hits and the raw totals 36 and 72 at 5. As further order diagnostics, replacing $t$ by $20$ at 19 and $4$ at 17 in §1.3 gives respectively 19 charts with total 60 and 20 with total 48. For each ordered base $a,b,c$ and remaining $i$ use the primitive fraction $u/v=[ai][bc]/([ci][ba])$ and add the orders of $u,v,u-v$. The row sums at 23 were also checked by direct residue arithmetic. These finite tests check the indicated values only. They do not establish descent, inertia, the period or theta arguments, the external inequalities, the uniform estimates, or any Lean statement. No proof relies on numerical search or floating-point extrapolation.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class], exec: false.** The weight in (10) suggests working directly on a dependent surface with the divisor of even degenerations at coefficient one and odd-length separating degenerations at coefficient one half. A quantitative lower bound for its log canonical height along the actual parameter point would have to control ramification of the chosen projection and price its own exceptional curves. The curve proof works because the Belyi map loses precisely $m+2-b-c$ extra marks. No analogous surface cancellation is supplied here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**REFUTED [counterexample | unchecked | class], exec: false.** Averaging away dependence at slope $5/4$ with error at most $(5/4)\delta_K$ plus a degree-only constant fails by (5)–(6), even at ambient $D=1,g=2$. This does not refute the guarded (87), its high threshold, a price with a larger different allowance, or CP036 (5). The counterexample has bad Jacobian primes of its own and is paid by §1.5(1).

**BARRIER [counterexample | unchecked | instance], exec: false.** Pairwise averaging alone has a sharp equality test. Give each of the ten $3|3$ cuts weight one and length two. Each quartet is indexed by its omitted pair. It hits precisely when the pair is separated, on six cuts, twice for each pairing of the quartet. The three order budgets are thus four each. Give each quartet height four. This satisfies all scalar order bounds, with $A=12$, $S_{\rm sep}=10$ and $U_{\rm sep}=9$. For two distinct omitted pairs, four cuts separate both if they are disjoint (split all three pairs), three if they overlap (put the common label opposite both others and choose two companions). The union costs respectively eight or nine against a height sum eight. Thus even all distinct-quartet pair inequalities at slope one, together with these order budgets, admit arbitrary scalings. This is a countermodel to that linear deduction only. It asserts no arithmetic realization.

**Proposed errata rows inside this report only.** These scope the tested extrapolations. They change no pinned source verdict.

| Source | Attempt | Verdict | Witness and surviving scope | Evidence |
|---|---|---|---|---|
| W23 Row 25 separating charts | Delete avoidance by averaging with $A\le5(U+\delta_K)/4+C(n)$ | `REFUTED` [unchecked] | $t=2^{1+11j},w=(1+t)/(1-t),z=-tw$. Excess at least $3h(t)/5-1100$ with bounded degrees and simple reduction at 23. Larger different error remains open. | This report §§1.3,1.5 |
| W23 Row 25 pair fallback | Strict saving from scalar orders and every distinct-quartet pair union alone | `BARRIER` [unchecked] | Ten equal depth-two cuts, height four per quartet, pair unions eight or nine. Numerical cone only. | This report §4 |

## 5. DO-NOT-REDO & KILL CRITERIA

* IF a step counts a good separating prime as bad for $B$, THEN discard that step. At $5,r=2$ the good Jacobian already exhibits the error.
* IF a simultaneous argument simply deletes the polynomial test with degree-only additive cost or at most the different allowance in (6), THEN reject it on the simple family of §1.3.
* IF only scalar orders and distinct-quartet pair union constraints enter a claimed strict gain, THEN apply the ten-cut equality test first.
* IF a parameter price uses the discriminant of a convenient ground field, THEN require an explicit transfer to $\delta_M,S$ or a stated restricted hypothesis such as §1.6 before using it.

**GAP | cheapest falsifier | escape.** On a dependent two-dimensional locus with no small fourth fixed label, a uniform numerical different allowance as in §2.2 is missing. Test any proposed gain on the balanced ten-cut data and any proposed exceptional-curve treatment on §1.3. A route past both tests is to bound the height on the surface using the weighted degenerations in §3 and give a separate numerical estimate on each excluded curve, including its field of parametrization.

```yaml
completion_record:
  proved: "[implication | unchecked | class] For every actual simple representative in §§1.5–1.6, under the stated classical inputs and RA, (8) or (9) holds in every ambient degree. For any list wholly covered, the weaker printed comparison holds. [theorem | unchecked | class] Good separating hits off 6 have even order and obey (3)."
  open_assumptions: "No universal numerical price. Explicit external comparison and reduction inputs in §1, RA at its frozen statement. W20 (87) only CONDITIONAL-PREPRINT in §2. General dependent surfaces, unrestricted fields and other simple types remain open."
  hunches: "Use the weight one-half along odd-length separating degenerations on a dependent surface and price exceptional curves separately."
  refuted: "[counterexample | unchecked | class] Unrestricted A <= 5(U+delta_K)/4 plus any bounded-degree constant fails on a simple genus-two family. Pair-only linear constraints have a scalable equality model."
  do_not_redo: "Do not charge good separating reduction to S. Reject low-error averaging on (6) and pair-only strict savings on the ten-cut test."
  gate_c_delta: "Gate C 0/6 anchors and 0/41 files. Gate D 0/6 anchors and 0/41 files."
  research_leverage: "HIGH — a simple-family obstruction to the unguarded average and a separate explicit price on bounded rational hyperelliptic families including geometric isogeny classes."
  audit_needed: "Independent review of the local signs, finite-field witness, height conventions, weighted period argument, specialization, scalar transfer and constants. No author certification."
  next_attack: "On a dependent surface prove a numerical log canonical height gain with half-weight odd degenerations that separates the ten-cut equality model."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w3_sep_price5.md e857089efe6235e4a38a4ad4066231dfc3e2928ce2c7fa6367c3ed79e56cbdb6"
```
