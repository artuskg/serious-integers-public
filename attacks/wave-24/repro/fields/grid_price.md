# A rank obstruction on genuine rational grids

## The test

Write t = j+1, n = 3t, E = 18jt, ε = 1/E. Use j = 4 or 3 separately.
In (0,1) write z = A/H reduced, B = H−A. On a triple take the six W entries
(AᵢHₖ−AₖHᵢ) times Aₗ or Hₗ, one pair i<k at a time, and augment W by the six
AᵢBₖHₗ to form P. For a nonzero list use h = log(max absolute entry / positive gcd).
This clears the same factor ∏Hᵢ in each list, so the formula includes every finite prime,
also 2, 3 and the primes in denominators. The list W vanishes precisely for an all-equal
triple. With m,M the extreme z in a legal triple,

    exp(h(P)−h(W)) = M(1−m)/(M−m) · gcd(W)/gcd(P) ≥ 1.

Indeed the two infinite maxima after normalization are M(1−m) and M−m, and gcd(P)
divides gcd(W). On k distinct rationals the number of ordered tests is (k³−k)^t.
The exact score is

    S = (1−1/E)∑ log Hᵢ + ∑blocks (h(P)−h(W)) − log rad(∏ Aᵢ Bᵢ Hᵢ).

Equation (6) means S ≤ −64t. Call a set bad if all its tests have S > −64t.
Write G for the union of its test rows over **all** finite bad sets, bⱼ for the supremum
of their sizes, and I for the rational polynomial ideal of G. A common annihilator
of individual degree d gives bⱼ ≤ d+1 by multiplying by the product of first-minus-second
differences and interpolating on the full grid. A local degree k−1 is attained by
multiplying the three Lagrange indicators of one letter in the first block. These facts
do not identify the collective degree with bⱼ−1.

## The forced pair equations

Let s = E−n+1. For each unordered pair of slots take the following curves in coordinates
X,Y. Allow coordinate swaps and independent complements z ↦ 1−z. Deduplicate associates.

* Pairs of powers have X = u^a, Y = u^b, with a,b positive coprime and a+b ≤ s.
  Use X^b−Y^a. The pair (1,1) gives just X−Y and X+Y−1.
* A second family has X = u^a, Y = (u/(2−u))^b, with a,b positive, b even,
  a+b ≤ s. **No** coprimality restriction. Use the resultant in u of
  u^a−X and (2−u)^b Y−u^b.

Let F be the product of the distinct equations over all pairs. The following is an exact
factorization of the annihilator problem. Put G° = {x in G with F(x) ≠ 0} and use
d(S) for minimum maximum individual degree, infinity if no nonzero polynomial exists.

    I = F · I(G°),       d(G) = D + d(G°),       D = deg per slot of F.       (A)

**Arithmetic proof that the equations are compulsory.** Use u = 1/H with H = 2^p,
and fill the other n−2 slots by 2^(−qᵢ). Choose the n−1 integer parameters independently
from disjoint subintervals of [N,721N/720] with N arbitrarily large. Any complements on
the pair are harmless because they preserve denominators and contacts. Distinct parameters
are allowed to yield equal letters. For density one may avoid any accidental coincidences
with the remaining slots by choosing the qᵢ below p. Only the forced diagonal then
repeats and every displayed n-row is legal.

Let V be the set of these letters. For any subset U of distinct letters write h_U for
the sum of their log denominators. In the power case, apart from the common 2, the
contact of each is bounded by its denominator. If both distinguished letters are distinct
and used, their two numerator-complement products share H−1. In the second family write
J = 2H−1. Besides 2, the second letter costs at most J(J^b−1)/H ≤ 2J^b, since
H divides J^b−1. If the first letter is also used, divide the bound by H−1 as well,
since H and H−1 are coprime, H−1 divides both J^b−1 and H^a−1, and the first
letter's outside-2 contact is charged by the full integer H^a−1. This accounting
uses products of integers covering the union of primes, so no multiplicity or
squarefreeness assumption enters. In either case contact is at most h_U+log 4,
with a further saving of log(H−1) if all n letters are distinct and used.

For any legal test on V, U is the set of its used letters. If |U|<n then at least one
extra slot pays ≥ N log 2 in the total height. Thus contact is bounded above
by the full slot height minus N log 2 plus log 4. To avoid any large repeated height
in the error term, use S ≥ (1−1/E)N log 2 − h_U/E − log 4 here, and
h_U ≤ (E−2)(721N/720+1)log 2 since at least one of the n original slots is omitted.
If |U|=n then S ≥ log(H−1) − h_U/E − log 4 with
h_U ≤ (E−1)(721N/720+1)log 2. In both cases S ≥
[N(1−(E−1)721/(720E))−4]log 2 > −64t. This proves **every** test on V violates,
including all permitted repetitions and rearrangements. We used the fact that a single
letter in U can be charged to just one original slot in case of coincidences.

If an individual-degree-d polynomial vanishes on G, substitute the parametrization
and clear (2−u)^(bd) when present. Its degrees in u and the remaining variables
are at most sd and d. Each parameter set may have sd+1 choices. For instance take
N = 720(n−1)(sd+1) and consecutive disjoint groups of that size with p last.
Interpolation proves identical vanishing on each parametrized hypersurface.
The same finite construction works simultaneously for all pair equations by taking
the union of the rows, retaining each row's own bad grid. Increasing N gives
arbitrarily many disjoint copies, with disjoint letters if N increases sufficiently.

**Algebra of the list.** In the first family irreducibility follows by taking the a
conjugates of u over the rational function field in u^a over the complex numbers.
Their b-th powers are distinct by coprimality. In the second family their images
under (u/(2−u))^b are distinct rational functions, since their poles differ.
Thus the resultant has degree a in Y and is irreducible over the function field.
It has no vertical content, since no root of u^a=X can have 2−u=u=0.
Its degree in X is b, with nonzero X^b Y^a coefficient, by the product over the a
roots (the coefficient of Y^a is (2^a−X)^b). These arguments also give the
substitution kernel directly by polynomial division over the function field and
Gauss's lemma. Reflections and swaps are automorphisms. For coprime unequal
powers, the bidegree fixes the orientation and exponents. The four reflections
are distinct since a pure power of degree >1 distinguishes its center by its derivative,
and the other side then distinguishes its own reflection. For the second family the
unique limit Y as X tends to infinity is 1 before reflection, and the unique X above
Y infinite is 2^a. These two limits and bidegrees distinguish the ordered exponents,
orientation and reflections, including a=b, from each other and from the power family.
Each factor genuinely involves both slots. Unique factorization gives divisibility
by F. Conversely a multiple FQ vanishes on G exactly if Q vanishes on G°.
Individual degrees add in every slot, proving (A).

## Exact costs

For a<b coprime, a+b ≤ s, sum 1, a+b, b to get p,S₁,S₂ respectively.
For a+b ≤ s with b even, sum 1,a+b to get q,T. All sums here have a,b ≥ 1.
Per unordered pair there are 2+8p power equations and 8q of the second kind.
Define

    D = (n−1)(2+4S₁+4T),       m₀ = 4(n−1)(S₂+T).

| j | s | p | S₁ | S₂ | q | T | D | m₀ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 346 | 18201 | 4199452 | 3149721 | 29756 | 6888514 | 620926124 | 562141160 |
| 3 | 205 | 6427 | 881233 | 660861 | 10404 | 1430567 | 101719222 | 92022832 |

The highest total-degree part of F is a nonzero scalar times
(∏ Xᵢ^m₀) ∏_{i<k}(Xᵢ−Xₖ)(Xᵢ+Xₖ). Indeed each unequal power contributes only its
higher power and each second-family factor contributes its unique top monomial.
Highest homogeneous parts multiply without cancellation to zero. Thus **every**
nonzero annihilator has a monomial with every exponent at least m₀, even after
allowing unlimited individual degrees.

## Paying only for rational neighbours

For fixed x in (0,1) each power equation excludes at most one y there. For
the second family a rational pair on the curve comes from a rational parameter.
Indeed for X,Y in (0,1) after undoing the symmetries, a common root u satisfies
|u|=X^(1/a)<1 and |2−u|=|u|/Y^(1/b). The two circles have at most two
intersections. All conjugates belong to those intersections. If u is nonreal
it lies in an imaginary quadratic field. Since u^a and (u/(2−u))^b are real,
(2−u)/(2−conj(u)) is a root of unity in that field. Its nonzero argument
has magnitude < π/3 by the disk of radius 1 about 2. This is impossible since
the trace of such a root would be an integer strictly between 1 and 2.
A real solution has only itself as a circle intersection and is rational.
In either orientation at most two real roots of the fixed power can occur,
and u ↦ u/(2−u) is injective off its pole. This includes negative real branches.

So each earlier slot forbids at most R = 2+8p+16q values, equality included.
For a nonzero polynomial Q vanishing on G° of cap d, on any bad set of size > d+(n−1)R fix an
arbitrary prefix avoiding all pair equations. Every next slot has > d available
choices. Interpolate backwards from the last slot to show Q is zero. Hence

    bⱼ ≤ d(G°)+(n−1)R,        (n−1)R = 8703884 for j=4, 2396702 for j=3.     (B)

## Direct comparison for ordinary quadratic fifth torsion

## Literal consumer

For a quadratic field k put d=|disc k|, h₅=|Cl(Oₖ)[5]|. The target is
h₅ ≤ C d^(1/3) with C=T₅(729 · 2^912247), T₀(x)=x, Tᵢ₊₁(x)=2^Tᵢ(x).
The degree input is (2+1)5=15, the base exponent 7·19⁴=912247, and the g
factor (2+1)^6=729. This is the ordinary class group for either sign of the
discriminant, including fields presented abstractly via an isomorphism with
their quadratic model. Such a field isomorphism preserves the integers by
monic equations, transports ideals and principal ideals bijectively in both
directions, and preserves the trace pairing, hence absolute discriminant.
It induces inverse maps on the ordinary class groups by direct transport.
There is no narrow class or requirement 5≤2 here.

## One simultaneous choice

Let Δ=±d. For each nonidentity class c killed by 5 take an integral representative
I₀ and a generator γ₀ of I₀^5. In the real case the lattice I₀^(−1) under both
embeddings has covolume √d/N(I₀). The box with half sides
d^(1/4)|σᵢγ₀|^(−1/5) has area four times the covolume. Minkowski, with closed
equality by compactness and discreteness applied to shrinking enlargements,
gives one nonzero α meeting both bounds. In the complex case that lattice has
area √d/(2N(I₀)) and the disk of squared radius √d/N(I₀) has area greater
than four times that covolume. Thus in either case αI₀ is integral of norm
≤√d, with α^5γ₀ bounded by d^(5/4) at both embeddings in absolute value.
Divide the ideal by its largest positive rational integer content and the
generator by the fifth power of the same content. Obtain I primitive with
a=N(I)≤√d, I^5=(γ), γ=(x+y√Δ)/2. Neither x nor y vanishes, since otherwise
conjugation fixes I^5 and then I by ideal factorization. Its class would
be killed by both 2 and 5. The argument also works for the small unit fields,
without choosing a unique generator.

Primitivity leaves only one side of each split prime, no inert primes and at
most one factor over each ramified prime. Write a=r aₛ with r the product of
ramified rational primes present. Their prime ideals square to (p), so
γ₁=γ/r² is integral, with coordinates x₁,y₁ and

    X=x₁²,    Y=d y₁²,    V=4r aₛ^5,
    X+Y=V (imaginary),    |X−Y|=V (real).

Each p|r divides x₁ by the norm equation, also at 2 since then 4|d. No split
p|aₛ divides x₁, since γ₁ lies in one prime above p and its conjugate does
not, so their sum is nonzero there, including at split 2. Thus
g=gcd(X,Y) divides V, is prime to aₛ and divides 4r. These are integral
divisibilities before any reduction, with no uncharged factor at 2 or 3.

Use z=X/V in the imaginary case and z=min(X,Y)/max(X,Y) in the real case.
Put U=V or max(X,Y) respectively, H=U/g. In either case H≤4d^(5/2) by the
box or norm bound. With R the radical of ABH outside 6d, every prime counted
divides (|x₁|/r)|y₁|aₛ, so

    R/H ≤ 4(aₛ/√d) √(XY)/U ≤ 4 f(z),      f(z)=√z (1−z)^(1/5).

Indeed in the imaginary case the root ratio is √(z(1−z)), and in the real
case it is √z while 1−z=V/U ≥ (a/√d)^5 by U≤4d^(5/2)/r⁴.
The estimate retains both endpoints and works even when r>1.

Equality of two imaginary projections forces equality of the absolute ratios
x/y, hence γ' is a rational multiple of γ or its conjugate. In the real case
write w=conj(γ)/γ and v=(1+w)/(1−w)=x/(y√d). The value z is v² or its
reciprocal. The excluded zero coordinates and nonzero norm rule out poles,
zero and v=±1. Thus w' belongs to {w,−w,1/w,−1/w} by inverting the fractional
linear map. The ratio γ'/γ or γ'/conj(γ) is fixed or negated by conjugation.
In either signature the corresponding fractional ideal J=I'/I or I'/conj(I)
has conjugation-invariant fifth power. Equality prime by prime gives invariant
J, so J²=(N(J)) and J^5 is principal. Bézout makes J principal. The two
classes therefore agree or are inverse. Choose I,γ once per inverse pair and
their conjugates for the inverse. There are no self-inverse nonidentity
classes killed by 5. The resulting distinct projected set Z satisfies exactly

    h₅ = 1 + 2 |Z|.                                                    (1)

Other choices need only the upper bound h₅ ≤ 1+2|Z|. The same direct selection
also bounds h₅ by the number of integral ideals of norm ≤√d, including the unit
ideal. At each rational p the number of norm-p^e ideals is ≤e+1 by splitting,
so h₅ ≤ ∑_{n≤√d} τ(n) ≤ √d(1+½ log d) by counting divisor pairs.

## Two explicit bin prices

For j in {4,3} separately, t=j+1 and E=18jt. In any tuple from this field
contact is at most log(6d)+∑ log Rᵢ with the ramified support paid **once**.
Set κ=(1+5/(12j))/t and δ=1/3−κ. Thus (κ,δ) is (53/240,9/80) or
(41/144,7/144) respectively. A relative bin of real fineness K≥1 with extremes
m,M satisfies M−m≤m(1−M)/K, hence each legal triple gains at least log K.
From R≤4H, H≤4d^(5/2) and 3t/E=1/(6j), the score satisfies

    S ≥ t log K − (1+5/(12j)) log d − (6t+1/(3j))log 2 − log 6.         (2)

With K=d^κ the first two terms cancel, leaving strictly more than −64t. This
uses the prescribed negative constant. A positive intercept on a different
inequality cannot supply it by monotonicity. For K=⌊d^(1/4)⌋, j=4, the
extra loss is at most t log 2 and the remaining log d coefficient is
5/4−53/48>0. Again the set is bad.

For completeness set H₀=4d^(5/2), θ=1+1/(2K). Use intervals
[θ^i/H₀,θ^(i+1)/H₀) intersected with [1/H₀,1/2], starting at i=0 through
⌊log(H₀/2)/log θ⌋, and their reflections on the other side, assigning the
midpoint just once. The width on the lower half is at most m/(2K), enough
since 1−M≥1/2. Reflection gives the upper half. This covers all allowed
values including both extremes. Since log θ≥1/(2K+1), the number is at most
2+2(2K+1)(log 2+(5/2)log d). For j=3, K=d^(41/144), use 2K+1≤3K and
log d ≤ d^δ/(eδ) by maximizing x exp(−δx) for x≥0. Equation (1) now gives

    h₅ ≤ [1 + b₃ (4+12(log 2+360/(7e)))]d^(1/3) ≤ (1+240b₃)d^(1/3).

For j=4 with the floored K, enlarge log(H₀/2) to 16+3log d and use the
gap 1/12. The coefficient of b₄ is at most 4+12(16+36/e)<364. Consequently
h₅ ≤ 364(1+b₄)d^(1/3). All numeric inequalities follow from log 2<7/10,
e>1957/720. In particular b₄≤L=⌊C/364⌋−1 or, separately, 1+240b₃≤C
suffices. Neither premise nor a comparison of b₃ and b₄ has been assumed true.

## A shorter cover for the actual class set

There is a log-free bound directly at κ, using the unused margin in (2).
Let v=log(z/(1−z)), w(v)=min(exp(v/2),exp(−v/5)), and let
u(z)=∫_{−∞}^v w(r)dr. It increases from 0 to 7 and f(z)≤w(v)≤1.
Partition (0,7) into ⌈7λ⌉ equal intervals with λ=exp(−59)d^κ
and assign endpoints consistently. This works also for λ<1, with no
assumption of relative fineness λ. For each legal triple let v₁<v₃
be the two extreme log odds, Δv=v₃−v₁. The exact archimedean height
ratio is 1/(1−exp(−Δv)). In the same interval,

    (1−exp(−Δv)) ∏triple f(zᵢ)
       ≤ Δv min(w(v₁),w(v₃)) ≤ ∫_{v₁}^{v₃} w(r)dr ≤ 1/λ.

The middle inequality uses the single maximum of w. This also covers an
interval meeting v=0 and either unbounded end interval. The ratio pays
λ∏ f, so using R≤4H f in the common contact bound gives (2) with log λ
in place of log K. The loss is at most 59t+(6t+1/(3j))log 2+log 6<64t
for each j. Every test on each resulting bin therefore violates. This proves

    h₅ ≤ 1 + 2⌈7 exp(−59) d^κ⌉ bⱼ.                                  (3)

At the same cost the bⱼ on the right can be replaced by the largest actual
occupancy for this selection, or by the sum of the individual occupancies
in place of their number times the maximum. The sum is exact in (1). If a
residual equation is available only for the actual rows of each such bin
after the pair exclusions, the backwards interpolation proof gives occupancy
≤ its degree plus (n−1)R_pair separately in each bin. There is no need to
charge a collective equation there. Conversely those equations yield no
unrestricted bⱼ. The actual target is precisely |Z|≤(C d^(1/3)−1)/2.

An explicit stronger sufficient price follows by splitting scales. Put
d₀=(C/(1+3log C))^6. For d≤d₀ the ideal count gives h₅≤C d^(1/3)
because d^(1/6)≤C/(1+3log C) and log d≤6log C. For d>d₀, λ≥1
(for example log C>1000, log(1+3log C)<½log C, κ>1/5).
Now ⌈7λ⌉≤8λ. Thus a sufficient uniform bound on **actual** occupancies
in the tail alone, or more strongly on bⱼ, is

    exp(59) (C−1) d₀^δ /16.                                           (4)

Indeed (3) then gives 1+(C−1)d^(1/3)(d₀/d)^δ ≤ C d^(1/3).
The powers 1+6δ of C before the explicit logarithmic denominator and C−1
correction are 67/40 and 31/24 respectively. This comparison changes the
sufficient hypothesis, not the requested L. No estimate (4) on the tail is
established. There is no transfer to any other degree or conjunction.

## Which compulsory factors actually cost classes?

The following removes both families in (A) on the actual tail, including
all multiplicatively dependent pairs up to complementation, with an explicit
charge. Keep the same simultaneous inverse-pair selection. For d>2^22 discard
classes with aₛ≤2d^(3/10) or aₛ a square. This is invariant under the chosen
conjugation. **Charge no factor for ramified choices.** Two ideals with the
same split part differ by a fractional product of ramified primes, whose
square is principal. Their classes are killed by 5, so the classes coincide.
There are at most 2^ω(m) primitive split ideals of norm m, by choosing a side
at each prime. For m=l² use 2^ω(l). Since 2^ω(l)≤τ(l), the discarded class
count is at most

    2d^(3/10)(1+log 2+(3/10)log d) + d^(1/4)(1+¼ log d)
    ≤ [2(1+log 2)+1+21/e] d^(1/3) < 13 d^(1/3).                      (5)

Here the gaps are 1/30 and 1/12. This also gives the unabsorbed smaller power
with its logarithm, and holds for any one allowed representative per class.

For a survivor neither z nor 1−z is a rational square. In the imaginary case
a square would give a square denominator H=4r aₛ^5/g. At each p|aₛ its
order is 5 ordₚ(aₛ)+ordₚ(4), forcing aₛ square. In the real case z has
squareclass d, and 1−z=V/U has precisely the same displayed orders at
p|aₛ, since X and Y are both units there. This also handles a split 2.
Thus no second-family equation holds on such pairs, by the rational-parameter
argument for both real branches in the rank proof.

Now let u,v be any independent choices of z or 1−z for two surviving letters.
If multiplicatively dependent, both lie in (0,1), so u=t^a, v=t^b with a,b
coprime positive integers and t=m/N a reduced rational in (0,1). This follows
by clearing the dependence and comparing orders at each prime. Both a,b are
odd by the square exclusion. At every odd p|d, ordₚ(d)=1. In the imaginary
case z/(1−z) has squareclass d, so the projective reduction of each of u,v
is 0 or 1. Hence t reduces to 0 or 1 by coprimality of the exponents. In the
real case z itself reduces to 0 or infinity. For two unreflected choices t
reduces to 0 or infinity, for two reflected choices to 1 or infinity, and
for mixed choices only to infinity. This accounts for all denominator primes
by projective reduction. The odd part of d therefore divides m(N−m), mN,
(N−m)N or N respectively. Since the 2-part is at most 8, d≤8N².

On the other hand, the two reduced denominators are N^a,N^b, each between
aₛ^5 and 4d^(5/2) for its own ideal, since both V/g and U/g are at least
aₛ^5. Now N^6 ≥ d³/512 > 4d^(5/2), so max(a,b)≤5. Unequal odd exponents
have min/max ≤3/5. The smaller denominator would be ≤4^(3/5)d^(3/2),
whereas it exceeds 32d^(3/2) by the surviving split norm. Thus a=b=1.
Split the weighted cover once more at z=1/2. Two distinct survivors in
the same half cannot be complements. They give multiplicatively independent
u,v for **every** choice. No bound on a+b was used for this conclusion.

Consequently every injective n-row on the surviving points of each split
bin belongs to G°. All legal rows were already tested in the bad-bin proof.
The noninjective ones are now handled by forbidding only prior equal letters
in backwards interpolation. An equation of cap h on just those injective rows
therefore gives occupancy ≤ h+n−1, also for fewer than n points. This exact
local interpolation cost cannot be improved solely from distinctness. On k≥n
letters, take the divided difference of order n−1 of ∏_{x in T}(Z−x) at
the n arguments. It vanishes on injective rows, has individual degree k−n+1
and is nonzero. Indeed on Z^r the divided difference is zero for r<n−1,
and the sum of all monomials of total degree r−n+1 otherwise, by subtracting
the two shorter divided differences and dividing by the extreme difference.
Thus the top homogeneous part survives. Multiplying by the Vandermonde
or interpolating backwards gives the reverse bound.

For d>d₀ in (4), the split cover has ≤⌈7λ⌉+1≤9λ cells. If B is the maximum
surviving occupancy, or any bound h+n−1 as above, we obtain

    h₅ ≤ 1+13d^(1/3)+18 exp(−59) d^κ B.

A sufficient new tail estimate is B ≤ exp(59)(C−14)d₀^δ/18. This gives
h₅≤C d^(1/3) exactly upon substitution, with the earlier ideal count for
d≤d₀. Even this occupancy estimate is open. Controlling the sum in (1)
directly avoids any charge for empty cells, discarded classes or a maximum.
The elimination shows why the collective obstruction on G does not supply
a comparable lower bound on the actual class problem.

See the [scope of the independent review](../comparison_review.md) and the [exact arithmetic check](check_grid_price.py).

## Scope and limits

### LOAD-BEARING results

Compulsory divisors on genuine bad grids yield symbolic exponents and a rational-neighbour bound. The weighted cover applies to ordinary quadratic fifth torsion in both signatures.

### CONDITIONAL inputs

The conditional tail price requires an upper estimate for the actual survivor occupancy. The numerical coprime sums were evaluated separately.

### UNEXPLORED BRIDGE

Bound the simultaneous residual occupancy using the selected ideal representatives.

### NEGATIVE REGISTER

Testing only monomials with at least one exponent below the compulsory threshold cannot supply a nonzero collective annihilator.

### DO-NOT-REDO

A large degree forced on the full grid does not bound the number of classes that occupy a cell from below.

```yaml
completion_record:
  version: 2
  proved: "Compulsory divisors on genuine bad grids yield symbolic exponents and a rational-neighbour bound. The weighted cover applies to ordinary quadratic fifth torsion in both signatures."
  open_assumptions: "The conditional tail price requires an upper estimate for the actual survivor occupancy. The numerical coprime sums were evaluated separately."
  hunches: "Bound the simultaneous residual occupancy using the selected ideal representatives."
  refuted: "Testing only monomials with at least one exponent below the compulsory threshold cannot supply a nonzero collective annihilator."
  do_not_redo: "A large degree forced on the full grid does not bound the number of classes that occupy a cell from below."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the simultaneous residual occupancy using the selected ideal representatives."
  audit_needed: "The tail estimate and the unconditional printed coefficient remain open."
  next_attack: "Bound the simultaneous residual occupancy using the selected ideal representatives."
  deliverables_sha256: {}
```
