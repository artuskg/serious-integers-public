# Shared radicals on rational populations

## The signed question

Write T₀(x)=x, Tᵢ₊₁(x)=2^Tᵢ(x), R(q)=T₃(12q+64), C(q)=(log R(q))/2. In a population of m≥15 distinct reduced fractions Aᵢ/Hᵢ in (0,1), put Bᵢ=Hᵢ−Aᵢ, Lᵢ=log Hᵢ, and sᵢ(q)=log rad(AᵢBᵢHᵢ)−(1−1/q)Lᵢ. Here rad counts distinct primes once. W1 asks sᵢ(q)≥−C(q) for every singleton and every integer q≥2. Pointwise satisfaction refers only to the displayed points.

Average over uniformly random ordered injections of fifteen indices. Write σ_q for the population mean of sᵢ(q), ℒ for mean Lᵢ and J for the mean log radical of the product of the fifteen AᵢBᵢHᵢ. The repetition cost O₁₅ is fifteen times the mean individual log radical minus J. In particular O₁₅−15σ₃₆₀=(359/24)ℒ−J exactly.

In each ordered triple let W consist of each two-by-two minor of the primitive pairs multiplied by either entry of the remaining pair. Adjoin the six AᵢBⱼHₖ with all indices different to obtain P. Let h be the logarithm of the maximum absolute entry divided by the positive gcd, with division inside the logarithm. For sorted values x<y<z the gain g=h(P)−h(W) equals

    log(z(1−x)/(z−x)) + log(d/b),

where d is the gcd of the absolute minors and b is the product of the three separate gcds of the A, B and H columns. Indeed division by the product of all three heights gives maxima z−x and z(1−x). Primitivity gives gcd(W)=d. The three gcds in b are pairwise coprime and divide every entry of P. Conversely a common prime of P divides a coordinate of some point and the minors put every point over the same boundary value modulo this prime. The other two coordinate types are units there. Varying the permutation in AᵢBⱼHₖ forces the full power in that same column at all three points. Thus gcd(P)=b.

Let Ḡ be the mean gain over distinct triples. W3 asks for F=(359/24)ℒ−J+5Ḡ≤C(360) at exactly m=M=2^R(360). Sampling a uniform M-subset first gives the same mean over injections for any larger population. Failure for smaller populations has no such implication.

## A two-family paper result on separate pair pricing

Let Λ contain exactly the support of the full population and primes at most m. Let Γ retain the real term and the local terms at Λ. For p outside Λ group points by equality modulo p^k for each k≥1. A cell of size n contributes (n)ᵣ/(m)ᵣ times log p, with falling factorials and r=3 for U, r=2 for V. Sum over cells and depths. Then Ḡ−Γ=U since outside Λ all denominators are units and b has zero valuation. Distinctness makes the contributing depth list finite. For example one pair alone contributes to V and nothing to U.

Even with the actual scalar surpluses, the exact union cost, the exact real gain, and exact triple computations at **every contact prime and every p≤m**, the following strategy is impossible. Fix m=M once and for all. There is no constant θ (even depending on m) such that both

    Ḡ − Γ ≤ θ V + O_m(1),                                               (A)
    O₁₅ − 15σ₃₆₀ + 5Γ + 5θ V ≤ C(360) + O_m(1)                           (B)

hold on all populations. The two requirements force respectively θ≥1 and θ≤1/120. The additive allowances can be arbitrary finite numbers at that m, even different ones. Thus replacing the unknown residual by all the remaining pair price fails by an unbounded amount. The joint inequality is left open. Both constructions are sets of m distinct reduced fractions. The asymptotic variable below is independent of m, so no cardinality limit or retuned slot count is involved.

## All residual mass can survive

Choose m distinct primes greater than m and K an integer larger than all of them. For each chosen prime r take the label i=K+r and write rᵢ=r and X=(∏rᵢ)^N with N tending to infinity. Take

    Aᵢ=iX+1,    Bᵢ=KX+1,    Hᵢ=(i+K)X+2.

Any common divisor of Aᵢ,Bᵢ divides i−K and is coprime to X, hence trivial. The minor is |i−j|X(KX+1), and every p|X is outside Λ since it is odd and all three coordinates are units. All points agree modulo the full p-part of X. Thus Ḡ−Γ≥log X. The factor KX+1 is entirely inside Λ, so V≤log X+O_m(1) after fixing the labels and K. This gives (A)'s necessity. K may be chosen to put the real population in an arbitrarily short fixed interval about 1/2, with the entire B shared.

## The residual cannot always be spent

Fix any integer d≥2. Take labels i=5,5²,…,5^m. For X tending to infinity, coprime to 5, use

    Aᵢ=X^d,    Hᵢ=(2X+i)^d,    Bᵢ=(2X+i)^d−X^d.

The fractions are reduced, distinct, and crowded within O_{m,d}(1/X) of 2^{−d}. Write Y=log X. Every Lᵢ=dY+O_{m,d}(1). Subtraction or differentiation gives absolute differences of order 1/X for each pair, hence real gain Y+O_{m,d}(1) for every triple. For **every** injection the support cost is at most

    log X + Σ_slots log[(2X+i) Bᵢ] = (1+15(d+1))Y + O_{m,d}(1).          (7)

For the minors put fᵢⱼ=(2X+j)^d−(2X+i)^d, of degree d−1. Then Dᵢⱼ=X^d |fᵢⱼ|. We justify that, along one progression, the initial factor is in Λ while the residual contributes (d−1)Y+O_{m,d}(1) outside Λ, and that apart from a fixed finite exceptional set no prime outside Λ accounts for two different unordered pairs.

Every complex zero of fᵢⱼ has real part −(i+j)/4, by equality of the two moduli. Different unordered pairs have different sums by base five. The coordinate polynomial X has root 0, while the roots of 2X+k and (2X+k)^d−X^d have real parts in [−k,−k/3], the latter by X=k/(ζ−2) for |ζ|=1, ζ^d=1. For i<j, i+j≤6j/5. If k≥j then i+j<4k/3, and if k<j then i+j>4k. No such root can be shared. The coordinate polynomials X, 2X+k and (2X+k)^d−X^d are mutually coprime over ℚ for different labels by the disjoint intervals, and the last two for one label cannot share a root either.

For each coprime polynomial pair just used, clear the rational Bezout denominators to obtain an integral polynomial combination equal to a fixed nonzero integer. Put every prime of these integers, 2,3,5 and every p≤m into a finite set S₀. On a progression X≡1 modulo a product of sufficiently large powers of S₀, every displayed polynomial has fixed valuations at S₀, since none vanishes at 1. This pays the integral exceptions, including possible drops of degree in reduction. Away from S₀, no prime of any fᵢⱼ belongs to the coordinate support or to another pair's f. In particular contributions to finite g from X^d cancel exactly at the shared boundary, and Ḡ−Γ is bounded on the progression. No claim about primes outside the support being independent is used.

It follows that V=(d−1)Y+O_{m,d}(1), Γ=Y+O_{m,d}(1). By (7) the left side of (B) is at least

    [5θ(d−1) − 11 − d/24]Y − O_{m,d,θ}(1).                            (8)

First let X tend to infinity for each fixed d. Then (B) requires θ≤(11+d/24)/(5(d−1)) for every d, forcing θ≤1/120.

An independent check realizes the first obstruction even with X=lcm(1,…,m)u and labels K+j for 1≤j≤m, where u is supported above m and K≥m. Then gcd(jX,KX+1)=1, all primes of u are outside Λ, and the outside part of every minor is exactly u. Thus U=V=log u. In the second example d=4 already forces θ≤67/90. The unbounded pair contribution there is absent from U. Failure of separate payment cannot decide the sign of F.

The same restriction applies to a concave majorant of U up to a fixed additive loss on the convex hull of finite pair indicator arrays indexed by p>m and depth. Each pure array is the initial run of ones through v_p(u) at each prime. Any population mean array is a convex combination of such arrays, by its individual pairs with their outside parts. Jensen then forces a lower bound V minus the same loss. There is no assertion about a concave function defined only on the discrete realizable means or about arbitrary nonmonotone arrays.

## A small-population construction awaiting independent review

Fix m in 15 through 25. Let f₁=f₂=1 be Fibonacci numbers. For N≥2 set Xᵣ=fᵣ₊₁N+fᵣ, and take Aⱼ=Xⱼ, Bⱼ=Xⱼ₊₁ and Hⱼ=Xⱼ₊₂ for 1≤j≤m. The recursion gives A+B=H and the Euclidean algorithm reduces adjacent gcds to gcd(N+1,2N+1)=1. The determinant at adjacent indices has magnitude N²−N−1 at j=1 and alternates in sign. Recursion in the second index gives

    |Aᵢ Hⱼ−Aⱼ Hᵢ| = f_{j−i}(N²−N−1) for i<j.

Thus all points are distinct. The gcd of Xᵢ and Xⱼ divides f_{j−i}, by eliminating N with the same recursion on the coefficient vectors. Consequently b is bounded in terms of m and d is comparable to N² for every triple. The fractions tend to distinct interior limits by the leading determinant coefficient. Hence Ḡ=2 log N+O_m(1), ℒ=log N+O_m(1).

Using all m+2 forms bounds J by (m+2) log N+O_m(1), giving a positive excess coefficient 23−m−1/24 for 15≤m≤22. In fact let p_r=1−binom(m−r,15)/binom(m,15), taking an impossible binomial as zero. Among the forms two occur in one letter, two in two letters and m−2 in three. The union of the fifteen letters uses on average

    W_m=2p₁+2p₂+(m−2)p₃

forms. Bounding the radical by their product gives F≥(599/24−W_m) log N−O_m(1). For 15≤m≤25 the least coefficient is 31/120 at 25, by direct substitution. At 26 the coefficient is −521/1560. That sign is a limit of this lower bound only.

Simultaneous squarefreeness would fail. For N congruent to 0,1,2,3 modulo 4 respectively, X₆,X₄,X₃,X₁ respectively are multiples of 4. Instead let T≤N<2T. For an integer y write a as the product of p to the power floor(v_p(y)/2). Then a² divides y and a²≥y/rad(y). If y=Xᵣ and rad(y)<sqrt(T), then a>T^(1/4). Since y is at most c_m T and the linear form is injective, there are at most

    ∑_{a>T^(1/4)} floor(c_m T/a²) = O_m(T^(3/4))

such N for each r. A finite union leaves a simultaneous choice in every sufficiently large interval. Each letter has three pairwise coprime coordinates, giving rad(AⱼBⱼHⱼ)≥T^(3/2)>Hⱼ eventually. Thus every singleton passes W1 for all q at once while the injection score is unbounded. This argument and the extension to 23–25 require an independent reading.

## Independent checks and limits

### LOAD-BEARING conclusions

The two inequalities for a separate linear payment are incompatible at fixed M. Only the pair obstruction has two independent paper readings here. The formulas keep all support primes and the signed scalar surplus.

### UNRESOLVED questions

W1 and W3 at their stated universal quantifiers are open. Charging only the singleton inequalities or testing linear eliminants leaves a deficit. Failure of those deductions does not prove logical independence. The smaller populations have different quantifiers.

### HUNCHES

A direct estimate of shared radical losses together with genuine triple coincidences could avoid the pair obstruction.

### NEGATIVE REGISTER

The simultaneous squarefree assertion fails modulo four. At m=14 the injection is undefined. At m=15 there is a single underlying subset and the expected number of used forms is 17.

### DO-NOT-REDO

Keep the signed mean. Counting pair coincidences at full weight charges primes present in only one pair. The [exact arithmetic controls](check_populations.py) reproduce the [boundary values](populations.expected.txt). They do not test the limiting argument.

```yaml
completion_record:
  version: 2
  proved: "Separate linear domination and payment are incompatible at fixed M."
  open_assumptions: "Joint inequality at M and independent verification of the small-population argument."
  hunches: "A coupled triple estimate may avoid charging isolated pairs."
  refuted: "Simultaneous squarefreeness of all the Fibonacci forms."
  do_not_redo: "Do not lift small populations by repetition."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The two families separate the unknown joint sign from this sufficient strategy."
  audit_needed: "Independent review of the small-population proof and range."
  next_attack: "Keep the exact radical of the union in the triple estimate."
  deliverables_sha256: {}
```
