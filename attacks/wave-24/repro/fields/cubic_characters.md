# Ordinary two-torsion of cubic fields

Let E be a cubic number field, D the absolute value of its field discriminant, ε the sign of that discriminant, 𝔡 the different and h₂(E) the size of the 2-torsion of the ordinary ideal class group. All logarithms are natural. We use the usual class field, Kummer and Hilbert reciprocity theorems, the square-class theorem of Hecke for the different in the ordinary ideal class group, and the classification of indefinite unimodular integral lattices. Absolute constants below concern rational grids, with no implicit restriction to points arising from fields.

## The grid and Theorem Q

For a reduced fraction z=A/H in (0,1) put B=H−A. On a triple of indexed slots, W consists of (AᵢHₖ−AₖHᵢ) times either Aₗ or Hₗ for each pair and remaining slot. P adjoins the six AᵢBₖHₗ for permutations of the slots. For a nonzero integer list let h be log(max absolute entry / positive gcd). Write gain = h(P)−h(W). For each integer j≥1 set t₀=j+1 and ε₀=1/(18jt₀). Take 3t₀ ordered slots in t₀ successive triples. Allow every repetition except a constant designated triple. The score is

    (1−ε₀) Σ log Hᵢ + Σ gain − log rad(∏ AᵢBᵢHᵢ).

Here rad is the product of distinct prime divisors. Let bⱼ be the supremum of sizes of finite subsets of ℚ∩(0,1) on which every allowed test has score strictly above −64t₀. Infinity is permitted. For m≥1 integral, a point has quality one if H≤2²⁴m³ and R≤2¹⁶H, where R is the radical of ABH outside primes dividing 6m. Write N(m) for the number of these points.

**Q.** With K=⌊D^(1/j)⌋,

    h₂(E) ≤ 2 + 3 bⱼ [2 + 2(2K+1)(16+3 log D)].

More precisely the bounds in terms of N=N(D) are 2+2N for one real place, N for a noncyclic totally real field and 3N for a cyclic field.

## Q1–Q3 and Q8. One twist and its lattice

Q1. Ordinary characters χ of order dividing two number h₂(E) by finite abelian duality. Class field theory and Kummer theory attach distinct square classes aχ in E to them. The quadratic algebras are unramified at every finite prime and split at all real places. Thus all valuations are even, also above 2 since an odd valuation forces ramification, and real signs are positive. Include the split algebra.

Q2. Write S for the elements of E× generating square fractional ideals. The set T of β with (β)𝔡=J² for some fractional ideal J is a nonempty coset of S by Hecke's theorem. We choose a single δ∈T and use β=δaχ for every χ.

Q8. For three real places we require mixed signs, and prove the required Armitage–Fröhlich inequality here. Let r,r⁺ be ordinary and narrow 2-ranks, U the units, u their signature rank. Sending a to the class of the ideal I with I²=(a) maps S modulo squares onto Cl[2] with kernel U/U² of dimension 3. On totally positive elements the image is im(Cl⁺[2]→Cl) since one needs a positive generator of I². The kernel there consists of positive units modulo unit squares, of dimension 3−u. The kernel of Cl⁺→Cl is the sign group modulo unit signs by weak approximation, elementary of dimension 3−u. The positive part of S modulo squares therefore has dimension r⁺. Thus signatures of S span dimension 3−(r⁺−r).

The classes unramified at all finite places form a subspace of S modulo squares of dimension r⁺ by narrow class field theory, with positive part of dimension r. Their sign image is orthogonal to all signs of S. Indeed finite Hilbert symbols of such a class against S are trivial, since squares and units are local norms even at dyadic primes. Hilbert reciprocity gives the asserted orthogonality at infinity. That sign image is self-orthogonal in the nondegenerate three-dimensional binary sign space, so r⁺−r≤1. Every translate of the signatures of S contains at least four vectors, hence a mixed one. Choose δ accordingly. With one real place choose any δ.

Q3. On Λ=J⁻¹ consider the integral bilinear form Tr(βxy), with quadratic form Qβ and positive form Pβ(x)=Σ |βᵢ||xᵢ|² over all embeddings. The trace dual for this pairing is β⁻¹J𝔡⁻¹=J⁻¹. Each complex pair after rotation contributes 2|βᵢ|(s²−t²) to Qβ and 2|βᵢ|(s²+t²) to Pβ. Each real place contributes its signed and absolute coefficient. Thus Qβ is indefinite with determinant of absolute value one in a lattice basis. Pβ is a majorant obtained by changing the negative signs on an orthogonal splitting, also with determinant one.

## Q4. Short integral null vector

Up to overall sign the integral form is x₁²+x₂²−x₃² by classification, since an even unimodular form cannot have odd rank (reduce modulo two). Its majorant is determined by its negative line. The symmetric matrix with rows (x₃+x₁,x₂), (x₂,x₃−x₁) has determinant minus the form. Congruences M↦hMhᵀ with |det h|=1 are transitive on negative lines since each has a positive definite representative of determinant one and we may take a matrix square root. Hence the majorant is the standard sum of squares after such a congruence. For w=(u,v) set x_w=(u²−v²,2uv,u²+v²). Its matrix is 2wwᵀ, so it is null and its majorant is 2|hw|⁴. The planar Hermite bound gives nonzero integral w with |hw|²≤2/√3, yielding 8/3.

The universal bound is actually 2. For both entries odd take x_w/2 instead. Choose a planar obtuse superbase vᵢ=hwᵢ summing to zero, any two a basis. This follows by choosing a reduced basis with inner product between minus half the shorter squared length and zero, then adjoining minus the sum. The classes of wᵢ mod 2 exhaust the three nonzero classes. Label the odd-odd one 0. Put a,b,c equal to minus the inner products on 01,02,12. These are nonnegative with ab+ac+bc=1 by the squared area. If all three candidate values are at least 2, then a+b≥2, a+c≥1, b+c≥1. Order a≤b. Substituting c=(1−ab)/(a+b) gives a²+1≥a+b≥2, hence a≥1. Since ab≤1, necessarily a=b=1,c=0 and equality occurs. For the standard majorant all nonzero integral null vectors have value 2x₃²≥2, proving sharpness for general lattices.

## Q5–Q6. An integral identity and a radical estimate

Choose a nonzero α∈Λ with Qβ(α)=0 and Pβ(α)≤8/3. Put β′=βα², J′=αJ integral and n=N(J′). Then (β′)𝔡=J′². This nonzero trace-zero element belongs to the inverse different, is irrational and generates E. The absolute conjugates sum to at most 8/3 and each is at most 4/3 by the triangle inequality. Its polynomial U³+pU+q has q=±n²/D and p=−Tr(β′²)/2. Since D∈𝔡, Dβ′ is integral and τ=−D Tr(β′²) is integral. The discriminant of Dβ′ with index F=[𝒪_E:ℤ[Dβ′]] gives

    ε(F/D)² = −τ³/2 − 27Dn⁴.

A rational whose square is half-integral is integral by reduction of its denominator. Thus f=F/D is a positive integer, τ=2t is even, p=t/D, and

    ε f² + 4t³ + 27Dn⁴ = 0.

By the sum of squares and arithmetic-geometric mean bounds, |t|≤16D/9 and n²≤512D/729. If t=0 then β′³ is rational and E is pure cubic. Otherwise put X=27Dn⁴, Y=4|t|³, W₀=f². The maximum M is the sum of the other two and M≤X+Y≤36D³. Divide by G=gcd(X,Y,W₀) to obtain pairwise coprime A+B=H with H=M/G and A=X/G unless X is largest, in which case A=Y/G.

For a prime ℓ write e,a,b,c for the valuations of D,n,t,f and γ for the minimum of the valuations of X,Y,W₀. Weight the latter three by 1/4,1/3,1/2 to obtain

    (13/12)γ ≤ a+b+c+(e+vℓ(27))/4+vℓ(4)/3.

Outside 6D the inequality is strict when valuations differ, precisely the case ℓ divides R. At primes ≥5 dividing D, e≤2 by tameness. At 3 and 2 the local different bound e_local−1+e_local vℓ(e_local) summed with residue degrees gives e≤5 and e≤3 respectively. At 3 the loss is at most 2, with γ>0 giving a+b+c>γ−2, and γ=0 immediate. At 2 the loss is strictly less than 2. Rounding in all cases gives γ+vℓ(R)≤a+b+c+vℓ(6). Hence

    RG ≤ 6n|t|f,    R/H ≤ 6·36^(1/12)/(27^(1/4)4^(1/3)) < 9/4

by bounding n,|t|,f in terms of M. Thus z=A/H has quality one for D. With majorant 2 one obtains |β′ᵢ|≤1, |t|≤D, n²≤8D/27, M<6.4D³ and R<2H by the same estimates.

## Q7 and the octahedral relation

Set ρ=−27q²/(4p³) when t≠0. For ε=1, z=ρ. For ε=−1, z is 1/ρ for t<0 and ρ/(ρ−1) for t>0. Equal ρ for two choices implies λ=(q₂/q₁)(p₁/p₂) has λ²p₁=p₂ and λ³q₁=q₂. The fields are isomorphic, the elements related by scaling and a field isomorphism. With one field, fix the first choice and the automorphism. Any two corresponding second choices have quotient rational and equal modulo squares to a ratio of Kummer classes. This scalar generates a square ideal, so has even rational valuations since above every rational prime some ramification index is odd by Σef=3. The scalar is positive at a real embedding, hence a rational square. Thus at most one character occurs per automorphism. A cyclic cubic is totally real, others have trivial automorphism group. If t=0 the possible radicals in a pure field ℚ(θ), θ³ rational, are rational multiples of θ or θ². Indeed over the cube roots of unity they are eigenvectors of the cyclic cubic action and the coefficient belongs to the intersection ℚ. Thus at most two exceptions by the scalar argument. This proves the asserted signature bounds.

Over an algebraic closure write xᵢ=√βᵢ αᵢ, yᵢ=xᵢ² on the conic Σxᵢ²=0. Then p=Σ_{i<k} yᵢyₖ and q=−∏yᵢ in compatible scale. The identity −4p³−27q²=∏_{i<k}(yᵢ−yₖ)² gives the map ρ. The signed permutations modulo overall sign act faithfully as the octahedral group. A generic ρ determines the yᵢ up to scaling and permutation by the scaling calculation, giving six orderings and four projective square-root choices. This degree-24 quotient has fibres of six points of index 4 at zero, eight of index 3 at infinity and twelve of index 2 at one, from a zero xᵢ, vanishing p and equal yᵢ respectively. This is a geometric quotient, with no rational splitting assertion.

## The grid count and Q9–Q10

In a relative bin of fineness K≥1 the spread is at most min(z)(1−max(z))/K. Divide the lists by the product of denominators within a triple. The maximum for W becomes the spread of that triple, while P contains a term at least min(z)(1−max(z)). Gcd divisibility favors P. Hence every nonconstant triple gains at least log K. In a quality-one bin the union radical costs at most log(6m)+Σlog Rᵢ, counting the common support once. For K=⌊m^(1/j)⌋≥m^(1/j)/2 the score is at least

    (log m)/(2j) − (49+72ε₀)t₀ log 2 − log 6 > −64t₀.

Thus a bin has at most bⱼ points, also for a singleton. For heights ≤H₀ use geometric intervals from 1/H₀ to 1/2 of ratio 1+1/(2K), clipped at 1/2, and their reflections. Each satisfies the bin condition. Since log(1+1/(2K))≥1/(2K+1), at most 2+2(2K+1)log(H₀/2) suffice. With H₀=2²⁴D³ this proves Q.

Q9. For fixed absolute discriminant D, let Π count pure cubic fields up to isomorphism. A point z has at most three possible ρ, each specifying a field up to isomorphism. These contribute at most 3+1+1 characters. Including pure exceptions gives at most 2Π+5N pairs (field up to isomorphism, character). Using trivial characters gives at most Π+3N fields. This count fixes D.

Q10. Assuming bⱼ finite for every j, take j>1/η and absorb the logarithm in D^(η−1/j). Then h₂(E)≪η D^η for every η>0.

## Q11. Fixed solvable groups and quartics

Use as an explicit input the [quadratic torsion implication](quadratic_and_support.md) that if all bⱼ are finite then hℓ(F)≪ℓ,θ |disc F|^θ for quadratic F, every fixed odd prime ℓ and θ>0. Suppose all bⱼ finite. Let G be a fixed finite solvable group whose noncentral chief factors V have types (ℓ,2) with ℓ odd or (2,3), where the second coordinate o is the smallest orbit size on nonzero dual vectors. For finite prime support S of size s and product m, the number of embedded Galois G-fields unramified outside S is ≪G,η m^η for every η>0.

In a chief series fix the quotient field and identify its group. The next extension is specified by a kernel in its maximal elementary abelian ℓ-extension unramified outside S at finite places. The kernel arises from an equivariant map to V. Composing with a functional in a smallest orbit is injective on such maps since its translates span the dual by irreducibility. The composite is invariant under the stabilizer. Its fixed base field F has degree o. Inflation-restriction bounds invariant characters by the character count for F times the order of H² of the stabilizer with trivial 𝔽ℓ coefficients. One may inflate to absolute groups first. Any lifting character is unramified outside S since inertia there already lies in the subgroup. Class field theory bounds the character count by hℓ(F)ℓ^(2o(s+1)) using at most two local dimensions away from ℓ, at most 2+[Fᵥ:ℚℓ] above ℓ and at most o real signs. Also |disc F|≤o^(o²)m^(o−1) by the local different bound. Central factors use o=1. Markings and cohomology contribute constants depending on G only. For other factors use Q10 or the quadratic input with θ=min(1,η/(1+Σ(o−1))). Any remaining constant to the power s is ≪G,η m^θ by separating finitely many small primes. Multiplication gives the exponent claimed.

A quartic closure has group C₄, V₄, dihedral of order 8, A₄ or S₄. The first three are nilpotent. The latter two have V₄ of type (2,3), and S₄ has also type (3,2) on the order-three factor. Other factors are central. Conjugation and compositum preserve unramifiedness outside S and each closure has at most 2²⁴ subgroups. Thus the same free-exponent bound holds for embedded quartic fields, and ≪η D^η for fixed absolute discriminant by taking its prime support.

## Q12. A finer cover and literal prices

For the selected points of a single E, Q6 gives H≤36D³ and R≤(9/4)H. With real fineness K≥D^κ and κ=(2j+1)/(2j(j+1)), the score is at least

    t₀ log K − (1+1/(2j)) log D − log 6 − 3t₀ log(9/4) − (log 36)/(6j) > −64t₀.

Consequently h₂(E)≤2+3bⱼ[2+2(2D^κ+1)(log 18+3 log D)]. Put j=g+1, x=j(j+1). The exponent gap is 1/(2x), and log D≤(2x/e)D^(1/(2x)). Since log 18≤1.4452x and 3+18(1.4452+6/e)<69, this yields

    h₂(E) ≤ (2+69x bⱼ) D^(1/j).

Define T₀(u)=u, Tᵢ₊₁(u)=2^Tᵢ(u), c(d,g)=T₅(2^(7(d+4)^4)(g+1)^6). At g=3 this makes 2+1380b₄≤c(8,3)=T₅(2^145164) sufficient for the coefficient of D^(1/4). Take as a separate input the [quadratic fifth-torsion implication](quadratic_and_support.md) with sufficient price 364(1+b₄)≤c(15,2)=T₅(729·2^912247) for exponent 1/3. It uses exactly the same unrestricted b₄. A bound b₄≤T₅(2^145163) would suffice for both by monotonicity and the growth of the towers. No such bound is assumed proved.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

A fixed twist and an integral null vector give the cubic character estimate and conditional consequences Q9–Q12.

### CONDITIONAL inputs

Finiteness and upper bounds for the unrestricted grids remain separate assumptions. The solvable support estimate uses the indicated quadratic input.

### UNEXPLORED BRIDGE

Bound the occupancy of the selected points or prove a common upper bound for the grid.

### NEGATIVE REGISTER

The field count at a fixed discriminant alone gives no uniform support price.

### DO-NOT-REDO

Keep one twist and every designated triple, including allowed repetitions.

```yaml
completion_record:
  version: 2
  proved: "A fixed twist and an integral null vector give the cubic character estimate and conditional consequences Q9–Q12."
  open_assumptions: "Finiteness and upper bounds for the unrestricted grids remain separate assumptions. The solvable support estimate uses the indicated quadratic input."
  hunches: "Bound the occupancy of the selected points or prove a common upper bound for the grid."
  refuted: "The field count at a fixed discriminant alone gives no uniform support price."
  do_not_redo: "Keep one twist and every designated triple, including allowed repetitions."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the occupancy of the selected points or prove a common upper bound for the grid."
  audit_needed: "Independent review for any extension of this scope."
  next_attack: "Bound the occupancy of the selected points or prove a common upper bound for the grid."
  deliverables_sha256: {}
```

</details>
