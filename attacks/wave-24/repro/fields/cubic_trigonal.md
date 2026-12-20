# A quartic comparison for cubic two-torsion

Fix a nontrivial everywhere unramified ordinary quadratic character of a cubic field E. Its marked quartic K has the same absolute discriminant. The comparisons below concern the sizes h and h_K of the subgroups killed by two in the ordinary ideal class groups. They require h ≥ 2 and a full set of points with the common twist in I.1.

| Choice of representatives | Bound for h | Additional conditions |
|---|---|---|
| Move the levels and take ratios | 2¹³ h_K | 2⁹ h_K suffices if 9 ∤ D |
| Correct each pair by a rational multiplier | 16 h_K for a totally real cubic, 8 h_K for a mixed cubic | The multiplier may vary across pairs |

The second argument uses separation modulo rational factors and squares. Its local parity calculation works for a single pair, even at 2 and at wild 3. The example in III shows why one cannot simply omit the multiplier. If h = 1 the construction has no nontrivial character to choose. For a bound h_K ≤ B(D) use max(1, C B(D)) with the corresponding coefficient C. No effective bound for the quartic groups is supplied here.

## I. The marked field

### I.1 Points and the roster

Let E be a cubic number field, O its maximal order, d its signed discriminant, D=|d|, 𝔡_E its different, and Tr and N the usual field trace and norm with the field indicated when needed. Use the ordinary ideal class group, normalized prime valuations v_𝔓(𝔓)=1, and positive absolute ideal norms. Write h_F=|Cl(F)[2]|, h=h_E. Let X=Hom(Cl(E),{±1}), of size h. Take the correspondence between X and quadratic square classes aχ in E× unramified at every finite place and split at every real place as given, including the identity class. In particular aχ is positive at all real places. No identification by restriction of characters to the subgroup killed by two is assumed.

Write L={p∈𝔡_E⁻¹ : Tr(p)=0}. Fix an oriented integral basis of this rank-two lattice. Let Δ=[p,q] be its coordinate determinant, extended rationally to the trace plane. A point is a nonzero p in L with (p)𝔡_E=J_p² for an integral ideal J_p. Its level is n_p=N(J_p), so D |N(p)|=n_p². Local primitivity means p∉ℓL for the rational prime ℓ. Primitive means this holds for all ℓ. A box condition, when used, means max_i |p_i|≤1 in the three embeddings, complex places listed twice as conjugates.

For statements counting h, take as input a common δ∈E× and a point in the class δ aχ modulo E×² for every χ∈X. No box, minimality or preservation of the level is assumed for these counts. Fix any ω∈X other than the identity, independent of χ. Pair χ with χω. The product u=pq for this pair represents aω. The field comparison is for each such ω with that common roster. If h=1 there is no such ω.

### I.2 The fixed quartic

For points in a pair choose A_i²=p_i q_i with A₁A₂A₃=r=n_p n_q/D>0, for the three embeddings indexed by i. To compare different pairs, start with one fixed representative a of aω and fixed roots B_i²=a_i with positive product. Its norm is a positive square because of its local valuations and real signs. Write pq=c²a. Choose N(c)>0 by changing the sign of c in odd degree and take A_i=c_i B_i. Use a single realization of the quartic and the same ordering of the four embeddings for all pairs. Put θ=Σ A_i, θ_z=Σ z_i A_i for z∈E. For polynomial lifts of a pair keep the original root choices and multiply by the lifted coordinates. If the product sign then differs from the positive convention, allow a common negation when comparing the two normalizations.

For ε in +++, +−−, −+−, −−+ the four sums Σε_i A_i are distinct conjugates generating isomorphic quartic fields. Use K=ℚ(θ) at +++. The other entries of θ_z under its embeddings are Σε_i z_i A_i. This assignment of z is injective. The four roots have polynomial

    F(X)=X⁴−2Tr(u)X²−8rX+Tr(u)²−4e₂(u),

where e₂ is the sum of pairwise products of conjugates. The field has absolute discriminant D, signature (4,0) for real cubics and (2,1) for mixed cubics. Further

θ∈Λ={x∈𝔡_K⁻¹ : Tr_K(x)=0},    N_K(θ)=Δ²/d.

The line ℚθ recovers the unordered pair of rational lines of p and q. The determinant and recovery identities on distinct lines extend to rational trace-zero inputs with the same nontrivial product class.

Justification. A rational nonsquare class cannot represent this product. A nontrivial quadratic field over ℚ ramifies at some finite prime, and at least one cubic local factor has odd degree there. A quadratic ramification index cannot disappear in that factor (compare indices in the compositum). In the normal closure of a nonnormal cubic the only extra square class of E killed is the discriminant class, also rational. Thus the three conjugate classes in the closure are nontrivial, their product is trivial and they have rank two. Adjoining roots allows precisely the four even sign changes over the closure. Automorphisms permute the coordinates, preserving the product. A collision of distinct sums forces two conjugates of u to agree, impossible since u is nonrational. The resulting group on four sums is the even sign group extended by the cyclic or full permutation group on three coordinates. The stabilizer of +++ permutes the three summands and the three coordinates of z together. The same holds for the fixed B_i and c_i B_i, hence the fixed K. Orthogonal columns of the 4 by 3 sign matrix give injectivity.

The three partitions of four letters into pairs recover the cubic action. The six two-element subsets give the embeddings of E(√u), since the six half pair sums are ±A_i. The permutation representation on six subsets plus the trivial representation equals the sum of those on four letters and three partitions. Indeed complementation pairs the subsets, and the antisymmetric summand is the dimension-three sum-zero representation on four letters, by differences of complementary indicator vectors. The conductor formula for permutation representations and the discriminant tower formula give |disc K| D=|disc E(√u)|=D². This uses unramifiedness at all finite places, including in residue characteristic two. At the real places the square roots can all be chosen real for the totally real cubic. For the mixed cubic take the conjugate pair of roots compatibly, so conjugation fixes two sums and exchanges two.

For x∈O_K write its entries in the given sign order. The signed sum R=x₁+x₂−x₃−x₄ is integral and A₁R is fixed by the stabilizer of the first cubic embedding. The three such expressions are conjugate. In a common overfield the ideal of A₁ is the extension of J_p J_q 𝔡_E⁻¹ by squaring and comparing prime valuations. Contraction gives A₁R∈𝔡_E⁻¹. Hence Tr_K(θx)=Tr_E(A₁R)∈ℤ. The four signs add to zero. Multiplication gives F and

    Tr(u)²−4e₂(u)=2Tr(u²)−Tr(u)²=(p₁q₂−p₂q₁)²=Δ²/d.

For the middle identity eliminate the third coordinates by trace zero. For the last one adjoin a trace-one basis vector to the basis of L. It exists by duality with the primitive element 1 of O. The square of the embedding determinant of this codifferent basis is 1/d. Add the first two embedding rows to the third to get the minor formula.

The squared half pair sums recover u up to a rational square with the fixed labeling. On z₁+z₂+z₃=0 the polynomial Σ_i u_i z_j z_k (the indices i,j,k are different) has coefficients −u₂,u₃−u₁−u₂,−u₁ in z₁²,z₁z₂,z₂². Substitution gives both input lines as zeros. Distinctness follows since proportional inputs would give a rational product class. The binary quadratic is nonzero, giving exactly the two lines. This reasoning uses the marked field, even for cyclic E.

## II. Comparison by adjusting levels

### II.1 Null vectors

For a complex null vector P, Σ P_i²=0, put

    v(s,t)=(s²−t², i(s²+t²), 2st),   [x,y]=x₁y₂−x₂y₁    (i²=−1).

There is a spinor x=(s,t) with v(x)=P, unique up to sign. Take s²=(P₁−iP₂)/2, t²=−(P₁+iP₂)/2, 2st=P₃. Their compatibility follows from the null equation, including st=0 and P=0. For Q=v(y) and ε in the order of I.2 take

    gε(u,w)=(u,w), (iw,iu), (w,−u), (iu,−iw), respectively.

Then Σε_i P_i Q_i = −2[x,gε y]². Direct substitution gives v(gε y)_i=ε_i Q_i. The bilinear dot product expands as −2s²w²−2t²u²+4stuw for y=(u,w). The product is bilinear over ℂ in the root vectors and uses no conjugation. In applications take P_i²=p_i, Q_i²=q_i, P_i Q_i=A_i.

### II.2 Coherent square roots

For real half-angle lifts with parameters (a,b) and (c,e), insert P=(a²−b²,2ab,i(a²+b²)) and the corresponding Q. The four answers are

    −2(ae−bc)², 2(ac−be)², 2(ae+bc)², −2(ac+be)².

Multiplying gives |Δ|=4√D |(ae−bc)(ae+bc)(ac−be)(ac+be)|. For mixed lifts take

    P=(√2 ab,(1−i)(a²−ib²)/2,(1+i)(a²+ib²)/2)

and similarly for Q. The sums are −(ae−bc)²,(ae+bc)²,−i(ac−ibe)²,i(ac+ibe)². The product identity in I.2 fixes the absolute determinant in either signature. Only use these explicit lifts with the displayed parameters. The product convention in I.2 is necessary for deciding whether all four entries require a common sign change.

For coherent choices of null vectors Pʲ put Θ_jk=Σ_i Pʲ_i Pᵏ_i. For three, 2Θ₁₂Θ₁₃Θ₂₃=det[P¹,P²,P³]². For four let a=Θ₁₂Θ₃₄, b=Θ₁₃Θ₂₄, c=Θ₁₄Θ₂₃. Then a²+b²+c²−2ab−2ac−2bc=0. Expand the three- and four-column Gram determinants, using zero diagonal and rank at most three. The four-column relation also follows by squaring the alternating bracket relation and eliminating cross terms. Each vector must be fixed across all pairs. Renormalizing the three edges separately can change the sign of the triple product.

### II.3 Good primes and a simple zero

For points on distinct lines, take P,Q and x=(s,t),y=(s′,t′) as in II.1. Put Ω=ℚ(i,P_i,Q_i for all i,s,s′). At ℓ∤2D with both inputs locally primitive,

- (a) Ω is unramified and contains t,t′,
- (b) each sum lies in Ω as minus twice a square,
- (c) every prime of the field generated by that sum over ℓ is unramified and its valuation on the sum is even.

Here the local argument needs no unramified product class. Use that hypothesis below when naming K.

Indeed the cubic closure is unramified at ℓ. Each conjugate point has even nonnegative valuation, so adjoining its root and i is unramified there. If P₁±iP₂ both vanish in one residue field, so do P₁,P₂ and then P₃. The embeddings seen from a single prime over ℓ cover every prime of E above it. This would put p/ℓ in L. Thus one of the two factors is a unit. Their product is −P₃², so both valuations are even. The second square root defining s remains unramified, and t=P₃/(2s), since none of the field conjugates of a nonzero point vanishes. Likewise for y. The cubic closure is already generated by the conjugates of a nonzero trace-zero element. Apply II.1 and equality of normalized valuations in unramified towers. The minor formula precludes zero sums.

If further ℓ∤n_p n_q and k=vℓ(Δ)>0 in I.2, the integral polynomial F locally has a simple zero mod ℓ, since −8r is a unit. Its lift is in ℚ_ℓ with valuation 2k by comparing constant and linear terms. The other roots are units. Thus there is exactly one dividing prime of K, of degree one and exponent 2k. The square root ideal restricted to those primes has norm the corresponding part of |Δ| and additively cyclic quotient by the degree-one unramified completions and coprimality across rational primes.

### II.4 Partial ramification

Assume I.2, ℓ odd with vℓ(D)=1 and ℓ∤n_p n_q. Set k=vℓ(Δ)≥0. There is one ramified quadratic prime of K over ℓ with residue degree one and normalized valuation −1 on θ. The unramified part has degree two. If k>0 it splits, with valuations 0 and 2k. For k=0 all unramified valuations are zero. Thus the local ideal (θ)𝔡_K is a square with root norm ℓ^k.

Use the cubic algebra ℚ_ℓ times a ramified quadratic with π²=ℓη, η a unit. The valuations of pq are respectively 0 and −2. Write its ramified component as (w₀+w₁π)/π², w₀ a unit. The trace term 2w₀/(ℓη) cannot cancel an integral entry, also at ℓ=3. Thus the heights at degrees 0,1,2,4 are 2k−1,−1,−1,0. Slopes −2k,0,1/2 have horizontal lengths 1,1,2, with the first two merging when k=0. Root valuations here use v(ℓ)=1. The two roots of valuation −1/2 force a single ramified quadratic field, of different exponent one. This exhausts the discriminant exponent. Convert its valuation to −1 at the uniformizer scale.

### II.5 Tame total ramification

Assume I.2, ℓ≥5 with ℓ² dividing D and ℓ∤n_p n_q. Write k=vℓ(Δ)≥0. The cubic is totally tamely ramified with different exponent two. In K a ramified cubic prime of residue degree one has normalized valuation −2 on θ and the remaining linear prime has valuation 2k. The corrected ideal is a square of local root norm ℓ^k.

Indeed for a local extension with ramification e and different exponent δ, Tr(𝔭^a)=ℓ^floor((a+δ)/e)ℤ_ℓ by duality, since containment in ℓ^b is equivalent to a−eb≥−δ. Apply this with a=−4, δ=2, e=3. At degrees 0,1,2,4 the heights are 2k−2,−2,≥−1,0. The quadratic entry is strictly above −4/3. Slopes −2k and 2/3 have lengths 1 and 3 even at k=0. Ramification divisible by three is necessary for each of the last three roots. They form a single totally ramified cubic with different exponent two.

### II.6 The rational tensor map

For a marked pair put C_p={ [y]∈ℙ(E) : Tr_E(py²)=0 }. Choose a base-point-free quadratic lift Y of an isomorphism ℙ¹→C_p over ℚ with Y(e)=1 for a rational vector e. Choose Y′,e′ for q in the same way. Here Y(σ) is E-valued and Y_i is its i-th coordinate under the embeddings. The conic is smooth by separability and p≠0, and contains 1. Scaling the lift achieves the stated normalization. Over ℂ there are g_p,g_q∈GL₂(ℂ) with

    (P_i Y_i(σ))_i=v(g_p σ),    (Q_i Y′_i(σ′))_i=v(g_q σ′).

Indeed each triple gives a degree-two parametrization of the same null conic. Their projective changes come from automorphisms of the parameter line. Base-point-free lifts of the same degree then differ by a constant, absorbed into the substitution by its square root.

Set p(σ)=pY(σ)², q(σ′)=qY′(σ′)², θ(σ,σ′)=Σ A_i Y_i(σ)Y′_i(σ′), θ₀=θ(e,e′). The signs here are polynomial choices. Identify σ⊗σ′ with σ(σ′)ᵀ.

- (i) There is a rational linear isomorphism L₀ from the rational 2 by 2 matrices to K with L₀(e⊗e′)=1 and θ(σ,σ′)=θ₀ L₀(σ⊗σ′)².
- (ii) For all X, Tr_K(θ₀ L₀(X)²)=λ det X with λ=−8 det(g_p) det(g_q)∈ℚ×.
- (iii) For x∈K× with Tr_K(θ₀ x²)=0, the polynomial lift θ(σ,σ′) equals θ₀ x² for some nonzero rational vectors σ,σ′. The new cubic elements are rational trace-zero elements of the two original square classes. They need not be integral points of L. Returning to the positive-product marking multiplies the polynomial value by sgn N_E(Y(σ)Y′(σ′)).
- (iv) When p(σ),q(σ′) belong to L, their oriented determinant equals ±Δ N_K(L₀(σ⊗σ′)).

**Proof.** Put τ=[g_pσ,g_qσ′]. Then τ²=−θ(σ,σ′)/2. The right side lies in K by I.2. A three-point rational grid in each variable gives coefficient descent of the square by interpolation. Choose rational bases beginning with e,e′. Write the bilinear form as the matrix (A,B;C,F₀) in those bases. A≠0 by the norm identity. The square polynomial supplies A²,2AB,2AC and 2(AF₀+BC). Recover B/A,C/A and then F₀/A. Extend τ/A linearly on tensors to define L₀ over ℚ with values in K.

In each embedding, the square of the normalized bracket on decomposable tensors agrees with the square of the corresponding signed bracket divided by its own base value, also squared. The identity is polynomial on rational parameters. Factoring in the polynomial domain gives a single sign, fixed by evaluation at the base. For Z=g_p X g_qᵀ the four unnormalized rows applied to Z in the order of I.2 are

    Z₁₂−Z₂₁,  i(Z₁₁−Z₂₂),  −(Z₁₁+Z₂₂),  −i(Z₁₂+Z₂₁).

These are independent, and multiplication by the frames and division by each nonzero base value preserve independence. This proves invertibility. The sum of the four squares is 4 det Z. Each base value squared multiplied by −2 is the corresponding conjugate of θ₀. Thus (ii) holds as a quadratic identity on all matrices, using the linear rows, without inferring a quadratic identity from rank-one testing alone. Evaluating at I proves rationality. In (iii) L₀⁻¹(x) has rank one and factors over ℚ, by taking one nonzero column and rational multiples. For (iv) take norms and use I.2 on both sides, allowing a common negation of the sum.

### II.7 Separation of pairs

For fixed nonidentity ω, different unordered pairs {χ,χω} give different classes of θ in K×/K×². We give the proof with a rational factor b to use again in IV.1.

Suppose θ′=b θ x² for b∈ℚ×, x∈K×, with the same marking and common twist. For the ordinary version set b=1. Apply II.6(iii) to θ′/b. Recover rational trace-zero elements p″,q″ in the first two classes. They need not be integral. Since the lines of the quartic elements agree, I.2 recovers the same unordered two cubic lines. Equivalently the four signed sums allow inversion of the marking by taking half pair sums. Thus p′=t p″ or t q″ with t∈ℚ×. All the ideals being compared are the inverse different times a fractional ideal square. Consequently (t) is square in E. Above each rational prime some ramification index is odd because the local degrees add to three. Thus every rational valuation of t is even. At any real embedding the points and the recovered elements have the fixed sign of δ. This forces t>0, so t is a rational square. Apply the same argument to the other member. Injectivity of the quadratic-class correspondence gives equality of unordered pairs. No conclusion is claimed that all representatives of one pair give one ordinary quartic square class.

### II.8 Counting with exceptional primes

Put S={𝔓 in K over primes dividing 2D}, s_K=|S|. Write ν(D) for the number of distinct rational primes dividing D. Under I.1 with h≥2 and the full common roster,

    h ≤ 2^(5+s_K) h_K ≤ 2^(9+4ν(D)) h_K.

There are h/2 unordered pairs under the fixed-point-free involution χ↦χω. For every point remove its rational content outside 2D. At such ℓ its exponent is the minimum local valuation, even since e=1 and the different is a unit. Dividing by this rational square preserves the sign, class, integral-square property and rational line. The resulting pair elements are distinct modulo squares by II.7 and have even valuations off S by II.3.

For any finite set S of finite primes put

    V_S={x∈K× : v_𝔓(x) even off S}/K×²,
    U_S=units of the ring of S-integers,
    C_S=Cl(K) modulo the subgroup generated by primes in S.

The sequence 1→U_S/U_S²→V_S→C_S[2]→1 is exact. Halve the exponents outside S, giving a localized ideal class independent of a square multiplier. A principal localized half-ideal allows division by a square leaving an S-unit. A square root of an S-unit in the field is again an S-unit. Every class killed by two gives a generator of its principal square, proving surjectivity. For finite abelian C one has |C[2]|=|C/2C|, so |C_S[2]|≤h_K. With signature (r₁,r₂) of K the free unit rank is r₁+r₂−1+|S|. Cyclic roots of unity contribute one bit. Thus

    |V_S|=2^(r₁+r₂+|S|)|C_S[2]|≤2^(4+|S|) h_K.

Apply this with s_K≤4(1+ν(D)). Infinite places carry no extra factor.

### II.9 Moving a point within its class

Let T₀ consist of odd rational primes dividing D exactly once, and T₁ of primes ℓ≥5 with ℓ² dividing D. Every square class containing a point has a representative point of level coprime to all primes in T₀∪T₁, simultaneously primitive at all primes outside 2D.

Start with p₀ and work on C_{p₀}. Locally seek p=p₀ y² with exact valuations of the inverse different and trace zero. At T₀ use the algebra of II.4. The valuations of p₀ already have the correct parities. Choose a rational-component unit a in its prescribed square class. In the ramified component choose (w₀+w₁π)/π, w₀ a unit in the required residue square class after accounting for π. Take w₁=−a/2 to impose trace zero without changing that class since odd principal units are squares. With normalized valuations v₁,v₂ the required open projective condition on p₀ y² is v₂−2v₁=−1.

At T₁ write π³=ℓη for a base unit η. Indeed for a uniformizer ρ lift the residue of ρ³/ℓ to η and remove the principal-unit cube by lifting a simple root. Powers 1,π,π² give the integral basis by distinct valuations modulo three. On π⁻²(w₀+w₁π+w₂π²) the trace is 3w₂. Set w₂=0 with w₀ a unit of the prescribed residue class. The open projective condition is v(p₀ y²)≡−2 mod 6, invariant under rational scaling of y.

The conic is a rational projective line via the point 1. Weak approximation meets these finitely many nonempty opens. On a rational lift correct y by rational prime powers of exponents −v₁/2 at T₀ and (−2−v)/6 at T₁. These are integers and do not affect other prescribed valuations. Clear remaining denominators away from the chosen primes by an integer multiplier on y. The corrected ideal is integral and a fractional square, hence an integral square. Finally remove content as in II.8. This does not promise any original archimedean bounds.

### II.10 The fixed exceptional set

Under I.1 with h≥2, the full common roster and fixed ω, write S′ for primes of K over 2 together with primes over 3 only if 9 divides D. Put s′=|S′|. Then

    h ≤ 2^(1+r₁+r₂+s′) h_K ≤ 2^(5+s′) h_K ≤ 2^13 h_K.

If 9 does not divide D, the last coefficient may be replaced by 2^9.

Apply II.9 to every class. For each rational prime in T₀ the same unique ramified prime has valuation −1 for all pairs, and the others have even valuations by II.4. At T₁ all valuations are even by II.5. Every other odd prime outside S′ is covered by II.3. Divide each pair element by one fixed pair element. The ratios give h/2 distinct classes in V_{S′} by II.7 with b=1. Apply II.8 and s′≤8, or s′≤4 in the second case. There is no assertion of optimality. If using a nonnegative quartic majorant B(D), the trivial cubic case is retained by max(1,2^13 B(D)). No equality of prescribed constants or general torsion-order implication is assumed.

## III. Two failures at discriminant 16357

### III.1 An odd dyadic valuation

Even for primitive boxed points with nontrivial everywhere unramified product, (θ)𝔡_K need not be an ideal square.

Let f(X)=X³−16X+1, f(t)=0, p=(15−t)/f′(t), q=(11−t)/f′(t). The cubic has no rational root and squarefree discriminant 16357=11·1487. Therefore O=ℤ[t] and 𝔡_E=(f′(t)). For a polynomial of degree at most two divided by f′, its trace is the coefficient of X² by interpolation. Thus 1/f′,t/f′ span L integrally. The two numerator coordinate pairs are primitive and their norms are 56² and 34². For a−t the quotient ring is ℤ/(f(a)) by evaluation. For each prime divisor the quotient has only one residue field of degree one, so the even norm exponents imply ideal squares. The three real roots lie in (−4.04,−4.02),(.06,.07),(3.96,3.98) by endpoint signs. Substitution gives both points in the box, with signs (+,−,+). The determinant has magnitude four.

The identity (15−t)(11−t)=(4−t)(t²+7t+6)² gives the product class. The totally positive unit 4−t is nonsquare at (7,t−1) by reduction to 3. The difference 4−t−t⁴=4(1−4t²) gives the generator (t²+√(4−t))/2 with integral relative trace and norm and polynomial discriminant 4−t. This certifies the everywhere unramified nontrivial product, including at 2. For this test δ may be the class of p, with the other class δaω. The examples need no full roster.

Compute D Tr(pq)=16118. The equation of θ cleared of denominators is

    16357 X⁴−32236 X²−15232 X+16=0.

Substitute X=2Z and divide by 16, giving 16357 Z⁴−8059 Z²−1904 Z+1. Both leading and constant coefficients are odd. At 2 the quartic is unramified by I.2. The residue squaring automorphism acts on the three partitions as a transposition because f mod 2 is (X+1)(X²+X+1). The equation for θ/2 has no root over the two-element field, so this permutation on the four letters has no fixed letter. Of the fixed-point-free types in degree four, a double transposition acts trivially on the partitions. Therefore it is a four-cycle. Thus 2 is inert. The leading and constant coefficients make θ/2 a local unit, so θ has valuation one. The norm of (θ)𝔡_K is 16 by I.2, already exhausted by this prime of degree four. Therefore (θ)𝔡_K=(2) has odd exponent. The argument uses reduction of the integral local element θ/2 and applies in the maximal order without an index assumption.

### III.2 Failure of congruence even up to sign

Change p to p′=(10−t)/f′(t). Its numerator has norm 29² and (15−t)(10−t)=(−t²+3t+12)². The same root intervals give the signs (+,−,+) and the strict box. The coefficient −1 gives primitivity and the cyclic quotient argument again gives a square ideal. The square identity puts p′ in the class of p. Now |[p′,q]|=1. By I.2 the integral ideal (θ′)𝔡_K has norm one, so θ′ is a dyadic unit. Both signs of θ vanish in the residue field. Since 2Λ is locally divisible by 2, neither sign gives the proposed congruence. II.10 only compares ratios away from its exceptional set.

## IV. Rational correction of individual pairs

### IV.1 Projective separation

Under the fixed marking and common twist of II.7, different unordered pairs remain distinct in K×/(ℚ×K×²). The proof in II.7 allows either sign of b since the rational lines ignore the lift sign. One real cubic place suffices to give t>0. The marked labels in I.2 are fixed even for cyclic cubics. Ordinary separation alone would leave possible collisions after varying the rational multipliers and quotienting by signs.

### IV.2 One parity bit at each rational prime

Let p,q be any points with nonidentity everywhere unramified product. No primitivity, box, avoidance of levels or restriction on residue characteristic is assumed. For each rational prime ℓ there is one bit bℓ such that at every prime 𝔓 of K over ℓ,

    v_𝔓(θ)+v_𝔓(𝔡_K) ≡ e(𝔓/ℓ)bℓ (mod 2).                       (A)

Here normalized prime valuations give value one on a uniformizer.

Choose a sufficiently large finite unramified extension M of ℚ_ℓ. The factors of E_M=E⊗M can be taken totally ramified and q/p is square in this product. Indeed q/p differs from pq by a square, and each quadratic algebra is unramified over its local cubic factor. Taking a common multiple of the relevant residue degrees kills all these unramified extensions. Choose y with q=p y² in E_M and change its common sign to arrange ∏p_i y_i=r. Set A_i=p_i y_i and T=Σ A_i in M. Under a compatible embedding the other three roots are U_i=2A_i−T. These four entries are distinct and nonzero by I.2. The three U_i are permuted exactly as the cubic embeddings by the group over M. Thus as an algebra equipped with this generator

    K⊗M ≃ M × E_M,    θ ↦ (T,(U_i)_i).

This argument uses the entire set of roots, so the local choices need not agree with which embedding is named +++ globally. Unramified base change preserves the normalized valuations, ramification indices and different exponents on each resulting factor.

For distinct indices i,j,k the two trace-zero identities lead to

    T U_i=A_i²−(A_j+A_k)²=p_j p_k (y_j−y_k)².                (B)

Indeed p_i=−p_j−p_k and q_i=−p_j y_j²−p_k y_k². The difference in (B) need not be in the i-th factor. To descend, let t generate E as a field and be integral, with minimal polynomial f. Define w_i=(y_j−y_k)/(t_j−t_k). It is fixed by the stabilizer of i, including exchange of j and k, so lies in that factor. Since (t_j−t_k)²=disc(f)/f′(t_i)²,

    T U_i=(N_E(p) disc(f)/p_i)·(w_i/f′(t_i))²

in the i-th factor. The rational numerator has even valuation at every prime, since disc(f)=d[O:ℤ[t]]² and D N_E(p)=±n_p². This includes index primes and 2. In that factor v_i(p_i)≡−d_i mod 2 for the local different exponent d_i. Consequently v_i(U_i)+d_i≡e_i v_M(T) mod 2. The distinguished M entry has different exponent zero and e=1. This gives (A) with bℓ=v_M(T) mod 2, independent of the distinguished entry by the same equations. Passing to an arbitrary ramified splitting field could multiply an odd valuation by an even ramification index.

### IV.3a The single-pair correction

For any pair as in I.2, there is a positive squarefree integer m such that (mθ)𝔡_K is an integral square with root norm m²|Δ|.

Take m to be the product of primes with bℓ=1. Only finitely many bits are nonzero by finite ideal support and the existence of an e=1 factor after unramified base change. Equation (A) gives even exponents after multiplication. Integrality follows from I.2 and m integral. Norms use N_K(m)=m⁴. As N(𝔡_K)=D, the resulting ideal has norm m⁴Δ².

### IV.3b Counting modulo signs

For h≥2 and the full common roster in I.1,

    h ≤ 2^(r₁+r₂) h_K, hence h ≤ 16 h_K for E of signature (3,0)
    and h ≤ 8 h_K for E of signature (1,1).

For each pair correct its element separately and divide all corrected elements by one fixed corrected element. The ratios have everywhere even valuations, since the same different cancels. By IV.1 their classes remain distinct modulo signs times squares. The class of −1 belongs to V_∅ and is nontrivial since K has a real place. Thus

    h/2 ≤ |V_∅|/2 = 2^(r₁+r₂−1) h_K

using the exact sequence in II.8. No preservation of the old level, simultaneous choice of the same m, or square condition on the original ideal is assumed. A collision would give the rational factor ±m₂/m₁ in IV.1. The count uses IV.1 and IV.3a and needs no primitive refinement.

### IV.4 Primitive inputs

If both inputs are primitive then bℓ=0 for every odd ℓ, so m can be 1 or 2. Locally, primitivity at the prime in question suffices.

Take an integral basis beginning with 1. The matrix of (x,y)↦Tr_E(pxy) has first row (0,a,b), gcd(a,b)=1 by primitivity and trace duality. The minors −a² and −b² force cyclic cokernel by elementary divisors. Under the trace pairing it is 𝔡_E⁻¹/(p), locally isomorphic to O/((p)𝔡_E) by an invertible fractional ideal. At a ramified prime the exponent of (p)𝔡_E cannot be ≥2, because reduction modulo ℓ would have residue dimension at least two over the prime field. Its even exponent is therefore zero. The same applies to q.

In the total cubic case, over M as in IV.2, v_i(A_i)=−d_i and T is integral by trace duality. For odd ℓ this gives v_i(2A_i−T)=−d_i. Hence (A) and e_i=3 force bℓ=0 even for wild 3. At an odd partially ramified prime write π²=ℓη over M. On M times the ramified quadratic write

    p=(a,(u−aπ/2)/π),    q=(b,(v−bπ/2)/π).

Trace zero gives these forms, and u,v are units by the cyclic argument. Write v_M(a)=2s, v_M(b)=2t. The compatible local root of pq has entries (c,(w+zπ)/π) where w is a unit, c²=ab, 2wz=−(ub+va)/2. Two rational-over-M entries of θ are c+2z and c−2z. If s≠t both have valuation 2 min(s,t), since v_M(c)=s+t. If s=t both valuations are at least 2s and one equals 2s by their sum. A single even unramified entry forces bℓ=0 by (A). All remaining odd primes are covered by II.3. Replacing p by ℓ²p scales θ by ℓ in the same marking and flips the bit at ℓ. The scaled input is no longer primitive there.

## Exact arithmetic checks

Run `python3 -IBS fields/check_cubic_trigonal.py` from the reproduction directory. The program checks the three cubic numerators, the square identities, the strict intervals, the quartic coefficients and residue tests. It checks the four spinor rows over a grid and determines the trace quadratic by interpolation. Inertness uses the permutation argument in III.1. The local descent and the roster count are paper arguments.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The marked tensor gives rational line recovery. Equation (A) and the pair-dependent squarefree correction hold at all finite primes for a single pair as in I.2. Primitive inputs allow only a possible factor of two.

### CONDITIONAL inputs

The counts in II.8, II.10 and IV.3b require a fixed nontrivial character and the common set of points in I.1. The local and projective statements need only the pairs being compared.

### UNEXPLORED BRIDGE

An effective estimate for the marked quartic groups, including its constants, is still required for a quantitative transfer.

### NEGATIVE REGISTER

At 16357 the uncorrected ideal has odd exponent at the inert prime over 2. Another representative of the same pair has exponent zero.

### DO-NOT-REDO

The dyadic unit and nonunit in III belong to the same pair of cubic square classes. Do not assume their quartic elements agree modulo twice the trace lattice.

~~~yaml
completion_record:
  version: 2
  proved: "Marked comparison with the full roster and local rational correction for one pair."
  open_assumptions: "The comparison assumes h at least two and all the points with a common twist."
  hunches: "A smaller quotient on the image could lower the constants."
  refuted: "Universal unscaled ideal squares and dyadic congruence up to sign."
  do_not_redo: "A rational correction can change the level."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The single-pair correction removes all exceptional finite primes from the ratio count."
  audit_needed: "The exact checks cover the finite examples and polynomial identities only."
  next_attack: "Give a direct source for the common roster or a uniform quartic estimate with constants."
  deliverables_sha256: {}
~~~

</details>
