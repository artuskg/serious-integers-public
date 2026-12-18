# Pairs of cubic square ideals

This is a paper reduction. The main unresolved count is the total contribution of planar classes. Lower bounds on the number of descent classes do not bound it above.

## Cubic data and inputs

E is a cubic number field of signed discriminant d=εD, ε=±1, D≥23 (≥49 if totally real), O maximal, 𝔡 the different. Use ordinary quadratic class characters including 1, equivalently everywhere unramified quadratic squareclasses aχ, positive at all real places. Their number is h=|Cl(E)[2]|. Choose an oriented integral basis of the trace-zero part L of the codifferent. Write [p,q] for its determinant. Take these inputs.

* G(p)=D N(p) is an integral binary cubic on L of discriminant d. Write t(p)=D e₂(p)=−D Tr(p²)/2, with eᵢ elementary symmetric. A point means nonzero p∈L with (p)𝔡=Jp² for an integral ideal Jp. Write np=N(Jp), G(p)=σp np², σp=±1. Points share a twist when pq represents an everywhere unramified character χpq, including the trivial character.
* There is a simultaneous choice of points pχ on distinct lines in the box max|pᵢ|≤1, indexed by the characters with pχ≡δ aχ modulo squares for one fixed δ of mixed signs in the totally real case. All counting statements use ONE such choice. At most one selected point has t=0. Fewer than 87D^(1/4) are outside the big set defined by 27D G²>D^(9/4) and |4t³+27D G²|>D^(9/4). Big points have |N(p)|>D^(−3/8)/√27.
* Use ordinary class field theory, the theorem that the ideal class of the different is a square, local unramified quadratic theory, the conductor-discriminant formula and standard lattice and elliptic curve theory.

## A. Determinants and cyclic divisors

For primitive z∈L the quotient O/(z)𝔡 is additively cyclic. Indeed the trace matrix Tr(z bᵢ bⱼ) in a basis starting with 1 has first row (0,a,b) with coprime a,b by primitivity. Minors −a²,−b² make the first two invariant factors 1. Its cokernel is the codifferent modulo zO, isomorphic to the quotient by local principality. Modulo ℓ its dimension is Σ f𝔭 min(e𝔭,v𝔭((z)𝔡))≤1. Thus over ℓ dividing G(z) there is a unique divisor 𝔭=𝔭ℓ(z), of degree one and unramified if its exponent exceeds one.

For any integral ideal b with cyclic quotient the trace on b/𝔡 surjects onto ℤ. Otherwise ideal stability and trace duality give b⊂mO for m>1, impossible. Thus L∩(b/𝔡) has index Nb and, if containing primitive z, equals ℤz+Nb L by index. Applied to 𝔭ʲ this says ℓʲ|[z,q] iff 𝔭ʲ|(q)𝔡 for j≤vℓ G(z). For primitive z,q with the same prime divisor the determinant valuation is at least the smaller valuation, exactly that if unequal (test one higher on the larger side). If only one has this prime it is zero. Hence N((z)𝔡+(q)𝔡) divides [z,q]. For primitive points N(Jp+Jq)² divides [p,q], and [p,q] is prime to np nq iff the ideals are coprime.

For u=pq the identity Tr(u)²−4e₂(u)=ε[p,q]²/D follows by eliminating third coordinates with trace zero. The expression is the square of an embedding minor, computed by adjoining a trace-one basis vector to L. Summing the three squared minors gives t(p)t(q)−t(p,q)²=3εD[p,q]²/4 for the half-polar form. Expanding G(xp+yq) gives x²y coefficient B₁(p,q)=G(p)Tr(q/p) and discriminant d[p,q]⁶ by substitution.

In coordinates (p₁,p₂) or (p₁,Im p₂), trace splitting gives covolume 1/√D and box area A=3 or √3+2π/3<4 by slicing. Assume explicitly that b is an integral ideal with O/b additively cyclic. For k≥2 lines through nonzero box points of L∩(b/𝔡), angularly order ± representatives. The 2k triangles with vertex zero have disjoint interiors and area ≥Nb/(2√D) each. Thus ≤max(1,A√D/Nb) lines, in particular for a squared unramified degree-one prime. When b²|(p)𝔡, O/b² cyclic and m=Nb≥2D^(1/4), at most one selected point occurs per b. Through m≤M the count is ≤Σ 3^ω(m)≤M(1+ln M)² by three choices per prime and the ternary divisor sum. For primitive points of y-smooth level ≥2D^(1/4), y≥2, multiply prime factors up to first crossing and use M=2yD^(1/4).

## T. Dyadic restriction

First take primitive points of one twist. At dyadic primes a unit defining an unramified or split extension is a square modulo 4 (use an integral generator of unit discriminant). If d is even the ramified prime has residue field of order two and is absent from both squared ideals by A. Thus q/p is a unit congruent to 1 modulo π² for a uniformizer π. The ideal (q−p)𝔡 contains this prime as a factor at least twice, forcing q−p∈2L by A after removing odd content.

For odd d, locally each point is a unit or divisible by 4. Equal residues modulo 2L imply equality modulo 4L since a unit square root reducing to 1 squares to 1 modulo 4. Suppose three nonzero classes occur. Then ap+bq+cr=0 with odd cyclic determinant coefficients. At an all-unit place, divide by p and write a+bs²+cu²=0 modulo 4. Modulo 2, u=1+s so (a+c)/2+((b+c)/2)s²+s=0 in the residue field. Since s is neither 0 nor 1, both coefficients must be 1, the field contains 𝔽₄ and a=b=c modulo 4. At a degree-one place exactly one of the three vanishes modulo 2 by the index-two kernel. The other two agree modulo 4 so their coefficients sum to 0 modulo 4. Type 3 is impossible by the field condition, type 21 by incompatible coefficients (the degree-two place has all units by A), and type 111 by three distinct kernels and incompatible pair sums. Thus at most two classes, with constant odd oriented cross residue modulo 4. In particular no determinant is 2 modulo 4 for odd d.

For arbitrary content remove its square part, writing p=s z with s squarefree and z primitive. Each ℓ|s forces every odd-ramification-index prime there to divide (z)𝔡 to odd exponent, hence a single degree-one prime and ramification of ℓ. For d odd sign z by ±1 congruent to s modulo 4. The local proof applies unchanged to these signed vectors. For d even, odd s gives one common primitive class by the ramified argument, even s forces the fixed kernel of the unique odd-index prime over 2. Thus primitive directions occupy at most two nonzero classes. No three selected lines are pairwise adjacent (primitive absolute determinant 1). For three distinct directions, some absolute determinant is ≥4 if d is odd or all three squarefree contents s are odd. This includes triples of primitive points. For odd d a repeated class gives divisibility by 4. For even d and odd contents write the three representatives as p,p+2u,p+2v. The determinants divided by 2 reduce modulo 2 to [p,u], [p,v], [p,v]−[p,u]. One is even. For arbitrary contents five distinct directions suffice since three share a class. Distinctness ensures a nonzero determinant.
The restriction matters. For t³=214, O=ℤ[t], d=−1236492, use the basis (t²,t)/642. Points (0,1), (−2,12), (6,−32) have directions (0,1), (−1,6), (3,−16) with absolute determinants 1,3,2. The directions alone need not be square points.

Indeed the pure cubic is maximal by squarefreeness and 214≡7 modulo 9. The different is (3t²), so (p)𝔡=(xt+y) at (x,y), with norms 1,16,13456. At 2 there is a single totally ramified prime and at 29 only the degree-one prime dividing 6t−32 contributes, to exponent two. The box bound follows from 16/3<t<6 at the real place and |tᵢ|<6 everywhere. All real signs are positive. Multiplication of the last two generators by (107/t²)² gives 3t²−107 and 321−8t², congruent to (1+t+t²)² and 1 modulo 4 and units at 2. Thus their ratios to the first point give everywhere unramified classes. The two sign rows at t=4 modulo 5 and t=3 modulo 11 are (+,+,−) and (+,−,−), separating the three classes. For the cyclicity condition in A, b=2O instead gives index 4 for 2L whereas Nb=8.

## B. Odd local laws and reciprocity

Let z be primitive, ℓ odd dividing G(z), 𝔭=𝔭ℓ(z). For points q,q′ of any content sharing a twist with both [z,q],[z,q′] units at ℓ,
χqq′(𝔭)=([z,q][z,q′] / ℓ) in Legendre notation.
Multiply by a local generator of the different before reduction. This linear functional on L modulo ℓ has the same kernel as [z,·] by A, so the constant cancels as a square, even at a ramified prime. On a fibre [z,q]=[z,q′]=m≠0 every such prime with ℓ∤m therefore has trivial character value.

Let p be a primitive point, ℓ odd dividing np, k=vℓ(np), q of any content in its twist and ℓ∤[p,q]. Then
χpq(𝔭ℓ(p))=(σp B₁(p,q) / ℓ)=(σp Bp / ℓ)([p,q] / ℓ).
Indeed the completion at that divisor is ℚℓ. Elsewhere above ℓ the quotient q/p is integral. Hence σp B₁≡np²(q/p)𝔭 modulo ℓ^(2k), a unit in the squareclass of pq. For [p,e]=1 define Bp=B₁(p,e). The same unit computation works also at 2 for primeness without using a residue symbol. Since B₁(p,p)=3G(p), Bp is well defined modulo np² and B₁(p,q)≡Bp[p,q] modulo np².

For primitive p,q in one twist with odd levels and coprime Jp,Jq, let σ be their common norm sign. Write (aχ)=bχ² with fractional ideals. The pairing ψ([bχ]) is bilinear, with diagonal Q(χ) and alternating polarization Δ(χ,ψ)=Q(χψ)Q(χ)Q(ψ). Multiplying the two local formulas over the levels gives the product of Jacobi symbols (σ B₁(p,q) / np)(σ B₁(q,p) / nq)=χpq(Jp Jq)=Q(χpq), since the root ideal for pq is Jp Jq/𝔡 and the different has square class. Fix a twist base p*, put χp=χ(p*,p) and Γp=Q(χp)(σ Bp / np). Thus
([p,q] / np)([q,p] / nq)=Δ(χp,χq)ΓpΓq.
For three such points pairwise satisfying the hypotheses the three left sides multiply to Δ(χpq,χpr) by bilinearity. This identity makes no assertion about equidistribution.

## H. One quartic lattice per nonidentity product

Take ω=χpq≠1, u=pq and square roots Aᵢ of uᵢ with product r=np nq/D>0. Then θ=Σ Aᵢ and its even sign changes solve
X⁴−2Tr(u)X²−8rX+Tr(u)²−4e₂(u)=0
by expansion. No nonsquare rational class can define this extension since a ramifying rational prime has some odd local degree in E. Thus u is nonrational, and even in the normal closure of E it is nonsquare (the only possible extra quadratic extension there comes from √d). Its conjugate classes have rank two since all are nontrivial with trivial product. The four sums are distinct and transitive, acted on by even sign changes and the cubic permutation group, giving A₄ or S₄ with maximal point stabilizer. The partitions into two pairs give E, and the six two-subsets give E(√u). The permutation representation on six plus a trivial copy equals those on four plus three by splitting into complement-even and complement-odd functions. Discriminants and the unramified tower give |disc ℚ(θ)|=D, including wild places. The quartic signature is (4,0) or (2,1), so its signed discriminant is d.

For an integral quartic x label conjugates in sign order +++, +−−, −+−, −−+. Then R=x₁+x₂−x₃−x₄ belongs to E(√u) by its pair stabilizer. Interchanging complementary pairs negates R and A₁, so A₁R belongs to E. Since A₁ generates the extension of Jp Jq/𝔡, this product lies in the codifferent. Hence Tr(θx)=Tr_E(A₁R) is integral. Thus θ belongs to the trace-zero quartic codifferent Λ and Nθ=ε[p,q]²/D by A. Its ideal times the different has norm [p,q]², giving a generator of the codifferent exactly at absolute determinant 1 and even determinant valuation at inert primes.

Fix a generator a of ω and roots gᵢ of its conjugates with positive product, respecting complex conjugation. Put K=ℚ(Σgᵢ). For pq=c²a choose N(c)>0. Then Aᵢ=cᵢgᵢ gives θ∈K because the stabilizer of Σgᵢ permutes its summands and the cᵢ together. The four embeddings are fixed by sign patterns. Recover pq up to a rational square from the squared half pair sums. For trace-zero z on a line with Tr(pq/z)=0 the numerator is a binary quadratic Σ uᵢ zⱼ zₖ, nonzero by eliminating z₃. Its two lines are p,q, necessarily different by nontriviality of ω. Thus ℚθ recovers the unordered lines up to simultaneous cubic automorphism. In the cyclic case the three conjugate characters are distinct (the three conjugate classes multiply to 1) and give the same quartic up to conjugacy. For fixed ω the injection holds without ambiguity.

## C. Bounded windows

Ignore t=0. In the totally real case sort conjugates by absolute value as k,j,i descending. The odd sign is k. With Pp=|pₖ| set z=|pⱼ|/Pp∈(1/2,1), on two arcs for the fixed signs. In the other signature p₂=−p₁/2+iy, a=√3 p₁/2, t=D(y²−a²). Use four arcs by signs of t and ay. Put z=y/a for t<0, a/y otherwise, 0<|z|<1. On one arc with distance Δ=|zp−zq|, |[p,q]|/√D is Δ times Pp Pq, respectively (2/√3)|ap aq| or (2/√3)|yp yq|, by the embedding minor. Upper multipliers are 1, √3/2, 2/√3. Big points satisfy Pp>.916D^(−1/8) or max(|a|,|y|)>.5D^(−1/8) by bounding the norm above by Pp³/4 or 8 max(|a|,|y|)³/(3√3).

For any subset of size m with t≠0 count ordered distinct same-arc pairs at distance ≤w by P(w). Cut each arc into M equal half-open intervals, M≥1 integral, so (number J,width w)=(2M,1/(2M)) or (4M,1/M). With occupancies nᵢ, m²≤JΣnᵢ²≤J(m+P(w)), hence P(w)≥m(m/J−1), m≤J+√(JP(w)). For m>0, m≤J times the mean occupancy as seen by a random member, Σnᵢ²/m.

Take x=D^(1/4), M=ceil(x/2) or ceil(x). Then J≤1.756x or 5.827x, in the latter case J+1≤6.284x. For all points P(1/x)≤κx implies h/x≤1.756+1.326√κ or 6.284+2.414√κ, allowing one exception. With P_big restricted to big points and λ=h/x, the same reasoning gives
λ<93.284+√(5.827 P_big(1/x)/x).
Thus the big-only price κx gives λ<94+2.5√κ. Sum P_big(1/x)=Σ Pω over nonidentity products. If each Pω≤K then λ<187+6K by a√λ≤(λ+a²)/2. Thus K=D^η, η≥0 gives h≤193D^(1/4+η). For y=D^(9/40) repeat the all-points argument with y in the ceilings, J≤6y, J+1≤6.5y. P(1/y)≤κD^(11/40) suffices for h≤(6.5+2.5√κ)x. These are sufficient prices only.

## H2–H3. Conjugates and boxes

Totally real, write z=sin²α, π/4<α<π/2, Π=√(Pp Pq), s=αp+αq, u=αp−αq. The positive roots divided by Π are 1, sin αp sin αq, cos αp cos αq. The four θ values a,b,c,d in the corresponding sign order are Π times
1+cos u, 1−cos u, −1−cos s, −1+cos s.
There are four assignments from signs of the fixed roots. Since Δ=|sin u sin s|, b≤ΠΔ²/sin²s, |c|≤Πsin²s, |d|≤2Π.

With one real place write p₂=ρp exp(iφp), p₁=−2ρp cos φp. Put Π=√(ρp ρq), m=(φp+φq)/2, h′=(φp−φq)/2, c₀=√(cos φp cos φq)>0. Roots are 2Πc₀ and a conjugate pair ±Π exp(±im) with common sign. The two real values are 2Π(c₀±|cos m|) and the complex ones 2Π(−c₀±i sin m). Thus c₀²=cos²m−sin²h′ and the smaller real value b=−2Π sin²h′/(c₀+|cos m|) can occupy either real embedding. The product is −4Π⁴ sin²(2h′). For t<0 the angles share an interval of length π/3, c₀>1/2, |sin m|<√3/2. Tangent subtraction gives Δ=|sin 2h′|/(√3 c₀²), so |b|≤Π c₀³ Δ² using cos²h′>3/4. For t>0 the interval has length π/6, c₀<1/2, Δ=√3|sin 2h′|/|sin φp sin φq| by cotangent subtraction. Thus |b|≤.09ΠΔ²/c₀ using cos²h′>cos²(π/12).

For fixed ω sort unordered big pairs with Δ≤w≤1 by arc, embedding assignment, dyadic upper endpoint P of Π, and dyadic upper endpoint e of sin s (real) or c₀ (one real, t>0 only). Endpoints 1,1/2,… cover (P/2,P] and likewise for e. Use coordinates b,c,d or b,Re z′,Im z′ with z′ a fixed complex embedding. Replacing the omitted real coordinate by trace has determinant one. The inverse different splits off trace one, giving covolumes 1/√D and 1/(2√D). Both ±θ are in centered boxes with half sides
* real P(4w²/e²,e²,2),
* one real t<0 P(w²,2,√3),
* one real t>0 P(.18w²/e,2e,2).

Let L₂=log₂ D. The norm bound gives sin 2α>.877D^(−3/16) and |cos φ|>.0962D^(−3/8), since Pp,ρp≤1 and the norms are Pp³ sin²(2α)/4 or 2ρp³|cos φ|. Also ρp>.288D^(−1/8) by C. Thus sin s and c₀ inherit these lower bounds. Counting dyadic endpoints gives at most 8(L₂/8+1.13)(3L₂/16+1.19) or 4(L₂/8+2.8)(3L₂/8+5.38) classes, each bound ≤3(L₂+19)²/16.

## G. Dimension and the planar charge

In a symmetric convex body containing r independent lattice vectors in dimension r, the half-open cell of their sublattice lies in r times the body. Cells meeting it lie in (2r+1) times the body. Disjoint volume and the index per cell bound lattice count by (2r+1)^r times volume divided by covolume. A full class (span three) therefore has at most 10976, 9507 or 1976 times P³ w²√D unordered pairs respectively, using two signs and 343·16√3<9507. Summing with ΣP³=8/7 and both orders costs ≤37632(L₂+7)w²√D per product. Indeed the multipliers before w²√D are bounded by 2·10976·(8/7)·8(3L₂/16+1.19) or 2·(8/7)·4(9507+1976(3L₂/8+4.38)).

A one-dimensional class has one pair by H. Any other nonfull class spans a plane V normal to a trace functional Tr(κ·) for an integral nonrational κ∈K by rationality and trace duality. In any plane lattice basis f,g the binary form D N(kf+lg) has integral values and four distinct linear factors since f/g generates K by primitivity. Each pair gives a different projective argument there of value ε[p,q]². Thus the double cover has genus one.

G1. At w=1/x let Ppl count ordered pairs in these planar classes, summed over products. Full and singleton charges give
P_big(w)≤A h+Ppl, A=37632(L₂+7)+(3/8)(L₂+19)².
If Ppl≤κ₃x, split the square root in C and absorb √(5.827Aλ) as before. Then λ<187+6A+5√κ₃, hence
λ≤230000(L₂+7)+(9/4)(L₂+19)²+5√κ₃.
If every planar class has at most κ₂ unordered pairs, κ₂≥1, charge all nonfull classes at κ₂ times the singleton allowance. The same calculation gives λ≤230000(L₂+7)+(9/4)κ₂(L₂+19)². Neither estimate supplies a uniform bound for the planar population.

## G2–G3. Totally real normal test

For a planar class let N count ALL points of Λ∩V in its box, including zero. Let Bᵢ denote the half sides b,c,d and Xᵢ the product of the other two half sides. One can choose the integer κ in G so that
|κᵢ−κₐ|≤100√D Xᵢ/N.
Indeed the integral dual on Λ is induced by integral quartic elements because trace one splits off. Take the primitive normal n=(κᵢ−κₐ) in these coordinates. The plane lattice has covolume |n|/√D by completing a basis, and projection along i scales area by |nᵢ|/|n| into a rectangle of area 4Xᵢ. Apply the rank-two cell estimate with factor 25. Vanishing components need no division.

Write X,Y,Z for the three products temporarily. Since κ generates K, the product of six absolute gaps is I√D with I=[O_K:ℤ[κ]]. Bound the other three gaps by pair sums to get
I N⁶≤10¹² D^(5/2) XYZ(X+Y)(X+Z)(Y+Z).
For w=D^(−1/4) the products divided by P² are (2e²,8w²/e²,4w²) with product 64w⁴. If e⁴≥4w², the three sums in the same units are ≤4e²,3e²,12w²/e². Thus N⁶≤9216·10¹² D P¹² e² and N≤458P² e^(1/3) D^(1/6). Otherwise the sums are ≤16w²/e²,8w,12w²/e². This gives N⁶≤98304·10¹² D^(5/2)w⁹P¹²/e⁴. Since e>.877D^(−3/16), in all cases N≤750P² D^(1/6). There are at most (N−1)/2 unordered pairs.

For Y≥1 and N>800P²Y, substitution forces simultaneously
|κ_d−κₐ|<1/(2Y), |κ_c−κₐ|<1/(Ye²), |κ_b−κₐ|<e²√D/(4Y).
If for every nonidentity ω, every numbering and every dyadic e these inequalities exclude every nonrational integer of K, then each planar class costs ≤400P²Y pairs. Since ΣP²=4/3, the ordered contribution per ω from planes is at most 800Y(4/3)8(3L₂/16+1.19)≤1600Y(L₂+7). Add full and singleton charges. Thus
Pω≤(37632+1600Y)(L₂+7)+(3/8)(L₂+19)²,
h/x≤(230000+9600Y)(L₂+7)+(9/4)(L₂+19)²
by C. Exclusion is an assumption.

## G4–G6. The plane equation and finite descent

Write the minimal polynomial of κ as F(T)=T⁴−aT³+bT²−cT+d₀. The conjugates of λ∈O are κₐκ_b+κ_cκ_d and its two repartitions in the cubic resolvent. Differences are products of two gaps, so λ generates E. Put v=a²−4b+4λ. For θ∈Λ∩V, trace duality against 1,κ,κ²,κ³ gives
θ=(s+tκ)/F′(κ), t=Tr(κ²θ), s=Tr(κ³θ)−at
with integers s,t (t here is a new variable). Indeed the dual basis consists of coefficients of F(T)/(T−κ) divided by F′(κ), by interpolation. This is forward only. Since N(F′)=I²εD, a pair gives N(s+tκ)=(I[p,q])². Distinct pairs give distinct (s:t).

The smooth projective model of Y²=X⁴+aX³+bX²+cX+d₀ has equation
y²=N_E(x+λ)=x³+bx²+(ac−4d₀)x+(a²−4b)d₀+c².
Take x=2(Y+X²)+aX, A=4x+4b−a², 2y=AX+ax+2c. Squaring gives AX²+2(ax+2c)X+4d₀−x²=0. Completing the square gives the cubic, whose coefficients also follow by symmetric functions. Invert where A≠0. The roots on either side are distinct, hence the birational map extends on the smooth models.

For an actual pair use the common embedding labels of H throughout. The map T(β)=Σ βᵢ Aᵢ in K, with even sign conjugates, identifies E linearly with its trace-zero space by equivariance and independence of the sign columns. Put κ=a/4+T(γ), Bᵢ=γᵢ Aᵢ. Then v=16γ²pq by squared pair differences. Tr(T(α)T(β))=4Tr_E(αβpq). Only all-distinct indices survive the cubic trace with T(1), so t=8r e₂(γ) using Tr(κθ)=0. Since e₂(γ)=N(γ)Tr(1/γ) and Tr(γpq)=0, H gives t=0 exactly for γ proportional to 1/p or 1/q.

Set
Y₀=−(v₁−v₂)(v₁−v₃)(v₂−v₃)(p₂q₃−p₃q₂)/64,
δ±=2s²+ast+λt²±2Y₀.
For t≠0 the two abscissae at X=s/t, Y=±Y₀/t² satisfy δ±=t²(x±+λ), and modulo squares
δ+≡−fᵥ′(v)d N(q)q, δ−≡−fᵥ′(v)d N(p)p
where fᵥ is the cubic minimal polynomial of v. Here is the sign calculation. Write πᵢ²=pᵢ, ρᵢ=Aᵢ/πᵢ. For μ=s+tκ, the products μₐμ_b, μ_cμ_d equal −fᵥ′(v₁)/4 times the respective squares of
R₁=(B₂+B₃)(π₂ρ₃−π₃ρ₂), R₂=(B₂−B₃)(π₂ρ₃+π₃ρ₂).
Indeed θₐθ_b=A₁²−(A₂+A₃)²=(π₂ρ₃−π₃ρ₂)² by trace zero, and F′(κₐ)F′(κ_b)=−64(B₂+B₃)²(B₁²−B₂²)(B₁²−B₃²). Reverse both internal signs for the other product. Now −fᵥ′(v₁)R₁R₂/4=Y₀ is invariant since both alternating factors change sign, with square Nμ, hence Y₀=±I[p,q] integral. Adding the products and ±2Y₀ uses R₁±R₂, equal respectively to 2ρ₂ρ₃(γ₂p₂−γ₃p₃) and 2π₂π₃(γ₃q₃−γ₂q₂). Neither difference vanishes for t≠0. For nonrational z∈E, (z₂−z₃)²=disc(f_z)/f_z′(z₁)² has class d. This proves the formulas.

Among n≥2 unordered pairs in a fixed plane at most one has t=0 by injectivity. The remaining δ classes have a common factor −fᵥ′(v)d N(p*) for any point p* in these pairs, times the corresponding p or q, since norms agree modulo squares. Distinct pairs for fixed ω share no character. Ratios of different classes are nontrivial unramified characters. The map (x,y)↦x+λ modulo squares, identity to 1, is a homomorphism by substituting −λ into the cubic minus the square of a chord or tangent. Vertical lines use inversion. Thus at least 2(n−1) different cosets modulo doubling occur. Irreducibility excludes rational 2-torsion so rank ≥log₂(2n−2). No uniform rank or integrality claim follows.

## Counting translated models

In one fixed totally real E take a common Y≥1 for all normals satisfying the three strict bounds of G2 at occupied scales. After multiplying gaps from κₐ by Y their bounds are B=e²√D/4, C=1/e², H=1/2. The three λ differences cost at most H(B+C), C(B+H), B(C+H) divided by Y². All are ≤(3√D/8+1/(2e²))/Y²≤2√D/Y²=R by the occupied lower bound for e. The two differences from one conjugate give O/ℤ as a lattice of covolume √D by subtracting one row in a basis starting with 1. A nonzero diameter ρ of conjugates satisfies √D≤ρ³/4 by the gap product. Thus a shortest vector u has length ≫D^(1/6). Count along parallel rows spaced √D/|u|, using |u|²≪√D by the planar lattice bound. This gives O(1+R/D^(1/6)+R²/√D) possible λ modulo integer translation, hence O(D^(1/6)) for Y=D^(1/12). Translation shifts x. This counts models, with no bound on pairs per model.

## Further consequences

For t=0 and γp rational the factorization still gives δ−=4s² nonzero and its class formula, while δ+=0. Thus the common factor times p is trivial and times q has class ω. Interchange p and q for the other normal. The two points over infinity give exactly these classes. The positive branch maps to the identity, the negative has x₀=(a²−4b)/4 by the Laurent expansion through the constant term, so x₀+λ=v/4. This extends the bound to 2n cosets without assigning a squareclass to zero.

For one real place and w=D^(−1/4) let N count all points of the plane lattice in the chosen box. With Xᵢ defined by complementary half sides, duality in b,Re z′,Im z′ gives bounds for |κ_b−κₐ|, |Re(κ_z−κₐ)|, |Im κ_z| of (2X₁,X₂,X₃) times 100√D/N. Use trace with a factor two on complex coordinates. The six absolute gaps in these units have product ≤4X₁X₃(X₂+X₃)²(2X₁+X₂+X₃)². Compare with √D. For t(p)<0, X/P²=(2√3,√3w²,2w²) gives N≤650P²D^(1/6). For t(p)>0 use (4e,.36w²/e,.36w²). Then N⁶≤4·10¹²·4·.36·.72² P¹²D (8√e+.72w²/e^(3/2))². For e≥w the parentheses are ≤8.72. For e<w shrink the first half side to at most Pw, since |cos m|≥|sin h′| implies |b|≤2Π|sin h′|≤.6Πw. For this smaller box X/P²≤(4e,2w,2we). The product after removing 4P¹² is ≤8·16·144 w⁵ e²≤8·16·144 w⁶. Thus the count in the box actually used is always ≤650P²D^(1/6). This last bound concerns boxes retaining the pairs, without a claim for all points in an unshrunk box.

In C, let c≥10⁵, κ₁=(c−187)/6 and κ*=((c−94)/2.5)². Suppose Pω≤κ₁ for all nonidentity products on this same selection. Then P_big(1/x)≤κ* · x. Indeed, for x≥4 we can take J≤5x in C, so h/x≤187+5κ₁ by the same absorption. Thus P_big(1/x)/x≤κ₁(187+5κ₁)≤κ* by κ₁≤c/6, 187≤.002c and κ*≥.159c². If x<4, A bounds h by 4x²<64, enough directly. This is a one-way implication only.

## Averaging the totally real normal test

For Y≥1 let H(Y) count nonidentity products ω admitting a nonrational quartic integer satisfying the three strict G2 gaps for some numbering and some dyadic e>.877D^(−3/16), counting each ω once. Put U=max(1,(15/16)D^(1/6)). For each ω let yω be the supremum of 1 and the Y≤U at which it is counted. In each occupied planar class N≤800P² yω. Otherwise choose Y strictly between yω and N/(800P²)≤U and apply G2. Thus summing as in G3 costs at most 1600(L₂+7)yω ordered planar pairs per product. By monotonicity Σ(yω−1)=∫₁ᵁ H(Y)dY. No interchange of a different E at each scale is allowed.

The hypothesis H(Y)≤C h Y^(−δ) throughout [1,U], for an absolute C and fixed δ>.8561, suffices to beat the exponent 2294136875/8373141504 for totally real cubics. Indeed write J=∫₁ᵁ Y^(−δ)dY. Full, singleton and planar charges together give P_big(1/x)≤h[(39232+1600CJ)(L₂+7)+(3/8)(L₂+19)²]. Apply the absorption in C to get h/x at most 187 plus six times the bracket. Up to logarithms the resulting exponent is 1/4+max(1−δ,0)/6. This implication includes no assertion that such a tail bound holds.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The odd local laws, quartic construction, window estimates and planar charges hold under the displayed inputs. The dyadic bound for triples requires the stated parity guard.

### CONDITIONAL inputs

Use one simultaneous system and the stated classical inputs. The revised dyadic and cyclicity text awaits independent comparison. The tail estimate is an open hypothesis.

### UNEXPLORED BRIDGE

Control the distribution of normal gaps across product characters.

### NEGATIVE REGISTER

Removing even content can break the determinant bound for triples. A noncyclic quotient can give the wrong index.

### DO-NOT-REDO

Use the nonzero descent branch at infinity. Keep the retained box explicit.

```yaml
completion_record:
  version: 2
  proved: "The odd local laws, quartic construction, window estimates and planar charges hold under the displayed inputs. The dyadic bound for triples requires the stated parity guard."
  open_assumptions: "Use one simultaneous system and the stated classical inputs. The revised dyadic and cyclicity text awaits independent comparison. The tail estimate is an open hypothesis."
  hunches: "Control the distribution of normal gaps across product characters."
  refuted: "Removing even content can break the determinant bound for triples. A noncyclic quotient can give the wrong index."
  do_not_redo: "Use the nonzero descent branch at infinity. Keep the retained box explicit."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Control the distribution of normal gaps across product characters."
  audit_needed: "Check the guarded line count and the precise parity restriction separately."
  next_attack: "Control the distribution of normal gaps across product characters."
  deliverables_sha256: {}
```

</details>
