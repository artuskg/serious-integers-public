# Cubic square ideals, selected characters and small terms

## D. Cubic orders and trace forms

Work over a cubic field E with maximal order O, different 𝔡, discriminant Δ=εD of sign ε, D≥23. Write N, Tr for norm and trace, f_g(X)=N(X−g), e₂ for the second symmetric function, and g₀=g−Tr(g)/3 when centering g. Use the rank-two lattice L of trace-zero elements of 𝔡⁻¹. A square-ideal point is a nonzero p in L with (p)𝔡=J², J integral of norm n. The box has all embedding moduli ≤1. For transfers to characters assume these inputs. Ordinary quadratic characters including the identity have distinct Kummer classes aχ, positive at the real places, corresponding to quadratic extensions unramified at finite places and split at infinity. For any fixed twist δ with (δ)𝔡 a square of a fractional ideal and mixed signs in the real cubic case, take one square-ideal point pχ per character in the box with pχ≡δaχ modulo squares. Count over all such simultaneous admissible choices. The number of characters equals h₂=|Cl(E)[2]|.

**D1.** Choose an integral basis (1,θ,ω). For λ≠0 in L put (u,v)=(Tr(θλ),Tr(ωλ)), γ=vθ−uω. Write F(γ) for the determinant of 1,γ,γ² in this basis. Then
    λ f′γ(γ)=F(γ),   Δ Nλ=−F(γ),   (λ)𝔡=(F(γ))𝔠γ⁻¹,
where 𝔠γ is the conductor of Z[γ] in O. In particular G(λ)=D Nλ is an integral binary cubic of discriminant Δ.

The trace dual identifies L with Hom(O/Z,Z). The displayed rotation is unimodular and γ is nonrational. Its class spans the integral annihilator when λ is primitive. The determinant definition changes γ by a sign modulo Z under basis change and preserves the oriented value F(γ). For μ=1/f′γ(γ), Lagrange interpolation gives traces of μ times 1,γ,γ² equal to 0,0,1. Thus λ=Tr(λγ²)μ and this coefficient is the determinant F. Taking norms uses N(f′γ(γ))=−Δ F². The index form in two generator coordinates is the product of the three conjugate differences divided up to sign by the basis embedding determinant δ₀. The three pair determinants of these linear forms equal ±δ₀. Hence the discriminant is δ₀⁶/δ₀⁴=Δ, unchanged by rotation or sign. The power basis pairing gives Z[γ]ᵛ=μZ[γ] by its unit antidiagonal. Dualizing xO⊆Z[γ] gives xμ∈𝔡⁻¹, proving the conductor formula and the last equality.

**D2.** For p=s p₀ in L, p₀ primitive and s positive integral, use γ from p₀, I=|F(γ)|. The criterion for a square ideal is exactly that (sI)𝔠γ⁻¹ be a square. In that case n²=s³I, s divides n, and 𝔠γ J²=(n/s)²O. Indeed apply D1 and take norms. Thus the conductor is square and I=n² in the primitive case. Conversely a primitive generator class with the criterion gives p=sF(γ)/f′γ(γ) by the inverse rotation. Scales for one line differ by a positive rational square since their cubed ratio is square.

**D3.** Up to sign a primitive line determines the point modulo squares and sign by D2. At a fixed twist the norm sign is prescribed, so this gives an injection from the selected characters to primitive generator lines. For a statement across fields take one model and one system of choices per isomorphism class, or keep the embeddings marked. A marked generated order determines its fraction field. Even in a cyclic cubic a nonidentity rotation cannot carry the fixed mixed signs to themselves up to simultaneous negation. D1 gives |pₖ|=s|γᵢ−γⱼ|/√D for complementary indices by cancelling the two differences in f′. Thus count only lines meeting the diameter bound √D/s with the square criterion.

**D4.** Set m=D|Np|=s³I, t=D e₂(p), η=3γ−Tr γ and f=s³|Nη|. Then
    t=εs²(3e₂(γ)−Tr(γ)²),   I(η)=27I,   ε f²+4t³+27Dm²=0.
Here I(g) is the index of Z[g] for nonscalar g. Indeed Tr(f′γ(γ))=−3e₂(γ₀) and the reciprocal second sum is this trace divided by −ΔI². Apply D1. The power basis scales by 3 and 9. For η use e₂(η)=3εt/s² in −4e₂(η)³−27N(η)²=Δ(27I)², multiply by εs⁶/27 and move terms. Also Dp is integral since D∈𝔡. Its polynomial has linear and constant coefficients Dt and −D³Np, discriminant εD³f² and index Df. Writing X=27Dm², Y=4|t|³, W=f², the triples (27b²,4|a|³,D·index²) for x³−ax−b at Dp and η are D³(X,Y,W) and (27/s⁶)(W,Y,X).

In integral coordinates write G=A u³+B u²v+C uv²+D₀ v³. Use H=(B²−3AC)u²+(BC−9AD₀)uv+(C²−3BD₀)v² and Q=G_u H_v−G_v H_u. Direct expansion gives Q²=4H³−27ΔG². In embedding coordinates p₁,p₂ the norm is −p₁p₂(p₁+p₂), with Hessian −e₂(p). The coordinate determinant squared is ε/D by cubic discriminant scaling and complex conjugation. Hessian scaling gives H(p)=−εt, hence Q(p)²=f².

**D5.** For a square-ideal point let Λ=J⁻¹, σ=sgn(ΔNp), A(ξ)=Tr(pξ²), B_g(ξ)=Tr(gpξ²) with g∈O. Their symmetric pairings are integral since pΛ²=𝔡⁻¹. The trace determinant gives det(xA−B_g)=Δ N((x−g)p)/n²=σ f_g(x). Hence det A=σ and A(1)=0. This indefinite unimodular ternary form is odd by reduction mod 2. The indefinite unimodular classification gives ±diag(1,1,−1), with conic parametrization ξ=(u²−v²,2uv,u²+v²) of absolute coefficient determinant 4. For any such integral quadratic parametrization the quartic q=B_g(ξ) has
    I(q)=−48 e₂(g₀),    J(q)=1728σ N(g₀).
For coefficients a,b,c,d,e in descending order use I=12ae−3bd+c² and J=72ace+9bcd−27ad²−27b²e−2c³. Substitute the displayed parametrization. For a symmetric matrix with diagonal l,m,n₀ and off-diagonals r,s,t in order 12,13,23 the coefficients are l+n₀+2s,4(r+t),−2l+4m+2n₀,4(t−r),l+n₀−2s. Expanding and centering det(xA−B)/det A gives the stated invariants. Changing parametrization over Q multiplies by a scalar c₀ on ξ and a binary substitution h with |c₀ det h|=1 by the determinant condition, so the invariants are unchanged.

For g outside Z and z²=q≠0 set X′=Tr g−B_{g²}(ξ)/z², Y′=n I(g)Nξ/z³. Interpolation against 1,g,g² gives pξ²=z²(g−X′)/f′g(g), whence f_g(X′)=σY′². Geometrically the three coordinates rᵢ=ξᵢ/z satisfy rᵢ²=(gᵢ−X′)/(pᵢ f′g(gᵢ)). Conversely these formulas give A(r)=0, B_g(r)=1 and recover the weighted conic parameter with its scale. The three independent linear factors give a degree-eight cover of the line branched at the three roots and infinity, inertia two at each. The product subcover is the displayed elliptic curve. Inertia flips one or three signs, so the four even sign changes act freely. Riemann–Hurwitz gives genus one. After choosing origins the degree-four isogeny has kernel the full two-torsion, giving a 2-covering.

At ξ=1 put d=Tr(gp), e=Tr(g²p), X₁=d Tr g−e. Interpolation without division gives ζ=−pf′g(g)=X₁−dg, (ζ)=𝔠_g J² and Nζ=σ(n I(g))². For d≠0 this gives the rational point (X₁/d,nI(g)/d²) on σd y²=f_g(x). For d=0 use the scaled identity only. This last case is precisely g∈Z+Zγ for the primitive γ of p.

## O. Two frames and a parametrization

**O1.** For real cubic conjugates ordered positive, positive, negative, write
    p=((a²−b²)²,(2ab)²,−(a²+b²)²).
Use the half-angle formulas on their absolute square roots, unique up to sign changes of a,b and interchange. Put P=ab(a⁴−b⁴), K=a⁸+14a⁴b⁴+b⁸, V=a¹²−33a⁸b⁴−33a⁴b⁸+b¹². Expansion gives (Np,e₂,∏_{i<j}(pᵢ−pⱼ))=(−4P²,−K,2V), so V²=K³−108P⁴ by the discriminant formula.

With one real place, order the positive real entry first, then −a²b²+i(b⁴−a⁴)/2 and its conjugate, with first entry 2a²b². The product and difference determine a⁴,b⁴ uniquely, giving a,b up to signs. Put P′=ab(a⁴+b⁴), K′=a⁸−14a⁴b⁴+b⁸, V′=a¹²+33a⁸b⁴−33a⁴b⁸−b¹². The same expansion gives (P′²/2,K′/4,−iV′/4) and V′²=K′³+108P′⁴. Reverse the sign of p first when needed. For square-ideal points n²=D|Np|, t=D e₂ and f=D^(3/2)|∏(pᵢ−pⱼ)| with product over i<j.

**O2.** Start with a supplied square-ideal point and a D5 parametrization. For integral parameters with ξ≠0 the point pξ² has trace zero, the original squareclass and root ideal Jξ. The forms S=nNξ, T=−εH(pξ²), F₀=Q(pξ²) have integral coefficients and degrees 6,8,12 with
    ε F₀²+4T³+27D S⁴=0.
Indeed Jξ is integral coefficientwise. Locally Λ has a generator over each semilocal integer ring with norm valuation −v(n), giving integral coefficients for S. The trace coordinates are integral quartics by the pairing. The projective squaring map in embeddings has finite fibres, so the conic cannot map into finitely many t=0 directions. Norm and discriminant do not vanish at a nonzero rational parameter. Apply D4 and polynomial identity on rational parameters. This does not assert existence of a starting point in every twist.

## L. Small terms

**L2.** For R≥1 count primitive pairs ±p in the box. Put b=R^(1/3)/√D, l=log₂D. For X≤R, W≤R and Y≤R respectively the following are upper bounds.
* X gives (160/3)b+l+3.
* W gives 54b+3l/2+6.
* Y gives 2.29b+1 in a real cubic, and (2.92b+1)(2l/3+6) with one real place.

They also bound selected characters. Passing to p₀ divides every term by s⁶ and distinct characters give distinct lines. In particular n≤Y₀ costs at most 160Y₀^(4/3)D^(−1/6)+l+3 by R=27D Y₀⁴ for Y₀≥1. Smaller positive cutoffs count nothing.

In (p₁,p₂) for real cubics or (x,y) with p₁=x and p₂=−x/2+iy otherwise, covolume is D^(−1/2). Indeed the trace dual has embedding covolume D^(−1/2) or half this in real and imaginary coordinates. Splitting off primitive trace multiplies the latter determinant by 2. Every nonzero dual vector has |N|≥1/D. For a bounded symmetric convex region of area A and covolume v, the bound A/v+1 for primitive pairs follows from Pick's formula on the hull of all lattice points. A collinear hull has at most one primitive pair.

For X take ν=√(R/(27D³)). In real signature sort absolute values. The middle is at least half the largest. With largest in (2^(−j−1),2^(−j)] the smallest is ≤min(8ν4ʲ,2^(−j)). Use it and another fixed coordinate for a rectangle of area ≤4 min(8ν2ʲ,4^(−j)). There are three choices of smallest and at most l+3 rectangles overall by the lower norm bound. For x>0, Σ_{j≥0}min(x2ʲ,4^(−j))≤(10/3)x^(2/3), splitting at 8ʲ=1/x. Thus area ≤160ν^(2/3). In complex signature the product is |x|(x²/4+y²). If |y|≤|x| use a square of area 4(4ν)^(2/3). Else dyadically divide |y|≤1, with |x|≤ν/y² and |y|³≥4/(5D). The same sum gives total area ≤(4+40/3)(4ν)^(2/3)<44ν^(2/3), with ≤l/3+3 regions.

For W use the three cyclic differences divided by 2 in the real case, or the two coordinates (2y,3x/2)/2 in the other case. The absolute determinant is 3/4. Both are unit bounded and the corresponding absolute product is at most √R/(8D^(3/2)). In the real case the largest scaled difference is ≥1/(2√D) since W≥1. This gives ≤3(l/2+2) rectangles and coefficient 160·(1/8)^(2/3)·4/3=160/3. In the other case the unscaled product is 2|y|(y²+9x²/4). In the outer strips the larger scaled coordinate has cube ≥1/(10D^(3/2)). The square and at most l/2+1+(log₂10)/3 strips suffice and the coefficient is at most 44/3.

For Y put τ=(R/4)^(1/3)/D. In real signature the ellipse p₁²+p₁p₂+p₂²≤τ has area 2πτ/√3. Otherwise take u=y−√3x/2, v=y+√3x/2, so |uv|≤τ and the absolute determinant is √3. The larger modulus lies between (√3/2)D^(−1/3) and 2 by the norm bound and the box. In each orientation and strip (2^(−j),2^(1−j)] for that modulus bound the other by τ2ʲ. Area per rectangle in original coordinates is ≤8τ/√3 with ≤l/3+3 strips per orientation. This includes t=0.

**L3.** At R=D^(9/4), except for at most 108D^(1/4)+(5/2)l+9 characters, both n>D^(5/16)/27^(1/4) and f>D^(9/8) by the union bound. In real signature remove ≤2.29D^(1/4)+1 more to have |t|>D^(3/4)/4^(1/3) as well. A uniform 110D^(1/4) covers the combined real exceptions. Indeed sharpen 10/3 to 7/3 above. For x≤1, put k=floor(log₈(1/x)), u=2ᵏx^(1/3) in (1/2,1]. Summation gives coefficient ≤2u+1/(3u²)≤7/3 by convexity. For x≥1 use 4/3. Thus each of the first two real coefficients drops to ≤112/3. Absorb l/D^(1/4)≤4/(e ln 2) and D≥23. In complex signature the small Y estimate still costs a logarithm.

## S. Separation and occupancy

For t≠0 let z=X/Y for a real cubic, Y/X for complex signature with t<0, X/W for complex signature with t>0. Set ℓ=ln(z/(1−z)). These are invariant under scaling. Exclude null lines. For t≠0 no endpoint occurs since norm and discriminant are nonzero.

**S.** In the real case put pₖ=c cos(φ+2π(k−1)/3), c>0. Angles are modulo π on lines. The six arcs are the intervals between multiples of π/6. Then t=−3Dc²/4 and Np=c³cos(3φ)/4, so z=cos²(3φ). In the complex case let a=√3x/2, r²=|t|/D=|y²−a²|. Normalize sign to write (a,y)=r(cosh η,sinh η) for negative t or r(sinh η,cosh η) for positive t. The two signs of η in each case give four arcs. Expanding X and W as 4D³ times the squares of a(a²+3y²) and y(y²+3a²) respectively gives z=sech²(3η) or tanh²(3η). On each arc ℓ is monotone with absolute derivative 12/|sin 6φ| or 6 coth(3|η|).

For independent p,q on the same arc put θ=√(3D)/(2√|t_p t_q|). The absolute sine of their angular gap, respectively absolute hyperbolic sine, equals θ times the absolute integer determinant in L. Divide the lattice parallelogram area by 3c_p c_q/2 or r_p r_q, using Euclidean covolumes √3/√D in the real plane and √3/(2√D) in (a,y). The real gap is <π/6, so |t_p t_q|>3D. Therefore the logit gap is ≥12 arcsin θ or ≥6 asinh θ respectively. In the box |t|≤D by the displayed coordinates and trace zero. Using asinh w≥w−w³/6 at w=√3/(2√D) gives strict gaps >10/√D and >5/√D respectively.

**S1.** A finite bin in (0,1) at K≥1 with extremes x≤y has y−x≤x(1−y)/K. The odds ratio is 1+(y−x)/(x(1−y)), so its logit length is <1/K. Hence at most 6(1+√D/(10K)) or 4(1+√D/(5K)) lines occur, with one per arc once K≥√D/10 or √D/5 respectively. For fixed mixed real signs only the two arcs in the sign sector occur. By D3 the supremum e₁ of distinct selected z in one field and one bin of fineness D^(3/4), over fields and admissible choices, satisfies e₁≤4.

For the lower bound take y³−y²−10y−62=0, basis 1,y,w=(y²−3y−7)/3. The cubic has no rational root. The power discriminant is −9·12344. The displayed basis is integral by multiplication, maximal at 2 by the repeated factor y modulo 2 and constant −62 not divisible by 4, and at odd primes by squarefreeness of 1543. Use dual coordinates (Tr(p y),Tr(p w))=(6,−2) and (−2,6) on L, denoting the points p,q. Direct trace calculation gives
    p=(253y²+117y−1810)/9258,   q=(−167y²+801y+902)/9258.
The triples (n,t,f) are (36,−2492,705616) and (12,2404,249968), with real conjugates in (.611,.612) and (.058,.059) by substitution in 12344x³+tx−n². The other moduli are n/√(12344x), giving sum of moduli <2 in both cases.

For the ideal test remove content 2. The primitive ideals (p/2)𝔡 and (q/2)𝔡 have norms 162,18. At each prime the trace matrix Tr((p/2)uv), or its counterpart for q, has a unit 2 by 2 minor from the first row since its first entry is zero and the vector is primitive. The cokernel is the trace dual modulo the vector times O, locally isomorphic to O modulo that ideal. It is cyclic additively. Thus only one degree-one prime occurs over each divisor of the norm, since the identity generates a finite additively cyclic ring. Above 3 the exponents are even. Modulo 2 the kernel in the power basis is spanned by y², vanishing at y=0 and nonzero at y=1, hence the prime in the primitive ideal is the simple one at 1. Multiplication by (2) now makes both ideals square.

Take δ=p. The positive ratio q/p=(4y²−8y−59)/81 is nonsquare at y=2 mod 13, with numerator 6 there. Its ideal has even valuations and the ratio is 1 mod 4 at dyadic places, giving an unramified quadratic extension by the polynomial of (1+√(q/p))/2 there. The real place splits. Thus the two points represent distinct ordinary characters. For any further characters use the simultaneous representative premise at this twist. The z values are 241804367/2186702568 and 26996328/244078129. Their maximal K is 52491327478024967/13782282780961 with K⁸>12344⁷ by integer comparison. They lie on different arcs and show e₁≥2.

## K′ and R. Code size and rank

Use the following partition estimates as inputs. All logs here are base two. Write U=log D, H=log h₂, T=2¹⁹, r=0.2902 and s₀=5/12+2^(−16). Assume h₂≤729D. The nonidentity representatives project to at most 2⁹D^(1/6) occupied nonzero projections β with curves y²=N(x+β) of cubic polynomial discriminant of modulus ≤2¹⁸D². For U≥2^650000 there are ≤U+4 shells indexed by l≤U/3+3≤0.335U, with w≤7l/T. Within a projection and shell the log number of parts is ≤(9+28)l/T+2+floor(l/12)+71+log(l+1). A part embeds as unit vectors in dimension ρ+1 with pairwise inner products ≤s₀, where ρ is the curve rank, ρ≤H+3+3w. The finite code estimate is log size ≤2⁴⁶+r(ρ+1). These are assumptions for this implication, including the added coordinate.

**K′.** Set c₄₃=7/36+43·0.335/T, c*=7/36+50·0.335/T. At this cutoff if h₂=D^κ with κ>c*, some part gives ≥2^((κ−c*)U) unit vectors in dimension ≤κU+4+21·0.335U/T. Indeed double the nonidentity count to include the identity. The 1/6 projection cost and 1/36 congruence cost give 7/36. The remaining constants, shell logarithms and even the code intercept 2⁴⁶ fit in 2U/T≤6·0.335U/T by substitution at the cutoff and monotonicity of logarithm divided by U. The non-code costs are therefore ≤c₄₃U. Pigeonhole and use the rank input. Log size per dimension is at least (κ−c*)/(κ+0.0000135+4/U). At κ=1/4 use the stronger numerator κ−c₄₃ to exceed 0.22210.

**R.** Put ρ* equal to the maximum occupied rank, zero on an empty family. With the finite code estimate the same sum gives H≤c₄₃U+r(ρ*+1) in the large range. For all fields H≤c*U+rρ*+2^650001 by the elementary initial estimate. Hence H≥κU with κ>c* forces some occupied curve of rank ≥((κ−c*)U−2^650001)/r. A uniform cap ρ*≤0.19U would suffice for h₂≤2^(2^700000)D^(1/4) since c*+0.19r<0.249615. No rank cap is assumed available for the general count.

## A fibre count that fails on square ideals

Take y³=5003, Δ=−3·5003²=−75090027, θ=y, ω=(y²−y+1)/3. This integral basis has discriminant Δ. Indeed (y+1)ω=1668 and ω²=556y−1112+ω. Maximality at 3 follows from its discriminant valuation one, and at 5003 from Eisenstein. For dual coordinates u,v, p=((3v+u)y+uy²)/(3·5003). Each coordinate is a trace, so the box and |yᵢ|<18 imply |u|≤54, |v|≤342. Put a=3v+u. The polynomial is D x³+t x−m with signed m=(a³+5003u³)/9 and t=−5003au. A unit-modulus root is impossible since the real root would be ±1 or the conjugate pair would make the real root rational. The Schur reduction tests |Dt|<D²−m² and |mt|<D²−m²+Dt. Indeed removing the reciprocal constant leaves the quadratic with coefficients D²−m², mt, Dt.

The [integer check](check_cubic_examples.py) gives 16,581 nonzero pairs and 21 square absolute norms after multiplication by D. For content s strip it off. As in the arc example the primitive ideal has cyclic additive quotient and can involve only one degree-one prime above each rational prime. For square s and square |m| this suffices. For nonsquare s the check exhibits either an odd exponent at 2 or 5, both unramified, or s three times a square. In the former case a primitive ideal cannot correct the parity on every prime above that prime. In the latter case the simple component at 3 has idempotent ω²=ω+(y+1) modulo 3. Indeed (y+1)ω=0 and ω²−ω=y+1 there, yielding ω³=ω² and the factor at ω=1 is simple. The primitive functional evaluates to (u+v)/s modulo 3 on that idempotent, nonzero in the remaining cases. Hence the primitive ideal has no simple prime factor there. The content leaves odd valuation.

The surviving pairs are (4,−9), (5,−33), (16,−36), (20,−132) and (36,−81). At g=−9θ+ω the absolute fibre labels |v−9u| are 45,78,180,312,405. Even all ten signed labels are fewer than D^(1/6)/2, since 20⁶<D. The transfer of a full-lattice floor to square ideals fails. The example imposes no asymptotic conclusion on fields with large class groups.

## Restrictions on interpretations

* A square conductor allows nonsquare index. For y³−y−1=0 take p=1/(3y²−1), then I(3y)=27. Multiplying a primitive point by 4 preserves its primitive index.
* In a cyclic cubic with nontrivial character orbit, a mixed sign pattern prevents equivariance of the chosen generators. For instance y³−11y²−14y−1 has discriminant 163² and class group of type (2,2). The cyclic norm annihilates classes so the three nontrivial characters form one orbit. The class group here is a separate finite input.
* At scalar g=1 the restricted quartic vanishes and the target is singular. In the field of discriminant −23 above, Tr(p·) extracts the y² coefficient. The isotropic vector 1 gives a zero for g=y. Also ξ=y²+y−1 has ξ²=3+y and gives a zero for g=3y−y² despite Tr(pg)=−1. The marked vector alone cannot test all rational factors. At g=y+2y² the divided coordinates are (3/2,11/4).
* Definite twists do not admit trace-zero representatives. For example the trivial squareclass in a totally real field has no such nonzero vector. In the real cyclotomic cubic of conductor 7 the different is the square of the prime above 7. This also precludes an unrestricted indefinite plane model for every class.
* Rank estimates with a large cutoff cannot be evaluated at U=1000. No cubic field has D=2^1000, since the different exponent contribution at 2 is at most three.
* For the smooth cubic G=±n²w³ the covariant degree-three map targets y²=x³−432Δn⁴. The Jacobian is its 3-isogenous partner y²=x³+16Δn⁴. The kernel on the source comprises differences of the three flexes at infinity, with sign character Δ. The dual kernel on the target has character −3Δ and is the subgroup x=0. Quotienting y²=x³+B by it sends (x,y) to ((x³+4B)/x²,y(x³−8B)/x³), with new constant −27B. Divide by 3⁶. The two constants differ by a factor −27, which is not a rational sixth power.

See [the character construction](cubic_characters.md) for the selection hypothesis and [the cubic pointwise estimate](../cubic_two/manuscript.md) for the partition inequalities. The example check verifies the exact counts and arc arithmetic. The class group illustration and the general proofs are outside that computation.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The dictionary, parametrization, small-term bounds and separation on one arc hold with the displayed restrictions. The simultaneous choices yield 2≤e₁≤4.

### CONDITIONAL inputs

The code and paid-rank deductions use the partition estimates. The proposed rank cap is open.

### UNEXPLORED BRIDGE

Bound the occupied levels after isolating small terms, with one common twist throughout.

### NEGATIVE REGISTER

The full-lattice fibre floor fails on square ideals.

### DO-NOT-REDO

Avoid extrapolating single-arc separation across different arcs.

```yaml
completion_record:
  version: 2
  proved: "The dictionary, parametrization, small-term bounds and separation on one arc hold with the displayed restrictions. The simultaneous choices yield 2≤e₁≤4."
  open_assumptions: "The code and paid-rank deductions use the partition estimates. The proposed rank cap is open."
  hunches: "Bound the occupied levels after isolating small terms, with one common twist throughout."
  refuted: "The full-lattice fibre floor fails on square ideals."
  do_not_redo: "Avoid extrapolating single-arc separation across different arcs."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the occupied levels after isolating small terms, with one common twist throughout."
  audit_needed: "The independent readings cover the specified statements. Check further conclusions separately."
  next_attack: "Bound the occupied levels after isolating small terms, with one common twist throughout."
  deliverables_sha256: {"check_cubic_examples.py": "14a95de4f5a7e8d81bf5aca9f2990de4f445b57bf752b212973e9aa53158d696", "check_cubic_examples.expected.txt": "c36d2f710ad75834b31af0c4d6df8c695bd705e609dd654f82ebccbdd6a99809"}
```

</details>
