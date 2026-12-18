# From a sector pencil to a last shear

## Setting and grants

Let l be an algebraic closure of ℚ inside ℂ. Let f∈ℚ[x,y] have total degree d>2. For real s<t, use the closed sector of all (a cos θ,a sin θ), a≥0, s≤θ≤t. Write Ω for its integer points. Assume f takes these points bijectively onto the nonnegative integers. No restriction on signs of the rays or on t−s. A sector of width at most π is the intersection of the two closed left and right half-planes of its oriented boundary rays. Wider sectors can be covered by finitely many such subsectors.

Grant that every f−c with c∈ℚ is prime in ℚ[x,y] and that there is no progression section. The latter means there are no nonnegative integers m,r₀ with m>0 and polynomials P,Q∈ℝ[T] such that for every sufficiently large integer n≥0 there is z∈Ω with f(z)=r₀+mn and (P(f(z)),Q(f(z)))=z. These two grants are only needed where used. The prohibition concerns one fixed progression and fixed polynomials.

Assume the following geometric input for a single chosen r∈ℕ. Let g=f−r. A smooth geometrically integral projective surface X over ℚ contains the original affine plane as a dense open, with reduced boundary D. A morphism π:X→ℙ¹ restricts to f on that plane. The generic affine curve has coordinate ring ℚ[x,y] localized at all nonzero polynomials in f, over ℚ(f). It is geometrically integral. Denote by F the closure of g=0 from the plane. The reduced divisor Δ=D+F has simple normal crossings, with the local equation given by a product of distinct regular parameters. U=X∖Δ is the affine plane minus g=0. Scheme multiplicities of the fibres are not specified. Write L=K_X+Δ. For some finite B and every positive integer m assume h⁰(X,mL)≤Bm+1. All section spaces mean complete spaces of sections over the stated ground field. In one common rational trivialization of each power their ratios are the rational functions obtained by division on the plane.

Call the system Composed if in each positive power every quotient of two nonzero rational sections belongs to ℚ(f). In the complementary case there exist sections in one common positive power whose quotient does not belong to ℚ(f). These are properties of the same X,L,f. Assume that the generic affine ring over l(f), namely l[x,y] localized at the nonzero elements of l[f], is not isomorphic over l(f) to l(f)[T,T⁻¹]. Call such an isomorphism, with base parameter fixed, Multiplicative.

Write Ruled for the following disjunction.
(i) The generic affine ring over ℚ(f) is isomorphic as a ℚ(f)-algebra to ℚ(f)[T].
(ii) For some v∈ℚ[x,y] there is an injective homomorphism ℚ[x,y]→ℚ(V)[T] carrying every p(v), p∈ℚ[X], to the constant p(V), and carrying f to T. Here V,T are independent indeterminates. This is called Coordinate(v,f).

Write PlaneCoordinate if f is a member of a polynomial coordinate pair over ℚ, i.e. ℚ[x,y]=ℚ[f,w] for some polynomial w. The separate implication Ruled ⇒ PlaneCoordinate under the opening arithmetic hypotheses is granted if needed. The two geometric arguments establish Ruled before using that grant.

Define LastStep as follows. There exist nonconstant u,v∈ℚ[x,y], a polynomial P∈ℚ[T] of degree ≥2, and a real C>0 such that f=v+P(u) and either
  deg P≥3 and |v(z)|≤C(1+|u(z)|) for all z∈Ω,
or
  |v(z)|²≤C(1+|u(z)|) for all z∈Ω.

## Implications

A. A composed system implies Ruled.

B. A transverse pair implies Ruled.

C. PlaneCoordinate implies LastStep independently of A and B.

## A. Logarithmic degree and a moving ratio

The support of each entire fibre over r or infinity lies in Δ. F need not be the whole fibre. By primality F is integral over ℚ. Its local prime in the crossing divisor is a parameter prime, hence F is regular and smooth in characteristic zero. Surjectivity on Ω supplies a rational point of level r. It follows that F is geometrically integral, since the finite constant field of this smooth proper integral curve embeds in ℚ and its geometric components are disjoint. Scalar extension preserves the spaces of sections by flat base change on a finite affine cover. If Composed holds, divide a rational basis of each nonzero section space by one nonzero member. All the resulting functions lie in ℚ(f). Thus all same-power ratios after scalar extension lie in l(f) over l, and in ℂ(f) over ℂ. The crossing compactification computes the logarithmic Kodaira dimension of U.

Write C for the geometric general projective f-fibre, γ for its genus and s₀ for its number of punctures. The generic affine curve is geometrically integral and dense in the given compactification. A general C is smooth and connected and s₀≥1. The degree on C is L·C=2γ−2+s₀ by adjunction, since the normal line is trivial and the horizontal intersections are simple on the smooth open of the parameter. This calculation uses the generic fibre, with no identification of F with C.

Suppose this degree is positive. Over ℂ the morphism U → ℂ* given by g is surjective with connected general fibre. Surjectivity holds because each nonconstant polynomial translate has a zero over an algebraically closed field. The logarithmic addition theorem used here is the relative-dimension-one case of logarithmic subadditivity for smooth quasi-projective surfaces over curves, often called Kawamata's addition theorem. Its needed inequality is

log κ(U) ≥ log κ(ℂ*) + log κ(C minus the punctures) = 0 + 1.

Here log κ denotes logarithmic Kodaira dimension, with no logarithm of a number intended. In particular some positive power of the actual L has two independent sections over ℚ. This inequality for the specified morphism is a classical input.

Now assume Composed at the selected object. For independent sections A₀,A₁ in power m their ratio A₁/A₀=R(f) is nonconstant. Choose a pole a of R over the algebraic closure. The zero divisor of A₀ contains the entire scheme fibre above a with at least the scheme multiplicities, since A₁ is regular. Write H for the horizontal part of that divisor. Its degree on the generic fibre is m(L·C)>0. Curve Riemann–Roch on the generic curve over l(f) gives a nonconstant rational function u with poles bounded by bH there for some b. Viewed on X its remaining poles lie in finitely many vertical components. At each base value other than a choose the vanishing order of a base scalar high enough to clear all those poles, dividing by the component multiplicities and rounding up. On the projective line one rational function B has these zeros and poles only at a. The fibre at a is covered, with its multiplicities, by the zeros of A₀. Thus for one sufficiently large N≥b, both A₀^N and B(f)u A₀^N are global sections of L^(mN). Regularity at all divisors suffices on the smooth surface. Their ratio is nonconstant on the generic curve, contradicting Composed after scalar extension.

### Nonpositive generic degree

Genus zero and one puncture give a rational marked point over ℚ(f), hence a split projective line with that point removed. This supplies Ruled. With two geometric punctures pass to l(f). A smooth genus-zero curve splits over this field by Tsen's theorem, or by solving its conic equation in polynomial triples of sufficiently high degree. In the latter proof, after clearing coefficients of degree ≤e, at most 2h+e+1 homogeneous equations occur in 3h+3 coefficients. The dimension theorem gives a nonzero solution for h>e. The open affine ring is the localization of l[x,y] at the nonzero base polynomials, hence factorial. The degree map from divisors supported on the missing closed points to Pic of the projective line has kernel the degree-zero divisors on those points and cokernel Pic of the affine curve. This follows by closing divisors and using the same function field for rational equivalence. A single degree-two point would give cokernel ℤ/2. Consequently both points are rational and the actual affine algebra is Laurent over l(f), with its own parameter fixed. This is precisely Multiplicative.

## B. A transverse second pencil

For a pair witnessing failure of composition, the two sections have a quotient nonconstant on the general f-fibre. The linear section bound prevents bigness. Take the pair over ℚ. It can be taken in positive degree, as the global functions on the projective geometrically integral surface are constant. Remove the common fixed divisor Z of the pair by taking minimum orders, leaving the moving class M with two members having no common component. M is nonzero and nef. If M² or M·Z is positive, M+εZ has positive square for small rational ε>0. Clear denominators. Surface Riemann–Roch gives quadratic growth, using Serre duality and the negative ample intersection of the dual class for large powers. Multiplication by the effective remainder gives injections into powers of L, with cokernels the quotients by sections vanishing on the remainder. This contradicts the section bound. Hence both intersections vanish. The pencil has no base points, since intersection lengths at common points would contribute positively to M². On its general smooth connected Stein fibre E we have L·E=E²=0. The Stein base is rational, as seen by restricting the map to a rational line on which it varies. Its coordinate field is a subfield of a rational function field. The function g is nonconstant on E. Otherwise g and the ratio would be algebraically dependent, impossible since geometric integrality makes ℚ(f) relatively algebraically closed in the plane function field and the ratio is outside it. It has both zeros and poles on Δ, so adjunction forces genus zero and Δ·E=2.

If F meets E then it meets it once, and the boundary at infinity meets E once. The map g on E has just one simple zero and one simple pole, giving an affine line with coordinate f. Over the algebraic closure take the equation of an affine vertical component. Only a nonconstant rational function on the base is needed at this step. On the generic affine line it is a unit, hence a function of the base. Its pole is omitted by the plane. Two omissions would give a nonconstant unit on the plane. The unique omission descends and yields a rational polynomial base coordinate. This gives the other disjunct of Ruled.

### A second ruling when F misses E

Let p denote this Stein map to the projective line. Work first over l. The two points of E on the boundary D are distinct, since g has both zeros and poles. Each is rational over the base function field because the sign of its order distinguishes it. The generic plane leaf is therefore a split multiplicative curve with g a nonconstant unit. The zero curve of g in the plane is geometrically integral as above and vertical for p. Below we use only this second map for the unit calculation. There is no inference that f itself has multiplicative generic fibre.

Here are the maps for the calculation. Let V be the free group on irreducible affine curves vertical for p. Send a basis vector to its irreducible equation in the units of the generic plane leaf modulo l*. Kernel zero follows by unique factorization. The cokernel is zero because the order of a unit at every horizontal prime vanishes, and factoring its numerator and denominator in l[x,y] therefore leaves only vertical factors. These statements use integral orders. The free group of degree-zero divisors on the base maps to V by multiplicity columns. Its image is the base units modulo l*, by taking rational functions with prescribed divisors on the projective line. Its kernel is zero by dominance and the absence of nonconstant invertible polynomials on the plane. Its cokernel is ℤ by Laurent exponent. In particular p omits at most one point of the base on the plane. Two omissions would give a unit by pulling back a rational function with divisor their difference.

If no point is omitted, every affine fibre has one irreducible component. Indeed, choose one reduced irreducible general fibre as reference. In the quotient of V, each other column equals this reference. Over ℚ, in any finite set containing the reference, these relations are independent and the quotient has dimension one plus the sum of the excess component counts. Adding a column gives an injective map of these finite quotients because the new column has its own nonzero support. The final rank is one. If p omits a point, that point is rational over ℚ by uniqueness. Use it as infinity and take an affine base coordinate v over ℚ. Its restriction to the plane is a polynomial. Now each nonempty column is zero in the quotient, and the summands for different fibres are independent. Thus exactly one column has two components, with coprime multiplicities, and the others have one component of multiplicity one. Torsion freeness over ℤ gives the multiplicity statements. In this case the two components have equations g and h, since the Laurent exponent of g is nonzero. The value, the second component and a representative h normalized by one coefficient all descend to ℚ. Thus

v − v₀ = c gᵃ hᵇ,      c ∈ ℚ*,     a,b > 0,     gcd(a,b) = 1.

Moreover l(g,h) is the whole plane function field. The classes of g,h in the exponent quotient generate ℤ, so a monomial of signed integer powers has exponent one. Its base factor lies in l(v)*, already in l(g,h), and this recovers the Laurent parameter itself.

### Finding an affine line by Euler characteristic

For precision, geometric projective fibres of p have reduced support a tree of smooth rational curves. To see this, a section exists by extension of a marked rational point of the generic leaf using properness. For a reducible fibre, each component has negative self-intersection by connectedness, positivity of local intersection and intersection zero with the entire fibre. The canonical degree of the fibre is −2, since all fibres are linearly equivalent. Some component has negative canonical degree. Adjunction and nonnegativity of arithmetic genus then give self-intersection −1 and arithmetic genus zero, hence a smooth rational curve. Contract this curve on the smooth surface by Castelnuovo, factoring p through the contraction since it is constant there. A section persists. Repeat, decreasing the geometric Picard rank. An irreducible fibre is reduced by the section and has arithmetic genus zero. Reverse the point blowups. Each one adds a leaf or subdivides an edge, and this proves the assertion including simple crossings of the reduced fibres.

The boundary D is connected. For instance, resolve the birational map from the standard projective plane to X by point blowups over the complement of the common affine plane. The inverse image of the line at infinity is connected, and its image is exactly D. For the last assertion, the map is proper and birational with connected fibres onto the normal surface. Over a plane point its preimage already has an isolated point in the isomorphic open, so the fibre has no other points. This argument uses no description of the history or of the selected bad sets.

In the surjective case let A be the unique projective component in a fibre meeting the plane. Remove A from the tree of that fibre. Each remaining connected group consists of boundary curves, and it meets one of the two horizontal sections by connectedness of D. Indeed different fibres have disjoint vertical components and there are only these two horizontal components. A section meets the scheme fibre with total intersection one, so meets it in one smooth point of a multiplicity-one component. Thus the branches removed from A and the direct intersections of A with horizontal sections account for at most two missing points on A. At least one point is missing because no complete curve lies in the plane. The reduced affine fibre is therefore an affine line or a punctured affine line.

Use compactly supported topological Euler characteristic after embedding the constants into ℂ. It is additive on constructible sets, and its pushforward integrates the Euler characteristics of fibres. Equivalently remove finitely many values so that the smooth projective family with its two disjoint marked sections is topologically locally trivial as a pair. The generic open fibre has Euler characteristic zero. The finite exceptional set can be chosen over l by smoothness, properness and removing the images of vertical boundary components and section intersections. The plane has Euler characteristic one. Hence in the surjective case exactly one reduced affine fibre is an affine line. The description as a projective line with just one missing point is algebraic, so the affine line is Galois invariant. If it is the zero curve of g it already gives an entire fibre of f. Otherwise g is a unit on it, hence a constant, rational by invariance. Normalize one coefficient of its irreducible equation to descend to ℚ. That equation divides the corresponding translate of f over ℚ by faithful scalar extension. The translate is prime by rational primality, so it is a scalar multiple of the line equation.

In the omitted case, the same Euler calculation forces at least one affine line among the components. Every component is a projective line minus at least one point. Without an affine line all their Euler characteristics are nonpositive, and subtracting intersections in the exceptional fibre can only decrease the sum. At a nonexceptional value λ the reduced affine equation v−λ is prime over l. Were its curve an affine line, g would be constant on it, since g has no zero there. But v−λ cannot divide g minus a scalar by strict degree inequality. Thus g or h cuts out an affine line.

In all cases use the characteristic-zero affine-line embedding theorem of Abhyankar–Moh–Suzuki over l. An irreducible equation of a closed embedded affine line in the plane is a coordinate up to a scalar. When the equation is a translate of f, the geometric generic affine fibre of f is an affine line. Its smooth projective completion over ℚ(f) has genus zero and exactly one geometric missing point. The rationality of that point gives the first alternative of Ruled over ℚ(f) by the one-puncture argument above. This requires no descent of a companion automorphism.

In the remaining case h cuts out the line. Choose a geometric companion w with l[x,y]=l[h,w]. Because l(h,g)=l(h,w), the polynomial g in w over l(h) has degree one. Indeed the degree of the rational function field extension obtained by adjoining a root of g(W)−T is its degree in W, by irreducibility over l(h)(T) using linearity in T and primitivity. Hence l(h)[f]=l(h)[w]. In particular x,y have unique polynomial expressions in f with coefficients in l(h), and uniqueness makes the coefficients invariant, thus in ℚ(h). Replacing h by an indeterminate defines the injection of Coordinate(h,f), sending f to T. Its extension after inverting all nonzero polynomials in h is onto by these expressions, with zero kernel by algebraic independence. Only finitely many base denominators occur for x and y. Their product clears both simultaneously.

## C. Last shear on a closed sector

Assume PlaneCoordinate and choose the given coordinate pair over ℚ. The degree-reduction theorem for polynomial automorphisms of the plane in characteristic zero, in the Jung–van der Kulk form, permits subtracting a scalar multiple of a power of the smaller coordinate from the larger to reduce degree. When degrees tie the subtraction can be linear. Reduce the companion while its degree is ≥deg f. Then reduce the larger coordinate until degrees strictly reverse, combining consecutive subtractions in that coordinate, including a final linear subtraction if needed. Each new block starts with a strict larger degree and its first subtraction has degree at least two. Its subsequent exponents are smaller. Stop with an invertible affine pair. Reversing gives U₀,U₁ affine independent and Uᵢ₊₁=Uᵢ₋₁+Pᵢ(Uᵢ), with every Pᵢ of degree at least two. The last member is f. This argument uses the degree-reduction form of the classical theorem as an input.

Write f=v+P(u), u=Uⱼ, v=Uⱼ₋₁. For j=1 the degree of P is d>2. We need |v|≤C(1+|u|). For j>1 we prove |v|²≤C(1+|u|). In either case failure gives a sequence with the corresponding quotient tending to infinity. Use a finite subdivision of [s,t] into closed intervals of lengths at most π and pass to a single wedge and one sign of v. Then |v| tends to infinity. When j>1, u=o(v²), so Uⱼ₋₂ is asymptotic to −Pⱼ₋₁(v). Inverting successively gives the same dominant term with its sign for U₀ and U₁ as when u is fixed and v tends to the same signed infinity. At each step the prior dominant term grows to at least its square in order, and |U₀|/|U₁| tends to infinity. The two half-plane tests on this closed wedge are nonconstant affine expressions in U₀,U₁. Their signs eventually agree with those on the fixed-u tail. For j=1, u=o(|v|), so any test involving v is dominated by it. A test independent of v retains its exact value, including zero, when u is frozen at a sequence value. This keeps both closed boundary rays.

Take one lattice anchor with coordinates u₀,v₀ from this sequence. Both inverse plane coordinates are rational polynomials in v at u₀. Expand at v₀. A positive integer M divisible by the denominators of every nonconstant coefficient in both expansions gives lattice points for v=v₀±Mn for all integers n. The constant terms are integral by the anchor. No primes are discarded and the sign is fixed by the chosen tail. A negative tail violates nonnegativity. A positive tail gives levels r₀+Mn, with r₀=f at the anchor a natural number. The two inverse coordinates are polynomials in the level after substituting v=level−P(u₀). This gives the forbidden progression section. Thus the required uniform bound follows on the original sector.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

With the stated grants both ratio cases imply Ruled. The independent last-shear argument uses a plane coordinate.

### CONDITIONAL inputs

The geometric model, linear growth, arithmetic exclusions, logarithmic addition and cited curve, surface and embedding theorems retain their displayed scopes.

### UNEXPLORED BRIDGE

Construct the two pencil comparisons on a single selected surface and supply the arithmetic inputs.

### NEGATIVE REGISTER

A second omitted point would give a forbidden nonconstant unit on the affine plane.

### DO-NOT-REDO

Keep the actual sector, multiplicities and base parameter in all three arguments.

```yaml
completion_record:
  version: 2
  proved: "With the stated grants both ratio cases imply Ruled. The independent last-shear argument uses a plane coordinate."
  open_assumptions: "The geometric model, linear growth, arithmetic exclusions, logarithmic addition and cited curve, surface and embedding theorems retain their displayed scopes."
  hunches: "Construct the two pencil comparisons on a single selected surface and supply the arithmetic inputs."
  refuted: "A second omitted point would give a forbidden nonconstant unit on the affine plane."
  do_not_redo: "Keep the actual sector, multiplicities and base parameter in all three arguments."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Construct the two pencil comparisons on a single selected surface and supply the arithmetic inputs."
  audit_needed: "Check any extension separately against its stated hypotheses."
  next_attack: "Construct the two pencil comparisons on a single selected surface and supply the arithmetic inputs."
  deliverables_sha256: {}
```

</details>
