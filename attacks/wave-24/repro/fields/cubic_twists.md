# Twisted cubic models and the two-torsion window

Let $E$ be a cubic field, $D=|\operatorname{disc} E|$ and $h=|\mathrm{Cl}(E)[2]|$ for the ordinary ideal class group. For both signatures $(3,0)$ and $(1,1)$ the inputs G1–G5 below imply

$$ h \le D^{0.26015+o(1)} \qquad (D\longrightarrow\infty). $$

The twist saves a factor in the denominator of a *pair* of rational abscissae. Keeping their sum fixed lets us use the saving in a packing argument. The shortest trace-zero direction benefits from this refinement. The remaining directions and the rank-three boxes still limit the uniform estimate.

| Result | Scope |
|---|---|
| I, Proposition 2.3 | Algebraic divisibility over a maximal order, with the index retained. |
| II–V, Statement 3.3 | Conditional asymptotic upper bound. G1–G5 are explicit below. No effective cutoff is asserted. |
| VI, Proposition 3.4 | Unconditional optimization of the stated functional. Its obstruction concerns the method. Realization by fields is a separate question. |
| VII, further divisibility | An independent argument eliminates G5 if one uses the same marked sum throughout. The remaining counting assumptions are G1–G4. |

For reproducibility the numerical certificate is separated from the continuous argument. At $\mu=0.27029$ the full-class threshold is exactly $0.260145$, with positive slack in the planar comparison. The more precise crossing and the argument with fewer inputs are recorded separately so the displayed bound can be used without either refinement.

Run [the arithmetic check](check_cubic_twists.py) with `python3 -B fields/check_cubic_twists.py` from the reproduction directory. It uses rational intervals, checks both signs at the crossing, bounds the line regions, verifies selected height constants and computes the three chord pairs in VII.4. The statements quantified over fields and the continuous comparisons require the proofs below.

## I. Trace coordinates and denominators

Let E be a cubic number field with maximal order O, d=disc(E)=εD, D>0, ε=±1. Write Tr,N for trace and norm. Let L={z in the trace dual of O with Tr z=0}, [p,q] the determinant in an oriented integral basis of L. Put G(z)=D N(z). A square point satisfies G(z)=σ\_z n\_z², with σ\_z=±1, n\_z a positive integer. Throughout, Z(P) is the positive reduced denominator of the abscissa of a finite rational point. Use either signature.

### I.1. Integral forms

L is the integral dual of O modulo Z, by completing 1 to an integral basis. Thus l\_α(z)=Tr(αz), h\_α(z)=Tr(α²z) are integral for integral α, and their joint determinant is ±i\_α with i\_α=[O:Z[α]] for α nonrational. The matrix for multiplication by the universal z in L, from O to its dual, has integral linear entries. Its determinant is d N(z), so G has integral coefficients. Factor G over the closure. The three conjugate linear forms sum to zero. Their pair minors agree up to sign, of square 1/d by adjoining a trace-one dual element. The binary discriminant is D⁴/d³=d.

For f the monic minimum polynomial of α, T=Tr α, interpolation gives Tr(α^j/f'(α))=0,0,1,T for j=0,1,2,3. Comparison of three pairings gives

~~~text
f'(α)z=h_α(z)−T l_α(z)+l_α(z)α,
N(f'(α))=−i_α² d
~~~

(the three unordered root pairs give the minus sign). Define x\_α(z)=h\_α(z)/l\_α(z)−T for nonzero level l\_α(z). Then

~~~text
N(x_α(z)+α)=−εσ_z l_α(z)(i_α n_z/l_α(z)²)².
~~~

A lift means this is a rational square on Y²=N(X+α). It is nonzero. A zero level gives no finite abscissa.

### I.2. The chord quadratic

On a nonsingular short integral equation y²=f\_c(x)=x³+Ax+B take two rational points with different abscissae X\_i/Z\_i, X\_i and Z\_i integral with Z\_i nonzero, possibly unreduced. Write x,y for the two abscissae. The sum and product of the abscissae of their sum and difference have common denominator (x−y)² and respective numerators

~~~text
2(x+y)(xy+A)+4B,    (xy−A)²−4B(x+y).
~~~

Indeed adding the two squared chord slopes cancels the mixed ordinate term. Multiplying the two abscissae and substituting the cubic cancels one factor (x−y)². Homogenize separately to bidegree (2,2). This gives an integral quadratic with leading coefficient (X\_1 Z\_2−X\_2 Z\_1)² and these two rational roots. The product of their primitive linear factors is primitive, including repeated roots. Thus the product Z₊Z₋ divides the leading coefficient. The same argument applies after removing any common integer factor of all three coefficients.

### I.3. Indexed denominator bound

Let β₁ be a nonzero trace-zero integer of index i₁. Write l,h for its two forms. Suppose [p,q]≠0 and both square points lift for kβ₁, k a signed nonzero squarefree integer. Then −εσ\_z k l(z) is an integer square. Every prime of k divides the square root, so

~~~text
l(z)=−εσ_z k m_z²,    x_{kβ₁}(z)=−εσ_z h(z)/m_z²
~~~

for positive integral m\_z. The unreduced cross determinant of these abscissae is σ\_pσ\_q(h(p)l(q)−h(q)l(p))/k=±i₁[p,q]/k, integral and nonzero. Consequently

~~~text
k divides i₁[p,q],    Z₊Z₋ divides (i₁[p,q]/k)².
~~~

If β₁ is primitive modulo Z, the kernel of l modulo |k| has index |k|, so k divides [p,q]. Keep primitivity in the quotient separate from primitivity in the trace-zero lattice.

### I.4. Twist classes and scales

Write sf(a) for the signed squarefree part of any nonzero integer. The lift class is uniquely k=sf(−εσ\_z l(z)). Pairing requires equality of these signed classes. Any nonzero integral multiplier in the same class is k c² with integral c>0 by parity at each prime. Multiplying x,y by c²,c³ carries the marked group law to the scaled model, so a denominator Z becomes Z/gcd(Z,c²). For a rational change of scale only a positive rational square is implied. Independent choices of ordinate signs can interchange the two outputs.

Every direction in O₀=ker(Tr on O) has a primitive generator β₁ up to sign. Its content g modulo Z divides 3 since β₁=b+gα with α primitive modulo Z, gcd(b,g)=1 and 3b=−g Tr α. The cubic for kβ₁ cannot have p⁴|A and p⁶|B simultaneously at any p. Otherwise kβ₁/p² is integral by its monic equation, contrary to primitivity by maximality and v\_p(k)≤1. At p≥5 this gives minimality via c₄=−48A, c₆=−864B. At 2,3 this only excludes a short rescaling. Use a global minimal long equation and its associated short equation (A,B)=(−27c₄,−54c₆), x=36x\_long+3b₂, with discriminant multiplied by 6¹². A rational isomorphism of short equations preserving infinity is pure scaling. Its positive scale u from the squarefree equation to the associated short one is integral by the exclusion just proved. Also 6/u is integral by minimality of the long equation. Thus u|6 and β\_min=u²kβ₁ for the fixed marking. A given integral element fixes k and u once a primitive generator is oriented.

## II. The inputs to the counting argument

Let h=|Cl(E)[2]| for the ordinary ideal class group. Logs are natural unless a base is shown. D tends to infinity. Constants are uniform. Set 1/4≤μ≤3/10, ν=1/2−μ and w=D^(−ν). The following assumptions specify the counting inputs. With them fixed we derive the comparisons used in the proof.

**G1. The roster.** A simultaneous roster of h−O(1) square points in L, one for each retained everywhere unramified quadratic character including the real splitting condition, on distinct rational lines. They have one common initial squareclass times the character, |z\_i|≤1 for every embedding, |N z|≥1/D. Products are marked in E. The nonidentity product ω of a pair determines the other endpoint from a given endpoint. Each product is considered with a single fixed identification, even when E is cyclic.

**G2. Close pairs and marked boxes.** Count ordered distinct pairs in O(1/w) bins within a bounded number of arcs. With P their count, Cauchy gives h≪D^(1/4) or h²≪D^ν P. In the real case use the two arcs for the larger same-sign to exceptional coordinate magnitude ratio. The minor gives |[p,q]|≤D^μ. In the mixed case use four signed arcs with coordinates (√3 p₁/2, Im p₂), p₂=−p₁/2+i Im p₂. Both coordinates are bounded by one. On a sector with fixed dominant coordinate and sign subdivide the ratio of smaller to larger signed coordinate. The (p₁,Im p₂) minor has absolute value |[p,q]|/√D. Subtraction of ratios gives |[p,q]|≤c\_σ D^μ, with c\_σ=1 in the real and 2/√3 in the mixed case. Here c\_σ depends on signature only.

For each ω, assume the marked quartic correspondence and the centered box decomposition for these pairs. In a fixed quartic field K\_ω of signed discriminant d, θ lies in the trace-zero codifferent. Its four entries are the even-sign sums of three square roots of the conjugates of pq with the marked orientation. The line recovers at most one unordered pair per ω. We have d N\_K(θ)=[p,q]². On a plane with primitive integral normal ξ modulo Z, Tr\_K(θξ)=0. Matching the three partitions of the four embeddings with E, write R\_j for the signed difference of the two pair sums of ξ, first slot positive. Put λ\_j=ξ₁ξ₂+ξ₃ξ₄ with indices permuted according to partition, λ in O generating E. If the polynomial of ξ is X⁴−a₃X³+a₂X²−a₁X+a₀, then Tr λ=a₂. Under interchange of complementary pairs both R and √(pq) reverse sign. Their product is in E and Tr\_K(θξ)=Tr\_E(√(pq)R). The class of R² in E represents ω.

Assume O(log²D) centered boxes per product of bounded half-sides and volume O(w²), in three independent real coordinates. The trace-zero lattice has covolume 1/√D or 1/(2√D) respectively. In the mixed case, dropping a real embedding a and retaining b, Re z, Im z, the real-linear normal is (ξ\_b−ξ\_a, 2Re(ξ\_z−ξ\_a), −2Im ξ\_z). Consider all differences including the conjugate gap. For a rank-two box use the plane spanned by its lattice points. Call its pairs with that product a planar class. If n is the primitive real dual normal, plane covolume is |n| times ambient covolume by extending a plane basis. Projection deleting coordinate i multiplies area by |n\_i|/|n|. Translating a fundamental cell on two independent box points enlarges each half-side by at most a factor five. Counting the index in each cell gives N\_box |n\_i|≤25·4 X\_i·2√D, X\_i the product of the other half-sides, omitting 2 in the real case. A zero component costs nothing. Hence all conjugate gaps of ξ are O(√D).

**G3. Cover and section estimates.** Assume the following centered covering and plane square-root estimates. In a rank-three box V≪√D w² lattice points by an analogous index argument with dilate seven. There is a cover by O(√V) planes with total square-root section cost ≤D^o(1)V^(3/4). For a plane section with N lattice points the number of relevant lines is O(log D(√N+log D)), using the integral signed form Φ=d N\_K and ordinate cutoff max(3,c\_σ√D). Rank at most one costs O(1). Thus if h=D^r the total outside the planar classes is ≤D^{r+(3/4)(2μ−1/2)+o(1)}. No extension to an arbitrarily translated body is used.

**G4. Arithmetic and spherical codes.** Allow standard ideal and lattice facts, elliptic minimal equations, formal group steps and component group bounds, irreducible cubic 2-descent, the canonical height theorem, and the following spherical code theorem. In dimension n at fixed 0≤s&lt;1, a unit code with signed inner products ≤s has log₂ size ≤n(κ(s)+o(1)). With v=√(1−s²), b=(1−v)/(2v),

~~~text
κ(s)=((1+b)ln(1+b)−b ln b)/ln 2,   0 ln 0=0.
~~~

Put K₀=κ(1/2). A finite mesh from above and monotonicity give uniform bounds on a compact interval below 1, with bounded dimensions absorbed in the subpower factor.

We fix the model before stating the last input. For the normal ξ put β\_ξ=12(3λ−a₂). The associated short element of I.4 is β\_min. Minimalizing the integral normal equation gives β\_ξ=(u\_n/u\_d)²β\_min with coprime positive integers and u\_d dividing 6. Indeed the scale from the integral equation to the short equation associated to its minimal long model is 6 divided by an integral minimalizing factor. Factor u\_n=m₁m₂, where m₁ is supported on 6D and gcd(m₂,6D)=1. These definitions also apply in VII without G5.

**G5. Ordinary planar estimate.** For the same selected pairs on the same associated short model, assume m₂≤c\_σ D^μ for an occupied class. For x=log\_D H with H=max(|A|^(1/2),|B|^(1/3)) on that equation and t=log\_D m₂, assume the following bound on the number of pairs.

~~~text
D^o(1) h^{κ(S(x,t))+o(1)},   S(x,t)=max(0,(2(μ−t)−x)/(2(μ−t)+x)).
~~~

Set S=0 for t≥μ−x/2. Use the ordinate cutoff c\_σ D^(μ−t) on Φ/m₂² after removing content. This input concerns a bound for the class. Its quartic difference point and scaling multiplier can differ from the ones in III. VII gives a separate route to the needed savings.

## III. Packing differences with a common sum

### III.1. Collinearity on the marked model

Write x₀=a₃²/4−a₂. Expansion gives R²=4(x₀+λ) in E, N(x₀+λ)=(R₁R₂R₃/8)²≠0. Indeed R₁R₂R₃=a₃³−4a₃a₂+8a₁, and a zero would make a conjugate of λ rational. In the plane, z=√(pq)R/2 has trace zero and z²=(x₀+λ)pq. For v=p,q,z let D\_v(U)=h\_λ(v)−a₂ l\_λ(v)+l\_λ(v)U, and f\_λ the minimum polynomial. Evaluation at λ and comparison of leading coefficients give

~~~text
(x₀+U)D_p(U)D_q(U)−D_z(U)²=l_λ(p)l_λ(q) f_λ(U).
~~~

At U=−x₀ this gives a nonzero rational square l\_λ(p)l\_λ(q) when both levels are nonzero. Substitution U=−X gives a line Y=D\_z(−X)/√(l\_λ(p)l\_λ(q)) on Y²=N(X+λ) meeting it at x\_λ(p), x\_λ(q), x₀ with multiplicities. Reverse both signs as needed for one signed sum Q₀ across the whole plane. The kernel of the level has only one roster line, so at most one unordered pair is removed for this product and plane.

Use (X,Y)=(9x+3a₂,27y) to obtain β′=3(3λ−a₂), so X+β′=9(x+λ). Then scale by 2 to β\_ξ=4β′. The fixed point there has

~~~text
x_ξ=9a₃²−24a₂=3 Σ_{i<j}(ξ_i−ξ_j)²,   y_ξ=±27 R₁R₂R₃,
x_ξ+β_{ξ,j}=9R_j².
~~~

These changes agree with h/l−Tr by expansion. If 3λ−a₂=Jβ₁ then 3J/(u²k)=(u\_n/(2u\_d))². Transport to the associated short equation and to the squarefree one through these rational scales. Scaling λ merely to 3λ−a₂ can change the square class. The factors u, u\_n/u\_d and any multiplier belonging to a binary quartic have different definitions.

### III.2. The paired differences

Write T for the matched packing estimate and C for the marked subset estimate of IV. Order each remaining unordered pair once. For fixed nonidentity product the pairs are disjoint. On the associated short equation let a\_j be the first point, b\_j the other point, and T\_j=a\_j−b\_j=2a\_j−Q₀. The determinant identity gives distinct first abscissae and T\_j≠O, and

~~~text
T_i−T_j=2(a_i−a_j).
~~~

The same abscissa denominator is used throughout a given bound. From I on the squarefree model followed by integral upward scaling,

~~~text
Z(T_j)≤W=(c_σ i₁ D^μ/|k|)².
~~~

If |k|≥i₁ put g\_V=log\_D(|k|/i₁), so W≥1 on a nonexceptional occupied class. If |k|&lt;i₁ use G5 at saving zero, with g\_V=0. In particular an enlarged W here would not imply the zero-saving cosine. T claims at most

~~~text
D^o(1) h^{κ(S(x,g_V))+o(1)}
~~~

pairs in either signature for a primitive direction, in particular on the shortest line. Add at most one exceptional pair per plane at cost O(1). Take the better of T and G5 for the same class.

### III.3. Height and rank

All H in this argument obey D^(1/6)≪H≪D. The conjugate sizes are comparable to H by the cubic root inequality and symmetric functions. The cubic discriminant has absolute value u¹²|k|⁶i₁²D≪H⁶. The upper bound follows from the normal gaps in II, since resolvent differences are products of gaps and u\_d|6, giving u\_n²H≪D. Bounded roster entries give |l\_{β\_min}|≪H and |h\_{β\_min}|≪H². Nonzero levels are integral and distinct abscissae are separated by ≫H^(−2). The chords have polynomially bounded abscissae, giving O(log D) occupied dyadic shells.

By irreducible cubic descent via X+β\_min, the rank is at most log₂ h+3+3ω(2 disc(cubic)), with ω here counting distinct prime factors. Indeed outside the indicated primes a pole has even valuation and for integral X only a single degree-one unramified factor can vanish, to even order by the norm. Apply the ideal map, units and at most three places per exceptional prime. There is no rational 2-torsion. For M of polynomial size, factorial(ω(M))=O(|M|) gives ω(M)=O(log D/log log D). Both 4^ω(M) times its divisor count and the number of M-supported positive integers ≤D^b for fixed b are D^o(1), the latter by the binomial bound with ω(M) and floor(b log₂ D) slots and units of exponent.

Use q(P)=lim 4^(−j) h\_x(2^j P), twice canonical height for projective abscissa height. Isomorphism by a fixed rational affine abscissa change adds a bounded cost for each curve before division by 4^j. There is no residual log-twist cost in q. For homogeneous coordinates X,Z set M₀=max(|X|,H|Z|) and Δ′=4A³+27B². Duplication forms are

~~~text
F=X⁴−2AX²Z²−8BXZ³+A²Z⁴,    J=4Z(X³+AXZ²+BZ³).
~~~

For verification, f₁F−g₁J=4Δ′Z⁷ and f₂F+g₂J=4Δ′X⁷ with

~~~text
f₁=12X²Z+16AZ³,   g₁=3X³−5AXZ²−27BZ³,
f₂=4Δ′X³−4A²BX²Z+4A(3A³+22B²)XZ²+12B(A³+8B²)Z³,
g₂=A²BX³+A(5A³+32B²)X²Z+2B(13A³+96B²)XZ²−3A²(A³+8B²)Z³.
~~~

At primitive coordinates the finite log defect lies in [log|4Δ′|\_p,0]. It stays zero at poles and at smooth reduction for odd p under iteration. A common zero at an odd prime requires a multiple root. Smooth reduction is a subgroup. At infinity the new M₀ divided by M₀⁴ lies between 1/(154.75 H⁶) and 12 by the identities (coefficient sums bounded by 63 and 619 after scaling). Thus on primitive coordinates q≤ln M₀+.829. For |X|/(H|Z|)≥16, |F|/|X|⁴≥.99 and H|J|/|X|⁴≤4.0166015625 divided by this ratio. The ratio falls by at most a factor five. Put j₀=ceil(log₄(2 ln H+1.681)), L₀=16·5^j₀. For |x|≥L₀H the first j₀ losses total ≤.01006/3, the tail ≤4^(−j₀)(2 ln H+ln(154.75)/3)≤1. Therefore q\_∞(x,1)≥ln|x|−1.004 in that region. If all finite losses vanish then q=ln Z+q\_∞(x,1) by homogeneity on a primitive representative.

### III.4. Local labels and separation

Label the a\_i by smooth-reduction cosets at every odd bad prime and the first pole-step coset at 2. Step j means infinity or v\_p(x)≤−2j. For equal labels every finite loss on the nonzero difference A\_ij=a\_i−a\_j vanishes. No halving in a local group is required. For p≥5 use the component bound max(4,v\_p(Δ\_min)) at bad reduction. The associated short equation has discriminant 6¹²Δ\_min. At 2 and 3 step two on the long minimal model maps to poles by x=36x\_long+3b₂. Its index is at most the component count times 5·2 or 7·3 respectively by reduction and formal steps. Thus the total cost is at most

~~~text
210 ∏_{p|Δ_min} max(4,v_p(Δ_min))=D^o(1).
~~~

This includes primes dividing the twist and index simultaneously.

The real identity circle uses |dx/y|. Write ℓ(X) for distance from infinity along the upper branch. With e the largest real root, the root bound 1.3248H and comparison give 2/√(X+4H)≤ℓ(X) for X≥e, and ℓ(X)≤2/√(X−1.325H) for X≥2.65H. The period is at most (56+21 ln H)/√H. For three real roots, outer gap ≥H, upper gap ≥(2.65H)^(−2) by the discriminant, so the inner integral to 2.65H is ≤2 asinh(5.3H^(3/2))/√H. For one real root and a±ib, e=−2a, 9a²+b²≥H², |b|≥1/(14.05H²). If a≤e or |b|≥H/2 the quadratic factor is at least H²/4. Otherwise c=a−e≥.866H. Split at e+c/2 to bound the parts by 4/√H and 2√(2/c) asinh(56.2H³). Add tail &lt;1.74/√H and double.

In shell 2^j≤max(1,|x(T\_i)|/H)&lt;2^(j+1), if 2^j&lt;8(L₀+4), partition each real component for a\_i into arcs of length ≤2/√((L₀+4)H). This costs only a power of log H. Equal labels give x(A\_ij)≥L₀H. Otherwise 2^j≥672, T\_i lies in the identity component with distance ≤2.002/√(2^j H). Subtract one base parameter and halve on the real cover. The ambiguity for the differences of the a\_i from the base is a real 2-torsion label, at most four choices. Equal labels give distance ≤4.004/√(2^j H), hence x(A\_ij)≥.2435·2^j H. In both cases the lower factor L\_j satisfies L\_j≥80, L\_j≥L₀ and 2^(j+1)≤17L\_j.

Put U=ln(L\_j H). In the real height space modulo torsion the vectors T\_i/2 have squared separation ≥U−1.004 and squared radius ≤(U+ln W+ln 17+.829)/4. Pad by one nonnegative coordinate to this radius, which cannot decrease distances. The normalized cosine is at most

~~~text
1−2(U−1.004)/(U+ln W+ln 17+.829)
≤ max(0,(ln W−ln H+1.29)/(ln W+ln H+8.04)).
~~~

Use monotonicity in U, U≥ln(80H), ln17+.829+2.008−ln80&lt;1.29 and ln17+.829+ln80>8.04. For |k|≥i₁ this gives S(x,g\_V)+O(1/ln D) including clipping. The positive separation also handles rank zero. Rank and the code theorem now give T. The limiting cosine is ≤13/23 on x≥1/6, μ≤.30. All constants in W affect it only by O(1/ln D).

## IV. Counting products in a marked subset

For any subset M of marked associated elements β\_min in the fixed E, the number of products admitting a class with β\_min in M and m₂≤M₂ is at most

~~~text
|M| M₂ D^o(1) h^{K₀+o(1)}.
~~~

This is an upper bound on a union. An element fixes the oriented primitive direction, squarefree twist and associated curve scale. Since u\_n²H≪D, m₁ has subpower many choices and m₂ at most floor M₂. There are at most four choices of u\_d. For each tuple take one witness per product. On the equation with translate u\_n² β\_min there is an integral point Q″=(u\_d² x\_ξ,u\_d³ y\_ξ). The squareclass of x(Q″)+u\_n² β\_min=9u\_d²R² recovers ω in the fixed marked field. Distinct products give distinct points. No disjointness across tuples or unmarked isomorphism count is assumed.

### IV.1. The occupied labels

Let j=v\_p(u\_n)>c=v\_p(12). Every normal translate has valuation ≥2j (extensions normalized by v(p)=1). If v\_p(x\_ξ)≥2c+2 then 9R\_i²=x\_ξ+β\_{ξ,i} gives v(R\_i)≥1+v\_p(4). Signed sums equal 4ξ\_l−Tr ξ. Thus the trace average is p-integral and all conjugates differ from it by valuation at least one. Subtract an integer representing that residue and divide by p. Maximality contradicts primitivity of ξ modulo Z. Therefore v\_p(x\_ξ)&lt;2j and 2v\_p(y\_ξ)=3v\_p(x\_ξ), so v\_p(x\_ξ) is even and ≤2c.

At p≥5 dividing u\_n the abscissa of Q″ is a unit on the reduced cusp, occupying one smooth coset even at ramified primes. Away from u\_n use the associated indices. For 0&lt;j≤c at 2 pull back to pole step j+1 (index ≤4 in step one), at 3 to step one (index ≤7 in smooth points). For j>c divide the abscissa by p^(2c) and ordinate by p^(3c) to use the intermediate cusp. The images have abscissa valuation ≤0, hence lie in its smooth subgroup. The required subgroup corresponds to step three at 2 or step one at 3, with indices ≤8 or 3 in that subgroup. Thus the product of occupied label counts is ≤144 times the associated short index product. Bounding all cosets on an arbitrary nonminimal equation would require justification.

### IV.2. Packing the integral points

The new height scale H″=u\_n² H satisfies D^(1/6)≪H″≪D and |x(Q″)|≪D by the normal gaps. Use the same height estimates for integral Q″ and equal-label differences. In the bottom range |x|≤L₀H″ use small arcs as above with L₀ evaluated at H″. The squared separation is ≥ln(L₀H″)−1.004. In higher dyadic shells B≤|x|&lt;2B split the short parameter at each sign into two intervals in [0,2.017/√B]. Within one interval the difference has x≥B by the lower length estimate. Squared radius ≤ln(2B)+.829, squared separation ≥ln B−1.004. Padding gives cosine ≤1/2+O(1/ln D). The number of shells and arcs is subpower. The rank is unchanged by this rational scaling, giving the claimed estimate by the code bound.

## V. Counting the two types of cell

Write O₀ for the trace-zero sublattice of O as in I.4. Products count at most h choices. We sum their planar costs before comparing with the other boxes.

Choose one shortest line in O₀ using the maximum conjugate norm. The covolume of O₀ is comparable to √D by trace splitting, also in the mixed case. The index of the image of O₀ in O modulo Z divides 3 by the trace map. Use O₀ for both minima. For a shortest generator β₁ write its size as D^a. Its nonzero discriminant i₁²D gives i₁≤8 D^(3a−1/2), and 1/6≤a≤1/4 to within O(1/ln D) by the lattice bound. The second minimum has scale D^(1/2−a). In a ball of radius B the line costs O(1+B/D^a). If an off-line point occurs, B is at least the second minimum and the total count is O(B²/√D) by lattice coordinates. Height H and this size are comparable. Keep one shape per field.

For line elements |k| has scale D^(x−a) since u|6. Hence the clipped saving g\_V≥max(0,x−4a+1/2) in the limit. Take the smaller cosine of T and the ordinary estimate. Compare with off-line elements by actual membership even at ties. Define a cell cost

~~~text
B_r(b,t,s)=min(r,b+t+rK₀)+rκ(s).
~~~

With x∈[1/6,2μ], t∈[0,μ] and a∈[1/6,1/4], take the supremum over

~~~text
line       x≥a, b=x−a, s=S(x,max(t,x−4a+1/2)),
off-line   x≥1/2−a, b=2x−1/2, s=S(x,t).
~~~

Here and below ignore empty cells for upper bounds. To justify the limiting problem split into a fixed mesh. Apply C to the set of marked elements in each bin, using upper endpoints for height and M₂, cap by h, and count pairs per planar class at lower endpoints of the savings and height. Allow O(log²D) classes per product and both orderings. For the mixed final column include t up to μ+log\_D c\_σ, using the actual constant in counts. Clip savings at μ for cosines. In the tail x>2μ the ordinary cosine is at most O(1/ln D), costing D^{r+o(1)} altogether. Take D to infinity before shrinking the mesh and the allowance in the code bound. Use continuity at zero and compactness at boundary ties. No multiplication of counts for unrelated difference points or independent choice of k per marked element is made.

### Statement 3.3

Accordingly r is excluded if 2r−ν exceeds both the planar supremum and r+(3/4)(2μ−1/2). For rigor test subsequences with a limiting log\_D h and strict slack. The full threshold is F(μ)=1/8+μ/2. The planar comparison 2r−ν≥B\_r is equivalent to

~~~text
r≥min{ν/(1−κ(s)), (ν+b+t)/(2−K₀−κ(s))}.
~~~

The denominators are positive. The slack grows at rate at least .43 in r since κ(.6)&lt;.57. Thus a limiting upper comparison established at one r excludes any larger limiting exponent, also outside the optimization strip. The ordinary ideal class bound gives bounded limiting exponents. The claim on the stated grants is h≤D^{.26015+o(1)} for either signature, using μ=.27029 and the exact functional value .260145.

## VI. Optimizing the uniform estimate

### Proposition 3.4

The assertion concerns the cost functional over allowed shapes. It asserts no lower bound on actual field counts. Set δ=r(1−K₀), X=1/4+δ/2, X₀=1/6+δ. On .23≤r≤.278 and .25≤μ≤.30 write

~~~text
G₁(s)=(1−s²)κ'(s)=s atanh(v)/(v ln 2), v=√(1−s²).
~~~

The derivative of s atanh(v)/v is (atanh(v)−v)/v³>0. At zero use continuity. In the positive region,

~~~text
∂_x κ(S)=−G₁(S)/(2x),     ∂_μ κ(S)=−∂_t κ(S)=G₁(S)/(2(μ−t)).
~~~

For b=L(x−b₀), L≥1, at fixed t and before saturation b+t=δ the cost with S(x,t) increases in x since 3·.278 G₁(.6)&lt;1. After saturation it is nonincreasing. Along x=B−t/L with B=b₀+δ/L, the ratio x/(μ−t) increases for B>μ/L, hence the cosine decreases. If this boundary leaves the interval on the left the saturated value at the left endpoint decreases weakly thereafter. Thus if B is in the interval the upper comparison peaks at (B,0).

For off-line cells enlarge to x≥1/4 and use L=2, b₀=1/4. The maximum is r(1+κ(S(X,0))). Write

~~~text
Ψ(μ,r)=r(1−κ(S(X,0)))−(1/2−μ).
~~~

It increases strictly in r at fixed μ, since X increases. It increases in μ at fixed r by ∂\_μ Ψ≥1−2·.278 G₁(.6)>.33. The zero of Ψ(2r−1/4,r) on the admissible crossing segment is r\*, with μ\*=2r\*−1/4, X\*=1/4+r\*(1−K₀)/2. The signs below place it inside. For μ>μ\* the full line exceeds r\*. For μ&lt;μ\* the single fixed off-line cell a=.18, x=X\*, t=0 is admissible because .32&lt;X\*&lt;2μ for every allowed μ. Its cost saturates at r\*, and Ψ(μ,r\*)&lt;0 forces a larger threshold. At equality this cell gives r\*. This obstruction remains after deleting ALL cells below the second minimum. It depends on keeping the primitive off-line cost and full-class line.

Line control is needed at the crossing and the fixed window. Cover the rectangle .2601435≤r≤.260145, .270287≤μ≤.27029. Even allow the relaxation 0≤e≤x−a, b=(x−a+e)/2, x\_m=a+e, g=max(0,e−3a+1/2), s=min(S(x,t),S(x\_m,g)). The actual line is e=x−a. Any increased saving at fixed count cannot raise this bound.

1. If d₀=x−b=(x+a−e)/2≥.173, replace b by x−.173, ignore the extra cosine and use L=1 with B=.173+δ>X>μ. The resulting comparison lies below the off-line peak.
2. For x≤c=.27 replace b by x−1/6 and drop the twist saving. Put t\_c=X₀−c. If t≥t\_c, use the old decreasing boundary at X₀−t, bounded by the value at (c,t\_c). For t≤t\_c first increase x to c below saturation. At c the derivative in t is at least 1−rG₁(.6)/(2(μ−t\_c))>1−.710>0. Thus again use (c,t\_c), whose cosine is &lt;.235.
3. Otherwise x≥.27 and d₀&lt;.173. Since a≤d₀, x\_m=x+2a−2d₀≥.27+1/3−.346 and g≥x−2a−2d₀+1/2≥.27+.5−.692=.078. The second cosine is &lt;.199. Cap the count at r. The critical S(X,0)>.2449 throughout. This proves the line comparison. At μ=.27029, F=.260145 exactly and Ψ(.27029,.260145)>.0000032881. Thus the full threshold there is exact. The unique optimum over μ is the crossing. A stronger saving on line cells or on nonprimitive off-line cells alone leaves the same obstruction.

### VI.1. Outward rational certificate

All decimal endpoints below denote rationals. Enclose every operation by floor and ceiling on a 10^(−50) grid. For √y take the integer square root of floor(10^100 y) and the next integer, divided by 10^50. For ln reduce each positive endpoint by powers of two to [1,2]. With z=(y−1)/(y+1) sum 2 z^(2j+1)/(2j+1) for 0≤j&lt;60, adding [0,2z^121(9/8)/121] for the tail. Use the same enclosure for ln 2. Products use all endpoint pairs. It suffices to test the signs at the two proposed rational endpoints. The arithmetic check gives the following strict enclosures.

~~~text
K₀ in (.4014135460857287303399,.4014135460857287303400),
G₁(.6) in (1.18872,1.18873), κ(.6) in (.56616,.56617).
At r=.2601435333884653935851836 and .2601435333884653935851837 the defects Ψ(2r−1/4,r) lie in (−2.065,−2.064)·10^(−25) and (1.773,1.774)·10^(−26) respectively.
.2601435333884653935851836 < r* < .2601435333884653935851837,
.2702870667769307871703672 < μ* < .2702870667769307871703674,
.3278591975798651648121685 < X* < .3278591975798651648121687.
On the line-control rectangle, t_c in (.05238504,.05238595), the derivative cost ratio <.70959, and S(c,t_c), S(.27+1/3−.346,.078), S(X,0) respectively in (.23491,.23493), (.19822,.19824), (.24493,.24495). At the fixed window the slack is between .00000328811391 and .00000328811393.
~~~

## VII. Further divisibility and the role of the common sum

### VII.1. Division by the content

For arbitrary β₁ in I.3 write β₁=b+gα with g>0 its content modulo integers and α primitive there. Put kg=s c², s signed squarefree and c>0. Then

~~~text
s | [p,q],   Z₊Z₋ | ([p,q]/s)² | (gcd(g,|k|)[p,q]/k)² | (g[p,q]/k)².
~~~

Choose an integral basis 1,α,γ with α²=a+B₀α+jγ and j=[O:Z[α]]>0. Then i₁=g³j. Write L₀=Tr(αz), v=Tr(γz), T=Tr α, F(X)=N(X+α+B₀−T). I.1 in dual coordinates gives a polynomial identity

~~~text
L₀³F(jv/L₀)=−ε j² G(L₀,v).
~~~

Thus j² divides F(0) and j divides F'(0) coefficientwise. Since 3b=−gT, the lift condition gives L₀=−εσ\_z s m². This proves the first divisibility. For the original short cubic of kβ₁ put t₀=k(2b+gB₀), J=c²j. Then

~~~text
f_c(t₀+X)=(kg)³ F(X/(kg)),   J² | f_c(t₀),   J | f_c'(t₀).
~~~

The abscissa t₀+kgjv/L₀ has integral coordinates Z=m², X=t₀Z−εσ\_z Jv. The cross determinant is ±J[p,q]/s. In I.2 the affine numerator polynomials at (t₀,t₀) have values 4f\_c(t₀) and f\_c'(t₀)²−8t₀ f\_c(t₀), with partials 2f\_c'(t₀) and 2t₀ f\_c'(t₀)−4 f\_c(t₀) in either variable. In the separately homogenized expansion every increment becomes X\_i−t₀Z\_i, divisible by J. All coefficients of the integral quadratic are therefore divisible by J², without requiring a unit denominator. Divide and apply primitivity. Every prime of k missing from g occurs in s, giving the chain.

### VII.2. Extra cancellation at common primes

Suppose k|[p,q]. We prove the raw bound Z₊Z₋ | ([p,q]/k)². At a prime l dividing k and absent from s one has l|c. Translate by t₀ to coefficients a₂=3t₀=kg(3B₀−2T), a₄=f\_c'(t₀), a₆=f\_c(t₀). The divisibilities are l²|a₂, l²J|a₄, l²J²|a₆. The two numerators on translated inputs X,Y become

~~~text
2(X+Y)(XY+a₄)+4a₂XY+4a₆,   (XY−a₄)²−4a₆(X+Y+a₂).
~~~

Both translated coordinate numerators are multiples of J, l²|J and the cross determinant is a multiple of lJ. After homogenizing divide the quadratic by l²J² at this prime. For each such prime this removes its extra square locally. At the other primes VII.1 already suffices. Integer translation preserves reduced denominators.

### VII.3. Recovering the planar estimate

On the associated short model x(Q₀)=u\_d² x\_ξ/u\_n². IV.1 gives (u\_n/gcd(u\_n,12))² dividing Z(Q₀), in particular m₂² divides it. For a primitive direction g|3. Hence

~~~text
m₂² Z(T_j) | Z(Q₀) Z(T_j) | (g[p_j,q_j]/k)².
~~~

This uses VII.1, I.4 and the identical matched sum and difference, including their scaling. It gives both weaker cosines of V directly using W=(3 c\_σ D^μ/(m₂ |k|))². For nonexceptional occupied classes it implies m₂≤3 c\_σ D^μ, permitting a constant enlargement in the terminal column if G5 is omitted. Charge at most one exceptional pair per plane separately before binning. The cost per product is O(log² D). On every remaining pair, W gives both the ordinary saving and the clipped twist saving up to constant factors, since g≤3 and |k|, m₂, i₁≥1. The additional log\_D 3 in the terminal column tends to zero. No exact u\_n² saving is asserted at 2,3.

### VII.4. Three algebraic controls
- t³−16t+1=0, D=16357, f the displayed cubic. For p=(11−t)/f'(t), q=(15−t)/f'(t), the twist −t has points (11,34),(15,56). Sum and difference abscissae 17/4,1921/4 give product 16=[p,q]². For β₁=3t²+3t−32, p=1/f'(t), q=(t−26)/f'(t), one has i₁=378, g=3, k=3, |[p,q]|=1, output abscissae 96,23676 up to sign ordering. Here β₁ is primitive in the trace-zero lattice, with content three in the quotient. On the twist the coefficients are A=−7965 and B=−108432. The inputs are (−39,378) and (−1101/25,49518/125). This shows why the extra hypothesis of VII.2 matters.
- t³=214, d=−1236492, p=(33−2t)/(3t²), q=(36−2t)/(3t²). For k=−2 and β₁=t, |[p,q]|=6. On Y²=X³−1712 take (33,185),(36,212). The sum is (12,4), the difference has abscissa 156988/9, the denominator product is 9. Scaling by u=3 gives associated abscissae 108,156988.
- In the first field N(t²)=1, N(3t²)=27, N(9t²)=729. Thus the factor 3 alone fails the square test in III.1. None of these algebraic controls asserts occurrence in a particular window.

The last two controls distinguish a lattice generator from a primitive residue class and an input model from its integral rescaling. They supply no statistical evidence about the density of the extremal cell.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The indexed chord divisibility and the real optimization are independent of the counting assumptions. The extra translation argument in VII gives the content bound.

### CONDITIONAL inputs

Statement 3.3 assumes G1–G5. Section VII recovers the needed planar estimate from G1–G4. The simultaneous roster, the marked correspondence, cover and section estimates and the indicated arithmetic and code inputs are outside the proof.

### UNEXPLORED BRIDGE

A better uniform exponent needs a smaller contribution from the remaining directions or a change in the rank-three count. A stricter estimate only on the shortest line leaves the displayed obstruction.

### NEGATIVE REGISTER

For determinant one and twist three the raw bound without a divisibility hypothesis would be smaller than one. The critical coordinate also lies strictly below 0.32786, excluding the rounded shape 0.17214 at the second-minimum boundary.

### DO-NOT-REDO

Keep one signed model, one marked sum and both actual outputs. Estimates on different sums cannot supply the common denominator factor.

~~~yaml
completion_record:
  version: 2
  proved: "Indexed denominator divisibility and the uniform minimax comparison."
  open_assumptions: "G1–G5 for the main implication, G1–G4 for the additional argument in VII."
  hunches: "A smaller count for primitive directions above the second minimum could change the planar comparison."
  refuted: "The unguarded determinant quotient fails for twist three."
  do_not_redo: "Do not pair denominators computed on unrelated models."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Separate the contribution from the shortest direction from the cost of the remaining directions."
  audit_needed: "The interval check covers scalar comparisons and example chords. The proofs supply the universal quantifiers."
  next_attack: "Bound actual occupancy of the critical cell or reduce the rank-three cost."
  deliverables_sha256: {}
~~~

</details>
