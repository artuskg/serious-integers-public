# Marked quartics and signed pairs

The plane condition has a signed converse, including the branch at infinity. The last estimate is conditional on a bound for the distribution of levels.

## Cubic data and inputs

E is a cubic number field of signed discriminant d=εD, ε=±1, D≥23 (≥49 if totally real), O maximal, 𝔡 the different. Use ordinary quadratic class characters including 1, equivalently everywhere unramified quadratic squareclasses aχ, positive at all real places. Their number is h=|Cl(E)[2]|. Choose an oriented integral basis of the trace-zero part L of the codifferent. Write [p,q] for its determinant. Take these inputs.

* G(p)=D N(p) is an integral binary cubic on L of discriminant d. Write t(p)=D e₂(p)=−D Tr(p²)/2, with eᵢ elementary symmetric. A point means nonzero p∈L with (p)𝔡=Jp² for an integral ideal Jp. Write np=N(Jp), G(p)=σp np², σp=±1. Points share a twist when pq represents an everywhere unramified character χpq, including the trivial character.
* There is a simultaneous choice of points pχ on distinct lines in the box max|pᵢ|≤1, indexed by the characters with pχ≡δ aχ modulo squares for one fixed δ of mixed signs in the totally real case. All counting statements use ONE such choice. At most one selected point has t=0. Fewer than 87D^(1/4) are outside the big set defined by 27D G²>D^(9/4) and |4t³+27D G²|>D^(9/4). Big points have |N(p)|>D^(−3/8)/√27.
* Use ordinary class field theory, the theorem that the ideal class of the different is a square, local unramified quadratic theory, the conductor-discriminant formula and standard lattice and elliptic curve theory.

## Marked cubic models

Keep the cubic notation above, now allowing arbitrary nonzero square points, with no use of the determinant lower bound for triples or the line count. Write [p,q] for the oriented determinant. Let ν=sign(d Np), so d Np=ν np². It is common on a twist. Work with a fixed identification of the cubic even in the cyclic case. Use maximal orders. A roster is a simultaneous selection as above.

Grant the following ordinary unramified correspondence. For each nonidentity product ω use the quartic K of group S₄ or A₄ in its natural primitive action, with signed discriminant d and cubic resolvent E. Label the three partitions of (a,b,c,d) by ab|cd, ac|bd, ad|bc. The stabilizer of a partition acts on its two blocks by the quadratic character of E belonging to ω. In the totally real case the quartic is totally real. For square points p,q with product ω, choose Aᵢ²=pᵢqᵢ with A₁A₂A₃=r=np nq/D. In this identification θ has the four conjugates Σσᵢ Aᵢ in sign order +++, +−−, −+−, −−+. Grant θ in the quartic trace-zero codifferent and Nθ=ε[p,q]²/D. Use standard ideal and class field theory, ordinary rational elliptic two-descent and the group law. No rank bound is granted.

Throughout the plane calculation take distinct lines with the specified nonidentity product, except when testing that condition in the converse. The symbol t in that calculation is a quartic trace, distinct from t(p) above.

For a nonrational integer κ of K write P=X⁴+a₃X³+a₂X²+a₁X+a₀ for its polynomial, e₁=−a₃. In E take λ with conjugates κₐκ_b+κ_cκ_d and the other partitions in order. Write v=a₃²−4a₂+4λ, f the monic cubic of λ, i its power-order index. Define x₀=a₃²/4−a₂ and Q₀=(x₀,±(a₃³−4a₃a₂+8a₁)/8) on C:y²=N(x+λ).

R. With Rᵢ the sum on the first block minus that on the second, vᵢ=Rᵢ². The discriminant of f is that of P since the three resolvent differences factor into the six quartic differences. Thus i is also the quartic index. The partition action and distinct κ conjugates make λ,v integral of degree three. No Rᵢ vanishes, since all would vanish by transitivity. The product of the three Rᵢ is e₁³−4e₁a₂−8a₁. Hence N(v) is the indicated numerator squared and v≡e₁² modulo 4. The block action gives E(√v) of character ω, so (v) is an integral ideal square and v is totally positive for totally real E. Q₀ descends to the class v, since x₀+λ=v/4. The substitution X=4(x−x₀), Y=8y gives Y²=N(X+v). For another marked normal, λ′−λ∈ℤ if and only if v′−v∈ℤ by rational integrality. In this case the two second points transfer to integral points at X=0,v′−v, with X+v generating ideal squares. Use x↦x+λ′−λ to move from λ′ to λ. A second infinity abscissa follows by expanding the negative square root of N(X+κ) through the constant term in x=2(Y+X²)+e₁X. In real signature the three differences κₐ−κ_d, κₐ−κ_c, κₐ−κ_b are (R₁+R₂)/2,(R₁+R₃)/2,(R₂+R₃)/2. Their lattice has covolume √D by subtracting the first embedding row in an integral basis starting with 1, hence the R lattice has covolume 4√D. Renumberings induce the even-sign signed permutations.

Dual pencil. For trace-zero z let Lz=Tr(λz), Hz=Tr(λ²z), b=Tr λ. Duality for 1,λ,λ² gives f′z=Lz λ+Hz−bLz, with f′=f′(λ), N(f′)=−i²d. Indeed the dual coefficients are those of f(X)/(X−λ) divided by f′. Put w=i/f′. In coordinates dual to an integral basis of O/ℤ the matrix with rows λ,λ² modulo constants has determinant ±i. It sends w to (0,i), so w is the signed quarter turn of the coordinates of λ. Thus [w,z]=±Lz, w spans the level kernel over ℚ, and the integral annihilator in O/ℤ uses the primitive part of λ. For Lz≠0, x(z)=Hz/Lz−b determines its line injectively and x(z)+λ=f′z/Lz. Taking norms, a square point p at nonzero level lifts to C precisely for −ν Lp=k_p² with integer k_p>0. Its two ordinates are ±i np/k_p³. Use the point at infinity at zero level. Denote these choices by ±P(p).

Theorem P. Say the pair is on the plane if Tr_K(κθ)=0. Let t=Tr_K(κ²θ), s=Tr_K(κ³θ)−e₁t. Duality now gives θP′(κ)=s+tκ, so N_K(s+tκ)=i²[p,q]². Write κ's centered conjugates as the same signed sums of Bᵢ=Rᵢ/4, and γᵢ=Bᵢ/Aᵢ. Simultaneous signs under the partition action give γ∈E. Thus m=4γpq has trace zero, v=16γ²pq and m²=vpq. The identity ((m)𝔡)²=(v)(Jp Jq)² shows m∈L and gives the integral square root ideal (m)𝔡/(Jp Jq) for v.

For trace-zero z,z′ write μ=z₁z′₂−z₂z′₁, so μ²=[z,z′]²/d by trace splitting. Expansion gives
4Lp=Tr(m²/q)=−μ(m,q)²/N(q),   4Lq=−μ(m,p)²/N(p).
Hence −ν Lp=k_p² with k_p=|[m,q]|/(2nq), and likewise for q. A rational square root of an integer is integral. The four signed squares give t=8r e₂(γ). Write m=ap+b′q, so 4γ=a/q+b′/p. Pure terms of e₂ vanish and its mixed term for γ is ab′ μ(p,q)²/(16r²). Thus t=−ε[m,p][m,q]/(2np nq), t²=4Lp Lq. The two 4L factors multiply to 4t².

Let Y₀=−(v₁−v₂)(v₁−v₃)(v₂−v₃)(p₂q₃−p₃q₂)/64. The trace pairing of (1,λ,λ²) with (1,p,q) gives Y₀=Lp Hq−Lq Hp, |Y₀|=i|[p,q]|. Put δ±=2s²+e₁st+λt²±2Y₀. Claim δ+=4Lp f′q and δ−=4Lq f′p for all t. Centering κ gives s′=s+e₁t/4=−8Σ Aᵢ Bᵢ³=−Tr(vm)/8 by the four signed cubes and Tr m=0. With A=Tr(vp), B=Tr(vq), U=Tr(v²p), V=Tr(v²q),
64s′²=Tr(vm)²=AV+BU−Tr(v)AB.
Indeed off-diagonal terms on the right sum to N(v)Σpᵢqᵢ. Combining diagonal terms gives Σmᵢ²(vᵢ−vⱼ)(vᵢ−vₖ) with j,k the other indices. Use Tr m=0. Substitute v=4(λ+x₀), b=a₂, t²=4Lp Lq to get s²+e₁st/2=Lp Hq+Lq Hp−2b Lp Lq, proving the claim.

For t≠0 the abscissae 2(s²±Y₀)/t²+e₁s/t are therefore x(q),x(p) respectively. For t=0 exactly one level is zero by distinct lines. If k_p=0 then p∈ℚw, m proportional to q, q proportional to v/f′ by m²=vpq, and x(q)=x₀. Thus the lifts are the identity and ±Q₀. For all t, k_p²q−k_q²p=±[p,q]w by the determinant identity. For t≠0, x(p)−x(q)=±i[p,q]/(k_p²k_q²)=−4Y₀/t². Given p and the plane there are at most two partner lines from Q₀±P(p), by the next equivalence.

Proposition 3.2. Signed converse. For any two distinct lines of square points in a common twist, and κ as above, compare
(i) the product is the assigned ω and the pair is on the plane,
(ii) vpq=m² for some m∈E of trace zero,
(iii) both levels are −ν times integer squares and signed lifts can be chosen to satisfy P(p)+P(q)=Q₀.
The three conditions are equivalent. In (ii), v forces the product. The elements AᵢRᵢ are the conjugates of one element by block exchange and its square is vpq, so it equals ±m with one global sign. Its trace is Tr_K(κθ). This proves (i), and the forward implication is in P. For finite levels the product of x+λ at x(p),x(q),x₀ is (f′m/t)². The square root equals β−αλ with α,β rational by trace zero. The two monic cubics N(X+λ)−(αX+β)² and (X−x(p))(X−x(q))(X−x₀) agree at −λ. Their difference has degree ≤2 so they agree identically, including tangencies. Negate the third ordinate. Conversely the three signed finite points summing to zero lie on a nonvertical line. Evaluating at −λ gives m=2k_p k_q(β−αλ)/f′ with trace zero. If p=cw then d N(p)=−c³i=ν np², so −ν ci=(np/c)². In (iii) q must lift to ±Q₀ and vpq=ci Lq (v/(2f′))². The scalar is a rational square and v/f′ has trace zero. Reverse the roles for the other zero branch.

Corollaries 3.1 and 3.3. Roster and descent. For the square levels, including zero, ordinary two-descent gives class −ν f′p modulo squares, since the zero branch gives class 1 by the preceding identity. The quotient of two such images has class pq. Thus n≥1 unordered roster pairs of the same nontrivial product in one fixed plane give 2n distinct cosets modulo doubling. The endpoints are disjoint by χ↦χω. Irreducibility excludes rational two-torsion, giving rank ≥log₂(2n). For a fixed model λ modulo ℤ, roster points having the required levels map injectively to C(ℚ) modulo sign by pencil injectivity including the single kernel line. For each κ of this model, the unordered distinct pairs on the plane are exactly those admitting the signed sum after integer translation of x, at most one partner per endpoint. The union across κ costs at most binom(number of such roster points,2). This makes no assertion about repeated labels or membership in a specified box.

## Real normals and a finite threshold

Let E be totally real. For 0<e≤1 and a numbering, a nonrational integral κ is a normal at Y≥1 if the absolute differences of κ_d,κ_c,κ_b from κₐ are strictly below A=1/(2Y), B=1/(Ye²), C=e²√D/(4Y), respectively. For levels use e=2^(1−j), j≥1 integral, e>.877D^(−3/16).

R1. Differences of v conjugates are below 4A(B+C), 4B(A+C), 4C(A+B) in some order by factoring the differences of Rᵢ². All are below Δ=(1.5√D+2/e²)/Y² since A≤B. Centered length is below √(2/3)Δ by summing three squared differences (for three real numbers of diameter Δ the sum is at most 2Δ²). If Y²≥(√2/8)D^(1/6)(1+4/(3e²√D)), then this length is below 4√3 D^(1/3). In particular Y≥.4205 D^(1/12)√(1+1.74D^(−1/8)) suffices for the allowed dyadics. The orthogonal projection of O off constants has covolume d₀=√(D/3). A shortest nonzero length a satisfies D≤a⁶/2 by the depressed cubic discriminant and a²≤2d₀/√3 by reducing a second basis vector. At radius ρ=4√3 D^(1/3), counting parallel rows gives at most (1+2ρa/d₀)(1+2ρ/a)<512 D^(1/6) projections. Equal projected v means integral difference, so this bounds the number of models modulo translation meeting the sufficient threshold. Each projected v is nonzero and represents an integral ideal square of positive norm. No individual bound on the number of planes per model is claimed.

Integral. Define ℓ=min(1/(2|κ_d−κₐ|), 1/(e²|κ_c−κₐ|), e²√D/(4|κ_b−κₐ|)). For each nonidentity ω let yω=max(1,max ℓ), over the stated level choices in its quartic. Any fixed positive lower cut on ℓ confines a difference lattice to a bounded box for finitely many scales and numberings. Thus the maximum exists and the normal test is exactly Y<yω on Y≥1. The six pair differences have product in absolute value i√D, bounded by AB(A+B)C(C+A)(C+B). At ℓ the bounds are weak but all three triangle bounds cannot be equalities together. Hence
i ℓ⁶ < (2+e²)e²(1+2/(e²√D))(1+4/(e⁴√D))D/256.
Expand the e² product as e²+2/√D+4/(e²√D)+8/(e⁴D), bounded by 1+2D^(−1/2)+5.21D^(−1/8)+13.53D^(−1/4). At D≥49 this gives yω<.695D^(1/6)<U=max(1,15D^(1/6)/16). Let H(Y) count products satisfying the normal test once each. Then Σ(yω−1)=∫₁ᵁ H(Y)dY including the no-normal convention.

Here are the precise conditional charging inputs. Put L₂=log₂D, x=D^(1/4), h the roster size. Planar classes of fixed ω with dyadic upper side Π each contain at most (N−1)/2 unordered pairs where N counts all plane lattice points in the box. Assume N>800Π²Y forces a normal at Y. At each Π there are ≤8(3L₂/16+1.19) classes, ΣΠ²≤4/3 over the scales. Assume every charged ordered pair is covered and each distinct ordered endpoint pair charged once. Thus N≤800Π² yω, and summing gives ordered cost ≤min(h,1600(L₂+7)yω) per ω. Write Ppl for total ordered planar charge, B₀=Σyω/h over nonidentity products, u=h/x. Grant
u<93.284+√(5.827((37632(L₂+7)+3(L₂+19)²/8)u+Ppl/x)).
Substitution and √(du)≤(d+u)/2 yield
u<230000(L₂+7)+(9/4)(L₂+19)²+9324(L₂+7)B₀.
For H(Y)≤C₀ h Y^(−δ) on [1,U], B₀≤1+C₀∫₁ᵁY^(−δ)dY. With absolute C₀ the resulting exponent up to logarithms is 1/4+max(1−δ,0)/6, below r=2294136875/8373141504 precisely for δ>δ*=1−6(r−1/4)=1194672085/1395523584. With an additive allowance A₀≥0 on H use the same integral majorant in the h bound and add at most 194√((L₂+7)A₀)D^(5/24) separately to h. Indeed the extra charge ≤1600(L₂+7)A₀U enters under the root before absorption and 5√(1600·15/16)<194. It need not be absorbed in the raw mean.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The dual pencil gives signed addition and distinct doubling classes. The level integral counts each nonidentity product once.

### CONDITIONAL inputs

Use the common roster, stated quartic correspondence, real dyadic restrictions and explicit charging inputs in their respective clauses.

### UNEXPLORED BRIDGE

Bound the number of products exceeding a level in one fixed cubic field.

### NEGATIVE REGISTER

A level with −νLp negative cannot lift. The rank inequality gives only a lower bound.

### DO-NOT-REDO

Do not infer the count of planes from the number of projected models.

~~~yaml
completion_record:
  version: 2
  proved: "The dual pencil gives signed addition and distinct doubling classes. The level integral counts each nonidentity product once."
  open_assumptions: "Use the common roster, stated quartic correspondence, real dyadic restrictions and explicit charging inputs in their respective clauses."
  hunches: "Bound the number of products exceeding a level in one fixed cubic field."
  refuted: "A level with −νLp negative cannot lift. The rank inequality gives only a lower bound."
  do_not_redo: "Do not infer the count of planes from the number of projected models."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Bound the number of products exceeding a level in one fixed cubic field."
  audit_needed: "Recheck character labels, the zero branch and multiplicities before changing the roster or the charges."
  next_attack: "Bound the number of products exceeding a level in one fixed cubic field."
  deliverables_sha256: {}
~~~

</details>
