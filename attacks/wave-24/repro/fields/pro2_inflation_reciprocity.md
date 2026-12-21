# Reciprocity, inflation and quadratic class ranks in a pro-2 tower

An unramified quadratic character b has an order-four lift exactly when its square cup vanishes. The arithmetic test evaluates a functional on **every square-ideal class**. Testing just b misses an obstruction even at rank one. The same functional on all quadratic polynomials gives the second central layer, including relations invisible on individual products.

## 1. LOAD-BEARING PROVED

The principal conclusions are the norm formula in II.1, trilinear symmetry in III.1, the inflation criterion in IV.4 and the two rank formulas in V.2 and VI.2. We use 1 for a trivial character in multiplicative notation and 0 after passing to bits. Real splitting is imposed until the narrow variant. The marked application in III.4 and its use in V.5 carry the explicit extra hypotheses stated there.

### I. Conventions and local construction

**I.1.** F is a number field of signature (r₁,r₂). Square classes multiply, the identity is 1, and signs and bits correspond by (−1)^e ↔ e in k=𝔽₂. In particular a matrix of signs is converted to bits before taking rank. Write rk_{2^j} A for the number of cyclic factors of the finite abelian 2-primary part with order divisible by 2^j. All valuations at finite primes are normalized to have value group ℤ.

Set U_v={d∈F_v^× : adjoining √d is unramified}, including split extensions. At a real place take the positive elements, at a complex place everything. For v finite write ε_d(v) for 0 or 1 according as d∈U_v is square or nonsquare. With the quadratic Hilbert symbol,
 (c,d)_v=(−1)^{v(c)ε_d(v)} for d∈U_v.
Indeed the nontrivial unramified quadratic character is valuation parity. U_v modulo squares has order 2 and has even valuation. Its orthogonal complement consists of the classes of even valuation. These rules include residue characteristic two, where arbitrary units need not belong to U_v. We use symmetry, bilinearity, nondegeneracy, the norm criterion, the projection formula (c,u)_w=(c,N_{w/v}u)_v for c in the base field, and global product 1 on global arguments. At a real place the symbol is negative exactly on two negative arguments.

Let S be the group of classes s∈F^×/F^{×2} having even finite valuations, with (s)=𝔞_s² for a chosen representative. S₊ is its totally positive subgroup. Let V consist of classes in U_v everywhere and V⁺ of those in U_v at every finite place. By quadratic class field theory V identifies with X=Hom(Cl(F),k) via a↦x_a, with ideal character χ_a(𝔭)=(−1)^{x_a(Frob_𝔭)}=(−1)^{ε_a(𝔭)}. Real places split in the ordinary tower. V⁺ identifies similarly with X⁺ for Cl⁺(F), allowing real places to become complex. Write r=dim X and r⁺=dim X⁺. The map s↦[𝔞_s] gives S onto Cl(F)[2], with kernel the units modulo squares (including torsion). Thus dim S=r+r₁+r₂. We use the cyclic local-global norm theorem and Hilbert 90. For a quadratic extension with involution τ, an element λ with Nλ=c² has form c μ/μ^τ=(c/Nμ)μ², locally or globally.

**I.2.** Take a,b∈V, b≠1, L=F(√b), τ its involution. Every s∈S is an exact norm from L. At inert primes valuation parity suffices, and the other places split or are complex. Choose ξ=x+y√b with Nξ=az², z≠0. For t∈F_v^× put
 A_v(t)=(F_v⊗_F L)[A,Z]/(A²−a, Z²−tξ).
All factors are retained. Call t admissible if every factor is unramified (split over ℝ). For global t put D_t=F(√a,√b,√(tξ)). The global algebra on these equations has eight geometric points. Each evaluation generates D_t, because the other conjugate under τ has square root ±tz√a/√(tξ). Grouping the points into orbits gives 8/[D_t:F] copies of D_t, and completion preserves this product.

If b splits, write ξ=(u,u′). Since uu′ has class a, admissibility means tu∈U_v. If v is inert with place w, a becomes square in L_w and the condition is tξ∈U_w. A generator d of U_w modulo squares has norm of class b, since (c,Nd)_v=(c,d)_w=(−1)^{v(c)} for every c∈F_v^×. Thus ξ or ξd has square norm locally and is a base scalar times a square. This gives existence. For two solutions their ratio defines an unramified quadratic algebra after the unramified extension L_w, hence already over F_v by transitivity and inheritance by subextensions. Conversely U_v becomes square over L_w. In both cases all solutions form a single coset t_v U_v and, at finite v,
 v(t_v) ≡ w(ξ) mod 2 for every w above v.
In the split case the two parities agree by the norm. We can take t_v=1 away from a finite set.

**I.3.** Define Λ(a,b)(s)=∏_v(t_v,s)_v on S. It is a character independent of the admissible choices by I.1. Replacing ξ by any other solution multiplies it by a base scalar times a square. The local cosets then change by that scalar modulo U_v, invisible globally by reciprocity. Changing representatives does not affect the construction. Set Λ(a,1)=1. For a=1 one may take ξ=1.

### II. Norm evaluation and reciprocity

**II.1.** For any σ∈L^× with Nσ=sw², w∈F^×, and any one prime 𝔓 above each 𝔭,
 Λ(a,b)(s)=∏_𝔭 χ_a(𝔭)^{v_𝔓(σ)}=χ_a(𝔞_s N𝔅),
 (σ)=(w)𝔞_s 𝒪_L · 𝔅^{1−τ}.
In a split completion write σ=(g,g′). The valuations of g,g′ have the same parity. The local product of symbols on L is
 (u,g)(u′,g′)=(u,g)(au,sg)=(a,s)(a,g)(u,s).
The first surviving factor equals 1. The second is the prime sign to the selected valuation at finite v, and 1 at infinity. The last equals (t_v,s). At an inert place w′, write d=t_v ξ. Then
 (ξ,σ)_{w′}=(t_v,s)_v (−1)^{ε_d(w′)v_{w′}(σ)}.
The norm on the two unramified square classes is injective by I.2, so ε_d(w′)=ε_a(v). Multiply over all places and use reciprocity in L. The ideal quotient by (w)𝔞_s 𝒪_L has norm one, hence zero inert exponents and opposite split exponents, giving 𝔅. Differences and sums of exponents agree modulo 2 and χ_a kills (w), proving the ideal formula. A second σ changes the parity product by a principal ideal and squares. For fixed σ,w two choices of 𝔅 differ by an invariant ideal, extended from F because L/F is unramified. For a unit s one gets an ambiguous class canonical modulo classes represented by invariant ideals. With Nσ=s, changing σ by μ/μ^τ merely changes 𝔅 by a principal ideal up to an invariant ideal.

**II.2.** Now permit a∈V⁺, still b∈V, b≠1. Choose η of norm in aF^{×2} as before. At finite primes the same coset, parity and local calculation apply. For any s∈S and σ as above,
 ∏_{v finite}(t_v,s)_v=∏_𝔭 χ_a(𝔭)^{v_𝔓(σ)} · ∏_{w′ real in L}(η,σ)_{w′}.
Indeed the real product above each real v is (a,s)(a,g)(u,s), using the split notation with η in place of ξ. For s∈S₊ this reduces to the sign of σ at either real place above v if a is negative there, and 1 otherwise. Only in this positive domain do we use the finite product as an invariant Λfin(a,b)(s). Rescaling η by h∈F^× changes the finite product by ∏_{v real}(h,s)_v, potentially nontrivial for other s.

**II.3.** Λ is symmetric bilinear in its two ordinary arguments, with values in Hom(S,{±1}). For independent a,b take the conic solution of I.2. Here y,z are nonzero. Interchanging a and b use ξ′=2(x+z√a), of norm 4by². Then
 ξξ′=(x+y√b+z√a)².
Over the completed biquadratic algebra, Z↦t(x+y√b+z√a)/Z identifies the twisted algebras, giving symmetry. Equal classes and the identity need no interchange. For fixed b,s use the same σ in II.1 to multiply the first arguments. For a∈V⁺ and b,c∈V nontrivial,
 Λfin(a,b)(c)=Λ(c,b)(a)=Λ(b,c)(a)=Λfin(a,c)(b).
For the first equality take σ of norm in cF^{×2}. The twists for (c,b) have the finite parities of σ and at real places the common sign of its two components. Their symbols against a are exactly the factors of II.2. Symmetry and exchange finish the identity.

### III. Consequences of the norm evaluation

**III.1.** For a∈V, Λ(a,a)(s)=χ_a(𝔞_s) since norms of ideals from F(√a) pair trivially with its defining character. Define T(a,b,c)=Λ(a,b)(c) for a,b,c∈V. It is symmetric trilinear. Indeed, with Nσ in cF^{×2}, II.1 for (a,b) on c is the parity product obtained by pairing the twists of (c,b) against a. This transposition and II.3 suffice, including trivial b. In particular T(a,a,c)=χ_a(𝔞_c). For b≠1 take σ=√b and use unramifiedness, then permute to get
 Λ(a,b)(−b)=Λ(a,b)(a)=χ_a(𝔞_b),
 Λ(a,b)(b)=χ_b(𝔞_a),   Λ(a,b)(−ab)=1,
 Λ(a,b)(−1)=χ_a(𝔞_b)χ_b(𝔞_a)=T(a,b,ab).

**III.2.** Let q_s(a,b)=Λ(a,b)(s). These symmetric bilinear forms multiply with s. Such a form is alternating exactly when [𝔞_s] is a square in Cl(F), by character separation. This includes all units. The diagonal Q(a)=T(a,a,a) is quadratic with polar form q_{−1}. In the expansion of Q(ab), each mixed term occurs three times and their product is q_{−1}(a,b). Hence Q restricts to a character on its polar radical.

The repeated coefficients of T pull back the pairing s↦[𝔞_s] to V, which need not map onto Cl(F)[2]. In rank three the distinct coefficient changes by repeated coefficients under basis change because the determinant is 1 over k. With more generators, other distinct coefficients can mix in. For example compare ℚ(√−5) with the imaginary quadratic field of discriminant −39. Both have r=1 and T trivial. In the former, the nonzero ordinary class is −1 and Λ(−1,−1) is nontrivial on 2, whereas the latter has cyclic class group of order four. Even the full abstract map Λ need not determine the 8-rank. At discriminants −39 and −95 the class groups are cyclic of orders four and eight respectively, both S have dimension two and both maps Λ vanish.

**III.3.** For b≠1, Λ(a,b) is trivial on all S iff some t∈F^× gives D_t everywhere unramified. In the idèles J form H=F^× J² ∏_v U_v, taking local products inside J. The quotient is discrete of exponent two since almost all U_v contain the units. By global quadratic reciprocity in its class field formulation, its characters are the products of symbols against global classes trivial on every U_v, exactly S by I.1. They separate points. The idèle of admissible t_v pairs trivially iff a global t lies in every indicated coset. By I.2 this tests D_t. Tests only on V can lose conditions.

For independent a,b the relative norm excludes tξ square or a times a square in L. Thus [D_t:F]=8. A lift of the change of sign of √b fixes √a and sends √(tξ) to tz√a/√(tξ), while the change of sign of √a can fix √(tξ). These involutions have product of order four. The group is dihedral, cyclic over F(√(ab)). For a=b nontrivial choose equal representatives. The lift of τ sends √(tξ) to tz√b/√(tξ). Its square is the central involution, giving C₄. For a square the degree may drop further.

**III.4.** Conditional marked cubic application. Let F=E be cubic. For a mark ω≠1 with class b, choose B_i²=b_i over the three embeddings with ∏B_i the positive rational square root of N b. The norm is a square by positivity and even valuations. Use the marked quartic K=ℚ⊕{∑u_i B_i : u∈E}, its four embeddings given by even sign changes. For χ with class a independent of b put Ξ=∏(x_i+y_i B_i) from I.2. Fix the following marking hypotheses.
- The signed squarefree m in the cosets (∏_{v|p}N_{E_v/ℚ_p}t_v)U_p at all finite rational p yields the nontrivial finite-unramified lift ψ_χ=mΞ modulo squares in K. Its common real sign is Sgn(χ,ω)=∏_v(t_v,−1)_v. For χ∈⟨ω⟩ the lift and sign are trivial. Set Sgn(χ,1)=1 without attaching a quartic.
- For the rank interpretation assume that for ω≠1 the ordinary 2-rank of K is r−1 exactly for a zero sign row (all signs +1).

Then Sgn=q_{−1}, so the sign equals T(a,b,ab), and Q is a character on the radical, with the stated conditional rank interpretation. If χ,ω are independent and Λ(a,b) vanishes on S, rescale (x,y,z) by the global t of III.3. For this solution choose all local multipliers 1. Then |m|=1 and −1 is excluded by U₂ in ℚ₂, so m=1. The real components of the rescaled ξ are positive, hence so are their averages x_i. The lift is totally positive and represented by the new Ξ. Its square root is a product of conjugate roots in the compositum of the conjugates of the everywhere unramified dihedral field. The raw multiplier before rescaling is not prescribed.

### IV. Central extensions and inflation

**IV.1.** Let Ω be the maximal pro-2 extension of F unramified at all finite places with all real places split. Let Γ be the absolute Galois group, G=Gal(Ω/F), P₂ the closed subgroup G²[G,G], P₃ the closed subgroup P₂²[P₂,G]. Then W=G/P₂ is dual to X via class field theory. Denote the quotient maps Γ→W by p and G→W by p_G. Put M_i=Ω^{P_i}. For a subgroup P_i the fixed field is taken in Ω. In particular M₂=F(√a : a∈V). These quotients are finite by finite generator rank, the open subgroup theorem for finitely generated pro-2 groups and P₃ containing the Frattini subgroup of P₂. G/P₃ is universal for central elementary abelian kernels with elementary abelian quotient, since P₂ maps into any such kernel.

Use continuous cohomology with trivial discrete coefficients k. The polynomial cohomology of an elementary abelian 2-group gives H²(W)=Sym²X. Represent any q=∑_{i≤j}d_{ij}x_i x_j by the normalized bilinear cocycle f(u,v)=∑d_{ij}x_i(u)x_j(v). Set W_q=k×W with product
 (z,u)(z′,v)=(z+z′+f(u,v),u+v).
The square is (f(u,u),0), where diagonal terms x_i² evaluate as x_i. A lift on Γ has form (φ,p) with dφ(g,h)=φ(g)+φ(h)+φ(gh)=f(p(g),p(h)). A lift need not be onto.

**IV.2.** For each q such a lift exists on Γ. At a finite place p factors through the procyclic unramified quotient with H² zero, at real places p vanishes and at complex places there is no obstruction. The local-global injection for the Brauer group, with H²(Γ,k) its 2-torsion via square roots, gives the global primitive. All primitives differ by quadratic characters. At a finite v subtract from φ the pullback of a local primitive on the unramified quotient. The difference is a character extending φ on inertia. Thus the local correcting characters agreeing with φ on inertia correspond to one coset t_v U_v. At real v cancel the whole restriction, and at complex v take the unique class. These choices have finite support since a lift has finite image. The inertia image in the central kernel is unaffected by conjugation.

Set Λ_q(s)=∏_v(t_v,s)_v on S. The cosets suffice, changes of global primitive disappear by reciprocity, and a normalized coboundary on W changes φ by a cochain zero on inertia. Adding primitives multiplies the local classes, giving a linear map Λ:Sym²X→S* in bits.

**IV.3.** For q=x_a x_b this gives exactly I.3. If b=1 both functionals are trivial. Otherwise restrict φ to Γ_L=ker x_b, using characters also for their pullbacks. This restriction is a character defined by some ξ∈L^×. For g outside Γ_L and h in it, the cochain equation gives
 φ(ghg⁻¹)=φ(h)+x_a(h),    φ(g²)=x_a(g).
Thus Nξ has class a or ab in F. The action of g on √ξ·g(√ξ), a square root of Nξ, has sign (−1)^{x_a(g)}, forcing class a. Inertia fixes both roots of a and b. On the two choices of the b-root the remaining characters are φ and φ+x_a on Γ_L, identical on inertia. Fixing all eight points after twisting is exactly cancellation by the character of t_v on inertia. This proves the identification even in dependent cases. In particular Λ_q=∏_{i≤j}Λ(a_i,a_j)^{d_{ij}}. The formula is on all sums.

**IV.4.** The three conditions Λ_q=1 on S, inflation p_G^*q=0 in H²(G), and existence of an everywhere unramified lift into W_q are equivalent. The idèle quotient in III.3 detects when the correcting idèle for φ can be replaced by one global scalar. That correction makes the lift unramified everywhere, so its finite 2-group image factors through G. Conversely a lift on G needs no corrections. The extension equation on G identifies this with vanishing of the inflated class. The absolute vanishing in IV.2 by itself gives no tower vanishing. In particular the cup image identifies with im Λ.

**Supplement beyond cup products.** The same construction gives an injection of H²(G) into S* by factoring a continuous normalized cocycle through a finite quotient (compactness and local constancy), using the same absolute primitive and inertia calculation, then factoring the resulting lift into the finite central extension through G.

### V. Tower order, subgroup ranks and counts

**V.1.** Write ρ=rank Λ. By IV.4 and the five-term sequence for P₂, transgression identifies (P₂/P₃)* with ker Λ. Indeed H¹(W)→H¹(G) is an isomorphism and G-invariance of a character of P₂ amounts to killing [P₂,G]. Thus
 dim P₂/P₃=r(r+1)/2−ρ,    [M₃:F]=2^{r+r(r+1)/2−ρ},
 ρ≤min(r(r+1)/2,r+r₁+r₂).
The maximal abelian unramified 2-extension of M₂ is stable over F and stays inside Ω by composition. Equivariant class field theory therefore gives P₂/P₃ as the coinvariants of Cl(M₂)/2 under W. For a minimal free pro-2 cover the upstairs H² vanishes, so the dual central layer upstairs is all Sym²X. Naturality identifies the downstairs dual with ker Λ therein. Hence the central relations modulo P₃ are the annihilator of ker Λ, the span of the forms q_s, with squares retained. This does not give a presentation in higher degrees. If P₂=P₃ then P₂=1 since the series terminates on every finite 2-group quotient.

**V.2.** For b∈V, b≠1, let M_b:X→S* take a to Λ(a,b) in bits, K_b=ker M_b. Then
 rk₂ Cl(L)=r−1+dim K_b=2r−1−rank M_b.
For H_b=ker(x_b:G→k), H¹(H_b) is the class-group dual of L. Indeed any everywhere unramified quadratic extension of L has closure over F obtained by composing it with its one conjugate. This is at most biquadratic over L and still unramified with the required real splitting. The permutation module sequence
 0 → k → k[G/H_b] → k → 0
uses the constant vector and augmentation. Its extension class is x_b by taking a coset basis vector as section. The long exact sequence and the induced-module isomorphism give
 H¹(G) → H¹(H_b) → H¹(G) → H²(G)
with restriction, corestriction and cup with x_b. Restriction has one-dimensional kernel and the cup kernel equals K_b by IV.4. This proves the formula. The lower endpoint r−1 requires K_b=0, the upper 2r−1 requires K_b=X, and conversely.

**V.3.** For b≠1 one has b∈K_b, meaning Λ(b,b)(s)=+1 for every s∈S, iff x_b lifts to a character onto ℤ/4, equivalently χ_b is a square of an order-four class character. Its square cup is the connecting class for reduction from ℤ/4. The linear diagonal map b↦Λ(b,b) therefore has kernel of dimension rk₄ Cl(F) including the trivial class, by decomposing the abelian group into cyclic factors. Hence ρ≥r−rk₄ Cl(F) and dim P₂/P₃≤r(r−1)/2+rk₄ Cl(F).

**V.4.** Count embedded Galois subfields of Ω over F. The following contributions are summed over the indicated objects, with empty sums zero.
- C₄ gives 2^{r−1} per b≠1 with Λ(b,b)=1.
- Dihedral order eight gives 2^{r−2} per unordered independent pair {a,b} with Λ(a,b)=1.
- Quaternion order eight gives 2^{r−2} per plane ⟨a,b⟩ with Λ(a,a)Λ(a,b)Λ(b,b)=1.

Here 1 denotes the trivial functional on S. For the count choose cocycles on the dual of the indicated line or plane, then pull back. Keep only that quotient and the central coordinate in the lifted representation. On the line the square class gives C₄. On a plane x_a x_b has square function nonzero at just one nonzero vector, giving the dihedral group and recovering the unordered factors. The sum x_a²+x_a x_b+x_b² has square function nonzero at all three, hence is intrinsic to the plane and gives the quaternion group. Conversely each listed group has this central quotient and square law. A lift onto the elementary quotient surjects after this projection, since a proper image would split the nonzero extension. When lifts exist there are 2^r by translation by X. Two projected kernels coincide iff their difference vanishes on the kernel of the indicated elementary quotient. Necessity follows by equality of the two central characters there and sufficiency by a central automorphism. Divide by the size of the indicated character span.

For fixed L, there are 2^{r−1}−1 biquadratic-over-F choices of a quadratic extension of L and ε·2^{r−1} cyclic choices, where ε indicates b∈K_b. Each nonnormal one has dihedral closure since its two conjugates form a biquadratic extension over L and the involution exchanges them. The subgroup over L is a reflection-containing four-group, selecting b as one factor. Conversely each such dihedral closure contributes two conjugate nonnormal choices. With k_b=dim K_b the total becomes
 2^{r−1}−1+ε·2^{r−1}+2·2^{r−2}(2^{k_b}−1−ε)=2^{r−1+k_b}−1.
For r=1 the last contribution is empty.

**V.5.** For fixed b≠1 let c_b(s) be the class in Cl(F)/2 of ∏𝔭^{v_𝔓(σ)}, with one prime chosen above each 𝔭 as in II.1. This is [𝔞_s N𝔅] modulo squares. The character pairing proves independence and multiplicativity, and identifies c_b with the transpose of M_b. Thus rk₂ Cl(L)=2r−1−dim im c_b. For a cubic base the same formula applies to the marked sextic L, with ρ≤r+2 for mixed and ρ≤r+3 for totally real signature. Under III.4 the sign row at ω kills K_b, since Sgn(χ,ω)=Λ(a,b)(ab). Outside the radical this sharpens the upper bound to 2r−2. These identities use the base rank r as input.

### VI. Real places allowed to complexify

**VI.1.** Take Ω⁺ maximal pro-2 unramified at finite primes only, G⁺ its group, W⁺ its elementary quotient with dual X⁺. Write c_v∈W⁺ for the image of real conjugation, so x_a(c_v) is the bit of the sign of a. Let R⊂Sym²X⁺ be cut out by f(c_v,c_v)=0 for every real v. For q outside R, absolute inflation is nonzero on some order-two real decomposition group. For q in R, absolute inflation vanishes by the local argument of IV.2, since restriction to each real group is now zero as a class. Choose a primitive and correct inertia at finite places only. The resulting linear map
 Λ⁺: R → (S₊)*,   Λ⁺_q(s)=∏_{v finite}(t_v,s)_v
has kernel equal to the full kernel of inflation to H²(G⁺). Indeed the character group of the correcting idèle quotient now annihilates arbitrary archimedean factors, so consists of exactly S₊. This also kills the effect of changing the global primitive. Apply the same global correction and factorization as in IV.4. Real obstruction and positive domain are separate conditions.

**VI.2.** For x_a x_b the real test says a,b are nowhere simultaneously negative. With b≠1 and this test satisfied, the norm construction is available, since at a complexifying place a is positive. For s∈S₊ a norm preimage σ likewise exists. The finite product agrees with twisting the eight-point algebra at finite places by IV.3. The valuation formula of II.1 must be multiplied by one sign of σ above each real place where a is negative and b is positive. Indeed at split real places this is II.2, and complex places of L contribute 1. If a or b is trivial the product obstruction is trivial.

For b∈V⁺ nontrivial let K⁺_b consist of a∈V⁺ satisfying both the real test and Λ⁺_{x_a x_b}=1 on S₊. It is a subspace, the kernel of the cup map. The index-two argument with no splitting condition at real places gives
 rk₂ Cl⁺(F(√b))=r⁺−1+dim K⁺_b.
The normal closure stays unramified at finite primes even if L has fewer real places. The five-term argument also gives
 dim P₂(G⁺)/P₃(G⁺)=r⁺(r⁺+1)/2−δ−rank Λ⁺,
 δ=rank(q↦(f(c_v,c_v))_{v real}).
This layer is the coinvariant quotient of Cl⁺(M₂⁺)/2 for M₂⁺=F(√a:a∈V⁺). Its dimension plus r⁺ is the base-two logarithm of the second quotient order.

**VI.3.** For every q, ∑_{v real} f(c_v,c_v)=0 by reciprocity on each product, since finite symbols are trivial. In particular the sign vectors from V⁺ are totally isotropic for the coordinate dot product, with kernel V. Thus 2(r⁺−r)≤r₁. The c_v span the annihilator of V. Evaluations at at most three distinct nonzero points are independent. Independent points are separated by linear functions (squares), while for a plane the functions x,y,xy give rows (1,0,0),(0,1,0),(1,1,1). Hence when there are at most three distinct nonzero values their number is δ and each occurs evenly often. This includes r⁺−r≤2. Thus δ≤1 for fields of degree two or three, δ≤2 for degree four, and δ=3 requires at least six real places (also by isotropy if r⁺−r≥3).

For r⁺=2 and δ≥2 two real involutions generate modulo the Frattini subgroup, hence generate G⁺. Their product generates a normal procyclic rotation subgroup inverted by each. This gives a four-group, a finite dihedral group or the infinite pro-2 dihedral group, with central layer of dimension at most one. If δ=3 a third real involution lies in the rotation generator coset, whose elements are odd powers in the procyclic sense. This forces rotations of order two, giving the four-group. An infinite rotation subgroup would in any event give an everywhere finite-unramified abelian ℤ₂ extension over the quadratic fixed field, contrary to finiteness of its narrow class group.

## 2. CONDITIONAL / PARTIAL / NUMERIC

The marking hypotheses are the only input for the passage to the signed quartic in III.4. The rank in V.2 is for the quadratic extension of F, hence a sextic when F is cubic. It does not replace the separate rank formula for a quartic. All bounds involving r use the rank of the base as input.

### Reproducing the finite checks

Use Python 3.10 or later and PARI/GP 2.17.4. Run the following in this directory with gp on PATH, or append the option --gp and its absolute path to the Python invocation.

~~~sh
python3 -B -O check_pro2_inflation_reciprocity.py > observed.txt
diff -u pro2_inflation_reciprocity.expected.txt observed.txt
~~~

The [checker](check_pro2_inflation_reciprocity.py) rejects missing arithmetic output, diagnostics and incomplete certificates. Its Python portion enumerates reduced primitive positive binary forms, checks the full and projected shear, and computes the output change and the kernel on a binary plane. In GP, bnfinit with flag 1 and bnfcertify certify the class and unit data used for ranks and unit images. A norm solver supplies witnesses only. Their relative norms are checked exactly. Each selected-prime product uses II.1, with agreement of split parities checked explicitly.

For a mixed cubic, representatives of S come from −1, a fundamental unit, and generators of the order powers of even-order ideal generators. Indeed the half-order ideals form a basis of the 2-torsion. Filter by real sign, nonsquareness and relative discriminant one. Test the radical on every surviving ordinary class by III.1. The first two rows use the diagonal formula. The next four use a fundamental unit in the final slot. The radical condition makes the choice of its sign immaterial. For the quartic, the four even sign choices for the sum of square roots of b have polynomial

    X⁴ − 2Tr(b)X² − 8√N(b)X + 2Tr(b²) − Tr(b)².

Check irreducibility and field isomorphism with the listed model. The two free generator norms determine the entire norm image since the only torsion is ±1 and both have norm +1. The last field calculation checks three index-two ranks and the elementary compositum. These finite tests establish the displayed examples. The cohomology and reciprocity arguments above are separate proofs.

## 3. HUNCHES & UNEXPLORED BRIDGES

One might try to recover more of the central relations from ranks at each mark by adding a few labelled evaluations. Any such reconstruction must distinguish common changes of output coordinates. A marked-field estimate would also need uniform control of the base rank and the counting multiplicities.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### Diagonal test

For discriminants −20 and −39 the reduced primitive forms are respectively (1,0,5), (2,2,3) and (1,1,10), (2,±1,5), (3,3,4). The inverse pair in the latter gives order four. Both ordinary ranks are one, the polar radical is the whole space, and Q=+1 on the nonidentity mark. At −20 the mark −1 has trivial ideal, whereas testing 2 gives −1 from the nonprincipal prime above 2. The class group C₂ has no order-four quotient. At −39 the quadratic character of C₄ kills its 2-torsion and lifts. Thus Q=−1 rules out a lift, but Q=+1 does not certify one. The proposed special case S=V is empty by I.1 since r₁+r₂>0.

### VII.1. A dependent tensor and the ideal ambiguity

For F=ℚ(√−195), a=b=5, ξ=5+2√5 and t=1, Nξ=5. The extension L has discriminant 38025 and 5 is nonsquare in F. The norm excludes ξ square in L. The field D₁ therefore has degree four, while the algebra has dimension eight. For s=σ=w=1 take the unit ideal or the extension of (7,y) where y²−y+49=0. This extended ideal is invariant and nonprincipal, as the class-group computation confirms. The two choices have the same (1−τ) power. Preserve the quotient by classes represented by invariant ideals.

### VII.2. A common Q with different unit images

For y³+3y²+14y+33=0 take b₁=y²+y+12 and b₂=−2y²−11y−15. Both are radical and Q=−1. In the quartic models w⁴−2w³+3w²+w−4 and w⁴−w³+5w−4 the first has a negative-norm unit w−1, while all units in the second have positive norm. These unit images answer a different question from the order-four test.

### VII.3. Mixed rank three

The four cubic discriminants −1333643, −1530104, −1592155 and −1762103 each admit a radical b with Λ(a,b)(ε)=−1 on a fundamental unit. The four marked quartics have only positive unit norms. In the checker each mixed call gives the cubic polynomial, b, a, the quartic polynomial and the minimum generator norm in that order. These four counterexamples disprove the proposed sufficient condition. They do not settle an analogous rank-two conjecture or certify a population count.

### VII.4. Full versus projected kernels

For every x∈X the central shear (z,u)↦(z+x(u),u) is an automorphism of W_q. Thus all twists of the full map have identical kernel. In ℚ(y), y²=−165, label products of (−1,2−y,2,3) by successive low bits. The unramified nonzero labels are 1,6,7,8,9,14,15. For labels 6 and 14 the pairing vanishes on all four generators of S. The twist 1 lies outside their span. Its restriction to the kernel of the two projected characters is nonzero, so the projected kernels differ by V.4.

### VII.5. Identity mark

For b=1 the narrow test kernel is all V⁺. Over ℚ(√15) the narrow rank is 2. Adjoining √1 leaves the field unchanged while the putative right side is 3. The permutation sequence used in V.2 requires index two.

### VII.6. Missing addition and missing coordinates

In three binary coordinates the sum of the three pairwise products has zero set {0,1,2,4}. This set omits 1 XOR 2. Its size and the one-dimensional span of output values cannot certify closure. Even with linear maps, postcomposition by the same invertible transformation on S* preserves every rank. Swapping two output coordinates can change the value on a specified basis vector.

### VII.7. A missing central relation

Over ℚ(√−30) take x,y from −3,5 respectively. The class group is C₂². These classes and their product represented by 2 are distinct and unramified. A basis for S is (−3,5,−1). For independence, a rational product would have to be a rational square or −30 times a rational square, which the valuations and signs exclude for the seven nonempty products. In this order the bit rows for x²,xy,y² are (0,1,0), (1,1,0), (1,0,0). All six distinct nonzero products have nonzero image, but the sum of these three rows vanishes. The unique nonzero kernel class is x²+xy+y². Each intermediate rank is one and the class group over the elementary compositum is C₂. The order calculation already needs this relation before the quaternion count.

## 5. DO-NOT-REDO AND KILL CRITERIA

Reject a lift inferred from the diagonal value at one argument. For the full functional preserve all places and distinguish S from S₊. Keep squares when forming the relation matrix. Reject a count that identifies the full map with its projection, an identity mark in the index-two argument, or an assertion of closure based only on size. Check a claimed norm witness before using its valuations.

~~~yaml
completion_record:
  version: 2
  proved: "Norm evaluation, symmetric restriction, inflation, second quotient and nontrivial mark rank formulas."
  open_assumptions: "The signed cubic application uses explicit marking and rank inputs."
  hunches: "Additional labelled measurements might permit partial reconstruction."
  refuted: "A single diagonal value, a full-kernel count and products alone each lose information."
  do_not_redo: "Keep the positive domain and real obstructions separate."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "A common linear obstruction handles ordinary and narrow calculations."
  audit_needed: "Verify the intended class convention and local normalizations for each application."
  next_attack: "Control the base rank and the arithmetic realization of marked fibres."
~~~
