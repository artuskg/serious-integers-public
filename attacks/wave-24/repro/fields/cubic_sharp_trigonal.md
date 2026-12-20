# Sharp trigonal bounds for cubic two-torsion

Let E be a cubic field, h the size of its ordinary class group killed by two and h⁺ the corresponding narrow size. Choose any nontrivial ordinary quadratic character ω. Its marked quartic field K has the same signed discriminant. In both cubic signatures,

$$
h \leq \min(4h_K, 2h_K^+), \qquad h_K^+=h^+/2.
$$

Both inequalities are equalities for every mark of the two examples in III.1. The factor two fails for the ordinary quartic class group. More precisely, the narrow quadratic characters on K form the quotient of those on E by the specified mark. Multiplication along the edges of the four vertices gives the inverse map. This explains which part of the ordinary group the comparison counts. There is no bound here on the size of the quartic groups themselves.

The proof of the comparison occupies I–II. Section III gives exact certificates and counterexamples. Section IV supplies independent proofs for the different and the congruence, then identifies the marks giving h_K=h/2 by an alternating pairing. The comparison does not assume that pairing. Section V describes the [standalone exact checks](check_cubic_trigonal_sharp.py).

## I. Fields, labels and representatives

Use maximal orders throughout. For a number field F let d_F be its signed discriminant and 𝔡_F its different. Write V(F) for the multiplicative group of square classes σ in F× for which adjoining √σ is unramified at all finite primes, including split algebras and the identity. At a real place a negative class becomes complex. Write X(F) for the subgroup positive at every real place. Class field theory and quadratic extensions identify V(F) with Hom(Cl⁺(F),{±1}) and X(F) with Hom(Cl(F),{±1}). The superscript + means narrow. Their sizes are the orders of the respective subgroups killed by 2, by finite abelian duality. Do not identify a character with its restriction to that subgroup. For a real quadratic form signature means positive index minus negative index.

Use ideal and trace duality, the ordinary square class of the different (also proved independently in IV.1), the class field dictionary above, local Hilbert symbols and reciprocity for quaternion algebras, local-global isotropy over the rationals, the conductor-discriminant formula for permutation representations and the characteristic-vector congruence stated in II.5. All traces and norms to the rationals are field traces and norms. Use normalized prime valuations and positive absolute ideal norms.

### I.1 Fixing a mark

Let E be cubic of signature (3,0) or (1,1), d=d_E, D=|d|. Put X=X(E), X⁺=V(E), h=|X|, h⁺=|X⁺|. For χ write aχ for a representative of its square class. Fix a nonidentity ordinary ω in X, a=aω, and one marking as follows. Number the three embeddings and choose B_i²=a_i with product r=√N_E(a)>0 rational. Indeed the finite valuations are even and the norm is positive. Set

> K=K_ω=ℚ(B₁+B₂+B₃),   L=E(√a),   θ_z=Σ z_i B_i   (z∈E).

Put h_K=|X(K)|, h_K⁺=|V(K)|. A pair consists of nonzero trace-zero p,q∈E with pq=c²a. Fix N_E(c)>0 and put θ(p,q)=θ_c, A_i=c_i B_i. Scaling c by −1 negates the sum. Compare every pair in the same K with the same B_i.

### I.2 Vertex and edge fields

The four vertices are the even sign vectors ε=(+++),(+−−),(−+−),(−−+), acting on the three summands. Here is the field justification. The quadratic field of a rational nonsquare ramifies at some finite prime. An odd local degree above that prime prevents disappearance of that ramification in E, by the tower law. Over the normal closure of E a class in E can become square only if it was square or, in the nonnormal case, in the rational discriminant class, since the closure is E(√d). Thus none of the three conjugate classes of a becomes trivial there. Their product is square, hence their rank is two. All four even changes of signs occur over the closure. The permutation quotient is cyclic of order three or the full group on three letters, so on the vertices the action is the alternating or symmetric group on four letters. The vertex stabilizer fixes θ_z for all z. For z≠0, equality between two sums would equate two conjugates of az², which cannot be rational by the rational nonsquare observation. A zero would force all conjugates to vanish. The sign columns are independent of one another and orthogonal to the constants. Thus z↦θ_z identifies E linearly with the trace-zero subspace of K.

The three partitions into complementary edges give E. The six edges give L since the common signed coordinate of the two endpoints specifies one embedding of E and a root of a. Over characteristic zero the permutation module on edges plus a trivial summand equals that on vertices plus that on partitions. Complementary sums give the three partitions and differences give the nonconstant part of the vertex module. Taking local conductors yields |d_K|D=|d_L|=D², also at wild primes. At infinity all four vertices are real in the real cubic case. In the mixed case the real coordinate has real square root and conjugation interchanges the other two with equal signs, fixing two vertices. Thus K has signature (4,0) or (2,1) respectively, and d_K=d.

### I.3 One system of representatives

For δ∈E×, a roster on Y⊆X⁺ chooses nonzero trace-zero pχ in δaχ E×² for each χ∈Y. When Y is closed under multiplication by ω, use the pairs of labels {χ,χω}. Their products are in a E×². Write θχ for their pair elements and θ₀ for the orbit of the identity. We also allow a single pair in each chosen orbit. The normalized output ψχ, when defined, is the class of s t θχ/θ₀ from II.2, with signs and squarefree integers chosen separately for each pair. The roster needed in each step must be specified. In particular an ordinary mark ω is always required even when χ ranges over X⁺.

## II. The sharp comparison and the character quotient

### II.1 A common splitting at every finite prime

For a rational prime ℓ take M the algebraic maximal unramified extension of ℚ_ℓ. It is henselian with algebraically closed residue field. Write F_M=F⊗_ℚ M. Each completion breaks into f factors of degree e over M, using residue degree f and ramification index e. An element is a square in all these factors precisely when its local quadratic algebra splits or is unramified. Take b²=a in E_M and choose its norm r by changing b to −b if needed. This choice determines one M-algebra isomorphism, independent of the pair,

> K_M ≅ M × E_M,    θ_z ↦ (Tr(zb), 2zb−Tr(zb)).

Indeed over a splitting field the first sum corresponds to the signs of b relative to B, of even parity, and the other sums flip the two signs complementary to an index. These labels are equivariant over M.

For a pair put T=Tr(cb), U=2cb−T and y=cb/p. Thus q=py², cb=py. For {i,j,k}={1,2,3}, the two trace equations give

> T U_i = (p_i y_i)²−(p_j y_j+p_k y_k)² = p_j p_k (y_j−y_k)².

All factors are nonzero. For an integral field generator α with polynomial f, w_i=(y_j−y_k)/(α_j−α_k) descends to the i-th factor, since interchanging j,k preserves it. As (α_j−α_k)²=disc(f)/f′(α_i)², in that factor

> T U_i = (N_E(p) disc(f)/p_i) (w_i/f′(α_i))².                 (1)

An integral power basis for the full order is unnecessary.

### II.2 Theorem 2.3 · the unique rational correction

For two pairs with the same marking impose

> (H)  p̃/p belongs to V(E) modulo squares.

For ρ=θ(p̃,q̃)/θ(p,q) there is a unique sign s and unique positive squarefree integer t such that stρ belongs to V(K) modulo squares.

Proof. Divide (1) using the same b and α. Both p̃/p and its norm are squares over the unramified base. Thus ρ_Tρ_U is square in E_M, where subscripts denote the components. Every component has the square class of ρ_T. Frobenius acting semilinearly on K_M preserves dimensions of simple factors and fixes ρ. If it moves the first idempotent, its image also has factor M. The class of ρ_T in M itself is therefore fixed. It is this square class that must be fixed. The element in the first component can move.

At odd ℓ all M-units are squares by lifting. At 2 remove the multiplicative residue lift of a unit, itself a square. On 1+2z the map to z modulo 2 is additive under multiplication and its kernel is the squares there because 1+4κ=(1+2u)² is equivalent to u²+u=κ, solvable by separable lifting. Conversely a square congruent to 1 has root congruent to 1. The fixed residue classes for Frobenius are 0 and 1, represented on the unit side by 1 and −1. Hence there is a unique correcting representative c_ℓ in {1,ℓ} for odd ℓ or {±1,±2} for 2 with c_ℓρ square in K_M. It is 1 outside 2 and finitely many primes. This unit argument occurs in M itself.

Put t=∏_{v_ℓ(c_ℓ)=1}ℓ, t₀ its odd part and s=sgn(c₂)(−1)^((t₀−1)/2). At odd ℓ, st/c_ℓ is a unit. At 2 it is 1 modulo 4. These ratios are squares over M. For uniqueness each ℓ has a prime in K of e=1 by the distinguished M factor. A rational correcting quotient in V(K) therefore has even valuation at every ℓ. The remaining class −1 is ramified at such a prime above 2. This proves uniqueness. Neither the bare ratio nor omission of (H) is part of the conclusion.

### II.3 Signs, invariance and separation

In the complex embeddings the product of two vertex values differing at j,k is p_j p_k (y_j−y_k)² with y_i=ε_i A_i/p_i for the first vertex. For real E this product has sign sgn(N(p)p_i). Since trace-zero p has mixed signs, two vertices are positive and two negative. For mixed E take coordinate 1 real. At either real vertex y₂,y₃ are distinct complex conjugates, and p₂p₃>0. Their squared difference is negative. Hence the two real values are opposite. For two pairs whose first entries have the same real signs, the ratio has uniform real sign, including after rational correction.

**Invariance.** Pairs in the same two individual square classes have the same θ modulo ℚ×K×², allowing interchange. For a base pair take quadratic homogeneous parametrizations Y,Y′ of the smooth conics Tr(pY²)=0 and Tr(qY′²)=0 over ℚ, normalized to take value 1 at chosen rational vectors. Such maps come by lines through [1], with no base points. In the three embeddings multiply the entries of Y by chosen square roots of p_i and those of Y′ by roots of q_i, choosing their products A_i. Each triple parametrizes Σx_i²=0. Over ℂ each triple is

> (u²−v², i(u²+v²),2uv)

after an invertible linear substitution in the two parameters, since parametrizations differ by a projective change and a constant absorbed by a square root. The dot product is −2(uv′−vu′)². Before correction of the sign it is θ_{cYY′}. The square of the bilinear bracket has coefficients in K by interpolation. In rational bases beginning with the two base vectors let the bracket coefficients be A,B,C,F, A≠0. Its square determines A², 2AB, 2AC, 2(AF+BC). Thus the bracket divided by A has coefficients in K. Evaluation gives θ_c times a square in K. The omitted rational scalings of lifts and the positive-norm convention only change a rational factor. Every element in the desired class with trace zero arises in this way.

**Separation.** Distinct orbits have distinct corrected outputs. Use the edge identity in II.8 below, which depends only on the marked field and the two trace equations. In L the edge image of an output is aχ modulo squares, by the square norm in II.5(a). The kernel of restriction from E to L on square classes is exactly {1,a}, by squaring u+v√a. This proves separation independently of the converse or group count.

### II.4 Theorem 3.1 · sharp upper bounds

Suppose h≥2, ω≠1 and one common δ supplies the ordinary roster. Then

> h ≤ 2|Ψ_K| ≤ min(4 h_K, 2 h_K⁺),

where Ψ_K consists of the uniform real-sign classes in V(K). Indeed the involution χ↦χω is free. Map its h/2 orbits to ψχ relative to one base. They satisfy (H), have uniform sign by II.3, and are distinct by separation. The base gives 1. The totally positive subgroup has order h_K. Totally negative classes are empty or one coset. If h=4h_K both cosets occur and are exhausted. Existence of the roster is supplied below. A majorant B for the relevant marked quartics thus gives max(1,4B) for h, allowing h=1. No prescribed constants for higher degrees or other torsion orders are inferred. Section III.1 proves sharpness.

### II.5 Lemma 3.6 · trace signatures at all primes

For every number field F and σ∈V(F), (a) N_F(σ) is a rational square. (b) If (β)𝔡_F=I² as fractional ideals, then the signatures of Tr_F(βx²) and Tr_F(βσx²) agree modulo 8. Equivalently the sum of signs of β at real places where σ is negative is divisible by four.

For (a), even valuations leave ± a rational square. Locally at 2 one can write σ=g²(1+4κ) with κ integral, since an unramified quadratic field is obtained by lifting a separable irreducible residue polynomial X²+X−κ and the split case permits κ=0. The norm of 1+4κ is 1 modulo 4 by a determinant on the full integral lattice. The negative sign is impossible. In particular σ is negative at evenly many real places.

For (b) write (σ)=𝔟². The trace lattices on I⁻¹ and (I𝔟)⁻¹ with these coefficients are integral unimodular by trace duality. A characteristic vector w of such a pairing B satisfies B(x,x)≡B(x,w) mod 2 for all x, and B(w,w)≡sig(B) mod 8. One can use the 2-adic completion since unimodularity gives a unique characteristic class modulo 2, lifting it to the lattice suffices, and adding 2z changes the norm by 4(B(w,z)+B(z,z)), divisible by 8. Transport the second completed lattice onto the first by multiplication by g. Its pairing becomes B+4B(κ·,·), so the signature change is 4Tr(βκw²) modulo 8.

Here is the local calculation even at wildly ramified dyadic places. On a factor write I⁻¹=cO, β₀=βc² a generator of the inverse different, w=cw′. With uniformizer π and e=v(2), the pairing Tr(β₀xy) mod 2 has annihilator π^{e−n}O for πⁿO. The functional L(x)=Tr(β₀x²)=Tr(β₀xw′) mod 2 vanishes for v(x)≥⌈e/2⌉, so v(w′)≥⌊e/2⌋. For odd e equality holds because on π^{(e−1)/2}O the functional is a nonzero residue linear functional on squares by trace duality, and squaring permutes the residue field. Thus κ↦Tr(β₀κw′²) mod 2 vanishes for even e and is nonzero for odd e. It kills b²+b for every b∈O by the characteristic identity at bw′. Those b²+b comprise the preimage of the trace-zero hyperplane of the residue field over the two-element field, by separable lifting. They are precisely the κ with 1+4κ square. Indeed, if y²=1+4κ then (y−1)/2 solves a monic integral equation. The nonzero functional is therefore the residue trace. If ψ is the unramified ideal character for σ, the global sign of the correction is

> (−1)^Tr(βκw²) = ∏_{𝔭 over 2} ψ(𝔭)^{e_𝔭} = ψ((2)) = 1

since 2 is totally positive. This proves (b). A complex pair contributes zero signature. No restriction on the different exponents was made.

### II.6 A simultaneous narrow roster and a fractional square

There exists a δ with (δ)𝔡_E an ideal square, by the ordinary square-class input in I. We show it can supply the full narrow roster. For β=δaχ the trace pairing on the inverse square-root ideal is unimodular. In dimension three, if indefinite it has a nonzero rational isotropic vector. At odd primes the reduction has a nonsingular nonzero zero and lifts. The ternary quaternion obstruction vanishes at infinity, hence also at 2 by reciprocity, giving rational isotropy. Thus some βx² is nonzero trace-zero. A complex place suffices for indefiniteness, and with one real place II.5(a) gives X⁺=X.

For real E let r₀=log₂ h, r₊=log₂ h⁺. The square-ideal classes S={z modulo squares : (z) is square} have dimension 3+r₀ by units and ideal classes. If the unit signs have rank u, the kernel of Cl⁺→Cl is the group of sign vectors modulo unit signs, of dimension 3−u, killed by two. The positive part of S maps onto Cl⁺[2] modulo that kernel by sending (z)=J² to [J] modulo the kernel. The kernel of this latter map consists of positive units modulo squares, of dimension 3−u. Thus the positive part has dimension r₊. The signs of S have dimension 3−(r₊−r₀). Signs of X⁺ form a subspace of dimension r₊−r₀ orthogonal to the signs of S by reciprocity since finite pairings vanish because the first argument is unramified and the second has even valuations. In particular this subspace is self-orthogonal and has dimension at most one.

If the sign subspace of X⁺ is zero we may adjust δ by S to have mixed signs since S has all signatures. Otherwise the sole nonzero vector has weight two. By II.5(b) δ has opposite signs in those two places and remains mixed after either permitted sign change. Thus one δ supplies every class in both cases. This proves (N), existence of a common narrow roster. For an individual δ with (δ)𝔡_E square, use mixed signs when E is real and h⁺=h.

Fix a base pair p₀,q₀ in δ and δa modulo squares. There is a positive rational m with (mθ₀)𝔡_K a fractional square. Indeed (p₀)𝔡_E is a fractional square, so N_E(p₀)disc(f) has even valuations since disc(f)=d[O_E:ℤ[α]]². Formula (1) gives v_i(U)+d_i≡e_i v_M(T) mod 2 on each factor, where d_i is the local different exponent. Unramified base change preserves the different and normalized valuations. The distinguished factor has d_i=0 and e_i=1. Multiply by the product of primes with v_M(T) odd. There are only finitely many by the support of θ₀. Integrality of the points is not required.

### II.7 Theorem 3.7 and Corollary 3.8 · the inverse and the count

With this base pair, call σ∈V(K) indefinite when qσ(x)=Tr_K(σθ₀x²) is indefinite. Let X⁺_δ consist of χ∈X⁺ for which δaχ and δaχω both admit nonzero trace-zero elements. The corrected outputs identify its ω-orbits bijectively with the indefinite classes. Moreover, for every nonidentity ordinary mark,

> h_K⁺=h⁺/2.

Here are the details. On the trace-zero plane in E take the binary quadratic

> g_u(X)=Σ_i u_i X_j X_k = N(X)Tr(u/X),  {i,j,k}={1,2,3}.

It is rational and linear in u. In coordinates X₁,X₂ with X₃=−X₁−X₂ the coefficients are −u₂,u₃−u₁−u₂,−u₁, so u↦g_u is invertible. For u=az² the discriminant Tr(u)²−4Σ_{i<j}u_i u_j is N_K(θ_z) by expansion of the four sums. In a rational plane basis v,v′ it picks up the square of μ=v₁v′₂−v₂v′₁. The embedding determinant of (1,v,v′) is 3μ, so μ² is d times a rational square, with sign included. For u=p₀q₀ the two rational lines of p₀,q₀ are zeros. They are distinct since otherwise a would be rational modulo squares. Thus d N_K(θ₀) is a nonzero rational square.

The determinant of qσ modulo squares is d N_K(σθ₀), hence square by II.5(a). After diagonalization and scaling it has the form ⟨1,−b,−c,bc⟩ up to coordinate squares, a quaternion norm. The scaled form m qσ has a unimodular lattice by II.6 and even valuations of σ. Reduction and lifting give isotropy at all odd primes, and indefiniteness gives it at infinity. The quaternion product formula and local-global isotropy then give a nonzero rational x with qσ(x)=0.

Write θ′=σθ₀x²=θ_z by trace zero. Then d N_K(θ′) is square and nonzero. The form g_{az²} has two distinct rational zero lines including a possible root at infinity. Choose representatives p′,q′. The form g_{p′q′} vanishes on the same two lines since Tr(p′)=Tr(q′)=0. The two forms are proportional over ℚ, so by invertibility and rescaling one input, p′q′=az². The marked sum is ±θ′.

For this pair versus the base, ρ=±σx². Thus ρ_Tρ_U is square at every ℓ over E_M, even with the possible common minus sign. Dividing (1) shows that p′/(νp₀) is square in E_M at every ℓ with one global ν=N_E(p′/p₀)∈ℚ×. Replace the pair by p″=p′/ν, q″=νq′. Its product is unchanged and p″/p₀ represents some χ∈X⁺. The second class is δaχω. By II.3 the representative choices change the pair sum only by a rational factor times a square, and II.2 gives uniqueness of the finite-unramified normalization. Hence σ=ψχ. Conversely every output makes qσ isotropic by undoing its square factor and using Tr(θχ)=0. Separation gives the claimed bijection.

In mixed K the complex plane prevents definiteness. In real K, θ₀ has two positive and two negative conjugates. By II.5(b) with β=mθ₀ the signature after twisting is zero modulo 8 and has absolute value at most four. It is zero. Thus all σ occur and with (N) the cardinality formula follows. This argument includes h=2.

### II.8 Theorem 3.11 · multiplication along edges

Write x^ε for the value of x on vertex ε. The map

> P(x)=x^(+++) x^(+−−)

lies in L, viewed in the first embedding with root B₁. The edge stabilizer fixes the sums 2z₁B₁ for all z, hence fixes E₁ and B₁, and has index six. The complementary edge gives the conjugate over E, so N_{L/E}P(x)=N_K(x). P is multiplicative with P(c)=c² on rational scalars. After splitting, its six coordinates are the six products on edges. These descend as quadratic polynomials and preserve multiplication under scalar extension. Therefore P carries squares over each M to squares, inducing a map V(K)→V(L).

For two pairs as in II.2, now using y_i=c_i B_i/p_i in the global embeddings,

> P(θ̃/θ)=N_E(p̃/p)·(p/p̃)·κ²,   κ=(ỹ₂−ỹ₃)/(y₂−y₃)∈L×.

This follows by the product identity for vertices. The stabilizer exchanges or preserves indices 2,3 and applies a common sign to B₂,B₃, which cancels in κ. The edge formula itself does not use (H). For a roster the norm ratio is square by II.5(a) and a rational correction disappears modulo squares. Hence P(ψχ)=aχ in L modulo squares. Restriction from X⁺ to V(L) has kernel ⟨ω⟩. This proves the separation used earlier without assuming additivity of χ↦ψχ.

With (N) and II.7 these restricted classes have size h⁺/2=|V(K)|, so P is injective on V(K) with image precisely that subgroup. Composing P with inverse restriction on this image gives the inverse of the following isomorphism.

> Hom(Cl⁺(E),{±1})/⟨ω⟩ ≅ Hom(Cl⁺(K),{±1}),   χ mod ω ↦ ψχ.

No surjectivity onto V(L) is asserted. This also makes ψχ independent of admissible choices for the fixed mark. The four pair elements for 1,χ,λ,χλ have product rational times a square. The uniform-sign subgroup Ψ_K is exactly the image of X/⟨ω⟩. Inclusion follows by II.3. Conversely uniform sign makes every real edge product positive (at a conjugate pair it is a squared modulus), and every real place of E extends to real places of L. Thus aχ is totally positive. In either signature h_K is h/2 or h/4, retaining only integral possibilities.

## III. Equality and five stronger assertions that fail

### III.1 Both constants are sharp

Lists in brackets are cyclic factors of the full ordinary and narrow class groups respectively. Empty brackets mean trivial. Each group killed by two has size 2 to the number of even factors. In each block the quartics correspond to all three nonidentity ordinary marks of the displayed cubic, in some order. They have the same signed field discriminant as that cubic.

~~~text
d=−11003
 y³+14y+1                  [4,2] [4,2]
 w⁴−w³−3w²−5w−3            [] [2]
 w⁴+2w²−17w+16             [] [2]
 w⁴−4w²−7w+15              [] [2]

d=565569
 y³−24y²−27y+1             [2,2] [4,2]
 w⁴−w³−27w²−44w+5          [] [2]
 w⁴−w³−15w²+4w+47          [] [2]
 w⁴−15w²−7w+36             [] [2]
~~~

Thus h=4=4h_K=2h_K⁺ for each mark. In particular h≤2h_K fails in each signature, because the negative coset is present.

### III.1a Independent finite certificates

The table can be checked without analytic hypotheses. In the maximal order computation with PARI, the recorded values use b=bnfinit(F,1) with bnfcertify(b)=1 for the fields in III.1. Compare b.cyc and bnfnarrow(b)[2] with the ordinary group and the ray group of trivial finite modulus and all real places. The square classes from the elementary quadratic equations of the latter, retained when totally positive, give the ordinary marks. Verify the relative discriminant has norm one. A class represented by a gives the polynomial

> W⁴−2Tr(a)W²−8√N(a) W+2Tr(a²)−Tr(a)²

using the positive rational square root. The independent calculation in V works in the opposite direction. It exhibits the roots directly in the quartics, checks full degree and uses the discriminants to certify that the three nontrivial classes are unramified.

### III.2 Why the first-entry hypothesis matters

Is the common product square class and marking alone sufficient, without (H), even allowing a rational multiplier? Take y³+14y+1=0 and a=1−y. This is positive at the real place, nonsquare and its relative quadratic discriminant has norm one. N(a)=16. Use w=Σ B_i, so w⁴−6w²−32w−59=0. Use the following ordered tuples (p,q,c,θ).

~~~text
 (−y, 36y²+188y+336, −y²+5y+5, 3w³−2w²−w−66),
 (3y²−y+28, 271452y²+738348y+2533552, 339y²+141y+8075, −99w³+678w²+3683w+342).
~~~

Check the two traces, pq=c²a and N(c)>0 in each. For j=0,1,2,3 the moments Tr_K(w^j θ_c) have the following values.

> (0, 4Tr(ca), 8rTr(c), 4Tr(c[Tr(a)a+2r²(Tr(1/a)−1/a)])), r=4.

They follow by summing the four even sign rows and determine θ_c by trace duality. At 2 the (e,f) in K are (1,1),(1,1),(1,2) and the second-to-first ratio has valuations (1,1,2). A rational factor adds the same integer to each, leaving some odd valuation. The relative quadratic discriminant norm of p̃/p is 7552. Explicitly p̃/p=28y²−3y+393 has norm 2·7²·59. At 7 its valuation is two at a single prime, and at 59 a single exponent one contributes 59. At the linear dyadic prime its odd valuation gives an Eisenstein square root with discriminant exponent three. At the unramified prime of degree two it differs from y² by an element of valuation exactly one. All lifts of its square root modulo 2 have the same square modulo 4. Subtracting y from the root gives an Eisenstein polynomial with discriminant exponent two there. This accounts for 8·16·59.

### III.3 Why the rational multiplier matters

Is the uncorrected ratio always finite-unramified under (H)? In one orbit replace p by 9p with q unchanged. This preserves both square classes and sends c to 3c. The ratio 3 has odd valuation above 3 at an e=1 prime. Its correction is s=1,t=3. Orbit representatives may be chosen independently.

### III.4 Marks and isomorphism classes

Does each nonidentity ordinary mark give a distinct unmarked quartic? Take y³−11y²−14y−1, d=26569=163², groups [2,2] and [2,2]. The three marks give the same isomorphism class w⁴−w³−7w²+2w+9 with [] and [2]. In a cyclic cubic the order-three automorphism fixes no nonidentity ordinary class since an invariant class would equal the product of its three conjugates, a square. Transport of the roots gives isomorphic quartics along each orbit. Conversely the resolvent and the edges recover the marked class up to automorphism of the cubic. Thus for cyclic E there are (h−1)/3 unmarked classes. For a nonnormal cubic there is no nontrivial automorphism to identify the labels.

### III.5 The identity does not give an octic field

Does every ψχ give an octic field? For χ=1 or ω the output is trivial and adjoining a root gives K, or the split algebra if the polynomial algebra is used. For a nontrivial quotient class the extension has degree eight over ℚ and absolute discriminant D² by the tower law.

## IV. Two norm-lattice arguments and the symmetric sign law

### IV.1 Evaluation of the different

For any number field F let σ represent a finite-unramified quadratic ideal character ψ. Let m count the real places where σ is negative and let B be the quadratic étale algebra with involution bar. Claim

> ψ(𝔡_F)=i^m=(−1)^{m/2}.

Use no assumption on the ideal class of 𝔡_F.

For an integral nonsingular symmetric matrix A of size n with even diagonal, Q(z)=zᵀAz/2, one has

|det A|^(−1/2) Σ_{z∈A⁻¹ℤⁿ/ℤⁿ} exp(2πi Q(z)) = exp(πi sig(A)/4).       (G)

For the normalization multiply Σ_{k∈ℤⁿ} exp(πi kᵀA⁻¹k−πε kᵀk) by ε^{n/2} as ε decreases to zero. Grouping mod Aℤⁿ gives the unnormalized finite sum divided by |det A| by Gaussian Riemann sums. Fourier summation for H=εI−iA⁻¹ gives the scaled dual sum with terms exp(−π lᵀH⁻¹l) and factor det(H)^(−1/2), choosing the root on each eigenline from the positive half-line. This factor tends to |det A|^(1/2) exp(πi sig(A)/4). Now H⁻¹=iA+εA²+O(ε²), the phase exp(−πi lᵀAl) equals 1 by evenness and Re H⁻¹≥cεI. Rescale l by √ε. Gaussian domination and convergence on compact sets give limit 1/|det A| for the scaled dual sum without prefactor, proving (G). In the rescaled variables the residual imaginary phase has size O(ε) on compact sets. The lower bound on the real part controls the tails independently of ε.

On O_B use Q(z)=Tr_F(z z̄). The pairing Tr_B(z w̄) is even integral and its dual lattice is 𝔡_F⁻¹O_B because the finite relative trace pairing is perfect, also at 2. Split real planes are hyperbolic, nonsplit ones positive definite, and complex places give signature zero by multiplying by i. The total signature is 2m.

The finite quotient is the orthogonal sum over finite primes. At residue size q, uniformizer π, different exponent d₀, write z=π^{−d₀}u locally. There are q^{2d₀} elements, and the exponential is a primitive additive character modulo π^{d₀} applied to the relative norm of u. Indeed the trace with coefficient π^{−2d₀} has this conductor by trace duality. Primary parts give the complex exponential by adding rational fractions modulo integers. For length zero the sum is 1. In a split factor summing over one coordinate of uv gives q^{d₀}. In an unramified field at length one there is one zero and q+1 preimages of each nonzero norm, giving −q. At length ≥2 average over translations by π^{d₀−1}w. The shift norm disappears and the linear trace pairing mod π is nondegenerate even in characteristic two, so only u divisible by π contributes. Writing u=πv lowers length by two with q² lifts, and the shorter additive character remains primitive. The field sum is (−q)^{d₀}. The normalized product is exactly ∏ψ(𝔭)^{d₀}. Formula (G) gives i^m, forcing m even. For ordinary characters m=0, hence all kill the different and its ordinary ideal class is square.

### IV.2 A short second proof of Lemma 3.6(b)

If (β)𝔡_F=I², use I⁻¹O_B with Q(z)=Tr_F(β z z̄). The relative norm lies in I⁻², hence Q is integral and its bilinear lattice even. The dual is β⁻¹ I 𝔡_F⁻¹O_B=I⁻¹O_B. By (G) its signature is 0 modulo 8. Its signature is twice the sum of signs of β at the m nonsplit real places, exactly the difference in II.5(b). This proof uses neither a characteristic vector nor a dyadic restriction.

### IV.3 Theorem on the real sign pairing (Conjecture 4.3)

On the ordinary character space define S(χ,ω) as the common sign of ψχ in K_ω, with S(χ,1)=+1. Then S is symmetric and bilinear with S(χ,χ)=+1. Work additively over 𝔽₂ with a negative sign denoted by 1. First let χ and ω be distinct nonidentity characters.

Let G be the absolute Galois group of ℚ, W the even-sum subspace on the three cubic embeddings. Its dot product ⟨ , ⟩ is alternating and nondegenerate as 111 is outside W. Use gv for the linear permutation action. The chosen roots for ω and χ with rational products give cocycles w_g and x_g in W indexed at the destination, for example gB_{g⁻¹i}=(−1)^{w_{g,i}}B_i. The respective actions on vertices are v↦gv+w_g and v↦gv+x_g.

For a transitive embedding set Ω encode a square class by signs on its roots from g⁻¹·v to v. Then f_{gh}=f_g+g f_h with (gF)(v)=F(g⁻¹·v) using the actual action. Changing roots adds gF+F. Conversely evaluation on a stabilizer at its fixed point gives a continuous quadratic character, hence a square class. It determines the cocycle up to coboundary. When evaluations vanish, transport a sign from a chosen point along the action. Vanishing makes this independent of path and the transported function trivializes the cocycle. This argument works orbit by orbit for subgroups. In particular finite unramifiedness is exactly coboundary restriction to each rational inertia group since its point stabilizers are local inertia groups. At complex conjugation the values on fixed points are real signs. All sign choices and cochains here use finite quotients.

For ψχ on K_ω take such a cocycle f. The sum of its four coordinates vanishes because the product of the roots is rational by II.5(a). Every even function on the four vertices is affine linear by dimension, hence

> f_g(v)=b_g+⟨x′_g,v⟩,    x′_{gh}=x′_g+g x′_h.

For d_i with zero at i and ones elsewhere, the edge {v,v+d_i} represents the root (−1)^{v_i}B_i. The product of roots at the endpoints gives edge cocycle f_g(v)+f_g(v+d_i)=x′_{g,i}. Thus the cubic class for x′ restricts over L to the same class as x by II.8. The quadratic restriction kernel shows that x′ differs by a coboundary and possibly w. A coboundary of three-coordinate functions may be projected into W since constants split off by the sum.

On vertices the coboundary of v↦⟨t,v⟩ changes the slope by gt+t. The coboundary of the indicator of zero changes it by w_g because it is the sum of the indicators of 0 and w_g, of linear part w_g even when w_g=0. Hence take x′=x exactly. Comparing constants gives

> b_{gh}=b_g+b_h+⟨w_g,gx_h⟩.

Set b′_g=b_g+⟨w_g,x_g⟩ and f′_g(v)=b′_g+⟨w_g,v⟩ on K_χ. Expanding the two cocycles gives

> b′_{gh}=b′_g+b′_h+⟨x_g,gw_h⟩,

so f′ is a cocycle for the swapped action with edge class aω.

On a rational inertia group H the two cubic cocycles are coboundaries. Project into W to get A,B∈W with w_g=A+gA, x_g=B+gB simultaneously for every g∈H. These vertices are fixed under the respective affine actions. Then

> f′_g(B)=b_g+⟨w_g,x_g+B⟩=b_g+⟨A+gA,gB⟩=f_g(A)=0.

Subtract from f′ the coboundary of v↦⟨A,v⟩ under the swapped action. It has slope w_g and vanishes at B. The difference is constant on vertices and zero there, hence vanishes for the entire group. This includes noncyclic wild inertia. Thus f′ is finite-unramified and injectivity in II.8 identifies it with the normalized class on K_χ for ω.

For the subgroup generated by complex conjugation the two ordinary cubic classes have trivial restriction by the orbit argument, so A,B exist again. The equality f′_g(B)=f_g(A) still holds without setting the common value to zero. All real vertices have the same sign in each quartic by II.3. This proves symmetry without evaluating signs in a possibly imaginary common closure. The identity and diagonal give +1 by definition and the quotient kernel. Additivity in the first argument follows from II.8 and real signs, in the second by symmetry. Thus the form is alternating. In particular the marks with h_K=h/2 are exactly the nonzero radical vectors, counted as marks, with number 2^dim(radical)−1. When the common sign is negative the octic extension has no real place. The fixed vertices belong to the two quartic actions. Their signs can be compared even in this case.

## V. How to reproduce the finite calculations

Run the following in the directory containing this note with Python 3.10 or newer. The checker uses integer and rational arithmetic and the standard library. Its checks remain active under optimization.

~~~bash
set -o pipefail
python3 -B -O check_cubic_trigonal_sharp.py | diff -u check_cubic_trigonal_sharp.expected.txt -
~~~

### V.1 Maximal orders and character lower bounds

A tuple lists coefficients in ascending powers with the leading 1 omitted for a defining polynomial. For an element it gives all coefficients, including the constant. Irreducibility follows by excluding integer roots and monic quadratic factorizations of the quartics. The norm of the derivative gives the signed discriminant. At each prime whose square divides the discriminant, every repeated factor is linear and substituting its lifted root into the polynomial gives valuation one. This is the required case of the index criterion. Real intervals are isolated by disjoint sign changes, the degree and the discriminant sign.

The three marks are 1−y, 1+3y, 1+2y−3y² for d=−11003, and 8+8y+y², 8+7y+3y², 2+y for d=565569. For d=26569 use 2+y, y²−y, 1+3y+2y². The constant arrays give the corresponding quartics and exact root embeddings. The checker verifies positive signs, square norms and distinct nontrivial square classes using quadratic residues at auxiliary degree-one primes. The polynomial in III.1a vanishes at the indicated image and its first four powers starting at 1 span the quartic. Thus all its roots generate isomorphic fields.

Here is the reason this calculation suffices for unramifiedness. Prior to assuming local unramifiedness, the conjugates of a positive nonsquare a with square norm remain nonsquare over the normal closure of E. In the nonnormal case the only possible extra kernel is the rational discriminant class, which has nonsquare norm in odd degree. The permutation argument of I.2 therefore applies. Equality of absolute field discriminants gives |d_L|=D², so the relative discriminant has norm one. Positivity supplies splitting at infinity. This gives three ordinary characters besides the identity, independently of the comparison in II.

### V.2 Ordinary and narrow class groups

For degree n with r₂ complex pairs use the Minkowski upper bound

$$
(4/\pi)^{r_2}\frac{n!}{n^n}\sqrt{|d|}.
$$

Here r₂ is zero or one. Replacing 4/π by 200/157 rounds upwards. Factoring the defining polynomial modulo each prime up to the resulting integer bound gives generators for the class group. An inert prime is principal. Above the square root of the bound only linear factors can contribute new generators. Include the other factors over each retained prime for the relation arithmetic.

The relations come from rational primes and small integral elements. For an element, the primes dividing it are detected by reduction modulo each factor. If just one prime divides it above p, its valuation is the norm exponent divided by the residue degree. If the norm exponent equals the sum of the supporting residue degrees, every valuation is one. Discard ambiguous factorizations and elements with any remaining prime. The index of the lattice of verified relations, by unimodular integer row operations, bounds the full class number from above. A search limit affects only whether the certificate succeeds.

The computed upper bounds are 8, 4, 4 for the three cubics and 1 for each of the seven quartics. In the first cubic (1−y) is the fourth power of the degree-one prime over 2. Its square cannot be principal. The units −1 and y²+14 span the units modulo squares by independence at the auxiliary probes and the unit theorem. At y=3 modulo 7, the positive unit generator is a square while 1−y is a nonsquare. Thus 1−y cannot be a positive unit times a square. An element of order four and ordinary 2-rank at least two force order at least eight. For the other two cubics the four characters already match the upper bound.

For clarity, let S be the group of elements with even principal divisor modulo squares. Write r for ordinary 2-rank and u for unit sign rank. From the ideal sequence, dim S=r₁+r₂+r. Its sign rank on the virtual units is measured as follows. Stack the valuation rows modulo two, optionally extending each row by the real signs and then by quadratic residue bits at degree-one primes disjoint from the norms. The increase over the original rank is the dimension of the recorded data on combinations with even divisor. Residue tests are applied only to local units. The combined rank reaches dim S, so these combinations span S. The increase with signs alone is therefore the exact sign rank on S.

For the three cubics this last rank equals r₁. As in II.6 the positive subspace has dimension r₂ plus the narrow 2-rank, so the two ranks of the class groups coincide. The units listed in the script have norm ±1 and give r₁+r₂ independent classes. Their sign rank gives the ratio of narrow to ordinary class number, 2^(r₁−u). This ratio is two only at 565569, forcing narrow factors [4,2] there. For each quartic with trivial ordinary group S consists of units modulo squares. The unit sign deficiency is one. This gives the narrow group [2] directly.

### V.3 Boundary checks and scope

The cubic y³+y+1 at −31 has trivial class group. At −283 the cubic y³+4y−1 has one nontrivial ordinary character y and the quartic z⁴−z−1 has both groups trivial. At 16357 use y³−16y−1, the mark 4+y and z⁴−6z²−z+1. The relation matrix gives ordinary 2-rank at most one and the mark gives equality. The sign calculation gives narrow 2-rank two. The units y and z have mixed signs and are squares modulo four, hence define finite-unramified narrow classes. The quartic has just one such nontrivial class. These tests distinguish the ordinary mark from the wider space of inputs.

For III.2 the two linear dyadic roots lift separately. Subtracting their valuations from the norm exponent leaves twice the valuation at the prime of residue degree two. The traces use the same marked w throughout. For III.3 the e=1 prime above 3 detects the factor 3. The identity test in III.5 follows directly from the quotient kernel.

For IV.1 take F=ℚ(√3), σ=−1. A relative integral basis is 1,(√3+i)/2, whose relative discriminant is a unit. With different (2√3), use representatives a+b√3 modulo this ideal, 0≤a<6 and 0≤b<2, for each of the two coefficients. The resulting 144 phases sum to −12, giving normalized value −1. For IV.3 the checker runs through the six coordinate actions, two translations on the four-element plane and the constant bit. It verifies the cocycle identity under transposition, the indicator correction and the fixed-vertex identity, including 13 involutions with negative fixed sign. The same vector A supplies the coboundary on the whole inertia group in the proof. Finite computations illustrate the local formulas. The universal statements use the proofs in I–IV.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The comparisons, narrow character isomorphism and alternating pairing are paper results with the stated class field and local inputs. Section IV proves the trace congruence by another route and uses the character quotient to prove the sign law. The comparison does not require the sign law. The exact computations certify the sharpness and boundary examples.

### CONDITIONAL TRANSFER

A numerical upper bound for a marked quartic supplies a cubic estimate. Its uniformity and constants must still be proved for the full intended range.

### UNEXPLORED BRIDGE

The radical singles out the marks giving the smaller ordinary loss. The proof does not determine the distribution of radical dimensions.

### NEGATIVE REGISTER

Section III rules out the ordinary factor two, unrestricted or bare ratios, distinct unmarked quartics for every mark and an octic field for the trivial output.

### DO-NOT-REDO

Retain the mark and the signed correction. Check real signs on fixed quartic vertices even if the extension has no real place.

~~~yaml
completion_record:
  version: 2
  proved: "Sharp 4 and 2 comparison, narrow character quotient and alternating sign pairing in either cubic signature."
  open_assumptions: "No uniform numerical bound on the marked quartics."
  hunches: "The distribution of the radical dimension is open."
  refuted: "The five stronger assertions in III fail."
  do_not_redo: "Keep the common mark, hypothesis (H), rational correction and actual real vertices."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The sign pairing distinguishes the two ordinary sizes."
  audit_needed: "The finite checker certifies examples. General identities use paper proofs."
  next_attack: "Bound the marked quartic class groups with effective constants."
  deliverables_sha256:
    check_cubic_trigonal_sharp.py: "4ced58ab8ffbb16eda98dfde6e48f13e063371ab62906efa02fbf49b81be5938"
    check_cubic_trigonal_sharp.expected.txt: "cc15a5ee8db3e7b823c81debfc040952642bda860bd1580f8d975b18e1a46e6c"
~~~

</details>
