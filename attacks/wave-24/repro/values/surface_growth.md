# Surface growth and a generic affine curve

Let f∈ℚ[x,y] be nonconstant, nonnegative on all of ℤ². Let X be a smooth projective surface over ℚ obtained from the plane by finitely many blowups of closed points on the successive reduced complements of the affine plane. Let D be the final reduced complement, H the total transform of the original line at infinity. Suppose f extends to a morphism π:X→ℙ¹ with smooth geometrically integral generic fibre, meeting D in s distinct geometric points on the generic curve. Write F for the fibre class, g for its genus and L=K_X+D+F. Suppose h⁰(jL)≤dj+1 for all sufficiently large positive j with fixed d≥0.

We claim g=0 and s=1 or 2. For s=1 the affine generic ring over ℚ(f) is a polynomial ring in one variable. For s=2, with k an algebraic closure of ℚ, A=k[x,y], S=k[f] minus zero, K=k(f), the ring S⁻¹A is K[U,U⁻¹] as a K-algebra. Further, for any presentation f=β+c v^m w^n in rational polynomials with rational β,c, c≠0, m,n positive coprime, v,w nonassociated geometric primes, and f−a prime over k for every a≠β, both x,y lie in ℚ[v,w,1/(vw)] in the s=2 case.

Proof. Work geometrically on sections by flat extension, with general smooth transverse fibres (generic smoothness in characteristic zero, avoiding vertical components, branch and crossing values). A separable closed centre splits into disjoint points. The boundary stays a connected crossing tree of projective lines by attaching leaves or subdividing edges, with cD−H effective for some integer c≥1. The affine part of a general fibre is nonempty and cannot be proper, so s≥1. Rationality gives H¹(O_X)=H²(O_X)=0. If g>0 then H⁰(K_X+F) maps onto the canonical sections on F by adjunction and duality. A nonzero section raised to c and multiplied by the equation of cD−H injects O(H) into O(cL). Pullbacks of degree 2n monomials with first two exponents ≤n give (n+1)² independent sections in degree 2cn of L, impossible.

For g=0 and s≥3, the normalization sequence of D gives only constants and zero H¹ because differences along tree edges are onto. The ideal sequence of D and duality give H⁰(K_X+D)=H¹(K_X+D)=0. Restriction thus identifies H⁰(L) with H⁰(F,ω_F(D|F)), of dimension s−1. Take two independent rational sections and subtract their common divisorial part Z. The residual pair has class M with L∼M+Z and no common geometric component by descent of shared orbits. It follows M is nef. If M² or M·Z is positive choose a≥1 integral so B=aM+Z has positive square. The effective B has positive ample intersection, so K_X−nB has no sections for large n. Riemann–Roch gives h⁰(nB)≥1+(n²B²−nB·K_X)/2, contradicting linear growth since aL−B is effective.

Thus M²=M·Z=0 and no base point remains by positivity of local intersection lengths. Take the connected-fibre part of the Stein factorization of the residual pencil over ℚ. Its general geometric leaf E is smooth connected by generic smoothness and base change of the direct image of the structure sheaf. M is numerically a positive multiple of E, so E²=L·E=0. If F·E=0 then π is constant on these leaves, which sweep X, hence a general leaf equals a general π-fibre, contradicting L·F=s−2. Also D·E≥1 since the affine plane contains no complete curve. Adjunction yields 0=2g(E)−2+D·E+F·E, so both intersections are 1. Choose an integral grid point on the open of good leaves by Zariski density. Its leaf is defined over ℚ and π gives a degree-one isomorphism to the projective line. The point above infinity exhausts its boundary. The inverse therefore supplies rational polynomials P,Q with f(P(u),Q(u))=u through the grid point at u=u₀. A common denominator q>0 for nonconstant coefficients after translating by u₀ ensures integral values at u₀−qN for integers N, contradicting nonnegativity for large N.

For one mark it descends to a rational point over ℚ(f), giving the affine line. For two marks the genus-zero completion over K is a conic by the anticanonical system. Clear coefficients to degree ≤b in f and substitute three polynomials of degree ≤r. The ≤2r+b+1 homogeneous equations on 3(r+1) variables have a nonzero solution over k by the height theorem for r>b. On the resulting projective line a deleted degree-two point would leave Picard group ℤ/2 by divisor restriction. But the affine generic ring S⁻¹A is a localized UFD. Thus both points are rational over K and this is the stated Laurent ring.

Finally a unit of S⁻¹A factors into vertical primes by clearing denominators of it and its inverse. Hence U=λ(f)vⁱ wʲ with λ∈K*, i,j integral. Thus k(x,y)=K(U)=k(v,w) and v,w are algebraically independent. Writing x,y as Laurent polynomials in U over K now puts them in B=k[V±¹,W±¹], evaluated at v,w, up to denominators T−a where T=β+cV^m W^n. For a=β the factor is a unit. Otherwise B/(T−a) is Laurent in one variable by completing the primitive exponent row to a unimodular matrix. Its map into A[1/(vw)]/(f−a) has nonzero integral target and is injective. A nonzero kernel would make v algebraic over k there, hence constant even modulo f−a before localization. This contradicts 0<deg v<deg f. Therefore a numerator representing a coordinate with such a denominator vanishes modulo T−a and cancels, including repeated factors by induction. Uniqueness and Galois invariance give rational Laurent coefficients. This proves only the asserted implications.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

Linear growth forces a rational generic curve with one or two marks. Under the separate factorization hypothesis the two-mark case gives rational Laurent coordinates.

### CONDITIONAL inputs

The extension, generic smoothness, integral generic fibre, grid sign and linear growth are hypotheses.

### UNEXPLORED BRIDGE

Recover the section estimate directly on the resolved plane.

### NEGATIVE REGISTER

A positive-genus general fibre or three geometric marks contradict the hypotheses.

### DO-NOT-REDO

A generic coordinate does not by itself clear denominators on special fibres.

```yaml
completion_record:
  version: 2
  proved: "Linear growth forces a rational generic curve with one or two marks. Under the separate factorization hypothesis the two-mark case gives rational Laurent coordinates."
  open_assumptions: "The extension, generic smoothness, integral generic fibre, grid sign and linear growth are hypotheses."
  hunches: "Recover the section estimate directly on the resolved plane."
  refuted: "A positive-genus general fibre or three geometric marks contradict the hypotheses."
  do_not_redo: "A generic coordinate does not by itself clear denominators on special fibres."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Recover the section estimate directly on the resolved plane."
  audit_needed: "Verify the intersection and descent arguments separately for any different boundary."
  next_attack: "Recover the section estimate directly on the resolved plane."
  deliverables_sha256: {}
```

</details>
