# Integral surface intersections, pencils and real charts

## Residue lengths and Euler characteristics

Work over k=ℚ. Let X be a smooth proper integral surface with the affine plane as a dense open. For a finite effective divisor A let I(A)=O_X(−A). For a prime curve C outside its components define away(A,C) as the sum at closed x of C of the length of O_{X,x}/(I(A)_x+I(C)_x) times [κ(x):k]. Then away(U,C)=away(V,C) if both coefficients at C vanish and I(U)=q I(V) for a rational function q≠0 at all height-one stalks. No smoothness or geometric integrality of C is assumed.

Local generators u,v satisfy qv/u a unit by intersecting the height-one localizations of each normal local ring, also for the reciprocal. The residue r of q at C is nonzero and ū/v̄ is r up to a unit in B=O_{C,x}. For a≠0 in B write ℓ(a)=length_B(B/aB). Product lengths add by the exact sequence with injection B/bB→B/abB multiplying by a, followed by reduction to B/aB. The semilocal normalization B′ above x is finite with finite-length quotient W=B′/B. The kernel and cokernel of B/aB→B′/aB′ are W[a] and W/aW of equal length. Therefore

    ℓ(a)[κ(x):k]=∑_{y over x} ord_y(a)[κ(y):k].

Lengths over B and the ambient local ring agree. Subtract for ū and v̄. The total difference is the degree of div(r) on the proper normalization. Algebraic constants are units. Otherwise r extends at each discrete valuation ring, giving a nonconstant finite map to the split projective line. Its direct image of the structure sheaf is locally free by torsion-freeness over discrete valuation rings. The two fibres over zero and infinity have the same k-length. This proves the equality integrally.

Put χ_C(A)=χ(C,O_X(A)|C). A shift I(U)=qI(V) in codimension one yields an isomorphism O_X(U)→O_X(V) by multiplication by q, hence equality of the restricted indices even when q has nonzero order at C. For A effective missing C as component the inclusion from L to L+A for any divisor L restricts to multiplication by a nonzero local equation modulo I(C). The quotient has finite support of total k-dimension away(A,C), by a composition series at each point. This gives the index increment. Meanwhile O_X(L)→O_X(L+C) has cokernel the pushforward of O_X(L+C)|C. Thus the surface Euler characteristic increases by χ_C(L+C) and the H² map is onto by vanishing above dimension one on C. The global sections are exactly rational functions satisfying the pole constraints at every stalk, by local trivializations and gluing in the function field. Assume standard coherent cohomology results. No separate vanishing of H¹ is claimed.

## A connected pencil with zero balance

Let Δ be a reduced strict normal crossing boundary containing the complement of the plane, with plane part a reduced level curve. Let Λ=K_X+Δ in additive notation. Two sections of mΛ, m>0, have zero divisors a,b, and at each point one local coefficient divides the other. Their ratio is nonconstant. Put Z=min(a,b), M=a−Z. Locally the common ideal is principal and equals I(Z) by codimension-one comparison. Cancelling Z yields a morphism to the split line with pullback O(1)=O_X(M). Factor it by Stein factorization. The connected base is a normal proper integral curve whose field is relatively algebraically closed in k(X). Characteristic zero gives a smooth geometrically integral generic leaf. A line through two rational plane points having distinct images gives a nonconstant map from the projective line to this base by properness. By Lüroth the base is a split projective line with parameter t. Write d>0 for the degree of its map to the original target.

Grant the single numerical identity M·a=0 with the geometric intersection pairing. For a general smooth rational-base fibre E we have M equivalent to dE, hence md deg(Λ|E)=0. The normal line has degree zero. After removing finitely many bad values including branch, crossing and vertical values, horizontal degrees count geometric intersections. Genus agrees with the generic genus by shrinking in a smooth proper family. Thus 2g−2+hits+infinity=0 on the geometric generic leaf, counting the level and plane complement separately. Infinity is nonempty by properness and affineness. One hit and one infinity point force a split genus-zero leaf, since its unique geometric boundary point is rational over k(t) by separability. Its affine part is an affine line over k(t).

In this last case there is a polynomial v in the original plane generating k(t). Restrict the connected map to the plane. Pull back a linear form on the base vanishing at the image of one rational plane point. The pulled-back line is trivial since the plane ring is factorial. The form gives a nonconstant polynomial u which is a unit on the generic affine leaf, so u lies in k(t). A pole of u on the geometric base is omitted by the geometric plane, since a local parameter at any preimage would have positive power times regular u a unit. Two omissions would yield a nonconstant regular unit on the geometric plane from a linear fractional function. The unique omission descends to k. A split linear fractional parameter with only that pole pulls back to the required polynomial.

## Real coordinates and the sign of the frame

Let X over ℚ be obtained from the projective plane by a finite sequence of isomorphisms and blowups at closed points outside the unchanged affine plane. Let q be a real point at infinity, allowing nonclosed support over ℚ. Around q after scalar extension to ℝ there is a Zariski chart open in the real affine plane with coordinates s,t. The total infinity equation is a unit times a monomial in the axes passing through q. Write α,β for the active axes, putting 1 for inactive ones. The rational plane map r is a composition of coordinate translations, swaps, (s,t)↦(s,st), and a final projective chart (s,t)↦(1/s,t/s) up to swap. All earlier wall and exceptional parameters pulled back to q are units times monomials in the active axes. Each of the two plane functions is regular off αβ=0 near q and the two are algebraically independent.

Blowups commute with the flat field extension. Closed point centres split into disjoint simple real and complex points by separability. Remove the other components near a real centre or avoid the centre entirely. Starting at the projective infinity chart with wall s, translate to a centre, keeping active coordinates zero there. Use the ratio charts (s,st) and (st,s) obtained by eliminating the other variable from the generator relation. They cover because, on a test scheme with invertible pulled ideal, the two residual generators generate the unit ideal. At least one old positive exponent meets the centre so the exceptional exponent is positive. Absorb factors missing the new point into units. This proves the induction. All changes have rational inverses off the axes.

Assume Δ is reduced with support the plane complement and the closure of a squarefree affine equation f−c=0. On the whole plane take the prescribed generating frame F of K_X+Δ defined over ℚ. On an affine piece over ℚ meeting q let S be any generating frame of the same line. There are finite sums a,b of pure tensors in the real coordinate ring of this piece with b(q)≠0 such that on the plane near q

    (f−c) F b = det(Dr) αβ a S.

Indeed F=λ dx∧dy/(f−c) with one rational nonzero λ by units on the whole plane. In the chart a local equation h of Δ is divisible by αβ since each distinct active prime divides it. Thus λ ds∧dt/(αβ)=λ(h/(αβ))ds∧dt/h is regular as a log section. Divide this section by S and write the result a/b in the local ring of the real base change. Shrink to the principal neighbourhood. Pull back the ordered wedge, using the signed real derivative agreeing with the formal derivative. The equality extends across f=c in that plane open without evaluating a quotient by f−c there.

For the same affine piece, coordinate functions may be taken as ratios of finite real tensors near q. Evaluation and taking real parts defines continuous coordinates near q on complex points, agreeing on real points and separating q among those real points in the chart. For A=ℝ[s,t] localized at q and B=ℂ[s,t] localized there, complex conjugation preserves denominators. The map p/d↦(p conjugate(d)+conjugate(p)d)/(2d conjugate(d)) is A-linear B→A and fixes 1. A polynomial with complex coefficients taking only real values on the real plane has real coefficients by successive univariate root bounds. After substituting r, a rational identity with an A-valued numerator and denominator can be evaluated in multiplied form on a sufficiently small plane neighbourhood with αβ≠0, even at zeros of the proposed denominator, by first clearing chart denominators. No multiplicativity of the real-part map is assumed.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

Weighted lengths respect rational shifts. The local real chart carries the signed determinant formula.

### CONDITIONAL inputs

The pencil argument assumes divisibility and zero intersection of moving and total divisors. The Euler formulas use coherent cohomology.

### UNEXPLORED BRIDGE

Supply the intersection vanishing for the selected pencil and track its marked points.

### NEGATIVE REGISTER

The argument provides no vanishing of first cohomology and no multiplication rule for taking real parts.

### DO-NOT-REDO

Check the signed formula at level zeros after clearing denominators and retain residue field degrees.

~~~yaml
completion_record:
  version: 2
  proved: "Weighted lengths respect rational shifts. The local real chart carries the signed determinant formula."
  open_assumptions: "The pencil argument assumes divisibility and zero intersection of moving and total divisors. The Euler formulas use coherent cohomology."
  hunches: "Supply the intersection vanishing for the selected pencil and track its marked points."
  refuted: "The argument provides no vanishing of first cohomology and no multiplication rule for taking real parts."
  do_not_redo: "Check the signed formula at level zeros after clearing denominators and retain residue field degrees."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Supply the intersection vanishing for the selected pencil and track its marked points."
  audit_needed: "Check the signed formula at level zeros after clearing denominators and retain residue field degrees."
  next_attack: "Supply the intersection vanishing for the selected pencil and track its marked points."
  deliverables_sha256: {}
~~~

</details>
