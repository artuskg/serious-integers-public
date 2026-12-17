# Actual fifth-torsion classes in a quadratic field

## The pair estimate

 Let Δ be the field discriminant, D=|Δ|. Let T be the subgroup of ordinary classes killed by 5, H its size. Select a primitive integral ideal I_c per class, I_c^5=(γ_c), norm a_c≤√D, U_c=max over embeddings |σγ_c|^(1/5)≤D^(1/4), and choose conjugates for the inverse. Use 1 for the identity. Make a simultaneous choice so for every pair and e=c/d
 η^5=γ_c bar(γ_d)/γ_e,   (η)=I_c bar(I_d)/I_e.
Indeed in k*/k*⁵ take the subspace of classes of elements whose ideals are fifth powers, mapping onto T by taking the ideal fifth root. Kernel is units modulo fifth powers by valuations. Lift a basis to split the map. Choose I₀^5=(γ₀) representing each selected lift, clearing denominators by a fifth power. For real fields the inverse ideal has covolume √D/N(I₀). Apply Minkowski in the box of half sides D^(1/4)|σγ₀|^(−1/5) at both embeddings (use decreasing enlargements at equality), multiply the ideal by the resulting nonzero element and the generator by its fifth power. In imaginary fields use the disk of squared radius √D/N(I₀) at covolume √D/(2N(I₀)). Remove integer content with the corresponding fifth power. Conjugates work since the norm is a signed fifth power. The section gives existence of η, valuations its ideal, absence of nontrivial fifth roots of unity its uniqueness.

For c≠1 write a=rm with r the ramified product and m the split norm. Primitivity forbids inert primes, both split sides and repeated ramified factors. Put γ/r²=(x+y√Δ)/2, X=x²,Y=D y². Both are positive since a conjugation-invariant fifth power forces a class killed by two as well. Use z=X/(X+Y) in imaginary fields and z=min(X,Y)/max(X,Y) in real fields. This determines the inverse pair. Indeed in the imaginary case |x/y| agrees. In the real case v=x/(y√D)=(1+w)/(1−w) for w=bar(γ)/γ. For the other choice v' is ±v or ±1/v, giving w' in {±w,±1/w}. Hence a generator quotient after possible conjugation is fixed or negated by conjugation. The ideal quotient is invariant by valuations, and its class is killed by two and five.

For j=4 or 3 respectively use κ=53/240 or 41/144 and λ=exp(−59)D^κ. Write v=log(z/(1−z)), w(v)=min(exp(v/2),exp(−v/5)). Let u be its integral from negative infinity to v, equal to 2exp(v/2) below zero and 7−5exp(−v/5) above. Subdivide (0,7) into ceil(7λ) equal cells and split once at z=1/2. Endpoints go right. For the family below call a pair surviving when m>2D^(3/10) is nonsquare. The pair estimate also applies before this filter. For any subset of inverse pairs, K its size, B_i its cell counts, d_* and l_* the maxima of the divisor function through D and √D respectively, F=√(5d_*)l_*, L=d_*l_*, we have
 (1/2) Σ B_i² ≤ F K√H + 16 L H√D/λ,
with factor 1 rather than 1/2 for imaginary fields.

Orient each imaginary generator into the first quadrant by sign and inversion. Orient real ones to have the larger absolute value at the first embedding. Give real points the label sign of generator norm, imaginary a single label. Allow groups made of cells within intervals of u-length ≤s, k_i points per group. The number P of equal-label same-group ordered pairs, diagonal included, is at least Σ k_i²/2, or the full sum with one label. Put X₀=max U_c²≤√D. For each e scale the lattice I_e^(−1) by fixed fifth roots of γ_e in the embeddings (real roots in the real case). Covolume becomes √D or √D/2 respectively in the real or complex plane. Let g be the largest positive integer with I_c bar(I_d) contained in (g). Then η/g gives a primitive scaled vector. Its real line within e determines the primitive ideal product divided by (g), since primitive lattice vectors on one line differ by sign. A real unit changing direction creates a new line.

Across all groups together for each e there are at most
 5+8s X₀²/(√D G²)
lines with a content g≥G. In the imaginary case the argument θ=arccos√z has |dθ/dv|≤w/2. Modulo π the primitive scaled vector is within angle s/10 of one of five multiples of π/5. Use five rotated rectangles of half sides X₀/G and sX₀/(10G). In the real case q=|bar(γ)/γ|^(1/5)=((1−√z)/(1+√z))^(1/5) has |dq/dv|=q√z/5≤w/5. Equal labels give scaled vector ±(U_c U_d/g)(q_d,q_c). Use |x|≤X₀/G, |y−x|≤sX₀/(5G). In each centrally symmetric region order representatives in one half-plane by angle. Triangles from the origin to consecutive vectors have disjoint interiors and area at least half the lattice covolume. This gives the bound.

Encode each ideal by its signed split exponents v_c with a fixed side over every split prime. This determines c since the remaining ideal ratio has square principal. A line fixes w=v_c−v_d. Put m(w)=∏p^|w_p|≤D. At each split prime for signed exponents i,j, content order is (|i|+|j|−|i−j|)/2. At order zero there are |w_p|+1 choices and otherwise two. Thus at fixed line and g at most τ(m(w))τ(g)≤L pairs occur since g≤√D. No ramified choices remain. For r(w) counting all K² differences,
 Σ r(w)² ≤ d_* l_*² K².
Remove common signed part b coordinatewise, leaving residuals u,v with ≤τ(m(w)) choices per w. Let A_u count b with b+u selected and no cancellation. Splitting each vector into two sign-compatible parts gives Σ A_u≤l_* K. At most min(A_u,A_v) choices per residual pair. Cauchy over residual pairs then summation gives the bound since u,v fix w.
Order lines per e by greatest attained content, break ties once and omit the first five (or all if fewer). Cauchy and the difference bound charge omitted pairs ≤F K√H since subdivision into (e,line) cannot increase the sum of squared multiplicities. For remaining pairs and exact content G the count is ≤8s X₀² L H/(√D G²). Sum over G using Σ G^−2≤2. Set s=1/λ for the claim.

One refinement. Restrict to m≤X and call the number K_X. Match equal r and label and in real fields equal floor(−log₂ q). As q=a/U_c²≥1/√D, W=d_*(1+ceil(log₂√D)) bounds the group count before labels. Divide both product and unprimitive vector by r. The remaining content g/r has only split factors. Imaginary unprimitive length is now ≤X. Absolute real components are √(m_c m_d) times √(q_d/q_c), √(q_c/q_d), both ≤√2 X. The same square across all matched groups bounds lines of remaining content ≥G per e by 1+32X²/(√D G²). At fixed remaining content the same split count applies. Omit one line per e and sum to get
 K_X²/(2W) ≤ F K_X √H + 64 L H X²/√D.
For C=T₅(729·2^912247), T₀(x)=x,Tᵢ₊₁=2^Tᵢ, D>(C/(1+3 log C))^6 and H>C D^(1/3), we have K_X<H/12 at X=D^(5/12)√(C/(10^6 W L)). Indeed F,L,W≤D^0.01 there. For primes ≥2^1000 use e+1≤p^(e/1000), below use (e+1)2^(−e/1000)≤2^24 by geometric series. Thus d_*≤D^0.002 there. Substitution gives 1/288≤WF/√H+64/10^6<1/288.

## An infinite family in the same cells

 Now k denotes an integer parameter. Only the imaginary case is considered.
Write κ₄=53/240 and κ₃=41/144. For **every sufficiently large** X there are at least
\[
       X\lfloor X^{31/144}\rfloor/3000
\]
distinct imaginary quadratic field discriminants −D with 3X³≤D≤32X³ having the following property. In one cyclic group of order five both nonidentity inverse pairs survive, and their two distinct projections occupy the same split cell for **each** j=4 and 3 with the prescribed ceilings. The pair is forced for every allowed primitive representative of norm ≤√D. For the subfamily with the parameter k=1 there are ≫X fields with u-distance asymptotic to 20/√D. Thus uniform exclusion of a second survivor, even just for the two inverse pairs of one cyclic subgroup, is false. This gives no growing lower bound on maximum occupancy for a single field.

## Ideals and generators

Take positive odd a,k with gcd(a,k)=1, b=a−2k², and put
\[
 x=k(3a-2k^2),\quad y=-k(a+2k^2),\qquad
 D=4a^2 b-x^2=4ab^2-y^2=4a^3-17a^2k^2+12ak^4-4k^6 .
\]
Take X≤a<2X, 1≤k≤Y=floor(X^{31/144}) and require D squarefree and a,b nonsquare. Then D≡3 mod 4 and Δ=−D is fundamental. Both a,b are asymptotic to a and D∼4a³ uniformly. They are coprime, and D is prime to ab since x≡−2k³ modulo a and y≡−4k³ modulo b. In the ring of integers put
\[
 \alpha=(x+\sqrt\Delta)/2,\quad \beta=(y+\sqrt\Delta)/2 .
\]
Their norms are a²b and ab². Each is primitive since the coefficient of (1+√Δ)/2 is one. Thus every prime of ab splits, and each element uses only one side. Since α−β=2ak and α+bar(β)=bk, the sides agree above a and are opposite above b. In particular there are primitive split ideals I,J of norms a,b satisfying
\[
 (\alpha)=I^2\bar J,\qquad (\beta)=I J^2 .
\]
This also describes prime powers by their exact orders. It gives [J]=[I]^2 and [I]^5=1, with generators
\[
 \gamma=\alpha^2\beta/b^2=(k^2-a)\alpha-ka^2,\quad
 \xi=\beta^2\bar\alpha/a^2=(b-4k^2)\beta-2kb^2
\]
of I^5,J^5 respectively. To expand use β=bk−bar(α), bar(α)=bar(β)+2ak and the two norms. Also γ²/ξ=(α/b)^5 and γξ²=β^5. This choice extends to the simultaneous section by extending a basis if [I]≠1.

Any nonrational algebraic integer in this imaginary field has norm ≥D/4. Hence I is nonprincipal since a<D/4 and it is primitive with a>1. Its class has order five. If another primitive representative I' of that class had norm ≤√D, then I' bar(I) would be principal of norm ≤a√D<D/4, so generated by a rational integer. Therefore I' is a positive rational multiple of I, and equal by primitivity (compare all prime contents). The same holds for J and for conjugates. A unit is ±1 by the same norm test. Both a,b exceed 2D^{3/10} for all sufficiently large X. No ramified choices enter. These are forced reduced choices, including when one starts from a larger list of box witnesses.

The traces and second coordinates of γ,ξ are respectively
\[
 (-k(5a^2-5ak^2+2k^4),\ k^2-a),\qquad
 (-k(5a^2-20ak^2+4k^4),\ a-6k^2).
\]
Both z tend uniformly to zero. For z<1/2 the exact weighted coordinate is 2√(z/(1−z)). Therefore
\[
 u_1={2k\over\sqrt D}\left(5a+{2k^4\over a-k^2}\right),\qquad
 u_2={2k\over\sqrt D}\left(5a+10k^2+{64k^4\over a-6k^2}\right).
\]
In particular u₂−u₁∼20k³/√D>0.

## Enough fundamental discriminants

Restrict first to a≡3 mod 10 and k≡5 mod 10. Both a,b are nonsquares modulo 5 and D is prime to 10. There are (1+o(1))XY/100 candidate pairs. The fraction lost to a common prime other than 2,5 is at most
\[
 \sum_{n\ge3}n^{-2}+o(1)\le 1/9+1/3+o(1)=4/9+o(1)
\]
by multiplying X/(10p)+O(1) and Y/(10p)+O(1) up to Y. The sum of relative errors is O(log(2Y)/Y+log(2Y)/X+1/X). Fix k for the next sieve. For p|k a remaining pair cannot have p|D. Otherwise
\[
 f(T)=T^3-17T^2+48T-64,\qquad k^6 f(4a/k^2)=16D.
\]
The discriminant of f is −204800=−2^{13}·5². There is no root mod 3, which also proves irreducibility over the rationals. For p≥7 not dividing k, at most three roots modulo p² occur by simple lifting. Up to Z=X√log X the fraction excluded is therefore at most 3Σ_{n≥7} n^{−2}+o(1)≤1/2+o(1). The additive errors per k are O(π(Z))=o(X). The elementary estimate here follows by bounding the product of primes in (n,2n] by the middle binomial coefficient ≤4^n, summing dyadically for log prime products, then counting primes above √Z at weight ≥(log Z)/2.

Here is a proof for large squares, to avoid any unproved assertion about varying cubic polynomials. Let θ be a root of f, and work in the single fixed cubic field generated by θ. The norm of 4a−θ k² is 16D. For p>Z with p²|D, reduction at every prime dividing both p and 4a−θ k² sends θ to 4a/k². There is just one such prime P and it has norm p. Indeed p avoids the discriminant of the power basis, hence the index of the order, so reduction of the integers modulo p is the polynomial algebra modulo f and p. Its simple linear factor for this root gives that prime, and no other factor can annihilate 4a−θ k². Consequently
\[
              (4a-\theta k^2)=\mathfrak m P^2,
       \qquad N\mathfrak m\le 512 X/\log X.
\]
The number of integral ideals of norm ≤M in this fixed field is O(M). For each ideal Minkowski in the embeddings gives a nonzero element of size O(M^{1/3}) in all embeddings, using the individual norm in place of M for that choice. Its principal ideal divided by the given ideal has bounded norm, with finitely many possibilities by prime factorization. The ambient lattice box contains O(M) elements. The same argument gives finiteness of the class group, since the bounded quotient represents the inverse class.

Choose from a fixed finite list an integral ideal J₀ with P J₀=(v). Then
\[
                    4a-\theta k^2=h v^2,\qquad (h)=\mathfrak m/J_0^2 .
\]
For each ideal and J₀ only constantly many h are needed, absorbing squares of units into v. Indeed the unit logarithms are a discrete subgroup of a finite dimensional real space since bounded logs give only finitely many lattice elements. A discrete subgroup is finitely generated by taking a maximal independent family and the finitely many points in its bounded fundamental parallelepiped. The log kernel is finite by the same boundedness. Thus units modulo squares are finite. We do not assume archimedean balance of the chosen h.

For fixed k, ideal, J₀ and h there are at most **16** possible a for all large X. To see this, in the three embeddings the integral vector v has entries
\[
           \pm (4a)^{1/2} h_i^{-1/2}
               (1-\theta_i k^2/(4a))^{1/2}.
\]
Fix the square roots of h_i and use the analytic square roots near 1. Partition into at most eight sign patterns. For any three rows of a pattern, the absolute determinant is
\[
 \ll X^{3/2}|N h|^{-1/2}(k^2/X)^3
        \ll X^{-3/2} k^6=o(1).
\]
Indeed after extracting row and column factors the columns are linear combinations of the fixed all-ones vector and the column of k²/(4a) over the three rows, with errors O((k²/X)²). Multilinearity costs at least three powers. Also |N h|≥1/N(J₀)² and 6·31/144<3/2. A nonzero determinant of three cubic integers in the embeddings has absolute value at least the square root of the absolute field discriminant by expansion in an integral basis. Hence these v lie in a rational space of dimension at most two. On this space the coefficient of θ² in hv² vanishes at every selected v. This is a nondegenerate ternary quadratic form on the field, since for nonzero v multiplication by hv is bijective and the coefficient functional is nonzero. It cannot vanish identically on a plane, which by polarization would be contained in its one-dimensional orthogonal complement. Thus at most two rational lines occur in a pattern, with even fewer for dimension ≤1. On each line the fixed coefficient −k² of θ determines v up to sign and fixes a. This proves the claim. All denominators in h are accounted for by J₀² and the determinant used only integral v.

Thus the large-square cost is O(X/log X) per k, uniform in k. The surviving proportion is at least 1/18−o(1) of the initial candidates. For k=1 alone use a≡3 mod 10 instead, so b≡1 mod 5, and remove the O(√X) cases of square b separately. Here one must also address 5. Since f has only root 4 mod 5 and 4a≡2 mod 5, D is a unit there. There is no gcd cost. The other estimates apply unchanged.

## The actual half-open cells and distinct fields

For fixed k put Φ_j(a)=e^{−59}D^κ u₁, where κ=κ_j. For real a in [X,2X],
\[
 \Phi_j=e^{-59}5\,4^\kappa k a^{3\kappa-1/2}(1+O(k^2/a)).
\]
The factor in parentheses is analytic as a function of k²/a near zero, with value 1 there. Hence its derivative in a is O(k²/a²), and Φ_j' is positive, asymptotic to the derivative of the leading monomial uniformly. Both exponents 3κ−1/2 are positive and below one. The maximum derivative is at most four times the minimum for large X. The range tends to infinity uniformly and is o(X) since k≤Y. Further,
\[
 \lambda (u_2-u_1)\le 21 e^{-59} k^3 D^{\kappa-1/2}
                 \le21 e^{-59}
\]
for sufficiently large X because D≥X³ and k≤X^{1/2−κ₃}. Replacing λ by ceil(7λ)/7 moves either phase by ≤u₂/7=o(1) uniformly. Exclude a with Φ_j within 10^{−6} of an integer. By the derivative ratio, the total excluded length is ≤(8·10^{−6}+o(1))X for each j. There are o(X) component intervals, so the fraction of the progression a≡3 mod 10 lost for both is <1/1000 for large X. Outside them both values have the same floor after the ceiling adjustment, with strict margin at the endpoints. Both are below the midpoint. This proves simultaneous membership in the actual cells. For k=1 the same calculation applies.

Finally put t=a−17k²/12. Then
\[
                D=4t^3-(145/12)t k^4-(2105/216)k^6 .
\]
The two lower terms are o(X²) since Y⁴=o(X). Different t are separated by at least 1/12 and change the leading term by ≫X². At equal t the expression decreases strictly with k>0. Thus each pair gives a distinct D. The retained fraction and the progression density give the stated lower bound. Along k=1 the two actual u values show that any universal separation larger than (20+ε)/√D for fixed ε>0 fails for arbitrarily large D.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

One coherent selection yields the second moment and localization. Infinitely many imaginary examples have two inverse pairs in one actual cell for both grids.

### CONDITIONAL inputs

Localization above the threshold assumes failure of the proposed torsion bound.

### UNEXPLORED BRIDGE

Control the residual large split norms after selection.

### NEGATIVE REGISTER

A universal cap of one fails even in an order-five subgroup.

### DO-NOT-REDO

Two occupants do not imply unbounded occupancy in a single field.

```yaml
completion_record:
  version: 2
  proved: "One coherent selection yields the second moment and localization. Infinitely many imaginary examples have two inverse pairs in one actual cell for both grids."
  open_assumptions: "Localization above the threshold assumes failure of the proposed torsion bound."
  hunches: "Control the residual large split norms after selection."
  refuted: "A universal cap of one fails even in an order-five subgroup."
  do_not_redo: "Two occupants do not imply unbounded occupancy in a single field."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Control the residual large split norms after selection."
  audit_needed: "Independent review for any extension of this scope."
  next_attack: "Control the residual large split norms after selection."
  deliverables_sha256: {}
```

</details>
