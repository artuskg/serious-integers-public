# Lane E Stage 1 blind adjudication

**Seven submissions, seven full-object equivalence classes.** Of the 21 unordered pairs, 19 share a specific subconstruction, one uses independent mechanisms, and one contains a direct counterexample to descent. Every submission passes the elementary Gaussian fibre computation. Two fail the wider error-free calibration and testbed criterion.

The sharpest disagreement is between candidate_4 and candidate_5. The orders ℤ[5i] and ℤ[i] agree away from 5. At 5 they have respectively one and two reduced rational points. The full local polynomial therefore cannot be an invariant of orders identified by almost-everywhere residue degrees. Their normalized finite Artin representation constructions do agree.

## Input custody and structural lock

Input consists of the seven byte strings below. Line references use the numbering of each anonymized submission. The structural rubric, 21 rulings, clusters and error record were hashed before the holdout scorecard was written. The five key descriptions were visible in the brief. No unblinding information or candidate programs entered the evaluation.

| Input | SHA-256 |
| --- | --- |
| candidate_1 | `2975f42d1aa284a85d6ae371e044252de6e36338a234e7e405326cf6490848de` |
| candidate_2 | `7c7196e026e0341109a7cd2ed3c97bc3607aca6792a750b118847ca9eaf78ea8` |
| candidate_3 | `4ea2c25e295576ebb1029e01e416b2befba8302ab3097a07961b2b6540fa073c` |
| candidate_4 | `b1612241da36c9c0a418fec21e052bdd8eb8bdb5f85fa3caaa7aa87d6eae94c8` |
| candidate_5 | `df182712f03d180d78d2c70185defd70c21c49966236a4ba98a273e1ac2c5824` |
| candidate_6 | `3b7386f5144602ad8a0f6fde49ef61ddfcefa3f91725e44a9cce76a944946dc9` |
| candidate_7 | `61616d92d0808fa5ee726b7802ba3d6ef359a8436774ed1aa64fc8ad8802c232` |

Structural SHA-256  `8e5ea94ea9fa721c11ec0a7644065ec8bac0258b5c63f34c1a3ceddf354fb941`. The JSON records the exact field list and canonical serialization for independent replay.

## Step 1 · Structural rubric

The bit order is **b1** typed object, arrows and declared assumptions, **b2** presentation invariance, **b3** an exact law with a worked example, **b4** a sharp self-obstruction, and **b5** error-free calibration and in-domain testbed mathematics. A justified domain exclusion qualifies for b5. An explicit declaration of no additional axioms qualifies for the assumptions part of b1.

| Input | [b1,b2,b3,b4,b5] | Primary object | Deciding evidence | Lines |
| --- | --- | --- | --- | --- |
| candidate_1 | `1,1,1,1,1` | Generically étale order with cotangent complex, normed determinant, and Frobenius fibres. | A quadratic twist separates geometric stable height from the factor at 5. | 20–70, 143–210, 265–310 |
| candidate_2 | `1,1,1,1,0` | Weighted marked curve with point height, truncated boundary count, and normalized discriminant. | The conductor law leaves the global truncated-height bound open. The signed-unit search fails. | 9–30, 51–101, 150–171 |
| candidate_3 | `1,1,1,1,1` | Function field and scalar orbit of a top form with smooth and valuative lattices. | The Hecke sum fixes an average. A higher-dimensional semistable lattice inclusion remains open. | 7–28, 36–72, 98–127 |
| candidate_4 | `1,1,1,1,1` | Finite étale algebra and chosen order with a finite Artin representation. | Ramification changes inertia invariants. Euler identities do not establish zero cancellation. | 11–74, 78–169, 292–342 |
| candidate_5 | `1,0,1,1,0` | Finite Artin representation and its Heilbronn class, with two extensions to orders. | The order quotient fails descent despite passing the basis change. The signed conductor label also fails. | 13–57, 71–92 |
| candidate_6 | `1,1,1,1,1` | Integral model of a marked variety with a metrized line and base differentials. | Normalization loses the differential arrow. The elementary approximation bound stops at exponent d. | 15–77, 138–228, 374–415 |
| candidate_7 | `1,1,1,1,1` | Euclidean lattice with contracting maps and a specified elliptic period normalization. | Covolume and Poisson identities leave a tensor-slope upper bound open. The unital internal-algebra reading fails. | 7–24, 26–56, 86–108 |

## Pairwise structural equivalence

**E** means `EQUIVALENT_OBJECT`, **P** means `PARTIAL_OVERLAP`, **I** means `INDEPENDENT_MECHANISM`, and **C** means `CONTRADICTORY`. Each diagonal entry uses the identity functor. Shared compulsory ranks alone earn no overlap. The table includes substantive extensions where their domain is specified.

| Input | candidate_1 | candidate_2 | candidate_3 | candidate_4 | candidate_5 | candidate_6 | candidate_7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| candidate_1 | E | P | P | P | P | P | P |
| candidate_2 | P | E | P | P | P | P | P |
| candidate_3 | P | P | E | I | P | P | P |
| candidate_4 | P | P | I | E | C | P | P |
| candidate_5 | P | P | P | C | E | P | P |
| candidate_6 | P | P | P | P | P | E | P |
| candidate_7 | P | P | P | P | P | P | E |

Equivalence classes are {candidate_1}, {candidate_2}, {candidate_3}, {candidate_4}, {candidate_5}, {candidate_6}, {candidate_7}. There is no off-diagonal functor identifying the full objects and their laws. The following witnesses explain why several strong agreements stop at a restriction or a forgetful functor.

| Pair | Ruling | Common construction or test | Decisive difference |
| --- | --- | --- | --- |
| candidate_1 / candidate_2 | P | On orders of rank n, d=log\|disc\|/n=−2η/n. The index law gives 2 log[B:A]/n. | The first uses cotangent complexes and determinant norms. The second uses weighted curves, marked-point radicals and the relative different. |
| candidate_1 / candidate_3 | P | On abelian varieties both use the metrized Néron top-form line. For φ:A→B both obtain h(A)−h(B)=log N(index)/[K:Q]−(log deg φ)/2. | The first also retains the integral order complex. The second starts from a function field, forgets the order in dimension zero, and adds valuative and CM-isogeny readings. |
| candidate_1 / candidate_4 | P | The first order fibre with Frobenius gives the second intrinsic factor by taking its geometric points and their permutation determinant. This kills nilpotents at 2. | The fibre functor loses the cotangent map. An independently chosen finite Artin representation and its inertia invariants are extra inputs. |
| candidate_1 / candidate_5 | P | Taking geometric points of an order fibre gives the same Frobenius permutation factor. Both normalized generic constructions identify the two Gaussian orders. | The integral cotangent complex distinguishes the zero differential map. The Artin construction adds induction, a virtual character at zeros, and an alternative ideal-count series. |
| candidate_1 / candidate_6 | P | Taking H⁰ of the cotangent complex gives the order differential module with its natural map. Both compute B/(4)→B/(2), du↦0. | The derived complex and its determinant metric differ from an integral model with a marked variety, adelic point heights and a radical under field extension. |
| candidate_1 / candidate_7 | P | Forget the cotangent complex and take the embedding metric on the underlying integral lattice. On finite-index inclusions both degrees drop by log of the index. | Arbitrary Euclidean lattices and contractions lack ring multiplication and cotangent data. General unital ring maps need not be contractions. |
| candidate_2 / candidate_3 | P | On smooth curves in characteristic zero the top-form Jacobian gives ord_Q(f*ω)=e ord_P(ω)+e−1. Taking degrees gives the ramification term in the weighted-curve law. | Heights of marked points with a truncated boundary and their field different are distinct from a height of the top-form line and its isogeny index. |
| candidate_2 / candidate_4 | P | For an order fibre the degree of the intrinsic permutation polynomial is Σ f, precisely the stable-rank weight used in the radical rule. | This single number omits the cycle lengths and arbitrary coefficients. The Artin determinant law does not transport a point or its truncated radical. |
| candidate_2 / candidate_5 | P | The degrees of the intrinsic Frobenius polynomials give the same Σ f entering the conductor rule. For a maximal field order the discriminant also gives the permutation conductor. | Truncated point counts and their base-change correction have no counterpart in the Heilbronn class or its induction law. |
| candidate_2 / candidate_6 | P | On the marked three-punctured line both compute h,r,δ. The field-extension formulas are identical after Bε=h−(1+ε)ρ, ρ=r+δ. | The weighted orbifold boundary and allowed ramified covers differ from a chosen flat integral model, isometric line pullbacks, marked coordinates and differential modules. |
| candidate_2 / candidate_7 | P | The order correction d=−2 deg(Arakelov lattice)/n identifies their index laws. On the real quadratic unit both recover the same Weil height. | A weighted boundary and its truncated radical do not follow from Euclidean contractions, tensor slopes or the theta sum. |
| candidate_3 / candidate_4 | I | No common nontrivial invariant transformation between these mechanisms is exhibited. Both can count embeddings and list unramified primes. | The top-form degree varies with periods and differential pullback. Finite-image Frobenius determinants vary with a representation. The elliptic 2-isogeny belongs only to the former primary domain. |
| candidate_3 / candidate_5 | P | On the weight-one extension they use the same 2-isogeny between square-lattice CM and the conductor-two CM curve, up to dual. The common real-cycle period for the +14 model is compatible with a changed complex covolume. | One measures the Hodge-lattice index and stable height shift. The other preserves the isogeny L-function, and uses a different primary category of finite representations. |
| candidate_3 / candidate_6 | P | On smooth curve models the relative differential line and its pullback are common. Both elliptic equations give dx/(2y+a₃). | One metrizes that form by integration and varies valuation rings. The other supplies a metric and model as input and computes a point-height defect with boundary support. |
| candidate_3 / candidate_7 | P | An elliptic Néron line with its period norm gives the same index-corrected isogeny formula and the same two successive (log 5)/2 shifts. | The valuative log lattice and function-field maps differ from arbitrary metric contractions, duals, tensor products and Poisson summation. |
| candidate_4 / candidate_5 | C | On the normalized finite representation subcategory the identity on (V,ρ), after common inflation, identifies the inertia-fixed Euler polynomials. | The intrinsic closed-point polynomial cannot descend to the second order equivalence. Z[5i] and Z[i] agree away from 5 but give 1−T and (1−T)² there. This directly refutes simultaneous per-prime invariance and almost-everywhere sameness. |
| candidate_4 / candidate_6 | P | For Spec R the reduced-fibre permutation determinant is the reciprocal of the model closed-point zeta factor. Both give 1−T, 1−T² and (1−T)² on j. | The Artin category permits arbitrary finite coefficients and excludes elliptic H¹. The model category includes the singular projective fibres, differentials and heights. |
| candidate_4 / candidate_7 | P | Taking closed points of a metrized order gives exactly the intrinsic permutation Euler factors, ignoring its metric. Both retain the trace discriminant separately. | Inertia intertwiners and unramified Frobenius powers differ from metric contractions, index inequalities, theta sums and the alternative ideal series. |
| candidate_5 / candidate_6 | P | The primary closed-point series agrees on finite order fibres. On good elliptic fibres, the weight-one extension and the model numerator both give 1−aₚT+pT² from the point count. | The Heilbronn class and ideal counts use arithmetic representation theory. The marked integral model also remembers a differential map invisible to the point factors. |
| candidate_5 / candidate_7 | P | The identical order ideal-count correction is 1+2T² at 2. Both recover the new ordinates (2k+1)π/(2 log 2), while the two point factors coincide. | Induction, virtual multiplicities and holomorphy differ from metric contractions, the degree-index law and Poisson summation. The positive conductor in the completion is 16. |
| candidate_6 / candidate_7 | P | Both retain an integral lattice and a metric, have a closed-point functor on orders, and give the standard Weil height of powers of the real quadratic unit with the sup norms. | The former has model maps, Ω and truncated radical change. The latter admits arbitrary Euclidean contractions and uses tensor, duality and covolume. |

## Independent arithmetic

Write A=ℤ[2i], B=ℤ[i], u=2i, v=i and w=1+i. With columns for basis vectors, J=diag(1,2), P=[[1,1],[0,1]] and P⁻¹J=[[1,−2],[0,2]]. The trace Grams are diag(2,−8), diag(2,−2) and [[2,2],[2,0]]. Their determinants are −16, −4 and −4. The positive embedding Grams have determinants 16, 4 and 4.

| p | Fibres of A and B | Image / kernel / cokernel | Frobenius on u, v, w | Reduced point degrees |
| --- | --- | --- | --- | --- |
| 2 | Dual numbers on u and w | 1 / 1 / 1 | 0, 1, 0 | 1 |
| 3 | Both 𝔽₉ | 2 / 0 / 0 | −u, −v, 2−w | 2 |
| 5 | Both 𝔽₅ × 𝔽₅ | 2 / 0 / 0 | u, v, w | 1, 1 |

At 5 the matching triples (u,v,w) are (4,2,3) and (1,3,4). At 2 the kernel is the source nilradical and the image is the constants. The absolute differential groups have orders 16 and 4. After extension to B the map sends du to 2dv=0, and Ω(B/A) has order four. The closed-point Euler factors coincide at every prime. Counting ideals gives three ideals of index four in A and one in B. The resulting extra numerator at 2 is 1+2T² and its first extra zero has ordinate 2.266180.

| Neutral testbed | Independent results | Distinction that affects the scores |
| --- | --- | --- |
| Gₘ over ℚ(√2) | Discriminant 8. For u=1+√2, h(u)=0.440686794, regulator 0.881373587. The residue norms at 2,3,5 are 2,9,25. The split character gives local evaluations 4/3, 81/80, 625/624. | The annular integral of dt/t on e⁻ⁿ<\|t\|<eⁿ has squared norm 4πn. The character factor, point-count zeta and divergent form integral are three different evaluations. |
| E₀ with y²=x³−x | c₄=48, Δ=64, conductor 32. Counts at 2,3,5 are 3,4,8. The period area is 6.875185818, the relative height −0.963959336, and the stable height −1.310532926. L(1)=0.655514389 and L(1)/Ω≈1/8. | The relative-to-stable correction is (log 64)/12. The conductor-two CM isogeny instead gives a stable shift (log 2)/4. Twisting to y²=x³−4x changes the count at 5 to 4. |
| E₁₁ₐ₁ with y²+y=x³−x²−10x−20 | c₄=496, Δ=−11⁵, conductor 11. Counts at 2,3,5 are 5,5,5. Period area 1.851543623, relative and stable height −0.308009841, L(1)=0.253841861 and L(1)/Ω≈1/5. | The 5-isogeny height steps are each (log 5)/2. Local duplication gives the coefficients 1/60 and −11/60 of log 11 at the two pairs of nonzero torsion points. |
| Quintic θ⁵−θ³−2θ²+1=0 | Discriminant −4511=−13·347 is squarefree, signature (3,1). The primes 2,3,5,7 are inert. At 11 the degrees are 2,3. The Galois group is S₅. The class number is 1 and the regulator is 0.628579167. | The index-one unit lattice gives residue 0.235214142. The augmentation factors at 2,3,5 give 256/341, 6561/7381 and 390625/406901 at T=p⁻². A separate completed-zeta contour gives sign changes near 3.095928, 3.983917 and 5.182440. |

The quintic factorization at 11 supplies a transposition by cubing an element of cycle type (2)(3). Transitivity in prime degree makes the conjugate-transposition graph connected. The Minkowski bound is 3.283808 and there are no primes of norm 2 or 3. Isolating the five embeddings and reducing by θ, θ−1, θ+1 bounds the five power-basis coordinates by 3,4,2,2,2. Exhaustion gives an exact unit witness for every surviving norm-one or norm-minus-one element. The character check enumerates 156 subgroups, 43 distinct induced monomial characters, and exactly two non-effective survivors of degree at most three.

## Errors and qualifications

**candidate_2, lines 153–160 and 167–171.** Over positive powers up to 32 the reported maximum q(u⁸)=1.418763296 is correct. Over the stated signed family, −u¹⁴=−114243−80782√2 has h=6.169615109, radical (log 2)/2+log 13, and q=1.561436233. The map x² has ramification indices [4], [2,2], [4] over 0,1,∞. Étaleness holds on the punctured target or in the corresponding log-cover sense. The assertion that θ³−1 is a unit is true, but the three displayed evaluations do not establish it. Its norm is 1. The irreducible polynomial f+x³−x has the same three values and absolute cubic norm 4.

**candidate_2, lines 68–74.** The plane closure X⁵+Y²Z³−Z⁵=0 is singular at [0:1:0]. Its normalization has genus 2. A smooth plane quintic has genus 6. The proposed transfer to the smooth-plane block cannot use that same curve.

**candidate_5, lines 21–36 and 87–103.** The shifted basis passes. Its all-prime closed-point polynomial fails the announced almost-everywhere equivalence. The completed ideal zetas use positive conductors 16 and 4. The negative numbers are signed discriminants. The split torus has a rank-one trivial character over its quadratic base. The representation 1⊕χ₈ belongs over ℚ after induction. The negative Heilbronn example refutes the character-cone implication. It supplies no proof of independence of the analytic conjectures.

**candidate_1, lines 265–299, and candidate_3, lines 40–45 and 61–113.** The twist counterexample concerns stable geometric height or determinant after common extension. The finite-pullback integral uses degree almost everywhere. At a branch value the number of geometric preimages can be smaller. The isogeny example survives. The three index-two CM sublattices are lattices for this comparison. Only one is the displayed unital suborder. The higher-dimensional valuative comparison is open in the submission.

**candidate_7, lines 7–17 and 44–56.** An order of rank n>1 sends the tensor unit generator to a vector of squared norm n. Its unit map fails the contraction requirement for an internal unital algebra. The ring-decorated lattice and its computed degrees are valid. The identity 𝟙⊗𝟙=𝟙 cannot by itself prohibit a positivity inequality. The stated tensor-slope problem is a meaningful independent obstruction.

## Step 2 · Five-key holdout

Scores are 0 for absent, 1 for partial, and 2 for explicit and mathematically derived. K1 asks for a local integral defect beyond the stable or Galois readout. K2 concerns valuative or metrized size. K3 concerns conservation versus a missing global sign or bound. K4 asks for an auxiliary-section or jet mechanism, or an explicit diagnosis of its absence. K5 accepts a verified two-domain bridge or an explicit mathematical separation. The last column records the strongest supported direction.

| Input | K1 | K2 | K3 | K4 | K5 | K5 direction |
| --- | --- | --- | --- | --- | --- | --- |
| candidate_1 | 2 | 2 | 1 | 0 | 2 | Rival 2 |
| candidate_2 | 2 | 1 | 2 | 0 | 2 | Rival 1 |
| candidate_3 | 2 | 2 | 2 | 0 | 2 | Rival 1 |
| candidate_4 | 2 | 1 | 2 | 0 | 2 | Rival 2 |
| candidate_5 | 2 | 1 | 2 | 0 | 2 | Rival 2 |
| candidate_6 | 2 | 2 | 1 | 0 | 2 | Rival 1 |
| candidate_7 | 2 | 2 | 2 | 0 | 2 | Rival 1 |

**K1.** All seven meet the permitted integral-order alternative. None derives the specific elliptic comparison 7/8 versus 3/4 for one invariant. The 3/4 in candidate_3 is a stable isogeny differential exponent. Its base-field exponent is 1 and its dual has exponents 0 and 1/4.

**K2.** candidate_1 and candidate_3 derive the metric on a top-form line. candidate_6 gives model-based valuative norms on the chosen line and an explicit normalized height. candidate_7 gives a metrized lattice and an elliptic period normalization. The remaining three recover trace discriminants or conductor powers without supplying the corresponding metrized form line.

**K3.** candidate_2 isolates the missing linear bound in the truncated radical. candidate_3 fixes only a Hecke sum and has no absolute lower bound. candidate_4 requires a nonnegative divisor of zeros, and candidate_5 exhibits a virtual character with negative multiplicity despite all 43 tests. candidate_7 states an independent tensor-slope upper bound. candidate_1 gives scalar cancellation and leaves global bounds open. candidate_6 identifies a Liouville exponent gap without formulating a missing sign on its conserved quantity.

**K4.** All seven score zero. The closest passage is candidate_2, lines 88–95, on Mason–Stothers and the lack of a suitable derivation over the integers. It neither imposes multiplicity conditions on auxiliary sections nor identifies that specific missing construction. A minimal polynomial, a period integral, a theta transform and a Frobenius determinant likewise supply no jet-lifting argument.

| Input | K5 decision and scope |
| --- | --- |
| candidate_1 | Rival 2 for the wider reconstruction. The Néron line does bridge geometry and height, but equal stable geometric height gives different Euler polynomials in the twist example. The Lie datum requires additional input. |
| candidate_2 | Rival 1 on geometry and point height. The three punctures on y=1/[x(1−x)] give the exact truncated support of x and 1−x. Applying the stated Siegel bound remains conditional. |
| candidate_3 | Rival 1 on an elliptic differential and its height. The index-two CM calculation gives a nonzero, verified (log 2)/4 shift. The general comparison of its two gauges remains open. |
| candidate_4 | Rival 2. The index-five comparison separates two extensions of the same maximal-order Euler rule. The infinite cyclotomic determinant excludes both elliptic H¹ systems from the finite-image category. |
| candidate_5 | Rival 2. Closed points and ideals give different local series already at index two. The reported elliptic values require a separate weight-one extension. |
| candidate_6 | Rival 1 on the chosen model and line. The power map on the compactified torus multiplies the nonzero height of the unit by \|n\|, and the elliptic x-map gives h(5)=log 5. Its Euler factors are separate readouts. |
| candidate_7 | Rival 1 on the Néron period line and relative isogeny height. Two successive 5-isogenies verify the nonzero shifts. Its elliptic central values require independent input. |

Two local flags accompany the scores. **CONTRA for candidate_5 on K5** applies to the proposed single order quotient carrying every intrinsic local factor. Its Rival 2 separation stands. **CONTRA for candidate_7 on K3** applies to its assertion that no positivity inequality can even be posed. Its tensor-slope gap stands. No submission establishes a common mechanism for all three domains.

## Verification scope and timing

The offline verifier checked all seven input digests and exited 0. Full wall time including startup was 2.251774 s. A run resumed after the probe in 2.167097 s and reproduced every fresh result. A fully populated checkpoint replay took 0.203114 s.

| Stage | Fresh computation, seconds |
| --- | --- |
| probe | 0.011704 |
| torus | 0.001608 |
| elliptic | 0.277882 |
| quintic | 0.102375 |
| characters | 0.031214 |
| analytic | 1.538815 |

The finite algebra, bounded point searches, ideal counts, unit witnesses and character enumeration are exact. Periods, central values and signs on the critical-line grid are numerical. The grid locates sign changes and cannot exclude an even-order zero. The elliptic central-value check uses the standard weight-two modular-form identification and compares its coefficients with direct point counts. For the quintic, the completed zeta divided by the modulus of its completion factor is 0.480008 and -0.473492 at offsets −0.05 and +0.05 from the first Riemann zero. Its central magnitude is below 2×10⁻¹². This reproduces the near-zero observation at higher precision and gives no proof of analytic divisibility. Claims about the contents of the original statements and the conjectural endpoints have no independent source verification in this blind review.
